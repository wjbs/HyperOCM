Require Import Ltac2.Init.
Require Import TensorExpr.
Require HypercamlTesting.
Require Import FSetExtra.
Require UTest.

(* Change which interface we import here to change which 
  graph implementation we use 
  (Currently available:
  - HypercamlInterface for the ltac2 bindings for hypercaml
  - hygergraph_compat.HypermutInterface for ltac2 mutable hypergraphs
  - hygergraph_immutable_compat.HyperimmutInterface for ltac2 
      immutable hypergraphs
  )*)
Require Import HypercamlInterface.


Import Printf.

(* Convert a [TensorList] to the corresponding hypergraph. 
  The conversion is, essentially, that contractions become 
  (internal) vertices, abstract tensors become hyperedges,
  deltas become free wires, and any free lower / upper indices
  in the abstract tensors become input / output vertices,
  respectively.

  Vertices are labeled by the [TypeIdx] from the contraction
  or input, while edges are labeled by the [AbsIdx] indexing
  their function.
  
  The inputs and outputs of the graph are given as lists
  of the registers (which should be free in the [TensorList])
  which should be the inputs and outputs of the graph. 
  
  Returns the generated graph, the mapping from registers
  to vertices, and the map from abtract tensors to edges
  (with abstract tensors here represented by their indices 
  in the [TensorList]'s list of abstract tensors).
  
  Note that the sums of the [TensorList] must be unique; 
  if they are not, the graph _may_ be correct but the
  returned maps will not. *)
Ltac2 tensor_list_to_hypergraph (t : TensorList) 
  (inputs : TypedVar list) (outputs : TypedVar list) : 
  Graph.t * 
  (TypeIdx, VarIdx, int) FMap2.t * 
  (int, int) FMap.t :=
  let of_ty (t : TypeIdx) : string option := 
    if String.equal t "" then None else Some t in 
  (* Start with an empty graph *)
  let g := Graph.make () in 

  (* First, add a vertex for each sum / bound register, 
    recording their indices in the map which will record 
    the vertex indices of registers *)
  let (g, reg_vtx_map) := List.fold_left (fun (g, reg_vtx_map) (ty, var) => 
    (* Note that using fold_left means that sum shadowing will behave properly;
    the innermost summation will be the one whose vertex edges connect to 
    (though as their vertices are interchangeable, this is somewhat irrelevant) *)
    (* printf "Looking at sum ∑ %s : %s" var ty; *)
    let (g, idx) := Graph.add_vertex (of_ty ty) None g in 
    g, FMap2.add ty var idx reg_vtx_map) (g, FMap2.empty string_tag string_tag) 
      (t.(sums)) in

  (* Then, for each free register of the [TensorList], add a vertex *)
  let (g, reg_vtx_map) := FSet2.fold (fun ty var (g, reg_vtx_map) =>
    let (g, idx) := Graph.add_vertex (of_ty ty) None g in 
    g, FMap2.add ty var idx reg_vtx_map) 
    (tensorlist_free_set t) (g, reg_vtx_map) in 

  
  (* Make sure every input and output has been added as a vertex, 
    adding those that haven't. TODO: Should we actually do the latter, 
    or would that be invalid? *)
  let (g, reg_vtx_map) := List.fold_right (fun (ty, var) (g, reg_vtx_map) => 
    match FMap2.find_opt ty var reg_vtx_map with
    | Some _ => 
      (* Added; do nothing *)
      (g, reg_vtx_map)
    | None => 
      (* Add the missing vertex*)
      let (g, idx) := Graph.add_vertex (of_ty ty) None g in 
      (g, FMap2.add ty var idx reg_vtx_map)
    end) (List.append inputs outputs) (g, reg_vtx_map) in 
  

  (* Wrap the mapping from registers to vertices in a lookup function 
    with a useful error message *)
  let idx_of_reg ((ty, var) : TypedVar) : int :=
    match FMap2.find_opt ty var reg_vtx_map with  
    | Some idx => idx
    | None => Control.throw (Tactic_failure (Some 
      (Message.of_string (String.concat "" ["tensor_list_to_hypergraph ";
        "tried to lookup the vertex index corresponding to register ";
        "("; var; " : "; ty; ") "; "but a corresponding vertex has not ";
        "been added. This should never happen and is a bug; please report."
        ]))))
    end in 

  (* For each abstract tensor, add a hyperedge with source and target 
    corresponding to the lower/input and upper/output registers, respectively *)
  let (g, edge_map) := List.fold_right 
    (fun (abs_idx, (name, lower, upper)) (g, edge_map) => 
    let s := List.map idx_of_reg lower in 
    let t := List.map idx_of_reg upper in 
    let (g, e_idx) := Graph.add_edge (of_ty name) None s t g in 
    (* Return the updated graph and map *)
    (g, FMap.add abs_idx e_idx edge_map)) 
    (List.enumerate (t.(abstracts))) (g, FMap.empty FSet.Tags.int_tag) in 

  
  (* Finally, set the inputs and outputs of the graph: *)
  let g := Graph.set_inputs (List.map idx_of_reg inputs) g in 
  let g := Graph.set_outputs (List.map idx_of_reg outputs) g in 

  (g, reg_vtx_map, edge_map).


Import Printf.


(* Helper to sort a list of (int * _) by first component *)
Local Ltac2 sort_list_fst_int (l : (int * 'a) list) : (int * 'a) list :=
  List.sort (fun (i, _) (j, _) => Int.compare i j) l.


(* Construct a [TensorList] from a hypergraph. The conversion is that
  vertices become sums and hyperedges become abstract tensors. 

  Takes a mapping from vertex indices to names to name the variables. 
  If an index is not named, its name is taken to be its type 
  concatenated with its index.

  Returns the [TensorList], the lists of inputs and outputs registers
  corresponding to those of the graph, the mapping from internal vertices
  to sums, and the mapping from hyperedges to abstract tensors (the latter 
  two in terms of their indices in the lists of sums and abstract 
  tensors, respectively). *)
Ltac2 hypergraph_to_tensor_list (g : Graph.t) 
  (vtx_names : (int, VarIdx) FMap.t) : 
  TensorList * TypedVar list * TypedVar list 
  * (int, int) FMap.t * (int, int) FMap.t :=

  (* First, determine the registers corresponding to each vertex *)
  let idx_reg_map := FMap.mapi (fun v vd => 
    let ty := VData.value vd in 
    let name := match FMap.find_opt v vtx_names with 
      | Some name => name
      | None => String.app ty (string_of_int v)
      end in 
    (ty, name)) (Graph.vdata g) in 

  (* Wrap the naming map in a lookup function, with an error message *)
  let vertex_reg v := match FMap.find_opt v idx_reg_map with
    | Some ty => ty
    | None => printf "ERROR: while trying to convert graph to TensorList, tried to find type of vertex %i, but this vertex does not seem to appear in the graph." v;
      Control.throw (Not_found)
    end in 

  (* Construct the abstract tensors of the [TensorList], recording 
    the indices of each edge *)
  let (abs, edge_map) := List.fold_right (fun (idx, (e, ed)) (abs, edge_map) => 
    let lower := List.map vertex_reg (EData.source ed) in 
    let upper := List.map vertex_reg (EData.target ed) in 
    let name := EData.value ed in 
    (* Add the abstract tensor, and record the index correspondence *)
    ((name, lower, upper) :: abs, FMap.add e idx edge_map)
    ) (List.enumerate (sort_list_fst_int (FMap.bindings (Graph.edata g))))
    ([], FMap.empty FSet.Tags.int_tag) in 

  (* Finally, determine the sums from the internal vertices *)
  let internal_vertices := 
    List.filter_out (Graph.is_boundary g) (Graph.vertices g) in 
  let (sums, vertex_map) := List.fold_right 
    (fun (idx, v) (sums, vertex_map) => 
    (vertex_reg v :: sums, FMap.add v idx vertex_map))
    (List.enumerate (List.sort Int.compare internal_vertices))
    ([], FMap.empty FSet.Tags.int_tag) in 
  

  (* Compute the input and output lists in terms of registers *)
  let inputs' := List.map vertex_reg (Graph.inputs g) in 
  let outputs' := List.map vertex_reg (Graph.outputs g) in 

  (* Finally, put together the [TensorList] and return the other data *)
  {sums := sums; abstracts := abs}, inputs', outputs', vertex_map, edge_map.

  
Module Testing.

Import HypercamlTesting.caml_test_graphs.

Import Printing.

Ltac2 roundtrip_graph (g : Graph.t) : Graph.t :=
  let (tl, ins, outs, _vert_map, _edge_map) := 
    hypergraph_to_tensor_list g (FMap.empty FSet.Tags.int_tag) in 
  let (g', _regmap, _absmap) := tensor_list_to_hypergraph tl ins outs in 
  g'.

Ltac2 print_graph (g : Graph.t) : unit :=
  Message.print (Graph.print_nice g).

Ltac2 print_match (m : Match.t) : unit :=
  print (Match.print_nice m).

Ltac2 print_match_full (m : Match.t) : unit :=
  print (Match.print_nice_full m).

Ltac2 pr_tensor_of_graph (g : Graph.t) : message :=
  let (tl, _ins, _outs, _, _) := 
    hypergraph_to_tensor_list g (FMap.empty FSet.Tags.int_tag) in 
  pr_tensorlist tl.

Ltac2 print_tensor_of_graph (g : Graph.t) : unit :=
  print (pr_tensor_of_graph g).


Ltac2 test_roundtrip_eq (name : string) (f : unit -> Graph.t) : UTest.t :=
  UTest.value_eq_pr Graph.equal Graph.print_nice
    (f)
    (fun () => roundtrip_graph (f ()))
    (String.concat "" ["Graph "; name; " should be equal after roundtrip"]).

Ltac2 test_roundtrip_eqv (name : string) (f : Graph.t) : UTest.t :=
  UTest.value_eqv_pr Graph.equal Graph.print_nice
    (String.concat "" ["Graph "; name; " should be equal after roundtrip"])
    (f) (roundtrip_graph f).

Ltac2 test_roundtrip_iso (name : string) (f : Graph.t) : UTest.t :=
  UTest.opt_is_some_pr Match.print_nice_full
    (String.concat "" ["Graph "; name; " should be isomorphic after roundtrip"])
    (Match.find_iso (f) (roundtrip_graph f)).


Ltac2 test_simple_graph () : UTest.t :=
  UTest.foreach ["";"f";"g"] (fun name => test_roundtrip_iso
  (String.app "simple graph with edge value/type " name)
  (make_simple_graph name)).

Ltac2 test_cycle_graph () : UTest.t :=
  test_roundtrip_iso
  ("cycle graph of size 3")
  (make_cycle_graph ()).

Ltac2 test_path_graph () : UTest.t :=
  let types := ["a"; ""; "b"; "a"; "a"] in 
  test_roundtrip_iso
  (String.app "path graph with vertex types "
    (String.concat ", " types))
  (make_path_graph types).

Ltac2 test_scalar_graph () : UTest.t :=
  test_roundtrip_iso
  "scalar graph"
  (make_scalar_graph ()).

Ltac2 test_star_graph () : UTest.t :=
  test_roundtrip_iso
  "star graph"
  (make_star_graph "center" ["leaf1"; "leaf2"; "leaf1"; "leaf1"; "leaf3"]).

Ltac2 test_hgraph () : UTest.t :=
  test_roundtrip_iso
  "hgraph"
  (make_hgraph ()).

Ltac2 test_hgraph2 () : UTest.t :=
  test_roundtrip_iso
  "hgraph2"
  (make_hgraph2 ()).

Ltac2 test_boundary_graph () : UTest.t :=
  test_roundtrip_iso
  "boundary graph"
  (make_boundary_graph ()).

Ltac2 tensor_tests () := [
  ("simple_graph_roundtrip", test_simple_graph);
  ("cycle_graph_roundtrip", test_cycle_graph);
  ("path_graph_roundtrip", test_path_graph);
  ("scalar_graph_roundtrip", test_scalar_graph);
  ("star_graph_roundtrip", test_star_graph);
  ("hgraph_roundtrip", test_hgraph);
  ("hgraph2_roundtrip", test_hgraph2);
  ("boundary_graph_roundtrip", test_boundary_graph)
].

Ltac2 Eval UTest.asserts UTest.noprint (tensor_tests ()).


End Testing.
















(* Converting graph matches to tensor expression reorderings *)

(* The data of a match of [TensorList]s, which includes
  what information must be added onto the [source] to 
  get the [target]. To be correct, the [sums] and [abstracts]
  of the [TensorList] obtained by combining this data 
  with [source] must 
  1) have [source.sums] and [source.abstracts] as 
    terminal and initial segments, respectively
  2) be permutations of [target.sums] and [target.abstracts],
    respectfully *)
Ltac2 Type TensorListMatch := {
  (* The source of the match, to appear within the target *)
  source : TensorList;
  (* The target of the match, in which appears the source *)
  target : TensorList;

  (* The list of sums _not_ in the source that must be added 
    to get the sums of the target *)
  sum_context : TypedVar list;
  (* The list of abstract tensors _not_ in the source that 
    must be added to get the abstract tensors of the target.
    Note that these must not depend on the variables summed
    over within [source], only those within [sum_context]. *)
  abstract_context : AbsData list;
}.

(* Import PrintingExtra Printing PpExtra. *)

Ltac2 pr_tensorlistmatch (m : TensorListMatch) : message :=
  (* FIXME: Move to somewhere with [Import PrintingExtra Printing PpExtra]
  in scope and replace with:
  concats [
    pr_tensorlist (m.(target));
    str " ≈ ";
    
    let pr_type_var ty var := str var ++ spc() ++ pr_colon() ++ str ty in
    let pr_typedvar (paren : bool)
      ((ty, var) : TypedVar) : message := 
        let msg := pr_type_var ty var in 
        if paren then (* Surround with parens *) surround msg 
          else (* Leave alone *) msg
      in 
    str "!∑" ++ spc() ++ 
      prlist_with_sep (pr_comma) (pr_typedvar false) (m.(sum_context)) 
      ++ str ";" ++ spc() ++
      hov 2 (
      surround (pr_tensorlist (m.(source))) ++ str " *" ++ spc() ++
      prlist_with_sep (fun()=> str " *" ++ spc())
        (fun (name, lower, upper) => 
          hov 2 (str "@" ++ pr_abs_data (pr_typedvar false) name lower upper))
        (m.(abstract_context)))
  ].
  *)
  let concats := PrintingExtra.concats in 
  let str := PrintingExtra.Pp.str in 
  let surround := PrintingExtra.Pp.surround in 
  let spc := PrintingExtra.Pp.spc in 
  let pr_comma := PrintingExtra.Pp.pr_comma in 
  let hov := PrintingExtra.Pp.hov in 
  let prlist_with_sep := PrintingExtra.Pp.prlist_with_sep in 
  let pr_colon := PrintingExtra.PpExtra.pr_colon in 
  
  PrintingExtra.concats [
    Printing.pr_tensorlist (m.(target));
    str " ≈ ";
    
    let pr_type_var ty var := concats [str var; spc(); pr_colon(); str ty] in
    let pr_typedvar (paren : bool)
      ((ty, var) : TypedVar) : message := 
        let msg := pr_type_var ty var in 
        if paren then (* Surround with parens *) surround msg 
          else (* Leave alone *) msg
      in 
    concats [str "!∑"; spc();
      prlist_with_sep (pr_comma) (pr_typedvar false) (m.(sum_context)) 
      ; str ";"; spc();
      hov 2 (
      concats [surround (Printing.pr_tensorlist (m.(source))); str " *"; spc();
      prlist_with_sep (fun()=> concats [str " *"; spc()])
        (fun (name, lower, upper) => 
          hov 2 (concats [str "@"; Printing.pr_abs_data (pr_typedvar false) name lower upper]))
        (m.(abstract_context))])]
  ].

(* The target of a match, reordered so that the context 
  sums are outermost and the unmatched abstract tensors 
  are rightmost, as a [TensorList] *)
Ltac2 match_target_reordered_tensorlist (m : TensorListMatch) : TensorList := {
  sums := List.append (m.(sum_context)) (m.(source).(sums));
  abstracts := 
    List.append (m.(source).(abstracts)) 
      (m.(abstract_context))
}.

(* The target of a match, reordered so that the context 
  sums are outermost and the unmatched abstract tensors 
  are rightmost, with the matched sums applied only to 
  the matched abstract tensors, as a [TensorExpr]. That
  is, the match target reordered so the source appears
  verbatim within it. *)
Ltac2 match_target_reordered_tensorexpr (m : TensorListMatch) : TensorExpr := 
  let src := tensorexpr_of_tensorlist (m.(source)) in 
  List.fold_right (fun register t => Sum register t) (m.(sum_context))
    (Product (src :: 
      (List.map (fun (name, lower, upper) => Abstract name lower upper) 
      (m.(abstract_context))))).

(* Check that a [TensorListMatch] is correct, i.e. that 
  it finds a permutation of the target (which necessarily
  contains the source as a subterm), up to alpha-equivalence. *)
Ltac2 tensorlist_match_correct (m : TensorListMatch) : bool :=
  tensorlist_alpha_perm_eq 
    (match_target_reordered_tensorlist m) 
    (m.(target)).


(* FIXME: Move *)
Module FSet.
Include FSet.
Ltac2 singleton ta (a : 'a) : 'a t :=
  add a (empty ta).
(* Return [Some a] if and only if [s] is the singleton set [{a}] *)
Ltac2 get_singleton_opt (s : 'a t) : 'a option :=
  let es := elements s in 
  if List.is_empty (List.tl es) then List.hd_opt es
  else None.
End FSet.
Module FSet2.
Include FSet2.
Ltac2 singleton ta tb (a : 'a) (b : 'b) : ('a, 'b) t :=
  add a b (empty ta tb).
(* Return [Some (a,b)] if and only if [s] is the singleton set [{a,b}] *)
Ltac2 get_singleton_opt (s : ('a, 'b) t) : ('a * 'b) option :=
  let es := elements s in 
  if List.is_empty (List.tl es) then List.hd_opt es
  else None.
End FSet2.
Module FSet3.
Include FSet3.
Ltac2 singleton ta tb tc (a : 'a) (b : 'b) (c : 'c) : ('a, 'b, 'c) t :=
  add a b c (empty ta tb tc).
(* Return [Some (a,b,c)] if and only if [s] is the singleton set [{a,b,c}] *)
Ltac2 get_singleton_opt (s : ('a, 'b, 'c) t) : ('a * 'b * 'c) option :=
  let es := elements s in 
  if List.is_empty (List.tl es) then List.hd_opt es
  else None.
End FSet3.
Module FMap.
Include FMap.
(* This is a hack to get around not being able to extract a tag from a map *)
Ltac2 to_empty (m : ('a, 'b) t) : ('a, 'b) t :=
  filter (fun _ _ => false) m.
(* This is a hack to get around not being able to extract a tag from a map *)
Ltac2 to_any_empty (m : ('a, 'b) t) : ('a, 'c) t :=
  mapi (fun _ _ => Control.throw 
    (Out_of_bounds (Some (Message.of_string 
      "Error in FMap.to_any_empty. This should never happen; please report as a bug."))))
  (to_empty m).
(* Remove bindings to [None] of a map to an option type *)
Ltac2 remove_none (m : ('a, 'b option) t) : ('a, 'b) t :=
  mapi (fun _ => Option.get) 
    (filter (fun _ => Option.map_default (fun _ => true) false) m).
Ltac2 mapi_filter (f : 'a -> 'b -> 'c option) (m : ('a, 'b) t) : ('a, 'c) t :=
  remove_none (mapi f m).
Ltac2 map (f : 'b -> 'c) (m : ('a, 'b) t) : ('a, 'c) t :=
  mapi (fun _ => f) m.
Ltac2 map_filter (f : 'b -> 'c option) (m : ('a, 'b) t) : ('a, 'c) t :=
  mapi_filter (fun _ => f) m.
(* The map with bindings [l] *)
Ltac2 of_list (ta : 'a FSet.Tags.tag) (l : ('a * 'b) list) : ('a, 'b) t :=
  List.fold_right (fun (a, b) m => add a b m) l (empty ta).
(* The map with inputs [l] and outputs [map f l] *)
Ltac2 of_map_list (ta : 'a FSet.Tags.tag) 
  (f : 'a -> 'b) (l : 'a list) : ('a, 'b) t :=
  of_list ta (List.map (fun a => (a, f a)) l).
Ltac2 of_map_set ta (f : 'a -> 'b) (s : 'a FSet.t) : ('a, 'b) t :=
  of_map_list ta f (FSet.elements s).
(* The set inverse map, assigning to each element its preimage *)
Ltac2 set_inverse (tb : 'b FSet.Tags.tag) 
  (m : ('a, 'b) t) : ('b, 'a FSet.t) t :=
  let a_empty := FSet.diff (domain m) (domain m) in 
  let singl a := FSet.add a a_empty in
  fold 
    (fun a b m' => 
      update_opt (Option.map_default (FSet.add a) (singl a)) b m') 
    m 
    (empty tb).
(* The inverse map, assigning to each element of the codomain its
  preimage _only if_ that preimage is unique *)
Ltac2 unique_inverse tb (m : ('a, 'b) t) : ('b, 'a) t :=
  map_filter FSet.get_singleton_opt (set_inverse tb m).
Ltac2 get_preimage_singleton beq (m : ('a, 'b) t) (b : 'b) : 'a FSet.t :=
  FSet.filter (fun a => Option.equal beq (find_opt a m) (Some b)) (domain m).
Ltac2 get_unique_inverse beq (m : ('a, 'b) t) (b : 'b) : 'a option :=
  FSet.get_singleton_opt (get_preimage_singleton beq m b).
Ltac2 filter_domain (f : 'a -> bool) (m : ('a, 'b) t) : ('a, 'b) t :=
  filter (fun a _ => f a) m.
Ltac2 restrict_domain (s : 'a FSet.t) (m : ('a, 'b) t) : ('a, 'b) t :=
  filter_domain (fun a => FSet.mem a s) m.
End FMap.
Module FMap2.
Include FMap2.
(* This is a hack to get around not being able to extract a tag from a map *)
Ltac2 to_empty (m : ('a, 'b, 'c) t) : ('a, 'b, 'c) t :=
  filter (fun _ _ _ => false) m.
(* This is a hack to get around not being able to extract a tag from a map *)
Ltac2 to_any_empty (m : ('a, 'b, 'c) t) : ('a, 'b, 'd) t :=
  mapi (fun _ _ _ => Control.throw 
    (Out_of_bounds (Some (Message.of_string 
      "Error in FMap.to_any_empty. This should never happen; please report as a bug."))))
  (to_empty m).
(* Remove bindings to [None] of a map to an option type *)
Ltac2 remove_none (m : ('a, 'b, 'c option) t) : ('a, 'b, 'c) t :=
  mapi (fun _ _ => Option.get) 
    (filter (fun _ _ => Option.map_default (fun _ => true) false) m).
Ltac2 mapi_filter (f : 'a -> 'b -> 'c -> 'd option) (m : ('a, 'b, 'c) t) : ('a, 'b, 'd) t :=
  remove_none (mapi f m).
Ltac2 map (f : 'c -> 'd) (m : ('a, 'b, 'c) t) : ('a, 'b, 'd) t :=
  mapi (fun _ _ => f) m.
Ltac2 map_filter (f : 'c -> 'd option) (m : ('a, 'b, 'c) t) : ('a, 'b, 'd) t :=
  mapi_filter (fun _ _ => f) m.
(* The map with bindings [l] *)
Ltac2 of_list ta tb (l : ('a * 'b * 'c) list) : ('a, 'b, 'c) t :=
  List.fold_right (fun (a, b, c) m => add a b c m) l (empty ta tb).
(* The map with inputs [l] and outputs [map f l] *)
Ltac2 of_map_list ta tb (f : 'a -> 'b -> 'c) (l : ('a * 'b) list) : ('a, 'b, 'c) t :=
  of_list ta tb (List.map (fun (a, b) => (a, b, f a b)) l).
Ltac2 of_map_set ta tb (f : 'a -> 'b -> 'c) (s : ('a, 'b) FSet2.t) : ('a, 'b, 'c) t :=
  of_map_list ta tb f (FSet2.elements s).
(* The set inverse map, assigning to each element its preimage *)
Ltac2 set_inverse tc (m : ('a, 'b, 'c) t) : ('c, ('a, 'b) FSet2.t) FMap.t :=
  let ab_empty := FSet2.diff (domain m) (domain m) in 
  let singl a b := FSet2.add a b ab_empty in
  fold 
    (fun a b c m' => 
      FMap.update_opt (Option.map_default (FSet2.add a b) (singl a b)) c m') 
    m 
    (FMap.empty tc).
(* The inverse map, assigning to each element of the codomain its
  preimage _only if_ that preimage is unique *)
Ltac2 unique_inverse tc (m : ('a, 'b, 'c) t) : ('c, 'a * 'b) FMap.t :=
  FMap.map_filter FSet2.get_singleton_opt (set_inverse tc m).
Ltac2 get_preimage_singleton ceq (m : ('a, 'b, 'c) t) (c : 'c) : ('a, 'b) FSet2.t :=
  FSet2.filter (fun a b => Option.equal ceq (find_opt a b m) (Some c)) (domain m).
Ltac2 get_unique_inverse ceq (m : ('a, 'b, 'c) t) (c : 'c) : ('a * 'b) option :=
  FSet2.get_singleton_opt (get_preimage_singleton ceq m c).
Ltac2 filter_domain (f : 'a -> 'b -> bool) (m : ('a, 'b, 'c) t) : ('a, 'b, 'c) t :=
  filter (fun a b _ => f a b) m.
Ltac2 restrict_domain (s : ('a, 'b) FSet2.t) (m : ('a, 'b, 'c) t) : ('a, 'b, 'c) t :=
  filter_domain (fun a b => FSet2.mem a b s) m.
End FMap2.

(* FIXME: Move *)
Ltac2 make_free_in_tensorlist (avoid : TypedVarSet) (make_free : TypedVarSet) 
  (t : TensorList) : TensorList :=
  let rec go avoid_and_free frees t :=
    match frees with 
    | [] => t
    | to_free :: frees' => 
      let new := fresh_register to_free avoid_and_free in 
      let (t', changed) := relabel_one_tensorlist to_free new t in 
      let new_avoid := if changed then 
        FSet2.add (fst new) (snd new) avoid_and_free
        else avoid_and_free in 
      go new_avoid frees' t'
    end in 
  go (FSet2.union avoid make_free) (FSet2.elements make_free) t.

Ltac2 relabel_tensorlist_raw (f : TypedVar -> TypedVar) (t : TensorList) : TensorList :=
  let mapf := List.map f in 
  {
    sums := mapf (t.(sums));
    abstracts := List.map (fun (abs_idx, lower, upper) => 
      (abs_idx, mapf lower, mapf upper)) (t.(abstracts));
  }.

Ltac2 relabel_tensorlist (avoid : TypedVarSet) 
  (f : TypedVar -> TypedVar) (t : TensorList) : TensorList :=
  let will_appear := 
    FSet2.of_list string_tag string_tag
    (List.map_filter (fun tyvar => 
      if equal_typedvar tyvar (f tyvar) then None else Some (f tyvar))
    (FSet2.elements (tensorlist_register_set t))) in 
  let t' := make_free_in_tensorlist 
    (FSet2.union avoid (tensorlist_register_set t)) will_appear t in 
  relabel_tensorlist_raw f t'.


(* Converts a matching of graphs into the corresponding 
  matching of [TensorList]s. Requires as input the data
  given to and generated by [tensor_list_to_hypergraph]
  for each of the source and target graph *)
Ltac2 tensorlist_match_of_graph_match 
  (source : TensorList) 
  (source_varmap : (TypeIdx, VarIdx, int) FMap2.t)
  (* (source_edgemap : (int, int) FMap.t) *)
  
  (target : TensorList)
  (target_varmap : (TypeIdx, VarIdx, int) FMap2.t)
  (target_edgemap : (int, int) FMap.t)

  (m : Match.t) (* This [Match]'s source and target should 
    be the graphs corresponding to [source] and [target] *)
  : TensorListMatch :=  
(* Suppose we are trying to match a smaller expression in a larger expression, 
  to which end we have converted these to graphs (the smaller and larger graph, 
  respectively) and found a match. To convert back to a match of expressions,
  the outline of the procedure is as such: 
  1. We have the sets of vertices and edges of the larger graph that are
    used in the match (given by [Match.vertex_image] and [Match.edge_image]),
    but we need to look at only the vertices of the larger graph which are 
    matched against _internal_ vertices of the smaller graph.
  2. The context of the match, i.e. the components of the larger _expression_
    which are _not_ matched against, are the sums / abstract tensors of the
    larger expression which, when passed to the graph, do _not_ end up in the
    above set of matched vertices / edges, respectively. 
  3. We need to relabel the (bound) vertices of the context to match the free 
    variables of the source expression, where applicable
  -------4. Finally, we need to establish the mapping between boundary vertices to 
    relabel the source.-------- NOTE: This is currently not done, because I believe
    this is a bug in the matching.
    TODO: I'm not sure if boundary vertices should really be allowed to match 
    against boundary vertices of different value or not — need to think about 
    it at least, but seems wrong. If not, this last step should always be
    extraneous. *)

  (* Edges _not_ in the context are all edges matched with *)
  let used_target_edges := Match.edge_image m in 
  (* Vertices _not_ in the context are all vertices matched 
    to _internal_ vertices of the source graph *)
  let used_target_vertices := FSet.of_list FSet.Tags.int_tag
    (List.map_filter (fun (source_vtx, target_vtx) => 
      if Bool.neg (Graph.is_boundary (Match.domain m) source_vtx) then 
        Some target_vtx
      else 
        None) (FMap.bindings (Match.vertex_map m))) in 
  
  let sum_ctx := List.map_filter 
    (fun (ty, var) => 
      (* Test if [(ty, var)] corresponds to a vertex which is used *)
      if Option.map_default (fun vtx => FSet.mem vtx used_target_vertices)
        false (FMap2.find_opt ty var target_varmap) then 
        None
      else
        (* Include in sum context if (actually, iff) unused *)
        Some (ty, var)) (target.(sums)) in 

  let abs_ctx := List.map_filter 
    (fun (idx, abs_data) => 
      (* Test if the edge at index [idx] is used *)
      if Option.map_default (fun e => FSet.mem e used_target_edges)
        false (FMap.find_opt idx target_edgemap) then 
        None
      else 
        Some abs_data)
    (List.enumerate (target.(abstracts))) in 
  
   
  (* The map from free variables of the source to their images in the target *)
  let source_free_map :=
    FMap2.remove_none (FMap2.of_map_set string_tag string_tag (fun ty var => 
    Option.bind (FMap2.find_opt ty var source_varmap) (fun sidx => 
    Option.bind (FMap.find_opt sidx (Match.vertex_map m)) (fun tidx => 
    FMap.find_opt tidx (FMap2.unique_inverse FSet.Tags.int_tag target_varmap)
    ))) 
     (tensorlist_free_set source)) in 
  
(* The set of _changed_ free variables under this transformation *)
  let source_changed_frees :=
    FSet2.filter (fun ty var => Bool.neg (
      Option.equal equal_typedvar 
        (FMap2.find_opt ty var source_free_map) (Some (ty, var)))) 
        (FMap2.domain source_free_map) in

  (* let source_free_map' := FMap2.restrict_domain source_changed_frees source_free_map in *)

  (* Function relabeling the target *)
  let relabel_fn (ty, var) :=
    Option.default (ty, var) 
      (FMap2.get_unique_inverse equal_typedvar source_free_map (ty, var)) in 

  (* let relabeled_target := 
    relabel_tensorlist 
      (FSet2.union (tensorlist_bound_set source) source_changed_frees)
      relabel_fn target in  *)
  

  let relabeled_ctx :=
    relabel_tensorlist 
      (FSet2.union (tensorlist_bound_set source) source_changed_frees)
      relabel_fn {sums := sum_ctx; abstracts := abs_ctx} in 
  
  {
    source := source;
    target := target;
    sum_context := relabeled_ctx.(sums);
    abstract_context := relabeled_ctx.(abstracts);
  }.





(*



Import TensorExprNotation Printing.
Goal True.
Import Pp PpExtra.


(* FIXME: Move *)
Ltac2 print_map2 (pr_k1 : 'a -> message) (pr_k2 : 'b -> message) 
  (pr_v : 'c -> message) : ('a, 'b, 'c) FMap2.t -> message := 
  fun m => 
  str "{" ++ 
  prlist_with_sep pr_semicolon (fun (k1, k2, v) => 
    pr_k1 k1 ++ pr_comma() ++ pr_k2 k2 ++ str " : " ++ pr_v v
  ) (FMap2.bindings m)
  ++ str "}".
Ltac2 print_set2' (pr_ab : 'a * 'b -> message) :
  ('a, 'b) FSet2.t -> message := 
  fun m => 
  str "{" ++ 
  prlist_with_sep pr_semicolon pr_ab (FSet2.elements m)
  ++ str "}".
Ltac2 print_set2 (pr_a : 'a -> message) (pr_b : 'b -> message) : 
  ('a, 'b) FSet2.t -> message := 
  print_set2' (fun (a, b) => 
    pr_a a ++ pr_comma() ++ pr_b b
  ).
Ltac2 print_typedvar : TypedVar -> message :=
  fun (ty, var) => surround (str var ++ spc() ++ pr_colon() ++ str ty).


let telist := [
    ((!∑ b : B; @f _[a : A, b : B]^[c : C], [("A", "a")], [("C","c")]),
     (!∑ a : A, a' : A, d' : D, b' : B; @f _[a' : A, b' : B]^[c : C] * @g _[d : D]^[a : A], [], [("C","c")]));
     ((!∑ a : A, b : B, c : C; @f _[a : A, b : B]^[c : C], [], []),
     (!∑ b : B, c : C, a : A; @f _[a : A, b : B]^[c : C] * @g _[]^[], [], []));
    ((!∑ a : A, b : B, c : C; @f _[a : A, b : B]^[c : C] * @g _[]^[c : C], [], []),
     (!∑ b : B, c : C, a : A; @g _[]^[] * @f _[a : A, b : B]^[c : C] * @g _[]^[c : C], [], []))
  ] in 
let ((te1, in1, out1), (te2, in2, out2)) := (List.nth telist 2) in 
let (g, svmap, semap) := tensor_list_to_hypergraph te1 in1 out1 in 
let (h, tvmap, temap) := tensor_list_to_hypergraph te2 in2 out2 in 
print (pr_tensorlist te1 ++ spc() ++ str "==>" ++ spc() ++ Graph.print_nice g);
print (pr_tensorlist te2 ++ spc() ++ str "==>" ++ spc() ++ Graph.print_nice h);
let m := List.hd (Match.seq_to_list (Match.match_graph g h)) in
print (Match.print_nice m);
print (str "Source data:" ++ brk 2 2 ++ print_map2 str str int svmap 
  ++ pr_comma() ++ print_map int int semap);
print (str "Target data:" ++ brk 2 2 ++ print_map2 str str int tvmap 
  ++ pr_comma() ++ print_map int int temap);
print (str "Match data:" ++ brk 2 2 ++ 
  print_map int int (Match.vertex_map m)
  ++ pr_comma() ++ print_map int int (Match.edge_map m));
print (str "Match images:" ++ brk 2 2 ++ 
  print_set int (Match.vertex_image m)
  ++ pr_comma() ++ print_set int (Match.edge_image m));

let tlm := tensorlist_match_of_graph_match te1 svmap te2 tvmap temap m in 
if tensorlist_match_correct tlm then 
  print (pr_tensorlistmatch tlm)
else
  print (str "ERROR: incorrect match:" ++ spc() ++ pr_tensorlistmatch tlm).


  let ((source : TensorList),
  (source_varmap : (TypeIdx, VarIdx, int) FMap2.t),
  (* (source_edgemap : (int, int) FMap.t) *)
  
  (target : TensorList),
  (target_varmap : (TypeIdx, VarIdx, int) FMap2.t),
  (target_edgemap : (int, int) FMap.t),

  (m : Match.t)) := (te1, svmap, te2, tvmap, temap, m) in
  (* : TensorListMatch :=   *)
(* Suppose we are trying to match a smaller expression in a larger expression, 
  to which end we have converted these to graphs (the smaller and larger graph, 
  respectively) and found a match. To convert back to a match of expressions,
  the outline of the procedure is as such: 
  1. We have the sets of vertices and edges of the larger graph that are
    used in the match (given by [Match.vertex_image] and [Match.edge_image]),
    but we need to look at only the vertices of the larger graph which are 
    matched against _internal_ vertices of the smaller graph.
  2. The context of the match, i.e. the components of the larger _expression_
    which are _not_ matched against, are the sums / abstract tensors of the
    larger expression which, when passed to the graph, do _not_ end up in the
    above set of matched vertices / edges, respectively. 
  3. We need to relabel the (bound) vertices of the target expression to
    match the free variables of the source expression, where applicable
  -------4. Finally, we need to establish the mapping between boundary vertices to 
    relabel the source.-------- NOTE: This is currently not done, because I believe
    this is a bug in the matching.
    TODO: I'm not sure if boundary vertices should really be allowed to match 
    against boundary vertices of different value or not — need to think about 
    it at least, but seems wrong. If not, this last step should always be
    extraneous. *)

  (* Edges _not_ in the context are all edges matched with *)
  let used_target_edges := Match.edge_image m in 
  (* Vertices _not_ in the context are all vertices matched 
    to _internal_ vertices of the source graph *)
  let used_target_vertices := FSet.of_list FSet.Tags.int_tag
    (List.map_filter (fun (source_vtx, target_vtx) => 
      if Bool.neg (Graph.is_boundary (Match.domain m) source_vtx) then 
        Some target_vtx
      else 
        None) (FMap.bindings (Match.vertex_map m))) in 
  
  let sum_ctx := List.map_filter 
    (fun (ty, var) => 
      (* Test if [(ty, var)] corresponds to a vertex which is used *)
      if Option.map_default (fun vtx => FSet.mem vtx used_target_vertices)
        false (FMap2.find_opt ty var target_varmap) then 
        None
      else
        (* Include in sum context if (actually, iff) unused *)
        Some (ty, var)) (target.(sums)) in 

  let abs_ctx := List.map_filter 
    (fun (idx, abs_data) => 
      (* Test if the edge at index [idx] is used *)
      if Option.map_default (fun e => FSet.mem e used_target_edges)
        false (FMap.find_opt idx target_edgemap) then 
        None
      else 
        Some abs_data)
    (List.enumerate (target.(abstracts))) in 
  
(*   let tlm := {
    source := source;
    target := target;
    sum_context := sum_ctx;
    abstract_context := abs_ctx
  } in

(if tensorlist_match_correct tlm then 
  print (str "Correct non-relabeled match:" ++ spc() ++ pr_tensorlistmatch tlm)
else
  print (str "ERROR: incorrect non-relabeled match:" ++ spc() ++ pr_tensorlistmatch tlm));
 *)  

  (* let pr_typedvar := (fun (ty, var) => surround (str var ++ spc() ++ pr_colon() ++ str ty)) in 
  print (print_map2 string string pr_typedvar (tensorlist_register_set source));
  print (print_set2' pr_typedvar (tensorlist_bound_set source));
  print (print_set2' pr_typedvar (tensorlist_free_set source)). *)

  (* The map from free variables of the source to their images in the target *)
  let source_free_map :=
    FMap2.remove_none (FMap2.of_map_set string_tag string_tag (fun ty var => 
    Option.bind (FMap2.find_opt ty var source_varmap) (fun sidx => 
    Option.bind (FMap.find_opt sidx (Match.vertex_map m)) (fun tidx => 
    FMap.find_opt tidx (FMap2.unique_inverse FSet.Tags.int_tag target_varmap)
    ))) 
     (tensorlist_free_set source)) in 
  
  (* let pr_typedvar := (fun (ty, var) => surround (str var ++ spc() ++ pr_colon() ++ str ty)) in 

  print (str "source_free_map" ++ pr_colon() ++ print_map2 str str pr_typedvar source_free_map). *)

  (* The set of _changed_ free variables under this transformation *)
  let source_changed_frees :=
    FSet2.filter (fun ty var => Bool.neg (
      Option.equal equal_typedvar 
        (FMap2.find_opt ty var source_free_map) (Some (ty, var)))) 
        (FMap2.domain source_free_map) in
  
  print (print_set2' print_typedvar source_changed_frees);
  
  let source_free_map' := FMap2.restrict_domain source_changed_frees source_free_map in 

  print (print_map2 str str print_typedvar source_free_map');

  (* Function relabeling the target *)
  let relabel_fn (ty, var) :=
    Option.default (ty, var) 
      (FMap2.get_unique_inverse equal_typedvar source_free_map' (ty, var)) in 
  
  let relabeled_ctx :=
    relabel_tensorlist 
      (FSet2.union (tensorlist_bound_set source) source_changed_frees)
      relabel_fn {sums := sum_ctx; abstracts := abs_ctx} in 

let tlm := {
    source := source;
    target := target;
    sum_context := relabeled_ctx.(sums);
    abstract_context := relabeled_ctx.(abstracts);
  } in

if tensorlist_match_correct tlm then 
  print (pr_tensorlistmatch tlm)
else
  print (str "ERROR: incorrect match:" ++ spc() ++ pr_tensorlistmatch tlm).



(* print_set *)

let telist := [
    ((!∑ a : A, b : B, c : C; @f _[a : A, b : B]^[c : C]),
     (!∑ b : B, c : C, a : A; @f _[a : A, b : B]^[c : C] * @g _[]^[]));
    ((!∑ a : A, b : B, c : C; @f _[a : A, b : B]^[c : C] * @g _[]^[c : C]),
     (!∑ b : B, c : C, a : A; @g _[]^[] * @f _[a : A, b : B]^[c : C]))
  ] in 
let (te1, te2) := (List.nth telist 0) in 
let (g, svmap, semap) := tensor_list_to_hypergraph te1 [] [] in 
let (h, tvmap, temap) := tensor_list_to_hypergraph te2 [] [] in 
print (pr_tensorlist te1 ++ spc() ++ str "==>" ++ spc() ++ Graph.print_nice g);
print (pr_tensorlist te2 ++ spc() ++ str "==>" ++ spc() ++ Graph.print_nice h);
let m := List.hd (Match.match_graph g h) in
print (Match.print_nice_full m).











  



*)