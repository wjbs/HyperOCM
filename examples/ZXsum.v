Require Import ComplexSum.
Require Import QuantumLib.Complex.
Require Vector.
Import Vector.VectorNotations.
Require Import Setoid.
Require Import Relation_Definitions.
Require Import Classes.Morphisms.
Require Import Btauto.

(* Part 2 defines spiders and builds up to a proof of the general spider fusion rule. *)

(* Helper function for spider definition: returns true when all the booleans in the given
   vector are equal to "b" *)
Fixpoint allb {n: nat} (b : bool) (bs : Vector.t bool n) : bool :=
    match bs with
    | [] => true
    | b' :: bs' => (eqb b b') && allb b bs'
    end.

Lemma allb_single (b c: bool) : allb b [c] = eqb b c.
Proof.
    simpl.
    rewrite andb_comm.
    reflexivity.
Qed.

Lemma allb_append {n m: nat} (b : bool) (bs1 : Vector.t bool n) (bs2 : Vector.t bool m) :
    allb b (bs1 ++ bs2) = allb b bs1 && allb b bs2.
Proof.
    induction bs1.
    - reflexivity.
    - simpl. rewrite IHbs1. rewrite andb_assoc. reflexivity.
Qed.

(* A single Z spider, with the given phase on a register of qubit wires. Note that if "bs" is
   empty, then "allb false bs" and "allb true bs" both evaluate to true. This gives the correct
   definition for a 0-legged spider *)
Definition zsp {n: nat} (phase: R) (bs : Vector.t bool n) : C :=
    (if allb false bs then 1 else 0) +
    (if allb true bs then Cexp phase else 0).

Lemma zsp_allb {n m: nat} (phase: R) (bs: Vector.t bool n) (cs: Vector.t bool m) :
    (allb false bs) = (allb false cs) -> (allb true bs) = (allb true cs) -> zsp phase bs = zsp phase cs.
    intros Hf Ht.
    unfold zsp.
    rewrite Hf.
    rewrite Ht.
    reflexivity.
Qed.

(* tactic closes goals of the form "zsp p bs0 = zsp p bs1", where "bs0" and "bs1" are equal
   up to cons/append rules, repeated elements, and associativity/commutativity. *)
Ltac squash_spiders :=
  repeat progress (
    intros;
    try apply csum_ext;
    try apply (f_equal2 Cmult));
  apply zsp_allb;
  simpl;
  repeat rewrite allb_append;
  repeat rewrite allb_single;
  simpl;
  btauto.

(* convenience tactic for explicitly giving a replacement for spiders on the LHS
   of the current goal *)
Ltac replace_spiders t :=
  match goal with
    | [ |- ?lhs = _ ] => replace lhs with t by squash_spiders
  end.

(* summing over one leg of a spider removes it *)
Lemma sum_spider1 {n: nat} (p: R) (bs : Vector.t bool n) :
    ∑ c , zsp p (c :: bs) = zsp p bs.
Proof.
    unfold zsp.
    rewrite csum_bool_def.
    simpl.
    case (allb true bs);
    case (allb false bs);
    ring.
Qed.

(* summing over many legs of a spider removes them all *)
Lemma sum_spider {n m: nat} (p: R) (bs : Vector.t bool n):
    ∑ cs : m , zsp p (cs ++ bs) = zsp p (bs).
Proof.
    induction m.
    - easy.
    - simpl.
      rewrite csum_vec_succ.
      setoid_rewrite csum_vec_comm1.
      setoid_rewrite sum_spider1.
      assumption.
Qed.

(* zero or more self-loops can be removed *)
Theorem spider_loop {n m: nat} (p: R) (bs : Vector.t bool n) :
    ∑ cs : m , zsp p (cs ++ cs ++ bs) = zsp p bs.
Proof.
    replace_spiders (∑ cs : m , zsp p (cs ++ bs)).
    rewrite sum_spider.
    reflexivity.
Qed.

(* spider fusion where a single leg connects the spiders *)
Lemma spider1 {n m: nat} (p1 p2: R) (bs1 : Vector.t bool n) (bs2 : Vector.t bool m) :
    ∑ c , zsp p1 (c :: bs1) * zsp p2 (c :: bs2) =
    zsp (p1 + p2) (bs1 ++ bs2).
Proof.
    unfold zsp.
    rewrite csum_bool_def.
    repeat rewrite allb_append.
    simpl.
    case (allb true bs1);
    case (allb false bs1);
    case (allb true bs2);
    case (allb false bs2);
    simpl;
    autorewrite with Cexp_db;
    ring.
Qed.

(* spider fusion where many legs connect the spiders

The proof works by first fusing on a single leg, then removing self-loops. Up to leg re-arranging,
the main parts of this proof are applications of "spider1" and "spider_loop". *)
Theorem spider {n m k: nat} (p1 p2: R) (bs1 : Vector.t bool n) (bs2 : Vector.t bool m) :
    ∑ cs : k+1 , zsp p1 (cs ++ bs1) * zsp p2 (cs ++ bs2) =
    zsp (p1 + p2) (bs1 ++ bs2).
Proof.
    split_sums.
    replace_spiders (∑ bs0 : k, ∑ b, zsp p1 (b :: bs0 ++ bs1) * zsp p2 (b :: bs0 ++ bs2)).
    setoid_rewrite spider1.
    replace_spiders (∑ bs0 : k, zsp (p1 + p2) (bs0 ++ bs0 ++ bs1 ++ bs2)).
    setoid_rewrite spider_loop.
    reflexivity.
Qed.




(* FIXME: Move *)

Fixpoint vseq (start : nat) (len : nat) : Vector.t nat len :=
  match len with 
  | 0 => []
  | S l' => start :: vseq (S start) l'
  end. 

Require QuantumLib.Quantum QuantumLib.Modulus.

Definition nat_to_bits (len : nat) : nat -> Vector.t bool len :=
  fun n => Vector.map (Nat.testbit n) (vseq 0 len). 

Require Import QuantumLib.Bits.


Definition bits_to_nat {len} (v : Vector.t bool len) :=
  funbool_to_nat len (fun k => 
    match lt_dec k len with 
    | left H => Vector.nth_order (Vector.rev v) H
    | right _ => false end).


Open Scope nat_scope.

Lemma to_list_vseq start len : 
  Vector.to_list (vseq start len) = seq start len.
Proof.
  revert start;
  induction len; intros start; [reflexivity|].
  simpl.
  rewrite <- IHlen.
  reflexivity.
Qed.


Lemma nat_to_bits_to_list (len : nat) n : n < 2 ^ len -> 
  Vector.to_list (nat_to_bits len n) = nat_to_binlist len n.
Proof.
  intros Hn.
  unfold nat_to_bits.
  rewrite Vector.to_list_map, to_list_vseq.
  apply nth_ext with (d:= false) (d':=false).
  - rewrite length_map, length_seq.
    rewrite nat_to_binlist_length; easy.
  - intros k Hk.
    rewrite map_nth_small with (dnew := 0) by 
      (now rewrite length_map in Hk).
    rewrite length_map, length_seq in Hk.
    rewrite seq_nth by auto.
    rewrite nth_nat_to_binlist.
    reflexivity.
Qed.

Require stdpp.fin.
Require stdpp.vector.
Import Modulus.


Lemma nth_nat_to_bits_gen start len n p : 
  (Vector.map (Nat.testbit n) (vseq start len)) [@ p ] = 
  Nat.testbit (n / 2 ^ start) (fin.fin_to_nat p).
Proof.
  revert start.
  induction p; intros start.
  - simpl.
    rewrite Nat.testbit_odd.
    rewrite Nat.shiftr_div_pow2.
    reflexivity.
  - cbn.
    rewrite IHp.
    rewrite Nat.div2_div, Nat.Div0.div_div.
    rewrite Nat.mul_comm.
    reflexivity.
Qed.

Lemma nth_nat_to_bits len n p : 
  (nat_to_bits len n) [@ p ] = 
  Nat.testbit n (fin.fin_to_nat p).
Proof.
  unfold nat_to_bits.
  rewrite nth_nat_to_bits_gen.
  rewrite Nat.div_1_r.
  reflexivity.
Qed.

Lemma nat_to_bits_eq_of_mod len n : 
  nat_to_bits len n = nat_to_bits len (n mod 2 ^ len).
Proof.
  apply Vector.eq_nth_iff.
  intros p _ <-.
  rewrite 2!nth_nat_to_bits.
  rewrite testbit_mod_pow2.
  pose proof (fin.fin_to_nat_lt p).
  bdestruct_one; [reflexivity|lia].
Qed.
  

Lemma nat_to_bits_succ len n :
  nat_to_bits (S len) n =
  (Nat.odd n :: nat_to_bits len (n / 2))%vector.
Proof.
  apply Vector.eq_nth_iff.
  intros p _ <-.
  rewrite nth_nat_to_bits.
  induction p using fin.fin_S_inv; [reflexivity|].
  cbn -[Nat.div].
  rewrite Nat.div2_div.
  rewrite nth_nat_to_bits.
  reflexivity.
Qed.

Lemma nat_to_bits_plus l1 l2 n :
  nat_to_bits (l1 + l2) n =
  (nat_to_bits l1 n ++ nat_to_bits l2 (n / (2 ^ l1)))%vector.
Proof.
  revert n;
  induction l1; intros n; [now rewrite Nat.div_1_r|].
  cbn [Nat.add].
  rewrite nat_to_bits_succ by assumption.
  rewrite nat_to_bits_succ.
  cbn [Vector.append].
  f_equal.
  rewrite IHl1.
  rewrite Nat.Div0.div_div.
  reflexivity.
Qed.





Lemma nat_to_bits_to_nat (len : nat) n : 
  n < 2 ^ len -> 
  bits_to_nat (nat_to_bits len n) = n.
Proof.
  intros Hn.
  apply Nat.bits_inj.
  unfold bits_to_nat.
  intros k.
  rewrite testbit_funbool_to_nat.
  bdestruct_one.
  2: {
    replace n with (n mod (2 ^ len)) by 
      now rewrite Nat.mod_small by easy.
    rewrite Nat.mod_pow2_bits_high; easy.
  }
  destruct (lt_dec (len - S k) len); [|lia].
  rewrite Vector.to_list_nth_order with (d:=false).
  rewrite Vector.to_list_rev, rev_nth
    by (rewrite Vector.length_to_list; easy).
  rewrite Vector.length_to_list.
  rewrite sub_S_sub_S by easy.
  rewrite nat_to_bits_to_list by easy.
  rewrite nth_nat_to_binlist.
  reflexivity.
Qed.

Lemma nat_to_bits_inj (len : nat) n m : 
  n < 2 ^ len -> m < 2 ^ len -> 
  nat_to_bits len n = nat_to_bits len m <-> n = m.
Proof.
  intros Hn Hm.
  split; [|now intros ->].
  intros Hnm%(f_equal bits_to_nat).
  now rewrite 2!nat_to_bits_to_nat in Hnm by auto.
Qed.

Lemma bits_to_nat_to_bits {len} (v : Vector.t bool len) : 
  nat_to_bits len (bits_to_nat v) = v.
Proof.
  apply Vector.to_list_inj.
  apply nth_ext with (d:=false) (d':=false);
  [now rewrite 2!Vector.length_to_list|].
  rewrite Vector.length_to_list.
  intros k Hk.
  rewrite nat_to_bits_to_list by apply funbool_to_nat_bound.
  rewrite nth_nat_to_binlist.
  unfold bits_to_nat.
  rewrite testbit_funbool_to_nat.
  bdestruct_one; [|lia].
  destruct (lt_dec (len - S k) len); [|lia].
  rewrite Vector.to_list_nth_order with (d:=false).
  rewrite Vector.to_list_rev, rev_nth
    by (rewrite Vector.length_to_list; easy).
  rewrite Vector.length_to_list.
  rewrite sub_S_sub_S by easy.
  reflexivity.
Qed.



(* TODO: Replace with type-list based things *)
Definition AbsTensor (n m : nat) :=
  Vector.t bool n -> Vector.t bool m -> C.

Definition stack_tensor {n0 m0 n1 m1} 
  (t0 : AbsTensor n0 m0) (t1 : AbsTensor n1 m1) : 
    AbsTensor (n0 + n1) (m0 + m1) :=
  fun i j => 
  let (i0, i1) := Vector.splitat n0 i in 
  let (j0, j1) := Vector.splitat m0 j in 
  (t0 i0 j0 * t1 i1 j1)%C.

Definition compose_tensor {n m o} 
  (t0 : AbsTensor n m) (t1 : AbsTensor m o) : 
    AbsTensor n o :=
  fun i k => ∑ j : m, (t0 i j * t1 j k)%C.

Definition id_tensor n : AbsTensor n n :=
  fun i j => 
  if Vector.eqb bool Bool.eqb i j then C1 else C0.

Definition swap_tensor : AbsTensor 2 2 :=
  fun i j => 
  let (i1, i0) := (Vector.hd i, Vector.hd (Vector.tl i)) in
  let (j1, j0) := (Vector.hd j, Vector.hd (Vector.tl j)) in
  if Bool.eqb i0 j1 && Bool.eqb i1 j0 then C1 else C0.

Definition H_tensor : AbsTensor 1 1 :=
  fun i j => 
  let i := Vector.hd i in 
  let j := Vector.hd j in 
  Cdiv (match i, j with 
  | true, true => -C1
  | _, _ => C1
  end) (sqrt 2).

Fixpoint stack_tensors_1 n (t : AbsTensor 1 1) : AbsTensor n n :=
  match n with 
  | 0 => id_tensor 0
  | S n' => stack_tensor t (stack_tensors_1 n' t)
  end.

Definition Z_tensor n m α : AbsTensor n m :=
  fun i j => zsp α (i ++ j)%vector.

Definition X_tensor n m α : AbsTensor n m :=
  compose_tensor (compose_tensor 
    (stack_tensors_1 n H_tensor)
    (Z_tensor n m α))
    (stack_tensors_1 m H_tensor).

Definition cup_tensor : AbsTensor 0 2 :=
  fun i j => 
  let (j0, j1) := (Vector.hd j, Vector.hd (Vector.tl j)) in 
  if Bool.eqb j0 j1 then C1 else C0.

Definition cap_tensor : AbsTensor 2 0 :=
  fun i j => 
  let (i0, i1) := (Vector.hd i, Vector.hd (Vector.tl i)) in 
  if Bool.eqb i0 i1 then C1 else C0.

Definition matrix_of_tensor {n m : nat} (t : AbsTensor n m) : 
  Matrix.Matrix (2^m) (2^n) :=
  Matrix.make_WF (fun i j => 
    t (Vector.rev (nat_to_bits n j)) (Vector.rev (nat_to_bits m i))).

Definition tensor_of_matrix {n m : nat} (A : Matrix.Matrix (2^m) (2^n)) : 
  AbsTensor n m :=
  fun i j => A (bits_to_nat (Vector.rev j)) (bits_to_nat (Vector.rev i)).

Lemma WF_matrix_of_tensor {n m} (t : AbsTensor n m) : 
  WF_Matrix (matrix_of_tensor t).
Proof. apply WF_make_WF. Qed.

#[export] Hint Resolve WF_matrix_of_tensor : wf_db.

Add Parametric Morphism {n m} : (@tensor_of_matrix n m) with signature
  mat_equiv ==> eq as tensor_of_matrix_eq_of_mat_equiv.
Proof.
  intros A B HAB.
  unfold tensor_of_matrix.
  prep_matrix_equality.
  apply HAB; apply funbool_to_nat_bound.
Qed.

Lemma csum_vec_eq_bigsum {n} f : 
  ∑ v : n, f v = 
  Σ (fun i => f (nat_to_bits n i)) (2 ^ n).
Proof.
  induction n.
  - symmetry; apply Cplus_0_l.
  - rewrite csum_vec_succ, csum_bool_def.
    rewrite 2!IHn.
    etransitivity; [symmetry; refine (big_sum_plus (G:=C) _ _ _)|].
    change (2 ^ (S n)) with (2 * 2 ^ n).
    rewrite big_sum_product_div_mod_split.
    apply big_sum_eq_bounded.
    intros k Hk.
    simpl.
    rewrite Cplus_0_l.
    rewrite 2!nat_to_bits_succ.
    rewrite Nat.odd_mul, andb_false_r.
    rewrite Nat.odd_succ, Nat.even_mul, orb_true_r.
    rewrite Nat.div_mul by easy.
    replace (S (k * 2) / 2) with ((k * 2 + 1) / 2) by (f_equal; lia).
    rewrite Nat.div_add_l by easy.
    rewrite Nat.add_0_r.
    reflexivity.
Qed.

Lemma cast_refl {A n} (v : Vector.t A n) H :
  Vector.cast v H = v.
Proof.
  rewrite (Peano_dec.UIP_nat _ _ H eq_refl).
  clear H.
  induction v; [reflexivity|].
  simpl.
  congruence.
Qed.

Lemma to_list_cast {A n m} (v : Vector.t A m) (H : m = n) : 
  Vector.to_list (Vector.cast v H) = Vector.to_list v.
Proof.
  subst.
  rewrite cast_refl.
  reflexivity.
Qed.

Lemma rev_cast {A n m} (v : Vector.t A m) (H : m = n) : 
  Vector.rev (Vector.cast v H) = Vector.cast (Vector.rev v) H.
Proof.
  subst.
  now rewrite 2!cast_refl.
Qed.

Lemma rev_append {A n m} (v : Vector.t A m) (u : Vector.t A n) :  
  Vector.rev (v ++ u)%vector = 
  Vector.cast (Vector.rev u ++ Vector.rev v)%vector (Nat.add_comm _ _).
Proof.
  apply Vector.to_list_inj.
  rewrite to_list_cast, Vector.to_list_append, 
    3!Vector.to_list_rev, Vector.to_list_append.
  rewrite rev_app_distr.
  reflexivity.
Qed.

Lemma cast_nat_to_bits {n m i} (H : m = n) : 
  Vector.cast (nat_to_bits m i) H = nat_to_bits n i.
Proof.
  subst.
  now rewrite cast_refl.
Qed.

Lemma cast_cast {A n m o} (v : Vector.t A o) (H : o = m) (H' : m = n) : 
  Vector.cast (Vector.cast v H) H' = Vector.cast v (eq_trans H H').
Proof.
  subst.
  now rewrite 3!cast_refl.
Qed.

Lemma csum_cast {n m f} (H : m = n) : 
  ∑ v : n, f v = 
  ∑ v : m, f (Vector.cast v H).
Proof.
  subst.
  apply csum_ext.
  intros v.
  f_equal.
  clear f.
  induction v; [reflexivity|].
  simpl.
  congruence.
Qed.

Lemma csum_vec_0 f : 
  ∑ v : 0, f v = f []%vector.
Proof.
  reflexivity.
Qed.

Lemma csum_vec_app {n m} f : 
  ∑ v : n + m, f v = 
  ∑ v : n, ∑ u : m, f (v ++ u)%vector.
Proof.
  induction n; [reflexivity|].
  change (S n + m) with (S (n + m)).
  rewrite 2!csum_vec_succ.
  setoid_rewrite IHn.
  reflexivity.
Qed.

Lemma csum_vec_comm {n m} f :
  (∑ v : n, ∑ u : m, f v u) = 
  ∑ u : m, ∑ v : n, f v u.
Proof.
  induction n; [reflexivity|].
  rewrite csum_vec_succ.
  setoid_rewrite IHn.
  rewrite csum_vec_comm1.
  setoid_rewrite csum_vec_succ.
  reflexivity.
Qed.

Lemma csum_vec_1 f : 
  ∑ v : 1, f v = 
  ∑ v, f [v]%vector.
Proof.
  reflexivity.
Qed.

Lemma csum_vec_rev {n} f : 
  ∑ v : n, f (Vector.rev v) = 
  ∑ v : n, f v.
Proof.
  induction n.
  - rewrite 2!csum_vec_eq_bigsum.
    cbn.
    rewrite Vector.rev_nil.
    reflexivity.
  - rewrite csum_vec_succ.
    rewrite (csum_cast (Nat.add_comm n 1 : n + 1 = S n)).
    rewrite csum_vec_app.
    rewrite csum_vec_comm.
    rewrite csum_vec_1.
    setoid_rewrite <- IHn at 1.
    apply csum_ext; intros b.
    apply csum_ext; intros v.
    f_equal.
    apply Vector.to_list_inj.
    rewrite to_list_cast, Vector.to_list_append,
      Vector.to_list_rev, 2!Vector.to_list_cons, 
      Vector.to_list_rev, Vector.to_list_nil.
    simpl.
    rewrite rev_involutive.
    reflexivity.
Qed.

Lemma matrix_of_tensor_of_matrix {n m} (A : Matrix (2^n) (2^m)) : 
  matrix_of_tensor (tensor_of_matrix A) ≡ A.
Proof.
  unfold matrix_of_tensor, tensor_of_matrix.
  rewrite make_WF_equiv.
  intros i j Hi Hj.
  rewrite 2!Vector.rev_rev.
  now rewrite 2!nat_to_bits_to_nat by auto.
Qed.

Lemma tensor_of_matrix_of_tensor {n m} (t : AbsTensor n m) : 
  tensor_of_matrix (matrix_of_tensor t) = t.
Proof.
  unfold matrix_of_tensor, tensor_of_matrix.
  prep_matrix_equality.
  rewrite make_WF_equiv by apply funbool_to_nat_bound.
  now rewrite 2!bits_to_nat_to_bits, 2!Vector.rev_rev.
Qed.

Lemma tensor_of_matrix_inj {n m} (A B : Matrix (2^m) (2^n)) : 
  tensor_of_matrix A = tensor_of_matrix B -> 
  A ≡ B.
Proof.
  intros HAB%(f_equal matrix_of_tensor).
  rewrite <- matrix_of_tensor_of_matrix.
  rewrite HAB.
  rewrite matrix_of_tensor_of_matrix.
  reflexivity.
Qed.

Lemma matrix_of_tensor_inj {n m} (t s : AbsTensor n m) : 
  matrix_of_tensor t ≡ matrix_of_tensor s -> 
  t = s.
Proof.
  intros HAB.
  rewrite <- tensor_of_matrix_of_tensor.
  rewrite <- HAB.
  rewrite tensor_of_matrix_of_tensor.
  reflexivity.
Qed.

Lemma matrix_of_tensor_compose {n m o} (t : AbsTensor n m) (s : AbsTensor m o) : 
  matrix_of_tensor (compose_tensor t s) =
  matrix_of_tensor s × matrix_of_tensor t.
Proof.
  prep_matrix_equivalence.
  intros i k Hi Hk.
  unfold Mmult, matrix_of_tensor.
  unfold make_WF.
  bdestruct_one; [|lia].
  bdestruct_one; [|lia].
  simpl.
  unfold compose_tensor.
  rewrite <- csum_vec_rev.
  rewrite csum_vec_eq_bigsum.
  apply big_sum_eq_bounded.
  intros j Hj.
  bdestruct_one; [|lia].
  simpl.
  apply Cmult_comm.
Qed.

Lemma matrix_of_tensor_stack {n0 m0 n1 m1} 
  (t : AbsTensor n0 m0) (s : AbsTensor n1 m1) : 
  matrix_of_tensor (stack_tensor t s) =
  matrix_of_tensor t ⊗ matrix_of_tensor s.
Proof.
  prep_matrix_equivalence.
  intros i k Hi Hk.
  unfold stack_tensor, matrix_of_tensor, kron.
  rewrite 3!make_WF_equiv by show_moddy_lt.
  rewrite <- (cast_nat_to_bits (Nat.add_comm n1 n0)), 
    <- (cast_nat_to_bits (Nat.add_comm m1 m0)).
  rewrite 2!rev_cast.
  rewrite 2!nat_to_bits_plus.
  rewrite 2!rev_append.
  rewrite 2!cast_cast, 2!cast_refl.
  rewrite 2!Vector.splitat_append.
  f_equal.
  f_equal; f_equal; apply nat_to_bits_eq_of_mod.
Qed.

(* FIXME: Move *)
Lemma rev_inj {A n} (v u : Vector.t A n) : 
  Vector.rev v = Vector.rev u <-> v = u.
Proof.
  split; [|now intros ->].
  intros Heq%(f_equal Vector.rev).
  rewrite 2!Vector.rev_rev in Heq.
  apply Heq.
Qed.


Lemma matrix_of_tensor_id n : 
  matrix_of_tensor (id_tensor n) = I (2 ^ n).
Proof.
  prep_matrix_equivalence.
  intros i j Hi Hj.
  unfold matrix_of_tensor, id_tensor.
  rewrite make_WF_equiv by easy.
  apply f_equal_if; [|easy..].
  replace_bool_lia (i <? 2 ^ n) true.
  rewrite andb_true_r.
  apply Bool.eq_iff_eq_true.
  rewrite Nat.eqb_eq.
  rewrite Vector.eqb_eq by (apply Bool.eqb_true_iff).
  rewrite rev_inj.
  rewrite nat_to_bits_inj by easy.
  easy.
Qed.

Import Quantum. 

Definition plus_n_O' : forall n, n = (n + 0)%nat :=
  let fix go n : n = (n + 0)%nat :=
  match n with 
  | 0 => eq_refl
  | S n' => f_equal S (go n')
  end in 
  go.

Definition plus_n_S' : forall n, S n = (n + 1)%nat :=
  let fix go n : S n = (n + 1)%nat :=
  match n with 
  | 0 => eq_refl
  | S n' => f_equal S (go n')
  end in 
  go.

Definition rev' {A n} (v : Vector.t A n) : Vector.t A n :=
  let fix go {n} v :=
  match v with 
  | []%vector => []%vector
  | (a :: v)%vector => 
    eq_rect_r _ (go v ++ [a]%vector)%vector (plus_n_S' _)
  end in 
  go v.

Lemma cast_eq_eq_rect {A n m} (v : Vector.t A m) (H : m = n) : 
  Vector.cast v H = eq_rect _ (Vector.t A) v _ H.
Proof.
  subst.
  rewrite cast_refl.
  reflexivity.
Qed.


Lemma rev_eq_rev' {A n} (v : Vector.t A n) :
  Vector.rev v = rev' v.
Proof.
  induction v.
  - rewrite Vector.rev_nil.
    reflexivity.
  - rewrite (ZXsum.rev_append [h]%vector v : Vector.rev (h :: v)%vector = _).
    rewrite cast_eq_eq_rect.
    simpl.
    unfold eq_rect_r.
    f_equal; [|apply Peano_dec.UIP_nat].
    rewrite Vector.rev_cons, Vector.rev_nil.
    simpl.
    rewrite IHv.
    reflexivity.
Qed.

Lemma matrix_of_tensor_to_compute {n m} (t : AbsTensor n m) : 
  matrix_of_tensor t ≡
  fun i j => t (rev' (nat_to_bits n j)) (rev' (nat_to_bits m i)).
Proof.
  unfold matrix_of_tensor.
  rewrite make_WF_equiv.
  intros i j _ _.
  rewrite 2!rev_eq_rev'.
  reflexivity.
Qed.


Lemma matrix_of_tensor_swap : 
  matrix_of_tensor swap_tensor = swap.
Proof.
  prep_matrix_equivalence.
  rewrite matrix_of_tensor_to_compute.
  by_cell; reflexivity.
Qed.

Lemma matrix_of_tensor_cap : 
  matrix_of_tensor cap_tensor = list2D_to_matrix [[C1; C0; C0; C1]].
Proof.
  apply mat_equiv_eq;
    [auto_wf | apply show_WF_list2D_to_matrix; reflexivity |].
  rewrite matrix_of_tensor_to_compute.
  by_cell; reflexivity.
Qed.

Lemma matrix_of_tensor_cup : 
  matrix_of_tensor cup_tensor = list2D_to_matrix [[C1]; [C0]; [C0]; [C1]].
Proof.
  apply mat_equiv_eq;
    [auto_wf | apply show_WF_list2D_to_matrix; reflexivity |].
  rewrite matrix_of_tensor_to_compute.
  by_cell; reflexivity.
Qed.

Lemma matrix_of_tensor_H : 
  matrix_of_tensor H_tensor = hadamard.
Proof.
  prep_matrix_equivalence.
  rewrite matrix_of_tensor_to_compute.
  by_cell; [reflexivity..|].
  symmetry; apply Copp_mult_distr_l.
Qed.

Lemma matrix_of_stack_tensors_1 n (t : AbsTensor 1 1) : 
  matrix_of_tensor (stack_tensors_1 n t) = kron_n n (matrix_of_tensor t).
Proof.
  induction n; [apply matrix_of_tensor_id|].
  rewrite kron_n_assoc by auto_wf.
  cbn -[Nat.add].
  rewrite (@matrix_of_tensor_stack 1 1 n n).
  rewrite IHn.
  reflexivity.
Qed.



From VyZX Require Import CoreRules.

Lemma Z_semantics_alt n m α i j : 
  Z_semantics n m α i j = 
  (if (i =? 0) && (j =? 0) then C1 else C0) + 
  (if (i =? 2 ^ m - 1) && (j =? 2 ^ n - 1) then Cexp α else C0).
Proof.
  unfold Z_semantics.
  destruct i; [destruct j; [destruct n; [destruct m|]|]|].
  - reflexivity.
  - pose proof (pow_positive 2 m ltac:(easy)).
    cbn [Nat.pow].
    replace_bool_lia (0 =? 2 * 2 ^ m - 1) false.
    lca.
  - pose proof (pow_positive 2 n ltac:(easy)).
    cbn [Nat.pow].
    replace_bool_lia (0 =? 2 * 2 ^ n - 1) false.
    rewrite andb_false_r.
    lca.
  - rewrite andb_false_r, Cplus_0_l.
    reflexivity.
  - rewrite andb_false_l, Cplus_0_l.
    reflexivity.
Qed.

(* FIXME: Move *)
Lemma allb_iff_eq_const {n} (v : Vector.t bool n) b : 
  allb b v = true <-> v = Vector.const b n.
Proof.
  induction v.
  - simpl.
    split; reflexivity.
  - simpl.
    rewrite andb_true_iff.
    rewrite Bool.eqb_true_iff, IHv.
    split; [intros []; congruence|intros ?%Vector.cons_inj; easy].
Qed.

(* FIXME: Move *) 
Lemma rev_const {A n} (a : A) :
  Vector.rev (Vector.const a n) = Vector.const a n.
Proof.
  apply Vector.to_list_inj.
  rewrite Vector.to_list_rev, Vector.to_list_const.
  rewrite rev_repeat.
  reflexivity.
Qed.

Lemma allb_rev {n} (v : Vector.t bool n) b : 
  allb b (Vector.rev v) = allb b v.
Proof.
  apply Bool.eq_iff_eq_true.
  rewrite 2!allb_iff_eq_const.
  split.
  - intros H%(f_equal Vector.rev).
    rewrite Vector.rev_rev, rev_const in H.
    auto.
  - intros ->.
    rewrite rev_const.
    reflexivity.
Qed.  

Lemma allb_false_nat_to_bits n i : (i < 2 ^ n)%nat -> 
  allb false (nat_to_bits n i) = (i =? 0).
Proof.
  intros Hi.
  apply Bool.eq_iff_eq_true.
  rewrite Nat.eqb_eq.
  rewrite allb_iff_eq_const.
  split.
  - intros Heq.
    apply Nat.bits_inj.
    intros k.
    rewrite Nat.bits_0.
    bdestruct (k <? n).
    + assert (Hk : (k < n)%nat) by assumption.
      apply (f_equal (fun m => Vector.nth m (Fin.of_nat_lt Hk))) in Heq.
      rewrite nth_nat_to_bits in Heq.
      rewrite fin.fin_to_nat_to_fin in Heq.
      rewrite Vector.const_nth in Heq.
      rewrite Heq.
      reflexivity.
    + replace i with (i mod 2 ^ n) by (apply Nat.mod_small; auto).
      rewrite Nat.mod_pow2_bits_high by easy.
      reflexivity.
  - intros ->.
    apply Vector.eq_nth_iff.
    intros p _ <-.
    rewrite nth_nat_to_bits, Vector.const_nth.
    rewrite Nat.bits_0.
    reflexivity.
Qed.

(* FIXME: Move *)
Lemma testbit_pow_2_sub_1 n k : 
  Nat.testbit (2 ^ n - 1) k = (k <? n).
Proof.
  revert k.
  induction n.
  - apply Nat.bits_0.
  - intros [|k].
    + cbn -[Nat.pow].
      rewrite Nat.odd_sub by (apply pow_positive; lia).
      rewrite Nat.odd_pow by easy.
      reflexivity.
    + cbn [Nat.testbit].
      rewrite Nat.div2_div.
      change (?x = _) with (x = (k <? n)).
      rewrite <- IHn.
      f_equal.
      cbn [Nat.pow].
      rewrite Nat.mul_comm.
      rewrite div_sub by easy.
      rewrite Nat.sub_0_r.
      reflexivity.
Qed.


Lemma allb_true_nat_to_bits n i : (i < 2 ^ n)%nat -> 
  allb true (nat_to_bits n i) = (i =? 2 ^ n - 1).
Proof.
  intros Hi.
  apply Bool.eq_iff_eq_true.
  rewrite Nat.eqb_eq.
  rewrite allb_iff_eq_const.
  split.
  - intros Heq.
    apply (f_equal Vector.to_list) in Heq.
    rewrite nat_to_bits_to_list in Heq by easy.
    rewrite Vector.to_list_const in Heq.
    apply (f_equal binlist_to_nat) in Heq.
    rewrite nat_to_binlist_inverse in Heq.
    rewrite Heq.
    apply binlist_to_nat_true.
  - intros ->.
    apply Vector.eq_nth_iff.
    intros p _ <-.
    rewrite nth_nat_to_bits.
    rewrite testbit_pow_2_sub_1.
    rewrite Vector.const_nth.
    apply Nat.ltb_lt.
    apply fin.fin_to_nat_lt.
Qed.


Lemma matrix_of_Z_tensor n m α : 
  matrix_of_tensor (Z_tensor n m α) = 
  Z_semantics n m α.
Proof.
  prep_matrix_equivalence.
  unfold matrix_of_tensor, Z_tensor.
  rewrite make_WF_equiv.
  intros i j Hi Hj.
  unfold zsp.
  rewrite Z_semantics_alt.
  f_equal.
  - apply f_equal_if; [|reflexivity..].
    rewrite allb_append, 2!allb_rev.
    rewrite 2!allb_false_nat_to_bits by easy.
    apply andb_comm.
  - apply f_equal_if; [|reflexivity..].
    rewrite allb_append, 2!allb_rev.
    rewrite 2!allb_true_nat_to_bits by easy.
    apply andb_comm.
Qed.

Lemma matrix_of_X_tensor n m α : 
  matrix_of_tensor (X_tensor n m α) = 
  X_semantics n m α.
Proof.
  unfold X_tensor.
  rewrite 2!matrix_of_tensor_compose.
  rewrite 2!matrix_of_stack_tensors_1.
  rewrite matrix_of_Z_tensor.
  rewrite matrix_of_tensor_H.
  rewrite <- Mmult_assoc.
  reflexivity.
Qed.


Fixpoint tensor_of_ZX {n m} (zx : ZX n m) : AbsTensor n m :=
  match zx with
  | Empty => id_tensor 0
  | Cup => cup_tensor
  | Cap => cap_tensor
  | Swap => swap_tensor
  | Wire => id_tensor 1
  | Box => H_tensor
  | X n m α => X_tensor n m α
  | Z n m α => Z_tensor n m α
  | Stack zx0 zx1 => stack_tensor (tensor_of_ZX zx0) (tensor_of_ZX zx1)
  | Compose zx0 zx1 => compose_tensor (tensor_of_ZX zx0) (tensor_of_ZX zx1)
  end.

Lemma matrix_of_tensor_of_ZX {n m} (zx : ZX n m) : 
  matrix_of_tensor (tensor_of_ZX zx) = ZX_semantics zx.
Proof.
  induction zx.
  - apply matrix_of_tensor_id.
  - apply matrix_of_tensor_cup.
  - apply matrix_of_tensor_cap.
  - apply matrix_of_tensor_swap.
  - apply matrix_of_tensor_id.
  - apply matrix_of_tensor_H.
  - apply matrix_of_X_tensor.
  - apply matrix_of_Z_tensor.
  - cbn [tensor_of_ZX ZX_semantics].
    rewrite matrix_of_tensor_stack.
    congruence.
  - cbn [tensor_of_ZX ZX_semantics].
    rewrite matrix_of_tensor_compose.
    congruence.
Qed.

Lemma zx_prop_by_tensor_eq {n m} (zx zx' : ZX n m) : 
  (forall i j, 
    tensor_of_ZX zx i j = tensor_of_ZX zx' i j) ->
  zx ∝= zx'.
Proof.
  intros Hzx.
  hnf.
  rewrite <- 2 matrix_of_tensor_of_ZX.
  prep_matrix_equivalence.
  unfold matrix_of_tensor.
  rewrite 2 make_WF_equiv.
  intros i' j' Hi' Hj'.
  rewrite Hzx.
  reflexivity.
Qed.



Lemma tensor_of_n_wire n : 
  tensor_of_ZX (n_wire n) = id_tensor n.
Proof.
  induction n; [reflexivity|].
  cbn.
  unfold n_wire in IHn. 
  rewrite IHn.
  prep_matrix_equality.
  unfold stack_tensor.
  destruct x as [b x] using vector.vec_S_inv.
  destruct y as [c y] using vector.vec_S_inv.
  unfold id_tensor.
  cbn.
  rewrite Kronecker.if_mult_and, andb_true_r.
  reflexivity.
Qed.

(* Arguments id_tensor _ _ _ /. *)
Arguments compose_tensor _ _ _ _ /.
Arguments stack_tensor _ _ _ _ /.
(* Arguments H_tensor _ _ /. *)
(* Arguments cap_tensor _ _ /.
Arguments cup_tensor _ _ /. *)
Arguments Z_tensor _ _ _ _ _ /.
Arguments X_tensor _ _ _ _ _ /.
(* Arguments swap_tensor _ _ /. *)

Lemma csum_bool_if_eqb_times b c : 
  ∑ b', (if eqb b' b then C1 else 0) * c b' = 
  c b.
Proof.
  rewrite csum_bool_def.
  destruct b; cbn; lca.
Qed.

Lemma csum_bool_if_eqb_r_times b c : 
  ∑ b', (if eqb b b' then C1 else 0) * c b' = 
  c b.
Proof.
  rewrite csum_bool_def.
  destruct b; cbn; lca.
Qed.

Lemma csum_bool_if_eqb_times_r b c : 
  ∑ b', c b' * (if eqb b' b then C1 else 0) = 
  c b.
Proof.
  setoid_rewrite Cmult_comm.
  apply csum_bool_if_eqb_times.
Qed.

Lemma csum_bool_if_eqb_r_times_r b c : 
  ∑ b', c b' * (if eqb b b' then C1 else 0) = 
  c b.
Proof.
  setoid_rewrite Cmult_comm.
  apply csum_bool_if_eqb_r_times.
Qed.

Lemma forall_nat_lt_iff_forall_bits n P : 
  (forall i, (i < 2 ^ n)%nat -> P i) <->
  forall (b : Vector.t bool n), P (bits_to_nat b).
Proof.
  split.
  - intros HP b.
    apply HP, funbool_to_nat_bound.
  - intros HP i Hi.
    rewrite <- (nat_to_bits_to_nat n i Hi).
    auto.
Qed.

Lemma vector_eqb_reflect {A} (aeq : A -> A -> bool) {n} (u v : Vector.t A n) : 
  (forall a b, reflect (a = b) (aeq a b)) ->
  reflect (u = v) (Vector.eqb A aeq u v).
Proof.
  intros HB.
  apply iff_reflect.
  symmetry.
  apply Vector.eqb_eq.
  intros.
  symmetry. 
  apply reflect_iff.
  auto.
Qed.

#[export] Hint Resolve vector_eqb_reflect eqb_spec : bdestruct.

Lemma csum_vec_if_eqb_times {n} b c : 
  ∑ b' : n , (if Vector.eqb bool eqb b' b then C1 else 0) * c b' = 
  c b.
Proof.
  rewrite csum_vec_eq_bigsum.
  apply big_sum_unique.
  exists (bits_to_nat b).
  split; [apply funbool_to_nat_bound|].
  rewrite bits_to_nat_to_bits.
  bdestruct (Vector.eqb bool eqb b b); [|easy].
  split; [lca|].
  intros i Hi Hib.
  rewrite if_false; [lca|].
  bdestruct (Vector.eqb bool eqb (nat_to_bits n i) b); [|easy].
  subst.
  now rewrite (nat_to_bits_to_nat  _ _ Hi) in *.
Qed.

Lemma csum_vec_if_eqb_r_times {n} b c : 
  ∑ b' : n , (if Vector.eqb bool eqb b b' then C1 else 0) * c b' = 
  c b.
Proof.
  rewrite <- csum_vec_if_eqb_times.
  apply csum_ext.
  intros b'.
  bdestruct (Vector.eqb bool eqb b b');
  bdestruct (Vector.eqb bool eqb b' b); congruence.
Qed.


Lemma csum_vec_if_eqb_times_r {n} b c : 
  ∑ b' : n , c b' * (if Vector.eqb bool eqb b' b then C1 else 0) = 
  c b.
Proof.
  setoid_rewrite Cmult_comm.
  apply csum_vec_if_eqb_times.
Qed.

Lemma csum_vec_if_eqb_r_times_r {n} b c : 
  ∑ b' : n , c b' * (if Vector.eqb bool eqb b b' then C1 else 0) = 
  c b.
Proof.
  setoid_rewrite Cmult_comm.
  apply csum_vec_if_eqb_r_times.
Qed.

#[export]
Hint Rewrite
  csum_bool_if_eqb_times
  csum_bool_if_eqb_times_r
  csum_bool_if_eqb_r_times
  csum_bool_if_eqb_r_times_r
  @csum_vec_if_eqb_times
  @csum_vec_if_eqb_times_r
  @csum_vec_if_eqb_r_times
  @csum_vec_if_eqb_r_times_r : cleanup_csum_db.



Bind Scope vector_scope with Vector.t.
Notation "x ++ y" := (Vector.append x%vector y%vector) : vector_scope.
Notation "x :: y" := (Vector.cons x%vector y%vector) : vector_scope.

Lemma spider_idemp {n m} p (bs : Vector.t bool n) (cs : Vector.t bool m) : 
  zsp p (bs ++ bs ++ cs) = zsp p (bs ++ cs).
Proof.
  squash_spiders.
Qed.

Lemma spider_idemp_head {m} p b (cs : Vector.t bool m) : 
  zsp p (b :: b :: cs) = zsp p (b :: cs).
Proof.
  squash_spiders.
Qed.

Notation veqb := (Vector.eqb bool eqb).

Lemma vector_eqb_bool_comm {n m} (b : Vector.t bool n) (c : Vector.t bool m) : 
  veqb b c = veqb c b.
Proof.
  revert m c;
  induction b as [|hb]; intros m c.
  - now destruct c.
  - destruct c as [|hc]; [easy|].
    cbn.
    rewrite IHb.
    f_equal.
    now destruct hb, hc.
Qed.

Require Import Ltac2.Ltac2.
Set Default Proof Mode "Classic".

(* Rather hacky way to see if [x] is used in [c]. *)
Ltac2 var_free_in (x : ident) (c : constr) : bool :=
  Ident.equal x (Fresh.fresh (Fresh.Free.of_constr c) x).

Ltac2 rec get_cmult_factors (c : constr) : constr list :=
  match! c with 
  | Cmult ?d ?e => List.append (get_cmult_factors d) (get_cmult_factors e)
  | C1 => []
  | _ => [c]
  end.

(* Get factors (wrt [Cmult]) independent and dependent of, respectively, 
  the section variable [x] *)
Ltac2 get_indep_dep_factors (x : ident) (c : constr) : (constr list) * (constr list) :=
  List.fold_right (fun d (indep, dep) => 
    if var_free_in x d then (d :: indep, dep)
      else (indep, d :: dep)) (get_cmult_factors c) ([], []).

Import Constr.

(* Wraps a term in a function, abstracting over the given 
  variables. Assumes the term is closed, i.e. has no [Rel] subterms. *)
Ltac2 mkLam (vartypes : (ident * constr) list) (body : constr) : constr :=
  (* We need the _innermost_ function call to be the _lowest_ relative index, 
    so we need to reverse before we substitute [Rel]s for the [Var]s.  *)
  let closed_body := Constr.Unsafe.closenl (List.rev_map fst vartypes) 1 body in 
  (* Then, we wrap it in the appropriate [Lambda] calls *)
  List.fold_right (fun (var_name, type) body => 
    Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some var_name) type) body))
    vartypes closed_body.

Require Import ListExtra.

Ltac2 has_if_eqb_l (var : constr) (factors : constr list) : 
  (constr * (constr list)) option :=
  match Permutations.find_remove_first
    (fun c => match! c with 
      | (if eqb ?lhs ?rhs then C1 else C0) => 
        Bool.and (Constr.equal lhs var) (Bool.neg (Constr.equal rhs var))
      | _ => false
      end) factors with 
  | None => None
  | Some (idx, rest) => 
    match! List.nth factors idx with
    | (if eqb _ ?rhs then C1 else C0) => Some (rhs, rest)
    end
  end.

Ltac2 has_if_eqb_r (var : constr) (factors : constr list) : 
  (constr * (constr list)) option :=
  match Permutations.find_remove_first
    (fun c => match! c with 
      | (if eqb ?lhs ?rhs then C1 else C0) => 
        Bool.and (Constr.equal rhs var) (Bool.neg (Constr.equal lhs var))
      | _ => false
      end) factors with 
  | None => None
  | Some (idx, rest) => 
    match! List.nth factors idx with
    | (if eqb ?lhs _ then C1 else C0) => Some (lhs, rest)
    end
  end.

Ltac2 has_if_veqb_l (var : constr) (factors : constr list) : 
  (constr * (constr list)) option :=
  match Permutations.find_remove_first
    (fun c => match! c with 
      | (if Vector.eqb bool eqb ?lhs ?rhs then C1 else C0) => 
        Bool.and (Constr.equal lhs var) (Bool.neg (Constr.equal rhs var))
      | _ => false
      end) factors with 
  | None => None
  | Some (idx, rest) => 
    match! List.nth factors idx with
    | (if Vector.eqb bool eqb _ ?rhs then C1 else C0) => Some (rhs, rest)
    end
  end.

Ltac2 has_if_veqb_r (var : constr) (factors : constr list) : 
  (constr * (constr list)) option :=
  match Permutations.find_remove_first
    (fun c => match! c with 
      | (if Vector.eqb bool eqb ?lhs ?rhs then C1 else C0) => 
        Bool.and (Constr.equal rhs var) (Bool.neg (Constr.equal lhs var))
      | _ => false
      end) factors with 
  | None => None
  | Some (idx, rest) => 
    match! List.nth factors idx with
    | (if Vector.eqb bool eqb ?lhs _ then C1 else C0) => Some (lhs, rest)
    end
  end.

Ltac2 mk_App hd args : constr :=
  Unsafe.make (Unsafe.App hd args).

Ltac2 mk_Cmult l r : constr :=
  Unsafe.make (Unsafe.App '(Cmult) [|l; r|]).


Ltac2 rec mk_Cmults (terms : constr list) : constr :=
  match terms with 
  | [] => 'C0
  | [c] => c
  | c :: terms' => mk_Cmult c (mk_Cmults terms')
  end.


Ltac2 rec csum_simplify_base (_summed : ident list) (term : constr) : 
  (* constr list * *) constr :=
  match! term with 
  | @csum bool ?_bool_sum ?f => 
    match Unsafe.kind f with 
    | Unsafe.Lambda b body => 
      match Binder.name b with 
      | None => Control.throw_invalid_argument "Unnamed binder!"
      | Some sum_var => 
        let sum_var := Fresh.fresh 
          (Fresh.Free.union (Fresh.Free.of_ids _summed) 
            (Fresh.Free.of_constr body)) sum_var in 
        let subst_sum_var_for t t_in :=
          Unsafe.substnl [t] 0 (Unsafe.closenl [sum_var] 1 t_in) in 
        let sum_term := Unsafe.make (Unsafe.Var sum_var) in
        let body' := Unsafe.substnl [sum_term] 0 body in 
        let body_simpled := csum_simplify_base [] body' in 
        let (indep, dep) := get_indep_dep_factors sum_var body_simpled in 
        match has_if_eqb_l sum_term dep with 
        | Some (rhs, rest) => 
          let substed_rest := List.map (subst_sum_var_for rhs) rest in 
          mk_Cmults (List.append indep substed_rest)
        | None => 
        match has_if_eqb_r sum_term dep with 
        | Some (lhs, rest) => 
          let substed_rest := List.map (subst_sum_var_for lhs) rest in 
          mk_Cmults (List.append indep substed_rest)
        | None => 
          mk_Cmults (List.append indep 
            [mk_App '(@csum) [|'bool; 'ComplexSum_bool;
              (mkLam [(sum_var, 'bool)] (mk_Cmults dep))|]])
        end end
      end
    | _ => Control.throw_invalid_argument "Invalid summand! (non-lambda)"
    end
  | @csum (Vector.t bool ?n) ?_vec_sum ?f => 
    match Unsafe.kind f with 
    | Unsafe.Lambda b body => 
      match Binder.name b with 
      | None => Control.throw_invalid_argument "Unnamed binder!"
      | Some sum_var => 
        let sum_var := Fresh.fresh 
          (Fresh.Free.union (Fresh.Free.of_ids _summed) 
            (Fresh.Free.of_constr body)) sum_var in 
        let subst_sum_var_for t t_in :=
          Unsafe.substnl [t] 0 (Unsafe.closenl [sum_var] 1 t_in) in 
        let sum_term := Unsafe.make (Unsafe.Var sum_var) in
        let body' := Unsafe.substnl [sum_term] 0 body in 
        let body_simpled := csum_simplify_base [] body' in 
        let (indep, dep) := get_indep_dep_factors sum_var body_simpled in 
        match has_if_veqb_l sum_term dep with 
        | Some (rhs, rest) => 
          let substed_rest := List.map (subst_sum_var_for rhs) rest in 
          mk_Cmults (List.append indep substed_rest)
        | None => 
        match has_if_veqb_r sum_term dep with 
        | Some (lhs, rest) => 
          let substed_rest := List.map (subst_sum_var_for lhs) rest in 
          mk_Cmults (List.append indep substed_rest)
        | None => 
          mk_Cmults (List.append indep 
            [mk_App '(@csum) [|'(Vector.t bool $n); '(ComplexSum_vec bool);
              (mkLam [(sum_var, '(Vector.t bool $n))] (mk_Cmults dep))|]])
        end end
      end
    | _ => Control.throw_invalid_argument "Invalid summand! (non-lambda)"
    end
  | _ => match get_cmult_factors term with 
    | [] => 'C1
    | [t] => t
    | _ => mk_Cmults (List.map (csum_simplify_base []) (get_cmult_factors term))
    end
  end.

Import PrintingExtra Pp.


Ltac print_context :=
  match reverse goal with 
  | H := ?x : ?T |- _ => idtac H " := " x " : " T; fail
  | H : ?T |- _ => idtac H " : " T; fail
  | _ => idtac
  end;
  idtac "------------------";
  match goal with 
  |- ?G => idtac G
  end.

Ltac2 intro_named (name : ident) : unit :=
  intros0 false [Std.IntroNaming (Std.IntroIdentifier name)].

Ltac2 rec show_csum_simplify (summed : ident list) (term : constr) : 
  (* constr list * *) unit :=
  (* print (str "CALL term: " ++ of_constr term); *)
  lazy_match! term with 
  | @csum bool ?_bool_sum ?f => 
    match Unsafe.kind f with 
    | Unsafe.Lambda b body => 
      match Binder.name b with 
      | None => Control.throw_invalid_argument "Unnamed binder!"
      | Some sum_var => 
        let sum_var := Fresh.fresh 
          (Fresh.Free.union (Fresh.Free.of_ids summed) 
            (Fresh.Free.of_constr body)) sum_var in 
        (* print (str "sum_var: " ++ of_ident sum_var); *)
        (* print (of_constr body); *)
        let _subst_sum_var_for t t_in :=
          Unsafe.substnl [t] 0 (Unsafe.closenl [sum_var] 1 t_in) in 
        let sum_term := Unsafe.make (Unsafe.Var sum_var) in
        let body' := Unsafe.substnl [sum_term] 0 body in 
        (* print (str "body': " ++ of_constr body'); *)
        let body_simpled := csum_simplify_base [] body' in 
        let body_simpled_fn := mkLam [(sum_var, 'bool)] body_simpled in 
        Std.transitivity '(csum $body_simpled_fn)
        > [ apply csum_ext; 
          intro_named sum_var;
          show_csum_simplify [] body' |
        let (indep, dep) := get_indep_dep_factors sum_var body_simpled in 
        match has_if_eqb_l sum_term dep with 
        | Some (rhs, rest) => 
          (* print (of_constr body'); *)
          (* print (str "sum_var: " ++ of_ident sum_var);
          print (str "body_simpled: " ++ of_constr body_simpled);
          print (str "indep: " ++ of_list of_constr indep);
          print (str "dep: " ++ of_list of_constr dep);
          print (str "rhs: " ++ of_constr rhs);
          print (str "rest: " ++ of_list of_constr rest);
          print (str "goal: " ++ of_constr (Control.goal ())); *)
          
          (* let substed_rest := List.map (subst_sum_var_for rhs) rest in  *)
          (* RHS = mk_Cmults (List.append indep substed_rest) *)
          let cfun := mkLam [(sum_var, 'bool)] (mk_Cmults (List.append indep rest)) in 
          Std.etransitivity ()
          > [|Control.refine (fun () => '(csum_bool_if_eqb_times $rhs $cfun))];
          Control.refine (fun () => '(csum_ext _ _ _));
          intros;
          try ltac1:(cbv beta; ring || lca)
(*
          let cfun := mkLam [(sum_var, 'bool)] (mk_Cmults rest) in 
          (Std.etransitivity ()
          > [ | 
            let rec go l :=
              print (str "l: " ++ of_list of_constr l);
              match l with 
              | [] => 
              print (of_constr (Control.goal ()));
              Std.etransitivity () 
              > [|Control.refine (fun () => '(csum_bool_if_eqb_times $rhs $cfun))]
              | ind :: l' => 
                ltac1:(print_context);
                Std.etransitivity ()
                > [Control.refine (fun () => 
                  let f := mkLam [(sum_var, 'bool)] 
                    (mk_Cmults (List.append l' rest)) in 
                  '(eq_sym (@csum_distr bool ComplexSum_bool $f $ind))) | 
                  refine '(f_equal2 Cmult eq_refl _)];
                Control.shelve_unifiable() 
                > [go l'] 
              end in 
              go indep
              ])
          (* ; Control.shelve_unifiable ()  *)
          > [try reflexivity|..]
*)
          (* > [generalize O | generalize (@eq_refl _ O) ..] *)
          (* let substed_rest := List.map (subst_sum_var_for rhs) rest in 
          mk_Cmults (List.append indep substed_rest) *)
        | None => 
        match has_if_eqb_r sum_term dep with 
        | Some (lhs, rest) =>  
          let cfun := mkLam [(sum_var, 'bool)] (mk_Cmults (List.append indep rest)) in 
          Std.etransitivity ()
          > [|Control.refine (fun () => '(csum_bool_if_eqb_r_times $lhs $cfun))];
          Control.refine (fun () => '(csum_ext _ _ _));
          intros;
          try ltac1:(cbv beta; ring || lca)

          (* print (of_constr body'); *)
          (* print (str "sum_var: " ++ of_ident sum_var);
          print (str "body_simpled: " ++ of_constr body_simpled);
          print (str "indep: " ++ of_list of_constr indep);
          print (str "dep: " ++ of_list of_constr dep);
          print (str "lhs: " ++ of_constr lhs);
          print (str "rest: " ++ of_list of_constr rest);
          print (str "goal: " ++ of_constr (Control.goal ())); *)
          
          (* let substed_rest := List.map (subst_sum_var_for lhs) rest in  *)
          (* RHS = mk_Cmults (List.append indep substed_rest) *)
          (* ] *) (* ; *)
          (* Control.refine (fun () => '(@csum_ext bool _ _ _ _)) ;
          Control.shelve_unifiable ();
          Std.set false (fun () => (Ident.of_string "refl", 'True)) {Std.on_hyps := None; Std.on_concl := Std.NoOccurrences};
          Std.generalize ['(Logic.I : &refl), Std.NoOccurrences, None] *)

(*
          let cfun := mkLam [(sum_var, 'bool)] (mk_Cmults rest) in 
          Std.etransitivity ()
          > [ | 
            let rec go l :=
              print (str "l: " ++ of_list of_constr l);
              match l with 
              | [] => 
              print (of_constr (Control.goal ()));
              Std.etransitivity () 
              > [|Control.refine (fun () => '(csum_bool_if_eqb_r_times $lhs $cfun))]
              | ind :: l' => 
                ltac1:(print_context);
                Std.etransitivity ()
                > [Control.refine (fun () => 
                  let f := mkLam [(sum_var, 'bool)] 
                    (mk_Cmults (List.append l' rest)) in 
                  '(eq_sym (@csum_distr bool ComplexSum_bool $f $ind))) | 
                  refine '(f_equal2 Cmult eq_refl _)];
                Control.shelve_unifiable() 
                > [go l'] 
              end in 
              go indep
              ]
          > [try reflexivity|..]
*)          
          (* ; Control.shelve_unifiable () *)
          (* > [generalize (@nil nat) | generalize (@eq_refl _ 1) .. ] *)
          (* let substed_rest := List.map (subst_sum_var_for lhs) rest in 
          mk_Cmults (List.append indep substed_rest) *)
        | None =>
          Control.plus (fun () => reflexivity) (fun _ =>
          rewrite ! csum_distr;
          apply csum_ext;
          intros;
          ltac1:(cbv beta; ring || lca)
          )
          (* mk_Cmults (List.append indep 
            [mk_App '(@csum) [|'bool; 'ComplexSum_bool;
              (mkLam [(sum_var, 'bool)] (mk_Cmults dep))|]]) *)
        end end
        ]
        
      end
    | _ => Control.throw_invalid_argument "Invalid summand! (non-lambda)"
    end
  | @csum (Vector.t bool ?n) ?_vec_sum ?f => 
    match Unsafe.kind f with 
    | Unsafe.Lambda b body => 
      match Binder.name b with 
      | None => Control.throw_invalid_argument "Unnamed binder!"
      | Some sum_var => 
        let vtype := '(Vector.t bool $n) in 
        let sum_var := Fresh.fresh 
          (Fresh.Free.union (Fresh.Free.of_ids summed) 
            (Fresh.Free.of_constr body)) sum_var in 
        let sum_term := Unsafe.make (Unsafe.Var sum_var) in
        let body' := Unsafe.substnl [sum_term] 0 body in 
        (* print (str "body': " ++ of_constr body'); *)
        let body_simpled := csum_simplify_base [] body' in 
        let body_simpled_fn := mkLam [(sum_var, vtype)] body_simpled in 
        Std.transitivity '(csum $body_simpled_fn)
        > [ apply csum_ext; 
          intro_named sum_var;
          show_csum_simplify [] body' |
        let (indep, dep) := get_indep_dep_factors sum_var body_simpled in 
        match has_if_veqb_l sum_term dep with 
        | Some (rhs, rest) => 
          let cfun := mkLam [(sum_var, vtype)] (mk_Cmults (List.append indep rest)) in 
          Std.etransitivity ()
          > [|Control.refine (fun () => '(csum_vec_if_eqb_times $rhs $cfun))];
          Control.refine (fun () => '(csum_ext _ _ _));
          intros;
          try ltac1:(cbv beta; ring || lca)
        | None => 
        match has_if_veqb_r sum_term dep with 
        | Some (lhs, rest) =>  
          let cfun := mkLam [(sum_var, vtype)] (mk_Cmults (List.append indep rest)) in 
          Std.etransitivity ()
          > [|Control.refine (fun () => '(csum_vec_if_eqb_r_times $lhs $cfun))];
          Control.refine (fun () => '(csum_ext _ _ _));
          intros;
          try ltac1:(cbv beta; ring || lca)
        | None =>
          Control.plus (fun () => reflexivity) (fun _ =>
          rewrite ! csum_distr;
          apply csum_ext;
          intros;
          ltac1:(cbv beta; ring || lca)
          )
        end end
        ]
        
      end
    | _ => Control.throw_invalid_argument "Invalid summand! (non-lambda)"
    end
  (* | _ => () *)
  | _ => 
    (* print (str "general case: " ++ of_constr term);
    print (str "factors: " ++ of_list of_constr (get_cmult_factors term));
    print (str "goal: " ++ of_constr (Control.goal())); *)
    match get_cmult_factors term with 
    | [] => ()
    | [_] => try reflexivity
    | _ => 
      let factors := (get_cmult_factors term) in 
      let rec go l := 
      match l with 
      | [] => ()
      | [t] => 
        (* print (str "base: " ++ of_constr t);
        print (str "goal: " ++ of_constr (Control.goal())); *)
        show_csum_simplify [] t 
      | h :: l' => 
        (refine '(f_equal2 Cmult _ _) >
        [show_csum_simplify [] h | 
        go l'])
      end in 
      Std.transitivity 
        (mk_Cmults factors) >
      [ (* TODO: Make a custom associator here instead of ring? *)
        try ltac1:(cbv beta; ring || lca) | go factors]
    end
  end.

Ltac zxspider_simpl :=
  ltac2:(
  match! goal with 
  | [ |- ?lhs = _] => 
    let lhs' := csum_simplify_base [] lhs in 
    Std.transitivity lhs'
    > [show_csum_simplify [] lhs|] end).

Lemma Z_wrap_over_top n m α : 
  ⊂ ↕ n_wire n ⟷ (— ↕ Z (1 + n) (1 + m) α) ⟷ (⊃ ↕ n_wire m) ∝=
  Z n m α.
Proof.
  apply zx_prop_by_tensor_eq;
  cbn [tensor_of_ZX];
  rewrite 2 tensor_of_n_wire;
  intros i j;
  cbn -[cup_tensor cap_tensor];
  rewrite csum_vec_succ;
  do 3 setoid_rewrite csum_vec_succ;
  cbn;
  unfold id_tensor;
  cbn;
  rewrite_strat (innermost andb_true_r).
  (* Set Ltac2 Backtrace. *)
  (* Unset Printing Notations. *)
  (* Set Printing All. *)

  (* Set Printing Implicit. *)
  (* Unset Solve Unification Constraints. *)
  ltac2:(
  match! goal with 
  | [ |- ?lhs = _] => 
    let lhs' := csum_simplify_base [] lhs in 
    Std.transitivity lhs'
    > [show_csum_simplify [] lhs|] end).
  rewrite <- sum_spider1.
  squash_spiders.
Qed.

Lemma tensor_eq_by_matrix {n m} (f g : AbsTensor n m) : 
  matrix_of_tensor f = matrix_of_tensor g -> 
  f = g.
Proof.
  intros Heq%(f_equal tensor_of_matrix).
  now rewrite 2 tensor_of_matrix_of_tensor in Heq.
Qed.

Lemma mat_equiv_iff_bits {n m} (A B : Matrix (2^n) (2^m)) : 
  A ≡ B <->
  forall (i : Vector.t bool n) (j : Vector.t bool m),
  A (bits_to_nat i) (bits_to_nat j) = B (bits_to_nat i) (bits_to_nat j).
Proof.
  unfold mat_equiv.
  transitivity (forall i, lt i (2^n) -> forall j, lt j (2^m) -> A i j = B i j);
  [firstorder|].
  rewrite forall_nat_lt_iff_forall_bits.
  apply forall_iff.
  intros i.
  rewrite forall_nat_lt_iff_forall_bits.
  reflexivity.
Qed.

Lemma vnth_ext {A n} (u v : Vector.t A n) : (forall i, u[@i] = v[@i]) -> 
  u = v.
Proof.
  induction n.
  - intros; now rewrite (Vector.nil_spec u), (Vector.nil_spec v).
  - intros Hall.
    induction u using vector.vec_S_inv.
    induction v using vector.vec_S_inv.
    f_equal.
    + apply (Hall Fin.F1).
    + apply IHn.
      intros i.
      apply (Hall (Fin.FS i)).
Qed.

Lemma vnth_ext_iff {A n} (u v : Vector.t A n) :  
  u = v <-> (forall i, u[@i] = v[@i]).
Proof.
  split; [congruence|].
  apply vnth_ext.
Qed.

Lemma matrix_of_tensor_f_to_vec {n m} (t : AbsTensor n m) f : 
  matrix_of_tensor t × f_to_vec n f = 
  matrix_of_tensor (fun (_ : Vector.t bool 0) j => t (Vector.map f (vseq 0 n)) j).
Proof.
  prep_matrix_equivalence.
  rewrite basis_f_to_vec.
  rewrite matrix_times_basis_mat_equiv by (apply funbool_to_nat_bound).
  unfold matrix_of_tensor.
  rewrite (@mat_equiv_iff_bits _ 0).
  intros i j.
  rewrite (Vector.nil_spec j) at 1.
  cbn.
  rewrite 2 make_WF_equiv by (lia + apply funbool_to_nat_bound).
  rewrite bits_to_nat_to_bits.
  f_equal.
  unfold nat_to_bits.
  apply Vector.to_list_inj.
  rewrite Vector.to_list_rev, 2 Vector.to_list_map, to_list_vseq.
  apply (nth_ext _ _ true true).
  - now simpl_list. 
  - intros k Hk.
    rewrite length_rev, length_map, length_seq in Hk.
    rewrite rev_nth by now simpl_list.
    simpl_list.
    rewrite 2 (map_nth_small O) by (simpl_list; lia).
    rewrite 2 seq_nth by lia.
    rewrite testbit_funbool_to_nat.
    rewrite Modulus.if_true by bdestructΩ'.
    f_equal; lia.
Qed.

Lemma vseq_add_r k len1 len2 : 
  vseq k (len1 + len2) = (vseq k len1 ++ vseq (k + len1) len2)%vector.
Proof.
  revert k;
  induction len1; intros k.
  - cbn.
    now rewrite Nat.add_0_r.
  - cbn.
    rewrite IHlen1.
    now rewrite Nat.add_succ_r.
Qed.

Import fin.

Lemma forall_nat_lt_iff_forall_fin P n :
  (forall x, lt x n -> P x) <-> forall (i : Fin.t n), P (fin_to_nat i).
Proof.
  split.
  - intros Hall i.
    apply Hall, fin_to_nat_lt.
  - intros Hfin x Hx.
    specialize (Hfin (nat_to_fin Hx)).
    now rewrite fin_to_nat_to_fin in Hfin.
Qed.

Lemma forall_fin_iff_forall_nat_lt n P :
  (forall (i : Fin.t n), P i) <-> (forall x (Hx : lt x n), P (nat_to_fin Hx)).
Proof.
  split.
  - auto. 
  - intros Hall i. 
    specialize (Hall i (fin_to_nat_lt i)).
    now rewrite nat_to_fin_to_nat in Hall.
Qed.

Lemma vseq_nth k len i : 
  (vseq k len)[@i] = k + i.
Proof.
  revert k;
  induction i; intros k.
  - cbn; lia.
  - cbn.
    rewrite IHi.
    lia.
Qed.

Lemma tensor_of_n_cup n : 
  tensor_of_ZX (n_cup n) = 
  fun i _j => uncurry (id_tensor n) (Vector.splitat n i).
Proof.
  apply tensor_eq_by_matrix.
  rewrite matrix_of_tensor_of_ZX.
  apply equal_on_basis_states_implies_equal; [auto_wf..|].
  intros f.
  rewrite n_cup_f_to_vec.
  rewrite matrix_of_tensor_f_to_vec.
  prep_matrix_equivalence.
  by_cell.
  unfold matrix_of_tensor, scale.
  cbn.
  Csimpl.
  rewrite vseq_add_r, Vector.map_append, Vector.splitat_append.
  cbn.
  unfold id_tensor.
  rewrite <- (if_dist R C).
  change (if ?b : bool then _ else _) with (b2R b).
  do 2 f_equal.
  apply Bool.eq_iff_eq_true.
  rewrite forallb_forall.
  rewrite <- (reflect_iff _ _ (vector_eqb_reflect _ _ _ eqb_spec)).
  rewrite vnth_ext_iff.
  setoid_rewrite in_seq.
  setoid_rewrite (ltac:(lia) : (forall x, (0 <= x < 0 + n) <-> x < n)%nat).
  rewrite forall_fin_iff_forall_nat_lt.
  apply forall_iff; intros x.
  apply forall_iff; intros Hx.
  rewrite 2 (fun f n v (p : fin n) => Vector.nth_map f v p p eq_refl).
  rewrite 2 vseq_nth.
  rewrite fin_to_nat_to_fin.
  apply Bool.eqb_true_iff.
Qed.

Lemma eqb_comm b c : eqb b c = eqb c b.
Proof. now destruct b, c. Qed.

Lemma tensor_of_ZX_transpose {n m} (zx : ZX n m) : 
  tensor_of_ZX (transpose zx) = 
  fun i j => tensor_of_ZX zx j i.
Proof.
  apply tensor_eq_by_matrix.
  rewrite matrix_of_tensor_of_ZX.
  transitivity ((matrix_of_tensor (tensor_of_ZX zx)) ⊤%M).
  - rewrite semantics_transpose_comm, matrix_of_tensor_of_ZX.
    reflexivity.
  - unfold matrix_of_tensor.
    rewrite transpose_make_WF.
    reflexivity.
Qed.

Lemma tensor_of_n_cap n : 
  tensor_of_ZX (n_cap n) = 
  fun _i j => uncurry (id_tensor n) (Vector.splitat n j).
Proof.
  unfold n_cap.
  rewrite tensor_of_ZX_transpose.
  rewrite tensor_of_n_cup.
  reflexivity.
Qed.


Lemma Z_wrap_two_over_top n m α : 
  n_cap 2 ↕ n_wire n ⟷ (n_wire 2 ↕ Z (2 + n) (2 + m) α) ⟷ (n_cup 2 ↕ n_wire m) ∝=
  Z n m α.
Proof.
  apply zx_prop_by_tensor_eq;
  cbn [tensor_of_ZX].
  rewrite tensor_of_n_cup, tensor_of_n_cap, ?tensor_of_n_wire;
  intros i j;
  cbn.
  rewrite csum_vec_succ;
  repeat setoid_rewrite csum_vec_succ;
  cbn;
  unfold id_tensor;
  cbn;
  rewrite_strat (bottomup andb_true_r).
  rewrite_strat (bottomup <- Kronecker.if_mult_and).
  (* Set Ltac2 Backtrace. *)
  (* Unset Printing Notations. *)
  (* Set Printing All. *)

  (* Set Printing Implicit. *)
  (* Unset Solve Unification Constraints. *)
  zxspider_simpl.
  replace_spiders (∑ b, ∑ b0, zsp α (b :: b0 :: i ++ j)).
  
  rewrite <- (sum_spider (m:=2)).
  rewrite csum_vec_succ.
  setoid_rewrite csum_vec_1.
  squash_spiders.
Qed.

Lemma tensor_of_ZX_cast {n m n' m' prfn prfm} (zx : ZX n' m') : 
  tensor_of_ZX (cast n m prfn prfm zx) = 
  (fun i j => tensor_of_ZX zx (Vector.cast i prfn) (Vector.cast j prfm)).
Proof.
  subst.
  cbn.
  prep_matrix_equality.
  now rewrite 2 cast_refl.
Qed.

Lemma vec_app_ind {A n m} (P : Vector.t A (n + m) -> Prop)
  (HP : forall u v , P (u ++ v)%vector) : forall v, P v.
Proof.
  intros v.
  specialize (HP (fst (Vector.splitat n v)) (snd (Vector.splitat n v))).
  revert HP.
  rewrite <- (Vector.append_splitat _ _ v); [easy|].
  apply surjective_pairing.
Qed.

Lemma vec_app_assoc {A n m o} (v : Vector.t A n) (u : Vector.t A m) (w : Vector.t A o) : 
  forall prf,
  (v ++ u ++ w = Vector.cast ((v ++ u) ++ w) prf)%vector.
Proof.
  intros prf.
  induction v.
  - now rewrite cast_refl.
  - cbn.
    f_equal.
    apply IHv.
Qed.

Lemma vec_app_assoc_back {A n m o} (v : Vector.t A n) (u : Vector.t A m) (w : Vector.t A o) : 
  forall prf,
  ((v ++ u) ++ w = Vector.cast (v ++ u ++ w) prf)%vector.
Proof.
  intros prf.
  induction v.
  - now rewrite cast_refl.
  - cbn.
    f_equal.
    apply IHv.
Qed.

Lemma csum_vec_cast {n m} (prf : n = m) f : 
  ∑ i : n, f i = ∑ i : m, f (Vector.cast i (eq_sym prf)).
Proof.
  subst.
  now setoid_rewrite cast_refl.
Qed.

Lemma allb_cast {n m} (prf : n = m) b v : 
  allb b (Vector.cast v prf) = allb b v.
Proof.
  subst.
  now rewrite cast_refl.
Qed.

Lemma Z_spider_fusion_top_left_bot_right : 
∀ (top mid bot input output : nat) (α β : R) (prfn : 
	                                            top + S mid + bot =
                                                top + (S mid + bot)) 
    (prfm : top + output = top + output),
    Z input (top + S mid) α ↕ n_wire bot
    ⟷ cast _ _ prfn prfm (n_wire top ↕ Z (S mid + bot) output β)
    ∝= Z (input + bot) (top + output) (α + β).
Proof.
  intros.
  apply zx_prop_by_tensor_eq.
  cbn [tensor_of_ZX].
  rewrite tensor_of_ZX_cast; cbn;
  rewrite ?tensor_of_n_wire.
  intros i j.
  rewrite 2 csum_vec_app.
  setoid_rewrite csum_vec_succ.
  induction i as [il ir] using vec_app_ind.
  induction j as [jl jr] using vec_app_ind.
  setoid_rewrite <- vec_app_assoc.
  rewrite (cast_refl _ prfm).
  do 2 setoid_rewrite Vector.splitat_append.
  unfold id_tensor.
  zxspider_simpl.
  rewrite <- (csum_vec_succ _ (n:=mid) (fun i => (zsp α (_ ++ _ ++ i) * zsp β ((i ++ ir) ++ jr))%C)).
  rewrite (@csum_vec_cast (S mid) (mid + 1) (Nat.add_comm 1 mid)).
  
  
  (* squash_spiders *)
  transitivity (∑ i : mid + 1, (zsp α (i ++ (il ++ jl)) * zsp β (i ++ (ir ++ jr)))%C).
  repeat progress (intros; try apply csum_ext; try apply (f_equal2 Cmult));
    apply zsp_allb; simpl; 
    rewrite ?allb_append, ?allb_cast, ?allb_single; 
    repeat match goal with 
    | |- context[allb ?b (Vector.append ?u ?v)] => 
      simpl_rewrite (allb_append b u v) 
    end;
    rewrite ?allb_append, ?allb_cast, ?allb_single;
    simpl; try btauto.
  rewrite spider.
  squash_spiders.
Qed.


  