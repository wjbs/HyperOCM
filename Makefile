all:
	@dune build

clean:
	@dune clean

install:
	@dune install

uninstall:
	@dune uninstall

hooks:
	@git config core.hooksPath .hooks

examples:
	@dune build examples

.PHONY: all clean install uninstall doc
