Decidability of Conversion with Proof-Irrelevant Transport Conversion
===

This repository is a formalization of the meta-theory of a dependent type theory  featuring a definitionally proof-irrelevant equality with a transport conversion rule on refl using logical relations.

Overview
---

[theories/](theories/) contains the formalization.

The syntax is defined in [Syntax.v](theories/Syntax.v) using Sulfur and [Paranoiac.v](theories/Paranoiac.v) contains definitions of the judgements and derivation rules of the system, with the latter having all boundary conditions in its definition (this helps proving lemmas about the former).

Reduction and normalization predicates are defined in [UnaryNormalization.v](theories/UnaryNormalization.v).

[LogicalRelation.v](theories/LogicalRelation.v) is the definition of the logical relation, while [LogicalRelation/](theories/LogicalRelation/) contains all of its properties ([LogicalRelation/Introductions/](theories/LogicalRelation/Introductions/) contains all of the higher-order PER model lemmas, in particular that of convert in [Convert.v](theories/LogicalRelation/Introductions/Convert.v).

The fundamental lemma is in [FundamentalLemma.v](theories/FundamentalLemma.v) and finally the corollaries we are interested in are in [Corollaries.v](theories/Corollaries.v).

Building
---
Run `make -kj` to build the project.


Dependencies
---

- Rocq dev, commit 4d0c0bbceecbbc4d37755ebd139628e9ff955c13
- [Equations](https://github.com/mattam82/Coq-Equations) dev version
- [Elpi](github.com/LPCIC/coq-elpi)  >= 2.2.0
- [Sulfur]( https://anonymous.4open.science/r/rocq-sulfur-7BB0/README.md) anonymously patched version for rocq master
- GNU Make


Building with opam
---

Make sure that you have access to the dev opam repositories for rocq packages:
```
$ opam repo add rocq-core-dev https://rocq-prover.org/opam/core-dev
$ opam repo add coq-extra-dev https://coq.inria.fr/opam/extra-dev
```

then install the required packages in dev-version
```
$ opam pin add coq-core git+https://github.com/rocq-prover/rocq.git#4d0c0bbceecbbc4d37755ebd139628e9ff955c13 -n
$ opam install rocq-stdlib.dev rocq-elpi.dev rocq-equations.dev
```

Checkout the version of sulfur linked above and install it as well
```
$ cd rocq-sulfur
$ opam install .
```