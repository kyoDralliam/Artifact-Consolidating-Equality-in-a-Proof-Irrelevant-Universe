# Artifact of Consolidating Equality in a Proof Irrelevant Universe

This artifact contains:
- The submitted paper with its omitted appendices
- The Rocq examples from sections 2 and 3 in Examples/Examples.v
- The mechanized formalization of decidability of conversion in the folder DecideConv
- The mechanized formalization of decidability of conversion using the rule TranspIrr instead of TranspMotive in the folder DecideConvTranspIrr
- The mechanized formalization of propositional canonicity and correctness of erasure in the folder PropCanon, for both theories with TranspIrr and TranspMotive


Our implementation of the rule TranspMotive in the rocq prover is provided in the following PR which is included in the 9.3 release:

https://github.com/rocq-prover/rocq/pull/22150

## Requirements

For the examples:

- Rocq version 9.3
- Rocq's Stdlib in version master

For the proof of decidability of conversion, we additionally need:

- Equations
- coq-elpi
- rocq-sulfur (version 0.1)


### Installation instructions with opam

If required, initialize opam and create a fresh opam switch
```
$ opam init
$ opam update
$ opam switch create transpmotive-env 4.14.4
$ eval $(opam env)
```
Add the required repository for the libraries.
```
$ opam repo add rocq-released https://rocq-prover.org/opam/released
$ opam repo add rocq-extra-dev https://rocq-prover.org/opam/extra-dev
```
Install the required version of rocq and the libraries
```
$ opam install coq.9.3.0 rocq-equations rocq-elpi "dune<3.24" rocq-sulfur.0.1
```
Finally, to compile all the projects at once, run
```
$ make
```

### Build instructions

From the toplevel directory of the artifact, issue
```
$ make
```

which will compile the examples, the proof of propositional canonicity and the proofs of decidability of conversion with the rule transpmotive and with the rule transpirr.

### Navigating the proofs

The rocq code can be navigated with either emacs and [proof general](https://proofgeneral.github.io/), vscode/vscodium with the [vsrocq plugin](https://github.com/rocq-prover/vsrocq) or rocqide which can installed with
```
$ opam pin add rocqide
```

## Correspondence between paper and artifact

### Formalization in folder DecideConv

We refer to the folder DecideConvTranspIrr for the proof of decidability of conversion for the rule TranspIrr (used in Lean).

#### Section 4 (decidability of conversion for TT_sEq)

The development of this folder is axiom-free which can be checked by printing the assumptions of the lemma `conv_dec` stating the decidability of conversion in `DecideConv/theories/Corollaries.v`.

We refer to Appendix C for a detailed comparison of the technical differences between the paper and the formalization of decidability of conversion.

We list here the correspondences for the figure, lemmas and theorems of the paper with the code.

- Decidability of the equality of terms (hence normal forms): [DecideConv/theories/Syntax.v#L72](DecideConv/theories/Syntax.v#L72)
- Stability of neutral terms by conversion: [DecideConv/theories/UnaryNormalization.v#L724](DecideConv/theories/UnaryNormalization.v#L724)
- Soundness wrt conversion: [DecideConv/theories/UnaryNormalization.v#L1034](DecideConv/theories/UnaryNormalization.v#L1034)
- Stability of normal forms by injective renaming: [DecideConv/theories/UnaryNormalization.v#L510](DecideConv/theories/UnaryNormalization.v#L510)
- Determinism: [DecideConv/theories/UnaryNormalization.v#L779](DecideConv/theories/UnaryNormalization.v#L779)
- Definition of the logical relation: [DecideConv/theories/LogicalRelation.v#L102](DecideConv/theories/LogicalRelation.v#L102)
- Reify-Reflect: [DecideConv/theories/LogicalRelation/ReifyReflect.v#L186](DecideConv/theories/LogicalRelation/ReifyReflect.v#L186)
- Symmetry of the logical relation: [DecideConv/theories/LogicalRelation/Symmetry.v#L7](DecideConv/theories/LogicalRelation/Symmetry.v#L7)
- Transitivity of the logical relation: [DecideConv/theories/LogicalRelation/Transitivity.v#L7](DecideConv/theories/LogicalRelation/Transitivity.v#L7)
- Transport for the logical relation: [DecideConv/theories/LogicalRelation/Transitivity.v#L8](DecideConv/theories/LogicalRelation/Transitivity.v#L8)
- Stability of the logical relation by injective renaming: [DecideConv/theories/LogicalRelation/Weakening.v#L6](DecideConv/theories/LogicalRelation/Weakening.v#L6)
- Stability of the logical relation by forward reduction: [DecideConv/theories/LogicalRelation/Reduction.v#L8](DecideConv/theories/LogicalRelation/Reduction.v#L8)
- Stability of the logical relation by anti-reduction: [DecideConv/theories/LogicalRelation/Reduction.v#L34](DecideConv/theories/LogicalRelation/Reduction.v#L34)
- Reducibility of convert: [DecideConv/theories/LogicalRelation/Introductions/Convert.v#L1587](DecideConv/theories/LogicalRelation/Introductions/Convert.v#L1587)
- Reducibility of transp: [DecideConv/theories/LogicalRelation/Introductions/IdType.v#L190](DecideConv/theories/LogicalRelation/Introductions/IdType.v#L190)
- Fundamental lemma: [DecideConv/theories/LogicalRelation/FundamentalLemma.v#L1072](DecideConv/theories/LogicalRelation/FundamentalLemma.v#L1072)
- Reducibility of well-formed judgements (corollary of the fundamental lemma): [DecideConv/theories/Corollaries.v#L10](DecideConv/theories/Corollaries.v#L10)
- Decidability of conversion: [DecideConv/theories/Corollaries.v#L455](DecideConv/theories/Corollaries.v#L455)
- Absence of transient neutrals: [DecideConv/theories/Corollaries.v#L495](DecideConv/theories/Corollaries.v#L495)
- Injectivity of type formers: [DecideConv/theories/Corollaries.v#L175](DecideConv/theories/Corollaries.v#L175)

### Formalization in folder PropCanon

In this formalization, we parametrize the development by a global boolean `flag_transp : bool` in Typing.v which allows to switch between TranspIrr (used in Lean) and transpMotive (our stronger rule).

By printing the assumptions of correctness of erasure (which depends on all other major results shown before in Secs 5 and 6) we can verify that we only have the following parameters and axioms:
(1) the boolean `flag_transp : bool` for switching between the rules, that we have just described;
(2) the signature `assm_sig : list term` along with the assumption of well-typedness `assm_well_typed`;
(3) the axioms stating Assumption A (`sort_neq_pi`, `pi_sort_inj`, `nat_neq_sort`, `nat_neq_pi`);
(4) the properties justified internally in HEqInternal, that are postulated externally in HEqExternal (the majority of the entries in the printed list).

#### Propositional canonicity (Section 5)

- Rules for CICobs: [PropCanon/theories/Typing.v#L98](PropCanon/theories/Typing.v#L98)
- Injection into CICobs: [PropCanon/theories/TranslationToObs.v#L207](PropCanon/theories/TranslationToObs.v#L207)
- Weak-head reduction in CICobs: [PropCanon/theories/Reduction.v#L22](PropCanon/theories/Reduction.v#L22)
- Evaluation in CICobs: [PropCanon/theories/Fundamental.v#L140](PropCanon/theories/Fundamental.v#L140)
- Assumption A: [PropCanon/theories/FundamentalCast.v#L24](PropCanon/theories/FundamentalCast.v#L24)
- Canonicity for CICobs: [PropCanon/theories/Fundamental.v#L217](PropCanon/theories/Fundamental.v#L217)
- Decoration relation: [PropCanon/theories/CDecoration.v#L17](PropCanon/theories/CDecoration.v#L17)
- Coherence: [PropCanon/theories/CDecoration.v#L563](PropCanon/theories/CDecoration.v#L563)
- Decorating translation: [PropCanon/theories/CTranslation.v#L1494](PropCanon/theories/CTranslation.v#L1494)
- Conservativity: [PropCanon/theories/CTranslation.v#L2401](PropCanon/theories/CTranslation.v#L2401)
- Propositional canonicity: [PropCanon/theories/CTranslation.v#L2437](PropCanon/theories/CTranslation.v#L2437)

#### Correctness of erasure (Section 6)]

- Target language: [PropCanon/theories/Erasure.v#L16](PropCanon/theories/Erasure.v#L16)
- Erasure function: [PropCanon/theories/Erasure.v#L59](PropCanon/theories/Erasure.v#L59)
- Evaluation in target language: [PropCanon/theories/Erasure.v#L415](PropCanon/theories/Erasure.v#L415)
- Correctness of erasure: [PropCanon/theories/Erasure.v#L473](PropCanon/theories/Erasure.v#L473)
