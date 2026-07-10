

From Stdlib Require Import Utf8 List Arith Bool.
From EqInSProp
Require Import core unscoped AST SubstNotations RAsimpl AST_rasimpl.
From EqInSProp Require Import Util BasicAST. 
From Stdlib Require Import Setoid Morphisms Relation_Definitions.

Import ListNotations.
Import CombineNotations.

Set Default Goal Selector "!".

Open Scope subst_scope.

Definition ctx := list (level * term).

Notation "'∙'" :=
  (@nil (level * term)).

Notation "Γ ,, d" :=
  (@cons (level * term) d Γ) (at level 20, d at next level).

Notation "Γ ,,, Δ" :=
  (@List.app (level * term) Δ Γ) (at level 25, Δ at next level, left associativity).


(* the following flag switches between transport-motive and 
  the usual rule for transport+proof irrelevance as implemented in Lean *)
Parameter flag_transp : bool.

Definition with_transp_pi := flag_transp = true.
Definition with_transp_motive := flag_transp = false.

Lemma flag_transp_case : with_transp_pi \/ with_transp_motive.
Proof.
  unfold with_transp_pi, with_transp_motive.
  destruct flag_transp; eauto.
Qed.

Opaque with_transp_pi with_transp_motive.


(* the signature of axioms, represented as a list of type (= terms) *)
Parameter assm_sig : list term.


(* var in context relation *)
Reserved Notation "Γ ∋< l > x : T" (at level 50, l, x, T at next level).
Inductive varty : ctx → nat → level → term → Prop :=
| vartyO Γ l A : Γ ,, (l , A) ∋< l > 0 : S ⋅ A
| vartyS Γ i j A B x : Γ ∋< i > x : A → Γ ,, (j, B) ∋< i > S x : S ⋅ A

where "Γ ∋< l > x : T" := (varty Γ x l T).



Definition eqtype_cong l l' A a b P e  := 
  transp l' prop A a (eqtype (Ax l) (Sort l) (S ⋅ (P <[ a..])) ((S ⋅ P) <[ (var 0)..])) (eqrefl (Ax l) (Sort l) (P <[ a..])) b e.

Definition transp_of_cast l l' A a P p b e := 
  match l' with 
    | prop => transp l prop A a P p b e 
    | ty i => cast l' (P <[a..]) (P <[b..]) (eqtype_cong l' l A a b P e) p 
  end.

(* we need the translation to obs to state the axiom rule, because 
  in the case obs case we need to translate the axiom's type to obs *)
Fixpoint transp_to_cast t := 
  match t with
  | var m => var m
  | Sort _ => t
  | assm c => t
  | Pi i j A B => Pi i j (transp_to_cast A) (transp_to_cast B)
  | lam i j A B t => lam i j (transp_to_cast A) (transp_to_cast B) (transp_to_cast t)
  | app i j A B u v => app i j (transp_to_cast A) (transp_to_cast B) (transp_to_cast u) (transp_to_cast v)
  | Nat => t
  | zero => t
  | succ u => succ (transp_to_cast u)
  | rec l P pz ps t => rec l (transp_to_cast P) (transp_to_cast pz) (transp_to_cast ps) (transp_to_cast t)
  | eqtype i A a b => eqtype i (transp_to_cast A) (transp_to_cast a) (transp_to_cast b)
  | eqrefl l A a => eqrefl l (transp_to_cast A) (transp_to_cast a)
  | transp l l' A a P p b e => transp_of_cast l l' (transp_to_cast A) (transp_to_cast a) (transp_to_cast P) (transp_to_cast p) (transp_to_cast b) (transp_to_cast e)
  | cast l A B e t => cast l (transp_to_cast A) (transp_to_cast B) (transp_to_cast e) (transp_to_cast t)
  | injpi1 i j A1 A2 B1 B2 e => injpi1 i j (transp_to_cast A1) (transp_to_cast A2) (transp_to_cast B1) (transp_to_cast B2) (transp_to_cast e)
  | injpi2 i j A1 A2 B1 B2 e a2 => injpi2 i j (transp_to_cast A1) (transp_to_cast A2) (transp_to_cast B1) (transp_to_cast B2) (transp_to_cast e) (transp_to_cast a2)
  | box => box
  end.

Definition cast_of_transp l A B e t := transp (Ax l) l (Sort l) A (var 0) t B e.


Reserved Notation "Γ ▹ M ⊢< l > t : T" (at level 50, l, M, t, T at next level).
Reserved Notation "Γ ▹ M ⊢< l > t ≡ u : T" (at level 50, l, M, t, u, T at next level).
Reserved Notation "▹ M ⊢ Γ" (at level 50, Γ at next level).


(* mode for switching between observational and our type theory *)
Inductive mode := | mobs | mlean.
Inductive typing M : ctx -> level -> term → term → Prop :=

| type_var :
    ∀ Γ x l A,
      ▹ M ⊢ Γ ->
      Γ ∋< l > x : A →
      Γ ▹ M ⊢< l > (var x) : A

| type_sort :
    ∀ Γ l,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< Ax (Ax l) > Sort l : Sort (Ax l)

| type_assm :
    ∀ Γ c A,
      ▹ M ⊢ Γ ->
      nth_error assm_sig c = Some A ->
      (* if we are in cicobs, we need to translate occurrences of transp to cast in the axiom *)
      let A' := match M with | mlean => A | mobs => transp_to_cast A end in
      ∙ ▹ M ⊢< Ax prop > A' : Sort prop ->
      Γ ▹ M ⊢< prop > assm c : A'

| type_pi :
    ∀ Γ i j A B,
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B : Sort j →
      Γ ▹ M ⊢< Ax (Ru i j) > Pi i j A B : Sort (Ru i j)


| type_lam :
    ∀ Γ i j A B t,
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B : Sort j →
      Γ ,, (i , A) ▹ M ⊢< j > t : B →
      Γ ▹ M ⊢< Ru i j > lam i j A B t : Pi i j A B

| type_app :
    ∀ Γ i j A B t u,
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B : Sort j →
      Γ ▹ M ⊢< Ru i j > t : Pi i j A B →
      Γ ▹ M ⊢< i > u : A →
      Γ ▹ M ⊢< j > app i j A B  t u : B <[ u .. ]

| type_nat :
    ∀ Γ,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< ty 1 > Nat : Sort (ty 0)

| type_zero :
    ∀ Γ,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< ty 0 > zero : Nat

| type_succ :
    ∀ Γ t,
      Γ ▹ M ⊢< ty 0 > t : Nat ->
      Γ ▹ M ⊢< ty 0 > succ t : Nat

| type_rec :
    ∀ Γ l P p_zero p_succ t,
      Γ ,, (ty 0 , Nat) ▹ M ⊢< Ax l > P : Sort l ->
      Γ ▹ M ⊢< l > p_zero : P <[ zero .. ] ->
      Γ ,, (ty 0 , Nat) ,, (l , P) ▹ M ⊢< l > p_succ : P <[ (succ (var 1)) .: (shift >> (shift >> var)) ] ->
      Γ ▹ M ⊢< ty 0 > t : Nat ->
      Γ ▹ M ⊢< l > rec l P p_zero p_succ t : P <[ t .. ]


| type_eqtype :
    ∀ Γ n A a b,
    Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
    Γ ▹ M ⊢< ty n > a : A ->
    Γ ▹ M ⊢< ty n > b : A ->
    Γ ▹ M ⊢< Ax prop > eqtype (ty n) A a b : Sort prop

| type_eqrefl :
    ∀ Γ n A a,
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ▹ M ⊢< ty n > a : A ->
      Γ ▹ M ⊢< prop > eqrefl (ty n) A a : eqtype (ty n) A a a

| type_transp :
    ∀ Γ n A a P p b e,
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ▹ M ⊢< ty n > a : A ->
      Γ ,, (ty n , A) ▹ M ⊢< Ax prop > P : Sort prop ->
      Γ ▹ M ⊢< prop > p : P <[a..] ->
      Γ ▹ M ⊢< ty n > b : A ->
      Γ ▹ M ⊢< prop > e : eqtype (ty n) A a b ->
      Γ ▹ M ⊢< prop > transp (ty n) prop A a P p b e : P <[b..]

| type_transp_ty :
    ∀ Γ n m A a P p b e,
      M = mlean ->
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ▹ M ⊢< ty n > a : A ->
      Γ ,, (ty n , A) ▹ M ⊢< Ax (ty m) > P : Sort (ty m) ->
      Γ ▹ M ⊢< ty m > p : P <[a..] ->
      Γ ▹ M ⊢< ty n > b : A ->
      Γ ▹ M ⊢< prop > e : eqtype (ty n) A a b ->
      Γ ▹ M ⊢< ty m > transp (ty n) (ty m) A a P p b e : P <[b..]

| type_cast :
  ∀ Γ i A B e a,
    M = mobs ->
    Γ ▹ M ⊢< Ax i > A : Sort i ->
    Γ ▹ M ⊢< Ax i > B : Sort i ->
    Γ ▹ M ⊢< prop > e : eqtype (Ax i) (Sort i) A B ->
    Γ ▹ M ⊢< i > a : A ->
    Γ ▹ M ⊢< i > cast i A B e a : B

| type_injpi1 :
  ∀ Γ i n A1 A2 B1 B2 e,
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< prop > injpi1 i (ty n) A1 A2 B1 B2 e : eqtype (Ax i) (Sort i) A2 A1

(* we have two variants of type_injpi2, because in the case of M = mlean we need to replace cast by its definition from transp *)

| type_injpi2 :
  ∀ Γ i n A1 A2 B1 B2 e a2, 
    M = mobs ->  
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< i > a2 : A2 ->
    let a1 := cast i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    Γ ▹ M ⊢< prop > injpi2 i (ty n) A1 A2 B1 B2 e a2 : eqtype (Ax (ty n)) (Sort (ty n)) (B1<[a1..]) (B2 <[a2..])

| type_injpi2_transp :
  ∀ Γ i n A1 A2 B1 B2 e a2,    
    M = mlean ->  
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< i > a2 : A2 ->
    let a1 := cast_of_transp i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    Γ ▹ M ⊢< prop > injpi2 i (ty n) A1 A2 B1 B2 e a2 : eqtype (Ax (ty n)) (Sort (ty n)) (B1<[a1..]) (B2 <[a2..])

| type_conv :
    ∀ Γ l A B t,
      Γ ▹ M ⊢< l > t : A ->
      Γ ▹ M ⊢< Ax l > A ≡ B : Sort l ->
      Γ ▹ M ⊢< l > t : B

with ctx_typing M : ctx -> Prop :=
| ctx_nil :
      ▹ M ⊢ ∙

| ctx_cons :
    ∀ Γ l A,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< Ax l > A : Sort l ->
      ▹ M ⊢ (Γ ,, (l , A))

with conversion M : ctx -> level -> term -> term -> term -> Prop :=

| conv_var :
    ∀ Γ x l A,
      Γ ∋< l > x : A →
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< l > var x ≡ var x : A

| conv_sort :
    ∀ Γ l,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< Ax (Ax l) > Sort l ≡ Sort l : Sort (Ax l)

| conv_assm :
    ∀ Γ c A,
      ▹ M ⊢ Γ ->
      nth_error assm_sig c = Some A ->
      let A' := match M with | mlean => A | mobs => transp_to_cast A end in
      ∙ ▹ M ⊢< Ax prop > A' : Sort prop ->
      Γ ▹ M ⊢< prop > assm c ≡ assm c : A'


| conv_pi :
    ∀ Γ i j A B A' B',
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B ≡ B' : Sort j →
      Γ ▹ M ⊢< Ax (Ru i j) > Pi i j A B ≡ Pi i j A' B' : Sort (Ru i j)

| conv_lam :
    ∀ Γ i j A B t A' B' t',
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B ≡ B': Sort j →
      Γ ,, (i , A) ▹ M ⊢< j > t ≡ t' : B →
      Γ ▹ M ⊢< Ru i j > lam i j A B t ≡ lam i j A' B' t' : Pi i j A B

| conv_app :
    ∀ Γ i j A B t u A' B' t' u',
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B ≡ B': Sort j →
      Γ ▹ M ⊢< Ru i j > t ≡ t' : Pi i j A B →
      Γ ▹ M ⊢< i > u : A →
      Γ ▹ M ⊢< i > u' : A' →
      Γ ▹ M ⊢< i > u ≡ u' : A →
      Γ ▹ M ⊢< j > app i j A B t u ≡ app i j A' B' t' u' : B <[ u .. ]


| conv_nat :
    ∀ Γ,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< ty 1 > Nat ≡ Nat : Sort (ty 0)

| conv_zero :
    ∀ Γ,
      ▹ M ⊢ Γ ->
      Γ ▹ M ⊢< ty 0 > zero ≡ zero : Nat

| conv_succ :
    ∀ Γ t t',
      Γ ▹ M ⊢< ty 0 > t ≡ t' : Nat ->
      Γ ▹ M ⊢< ty 0 > succ t ≡ succ t' : Nat

| conv_rec :
    ∀ Γ l P p_zero p_succ t P' p_zero' p_succ' t',
      Γ ,, (ty 0 , Nat) ▹ M ⊢< Ax l > P : Sort l ->
      Γ ,, (ty 0 , Nat) ▹ M ⊢< Ax l > P ≡ P' : Sort l ->
      Γ ▹ M ⊢< l > p_zero ≡ p_zero' : P <[ zero .. ] ->
      Γ ,, (ty 0 , Nat) ,, (l , P) ▹ M ⊢< l > p_succ ≡ p_succ' : P <[ (succ (var 1)) .: (shift >> (shift >> var)) ] ->
      Γ ▹ M ⊢< ty 0 > t ≡ t' : Nat ->
      Γ ▹ M ⊢< l > rec l P p_zero p_succ t ≡ rec l P' p_zero' p_succ' t' : P <[ t .. ]

| conv_eqtype :
    ∀ Γ n A A' a a' b b',
    Γ ▹ M ⊢< Ax (ty n) > A ≡ A' : Sort (ty n) ->
    Γ ▹ M ⊢< ty n > a ≡ a' : A ->
    Γ ▹ M ⊢< ty n > b ≡ b' : A ->
    Γ ▹ M ⊢< Ax prop > eqtype (ty n) A a b ≡ eqtype (ty n) A' a' b' : Sort prop

| conv_eqrefl :
  ∀ n Γ A A' a a',
    Γ ▹ M ⊢< Ax (ty n) > A ≡ A' : Sort (ty n) ->
    Γ ▹ M ⊢< ty n > a ≡ a' : A ->
    Γ ▹ M ⊢< prop > eqrefl (ty n) A a ≡ eqrefl (ty n) A' a' : eqtype (ty n) A a a

| conv_transp :
    ∀ Γ n A A' a a' P P' p p' b b' e e' ,
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ▹ M ⊢< Ax (ty n) > A ≡ A' : Sort (ty n) ->
      Γ ▹ M ⊢< ty n > a ≡ a' : A ->
      Γ ,, (ty n , A) ▹ M ⊢< Ax prop > P ≡ P' : Sort prop ->
      Γ ▹ M ⊢< prop > p ≡ p' : P <[a..] ->
      Γ ▹ M ⊢< ty n > b ≡ b' : A ->
      Γ ▹ M ⊢< prop > e ≡ e' : eqtype (ty n) A a b ->
      Γ ▹ M ⊢< prop > transp (ty n) prop A a P p b e ≡ transp (ty n) prop A' a' P' p' b' e' : P <[b..]

| conv_transp_ty :
    ∀ Γ n m A A' a a' P P' p p' b b' e e' ,
      M = mlean ->
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ▹ M ⊢< Ax (ty n) > A ≡ A' : Sort (ty n) ->
      Γ ▹ M ⊢< ty n > a ≡ a' : A ->
      Γ ,, (ty n , A) ▹ M ⊢< Ax (ty m) > P ≡ P' : Sort (ty m) ->
      Γ ▹ M ⊢< (ty m) > p ≡ p' : P <[a..] ->
      Γ ▹ M ⊢< ty n > b ≡ b' : A ->
      Γ ▹ M ⊢< prop > e ≡ e' : eqtype (ty n) A a b ->
      Γ ▹ M ⊢< (ty m) > transp (ty n) (ty m) A a P p b e ≡ transp (ty n) (ty m) A' a' P' p' b' e' : P <[b..]

| conv_cast :
  ∀ Γ i A A' B B' e e' a a',
    M = mobs ->
    Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i ->
    Γ ▹ M ⊢< Ax i > B ≡ B' : Sort i ->
    Γ ▹ M ⊢< prop > e : eqtype (Ax i) (Sort i) A B ->
    Γ ▹ M ⊢< prop > e' : eqtype (Ax i) (Sort i) A' B' ->
    Γ ▹ M ⊢< prop > e ≡ e' : eqtype (Ax i) (Sort i) A B ->
    Γ ▹ M ⊢< i > a ≡ a' : A ->
    Γ ▹ M ⊢< i > cast i A B e a ≡ cast i A' B' e' a' : B

| conv_injpi1 :
  ∀ Γ i n A1 A1' A2 A2' B1 B1' B2 B2' e e',
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ▹ M ⊢< Ax i > A1 ≡ A1' : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 ≡ B1' : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ▹ M ⊢< Ax i > A2 ≡ A2' : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 ≡ B2' : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e ≡ e' : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< prop > injpi1 i (ty n) A1 A2 B1 B2 e ≡ injpi1 i (ty n) A1' A2' B1' B2' e' : eqtype (Ax i) (Sort i) A2 A1

| conv_injpi2 :
  ∀ Γ i n A1 A1' A2 A2' B1 B1' B2 B2' e e' a2 a2',
    M = mobs ->  
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ▹ M ⊢< Ax i > A1 ≡ A1' : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 ≡ B1' : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ▹ M ⊢< Ax i > A2 ≡ A2' : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 ≡ B2' : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e ≡ e' : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< i > a2 ≡ a2' : A2 ->
    let a1 := cast i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    Γ ▹ M ⊢< prop > injpi2 i (ty n) A1 A2 B1 B2 e a2 ≡ injpi2 i (ty n) A1' A2' B1' B2' e' a2' : eqtype (Ax (ty n)) (Sort (ty n)) (B1<[a1..]) (B2 <[a2..])

| conv_injpi2_transp :
  ∀ Γ i n A1 A1' A2 A2' B1 B1' B2 B2' e e' a2 a2',
    M = mlean ->  
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ▹ M ⊢< Ax i > A1 ≡ A1' : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 ≡ B1' : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ▹ M ⊢< Ax i > A2 ≡ A2' : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 ≡ B2' : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e ≡ e' : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< i > a2 ≡ a2' : A2 ->
    let a1 := cast_of_transp i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    Γ ▹ M ⊢< prop > injpi2 i (ty n) A1 A2 B1 B2 e a2 ≡ injpi2 i (ty n) A1' A2' B1' B2' e' a2' : eqtype (Ax (ty n)) (Sort (ty n)) (B1<[a1..]) (B2 <[a2..])

| conv_cast_refl :
    ∀ Γ i A B e a,
      M = mobs ->
      Γ ▹ M ⊢< Ax i > A : Sort i ->
      Γ ▹ M ⊢< Ax i > B : Sort i ->
      Γ ▹ M ⊢< Ax i > A ≡ B : Sort i ->
      Γ ▹ M ⊢< prop > e : eqtype (Ax i) (Sort i) A B ->  
      Γ ▹ M ⊢< i > a : A ->
      Γ ▹ M ⊢< i > cast i A B e a ≡ a : B


| conv_transp_refl :
    ∀ Γ n m A a b P p e,
      M = mlean ->
      with_transp_pi ->
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ,, (ty n , A) ▹ M ⊢< Ax (ty m) > P : Sort (ty m) ->
      Γ ▹ M ⊢< ty m > p : P <[a..] ->
      Γ ▹ M ⊢< prop > e : eqtype (ty n) A a b ->
      Γ ▹ M ⊢< ty n > a : A ->
      Γ ▹ M ⊢< ty n > b : A ->
      Γ ▹ M ⊢< ty n > a ≡ b : A ->
      Γ ▹ M ⊢< ty m > transp (ty n) (ty m) A a P p b e ≡ p : P <[b..]

| conv_transp_motive :
    ∀ Γ n m A a b P p e,
      M = mlean ->
      with_transp_motive ->
      Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n) ->
      Γ ,, (ty n , A) ▹ M ⊢< Ax (ty m) > P : Sort (ty m) ->
      Γ ▹ M ⊢< ty m > p : P <[a..] ->
      Γ ▹ M ⊢< prop > e : eqtype (ty n) A a b ->
      Γ ▹ M ⊢< ty n > a : A ->
      Γ ▹ M ⊢< ty n > b : A ->
      Γ ▹ M ⊢< Ax (ty m) > P<[a..] : Sort (ty m) ->
      Γ ▹ M ⊢< Ax (ty m) > P<[b..] : Sort (ty m) ->
      Γ ▹ M ⊢< Ax (ty m) > P<[a..] ≡ P<[b..] : Sort (ty m) ->
      Γ ▹ M ⊢< ty m > transp (ty n) (ty m) A a P p b e ≡ p : P <[b..]

| conv_cast_pi :
  ∀ Γ i n A1 A2 B1 B2 a2 e f,
    M = mobs ->
    Γ ▹ M ⊢< Ax i > A1 : Sort i ->
    Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 : Sort (ty n) ->
    Γ ▹ M ⊢< Ax i > A2 : Sort i ->
    Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 : Sort (ty n) ->
    Γ ▹ M ⊢< prop > e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ▹ M ⊢< Ru i (ty n) > f : Pi i (ty n) A1 B1 ->
    Γ ▹ M ⊢< i > a2 : A2 ->
    let a1 := cast i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    let f_a1 := app i (ty n) A1 B1 f a1 in
    let cast_f_a1 := cast (ty n) (B1 <[a1..]) (B2 <[a2..]) (injpi2 i (ty n) A1 A2 B1 B2 e a2) f_a1 in
    Γ ▹ M ⊢< ty n >
      app i (ty n) A2 B2 (cast (Ru i (ty n)) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) e f) a2 ≡ cast_f_a1 : B2<[a2..]


| conv_conv :
    ∀ Γ l A B t t',
      Γ ▹ M ⊢< l > t ≡ t' : A ->
      Γ ▹ M ⊢< Ax l > A ≡ B : Sort l ->
      Γ ▹ M ⊢< l > t ≡ t' : B

| conv_irrel :
    ∀ Γ A t t',
      Γ ▹ M ⊢< prop > t : A ->
      Γ ▹ M ⊢< prop > t' : A ->
      Γ ▹ M ⊢< prop > t ≡ t' : A

| conv_beta :
    ∀ Γ i j A B t u,
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B : Sort j →
      Γ ,, (i , A) ▹ M ⊢< j > t : B →
      Γ ▹ M ⊢< i > u : A →
      Γ ▹ M ⊢< j > app i j A B (lam i j A B t) u ≡ t <[ u .. ] : B <[ u .. ]

| conv_eta :
    ∀ Γ i j A B t u,
      Γ ▹ M ⊢< Ax i > A : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B : Sort j →
      Γ ▹ M ⊢< Ru i j > t : Pi i j A B →
      Γ ▹ M ⊢< Ru i j > u : Pi i j A B →
      let t_app_x := app i j (S ⋅ A) ((up_ren S) ⋅ B) (S ⋅ t) (var 0) in
      let u_app_x := app i j (S ⋅ A) ((up_ren S) ⋅ B) (S ⋅ u) (var 0) in
      Γ ,, (i , A) ▹ M ⊢< j > t_app_x ≡ u_app_x : B →
      Γ ▹ M ⊢< Ru i j > t ≡ u : Pi i j A B

| conv_rec_zero :
    ∀ Γ l P p_zero p_succ,
      Γ ,, (ty 0 , Nat) ▹ M ⊢< Ax l > P : Sort l ->
      Γ ▹ M ⊢< l > p_zero : P <[ zero .. ] ->
      Γ ,, (ty 0 , Nat) ,, (l , P) ▹ M ⊢< l > p_succ : P <[ (succ (var 1)) .: (shift >> (shift >> var)) ]  ->
      Γ ▹ M ⊢< l > rec l P p_zero p_succ zero ≡ p_zero : P <[ zero .. ]

| conv_rec_succ :
    ∀ Γ l P p_zero p_succ t,
      Γ ,, (ty 0 , Nat) ▹ M ⊢< Ax l > P : Sort l ->
      Γ ▹ M ⊢< l > p_zero : P <[ zero .. ] ->
      Γ ,, (ty 0 , Nat) ,, (l , P) ▹ M ⊢< l > p_succ : P <[ (succ (var 1)) .: (shift >> (shift >> var)) ]  ->
      Γ ▹ M ⊢< ty 0 > t : Nat ->
      Γ ▹ M ⊢< l > rec l P p_zero p_succ (succ t) ≡
          p_succ <[(rec l P p_zero p_succ t) .: t ..] : P <[ (succ t) .. ]

| conv_sym :
    ∀ Γ l t u A,
      Γ ▹ M ⊢< l > t ≡ u : A ->
      Γ ▹ M ⊢< l > u ≡ t : A

| conv_trans :
    ∀ Γ l t u v A,
      Γ ▹ M ⊢< l > t ≡ u : A ->
      Γ ▹ M ⊢< l > u ≡ v : A ->
      Γ ▹ M ⊢< l > t ≡ v : A

where "Γ ▹ M ⊢< l > t : A" := (typing M Γ l t A)
and   "▹ M ⊢ Γ" := (ctx_typing M Γ)
and   "Γ ▹ M ⊢< l > t ≡ u : A" := (conversion M Γ l t u A).

Scheme typing_mut := Induction for typing Sort Prop
with conversion_mut := Induction for conversion Sort Prop.
Combined Scheme typing_mutind from typing_mut, conversion_mut.


Scheme type_mut := Induction for typing Sort Prop
with conv_mut := Induction for conversion Sort Prop
with ctx_mut := Induction for ctx_typing Sort Prop.
Combined Scheme type_conv_ctx_mut from type_mut, conv_mut, ctx_mut.


(* we suppose all axioms are well-typed in mlean, we will see 
  later that this implies that their translation to mobs 
  is also well-typed *)
Axiom assm_well_typed : forall c A,
  nth_error assm_sig c = Some A ->
  ∙ ▹ mlean ⊢< Ax prop > A : Sort prop.


(* renamings *)
Reserved Notation "Γ ⊢r ρ : Δ" (at level 50, ρ, Δ at next level).

Inductive WellRen (Γ : ctx) (ρ : nat → nat) : ctx → Prop :=
| well_rempty : Γ ⊢r ρ : ∙
| well_rcons Δ l A :
  Γ ⊢r (↑ >> ρ) : Δ →
  Γ ∋< l > ρ 0 : (S >> ρ) ⋅ A →
  Γ ⊢r ρ : Δ ,, (l , A)
where "Γ ⊢r ρ : Δ" := (WellRen Γ ρ Δ).

(* substitutions *)
Reserved Notation "Γ ▹ M ⊢s σ : Δ" (at level 50, M, σ, Δ at next level).

Reserved Notation "Γ ▹ M ⊢s σ ≡ τ : Δ" (at level 50, M, σ, τ, Δ at next level).

Inductive WellSubst (Γ : ctx) (M : mode) : ctx -> (nat -> term) -> Prop :=
| well_sempty (σ : nat -> term) :
  Γ ▹ M ⊢s σ : ∙
| well_scons (σ : nat -> term) (Δ : ctx) l (A : term) :
  Γ ▹ M ⊢s (↑ >> σ) : Δ ->
  Γ ▹ M ⊢< l > σ 0 : A <[↑ >> σ] ->
  Γ ▹ M ⊢s σ : (Δ ,, (l , A))
where "Γ ▹ M ⊢s σ : Δ" := (WellSubst Γ M Δ σ).

Inductive ConvSubst (Γ : ctx) M : ctx -> (nat -> term) -> (nat -> term) -> Prop :=
| conv_sempty (σ τ : nat -> term) : Γ ▹ M ⊢s σ ≡ τ : ∙
| conv_scons (σ τ : nat -> term) (Δ : ctx) l A :
  Γ ▹ M ⊢s (↑ >> σ) ≡ (↑ >> τ) : Δ ->
  Γ ▹ M ⊢< l > σ var_zero ≡ τ var_zero: A <[↑ >> σ] ->
  Γ ▹ M ⊢s σ ≡ τ : Δ ,, (l , A)
where "Γ ▹ M ⊢s σ ≡ τ : Δ" := (ConvSubst Γ M Δ σ τ).

(* context conversion *)

Reserved Notation "▹ M ⊢ Γ ≡ Δ" (at level 50, Δ at next level).
Inductive ConvCtx M :ctx -> ctx -> Prop :=
| conv_cempty : ▹ M ⊢ ∙ ≡ ∙
| conv_ccons Γ A Δ B l :
  ▹ M ⊢ Γ ≡ Δ ->
  Γ ▹ M ⊢< Ax l > A ≡ B : Sort l ->
  ▹ M ⊢ (Γ ,, ( l , A)) ≡ (Δ ,, (l , B))
where "▹ M ⊢ Γ ≡ Δ" := (ConvCtx M Γ Δ).


(* More notations *)

Notation "Γ ⊢d< l > t : T" := 
  (typing mobs Γ l t T)
  (at level 50, l, t, T at next level).
Notation "Γ ⊢d< l > t ≡ u : T" := 
  (conversion mobs Γ l t u T)
  (at level 50, l, t, u, T at next level).
Notation "⊢d Γ" := 
  (ctx_typing mobs Γ)
  (at level 50, Γ at next level).
Notation "Γ ⊢ds σ : Δ" := 
  (WellSubst Γ mobs Δ σ)
  (at level 50, σ, Δ at next level).
Notation "Γ ⊢ds σ ≡ τ : Δ" := 
  (ConvSubst Γ mobs Δ σ τ)
  (at level 50, σ, τ, Δ at next level).
Notation "⊢d Γ ≡ Δ" := 
  (ConvCtx mobs Γ Δ)
  (at level 50, Γ, Δ at next level).


Notation "Γ ⊢p< l > t : T" := 
  (typing mlean Γ l t T)
  (at level 50, l, t, T at next level).
Notation "Γ ⊢p< l > t ≡ u : T" := 
  (conversion mlean Γ l t u T)
  (at level 50, l, t, u, T at next level).
Notation "⊢p Γ" := 
  (ctx_typing mlean Γ)
  (at level 50, Γ at next level).
Notation "Γ ⊢ps σ : Δ" := 
  (WellSubst Γ mlean Δ σ)
  (at level 50, σ, Δ at next level).
Notation "Γ ⊢ps σ ≡ τ : Δ" := 
  (ConvSubst Γ mlean Δ σ τ)
  (at level 50, σ, τ, Δ at next level).
Notation "⊢p Γ ≡ Δ" := 
  (ConvCtx mlean Γ Δ)
  (at level 50, Γ, Δ at next level).  

(* Scoping *)

Fixpoint scoped n t :=
  match t with
  | var m => m <? n
  | Sort _ => true
  | assm c => true
  | Pi i j A B => scoped n A && scoped (S n) B
  | lam i j A B t => scoped n A && scoped (S n) B && scoped (S n) t
  | app i j A B u v => scoped n A && scoped (S n) B && scoped n u && scoped n v
  | Nat => true
  | zero => true
  | succ k => scoped n k
  | rec _ P pz ps t =>
    scoped (S n) P && scoped n pz && scoped (S (S n)) ps && scoped n t
  | eqtype _ A a b => scoped n A && scoped n a && scoped n b
  | eqrefl l A a => scoped n A && scoped n a
  | transp _ l A a P p b e =>
    scoped n A && scoped n a && scoped (S n) P && scoped n p && scoped n b &&
    scoped n e
  | cast _ A B e t => scoped n A && scoped n B && scoped n e && scoped n t
  | injpi1 i j A1 A2 B1 B2 e =>
    scoped n A1 && scoped n A2 && scoped (S n) B1 && scoped (S n) B2 &&
    scoped n e
  | injpi2 i j A1 A2 B1 B2 e a2 =>
    scoped n A1 && scoped n A2 && scoped (S n) B1 && scoped (S n) B2 &&
    scoped n e && scoped n a2
  | box => true
  end.

Notation closed t := (scoped 0 t).
