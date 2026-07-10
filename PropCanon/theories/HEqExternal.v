From Stdlib Require Import Utf8 List Arith Bool Lia.
From EqInSProp Require Import
core unscoped AST SubstNotations RAsimpl AST_rasimpl
Util BasicAST Typing BasicMetaTheory Fundamental.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
Require Import Equations.Prop.DepElim.
From Equations Require Import Equations.

Set Default Goal Selector "!".

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.

(* the following axioms are justified in the file HEq.v *)

Axiom heq : level -> term -> term -> term -> term -> term.

Axiom heq_ren : forall ρ l A B a e,
  ρ ⋅ (heq l A B a e) = heq l (ρ ⋅ A) (ρ ⋅ B) (ρ ⋅ a) (ρ ⋅ e).

Axiom heq_subst : forall σ l A B a e,
  (heq l A B a e)<[σ] = heq l (A<[σ]) (B<[σ]) (a<[σ]) (e<[σ]).

Axiom type_heq : forall Γ l A B a b,
  Γ ⊢p< Ax l > A : Sort l →
  Γ ⊢p< Ax l > B : Sort l →
  Γ ⊢p< l > a : A →
  Γ ⊢p< l > b : B →
  Γ ⊢p< ty 0 > heq l A B a b : Sort prop.

Axiom conv_heq : forall Γ l A B a b A' B' a' b',
  Γ ⊢p< Ax l > A ≡ A' : Sort l →
  Γ ⊢p< Ax l > B ≡ B' : Sort l →
  Γ ⊢p< l > a ≡ a' : A →
  Γ ⊢p< l > b ≡ b' : B →
  Γ ⊢p< ty 0 > heq l A B a b ≡ heq l A' B' a' b' : Sort prop.


Axiom heq_refl : level -> term -> term -> term.

Axiom ren_heq_refl : forall ρ l A a, ρ ⋅ (heq_refl l A a) = heq_refl l (ρ ⋅ A) (ρ ⋅ a).

Axiom type_heq_refl : forall Γ l A a,
  Γ ⊢p< Ax l > A : Sort l →
  Γ ⊢p< l > a : A →
  Γ ⊢p< prop > heq_refl l A a : heq l A A a a.



(* because heq at l = prop is True, we also have the following *)
Axiom true : term.
Axiom type_true_heq : forall Γ A B a b,
  Γ ⊢p< Ax prop > A : Sort prop →
  Γ ⊢p< Ax prop > B : Sort prop →
  Γ ⊢p< prop > a : A →
  Γ ⊢p< prop > b : B →
  Γ ⊢p< prop > true : heq prop A B a b.


Axiom heq_pi : level -> level -> term -> term -> term -> term -> term -> term -> term.

Axiom type_heq_pi : forall Γ i j A1 A2 B1 B2 p q,
  Γ ⊢p< Ax i > A1 : Sort i ->
  Γ ⊢p< Ax i > A2 : Sort i ->
  Γ ,, (i, A1) ⊢p< Ax j > B1 : Sort j ->
  Γ ,, (i, A2) ⊢p< Ax j > B2 : Sort j ->
  Γ ⊢p< prop > p : heq (Ax i) (Sort i) (Sort i) A1 A2 ->
  let Aeq := heq i ((S >> S) ⋅ A1) ((S >> S) ⋅ A2) (var 1) (var 0) in
  Γ ,, (i, A1) ,, (i, S ⋅ A2) ,, (prop, Aeq)
    ⊢p< prop > q : heq (Ax j) (Sort j) (Sort j) ((S >> S) ⋅ B1) ((up_ren S >> S) ⋅ B2) -> 
  Γ ⊢p< prop > heq_pi i j A1 A2 B1 B2 p q 
    : heq (Ax (Ru i j)) (Sort (Ru i j)) (Sort (Ru i j)) (Pi i j A1 B1) (Pi i j A2 B2).

Axiom heq_lam : level -> level -> term -> term -> term -> term -> term -> term -> term -> term -> term.

Axiom type_heq_lam : forall Γ i j A1 A2 B1 B2 t1 t2 p q,
  Γ ,, (i, A1) ⊢p< j > t1 : B1 ->
  Γ ,, (i, A2) ⊢p< j > t2 : B2 ->
  Γ ⊢p< prop > p : heq (Ax i) (Sort i) (Sort i) A1 A2 ->
  let Aeq := heq i ((S >> S) ⋅ A1) ((S >> S) ⋅ A2) (var 1) (var 0) in
  Γ ,, (i, A1) ,, (i, S ⋅ A2) ,, (prop, Aeq)
    ⊢p< prop > q : heq j ((S >> S) ⋅ B1) ((up_ren S >> S) ⋅ B2) ((S >> S) ⋅ t1) ((up_ren S >> S) ⋅ t2) -> 
  Γ ⊢p< prop > heq_lam i j A1 A2 B1 B2 t1 t2 p q 
    : heq (Ru i j) (Pi i j A1 B1) (Pi i j A2 B2) (lam i j A1 B1 t1) (lam i j A2 B2 t2).


Axiom heq_app : level -> level -> term -> term -> term -> term -> term -> term -> term -> term -> term -> term -> term.

Axiom type_heq_app : forall Γ i j A1 A2 B1 B2 f1 f2 a1 a2 p q,
  Γ ⊢p< Ru i j > f1 : Pi i j A1 B1 ->
  Γ ⊢p< Ru i j > f2 : Pi i j A2 B2 ->
  Γ ⊢p< i > a1 : A1 ->
  Γ ⊢p< i > a2 : A2 ->
  Γ ⊢p< prop > p : heq (Ru i j) (Pi i j A1 B1) (Pi i j A2 B2) f1 f2 -> 
  Γ ⊢p< prop > q : heq i A1 A2 a1 a2 ->
  Γ ⊢p< prop > heq_app i j A1 A2 B1 B2 f1 f2 a1 a2 p q 
    : heq j (B1 <[a1..]) (B2 <[a2..]) (app i j A1 B1 f1 a1) (app i j A2 B2 f2 a2).


Axiom heq_succ : term -> term -> term -> term.

Axiom type_heq_succ : forall Γ t u e,
  Γ ⊢p< ty 0 > t : Nat ->
  Γ ⊢p< ty 0 > u : Nat ->
  Γ ⊢p< prop > e: heq (ty 0) Nat Nat t u ->
  Γ ⊢p< prop > heq_succ t u e : heq (ty 0) Nat Nat (succ t) (succ u).
    
Axiom heq_sym : level -> term -> term -> term -> term -> term -> term.

Axiom type_heq_sym : forall Γ l A B b a e,
  Γ ⊢p< l > a : A ->
  Γ ⊢p< l > b : B ->
  Γ ⊢p< prop > e : heq l A B a b →
  Γ ⊢p< prop > heq_sym l A B a b e : heq l B A b a.




Axiom heq_trans : level -> term -> term -> term -> term -> term -> term -> term -> term -> term.

Axiom type_heq_trans : forall Γ l A B C c b a e1 e2,
  Γ ⊢p< l > a : A ->
  Γ ⊢p< l > b : B ->
  Γ ⊢p< l > c : C ->
  Γ ⊢p< prop > e1 : heq l A B a b →
  Γ ⊢p< prop > e2 : heq l B C b c → 
  Γ ⊢p< prop > heq_trans l A B C a b c e1 e2 : heq l A C a c.


Axiom heq_cast : forall (i : level) (A B e a : term), term.

Axiom type_heq_cast : forall Γ l A B e a,
  Γ ⊢p< Ax l > A : Sort l →
  Γ ⊢p< Ax l > B : Sort l →
  Γ ⊢p< prop > e : eqtype (Ax l) (Sort l) A B →
  Γ ⊢p< l > a : A →
  Γ ⊢p< prop > heq_cast l A B e a : heq l A B a (cast_of_transp l A B e a).

Axiom heq_transp : forall (i l : level) (A a P p b e q Q e' : term), term.

Axiom type_heq_transp : forall Γ n m A a P p b e q Q e',
  Γ ⊢p< Ax (ty n) > A : Sort (ty n) →
  Γ ⊢p< ty n > a : A →
  Γ ,, (ty n, A) ⊢p< Ax (ty m) > P : Sort (ty m) →
  Γ ⊢p< ty m > p : P <[a..] →
  Γ ⊢p< ty n > b : A →
  Γ ⊢p< prop > e : eqtype (ty n) A a b ->
  Γ ⊢p< ty m > q : Q →
  Γ ⊢p< prop > e' : heq (ty m) Q (P <[a..]) q p →
  Γ ⊢p< prop > heq_transp (ty n) (ty m) A a P p b e q Q e' : heq (ty m) Q (P <[b..]) q (transp (ty n) (ty m) A a P p b e).
  
  
  

Axiom heq_rec : forall (l:level) (P1 P2 pzero1 pzero2 psucc1 psucc2 t1 t2 e1 e2 e3 e4:term), term.

Axiom type_heq_rec : forall l Γ P1 P2 pzero1 pzero2 psucc1 psucc2 t1 t2 e1 e2 e3 e4,
  Γ ,, (ty 0, Nat) ⊢p< Ax l > P1 : Sort l ->
  Γ ,, (ty 0, Nat) ⊢p< Ax l > P2 : Sort l ->
  Γ ⊢p< l > pzero1 : P1 <[ zero .. ] ->
  Γ ,, (ty 0, Nat) ,, (l, P1) ⊢p< l > psucc1 : P1 <[ (succ (var 1)) .: (shift >> (shift >> var)) ] ->
  Γ ⊢p< ty 0 > t1 : Nat ->
  Γ ⊢p< l > pzero2 : P2 <[ zero .. ] ->
  Γ ,, (ty 0, Nat) ,, (l, P2) ⊢p< l > psucc2 : P2 <[ (succ (var 1)) .: (shift >> (shift >> var)) ] ->
  Γ ⊢p< ty 0 > t2 : Nat ->
  let Aeq := heq (ty 0) Nat Nat (var 1) (var 0) in
  Γ ,, (ty 0, Nat) ,, (ty 0, Nat) ,, (prop, Aeq) ⊢p< prop > e1 : heq (Ax l) (Sort l) (Sort l) ((S >> S) ⋅ P1) ((up_ren S >> S) ⋅ P2) ->
  Γ ⊢p< prop > e2 : heq l (P1 <[ zero ..]) (P2 <[ zero..]) pzero1 pzero2 ->
  let Peq := heq l ((S >> S >> S >> S) ⋅ P1) ((up_ren S >> S >> S >> S) ⋅ P2) (var 1) (var 0) in
  Γ ,, (ty 0, Nat) ,, (ty 0, Nat) ,, (prop, Aeq) ,, (l, (S >> S) ⋅ P1) ,, (l, (up_ren S >> S >> S) ⋅ P2) ,, (prop, Peq) ⊢p< prop > 
    e3 : heq l (((S >> S >> S >> S >> S) ⋅ (P1<[(succ (var 0)).: S >> var]))) (((up_ren S >> S >> S >> S >> S) ⋅ (P2<[(succ (var 0)).: S >> var])))
          ((up_ren (S >> S) >> S >> S) ⋅ psucc1) ((up_ren (up_ren S >> S >> S) >> S) ⋅ psucc2) ->
  Γ ⊢p< prop > e4 : heq (ty 0) Nat Nat t1 t2 ->
  Γ ⊢p< prop > heq_rec l P1 P2 pzero1 pzero2 psucc1 psucc2 t1 t2 e1 e2 e3 e4 : 
    heq l (P1<[t1..]) (P2<[t2..]) (rec l P1 pzero1 psucc1 t1) (rec l P2 pzero2 psucc2 t2).


Axiom heq_eqtype : forall (l : level) (A1 A2 a1 a2 b1 b2 e1 e2 : term), term.


Axiom type_heq_eqtype : forall Γ n A1 a1 b1 A2 a2 b2 e1 e2, 
  Γ ⊢p< ty n > a1 : A1 ->
  Γ ⊢p< ty n > b1 : A1 ->
  Γ ⊢p< ty n > a2 : A2 ->
  Γ ⊢p< ty n > b2 : A2 ->
  Γ ⊢p< prop > e1 : heq (ty n) A1 A2 a1 a2 ->
  Γ ⊢p< prop > e2 : heq (ty n) A1 A2 b1 b2 ->
  Γ ⊢p< prop > heq_eqtype (ty n) A1 A2 a1 a2 b1 b2 e1 e2 : heq (Ax prop) (Sort prop) (Sort prop) (eqtype (ty n) A1 a1 b1) (eqtype (ty n) A2 a2 b2).

  
Axiom hetero_to_homo : forall (l : level) (A t u e : term), term.

Axiom type_hetero_to_homo : forall n Γ t u A e,
  Γ ⊢p< ty n > t : A ->
  Γ ⊢p< ty n > u : A ->
  Γ ⊢p< prop > e : heq (ty n) A A t u ->
  Γ ⊢p< prop > hetero_to_homo (ty n) A t u e : eqtype (ty n) A t u.

Axiom homo_to_hetero : forall (l : level) (A t u e : term), term.

Axiom type_homo_to_hetero : forall n Γ t u A e,
  Γ ⊢p< ty n > t : A ->
  Γ ⊢p< ty n > u : A ->
  Γ ⊢p< prop > e : eqtype (ty n) A t u ->
  Γ ⊢p< prop > homo_to_hetero (ty n) A t u e : heq (ty n) A A t u.  

Axiom type_hetero_to_type : forall n Γ t u A B e,
  Γ ⊢p< ty n > t : A ->
  Γ ⊢p< ty n > u : B ->
  Γ ⊢p< prop > e : heq (ty n) A B t u ->
  exists e', Γ ⊢p< prop > e' : heq (Ax (ty n)) (Sort (ty n)) (Sort (ty n)) A B.

Axiom heq_funext : forall (i j : level) (A B1 B2 t u e : term), term.

Axiom type_heq_funext : forall Γ i j A B1 B2 t u e,
  Γ ⊢p< Ru i j > t : Pi i j A B1 →
  Γ ⊢p< Ru i j > u : Pi i j A B2 →
  let t_app_x := app i j (S ⋅ A) ((up_ren S) ⋅ B1) (S ⋅ t) (var 0) in
  let u_app_x := app i j (S ⋅ A) ((up_ren S) ⋅ B2) (S ⋅ u) (var 0) in
  Γ ,, (i , A) ⊢p< prop > e : heq j B1 B2 t_app_x u_app_x ->
  Γ ⊢p< prop > heq_funext i j A B1 B2 t u e : heq (Ru i j) (Pi i j A B1) (Pi i j A B2) t u.


(* these axioms have nothing to do with heq, but they are also justified internally in the file HEq.v *)
Axiom eq_cast_pi : ∀ (i j : level) (A1 A2 B1 B2 a2 e f : term), term.
Axiom type_eq_cast_pi :
  ∀ Γ i n A1 A2 B1 B2 a2 e f,
    Γ ⊢p< Ax i > A1 : Sort i ->
    Γ ,, (i, A1) ⊢p< Ax (ty n) > B1 : Sort (ty n) ->
    Γ ⊢p< Ax i > A2 : Sort i ->
    Γ ,, (i, A2) ⊢p< Ax (ty n) > B2 : Sort (ty n) ->
    Γ ⊢p< prop > e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ⊢p< Ru i (ty n) > f : Pi i (ty n) A1 B1 ->
    Γ ⊢p< i > a2 : A2 ->
    let a1 := cast_of_transp i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    let f_a1 := app i (ty n) A1 B1 f a1 in
    let cast_f_a1 := cast_of_transp (ty n) (B1 <[a1..]) (B2 <[a2..]) (injpi2 i (ty n) A1 A2 B1 B2 e a2) f_a1 in
    Γ ⊢p< prop > eq_cast_pi i (ty n) A1 A2 B1 B2 a2 e f :
      eqtype (ty n) (B2<[a2..]) (app i (ty n) A2 B2 (cast_of_transp (Ru i (ty n)) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) e f) a2) (cast_f_a1).  