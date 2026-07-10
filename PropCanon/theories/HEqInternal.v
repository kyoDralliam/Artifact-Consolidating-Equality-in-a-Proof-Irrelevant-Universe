Set Universe Polymorphism.


(* In this file, we work internally in the type theory with transpIrr. Because this rule 
    is weaker than transpMotive, everything done here also holds in the theory with transpMotive *)

(* --- START OF THE DEF OF EQ --- *)
Inductive eqtype@{u} (A : Type@{u}) (a : A) : forall (b : A), SProp :=
| eqtype_refl : eqtype A a a.

(* generates automatically eqtype_sind, which corresponds to transp *)
Notation "a ~ b" := (eqtype _ a b) (at level 50).
Arguments eqtype {A} a _.
Arguments eqtype_refl {A a} , [A] a.


(* eliminator into Type (the one into sprop is automatically generated )*)
Axiom eqtype_ind@{u v}
    : forall (A : Type@{u}) (a : A) (P : A -> Type@{v}),
    P a -> forall (b : A) (o : a ~ b), P b.

(* to avoid using rewrite rules, we only postulate the computation rule propositionally, 
    which will be sufficient for our needs. moreover, we only postulate the weaker 
    computation rule, which is implied by the stronger. so all the results
    in this file hold both in the theories with the weaker and the stronger 
    computation rules. *)
Axiom eqtype_ind_refl@{u v}
    : forall (A : Type@{u}) (a : A) (P : A -> Type@{v}) (p : P a) (o : a ~ a), 
        eqtype_ind A a P p a o ~ p.

(* basic properties of equality *)        

Definition eqtype_trans {A : Type} {a b c : A} (e : a ~ b) (e' : b ~ c) : a ~ c :=
  eqtype_sind _ b (fun X _ => a ~ X) e c e'.
Notation "e @@@ f" := (eqtype_trans e f) (at level 40, left associativity, only parsing).

Definition eqtype_sym {A : Type} {a b : A} (e : a ~ b) : b ~ a :=
  eqtype_sind _ a (fun X _ => X ~ a) eqtype_refl b e.

Lemma eqtype_cong {A} (P : A -> Type) {x y} (e : x ~ y) : P x ~ P y.
Proof.
    destruct e.
    econstructor.
Qed.

Definition ap {A B} (f : A -> B) {x y} (e : x ~ y) : f x ~ f y :=
  eqtype_sind _ x (fun y _ => f x ~ f y) eqtype_refl _ e.


Lemma ap' {A B} (f g : forall x : A, B x) (t : A): f ~ g -> f t ~ g t.
Proof.
    intros. destruct H. eapply eqtype_refl.
Qed.

Lemma ap_sprop' {A : SProp} {B} (f g : forall x : A, B x) (t : A): f ~ g -> f t ~ g t.
Proof.
    intros. destruct H. eapply eqtype_refl.
Qed.


(* Type casting *)

Definition cast@{u v} (A B : Type@{u}) (e:@eqtype@{v} Type@{u} A B) (a : A) : B :=
    eqtype_ind Type@{u} A (fun X => X) a B e.

Notation "e # a" := (cast _ _ e a) (at level 55, only parsing).

Definition cast_prop (A B : SProp) (e : @eqtype SProp A B) (a : A) := 
    eqtype_sind SProp A (fun X _ => X) a B e.
Notation "e #% a" := (cast_prop _ _ e a) (at level 40, only parsing).

Definition cast_refl A e t : cast A A e t ~ t := 
    eqtype_ind_refl Type A (fun X => X) t e.

(** injectivity axioms *)

Axiom eqtype_forall_1@{u v +} : 
    forall 
        {A A' : Type@{u}} 
        {B : A -> Type@{v}} {B' : A' -> Type@{v}}, 
        (forall (x : A), B x) ~ (forall (x : A'), B' x) -> 
        A' ~ A.

Axiom eqtype_forall_2@{u v+} : 
    forall 
        {A A' : Type@{u}} {B : A -> Type@{v}} {B' : A' -> Type@{v}}
        (e : (forall (x : A), B x) ~ (forall (x : A'), B' x))
        (x : A'), 
        (B (eqtype_forall_1 e # x)) ~ (B' x).

Axiom eqtype_forall_1_sprop : 
    forall 
        {A A' : SProp} 
        {B : A -> Type} {B' : A' -> Type}, 
        (forall (x : A), B x) ~ (forall (x : A'), B' x) -> 
        A' ~ A.

Axiom eqtype_forall_2_sprop : 
    forall 
        {A A' : SProp} {B : A -> Type} {B' : A' -> Type}
        (e : (forall (x : A), B x) ~ (forall (x : A'), B' x))
        (x : A'), 
        (B (eqtype_forall_1_sprop e #% x)) ~ (B' x).

(* funext *)        

Axiom funext : forall {A B} (f g : forall (x : A), B x), (forall (x : A), f x ~ g x) -> f ~ g.

Axiom funext_sprop : forall {A : SProp} {B} (f g : forall (x : A), B x), (forall (x : A), f x ~ g x) -> f ~ g.

(* --- END OF THE DEF OF EQ --- *)

(* we now show that the rule cast_pi holds propositionally *)

Lemma cast_f_cast {A} {a : A} {P : A -> Type} (e : A ~ A) {f : forall x, P x} :
    cast (P (cast _ _ (eqtype_refl _) a)) (P a) (eqtype_cong P (cast_refl _ _ _)) (f (cast _ _ (eqtype_refl _) a)) ~ f a.
Proof.
    unshelve eapply (eqtype_sind A a (fun a' e => cast (P a') (P a) (eqtype_cong P (eqtype_sym e)) (f a') ~ f a) _ _ _).
    simpl. eapply cast_refl. eapply eqtype_sym, cast_refl.
Qed.

Lemma cast_f_cast_sprop {A:SProp} {a : A} {P : A -> Type} (e : A ~ A) {f : forall x, P x} :
    cast (P (cast_prop _ _ (eqtype_refl _) a)) (P a) (eqtype_refl _) (f (cast_prop _ _ (eqtype_refl _) a)) ~ f a.
Proof.
    eapply (cast_refl _ eqtype_refl (f a)).
Qed.

Lemma cast_pi : forall A B A' B' e f x, 
    cast (forall (x : A), B x) (forall (x : A'), B' x) e f x
    ~ cast (B (cast A' A (eqtype_forall_1 e) x))
           (B' x)
           (eqtype_forall_2 e x)
           (f (cast A' A (eqtype_forall_1 e) x)).
Proof.
    intros.
    pose proof (e1 := eqtype_forall_1 e). destruct e1.
    assert (B ~ B').
    { clear x. eapply funext. intro.  pose proof (e1 := eqtype_forall_2 e x). 
      pose proof (e' := cast_refl _ eqtype_refl x).
      eapply (eqtype_cong B) in e'.
      eapply eqtype_trans.
      eapply eqtype_sym; eassumption. eassumption. }
    destruct H. 
    pose proof (e' := cast_refl _ eqtype_refl f). eapply (ap' _ _ x) in e'.
    eapply eqtype_trans. eassumption. clear e'.
    eapply eqtype_sym. eapply cast_f_cast. econstructor.
Qed.


Lemma cast_pi_sprop : forall A B A' B' e f x, 
    cast (forall (x : A), B x) (forall (x : A'), B' x) e f x
    ~ cast (B (cast_prop A' A (eqtype_forall_1_sprop e) x))
           (B' x)
           (eqtype_forall_2_sprop e x)
           (f (cast_prop A' A (eqtype_forall_1_sprop e) x)).  
Proof.
    intros.
    pose proof (e1 := eqtype_forall_1_sprop e). destruct e1.
    assert (B ~ B').
    { clear x. eapply funext_sprop. intro. pose proof (e1 := eqtype_forall_2_sprop e x).
      eassumption.  }
    destruct H. 
    pose proof (e' := cast_refl _ eqtype_refl f). eapply (ap_sprop' _ _ x) in e'.
    eapply eqtype_trans. eassumption. clear e'.
    eapply eqtype_sym. eapply cast_f_cast_sprop. econstructor.
Qed.

Lemma cast_pi' : forall A B A' B' e f, 
    cast (forall (x : A), B x) (forall (x : A'), B' x) e f 
    ~ fun (x : A') => cast (B (cast A' A (eqtype_forall_1 e) x))
                            (B' x)
                            (eqtype_forall_2 e x)
                            (f (cast A' A (eqtype_forall_1 e) x)).
Proof.
    intros.
    eapply funext. eapply cast_pi.
Qed.


Lemma cast_pi_sprop' : forall A B A' B' e f, 
    cast (forall (x : A), B x) (forall (x : A'), B' x) e f 
    ~ fun (x : A') => cast (B (cast_prop A' A (eqtype_forall_1_sprop e) x))
                            (B' x)
                            (eqtype_forall_2_sprop e x)
                            (f (cast_prop A' A (eqtype_forall_1_sprop e) x)).  
Proof.
    intros.
    eapply funext_sprop. eapply cast_pi_sprop.
Qed.

(* Constructing Sigmas *)
Definition Σ (A : SProp) (B : A -> SProp) : SProp := 
    forall P, (forall a:A, B a -> P) -> P.

Definition fst {A B}: Σ A B -> A := 
    fun f => f A (fun a b => a).

Definition snd {A B}: forall (x : Σ A B), B (fst x) := 
    fun f => f (B (fst f)) (fun a b => b).

Definition mkΣ {A B} (a : A) (b : B a) : Σ A B := 
    fun P f => f a b.

(* the heterogeneous equality at sort Type *)
Definition heq_ty (A B : Type) (a : A) (b : B) := 
    Σ (A ~ B) (fun eq_ty => (eq_ty # a) ~ b).

Notation "a == b" := (heq_ty _ _ a b) (at level 90).


Inductive True : SProp := I. (* can also be defined as forall P, P *)

(* the heterogeneous equality at sort SProp *)
Definition heq_prop (A B : SProp) (a : A) (b : B) : SProp := True.

Notation "a ~~ b" := (heq_prop _ _ a b) (at level 90).



Lemma homo_to_hetero {A : Type} {a b : A} (e : a ~ b) : a == b.
Proof.
    unshelve eapply mkΣ. eapply eqtype_refl. 
    eapply eqtype_trans. eapply cast_refl. eapply e.
Qed.

Lemma hetero_to_homo {A : Type} {a b : A} (e : a == b) : a ~ b.
Proof.
    eapply fst in e as e1. pose proof (e2 := snd e).
    destruct e1. destruct e2. eapply eqtype_sym. eapply cast_refl.
Qed.

Lemma hetero_to_type_eq {A B : Type} {a : A} {b : B} (e : a == b) : A == B.
Proof. 
    eapply fst in e as e1. eapply homo_to_hetero. assumption. 
Qed.



(* -- heq_refl -- *)

Lemma heq_ty_refl {A : Type} (a : A) : a == a. 
Proof.
    unfold heq_ty. unshelve eapply mkΣ.
    - eapply eqtype_refl.
    - eapply cast_refl.
Qed.

Lemma heq_prop_refl {A : SProp} (a : A) : a ~~ a.
Proof.
    econstructor.
Qed.

(* -- heq_sym -- *)

Lemma heq_ty_sym {A B : Type} {a : A} {b : B} (e : a == b) : b == a. 
Proof.
    unshelve eapply mkΣ.
    - eapply eqtype_sym. eapply fst in e. assumption.
    - unfold heq_ty in e. eapply fst in e as e1. 
      pose proof (e2 := snd e). simpl in e2.
      destruct e1. destruct e2. eapply eqtype_trans.
      eapply cast_refl.
      eapply cast_refl.
Qed.

Lemma heq_prop_sym {A B : SProp} {a : A} {b : B} (e : a ~~ b) : b ~~ a. 
Proof.
    econstructor.
Qed.

(* -- heq_trans -- *)

Lemma heq_ty_trans {A B C} {a : A} {b : B} {c : C} (p : a == b) (q : b == c) : a == c.
Proof.
    eapply fst in p as p1. pose proof (p2 := snd p).
    eapply fst in q as q1. pose proof (q2 := snd q). simpl in p2,q2.
    destruct p1. destruct q1. destruct q2. destruct p2.
    unshelve eapply mkΣ. eapply eqtype_refl.
    eapply eqtype_sym. eapply cast_refl.
Qed.

Lemma heq_prop_trans {A B C} {a : A} {b : B} {c : C} (p : a ~~ b) (q : b ~~ c) : a ~~ c.
Proof.
    econstructor.
Qed.

(* -- heq_cast -- *)

Lemma heq_ty_cast {A B} {e : A ~ B} {a} : a == (e # a).
Proof.
    destruct e. 
    eapply homo_to_hetero, eqtype_sym, cast_refl.
Qed.

Lemma heq_prop_cast {A B} {e : A ~ B} {a} : a ~~ (e #% a).
Proof.
    econstructor.
Qed.

(* -- heq_transp -- *)

Lemma heq_eqtype_ind A a P p C (p' : C) b e :
    p == p' ->
    eqtype_ind A a P p b e == p'.
Proof.
    intro.
    destruct e.
    eapply fst in H as h'.  destruct h'.
    eapply hetero_to_homo in H. destruct H.
    eapply homo_to_hetero. eapply eqtype_ind_refl.
Qed.


(* -- heq_app -- *)

Lemma heq_ty_ty_app : forall {A1 A2 : Type} {B1 : A1 -> Type} {B2 : A2 -> Type} 
    {f : forall x : A1, B1 x} {g : forall x : A2, B2 x} {t : A1} {u : A2} (p : f == g) (q : t == u), (f t) == (g u).
Proof.  
    intros.
    eapply fst in p as p1. pose proof (p2 := snd p).
    eapply fst in q as q1. pose proof (q2 := snd q). simpl in p2,q2.
    destruct q1. destruct q2.
    unshelve eapply heq_ty_trans.
    2:exact (g t).
    - unshelve eapply mkΣ.
      * pose (e := eqtype_forall_2 p1 t). destruct e. eapply ap. eapply eqtype_sym, cast_refl.
      * destruct p2. eapply eqtype_trans.
        2:eapply ap', eqtype_sym, cast_pi'.
        simpl. eapply hetero_to_homo. 
        eapply heq_ty_trans. eapply heq_ty_sym, heq_ty_cast.
        eapply heq_ty_trans. 2:eapply heq_ty_cast.
        pose proof (e := cast_refl _ (eqtype_forall_1 (fst p)) t).
        unshelve eapply (eqtype_sind _ _ (fun t' _ => f t' == f (cast A1 A1 (eqtype_forall_1 (fst p)) t)) _ _).
        2:eapply heq_ty_refl. eapply cast_refl.
    - unshelve eapply (eqtype_sind _ _ (fun t' _ => g t' == g (cast A1 A1 (fst q) t)) _ _).
      2:eapply heq_ty_refl. eapply cast_refl.
Qed.

Lemma heq_prop_ty_app : forall {A1 A2 : SProp} {B1 : A1 -> Type} {B2 : A2 -> Type} 
    {f : forall x : A1, B1 x} {g : forall x : A2, B2 x} {t : A1} {u : A2} (p : f == g) (q : t ~~ u), (f t) == (g u).
Proof.
    intros.
    eapply fst in p as p1. pose proof (p2 := snd p). simpl in p2.
    pose (e1 := eqtype_forall_1_sprop p1). destruct e1.
    unshelve eapply mkΣ.
      * pose (e := eqtype_forall_2_sprop p1 t). eapply e.
      * destruct p2. eapply eqtype_trans.
        2:eapply ap_sprop', eqtype_sym, cast_pi_sprop'.
        reflexivity.
Qed.

Lemma heq_ty_prop_app : forall {A1 A2 : Type} {B1 : A1 -> SProp} {B2 : A2 -> SProp} 
    {f : forall x : A1, B1 x} {g : forall x : A2, B2 x} {t : A1} {u : A2} (p : f ~~ g) (q : t == u), (f t) ~~ (g u).
Proof.
    intros.
    econstructor.
Qed.

Lemma heq_prop_prop_app : forall {A1 A2 : SProp} {B1 : A1 -> SProp} {B2 : A2 -> SProp} 
    {f : forall x : A1, B1 x} {g : forall x : A2, B2 x} {t : A1} {u : A2} (p : f ~~ g) (q : t ~~ u), (f t) ~~ (g u).
Proof.
    intros. econstructor.
Qed.


Definition heq_ty_ty_funext : forall {A : Type} {B1 B2 : A -> Type} {f : forall x : A, B1 x} {g : forall x : A, B2 x} (p : forall x, f x == g x), f == g.
Proof.
    intros. unshelve eapply mkΣ.
    - eapply (ap (fun B => forall x : A, B x)). 
      eapply funext. intros. pose proof (px := p x).
      pose (px1 := fst px). assumption.
    - eapply funext. intros.
      pose proof (px := p x).
      pose (px1 := fst px). pose (px2 := snd px). simpl in px2.
      destruct px2. eapply eqtype_trans.
      eapply ap'. eapply cast_pi'. simpl.
      eapply hetero_to_homo.
      eapply heq_ty_trans.
      eapply heq_ty_sym, heq_ty_cast.
      eapply heq_ty_trans. 2:eapply heq_ty_cast.
      eapply heq_ty_ty_app. eapply heq_ty_refl. eapply homo_to_hetero, cast_refl.
Qed.

Definition heq_sprop_ty_funext : forall {A : SProp} {B1 B2 : A -> Type} {f : forall x : A, B1 x} {g : forall x : A, B2 x} (p : forall x, f x == g x), f == g.
Proof.
    intros. unshelve eapply mkΣ.
    - eapply (ap (fun B => forall x : A, B x)). 
      eapply funext_sprop. intros. pose proof (px := p x).
      pose (px1 := fst px). assumption.
    - eapply funext_sprop. intros.
      pose proof (px := p x).
      pose (px1 := fst px). pose (px2 := snd px). simpl in px2.
      destruct px2. eapply eqtype_trans.
      eapply ap_sprop'. eapply (cast_pi_sprop' A B1 A B2 (ap (fun B : A -> Type => forall x : A, B x) (funext_sprop B1 B2 (fun x : A => let px := p x in let px1 := fst px in px1))) f). simpl.
      eapply hetero_to_homo.
      eapply heq_ty_trans.
      eapply heq_ty_sym. 
      eapply (@heq_ty_cast (B1 (cast_prop A A (eqtype_forall_1_sprop (ap (fun B : A -> Type => forall x0 : A, B x0) (funext_sprop B1 B2 (fun x0 : A => fst (p x0))))) x)) (B2 x)).
      eapply heq_ty_trans. 2:eapply heq_ty_cast. eapply heq_ty_refl.
Qed.

Definition heq_sprop_sprop_funext : forall {A : SProp} {B1 B2 : A -> SProp} {f : forall x : A, B1 x} {g : forall x : A, B2 x} (p : forall x, f x ~~ g x), f ~~ g.
Proof.
    intros. econstructor.
Qed.

Definition heq_ty_sprop_funext : forall {A : Type} {B1 B2 : A -> SProp} {f : forall x : A, B1 x} {g : forall x : A, B2 x} (p : forall x, f x ~~ g x), f ~~ g.
Proof.
    intros. econstructor.
Qed.

Definition heq_ty_ty_funext' {A1 A2 : Type} {B1 : A1 -> Type} {B2 : A2 -> Type} 
    {f : forall x : A1, B1 x} {g : forall x : A2, B2 x} (e : A1 ~ A2) (p : forall x, f x == g (e # x)) : f == g.   
Proof.
    destruct e.
    eapply heq_ty_ty_funext.
    intros.
    eapply heq_ty_trans.
    exact (p x).
    eapply heq_ty_ty_app. eapply heq_ty_refl. eapply homo_to_hetero, cast_refl.
Qed.

(* -- heq_pi -- *)

Lemma heq_ty_ty_pi {A1 A2 : Type} {B1 : A1 -> Type} {B2 : A2 -> Type} (e1 : A1 == A2) (e2 : forall x1 x2, x1 == x2 -> B1 x1 == B2 x2) 
    : (forall x : A1, B1 x) == (forall x : A2, B2 x).
Proof.
    eapply hetero_to_homo in e1. destruct e1. 
    eapply homo_to_hetero.
    eapply (ap (fun B => forall x : A1, B x)).
    eapply funext. intros.
    eapply hetero_to_homo.
    eapply e2. eapply heq_ty_refl.
Qed.


Lemma heq_sprop_ty_pi {A1 A2 : SProp} {B1 : A1 -> Type} {B2 : A2 -> Type} (e1 : A1 == A2) (e2 : forall x1 x2, x1 ~~ x2 -> B1 x1 == B2 x2) 
    : (forall x : A1, B1 x) == (forall x : A2, B2 x).
Proof.
    eapply hetero_to_homo in e1. destruct e1. 
    eapply homo_to_hetero.
    eapply (ap (fun B => forall x : A1, B x)).
    eapply funext_sprop. intros.
    eapply hetero_to_homo.
    eapply e2. econstructor.
Qed.

Lemma heq_ty_sprop_pi {A1 A2 : Type} {B1 : A1 -> SProp} {B2 : A2 -> SProp} (e1 : A1 == A2) (e2 : forall x1 x2, x1 == x2 -> B1 x1 == B2 x2) 
    : (forall x : A1, B1 x) == (forall x : A2, B2 x).
Proof.
    eapply hetero_to_homo in e1. destruct e1. 
    eapply homo_to_hetero.
    eapply (ap (fun B => forall x : A1, B x)).
    eapply funext. intros.
    eapply hetero_to_homo.
    eapply e2. eapply heq_ty_refl.
Qed.

Lemma heq_sprop_sprop_pi {A1 A2 : SProp} {B1 : A1 -> SProp} {B2 : A2 -> SProp} (e1 : A1 == A2) (e2 : forall x1 x2, x1 ~~ x2 -> B1 x1 == B2 x2) 
    : (forall x : A1, B1 x) == (forall x : A2, B2 x).
Proof.
    eapply hetero_to_homo in e1. destruct e1. 
    eapply homo_to_hetero.
    eapply (ap (fun B => forall x : A1, B x)).
    eapply funext_sprop. intros.
    eapply hetero_to_homo.
    eapply e2. econstructor.
Qed.

(* -- heq_lam -- *)

Lemma heq_ty_ty_lam {A1 A2 : Type} {B1 : A1 -> Type} {B2 : A2 -> Type} 
    {f1 : forall x : A1, B1 x} {f2 : forall x : A2, B2 x} 
    (e1 : A1 == A2) (e2 : forall x1 x2, x1 == x2 -> f1 x1 == f2 x2) 
    : (fun x => f1 x) == (fun x => f2 x).
Proof.
    eapply hetero_to_homo in e1. destruct e1.
    eapply heq_ty_ty_funext. intros.
    eapply e2. eapply heq_ty_refl.
Qed.


Lemma heq_sprop_ty_lam {A1 A2 : SProp} {B1 : A1 -> Type} {B2 : A2 -> Type} 
    {f1 : forall x : A1, B1 x} {f2 : forall x : A2, B2 x} 
    (e1 : A1 == A2) (e2 : forall x1 x2, x1 ~~ x2 -> f1 x1 == f2 x2) 
    : (fun x => f1 x) == (fun x => f2 x).
Proof.
    eapply hetero_to_homo in e1. destruct e1.
    eapply heq_sprop_ty_funext. intros.
    eapply e2. econstructor.
Qed.

Lemma heq_ty_sprop_lam {A1 A2 : Type} {B1 : A1 -> SProp} {B2 : A2 -> SProp} 
    {f1 : forall x : A1, B1 x} {f2 : forall x : A2, B2 x} 
    (e1 : A1 == A2) (e2 : forall x1 x2, x1 == x2 -> f1 x1 ~~ f2 x2) 
    : (fun x => f1 x) ~~ (fun x => f2 x).
Proof.
    intros. econstructor.
Qed.

Lemma heq_sprop_sprop_lam {A1 A2 : SProp} {B1 : A1 -> SProp} {B2 : A2 -> SProp} 
    {f1 : forall x : A1, B1 x} {f2 : forall x : A2, B2 x} 
    (e1 : A1 == A2) (e2 : forall x1 x2, x1 ~~ x2 -> f1 x1 ~~ f2 x2) 
    : (fun x => f1 x) ~~ (fun x => f2 x).
Proof.
    intros. econstructor.
Qed.

(* -- heq_eqtype -- *)

Lemma heq_eqtype {A1 A2 : Type} {a1 b1 : A1} {a2 b2 : A2} 
    (e2 : a1 == a2) (e3 : b1 == b2) : (@eqtype A1 a1 b1) == (@eqtype A2 a2 b2).
Proof.
    pose proof (e21 := fst e2). destruct e21.
    eapply hetero_to_homo in e2, e3. destruct e2, e3.
    eapply heq_ty_refl.
Qed.

(* -- heq_succ -- *)

Lemma heq_succ n m : n == m -> S n == S m.
Proof.
    intros. eapply hetero_to_homo in H. destruct H. eapply heq_ty_refl.
Qed.

(* -- heq_natrec -- *)

Lemma heq_ty_natrec {P1 P2 : nat -> Type} {pzero1 : P1 O} {pzero2 : P2 O} 
        {psucc1 : forall x : nat, P1 x -> P1 (S x)} {psucc2 : forall x : nat, P2 x -> P2 (S x)} {n1 n2}
        (e1 : forall x1 x2, x1 == x2 -> P1 x1 == P2 x2) (e2 : pzero1 == pzero2) 
        (e3 : forall x1 x2 p1 p2, x1 == x2 -> p1 == p2 -> psucc1 x1 p1 == psucc2 x2 p2) 
        (e4 : n1 == n2) : (@nat_rect P1 pzero1 psucc1 n1) == (@nat_rect P2 pzero2 psucc2 n2).
Proof.
    eapply heq_ty_ty_app; eauto.
    eapply (@heq_ty_ty_app _ _ _ _ (nat_rect P1 pzero1) (nat_rect P2 pzero2)).
    eapply (@heq_ty_ty_app _ _ _ _ (nat_rect P1) (nat_rect P2)).
    eapply (@heq_ty_ty_app _ _ _ _ nat_rect nat_rect).
    eapply heq_ty_refl.
    eapply heq_ty_ty_funext. intros. eapply (e1 x x). eapply heq_ty_refl.
    eapply e2.
    eapply heq_ty_ty_funext. intros.
    unshelve eapply heq_ty_ty_funext'.
    2:{ intros. eapply (e3 x x x0 _). eapply heq_ty_refl. eapply heq_ty_cast. }
    eapply hetero_to_homo. eapply e1. eapply heq_ty_refl. 
Qed.

Lemma heq_sprop_natrec {P1 P2 : nat -> SProp} {pzero1 : P1 O} {pzero2 : P2 O} 
        {psucc1 : forall x : nat, P1 x -> P1 (S x)} {psucc2 : forall x : nat, P2 x -> P2 (S x)} {n1 n2}
        (e1 : forall x1 x2, x1 == x2 -> P1 x1 == P2 x2) (e2 : pzero1 ~~ pzero2) 
        (e3 : forall x1 x2 p1 p2, x1 == x2 -> p1 ~~ p2 -> psucc1 x1 p1 ~~ psucc2 x2 p2) 
        (e4 : n1 == n2) : (@nat_sind P1 pzero1 psucc1 n1) ~~ (@nat_sind P2 pzero2 psucc2 n2).
Proof.
    econstructor.
Qed.

(* -- heq_cast' -- *)

Lemma heq_ty_cast' {A1 A2 B1 B2} (e1 : A1 ~ B1) (e2 : A2 ~ B2) (a1 : A1) (a2 : A2) (e : a1 == a2) : (e1 # a1) == (e2 # a2).
Proof.
    destruct e1. destruct e2. 
    pose proof (e1 := fst e). destruct e1.
    eapply heq_ty_trans. eapply heq_ty_trans.
    2:exact e.
    eapply heq_ty_sym. eapply (@heq_ty_cast _ _ eqtype_refl a1).
    eapply heq_ty_cast.
Qed.

Lemma heq_prop_cast' {A1 A2 B1 B2 : SProp} (e1 : A1 ~ B1) (e2 : A2 ~ B2) (a1 : A1) (a2 : A2) (e : a1 ~~ a2) : (e1 #% a1) ~~ (e2 #% a2).
Proof.
    econstructor.
Qed.

