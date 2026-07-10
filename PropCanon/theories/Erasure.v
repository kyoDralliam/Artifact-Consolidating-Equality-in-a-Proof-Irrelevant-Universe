

From Stdlib Require Import Utf8 List Arith Bool Lia Wellfounded.Inverse_Image Wellfounded.Inclusion.
From EqInSProp
Require Import core unscoped AST SubstNotations RAsimpl AST_rasimpl
    Util BasicAST Typing BasicMetaTheory Reduction Fundamental LRDef CTranslation TranslationToObs.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From Stdlib.Classes Require Import CEquivalence.

Require Import Equations.Prop.DepElim.
From Equations Require Import Equations.
Import CombineNotations.



(* Instead of introducing a new inductive type to represent the non-annotated syntax,
  we reuse the fully-annotated syntax by replacing annotations by some junk term *)
Definition boxlvl := prop.

Notation appu t u := (app boxlvl boxlvl box box t u).
Notation lamu t := (lam boxlvl boxlvl box box t).
Notation recu pzero psucc t := (rec boxlvl box pzero psucc t).

Reserved Notation "t ---> u" (at level 50, u at next level).

Inductive red_untyped : term -> term -> Prop :=
| redu_app t t' u :
    t ---> t' ->
    appu t u ---> appu t' u

| redu_beta t u :
    appu (lamu t) u ---> t <[ u.. ]

| redu_rec p_zero p_succ n n' :
    n ---> n' ->
    recu p_zero p_succ n ---> recu p_zero p_succ n'

| redu_rec_zero p_zero p_succ :
    recu p_zero p_succ zero ---> p_zero

| redu_rec_succ p_zero p_succ n :
    recu p_zero p_succ (succ n) ---> p_succ <[  (recu p_zero p_succ n) .: n ..]

where "t ---> u" := (red_untyped t u).


(* in nominal notation, the following definition looks like this:
    |t| := box (if t is a proof)
    |x| := x 
    |lam (ty n) j A (x.B) (x.t)| := λ x. |t| 
    |lam prop i A (x.B) (x.t)| := |t| [x := box] 
    |app (ty n) j A (x.B) t u| := |t| |u| 
    |app prop j A (x.B) t u| := |t| 
    |zero| := zero 
    |succ t| := succ |t| 
    |rec l (x.P) p0 (x y. pS) t| := rec |p0| (x y.|pS|) |t| 
    |cast i A B e a| := |a| 
    |transp i l A a P p b e| := |p| *)
Fixpoint erasure l t : term :=
  match l, t with
  | ty _, var i => var i 
  | ty _, lam (ty _) j A B t => lamu (erasure j t)
  (* note that in the following case we know the variable is erased in the term, because it has level prop. nevertheless, in a setting with debruijn indices, we still need to substitute it by something. this is why the definition differs from the one of the paper *)
  | ty _, lam prop j A B t => (erasure j t) <[box ..]
  | ty _, app (ty n) j A B t u => appu (erasure (Ru (ty n) j) t) (erasure (ty n) u)
  | ty _, app prop j A B t u => erasure (Ru prop j) t
  | ty _, zero => zero
  | ty _, succ t => succ (erasure (ty 0) t)
  | ty _, rec l _ p0 ps t => recu (erasure l p0) (erasure l ps) (erasure (ty 0) t)
  | ty _, cast i _ _ _ a => erasure i a
  | ty _, transp i l A a P p b e => erasure l p
  | _, _ => box
end.    


Lemma erasure_prop t : erasure prop t = box.
Proof.
  induction t; eauto.
Qed.
Lemma ren_erasure l t σ : erasure l (σ ⋅ t) = σ ⋅ erasure l t.
Proof.
  generalize l σ. clear l σ.
  induction t; intros l' σ.
  all: destruct l'.
  all: try rewrite erasure_prop; try rewrite erasure_prop; try eauto.
  all : simpl; ssimpl; f_equal; eauto.
  - destruct l.
    rewrite IHt3. reflexivity.
    rewrite IHt3. rasimpl. reflexivity.
  - destruct l.
    rewrite IHt3. rewrite IHt4. reflexivity.
    rewrite IHt3. rasimpl. reflexivity.
Qed.


Lemma erasure_irrel t i j : erasure (ty i) t = erasure (ty j) t.
Proof.
  destruct t; eauto.
Qed.

Definition rel_map_cons (f : nat -> level) l x :=
  match x with
  | 0 => l
  | S x => f x
end.

Reserved Notation "f ;; l" (at level 50, l at next level).
Notation "f ;; l" := (rel_map_cons f l).


Reserved Notation "A ~=~ B" (at level 50, B at next level).
Notation "A ~=~ B" := (pointwise_relation _ eq A B).


Definition erasure_subst (f : nat -> level) σ x := erasure (f x) (σ x).
Lemma erasure_subst_cons f σ t l :
  erasure_subst (f ;; l) (t .: σ >> ren_term ↑) ~=~ (erasure l t .: erasure_subst f σ >> ren_term ↑).
Proof.
  intro x.
  destruct x.
  - ssimpl. unfold erasure_subst. simpl. reflexivity.
  - simpl. ssimpl.
    unfold erasure_subst.
    simpl. destruct x.
    + ssimpl. apply ren_erasure.
    + simpl. rewrite <- ren_erasure. simpl. reflexivity.
Qed.


Lemma erasure_subst_cons2 f σ l1 l2 t1 t2 :
  erasure_subst ((f ;; l2) ;; l1) (t1 .: (t2 .: σ >> ren_term (↑ >> ↑))) 
    ~=~ (erasure l1 t1 .: (erasure l2 t2 .: erasure_subst f σ >> ren_term (↑ >> ↑))).
Proof.
  intro x.
  destruct x.
  - ssimpl. unfold erasure_subst. simpl. reflexivity.
  - destruct x.
    + ssimpl. unfold erasure_subst. simpl. reflexivity.
    + simpl. ssimpl.
      unfold erasure_subst.
      simpl. destruct x.
      ++ ssimpl. apply ren_erasure.
      ++ simpl. rewrite <- ren_erasure. simpl. reflexivity.
Qed.


Definition refines (f g : nat -> level) :=
  forall x i, f x = ty i -> exists j, g x = ty j.


Lemma refines_cons f g l i :
  refines f g -> refines (f ;; l) (g ;; (ty i)).
Proof.
  intro ref.
  unfold refines.
  intros.
  destruct x.
  - eexists. simpl. eauto.
  - simpl in H. apply ref in H as (j & eq).
    eexists. simpl. eauto.
Qed.

Lemma refines_cons' f g l :
  refines f g -> refines (f ;; l) (g ;; l).
Proof.
  intro ref.
  unfold refines.
  intros.
  destruct x.
  - simpl in H. eexists.  eauto.
  - simpl in H. apply ref in H as (j & eq).
    eexists. simpl. eauto.
Qed.


Lemma refines_all f : refines f (fun _ => ty 0).
Proof.
  unfold refines.
  intros.
  exists 0. reflexivity.
Qed.

Definition fun_of_ctx (Δ : ctx) x :=
  match nth_error Δ x with
  | Some (l, _) => l
  | None => prop
end.


Lemma refines_preserves_eq f1 f2 g1 g2 :
  f1 ~=~ f2 -> g1 ~=~ g2 -> refines f1 g1 -> refines f2 g2.
Proof.
  intros feq geq P1.
  unfold refines in *. intros.
  rewrite <- geq.
  eapply P1.
  rewrite feq.
  eauto.
Qed.


Add Parametric Morphism : refines
  with signature ((pointwise_relation _ eq) ==> (pointwise_relation _ eq) ==> iff)
  as Phi_mor.
Proof.
  intros f₁ f₂ Hf g₁ g₂ Hg.
  split; eauto using refines_preserves_eq.
  apply refines_preserves_eq; apply pointwise_symmetric; eauto using eq_sym.
Qed.


Add Parametric Morphism : rel_map_cons
  with signature ((pointwise_relation _ eq) ==> eq ==> (pointwise_relation _ eq))
  as Phi_mor'.
Proof.
  intros f g eq l x.
  destruct x; eauto.
Qed.

Lemma cons_ctx_commute Γ l A : fun_of_ctx (Γ ,, (l, A)) ~=~ (fun_of_ctx Γ ;; l).
Proof.
  intro x.
  destruct x; reflexivity.
Qed.

Lemma varty_fun_of_ctx Γ l A x :
  Γ ∋< l > x : A →
  fun_of_ctx Γ x = l.
Proof.
  intros h.
  induction h. all: eauto.
Qed.

Lemma erasure_subst_up Δ σ t l :
  (erasure l t) <[ up_term (erasure_subst Δ σ)] =
  (erasure l t) <[ erasure_subst (Δ ;; ty 0) (var 0 .: σ >> ren_term S)].
Proof.
  setoid_rewrite erasure_subst_cons.
  reflexivity.
Qed.


Lemma erasure_subst_commutes Γ t A l σ :
  Γ ⊢d< l > t : A ->
  ∀ f, refines (fun_of_ctx Γ) f ->
  erasure l (t <[ σ ]) = erasure l t <[ erasure_subst f σ ].
Proof.
  rename l into l_.
  revert Γ.
  dependent induction t; intros Γ Wt Δ ref.
  all : destruct l_.
  all : (try rewrite erasure_prop; try rewrite erasure_prop; eauto).
  all: (simpl; apply type_inv in Wt; dependent destruction Wt).

  (* solves all cases not involving binders *)
  all:try solve [ subst;f_equal;eauto ].

  (* case var *)
  - unfold erasure_subst. unfold refines in ref.
    eapply varty_fun_of_ctx in var_in_ctx.
    eapply ref in var_in_ctx as (j & eq).
    rewrite eq.
    apply erasure_irrel.
  (* case lam *)
  - destruct l.
    + f_equal. ssimpl. f_equal.
      transitivity  ((erasure l0 t3) <[ erasure (ty 0) (var 0) .: erasure_subst Δ σ >> ren_term ↑]).
      2 : eauto.
      setoid_rewrite <- erasure_subst_cons.
      eapply IHt3; eauto. setoid_rewrite cons_ctx_commute. eauto using refines_cons.
    + rasimpl. 
      erewrite IHt3; eauto. 
      2:setoid_rewrite cons_ctx_commute; eapply refines_cons; eassumption. 
      Unshelve. 2:eapply 0.
      asimpl_unsafe. eapply subst_term_morphism. 2:reflexivity.
      intro. destruct a.
      reflexivity. simpl.
      rewrite erasure_subst_cons.
      unfold ">>". simpl. rasimpl. reflexivity.
   (* case rec *)
  - destruct l. 
    + rasimpl. f_equal; ssimpl; eauto.
    + f_equal; ssimpl; eauto.
  - f_equal; ssimpl; eauto.
    transitivity ((erasure l t3) <[ erasure (ty 0) (var 0) .: (erasure (ty 0) (var 1) .: erasure_subst Δ σ >> ren_term (↑ >> ↑))]).
    2: eauto.
    setoid_rewrite <- erasure_subst_cons2.
    eapply IHt3; eauto. setoid_rewrite cons_ctx_commute. setoid_rewrite cons_ctx_commute. eauto using refines_cons.
  - f_equal; ssimpl; eauto. inversion H.
Qed.




Lemma redu_meta t u u' :
    t ---> u ->
    u = u' ->
    t ---> u'.
Proof.
    intros. subst. auto.
Qed.

Lemma red_erasure Γ l t u A :
    Γ ⊢d< l > t --> u : A ->
    (erasure l t) ---> (erasure l u) \/ erasure l t = erasure l u.
Proof.
    intros. remember l. revert l Heql0.
    dependent induction H; intros l' Heql0.
    all:destruct l'; [ subst | try rewrite Heql0 in * ;right;rewrite erasure_prop ;rewrite erasure_prop ; reflexivity].
    all: unfold Ru in *;
    intros; simpl;
    try rewrite subst_erasure;
    try setoid_rewrite erasure_cons;
    try setoid_rewrite erasure_cons2;
    eauto using red_untyped.

    - destruct i. 
      + edestruct IHred. reflexivity.
        * left. eauto using red_untyped.
        * right. simpl in H3. rewrite H3. reflexivity.
      + edestruct IHred. reflexivity.
        * left. eauto using red_untyped.
        * right. simpl in H3. rewrite H3. reflexivity.
    - destruct i. 
      + econstructor. eapply redu_meta.
        eapply redu_beta. erewrite erasure_subst_commutes. 2:eauto.
          2:{ setoid_rewrite cons_ctx_commute.
              eapply refines_cons'; eauto. eapply refines_all. }
        eapply subst_term_morphism; eauto.
        unfold pointwise_relation. intros a0; destruct a0; unfold erasure_subst; simpl; reflexivity.
      + right.     
        transitivity (erasure (ty n) t <[(erasure prop u) ..]).
        rasimpl.
        rewrite erasure_prop. reflexivity.
        erewrite erasure_subst_commutes; eauto.
        2:setoid_rewrite cons_ctx_commute; eapply refines_cons', refines_all.
        eapply subst_term_morphism; eauto.
        intro. destruct a; reflexivity.
    - edestruct IHred;eauto.
      + left. econstructor; eauto.
      + right. rewrite H3. reflexivity.
    - econstructor. eapply redu_meta.
      eapply redu_rec_succ. erewrite erasure_subst_commutes. 2:eauto.
        2:{ setoid_rewrite cons_ctx_commute.
            eapply refines_cons'; eauto. eapply refines_all. }
      eapply subst_term_morphism; eauto.
      unfold pointwise_relation. 
      intros a0; destruct a0; unfold erasure_subst; simpl. reflexivity. 
      destruct a0; unfold erasure_subst; simpl; reflexivity.
    - dependent destruction Heql0. destruct i.
      right. reflexivity. right. reflexivity.
Qed.


Reserved Notation "t -->> u" (at level 50, u at next level).

Inductive reddu : term -> term -> Prop :=
  | reddu_refl t : t -->> t
  | reddu_step t u v : t ---> v -> v -->> u -> t -->> u
where "t -->> t'" := (reddu t t').

Lemma redd_erasure Γ l t u A :
    Γ ⊢d< l > t -->> u : A ->
    (erasure l t) -->> (erasure l u).
Proof.
    intros. dependent induction H; eauto using reddu.
    eapply red_erasure in H. destruct H.
    - eauto using reddu.
    - rewrite H. eassumption.
Qed.

Derive Signature for red_untyped.

Lemma redu_fun t u v :
    t ---> u ->
    t ---> v ->
    u = v.
Proof.
    intro. generalize v. clear v.
    dependent induction H; intros; eauto using red_untyped.
    - dependent destruction H0.
      + erewrite IHred_untyped; eauto.
      + dependent destruction H.
    - dependent destruction H.
      dependent destruction H.
      reflexivity.
    - dependent destruction H0.
      + erewrite IHred_untyped; eauto.
      + dependent destruction H.
      + dependent destruction H.
    - dependent destruction H.
      dependent destruction H.
      reflexivity.
    - dependent destruction H.
      dependent destruction H.
      reflexivity.
Qed.

Lemma reddu_fun t u v :
    t -->> u -> val u ->
    t -->> v -> val v ->
    u = v.
Proof.
    intros.  generalize v H1 H2. clear v H1 H2.
    dependent induction H.
    - intros. dependent destruction H1.
      reflexivity.
      destruct t; dependent destruction H; dependent destruction H0.
    - intros. dependent destruction H2.
      destruct t; dependent destruction H; dependent destruction H3.
      eapply redu_fun in H; eauto. subst.
      eapply IHreddu in H4; eauto.
Qed.


Inductive eval : term -> nat -> Prop :=
| eval_0 t :
    t -->> zero ->
    eval t 0
| eval_S t u n :
    t -->> succ u ->
    eval u n ->
    eval t (S n).


Lemma eval_functional t n m :
  eval t n -> eval t m -> n = m.
Proof.
  intro. generalize m. clear m. dependent induction H.
  - intros. dependent destruction H0; eauto.
    eapply reddu_fun in H0. 2:eapply H. 
    inversion H0. all: eauto.
  - intros. dependent destruction H1; eauto.
    * eapply reddu_fun in H. 2:eapply H1. 
      inversion H. all: eauto.
    * eapply reddu_fun in H. 2:eapply H1.
      2,3:eauto. dependent destruction H.
      eapply IHeval in H2. subst. reflexivity.
Qed.

Lemma deval_to_eval t k :
  deval t k ->
  eval (erasure (ty 0) t) k.
Proof.
  intro. induction H.
  - eapply redd_erasure in H. econstructor. eassumption.
  - econstructor; eauto. eapply redd_erasure in H.
    eassumption.
Qed.


Lemma erasure_transp_to_cast t l:
  erasure l (transp_to_cast t) = erasure l t.
Proof.
  revert l . induction t; eauto; intros.
  all: lazymatch goal with
    |- erasure ?l _ = _ => destruct l
  end.
  all:try solve [rewrite erasure_prop; rewrite erasure_prop; reflexivity].
  - destruct l.  
    + simpl. rewrite IHt3. reflexivity.
    + simpl. rewrite IHt3. reflexivity.
  - destruct l.
    + simpl. rewrite IHt3. rewrite IHt4. reflexivity.
    + simpl. rewrite IHt3. reflexivity.
  - simpl. rewrite IHt. reflexivity.
  - simpl. rewrite IHt2. rewrite IHt3. rewrite IHt4. reflexivity.
  - simpl. destruct l0. unfold transp_of_cast. simpl. rewrite IHt4.  reflexivity.
    simpl.  rewrite IHt4. reflexivity.
  - simpl. rewrite IHt4. reflexivity.
Qed.

Theorem correctness_erasure t : 
    ∙ ⊢p< ty 0 > t : Nat ->
    exists e k, 
      ∙ ⊢p< prop > e : eqtype (ty 0) Nat t (mk_Nat k) /\
      eval (erasure (ty 0) t) k /\
      (forall k', eval (erasure (ty 0) t) k' -> k = k').
Proof.
  intros. eapply prop_canonicity in H as (? & ? & ? & ? & ?).
  eapply deval_to_eval in H0. rewrite erasure_transp_to_cast in H0.
  eexists _, _. intuition eauto using eval_functional.
Qed.