
From Stdlib Require Import Utf8 List Arith Bool Lia.
From EqInSProp Require Import core unscoped AST SubstNotations RAsimpl AST_rasimpl Util BasicAST Typing BasicMetaTheory. 
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
Require Import Equations.Prop.DepElim.
From Equations Require Import Equations.

Import ListNotations.
Import CombineNotations.

(* Definition eqtype_cong l l' A a b P e  := 
  transp l' prop A a (eqtype (Ax l) (Sort l) (S ⋅ (P <[ a..])) ((S ⋅ P) <[ (var 0)..])) (eqrefl (Ax l) (Sort l) (P <[ a..])) b e. *)

Lemma type_eq_cong Γ l n A a b P e :
    Γ ,, (ty n , A) ⊢d< Ax l > P : Sort l -> 
    Γ ⊢d< ty n > a : A ->
    Γ ⊢d< ty n > b : A ->
    Γ ⊢d< prop > e : eqtype (ty n) A a b ->
    Γ ⊢d< prop > eqtype_cong l (ty n) A a b P e : eqtype (Ax l) (Sort l) (P <[a..]) (P <[b..]).
Proof.
  intros.
  eapply meta_conv.
  1:eapply type_transp; eauto using validity_ty_ty.
  3:rasimpl; reflexivity.
  - econstructor; eauto using typing, validity_ty_ctx. 2:rasimpl; eauto.
    eapply type_ren; eauto using WellRen_S, validity_ty_ctx.
    1: eapply subst_ty; eauto using validity_ty_ctx, subst_one.
    rasimpl; reflexivity.
  - rasimpl. econstructor; eauto using typing, validity_ty_ctx.
    eapply subst_ty; eauto using validity_ty_ctx, subst_one.
Qed.

Lemma conv_eq_cong Γ l n A A' a a' b b' P P' e e' :
    Γ ⊢d< Ax (ty n) > A ≡ A' : Sort (ty n) ->
    Γ ,, (ty n , A) ⊢d< Ax l > P ≡ P' : Sort l -> 
    Γ ⊢d< ty n > a ≡ a' : A ->
    Γ ⊢d< ty n > b ≡ b' : A ->
    Γ ⊢d< prop > e ≡ e' : eqtype (ty n) A a b ->
    Γ ⊢d< prop > eqtype_cong l (ty n) A a b P e ≡ eqtype_cong l (ty n) A' a' b' P' e' : eqtype (Ax l) (Sort l) (P <[a..]) (P <[b..]).
Proof.
  intros.
  eapply meta_conv_conv.
  1:eapply conv_transp; eauto using validity_ty_ty, validity_conv_left, conv_refl.
  3:rasimpl; reflexivity.
  - econstructor; eauto using conversion, validity_ty_ctx, validity_conv_left. 2:rasimpl; eauto.
    eapply conv_ren; eauto using WellRen_S, validity_ty_ctx, validity_conv_left.
    1: eapply subst_conv; eauto using validity_ty_ctx, substs_one, validity_conv_left.
    rasimpl; reflexivity.
  - rasimpl. econstructor; eauto using conversion, validity_ty_ctx, validity_conv_left.
    eapply subst_conv; eauto using validity_ty_ctx, substs_one, validity_conv_left.
Qed.
(* 
Definition transp_of_cast l l' A a P p b e := 
  match l' with 
    | prop => transp l prop A a P p b e 
    | ty i => cast l' (P <[a..]) (P <[b..]) (eqtype_cong l' l A a b P e) p 
  end. *)

Lemma type_transp_of_cast :
    ∀ Γ n l A a P p b e,
      Γ ⊢d< Ax (ty n) > A : Sort (ty n) ->
      Γ ⊢d< ty n > a : A ->
      Γ ,, (ty n , A) ⊢d< Ax l > P : Sort l ->
      Γ ⊢d< l > p : P <[a..] ->
      Γ ⊢d< ty n > b : A ->
      Γ ⊢d< prop > e : eqtype (ty n) A a b ->
      Γ ⊢d< l > transp_of_cast (ty n) l A a P p b e : P <[b..].
Proof.
  intros.
  destruct l.
  2:eapply type_transp; eauto.
  econstructor; eauto using subst_ty, validity_ty_ty, subst_one, validity_ty_ctx.
  eapply type_eq_cong; eauto.
Qed.



Lemma ren_transp_to_cast ρ t : ρ ⋅ (transp_to_cast t) = transp_to_cast (ρ ⋅ t).
Proof.
  revert ρ. induction t. all:eauto; intros; simpl.
  all:try rewrite IHt; try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4; try rewrite IHt5; try rewrite IHt6; try reflexivity.
  destruct l0;  unfold transp_of_cast.
  all:simpl.
  all:try rewrite IHt; try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4; try rewrite IHt5; try rewrite IHt6; try reflexivity.
  f_equal.
  - rewrite <- IHt2. rewrite <- IHt3. rasimpl. reflexivity.
  - rewrite <- IHt3. rewrite <- IHt5. rasimpl. reflexivity.
  - unfold eqtype_cong. simpl. f_equal; rewrite <- IHt2; rewrite <- IHt3. 1:rewrite <- IHt3.  1:ssimpl; reflexivity.
    ssimpl. reflexivity.
Qed.

Definition ctx_transp_to_cast (Γ : ctx) := List.map (fun e => match e with (l, A) => (l, transp_to_cast A) end) Γ.

Lemma transp_to_cast_in_ctx Γ x A l :
  Γ ∋< l > x : A -> (ctx_transp_to_cast Γ) ∋< l > x : (transp_to_cast A).
Proof.
  intro. induction H. 
  - simpl. rewrite <- ren_transp_to_cast. econstructor.
  - simpl. rewrite <- ren_transp_to_cast. econstructor. eassumption.
Qed.


Lemma ren_term_transp_to_cast ρ :
    pointwise_relation _ eq
    (ren_term ρ >> transp_to_cast) (transp_to_cast >> ren_term ρ).
Proof.
    unfold pointwise_relation. intros. unfold ">>".
    rewrite ren_transp_to_cast. reflexivity.
Qed.



Lemma subst_transp_to_cast t σ :
    transp_to_cast (t <[ σ ]) = (transp_to_cast t) <[ fun x => transp_to_cast (σ x)].
Proof.
    assert (pointwise_relation _ eq
            (ren_term S >> (ren_term S >> transp_to_cast))
            (ren_term (S >> S) >> transp_to_cast)) as aux.
        { unfold pointwise_relation. intros.  unfold ">>".
          ssimpl. reflexivity. }

    generalize σ. clear σ.
    induction t; intros; simpl; eauto.
    all:f_equal.
    all:try rewrite IHt; try rewrite IHt1; try rewrite IHt2; try rewrite IHt3; try rewrite IHt4; try rewrite IHt5;  eauto.
    all:unfold up_term_term; simpl;ssimpl; fold transp_to_cast. all: try setoid_rewrite aux.
    all: try setoid_rewrite ren_term_transp_to_cast. all:try reflexivity.
    unfold transp_of_cast. destruct l0.
    - simpl. f_equal; ssimpl. 1,2:reflexivity.
      unfold eqtype_cong. simpl. ssimpl. f_equal. f_equal. substify. reflexivity.
      substify. reflexivity.   rewrite IHt6. reflexivity.
    - rewrite IHt6. rasimpl. substify. ssimpl. reflexivity.
Qed.


Lemma subst_one_transp_to_cast t σ :
    pointwise_relation _ eq
    (fun x => transp_to_cast ((t .: σ) x)) ((transp_to_cast t) .: fun x => transp_to_cast (σ x)).
Proof.
  intro. destruct a; reflexivity.
Qed.



Ltac unfold_all_local :=
  repeat match goal with
  | H := ?rhs : ?ty |- _ => unfold H in *; clear H
  end.

Lemma cast_to_transp_to_cast i Γ A B e a :
    Γ ⊢d< Ax i > transp_to_cast A : Sort i ->
    Γ ⊢d< Ax i > transp_to_cast B : Sort i ->
    Γ ⊢d< prop > transp_to_cast e : eqtype (Ax i) (Sort i) (transp_to_cast A) (transp_to_cast B) ->
    Γ ⊢d< i > transp_to_cast a : transp_to_cast A ->
    Γ ⊢d< i > transp_to_cast (cast_of_transp i A B e a) ≡ cast i (transp_to_cast A) (transp_to_cast B) (transp_to_cast e) (transp_to_cast a) : transp_to_cast B.
Proof.
  intros.
  unfold cast_of_transp. simpl. unfold transp_of_cast. simpl.
  destruct i.
  - econstructor; eauto using conv_refl.
    + eapply type_eq_cong; eauto 7 using typing, varty, ctx_typing, validity_ty_ctx. 
    + eapply conv_irrel; eauto.
      eapply type_eq_cong; eauto 7 using typing, varty, ctx_typing, validity_ty_ctx.
  - eapply conv_irrel.
    + eapply meta_conv. 1:eapply type_transp; eauto.
      3:rasimpl;reflexivity.
      1:econstructor; eauto using typing, validity_ty_ctx.
      econstructor; eauto using validity_ty_ctx, typing, ctx_typing.
      econstructor.
    + econstructor; eauto.
Qed. 


Ltac commute_with_subst := try rewrite subst_transp_to_cast; try setoid_rewrite subst_one_transp_to_cast 
    ; try setoid_rewrite subst_one_transp_to_cast ; try setoid_rewrite subst_one_transp_to_cast ;try rewrite subst_transp_to_cast; try setoid_rewrite subst_one_transp_to_cast 
    ; try setoid_rewrite subst_one_transp_to_cast ; try setoid_rewrite subst_one_transp_to_cast ; try rewrite subst_transp_to_cast; try setoid_rewrite subst_one_transp_to_cast 
    ; try setoid_rewrite subst_one_transp_to_cast ; try setoid_rewrite subst_one_transp_to_cast ; try rewrite subst_transp_to_cast; try setoid_rewrite subst_one_transp_to_cast 
    ; try setoid_rewrite subst_one_transp_to_cast ; try setoid_rewrite subst_one_transp_to_cast .

Ltac commute_with_ren := try rewrite ren_transp_to_cast ; try rewrite ren_transp_to_cast ; try rewrite ren_transp_to_cast
  ; try rewrite ren_transp_to_cast ;try rewrite ren_transp_to_cast ; try rewrite ren_transp_to_cast ; try rewrite ren_transp_to_cast
  ; try rewrite ren_transp_to_cast ;try rewrite ren_transp_to_cast ; try rewrite ren_transp_to_cast ; try rewrite ren_transp_to_cast
  ; try rewrite ren_transp_to_cast ;try rewrite ren_transp_to_cast.

Lemma meta_conv_ctx M Γ t u A l Δ : 
  Γ ▹ M ⊢< l > t ≡ u : A ->
  Γ = Δ ->
  Δ ▹ M ⊢< l > t ≡ u : A.
Proof.
  intros. subst. eauto.
Qed.


Ltac meta_conv_ctx :=
  lazymatch goal with
  | |- _ ▹ _ ⊢< _ > _ : _ => eapply meta_ctx
  | |- _ ▹ _ ⊢< _ > _ ≡ _ : _ => eapply meta_conv_ctx
  end.

Ltac solve_absurd :=
  match goal with 
  | H : mobs = mlean |- _ => inversion H
  | H : mlean = mobs |- _ => inversion H
  end.


Lemma trans_p_to_d :
  (forall Γ l t A, 
    Γ ⊢p< l > t : A -> ctx_transp_to_cast Γ ⊢d< l > transp_to_cast t : transp_to_cast A
  ) /\ 
  (forall Γ l t u A, 
    Γ ⊢p< l > t ≡ u : A -> ctx_transp_to_cast Γ ⊢d< l > transp_to_cast t ≡ transp_to_cast u : transp_to_cast A
  ) /\
  (forall Γ, ⊢p Γ -> ⊢d ctx_transp_to_cast Γ).
Proof.
  eapply type_conv_ctx_mut; intros; eauto using typing, conversion, ctx_typing, transp_to_cast_in_ctx.
  all: try solve [solve_absurd].
  all: try solve [simpl; unfold_all_local; meta_conv; 
    [ econstructor ; try meta_conv_ctx ; try meta_conv ; try eassumption ; simpl;  commute_with_ren;  commute_with_subst ; reflexivity
    | simpl; commute_with_ren; commute_with_subst; simpl;  commute_with_ren; commute_with_subst; reflexivity ] ].
  all: try solve [simpl; unfold_all_local; meta_conv; 
    [ eapply meta_rhs_conv 
      ; [ econstructor ; try meta_conv_ctx ; try meta_conv ; try eassumption ; simpl;  commute_with_ren;  commute_with_subst ; reflexivity
      | simpl; commute_with_ren; commute_with_subst; simpl;  commute_with_ren; commute_with_subst; reflexivity ]
    | simpl; commute_with_ren; commute_with_subst; simpl;  commute_with_ren; commute_with_subst; reflexivity ] ].
  - simpl. eapply meta_conv. econstructor; eauto.
    1,2:eapply subst_ty; eauto using validity_ty_ctx, subst_one.
    2: eapply meta_conv; eauto.  2,3:commute_with_subst; eauto.
    eapply meta_conv.
    eapply type_eq_cong; eauto. reflexivity.

  - simpl. econstructor. econstructor; eauto.
    econstructor; eauto using conversion, validity_ty_ctx.
    2:commute_with_subst; eapply conv_refl; eauto using subst_ty, validity_ty_ctx, subst_one.
    commute_with_subst. eapply subst_conv; eauto using validity_ty_ctx, conv_refl.
    Opaque transp_to_cast. simpl. eapply substs_one, conv_sym. Transparent transp_to_cast.
    eapply cast_to_transp_to_cast; eauto using typing.
  - simpl. econstructor. eassert _ by shelve. 
    econstructor. 
    6:exact X. Unshelve.
    all: eauto using subst_conv, substs_one, validity_ty_ctx, validity_conv_left, validity_conv_right.
    2:eapply meta_conv_conv. 2:eassumption. 2:commute_with_subst;reflexivity.
    2:commute_with_subst; eapply conv_refl; eauto 7 using subst_ty, subst_one, validity_ty_ctx, validity_conv_left.
    eapply type_conv; eauto using validity_conv_right.
    econstructor; eauto using typing, validity_ty_ctx, conv_refl, subst_conv, substs_one.
    eapply conv_eq_cong; eauto.
  - simpl. eapply conv_conv. econstructor; eauto.
    econstructor; eauto using conversion, validity_ty_ctx, validity_conv_left.
    2:commute_with_subst; eapply conv_refl; eauto 6 using subst_ty, validity_ty_ctx, subst_one, validity_conv_left.
    commute_with_subst. eapply subst_conv; eauto using validity_ty_ctx, conv_refl, validity_conv_left.
    Opaque transp_to_cast. simpl. eapply substs_one, conv_sym. Transparent transp_to_cast.
    eapply cast_to_transp_to_cast; eauto using typing, validity_conv_left.
  - simpl.  eapply meta_conv_conv. econstructor; eauto using type_eq_cong, validity_conv_left,  validity_conv_right, subst_ty, subst_one, validity_ty_ctx.
    + eapply subst_conv; eauto using substs_one, conv_refl, validity_ty_ctx.
    + eapply meta_conv. eassumption. commute_with_subst. reflexivity. 
    + commute_with_subst. reflexivity.
  - simpl.  eapply meta_conv_conv. econstructor; eauto using type_eq_cong, validity_conv_left,  validity_conv_right, subst_ty, subst_one, validity_ty_ctx.
    + rewrite subst_transp_to_cast in H7. setoid_rewrite subst_one_transp_to_cast in H7. 
      rewrite subst_transp_to_cast in H7. setoid_rewrite subst_one_transp_to_cast in H7. 
      eassumption.
    + eapply meta_conv. eassumption. commute_with_subst. reflexivity. 
    + commute_with_subst. reflexivity.
  - simpl. eapply conv_eta; eauto. unfold_all_local. simpl in H3. commute_with_ren. eassumption.
  - econstructor; eauto.
Qed.
