
From Stdlib Require Import Utf8 List Arith Bool Lia.
From EqInSProp Require Import core unscoped AST SubstNotations RAsimpl AST_rasimpl Util BasicAST Typing. 
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
Require Import Equations.Prop.DepElim.
From Equations Require Import Equations.

Set Default Goal Selector "!".

Import ListNotations.
Import CombineNotations.

Open Scope subst_scope.


Derive Signature for varty.
Derive Signature for ctx_typing.
Derive Signature for typing.
Derive Signature for ConvCtx.
Derive Signature for WellSubst.
Derive Signature for WellRen.
Derive Signature for ConvSubst.
Derive NoConfusion for term.
Derive NoConfusion for level.



Lemma varty_unique Γ l x A B :
  Γ ∋< l > x : A →
  Γ ∋< l > x : B →
  A = B.
Proof.
  intros hA hB.
  induction hA in B, hB |- *.
  - inversion hB. reflexivity.
  - inversion hB. subst. firstorder congruence.
Qed.

Lemma Ax_inj l l' : Ax l = Ax l' → l = l'.
Proof.
  intro H. destruct l; destruct l'; inversion H; auto.
Qed.

(** Typing implies scoping *)

Lemma varty_scoped Γ l x A :
  Γ ∋< l > x : A →
  scoped (length Γ) (var x) = true.
Proof.
  induction 1.
  - reflexivity.
  - cbn - ["<?"] in *. rewrite Nat.ltb_lt in *. lia.
Qed.

Lemma typing_scoped M Γ l t A :
  Γ ▹ M ⊢< l > t : A →
  scoped (length Γ) t = true.
Proof.
  induction 1.
  all: try solve [ intros ; cbn - ["<?"] in * ; eauto using varty_scoped ].
  all: solve [
    intros ;
    cbn in * ;
    rewrite ?Bool.andb_true_iff in * ;
    intuition eauto
  ].
Qed.

Lemma typing_closed M l t A :
  ∙ ▹ M ⊢< l > t : A →
  closed t = true.
Proof.
  intros h.
  eapply typing_scoped with (Γ := ∙).
  eassumption.
Qed.

Lemma scoped_ren ρ k t :
  scoped k t = true →
  (Nat.iter k up_ren ρ) ⋅ t = t.
Proof.
  intros h.
  induction t in k, h |- *.
  all: try solve [ cbn ; eauto ].
  all: try solve [
    cbn in * ;
    rewrite ?Bool.andb_true_iff in * ;
    repeat change (upRen_term_term (Nat.iter ?k up_ren ?ρ)) with (Nat.iter (S k) up_ren ρ) ;
    intuition (f_equal ; eauto)
  ].
  cbn - ["<?"] in *. f_equal.
  apply Nat.ltb_lt in h.
  induction n as [| n ih] in k, h |- *.
  - destruct k. 1: lia.
    reflexivity.
  - destruct k. 1: lia.
    cbn. unfold ">>". f_equal.
    apply ih. lia.
Qed.

Corollary closed_ren ρ t :
  closed t = true →
  ρ ⋅ t = t.
Proof.
  intros h.
  eapply scoped_ren in h. eauto.
Qed.

Lemma conv_refl M Γ t l A :
  Γ ▹ M ⊢< l > t : A →
  Γ ▹ M ⊢< l > t ≡ t : A.
Proof.
  induction 1.
  all: try solve [ econstructor ; eauto 7 ].
Qed.

Lemma conv_refl_conv M Γ u v l A :
  Γ ▹ M ⊢< l > u ≡ v : A →
  Γ ▹ M ⊢< l > u ≡ u : A.
Proof.
  intros h.
  eapply conv_trans. 1: eassumption.
  apply conv_sym. assumption.
Qed.

Theorem refl_subst M Γ σ Δ :
  Γ ▹ M ⊢s σ : Δ →
  Γ ▹ M ⊢s σ ≡ σ : Δ.
Proof.
  induction 1.
  - constructor.
  - constructor.
    + eauto.
    + apply conv_refl. assumption.
Qed.

Lemma varty_meta Γ l x A B :
  Γ ∋< l > x : A →
  A = B →
  Γ ∋< l > x : B.
Proof.
  intros h ->. exact h.
Qed.

Lemma WellRen_meta Γ Γ' Δ Δ' ρ :
  Γ ⊢r ρ : Δ →
  Γ = Γ' →
  Δ = Δ' →
  Γ' ⊢r ρ : Δ'.
Proof.
  intros ? -> ->. auto.
Qed.

#[export] Instance WellRen_morphism :
  Proper (eq ==> (`=1`) ==> eq ==> iff) WellRen.
Proof.
  intros Γ ? <- ρ ρ' e Δ ? <-.
  revert ρ ρ' e. wlog_iff. intros ρ ρ' e h.
  induction h as [| ρ Δ l A h ih ho] in ρ', e |- *.
  - constructor.
  - constructor.
    + eapply ih. intros x. unfold ">>". apply e.
    + rewrite <- e. assumption.
Qed.

Lemma autosubst_simpl_WellRen :
  ∀ Γ Δ r s,
    RenSimplification r s →
    Γ ⊢r r : Δ ↔ Γ ⊢r s : Δ.
Proof.
  intros Γ Δ r s H.
  apply WellRen_morphism. 1,3: auto.
  apply H.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_WellRen : rasimpl_outermost.

Lemma WellRen_weak Γ Δ ρ l A :
  Γ ⊢r ρ : Δ →
  Γ ,, (l, A) ⊢r (ρ >> S) : Δ.
Proof.
  induction 1 as [| ρ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply varty_meta.
      * unfold ">>". constructor. eassumption.
      * rasimpl. reflexivity.
Qed.

Lemma WellRen_up Γ Δ l A A' ρ :
  Γ ⊢r ρ : Δ →
  A' = ρ ⋅ A →
  Γ ,, (l, A') ⊢r up_ren ρ : Δ ,, (l, A).
Proof.
  intros h p. subst.
  constructor.
  - rasimpl. apply WellRen_weak. assumption.
  - rasimpl. cbn. eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Lemma varty_ren Γ Δ ρ x l A :
  Γ ∋< l > x : A →
  Δ ⊢r ρ : Γ →
  Δ ∋< l > ρ x : ρ ⋅ A.
Proof.
  intros hx hr.
  induction hr as [| ρ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma WellRen_comp Γ Δ Θ ρ ρ' :
  Δ ⊢r ρ : Θ →
  Γ ⊢r ρ' : Δ →
  Γ ⊢r (ρ >> ρ') : Θ.
Proof.
  intros hρ hρ'.
  induction hρ as [| ρ Θ i B h ih ho] in ρ', Γ, hρ' |- *.
  - constructor.
  - constructor.
    + eauto.
    + unfold ">>". eapply varty_meta.
      1: eauto using varty_ren.
      rasimpl. reflexivity.
Qed.

Lemma WellRen_id Γ :
  Γ ⊢r id : Γ.
Proof.
  induction Γ as [| [l A] Γ ih].
  - constructor.
  - constructor.
    + change (S >> id) with (id >> S).
      eauto using WellRen_weak.
    + constructor.
Qed.

Lemma WellRen_S Γ l A :
  Γ ,, (l, A) ⊢r S : Γ.
Proof.
  change S with (id >> S).
  apply WellRen_weak.
  apply WellRen_id.
Qed.

Lemma meta_conv M Γ t l A B :
  Γ ▹ M ⊢< l > t : A →
  A = B →
  Γ ▹ M ⊢< l > t : B.
Proof.
  intros ? ->. auto.
Qed.

Lemma meta_lvl Γ t A i j M :
  Γ ▹ M ⊢< i > t : A →
  i = j →
  Γ ▹ M ⊢< j > t : A.
Proof.
  intros ? ->. assumption.
Qed.

Lemma meta_conv_conv Γ u v l A B M :
  Γ ▹ M ⊢< l > u ≡ v : A →
  A = B →
  Γ ▹ M ⊢< l > u ≡ v : B.
Proof.
  intros ? ->. auto.
Qed.

Lemma meta_lvl_conv Γ u v l l' A M :
  Γ ▹ M ⊢< l > u ≡ v : A →
  l = l' →
  Γ ▹ M ⊢< l' > u ≡ v : A.
Proof.
  intros ? ->. auto.
Qed.

Lemma meta_rhs_conv Γ u v w l A M :
  Γ ▹ M ⊢< l > u ≡ v : A →
  v = w →
  Γ ▹ M ⊢< l > u ≡ w : A.
Proof.
  intros ? ->. auto.
Qed.

Lemma validity_ctx M :
  (∀ Γ l t A,
    Γ ▹ M ⊢< l > t : A →
    ▹ M ⊢ Γ
  ) ∧
  (∀ Γ l u v A,
    Γ ▹ M ⊢< l > u ≡ v : A →
    ▹ M ⊢ Γ).
Proof.
  apply typing_mutind. all: eauto.
Qed.

Corollary validity_ty_ctx M Γ l t A :
  Γ ▹ M ⊢< l > t : A →
  ▹ M ⊢ Γ.
Proof.
  intros. eapply validity_ctx in H; eauto.
Qed.

Corollary validity_conv_ctx M Γ l t u A :
  Γ ▹ M ⊢< l > t ≡ u : A →
  ▹ M ⊢ Γ.
Proof.
  intros. eapply validity_ctx in H; eauto.
Qed.


Lemma type_cast_of_transp i Γ A B e a :
  Γ ⊢p< Ax i > A : Sort i ->
  Γ ⊢p< Ax i > B : Sort i ->
  Γ ⊢p< prop > e : eqtype (Ax i) (Sort i) A B ->
  Γ ⊢p< i > a : A ->
  Γ ⊢p< i > cast_of_transp i A B e a : B.
Proof.
  intros.
  unfold cast_of_transp.
  destruct i.
  - eapply meta_conv. 1:eapply type_transp_ty; eauto.
    * econstructor; eauto using validity_ty_ctx.
    * econstructor. 1:econstructor; eauto using validity_ty_ctx, typing.
      eapply varty_meta.
      1:econstructor. reflexivity. 
    * rasimpl;reflexivity.
  - eapply meta_conv. 1:eapply type_transp; eauto.
    * econstructor; eauto using validity_ty_ctx.
    * econstructor. 1:econstructor; eauto using validity_ty_ctx, typing.
      eapply varty_meta.
      1:econstructor. reflexivity. 
    * rasimpl;reflexivity.
Qed.


Lemma conv_cast_of_transp Γ i A A' B B' e e' a a' :
    Γ ⊢p< Ax i > A ≡ A' : Sort i ->
    Γ ⊢p< Ax i > B ≡ B' : Sort i ->
    Γ ⊢p< prop > e : eqtype (Ax i) (Sort i) A B ->
    Γ ⊢p< prop > e' : eqtype (Ax i) (Sort i) A' B' ->
    Γ ⊢p< prop > e ≡ e' : eqtype (Ax i) (Sort i) A B ->
    Γ ⊢p< i > a ≡ a' : A ->
    Γ ⊢p< i > cast_of_transp i A B e a ≡ cast_of_transp i A' B' e' a' : B.
Proof.
  intros.
  unfold cast_of_transp.
  destruct i.
  - eapply meta_conv_conv. 1:eapply conv_transp_ty; eauto.
    * econstructor; eauto using validity_ty_ctx.
    * econstructor; eauto using validity_ty_ctx.
    * econstructor. 2:econstructor; eauto using validity_ty_ctx, typing.
      eapply varty_meta.
      1:econstructor. reflexivity. 
    * rasimpl;reflexivity.
  - eapply meta_conv_conv. 1:eapply conv_transp; eauto.
    * econstructor; eauto using validity_ty_ctx.
    * econstructor; eauto using validity_ty_ctx.
    * econstructor. 2:econstructor; eauto using validity_ty_ctx, typing.
      eapply varty_meta.
      1:econstructor. reflexivity. 
    * rasimpl;reflexivity.
Qed.

Lemma cast_of_transp_on_refl Γ i A e a :
      Γ ⊢p< prop > e : eqtype (Ax i) (Sort i) A A ->  
      Γ ⊢p< Ax i > A : Sort i ->
      Γ ⊢p< i > a : A ->
      Γ ⊢p< i > cast_of_transp i A A e a ≡ a : A.
Proof.
  intros. unfold cast_of_transp. destruct i.
  - destruct flag_transp_case. 
    + eapply meta_conv_conv. 1:eapply conv_transp_refl; eauto.
      * econstructor; eauto using validity_ty_ctx.
      * econstructor. 1:econstructor; eauto using validity_ty_ctx, typing.
        eapply varty_meta.
        1:econstructor. reflexivity.
      * eauto using conv_refl. 
      * rasimpl;reflexivity.
    + eapply meta_conv_conv. 1:eapply conv_transp_motive; eauto.
      * econstructor; eauto using validity_ty_ctx.
      * econstructor. 1:econstructor; eauto using validity_ty_ctx, typing.
        eapply varty_meta.
        1:econstructor. reflexivity.
      * eauto using conv_refl. 
      * rasimpl;reflexivity.
  - eapply conv_irrel; eauto using type_cast_of_transp.
Qed.


Lemma thread_pi M Γ i j A B :
  Γ ▹ M ⊢< Ax i > A : Sort i →
  (▹ M ⊢ Γ ,, (i, A) → Γ ,, (i, A) ▹ M ⊢< Ax j > B : Sort j) →
  Γ ▹ M ⊢< Ax (Ru i j) > Pi i j A B : Sort (Ru i j).
Proof.
  intros.
  firstorder eauto using type_pi, ctx_cons, validity_ty_ctx.
Qed.

Lemma well_rcons_alt Γ Δ x ρ l A :
  Γ ⊢r ρ : Δ →
  Γ ∋< l > x : ρ ⋅ A →
  Γ ⊢r (x .: ρ) : Δ ,, (l , A).
Proof.
  intros hr hx.
  constructor.
  - erewrite autosubst_simpl_WellRen. 2: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma varty0_eq Γ l A B :
  S ⋅ A = B →
  Γ ,, (l , A) ∋< l > 0 : B.
Proof.
  intros <-.
  constructor.
Qed.

Lemma vartyS_eq Γ i j A B C x :
  Γ ∋< i > x : A →
  S ⋅ A = C →
  Γ ,, (j, B) ∋< i > S x : C.
Proof.
  intros h <-.
  constructor. assumption.
Qed.

Ltac meta_conv :=
  lazymatch goal with
  | |- _ ▹ _ ⊢< _ > _ : _ => eapply meta_conv
  | |- _ ▹ _ ⊢< _ > _ ≡ _ : _ => eapply meta_conv_conv
  end.

Ltac subst_def :=
  lazymatch goal with
  | u := _ |- _ => subst u
  end.

Create HintDb sidecond.

Hint Resolve
  WellRen_up WellRen_comp WellRen_S well_rcons_alt varty0_eq vartyS_eq
  ctx_nil ctx_cons
  : sidecond.

Hint Extern 100 (_ = _) =>
  rasimpl ; reflexivity : sidecond.

Hint Extern 1000 (_ = _) =>
  repeat subst_def ; rasimpl ; reflexivity : sidecond.

Ltac ren_ih :=
  lazymatch goal with
  | |- _ ▹ _ ⊢< _ > _ ⋅ _ ⋅ _ : _ => rasimpl ; ren_ih
  | ih : ∀ (Δ : ctx) (ρ : nat → nat), ▹ _ ⊢ Δ → Δ ⊢r ρ : ?Γ → Δ ▹ _ ⊢< _ > ρ ⋅ ?t : _ |- _ ▹ _ ⊢< _ > ?r ⋅ ?t : _ =>
    eapply meta_conv ; [
      eapply ih with (ρ := r) ; [
        repeat (eassumption + eapply ctx_nil + eapply ctx_cons + eapply type_nat) ;
        ren_ih
      | eauto with sidecond
      ]
    | eauto with sidecond
    ]
  | ih : ∀ (Δ : ctx) (ρ : nat → nat), ▹ _ ⊢ Δ → Δ ⊢r ρ : _ → Δ ▹ _ ⊢< _ > ρ ⋅ ?u ≡ ρ ⋅ ?v : _ |- _ ▹ _ ⊢< _ > ?r ⋅ ?u ≡ _ ⋅ ?v : _ =>
    eapply meta_conv_conv ; [
      eapply ih with (ρ := r) ; [
        repeat (eassumption + eapply ctx_nil + eapply ctx_cons + eapply type_nat) ;
        ren_ih
      | eauto with sidecond
      ]
    | eauto with sidecond
    ]
  | |- _ => eauto with sidecond
  end.

Ltac typing_ren_tac :=
  intros ; cbn in * ;
  meta_conv ; [
    econstructor ;
    ren_ih
  | eauto with sidecond
  ].

Ltac comp_rule :=
  first [
    eapply conv_cast_refl
  | eapply conv_cast_pi
  | eapply conv_beta
  | eapply conv_rec_zero
  | eapply conv_rec_succ
  ].

Ltac typing_ren_comp_tac :=
  intros ; cbn in * ;
  meta_conv ; [
    eapply meta_rhs_conv ; [
      comp_rule ;
      ren_ih
    | eauto with sidecond
    ]
  | eauto with sidecond
  ].

Lemma typing_conversion_ren M :
  (∀ Γ l t A,
    Γ ▹ M ⊢< l > t : A →
    ∀ Δ ρ,
      ▹ M ⊢ Δ →
      Δ ⊢r ρ : Γ →
      Δ ▹ M ⊢< l > ρ ⋅ t : ρ ⋅ A
  ) ∧
  (∀ Γ l u v A,
    Γ ▹ M ⊢< l > u ≡ v : A →
    ∀ Δ ρ,
      ▹ M ⊢ Δ →
      Δ ⊢r ρ : Γ →
      Δ ▹ M ⊢< l > ρ ⋅ u ≡ ρ ⋅ v : ρ ⋅ A).
Proof.
  apply typing_mutind.
  1, 20: solve [ intro ; cbn ; econstructor ; eauto using varty_ren ].
  all: try solve [
    intros ; try econstructor ; eauto with sidecond
  ].
  all: try solve [ typing_ren_tac ].
  all: try solve [ typing_ren_comp_tac ].
  - intros. cbn in *. rewrite closed_ren.
    2:{ eapply typing_closed. eassumption. }
    econstructor. all: eassumption.
  - intros. cbn in *. rewrite closed_ren.
    2:{ eapply typing_closed. eassumption. }
    econstructor. all: eassumption.
  - intros ; cbn in *.
    meta_conv.
    + eapply meta_rhs_conv. 
      * eapply conv_transp_motive; eauto with sidecond.
        1:eapply meta_conv; eauto with sidecond.
        ** replace ((upRen_term_term ρ ⋅ P) <[ (ρ ⋅ a)..]) with (ρ ⋅ (P <[ a..])). 2:rasimpl;reflexivity.
           eauto with sidecond.
        ** replace ((upRen_term_term ρ ⋅ P) <[ (ρ ⋅ b)..]) with (ρ ⋅ (P <[ b..])). 2:rasimpl;reflexivity.
           eauto with sidecond.
        ** replace ((upRen_term_term ρ ⋅ P) <[ (ρ ⋅ a)..]) with (ρ ⋅ (P <[ a..])). 2:rasimpl;reflexivity.
           replace ((upRen_term_term ρ ⋅ P) <[ (ρ ⋅ b)..]) with (ρ ⋅ (P <[ b..])). 2:rasimpl;reflexivity.
           eauto with sidecond.
      * reflexivity.
    + rasimpl. reflexivity.
  - (* eta *)
    intros ?????????????????? ih ? ρ **. cbn in *.
    eapply conv_eta. 3,4: ren_ih. 1,2: ren_ih. rasimpl. rasimpl in ih.
    eapply (ih _ (0 .: (ρ >> S))).
    1: econstructor; eauto.
    eauto with sidecond.
  - typing_ren_comp_tac.
    + rasimpl. f_equal. f_equal. f_equal.
      all: rasimpl. all: try reflexivity.
      all: substify. all: apply ext_term. all: intros [| []]. all: reflexivity.
    + rasimpl. apply ext_term. intros [].
    all: cbn. all: rasimpl. all: reflexivity.
Qed.

Lemma type_ren M Γ l t A Δ ρ A' :
  Γ ▹ M ⊢< l > t : A →
  ▹ M ⊢ Δ →
  Δ ⊢r ρ : Γ →
  A' = ρ ⋅ A →
  Δ ▹ M ⊢< l > ρ ⋅ t : A'.
Proof.
  intros h **. subst. eapply typing_conversion_ren in h. all: eauto.
Qed.

Lemma conv_ren M Γ l t u A Δ ρ A' :
  Γ ▹ M ⊢< l > t ≡ u : A →
  ▹ M ⊢ Δ →
  Δ ⊢r ρ : Γ →
  A' = ρ ⋅ A →
  Δ ▹ M ⊢< l > ρ ⋅ t ≡ ρ ⋅ u : A'.
Proof.
  intros h **. subst. eapply typing_conversion_ren in h ; eauto.
Qed.

Lemma ups_below k σ n :
  n < k →
  Nat.iter k up_term σ n = var n.
Proof.
  intro h.
  induction k as [| k ih] in n, σ, h |- *. 1: lia.
  cbn. destruct n as [| ].
  - reflexivity.
  - cbn. unfold ">>". unfold Nat.iter in ih. rewrite ih. 2: lia.
    reflexivity.
Qed.

Lemma scoped_subst σ k t :
  scoped k t = true →
  t <[ Nat.iter k up_term σ ] = t.
Proof.
  intros h.
  induction t in k, σ, h |- *.
  all: try solve [ cbn ; eauto ].
  all: try solve [
    cbn in * ;
    rewrite ?Bool.andb_true_iff in * ;
    repeat change (up_term_term (Nat.iter ?k up_term ?σ)) with (Nat.iter (S k) up_term σ) ;
    intuition (f_equal ; eauto)
  ].
  cbn - ["<?"] in *.
  apply ups_below.
  apply Nat.ltb_lt. assumption.
Qed.

Corollary closed_subst σ t :
  closed t = true →
  t <[ σ ] = t.
Proof.
  intros h.
  eapply scoped_subst in h. eauto.
Qed.

#[export] Instance WellSubst_morphism M :
  Proper (eq ==> eq ==> (`=1`) ==> iff) (WellSubst M).
Proof.
  intros Γ ? <- Δ ? <- σ σ' e.
  revert σ σ' e. wlog_iff. intros σ σ' e h.
  induction h as [| σ Δ l A h ih ho] in σ', e |- *.
  - constructor.
  - constructor.
    + eapply ih. intros x. unfold ">>". apply e.
    + rewrite <- e. assumption.
Qed.

Lemma autosubst_simpl_WellSubst M :
  ∀ Γ Δ r s,
    SubstSimplification r s →
    Γ ▹ M ⊢s r : Δ ↔ Γ ▹ M ⊢s s : Δ.
Proof.
  intros Γ Δ r s H.
  apply WellSubst_morphism. 1,2: auto.
  apply H.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_WellSubst : rasimpl_outermost.

Lemma well_scons_alt M Γ Δ σ u l A :
  Γ ▹ M ⊢s σ : Δ →
  Γ ▹ M ⊢< l > u : A <[ σ ] →
  Γ ▹ M ⊢s (u .: σ) : Δ ,, (l, A).
Proof.
  intros hs hu.
  constructor.
  - erewrite autosubst_simpl_WellSubst. 2: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma WellSubst_weak M  Γ Δ σ l A :
  Γ ▹ M ⊢s σ : Δ →
  Γ ▹ M ⊢< Ax l > A : Sort l →
  Γ ,, (l, A) ▹ M ⊢s (σ >> ren_term S) : Δ.
Proof.
  induction 1 as [| σ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply meta_conv.
      * unfold ">>". eapply typing_conversion_ren. 1: eassumption.
        1:econstructor; eauto using validity_ty_ctx.
        eapply WellRen_S.
      * rasimpl. reflexivity.
Qed.

Lemma WellSubst_weak_two M Γ Δ σ l A l' B :
  Γ ▹ M ⊢s σ : Δ →
  ▹ M ⊢ Γ ,, (l, A) ,, (l', B) →
  Γ ,, (l, A) ,, (l', B) ▹ M ⊢s (σ >> ren_term (S >> S)) : Δ.
Proof.
  intros.
  intros.  induction H.
  - econstructor.
  - econstructor. 1:ssimpl.  1: asimpl in IHWellSubst; eauto.
    ssimpl. eapply typing_conversion_ren in H1.
    1:eapply meta_conv. 1:eassumption.
    1:rasimpl; reflexivity.
    1:eauto.
    1: eapply WellRen_weak. eapply WellRen_S.
Qed.


Lemma WellSubst_weak_three M Γ Δ σ l A l' B l'' C :
  Γ ▹ M ⊢s σ : Δ →
  ▹ M ⊢ Γ ,, (l, A) ,, (l', B) ,, (l'', C) →
  Γ ,, (l, A) ,, (l', B) ,, (l'', C) ▹ M ⊢s (σ >> ren_term (S >> S >> S)) : Δ.
Proof.
  intros.  induction H.
  - econstructor.
  - econstructor. 1:ssimpl.  1: asimpl in IHWellSubst; eauto.
    ssimpl. eapply typing_conversion_ren in H1.
    1:eapply meta_conv. 1:eassumption.
    1:rasimpl; reflexivity.
    1:eauto.
    1: eapply WellRen_weak. 1:eapply WellRen_weak. eapply WellRen_S.
Qed.

Lemma WellSubst_up M Γ Δ l A A' σ :
  Γ ▹ M ⊢s σ : Δ →
  A' = A <[ σ ] →
  Γ ▹ M ⊢< Ax l > A <[ σ ] : Sort l →
  Γ ,, (l, A') ▹ M ⊢s up_term σ : Δ ,, (l, A).
Proof.
  intros. subst.
  constructor.
  - rasimpl. apply WellSubst_weak; assumption.
  - rasimpl. cbn. econstructor.
    1: econstructor; eauto using validity_ty_ctx.
   eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.


Lemma WellSubst_up_two M Γ Δ σ l l' B A A' B' :
  Γ ▹ M ⊢s σ : Δ →
  ▹ M ⊢ Γ ,, (l, A <[ σ ]) ,, (l', B <[ up_term σ ]) ->
  A' = A <[ σ ] -> B' = B <[ up_term σ ] ->
  Γ ,, (l, A') ,, (l', B') ▹ M ⊢s up_term (up_term σ) : Δ ,, (l, A) ,, (l', B).
Proof.
  intros. subst. dependent destruction H0.
  dependent destruction H0.
  econstructor. 1:econstructor.
  - rasimpl. eapply WellSubst_weak. 1:eapply WellSubst_weak.
    all:eauto.
  - rasimpl. cbn. econstructor.
    1: econstructor; eauto using validity_ty_ctx.
     eapply varty_meta.
    + constructor. constructor.
    + rasimpl. reflexivity.
  - rasimpl. cbn. econstructor.
    1: econstructor; eauto using validity_ty_ctx.
     eapply varty_meta.
    + constructor.
    + rasimpl. reflexivity.
Qed.

Lemma varty_subst M Γ Δ σ x l A :
  Γ ∋< l > x : A →
  Δ ▹ M ⊢s σ : Γ →
  Δ ▹ M ⊢< l > σ x : A <[ σ ].
Proof.
  intros hx hs.
  induction hs as [| σ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma WellSubst_meta M Γ Γ' Δ Δ' σ :
  Γ ▹ M ⊢s σ : Δ →
  Γ = Γ' →
  Δ = Δ' →
  Γ' ▹ M ⊢s σ : Δ'.
Proof.
  intros ? -> ->. auto.
Qed.

Lemma WellSubst_ren M Γ Δ ρ :
  Δ ⊢r ρ : Γ →
  ▹ M ⊢ Δ →
  Δ ▹ M ⊢s (ρ >> var) : Γ.
Proof.
  induction 1.
  - constructor.
  - constructor.
    + eauto.
    + rasimpl. unfold ">>".
      econstructor. all: eassumption.
Qed.

Lemma WellSubst_compr M Γ Δ Θ σ ρ :
  Δ ▹ M ⊢s σ : Θ →
  Γ ⊢r ρ : Δ →
  ▹ M ⊢ Γ →
  Γ ▹ M ⊢s (σ >> ren_term ρ) : Θ.
Proof.
  intros hσ hρ hΓ.
  induction hσ as [| σ Θ i B h ih ho] in ρ, Γ, hΓ, hρ |- *.
  - constructor.
  - constructor.
    + eauto.
    + unfold ">>". meta_conv.
      { eapply type_ren. all: eauto. }
      rasimpl. reflexivity.
Qed.

Hint Resolve
  WellSubst_up WellSubst_weak well_scons_alt WellSubst_ren WellSubst_compr
  : sidecond.

Ltac subst_ih :=
  lazymatch goal with
  | |- _ ▹ _ ⊢< _ > _ ⋅ _ ⋅ _ : _ => rasimpl ; subst_ih
  | ih : ∀ (Δ : ctx) (σ : nat → term), ▹ _ ⊢ Δ → Δ ▹ _ ⊢s σ : _ → Δ ▹ _ ⊢< _ > ?t <[ σ ] : _ |- _ ▹ _ ⊢< _ > ?t <[ ?s ] : _ =>
    eapply meta_conv ; [
      eapply ih with (σ := s) ; [
        repeat (eassumption + eapply ctx_nil + eapply ctx_cons + eapply type_nat) ;
        subst_ih
      | eauto with sidecond
      ]
    | eauto with sidecond
    ]
  | ih : ∀ (Δ : ctx) (σ : nat → term), ▹ _ ⊢ Δ → Δ ▹ _ ⊢s σ : _ → Δ ▹ _ ⊢< _ > ?u <[ σ ] ≡ ?v <[ σ ] : _ |- _ ▹ _ ⊢< _ > ?u <[ ?s ] ≡ ?v <[ _ ] : _ =>
    eapply meta_conv_conv ; [
      eapply ih with (σ := s) ; [
        repeat (eassumption + eapply ctx_nil + eapply ctx_cons + eapply type_nat) ;
        subst_ih
      | eauto with sidecond
      ]
    | eauto with sidecond
    ]
  | |- _ => eauto with sidecond
  end.

(* Would have been cool, but too slow *)
(* Hint Extern 2000 (⊢ _ ,, _) => econstructor ; [| subst_ih] : sidecond. *)

Ltac typing_subst_tac :=
  intros ; cbn in * ;
  meta_conv ; [
    econstructor ;
    subst_ih
  | eauto with sidecond
  ].

Ltac typing_subst_comp_tac :=
  intros ; cbn in * ;
  meta_conv ; [
    eapply meta_rhs_conv ; [
      comp_rule ;
      subst_ih
    | eauto with sidecond
    ]
  | eauto with sidecond
  ].

(* A bit weird but well *)
Hint Resolve type_nat : sidecond.

Lemma typing_conversion_subst M :
  (∀ Γ l t A,
    Γ ▹ M ⊢< l > t : A →
    ∀ Δ σ,
      ▹ M ⊢ Δ →
      Δ ▹ M ⊢s σ : Γ →
      Δ ▹ M ⊢< l > t <[ σ ] : A <[ σ ]
  ) ∧
  (∀ Γ l u v A,
    Γ ▹ M ⊢< l > u ≡ v : A →
    ∀ Δ σ,
      ▹ M ⊢ Δ →
      Δ ▹ M ⊢s σ : Γ →
      Δ ▹ M ⊢< l > u <[ σ ] ≡ v <[ σ ] : A <[ σ ]).
Proof.
  apply typing_mutind.
  20:{ intros. cbn. apply conv_refl. eauto using varty_subst. }
  all: try solve [ intros ; try econstructor ; eauto with sidecond ].
  all: try solve [ typing_subst_tac ].
  all: try solve [ typing_subst_comp_tac ].
  - intros. cbn. eauto using varty_subst.
  - intros. cbn in *. rewrite closed_subst.
    2:{ eapply typing_closed. eassumption. }
    econstructor. all: eassumption.
  - typing_subst_tac.
    eapply WellSubst_up. 1,2: eauto with sidecond.
    subst_ih.
  - typing_subst_tac.
    symmetry. apply closed_subst.
    eapply typing_closed. eassumption.
  - typing_subst_tac.
    eapply WellSubst_up. all: eauto with sidecond.
    subst_ih.
  - intros ; cbn in *.
    meta_conv.
    + eapply meta_rhs_conv. 
      * eapply conv_transp_motive; eauto 6 with sidecond.
        1:eapply meta_conv; eauto with sidecond.
        ** replace ((P <[ up_term_term σ]) <[ (a <[ σ])..]) with ((P <[ a..]) <[ σ]). 2:rasimpl;reflexivity.
           eauto with sidecond.
        ** replace ((P <[ up_term_term σ]) <[ (b <[ σ])..]) with ((P <[ b..]) <[ σ]). 2:rasimpl;reflexivity.
           eauto with sidecond.
        ** replace ((P <[ up_term_term σ]) <[ (a <[ σ])..]) with ((P <[ a..]) <[ σ]). 2:rasimpl;reflexivity.
           replace ((P <[ up_term_term σ]) <[ (b <[ σ])..]) with ((P <[ b..]) <[ σ]). 2:rasimpl;reflexivity.
           eauto with sidecond.
      * reflexivity.
    + rasimpl. reflexivity.
  - (* eta *)
    intros ?????????????????? ih ? σ **. cbn in *.
    eapply conv_eta. 3,4: subst_ih. 1,2: subst_ih.
    rasimpl. rasimpl in ih.
    specialize ih with (σ := up_term_term σ).
    cbn in ih. rasimpl in ih.
    eapply ih.
    1: econstructor; eauto.
    eauto with sidecond.
  - typing_subst_comp_tac.
    eapply WellSubst_up. all: eauto with sidecond.
    subst_ih.
  - typing_subst_comp_tac.
    eapply WellSubst_up. all: eauto with sidecond.
    subst_ih.
Qed.

Theorem subst_ty M Γ l t A Δ σ A' :
  ▹ M ⊢ Δ ->
  Δ ▹ M ⊢s σ : Γ ->
  Γ ▹ M ⊢< l > t : A ->
  A' = A <[ σ ] ->
  Δ ▹ M ⊢< l > t <[ σ ] : A'. 
Proof.
  intros. subst. eapply typing_conversion_subst in H1; eauto.
Qed.


Theorem subst_id M Γ :
  ▹ M ⊢ Γ ->
  Γ ▹ M ⊢s var : Γ.
Proof.
  induction Γ as [| (l, A) Γ ih].
  - constructor.
  - constructor.
    + eapply WellSubst_weak with (A := A) in ih; eauto.
      all:inversion H; eauto.
    + constructor; eauto. rasimpl. constructor.
Qed.

Lemma subst_one M Γ l A u :
  Γ ▹ M ⊢< l > u : A →
  Γ ▹ M ⊢s u .. : Γ ,, (l, A).
Proof.
  intros h.
  apply well_scons_alt.
  - apply subst_id; eauto using validity_ty_ctx.
  - rasimpl. assumption.
Qed.

Lemma WellSubst_conv M Γ Δ Ξ σ :
  Γ ▹ M ⊢s σ : Δ →
  ▹ M ⊢ Δ ≡ Ξ →
  Γ ▹ M ⊢s σ : Ξ.
Proof.
  intros hs hc.
  induction hs as [| σ Δ l A hs ih h ] in Ξ, hc |- *.
  - inversion hc. constructor.
  - inversion hc. subst.
    constructor.
    + eapply ih. assumption.
    + eapply type_conv.
      * eassumption.
      * eapply meta_conv_conv.
        { eapply typing_conversion_subst. all: eauto using validity_ty_ctx. }
        reflexivity.
Qed.


(* We show weaker versions of conv_in_ctx in which we require the assumption ▹ M ⊢ Δ.
  Once we have validity, we then prove the real conv_in_ctx which drop this assumption. *)
Lemma pre_conv_in_ctx_ty M Γ Δ t l A :
  Γ ▹ M ⊢< l > t : A →
  ▹ M ⊢ Δ ->
  ▹ M ⊢ Δ ≡ Γ →
  Δ ▹ M ⊢< l > t : A.
Proof.
  intros h h' hc.
  eapply typing_conversion_subst with (σ := var) in h.
  - rasimpl in h. eassumption.
  - assumption.
  - eapply WellSubst_conv. 2: eassumption.
    apply subst_id. assumption.
Qed.

Lemma pre_conv_in_ctx_conv M Γ Δ u v l A :
  Γ ▹ M ⊢< l > u ≡ v : A →
  ▹ M ⊢ Δ ->
  ▹ M ⊢ Δ ≡ Γ →
  Δ ▹ M ⊢< l > u ≡ v : A.
Proof.
  intros h h' hc.
  eapply typing_conversion_subst with (σ := var) in h.
  - rasimpl in h. eassumption.
  - assumption.
  - eapply WellSubst_conv. 2: eassumption.
    apply subst_id. assumption.
Qed.

Lemma valid_varty M Γ x A l :
  ▹ M ⊢ Γ →
  Γ ∋< l > x : A →
  Γ ▹ M ⊢< Ax l > A : Sort l.
Proof.
  intros hΓ h.
  induction hΓ as [| Γ i B hΓ ih hB] in x, l, A, h |- *.
  1: inversion h.
  inversion h.
  - subst.
    eapply meta_conv.
    + eapply typing_conversion_ren. 3: eapply WellRen_S.
      1:eassumption. econstructor; eauto.
    + reflexivity.
  - subst.
    eapply meta_conv.
    + eapply typing_conversion_ren.
      2:econstructor; eauto.
    2: eapply WellRen_S.
      eapply ih. eassumption.
    + reflexivity.
Qed.

Lemma ctx_conv_refl M Γ :
  ▹ M ⊢ Γ →
  ▹ M ⊢ Γ ≡ Γ.
Proof.
  induction 1 as [| Γ l A h ih hA].
  - constructor.
  - constructor. 1: assumption.
    apply conv_refl. assumption.
Qed.

#[export] Instance ConvSubst_morphism M :
  Proper (eq ==> eq ==> (`=1`) ==> (`=1`) ==> iff) (ConvSubst M).
Proof.
  intros Γ ? <- Δ ? <- σ σ' e θ θ' e'.
  revert σ σ' e θ θ' e'. wlog_iff. intros σ σ' e θ θ' e' h.
  induction h as [| σ θ Δ l A h ih ho] in σ', e, θ', e' |- *.
  - constructor.
  - constructor.
    + eapply ih; unfold ">>". all: intro ; eauto.
    + rewrite <- e, <- e'. assumption.
Qed.

Lemma autosubst_simpl_ConvSubst M :
  ∀ Γ Δ s1 s2 s3 s4,
    SubstSimplification s1 s2 →
    SubstSimplification s3 s4 →
    Γ ▹ M ⊢s s1 ≡ s3 : Δ ↔ Γ ▹ M ⊢s s2 ≡ s4 : Δ.
Proof.
  intros ?????? h1 h2.
  apply ConvSubst_morphism. 1,2: eauto.
  - apply h1.
  - apply h2.
Qed.

#[export] Hint Rewrite -> autosubst_simpl_ConvSubst : rasimpl_outermost.

Lemma conv_scons_alt M Γ Δ σ θ u v l A :
  Γ ▹ M ⊢s σ ≡ θ : Δ →
  Γ ▹ M ⊢< l > u ≡ v : A <[ σ ] →
  Γ ▹ M ⊢s (u .: σ) ≡ (v .: θ) : Δ ,, (l, A).
Proof.
  intros hs hu.
  constructor.
  - erewrite autosubst_simpl_ConvSubst. 2,3: exact _.
    assumption.
  - cbn. rasimpl. assumption.
Qed.

Lemma ConvSubst_weak M Γ Δ σ θ l A :
  Γ ▹ M ⊢s σ ≡ θ : Δ →
  Γ ▹ M ⊢< Ax l > A : Sort l ->
  Γ ,, (l, A) ▹ M ⊢s (σ >> ren_term S) ≡ (θ >> ren_term S) : Δ.
Proof.
  induction 1 as [| σ θ Δ i B h ih ho] in l, A |- *.
  - constructor.
  - constructor.
    + auto.
    + eapply meta_conv_conv.
      * unfold ">>". eapply typing_conversion_ren. 1: eassumption.
        1: econstructor; eauto using validity_ty_ctx.
        eapply WellRen_S.
      * rasimpl. reflexivity.
Qed.


Lemma ConvSubst_weak_two M Γ Δ σ θ l A l' B :
  Γ ▹ M ⊢s σ ≡ θ : Δ →
  ▹ M ⊢ Γ ,, (l, A) ,, (l', B ) ->
  Γ ,, (l, A) ,, (l', B) ▹ M ⊢s (σ >> ren_term (S >> S)) ≡ (θ >> ren_term (S >> S)) : Δ.
Proof.
  intros. induction H.
  1:econstructor.
  econstructor;eauto. 
  eapply meta_conv_conv.
  * unfold ">>". eapply typing_conversion_ren. 1: eassumption.
   1:eauto.
   eapply WellRen_weak, WellRen_S.
  * rasimpl. reflexivity.
Qed.


Lemma ConvSubst_weak_three M Γ Δ σ θ l A l' B l'' C :
  Γ ▹ M ⊢s σ ≡ θ : Δ →
  ▹ M ⊢ Γ ,, (l, A) ,, (l', B ) ,, (l'', C) ->
  Γ ,, (l, A) ,, (l', B) ,, (l'', C) 
    ▹ M ⊢s (σ >> ren_term (S >> S >> S)) ≡ (θ >> ren_term (S >> S >> S)) : Δ.
Proof.
  intros. induction H.
  1:econstructor. 1:econstructor; eauto.
  eapply meta_conv_conv.
  * unfold ">>". eapply typing_conversion_ren. 1: eassumption.
   1:eauto.
   eapply WellRen_weak, WellRen_weak, WellRen_S.
  * rasimpl. reflexivity.
Qed.


Lemma conv_substs_up M Γ Δ σ σ' l A :
  Γ ▹ M ⊢s σ ≡ σ' : Δ →
  Γ ▹ M ⊢< Ax l > A <[ σ ] : Sort l ->
  Γ ,, (l, A <[ σ ]) ▹ M ⊢s up_term σ ≡ up_term σ' : Δ ,, (l, A).
Proof.
  intros h h'.
  apply conv_scons_alt.
  - apply ConvSubst_weak; assumption.
  - constructor. 
    1:eapply varty_meta.
    1:econstructor; eauto using validity_ty_ctx.
    1:rasimpl; reflexivity.
    constructor; eauto using validity_ty_ctx.
Qed.




Lemma conv_substs_up_two M Γ Δ σ σ' l l' B A A' B' :
  Γ ▹ M ⊢s σ ≡ σ' : Δ →
  ▹ M ⊢ Γ ,, (l, A <[ σ ]) ,, (l', B <[ up_term σ ]) ->
  A' = A <[ σ ] -> B' = B <[ up_term σ ] ->
  Γ ,, (l, A') ,, (l', B') ▹ M ⊢s up_term (up_term σ) ≡ up_term (up_term σ') : Δ ,, (l, A) ,, (l', B).
Proof.
  intros. subst. dependent destruction H0. dependent destruction H0.
  apply conv_scons_alt.
  - apply ConvSubst_weak. 1:eapply conv_substs_up; eauto. eauto.
  - constructor.
    1:eapply varty_meta.
    1:econstructor; eauto using validity_ty_ctx.
    1:rasimpl; reflexivity.
    constructor. 1:constructor; eauto using validity_ty_ctx. eauto.
Qed.

Theorem substs_id M Γ :
  ▹ M ⊢ Γ ->
  Γ ▹ M ⊢s var ≡ var : Γ.
Proof.
  intros.
  induction Γ as [| (l, A) Γ ih].
  - constructor.
  - constructor.
    + inversion H. eapply ConvSubst_weak with (A := A) in ih.
      all:eassumption.
    + constructor. 
      1:eapply varty_meta. 1:econstructor.
      1:rasimpl;reflexivity.
      assumption.
Qed.

Lemma substs_one M Γ l A u v :
  Γ ▹ M ⊢< l > u ≡ v : A →
  Γ ▹ M ⊢s u .. ≡ v .. : Γ ,, (l, A).
Proof.
  intros h.
  apply conv_scons_alt.
  - apply substs_id. eauto using validity_conv_ctx.
  - rasimpl. assumption.
Qed.

Lemma varty_conv_substs M Γ Δ σ θ x l A :
  Γ ∋< l > x : A →
  Δ ▹ M ⊢s σ ≡ θ : Γ →
  Δ ▹ M ⊢< l > σ x ≡ θ x : A <[ σ ].
Proof.
  intros hx hs.
  induction hs as [| σ θ Γ i B h ih ho] in x, l, A, hx |- *.
  1: inversion hx.
  inversion hx. all: subst.
  - rasimpl. assumption.
  - rasimpl. apply ih. assumption.
Qed.

Lemma subst_conv_meta_conv_ctx M Γ Δ σ τ Γ' :
  Γ ▹ M ⊢s σ ≡ τ : Δ ->
  Γ = Γ' ->
  Γ' ▹ M ⊢s σ ≡ τ : Δ.
Proof.
  intros. subst. assumption.
Qed.

Lemma subst_meta_conv_ctx M Γ Δ σ Γ' :
  Γ ▹ M ⊢s σ : Δ ->
  Γ = Γ' ->
  Γ' ▹ M ⊢s σ : Δ.
Proof.
  intros. subst. assumption.
Qed.


Lemma pre_conv_in_ctx_subst M Γ Γ' Δ σ :
  Γ ▹ M ⊢s σ : Δ →
  ▹ M ⊢ Γ' ->
  ▹ M ⊢ Γ' ≡ Γ →
  Γ' ▹ M ⊢s σ : Δ.
Proof.
  intros. induction H. 1:econstructor.
  econstructor. 1:eauto.
  eapply pre_conv_in_ctx_ty; eauto.
Qed.

Lemma WellSubst_up_conv M Γ Δ l A A' σ :
  Γ ▹ M ⊢s σ : Δ →
  Γ ▹ M ⊢< Ax l > A' ≡ A <[ σ ] : Sort l ->
  Γ ▹ M ⊢< Ax l > A <[ σ ] : Sort l →
  Γ ▹ M ⊢< Ax l > A' : Sort l →
  Γ ,, (l, A') ▹ M ⊢s up_term σ : Δ ,, (l, A).
Proof.
  intros. subst.
  eapply pre_conv_in_ctx_subst.
  1:eapply WellSubst_up;eauto.
  all:econstructor;eauto using validity_ty_ctx, ctx_conv_refl.
Qed.


Lemma WellSubst_up_two_conv M Γ Δ σ l l' B A A' B' :
  Γ ▹ M ⊢s σ : Δ →
  ▹ M ⊢ Γ ,, (l, A') ,, (l', B') ->
  ▹ M ⊢ Γ ,, (l, A <[ σ ]) ,, (l', B <[ up_term σ ]) ->
  ▹ M ⊢ Γ ,, (l, A') ,, (l', B') ≡ Γ ,, (l, A <[ σ ]) ,, (l', B <[ up_term σ ]) ->
  Γ ,, (l, A') ,, (l', B') ▹ M ⊢s up_term (up_term σ) : Δ ,, (l, A) ,, (l', B).
Proof.
  intros.
  eapply pre_conv_in_ctx_subst.
  1:eapply WellSubst_up_two.
  all:eauto.
Qed.


Lemma conv_substs M Γ Δ σ σ' t l A :
  ▹ M ⊢ Δ ->
  Δ ▹ M ⊢s σ ≡ σ' : Γ →
  Δ ▹ M ⊢s σ : Γ →
  Δ ▹ M ⊢s σ' : Γ →
  Γ ▹ M ⊢< l > t : A →
  Δ ▹ M ⊢< l > t <[ σ ] ≡ t <[ σ' ] : A <[ σ ].
Proof.
  intros h hs hs' hst ht.
  induction ht in Δ, σ, σ', h, hs, hs', hst |- *; cbn.
  all : try solve [ econstructor ; eauto 15 using conv_substs_up, WellSubst_up_conv, WellSubst_up, ctx_typing, subst_ty ].
  - eauto using varty_conv_substs.
  - eapply meta_conv_conv.
    + econstructor. all: eauto 9 using conv_substs_up, WellSubst_up, ctx_typing, subst_ty.
    + rewrite closed_subst; eauto using typing_closed.
  - eapply meta_conv_conv.
    1:econstructor ; eauto 12 using WellSubst_up_conv, conv_substs_up, WellSubst_up, ctx_typing, subst_ty.
    rasimpl; reflexivity.
  - assert (Δ,, (ty 0, Nat) ▹ M ⊢< Ax l > P <[ up_term_term σ] : Sort l)
      by (eapply typing_conversion_subst in ht1; eauto using typing, ctx_typing, WellSubst_up).
    assert (Δ,, (ty 0, Nat) ▹ M ⊢< Ax l > P <[ up_term_term σ'] : Sort l) as h_
      by (eapply typing_conversion_subst in ht1; eauto using typing, ctx_typing, WellSubst_up).
    assert (Δ,, (ty 0, Nat) ▹ M ⊢< Ax l > P <[ up_term_term σ] ≡ P <[ up_term_term σ'] : Sort l) as h__.
    1:{ eapply IHht1; eauto using ctx_typing, typing, WellSubst_up.
        change Nat with (Nat <[ σ ]) at 1.
        eapply conv_substs_up; eauto using typing. }
    eapply meta_conv_conv.
    + econstructor.
          all : try solve [ (eapply meta_conv_conv + eapply meta_conv) ; [
        eauto 15 using ctx_typing, typing, WellSubst_up, WellSubst_up_conv, conv_substs_up, subst_conv_meta_conv_ctx, subst_meta_conv_ctx | rasimpl ; reflexivity]].
    + rasimpl; reflexivity.

  - eapply meta_conv_conv.
    + econstructor.
          all : try solve [ (eapply meta_conv_conv + eapply meta_conv) ; [
        eauto 12 using subst_ty, ctx_typing, typing, WellSubst_up, conv_substs_up, subst_conv_meta_conv_ctx, subst_meta_conv_ctx, WellSubst_up_conv | rasimpl ; reflexivity]].
    + rasimpl; reflexivity.
  - eapply meta_conv_conv.
    + econstructor.
          all : try solve [ (eapply meta_conv_conv + eapply meta_conv) ; [
        eauto 12 using subst_ty, ctx_typing, typing, WellSubst_up, conv_substs_up, subst_conv_meta_conv_ctx, subst_meta_conv_ctx, WellSubst_up_conv | rasimpl ; reflexivity]]. eassumption.
    + rasimpl; reflexivity.
  - eapply meta_conv_conv.
    1:try solve [ econstructor ; eauto 12 using conv_substs_up, WellSubst_up, ctx_typing, subst_ty, WellSubst_up_conv ].
    rasimpl; reflexivity.
  - eapply meta_conv_conv.
    1:try solve [ econstructor ; eauto 12 using conv_substs_up, WellSubst_up, ctx_typing, subst_ty, WellSubst_up_conv ].
    rasimpl; reflexivity.
  - eapply conv_conv. 1: eauto.
    eapply meta_conv_conv.
    + eapply typing_conversion_subst; eauto. all: eauto.
    + reflexivity.
Qed.

Theorem pre_subst_conv M Γ l t u A Δ σ τ A' :
  ▹ M ⊢ Δ →
  Δ ▹ M ⊢s σ : Γ ->
  Δ ▹ M ⊢s σ ≡ τ : Γ ->
  Δ ▹ M ⊢s τ : Γ ->
  Γ ▹ M ⊢< l > t : A ->
  Γ ▹ M ⊢< l > u : A ->
  Γ ▹ M ⊢< l > t ≡ u : A ->
  A' = A <[ σ ] ->
  Δ ▹ M ⊢< l > t <[ σ ] ≡ u <[ τ ] : A'.
Proof.
  intros hΔ hσ hστ hτ ht hu htu ->.
  eapply conv_trans.
  - eapply typing_conversion_subst in htu. all: eauto.
  - eapply conv_substs; eauto.
Qed.


Lemma subst_id_reduce1 : pointwise_relation _ eq (var 0 .: (S >> var)) var.
Proof.
    unfold pointwise_relation. intros.
    destruct a; reflexivity.
Qed.

Lemma subst_id_reduce2 : pointwise_relation _ eq (var 0 .: (var 1 .: (S >> (S >> var)))) var.
Proof.
    unfold pointwise_relation. intros.
    destruct a. 1:reflexivity. destruct a. 1:reflexivity. reflexivity.
Qed.

Lemma meta_tm_conv M Γ l t t' A : 
  Γ ▹ M ⊢< l > t : A ->
  t = t' ->
  Γ ▹ M ⊢< l > t' : A.
Proof.
  intros. subst. eauto.
Qed.

Lemma meta_tm_conv_conv M Γ l t t' u u' A :
  Γ ▹ M ⊢< l > t ≡ u : A ->
  t = t' ->
  u = u' ->
  Γ ▹ M ⊢< l > t' ≡ u' : A.
Proof.
  intros. subst. eauto.
Qed.

Lemma meta_ctx M Γ l t A Γ' : 
  Γ ▹ M ⊢< l > t : A ->
  Γ = Γ' ->
  Γ' ▹ M ⊢< l > t : A.
Proof.
  intros. subst. eauto.
Qed.

Lemma meta_ctx_conv M Γ Γ' Δ Δ' : 
  ▹ M ⊢ Γ ≡ Δ ->
  Γ = Γ' ->
  Δ = Δ' ->
  ▹ M ⊢ Γ' ≡ Δ'.
Proof.
  intros. subst. eauto.
Qed.


Lemma validity_gen M :
  (∀ Γ l t A,
    Γ ▹ M ⊢< l > t : A →
    Γ ▹ M ⊢< Ax l > A : Sort l
  ) ∧
  (∀ Γ l u v A,
    Γ ▹ M ⊢< l > u ≡ v : A →
    Γ ▹ M ⊢< l > u : A ∧ Γ ▹ M ⊢< l > v : A).
Proof.
  apply typing_mutind.
  all: try solve [ intros ; econstructor ; eauto using validity_ty_ctx, validity_conv_ctx].
  all: try solve [
    intros ; try econstructor ; try econstructor ; intuition eauto using validity_ty_ctx, validity_conv_ctx
  ].
  all:try solve [ intros ; intuition eauto 6 using conversion, typing].
  all: try solve [ intuition eauto using subst_ty, subst_one, validity_ty_ctx, conversion, typing, validity_ty_ctx, subst_one, valid_varty].
  all:intros.
  - eapply typing_conversion_ren in t as temp; eauto. 2:econstructor. Unshelve. 2:exact (fun _ => 0).
    rewrite closed_ren in temp; eauto using typing_closed.
  - eapply meta_lvl. 1:eapply type_sort. all:eauto.
  - econstructor. 1:eapply type_sort; eauto using validity_ty_ctx.
    all:eapply subst_ty; eauto.
    all:eauto using validity_ty_ctx, subst_one.
    eapply subst_one; eauto.
    unfold a1. eapply type_cast; eauto.
    eapply type_injpi1; eauto.
  - econstructor; eauto using typing, validity_ty_ctx. all:eapply subst_ty; eauto using subst_one, validity_ty_ctx.
    eapply subst_one. unfold a1. subst. eapply type_cast_of_transp; eauto. econstructor; eauto.
  - split ; econstructor. all: intuition eauto.
    eapply pre_conv_in_ctx_ty. all: eauto using ctx_typing, validity_ty_ctx, ctx_conv_refl, conv_ccons, conv_sym.
  - split.
    + econstructor. all: intuition eauto.
    + econstructor.
      * {
        econstructor. 1: intuition eauto.
        all: intuition eauto 9 using pre_conv_in_ctx_ty, ctx_conv_refl, conv_ccons, conv_sym, ctx_typing, validity_ty_ctx.
        eapply pre_conv_in_ctx_ty.
        - eapply type_conv. all: intuition eauto.
        - econstructor; eauto using validity_ty_ctx.
        - econstructor; eauto using conv_sym, ctx_conv_refl, validity_ty_ctx.
      }
      * apply conv_sym. constructor.
        all: intuition eauto.
  - split.
    + econstructor. all: intuition eauto.
    + eapply type_conv.
      * {
        econstructor. 1: intuition eauto.
        all: intuition eauto 8 using type_conv, pre_conv_in_ctx_ty, ctx_conv_refl, conv_ccons, conv_sym, ctx_typing, validity_ty_ctx.
        eapply type_conv. 1: intuition eauto.
        constructor. all: intuition eauto.
      }
      * {
        apply conv_sym. eapply conv_trans.
        - eapply meta_conv_conv.
          + eapply typing_conversion_subst.
            all: intuition eauto using subst_one, validity_ty_ctx.
          + reflexivity.
        - eapply meta_conv_conv.
          { eapply conv_substs.
            - eauto using validity_ty_ctx.
            - eapply substs_one. eauto.
            - eapply subst_one. intuition eauto.
            - intuition eauto using subst_one.
            - intuition eauto.
          }
          reflexivity.
      }
  - split.
    + econstructor. all: intuition eauto.
    + eapply type_conv.
      * {
        econstructor. all: intuition eauto.
        - eapply type_conv. 1: intuition eauto.
          eapply meta_conv_conv.
          + eapply typing_conversion_subst. 1,2: intuition eauto using validity_ty_ctx.
            eapply well_scons_alt.
            * apply subst_id. eauto using validity_ty_ctx.
            * cbn. constructor. eauto using validity_ty_ctx.
          + reflexivity.
        - eapply pre_conv_in_ctx_ty.
          + eapply type_conv. 1: intuition eauto.
            eapply meta_conv_conv.
            * {
              eapply typing_conversion_subst. 1: intuition eauto.
              1:econstructor; eauto using validity_ty_ctx.
              eapply well_scons_alt.
              - change (↑ >> (↑ >> var)) with (var >> ren_term S >> ren_term S).
                eapply WellSubst_weak.
                1:eapply WellSubst_weak.
                1:apply subst_id; eauto using validity_ty_ctx.
                1,2:eauto using typing, validity_ty_ctx.
              - cbn. constructor.
                eapply meta_conv.
                + repeat constructor. all:eauto using validity_ty_ctx.
                + reflexivity.
            }
            * reflexivity.
          + constructor. 1: eauto using ctx_conv_refl, validity_ty_ctx. eauto.
          + econstructor; eauto using ctx_conv_refl, conv_sym, validity_ty_ctx.
      }
      * {
        apply conv_sym. eapply conv_trans.
        - eapply meta_conv_conv.
          + eapply typing_conversion_subst.
            all: intuition eauto using subst_one, validity_ty_ctx.
          + reflexivity.
        - eapply meta_conv_conv.
          { eapply conv_substs.
            - eauto using validity_conv_ctx.
            - eapply substs_one. eauto.
            - eapply subst_one. intuition eauto.
            - eapply subst_one. intuition eauto.
            - intuition eauto.
          }
          reflexivity.
      }

  - destruct H0, H1, H2, H3, H4, H5. split.
    + eapply type_transp; eauto.
    + eapply type_conv. 1:eapply type_transp; eauto using type_conv, conv_eqtype.
      1:eapply pre_conv_in_ctx_ty; eauto using ctx_typing, validity_ty_ctx, conv_ccons, ctx_conv_refl, conv_sym.
      1:eapply type_conv; eauto.
      1,2: eapply pre_subst_conv; eauto using subst_one, validity_ty_ctx, substs_one, conv_sym.
  - destruct H0, H1, H2, H3, H4, H5. split.
    + eapply type_transp_ty; eauto.
    + eapply type_conv. 1:eapply type_transp_ty; eauto using type_conv, conv_eqtype.
      1:eapply pre_conv_in_ctx_ty; eauto using ctx_typing, validity_ty_ctx, conv_ccons, ctx_conv_refl, conv_sym.
      1:eapply type_conv; eauto.
      1,2: eapply pre_subst_conv; eauto using subst_one, validity_ty_ctx, substs_one, conv_sym.
  - intuition eauto.
    1:econstructor.
    6:eapply type_conv.
    6:econstructor.
    all:eauto.
    1,2:eapply pre_conv_in_ctx_ty; eauto.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.
    1:eapply type_conv; eauto.
    1,2:econstructor; eauto using conv_sym, conversion, validity_ty_ctx.

   - intuition eauto.
    1:econstructor. 1:eassumption.
    7:eapply type_conv.
    7:econstructor.
    all:eauto using conv_sym, type_conv.
    1,2:eapply pre_conv_in_ctx_ty; eauto.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.
    1:eapply type_conv; eauto.
    all:unfold a1.
    1,2:econstructor; eauto using conv_sym, conversion, validity_ty_ctx.
    all:eapply pre_subst_conv; eauto using conv_sym, validity_ty_ctx, subst_one, substs_one.
    1:eapply subst_one.
    2:eapply substs_one.
    2: { eapply conv_conv. 1:econstructor; eauto using conv_sym, conv_conv.
    1:{ econstructor; eauto. 1,2:eapply pre_conv_in_ctx_ty; eauto using ctx_typing, validity_ty_ctx.
    1,2:econstructor; eauto using conv_sym, ctx_conv_refl, validity_ty_ctx.
    eapply type_conv; eauto.
    econstructor; eauto using conversion, validity_ty_ctx. }
    1: econstructor; eauto. 
    1:econstructor; eauto using conv_sym.  
    1,2:eapply pre_conv_in_ctx_conv; eauto using conv_sym.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.   
    1:eapply conv_conv; eauto using conv_sym.
    1:econstructor. 
    2,3:econstructor.
    all:eauto using conversion, validity_ty_ctx. }
    2:eapply subst_one; eauto using typing. 
    eapply type_conv.
    1:econstructor; eauto using type_conv. 2:eauto using conv_sym.
    econstructor; eauto.
    1,2:eapply pre_conv_in_ctx_ty; eauto using conv_sym.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.
    eapply type_conv; eauto.
    econstructor; eauto using conv_sym, conversion, validity_ty_ctx. 
   - intuition eauto.
    1:econstructor. 1:eassumption.
    7:eapply type_conv.
    7:eapply type_injpi2_transp. 7:eassumption.
    all:eauto using conv_sym, type_conv.
    1,2:eapply pre_conv_in_ctx_ty; eauto.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.
    1:eapply type_conv; eauto.
    all:unfold a1.
    1,2:econstructor; eauto using conv_sym, conversion, validity_ty_ctx.
    all:eapply pre_subst_conv; eauto using conv_sym, validity_ty_ctx, subst_one, substs_one.
    1:eapply subst_one.
    2:eapply substs_one.
    2: { eapply conv_conv; subst. 1:eapply conv_cast_of_transp; eauto using conv_sym, conv_conv.
    1:{ econstructor; eauto. 1,2:eapply pre_conv_in_ctx_ty; eauto using ctx_typing, validity_ty_ctx.
    1,2:econstructor; eauto using conv_sym, ctx_conv_refl, validity_ty_ctx.
    eapply type_conv; eauto.
    econstructor; eauto using conversion, validity_ty_ctx. }
    1: econstructor; eauto. 
    1:econstructor; eauto using conv_sym.  
    1,2:eapply pre_conv_in_ctx_conv; eauto using conv_sym.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.   
    1:eapply conv_conv; eauto using conv_sym.
    1:econstructor. 
    2,3:econstructor.
    all:eauto using conversion, validity_ty_ctx. }
    2:eapply subst_one; subst;eauto using typing, type_cast_of_transp. 
    eapply type_conv; subst.
    1:eapply type_cast_of_transp; eauto using type_conv. 2:eauto using conv_sym.
    econstructor; eauto.
    1,2:eapply pre_conv_in_ctx_ty; eauto using conv_sym.
    1-4:econstructor; eauto using validity_ty_ctx, ctx_conv_refl, conv_sym.
    eapply type_conv; eauto.
    econstructor; eauto using conv_sym, conversion, validity_ty_ctx. 
  - intuition eauto. 
    * econstructor; eauto 7 using typing, conversion, conv_refl.
    * eapply type_conv; eauto.
      eapply meta_conv_conv. 1:eapply conv_substs; eauto using subst_one, substs_one, validity_ty_ctx. reflexivity.
  - intuition eauto. 
    * econstructor; eauto 7 using typing, conversion, conv_refl.
    * econstructor; eauto using typing.
      + eapply subst_ty; eauto using validity_ty_ctx, subst_one, typing.
      + eapply subst_ty; eauto using validity_ty_ctx, subst_one.
  - split.
    + econstructor. all: intuition eauto.
      econstructor. auto.
    + eapply meta_conv.
      { eapply typing_conversion_subst.
        - eauto using validity_ty_ctx.
        - eauto using validity_ty_ctx.
        - eapply well_scons_alt.
          + apply subst_one. assumption.
          + econstructor. all: intuition eauto.
      }
      rasimpl. reflexivity.
Qed.

Theorem validity_conv_left M Γ l t u A :
  Γ ▹ M ⊢< l > t ≡ u : A ->
  Γ ▹ M ⊢< l > t : A.
Proof.
  intros. eapply validity_gen in H as (H1 & H2); eauto.
Qed.

Theorem validity_conv_right M Γ l t u A :
  Γ ▹ M ⊢< l > t ≡ u : A ->
  Γ ▹ M ⊢< l > u : A.
Proof.
  intros. eapply validity_gen in H as (H1 & H2); eauto.
Qed.

Theorem validity_ty_ty M Γ l t A :
  Γ ▹ M ⊢< l > t : A ->
  Γ ▹ M ⊢< Ax l > A : Sort l.
Proof.
  intros.
  eapply validity_gen in H. assumption.
Qed.

Lemma validity_subst_conv_left M Δ Γ σ τ :
  Δ ▹ M ⊢s σ ≡ τ : Γ ->
  Δ ▹ M ⊢s σ : Γ.
Proof.
  intros. induction H; eauto using validity_conv_left, WellSubst.
Qed.

Lemma subst_sym M Δ Γ σ τ :
  ▹ M ⊢ Δ ->
  ▹ M ⊢ Γ ->
  Δ ▹ M ⊢s σ ≡ τ : Γ ->
  Δ ▹ M ⊢s τ ≡ σ : Γ.
Proof.
  intros. induction H1; eauto using ConvSubst.
  econstructor; dependent destruction H0; eauto.
  eapply conv_sym. eapply conv_conv. 1:eauto.
  eapply conv_substs in H1; eauto using validity_subst_conv_left.
  eauto.
Qed.


Lemma validity_subst_conv_right M Δ Γ σ τ :
  ▹ M ⊢ Δ ->
  ▹ M ⊢ Γ ->
  Δ ▹ M ⊢s σ ≡ τ : Γ ->
  Δ ▹ M ⊢s τ : Γ.
Proof.
  intros. eapply subst_sym in H1; eauto. eapply validity_subst_conv_left; eauto.
Qed.




Theorem subst_conv M Γ l t u A Δ σ τ A' :
  ▹ M ⊢ Δ ->
  Δ ▹ M ⊢s σ ≡ τ : Γ ->
  Γ ▹ M ⊢< l > t ≡ u : A ->
  A' = A <[ σ ] ->
  Δ ▹ M ⊢< l > t <[ σ ] ≡ u <[ τ ] : A'.
Proof.
  intros.
  eauto 8 using pre_subst_conv, validity_conv_left, validity_conv_right, validity_subst_conv_left, validity_subst_conv_right, validity_ty_ctx.
Qed.


Lemma validity_ctx_conv_left M Γ Δ :
  ▹ M ⊢ Γ ≡ Δ ->
  ▹ M ⊢ Γ.
Proof.
  intros. induction H.
  - econstructor.
  - econstructor; eauto using validity_conv_left.
Qed.


Lemma ctx_conv_sym M Γ Δ :
  ▹ M ⊢ Γ ≡ Δ ->
  ▹ M ⊢ Δ ≡ Γ.
Proof.
  intros. induction H.
  - econstructor.
  - econstructor; eauto.
    eapply conv_sym in H0.
    eapply pre_conv_in_ctx_conv; eauto using validity_ctx_conv_left.
Qed.


Lemma validity_ctx_conv_right M Γ Δ :
  ▹ M ⊢ Γ ≡ Δ ->
  ▹ M ⊢ Δ.
Proof.
  intros. eauto using ctx_conv_sym, validity_ctx_conv_left.
Qed.



Theorem conv_in_ctx_ty M Γ Δ l t A :
  ▹ M ⊢ Γ ≡ Δ ->
  Γ ▹ M ⊢< l > t : A ->
  Δ ▹ M ⊢< l > t : A.
Proof.
  intros.
  eapply pre_conv_in_ctx_ty; eauto using validity_ctx_conv_right, ctx_conv_sym.
Qed.

Theorem conv_in_ctx_conv M Γ Δ l t u A :
  ▹ M ⊢ Γ ≡ Δ ->
  Γ ▹ M ⊢< l > t ≡ u : A ->
  Δ ▹ M ⊢< l > t ≡ u : A.
Proof.
  intros.
  eapply pre_conv_in_ctx_conv; eauto using validity_ctx_conv_right, ctx_conv_sym.
Qed.




(* type inversion *)
Inductive type_inv_data : mode -> ctx -> level -> term -> term -> Prop :=
  | inv_data_var M Γ l x A T
    (var_in_ctx : Γ ∋< l > x : A)
    (conv_ty : Γ ▹ M ⊢< Ax l > T ≡ A : Sort l)
    : type_inv_data M Γ l (var x) T
  | inv_data_sort M Γ l i T
    (lvl_eq : l = Ax (Ax i))
    (conv_ty : Γ ▹ M ⊢< Ax (Ax (Ax i)) > T ≡ Sort (Ax i) : Sort (Ax (Ax i)))
    : type_inv_data M Γ l (Sort i) T
  | inv_data_assm M Γ c A l T 
    (assm_in_sig : nth_error assm_sig c = Some A)
    (A' := match M with | mlean => A | mobs => transp_to_cast A end)
    (A_Wt : ∙ ▹ M ⊢< Ax prop > A' : Sort prop)
    (lvl_eq : l = prop)
    (conv_ty : Γ ▹ M ⊢< Ax prop > T ≡ A' : Sort prop)
    : type_inv_data M Γ l (assm c) T
  | inv_data_pi M Γ l A B i j T
    (A_Wt : Γ ▹ M ⊢< Ax i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ▹ M ⊢< Ax j > B : Sort j)
    (lvl_eq : l = Ax (Ru i j))
    (conv_ty : Γ ▹ M ⊢< Ax (Ax (Ru i j)) > T ≡ Sort (Ru i j) : Sort (Ax (Ru i j)))
    : type_inv_data M Γ l (Pi i j A B) T
  | inv_data_lam M Γ l A B t i j T
    (A_Wt : Γ ▹ M ⊢< Ax i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ▹ M ⊢< Ax j > B : Sort j)
    (t_Wt : Γ ,, (i , A) ▹ M ⊢< j > t : B)
    (lvl_eq : l = Ru i j)
    (conv_ty : Γ ▹ M ⊢< Ax (Ru i j) > T ≡ Pi i j A B : Sort (Ru i j))
    : type_inv_data M Γ l (lam i j A B t) T
  | inv_data_app M Γ A B t u i j T l
    (A_Wt : Γ ▹ M ⊢< Ax i > A : Sort i)
    (B_Wt : Γ ,, (i, A) ▹ M ⊢< Ax j > B : Sort j)
    (t_Wt : Γ ▹ M ⊢< Ru i j > t : Pi i j A B)
    (u_Wt : Γ ▹ M ⊢< i > u : A)
    (lvl_eq : l = j)
    (conv_ty : Γ ▹ M ⊢< Ax j > T ≡ B <[ u.. ] : Sort j)
    : type_inv_data M Γ l (app i j A B t u) T
  | inv_data_Nat M Γ l T
    (lvl_eq : l = ty 1)
    (conv_ty : Γ ▹ M ⊢< ty 2 > T ≡ Sort (ty 0) : Sort (ty 1))
    : type_inv_data M Γ l Nat T
  | inv_data_zero M l Γ T
    (lvl_eq : l = ty 0)
    (conv_ty : Γ ▹ M ⊢< ty 1 > T ≡ Nat : Sort (ty 0))
    : type_inv_data M Γ l zero T
  | inv_data_succ M Γ l t T
    (t_Wt : Γ ▹ M ⊢< ty 0 > t : Nat)
    (lvl_eq : l = ty 0)
    (conv_ty : Γ ▹ M ⊢< ty 1 > T ≡ Nat : Sort (ty 0))
    : type_inv_data M Γ l (succ t) T
  | inv_data_rec M Γ l i P p_zero p_succ t T
    (P_Wt : Γ ,, (ty 0 , Nat) ▹ M ⊢< Ax i > P : Sort i)
    (p_zero_Wt : Γ ▹ M ⊢< i > p_zero : P <[ zero .. ])
    (p_succ_Wt : Γ ,, (ty 0 , Nat) ,, (i , P) ▹ M ⊢< i > p_succ : P <[ (succ (var 1)) .: (shift >> (shift >> var)) ])
    (t_Wt : Γ ▹ M ⊢< ty 0 > t : Nat)
    (lvl_eq : l = i)
    (conv_ty : Γ ▹ M ⊢< Ax i > T ≡ P <[ t.. ] : Sort i)
    : type_inv_data M Γ l (rec i P p_zero p_succ t) T

  | inv_data_eqtype M Γ n A a b l T
    (A_Wt : Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n))
    (a_Wt : Γ ▹ M ⊢< ty n > a : A)
    (b_Wt : Γ ▹ M ⊢< ty n > b : A)
    (lvl_eq : l = Ax prop)
    (conv_ty :
       Γ ▹ M ⊢< Ax (Ax prop) > T ≡ Sort prop : Sort (Ax prop))
    : type_inv_data M Γ l (eqtype (ty n) A a b) T

  | inv_data_eqrefl M Γ n A a l T
    (A_Wt : Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n))
    (a_Wt : Γ ▹ M ⊢< ty n > a : A)
    (lvl_eq : l = prop)
    (conv_ty :
       Γ ▹ M ⊢< Ax prop > T ≡ eqtype (ty n) A a a : Sort prop)
    : type_inv_data M Γ l (eqrefl (ty n) A a) T

  | inv_data_transp M Γ n A a P p b e l T
    (A_Wt : Γ ▹ M ⊢< Ax (ty n) > A : Sort (ty n))
    (a_Wt : Γ ▹ M ⊢< ty n > a : A)
    (P_Wt : Γ ,, (ty n , A) ▹ M ⊢< Ax prop > P : Sort prop)
    (p_Wt : Γ ▹ M ⊢< prop > p : P <[a..])
    (b_Wt : Γ ▹ M ⊢< ty n > b : A)
    (e_Wt : Γ ▹ M ⊢< prop > e : eqtype (ty n) A a b)
    (lvl_eq : l = prop)
    (conv_ty :
       Γ ▹ M ⊢< Ax prop > T ≡ P <[b..] : Sort prop)
    : type_inv_data M Γ l (transp (ty n) prop A a P p b e) T

  | inv_data_transp_ty Γ n m A a P p b e l T
    (A_Wt : Γ ▹ mlean ⊢< Ax (ty n) > A : Sort (ty n))
    (a_Wt : Γ ▹ mlean ⊢< ty n > a : A)
    (P_Wt : Γ ,, (ty n , A) ▹ mlean ⊢< Ax (ty m) > P : Sort (ty m))
    (p_Wt : Γ ▹ mlean ⊢< (ty m) > p : P <[a..])
    (b_Wt : Γ ▹ mlean ⊢< ty n > b : A)
    (e_Wt : Γ ▹ mlean ⊢< prop > e : eqtype (ty n) A a b)
    (lvl_eq : l = (ty m))
    (conv_ty :
       Γ ▹ mlean ⊢< Ax (ty m) > T ≡ P <[b..] : Sort (ty m))
    : type_inv_data mlean Γ l (transp (ty n) (ty m) A a P p b e) T

  | inv_data_cast Γ i A B e a l T
    (A_Wt : Γ ▹ mobs ⊢< Ax i > A : Sort i)
    (B_Wt : Γ ▹ mobs ⊢< Ax i > B : Sort i)
    (e_Wt : Γ ▹ mobs ⊢< prop > e : eqtype (Ax i) (Sort i) A B)
    (a_Wt : Γ ▹ mobs ⊢< i > a : A)
    (lvl_eq : l = i)
    (conv_ty :
       Γ ▹ mobs ⊢< Ax i > T ≡ B : Sort i)
    : type_inv_data mobs Γ l (cast i A B e a) T

  | inv_data_injpi1 M Γ i n A1 A2 B1 B2 e l T
    (A1_Wt : Γ ▹ M ⊢< Ax i > A1 : Sort i)
    (B1_Wt : Γ ,, (i, A1) ▹ M ⊢< Ax (ty n) > B1 : Sort (ty n))
    (A2_Wt : Γ ▹ M ⊢< Ax i > A2 : Sort i)
    (B2_Wt : Γ ,, (i, A2) ▹ M ⊢< Ax (ty n) > B2 : Sort (ty n))
    (e_Wt :
       Γ ▹ M ⊢< prop >
         e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n)))
             (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2))
    (lvl_eq : l = prop)
    (conv_ty :
       Γ ▹ M ⊢< Ax prop > T ≡ eqtype (Ax i) (Sort i) A2 A1 : Sort prop)
    : type_inv_data M Γ l (injpi1 i (ty n) A1 A2 B1 B2 e) T

  | inv_data_injpi2 Γ i n A1 A2 B1 B2 e a2 l T
    (A1_Wt : Γ ▹ mobs ⊢< Ax i > A1 : Sort i)
    (B1_Wt : Γ ,, (i, A1) ▹ mobs ⊢< Ax (ty n) > B1 : Sort (ty n))
    (A2_Wt : Γ ▹ mobs ⊢< Ax i > A2 : Sort i)
    (B2_Wt : Γ ,, (i, A2) ▹ mobs ⊢< Ax (ty n) > B2 : Sort (ty n))
    (e_Wt :
       Γ ▹ mobs ⊢< prop >
         e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n)))
             (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2))
    (a2_Wt : Γ ▹ mobs ⊢< i > a2 : A2)
    (a1 := cast i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2)
    (lvl_eq : l = prop)
    (conv_ty :
       Γ ▹ mobs ⊢< Ax prop > T ≡
         eqtype (Ax (ty n)) (Sort (ty n))
           (B1<[ a1 ..]) (B2<[a2..]) : Sort prop)
    : type_inv_data mobs Γ l (injpi2 i (ty n) A1 A2 B1 B2 e a2) T

  | inv_data_injpi2_transp Γ i n A1 A2 B1 B2 e a2 l T
    (A1_Wt : Γ ▹ mlean ⊢< Ax i > A1 : Sort i)
    (B1_Wt : Γ ,, (i, A1) ▹ mlean ⊢< Ax (ty n) > B1 : Sort (ty n))
    (A2_Wt : Γ ▹ mlean ⊢< Ax i > A2 : Sort i)
    (B2_Wt : Γ ,, (i, A2) ▹ mlean ⊢< Ax (ty n) > B2 : Sort (ty n))
    (e_Wt :
       Γ ▹ mlean ⊢< prop >
         e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n)))
             (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2))
    (a2_Wt : Γ ▹ mlean ⊢< i > a2 : A2)
    (a1 := cast_of_transp i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2)
    (lvl_eq : l = prop)
    (conv_ty :
       Γ ▹ mlean ⊢< Ax prop > T ≡
         eqtype (Ax (ty n)) (Sort (ty n))
           (B1<[ a1 ..]) (B2<[a2..]) : Sort prop)
    : type_inv_data mlean Γ l (injpi2 i (ty n) A1 A2 B1 B2 e a2) T.


Derive Signature for type_inv_data.


Lemma type_inv M Γ l t T :
  Γ ▹ M ⊢< l > t : T ->
  type_inv_data M Γ l t T.
Proof.
  intros.
  apply validity_ty_ty in H as T_Wt.
  induction H. 
  1-18:subst;econstructor; eauto using conv_refl.
  eapply validity_conv_left in H0 as AWt.
  eapply IHtyping in AWt as IH.
  depelim IH; econstructor; subst; eauto using conv_sym, conv_trans.
Qed.


(* composite lemmas, for helping automation *)

Lemma conv_ty_in_ctx_conv  M Γ l A A' l' t u B :
  Γ ,, (l , A) ▹ M ⊢< l' > t ≡ u : B ->
  Γ ▹ M ⊢< Ax l > A ≡ A' : Sort l ->
  Γ ,, (l , A') ▹ M ⊢< l' > t ≡ u : B.
Proof.
  intros t_eq_u A_eq_A'.
  eapply conv_in_ctx_conv; eauto.
  apply conv_ccons; eauto using ctx_conv_refl, validity_ty_ctx, validity_conv_left.
Qed.


Lemma conv_ty_in_ctx_ty  M Γ l A A' l' t B :
  Γ ,, (l , A) ▹ M ⊢< l' > t : B ->
  Γ ▹ M ⊢< Ax l > A ≡ A' : Sort l ->
  Γ ,, (l , A') ▹ M ⊢< l' > t : B.
Proof.
  intros t_eq_u A_eq_A'.
  eapply conv_in_ctx_ty; eauto.
  apply conv_ccons; eauto using ctx_conv_refl, validity_ty_ctx, validity_conv_left.
Qed.

(* the following lemma helps  automation to type some substitutions that appear often in the proof *)
Lemma subst_id_var1  M Γ l P :
  Γ ,, (ty 0, Nat) ▹ M ⊢< Ax l > P : Sort l ->
  (Γ,, (ty 0, Nat)),, (l, P) ▹ M ⊢s (succ (var 1) .: ↑ >> (↑ >> var)) : Γ ,, (ty 0, Nat).
Proof.
  intro H.
  apply well_scons.
  - ssimpl.
    change (↑ >> (↑ >> var)) with ((var >> ren_term ↑) >> ren_term ↑).
    eapply WellSubst_weak; eauto.
    eapply validity_ty_ctx in H. dependent destruction H.
    eapply WellSubst_weak; eauto using subst_id.
  - ssimpl. apply type_succ. apply (type_var _ _ 1 _ Nat); eauto.
    all:eauto using validity_ty_ctx, ctx_cons.
    eapply (vartyS _ _ _ Nat _ 0). eapply vartyO.
Qed.


Lemma type_app' M  Γ i j A B t u T :
      Γ ▹ M ⊢< Ru i j > t : Pi i j A B →
      Γ ▹ M ⊢< i > u : A →
      (Γ ▹ M ⊢< Ax j > B <[ u .. ] : Sort j → Γ ▹ M ⊢< Ax j > T ≡ B <[ u .. ] : Sort j) →
      Γ ▹ M ⊢< j > app i j A B  t u : T.
Proof.
  intros.
  eapply validity_ty_ty in H as temp.
  eapply type_inv in temp. dependent destruction temp.
  assert (Γ ▹ M ⊢< j > app i j A B t u : B<[u..]) as H2 by eauto using type_app.
  eapply type_conv.
  1: eauto.
  eapply conv_sym. eapply validity_ty_ty in H2. eauto.
Qed.

Lemma conv_app' M  Γ i j A B_ B t u A' B' t' u' :
  Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i →
  Γ ,, (i , A) ▹ M ⊢< Ax j > B ≡ B': Sort j →
  Γ ▹ M ⊢< Ru i j > t ≡ t' : Pi i j A B →
  Γ ▹ M ⊢< i > u ≡ u' : A →
  B_ = B <[ u .. ] →
  Γ ▹ M ⊢< j > app i j A B t u ≡ app i j A' B' t' u' : B_.
Proof.
  intros. subst. eapply conv_app. all: eauto using validity_conv_left, validity_conv_right, type_conv.
Qed.

Lemma conv_pi' M  Γ i j l A B A' B' :
  Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i →
  Γ ,, (i , A) ▹ M ⊢< Ax j > B ≡ B' : Sort j →
  l = Ru i j →
  Γ ▹ M ⊢< Ax l > Pi i j A B ≡ Pi i j A' B' : Sort l.
Proof.
  intros. subst. eapply conv_pi. all: eauto.
  eapply validity_conv_left. all: eassumption.
Qed.

Lemma conv_var' M  Γ x l A T :
      Γ ∋< l > x : A →
      ▹ M ⊢ Γ →
      T = A →
      Γ ▹ M ⊢< l > (var x) ≡ (var x) : T.
Proof.
  intros. subst. eauto using conv_var.
Qed.


Lemma conv_lam' M  Γ i j A B t A' B' t' l T:
      Γ ▹ M ⊢< Ax i > A ≡ A' : Sort i →
      Γ ,, (i , A) ▹ M ⊢< Ax j > B ≡ B': Sort j →
      Γ ,, (i , A) ▹ M ⊢< j > t ≡ t' : B →
      l = Ru i j →
      T = Pi i j A B →
      Γ ▹ M ⊢< l > lam i j A B t ≡ lam i j A' B' t' : T.
Proof.
  intros. subst. eapply conv_lam. all: eauto.
  eapply validity_conv_left. all: eassumption.
Qed.

Lemma conv_sort' M  l l' Γ T :
      ▹ M ⊢ Γ →
      T = Sort (Ax l) →
      l' = Ax (Ax l) →
      Γ ▹ M ⊢< l' > Sort l ≡ Sort l : T.
Proof.
  intros. subst. eauto using conv_sort.
Qed.




Lemma lift_subst  M σ1 σ2 i A A' Γ:
    ▹ M ⊢ Γ ,, (i, A) →
    ∙ ▹ M ⊢s σ1 ≡ σ2 : Γ →
    A' = A <[ σ1] →
    ∙ ,, (i, A') ▹ M ⊢s ((var 0) .: (σ1 >> ren_term S)) ≡ ((var 0) .: (σ2 >> ren_term S)) : (Γ ,, (i, A)).
Proof.
    intros. subst. dependent destruction H. eapply conv_scons.
    1:ssimpl. 1:eapply ConvSubst_weak; eauto.
    1:eapply subst_ty; eauto using validity_subst_conv_left, ctx_typing.
    rasimpl. assert (A <[ σ1 >> ren_term S] = (plus (S 0)) ⋅ (A <[ σ1])). 1:simpl. 1:ssimpl. 1:eauto.
    rewrite H2.
    eapply conv_var. 1:eauto. 1:inversion H.
    1:eapply validity_subst_conv_left in H0.
    1:econstructor. 1:econstructor. 1:econstructor. 1:econstructor.
    eapply subst_ty; eauto using validity_subst_conv_left. econstructor.
Qed.


Lemma lift_subst2  M σ1 σ2 i j B A _A _B Γ:
    ▹ M ⊢ Γ ,, (i, A) ,,(j, B) →
    ∙ ▹ M ⊢s σ1 ≡ σ2 : Γ →
    _A = A <[ σ1] →
    _B = B<[var 0 .: σ1 >> ren_term S] →
    ∙ ,, (i, _A) ,, (j, _B) ▹ M ⊢s ((var 0) .: (var 1 .: (σ1 >> ren_term (S >> S)))) ≡ ((var 0) .: (var 1 .: (σ2 >> ren_term (S >> S)))) : (Γ ,, (i, A)) ,,(j, B).
Proof.
    intros. subst.
    dependent destruction H. dependent destruction H.
    eapply subst_ty in H2 as H2'. 3,4:eauto using validity_subst_conv_left. 2:econstructor.
    eapply subst_ty in H1 as H1'.
    3:eapply lift_subst in H0; eauto using validity_subst_conv_left, validity_ty_ctx.
    2,3:econstructor; eauto using ctx_typing.
    assert (forall σ, pointwise_relation _ eq (var 0 .: (var 1 .: σ >> ren_term (S >> S))) (up_term (up_term σ))).
    { intros. unfold pointwise_relation; intros; destruct a.
      1:reflexivity. 1:destruct a.  1:reflexivity. 1:ssimpl; reflexivity. }
    setoid_rewrite H3. eapply conv_substs_up_two; eauto.
    econstructor; eauto. econstructor; eauto using ctx_typing.
Qed.

Definition eqtype_sym l A a b e : term :=
  transp l prop A a (eqtype l (S ⋅ A) (var 0) (S ⋅ a)) (eqrefl l A a) b e.

Lemma type_eqtype_sym  M : forall Γ n A a b e,
    Γ ▹ M ⊢< prop > e : eqtype (ty n) A a b →
    Γ ▹ M ⊢< prop > eqtype_sym (ty n) A a b e : eqtype (ty n) A b a.
Proof.
  intros. eapply validity_ty_ty in H as H'.
  eapply type_inv in H'. dependent destruction H'.
  unfold eqtype_sym.
  eapply meta_conv.
  1:eapply type_transp; eauto. all: rasimpl. 3:reflexivity.
  2:eapply type_eqrefl; eauto.
  eapply type_eqtype.
  2:eapply meta_conv. 2: eapply type_var.
  2:eauto using validity_ty_ctx, ctx_cons.
  3:reflexivity.
  2:econstructor.
  all:eapply type_ren; eauto using ctx_typing, WellRen_S, validity_ty_ctx.
Qed.

Lemma conv_cast'   :
  ∀ Γ i A A' B B' e e' a a',
    Γ ▹ mobs ⊢< Ax i > A ≡ A' : Sort i ->
    Γ ▹ mobs ⊢< Ax i > B ≡ B' : Sort i ->
    Γ ▹ mobs ⊢< prop > e ≡ e' : eqtype (Ax i) (Sort i) A B ->
    Γ ▹ mobs ⊢< i > a ≡ a' : A ->
    Γ ▹ mobs ⊢< i > cast i A B e a ≡ cast i A' B' e' a' : B.
Proof.
  intros. eapply conv_cast; eauto using validity_conv_left.
  eapply type_conv. 1:eauto using validity_conv_right. 
  econstructor;eauto using conversion, validity_ty_ctx, validity_conv_left.
Qed.


Lemma conv_cast_pi' Γ i n A1 A2 A2' B1 B2 B2' e f a2 :
    Γ ⊢d< Ax i > A1 : Sort i ->
    Γ ,, (i, A1) ⊢d< Ax (ty n) > B1 : Sort (ty n) ->
    Γ ⊢d< Ax i > A2 ≡ A2' : Sort i ->
    Γ ,, (i, A2) ⊢d< Ax (ty n) > B2 ≡ B2' : Sort (ty n) ->
    Γ ⊢d< prop > e : eqtype (Ax (Ru i (ty n))) (Sort (Ru i (ty n))) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) ->
    Γ ⊢d< Ru i (ty n) > f : Pi i (ty n) A1 B1 ->
    Γ ⊢d< i > a2 : A2 ->
    let a1 := cast i A2 A1 (injpi1 i (ty n) A1 A2 B1 B2 e) a2 in
    let f_a1 := app i (ty n) A1 B1 f a1 in
    let cast_f_a1 := cast (ty n) (B1 <[a1..]) (B2 <[a2..]) (injpi2 i (ty n) A1 A2 B1 B2 e a2) f_a1 in
    Γ ⊢d< ty n >
      app i (ty n) A2' B2' (cast (Ru i (ty n)) (Pi i (ty n) A1 B1) (Pi i (ty n) A2 B2) e f) a2 ≡ cast_f_a1 : B2<[a2..].
Proof.
  intros. eapply conv_trans. 
  2:eapply conv_cast_pi; eauto using validity_conv_left.
  econstructor. 
  1:econstructor; eauto using validity_conv_right, conv_sym, conv_refl, typing, conv_ty_in_ctx_conv.
  1:eapply conv_refl, type_conv. 
  1:econstructor; eauto using typing, conv_ty_in_ctx_conv, conv_sym, validity_conv_left.
  1:econstructor; eauto using validity_conv_left.
  eapply subst_conv; eauto using substs_one, conv_refl, conv_sym, validity_ty_ctx.
Qed.