From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Telescope Transport Symmetry Transitivity Reduction.


Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Import UntypedNotations.

Reserved Notation "Γ ≡ Δ ⊨ A ≡ B # s" (at level 80, Δ, A, B at level 40).
Reserved Notation "Γ ⊨ A ≡ B # s" (at level 80, A, B at level 40).
Reserved Notation "Γ ≡ Δ ⊨ t ≡ u ⦂ A ≡ B # s" (at level 80, Δ, t, A, B at level 40).
Reserved Notation "Γ ⊨ t ≡ u ⦂ A # s" (at level 80, t, A at level 40).

Notation "⊨ Γ ≡ Δ" := (TelRed Γ Δ) (at level 80, Γ at next level).
Notation "⊨ Γ" := (⊨ Γ ≡ Γ).

Definition FLTyOver `(RΓ : ⊨ Γ ≡ Δ) s A B :=
  forall `(wf : decl (⊢ Ξ)) `(rσσ' : TelRed_R RΓ wf σ σ'), Ξ ⊩⟨ Large ⟩ A[σ] ≡ B[σ'] # s.

Notation "Γ ≡ Δ ⊨ A ≡ B # s '⫽' RΓ" := (@FLTyOver Γ Δ RΓ s A B).
Notation "Γ ⊨ A ≡ B # s ⫽ RΓ" := (Γ ≡ Γ ⊨ A ≡ B # s ⫽ RΓ).

Definition FLTy Γ Δ s A B :=
  ∑ (RΓ : ⊨ Γ ≡ Δ), Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ.
Notation "Γ ≡ Δ ⊨ A ≡ B # s" := (FLTy Γ Δ s A B).
Notation "Γ ⊨ A ≡ B # s" := (Γ ≡ Γ ⊨ A ≡ B # s).

Definition FLTmOver `(RΓ : ⊨ Γ ≡ Δ) `(RAB : _ ≡ _ ⊨ A ≡ B # s ⫽ RΓ) t u :=
  forall `(wf : decl (⊢ Ξ)) `(rσσ' : TelRed_R RΓ wf σ σ'),
    Ξ ⊩⟨ Large ⟩ t[σ] ≡ u[σ'] ⦂ A [σ] ≡ B [σ'] # s ⫽ RAB _ wf _ _ rσσ'.
Notation "Γ ≡ Δ ⊨ t ≡ u ⦂ A ≡ B # s ⫽ RA" := (@FLTmOver Γ Δ _ s A B RA t u).
Notation "Γ ⊨ t ≡ u ⦂ A # s ⫽ RA" := (Γ ≡ Γ ⊨ t ≡ u ⦂ A ≡ A # s ⫽ RA).

Definition FLTm Γ Δ A B s t u :=
  ∑ (RΓ : ⊨ Γ ≡ Δ) (RAB : _ ≡ _ ⊨ A ≡ B # s ⫽ RΓ),
  Γ ≡ Δ ⊨ t ≡ u ⦂ A ≡ B # s ⫽ RAB.
Notation "Γ ≡ Δ ⊨ t ≡ u ⦂ A ≡ B # s" := (@FLTm Γ Δ A B s t u).
Notation "Γ ⊨ t ≡ u ⦂ A # s" := (Γ ≡ Γ ⊨ t ≡ u ⦂ A ≡ A # s).


Lemma ChFLTmOver `(RA1 : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ1) `(RA2 : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ2)
  `(Rt : Γ ≡ Δ ⊨ t ≡ u ⦂ A ≡ B # s ⫽ RA1)
  : Γ ≡ Δ ⊨ t ≡ u ⦂ A ≡ B # s ⫽ RA2.
Proof.
  intros ? *.
  eapply irrelevance.
  unshelve (eapply Rt) > [assumption|].
  eapply TelRed_irrelevance. eassumption.
Qed.

Lemma ChFLTyOver `(RΓ1 : ⊨ Γ ≡ Δ) `(RΓ2 : ⊨ Γ ≡ Δ)
  `(RA1 : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ1)
  : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ2.
Proof.
  intros ? **.
  unshelve (eapply RA1) > [assumption|].
  eapply TelRed_irrelevance. eassumption.
Qed.

Lemma FLTySym `(RA : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ)
  : Γ ≡ Δ ⊨ B ≡ A # s ⫽ RΓ.
Proof.
  intros ?**.
  apply symmetry.
  eapply (RA _ wf).
  eapply TelRed_irrelevance.
  unshelve (eapply TelRed_symmetry) > [apply TelRed_symmetry; assumption|].
  unshelve (eapply TelRed_transportL, TelRed_transportR; eassumption).
  eapply TelRed_transitivity > [|apply TelRed_symmetry]; eassumption.
Qed.

Lemma FLTyTrans `(R1 : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ) `(R2 : Γ ≡ Δ  ⊨ B ≡ C # s ⫽ RΓ)
  : Γ ≡ Δ ⊨ A ≡ C # s ⫽ RΓ.
Proof.
  intros ?**. eapply transitivity. eapply R1. eapply TelRed_R_reflL. eassumption.
  eapply R2. eassumption.
Qed.

Lemma FLTyReflL `(RA : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ)
  : Γ ≡ Δ ⊨ A ≡ A # s ⫽ RΓ.
Proof.
  intros ?**.
  eapply transitivity.
  eapply RA. eapply TelRed_R_reflL. eassumption.
  eapply symmetry. eapply RA. eapply TelRed_R_symmetry. eassumption.
Qed.

Lemma FLTmSym `(RAB : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ)
  `(Ra : Γ ≡ Δ ⊨ a ≡ b ⦂ A ≡ B # s ⫽ RAB)
  : Γ ≡ Δ ⊨ b ≡ a ⦂ A ≡ B # s ⫽ RAB.
Proof.
  intros ?*.
  eapply LR_R_symmetry.
  unshelve (eapply transportL, transportR, (Ra _ wf)) > [Control.shelve ()|..].
  eapply (RAB _ wf). eapply TelRed_R_reflL, TelRed_R_symmetry. eassumption.
  apply TelRed_R_symmetry. assumption.
Qed.

Lemma FLTmTrans `(RAB : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ)
  `(Ra : Γ ≡ Δ ⊨ a ≡ b ⦂ A ≡ B # s ⫽ RAB)
  `(Ra' : Γ ≡ Δ ⊨ b ≡ c ⦂ A ≡ B # s ⫽ RAB)
  : Γ ≡ Δ ⊨ a ≡ c ⦂ A ≡ B # s ⫽ RAB.
Proof.
  intros ?*.
  eapply LR_R_transitive.
  eapply Ra.
  eapply transportL. unshelve (eapply (Ra' _ wf)). eapply TelRed_R_reflL, TelRed_R_symmetry; eassumption.
Qed.

Lemma FLTmReflL `(RAB : Γ ≡ Δ ⊨ A ≡ B # s ⫽ RΓ)
  `(Ra : Γ ≡ Δ ⊨ a ≡ b ⦂ A ≡ B # s ⫽ RAB)
  : Γ ≡ Δ ⊨ a ≡ a ⦂ A ≡ B # s ⫽ RAB.
Proof.
  intros ?**.
  eapply LR_R_transitive.
  eapply transportR.
  unshelve (eapply (Ra _ wf σ σ)). eapply TelRed_R_reflL. eassumption.
  eapply LR_R_symmetry.
  unshelve (eapply (transportL (RAB _ wf σ' _ _))).
  eapply TelRed_R_reflL, TelRed_R_symmetry; eassumption.
  eapply transportR. unshelve (eapply (Ra _ wf)). eapply TelRed_R_symmetry. eassumption.
Qed.

From MetaMLTT.LogicalRelation.Introductions Require Import Pi Nat Empty Univ sSProp IdType Convert.

Lemma PiFL
  `(RDom : Γ ⊨ Dom ≡ Dom' # sD)
  `(RCod : Γ ,, Dom # sD ⊨ Cod ≡ Cod' # s)
  : Γ ⊨ tPi sD Dom Cod ≡ tPi sD Dom' Cod' # s.
Proof.
  destruct RDom as (RΓ1 & RDom).
  destruct RCod as (RΓ2 & RCod).
  dependent destruction RΓ2 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.

  exists RΓ1.

  intros ?????.
  cbn.
  unshelve (eapply PiRed).
  - eapply (RDom _ wf). eassumption.
  - intros * r. rasimpl. eapply (RCod _ wf0).
    unshelve econstructor.
    + unfold rscomp. cbn. eapply (RenTelRed _ wf0 _), TelRed_irrelevance; eassumption.
    + unshelve (eapply transportR, (LR_R_eqty _ _ eq_refl); eassumption).
      rasimpl. reflexivity.
Qed.


Lemma LambdaFL
  `(RDom : Γ ⊨ Dom ≡ Dom # sD)
  `(RBody : Γ,, Dom # sD ⊨ t ≡ t' ⦂ Cod # s)
  : Γ ⊨ tLam t ≡ tLam t' ⦂ tPi sD Dom Cod # s.
Proof.
  destruct RDom as (RΓ1 & RDom).
  destruct RBody as (RΓ2 & RCod & RBody).
  dependent destruction RΓ2 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.

  eapply FLTyReflL in RDom as RDom'.

  eexists.
  eassert _ as K > [|eexists K].
  - unshelve (eapply PiFL).
    + eexists. eassumption.
    + eexists. eassumption.
  - intros ?*.
    eapply irrelevance.
    cbn. unshelve (eapply LambdaRed).
    + eapply (RDom _ wf). eapply TelRed_irrelevance. eassumption.
    + intros ?*r. rasimpl. eapply (RCod _ wf0).
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
      * unshelve (eapply (LR_R_eqty _ _ eq_refl); eapply transportR; eassumption).
        rasimpl; reflexivity.
    + intros ?*.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); eapply transportR; rasimpl; eapply (RBody _ wf0)).
      1: rasimpl; reflexivity.
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
      * unshelve (eapply (LR_R_eqty _ _ eq_refl); eapply transportR; eassumption).
        rasimpl; reflexivity.
Qed.

Lemma AppFL
  `(RDom : Γ ⊨ Dom ≡ Dom' # sD)
  `(RCod : Γ ,, Dom # sD ⊨ Cod ≡ Cod' # s)
  `(RFun : Γ ⊨ f ≡ f' ⦂ tPi sD Dom Cod # s)
  `(RArg : Γ ⊨ a ≡ a' ⦂ Dom # sD)
  : Γ ⊨ tApp sD Dom Cod f a ≡ tApp sD Dom' Cod' f' a' ⦂ Cod[a ..] # s.
Proof.
  destruct RDom as (RΓ1 & RDom).
  destruct RCod as (RΓ2 & RCod).
  dependent destruction RΓ2 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.
  destruct RFun as (RΓ3 & RPi & RFun).
  destruct RArg as (RΓ4 & RDom2 & RArg).

  exists RΓ1.
  eassert _ as K > [|exists K].
  - intros ?* r. rasimpl. eapply FLTyReflL in RCod as RCod'. eapply (RCod' _ wf).
    unshelve econstructor.
    + unfold rscomp. cbn. eapply TelRed_irrelevance. eassumption.
    + eapply irrelevance. eapply FLTmReflL in RArg as RArg'. cbn.
      unshelve (eapply (RArg' _ wf)).
      eapply TelRed_irrelevance. eassumption.
  - intros ?*.
    eapply transportR.
    unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply AppRed).
    + rasimpl. reflexivity.
    + eapply (RDom _ wf). assumption.
    + intros * r. rasimpl. eapply (RCod _ wf0).
      unshelve econstructor.
      eapply TelRed_irrelevance. eapply (RenTelRed _ wf0 _). eassumption.
      unshelve (eapply transportR;
      eapply (LR_R_eqty _ _ eq_refl); eassumption).
      rasimpl; reflexivity.
    + eapply transportR. unshelve (eapply (RFun _ wf)).
      eapply TelRed_irrelevance. eassumption.
    + eapply transportR. unshelve (eapply (RArg _ wf)).
      eapply TelRed_irrelevance. eassumption.
Qed.

Lemma NatElimFL
  `(allowed_elimination elimkind.General s sP)
  `(RArg : Γ ⊨ t ≡ t' ⦂ tNat # s)
  `(RP : Γ ,, tNat # s ⊨ P ≡ P' # sP)
  `(Rz : Γ ⊨ hz ≡ hz' ⦂ P[tZero ..] # sP)
  `(Rs : Γ ,, tNat # s ,, P # sP ⊨ hs ≡ hs' ⦂ P[tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid] # sP)
  : Γ ⊨ tNatElim s P hz hs t ≡ tNatElim s P' hz' hs' t' ⦂ P[t ..] # sP .
Proof.
  destruct RArg as (RΓ1 & RNat & RArg).
  destruct RP as (RΓext & RP).
  dependent destruction RΓext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RP.
  destruct Rz as (RΓ2 & RPzero & Rz).
  destruct Rs as (RΓextext & RPsucc & Rs).
  dependent destruction RΓextext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel0 HeadRel0) in RPsucc.

  dependent destruction InitRel0 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel0 HeadRel0) in RPsucc, HeadRel1.

  eapply FLTyReflL in RP as RP'.
  eapply FLTmReflL in RArg as RArg'.

  exists RΓ1.
  eassert _ as K > [|exists K].
  - intros ? * r.
    rasimpl.
    eapply (RP' _ wf).
    unshelve econstructor.
    + eapply TelRed_irrelevance. eassumption.
    + eapply irrelevance. unshelve (apply (RArg' _ wf)). eassumption.
  - intros ?*.
    eapply transportR.
    unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply (NatElimRed wf)).
    + rasimpl. reflexivity.
    + assumption.
    + intros * wfρ * r. rasimpl.
      eapply (RP _ wf0).
      unshelve econstructor.
      * eapply TelRed_irrelevance.
        eapply (RenTelRed _ wf0 _); tea.
      * eapply irrelevance. eassumption.
    + assumption.
    + eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply (Rz _ wf)).
      * rasimpl. reflexivity.
      * eapply TelRed_irrelevance. eassumption.
    + intros ?* r.
      eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); rasimpl; cbn; eapply (Rs _ wf0)).
      2: unshelve econstructor > [unshelve econstructor|].
      * rasimpl. reflexivity.
      * eapply TelRed_irrelevance. eapply (RenTelRed _ wf0 _). eassumption.
      * eapply irrelevance. eassumption.
      * eapply transportR. unshelve (eapply (LR_R_eqty _ _ eq_refl); eassumption).
        rasimpl. reflexivity.
    + eapply irrelevance.
      unshelve (eapply (RArg _ wf)). eassumption.
Qed.

Lemma EmptyElimFL
  `(allowed_elimination elimkind.Explosion s sP)
  `(RArg : Γ ⊨ t ≡ t' ⦂ tEmpty # s)
  `(RP : Γ ,, tEmpty # s ⊨ P ≡ P' # sP)
  : Γ ⊨ tEmptyElim s P t ≡ tEmptyElim s P' t' ⦂ P[t ..] # sP.
Proof.
  destruct RArg as (RΓ & REmpty & RArg).
  destruct RP as (RΓext & RP).
  dependent destruction RΓext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RP.

  eapply FLTyReflL in RP as RP'.
  eapply FLTmReflL in RArg as RArg'.

  eexists.
  eassert _ as K > [|exists K].
  - intros ?*r.
    rasimpl.
    eapply (RP' _ wf).
    unshelve econstructor.
    + eassumption.
    + eapply irrelevance. unshelve (eapply (RArg' _ wf)).
      eapply TelRed_irrelevance. eassumption.
  - intros ?*.
    eapply transportR.
    unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply (EmptyElimRed s wf)).
    + rasimpl. reflexivity.
    + assumption.
    + intros ?* wfρ * r. rasimpl. unshelve (eapply (RP _ wf0)).
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eassumption.
      * eapply irrelevance. eassumption.
    + eapply irrelevance. unshelve (eapply (RArg _ wf)).
      eapply TelRed_irrelevance. eassumption.
Qed.

Lemma in_ctx_Red
  `(RΓ : ⊨ Γ)
  `(ctx : in_ctx Γ n A s)
  : Γ ⊨ A ≡ A # s ⫽ RΓ.
Proof.
  induction ctx.
  - dependent destruction RΓ using TelRed_rect. clear X.
    fold (TelRed_snoc InitRel HeadRel).
    intros ?* r.
    destruct r as (r1 & r2).
    rasimpl.
    eapply (HeadRel _ wf).
    assumption.
  - dependent destruction RΓ using TelRed_rect. clear X.
    fold (TelRed_snoc InitRel HeadRel).
    specialize (IHctx InitRel).
    intros ?* r.
    destruct r as (r1 & r2).
    rasimpl.
    eapply (IHctx _ wf).
    assumption.
Qed.

Lemma varRed
  `(RΓ : ⊨ Γ)
  `(ctx : in_ctx Γ n A s)
  : Γ ⊨ tRel n ≡ tRel n ⦂ A # s.
Proof.
  exists RΓ.
  exists (in_ctx_Red RΓ ctx).
  induction ctx.
  - dependent destruction RΓ using TelRed_rect. clear X.
    fold (TelRed_snoc InitRel HeadRel).
    intros ?*.
    destruct rσσ' as (r1 & r2).
    eapply irrelevance_eq. 3: eassumption.
    all: rasimpl; reflexivity.
  - dependent destruction RΓ using TelRed_rect. clear X.
    fold (TelRed_snoc InitRel HeadRel).
    specialize (IHctx InitRel).
    intros ?*.
    destruct rσσ' as (r1 & r2).
    assert (rr := IHctx _ _ _ _ r1).
    eapply irrelevance_eq. 3: eassumption.
    all: rasimpl; reflexivity.
Qed.

Lemma UFL s
  `(RΓ : ⊨ Γ)
  : Γ ⊨ tU s ≡ tU s # sType.
Proof.
  exists RΓ.
  intros ?*r.
  eapply UnivRed.
  assumption.
Qed.

Lemma PiImpredicativeFL
  `(RDom : Γ ⊨ Dom ≡ Dom' # sD)
  `(RCod : Γ ,, Dom # sD ⊨ Cod ≡ Cod' ⦂ tU sSProp # sType)
  : Γ ⊨ tPi sD Dom Cod ≡ tPi sD Dom' Cod' ⦂ tU sSProp # sType.
Proof.
  destruct RDom as (RΓ1 & RDom).
  destruct RCod as (RΓ2 & ? & RCod).
  dependent destruction RΓ2 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.
  destruct (UFL sSProp RΓ1) as [RΓ RU].

  exists RΓ, RU.

  intros ?????.
  eapply irrelevance.
  unshelve (eapply ImpredicativePiRed); tea; fold substitute.
  - eapply (RDom _ wf). eapply TelRed_irrelevance; eassumption.
  - intros * r. rasimpl.
    unshelve (eapply irrelevance; eapply (RCod _ wf0)).
    unshelve econstructor.
    + unfold rscomp. cbn. eapply (RenTelRed _ wf0 _), TelRed_irrelevance; eassumption.
    + unshelve (eapply transportR, (LR_R_eqty _ _ eq_refl); eassumption).
      rasimpl. reflexivity.
Qed.

Lemma SmallNatFL s
  `(RΓ : ⊨ Γ)
  : Γ ⊨ tNat ≡ tNat ⦂ tU s # sType.
Proof.
  eexists.
  unshelve eexists > [unshelve (eapply UFL); eassumption|].
  intros ?*.
  eapply irrelevance.
  eapply (SmallNatRed s wf).
Qed.

Lemma SmallEmptyFL s
  `(RΓ : ⊨ Γ)
  : Γ ⊨ tEmpty ≡ tEmpty ⦂ tU s # sType.
Proof.
  eexists.
  unshelve eexists > [unshelve (eapply UFL); eassumption|].
  intros ?*.
  eapply irrelevance.
  eapply (SmallEmptyRed s wf).
Qed.

Lemma SmallPiFL
  `(RDom : Γ ⊨ Dom ≡ Dom' ⦂ tU sD # sType)
  `(RCod : Γ ,, Dom # sD ⊨ Cod ≡ Cod' ⦂ tU s # sType)
  : Γ ⊨ tPi sD Dom Cod ≡ tPi sD Dom' Cod' ⦂ tU s # sType.
Proof.
  destruct RDom as (RΓ1 & RU1 & RDom).
  destruct RCod as (RΓ2 & RU2 & RCod).
  dependent destruction RΓ2 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.

  exists RΓ1.
  unshelve eexists > [intros ? **; eapply UnivRed; assumption|].

  intros ?????.
  eapply irrelevance.
  cbn.
  unshelve (eapply (SmallPiRed wf)).
  - eapply irrelevance. unshelve (eapply (RDom _ wf)). eassumption.
  - intros * r. rasimpl.
    eapply irrelevance.
    unshelve (eapply (RCod _ wf0)).
    unshelve econstructor.
    + unfold rscomp. cbn. eapply (RenTelRed _ wf0 _), TelRed_irrelevance; eassumption.
    + unshelve (eapply transportR, (LR_R_eqty _ _ eq_refl); eassumption).
      rasimpl. reflexivity.
Qed.

Lemma ElFL
  `(RA : Γ ⊨ A ≡ B ⦂ tU s # sType)
  : Γ ⊨ A ≡ B # s.
Proof.
  destruct RA as (RΓ & RU & RA).
  exists RΓ.
  intros ?*r.
  apply (ElRed wf).
  eapply irrelevance.
  unshelve (apply (RA _ wf)).
  assumption.
Qed.

Lemma ZeroFL s
  `(RΓ : ⊨ Γ)
  : Γ ⊨ tZero ≡ tZero ⦂ tNat # s.
Proof.
  exists RΓ.
  unshelve eexists.
  - intros ?*r. eapply (NatRed s wf).
  - intros ?*r.
    eapply (ZeroRed s wf).
Qed.

Lemma SuccFL
  `(Rt : Γ ⊨ t ≡ t' ⦂ tNat # s)
  : Γ ⊨ tSucc t ≡ tSucc t' ⦂ tNat # s.
Proof.
  destruct Rt as (RΓ & RNat & Rt).

  exists RΓ.
  exists RNat.
  intros ?*.
  eapply irrelevance.
  cbn.
  eapply (SuccRed wf).
  eapply irrelevance.
  unshelve (eapply (Rt _ wf)).
  assumption.
Qed.

Lemma NatElimZeroFL
  `(allowed_elimination elimkind.General s sP)
  `(RP : Γ,, tNat # s ⊨ P ≡ P # sP)
  `(Rz : Γ ⊨ hz ≡ hz ⦂ P [tZero ..] # sP)
  `(Rs : Γ ,, tNat # s ,, P # sP ⊨ hs ≡ hs ⦂ P[tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid] # sP)
  : Γ ⊨ tNatElim s P hz hs tZero ≡ hz ⦂ P [tZero ..] # sP.
Proof.
  destruct RP as (RΓext & RP).
  destruct Rz as (RΓ2 & RPsubstz & Rz).
  destruct Rs as (RΓextext & RPsubsts & Rs).

  dependent destruction RΓext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RP.

  dependent destruction RΓextext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel0 HeadRel0) in RPsubsts.

  dependent destruction InitRel0 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel0 HeadRel0) in RPsubsts, HeadRel1.

  exists InitRel.
  eassert _ as K > [|exists K].
  - intros ?*r.
    rasimpl.
    eapply (RP _ wf).
    unshelve econstructor.
    + assumption.
    + eapply irrelevance. apply (ZeroRed s wf).
  - intros ?*.
    eapply irrelevance_eq.
    3: cbn; unshelve (eapply (NatElimZeroRed wf (P' := P[up_subst σ'])
      _ _ _ (hs' := hs[up_subst (up_subst σ')]))).
    1-2: rasimpl; reflexivity.
    + assumption.
    + intros ?* wfρ * r.
      rasimpl. eapply (RP _ wf0).
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eassumption.
      * eapply irrelevance. eassumption.
    + assumption.
    + eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply (Rz _ wf)).
      * rasimpl. reflexivity.
      * eapply TelRed_irrelevance. eassumption.
    + intros ?*r.
      eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); rasimpl; eapply (Rs _ wf0)).
      * rasimpl. reflexivity.
      * unshelve econstructor > [unshelve econstructor|].
        -- eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
        -- eapply irrelevance. eassumption.
        -- eapply irrelevance_eq. 3: exact r.
           all: rasimpl; reflexivity.
Qed.

Lemma NatElimSuccFL
  `(allowed_elimination elimkind.General s sP)
  `(Rt : Γ ⊨ t ≡ t ⦂ tNat # s)
  `(RP : Γ,, tNat # s ⊨ P ≡ P # sP)
  `(Rz : Γ ⊨ hz ≡ hz ⦂ P [tZero ..] # sP)
  `(Rs : Γ ,, tNat # s ,, P # sP ⊨ hs ≡ hs ⦂ P[tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid] # sP)
  : Γ ⊨ tNatElim s P hz hs (tSucc t) ≡ hs[tNatElim s P hz hs t .: (t ..)] ⦂ P[(tSucc t) ..] # sP.
Proof.
  destruct RP as (RΓext & RP).
  destruct Rz as (RΓ2 & RPsubstz & Rz).
  destruct Rs as (RΓextext & RPsubsts & Rs).
  destruct Rt as (RΓ3 & RNat & Rt).

  dependent destruction RΓext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RP.

  dependent destruction RΓextext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel0 HeadRel0) in RPsubsts.

  dependent destruction InitRel0 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel0 HeadRel0) in RPsubsts, HeadRel1.

  exists InitRel.
  eassert _ as K > [|exists K].
  - intros ?*r.
    rasimpl.
    eapply (RP _ wf).
    unshelve econstructor.
    + assumption.
    + eapply irrelevance. apply (SuccRed wf).
      eapply irrelevance. unshelve (apply (Rt _ wf)).
      eapply TelRed_irrelevance. eassumption.
  - intros ?*.
    eapply irrelevance_eq.
    3: eassert ((hs [tNatElim s P hz hs t .: t ..]) [σ'] = _) as ->.
    4: cbn; unshelve (eapply (NatElimSuccRed wf (P' := P[up_subst σ'])
      _ _ (hz' := hz[σ']) _ (hs' := hs[up_subst (up_subst σ')]) _ (n' := t[σ']))).
    1-3: rasimpl; reflexivity.
    + assumption.
    + intros ?* wfρ * r.
      rasimpl. eapply (RP _ wf0).
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eassumption.
      * eapply irrelevance. eassumption.
    + assumption.
    + eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply (Rz _ wf)).
      * rasimpl. reflexivity.
      * eapply TelRed_irrelevance. eassumption.
    + intros ?*r.
      eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); rasimpl; eapply (Rs _ wf0)).
      * rasimpl. reflexivity.
      * unshelve econstructor > [unshelve econstructor|].
        -- eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
        -- eapply irrelevance. eassumption.
        -- eapply irrelevance_eq. 3: exact r.
           all: rasimpl; reflexivity.
    + eapply irrelevance.
      unshelve (eapply (Rt _ wf)).
      eapply TelRed_irrelevance.
      eassumption.
Qed.

Lemma BetaFL
  `(RDom : Γ ⊨ Dom ≡ Dom # sD)
  `(RFun : Γ,, Dom # sD ⊨ t ≡ t ⦂ Cod # s)
  `(RArg : Γ ⊨ a ≡ a ⦂ Dom # sD)
  : Γ ⊨ tApp sD Dom Cod (tLam t) a ≡ t [a ..] ⦂ Cod [a ..] # s.
Proof.
  destruct RDom as (RΓ1 & RDom).
  destruct RFun as (RΓ2 & RCod & RFun).
  dependent destruction RΓ2 using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.
  destruct RArg as (RΓ3 & RDom' & RArg).

  exists RΓ1.
  eassert _ as K > [|exists K].
  - intros ?*r.
    rasimpl.
    eapply (RCod _ wf).
    unshelve econstructor.
    + eapply TelRed_irrelevance. eassumption.
    + eapply irrelevance. unshelve (eapply (RArg _ wf)).
      eapply TelRed_irrelevance. eassumption.
  - intros ?*.
    eapply irrelevance_eq.
    3: eassert (t[a ..][σ'] = _) as ->.
    4: rasimpl; cbn; unshelve (eapply @BetaRed
      with (Dom' := Dom[σ']) (Cod' := Cod[up_subst σ'])
           (t' := t[up_subst σ']) (a' := a[σ'])).
    1-3: rasimpl; reflexivity.
    + eapply (RDom' _ wf). eapply TelRed_irrelevance. eassumption.
    + intros ?* r.
      rasimpl.
      eapply (RCod _ wf0).
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
      * eapply transportR.
        unshelve (eapply (LR_R_eqty _ _ eq_refl); eassumption).
        rasimpl. reflexivity.
    + intros ?*.
      eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); rasimpl; eapply (RFun _ wf0)).
      rasimpl. reflexivity.
      unshelve econstructor.
      * eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
      * eapply transportR.
        unshelve (eapply (LR_R_eqty _ _ eq_refl); eassumption).
        rasimpl. reflexivity.
   + eapply irrelevance.
     unshelve (eapply (RArg _ wf)).
     eapply TelRed_irrelevance. eassumption.
Qed.

Lemma scons_eta σ : σ 0 .: scomp sshift σ =₁ σ.
Proof.
  intros []; reflexivity.
Qed.

(* Lemma FLinvertPi
  `(RPi : Γ ⊨ tPi sD Dom Cod ≡ tPi sD Dom' Cod' # s)
  : (Γ ⊨ Dom ≡ Dom' # sD) × (Γ ,, Dom # sD ⊨ Cod ≡ Cod' # s).
Proof.
  destruct RPi as (RΓ & RPi).

  eassert _ as RDom > [|exists RDom].
  - exists RΓ.
    intros ?*r.
    apply RPi in r.
    lr_easy_invert '(r).
    assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
    injection e; intros; subst.
    assert (DomR := DomRed _ wf rid _).
    rasimpl in DomR.
    assumption.
  - destruct RDom as (RΓ2 & RDom).
    unshelve eexists.
    + unshelve (eapply TelRed_snoc) > [assumption|].
      intros ?*r. eapply FLTyReflL in RDom. eapply RDom. eassumption.
    + intros ?*r.
      destruct r as (r1 & r2).
      eapply TelRed_irrelevance in r1 as r.
      apply RPi in r.
      lr_easy_invert '(r).
      assert (e := WfRedTyPrc.NoRed rred ltac2:(constructor)).
      injection e; intros; subst.
      unshelve (eapply (LR_R_eqty _ _ eq_refl) in r2;
        eapply transportR in r2;
        eapply (CodRed _ wf rid _) in r2).
        rasimpl. reflexivity.
      rasimpl in r2. rewrite 2!scons_eta in r2. assumption.
Qed. *)

Lemma EtaFL
  `(RDom : Γ ⊨ Dom ≡ Dom # sD)
  `(RCod : Γ ,, Dom # sD ⊨ Cod ≡ Cod # s)
  `(RFun : Γ ⊨ f ≡ f ⦂ tPi sD Dom Cod # s)
  : Γ ⊨ tLam (tApp sD Dom ⟨ ↑ ⟩ Cod ⟨ up_ren ↑ ⟩ f ⟨ ↑ ⟩ (tRel 0)) ≡ f ⦂ tPi sD Dom Cod # s.
Proof.
  destruct RFun as (RΓ1 & RPi & RFun).
  (* eassert (_ × _) as (RDom & RCod). { eapply FLinvertPi. econstructor. eassumption. } *)
  destruct RDom as (RΓ2 & RDom).
  destruct RCod as (RΓext & RCod).
  dependent destruction RΓext using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RCod.


  exists RΓ1.
  exists RPi.
  apply FLTmSym.
  intros ?*.
  eapply irrelevance_eq.
  3: eassert ((tLam (tApp sD Dom ⟨ ↑ ⟩ Cod ⟨ up_ren ↑ ⟩ f ⟨ ↑ ⟩ (tRel 0))) [σ'] = _) as ->.
  4: cbn; unshelve (eapply @EtaRed
    with (Dom := Dom[σ]) (Dom' := Dom[σ'])
         (Cod := Cod[up_subst σ]) (Cod' := Cod[up_subst σ'])
         (f := f[σ]) (f' := f[σ'])).
  1-3: rasimpl; reflexivity.
  - eapply (RDom _ wf). eapply TelRed_irrelevance. eassumption.
  - intros ?*r.
    rasimpl.
    eapply (RCod _ wf0).
    unshelve econstructor.
    + eapply (RenTelRed _ wf0 _). eapply TelRed_irrelevance. eassumption.
    + eapply transportR.
      unshelve (eapply (LR_R_eqty _ _ eq_refl); eassumption).
      rasimpl. reflexivity.
  - eapply irrelevance.
    unshelve (eapply (RFun _ wf)).
    assumption.
Qed.

Lemma IrrelFL
  `(RL : Γ ⊨ t ≡ t ⦂ A # sSProp)
  `(RR : Γ ⊨ u ≡ u ⦂ A # sSProp)
  : Γ ⊨ t ≡ u ⦂ A # sSProp.
Proof.
  destruct RL as (? & ? & rt).
  destruct RR as (? & ? & ru).
  (unshelve (do 2 eexists)) > [eassumption ..|].
  intros ? **.
  specialize (rt _ _ _ _ ltac2:(eapply TelRed_irrelevance; eassumption)).
  specialize (ru _ _ _ _ ltac2:(eassumption)).
  apply LR_RToDecl in rt. cbn in rt.
  eapply Reify in ru; destruct ru as (? & ? & ru).
  sym in ru; apply NTm.Correct in ru.
  apply IrrelRed > [reflexivity|..].
  all: eauto with boundary.
Qed.

Lemma IdTypeFL
  `(lhs : Γ ⊨ A ≡ A' # s)
  `(rhs : Γ ⊨ B ≡ B' # s)
  : Γ ⊨ tIdType s A B ≡ tIdType s A' B' # sSProp.
Proof.
  destruct lhs as (RΓ1 & Rlhs).
  destruct rhs as (RΓ2 & Rrhs).
  exists RΓ1. intros ?????. cbn.
  eapply IdTypeRed.
  - eapply Rlhs. eassumption.
  - eapply Rrhs. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma SmallIdTypeFL
  `(lhs : Γ ⊨ A ≡ A' ⦂ tU s # sType)
  `(rhs : Γ ⊨ B ≡ B' ⦂ tU s # sType)
  : Γ ⊨ tIdType s A B ≡ tIdType s A' B' ⦂ tU sSProp # sType.
Proof.
  destruct lhs as (RΓ1 & RU1 & Rlhs).
  destruct rhs as (RΓ2 & RU2 & Rrhs).
  eexists. unshelve eexists. eapply (UFL _ RΓ1).
  intros ?????. eapply irrelevance.
  cbn. unshelve (eapply (SmallIdTypeRed)).
  - eassumption.
  - eapply irrelevance. unshelve (eapply Rlhs) > [eassumption|].
    eapply TelRed_irrelevance; eassumption.
  - eapply irrelevance. unshelve (eapply Rrhs) > [eassumption|].
    eapply TelRed_irrelevance; eassumption.
Qed.

Lemma IdTypeReflFL
  `(RA : Γ ⊨ A ≡ A # s)
  : Γ ⊨ tIdTypeRefl s A ≡ tIdTypeRefl s A ⦂ tIdType s A A # sSProp.
Proof.
  eexists. unshelve (eexists).
  - eapply (IdTypeFL RA RA).
  - intros ?????. eapply irrelevance.
    cbn. unshelve (eapply IdTypeReflRed).
    eapply RA. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma IdFL
  `(ty : Γ ⊨ A ≡ A' # s)
  `(lhs : Γ ⊨ x ≡ x' ⦂ A # s)
  `(rhs : Γ ⊨ y ≡ y' ⦂ A # s)
  : Γ ⊨ tId s A x y ≡ tId s A' x' y' # sSProp.
Proof.
  destruct ty as (RΓ1 & Rty).
  destruct lhs as (RΓ2 & Rty2 & Rlhs).
  destruct rhs as (RΓ3 & Rty3 & Rrhs).
  exists RΓ1. intros ?????. cbn.
  unshelve (eapply IdRed).
  - exact (A [σ']).
  - eapply Rty2. eapply TelRed_irrelevance; eassumption.
  - eapply Rty. eapply TelRed_irrelevance; eassumption.
  - unshelve (eapply irrelevance) > [|eapply Rty2|eapply Rlhs]. eapply TelRed_irrelevance; eassumption.
  - unshelve (eapply irrelevance) > [|eapply Rty3|eapply Rrhs]. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma SmallIdFL
  `(ty : Γ ⊨ A ≡ A' ⦂ tU s # sType)
  `(lhs : Γ ⊨ x ≡ x' ⦂ A # s)
  `(rhs : Γ ⊨ y ≡ y' ⦂ A # s)
  : Γ ⊨ tId s A x y ≡ tId s A' x' y' ⦂ tU sSProp # sType.
Proof.
  destruct ty as (RΓ1 & RU & Rty).
  destruct lhs as (RΓ2 & Rty2 & Rlhs).
  destruct rhs as (RΓ3 & Rty3 & Rrhs).
  eexists. unshelve eexists. eapply (UFL _ RΓ1).
  intros ?????. eapply irrelevance.
  cbn. unshelve (eapply SmallIdRed with (A' := A [σ'])).
  - eassumption.
  - eapply Rty2. eapply TelRed_irrelevance; eassumption.
  - unshelve (eapply irrelevance) > [|eapply RU|eapply Rty].
    eapply TelRed_irrelevance; eassumption.
  - unshelve (eapply irrelevance) > [|eapply Rty2|eapply Rlhs].
    eapply TelRed_irrelevance; eassumption.
  - unshelve (eapply irrelevance) > [|eapply Rty3|eapply Rrhs].
    eapply TelRed_irrelevance; eassumption.
Qed.

Lemma IdReflFL
  `(RA : Γ ⊨ A ≡ A # s)
  `(Rx : Γ ⊨ x ≡ x ⦂ A # s)
  : Γ ⊨ tIdRefl s A x ≡ tIdRefl s A x ⦂ tId s A x x # sSProp.
Proof.
  eexists. unshelve (eexists).
  - eapply (IdFL RA Rx Rx).
  - destruct Rx as (RΓ & RA2 & Rx).
    intros ?????. eapply irrelevance.
    cbn. unshelve (eapply IdReflRed).
    + eapply RA2. eapply TelRed_irrelevance; eassumption.
    + eapply Rx.
Qed.

Lemma CastFL
  `(RA : Γ ⊨ A ≡ A' # s)
  `(RB : Γ ⊨ B ≡ B' # s)
  `(eq : Γ ⊨ p ≡ p' ⦂ tIdType s A B # sSProp)
  `(Rx : Γ ⊨ x ≡ x' ⦂ A # s)
  : Γ ⊨ tCast s A B p x ≡ tCast s A' B' p' x' ⦂ B # s.
Proof.
  destruct RB as (RΓ, RBB').
  destruct RA as (RΓ2, RAA').
  destruct eq as (RΓ3, (RId, Req)).
  destruct Rx as (RΓ4, (RAA, Rxx')).
  eassert _ as RBB. { exact (FLTyReflL RBB'). }

  eexists. unshelve eexists.
  - exact RBB.
  - intros ?????. rasimpl. eapply transportR.
    unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply CastRed).
    + eapply RBB'. exact rσσ'.
    + reflexivity.
    + eapply RAA'. eapply TelRed_irrelevance; eassumption.
    + eapply transportR. unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply Req).
      rasimpl ; reflexivity. eassumption. eapply TelRed_irrelevance; eassumption.
    + eapply transportR. unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply Rxx').
      reflexivity. eassumption. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma CastReflFL
  `(RAB : Γ ⊨ A ≡ B # s)
  `(eq : Γ ⊨ p ≡ p ⦂ tIdType s A B # sSProp)
  `(Rx : Γ ⊨ x ≡ x ⦂ A # s)
  : Γ ⊨ tCast s A B p x ≡ x ⦂ B # s.
Proof.
  destruct RAB as (RΓ, RAB).
  eassert _ as RA. { exact (FLTyReflL RAB). }
  destruct eq as (RΓ2, (RId, Req)).
  destruct Rx as (RΓ3, (RAA, Rxx')).

  eexists. unshelve eexists.
  - eapply FLTyReflL. eapply FLTySym. exact RAB.
  - intros ?????. rasimpl. eapply transportL.
    unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply CastReflRed).
    + eapply RAB. exact rσσ'.
    + reflexivity.
    + eapply RAB. eapply TelRed_R_reflL. eassumption.
    + assert (TelRed_R RΓ2 wf σ σ) as rσ. { eapply TelRed_irrelevance. eapply TelRed_R_reflL. exact rσσ'. }
      specialize (Req Ξ wf σ σ rσ). pose (LR_RToDecl (RId Ξ wf σ σ rσ) Req). boundary.
    + eapply transportR. unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply Rxx').
      reflexivity. assumption. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma ConvertFL
  `(RAB : Γ ⊨ A ≡ B # s)
  `(Rx : Γ ⊨ x ≡ x ⦂ A # s)
  : Γ ⊨ tConvert s A B x ≡ tConvert s A B x ⦂ B # s.
Proof.
  destruct RAB as (RΓ, RAB).
  eassert _ as RB. { exact (FLTyReflL (FLTySym RAB)). }
  destruct Rx as (RΓ2, (RAA, Rxx')).

  eexists. unshelve eexists.
  - exact RB.
  - intros ?????. rasimpl.
    assert (TelRed_R RΓ wf σ σ) as rσ. { eapply TelRed_R_reflL. exact rσσ'. }
    unshelve (eapply (irrelevance (l := Large))).
    + eapply RB. exact rσσ'.
    + eapply convertRed.
      * specialize (RAB Ξ wf σ σ rσ). eapply LRToDecl. exact RAB.
      * unshelve (eapply Rxx'). assumption. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma ConvertReflFL
  `(RAB : Γ ⊨ A ≡ B # s)
  `(Rx : Γ ⊨ x ≡ x ⦂ A # s)
  : Γ ⊨ tConvert s A B x ≡ x ⦂ B # s.
Proof.
  destruct RAB as (RΓ, RAB).
  eassert _ as RB. { exact (FLTyReflL (FLTySym RAB)). }
  destruct Rx as (RΓ2, (RAA, Rxx')).

  eexists. unshelve eexists.
  - exact RB.
  - intros ?????. rasimpl.
    assert (TelRed_R RΓ wf σ σ) as rσ. { eapply TelRed_R_reflL. exact rσσ'. }
    eapply transportL.
    unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply convertIdRed).
    + eapply RAB. exact rσσ'.
    + reflexivity.
    + eapply RAB. exact rσ.
    + eapply transportR. unshelve (eapply (LR_R_eqty _ _ eq_refl); cbn; eapply Rxx').
      reflexivity. assumption. eapply TelRed_irrelevance; eassumption.
Qed.

Lemma TranspFL
  `(RA : Γ ⊨ A ≡ A' # s)
  `(Rx : Γ ⊨ x ≡ x' ⦂ A # s)
  `(RP : Γ ,, A # s ⊨ P ≡ P' # sP)
  `(Rh : Γ ⊨ h ≡ h' ⦂ P[x..] # sP)
  `(Ry : Γ ⊨ y ≡ y' ⦂ A # s)
  `(Rp : Γ ⊨ p ≡ p' ⦂ tId s A x y # sSProp)
  : Γ ⊨ tTransp s A x sP P h y p ≡ tTransp s A' x' sP P' h' y' p' ⦂ P[y..] # sP.
Proof.
  destruct RA as (RΓ , RA).
  destruct Rx as (RΓ2 & RA2 & Rx).
  destruct RP as (RΓA & RP).
  dependent destruction RΓA using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RP.
  destruct Rh as (RΓ3 & RPx & Rh).
  destruct Ry as (RΓ4 & RA3& Ry).
  destruct Rp as (RΓ5 & RId & Rp).

  eexists ; unshelve eexists.
  - eapply (FLTyReflL (B:=P'[y'..])).
    intros ? **; rasimpl; eapply RP.
    unshelve econstructor.
    + eapply TelRed_irrelevance; eassumption.
    + eapply irrelevance; unshelve (eapply Ry); tea.
  - intros ? **.
    unshelve (eapply transportR; eapply irrelevance_eq > [|reflexivity|cbn; eapply TranspRed]).
    + exact Large.
    + rasimpl. eapply RP.
      unshelve econstructor.
      1: eapply TelRed_irrelevance; eassumption.
      eapply irrelevance; unshelve (eapply Ry); tea.
    + rasimpl. eapply RP.
      unshelve econstructor.
      1: eapply TelRed_irrelevance; eassumption.
      eapply irrelevance; unshelve (eapply Ry); tea.
    + eapply RA, TelRed_irrelevance; tea.
    + unshelve (eapply transportR, Rx); tea; eapply TelRed_irrelevance; tea.
    + rasimpl. eapply RP.
      unshelve econstructor.
      1: eapply TelRed_irrelevance; eassumption.
      eapply irrelevance; unshelve (eapply Rx); tea.
      1: eapply TelRed_irrelevance; eassumption.
    + unshelve (eapply transportR, Ry); tea; eapply TelRed_irrelevance; tea.
    + now rasimpl.
    + intros; rasimpl; unshelve (eapply RP); tea.
      unshelve econstructor.
      1: eapply TelRed_irrelevance, RenTelRed; tea.
      unshelve (eapply transportR, irrelevance_eq > [|reflexivity|tea]; now rasimpl).
      2: rasimpl; unshelve (eapply RA, RenTelRed; tea; eapply TelRed_irrelevance; tea); tea.
    + unshelve (eapply transportR, irrelevance_eq > [|reflexivity|eapply Rh]; now rasimpl).
      3: tea.
      3: eapply TelRed_irrelevance; tea.
      2: rasimpl; eapply (FLTyReflL RP).
      unshelve econstructor.
      1: eapply TelRed_irrelevance; eassumption.
      eapply irrelevance_eq.
      3: cbn; eapply (FLTmReflL _ Rx).
      1,2: now rasimpl.
    + unshelve (eapply transportR, irrelevance_eq > [|reflexivity|eapply Rp]; now rasimpl).
      3: tea.
      3: eapply TelRed_irrelevance; tea.
      2: eapply (FLTyReflL RId); eapply TelRed_irrelevance; tea.
      Unshelve. 1: tea. eapply TelRed_irrelevance; tea.
Qed.

Lemma TranspReflFL
  `(RA : Γ ⊨ A ≡ A # s)
  `(Rx : Γ ⊨ x ≡ x ⦂ A # s)
  `(RP : Γ ,, A # s ⊨ P ≡ P # sP)
  `(Rh : Γ ⊨ h ≡ h ⦂ P[x..] # sP)
  `(Ry : Γ ⊨ y ≡ y ⦂ A # s)
  `(Rp : Γ ⊨ p ≡ p ⦂ tId s A x y # sSProp)
  `(Rxy : Γ  ⊨ x ≡ y ⦂ A # s)
  : Γ ⊨ tTransp s A x sP P h y p ≡ h ⦂ P[y..] # sP.
Proof.
  destruct RA as (RΓ , RA).
  destruct Rx as (RΓ2 & RA2 & Rx).
  destruct RP as (RΓA & RP).
  dependent destruction RΓA using TelRed_rect. clear X.
  fold (TelRed_snoc InitRel HeadRel) in RP.
  destruct Rh as (RΓ3 & RPx & Rh).
  destruct Ry as (RΓ4 & RA3 & Ry).
  destruct Rp as (RΓ5 & RId & Rp).
  destruct Rxy as (RΓ6 & RA4 & Rxy).

  eexists ; unshelve eexists.
  - intros ? **; rasimpl; eapply RP.
    unshelve econstructor.
    + eapply TelRed_irrelevance; eassumption.
    + eapply irrelevance; unshelve (eapply Ry); tea.
  - intros ? **.
    unshelve (eapply irrelevance_eq > [..|cbn;
      eapply (TranspReflRed (A':=A[σ']) _ (x':=x[σ']) _ (P':=P[up_subst σ']) _ _ (h':=h[σ']) _ (y':=y[σ']))]).
      9: exact p[σ'].
      all: try (now rasimpl).
    + rasimpl. eapply RP.
      unshelve econstructor.
      1: eapply TelRed_irrelevance; eassumption.
      eapply irrelevance; unshelve (eapply Ry); tea.
    + eapply RA, TelRed_irrelevance; tea.
    + unshelve (eapply transportR, Rx); tea; eapply TelRed_irrelevance; tea.
    + intros; rasimpl; unshelve (eapply RP); tea.
      unshelve econstructor.
      1: eapply TelRed_irrelevance, RenTelRed; tea.
      unshelve (eapply transportR, irrelevance_eq > [|reflexivity|tea]; now rasimpl).
      2: rasimpl; unshelve (eapply RA, RenTelRed; tea; eapply TelRed_irrelevance; tea); tea.
    + rasimpl. eapply RP.
      unshelve econstructor.
      1: eapply TelRed_irrelevance; eassumption.
      eapply transportR; unshelve (eapply Rx); tea.
      1: eapply TelRed_irrelevance;  eassumption.
    + unshelve (eapply transportR, irrelevance_eq > [|reflexivity|eapply Rh]; now rasimpl); tea.
      3: eapply TelRed_irrelevance; tea.
      2: rasimpl; eapply RP; tea.
      unshelve econstructor.
      1: eapply TelRed_irrelevance; tea.
      unshelve (eapply irrelevance_eq > [..|eapply Rx]; now rasimpl); tea.
      eapply TelRed_irrelevance; tea.
    + unshelve (eapply irrelevance, Ry); tea.
    + eapply LR_reflL, RA, TelRed_irrelevance; tea.
    + hnf in RP.
      unshelve (especialize (Rxy _ wf σ σ _)). 
      1: eapply TelRed_irrelevance, TelRed_R_reflL; tea.
      eapply irrelevance; tea.
    + unshelve (eapply irrelevance, Rp); tea.
      eapply TelRed_irrelevance;  eassumption.
Qed.

Theorem FL `(Hdecl : decl j) :
  match j with
  | ⊢ Γ => ⊨ Γ
  | Γ ⊢ A # s => Γ ⊨ A ≡ A # s
  | Γ ⊢ A ≡ B # s => Γ ⊨ A ≡ B # s
  | Γ ⊢ t ⦂ A # s => Γ ⊨ t ≡ t ⦂ A # s
  | Γ ⊢ t ≡ t' ⦂ A # s => Γ ⊨ t ≡ t' ⦂ A # s
  end %decl_j.
Proof.
  induction Hdecl; subst.
  - intros. apply TelRed_ε; reflexivity.
  - intros. clear IHHdecl1. destruct IHHdecl2.
    unshelve (eapply TelRed_snoc); eassumption.
  - apply varRed; assumption.
  - apply PiFL; assumption.
  - apply PiFL; assumption.
  - apply PiImpredicativeFL; assumption.
  - apply PiImpredicativeFL; assumption.
  - apply UFL; assumption.
  - apply SmallPiFL; assumption.
  - apply SmallPiFL; assumption.
  - apply SmallNatFL; assumption.
  - apply SmallEmptyFL; assumption.
  - apply ElFL; assumption.
  - apply ElFL; assumption.
  - apply LambdaFL; assumption.
  - apply LambdaFL; assumption.
  - apply AppFL; assumption.
  - apply BetaFL; assumption.
  - apply EtaFL; assumption.
  - apply AppFL; assumption.
  - apply ZeroFL; assumption.
  - apply SuccFL; assumption.
  - apply SuccFL; assumption.
  - apply NatElimFL; assumption.
  - apply NatElimZeroFL; assumption.
  - apply NatElimSuccFL; assumption.
  - apply NatElimFL; assumption.
  - apply EmptyElimFL; assumption.
  - apply EmptyElimFL; assumption.
  - eapply IrrelFL; assumption.
  - eapply IdTypeFL; assumption.
  - eapply IdTypeFL; assumption.
  - eapply SmallIdTypeFL; assumption.
  - eapply SmallIdTypeFL; assumption.
  - eapply IdTypeReflFL; assumption.
  - eapply CastFL; assumption.
  - eapply CastFL; assumption.
  - eapply CastReflFL; assumption.
  - eapply ConvertFL; assumption.
  - eapply ConvertReflFL; assumption.
  - eapply IdFL; assumption.
  - eapply IdFL; assumption.
  - eapply SmallIdFL; assumption.
  - eapply SmallIdFL; assumption.
  - eapply IdReflFL; assumption.
  - eapply TranspFL; assumption.
  - eapply TranspFL; tea.
  - eapply TranspReflFL; tea.

  - assumption.
  - destruct IHHdecl4.
    eexists. apply FLTySym. eassumption.
  - destruct IHHdecl4, IHHdecl5.
    eexists. eapply FLTyTrans > [eassumption|]. eapply ChFLTyOver. eassumption.
  - destruct IHHdecl3 as (? & ? & Rtu), IHHdecl4 as (? & RAB).
    eapply FLTySym in RAB as RBB. eapply FLTyReflL in RBB.
    eexists. exists RBB. intros ?*.
    unshelve (eapply transportL, transportR, (Rtu _ wf)) > [Control.shelve ()|..].
    eapply (RAB _ wf). assumption. eapply TelRed_irrelevance. eassumption.
  - destruct IHHdecl5 as (? & ? & Rtu), IHHdecl6 as (? & RAB).
    eapply FLTySym in RAB as RBB. eapply FLTyReflL in RBB.
    eexists. exists RBB. intros ?*.
    unshelve (eapply transportL, transportR, (Rtu _ wf)) > [Control.shelve ()|..].
    eapply (RAB _ wf). assumption. eapply TelRed_irrelevance. eassumption.
  - assumption.
  - destruct IHHdecl5 as (? & ? & ?).
    do 2 eexists. apply FLTmSym. eassumption.
  - destruct IHHdecl5 as (? & ? & ?), IHHdecl6 as (? & ? & ?).
    do 2 eexists.
    eapply FLTmTrans > [eassumption|]. eapply ChFLTmOver. eassumption.
Qed.


