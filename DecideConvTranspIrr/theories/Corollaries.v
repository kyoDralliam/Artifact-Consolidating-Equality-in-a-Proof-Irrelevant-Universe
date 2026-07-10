From MetaMLTT Require Import Prelude Syntax Context Paranoiac Renaming Weakening
  UnaryNormalization LogicalRelation FundamentalLemma.
From MetaMLTT.LogicalRelation Require Import Telescope ReifyReflect Irrelevance.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Import UntypedNotations.
Import Props.Introductions.

Corollary ToRed
  `(H : decl j)
  : match j return Type@{SetPlusTwo} with
  | ⊢ Γ => unit
  | Γ ⊢ A # s => Γ ⊩⟨ Large ⟩ A ≡ A # s
  | Γ ⊢ A ≡ B # s => Γ ⊩⟨ Large ⟩ A ≡ B # s
  | Γ ⊢ t ⦂ A # s => ∑ (R : Γ ⊩⟨ Large ⟩ A ≡ A # s), Γ ⊩⟨ Large ⟩ t ≡ t ⦂ A ≡ A # s ⫽ R
  | Γ ⊢ t ≡ u ⦂ A # s => ∑ (R : Γ ⊩⟨ Large ⟩ A ≡ A # s), Γ ⊩⟨ Large ⟩ t ≡ u ⦂ A ≡ A # s ⫽ R
  end %decl_j.
Proof.
  eapply FL in H.
  destruct j; try (exact tt).
  - destruct H as (RΓ & RAA).
    specialize (RAA _ _ _ _ (IdRed RΓ)).
    rasimpl in RAA.
    assumption.
  - destruct H as (RΓ & RAB).
    specialize (RAB _ _ _ _ (IdRed RΓ)).
    rasimpl in RAB.
    assumption.
  - destruct H as (RΓ & RAA & Rtt).
    specialize (Rtt _ _ _ _ (IdRed RΓ)).
    unshelve (eapply irrelevance_eq in Rtt > [rasimpl in Rtt; eexists; eassumption|..]).
    specialize (RAA _ _ _ _ (IdRed RΓ)).
    rasimpl in RAA.
    assumption.
    all: rasimpl; reflexivity.
  - destruct H as (RΓ & RAA & Rtt).
    specialize (Rtt _ _ _ _ (IdRed RΓ)).
    unshelve (eapply irrelevance_eq in Rtt > [rasimpl in Rtt; eexists; eassumption|..]).
    specialize (RAA _ _ _ _ (IdRed RΓ)).
    rasimpl in RAA.
    assumption.
    all: rasimpl; reflexivity.
Qed.

(* ** Coherence *)
(* Does not hold as-is, need to assume injectivity of equality wrt type formers
  Could be done as in the paper, adding a signature of propositional axioms *)
(* Lemma noNeClosedCtx0 `(n : ne ε t neu A s ⇓) : False.
Proof.
  dependent induction n; try assumption.
  dependent destruction H.
Qed.

Lemma noNeClosedCtx `(n : ε ⊢ t ~ne[ neu ] u ⦂ A # s) : False.
Proof.
  eapply noNeClosedCtx0, Deep.left; tea.
Qed.

Theorem Coherence
  `(sPropCoh : decl (ε ⊢ t ⦂ tEmpty # sSProp) -> False)
  `(H : decl (ε ⊢ t ⦂ tEmpty # s))
  : False.
Proof.
  apply ToRed in H as (RAA & Rtt).
  lr_easy_invert 'RAA.
  lrrdecode (Some @Rtt).
  destruct Rtt.
  - eapply noNeClosedCtx. eassumption.
  - subst s. apply sPropCoh. assumption.
Qed. *)

(* ** Normalization *)

Lemma DeclToDn `(H : decl j) : match j with
| ⊢ Γ => unit
| Γ ⊢ A # s => ∑ Nf, nty Γ A Nf s ⇓
| Γ ⊢ A ≡ B # s => ∑ Nf, Γ ⊢ A ⇓[ Nf ] B # s
| Γ ⊢ t ⦂ A # s => ∑ Nf nf, ntm Γ t nf A Nf s ⇓
| Γ ⊢ t ≡ u ⦂ A # s => ∑ Nf nf, Γ ⊢ t ⇓[ nf ] u ⦂ A ⇓[Nf] A # s
end %decl_j.
Proof.
  apply ToRed in H.
  destruct j.
  + exact tt.
  + eapply LRToDnTy in H; destruct H as (? & ? & ?); eexists; tea.
  + eapply LRToDnTy; tea.
  + destruct H as (? & H); eapply Reify in H.
    destruct H as (? & ? & ? & ?); eexists _, _; tea.
  + destruct H as (? & H); eapply Reify; tea.
Qed.


(* ** Characterization of conversion between neutrals *)

Lemma DeclTyToNe `(H : decl (Γ ⊢ A ≡ B # s))
  `(whA : whne Γ A ⇓)
  `(whB : whnf Γ B ⇓)
  : ∑ neu, Γ ⊢ A ~ne[ neu ] B ⦂ tU s # sType.
Proof.
  apply DeclToDn in H. cbn in H.
  destruct H as (? & HA & HB).
  dependent destruction HA; dependent destruction HB.

  unshelve (epose (eA := Deep.whNoReds _ (Deep.whNe whA))) > [| eapply WfRedTy.red; tea|].
  unshelve (epose (eB := Deep.whNoReds _ (Deep.whNf whB))) > [| eapply WfRedTy.red; tea|].
  ltac1:(clearbody eA eB); subst.

  dependent destruction HA2; try (inversion whA; fail).
  dependent destruction HB2; try (dependent destruction HA2; fail).
  eexists; split; tea.
Qed.

Lemma DeclTmToNe
  `(H : decl (Γ ⊢ t ≡ u ⦂ A # s))
  `(notSProp : s = sSProp -> False)
  `(Anored : whnf Γ A ⇓)
  `(Apos : posTyb A)
  (ne1 : whne Γ t ⇓)
  (unored : whnf Γ u ⇓)
  : ∑ neu, Γ ⊢ t ~ne[ neu ] u ⦂ A # s.
Proof.
  assert (tnored := Deep.WhNe ne1).
  apply DeclToDn in H. cbn in H.
  destruct H as (? & ? & Hl & Hr).
  dependent destruction Hl > [|exfalso; eauto].
  dependent destruction Hr > [|exfalso; eauto].

  unshelve (epose (eA := Deep.whNoReds _ (Deep.whNf Anored))) > [| eapply WfRedTy.red; tea|].
  eapply Deep.whNf, Deep.whNoReds in tnored > [| eapply WfRedTm.red; tea].
  eapply Deep.whNf, Deep.whNoReds in unored > [| eapply WfRedTm.red; tea].
  ltac1:(clearbody eA). subst.
  unshelve (epose (eA := Deep.whNoReds _ (Deep.whNf Anored))) > [| eapply WfRedTy.red; tea|].
  ltac1:(clearbody eA). subst.

  dependent destruction Hl3; try (inversion ne1; fail).
  1: ltac1:(noconf Apos).
  dependent destruction Hr3; try (inversion Hl3_2; fail).
  eexists; split; tea.
Qed.


(* ** No-confusion of type formers *)

Inductive conv_inv_data Γ : sort -> tm -> tm -> Set :=
| Inv_Nat {s}
  : conv_inv_data Γ s tNat tNat

| Inv_Empty {s}
  : conv_inv_data Γ s tEmpty tEmpty

| Inv_Pi
  `(DomConv : decl (Γ ⊢ Dom ≡ Dom' # sD))
  `(CodConv : decl (Γ ,, Dom # sD ⊢ Cod ≡ Cod' # s))
  : conv_inv_data Γ s (tPi sD Dom Cod) (tPi sD Dom' Cod')

| Inv_IdType
  `(lhsConv : ⟦Γ ⊢ lhs ≡ lhs' # s⟧)
  `(rhsConv : ⟦Γ ⊢ rhs ≡ rhs' # s⟧)
  : conv_inv_data Γ sSProp (tIdType s lhs rhs) (tIdType s lhs' rhs')

| Inv_Id
  `(tyConv : ⟦Γ ⊢ ty ≡ ty' # s⟧)
  `(lhsConv : ⟦Γ ⊢ lhs ≡ lhs' ⦂ ty # s⟧)
  `(rhsConv : ⟦Γ ⊢ rhs ≡ rhs' ⦂ ty' # s⟧)
  : conv_inv_data Γ sSProp (tId s ty lhs rhs) (tId s ty' lhs' rhs')

| Inv_U {s}
  : conv_inv_data Γ sType (tU s) (tU s)

| Inv_Ne
  `(areNe : Γ ⊢ A ~ne[ neu ] B ⦂ tU s # sType)
  : conv_inv_data Γ s A B.

Lemma conv_inv `(H : decl (Γ ⊢ A ≡ B # s)) `(Anored : whnf Γ A ⇓) (Bnored : whnf Γ B ⇓)
  : conv_inv_data Γ s A B.
Proof.
  apply DeclToDn in H. cbn in H.
  destruct H as (? & HA & HB).
  dependent destruction HA; dependent destruction HB.

  eapply Deep.whNf, Deep.whNoReds in Anored > [| eapply WfRedTy.red; tea].
  eapply Deep.whNf, Deep.whNoReds in Bnored > [| eapply WfRedTy.red; tea].
  subst.

  dependent destruction HA2; dependent destruction HB2; econstructor.
  all: try (dependent destruction HA2; fail); try (dependent destruction HB2; fail).
  1-5: eapply (@Deep.toConv ltac2:(eapply nty)); tea.
  + eapply (@Deep.ChCtx ltac2:(eapply nty)); tea.
    econstructor > [eapply Props.convctx_refl|eapply (@Deep.toConv ltac2:(eapply nty)); tea].
    eapply WfRedTy.correct in HA1; boundary.
  + eapply (@Deep.Boundary  ltac2:(eapply ntm)); tea.
  + eapply (@Deep.Boundary  ltac2:(eapply ntm)); tea.
  + eapply (@Deep.toConv ltac2:(eapply ntm)); tea.
  + sym; eapply (@Deep.toConv ltac2:(eapply ntm)); tea.
  + split; tea.
  Unshelve. all: tea.
Qed.




(* ** Subject reduction *)
(* We first derive inversion lemmas for each typing forms *)

Corollary Pi_inj
  `(H : decl (Γ ⊢ tPi sD Dom Cod ≡ tPi sD' Dom' Cod' # s))
  : sD' = sD × decl (Γ ⊢ Dom ≡ Dom' # sD) × decl (Γ ,, Dom # sD ⊢ Cod ≡ Cod' # s).
Proof.
  eapply conv_inv in H > [|constructor..].
  inversion H > [|inversion areNe]; subst; now split.
Qed.

Lemma lam_inversion
  `(H1 : decl (Γ ⊢ tLam t ⦂ A # s))
  `(H2 : decl (Γ ⊢ A ≡ tPi sD Dom Cod # s))
  : decl (Γ ,, Dom # sD ⊢ t ⦂ Cod # s).
Proof.
  revert Dom Cod H2.
  dependent induction H1; intros Dom Cod H2.
  - apply Pi_inj in H2 as (<- & Domconv & Codconv).
    eapply (@Props.Substitution.chCtx WfTm). eapply wfTmConv. eassumption.
    assumption.
    apply Props.convctx_conv1. assumption.
  - eapply IHderivation3. trans; eassumption.
Qed.

Lemma natElim_inversion `(H : decl (Γ ⊢ tNatElim s P hz hs t ⦂ A # sP))
  : (allowed_elimination elimkind.General s sP) ×
    (⟦ Γ ⊢ t ⦂ tNat # s ⟧) ×
    (⟦ Γ ,, tNat # s ⊢ P # sP ⟧) ×
    (⟦ Γ ⊢ hz ⦂ P[tZero ..] # sP ⟧) ×
    (⟦ Γ ,, tNat # s ,, P # sP ⊢ hs ⦂ P[tSucc (tRel 1) .: rscomp (↑ >>r ↑) sid] # sP ⟧) ×
    (decl (Γ ⊢ A ≡ P[t ..] # sP)).
Proof.
  dependent induction H; subst.
  - repeat split; try assumption.
    apply convTyRefl. eapply (@derivation_subst WfTy) > [eassumption|].
    apply wf_subst_zero. assumption.
  - repeat (destruct IHderivation3 as (? & IHderivation3)).
    repeat split; try assumption.
    trans > [sym|]; eassumption.
Qed.

Lemma succ_inversion `(H : decl (Γ ⊢ tSucc n ⦂ A # s))
  : decl (Γ ⊢ n ⦂ tNat # s).
Proof.
  dependent induction H.
  - assumption.
  - assumption.
Qed.

Lemma emptyElim_inversion `(H : decl (Γ ⊢ tEmptyElim s P t ⦂ A # sP))
  : (allowed_elimination elimkind.Explosion s sP) ×
    (⟦ Γ ⊢ t ⦂ tEmpty # s⟧) ×
    (⟦ Γ ,, tEmpty # s ⊢ P # sP ⟧) ×
    (decl (Γ ⊢ A ≡ P[t ..] # sP)).
Proof.
  dependent induction H; subst.
  - repeat split; try assumption.
    apply convTyRefl. eapply (@Props.Substitution.derivation_subst WfTy) > [eassumption|].
    apply wf_subst_zero. assumption.
  - repeat (destruct IHderivation3 as (? & IHderivation3)).
    repeat split; try assumption.
    trans > [sym|]; eassumption.
Qed.

Lemma cast_inversion `(h : ⟦Γ ⊢ tCast s A B p x ⦂ A' # s'⟧)
  : ⟦Γ ⊢ A # s⟧ ×
    ⟦Γ ⊢ B # s⟧ ×
    ⟦Γ ⊢ p ⦂ tIdType s A B # sSProp⟧ ×
    ⟦Γ ⊢ x ⦂ A # s⟧ ×
    ⟦Γ ⊢ B ≡ A' # s⟧ ×
    s = s'.
Proof.
  dependent induction h; subst.
  - repeat (split; eauto).
    tmcstr; tea.
  - repeat (destruct IHh3 as (? & IHh3)); repeat (split; tea).
    subst; trans; tea.
Qed.

Lemma transp_inversion `(H : ⟦Γ ⊢ tTransp s A x sP P h y p ⦂ B # s'⟧)
  : ⟦Γ ⊢ A # s⟧ ×
    ⟦Γ ⊢ x ⦂ A # s⟧ ×
    ⟦Γ ,, A # s ⊢ P # sP⟧ ×
    ⟦Γ ⊢ h ⦂ P[x..] # sP ⟧ ×
    ⟦Γ ⊢ y ⦂ A # s⟧ ×
    ⟦Γ ⊢ p ⦂ tId s A x y # sSProp⟧ ×
    s' = sP ×
    ⟦Γ ⊢ B ≡ P[y..] # sP⟧.
Proof.
  dependent induction H; subst.
  - repeat (split; eauto).
    tmcstr; tea.
  - repeat (destruct IHderivation3 as (? & IHderivation3)); repeat (split; tea).
    subst; trans; tea; now sym.
Qed.

Lemma convert_inversion `(h : ⟦Γ ⊢ tConvert s A B x ⦂ A' # s'⟧)
  : ⟦Γ ⊢ A ≡ B # s⟧ ×
    ⟦Γ ⊢ x ⦂ A # s⟧ ×
    ⟦Γ ⊢ B ≡ A' # s⟧ ×
    s = s'.
Proof.
  dependent induction h; subst.
  - repeat (split; eauto).
    tmcstr; tea.
  - repeat (destruct IHh3 as (? & IHh3)); repeat (split; tea).
    subst; trans; tea.
Qed.


Lemma SR `(red : Γ ⊢ t ↝ u)
  : (forall `(H' : decl (Γ ⊢ t ⦂ A # s)), (decl (Γ ⊢ t ≡ u ⦂ A # s))).
Proof.
  dependent induction red; intros.
  - apply app_inversion in H' as (? & ? & ? & ? & ?).
    assert (decl (Γ ⊢ tPi sDom Dom Cod # s )) as Piwf.
    { eauto with boundary. }
    apply pi_inversion in Piwf as (Domwf & Codwf).
    eapply convTmConv > [|eassumption].
    apply convTmAppCong.
    * apply convTyRefl. assumption.
    * apply convTyRefl. assumption.
    * apply IHred. assumption.
    * apply convTmRefl. assumption.
  - apply app_inversion in H' as (? & ? & lamwf & ? & ?).
    eapply lam_inversion in lamwf
    > [|apply convTyRefl; eapply (@Props.boundaries WfTm); eassumption].
    eapply convTmConv > [|eassumption].
    trans > [sym; eapply convTmAppCong|apply convTmBeta; eassumption].
    1-2: apply convTyRefl; assumption.
    2: apply convTmRefl; assumption.
    apply convTmLam. apply convTmRefl. assumption.
  - apply natElim_inversion in H'.
    repeat (destruct H' as (? & H')).
    eapply convTmConv > [|apply convTySym; eassumption].
    apply convTmNatElimCong.
    * assumption.
    * apply IHred. assumption.
    * apply convTyRefl. assumption.
    * apply convTmRefl. assumption.
    * apply convTmRefl. assumption.
  - apply natElim_inversion in H'.
    repeat (destruct H' as (? & H')).
    eapply convTmConv > [|sym; eassumption].
    apply convTmNatElimZero; assumption.
  - apply natElim_inversion in H'.
    repeat (destruct H' as (? & H')).
    apply succ_inversion in fst0.
    eapply convTmConv > [|sym; eassumption].
    apply convTmNatElimSucc; assumption.
  - apply emptyElim_inversion in H'.
    repeat (destruct H' as (? & H')).
    eapply convTmConv > [|sym; eassumption].
    apply convTmEmptyElimCong.
    * assumption.
    * apply IHred. assumption.
    * apply convTyRefl. assumption.
  - apply cast_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    trans > [eapply convTmCastDiag|sym; apply convTmConvert]; tea.
    all: eapply (@Deep.toConv ltac2:(eapply nty)); tea.
  - eapply transp_inversion in H'; repeat (destruct H' as (? & H')).
    assert(Nfx = Nfy) as eNfxy.
    { exact (Deep.Det (Deep.Boundary red1) _ (Deep.Boundary red2)). }
    subst; eapply convTmConv; tea.
    2: sym; tea.
    trans > [eapply convTmTranspDiag|sym; apply convTmConvert]; eauto.
    eapply (Deep.toConv red1 _ _ red2).
    eapply exy_to_ePxy; eauto with typing boundary.
    eapply (Deep.toConv red1 _ _ red2).
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
    1:boundary.
    all: tmcstr; tea; boundary.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
    2: boundary.
    all: tmcstr; tea; boundary.
  - eapply convert_inversion in H'.
    destruct H' as (convpi & wfx & ? & ?).
    subst; eapply convTmConv; tea.
    assert (h_ := Pi_inj convpi); destruct h_ as (_ & hdom & hcod).
    assert ⟦⊢ Γ,, Dom1 # sDom⟧ by boundary.
    assert ⟦Γ,, Dom1 # sDom ⊢ tConvert sDom Dom2 ⟨ ↑ ⟩ Dom1 ⟨ ↑ ⟩ (tRel 0) ⦂ Dom1 ⟨ ↑ ⟩ # sDom⟧.
    { tmcstr > [sym; wk; tea; tc|].
      eapply wfTmConv > [tmcstr; eauto; solve_inctx ()|wk; tea; tc]. }
    assert ⟦Γ,, Dom1 # sDom ⊢ tConvert sDom Dom2 ⟨ ↑ ⟩ Dom1 ⟨ ↑ ⟩ (tRel 0) ≡ tRel 0 ⦂ Dom1 ⟨ ↑ ⟩
# sDom⟧.
    { eapply convTmConvert.
      1: sym; wk; tea; tc.
      eapply wfTmConv > [tmcstr; eauto; solve_inctx ()|wk; tea; tc]. }
    assert ⟦⊢ Γ,, Dom1 # sDom,, Dom1 ⟨ ↑ ⟩ # sDom⟧.
    { tmcstr. (wk; tea) > [boundary|tc]. }
    trans.
    1: eapply convTmConvert; tea.
    eapply convTmConv; tea.
    trans > [sym; eapply convTmEta  > [tea|reflexivity]|].
    tmcstr.
    sym; trans.
    1:{
      rasimpl; eapply convTmConv > [|sym; tea].
      eapply convTmConvert.
      2:{  dispatch⟦@meta_conv⟧.
        1: tmcstr; tea.
        1: wk with (ρ := ↑) in wfx; tea; tc.
        now rasimpl.  }
      replace Cod2 with Cod2[sid] > [|now rasimpl].
      eapply tyconv_conv_subst; tea.
      econstructor.
      2: rasimpl; unfold sid, scons; tea.
      eapply conv_subst_pointwise > [eapply conv_subst_refl| solve_subst_eq| reflexivity].
      eapply wf_subst_sshift; boundary.
    }
    eapply convTmConv.
    1: tmcstr; tea.
    1-3: tmcstr.
    + (wk; tea) > [boundary|tc].
    + wk with (ρ := up_ren ↑) in hcod > [boundary| tea|tc].
    + wk with (ρ := ↑) in wfx; tea; tc.
    + rasimpl.
      enough (h : ⟦Γ,, Dom1 # sDom ⊢ Cod1 [tConvert sDom Dom2 ⟨ ↑ ⟩ Dom1 ⟨ ↑ ⟩ (tRel 0) .: sshift] ≡ Cod1[sid] # s0⟧).
      1: now rasimpl in h.
      eapply tyconv_conv_subst.
      1: tmcstr; boundary.
      econstructor.
      2: rasimpl; unfold sid, scons; tea.
      eapply conv_subst_pointwise > [eapply conv_subst_refl| solve_subst_eq| reflexivity].
      eapply wf_subst_sshift; boundary.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
  - eapply convert_inversion in H'; repeat (destruct H' as (? & H')).
    subst; eapply convTmConv; tea.
    tmcstr; tea.
Qed.

    (* TODO: also prove SR for types (forall `(h : ⟦Γ ⊢ t # s⟧), ⟦Γ ⊢ t ≡ u # s⟧). *)


(* Decidability of conversion (naive) *)

Lemma conv_dec `(hA : ⟦Γ ⊢ A # s⟧) `(hB : ⟦Γ ⊢ B # s⟧) :
  ⟦Γ ⊢ A ≡ B # s⟧ + (⟦Γ ⊢ A ≡ B # s⟧ -> False).
Proof.
  apply DeclToDn in hA; destruct hA as [NfA hA].
  apply DeclToDn in hB; destruct hB as [NfB hB].
  destruct (eq_dec NfA NfB).
  + left; subst; eapply (Deep.toConv hA); tea.
  + right; intros [Nf [hA' hB']]%DeclToDn.
    assert (eqA := Deep.Det hA _ hA').
    assert (eqB := Deep.Det hB _ hB').
    subst; eauto.
Qed.

Print Assumptions conv_dec.

Lemma conv_dec_tm `(ht : ⟦Γ ⊢ t ⦂ A # s⟧) `(hu : ⟦Γ ⊢ u ⦂ A # s⟧) :
  ⟦Γ ⊢ t ≡ u ⦂ A # s⟧ + (⟦Γ ⊢ t ≡ u ⦂ A # s⟧ -> False).
Proof.
  apply DeclToDn in ht; destruct ht as (NfA1 & nft & ht).
  apply DeclToDn in hu; destruct hu as (NfA2 & nfu & hu).
  assert (hA1 := Deep.Boundary ht); assert (hA2 := Deep.Boundary hu).
  assert (eqA := Deep.Det hA1 _ hA2); subst.
  destruct (eq_dec nft nfu).
  + left; subst; eapply (fst (Deep.toConv ht _ _ hu)).
  + right; intros [NfA [nf [ht' hu']]]%DeclToDn.
    assert (eq := Deep.Det hA1 _ (Deep.Boundary ht')); subst.
    assert (eq := Deep.Det hA1 _ (Deep.Boundary hu')); subst.
    assert (eqt := Deep.Det ht _ _ ht'); destruct eqt.
    assert (equ := Deep.Det hu _ _ hu'); destruct equ.
    subst; eauto.
Qed.

Print Assumptions conv_dec_tm.

(* Absence of transient neutrals *)

Lemma noWhneConvert `(wty : ⟦Γ ⊢ tConvert s A B t ⦂ C # s'⟧) `(H : whne Γ (tConvert s A B t) ⇓) : False.
Proof.
  apply convert_inversion in wty; destruct wty as ([? [dnA dnB]]%DeclToDn & ? & ? & ?); subst.
  dependent destruction H.
  eapply Deep.Det in dnA; forward dnA 2; tea.
  eapply Deep.Det in dnB; forward dnB 2; tea.
  subst; eauto.
Qed.

Lemma noNeConvert `(wty : ⟦Γ ⊢ tConvert s A B t ⦂ C # s'⟧) `(H : ne Γ (tConvert s A B t) neu D s'' ⇓) : False.
Proof.
  apply Deep.Whnf in H; eauto using noWhneConvert.
Qed.

Lemma noWhnfConvert `(wty : ⟦Γ ⊢ tConvert s A B t ⦂ C # s'⟧) `(H : whnf Γ (tConvert s A B t) ⇓) : False.
Proof.
  dependent destruction H; eauto using noWhneConvert.
Qed.
