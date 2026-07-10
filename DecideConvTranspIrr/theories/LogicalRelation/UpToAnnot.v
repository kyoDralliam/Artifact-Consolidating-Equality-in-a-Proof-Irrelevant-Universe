From MetaMLTT Require Import Prelude Syntax Context Renaming Weakening Paranoiac LogicalRelation UnaryNormalization ReifyReflect.

Import Props.Introductions.
Import UntypedNotations.

Inductive UpToAnnot Γ s : tm -> tm -> Set :=
| refl t : UpToAnnot Γ s t t
| app
  `(UpToAnnot Γ s f g)
  (* `(Γ ⊢ Dom ⇓[ NfDom ] Dom' # sD) *)
  `(Γ ,, Dom # sD ⊢ Cod ⇓[ NfCod ] Cod' # s)
  `(Γ ⊢ a ⇓[ nfa ] a ⦂ Dom ⇓[ NfDom ] Dom' # sD)
  : UpToAnnot Γ s (tApp sD Dom Cod f a) (tApp sD Dom' Cod' g a)
.

Derive Signature for UpToAnnot.

Notation "Γ ⊢ t ~annot u # s" := (UpToAnnot Γ s t u).

Lemma Symmetric `(H : Γ ⊢ t ~annot u # s) : Γ ⊢ u ~annot t # s.
Proof.
  induction H.
  - constructor.
  - econstructor.
    * assumption.
    * sym. eapply (NTyPrc.ChCtx (l:=Large)); tea.
      apply Props.convctx_conv1; boundary.
    * sym. eassumption.
Qed.

Lemma CorrectTm `(H : Γ ⊢ t ~annot u # s) `(wf : decl (Γ ⊢ t ⦂ A # s)) : decl (Γ ⊢ t ≡ u ⦂ A # s).
Proof.
  induction H in wf, A |- * > [apply convTmRefl; assumption|].
  apply app_inversion in wf.
  repeat (destruct wf as (? & wf)).
  eapply convTmConv > [|eassumption].
  apply convTmAppCong > [boundary..| |tmcstr; tea].
  now apply IHUpToAnnot.
Qed.

Lemma CorrectTy `(H : Γ ⊢ t ~annot u # sType) `(wf : decl (Γ ⊢ t # s)) : decl (Γ ⊢ t ≡ u # s).
Proof.
  destruct t; try (dependent destruction H; apply convTyRefl; assumption; fail).
  dependent destruction wf.
  apply convTyEl.
  eapply CorrectTm; eassumption.
Qed.


Lemma RedStepStableLeft `(H : Γ ⊢ t ~annot u # s) `(red : Γ ⊢ t ↝ t')
  : ∑ u', Γ ⊢ u ↝ u' × Γ ⊢ t' ~annot u' # s.
Proof.
  revert u H; dependent induction red.
  all: try (intros; dependent destruction H; eexists; unshelve eexists; econstructor; eassumption).
  - intros.
    dependent destruction H > [eexists; unshelve eexists > [eapply Deep.AppCong; eassumption|]; constructor|].
    eexists; unshelve eexists > [eapply Deep.AppCong; unshelve (apply IHred); assumption|].
    econstructor > [eapply IHred| eassumption ..].
  - intros.
    dependent destruction H > [|dependent destruction H];
    eexists; unshelve eexists; constructor.
  - intros ? h; dependent destruction h; eexists; unshelve eexists; econstructor; tea.
Qed.

Lemma RedStepStableRight `(H : Γ ⊢ t ~annot u # s) `(red : Γ ⊢ u ↝ u')
  : ∑ t', Γ ⊢ t ↝ t' × Γ ⊢ t' ~annot u' # s.
Proof.
  apply Symmetric in H. assert (H' := RedStepStableLeft H red).
  destruct H' as (? & red' & H'). apply Symmetric in H'.
  eexists. exists red'. assumption.
Qed.



Lemma RedStable `(H : Γ ⊢ t ~annot u # s)
  `(red: Γ ⊢ t ↝* t') `(wh: Deep.wh Γ t' j)
  : ∑ u', Γ ⊢ u ↝* u' × Deep.wh Γ u' j × Γ ⊢ t' ~annot u' # s.
Proof.
  revert H j wh; dependent induction red.
  - intros H; dependent induction H.
    + unshelve (eexists t, _ , wh; constructor); reflexivity.
    + intros j wh; dependent destruction wh; dependent destruction H2.
      1: dependent destruction H2.
      all: destruct (IHUpToAnnot _ (Deep.whNe H2)) as (g' & redg & whg' & hannot).
      all: dependent destruction whg'.
      all: unshelve (eexists (tApp sD Dom' Cod' g' a), _ , _; econstructor; tea).
      1,2: now apply redsAppCong.
      all: do 3 (econstructor; tea).
  - intros.
    destruct (RedStepStableLeft H red1) as (u1 &?& hannot).
    destruct (IHred2 _ _ hannot _ wh) as (u2 & ? & ? & ?).
    unshelve (eexists _, _, _; tea); tea; econstructor; tea.
Qed.

Lemma WfTyRedStable `(H : Γ ⊢ A ~annot B # sType) `(red : Γ ⊢ A ↝* A' # s)
  : ∑ B', (Γ ⊢ B ↝* B' # s) × Γ ⊢ A' ~annot B' # sType.
Proof.
  dependent destruction red.
  apply Props.boundaries in decl0 as bnd.
  repeat (destruct bnd as (? & bnd)).
  ltac1:(pose proof (RedStable H red1 (Deep.whNf red2)) as (B' & ured & wh' & annot)).
  dependent destruction wh'.
  unshelve (eexists B', _; tea).
  econstructor; tea.
  eapply CorrectTy in H; tea.
  eapply CorrectTy in annot ; tea.
  trans > [sym; tea|trans > [|tea]]; tea.
Qed.

Lemma WfTmRedStable `(H : Γ ⊢ t ~annot u # s) `(red : Γ ⊢ t ↝* t' ⦂ A # s)
  : ∑ u', (Γ ⊢ u ↝* u' ⦂ A # s) × Γ ⊢ t' ~annot u' # s.
Proof.
  dependent destruction red.
  apply Props.boundaries in decl0 as bnd.
  repeat (destruct bnd as (? & bnd)).
  ltac1:(pose proof (RedStable H red1 (Deep.whNf red2)) as (u' & ured & wh' & annot)).
  dependent destruction wh'.
  unshelve (eexists u', _; tea).
  econstructor; tea.
  eapply CorrectTm in H; tea.
  eapply CorrectTm in annot ; tea.
  trans > [sym; tea|trans > [|tea]]; tea.
Qed.

Lemma WfTyPrcRedStable `(H : Γ ⊢ A ~annot B # sType) `(red : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  : ∑ B', (Γ ⊢⟨ l ⟩ B ↝* B' # s) × Γ ⊢ A' ~annot B' # sType.
Proof.
  destruct l > [eapply WfTmRedStable|eapply WfTyRedStable]; eassumption.
Qed.

Lemma NeTmUpToAnnot0
  `(H1 : Γ ⊢ t ~annot t' # s)
  `(n : ne Γ t neu R s ⇓)
  : ne Γ t' neu R s ⇓.
Proof.
  induction H1 in R, n, neu |- * > [assumption|].
  dependent destruction n; assert (hDom := NTm.Boundary H0).
  constructor.
  - destruct hDom as [hDom hDom'].
    assert (e := Deep.Det n1 _ hDom); now subst.
  - destruct H as [hCod hCod'].
    assert (e := Deep.Det n2 _ hCod) ; subst.
    eapply Deep.ChCtx in hCod'; tea.
    eapply Props.convctx_conv1; boundary.
  - eapply IHUpToAnnot.
    eapply Deep.ConvNe; tea.
    tmcstr; boundary.
  - destruct H0 as [ha ha'].
    assert (e := Deep.Det n4 _ _ ha) ; destruct e ; now subst.
  - trans; tea.
    eapply tyconv_conv_subst_single > [|tmcstr]; boundary.
Qed.


Lemma NeTmUpToAnnot
  `(H1 : Γ ⊢ t ~annot t' # s)
  `(ne : Γ ⊢ u ~ne[ neu ] t ⦂ R # s)
  : Γ ⊢ u ~ne[ neu ] t' ⦂ R # s.
Proof.
  destruct ne; split; tea.
  eapply NeTmUpToAnnot0; tea.
Qed.


Lemma UpToAnnotWk `(H : Γ ⊢ t ~annot u # s) `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ) : Δ ⊢ t⟨ρ⟩ ~annot u⟨ρ⟩ # s.
Proof.
  induction H in Δ, wf, ρ, wfρ |- *.
  - constructor.
  - cbn. econstructor.
    + apply IHUpToAnnot; assumption.
    + (wk; tea) > [|tc].
      (apply wfCtxCons; wk; tea) > [boundary| tc].
    + wk; eassumption.
Qed.

Ltac2 Set wk0constrs as wk0constrs := fun () => List.cons (fun () => '@UpToAnnotWk) (wk0constrs ()).

Theorem LRUpToAnnot `(R : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(uptor : Γ ⊢ B ~annot B' # sType)
  : Γ ⊩⟨ l ⟩ A ≡ B' # s.
Proof.
  induction R in B', uptor |- * using LR_rect.
  all:
    apply (WfTyPrcRedStable uptor) in rred;
    destruct rred as (? & ? & uptor').
  all: try (dependent destruction uptor'; Control.enter (fun () => lrconstructor () ; eassumption; fail)).
  - apply (NeTmUpToAnnot uptor') in areNeS.
    eapply LR_Ne; eassumption.
Qed.

Theorem LR_RUpToAnnot `(R : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(uptor : Γ ⊢ b ~annot b' # s)
  `(r : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ R)
  : Γ ⊩⟨ l ⟩ a ≡ b' ⦂ A ≡ B # s ⫽ R.
Proof.
  induction R in a, b, b', uptor, r |- * using LR_rect;
  Control.enter (fun () => lrrdecode (Some @r);
    lrrdecode None).
  - destruct r.
    2:{ eapply CorrectTm in uptor > [|eassumption]. constructor; eauto with boundary; fail. }
    apply (WfTmRedStable uptor) in redr as (? & ? & uptor').
    apply (NeTmUpToAnnot uptor') in areNe.
    econstructor; eassumption.
  - destruct r.
    4:{ eapply CorrectTm in uptor > [|eassumption]. constructor; eauto with boundary; fail. }
    all: apply (WfTmRedStable uptor) in redr as (? & ? & uptor');
    try (dependent destruction uptor' > []; econstructor; eassumption).
    apply (NeTmUpToAnnot uptor') in areNe.
    econstructor; eassumption.
  - destruct r.
    eapply CorrectTm in uptor; tea.
    constructor; tea; boundary.
  - destruct r.
    apply (WfTmRedStable uptor) in redr as (? & ? & ?).
    econstructor.
    + eassumption.
    + eassumption.
    + eassumption.
    + intros.
      assert (nfaa' := Reify _ raa'); destruct nfaa' as (? & ? & ?).
      assert (decl (Δ ⊢ Dom⟨ρ⟩ ≡ Dom'⟨ρ⟩ # sD)) as DomWf by boundary.
      assert (decl (⊢ Δ ,, Dom⟨ρ⟩ # sD)) as extwf.
      { constructor > [|eapply (@Props.boundaries ConvTy)]; eassumption. }
      eassert _ as CodConv.
      { eapply LRToDecl.
        eapply (CodRed (Δ ,, Dom⟨ρ⟩ # sD) extwf (S >>r ρ) _ (tRel 0) (tRel 0)).
        apply ReflectVar0.
        now rasimpl.  }
      rasimpl in CodConv.

      eapply X0 > [..|apply do_app].
      econstructor.
      * wk; eassumption.
      * eapply NTy.ChCtx.
        2:{ eapply Props.convctx_conv1. eassumption. }
        refl. sym. unshelve (eapply LRToDnTy).
        2: rewrite up_ren_subst_eq; eapply (CodRed _ extwf); apply ReflectVar0 ; now rasimpl.
      * refl right; tea.
  - destruct r.
    2:{ eapply CorrectTm in uptor > [|eassumption]. constructor; eauto with boundary; fail. }
    all: apply (WfTmRedStable uptor) in redr as (? & ? & uptor');
    try (dependent destruction uptor' > []; econstructor; eassumption).
    apply (NeTmUpToAnnot uptor') in areNe.
    econstructor; eassumption.
  - eapply (LRUpToAnnot (l := Small)); eassumption.
  - destruct r. split > [eassumption|].
    eapply CorrectTm in uptor > [|eassumption]. boundary.
  - destruct r. split > [eassumption|].
    eapply CorrectTm in uptor > [|eassumption]. boundary.
Qed.

