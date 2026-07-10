From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Import UntypedNotations.
Import Props.Introductions.

Lemma NeTmWfRedTm `(H : Γ ⊢ a ~ne[ neu ] b ⦂ A # s) : Γ ⊢ a ↝* a ⦂ A # s.
Proof.
  eapply WfRedTm.refl > [eapply NeTm.Correct in H; boundary|constructor; eapply NeTm.Whne; tea].
Qed.

Lemma WfRedTmChChk `(H : Γ ⊢ a ↝* b ⦂ A # s) `(decl (Γ ⊢ A ≡ B # s))
  : Γ ⊢ a ↝* b ⦂ B # s.
Proof.
  dependent destruction H.
  econstructor; tea.
  eapply convTmConv; eassumption.
Qed.

Lemma DnTmStable0
  `(red : Γ ⊢ a ↝* a' ⦂ A # s)
  `(N : ntm Γ a' nf A Nf s ⇓)
  : ntm Γ a nf A Nf s ⇓.
Proof.
  dependent destruction N.
  + dependent destruction red.
    econstructor; tea.
    eapply WfRedTmPreComp; tea; eapply convTmConv; tea; boundary.
  + apply WfRedTm.correct in red.
    constructor; tea.
    boundary.
Qed.

Lemma DnTmStable
  `(redl : Γ ⊢ a ↝* a' ⦂ A # s)
  `(redr : Γ ⊢ b ↝* b' ⦂ B # s)
  `(N : Γ ⊢ a' ⇓[nf] b' ⦂ A ⇓[ Nf ] B # s)
  : Γ ⊢ a ⇓[nf] b ⦂ A ⇓[Nf] B # s.
Proof.
  destruct N as [Na Nb]; split; eapply DnTmStable0; tea.
Qed.

Lemma DnTyStable
  `(redl : Γ ⊢ A ↝* A' # s)
  `(redr : Γ ⊢ B ↝* B' # s)
  `(N :  Γ ⊢ A' ⇓[Nf] B' # s)
  : Γ ⊢ A ⇓[Nf] B # s.
Proof.
  destruct N as [NA NB]; split ; eapply DnTyStable0; tea.
Qed.

Lemma DnTmTyStable0
  `(redA : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  `(N : ntm Γ a nf A' Nf s ⇓)
  : ntm Γ a nf A Nf s ⇓.
Proof.
  assert (convA := WfRedTyPrc.correct redA).
  dependent destruction N.
  2:{ constructor.
      1: eapply DnTyStable0; tea; eapply WfRedTyPrc.tobig; tea.
      all: eapply wfTmConv > [|sym]; eassumption. }
  apply WfRedTyPrc.red in redA.
  econstructor > [|tea..].
  eapply WfRedTyPreComp; tea.
Qed.

Lemma DnTmTyStable
  `(redA : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  `(redB : Γ ⊢⟨ l ⟩ B ↝* B' # s)
  `(N : Γ ⊢ a ⇓[ nf ] b ⦂ A' ⇓[ Nf ] B' # s)
  : Γ ⊢ a ⇓[ nf ] b ⦂ A ⇓[ Nf ] B # s.
Proof.
  destruct N; split; eapply DnTmTyStable0; tea.
Qed.

Lemma DnTyAntiStable
  `(redl : Γ ⊢ A ↝* A' # s)
  `(redr : Γ ⊢ B ↝* B' # s)
  `(N : Γ ⊢ A ⇓[Nf] B # s)
  : Γ ⊢ A' ⇓[Nf] B' # s.
Proof.
  destruct N; split; eapply DnTyAntiStable0; tea.
Qed.

Lemma DnTmTyAntiStable0
  `(redA : Γ ⊢⟨ l ⟩ A' ↝* A # s)
  `(N : ntm Γ a nf A' Nf s ⇓)
  : ntm Γ a nf A Nf s ⇓.
Proof.
  assert (convA := WfRedTyPrc.correct redA).
  dependent destruction N.
  2:{ constructor.
      1: eapply DnTyAntiStable0; tea; eapply WfRedTyPrc.tobig; tea.
      all: eapply wfTmConv ; eassumption. }
  apply WfRedTyPrc.red in redA.
  econstructor > [|tea..].
  eapply WfRedTyAntiComp; tea.
Qed.

Lemma DnTmTyAntiStable
  `(redA : Γ ⊢⟨ l ⟩ A' ↝* A # s)
  `(redB : Γ ⊢⟨ l ⟩ B' ↝* B # s)
  `(N : Γ ⊢ a ⇓[ nf ] b ⦂ A' ⇓[Nf] B' # s)
  : Γ ⊢ a ⇓[ nf ] b ⦂ A ⇓[Nf] B # s.
Proof.
  destruct N; split; eapply DnTmTyAntiStable0; tea.
Qed.

(* Lemma NeTmToDnTm0 `(isNe : ne Γ a neu A s ⇓) `(posTyb A)
  `(nfty Γ A Nf s ⇓) : ∑ neu', ntm Γ a neu' A Nf s ⇓.
Proof.
  destruct (decideSProp s) as [sSProp|notSProp].
  + exists (dummyNf Nf). subst; eapply Deep.IrrelTm; tea.
    1: eapply Deep.nftyToNty; tea.
    boundary.
  + pose (Deep.Whnf H).
    exists neu; econstructor; tea.
    3: econstructor; eassumption.
    * eapply WfRedTy.refl; tea; boundary.
    * eapply WfRedTm.refl.
      1: boundary.
      constructor; now apply Deep.Whnf in isNe.
Qed.

Lemma NeTmToDnTm `(areNe : Γ ⊢ a ~ne[ neu ] b ⦂ A # s) `(posTyb A)
  `(Γ ⊢ A ⇓[Nf] B # s) : ∑ neu', Γ ⊢ a ⇓[ neu' ] b ⦂ A ⇓[Nf] B # s.
Proof.
  destruct H as [hA hB], areNe as [aNe bNe].

  eapply NeTmToDnTm0 in aNe; tea.
  destruct (decideSProp s) as [sSProp|notSProp].
  + exists (dummyNf Nf). subst; eapply Deep.IrrelTm; tea.
    1: eapply Deep.nftyToNty; tea.
    1: boundary.
    eapply wfTmConv; boundary.
  + destruct (Deep.Whnf H) as (whA & whB).
    exists neu; econstructor; tea.
    5: econstructor; eassumption.
    * econstructor; tea.
      1: reflexivity.
      eapply convTyRefl; boundary.
    * econstructor; tea.
      1: reflexivity.
      eapply convTyRefl; boundary.
    * eapply NeTmWfRedTm. eassumption.
    * eapply WfRedTmChChk. 2: boundary.
      eapply NeTmWfRedTm. sym. eassumption.
Qed. *)

Lemma NeTmPosTyb `(areNe : Γ ⊢ a ~ne[ neu ] b ⦂ A # s) : posTyb a.
Proof.
  apply Deep.left in areNe.
  dependent destruction areNe;
  reflexivity.
Qed.

Theorem LR_boundary_ctx `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) : ⟦⊢ Γ ⟧.
Proof.
  induction r using LR_rect.
  all: apply WfRedTyPrc.correct in lred.
  all: boundary.
Qed.

Record ReifyReflect `{r : Γ ⊩⟨ l ⟩ A ≡ B # s} := mkRR {
  Nf : tm ;
  NfCorrect : Γ ⊢⟨l⟩ A ⇓[Nf] B # s ;
  reify : forall a b, Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r -> ∑ nf, Γ ⊢ a ⇓[ nf ] b ⦂ A ⇓[ Nf ] B # s ;
  reflect : forall a b neu, Γ ⊢ a ~ne[ neu ] b ⦂ A # s ->  Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r ;
}.
Arguments ReifyReflect : clear implicits.
Arguments ReifyReflect {_ _ _ _ _} _.

Lemma preReflectVar0 `{r : Γ ,, A0 # s ⊩⟨ l ⟩ A ≡ B # s} `(rr : ReifyReflect r)
  `(A = A0⟨↑⟩)
  : Γ,,A0 # s ⊩⟨ l ⟩ tRel 0 ≡ tRel 0 ⦂ A ≡ B # s ⫽ r.
Proof.
  subst; assert (h := NTyPrc.Correct (NfCorrect rr)).
  assert (h' : ⟦⊢ Γ ,, A0 # s⟧) by boundary. inversion h'; subst.
  eapply reflect; tea.
  split; econstructor; eauto with typeclass_instances.
  all: ren; eauto using convTyRefl with typeclass_instances.
Qed.


Theorem reifyReflect `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) : ReifyReflect r.
Proof.
  induction r using LR_rect.
  all: apply WfRedTyPrc.correct in lred as wf.
  all: apply Props.Boundaries.ConvTy_WfCtx in wf.
  - exists tEmpty.
    + eapply NTyPrc.Empty; tea.
    + intros ?? H%LR_Empty_R.
      apply WfRedTyPrc.tobig in lred. cbn in lred.
      apply WfRedTyPrc.tobig in rred. cbn in rred.
      dependent induction H.
      2:{
          assert (convl := WfRedTy.correct lred).
          assert (convr := WfRedTy.correct rred).
          ltac1:(noconf irrelsort).
          exists (dummyNf tEmpty).
          split; constructor.
          1,3: econstructor; tea; now constructor.
          all: eapply wfTmConv > [eassumption|sym]; tea. }
      destruct areNe.
      eexists; split; econstructor; tea.
      all: econstructor; tea; constructor; tea.
    + intros ??? Hne.
      apply LR_Empty_R.
      eapply NeTm.Conv in Hne.
      2:{ eapply WfRedTyPrc.correct. eassumption. }
      destruct (decideSProp s) as [sSProp|notSProp].
      * subst; apply AtEmptyIrrel; eauto with boundary.
      * econstructor; tea.
        1-2: eapply NeTmWfRedTm.
        2: sym.
        all: eassumption.
  - exists tNat.
    + eapply NTyPrc.Nat; tea.
    + intros ?? H%LR_Nat_R.
      apply WfRedTyPrc.tobig in lred. cbn in lred.
      apply WfRedTyPrc.tobig in rred. cbn in rred.
      dependent induction H.
      4:{ assert (convl := WfRedTy.correct lred).
          assert (convr := WfRedTy.correct rred).
          ltac1:(noconf irrelsort).
          exists (dummyNf tNat).
          split; constructor > [econstructor; tea; now constructor|].
          all: eapply wfTmConv > [eassumption|sym]; tea. }
      all: try (destruct IHRelAtNat as (?&?&?)); try (destruct areNe).
      all: eexists; split; econstructor ; tea.
      1,2: now constructor.
      3,4: econstructor; tea; econstructor; boundary.
      all: constructor; eapply @DnTmTyAntiStable0 with (l := Large) > [..| eassumption]; tea.
    + intros ??? Hne.
      apply LR_Nat_R.
      eapply NeTm.Conv in Hne.
      2:{ eapply WfRedTyPrc.correct. eassumption. }
      destruct (decideSProp s) as [sSProp|notSProp].
      * subst; apply AtNatIrrel; eauto with boundary.
      * eapply AtNatNe; tea.
        1-2: eapply NeTmWfRedTm.
        2: sym.
        all: eassumption.
  - assert (h :=  NTyPrc.PiImpredicative lred rred dnDomDom' dnCodCod').
     exists (tPi sD NfDom NfCod); tea.
    + intros * []%LR_PiImpredicative_R; exists (dummyNf (tPi sD NfDom NfCod)).
      eapply DnTmTyStable; tea.
      eapply NTyPrc.ToBig in h; destruct h.
      split; eapply Deep.IrrelTm; tea; eapply DnTyAntiStable0 > [eapply WfRedTyPrc.tobig; tea|tea].
    + intros ??? []; apply LR_PiImpredicative_R.
      constructor;eapply wfTmConv >[boundary|].
      2: trans > [eapply NTyPrc.Correct; tea|].
      all: eapply WfRedTyPrc.correct; tea.
  - ltac1:(pose proof (X Γ wf rid) as [DomNf  DomNfIh reifyDom reflectDom]; try assumption).
    rasimpl in DomNfIh.
    assert (decl (Γ ⊢ Dom ≡ Dom' # sD)) as DomDom' by boundary.
    assert (decl (⊢ Γ ,, Dom # sD)) as extctxwf by (eauto with typing boundary).
    assert (varred := preReflectVar0 (X _ extctxwf rshift _) eq_refl).
    ltac1:(pose proof (X0 _ extctxwf rshift _ (tRel 0) (tRel 0) varred) as [CodNf CodNfIh reifyCod reflectCod]).
    rasimpl in CodNfIh.
    assert (decl (Γ ,, Dom # sD ⊢ Cod ≡ Cod' # s)) as CodWf by boundary.
    assert (decl (Γ ⊢ tPi sD Dom Cod ≡ tPi sD Dom' Cod' # s)) as Piwf by (now tmcstr).
    exists (tPi sD DomNf CodNf).
    + eapply NTyPrc.Pi; tea.
    + intros ?? []%LR_Pi_R.
      specialize (do_app _ extctxwf ↑ _ _ _ varred).
      apply reifyCod in do_app.
      destruct do_app as (appnf & do_app).
      rasimpl in do_app; destruct do_app.
      eapply NTyPrc.ToBig in DomNfIh; destruct DomNfIh.
      eapply NTyPrc.ToBig in CodNfIh; destruct CodNfIh.
      eexists; split; econstructor.
      1,5: eapply WfRedTyPrc.tobig; tea.
      1,3,4,6: tea.
      all: econstructor; tea.
      1: apply WfRedTm.correct in redl; boundary.
      2: apply WfRedTm.correct in redr; boundary.
      1: eapply (@Deep.ChCtx ltac2:(apply nty)); tea.
      2: eapply (@Deep.ChCtx ltac2:(apply ntm)); tea.
      all: econstructor > [eapply Props.convctx_refl; boundary|sym; tea].
    + intros ??? Hne.
      apply LR_Pi_R.
      eapply NeTm.Conv in Hne.
      2:{ eapply WfRedTyPrc.correct. eassumption. }
      econstructor; tea.
      1: eapply toNeg; tea.
      1:{ eapply NeTmWfRedTm. eassumption. }
      1:{ eapply NeTmWfRedTm. sym. eapply NeTm.Conv; eassumption. }
      intros ? wf' ???? raa'.
      destruct (X _ wf' ρ _) as [ ? DomNfIh'  reifyDom' reflectDom'].
      assert (decl (⊢ Δ ,, Dom⟨ρ⟩ # sD)) as extwf'.
      { tmcstr. eapply Props.Boundaries.ConvTy_WfTy_l.
        ren > [eassumption| ..] > [assumption|typeclasses eauto]. }
      assert (varred' := preReflectVar0 (X _ extwf' (↑ >>r ρ) _) ltac2:(now rasimpl)).
      ltac1:(pose proof (X0 _ extwf' (↑ >>r ρ) _ (tRel 0) (tRel 0) varred') as [? CodNfIh' _ _]).
      eapply X0.
      eapply AppNe.
      * rasimpl in CodNfIh'; eapply NTyPrc.ToBig; tea.
      * wk with (ρ := ρ) in Hne; tea.
      * unshelve (eapply reifyDom'); tea.
      * rasimpl; tmcstr; dispatch⟦@derivation_subst⟧.
        1:boundary.
        eapply wf_subst_cons > [eapply wf_subst_ren; tea; tc|].
        rasimpl; pose (NTm.Correct (snd (reifyDom' _ _ raa'))) ; boundary.
  - exists neu.
    + eapply NTyPrc.Ne; tea.
    + intros ?? H%LR_Ne_R.
      apply WfRedTyPrc.tobig in lred. cbn in lred.
      apply WfRedTyPrc.tobig in rred. cbn in rred.
      dependent induction H.
      2:{ assert (convl := WfRedTy.correct lred).
          assert (convr := WfRedTy.correct rred).
          ltac1:(noconf irrelsort).
          exists (dummyNf neu).
          pose (NeTm.Correct areNeS).
          destruct areNeS; split; constructor.
          1,3: econstructor; tea; now constructor.
          all: eapply wfTmConv > [eassumption|sym]; tea.
          trans; tea; eapply convTyEl; now sym. }
      eapply WfRedTm.conv in redr.
      2: apply convTyEl; boundary.
      assert (conv := NeTm.Correct areNeS).
      destruct areNeS as [neA neB], areNe.
      eexists; split; econstructor; tea; econstructor; tea.
      1,3: econstructor; tea.
      * dependent destruction neA; constructor.
      * eapply Deep.ConvNe; tea; now tmcstr.
      * dependent destruction neB; constructor.
    + intros ??? Hne.
      apply LR_Ne_R.
      eapply NeTm.Conv in Hne.
      2:{ eapply WfRedTyPrc.correct. eassumption. }
      destruct (decideSProp s) as [sSProp|notSProp].
      * subst; apply AtNeIrrel; eauto with boundary.
      * eapply AtNeNe; tea.
        1-2: eapply NeTmWfRedTm.
        2: sym.
        all: eassumption.
  - exists (tU s).
    + eexists; econstructor > [eassumption ..|].
      all: now constructor.
    + intros * rab%LR_U_R.
      enough (∑ nf, Γ ⊢ a ⇓[ nf ] b ⦂ tU s ⇓[tU s] tU s # sType) as H.
      { destruct H as (nf & HA & HB).
        dependent destruction HA; dependent destruction HB; exists nf.
        split; econstructor > [|eassumption ..].
        all: eapply @WfRedTyPrcPreComp with (l := Large); tea; try boundary.
        all: eapply WfRedTyPrc.red; tea. }
      assert (r:= IHLower _ _ _ _ rab).
      exists (Nf r); exact (NfCorrect r).
    + intros * areNe.
      apply LR_U_R.
      eapply NeTm.Conv in areNe.
      2:{ eapply WfRedTy.correct. eassumption. }
      eapply LR_Ne; tea.
      1-2: econstructor > [reflexivity| constructor; eapply NeTm.Whne; tea; sym ; tea|..].
      1-2: refl.
      2: sym.
      all: boundary.
  - assert (h := NTyPrc.IdType lred rred (NfCorrect IHr1) (NfCorrect IHr2)).
    exists (tIdType s (Nf IHr1) (Nf IHr2)).
    + assumption.
    + intros ?? []%LR_IdType_R; destruct (NTyPrc.ToBig h); eexists (dummyNf _); split; constructor; tea.
      all: eapply wfTmConv; tea; sym; eapply WfRedTyPrc.correct; tea.
    + intros **; eapply LR_IdType_R; constructor; eapply wfTmConv > [boundary|].
      2: trans > [eapply (NTyPrc.Correct h)|].
      all: eapply WfRedTyPrc.correct; tea.
  - destruct (reify IHr _ _ Rlhs) as [nflhs dnlhs].
    destruct (reify IHr _ _ Rrhs) as [nfrhs dnrhs].
    assert (h := NTyPrc.Id lred rred (NfCorrect IHr) dnlhs dnrhs).
    exists (tId s (Nf IHr) nflhs nfrhs).
    + assumption.
    + intros ?? []%LR_Id_R; destruct (NTyPrc.ToBig h); eexists (dummyNf _); split; constructor; tea.
      all: eapply wfTmConv; tea; sym; eapply WfRedTyPrc.correct; tea.
    + intros **; eapply LR_Id_R; constructor; eapply wfTmConv > [boundary|].
      2: trans > [eapply (NTyPrc.Correct h)|].
      all: eapply WfRedTyPrc.correct; tea.
Qed.

Corollary LRToDnTy `(H : Γ ⊩⟨ l ⟩ A ≡ B # s) : ∑ Nf, Γ ⊢ A ⇓[Nf] B # s.
Proof.
  eexists; exact (NTyPrc.ToBig (NfCorrect (reifyReflect H))).
Qed.

Corollary LRToDecl `(H : Γ ⊩⟨ l ⟩ A ≡ B # s) : decl (Γ ⊢ A ≡ B # s).
Proof. eapply LRToDnTy in H; destruct H; boundary. Qed.

Corollary Reify `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) `( Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r) : ∑ Nf nf, Γ ⊢ a ⇓[ nf ] b ⦂ A ⇓[Nf] B # s.
Proof.
  eexists.
  unshelve (eapply reify; tea).
  eapply reifyReflect.
Qed.

Corollary LR_RToDecl `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) `(H : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r) :
  decl (Γ ⊢ a ≡ b ⦂ A # s).
Proof. eapply Reify in H; destruct H as (? & ? & ?); boundary. Qed.

Corollary Reflect `(r : Γ ⊩⟨ l ⟩ A ≡ B # s) `(Γ ⊢ a ~ne[ neu ] b ⦂ A # s) :
  Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ r.
Proof.
  eapply reifyReflect; eassumption.
Qed.

Corollary ReflectVar0 `(r : Γ ,, A0 # s ⊩⟨ l ⟩ A ≡ B # s)
  `(A = A0⟨↑⟩)
  : Γ,,A0 # s ⊩⟨ l ⟩ tRel 0 ≡ tRel 0 ⦂ A ≡ B # s ⫽ r.
Proof.
  eapply preReflectVar0; tea; apply reifyReflect.
Qed.

Corollary ReflectVar1 `(r : Γ ,, A1 # s1 ,, A0 # s0 ⊩⟨ l ⟩ A ≡ B # s1) `(A = A1⟨↑ >>r ↑⟩)
  : Γ,, A1 # s1 ,, A0 # s0 ⊩⟨ l ⟩ tRel 1 ≡ tRel 1 ⦂ _ ≡ B # s1 ⫽ r.
Proof.
  subst; assert (h := LRToDecl r).
  assert (h' : ⟦⊢ Γ ,, A1 # s1 ,, A0 # s0⟧) by boundary.
  inversion h' ; subst; inversion H1; subst.
  eapply Reflect; split; econstructor; eauto with typeclass_instances.
  all: rasimpl; ren; eauto using convTyRefl with typeclass_instances.
Qed.

Corollary ReflectVar2 `(r : Γ ,, A2 # s2 ,, A1 # s1 ,, A0 # s0 ⊩⟨ l ⟩ A ≡ B # s2) `(A = A2⟨↑ >>r ↑ >>r ↑⟩)
  : Γ,, A2 # s2 ,, A1 # s1 ,, A0 # s0 ⊩⟨ l ⟩ tRel 2 ≡ tRel 2 ⦂ _ ≡ B # s2 ⫽ r.
Proof.
  subst; assert (h := LRToDecl r).
  assert (h' : ⟦⊢ Γ ,, A2 # s2 ,, A1 # s1 ,, A0 # s0⟧) by boundary.
  inversion h' ; subst; inversion H1; subst; inversion H2; subst.
  eapply Reflect; split; econstructor; eauto with typeclass_instances.
  all: rasimpl; ren; eauto using convTyRefl with typeclass_instances.
Qed.


Section InstantiatePoly.
  Context {Γ}
  `(DomRed : ∀ `(decl (⊢ x)) `(wfρ : x ⊢wk x1 ⦂ Γ), LR l x sD Dom ⟨ x1 ⟩ Dom' ⟨ x1 ⟩)
  `(CodRed : ∀ `(x0 : decl (⊢ x)) `(wfρ : x ⊢wk x1 ⦂ Γ) (x2 x3 : tm), LR_R (DomRed x0 wfρ) x2 x3 -> LR l x s Cod [x2 .: rscomp x1 sid] Cod' [x3 .: rscomp x1 sid]).

Lemma instantiate_poly `(wf : decl (⊢ Δ)) `(wfρ : Δ ⊢wk ρ ⦂ Γ)
  : ∑ (R1 : LR l Δ sD Dom⟨ρ⟩ Dom'⟨ρ⟩), LR l (Δ ,, Dom⟨ρ⟩ # sD) s Cod⟨up_ren ρ⟩ Cod'⟨up_ren ρ⟩.
Proof.
  eassert _ as R1.
  { eapply (DomRed _ wf ρ _). }

  apply LRToDecl in R1 as DomConv.

  assert (decl (⊢ Δ ,, Dom⟨ρ⟩ # sD)) as extwf.
  { constructor > [assumption|]. eapply (@Props.boundaries ConvTy). eassumption. }

  eassert _ as R2.
  { eapply (CodRed _ extwf (↑ >>r ρ) _ (tRel 0) (tRel 0)).
    apply ReflectVar0; now rasimpl.  }
  split > [assumption|].
  rasimpl in R2.
  assumption.
Qed.

Lemma instantiate_poly_id `(wf : ⟦⊢ Γ⟧) : ∑ (R1 : LR l Γ sD Dom Dom'), LR l (Γ ,, Dom # sD) s Cod Cod'.
Proof.
  assert (h := instantiate_poly wf (ρ:=rid) _); destruct h as [h1 h2].
  rasimpl in h1; rasimpl in h2; now split.
Qed.

End InstantiatePoly.
