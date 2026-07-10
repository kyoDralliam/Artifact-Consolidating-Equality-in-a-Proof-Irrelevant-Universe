From MetaMLTT Require Import Prelude Syntax Renaming Paranoiac UnaryNormalization LogicalRelation Context Symmetry.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).

Import Props.Introductions.

(* Conclusion for l := Small is needed for LR_RredstableL *)
Theorem LRredstableL `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢ A' ↝* A)
  `(if l then decl (Γ ⊢ A' ≡ A ⦂ tU s # sType) else decl (Γ ⊢ A' ≡ A # s))
  : ∑ (rA'B : Γ ⊩⟨ l ⟩ A' ≡ B # s),
    forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A' ≡ B # s ⫽ rA'B
    ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  induction rAB using LR_rect.
  all: assert (lred' := WfRedTyPrcPreComp lred H H0).
  all: unshelve eexists
  > [(lrconstructor (); eassumption)|].
  all: split; intros r; Control.enter (fun () => lrrdecode (Some @r); lrrdecode None); eassumption.
Qed.

Theorem LRredstableR `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢ B' ↝* B)
  `(if l then decl (Γ ⊢ B' ≡ B ⦂ tU s # sType) else decl (Γ ⊢ B' ≡ B # s))
  : ∑ (rAB' : Γ ⊩⟨ l ⟩ A ≡ B' # s),
    forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B' # s ⫽ rAB'
    ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  unshelve eexists.
  - apply symmetry. eapply LRredstableL > [apply symmetry|..]; eassumption.
  - split; intros r; eapply symmetry, LRredstableL, symmetry in r; exact r.
Qed.

Theorem LRredTyPrcstableL `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢⟨l⟩ A' ↝* A # s)
  : ∑ (rA'B : Γ ⊩⟨ l ⟩ A' ≡ B # s),
    forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A' ≡ B # s ⫽ rA'B
    ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply LRredstableL > [eapply WfRedTyPrc.red; tea|].
  destruct l > [eapply WfRedTm.correct|eapply WfRedTy.correct]; tea.
Qed.

Theorem LRredTyPrcstableR `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢⟨l⟩ B' ↝* B # s)
  : ∑ (rAB' : Γ ⊩⟨ l ⟩ A ≡ B' # s),
    forall t u, Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B' # s ⫽ rAB'
    ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply LRredstableR > [eapply WfRedTyPrc.red; tea|].
  destruct l > [eapply WfRedTm.correct|eapply WfRedTy.correct]; tea.
Qed.

Theorem LR_RredstableL `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(rtu : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB)
  `(Γ ⊢ t' ↝* t)
  `(decl (Γ ⊢ t' ≡ t ⦂ A # s))
  : Γ ⊩⟨ l ⟩ t' ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  induction rAB using LR_rect.
  all: apply WfRedTyPrc.correct in lred as convty.
  all: eapply convTmConv in decl0 > [|eassumption].
  all: Control.enter (fun () => lrrdecode (Some @rtu); lrrdecode None).
  all: try (eapply LRredstableL; eassumption).
  all: destruct rtu > [..|try (econstructor; eauto with boundary; fail)].
  all: eapply WfRedTmPreComp in redl > [|eassumption ..].
  all: econstructor; eassumption.
Qed.

Theorem LR_RredstableR `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(rtu : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB)
  `(Γ ⊢ u' ↝* u)
  `(decl (Γ ⊢ u' ≡ u ⦂ B # s))
  : Γ ⊩⟨ l ⟩ t ≡ u' ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply symmetry in rtu.
  eapply LR_RredstableL in rtu > [|eassumption ..].
  apply symmetry in rtu. assumption.
Qed.

Theorem LR_Rredstable
  `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢ t ↝* t')
  `(Γ ⊢ u ↝* u')
  `(decl (Γ ⊢ t ≡ t' ⦂ A # s))
  `(decl (Γ ⊢ u ≡ u' ⦂ B # s))
  `(rtu' : Γ ⊩⟨ l ⟩ t' ≡ u' ⦂ A ≡ B # s ⫽ rAB)
  : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply LR_RredstableL.
  eapply LR_RredstableR.
  eassumption.
  eassumption.
  eassumption.
  eassumption.
  eassumption.
Qed.

Theorem LRantiredstableL `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢ A ↝* A')
  `(conv : if l then decl (Γ ⊢ A ≡ A' ⦂ tU s # sType) else decl (Γ ⊢ A ≡ A' # s))
  : ∑ (rA'B : Γ ⊩⟨ l ⟩ A' ≡ B # s), forall t u,
    Γ ⊩⟨ l ⟩ t ≡ u ⦂ A' ≡ B # s ⫽ rA'B
    ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  induction rAB using LR_rect.
  all: assert (lred' := WfRedTyPrcAntiComp lred H conv).
  all: unshelve eexists
  > [(lrconstructor (); eassumption)|].
  all: split; intros r; Control.enter (fun () => lrrdecode (Some @r); lrrdecode None); eassumption.
Qed.

Theorem LRantiredstableR `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢ B ↝* B')
  `(if l then decl (Γ ⊢ B ≡ B' ⦂ tU s # sType) else decl (Γ ⊢ B ≡ B' # s))
  : ∑ (rA'B : Γ ⊩⟨ l ⟩ A ≡ B' # s), forall t u,
    Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B' # s ⫽ rA'B ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  unshelve eexists.
  - apply symmetry. eapply LRantiredstableL > [apply symmetry|..]; eassumption.
  - split; intros r; eapply symmetry, LRantiredstableL, symmetry in r; exact r.
Qed.

Corollary LRantiredTyPrcstableL `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(red : Γ ⊢⟨l⟩ A ↝* A' # s)
  : ∑ (rA'B : Γ ⊩⟨ l ⟩ A' ≡ B # s), forall t u,
    Γ ⊩⟨ l ⟩ t ≡ u ⦂ A' ≡ B # s ⫽ rA'B
    ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply LRantiredstableL > [eapply WfRedTyPrc.red; tea|].
  destruct l > [eapply WfRedTm.correct|eapply WfRedTy.correct]; tea.
Qed.

Corollary LRantiredTyPrcstableR `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(red : Γ ⊢⟨l⟩ B ↝* B' # s)
  : ∑ (rA'B : Γ ⊩⟨ l ⟩ A ≡ B' # s), forall t u,
    Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B' # s ⫽ rA'B ⇔ Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply LRantiredstableR > [eapply WfRedTyPrc.red; tea|].
  destruct l > [eapply WfRedTm.correct|eapply WfRedTy.correct]; tea.
Qed.


Theorem LR_RantiredstableL `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(rtu :  Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB)
  `(Γ ⊢ t ↝* t')
  `(decl (Γ ⊢ t ≡ t' ⦂ A # s))
  :  Γ ⊩⟨ l ⟩ t' ≡ u ⦂ A ≡ B # s ⫽ rAB.
Proof.
  induction rAB using LR_rect.
  all: apply WfRedTyPrc.correct in lred as convty.
  all: eapply convTmConv in decl0 > [|eassumption].
  all: Control.enter (fun () => lrrdecode (Some @rtu); lrrdecode None).
  all: try (eapply LRantiredstableL; eassumption).
  all: destruct rtu > [..|try (constructor; eauto with boundary; fail)].
  all: eapply WfRedTmAntiComp in redl > [|eassumption ..].
  all: econstructor; eassumption.
Qed.

Theorem LR_RantiredstableR `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(rtu :  Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB)
  `(Γ ⊢ u ↝* u')
  `(decl (Γ ⊢ u ≡ u' ⦂ B # s))
  :  Γ ⊩⟨ l ⟩ t ≡ u' ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply symmetry in rtu.
  eapply LR_RantiredstableL in rtu > [|eassumption ..].
  apply symmetry in rtu. assumption.
Qed.

Theorem LR_Rantiredstable
  `(rAB : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(Γ ⊢ t ↝* t')
  `(Γ ⊢ u ↝* u')
  `(decl (Γ ⊢ t ≡ t' ⦂ A # s))
  `(decl (Γ ⊢ u ≡ u' ⦂ B # s))
  `(rtu :  Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ rAB)
  :  Γ ⊩⟨ l ⟩ t' ≡ u' ⦂ A ≡ B # s ⫽ rAB.
Proof.
  eapply LR_RantiredstableL.
  eapply LR_RantiredstableR.
  eassumption.
  eassumption.
  eassumption.
  eassumption.
  eassumption.
Qed.
