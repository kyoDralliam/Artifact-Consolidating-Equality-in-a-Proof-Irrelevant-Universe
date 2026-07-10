From MetaMLTT Require Import Prelude Syntax Renaming Weakening Paranoiac UnaryNormalization LogicalRelation Context.
From MetaMLTT.LogicalRelation Require Import ReifyReflect Irrelevance Telescope Transport Symmetry Transitivity Reduction.

Import UntypedNotations.
Import Props.Introductions.

Lemma IrrelRed
  `(r : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(irrelsort : s = sSProp)
  `(typel : decl (Γ ⊢ t ⦂ A # s))
  `(typer : decl (Γ ⊢ u ⦂ B # s))
  : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A ≡ B # s ⫽ r.
Proof.
  induction r in irrelsort, t, typel, u, typer |- * using LR_rect.
  all: Control.enter (fun () => lrrdecode None).
  all: apply WfRedTyPrc.correct in lred as lred'.
  all: apply WfRedTyPrc.correct in rred as rred'.
  all: eapply wfTmConv in typel > [|exact lred'].
  all: eapply wfTmConv in typer > [|exact rred'].
  1,2,3: constructor; assumption.
  1: destruct (notSProp irrelsort).
  1:{ apply NeTm.Correct, convTyEl, convTySym in areNeS.
      eapply wfTmConv in typer > [|exact areNeS].
      constructor; assumption. }
  1:{ ltac1:(noconf irrelsort). }
  1-2: constructor; assumption.
Qed.
