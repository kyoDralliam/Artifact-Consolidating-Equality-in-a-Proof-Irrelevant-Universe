From MetaMLTT Require Import Prelude Syntax Context Renaming Paranoiac UnaryNormalization LogicalRelation ReifyReflect Symmetry Reduction.

Abbreviation decl D := (Paranoiac.derivation D) (D in scope decl_j_scope).
Import Props.
Import Props.Introductions.
Import UntypedNotations.

Lemma ConvertPiReducesToDecl
  `(decl(Γ ⊢ x ⦂ tPi sDom Dom1 Cod1 # s))
  `(decl(Γ ⊢ Dom1 ≡ Dom2 # sDom))
  `(decl(Γ ,, Dom1 # sDom ⊢ Cod1 ≡ Cod2 # s))
  : `{decl (Γ ⊢ x ≡ ConvertPiReducesTo sDom s Dom1 Cod1 Dom2 Cod2 x ⦂
              tPi sDom Dom2 Cod2 # s)}.
Proof.
  assert(decl(Γ ⊢ Dom1 # sDom)).
  { eauto with boundary. }
  assert(decl(Γ ⊢ Dom2 # sDom)).
  { eauto with boundary. }
  assert(decl(Γ ,, Dom2 # sDom ⊢ Cod2 # s)).
  { dispatch⟦@chCtx⟧.
    eauto with boundary.
    eapply convctx_conv1.
    eauto with boundary.
  }
  assert(decl (⊢ Γ,, Dom2 # sDom)).
  { econstructor; eauto with boundary. }
  assert(Γ,, Dom2 # sDom ⊢ren ↑ ⦂ Γ).
  { eapply Renaming.wf_ren.rshift_wf. }
  assert(decl (⊢ Γ,, Dom2 # sDom,, Dom2 ⟨ ↑ ⟩ # sDom)).
  { econstructor; eauto with boundary.
    ren; tea.
  }
  assert(Γ,, Dom2 # sDom,, Dom2 ⟨ ↑ ⟩ # sDom ⊢ren up_ren ↑ ⦂ Γ,, Dom2 # sDom).
  { eapply Renaming.wf_ren.up_ren_wf.
    eapply Renaming.wf_ren.rshift_wf.
  }
  assert(decl (⊢ Γ,, Dom2 # sDom,, Dom1 ⟨ ↑ ⟩ # sDom)).
  { econstructor; eauto with boundary.
    ren; tea.
  }
  assert(Γ,, Dom2 # sDom,, Dom1 ⟨ ↑ ⟩ # sDom ⊢ren up_ren ↑ ⦂ Γ,, Dom1 # sDom).
  { eapply Renaming.wf_ren.up_ren_wf.
    eapply Renaming.wf_ren.rshift_wf.
  }
  assert(Γ,, Dom2 # sDom,, Dom2 ⟨ ↑ ⟩ # sDom ⊢ren ↑ >>r ↑ ⦂ Γ).
  { eapply Renaming.wf_ren.rcomp_wf.
    eapply Renaming.wf_ren.rshift_wf.
    eapply Renaming.wf_ren.rshift_wf.
  }
  assert(decl (⊢ Γ,, Dom2 # sDom,, Dom2 ⟨ ↑ ⟩ # sDom,, Dom1 ⟨ ↑ >>r ↑ ⟩ # sDom)).
  { econstructor; tea.
    ren; tea.
  }
  assert(Γ,, Dom2 # sDom,, Dom2 ⟨ ↑ ⟩ # sDom,, Dom1 ⟨ ↑ >>r ↑ ⟩ # sDom
           ⊢ren 0 .:r (↑ >>r ↑) >>r ↑ ⦂ Γ,, Dom1 # sDom).
  { eapply Renaming.wf_ren.rcons_wf.
    solve_inctx().
    eapply Renaming.wf_ren.rcomp_wf.
    eapply Renaming.wf_ren.rcomp_wf.
    eapply Renaming.wf_ren.rshift_wf.
    eapply Renaming.wf_ren.rshift_wf.
    eapply Renaming.wf_ren.rshift_wf.
  }

  unfold ConvertPiReducesTo.
  rasimpl.
  { eapply convTmEtaAlt; eauto with boundary.
    { eapply convTyRefl; eauto with boundary. }
    { eapply convTyRefl; eauto with boundary. }
    { eapply wfTmConv; eauto with boundary.
      eapply convTyPi; eauto with boundary.
    }
    { eapply wfTmLam; eauto with boundary.
      eapply wfTmConvert; eauto with boundary.
      { trans.
        eapply tyconv_conv_subst; tea.
        { eapply conv_subst_scons.
          { rasimpl. eapply convTmConvert.
            ren; eauto with boundary. sym; eassumption.
            eapply wfTmRel; eauto with boundary.
            solve_inctx ().
          }
          eapply conv_subst_refl.
          eapply wf_subst_ren; eauto with boundary.
        }
        { rasimpl.
          eapply convTyRefl; eauto with boundary.
        }
      }
      { eapply wfTmConv.
        { eapply wfTmApp; eauto with boundary.
          { eapply wfTmConv.
            ren; tea.
            rasimpl. eapply convTyRefl.
            eapply wfTyPi.
            ren; tea.
            ren; eauto with boundary.
          }
          eapply wfTmConvert; eauto with boundary.
          ren; tea. sym; eassumption.
          eapply wfTmRel; tea.
          solve_inctx ().
        }
        { rasimpl.
          eapply tyconv_conv_subst; tea.
          eapply convTyRefl; eauto with boundary.
          { eapply conv_subst_scons.
            { rasimpl. eapply convTmConvertCong.
              ren; eauto with boundary. sym; eassumption.
              eapply convTyRefl.
              ren; tea.
              eapply convTyRefl.
              ren; tea.
              eapply convTmRefl.
              eapply wfTmRel; eauto with boundary.
              solve_inctx ().
            }
            eapply conv_subst_refl.
            eapply wf_subst_ren; eauto with boundary.
          }
        }
      }
    }
    { sym; trans.
      { eapply convTmConv.
        { eapply convTmBeta.
          { fold rename; rasimpl.
            eapply wfTmConvert; eauto with boundary.
            { trans.
              eapply tyconv_conv_subst; tea.
              { eapply conv_subst_scons.
                { rasimpl. eapply convTmConvert.
                  ren; eauto with boundary. sym; eassumption.
                  eapply wfTmRel; eauto with boundary.
                  solve_inctx ().
                }
                eapply conv_subst_refl.
                eapply wf_subst_ren; eauto with boundary.
              }
              { rasimpl.
                eapply convTyRefl; eauto with boundary.
                ren; tea.
              }
            }
            { eapply wfTmConv.
              { eapply wfTmApp.
                { eapply wfTmConv.
                  ren; tea.
                  rasimpl. eapply convTyRefl.
                  eapply wfTyPi.
                  ren; tea.
                  ren; eauto with boundary.
                }
                eapply wfTmConvert; eauto with boundary.
                ren; tea. sym; eassumption.
                eapply wfTmRel; tea.
                solve_inctx ().
              }
              { rasimpl.
                eapply tyconv_conv_subst; tea.
                eapply convTyRefl; eauto with boundary.
                { eapply conv_subst_scons.
                  { rasimpl. eapply convTmConvertCong.
                    ren; eauto with boundary. sym; eassumption.
                    eapply convTyRefl.
                    ren; tea.
                    eapply convTyRefl.
                    ren; tea.
                    eapply convTmRefl.
                    eapply wfTmRel; eauto with boundary.
                    solve_inctx ().
                  }
                  eapply conv_subst_refl.
                  eapply wf_subst_ren; eauto with boundary.
                }
              }
            }
          }
          { eapply wfTmRel; eauto with boundary.
            solve_inctx ().
          }
        }
        { rasimpl.
          eapply convTyRefl; eauto with boundary.
        }
      }
      { fold rename; rasimpl.
        trans.
        { eapply convTmConvert.
          { trans.
            eapply tyconv_conv_subst; tea.
            { eapply conv_subst_scons.
              { rasimpl. eapply convTmConvert.
                ren; eauto with boundary. sym; eassumption.
                eapply wfTmRel; eauto with boundary.
                solve_inctx ().
              }
              eapply conv_subst_refl.
              eapply wf_subst_ren; eauto with boundary.
            }
            { rasimpl.
              eapply convTyRefl; eauto with boundary.
            }
          }
          { eapply wfTmConv.
            { eapply wfTmApp; eauto with boundary.
              { eapply wfTmConv.
                ren; eauto with boundary.
                rasimpl.
                eapply convTyRefl; eauto with boundary.
                eapply wfTyPi.
                ren; tea.
                ren; eauto with boundary.
              }
              { eapply wfTmConvert; eauto with boundary.
                ren; tea. sym; eassumption.
                eapply wfTmRel; eauto with boundary.
                solve_inctx ().
              }
            }
            { rasimpl. eapply convTyRefl; eauto with boundary.
              dispatch⟦@derivation_subst⟧; eauto with boundary.
              eapply wf_subst_cons.
              eapply wf_subst_ren; eauto with boundary.
              rasimpl.
              eapply wfTmConvert.
              ren; tea. sym; eassumption.
              eapply wfTmRel; eauto with boundary.
              solve_inctx().
            }
          }
        }
        { eapply convTmConv.
          { eapply convTmAppCong; eauto with boundary.
            ren; eauto with boundary.
            ren; eauto with boundary.
            { eapply convTmRefl; eauto with boundary.
              eapply wfTmConv; eauto with boundary.
              ren; eauto with boundary.
              rasimpl.
              eapply convTyRefl; eauto with boundary.
              eapply wfTyPi; eauto with boundary.
              ren; eauto with boundary.
              ren; eauto with boundary.
            }
            { eapply convTmConvert.
              ren; eauto with boundary. sym; eassumption.
              eapply wfTmRel; eauto with boundary.
              solve_inctx ().
            }
          }
          { rasimpl.
            trans.
            eapply tyconv_conv_subst; tea.
            { eapply conv_subst_scons.
              { rasimpl. eapply convTmConvert.
                ren; eauto with boundary. sym; eassumption.
                eapply wfTmRel; eauto with boundary.
                solve_inctx ().
              }
              eapply conv_subst_refl.
              eapply wf_subst_ren; eauto with boundary.
            }
            { rasimpl.
              eapply convTyRefl; eauto with boundary.
            }
          }
        }
      }
    }
  }
Qed.

Lemma ConvertPiReducesToDecl'
  `(decl(Γ ⊢ x ⦂ tPi sDom Dom1 Cod1 # s))
  `(decl(Γ ⊢ Dom1 ≡ Dom2 # sDom))
  `(decl(Γ ,, Dom1 # sDom ⊢ Cod1 ≡ Cod2 # s))
  : `{decl (Γ ⊢ ConvertPiReducesTo sDom s Dom1 Cod1 Dom2 Cod2 x ⦂
              tPi sDom Dom2 Cod2 # s)}.
Proof.
  pose (H := ConvertPiReducesToDecl decl0 decl1 decl2).
  sym in H.
  eauto with boundary.
Qed.

Lemma ConvRelAtNe
  `(H : RelAtNe Γ s A t u)
  `(convAB : ⟦Γ ⊢ A ≡ B ⦂ tU s # sType⟧)
  : `{RelAtNe Γ s B t u}.
Proof.
  assert (⟦Γ ⊢ A ≡ B # s⟧) > [ tmcstr; eauto|].
  destruct H.
  + destruct areNe as [areNeT areNeU].
    eapply AtNeNe.
    assumption.
    eapply Deep.rtmConv; eassumption.
    eapply Deep.rtmConv; eassumption.
    econstructor.
    eapply Deep.ConvNe; eassumption.
    eapply Deep.ConvNe; eassumption.
  + apply AtNeIrrel.
    assumption.
    eapply wfTmConv; eauto with boundary.
    eapply wfTmConv; eauto with boundary.
Qed.

Theorem LR_Simpl
  `(R : Γ ⊩⟨ l ⟩ A ≡ B # s)
  `(r : Γ ⊩⟨ l ⟩ a ≡ b ⦂ A ≡ B # s ⫽ R)
  `(a = a')
  `(b = b')
  : Γ ⊩⟨ l ⟩ a' ≡ b' ⦂ A ≡ B # s ⫽ R.
Proof.
  destruct H. destruct H0.
  assumption.
Qed.

Inductive whnfTy :=
| WhnfPi
| WhnfNat
| WhnfEmpty
| WhnfU
| WhnfIdType
| WhnfId
| WhnfNe.

Definition headTy (t : tm) : whnfTy :=
  match t with
  | tPi _ _ _ => WhnfPi
  | tNat => WhnfNat
  | tEmpty => WhnfEmpty
  | tU _ => WhnfU
  | tIdType _ _ _ => WhnfIdType
  | tId _ _ _ _ => WhnfId
  | _ => WhnfNe
  end.

Inductive SameWhnf : whnfTy -> context -> tm -> tm -> sort -> Type :=
| SameWhnfPi
    `(Γ ⊢ Dom1 ⇓[ NfDom ] Dom2 # sDom)
    `(Γ ,, Dom1 # sDom ⊢ Cod1 ⇓[ NfCod ] Cod2 # s)
  : `{SameWhnf WhnfPi Γ (tPi sDom Dom1 Cod1) (tPi sDom Dom2 Cod2) s}
| SameWhnfNat
  : `{SameWhnf WhnfNat Γ tNat tNat s}
| SameWhnfEmpty
  : `{SameWhnf WhnfEmpty Γ tEmpty tEmpty s}
| SameWhnfU
    `(s1 = s2)
  : `{SameWhnf WhnfU Γ (tU s1) (tU s2) sType}
| SameWhnfIdType {B1 B2}
    `(s1 = s2)
    `(Γ ⊢ A1 ⇓[ NfA ] A2 # s1)
    `(Γ ⊢ B1 ⇓[ NfB ] B2 # s1)
  : `{SameWhnf WhnfIdType Γ (tIdType s1 A1 B1) (tIdType s2 A2 B2) sSProp}
| SameWhnfId
    `(s1 = s2)
    `(Γ ⊢ A1 ⇓[ NfA ] A2 # s1)
    `(Γ ⊢ lhs1 ⇓[ nflhs ] lhs2 ⦂  A1 ⇓[ NfA ] A2 # s1)
    `(Γ ⊢ rhs1 ⇓[ nfrhs ] rhs2 ⦂  A1 ⇓[ NfA ] A2 # s1)
  : `{SameWhnf WhnfId Γ (tId s1 A1 lhs1 rhs1) (tId s2 A2 lhs2 rhs2) sSProp}
| SameWhnfNe
    `(Γ ⊢ A ~ne[ neu ] B ⦂ tU s # sType)
  : `{SameWhnf WhnfNe Γ A B s}
.

Derive Signature for SameWhnf.

Lemma WhnfLemma `(hA : nfty Γ A NfA s ⇓) `(hB : nfty Γ B NfA s ⇓)
  : (headTy A = headTy B) × SameWhnf (headTy A) Γ A B s.
Proof.
  dependent destruction hA; dependent destruction hB;
    try (dependent destruction hB; reflexivity);
    try (dependent destruction hA; reflexivity).
  - split > [reflexivity|].
    econstructor.
    econstructor; eassumption.
    econstructor.
    eassumption.
    eapply Deep.ChCtx in hB2.
    eassumption.
    eapply convctx_conv1.
    sym.
    eapply (Deep.toConv hA1); eassumption.
  - split > [reflexivity|].
    econstructor.
  - split > [reflexivity|].
    econstructor.
  - split > [reflexivity|].
    econstructor. reflexivity.
  - split > [reflexivity|].
    econstructor. reflexivity.
    econstructor; eassumption.
    econstructor; eassumption.
  - split > [reflexivity|].
    assert (h := Deep.Boundary hA1).
    assert (h' := Deep.Boundary hB1).
    cbn in h, h'.
    econstructor. reflexivity.
    econstructor; eassumption.
    econstructor; eassumption.
    econstructor; eassumption.
  - dependent destruction hA; dependent destruction hB; split > [reflexivity|econstructor].
    all: do 2 econstructor; eauto with boundary.
Qed.

Theorem helper :
  forall {Γ s l1 l2 A1 B1 A2 B2 Nf}
    (red1 : Γ ⊢⟨ l1 ⟩ A1 ↝* B1 # s)
    (red2 : Γ ⊢⟨ l2 ⟩ A2 ↝* B2 # s)
    (norm : Γ ⊢ A1 ⇓[ Nf ] A2 # s)
    (p : ((headTy B1 = headTy B2) × SameWhnf (headTy B1) Γ B1 B2 s) -> False),
    False.
Proof.
  intros.
  pose (norm' :=
          DnTyAntiStable
            (WfRedTyPrc.tobig red1)
            (WfRedTyPrc.tobig red2)
            norm).
  destruct norm' as [H1 H2].
  dependent destruction H1.
  dependent destruction H2.
  destruct (Deep.whNoRty H1_ (Deep.whNf (WfRedTyPrc.Whnf red1))).
  destruct (Deep.whNoRty H2_ (Deep.whNf (WfRedTyPrc.Whnf red2))).
  apply p.
  eapply WhnfLemma.
  exact H1_0.
  exact H2_0.
Qed.

Lemma convA_to_convB :
  forall {Γ s} {A1 B1 l1} (r1 : Γ ⊩⟨ l1 ⟩ A1 ≡ B1 # s),
  forall {A2 B2 l2} (r2 : Γ ⊩⟨ l2 ⟩ A2 ≡ B2 # s),
  forall (convA : decl (Γ ⊢ A1 ≡ A2 # s)),
    decl (Γ ⊢ B1 ≡ B2 # s).
Proof.
  intros.
  trans.
  sym; apply LRToDecl with (H := r1).
  trans.
  apply convA.
  apply LRToDecl with (H := r2).
Qed.

Lemma fromSameNf {Nf B1 B2}
  `(norm1 : Γ ⊢ A1 ⇓[ Nf ] A2 # s)
  `(norm2 : Γ ⊢ B1 ⇓[ Nf ] B2 # s)
  : Γ ⊢ A1 ⇓[ Nf ] B1 # s.
Proof.
  destruct norm1; destruct norm2; econstructor; eauto.
Qed.

Lemma headTyNe
  `(ne Γ A Ane (tU s) sType ⇓)
  : headTy A = WhnfNe.
Proof.
  dependent induction H;
  reflexivity.
Qed.

Definition SameWhnfReducesTo
  `(H : SameWhnf w Γ A B s)
  (x : tm)
  : tm.
Proof.
  destruct w.
  - dependent destruction H; try discriminate.
    exact (ConvertPiReducesTo sDom s Dom1 Cod1 Dom2 Cod2 x).
  - exact x.
  - exact x.
  - exact x.
  - exact x.
  - exact x.
  - exact x.
Defined.

Lemma SameWhnfReducesToNe
  `(H : SameWhnf w Γ A B s) t
  : w = WhnfNe -> SameWhnfReducesTo H t = t.
Proof.
  intros p. dependent destruction p.
  reflexivity.
Qed.

Lemma SameWhnfReducesToPi
  `(H : SameWhnf w Γ (tPi sDom Dom1 Cod1) (tPi sDom Dom2 Cod2) s) t
  `(w = WhnfPi)
  : SameWhnfReducesTo H t = ConvertPiReducesTo sDom s Dom1 Cod1 Dom2 Cod2 t.
Proof.
  dependent destruction H; intros; try discriminate.
  reflexivity.
Qed.

Lemma SameWhnfConvertRed
  `(lred : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  `(rred : Γ ⊢⟨ l' ⟩ B ↝* B' # s)
  `(pw : w = headTy A')
  `(H : SameWhnf w Γ A' B' s)
  `(nftyA : nty Γ A NfA s ⇓)
  `(nftyB : nty Γ B NfA s ⇓)
  : forall x, `{Γ ⊢ tConvert s A B x ↝* SameWhnfReducesTo H x}.
Proof.
  intros.
  trans.
  eapply (redsConvertCong' nftyA nftyB eq_refl (WfRedTyPrc.tobig lred) (WfRedTyPrc.tobig rred)).
  dependent destruction H.
  - intros.
    eapply Deep.RedStep.
    eapply Deep.ConvertRedPi.
    { eapply Deep.nftyToNty.
      eapply Deep.ntyToNfty.
      exact (WfRedTyPrc.tobig lred).
      eassumption.
    }
    { eapply Deep.nftyToNty.
      eapply Deep.ntyToNfty.
      exact (WfRedTyPrc.tobig rred).
      eassumption.
    }
    reflexivity.
  - intros.
    eapply Deep.RedStep.
    eapply Deep.ConvertRedNat.
    reflexivity.
  - intros.
    eapply Deep.RedStep.
    eapply Deep.ConvertRedEmpty.
    reflexivity.
  - intros; subst.
    eapply Deep.RedStep > [eapply Deep.ConvertRedU| reflexivity].
  - intros; subst; eapply Deep.RedStep > [eapply Deep.ConvertRedIdType|reflexivity].
    all: eapply Deep.nftyToNty; eapply Deep.ntyToNfty > [eapply WfRedTyPrc.tobig|]; tea.
  - intros; subst; eapply Deep.RedStep > [eapply Deep.ConvertRedId|reflexivity].
    all: eapply Deep.nftyToNty; eapply Deep.ntyToNfty > [eapply WfRedTyPrc.tobig|]; tea.
  - intros.
    eapply Deep.RedStep.
    destruct H as [H1 H2].
    eapply Deep.ConvertRedNe; eauto.
    exact (Deep.Whnf H1).
    exact (Deep.Whnf H2).
    reflexivity.
Qed.

Lemma SameWhnfConvertDecl
  `(lred : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  `(rred : Γ ⊢⟨ l' ⟩ B ↝* B' # s)
  `(pw : w = headTy A')
  `(H : SameWhnf w Γ A' B' s)
  `(nftyA : nty Γ A NfA s ⇓)
  `(nftyB : nty Γ B NfA s ⇓)
  `(decl (Γ ⊢ x ⦂ A # s))
  : `{decl (Γ ⊢ tConvert s A B x ≡ SameWhnfReducesTo H x ⦂ B # s)}.
Proof.
  apply WfRedTyPrc.tobig in lred.
  apply WfRedTyPrc.tobig in rred.
  pose (convA := Deep.Correct lred); cbn in convA.
  pose (convB := Deep.Correct rred); cbn in convB.
  pose (convAB := Deep.toConv nftyA _ nftyB).
  dependent destruction H.
  - destruct H as [normDom1 normDom2].
    destruct H0 as [normCod1 normCod2].
    trans.
    eapply convTmConvert; eauto with boundary.
    cbn.
    eapply convTmConv.
    eapply ConvertPiReducesToDecl; eauto with typing boundary.
    eapply wfTmConv; tea.
    exact (Deep.toConv normDom1 _ normDom2).
    exact (Deep.toConv normCod1 _ normCod2).
    sym; tea.
  - tmcstr; tea.
  - tmcstr; tea.
  - tmcstr; tea.
  - tmcstr; tea.
  - tmcstr; tea.
  - tmcstr; tea.
Qed.

Lemma SameWhnfConvertRed2
  `(lred : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  `(rred : Γ ⊢⟨ l' ⟩ B ↝* B' # s)
  `(nftyA : nty Γ A NfA s ⇓)
  `(nftyB : nty Γ B NfA s ⇓)
  : ∑ (H : SameWhnf (headTy A') Γ A' B' s), forall x, `{Γ ⊢ tConvert s A B x ↝* SameWhnfReducesTo H x}.
Proof.
  eexists.
  eapply SameWhnfConvertRed; eauto.
  Unshelve.
  eapply WhnfLemma.
  eapply Deep.ntyToNfty.
  exact (WfRedTyPrc.tobig lred).
  eassumption.
  eapply Deep.ntyToNfty.
  exact (WfRedTyPrc.tobig rred).
  eassumption.
Qed.


Lemma SameWhnfConvertDecl2
  `(lred : Γ ⊢⟨ l ⟩ A ↝* A' # s)
  `(rred : Γ ⊢⟨ l' ⟩ B ↝* B' # s)
  `(nftyA : nty Γ A NfA s ⇓)
  `(nftyB : nty Γ B NfA s ⇓)
  `(H : SameWhnf (headTy A') Γ A' B' s)
  `(decl (Γ ⊢ x ⦂ A # s))
  : `{decl (Γ ⊢ tConvert s A B x ≡ SameWhnfReducesTo H x ⦂ B # s)}.
Proof.
  eapply SameWhnfConvertDecl; eauto.
Qed.

Definition convert_type
  {Γ s1} {A1 B1 l1} (r1 : Γ ⊩⟨ l1 ⟩ A1 ≡ B1 # s1)
  {s2 A2 B2 l2} (r2 : Γ ⊩⟨ l2 ⟩ A2 ≡ B2 # s2)
  t u
  : Type :=
  (Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # s1 ⫽ r1
   ->
    Γ ⊩⟨ l2 ⟩ tConvert s1 A1 A2 t
       ≡ tConvert s1 B1 B2 u ⦂ A2 ≡ B2 # s2 ⫽ r2)
    ×
    (Γ ⊩⟨ l2 ⟩ t ≡ u ⦂ A2 ≡ B2 # s2 ⫽ r2
     ->
       Γ ⊩⟨ l1 ⟩ tConvert s2 A2 A1 t ≡ tConvert s2 B2 B1 u ⦂ A1 ≡ B1 # s1 ⫽ r1).

Lemma swap_convert {B1 B2}
  `(r1 : Γ ⊩⟨ l1 ⟩ A1 ≡ B1 # s1)
  `(r2 : Γ ⊩⟨ l2 ⟩ A2 ≡ B2 # s2)
  t u
  : convert_type r1 r2 t u -> convert_type r2 r1 t u.
Proof.
  intros [H1 H2]; split; eauto.
Qed.

Theorem convert_off_diagonal :
  forall {Γ s} {A1 B1 l1} (r1 : Γ ⊩⟨ l1 ⟩ A1 ≡ B1 # s),
  forall {A2 B2 l2} (r2 : Γ ⊩⟨ l2 ⟩ A2 ≡ B2 # s),
  forall (convA : decl (Γ ⊢ A1 ≡ A2 # s))
    `(normA1 : nty Γ A1 Nf1 s ⇓)
    `(normB1 : nty Γ B1 Nf1 s ⇓)
    `(normA2 : nty Γ A2 Nf2 s ⇓)
    `(normB2 : nty Γ B2 Nf2 s ⇓)
    `(neqNf : Nf1 <> Nf2),
    forall t u, convert_type r1 r2 t u.
Proof.
  intros.
  pose (conv1 := LRToDecl r1).
  pose (conv2 := LRToDecl r2).
  pose (convB := convA_to_convB r1 r2 convA).
  split; intros tu;
    destruct (Reify _ tu) as [NfT [nft [normt normu]]];
    eapply Reflect.
  - econstructor; eapply Deep.ConvertNe; eauto.
    + rewrite (Deep.Det normA1 _ (Deep.Boundary normt)); exact normt.
    + refl; sym; eauto with boundary.
    + rewrite (Deep.Det normB1 _ (Deep.Boundary normu)); exact normu.
  - econstructor; eapply Deep.ConvertNe; eauto.
    + sym; eauto with boundary.
    + rewrite (Deep.Det normA2 _ (Deep.Boundary normt)); exact normt.
    + refl; eauto with boundary.
    + sym; eauto with boundary.
    + rewrite (Deep.Det normB2 _ (Deep.Boundary normu)); exact normu.
Qed.

Theorem convert_Empty {A1 B1 A2 B2 Nf}
  `(normA1 : nty Γ A1 Nf s ⇓)
  `(normA2 : nty Γ A2 Nf s ⇓)
  `(normB1 : nty Γ B1 Nf s ⇓)
  `(normB2 : nty Γ B2 Nf s ⇓)
  `(H : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ LR_Empty l1 redA1 redB1)
  : `{Γ ⊩⟨ l2 ⟩ tConvert s A1 A2 t ≡
        tConvert s B1 B2 u ⦂ A2 ≡ B2 # s ⫽ LR_Empty l2 redA2 redB2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_Empty_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).
  apply LR_Empty_R.
  assumption.
Qed.


Theorem convert_Nat {A1 B1 A2 B2 Nf}
  `(normA1 : nty Γ A1 Nf s ⇓)
  `(normA2 : nty Γ A2 Nf s ⇓)
  `(normB1 : nty Γ B1 Nf s ⇓)
  `(normB2 : nty Γ B2 Nf s ⇓)
  `(H : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ LR_Nat l1 redA1 redB1)
  : `{Γ ⊩⟨ l2 ⟩ tConvert s A1 A2 t ≡
        tConvert s B1 B2 u ⦂ A2 ≡ B2 # s ⫽ LR_Nat l2 redA2 redB2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_Nat_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).
  apply LR_Nat_R.
  assumption.
Qed.

Theorem convert_Pi {A1 B1 A2 B2 Nf}
  `(normA1 : nty Γ A1 Nf s ⇓)
  `(normA2 : nty Γ A2 Nf s ⇓)
  `(normB1 : nty Γ B1 Nf s ⇓)
  `(normB2 : nty Γ B2 Nf s ⇓)
  `(normDomA1 : nty Γ DomA1 NfDom sD ⇓)
  `(normDomA2 : nty Γ DomA2 NfDom sD ⇓)
  `(normDomB1 : nty Γ DomB1 NfDom sD ⇓)
  `(normDomB2 : nty Γ DomB2 NfDom sD ⇓)
  `(normCodA1 : nty (Γ,, DomA1 # sD) CodA1 NfCod s ⇓)
  `(normCodA2 : nty (Γ,, DomA1 # sD) CodA2 NfCod s ⇓)
  `(normCodB1 : nty (Γ,, DomA1 # sD) CodB1 NfCod s ⇓)
  `(normCodB2 : nty (Γ,, DomA1 # sD) CodB2 NfCod s ⇓)
  `(DomRed1 : ∀ Δ (wf : decl (⊢ Δ)) ρ (wfρ : Weakening.wf_wk Δ ρ Γ),
      Δ ⊩⟨ l1 ⟩ DomA1 ⟨ ρ ⟩ ≡ DomB1 ⟨ ρ ⟩ # sD)
  `(CodRed1 : ∀ Δ (wf : decl (⊢ Δ)) (ρ : nat -> nat) wfρ (a a' : tm),
      Δ ⊩⟨ l1 ⟩ a ≡ a' ⦂ DomA1 ⟨ ρ ⟩ ≡ DomB1 ⟨ ρ ⟩ # sD ⫽ DomRed1 Δ wf ρ wfρ ->
      Δ ⊩⟨ l1 ⟩ CodA1 [a .:s ρ] ≡ CodB1 [a' .:s ρ] # s)
  `(DomRed2 : ∀ Δ (wf : decl (⊢ Δ)) ρ (wfρ : Weakening.wf_wk Δ ρ Γ),
      Δ ⊩⟨ l2 ⟩ DomA2 ⟨ ρ ⟩ ≡ DomB2 ⟨ ρ ⟩ # sD)
  `(CodRed2 : ∀ Δ (wf : decl (⊢ Δ)) (ρ : nat -> nat) wfρ (a a' : tm),
      Δ ⊩⟨ l2 ⟩ a ≡ a' ⦂ DomA2 ⟨ ρ ⟩ ≡ DomB2 ⟨ ρ ⟩ # sD ⫽ DomRed2 Δ wf ρ wfρ ->
      Δ ⊩⟨ l2 ⟩ CodA2 [a .:s ρ] ≡ CodB2 [a' .:s ρ] # s)

  `(IH_Dom :
    ∀ (Δ : context) (wf : decl (⊢ Δ)) (ρ : nat -> nat) (wfρ : Weakening.wf_wk Δ ρ Γ),
    ∀ t u : tm, convert_type (DomRed1 Δ wf ρ wfρ) (DomRed2 Δ wf ρ wfρ) t u)
  `(IH_Cod :
    ∀ (Δ : context) (wf : decl (⊢ Δ)) (ρ : nat -> nat) (wfρ : Weakening.wf_wk Δ ρ Γ),
    forall (a a' : tm) (raa' : Δ ⊩⟨ l1 ⟩ a ≡ a' ⦂ DomA1 ⟨ ρ ⟩ ≡ DomB1 ⟨ ρ ⟩ # sD ⫽ DomRed1 Δ wf ρ wfρ),
    forall (converta converta' : tm) (convert_raa' : Δ ⊩⟨ l2 ⟩ converta ≡ converta' ⦂ DomA2 ⟨ ρ ⟩ ≡ DomB2 ⟨ ρ ⟩ # sD ⫽ DomRed2 Δ wf ρ wfρ),
      decl (Δ ⊢ a ≡ converta ⦂ DomA1⟨ρ⟩ # sD) ->
    ∀ t u : tm, convert_type (CodRed1 Δ wf ρ wfρ a a' raa') (CodRed2 Δ wf ρ wfρ converta converta' convert_raa') t u)

  `(H : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ LR_Pi l1 notSProp redA1 redB1 DomRed1 CodRed1)
  : `{Γ ⊩⟨ l2 ⟩ tConvert s A1 A2 t ≡
        tConvert s B1 B2 u ⦂ A2 ≡ B2 # s ⫽ LR_Pi l2 notSProp redA2 redB2 DomRed2 CodRed2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_Pi_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).
  rewrite SameWhnfReducesToPi.
  rewrite SameWhnfReducesToPi.

  destruct H; apply LR_Pi_R.
  - eapply AtPiApp.
    exact relsort.
    ** econstructor.
       econstructor.
       econstructor.
       eapply convTmRefl.
       eapply ConvertPiReducesToDecl';
         eauto with typing boundary.
       exact (Deep.toConv normDomA1 _ normDomA2).
       exact (Deep.toConv normCodA1 _ normCodA2).
    ** econstructor.
       econstructor.
       econstructor.
       eapply convTmRefl.
       eapply ConvertPiReducesToDecl';
         eauto with typing boundary.
       exact (Deep.toConv normDomB1 _ normDomB2).
       dispatch⟦@chCtx⟧.
       exact (Deep.toConv normCodB1 _ normCodB2).
       eapply convctx_conv1.
       exact (Deep.toConv normDomA1 _ normDomB1).
    ** intros Δ wf ρ wfρ a a' raa'.

       destruct (Reify _ raa') as [NfA' [nfa [norma norma']]].

       assert (Δ ⊢ren ρ ⦂ Γ).
       { eapply Weakening.ren_; tea. }
       assert (decl (⊢ Δ,, DomA1 ⟨ ρ ⟩ # sD)).
       { econstructor; tea.
         ren; eauto with boundary.
       }
       assert (decl (⊢ Δ,, DomB1 ⟨ ρ ⟩ # sD)).
       { econstructor; tea.
         ren; eauto with boundary.
       }
       assert (Δ,, DomA1 ⟨ ρ ⟩ # sD ⊢ren 0 .:r ↑ >>r ρ ⦂ Γ,, DomA1 # sD).
       { eapply Renaming.wf_ren.rcons_wf.
         solve_inctx ().
         eapply Renaming.wf_ren.rcomp_wf.
         eapply Renaming.wf_ren.rshift_wf.
         eassumption.
       }
       assert (Δ,, DomB1 ⟨ ρ ⟩ # sD ⊢ren ↑ >>r ρ ⦂ Γ).
       { eapply Renaming.wf_ren.rcomp_wf.
         eapply Renaming.wf_ren.rshift_wf.
         eassumption.
       }
       assert (Δ ⊩⟨ l1 ⟩ tConvert sD DomA2 ⟨ ρ ⟩ DomA1 ⟨ ρ ⟩ a
                 ≡ tConvert sD DomB2 ⟨ ρ ⟩ DomB1 ⟨ ρ ⟩ a'
                 ⦂ DomA1 ⟨ ρ ⟩ ≡ DomB1 ⟨ ρ ⟩ # sD
                 ⫽ DomRed1 Δ wf ρ wfρ) as convert_raa'.
       { eapply IH_Dom; eassumption. }
       assert(Δ,, DomA1 ⟨ ρ ⟩ # sD ⊢ren ↑ >>r ρ ⦂ Γ).
       { eapply Renaming.wf_ren.rcomp_wf.
         eapply Renaming.wf_ren.rshift_wf.
         tea.
       }

       destruct (Reify _ convert_raa') as [NfA'' [nfca [normca normca']]].

       specialize (IH_Cod Δ wf ρ wfρ _ _ convert_raa' _ _ raa').
       specialize (do_app Δ wf ρ wfρ _ _ convert_raa').

       eapply LR_Rredstable.
       { eapply Deep.RedStep.
         eapply Deep.Beta.
         eapply Deep.RedNoStep.
       }
       { eapply Deep.RedStep.
         eapply Deep.Beta.
         eapply Deep.RedNoStep.
       }
       all: fold rename.

       { rasimpl; cbn.
         trans.
         eapply convTmConv.
         eapply convTmBeta; eauto with boundary.
         dispatch⟦@chCtx⟧.
         2: eapply convctx_conv1; ren; tea;
           exact (Deep.toConv normDomA1 _ normDomA2).
         rasimpl.
         eapply wfTmConvert; eauto with boundary.
         trans.
         eapply tyconv_conv_subst; tea.
         eapply convTyRefl; eauto with boundary.
         eapply conv_subst_scons.
         rasimpl.
         eapply convTmConvert.
         ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
         eapply wfTmConv.
         eapply wfTmRel; eauto with boundary.
         econstructor.
         rasimpl; ren; tea.
         exact (Deep.toConv normDomA1 _ normDomA2).
         eapply conv_subst_refl.
         eapply wf_subst_ren; eauto with boundary.
         rasimpl.
         ren; tea. exact (Deep.toConv normCodA1 _ normCodA2).
         eapply wfTmConv.
         eapply wfTmApp; eauto with boundary.
         eapply wfTmConv.
         ren; tea. exact (Deep.Correct normt).
         trans.
         ren > [exact (Deep.Correct (WfRedTyPrc.tobig redA1))| |]; tea.
         rasimpl; eapply convTyRefl; eauto with boundary.
         eapply wfTyPi; eauto with boundary.
         ren; eauto with boundary.
         ren; eauto with boundary.
         econstructor; tea.
         ren; tea; eauto with boundary.
         { eapply Renaming.wf_ren.rcons_wf.
           solve_inctx ().
           eapply Renaming.wf_ren.rcomp_wf.
           eapply Renaming.wf_ren.rcomp_wf.
           eapply Renaming.wf_ren.rshift_wf.
           eapply Renaming.wf_ren.rshift_wf.
           eassumption.
         }
         eapply wfTmConvert; eauto with boundary.
         ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
         eapply wfTmConv.
         eapply wfTmRel; eauto with boundary.
         econstructor.
         rasimpl; ren; tea.
         exact (Deep.toConv normDomA1 _ normDomA2).
         rasimpl; eapply convTyRefl; eauto with boundary.
         {
           dispatch⟦@derivation_subst⟧; eauto with boundary.
           eapply wf_subst_cons.
           eapply wf_subst_ren; eauto with boundary.
           rasimpl.
           eapply wfTmConvert.
           ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
           eapply wfTmConv.
           eapply wfTmRel; eauto with boundary.
           econstructor.
           rasimpl; ren; tea.
           exact (Deep.toConv normDomA1 _ normDomA2).
         }
         rasimpl; eapply convTyRefl; eauto with boundary.
         { dispatch⟦@derivation_subst⟧; eauto with boundary.
           eapply wf_subst_cons.
           eapply wf_subst_ren; eauto with boundary.
           eapply wfTmConv.
           exact (Deep.Correct norma).
           rasimpl; ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
         }
         rasimpl; eapply convTmRefl.
         eapply wfTmConvert.
         {
           eapply tyconv_conv_subst; tea.
           exact (Deep.toConv normCodA1 _ normCodA2).
           eapply conv_subst_scons.
           rasimpl.
           eapply convTmConvert.
           ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
           exact (Deep.Correct norma).
           eapply conv_subst_refl.
           eapply wf_subst_ren; eauto with boundary.
         }
         eapply wfTmConv.
         eapply wfTmApp; eauto with boundary.
         eapply wfTmConv.
         ren; tea. exact (Deep.Correct normt).
         trans.
         ren > [exact (Deep.Correct (WfRedTyPrc.tobig redA1))| |]; tea.
         rasimpl; eapply convTyRefl; eauto with boundary.
         eapply wfTyPi; eauto with boundary.
         ren; eauto with boundary.
         rasimpl; eapply convTyRefl; eauto with boundary.
         { dispatch⟦@derivation_subst⟧; eauto with boundary.
           eapply wf_subst_cons.
           eapply wf_subst_ren; eauto with boundary.
           eapply wfTmConv.
           eapply wfTmConvert.
           ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
           eapply wfTmConv.
           exact (Deep.Correct norma).
           eapply convTyRefl.
           ren; tea; eauto with boundary.
           rasimpl; eapply convTyRefl.
           ren; tea; eauto with boundary.
         }
       }
       { rasimpl; cbn.
         trans.
         eapply convTmConv.
         eapply convTmBeta; eauto with boundary.
         dispatch⟦@chCtx⟧.
         2: { eapply convctx_conv1; ren; tea.
              exact (Deep.toConv normDomA1 _ normDomB2). }
         rasimpl.
         eapply wfTmConvert; eauto with boundary.
         trans.
         eapply tyconv_conv_subst; tea.
         eapply convTyRefl; eauto with boundary.
         eapply conv_subst_scons.
         rasimpl.
         eapply convTmConv.
         eapply convTmConvert.
         ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
         eapply wfTmConv.
         eapply wfTmRel; eauto with boundary.
         econstructor.
         rasimpl; ren; tea.
         exact (Deep.toConv normDomA1 _ normDomB2).
         ren; tea. exact (Deep.toConv normDomB1 _ normDomA1).
         eapply conv_subst_refl.
         eapply wf_subst_ren; eauto with boundary.
         rasimpl.
         ren; tea. exact (Deep.toConv normCodB1 _ normCodB2).
         eapply wfTmConv.
         eapply wfTmApp; eauto with boundary.
         eapply wfTmConv.
         ren; tea. exact (Deep.Correct normu).
         trans.
         ren > [exact (Deep.Correct (WfRedTyPrc.tobig redB1))| |]; tea.
         rasimpl; eapply convTyRefl; eauto with boundary.
         eapply wfTyPi; eauto with boundary.
         ren; eauto with boundary.
         dispatch⟦@chCtx⟧.
         2: { eapply convctx_conv1; ren; tea.
              exact (Deep.toConv normDomA1 _ normDomB1). }
         ren; eauto with boundary.
         econstructor; tea.
         ren; eauto with boundary.
         { eapply Renaming.wf_ren.rcons_wf.
           solve_inctx ().
           eapply Renaming.wf_ren.rcomp_wf.
           eapply Renaming.wf_ren.rcomp_wf.
           eapply Renaming.wf_ren.rshift_wf.
           eapply Renaming.wf_ren.rshift_wf.
           eassumption.
         }
         eapply wfTmConvert; eauto with boundary.
         ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
         eapply wfTmConv.
         eapply wfTmRel; eauto with boundary.
         econstructor.
         rasimpl; ren; tea.
         exact (Deep.toConv normDomA1 _ normDomB2).
         rasimpl; eapply convTyRefl; eauto with boundary.
         {
           dispatch⟦@derivation_subst⟧; eauto with boundary.
           eapply wf_subst_cons.
           eapply wf_subst_ren; eauto with boundary.
           rasimpl.
           eapply wfTmConv.
           eapply wfTmConvert.
           ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
           eapply wfTmConv.
           eapply wfTmRel; eauto with boundary.
           econstructor.
           rasimpl; ren; tea.
           exact (Deep.toConv normDomA1 _ normDomB2).
           ren; tea.
           exact (Deep.toConv normDomB1 _ normDomA1).
         }
         rasimpl; eapply convTyRefl; eauto with boundary.
         { dispatch⟦@derivation_subst⟧; eauto with boundary.
           eapply wf_subst_cons.
           eapply wf_subst_ren; eauto with boundary.
           eapply wfTmConv.
           exact (Deep.Correct norma').
           rasimpl; ren; tea. exact (Deep.toConv normDomB2 _ normDomA1).
         }
         rasimpl; eapply convTmRefl.
         eapply wfTmConvert.
         {
           eapply tyconv_conv_subst; tea.
           exact (Deep.toConv normCodB1 _ normCodB2).
           eapply conv_subst_scons.
           rasimpl.
           eapply convTmConv.
           eapply convTmConvert.
           ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
           exact (Deep.Correct norma').
           ren; tea. exact (Deep.toConv normDomB1 _ normDomA1).
           eapply conv_subst_refl.
           eapply wf_subst_ren; eauto with boundary.
         }
         eapply wfTmConv.
         eapply wfTmApp; eauto with boundary.
         eapply wfTmConv.
         ren; tea. exact (Deep.Correct normu).
         trans.
         ren > [exact (Deep.Correct (WfRedTyPrc.tobig redB1))| |]; tea.
         rasimpl; eapply convTyRefl; eauto with boundary.
         eapply wfTyPi; eauto with boundary.
         dispatch⟦@chCtx⟧.
         2: { eapply convctx_conv1; ren; tea.
              exact (Deep.toConv normDomA1 _ normDomB1). }
         ren; eauto with boundary.
         rasimpl; eapply convTyRefl; eauto with boundary.
         { dispatch⟦@derivation_subst⟧; eauto with boundary.
           eapply wf_subst_cons.
           eapply wf_subst_ren; eauto with boundary.
           eapply wfTmConv.
           eapply wfTmConvert.
           ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
           eapply wfTmConv.
           exact (Deep.Correct norma').
           eapply convTyRefl.
           ren; tea; eauto with boundary.
           rasimpl; ren; tea. exact (Deep.toConv normDomB1 _ normDomA1).
         }
       }

       eapply LR_Simpl.
       2-3: rasimpl; reflexivity.
       eapply IH_Cod.

       {
         eapply convTmConv.
         eapply convTmConvert.
         ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
         exact (Deep.Correct norma).
         ren; tea. eapply convTyRefl; eauto with boundary.
       }

       eapply LR_Rredstable.
       { eapply redsAppCong.
         eapply WfRedTm.red.
         exact (Deep.Wk redl wf wfρ).
       }
       { eapply redsAppCong.
         eapply WfRedTm.red.
         exact (Deep.Wk redr wf wfρ).
       }
       { eapply convTmConv.
         eapply convTmAppCong.
         ren; tea. eapply convTyRefl; eauto with typing boundary.
         ren; tea. eapply convTyRefl; eauto with typing boundary.
         eapply convTmConv.
         ren; tea. exact (Deep.Correct redl).
         rasimpl; eapply convTyRefl.
         eapply wfTyPi.
         ren; tea; eauto with typing boundary.
         ren; tea; eauto with typing boundary.
         eapply convTmRefl.
         eapply wfTmConvert.
         ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
         exact (Deep.Correct norma).
         rasimpl; eapply convTyRefl.
         dispatch⟦@derivation_subst⟧; eauto with boundary.
         eapply wf_subst_cons.
         eapply wf_subst_ren; eauto with boundary.
         rasimpl.
         eapply wfTmConvert.
         ren; tea. exact (Deep.toConv normDomA2 _ normDomA1).
         exact (Deep.Correct norma).
       }
       { assert (decl (⊢ Δ,, DomB1 ⟨ ρ ⟩ # sD)).
         { econstructor; eauto with boundary. }
         eapply convTmConv.
         eapply convTmAppCong.
         ren; tea. eapply convTyRefl; eauto with typing boundary.
         dispatch⟦@chCtx⟧.
         2: eapply convctx_conv1;
         ren; tea; exact (Deep.toConv normDomA1 _ normDomB1).
         eapply convTyRefl; eauto with typing boundary.
         ren; tea. exact (Deep.Correct normCodB1).
         eapply convTmConv.
         ren; tea. exact (Deep.Correct redr).
         rasimpl.
         eapply convTyRefl.
         eapply wfTyPi.
         ren; tea; eauto with typing boundary.
         dispatch⟦@chCtx⟧.
         2: eapply convctx_conv1;
         ren; tea; exact (Deep.toConv normDomA1 _ normDomB1).
         ren; tea; eauto with typing boundary.
         eapply convTmRefl.
         eapply wfTmConvert.
         ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
         exact (Deep.Correct norma').
         rasimpl.
         eapply convTyRefl.
         dispatch⟦@derivation_subst⟧; eauto with boundary.
         eapply wf_subst_cons.
         eapply wf_subst_ren; eauto with boundary.
         rasimpl.
         eapply wfTmConv.
         eapply wfTmConvert.
         ren; tea. exact (Deep.toConv normDomB2 _ normDomB1).
         exact (Deep.Correct norma').
         ren; tea. exact (Deep.toConv normDomB1 _ normDomA1).
       }
       exact do_app.

  - reflexivity.
  - reflexivity.
Qed.

Theorem convert_Ne {A1 B1 A2 B2 Nf}
  `(redA1 : Γ ⊢⟨ l1 ⟩ A1 ↝* Ane1 # s)
  `(redA2 : Γ ⊢⟨ l2 ⟩ A2 ↝* Ane2 # s)
  `(redB1 : Γ ⊢⟨ l1 ⟩ B1 ↝* Bne1 # s)
  `(redB2 : Γ ⊢⟨ l2 ⟩ B2 ↝* Bne2 # s)
  `(normA1 : nty Γ A1 Nf s ⇓)
  `(normA2 : nty Γ A2 Nf s ⇓)
  `(normB1 : nty Γ B1 Nf s ⇓)
  `(normB2 : nty Γ B2 Nf s ⇓)
  `(areNeS1 : Γ ⊢ Ane1 ~ne[ neu ] Bne1 ⦂ tU s # sType)
  `(areNeS2 : Γ ⊢ Ane2 ~ne[ neu ] Bne2 ⦂ tU s # sType)
  `(H : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ LR_Ne l1 redA1 redB1 areNeS1)
  : `{Γ ⊩⟨ l2 ⟩ tConvert s A1 A2 t ≡
        tConvert s B1 B2 u ⦂ A2 ≡ B2 # s ⫽ LR_Ne l2 redA2 redB2 areNeS2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_Ne_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).

  destruct areNeS1 as [neA1 neB1].
  destruct areNeS2 as [neA2 neB2].

  apply LR_Ne_R.
  rewrite (SameWhnfReducesToNe _ _ (headTyNe neA1)).
  rewrite (SameWhnfReducesToNe _ _ (headTyNe neB1)).
  eapply ConvRelAtNe.
  eassumption.
  exact (Deep.toConv neA1 _ _ neA2).
Qed.

Theorem convert_U {A1 B1 A2 B2 Nf}
  `(normA1 : nty Γ A1 Nf sType ⇓)
  `(normA2 : nty Γ A2 Nf sType ⇓)
  `(normB1 : nty Γ B1 Nf sType ⇓)
  `(normB2 : nty Γ B2 Nf sType ⇓)
  `(H : Γ ⊩⟨ Large ⟩ t ≡ u ⦂ A1 ≡ B1 # sType ⫽ LR_U (s := s) redA1 redB1)
  : `{Γ ⊩⟨ Large ⟩ tConvert sType A1 A2 t ≡
        tConvert sType B1 B2 u ⦂ A2 ≡ B2 # sType ⫽ LR_U (s := s) redA2 redB2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_U_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).
  assumption.
Qed.

Theorem convert_IdType {A1 B1 A2 B2 Nf}
  `(normA1 : nty Γ A1 Nf sSProp ⇓)
  `(normA2 : nty Γ A2 Nf sSProp ⇓)
  `(normB1 : nty Γ B1 Nf sSProp ⇓)
  `(normB2 : nty Γ B2 Nf sSProp ⇓)
  `(H : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # sSProp ⫽ LR_IdType (s := s) (lhsA := lhsA1) (rhsA := rhsA1) (lhsB := lhsB1) (rhsB := rhsB1) redA1 redB1 Rlhs1 Rrhs1)
  : `{Γ ⊩⟨ l2 ⟩ tConvert sSProp A1 A2 t ≡
        tConvert sSProp B1 B2 u ⦂ A2 ≡ B2 # sSProp ⫽ LR_IdType (s := s) (lhsA := lhsA2) (rhsA := rhsA2) (lhsB := lhsB2) (rhsB := rhsB2) redA2 redB2 Rlhs2 Rrhs2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_IdType_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).

  destruct H; apply LR_IdType_R.
  - pose (convA1 := Deep.Correct (WfRedTyPrc.tobig redA1)).
    pose (convA2 := Deep.Correct (WfRedTyPrc.tobig redA2)).
    pose (convB1 := Deep.Correct (WfRedTyPrc.tobig redB1)).
    pose (convB2 := Deep.Correct (WfRedTyPrc.tobig redB2)).
    cbn in convA1.
    cbn in convA2.
    cbn in convB1.
    cbn in convB2.
    eapply AtIdTypeIrrel.
    + eapply wfTmConv.
      eassumption.
      trans.
      sym.
      exact convA1.
      trans.
      exact (Deep.toConv normA1 _ normA2).
      exact convA2.
    + eapply wfTmConv.
      eassumption.
      trans.
      sym.
      exact convB1.
      trans.
      exact (Deep.toConv normB1 _ normB2).
      exact convB2.
Qed.

Theorem convert_Id {A1 B1 A2 B2 Nf}
  `(normA1 : nty Γ A1 Nf sSProp ⇓)
  `(normA2 : nty Γ A2 Nf sSProp ⇓)
  `(normB1 : nty Γ B1 Nf sSProp ⇓)
  `(normB2 : nty Γ B2 Nf sSProp ⇓)
  `(H : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # sSProp ⫽ LR_Id (s := s) (tyA := tyA1) (tyB := tyB1) (lhsA := lhsA1) (rhsA := rhsA1) (lhsB := lhsB1) (rhsB := rhsB1) redA1 redB1 Rty1 Rlhs1 Rrhs1)
  : `{Γ ⊩⟨ l2 ⟩ tConvert sSProp A1 A2 t ≡
        tConvert sSProp B1 B2 u ⦂ A2 ≡ B2 # sSProp ⫽ LR_Id (s := s) (tyA := tyA2) (tyB := tyB2) (lhsA := lhsA2) (rhsA := rhsA2) (lhsB := lhsB2) (rhsB := rhsB2) redA2 redB2 Rty2 Rlhs2 Rrhs2}.
Proof.
  intros.
  destruct (Reify _ H) as [Nft [nft [normt normu]]].
  apply LR_Id_R in H.

  eapply LR_Rredstable.
  eapply (SameWhnfConvertRed2 redA1 redA2 normA1 normA2).
  eapply (SameWhnfConvertRed2 redB1 redB2 normB1 normB2).
  eapply (SameWhnfConvertDecl2 redA1 redA2 normA1 normA2);
    exact (Deep.Correct normt).
  eapply (SameWhnfConvertDecl2 redB1 redB2 normB1 normB2);
    exact (Deep.Correct normu).

  destruct H; apply LR_Id_R.
  - pose (convA1 := Deep.Correct (WfRedTyPrc.tobig redA1)).
    pose (convA2 := Deep.Correct (WfRedTyPrc.tobig redA2)).
    pose (convB1 := Deep.Correct (WfRedTyPrc.tobig redB1)).
    pose (convB2 := Deep.Correct (WfRedTyPrc.tobig redB2)).
    cbn in convA1.
    cbn in convA2.
    cbn in convB1.
    cbn in convB2.
    eapply AtIdIrrel.
    + eapply wfTmConv.
      eassumption.
      trans.
      sym.
      exact convA1.
      trans.
      exact (Deep.toConv normA1 _ normA2).
      exact convA2.
    + eapply wfTmConv.
      eassumption.
      trans.
      sym.
      exact convB1.
      trans.
      exact (Deep.toConv normB1 _ normB2).
      exact convB2.
Qed.

Theorem convert :
  forall {Γ s1} {A1 B1 l1} (r1 : Γ ⊩⟨ l1 ⟩ A1 ≡ B1 # s1),
  forall {s2 A2 B2 l2} (r2 : Γ ⊩⟨ l2 ⟩ A2 ≡ B2 # s2),
  forall (convA : decl (Γ ⊢ A1 ≡ A2 # s1)),
    s1 = s2 -> forall t u, convert_type r1 r2 t u.
Proof.
  intros Γ s1 A1 C1 l1 r1;
    induction r1 eqn:H1 using LR_rect;
    intros s2 A2 C2 l2' r2;
    induction r2 eqn:H2 using LR_rect;
    intros convA ps t u;
    dependent destruction ps.
  all: try (pose (conv1 := LRToDecl r1)).
  all: try (pose (conv2 := LRToDecl r2)).
  all: try (pose (convB := convA_to_convB r1 r2 convA)).
  all: destruct (ReifyReflect.LRToDnTy r1) as [Nf1 [normA1 normB1]].
  all: destruct (ReifyReflect.LRToDnTy r2) as [Nf2 [normA2 normB2]].
  all: try (destruct areNeS as [areNeS1 areNeS2]).
  all: destruct (tm_EqDec Nf1 Nf2) as [eqNf|neqNf];
    try (destruct eqNf).

  (* Off-diagonal cases when Nf1 = Nf2 *)
  all: try
         (exfalso;
          eapply (helper lred lred0) > [econstructor; eassumption|];
          try (rewrite (headTyNe areNeS1));
          intros [sameHead sameWhnf];
          discriminate).

  (* Off-diagonal cases when Nf1 <> Nf2 *)
  all: try (eapply convert_off_diagonal; eassumption).

  all: destruct (WhnfLemma
                   (WfRedTyPrc.ntyToNfty lred normA1)
                   (WfRedTyPrc.ntyToNfty rred normB1))
    as [[] SameWhnfAB1].
  all: destruct (WhnfLemma
                   (WfRedTyPrc.ntyToNfty lred0 normA2)
                   (WfRedTyPrc.ntyToNfty rred0 normB2))
    as [[] SameWhnfAB2].

  - (* Empty/Empty *)
    split; intros H.
    + eapply convert_Empty; eassumption.
    + eapply convert_Empty; eassumption.

  - (* Nat/Nat *)
    split; intros H.
    + eapply convert_Nat; eassumption.
    + eapply convert_Nat; eassumption.

  - (* Impredicative Pi/ Impredicative Pi*)
    split; intros []%LR_PiImpredicative_R; apply LR_PiImpredicative_R; constructor.
    all: tmcstr > [|eapply WfRedTyPrc.correct; tea].
    all: tmcstr; tea.
    3: now sym.
    4: trans > [sym; trans|tea]; tea.
    all: tmcstr; tea.
    all: sym; eapply WfRedTyPrc.correct; tea.

  (* Impredicative Pivs Predicative Pi*)
  - destruct (notSProp eq_refl).
  - destruct (notSProp eq_refl).

  - (* Pi/Pi *)
    clear X1 X2.

    dependent destruction SameWhnfAB1; try discriminate.
    dependent destruction SameWhnfAB2; try discriminate.

    destruct H as [normDom normDom'].
    destruct H0 as [normCod normCod'].
    destruct H4 as [normDom0 normDom'0].
    destruct H5 as [normCod0 normCod'0].
    clear H3 H6.

    destruct (sort_EqDec sD sD0) as [eqsD|neqsD];
      try (destruct eqsD).
    destruct (tm_EqDec NfDom NfDom0) as [eqDom0|neqDom0];
      try (destruct eqDom0).
    destruct (tm_EqDec NfCod NfCod0) as [eqCod0|neqCod0];
      try (destruct eqCod0).

    split; intros H.
    + apply Deep.ChCtx with (Δ := Γ ,, Dom # sD) in normCod0.
      2: { eapply convctx_conv1. exact (Deep.toConv normDom0 _ normDom). }
      apply Deep.ChCtx with (Δ := Γ ,, Dom # sD) in normCod'0.
      2: { eapply convctx_conv1. exact (Deep.toConv normDom0 _ normDom). }

      eapply convert_Pi.
      eassumption.
      eassumption.
      eassumption.
      eassumption.
      exact normDom.
      exact normDom0.
      exact normDom'.
      exact normDom'0.
      exact normCod.
      exact normCod0.
      exact normCod'.
      exact normCod'0.
      { intros.
        assert (Δ ⊢ren ρ ⦂ Γ).
        { eapply Weakening.ren_; tea. }
        eapply (X Δ wf ρ wfρ _ eq_refl _ _ _ _ (DomRed0 Δ wf ρ wfρ)).
        ren; tea. exact (Deep.toConv normDom _ normDom0).
        reflexivity.
      }
      { intros.
        assert (Δ ⊢ren ρ ⦂ Γ).
        { eapply Weakening.ren_; tea. }
        eapply (X0 Δ wf ρ wfρ _ _ raa' _ eq_refl); tea.
        eapply tyconv_conv_subst; tea.
        exact (Deep.toConv normCod _ normCod0).
        eapply conv_subst_scons.
        rasimpl; tea.
        eapply conv_subst_refl.
        eapply wf_subst_ren; eauto with boundary.
        reflexivity.
      }
      eassumption.

    + apply Deep.ChCtx with (Δ := Γ ,, Dom0 # sD) in normCod.
      2: { eapply convctx_conv1. exact (Deep.toConv normDom _ normDom0). }
      apply Deep.ChCtx with (Δ := Γ ,, Dom0 # sD) in normCod'.
      2: { eapply convctx_conv1. exact (Deep.toConv normDom _ normDom0). }

      eapply convert_Pi.
      eassumption.
      eassumption.
      eassumption.
      eassumption.
      exact normDom0.
      exact normDom.
      exact normDom'0.
      exact normDom'.
      exact normCod0.
      exact normCod.
      exact normCod'0.
      exact normCod'.
      { intros.
        assert (Δ ⊢ren ρ ⦂ Γ).
        { eapply Weakening.ren_; tea. }
        eapply swap_convert.
        eapply (X Δ wf ρ wfρ _ eq_refl _ _ _ _ (DomRed0 Δ wf ρ wfρ)).
        ren; tea. exact (Deep.toConv normDom _ normDom0).
        reflexivity.
      }
      { intros.
        assert (Δ ⊢ren ρ ⦂ Γ).
        { eapply Weakening.ren_; tea. }
        eapply swap_convert.
        eapply (X0 Δ wf ρ wfρ _ _ convert_raa' _ eq_refl).
        eapply tyconv_conv_subst; tea.
        exact (Deep.toConv normCod _ normCod0).
        eapply conv_subst_scons.
        rasimpl; sym; tea.
        eapply conv_subst_refl.
        eapply wf_subst_ren; eauto with boundary.
        reflexivity.
      }
      eassumption.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqCod0;
        dependent destruction SameWhnf; try discriminate.
      destruct H0 as [normCod_ normCod0_].
      apply Deep.ChCtx with (Δ := Γ ,, Dom0 # sD) in normCod0_.
      2: { eapply convctx_conv1. exact (Deep.toConv normDom _ normDom0). }
      rewrite (Deep.Det normCod _ normCod_).
      rewrite (Deep.Det normCod0 _ normCod0_).
      reflexivity.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqDom0;
        dependent destruction SameWhnf; try discriminate.
      destruct H as [normDom_ normDom0_].
      rewrite (Deep.Det normDom _ normDom_).
      rewrite (Deep.Det normDom0 _ normDom0_).
      reflexivity.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqsD;
        dependent destruction SameWhnf; try discriminate.
      reflexivity.

  - (* Ne/Ne *)

    (* destruct areNeS0 as [areNeS1' areNeS2']. *)
    destruct (tm_EqDec neu neu0) as [eqneu0|neqneu0];
      try (destruct eqneu0).

    split; intros H.
    + eapply convert_Ne; eassumption.
    + eapply convert_Ne; eassumption.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqneu0.
      rewrite (headTyNe areNeS1) in SameWhnf.
      dependent destruction SameWhnf; try discriminate.
      destruct H as [neuA neuA0].
      destruct areNeS0 as [areNeS1' areNeS2'].
      rewrite (Deep.Det areNeS1 _ neuA).
      rewrite (Deep.Det areNeS1' _ neuA0).
      reflexivity.

  - (* U/U *)
    destruct (sort_EqDec s s0) as [eqsD|neqsD];
      try (destruct eqsD).

    split; intros H.
    + eapply convert_U; eassumption.
    + eapply convert_U; eassumption.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqsD;
        dependent destruction SameWhnf; try discriminate.
      assumption.

  - (* IdType/IdType*)
    destruct (sort_EqDec s s0) as [eqsD|neqsD];
      try (destruct eqsD).
    split; intros H.
    + eapply convert_IdType; eassumption.
    + eapply convert_IdType; eassumption.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqsD;
        dependent destruction SameWhnf; try discriminate.
      assumption.

  - (* Id/Id *)
    destruct (sort_EqDec s s0) as [eqsD|neqsD];
      try (destruct eqsD).
    split; intros H.

    + eapply convert_Id; eassumption.
    + eapply convert_Id; eassumption.
    + exfalso.
      eapply (helper lred lred0).
      econstructor.
      eassumption.
      eassumption.
      intros [[] SameWhnf]; apply neqsD;
        dependent destruction SameWhnf; try discriminate.
      assumption.
Qed.

Corollary convertRed {B1 B2} `(r1 : Γ ⊩⟨ l1 ⟩ A1 ≡ B1 # s)
  `(r2 : Γ ⊩⟨ l2 ⟩ A2 ≡ B2 # s)
  `(conv : ⟦Γ ⊢ A1 ≡ A2 # s⟧)
  `(Rtu : Γ ⊩⟨ l1 ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ r1)
  : Γ ⊩⟨ l2 ⟩ tConvert s A1 A2 t ≡ tConvert s B1 B2 u ⦂ A2 ≡ B2 # s ⫽ r2.
Proof.
  exact (fst (convert r1 r2 conv eq_refl _ _) Rtu).
Qed.

(* From MetaMLTT Require Import Transport. *)

Lemma convertIdDecl {B1}
  `(RA : Γ ⊩⟨ l ⟩ A1 ≡ A2 # s)
  `(Rtu : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ r1)
  : ⟦Γ ⊢ tConvert s A1 A2 t ≡ t ⦂ A1 # s⟧.
Proof.
  assert (conv := (LRToDecl RA)).
  eapply convTmConv > [| sym; tea].
  eapply convTmConvert; tea.
  eapply LR_RToDecl in Rtu.
  boundary.
Qed.

From MetaMLTT Require Import Weakening.
From MetaMLTT.LogicalRelation Require Import Irrelevance Transport Transitivity Weakening.
From MetaMLTT.LogicalRelation.Introductions Require Import sSProp Pi.

Lemma convertIdRedSym `(RA : Γ ⊩⟨ l ⟩ A1 ≡ A2 # s)
  : forall (T := Γ ⊩⟨ l ⟩ A1 ≡ A2 # s) {B1 B2} `(r1 : Γ ⊩⟨ l ⟩ A1 ≡ B1 # s)
  `(r2 : Γ ⊩⟨ l ⟩ A2 ≡ B2 # s),
  (forall `(Rtu : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ r1), Γ ⊩⟨ l ⟩ tConvert s A1 A2 t ≡ u ⦂ A1 ≡ B1 # s ⫽ r1)
  × (forall `(Rtu : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A2 ≡ B2 # s ⫽ r2), Γ ⊩⟨ l ⟩ tConvert s A2 A1 t ≡ u ⦂ A2 ≡ B2 # s ⫽ r2).
Proof.
  induction RA using LR_rect; intros T; assert (RAB : T) by (lrconstructor (); eassumption); unfold &T in RAB.
  all: assert (dnAB := LRToDnTy RAB); destruct dnAB as [Nf []].
  1,2,5-8: intros; split; intros; (eapply LR_RredstableL; tea) > [|eapply convertIdDecl; tea; eapply symmetry; tea].
  1-12: trans >
    [ (eapply redsConvertCong'; tea) > [reflexivity|(eapply WfRedTyPrc.tobig; tea)..]|
     eapply Deep.RedStep > [|reflexivity]].
  1,2: eapply Deep.ConvertRedEmpty.
  1,2: eapply Deep.ConvertRedNat.
  1,2: destruct areNeS; eapply Deep.ConvertRedNe; tea; eapply (@Deep.Whnf ltac2:(apply ne)); tea.
  1,2: eapply Deep.ConvertRedU.
  1,2: eapply Deep.ConvertRedIdType; eapply DnTyAntiStable0 > [eapply WfRedTyPrc.tobig|]; tea.
  1,2: eapply Deep.ConvertRedId; eapply DnTyAntiStable0 > [eapply WfRedTyPrc.tobig|]; tea.

  (* Impredicative Pi type *)
  1:{
    assert (convAB := LRToDecl RAB).
    intros; split; intros * Rtu; apply Reify in Rtu.
    all: destruct Rtu as (? & ? & Rt & Ru); apply Deep.Correct in Rt; apply Deep.Correct in Ru; cbn in *.
    all: apply IrrelRed > [reflexivity| | tea].
    all: tmcstr ; tea.
    2: sym; exact convAB.
    all: tmcstr; tea; now sym.
  }

  (* Pi types *)
  unshelve (epose (h:= instantiate_poly_id ltac2:(tea) ltac2:(tea) _)).
  1: eapply WfRedTyPrc.correct in lred; boundary.
  destruct h.
  intros;split; intros; eapply LR_RredstableL.
  2:{
    trans > [ (eapply redsConvertCong'; tea) > [reflexivity|(eapply WfRedTyPrc.tobig; tea)..]|
    eapply Deep.RedStep > [|reflexivity]].
    eapply Deep.ConvertRedPi; eapply DnTyAntiStable0 > [eapply WfRedTyPrc.tobig|]; tea.
  }
  2:{
    trans > [eapply convertIdDecl; tea|].
    eapply convTmConv.
    1: eapply ConvertPiReducesToDecl.
    + eapply Reify in Rtu. destruct Rtu as (? & ? & Rt & ?).
      eapply wfTmConv > [boundary|].
      eapply WfRedTyPrc.correct; tea.
    + eapply LRToDecl; tea.
    + eapply LRToDecl; tea.
    + sym; trans > [eapply WfRedTyPrc.correct; tea|].
      tmcstr; eapply LRToDecl; tea.
  }
  1:{
    unshelve (eapply transportR; unshelve (eapply LRantiredTyPrcstableL) > [|tea|] ; unshelve (eapply LRantiredTyPrcstableR) > [|tea|]); tea.
    eapply LR_R_transitive.
    2:{ eapply LR_R_symmetry.
      eapply irrelevance.
      unshelve (eapply EtaRed).
      1: eapply LR_anylevel; tea.
      1: unshelve (intros; rasimpl; eapply LR_anylevel; eapply CodRed; eapply irrelevance; tea); tea.
      2: unshelve (eapply LRredTyPrcstableL; eapply transportR, LR_R_symmetry; tea).
      eapply WfRedTyPrc.tobig; tea.
    }
    eapply irrelevance.
    unshelve (eapply LambdaRed).
    1: eapply LR_anylevel; tea.
    1: unshelve (intros; rasimpl; eapply LR_anylevel; eapply CodRed; eapply irrelevance; tea); tea.
    intros.
    unshelve (eapply irrelevance_eq; rasimpl; try reflexivity).
    2: unshelve (eapply CodRed, irrelevance; tea); tea.
    eapply transportL.
    eapply X0.
    - unshelve ((eapply transportL; eapply X; tea) > [eapply DomRed; tea|]).
      1: eapply LR_reflR, DomRed; tea.
      eapply LR_R_reflL.
      eapply transportL; tea.
    - eapply symmetry.
      eapply CodRed.
      eapply LR_R_symmetry, irrelevance; tea.
    - eapply irrelevance_eq.
      3: unshelve (eapply AppRed).
      1,2: now rasimpl.
      1: eapply LR_anylevel, DomRed; tea.
      1: intros; rasimpl; eapply LR_anylevel, CodRed; tea.
      1: eapply irrelevance_eq > [..|tea]; now rasimpl.
      1: eapply irrelevance_eq.
      3:{
        eapply weakening.
        unshelve (eapply LRredTyPrcstableL, LRredTyPrcstableR, transportR, LR_R_reflL, irrelevance; tea).
        1,3,5: tea.
      }
      1,2: now rasimpl.
      eapply transportL, X; tea.
      1: eapply DomRed; tea.
      eapply transportL; tea.
  }

  (* Symmetric cases *)
  2:{
    trans > [ (eapply redsConvertCong'; tea) > [reflexivity|(eapply WfRedTyPrc.tobig; tea)..]|
    eapply Deep.RedStep > [|reflexivity]].
    eapply Deep.ConvertRedPi; eapply DnTyAntiStable0 > [eapply WfRedTyPrc.tobig|]; tea.
  }
  2:{
    trans > [eapply convertIdDecl; tea; eapply symmetry; tea|].
    eapply convTmConv.
    1: eapply ConvertPiReducesToDecl.
    + eapply Reify in Rtu. destruct Rtu as (? & ? & Rt & ?).
      eapply wfTmConv > [boundary|].
      eapply WfRedTyPrc.correct; tea.
    + sym; eapply LRToDecl; tea.
    + eapply (@chCtx ltac2:(eapply ConvTy)) > [sym; eapply LRToDecl; tea|].
      sym; econstructor > [eapply convctx_refl; eapply WfRedTyPrc.correct in lred; boundary|eapply LRToDecl; tea].
    + sym; trans > [eapply WfRedTyPrc.correct; tea|].
      sym; tmcstr; eapply LRToDecl; tea.
  }
  1:{
    assert (RBA := fst (symmetry RAB)).
    unshelve (eapply transportR)> [..|tea|].
    unshelve (unshelve (eapply LRantiredTyPrcstableL) > [|tea|] ; unshelve (eapply LRantiredTyPrcstableR) > [|tea|]); tea.
    eapply LR_R_transitive.
    2:{ eapply LR_R_symmetry.
      eapply irrelevance.
      unshelve (eapply EtaRed).
      1: eapply symmetry, LR_anylevel; tea.
      1: unshelve (intros; rasimpl; eapply symmetry, LR_anylevel; eapply CodRed; eapply irrelevance; eapply symmetry in H; tea); tea.
      2: unshelve (eapply LRredTyPrcstableL; eapply transportR, LR_R_symmetry; tea).
      eapply WfRedTyPrc.tobig; tea.
    }
    eapply irrelevance.
    unshelve (eapply LambdaRed).
    1: eapply symmetry, LR_anylevel; tea.
    1: unshelve (intros; rasimpl; eapply symmetry, LR_anylevel; eapply CodRed; eapply irrelevance; eapply symmetry in H; tea); tea.
    intros.
    unshelve (eapply irrelevance_eq; rasimpl; try reflexivity).
    2: unshelve (eapply symmetry, CodRed, irrelevance; eapply symmetry in r; tea); tea.
    eapply transportL.
    eapply X0.
    - eapply LR_R_symmetry.
      unshelve ((eapply transportR; eapply X; tea) > [eapply symmetry, DomRed; tea|]).
      2: eapply DomRed; tea.
      eapply symmetry in r.
      eapply LR_R_reflR, irrelevance;tea.
    - eapply CodRed.
      eapply symmetry in r.
      eapply LR_R_symmetry, irrelevance; tea.
    - eapply irrelevance_eq.
      3: unshelve (eapply AppRed).
      1,2: now rasimpl.
      1: eapply symmetry, LR_anylevel, DomRed; tea.
      1: intros; rasimpl; eapply symmetry, LR_anylevel, CodRed; eapply symmetry in H.
      1: eapply irrelevance_eq > [..|tea]; now rasimpl.
      1: eapply irrelevance_eq.
      3:{
        eapply weakening.
        unshelve (eapply LRredTyPrcstableL, LRredTyPrcstableR, transportR, LR_R_reflL, irrelevance; tea).
        1,5: tea.
        2: exact lred.
      }
      1,2: now rasimpl.
      eapply transportL, X; tea.
      1: eapply symmetry, DomRed; tea.
      eapply transportL; tea.
  }
  Unshelve.
  all: tea.
  1:{
    unshelve (eapply CodRed); tea.
    unshelve ((eapply transportL, X; tea) > [eapply DomRed; tea|eapply transportL; tea]).
    eapply LR_reflR, DomRed; tea. }
  1: eapply LRantiredTyPrcstableL; tea; eapply LRantiredTyPrcstableR > [|tea]; tea.
  1: eapply LR_reflR, DomRed; tea.
  1:{
    unshelve (eapply symmetry, CodRed); tea.
    eapply LR_R_symmetry.
    unshelve ((eapply transportL, X; tea) > [eapply symmetry, DomRed; tea|eapply LR_R_symmetry, irrelevance; eapply symmetry in r; tea]).
    eapply DomRed; tea. }
  1: eapply symmetry, LRantiredTyPrcstableL; tea; eapply LRantiredTyPrcstableR > [|tea]; tea.
  eapply LR_reflL, DomRed; tea.
Qed.

Corollary convertIdRed `(RA : Γ ⊩⟨ l ⟩ A1 ≡ A2 # s)
  : forall (T := Γ ⊩⟨ l ⟩ A1 ≡ A2 # s) {B1} `(r1 : Γ ⊩⟨ l ⟩ A1 ≡ B1 # s)
  `(Rtu : Γ ⊩⟨ l ⟩ t ≡ u ⦂ A1 ≡ B1 # s ⫽ r1),
  Γ ⊩⟨ l ⟩ tConvert s A1 A2 t ≡ u ⦂ A1 ≡ B1 # s ⫽ r1.
Proof.
  intros; eapply convertIdRedSym; tea.
  eapply symmetry; tea.
Qed.
