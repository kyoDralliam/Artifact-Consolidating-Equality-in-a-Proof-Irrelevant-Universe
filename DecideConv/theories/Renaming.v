From MetaMLTT Require Import Prelude Syntax Context.

Require Import Setoid Morphisms.

Import UntypedNotations.

Module wf_ren.
Reserved Notation "Δ ⊢ren ρ ⦂ Γ" (at level 80).
Inductive wf_ren (Δ : context) ρ : context -> Set :=
| nil
  : Δ ⊢ren ρ ⦂ ε
| snoc
  `(in_ctx Δ (ρ 0) A⟨ρ >>r ↑⟩ s)
  `(Δ ⊢ren ρ >>r ↑ ⦂ Γ)
  : Δ ⊢ren ρ ⦂ Γ ,, A # s
where "Δ ⊢ren ρ ⦂ Γ" := (wf_ren Δ ρ Γ).

Derive Signature for wf_ren.

Existing Class wf_ren.

Hint Mode wf_ren - ! - : typeclass_instances.

Lemma wf_ren_pointwise `(e : ρ =₁ τ) `(H : Δ ⊢ren ρ ⦂ Γ)
  : Δ ⊢ren τ ⦂ Γ.
  induction H in τ, e |- *.
  - constructor.
  - constructor.
    + rewrite <- 2!e.
      assumption.
    + apply IHwf_ren.
      rewrite e. reflexivity.
Qed.

Import CMorphisms.
Instance wf_ren_proper : Proper (eq ==> eq1 ==> eq ==> arrow) wf_ren.
Proof.
  intros ??-> ??? ??-> ?; eapply wf_ren_pointwise; eassumption.
Qed.

Lemma in_ctx_ren
  `(wfρ : Δ ⊢ren ρ ⦂ Γ)
  `(inctx : in_ctx Γ n A s)
  : in_ctx Δ (ρ n) A⟨ρ⟩ s.
Proof.
  induction inctx in Δ, ρ, wfρ |- *; dependent destruction wfρ.
  - rasimpl. assumption.
  - rasimpl. eapply (IHinctx _ (ρ >>r ↑) wfρ).
Qed.

Lemma rcomp_wf
  `(wfτ : Ξ ⊢ren τ ⦂ Δ)
  `(wfρ : Δ ⊢ren ρ ⦂ Γ)
  : Ξ ⊢ren τ >>r ρ ⦂ Γ.
Proof.
  induction wfρ in Ξ, τ, wfτ |- *.
  - constructor.
  - constructor.
    + apply (in_ctx_ren wfτ) in H.
      now rasimpl in H.
    + eauto.
Qed.

Lemma rcons_wf
  `(inctx : in_ctx Δ n A⟨ρ⟩ s)
  `(wfρ : Δ ⊢ren ρ ⦂ Γ)
  : Δ ⊢ren n .:r ρ ⦂ Γ ,, A # s.
Proof. constructor; assumption. Qed.

#[export]
Existing Instances rcomp_wf rcons_wf.

Lemma nrshift_wf {Γ} {Δ}
  : Γ ,,, Δ ⊢ren (fun n => length Δ + n) ⦂ Γ.
Proof.
  induction Γ in Δ |- *.
  - constructor.
  - constructor.
    + rewrite <- plus_n_O. induction Δ.
      * constructor.
      * cbn. eassert (t⟨_⟩ = _) as ->. 2: econstructor; eauto.
        now rasimpl.
    + change (Γ ,, t # s) with (Γ ,,, (ε ,, t # s)). rewrite app_assoc.
      eapply @wf_ren_pointwise > [|eauto].
      intros ?. rewrite length_app. cbn. rewrite plus_n_Sm.
      reflexivity.
Qed.

Lemma rshift_wf {Γ A s}
  : Γ ,, A # s ⊢ren rshift ⦂ Γ.
Proof. apply @nrshift_wf with (Δ := ε ,, A # s). Qed.

#[export]
Existing Instance rshift_wf.

Lemma rid_wf {Γ}
  : Γ ⊢ren rid ⦂ Γ.
Proof.
  induction Γ.
  - constructor.
  - eapply @wf_ren_pointwise with (ρ := 0 .:r (S >>r rid)).
    2: typeclasses eauto.
    intros []; reflexivity.
Qed.

Lemma up_ren_wf `(Γ ⊢ren ρ ⦂ Δ)
  : `(Γ ,, A⟨ρ⟩ # s ⊢ren up_ren ρ ⦂ Δ ,, A # s).
Proof.
  intros; unfold up_ren.
  typeclasses eauto.
Qed.

#[export]
Existing Instances rid_wf.

#[export]
Hint Transparent up_ren : typeclass_instances.

End wf_ren.
Export wf_ren(wf_ren).
Export(notations, hints) wf_ren.

Goal forall {Γ}, (Γ ,, tNat # sType ,, tNat # sType ⊢ren up_ren S ⦂ Γ ,, tNat # sType).
Proof.
  intros.
  typeclasses eauto.
Qed.


Ltac2 mutable ren0constrs () : (unit -> constr) list := [].

Ltac2 ren0 cb cl :=
  Control.enter (fun () =>
    Notations.first0
      (List.map (fun r () => Std.apply true true [fun () => r (), cb ()] cl) (ren0constrs ()))).

Ltac2 Notation "ren"
  cb(opt(thunk(with_bindings)))
  cl(opt(seq("in", ident, opt(seq("as", intropattern)))))
  : 1
  := ren0 (Option.default (fun () => Std.NoBindings) cb) cl.
