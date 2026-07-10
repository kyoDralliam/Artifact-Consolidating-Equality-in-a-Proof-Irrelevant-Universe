From MetaMLTT Require Import Prelude Syntax Context Renaming.
From Stdlib Require Import Lia.

Ltac2 Abbreviation lia := ltac1:(lia).

Require Import Setoid Morphisms.

Import UntypedNotations.

Record wf_wk  {Δ ρ Γ} := {
  ren_ ::> Δ ⊢ren ρ ⦂ Γ ;
  inj : forall n m, ρ n = ρ m -> n = m
}.
Arguments wf_wk : clear implicits.
Notation "Δ ⊢wk ρ ⦂ Γ" := (wf_wk Δ ρ Γ) (at level 80).

Existing Class wf_wk.

Hint Mode wf_wk - ! - : typeclass_instances.

Lemma wf_wk_pointwise `(e : ρ =₁ τ) `(H : Δ ⊢wk ρ ⦂ Γ)
  : Δ ⊢wk τ ⦂ Γ.
Proof.
  constructor > [rewrite <-e; typeclasses eauto|].
  intros ??; rewrite <-e; eapply inj; tea.
Qed.

Import CMorphisms.
Instance wf_wk_proper : Proper (eq ==> eq1 ==> eq ==> arrow) wf_wk.
Proof.
  intros ??-> ??? ??-> ?; eapply wf_wk_pointwise; eassumption.
Qed.

Lemma in_ctx_wk
  `(wfρ : Δ ⊢wk ρ ⦂ Γ)
  `(inctx : in_ctx Γ n A s)
  : in_ctx Δ (ρ n) A⟨ρ⟩ s.
Proof.
  eapply wf_ren.in_ctx_ren > [eapply ren_|]; tea.
Qed.

Lemma rcomp_wf
  `(wfτ : Ξ ⊢wk τ ⦂ Δ)
  `(wfρ : Δ ⊢wk ρ ⦂ Γ)
  : Ξ ⊢wk τ >>r ρ ⦂ Γ.
Proof.
  constructor > [typeclasses eauto|].
  now intros ?? ?%(inj wfτ)%(inj wfρ).
Qed.

#[export]
Existing Instances rcomp_wf.

Lemma nrshift_wf {Γ} {Δ}
  : Γ ,,, Δ ⊢wk (fun n => length Δ + n) ⦂ Γ.
Proof.
  constructor.
  1: eapply wf_ren.nrshift_wf.
  intros; lia.
Qed.

Lemma rshift_wf {Γ A s}
  : Γ ,, A # s ⊢wk rshift ⦂ Γ.
Proof. apply @nrshift_wf with (Δ := ε ,, A # s). Qed.

#[export]
Existing Instance rshift_wf.

Lemma rid_wf {Γ}
  : Γ ⊢wk rid ⦂ Γ.
Proof.
  constructor > [typeclasses eauto|eauto].
Qed.

Lemma up_wk_wf `(Γ ⊢wk ρ ⦂ Δ)
  : `(Γ ,, A⟨ρ⟩ # s ⊢wk up_ren ρ ⦂ Δ ,, A # s).
Proof.
  intros; unfold up_ren.
  constructor.
  1: typeclasses eauto.
  intros [] []; unfold rcomp, rshift; cbn; try lia.
  now intros [= ->%(inj H)].
Qed.

Lemma wk_tm_inj t : forall u `(Δ ⊢wk ρ ⦂ Γ), t⟨ρ⟩ = u⟨ρ⟩ -> t = u.
Proof.
  induction t; intros [] Δ ρ Γ wfρ; cbn; try (intros [=]); f_equal; eauto using up_wk_wf.
  eapply inj; tea.
  Unshelve. all: tea. constructor.
Qed.

Lemma up_wk_wf'
  `(in_ctx (Γ ,, B # s') 0 A⟨↑ >>r ρ⟩ s)
  `(Γ ⊢wk ρ ⦂ Δ)
  : `(Γ ,, B # s' ⊢wk up_ren ρ ⦂ Δ ,, A # s).
Proof.
  dependent destruction H.
  assert (A⟨ρ⟩⟨↑⟩ = B⟨↑⟩) by now rasimpl.
  eapply wk_tm_inj in H1.
  1: subst; now apply up_wk_wf.
  eapply rshift_wf.
  Unshelve. all: tea.
Qed.

#[export]
Existing Instances rid_wf up_wk_wf'.

#[export]
Hint Transparent up_ren : typeclass_instances.


Goal forall {Γ}, (Γ ,, tNat # sType ,, tNat # sType ⊢wk up_ren S ⦂ Γ ,, tNat # sType).
Proof.
  intros.
  typeclasses eauto.
Qed.


Ltac2 mutable wk0constrs () : (unit -> constr) list := [].

Ltac2 wk0 cb cl :=
  Control.enter (fun () =>
    let wklemmas := List.append  (wk0constrs ()) (ren0constrs ()) in
    Notations.first0
      (List.map (fun r () => Std.apply true true [fun () => r (), cb ()] cl) wklemmas)).

Ltac2 Notation "wk"
  cb(opt(thunk(with_bindings)))
  cl(opt(seq("in", ident, opt(seq("as", intropattern)))))
  : 1
  := wk0 (Option.default (fun () => Std.NoBindings) cb) cl.
