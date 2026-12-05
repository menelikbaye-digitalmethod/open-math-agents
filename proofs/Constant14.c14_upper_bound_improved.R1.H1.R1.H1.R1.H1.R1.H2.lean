import OMAReductions.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
Proof of Constant14.c14_upper_bound_improved.R1.H1.R1.H1.R1.H1.R1.H2:
Every ZF-definable cumulative, continuous, mem-linear, transitive, upward-covering,
Def-closed hierarchy phiS in a normal model (V, mem) of ZF generates a transitive
inner model ({x // P x}, mem) satisfying all schemas and set-existence rules of ZF,
proved via Scott-trick Levy-Montague reflection along omega^V chains together with
Def-closure verification of Empty, Extensionality, Pairing, Union, Separation,
Infinity (via Delta_0 finite ordinals), Power Set, Foundation, and Replacement.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2

namespace Refl

private def tv {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm ℒₛₑₜ ξ n → V
  | Semiterm.bvar i => e i
  | Semiterm.fvar x => ε x
  | Semiterm.func f _ => f.elim

private def ev {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, Semiformula.verum => True
  | _, _, _, Semiformula.falsum => False
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => tv e ε (v 0) = tv e ε (v 1)
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => mem (tv e ε (v 0)) (tv e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => tv e ε (v 0) ≠ tv e ε (v 1)
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => ¬ mem (tv e ε (v 0)) (tv e ε (v 1))
  | _, e, ε, Semiformula.and φ ψ => ev mem e ε φ ∧ ev mem e ε ψ
  | _, e, ε, Semiformula.or φ ψ => ev mem e ε φ ∨ ev mem e ε ψ
  | _, e, ε, Semiformula.all φ => ∀ d : V, ev mem (d :> e) ε φ
  | _, e, ε, Semiformula.exs φ => ∃ d : V, ev mem (d :> e) ε φ

private lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    ev mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

private lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    ev mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := Iff.rfl

private lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ ⋏ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ := Iff.rfl

private lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ ⋎ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ := Iff.rfl

private lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (∀¹ φ) ↔ ∀ d : V, ev mem (d :> e) ε φ := Iff.rfl

private lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (∃¹ φ) ↔ ∃ d : V, ev mem (d :> e) ε φ := Iff.rfl

private lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      ev mem e Empty.elim φ ↔
        let tv' {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv' e' (w 0) = tv' e' (w 1)) (fun w => mem (tv' e' (w 0)) (tv' e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv' e' (w 0) = tv' e' (w 1)) (fun w => mem (tv' e' (w 0)) (tv' e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      tv e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact Iff.rfl
  | falsum => intro e; exact Iff.rfl
  | rel r v =>
    intro e
    cases r with
    | eq => simp only [ev, htv]
    | mem => simp only [ev, htv]
  | nrel r v =>
    intro e
    cases r with
    | eq => simp only [ev, htv]
    | mem => simp only [ev, htv]
  | and φ ψ ih1 ih2 => intro e; exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 => intro e; exact or_congr (ih1 e) (ih2 e)
  | all φ ih => intro e; exact forall_congr' fun d => ih (d :> e)
  | exs φ ih => intro e; exact exists_congr fun d => ih (d :> e)

private lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (∼φ) ↔ ¬ ev mem e ε φ
  | _, _, _, Semiformula.verum => by change False ↔ ¬ True; simp
  | _, _, _, Semiformula.falsum => by change True ↔ ¬ False; simp
  | _, _, _, Semiformula.rel Language.Set.Rel.eq _ => Iff.rfl
  | _, _, _, Semiformula.rel Language.Set.Rel.mem _ => Iff.rfl
  | _, _, _, Semiformula.nrel Language.Set.Rel.eq _ => not_not.symm
  | _, _, _, Semiformula.nrel Language.Set.Rel.mem _ => not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change ev mem e ε (∼φ) ∨ ev mem e ε (∼ψ) ↔ ¬ (ev mem e ε φ ∧ ev mem e ε ψ)
      rw [ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change ev mem e ε (∼φ) ∧ ev mem e ε (∼ψ) ↔ ¬ (ev mem e ε φ ∨ ev mem e ε ψ)
      rw [ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change (∃ d, ev mem (d :> e) ε (∼φ)) ↔ ¬ ∀ d, ev mem (d :> e) ε φ
      simp_rw [ev_neg mem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change (∀ d, ev mem (d :> e) ε (∼φ)) ↔ ¬ ∃ d, ev mem (d :> e) ε φ
      simp_rw [ev_neg mem _ ε φ]
      exact not_exists.symm

private lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ 🡒 ψ) ↔ (ev mem e ε φ → ev mem e ε ψ) := by
  change ev mem e ε (∼φ) ∨ ev mem e ε ψ ↔ _
  rw [ev_neg, imp_iff_not_or]

private lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    ev mem e ε (φ 🡘 ψ) ↔ (ev mem e ε φ ↔ ev mem e ε ψ) := by
  change (ev mem e ε (φ 🡒 ψ) ∧ ev mem e ε (ψ 🡒 φ)) ↔ _
  rw [ev_imp, ev_imp]
  exact iff_iff_implies_and_implies.symm

private lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    tv e ε (ω t) = tv (fun i => tv e ε (ω #i)) (fun x => tv e ε (ω &x)) t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact f.elim

private lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    tv (d :> e) ε (Rew.bShift t) = tv e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact f.elim

private lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    ev mem e₁ ε₁ φ ↔ ev mem e₂ ε₂ φ := by
  subst he hε; rfl

private lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      ev mem e ε (ω ▹ φ) ↔
        ev mem (fun i => tv e ε (ω #i)) (fun x => tv e ε (ω &x)) φ
  | _, _, _, _, _, Semiformula.verum => Iff.rfl
  | _, _, _, _, _, Semiformula.falsum => Iff.rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change tv e ε (ω (v 0)) = tv e ε (ω (v 1)) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change mem (tv e ε (ω (v 0))) (tv e ε (ω (v 1))) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change tv e ε (ω (v 0)) ≠ tv e ε (ω (v 1)) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change ¬ mem (tv e ε (ω (v 0))) (tv e ε (ω (v 1))) ↔ _
      rw [tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.and φ ψ =>
      and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ =>
      or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change (∀ d, ev mem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact tv_bShift d e ε (ω #i)
      · funext x
        exact tv_bShift d e ε (ω &x)
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change (∃ d, ev mem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact tv_bShift d e ε (ω #i)
      · funext x
        exact tv_bShift d e ε (ω &x)

private lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    ev mem e ε (φ ⇜ v) ↔ ev mem (fun i => tv e ε (v i)) ε φ := by
  change ev mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]
  exact ev_congr mem φ rfl rfl

private lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    ev mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      tv e ε t = tv e ε u := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  rfl

private lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    ev mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (tv e ε t) (tv e ε u) := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  rfl

private lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (tv e ε t) → ev mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball
  rw [ev_all]
  refine forall_congr' fun d => ?_
  rw [ev_imp, ev_mem_op, tv_bShift]
  rfl

private lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (tv e ε t) ∧ ev mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs
  rw [ev_exs]
  refine exists_congr fun d => ?_
  rw [ev_and, ev_mem_op, tv_bShift]
  rfl

private lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ev mem e ε (∃¹! φ) ↔ ∃! d : V, ev mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) =>
      tv (y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op]
  have h2 : (fun i : Fin (n + 1) =>
      tv (z :> y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h2]
  rfl

private lemma ev_isSubsetOf {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isSubsetOf ⇜ ![t, u]) ↔
      ∀ z : V, mem z (tv e Empty.elim t) → mem z (tv e Empty.elim u) := by
  rw [ev_subst]
  unfold isSubsetOf
  rw [ev_ballMem]
  refine forall_congr' fun z => imp_congr Iff.rfl ?_
  rw [ev_mem_op]
  rfl

private lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ mem y (tv e Empty.elim t) := by
  rw [ev_subst]
  unfold isEmpty
  rw [ev_all]
  refine forall_congr' fun y => ?_
  rw [ev_neg, ev_mem_op]
  rfl

private lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : V, mem y (tv e Empty.elim t) := by
  rw [ev_subst]
  unfold isNonempty
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_mem_op]
  rfl

private lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    ev mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (tv e Empty.elim t) ↔ z = tv e Empty.elim u ∨ mem z (tv e Empty.elim u) := by
  rw [ev_subst]
  unfold isSucc
  rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]
  rfl

private lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (ev mem e ε₁ φ ↔ ev mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → tv e ε₁ t = tv e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rfl
    | fvar x => exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro _ _ _ _; exact Iff.rfl
  | falsum => intro _ _ _ _; exact Iff.rfl
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [ev, hvi 0, hvi 1]
    | mem => simp only [ev, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [ev, hvi 0, hvi 1]
    | mem => simp only [ev, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih => intro e ε₁ ε₂ h; exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih => intro e ε₁ ε₂ h; exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

private lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      ev mem e Empty.elim (φ.toEmpty h) ↔ ev mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      tv e Empty.elim (t.toEmpty ht) = tv e ε t := by
    intro m t ht e ε
    cases t with
    | bvar i => rfl
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ _ _; exact Iff.rfl
  | falsum => intro _ _ _; exact Iff.rfl
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change tv e Empty.elim ((v 0).toEmpty (hvi 0)) = tv e Empty.elim ((v 1).toEmpty (hvi 1)) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
    | mem =>
      change mem (tv e Empty.elim ((v 0).toEmpty (hvi 0))) (tv e Empty.elim ((v 1).toEmpty (hvi 1))) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change tv e Empty.elim ((v 0).toEmpty (hvi 0)) ≠ tv e Empty.elim ((v 1).toEmpty (hvi 1)) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
    | mem =>
      change ¬ mem (tv e Empty.elim ((v 0).toEmpty (hvi 0))) (tv e Empty.elim ((v 1).toEmpty (hvi 1))) ↔ _
      rw [htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]; rfl
  | and φ ψ ih1 ih2 =>
    intro h e ε
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih => intro h e ε; exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih => intro h e ε; exact exists_congr fun d => ih h (d :> e) ε

private lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      ev mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, ev mem b ε φ
  | 0, φ, ε => by
    constructor
    · intro h b
      have hb : b = Fin.elim0 := funext fun i => i.elim0
      rw [hb]; exact h
    · intro h; exact h Fin.elim0
  | k + 1, φ, ε => by
    change ev mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hb]
      exact h (fun i => b i.succ) (b 0)
    · intro h b d
      exact h (d :> b)

private lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']; rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]; rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]; rfl

private lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    ev mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, ev mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl
  rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'
  rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val)
    rw [ev_rew] at hb
    have hcongr : ev mem Fin.elim0
        (fun x => tv (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔
        ev mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt]
      exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b
    rw [ev_rew]
    exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

private def pAt0 (φP : SetTheorySemisentence 1) {ξ : Type} {m : ℕ} :
    Semiformula ℒₛₑₜ ξ (m + 1) :=
  Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP

private def relativize (φP : SetTheorySemisentence 1) {ξ : Type} :
    ∀ {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m
  | _, Semiformula.verum => ⊤
  | _, Semiformula.falsum => ⊥
  | _, Semiformula.rel r v => Semiformula.rel r v
  | _, Semiformula.nrel r v => Semiformula.nrel r v
  | _, Semiformula.and φ ψ => relativize φP φ ⋏ relativize φP ψ
  | _, Semiformula.or φ ψ => relativize φP φ ⋎ relativize φP ψ
  | _, Semiformula.all φ => ∀¹ (∼pAt0 φP ⋎ relativize φP φ)
  | _, Semiformula.exs φ => ∃¹ (pAt0 φP ⋏ relativize φP φ)

private lemma ev_pAt0 {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP)
    {ξ : Type} {m : ℕ} (d : V) (e : Fin m → V) (ε : ξ → V) :
    ev mem (d :> e) ε (pAt0 φP) ↔ P d := by
  unfold pAt0
  rw [ev_rew]
  have he1 : (fun i : Fin 1 => tv (d :> e) ε
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim #i)) = ![d] := by
    funext i; fin_cases i; rfl
  have hε1 : (fun x : Empty => tv (d :> e) ε
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim &x)) = Empty.elim := by
    funext x; exact x.elim
  rw [he1, hε1, ← hP d]

private lemma ev_relativize {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP)
    {ξ : Type} :
    ∀ {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (ψ : Semiformula ℒₛₑₜ ξ m),
      ev mem (fun i => (e i).1) (fun x => (ε x).1) (relativize φP ψ) ↔
      ev (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  have htv : ∀ {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      tv (fun i => (e i).1) (fun x => (ε x).1) t = (tv e ε t).1 := by
    intro m e ε t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact f.elim
  intro m e ε ψ
  induction ψ with
  | verum => exact Iff.rfl
  | falsum => exact Iff.rfl
  | rel r v =>
    cases r with
    | eq =>
      change tv (fun i => (e i).1) (fun x => (ε x).1) (v 0) =
        tv (fun i => (e i).1) (fun x => (ε x).1) (v 1) ↔ tv e ε (v 0) = tv e ε (v 1)
      rw [htv e ε (v 0), htv e ε (v 1), Subtype.ext_iff]
    | mem =>
      change mem (tv (fun i => (e i).1) (fun x => (ε x).1) (v 0))
        (tv (fun i => (e i).1) (fun x => (ε x).1) (v 1)) ↔ _
      rw [htv e ε (v 0), htv e ε (v 1)]; rfl
  | nrel r v =>
    cases r with
    | eq =>
      change tv (fun i => (e i).1) (fun x => (ε x).1) (v 0) ≠
        tv (fun i => (e i).1) (fun x => (ε x).1) (v 1) ↔ tv e ε (v 0) ≠ tv e ε (v 1)
      rw [htv e ε (v 0), htv e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem =>
      change ¬ mem (tv (fun i => (e i).1) (fun x => (ε x).1) (v 0))
        (tv (fun i => (e i).1) (fun x => (ε x).1) (v 1)) ↔ _
      rw [htv e ε (v 0), htv e ε (v 1)]; rfl
  | and ψ₁ ψ₂ ih1 ih2 => exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change (∀ d : V, ev mem (d :> fun i => (e i).1) (fun x => (ε x).1) (∼pAt0 φP ⋎ relativize φP ψ₁)) ↔ _
    constructor
    · intro h d
      have hd := h d.1
      rw [ev_or, ev_neg, ev_pAt0 mem φP P hP] at hd
      rcases hd with hnp | hrel
      · exact False.elim (hnp d.2)
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel
        exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, ev_pAt0 mem φP P hP]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change (∃ d : V, ev mem (d :> fun i => (e i).1) (fun x => (ε x).1) (pAt0 φP ⋏ relativize φP ψ₁)) ↔ _
    constructor
    · rintro ⟨d, hd⟩
      rw [ev_and, ev_pAt0 mem φP P hP] at hd
      obtain ⟨hdP, hrel⟩ := hd
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel
      exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, ?_⟩
      rw [ev_and, ev_pAt0 mem φP P hP]
      refine ⟨d.2, ?_⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons]
      exact (ih (d :> e)).mpr hd

private lemma ev_relativize_congr_fv {V : Type} (mem : V → V → Prop) (φP : SetTheorySemisentence 1)
    (P : V → Prop) (hP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP) :
    ∀ {m : ℕ} (ψ : Semiproposition ℒₛₑₜ m) (e : Fin m → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ ψ.freeVariables, ε₁ x = ε₂ x) →
      (ev mem e ε₁ (relativize φP ψ) ↔ ev mem e ε₂ (relativize φP ψ)) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → tv e ε₁ t = tv e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rfl
    | fvar x => exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro m ψ
  induction ψ with
  | verum => intro _ _ _ _; exact Iff.rfl
  | falsum => intro _ _ _ _; exact Iff.rfl
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [relativize, ev, hvi 0, hvi 1]
    | mem => simp only [relativize, ev, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => simp only [relativize, ev, hvi 0, hvi 1]
    | mem => simp only [relativize, ev, hvi 0, hvi 1]
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all ψ₁ ih =>
    intro e ε₁ ε₂ h
    refine forall_congr' fun d => ?_
    rw [ev_or, ev_or, ev_neg, ev_neg, ev_pAt0 mem φP P hP, ev_pAt0 mem φP P hP]
    exact or_congr Iff.rfl (ih (d :> e) ε₁ ε₂ h)
  | exs ψ₁ ih =>
    intro e ε₁ ε₂ h
    refine exists_congr fun d => ?_
    rw [ev_and, ev_and, ev_pAt0 mem φP P hP, ev_pAt0 mem φP P hP]
    exact and_congr Iff.rfl (ih (d :> e) ε₁ ε₂ h)

private def finSuccN {n : ℕ} (idx : Fin n) : ∀ m : ℕ, Fin (n + m)
  | 0 => idx
  | m + 1 => (finSuccN idx m).succ

private def finCastL (n : ℕ) {m : ℕ} (i : Fin m) : Fin (n + m) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_left m n)⟩

private def vecPrepend {V : Type} : ∀ {n m : ℕ}, (Fin m → V) → (Fin n → V) → (Fin (n + m) → V)
  | _, 0, _, e => e
  | _, _ + 1, a, e => a 0 :> vecPrepend (fun i => a i.succ) e

private lemma vecPrepend_finSuccN {V : Type} {n : ℕ} (idx : Fin n) :
    ∀ {m : ℕ} (a : Fin m → V) (e : Fin n → V),
      vecPrepend a e (finSuccN idx m) = e idx
  | 0, _, _ => rfl
  | _ + 1, a, e => vecPrepend_finSuccN idx (fun i => a i.succ) e

private lemma vecPrepend_finCastL {V : Type} (n : ℕ) :
    ∀ {m : ℕ} (a : Fin m → V) (e : Fin n → V) (i : Fin m),
      vecPrepend a e (finCastL n i) = a i
  | 0, _, _, i => i.elim0
  | m + 1, a, e, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact vecPrepend_finCastL n (fun k => a k.succ) e j

private def ballMemMany {ξ : Type} :
    ∀ {n : ℕ}, Fin n → (m : ℕ) → Semiformula ℒₛₑₜ ξ (n + m) → Semiformula ℒₛₑₜ ξ n
  | _, _, 0, φ => φ
  | _, idx, m + 1, φ =>
    ballMemMany idx m (Semiformula.ballMem (#(finSuccN idx m)) φ)

private lemma ev_ballMemMany {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (idx : Fin n) :
    ∀ (m : ℕ) (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + m)),
      ev mem e ε (ballMemMany idx m φ) ↔
        ∀ a : Fin m → V, (∀ i : Fin m, mem (a i) (e idx)) → ev mem (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemMany]
    rw [ev_ballMemMany mem idx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem] at h1
      have h2 := h1 (a 0)
      change mem (a 0) (vecPrepend (fun i => a i.succ) e (finSuccN idx m)) → _ at h2
      rw [vecPrepend_finSuccN] at h2
      exact h2 (ha 0)
    · intro h a ha
      rw [ev_ballMem]
      intro d hd
      change mem d (vecPrepend a e (finSuccN idx m)) at hd
      rw [vecPrepend_finSuccN] at hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

private def ballMemFvar (kx : ℕ) :
    ∀ {n : ℕ} (m : ℕ), SetTheorySemiproposition (n + m) → SetTheorySemiproposition n
  | _, 0, φ => φ
  | _, m + 1, φ => ballMemFvar kx m (Semiformula.ballMem (&kx) φ)

private lemma ev_ballMemFvar {V : Type} (mem : V → V → Prop) (kx : ℕ) {n : ℕ} :
    ∀ (m : ℕ) (e : Fin n → V) (ε : ℕ → V) (φ : SetTheorySemiproposition (n + m)),
      ev mem e ε (ballMemFvar kx m φ) ↔
        ∀ a : Fin m → V, (∀ i : Fin m, mem (a i) (ε kx)) → ev mem (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemFvar]
    rw [ev_ballMemFvar mem kx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem] at h1
      exact h1 (a 0) (ha 0)
    · intro h a ha
      rw [ev_ballMem]
      intro d hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

private lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h
  rw [ev_exs] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩
  rw [ev_all] at he
  have hy := he y
  rw [ev_neg, ev_mem_op] at hy
  exact hy

private lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_iff, ev_eq_op, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op]
  rfl

private lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_exs] at hxy
  obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩
  rw [ev_all] at hz
  have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op] at hw
  exact hw

private lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op]
  rfl

private lemma zf_inf {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∃ I : V, (∀ e : V, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x : V, mem x I → ∀ x' : V, (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have h := hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I, hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x hx
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op] at h2x'
    exact h2x' hx'

private lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h
  rw [ev_all] at h
  intro x hx
  have h1 := h x
  rw [ev_imp, ev_isNonempty, ev_bexsMem] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩
  rw [ev_ballMem] at hymin
  have hmin := hymin z hz
  rw [ev_neg, ev_mem_op] at hmin
  exact hmin

private lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ ev mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_all] at h1
  have h2 := h1 x
  rw [ev_exs] at h2
  obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i; rfl

private lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, ev mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ ev mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_imp] at h1
  have hdom : ev mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]
    intro x
    rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only
      rw [ev_subst]
      refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> rfl
    · dsimp only at hz
      rw [ev_subst] at hz
      apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> rfl
  have h2 := h1 hdom
  rw [ev_all] at h2
  have h3 := h2 X
  rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3
  refine ⟨Y, fun y => ?_⟩
  rw [ev_all] at hY
  have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> rfl

private lemma no_self_mem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (x : V) : ¬ mem x x := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨m, hms, hmMin⟩ := zf_found hZF s ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs m).mp hms with rfl | rfl <;> exact hmMin m hms

private lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) {x y : V}
    (hxy : mem x y) : ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

private lemma kpair_eval_iff {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (p x y : V) :
    ev mem ![p, x, y] Empty.elim SetTheory.kpair.dfn ↔
      ∃ s d : V, (∀ w, mem w s ↔ w = x) ∧ (∀ w, mem w d ↔ w = x ∨ w = y) ∧
        (∀ w, mem w p ↔ w = s ∨ w = d) := by
  have hExt := zf_ext hZF
  have hPair := zf_pair hZF
  have hDbl : ∀ a b c : V,
      ev mem ![a, b, c] Empty.elim SetTheory.doubleton.dfn ↔ ∀ w, mem w a ↔ w = b ∨ w = c := by
    intro a b c
    unfold SetTheory.doubleton.dfn
    rw [ev_all]
    refine forall_congr' fun w => ?_
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op]
    rfl
  have hSng : ∀ a b : V,
      ev mem ![a, b] Empty.elim SetTheory.singleton.dfn ↔ ∀ w, mem w a ↔ w = b := by
    intro a b
    unfold SetTheory.singleton.dfn
    rw [ev_subst]
    have h1 : (fun i : Fin 3 => tv ![a, b] Empty.elim ((![#0, #1, #1] : Fin 3 → _) i)) = ![a, b, b] := by
      funext i; fin_cases i <;> rfl
    rw [h1, hDbl]
    exact forall_congr' fun w => iff_congr Iff.rfl or_self_iff
  unfold SetTheory.kpair.dfn
  rw [ev_all]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hPair x x
    have hs' : ∀ w, mem w s ↔ w = x := fun w => (hs w).trans or_self_iff
    obtain ⟨d, hd⟩ := hPair x y
    have h1 := h s
    rw [ev_imp, ev_subst] at h1
    have h1v : (fun i : Fin 2 => tv (s :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s, x] := by
      funext i; fin_cases i <;> rfl
    rw [h1v, hSng] at h1
    have h2 := h1 hs'
    rw [ev_all] at h2
    have h3 := h2 d
    rw [ev_imp, ev_subst] at h3
    have h3v : (fun i : Fin 3 => tv (d :> s :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) =
        ![d, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [h3v, hDbl] at h3
    have h4 := h3 hd
    rw [ev_subst] at h4
    have h4v : (fun i : Fin 3 => tv (d :> s :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) =
        ![p, s, d] := by
      funext i; fin_cases i <;> rfl
    rw [h4v, hDbl] at h4
    exact ⟨s, d, hs', hd, h4⟩
  · rintro ⟨s, d, hs, hd, hp⟩ s'
    rw [ev_imp, ev_subst]
    have h1v : (fun i : Fin 2 => tv (s' :> ![p, x, y]) Empty.elim ((![#0, #2] : Fin 2 → _) i)) = ![s', x] := by
      funext i; fin_cases i <;> rfl
    rw [h1v, hSng]
    intro hs'
    have hs_eq : s' = s := (hExt s' s).mpr fun w => (hs' w).trans (hs w).symm
    subst hs_eq
    rw [ev_all]
    intro d'
    rw [ev_imp, ev_subst]
    have h3v : (fun i : Fin 3 => tv (d' :> s' :> ![p, x, y]) Empty.elim ((![#0, #3, #4] : Fin 3 → _) i)) =
        ![d', x, y] := by
      funext i; fin_cases i <;> rfl
    rw [h3v, hDbl]
    intro hd'
    have hd_eq : d' = d := (hExt d' d).mpr fun w => (hd' w).trans (hd w).symm
    subst hd_eq
    rw [ev_subst]
    have h4v : (fun i : Fin 3 => tv (d' :> s' :> ![p, x, y]) Empty.elim ((![#2, #1, #0] : Fin 3 → _) i)) =
        ![p, s', d'] := by
      funext i; fin_cases i <;> rfl
    rw [h4v, hDbl]
    exact hp

private lemma kpair_exists {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (x y : V) :
    ∃ p : V, ev mem ![p, x, y] Empty.elim SetTheory.kpair.dfn := by
  obtain ⟨s, hs⟩ := zf_pair hZF x x
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨p, hp⟩ := zf_pair hZF s d
  exact ⟨p, (kpair_eval_iff hZF p x y).mpr ⟨s, d, fun w => (hs w).trans or_self_iff, hd, hp⟩⟩

private lemma kpair_inj {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) {p a₁ b₁ a₂ b₂ : V}
    (h1 : ev mem ![p, a₁, b₁] Empty.elim SetTheory.kpair.dfn)
    (h2 : ev mem ![p, a₂, b₂] Empty.elim SetTheory.kpair.dfn) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p a₁ b₁).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p a₂ b₂).mp h2
  have ha : a₁ = a₂ := by
    have hs1p : mem s₁ p := (hp₁ s₁).mpr (Or.inl rfl)
    rcases (hp₂ s₁).mp hs1p with rfl | rfl
    · exact (hs₂ a₁).mp ((hs₁ a₁).mpr rfl)
    · exact ((hs₁ a₂).mp ((hd₂ a₂).mpr (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩
  subst ha
  have hsEq : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm
  subst hsEq
  by_cases hb : b₁ = a₁
  · subst hb
    have hd1s : d₁ = s₁ := (hExt d₁ s₁).mpr fun w => (hd₁ w).trans (or_self_iff.trans (hs₁ w).symm)
    subst hd1s
    have hd2p : mem d₂ p := (hp₂ d₂).mpr (Or.inr rfl)
    rcases (hp₁ d₂).mp hd2p with rfl | rfl
    · exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
    · exact ((hs₁ b₂).mp ((hd₂ b₂).mpr (Or.inr rfl))).symm
  · have hd1ne : d₁ ≠ s₁ := fun heq => hb ((hs₁ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)))
    have hd1p : mem d₁ p := (hp₁ d₁).mpr (Or.inr rfl)
    rcases (hp₂ d₁).mp hd1p with heq | heq
    · exact False.elim (hd1ne heq)
    · rcases (hd₂ b₁).mp (heq ▸ (hd₁ b₁).mpr (Or.inr rfl)) with hba | hbb
      · exact False.elim (hb hba)
      · exact hbb

private def isInω : SetTheorySemisentence 1 :=
  ∀¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ SetTheory.IsInductive.dfn) 🡒
      Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])

private lemma ev_isInω {V : Type} {mem : V → V → Prop} (x : V) :
    ev mem ![x] Empty.elim isInω ↔
      ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
        (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
  unfold isInω
  rw [ev_all]
  refine forall_congr' fun J => ?_
  rw [ev_imp, ev_rew, ev_mem_op]
  refine imp_congr ?_ Iff.rfl
  have hJ : (fun i : Fin 1 => tv (J :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![J] := by
    funext i; fin_cases i; rfl
  have hJε : (fun z : Empty => tv (J :> ![x]) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
    funext z; exact z.elim
  rw [hJ, hJε]
  unfold SetTheory.IsInductive.dfn
  rw [ev_and]
  refine and_congr ?_ ?_
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_isEmpty, ev_mem_op]; rfl
  · rw [ev_ballMem]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun u' => ?_
    rw [ev_imp, ev_isSucc, ev_mem_op]; rfl

private lemma exists_omega {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) :
    ∃ ωV : V,
      (∀ x : V, mem x ωV ↔ ev mem ![x] Empty.elim isInω) ∧
      (∀ e : V, (∀ y, ¬ mem y e) → mem e ωV) ∧
      (∀ u : V, mem u ωV → ∀ u' : V, (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' ωV) ∧
      (∀ J : V, (∀ e, (∀ y, ¬ mem y e) → mem e J) →
        (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) →
        ∀ x : V, mem x ωV → mem x J) := by
  obtain ⟨eV, _⟩ := zf_empty hZF
  obtain ⟨I₀, hI₀_emp, hI₀_succ⟩ := zf_inf hZF
  obtain ⟨ωV, hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eV) I₀
  have hemb : ∀ x : V, ev mem ![x] (fun _ : ℕ => eV) (Rew.emb ▹ isInω) ↔ ev mem ![x] Empty.elim isInω := by
    intro x
    rw [ev_rew]
    refine ev_congr mem isInω (funext fun i => by fin_cases i; rfl) (funext fun z => z.elim)
  have hω_iff : ∀ x : V, mem x ωV ↔ ev mem ![x] Empty.elim isInω := by
    intro x
    rw [hωV, hemb]
    exact ⟨fun h => h.2, fun h => ⟨(ev_isInω x).mp h I₀ ⟨hI₀_emp, hI₀_succ⟩, h⟩⟩
  refine ⟨ωV, hω_iff, ?_, ?_, ?_⟩
  · intro e he; exact (hω_iff e).mpr ((ev_isInω e).mpr fun J hJ => hJ.1 e he)
  · intro u hu u' hu'
    exact (hω_iff u').mpr ((ev_isInω u').mpr fun J hJ => hJ.2 u ((ev_isInω u).mp ((hω_iff u).mp hu) J hJ) u' hu')
  · intro J hJ1 hJ2 x hx
    exact (ev_isInω x).mp ((hω_iff x).mp hx) J ⟨hJ1, hJ2⟩

private lemma exists_succ {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) (u : V) :
    ∃ u' : V, ∀ z : V, mem z u' ↔ z = u ∨ mem z u := by
  obtain ⟨s, hs⟩ := zf_pair hZF u u
  obtain ⟨d, hd⟩ := zf_pair hZF s u
  obtain ⟨u', hu'⟩ := zf_union hZF d
  refine ⟨u', fun z => ?_⟩
  rw [hu']
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzu)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨u, (hd u).mpr (Or.inr rfl), hzu⟩

private lemma stage_sup {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    {X Y : V} (hX : S X) (hY : S Y) :
    ∃ Z : V, (Z = X ∨ Z = Y) ∧ S Z ∧ (∀ u, mem u X → mem u Z) ∧ (∀ u, mem u Y → mem u Z) := by
  rcases hTrichS X Y hX hY with rfl | hXY | hYX
  · exact ⟨X, Or.inl rfl, hX, fun _ h => h, fun _ h => h⟩
  · exact ⟨Y, Or.inr rfl, hY, fun u hu => hTransS Y hY u X hXY hu, fun _ h => h⟩
  · exact ⟨X, Or.inl rfl, hX, fun _ h => h, fun u hu => hTransS X hX u Y hYX hu⟩

private lemma stage_sup_fin {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    {C : V} (hCS : ∀ X, mem X C → S X) {X₀ : V} (hX₀C : mem X₀ C) :
    ∀ {m : ℕ} (q : Fin m → V), (∀ i : Fin m, ∃ Z, mem Z C ∧ mem (q i) Z) →
      ∃ Z : V, mem Z C ∧ ∀ i : Fin m, mem (q i) Z
  | 0, _, _ => ⟨X₀, hX₀C, fun i => i.elim0⟩
  | m + 1, q, hq => by
    obtain ⟨Z₁, hZ₁C, hZ₁⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i : Fin m => q i.succ) (fun i => hq i.succ)
    obtain ⟨Z₀, hZ₀C, hq0⟩ := hq 0
    obtain ⟨Z, hZeq, _, hsub0, hsub1⟩ := stage_sup hTransS hTrichS (hCS Z₀ hZ₀C) (hCS Z₁ hZ₁C)
    refine ⟨Z, ?_, fun i => ?_⟩
    · rcases hZeq with rfl | rfl <;> assumption
    · cases i using Fin.cases with
      | zero => exact hsub0 (q 0) hq0
      | succ j => exact hsub1 (q j.succ) (hZ₁ j)

private def scottLeast {ξ : Type} (Φ : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  let ΦW : Semiformula ℒₛₑₜ ξ 3 := Rew.bind ![#1, #0] (fun x => &x) ▹ Φ
  let ΦE : Semiformula ℒₛₑₜ ξ 3 := Rew.bind ![#1, #0] (fun x => &x) ▹ Φ
  let isEmp1 : Semiformula ℒₛₑₜ ξ 2 := Rew.bind ![#1] Empty.elim ▹ isEmpty
  (Φ ⋏ Semiformula.ballMem #1 (∼ΦW)) ⋎ ((∼(∃¹ ΦE)) ⋏ isEmp1)

private lemma ev_scottLeast {V : Type} {mem : V → V → Prop} {ξ : Type}
    (Φ : Semiformula ℒₛₑₜ ξ 2) (ε : ξ → V) (X Z : V) :
    ev mem ![X, Z] ε (scottLeast Φ) ↔
      (ev mem ![X, Z] ε Φ ∧ ∀ W : V, mem W Z → ¬ ev mem ![X, W] ε Φ) ∨
      ((¬ ∃ W : V, ev mem ![X, W] ε Φ) ∧ ∀ y : V, ¬ mem y Z) := by
  unfold scottLeast
  rw [ev_or, ev_and, ev_and, ev_ballMem, ev_neg, ev_exs, ev_rew]
  have hEmp : ev mem ![X, Z] ε (Rew.bind ![#1] Empty.elim ▹ isEmpty) ↔ ∀ y : V, ¬ mem y Z := by
    rw [ev_rew]
    have he1 : (fun i : Fin 1 => tv ![X, Z] ε (Rew.bind ![#1] Empty.elim #i)) = ![Z] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w : Empty => tv ![X, Z] ε (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [he1, hε1]
    unfold isEmpty
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_neg, ev_mem_op]; rfl
  refine or_congr (and_congr Iff.rfl (forall_congr' fun W => imp_congr Iff.rfl ?_))
    (and_congr (not_congr (exists_congr fun W => ?_)) ?_)
  · rw [ev_neg, ev_rew]
    refine not_congr (ev_congr mem Φ (funext fun i => by fin_cases i <;> rfl) (funext fun x => rfl))
  · rw [ev_rew]
    exact ev_congr mem Φ (funext fun i => by fin_cases i <;> rfl) (funext fun x => rfl)
  · exact (ev_rew mem ![X, Z] ε (Rew.bind ![#1] Empty.elim) isEmpty).symm.trans hEmp

private lemma scottLeast_unique {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ) {S : V → Prop}
    (hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X)
    (Φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hΦS : ∀ X Z : V, ev mem ![X, Z] ε Φ → S Z) (X : V) :
    (∃! Z : V, ev mem ![X, Z] ε (scottLeast Φ)) ∧
    ((∃ Z₀ : V, ev mem ![X, Z₀] ε Φ) →
      ∀ Z : V, ev mem ![X, Z] ε (scottLeast Φ) → ev mem ![X, Z] ε Φ) := by
  have hExt := zf_ext hZF
  have hFound := zf_found hZF
  by_cases hex : ∃ Z₀ : V, ev mem ![X, Z₀] ε Φ
  · obtain ⟨Z₀, hZ₀⟩ := hex
    let K : ℕ := Φ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else ε j
    let ΦX : SetTheorySemiproposition 1 := Rew.bind ![&K, #0] (fun j => &j) ▹ Φ
    have hΦX : ∀ W : V, ev mem ![W] ε' ΦX ↔ ev mem ![X, W] ε Φ := by
      intro W
      dsimp only [ΦX]
      rw [ev_rew]
      have he1 : (fun i : Fin 2 => tv ![W] ε' (Rew.bind ![&K, #0] (fun j => &j) #i)) = ![X, W] := by
        funext i; fin_cases i
        · exact if_pos rfl
        · rfl
      rw [he1]
      refine ev_congr_fv mem Φ ![X, W] _ ε fun j hj => ?_
      exact if_neg (ne_of_lt (lt_fvSup_of_mem hj))
    obtain ⟨B, hB⟩ := zf_sep hZF ΦX ε' Z₀
    have hB_iff : ∀ W : V, mem W B ↔ mem W Z₀ ∧ ev mem ![X, W] ε Φ := by
      intro W; rw [hB, hΦX]
    have hMin : ∃ Z : V, ev mem ![X, Z] ε Φ ∧ ∀ W : V, mem W Z → ¬ ev mem ![X, W] ε Φ := by
      by_cases hBne : ∃ W, mem W B
      · obtain ⟨Z, hZB, hZmin⟩ := hFound B hBne
        obtain ⟨hZZ₀, hZΦ⟩ := (hB_iff Z).mp hZB
        refine ⟨Z, hZΦ, fun W hWZ hWΦ => ?_⟩
        have hWZ₀ : mem W Z₀ := hTransS Z₀ (hΦS X Z₀ hZ₀) W Z hZZ₀ hWZ
        exact hZmin W ((hB_iff W).mpr ⟨hWZ₀, hWΦ⟩) hWZ
      · refine ⟨Z₀, hZ₀, fun W hWZ₀ hWΦ => hBne ⟨W, (hB_iff W).mpr ⟨hWZ₀, hWΦ⟩⟩⟩
    obtain ⟨Z, hZΦ, hZmin⟩ := hMin
    have hZls : ev mem ![X, Z] ε (scottLeast Φ) :=
      (ev_scottLeast Φ ε X Z).mpr (Or.inl ⟨hZΦ, hZmin⟩)
    refine ⟨⟨Z, hZls, fun Z' hZ' => ?_⟩, fun _ Z' hZ' => ?_⟩
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, hZ'min⟩ | ⟨hno, _⟩
      · rcases hTrichS Z' Z (hΦS X Z' hZ'Φ) (hΦS X Z hZΦ) with rfl | h1 | h2
        · rfl
        · exact False.elim (hZmin Z' h1 hZ'Φ)
        · exact False.elim (hZ'min Z h2 hZΦ)
      · exact False.elim (hno ⟨Z₀, hZ₀⟩)
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, _⟩ | ⟨hno, _⟩
      · exact hZ'Φ
      · exact False.elim (hno ⟨Z₀, hZ₀⟩)
  · obtain ⟨eV, heV⟩ := zf_empty hZF
    refine ⟨⟨eV, (ev_scottLeast Φ ε X eV).mpr (Or.inr ⟨hex, heV⟩), fun Z' hZ' => ?_⟩,
      fun h => False.elim (hex h)⟩
    rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ, _⟩ | ⟨_, hZ'emp⟩
    · exact False.elim (hex ⟨Z', hZ'Φ⟩)
    · exact (hExt Z' eV).mpr fun w => ⟨fun h => False.elim (hZ'emp w h), fun h => False.elim (heV w h)⟩

private lemma exists_closed_stage {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1)
    (hTransS : ∀ X, ev mem ![X] Empty.elim φS → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, ev mem ![X] Empty.elim φS → ev mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → ev mem ![X] Empty.elim φS) →
      ∃ U, ev mem ![U] Empty.elim φS ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X) :
    let S : V → Prop := fun X => ev mem ![X] Empty.elim φS
    let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
    ∀ (m : ℕ) (χ : SetTheorySemiproposition (m + 1)) (ε : ℕ → {x // P x}) (X : V) (hSX : S X),
      ∃ Z : V, S Z ∧ (∀ u, mem u X → mem u Z) ∧
        ∀ a : Fin m → {x // mem x X},
          (∃ d : {x // P x}, ev (fun x y : {x // P x} => mem x.1 y.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε χ) →
          ∃ d : {x // mem x Z}, ∃ hZ : S Z,
            ev (fun x y : {x // P x} => mem x.1 y.1)
              (⟨d.1, ⟨Z, hZ, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε χ := by
  intro S P m
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ φS) ⋏
        Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
  have hφP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun W => ?_
    rw [ev_and, ev_rew, ev_mem_op]
    have he1 : (fun i : Fin 1 => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![W] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w : Empty => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [he1, hε1]; rfl
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  induction m with
  | zero =>
    intro χ ε X hSX
    by_cases hex : ∃ d : {x // P x}, ev memP (d :> fun i : Fin 0 => i.elim0) ε χ
    · obtain ⟨d, hd⟩ := hex
      obtain ⟨W, hSW, hdW⟩ := d.2
      obtain ⟨Z, _, hSZ, hXZ, hWZ⟩ := stage_sup hTransS hTrichS hSX hSW
      refine ⟨Z, hSZ, hXZ, fun a _ => ⟨⟨d.1, hWZ d.1 hdW⟩, hSZ, ?_⟩⟩
      refine (ev_congr memP χ ?_ rfl).mp hd
      funext i
      cases i using Fin.cases with
      | zero => exact Subtype.ext rfl
      | succ j => exact j.elim0
    · refine ⟨X, hSX, fun _ h => h, fun a h => False.elim (hex ?_)⟩
      obtain ⟨d, hd⟩ := h
      refine ⟨d, (ev_congr memP χ ?_ rfl).mp hd⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  | succ m ih =>
    intro χ ε X hSX
    let K : ℕ := χ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else (ε j).1
    let relChi : SetTheorySemiproposition ((2 + m) + 1) :=
      Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
        fun i : Fin m => #((finCastL 2 i).succ)) (fun j => &j) ▹ relativize φP χ
    let body : SetTheorySemiproposition (2 + m) :=
      (∃¹ (pAt0 φP ⋏ relChi)) 🡒
        Semiformula.bexsMem (#(finSuccN (1 : Fin 2) m)) (pAt0 φP ⋏ relChi)
    let φGood : SetTheorySemiproposition 2 :=
      (Rew.bind ![#1] Empty.elim ▹ φS) ⋏
        ((Rew.bind ![&K, #1] Empty.elim ▹ isSubsetOf) ⋏
          ballMemFvar K m body)
    have hGood_iff : ∀ u Z : V, ev mem ![u, Z] ε' φGood ↔
        S Z ∧ (∀ w, mem w X → mem w Z) ∧
        ∀ a : Fin m → V, (∀ i, mem (a i) X) →
          (∃ d : V, P d ∧ ev mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) →
          (∃ d : V, mem d Z ∧ P d ∧ ev mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) := by
      intro u Z
      dsimp only [φGood]
      rw [ev_and, ev_and, ev_rew, ev_rew, ev_ballMemFvar]
      have hS1 : ev mem (fun i => tv ![u, Z] ε' (Rew.bind ![#1] Empty.elim #i))
          (fun w => tv ![u, Z] ε' (Rew.bind ![#1] Empty.elim &w)) φS ↔ S Z := by
        exact ev_congr mem φS (funext fun i => by fin_cases i; rfl) (funext fun w => w.elim)
      have hSub1 : ev mem (fun i => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim #i))
          (fun w => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim &w)) isSubsetOf ↔
          ∀ w, mem w X → mem w Z := by
        have he1 : (fun i : Fin 2 => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim #i)) = ![X, Z] := by
          funext i; fin_cases i
          · exact if_pos rfl
          · rfl
        have hε1 : (fun w : Empty => tv ![u, Z] ε' (Rew.bind ![&K, #1] Empty.elim &w)) = Empty.elim := by
          funext w; exact w.elim
        rw [he1, hε1]
        unfold isSubsetOf
        rw [ev_ballMem]
        refine forall_congr' fun w => imp_congr Iff.rfl ?_
        rw [ev_mem_op]; rfl
      rw [hS1, hSub1]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => ?_))
      have hεK : ε' K = X := if_pos rfl
      rw [hεK]
      refine imp_congr Iff.rfl ?_
      dsimp only [body]
      rw [ev_imp, ev_exs, ev_bexsMem]
      have hZslot : tv (vecPrepend a ![u, Z]) ε' (#(finSuccN (1 : Fin 2) m)) = Z := by
        change vecPrepend a ![u, Z] (finSuccN (1 : Fin 2) m) = Z
        exact vecPrepend_finSuccN (1 : Fin 2) a ![u, Z]
      rw [hZslot]
      have hInner : ∀ d : V,
          ev mem (d :> vecPrepend a ![u, Z]) ε' (pAt0 φP ⋏ relChi) ↔
            P d ∧ ev mem (d :> u :> a) (fun j => (ε j).1) (relativize φP χ) := by
        intro d
        rw [ev_and, ev_pAt0 mem φP P hφP]
        refine and_congr Iff.rfl ?_
        dsimp only [relChi]
        rw [ev_rew]
        have hev : (fun i : Fin (m + 2) =>
            tv (d :> vecPrepend a ![u, Z]) ε'
              (Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) #i)) =
            (d :> u :> a) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero =>
              change vecPrepend a ![u, Z] (finSuccN (0 : Fin 2) m) = u
              exact vecPrepend_finSuccN (0 : Fin 2) a ![u, Z]
            | succ j =>
              change vecPrepend a ![u, Z] (finCastL 2 j) = a j
              exact vecPrepend_finCastL 2 a ![u, Z] j
        have hεv : (fun j : ℕ =>
            tv (d :> vecPrepend a ![u, Z]) ε'
              (Rew.bind (#0 :> #((finSuccN (0 : Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) &j)) = ε' := by
          funext j; rfl
        rw [hev, hεv]
        exact ev_relativize_congr_fv mem φP P hφP χ (d :> u :> a) ε' (fun j => (ε j).1)
          fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj))
      exact imp_congr (exists_congr fun d => hInner d)
        (exists_congr fun d => and_congr Iff.rfl (hInner d))
    have hΦS : ∀ u Z : V, ev mem ![u, Z] ε' φGood → S Z := fun u Z h => ((hGood_iff u Z).mp h).1
    have hFunc : ∀ u : V, ∃! Z : V, ev mem ![u, Z] ε' (scottLeast φGood) :=
      fun u => (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).1
    obtain ⟨C, hC⟩ := zf_rep hZF (scottLeast φGood) ε' hFunc X
    have hGood_of_mem : ∀ u : V, mem u X → ∃ Z₀ : V, ev mem ![u, Z₀] ε' φGood := by
      intro u huX
      have huP : P u := ⟨X, hSX, huX⟩
      let ε_u : ℕ → {x // P x} := fun j => if j = K then ⟨u, huP⟩ else ε j
      let χ_u : SetTheorySemiproposition (m + 1) :=
        Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun i : Fin m => #(i.succ)) (fun j => &j) ▹ χ
      obtain ⟨Z₀, hSZ₀, hXZ₀, hWit₀⟩ := ih χ_u ε_u X hSX
      refine ⟨Z₀, (hGood_iff u Z₀).mpr ⟨hSZ₀, hXZ₀, fun a haX ⟨d, hdP, hdRel⟩ => ?_⟩⟩
      let aX : Fin m → {x // mem x X} := fun i => ⟨a i, haX i⟩
      have hvec1 : (fun i : Fin (m + 2) =>
          ((⟨d, hdP⟩ :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
          (d :> u :> a) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 => cases i1 using Fin.cases <;> rfl
      rw [← hvec1] at hdRel
      have hdP_eval := (ev_relativize mem φP P hφP _ ε χ).mp hdRel
      have hχu_iff : ∀ d' : {x // P x},
          ev memP (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u χ_u ↔
          ev memP (d' :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) ε χ := by
        intro d'
        dsimp only [χ_u]
        rw [ev_rew]
        have he1 : (fun i : Fin (m + 2) =>
            tv (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u
              (Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) #i)) =
            (d' :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => exact if_pos rfl
            | succ j => rfl
        have hε1 : (fun j : ℕ =>
            tv (d' :> fun j : Fin m => ⟨(aX j).1, ⟨X, hSX, (aX j).2⟩⟩) ε_u
              (Rew.bind (#0 :> (&K : Semiterm ℒₛₑₜ ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) &j)) = ε_u := by
          funext j; rfl
        rw [he1, hε1]
        exact ev_congr_fv memP χ _ ε_u ε fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj))
      obtain ⟨dZ, hSZ₀', hdZ⟩ := hWit₀ aX ⟨⟨d, hdP⟩, (hχu_iff ⟨d, hdP⟩).mpr hdP_eval⟩
      have hdZ_eval := (hχu_iff ⟨dZ.1, ⟨Z₀, hSZ₀', dZ.2⟩⟩).mp hdZ
      have hdZ_rel := (ev_relativize mem φP P hφP _ ε χ).mpr hdZ_eval
      have hvec2 : (fun i : Fin (m + 2) =>
          ((⟨dZ.1, ⟨Z₀, hSZ₀', dZ.2⟩⟩ :> ⟨u, huP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, haX j⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
          (dZ.1 :> u :> a) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 => cases i1 using Fin.cases <;> rfl
      rw [hvec2] at hdZ_rel
      exact ⟨dZ.1, dZ.2, ⟨Z₀, hSZ₀', dZ.2⟩, hdZ_rel⟩
    obtain ⟨sX, hsX⟩ := zf_pair hZF X X
    obtain ⟨dCX, hdCX⟩ := zf_pair hZF sX C
    obtain ⟨C', hC'⟩ := zf_union hZF dCX
    have hC'_iff : ∀ W : V, mem W C' ↔ W = X ∨ mem W C := by
      intro W
      rw [hC']
      constructor
      · rintro ⟨B, hBd, hWB⟩
        rcases (hdCX B).mp hBd with rfl | rfl
        · rcases (hsX W).mp hWB with rfl | rfl <;> exact Or.inl rfl
        · exact Or.inr hWB
      · rintro (rfl | hWC)
        · exact ⟨sX, (hdCX sX).mpr (Or.inl rfl), (hsX _).mpr (Or.inl rfl)⟩
        · exact ⟨C, (hdCX C).mpr (Or.inr rfl), hWC⟩
    have hC'S : ∀ W : V, mem W C' → S W := by
      intro W hWC'
      rcases (hC'_iff W).mp hWC' with rfl | hWC
      · exact hSX
      · obtain ⟨u, huX, hls⟩ := (hC W).mp hWC
        exact hΦS u W ((scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).2 (hGood_of_mem u huX) W hls)
    obtain ⟨U, hSU, hU⟩ := hUnionS C' hC'S
    refine ⟨U, hSU, fun w hwX => (hU w).mpr ⟨X, (hC'_iff X).mpr (Or.inl rfl), hwX⟩, fun a ⟨d, hd⟩ => ?_⟩
    obtain ⟨Zu, hZu_ls, _⟩ := hFunc (a 0).1
    have hZuC : mem Zu C := (hC Zu).mpr ⟨(a 0).1, (a 0).2, hZu_ls⟩
    have hZuGood : ev mem ![(a 0).1, Zu] ε' φGood :=
      (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS (a 0).1).2
        (hGood_of_mem (a 0).1 (a 0).2) Zu hZu_ls
    obtain ⟨_, _, hZuWit⟩ := (hGood_iff (a 0).1 Zu).mp hZuGood
    have hdRel := (ev_relativize mem φP P hφP _ ε χ).mpr hd
    have hvec1 : (fun i : Fin (m + 2) =>
        ((d :> fun j : Fin (m + 1) => ⟨(a j).1, ⟨X, hSX, (a j).2⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
        (d.1 :> (a 0).1 :> fun j : Fin m => (a j.succ).1) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i1 => cases i1 using Fin.cases <;> rfl
    rw [hvec1] at hdRel
    obtain ⟨d', hd'Zu, hd'P, hd'Rel⟩ := hZuWit (fun j => (a j.succ).1) (fun j => (a j.succ).2) ⟨d.1, d.2, hdRel⟩
    have hd'U : mem d' U := (hU d').mpr ⟨Zu, (hC'_iff Zu).mpr (Or.inr hZuC), hd'Zu⟩
    refine ⟨⟨d', hd'U⟩, hSU, ?_⟩
    have hvec2 : (fun i : Fin (m + 2) =>
        ((⟨d', ⟨U, hSU, hd'U⟩⟩ :> fun j : Fin (m + 1) => ⟨(a j).1, ⟨X, hSX, (a j).2⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
        (d' :> (a 0).1 :> fun j : Fin m => (a j.succ).1) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i1 => cases i1 using Fin.cases <;> rfl
    rw [← hvec2] at hd'Rel
    exact (ev_relativize mem φP P hφP _ ε χ).mp hd'Rel

private def witnessList : {m : ℕ} → SetTheorySemisentence m → List (Σ k : ℕ, SetTheorySemisentence (k + 1))
  | _, Semiformula.verum => []
  | _, Semiformula.falsum => []
  | _, Semiformula.rel _ _ => []
  | _, Semiformula.nrel _ _ => []
  | _, Semiformula.and φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | _, Semiformula.or φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | k, Semiformula.all φ => ⟨k, ∼φ⟩ :: witnessList φ
  | k, Semiformula.exs φ => ⟨k, φ⟩ :: witnessList φ

private def closedOne (φP : SetTheorySemisentence 1) {m : ℕ} (χ : SetTheorySemisentence (m + 1)) :
    SetTheorySemisentence 2 :=
  let relChi : SetTheorySemisentence ((2 + m) + 1) :=
    Rew.bind (#0 :> fun i : Fin m => #((finCastL 2 i).succ)) Empty.elim ▹ relativize φP χ
  ballMemMany (0 : Fin 2) m
    ((∃¹ (pAt0 φP ⋏ relChi)) 🡒
      Semiformula.bexsMem (#(finSuccN (1 : Fin 2) m)) (pAt0 φP ⋏ relChi))

private def closedAll (φP : SetTheorySemisentence 1) :
    List (Σ k : ℕ, SetTheorySemisentence (k + 1)) → SetTheorySemisentence 2
  | [] => ⊤
  | ⟨_, χ⟩ :: rest => closedOne φP χ ⋏ closedAll φP rest

private lemma ev_closedOne {V : Type} {mem : V → V → Prop} (φS : SetTheorySemisentence 1)
    (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, ev mem ![W] Empty.elim φS ∧ mem x W) ↔ ev mem ![x] Empty.elim φP)
    {m : ℕ} (χ : SetTheorySemisentence (m + 1)) (X Y : V) (hSX : ev mem ![X] Empty.elim φS)
    (hSY : ev mem ![Y] Empty.elim φS) :
    ev mem ![X, Y] Empty.elim (closedOne φP χ) ↔
      ∀ a : Fin m → {x // mem x X},
        (∃ d : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ) →
        ∃ d : {x // mem x Y},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ := by
  let S : V → Prop := fun W => ev mem ![W] Empty.elim φS
  let P : V → Prop := fun x => ∃ W, S W ∧ mem x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  unfold closedOne
  rw [ev_ballMemMany]
  have hInner : ∀ (a : Fin m → V) (ha : ∀ i, mem (a i) X) (d : V),
      ev mem (d :> vecPrepend a ![X, Y]) Empty.elim
        (pAt0 φP ⋏ (Rew.bind (#0 :> fun i : Fin m => #((finCastL 2 i).succ)) Empty.elim ▹ relativize φP χ)) ↔
      ∃ hdP : P d, ev memP (⟨d, hdP⟩ :> fun i => ⟨a i, ⟨X, hSX, ha i⟩⟩) Empty.elim χ := by
    intro a ha d
    rw [ev_and, ev_pAt0 mem φP P hφP, ev_rew]
    have hev : (fun i : Fin (m + 1) =>
        tv (d :> vecPrepend a ![X, Y]) Empty.elim
          (Rew.bind (#0 :> fun j : Fin m => #((finCastL 2 j).succ)) Empty.elim #i)) = (d :> a) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change vecPrepend a ![X, Y] (finCastL 2 j) = a j
        exact vecPrepend_finCastL 2 a ![X, Y] j
    have hεv : (fun w : Empty =>
        tv (d :> vecPrepend a ![X, Y]) Empty.elim
          (Rew.bind (#0 :> fun j : Fin m => #((finCastL 2 j).succ)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [hev, hεv]
    constructor
    · rintro ⟨hdP, hrel⟩
      refine ⟨hdP, ?_⟩
      have hvec : (fun i : Fin (m + 1) =>
          ((⟨d, hdP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, ha j⟩⟩ : Fin (m + 1) → {x // P x}) i).1) = (d :> a) := by
        funext i; cases i using Fin.cases <;> rfl
      have hεe : (fun w : Empty => (Empty.elim w : {x // P x}).1) = Empty.elim := funext fun w => w.elim
      rw [← hvec, ← hεe] at hrel
      exact (ev_relativize mem φP P hφP _ Empty.elim χ).mp hrel
    · rintro ⟨hdP, hPev⟩
      refine ⟨hdP, ?_⟩
      have hvec : (fun i : Fin (m + 1) =>
          ((⟨d, hdP⟩ :> fun j : Fin m => ⟨a j, ⟨X, hSX, ha j⟩⟩ : Fin (m + 1) → {x // P x}) i).1) = (d :> a) := by
        funext i; cases i using Fin.cases <;> rfl
      have hεe : (fun w : Empty => (Empty.elim w : {x // P x}).1) = Empty.elim := funext fun w => w.elim
      rw [← hvec, ← hεe]
      exact (ev_relativize mem φP P hφP _ Empty.elim χ).mpr hPev
  constructor
  · intro h a ⟨d, hd⟩
    have h1 := h (fun i => (a i).1) (fun i => (a i).2)
    rw [ev_imp, ev_exs, ev_bexsMem] at h1
    have hYslot : tv (vecPrepend (fun i => (a i).1) ![X, Y]) Empty.elim (#(finSuccN (1 : Fin 2) m)) = Y :=
      vecPrepend_finSuccN (1 : Fin 2) (fun i => (a i).1) ![X, Y]
    rw [hYslot] at h1
    obtain ⟨d', hd'Y, hd'in⟩ := h1 ⟨d.1, (hInner (fun i => (a i).1) (fun i => (a i).2) d.1).mpr ⟨d.2, hd⟩⟩
    obtain ⟨_, hd'ev⟩ := (hInner (fun i => (a i).1) (fun i => (a i).2) d').mp hd'in
    exact ⟨⟨d', hd'Y⟩, hd'ev⟩
  · intro h a ha
    rw [ev_imp, ev_exs, ev_bexsMem]
    have hYslot : tv (vecPrepend a ![X, Y]) Empty.elim (#(finSuccN (1 : Fin 2) m)) = Y :=
      vecPrepend_finSuccN (1 : Fin 2) a ![X, Y]
    rw [hYslot]
    rintro ⟨d, hdin⟩
    obtain ⟨hdP, hdev⟩ := (hInner a ha d).mp hdin
    obtain ⟨d', hd'ev⟩ := h (fun i => ⟨a i, ha i⟩) ⟨⟨d, hdP⟩, hdev⟩
    exact ⟨d'.1, d'.2, (hInner a ha d'.1).mpr ⟨⟨Y, hSY, d'.2⟩, hd'ev⟩⟩

private lemma ev_closedAll {V : Type} {mem : V → V → Prop} (φS : SetTheorySemisentence 1)
    (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, ev mem ![W] Empty.elim φS ∧ mem x W) ↔ ev mem ![x] Empty.elim φP)
    (L : List (Σ k : ℕ, SetTheorySemisentence (k + 1))) (X Y : V)
    (hSX : ev mem ![X] Empty.elim φS) (hSY : ev mem ![Y] Empty.elim φS) :
    ev mem ![X, Y] Empty.elim (closedAll φP L) ↔
      ∀ p ∈ L, ∀ a : Fin p.1 → {x // mem x X},
        (∃ d : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim p.2) →
        ∃ d : {x // mem x Y},
          ev (fun u v : {x // ∃ W, ev mem ![W] Empty.elim φS ∧ mem x W} => mem u.1 v.1)
            (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim p.2 := by
  induction L with
  | nil =>
    simp only [closedAll, ev_verum, List.not_mem_nil, false_implies, forall_const]
  | cons hd tl ih =>
    rcases hd with ⟨m, χ⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Y hSX hSY, ih]
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h1
      · exact h2 p htl
    · intro h
      exact ⟨h ⟨m, χ⟩ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

private lemma exists_closedAll_stage {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1) (φP : SetTheorySemisentence 1)
    (hφP : ∀ x : V, (∃ W, ev mem ![W] Empty.elim φS ∧ mem x W) ↔ ev mem ![x] Empty.elim φP)
    (hTransS : ∀ X, ev mem ![X] Empty.elim φS → ∀ u v, mem v X → mem u v → mem u X)
    (hTrichS : ∀ X Y, ev mem ![X] Empty.elim φS → ev mem ![Y] Empty.elim φS → X = Y ∨ mem X Y ∨ mem Y X)
    (hUnionS : ∀ C, (∀ X, mem X C → ev mem ![X] Empty.elim φS) →
      ∃ U, ev mem ![U] Empty.elim φS ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X)
    (L : List (Σ k : ℕ, SetTheorySemisentence (k + 1))) (X : V) (hSX : ev mem ![X] Empty.elim φS) :
    ∃ Z : V, ev mem ![Z] Empty.elim φS ∧ (∀ u, mem u X → mem u Z) ∧
      ev mem ![X, Z] Empty.elim (closedAll φP L) := by
  let S : V → Prop := fun W => ev mem ![W] Empty.elim φS
  let P : V → Prop := fun x => ∃ W, S W ∧ mem x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  induction L with
  | nil => exact ⟨X, hSX, fun _ h => h, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, χ⟩
    obtain ⟨Z₁, hSZ₁, hXZ₁, hCl₁⟩ := ih
    have hZ₂_ex : ∃ Z₂ : V, S Z₂ ∧ (∀ u, mem u X → mem u Z₂) ∧
        ev mem ![X, Z₂] Empty.elim (closedOne φP χ) := by
      by_cases hPne : ∃ p0 : V, P p0
      · obtain ⟨p0, hp0⟩ := hPne
        let ε0 : ℕ → {x // P x} := fun _ => ⟨p0, hp0⟩
        obtain ⟨Z₂, hSZ₂, hXZ₂, hWit⟩ :=
          exists_closed_stage hZF φS hTransS hTrichS hUnionS m (Rew.emb ▹ χ) ε0 X hSX
        refine ⟨Z₂, hSZ₂, hXZ₂, (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mpr fun a ⟨d, hd⟩ => ?_⟩
        have hemb : ∀ d' : {x // P x},
            ev memP (d' :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) ε0 (Rew.emb ▹ χ) ↔
            ev memP (d' :> fun i => ⟨(a i).1, ⟨X, hSX, (a i).2⟩⟩) Empty.elim χ := by
          intro d'
          rw [ev_rew]
          exact ev_congr memP χ (funext fun i => rfl) (funext fun w => w.elim)
        obtain ⟨dZ, _, hdZ⟩ := hWit a ⟨d, (hemb d).mpr hd⟩
        exact ⟨dZ, (hemb ⟨dZ.1, ⟨Z₂, hSZ₂, dZ.2⟩⟩).mp hdZ⟩
      · refine ⟨X, hSX, fun _ h => h, (ev_closedOne φS φP hφP χ X X hSX hSX).mpr fun _ ⟨d, _⟩ => ?_⟩
        exact False.elim (hPne ⟨d.1, d.2⟩)
    obtain ⟨Z₂, hSZ₂, hXZ₂, hCl₂⟩ := hZ₂_ex
    obtain ⟨Z, _, hSZ, hZ₁Z, hZ₂Z⟩ := stage_sup hTransS hTrichS hSZ₁ hSZ₂
    refine ⟨Z, hSZ, fun u hu => hZ₁Z u (hXZ₁ u hu), ?_⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Z hSX hSZ, ev_closedAll φS φP hφP tl X Z hSX hSZ]
    refine ⟨fun a h => ?_, fun p hp a h => ?_⟩
    · obtain ⟨d, hd⟩ := (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mp hCl₂ a h
      exact ⟨⟨d.1, hZ₂Z d.1 d.2⟩, hd⟩
    · obtain ⟨d, hd⟩ := (ev_closedAll φS φP hφP tl X Z₁ hSX hSZ₁).mp hCl₁ p hp a h
      exact ⟨⟨d.1, hZ₁Z d.1 d.2⟩, hd⟩

private def isAttempt (φNext : SetTheorySemisentence 2) : SetTheorySemiproposition 2 :=
  let cBase : SetTheorySemiproposition 2 :=
    ∀¹ ((Rew.bind ![#0] Empty.elim ▹ isEmpty) 🡒
      Semiformula.bexsMem #1 (Rew.bind ![#0, #1, (&0 : Semiterm ℒₛₑₜ ℕ 4)] Empty.elim ▹ SetTheory.kpair.dfn))
  let cStep : SetTheorySemiproposition 2 :=
    Semiformula.ballMem #1
      (∀¹ ((Semiformula.bexsMem #2 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (∀¹ ((Rew.bind ![#0, #2] Empty.elim ▹ isSucc) 🡒
          (∀¹ ((Rew.bind ![#2, #0] Empty.elim ▹ φNext) 🡒
            Semiformula.bexsMem #4 (Rew.bind ![#0, #2, #1] Empty.elim ▹ SetTheory.kpair.dfn)))))))
  let cUniq : SetTheorySemiproposition 2 :=
    ∀¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2]) ⋎
         (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2])) 🡒
      ∀¹ (∀¹ ((Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #2] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        (Semiformula.bexsMem #3 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #0])))
  cBase ⋏ (cStep ⋏ cUniq)

private lemma ev_isAttempt {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2)
    (X₀ f n : V) :
    ev mem ![f, n] (fun _ => X₀) (isAttempt φNext) ↔
      (∀ e : V, (∀ y, ¬ mem y e) → ∃ p, mem p f ∧ ev mem ![p, e, X₀] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ k : V, mem k n → ∀ y : V, (∃ p, mem p f ∧ ev mem ![p, k, y] Empty.elim SetTheory.kpair.dfn) →
        ∀ k' : V, (∀ z, mem z k' ↔ z = k ∨ mem z k) →
        ∀ y' : V, ev mem ![y, y'] Empty.elim φNext →
          ∃ p', mem p' f ∧ ev mem ![p', k', y'] Empty.elim SetTheory.kpair.dfn) ∧
      (∀ k : V, (k = n ∨ mem k n) → ∀ y₁ y₂ : V,
        (∃ p, mem p f ∧ ev mem ![p, k, y₁] Empty.elim SetTheory.kpair.dfn) →
        (∃ p, mem p f ∧ ev mem ![p, k, y₂] Empty.elim SetTheory.kpair.dfn) → y₁ = y₂) := by
  unfold isAttempt
  rw [ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_rew, ev_bexsMem]
    refine imp_congr ?_ (exists_congr fun p => and_congr Iff.rfl ?_)
    · have he1 : (fun i : Fin 1 => tv (e :> ![f, n]) (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim #i)) = ![e] := by
        funext i; fin_cases i; rfl
      have hε1 : (fun w : Empty => tv (e :> ![f, n]) (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]
      unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op]; rfl
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
  · rw [ev_ballMem]
    refine forall_congr' fun k => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_imp, ev_bexsMem]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) ?_
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
    · rw [ev_all]
      refine forall_congr' fun k' => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr ?_ ?_
      · have he1 : (fun i : Fin 2 => tv (k' :> y :> k :> ![f, n]) (fun _ : ℕ => X₀)
            (Rew.bind ![#0, #2] Empty.elim #i)) = ![k', k] := by funext i; fin_cases i <;> rfl
        have hε1 : (fun w : Empty => tv (k' :> y :> k :> ![f, n]) (fun _ : ℕ => X₀)
            (Rew.bind ![#0, #2] Empty.elim &w)) = Empty.elim := by funext w; exact w.elim
        rw [he1, hε1]
        unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
        rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]; rfl
      · rw [ev_all]
        refine forall_congr' fun y' => ?_
        rw [ev_imp, ev_rew, ev_bexsMem]
        refine imp_congr (ev_congr mem φNext (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim))
          (exists_congr fun p' => and_congr Iff.rfl ?_)
        rw [ev_rew]
        exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
  · rw [ev_all]
    refine forall_congr' fun k => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op]
    refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun y₁ => ?_
    rw [ev_all]; refine forall_congr' fun y₂ => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
    · rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)

private def φIter (φNext : SetTheorySemisentence 2) : SetTheorySemiproposition 2 :=
  ∃¹ ((Rew.bind ![#0, #1] (fun j => &j) ▹ isAttempt φNext) ⋏
      Semiformula.bexsMem #0 (Rew.bind ![#0, #2, #3] Empty.elim ▹ SetTheory.kpair.dfn))

private lemma ev_φIter {V : Type} {mem : V → V → Prop} (φNext : SetTheorySemisentence 2)
    (X₀ n y : V) :
    ev mem ![n, y] (fun _ => X₀) (φIter φNext) ↔
      ∃ f : V, ev mem ![f, n] (fun _ => X₀) (isAttempt φNext) ∧
        ∃ p : V, mem p f ∧ ev mem ![p, n, y] Empty.elim SetTheory.kpair.dfn := by
  unfold φIter
  rw [ev_exs]
  refine exists_congr fun f => ?_
  rw [ev_and, ev_rew, ev_bexsMem]
  refine and_congr (ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl))
    (exists_congr fun p => and_congr Iff.rfl ?_)
  rw [ev_rew]
  exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)

private def φInd (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2) :
    SetTheorySemiproposition 1 :=
  ∃¹ (∃¹ (
    (Rew.bind ![#1, #2] (fun j => &j) ▹ isAttempt φNext) ⋏
    (Semiformula.ballMem #1
      (∃¹ (∃¹ (((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#1, #5]) ⋎
                (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #5])) ⋏
               (Rew.bind ![#2, #1, #0] Empty.elim ▹ SetTheory.kpair.dfn))))) ⋏
    (Semiformula.bexsMem #1 (Rew.bind ![#0, #3, #1] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
    (Rew.bind ![#0] Empty.elim ▹ φS) ⋏
    (∀¹ ((Rew.bind ![#0, #3] (fun j => &j) ▹ isAttempt φNext) 🡒
      ((Semiformula.bexsMem #0 (Rew.bind ![#0, #4, #2] Empty.elim ▹ SetTheory.kpair.dfn)) ⋏
       (∀¹ ((Semiformula.bexsMem #1 (Rew.bind ![#0, #5, #1] Empty.elim ▹ SetTheory.kpair.dfn)) 🡒
         Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2])))))))

private lemma ev_φInd {V : Type} {mem : V → V → Prop}
    (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2) (X₀ n : V) :
    ev mem ![n] (fun _ => X₀) (φInd φS φNext) ↔
      ∃ f y : V,
        ev mem ![f, n] (fun _ => X₀) (isAttempt φNext) ∧
        (∀ p, mem p f → ∃ k w, (k = n ∨ mem k n) ∧ ev mem ![p, k, w] Empty.elim SetTheory.kpair.dfn) ∧
        (∃ p, mem p f ∧ ev mem ![p, n, y] Empty.elim SetTheory.kpair.dfn) ∧
        ev mem ![y] Empty.elim φS ∧
        (∀ f', ev mem ![f', n] (fun _ => X₀) (isAttempt φNext) →
          (∃ p, mem p f' ∧ ev mem ![p, n, y] Empty.elim SetTheory.kpair.dfn) ∧
          (∀ y', (∃ p, mem p f' ∧ ev mem ![p, n, y'] Empty.elim SetTheory.kpair.dfn) → y' = y)) := by
  unfold φInd
  rw [ev_exs]; refine exists_congr fun f => ?_
  rw [ev_exs]; refine exists_congr fun y => ?_
  rw [ev_and, ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [ev_rew]
    exact ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl)
  · rw [ev_ballMem]; refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [ev_exs]; refine exists_congr fun k => ?_
    rw [ev_exs]; refine exists_congr fun w => ?_
    rw [ev_and, ev_or, ev_eq_op, ev_mem_op, ev_rew]
    exact and_congr Iff.rfl (ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim))
  · rw [ev_bexsMem]; refine exists_congr fun p => and_congr Iff.rfl ?_
    rw [ev_rew]
    exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim)
  · rw [ev_rew]
    exact ev_congr mem φS (funext fun i => by fin_cases i; rfl) (funext fun z => z.elim)
  · rw [ev_all]; refine forall_congr' fun f' => ?_
    rw [ev_imp, ev_rew, ev_and]
    refine imp_congr
      (ev_congr mem (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl))
      (and_congr ?_ ?_)
    · rw [ev_bexsMem]; refine exists_congr fun p => and_congr Iff.rfl ?_
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim)
    · rw [ev_all]; refine forall_congr' fun y' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr mem SetTheory.kpair.dfn (funext fun i => by fin_cases i <;> rfl) (funext fun z => z.elim)

private lemma iter_omega_chain {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim ψ)
    (φS : SetTheorySemisentence 1) (φNext : SetTheorySemisentence 2)
    (hNextFunc : ∀ X : V, ∃! Y : V, ev mem ![X, Y] Empty.elim φNext)
    (hNextStage : ∀ X Y : V, ev mem ![X] Empty.elim φS → ev mem ![X, Y] Empty.elim φNext →
      ev mem ![Y] Empty.elim φS)
    (X₀ : V) (hX₀ : ev mem ![X₀] Empty.elim φS) :
    ∃ C : V, mem X₀ C ∧ (∀ Z : V, mem Z C → ev mem ![Z] Empty.elim φS) ∧
      (∀ Z Y : V, mem Z C → ev mem ![Z, Y] Empty.elim φNext → mem Y C) := by
  have hExt := zf_ext hZF
  obtain ⟨eV, heV⟩ := zf_empty hZF
  obtain ⟨ωV, hω_iff, hω_emp, hω_succ, hω_ind⟩ := exists_omega hZF
  obtain ⟨J, hJ⟩ := zf_sep hZF (φInd φS φNext) (fun _ => X₀) ωV
  have hJ_iff : ∀ n : V, mem n J ↔ mem n ωV ∧ ev mem ![n] (fun _ => X₀) (φInd φS φNext) := hJ
  have hJ_emp : ∀ e : V, (∀ y, ¬ mem y e) → mem e J := by
    intro e he
    refine (hJ_iff e).mpr ⟨hω_emp e he, (ev_φInd φS φNext X₀ e).mpr ?_⟩
    obtain ⟨p0, hp0⟩ := kpair_exists hZF e X₀
    obtain ⟨f0, hf0⟩ := zf_pair hZF p0 p0
    have hf0_iff : ∀ q : V, mem q f0 ↔ q = p0 := fun q => (hf0 q).trans or_self_iff
    have hf0_att : ev mem ![f0, e] (fun _ => X₀) (isAttempt φNext) := by
      rw [ev_isAttempt]
      refine ⟨?_, ?_, ?_⟩
      · intro e' he'
        have heq : e' = e := (hExt e' e).mpr fun z => ⟨fun h => False.elim (he' z h), fun h => False.elim (he z h)⟩
        subst heq
        exact ⟨p0, (hf0_iff p0).mpr rfl, hp0⟩
      · intro k hk; exact False.elim (he k hk)
      · intro k _ y₁ y₂ ⟨p1, hp1, hk1⟩ ⟨p2, hp2, hk2⟩
        rw [(hf0_iff p1).mp hp1] at hk1
        rw [(hf0_iff p2).mp hp2] at hk2
        exact (kpair_inj hZF hk1 hk2).2
    refine ⟨f0, X₀, hf0_att, ?_, ⟨p0, (hf0_iff p0).mpr rfl, hp0⟩, hX₀, ?_⟩
    · intro p hp
      rw [(hf0_iff p).mp hp]
      exact ⟨e, X₀, Or.inl rfl, hp0⟩
    · intro f' hf'
      obtain ⟨hBase, _, hUniq⟩ := (ev_isAttempt φNext X₀ f' e).mp hf'
      have h0 : ∃ p, mem p f' ∧ ev mem ![p, e, X₀] Empty.elim SetTheory.kpair.dfn := hBase e he
      exact ⟨h0, fun y' hy' => hUniq e (Or.inl rfl) y' X₀ hy' h0⟩
  have hJ_succ : ∀ n : V, mem n J → ∀ n' : V, (∀ z, mem z n' ↔ z = n ∨ mem z n) → mem n' J := by
    intro n hnJ n' hn'
    obtain ⟨hnω, hnInd⟩ := (hJ_iff n).mp hnJ
    obtain ⟨f, y, hf_att, hf_dom, ⟨pn, hpnf, hpnk⟩, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp hnInd
    obtain ⟨y', hy'Next, hy'Uniq⟩ := hNextFunc y
    have hy'S : ev mem ![y'] Empty.elim φS := hNextStage y y' hyS hy'Next
    have hn'_ne_n : n' ≠ n := fun h => no_self_mem hZF n (h ▸ (hn' n).mpr (Or.inl rfl))
    have hn'_nmem_n : ¬ mem n' n := no_two_cycle hZF ((hn' n).mpr (Or.inl rfl))
    obtain ⟨p', hp'k⟩ := kpair_exists hZF n' y'
    obtain ⟨sp', hsp'⟩ := zf_pair hZF p' p'
    obtain ⟨dfp, hdfp⟩ := zf_pair hZF sp' f
    obtain ⟨f', hf'⟩ := zf_union hZF dfp
    have hf'_iff : ∀ q : V, mem q f' ↔ q = p' ∨ mem q f := by
      intro q
      rw [hf']
      constructor
      · rintro ⟨w, hwd, hqw⟩
        rcases (hdfp w).mp hwd with rfl | rfl
        · rcases (hsp' q).mp hqw with rfl | rfl <;> exact Or.inl rfl
        · exact Or.inr hqw
      · rintro (rfl | hqf)
        · exact ⟨sp', (hdfp sp').mpr (Or.inl rfl), (hsp' _).mpr (Or.inl rfl)⟩
        · exact ⟨f, (hdfp f).mpr (Or.inr rfl), hqf⟩
    have hf'_att : ev mem ![f', n'] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ f n).mp hf_att
      rw [ev_isAttempt]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        obtain ⟨p, hpf, hpk⟩ := hBase e he
        exact ⟨p, (hf'_iff p).mpr (Or.inr hpf), hpk⟩
      · intro k hkn' u ⟨p, hpf', hpk⟩ k' hk' u' hu'Next
        have hk_ne_n' : k ≠ n' := fun h => no_self_mem hZF n' (h ▸ hkn')
        have hpf : mem p f := by
          rcases (hf'_iff p).mp hpf' with rfl | hpf
          · exact False.elim (hk_ne_n' (kpair_inj hZF hpk hp'k).1)
          · exact hpf
        rcases (hn' k).mp hkn' with rfl | hkn
        · have hu_eq : u = y := hUniq k (Or.inl rfl) u y ⟨p, hpf, hpk⟩ ⟨pn, hpnf, hpnk⟩
          subst hu_eq
          have hk'_eq : k' = n' := (hExt k' n').mpr fun z => (hk' z).trans (hn' z).symm
          subst hk'_eq
          have hu'_eq : u' = y' := hy'Uniq u' hu'Next
          subst hu'_eq
          exact ⟨p', (hf'_iff p').mpr (Or.inl rfl), hp'k⟩
        · obtain ⟨q, hqf, hqk⟩ := hStep k hkn u ⟨p, hpf, hpk⟩ k' hk' u' hu'Next
          exact ⟨q, (hf'_iff q).mpr (Or.inr hqf), hqk⟩
      · intro k hkn' u₁ u₂ ⟨p1, hp1f', hp1k⟩ ⟨p2, hp2f', hp2k⟩
        rcases hkn' with rfl | hkn'
        · have hp1_eq : p1 = p' := by
            rcases (hf'_iff p1).mp hp1f' with rfl | hp1f
            · rfl
            · obtain ⟨k0, w0, hk0, hp1k0⟩ := hf_dom p1 hp1f
              have hkeq : k = k0 := (kpair_inj hZF hp1k hp1k0).1
              subst hkeq
              rcases hk0 with h1 | h2
              · exact False.elim (hn'_ne_n h1)
              · exact False.elim (hn'_nmem_n h2)
          have hp2_eq : p2 = p' := by
            rcases (hf'_iff p2).mp hp2f' with rfl | hp2f
            · rfl
            · obtain ⟨k0, w0, hk0, hp2k0⟩ := hf_dom p2 hp2f
              have hkeq : k = k0 := (kpair_inj hZF hp2k hp2k0).1
              subst hkeq
              rcases hk0 with h1 | h2
              · exact False.elim (hn'_ne_n h1)
              · exact False.elim (hn'_nmem_n h2)
          subst hp1_eq hp2_eq
          exact (kpair_inj hZF hp1k hp2k).2
        · have hk_ne_n' : k ≠ n' := fun h => no_self_mem hZF n' (h ▸ hkn')
          have hp1f : mem p1 f := by
            rcases (hf'_iff p1).mp hp1f' with rfl | hp1f
            · exact False.elim (hk_ne_n' (kpair_inj hZF hp1k hp'k).1)
            · exact hp1f
          have hp2f : mem p2 f := by
            rcases (hf'_iff p2).mp hp2f' with rfl | hp2f
            · exact False.elim (hk_ne_n' (kpair_inj hZF hp2k hp'k).1)
            · exact hp2f
          exact hUniq k ((hn' k).mp hkn') u₁ u₂ ⟨p1, hp1f, hp1k⟩ ⟨p2, hp2f, hp2k⟩
    refine (hJ_iff n').mpr ⟨hω_succ n hnω n' hn', (ev_φInd φS φNext X₀ n').mpr ?_⟩
    refine ⟨f', y', hf'_att, ?_, ⟨p', (hf'_iff p').mpr (Or.inl rfl), hp'k⟩, hy'S, ?_⟩
    · intro p hp
      rcases (hf'_iff p).mp hp with rfl | hpf
      · exact ⟨n', y', Or.inl rfl, hp'k⟩
      · obtain ⟨k0, w0, hk0, hpk0⟩ := hf_dom p hpf
        exact ⟨k0, w0, Or.inr ((hn' k0).mpr hk0), hpk0⟩
    · intro g hg_att
      have hg_att_n : ev mem ![g, n] (fun _ => X₀) (isAttempt φNext) := by
        obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
        rw [ev_isAttempt]
        exact ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
          fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩
      obtain ⟨hgn, _⟩ := hUniqN g hg_att_n
      obtain ⟨_, hStepG, hUniqG⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
      have hgn' : ∃ p, mem p g ∧ ev mem ![p, n', y'] Empty.elim SetTheory.kpair.dfn :=
        hStepG n ((hn' n).mpr (Or.inl rfl)) y hgn n' hn' y' hy'Next
      exact ⟨hgn', fun z hz => hUniqG n' (Or.inl rfl) z y' hz hgn'⟩
  have hω_ind_all : ∀ n : V, mem n ωV → ev mem ![n] (fun _ => X₀) (φInd φS φNext) :=
    fun n hn => ((hJ_iff n).mp (hω_ind J hJ_emp hJ_succ n hn)).2
  let φChain : SetTheorySemiproposition 2 :=
    ((Rew.bind ![#0] Empty.elim ▹ isInω) ⋏ φIter φNext) ⋎
    ((∼(Rew.bind ![#0] Empty.elim ▹ isInω)) ⋏ (Rew.bind ![#1] Empty.elim ▹ isEmpty))
  have hChain_iff : ∀ n y : V, ev mem ![n, y] (fun _ => X₀) φChain ↔
      (mem n ωV ∧ ev mem ![n, y] (fun _ => X₀) (φIter φNext)) ∨
      (¬ mem n ωV ∧ ∀ z : V, ¬ mem z y) := by
    intro n y
    dsimp only [φChain]
    rw [ev_or, ev_and, ev_and, ev_neg, ev_rew, ev_rew]
    have hIn : ev mem (fun i => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim #i))
        (fun w => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#0] Empty.elim &w)) isInω ↔ mem n ωV := by
      rw [hω_iff]
      exact ev_congr mem isInω (funext fun i => by fin_cases i; rfl) (funext fun w => w.elim)
    have hEmp : ev mem (fun i => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim #i))
        (fun w => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim &w)) isEmpty ↔
        ∀ z : V, ¬ mem z y := by
      have he1 : (fun i : Fin 1 => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim #i)) = ![y] := by
        funext i; fin_cases i; rfl
      have hε1 : (fun w : Empty => tv ![n, y] (fun _ : ℕ => X₀) (Rew.bind ![#1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]
      unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op]; rfl
    rw [hIn, hEmp]
  have hChainFunc : ∀ n : V, ∃! y : V, ev mem ![n, y] (fun _ => X₀) φChain := by
    intro n
    by_cases hnω : mem n ωV
    · obtain ⟨f, y, hf_att, _, hfy, _, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
      refine ⟨y, (hChain_iff n y).mpr (Or.inl ⟨hnω, (ev_φIter φNext X₀ n y).mpr ⟨f, hf_att, hfy⟩⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨_, hIter⟩ | ⟨hno, _⟩
      · obtain ⟨f', hf'_att, hfz⟩ := (ev_φIter φNext X₀ n z).mp hIter
        exact (hUniqN f' hf'_att).2 z hfz
      · exact False.elim (hno hnω)
    · refine ⟨eV, (hChain_iff n eV).mpr (Or.inr ⟨hnω, heV⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨hyes, _⟩ | ⟨_, hzEmp⟩
      · exact False.elim (hnω hyes)
      · exact (hExt z eV).mpr fun w => ⟨fun h => False.elim (hzEmp w h), fun h => False.elim (heV w h)⟩
  obtain ⟨C, hC⟩ := zf_rep hZF φChain (fun _ => X₀) hChainFunc ωV
  have hC_iff : ∀ Z : V, mem Z C ↔ ∃ n : V, mem n ωV ∧ ev mem ![n, Z] (fun _ => X₀) (φIter φNext) := by
    intro Z
    rw [hC]
    refine exists_congr fun n => ?_
    constructor
    · rintro ⟨hnω, hCh⟩
      rcases (hChain_iff n Z).mp hCh with ⟨_, hIt⟩ | ⟨hno, _⟩
      · exact ⟨hnω, hIt⟩
      · exact False.elim (hno hnω)
    · rintro ⟨hnω, hIt⟩
      exact ⟨hnω, (hChain_iff n Z).mpr (Or.inl ⟨hnω, hIt⟩)⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · 
    have heω : mem eV ωV := hω_emp eV heV
    obtain ⟨f, y, hf_att, _, hfy, _, _⟩ := (ev_φInd φS φNext X₀ eV).mp (hω_ind_all eV heω)
    obtain ⟨hBase, _, hUniq⟩ := (ev_isAttempt φNext X₀ f eV).mp hf_att
    have hyX₀ : y = X₀ := hUniq eV (Or.inl rfl) y X₀ hfy (hBase eV heV)
    rw [← hyX₀]
    exact (hC_iff y).mpr ⟨eV, heω, (ev_φIter φNext X₀ eV y).mpr ⟨f, hf_att, hfy⟩⟩
  · 
    intro Z hZC
    obtain ⟨n, hnω, hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨_, y, _, _, _, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨f', hf'_att, hf'Z⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy : Z = y := (hUniqN f' hf'_att).2 Z hf'Z
    rw [hZy]; exact hyS
  · 
    intro Z Y hZC hNextZY
    obtain ⟨n, hnω, hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨n', hn'⟩ := exists_succ hZF n
    have hn'ω : mem n' ωV := hω_succ n hnω n' hn'
    obtain ⟨f', y', hf'_att, _, _, _, _⟩ := (ev_φInd φS φNext X₀ n').mp (hω_ind_all n' hn'ω)
    have hf'_att_n : ev mem ![f', n] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase, hStep, hUniq⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
      rw [ev_isAttempt]
      exact ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
        fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩
    obtain ⟨_, y0, _, _, _, _, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨fZ, hfZ_att, hfZZ⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy0 : Z = y0 := (hUniqN fZ hfZ_att).2 Z hfZZ
    subst hZy0
    have hf'Z : ∃ p, mem p f' ∧ ev mem ![p, n, Z] Empty.elim SetTheory.kpair.dfn := (hUniqN f' hf'_att_n).1
    obtain ⟨_, hStep', _⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
    have hf'Y : ∃ p, mem p f' ∧ ev mem ![p, n', Y] Empty.elim SetTheory.kpair.dfn :=
      hStep' n ((hn' n).mpr (Or.inl rfl)) Z hf'Z n' hn' Y hNextZY
    exact (hC_iff Y).mpr ⟨n', hn'ω, (ev_φIter φNext X₀ n' Y).mpr ⟨f', hf'_att, hf'Y⟩⟩

private lemma tarski_vaught {V : Type} {mem : V → V → Prop} {S : V → Prop}
    (Y : V) (hY : S Y) :
    let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
    ∀ {m : ℕ} (φ : SetTheorySemisentence m),
      (∀ p ∈ witnessList φ, ∀ q : Fin p.1 → {x // mem x Y},
        (∃ d : {x // P x}, ev (fun a b : {x // P x} => mem a.1 b.1)
          (d :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim p.2) →
        ∃ d : {x // mem x Y}, ev (fun a b : {x // P x} => mem a.1 b.1)
          (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim p.2) →
      ∀ q : Fin m → {x // mem x Y},
        ev (fun a b : {x // mem x Y} => mem a.1 b.1) q Empty.elim φ ↔
        ev (fun a b : {x // P x} => mem a.1 b.1)
          (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ := by
  intro P
  let memY : {x // mem x Y} → {x // mem x Y} → Prop := fun a b => mem a.1 b.1
  let memP : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  have htv : ∀ {m : ℕ} (q : Fin m → {x // mem x Y}) (t : Semiterm ℒₛₑₜ Empty m),
      (tv q Empty.elim t).1 = (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim t).1 := by
    intro m q t
    cases t with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ _; exact Iff.rfl
  | falsum => intro _ _; exact Iff.rfl
  | rel r v =>
    intro _ q
    cases r with
    | eq =>
      change tv q Empty.elim (v 0) = tv q Empty.elim (v 1) ↔
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0) =
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)
      rw [Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem =>
      change mem (tv q Empty.elim (v 0)).1 (tv q Empty.elim (v 1)).1 ↔
        mem (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0)).1
            (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)).1
      rw [htv q (v 0), htv q (v 1)]
  | nrel r v =>
    intro _ q
    cases r with
    | eq =>
      change tv q Empty.elim (v 0) ≠ tv q Empty.elim (v 1) ↔
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0) ≠
        tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)
      rw [ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem =>
      change ¬ mem (tv q Empty.elim (v 0)).1 (tv q Empty.elim (v 1)).1 ↔
        ¬ mem (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 0)).1
              (tv (fun i => (⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩ : {x // P x})) Empty.elim (v 1)).1
      rw [htv q (v 0), htv q (v 1)]
  | and φ₁ φ₂ ih1 ih2 =>
    intro hw q
    exact and_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | or φ₁ φ₂ ih1 ih2 =>
    intro hw q
    exact or_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | all φ₁ ih =>
    intro hw q
    have hih : ∀ d : {x // mem x Y},
        ev memY (d :> q) Empty.elim φ₁ ↔
        ev memP (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ := by
      intro d
      refine (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (d :> q)).trans ?_
      refine ev_congr memP φ₁ ?_ rfl
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · intro hAll d
      by_contra hnd
      have hneg : ev memP (d :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim (∼φ₁) :=
        (ev_neg memP _ Empty.elim φ₁).mpr hnd
      obtain ⟨dY, hdY⟩ := hw ⟨_, ∼φ₁⟩ (List.mem_cons_self ..) q ⟨d, hneg⟩
      have hndY : ¬ ev memP (⟨dY.1, ⟨Y, hY, dY.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ :=
        (ev_neg memP _ Empty.elim φ₁).mp hdY
      exact hndY ((hih dY).mp (hAll dY))
    · intro hAll d
      exact (hih d).mpr (hAll ⟨d.1, ⟨Y, hY, d.2⟩⟩)
  | exs φ₁ ih =>
    intro hw q
    have hih : ∀ d : {x // mem x Y},
        ev memY (d :> q) Empty.elim φ₁ ↔
        ev memP (⟨d.1, ⟨Y, hY, d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim φ₁ := by
      intro d
      refine (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (d :> q)).trans ?_
      refine ev_congr memP φ₁ ?_ rfl
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨⟨d.1, ⟨Y, hY, d.2⟩⟩, (hih d).mp hd⟩
    · rintro ⟨d, hd⟩
      obtain ⟨dY, hdY⟩ := hw ⟨_, φ₁⟩ (List.mem_cons_self ..) q ⟨d, hd⟩
      exact ⟨dY, (hih dY).mpr hdY⟩

private def ReflProp : Prop :=
  let ev (V : Type) (mem : V → V → Prop) {m : ℕ} (e : Fin m → V)
      (φ : SetTheorySemisentence m) : Prop :=
    let tv {n : ℕ} (e : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
      @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
    @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
      (fun _ => True) (fun _ => False)
      (fun r v e => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => mem (tv e (w 0)) (tv e (w 1))) _ r v)
      (fun r v e => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
        (fun w => tv e (w 0) = tv e (w 1)) (fun w => mem (tv e (w 0)) (tv e (w 1))) _ r v)
      (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
      (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) m φ e
  ∀ (V : Type) (mem : V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V mem Fin.elim0 ψ) →
    ∀ φS : SetTheorySemisentence 1,
      let S (X : V) : Prop := ev V mem ![X] φS
      let P (x : V) : Prop := ∃ X, S X ∧ mem x X
      (∀ X, S X → ∀ u v, mem v X → mem u v → mem u X) →
      (∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X) →
      (∀ C, (∀ X, mem X C → S X) → ∃ U, S U ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X) →
      (∀ A, (∀ a, mem a A → P a) → ∃ X, S X ∧ ∀ a, mem a A → mem a X) →
      ∀ (k : ℕ) (ψ : SetTheorySemisentence k) (X₀ : V), S X₀ →
        ∃ Y, ∃ hY : S Y, (∀ u, mem u X₀ → mem u Y) ∧
          ∀ q : Fin k → {x // mem x Y},
            ev {x // mem x Y} (fun a b => mem a.1 b.1) q ψ ↔
            ev {x // P x} (fun a b => mem a.1 b.1)
              (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) ψ

private theorem refl_main : ReflProp := by
  intro V mem hZF_sat φS S_raw P_raw hTransS_raw hTrichS_raw hUnionS_raw _ k ψ X₀ hX₀_raw
  have hZF : ∀ σ ∈ 𝗭𝗙, ev mem Fin.elim0 Empty.elim σ := fun σ hσ =>
    (ev_eq_raw mem σ Fin.elim0).mpr (hZF_sat σ hσ)
  let S : V → Prop := fun X => ev mem ![X] Empty.elim φS
  let P : V → Prop := fun x => ∃ X, S X ∧ mem x X
  have hS_raw : ∀ X : V, S X ↔ S_raw X := fun X => ev_eq_raw mem φS ![X]
  have hTransS : ∀ X, S X → ∀ u v, mem v X → mem u v → mem u X :=
    fun X hX => hTransS_raw X ((hS_raw X).mp hX)
  have hTrichS : ∀ X Y, S X → S Y → X = Y ∨ mem X Y ∨ mem Y X :=
    fun X Y hX hY => hTrichS_raw X Y ((hS_raw X).mp hX) ((hS_raw Y).mp hY)
  have hUnionS : ∀ C, (∀ X, mem X C → S X) → ∃ U, S U ∧ ∀ z, mem z U ↔ ∃ X, mem X C ∧ mem z X := by
    intro C hC
    obtain ⟨U, hU, hUz⟩ := hUnionS_raw C fun X hXC => (hS_raw X).mp (hC X hXC)
    exact ⟨U, (hS_raw U).mpr hU, hUz⟩
  have hX₀ : S X₀ := (hS_raw X₀).mpr hX₀_raw
  
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ φS) ⋏
        Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
  have hφP : ∀ x : V, P x ↔ ev mem ![x] Empty.elim φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun W => ?_
    rw [ev_and, ev_rew, ev_mem_op]
    have he1 : (fun i : Fin 1 => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![W] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w : Empty => tv (W :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &w)) = Empty.elim := by
      funext w; exact w.elim
    rw [he1, hε1]; rfl
  let L := witnessList ψ
  let φGood : SetTheorySemisentence 2 :=
    (Rew.bind ![#1] Empty.elim ▹ φS) ⋏
      ((Rew.bind ![#0, #1] Empty.elim ▹ isSubsetOf) ⋏ closedAll φP L)
  have hGood_iff : ∀ X Z : V, ev mem ![X, Z] Empty.elim φGood ↔
      S Z ∧ (∀ u, mem u X → mem u Z) ∧ ev mem ![X, Z] Empty.elim (closedAll φP L) := by
    intro X Z
    dsimp only [φGood]
    rw [ev_and, ev_and, ev_rew, ev_rew]
    have hS1 : ev mem (fun i => tv ![X, Z] Empty.elim (Rew.bind ![#1] Empty.elim #i))
        (fun w => tv ![X, Z] Empty.elim (Rew.bind ![#1] Empty.elim &w)) φS ↔ S Z :=
      ev_congr mem φS (funext fun i => by fin_cases i; rfl) (funext fun w => w.elim)
    have hSub1 : ev mem (fun i => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim #i))
        (fun w => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) isSubsetOf ↔
        ∀ u, mem u X → mem u Z := by
      have he1 : (fun i : Fin 2 => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim #i)) = ![X, Z] := by
        funext i; fin_cases i <;> rfl
      have hε1 : (fun w : Empty => tv ![X, Z] Empty.elim (Rew.bind ![#0, #1] Empty.elim &w)) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1]
      unfold isSubsetOf; rw [ev_ballMem]
      refine forall_congr' fun u => imp_congr Iff.rfl ?_
      rw [ev_mem_op]; rfl
    rw [hS1, hSub1]
  let φNext : SetTheorySemisentence 2 := scottLeast φGood
  have hGoodEmb : ∀ X Z : V,
      ev mem ![X, Z] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) ↔ ev mem ![X, Z] Empty.elim φGood := by
    intro X Z
    rw [ev_rew]
    exact ev_congr mem φGood (funext fun i => by fin_cases i <;> rfl) (funext fun w => w.elim)
  have hNextEmb : ∀ X Z : V,
      ev mem ![X, Z] (fun _ : ℕ => X₀) (scottLeast (Rew.emb ▹ φGood)) ↔
      ev mem ![X, Z] Empty.elim φNext := by
    intro X Z
    rw [ev_scottLeast, ev_scottLeast]
    simp_rw [hGoodEmb]
  have hΦS : ∀ X Z : V, ev mem ![X, Z] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) → S Z :=
    fun X Z h => ((hGood_iff X Z).mp ((hGoodEmb X Z).mp h)).1
  have hNextFunc : ∀ X : V, ∃! Z : V, ev mem ![X, Z] Empty.elim φNext := by
    intro X
    obtain ⟨Z, hZ, hUniq⟩ := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).1
    exact ⟨Z, (hNextEmb X Z).mp hZ, fun Z' hZ' => hUniq Z' ((hNextEmb X Z').mpr hZ')⟩
  have hNextProps : ∀ X Z : V, S X → ev mem ![X, Z] Empty.elim φNext →
      S Z ∧ (∀ u, mem u X → mem u Z) ∧ ev mem ![X, Z] Empty.elim (closedAll φP L) := by
    intro X Z hSX hNext
    obtain ⟨Z₀, hSZ₀, hXZ₀, hCl₀⟩ := exists_closedAll_stage hZF φS φP hφP hTransS hTrichS hUnionS L X hSX
    have hex : ∃ Z₀ : V, ev mem ![X, Z₀] (fun _ : ℕ => X₀) (Rew.emb ▹ φGood) :=
      ⟨Z₀, (hGoodEmb X Z₀).mpr ((hGood_iff X Z₀).mpr ⟨hSZ₀, hXZ₀, hCl₀⟩)⟩
    have hG := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).2
      hex Z ((hNextEmb X Z).mpr hNext)
    exact (hGood_iff X Z).mp ((hGoodEmb X Z).mp hG)
  
  obtain ⟨C, hX₀C, hCS, hCNext⟩ :=
    iter_omega_chain hZF φS φNext hNextFunc (fun X Z hSX hN => (hNextProps X Z hSX hN).1) X₀ hX₀
  obtain ⟨Y, hSY, hY_iff⟩ := hUnionS C hCS
  have hY_raw := (hS_raw Y).mp hSY
  refine ⟨Y, hY_raw, fun u hu => (hY_iff u).mpr ⟨X₀, hX₀C, hu⟩, fun q => ?_⟩
  
  have hWitY : ∀ p ∈ L, ∀ q' : Fin p.1 → {x // mem x Y},
      (∃ d : {x // P x}, ev (fun a b : {x // P x} => mem a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Y, hSY, (q' i).2⟩⟩) Empty.elim p.2) →
      ∃ d : {x // mem x Y}, ev (fun a b : {x // P x} => mem a.1 b.1)
        (⟨d.1, ⟨Y, hSY, d.2⟩⟩ :> fun i => ⟨(q' i).1, ⟨Y, hSY, (q' i).2⟩⟩) Empty.elim p.2 := by
    intro p hp q' ⟨d, hd⟩
    obtain ⟨Z, hZC, hqZ⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i => (q' i).1) (fun i => (hY_iff (q' i).1).mp (q' i).2)
    have hSZ : S Z := hCS Z hZC
    obtain ⟨Z', hNextZZ', _⟩ := hNextFunc Z
    have hZ'C : mem Z' C := hCNext Z Z' hZC hNextZZ'
    obtain ⟨hSZ', _, hCl'⟩ := hNextProps Z Z' hSZ hNextZZ'
    have hAll := (ev_closedAll φS φP hφP L Z Z' hSZ hSZ').mp hCl' p hp
      (fun i => ⟨(q' i).1, hqZ i⟩)
    have hdZ : ev (fun a b : {x // P x} => mem a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Z, hSZ, hqZ i⟩⟩) Empty.elim p.2 := by
      refine (ev_congr _ p.2 ?_ rfl).mp hd
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Subtype.ext rfl
    obtain ⟨d', hd'⟩ := hAll ⟨d, hdZ⟩
    have hd'Y : mem d'.1 Y := (hY_iff d'.1).mpr ⟨Z', hZ'C, d'.2⟩
    refine ⟨⟨d'.1, hd'Y⟩, ?_⟩
    refine (ev_congr _ p.2 ?_ rfl).mp hd'
    funext i; cases i using Fin.cases with
    | zero => exact Subtype.ext rfl
    | succ j => exact Subtype.ext rfl
  have hTV := tarski_vaught Y hSY ψ hWitY q
  have hP_eq : P = P_raw :=
    funext fun x => propext (exists_congr fun X => and_congr (hS_raw X) Iff.rfl)
  have hRawP : ∀ (Q : V → Prop) (hQ : P = Q) (hYQ : ∀ i : Fin k, Q (q i).1),
      ev (fun a b : {x // P x} => mem a.1 b.1)
        (fun i => ⟨(q i).1, ⟨Y, hSY, (q i).2⟩⟩) Empty.elim ψ ↔
      (let tv' {n : ℕ} (e : Fin n → {x // Q x}) : Semiterm ℒₛₑₜ Empty n → {x // Q x} :=
        @Semiterm.rec ℒₛₑₜ Empty n (fun _ => {x // Q x}) e Empty.elim (fun {_} f _ _ => f.elim)
       @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → {x // Q x}) → Prop)
        (fun _ => True) (fun _ => False)
        (fun r v e => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
          (fun w => tv' e (w 0) = tv' e (w 1)) (fun w => mem (tv' e (w 0)).1 (tv' e (w 1)).1) _ r v)
        (fun r v e => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
          (fun w => tv' e (w 0) = tv' e (w 1)) (fun w => mem (tv' e (w 0)).1 (tv' e (w 1)).1) _ r v)
        (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
        (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) k ψ
          (fun i => ⟨(q i).1, hYQ i⟩)) := by
    intro Q hQ hYQ
    subst hQ
    exact ev_eq_raw (fun a b : {x // P x} => mem a.1 b.1) ψ _
  exact ((ev_eq_raw (fun a b : {x // mem x Y} => mem a.1 b.1) ψ q).symm.trans hTV).trans
    (hRawP P_raw hP_eq (fun i => ⟨Y, hY_raw, (q i).2⟩))

end Refl

namespace ZFClosure

private lemma exTv : ∃ tv : ∀ {V : Type} {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) →
      Semiterm ℒₛₑₜ ξ n → V,
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n),
      tv e ε (Semiterm.bvar i) = e i) ∧
    (∀ {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ),
      tv e ε (Semiterm.fvar x) = ε x) :=
  ⟨fun {_} {_} {_} e ε t => match t with
      | Semiterm.bvar i => e i
      | Semiterm.fvar x => ε x
      | Semiterm.func f _ => (f : Empty).elim,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private lemma tv_bvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (i : Fin n) :
    exTv.choose e ε (Semiterm.bvar i) = e i := exTv.choose_spec.1 e ε i

private lemma tv_fvar {V : Type} {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (x : ξ) :
    exTv.choose e ε (Semiterm.fvar x) = ε x := exTv.choose_spec.2 e ε x

private lemma exEv : ∃ ev : ∀ {V : Type}, (V → V → Prop) →
      ∀ {ξ : Type} {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop,
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V),
      ev mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) = exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
        mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
        exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1)) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (v : Fin 2 → Semiterm ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
        ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1))) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.and φ ψ) ↔ ev mem e ε φ ∧ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ ψ : Semiformula ℒₛₑₜ ξ n),
      ev mem e ε (Semiformula.or φ ψ) ↔ ev mem e ε φ ∨ ev mem e ε ψ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.all φ) ↔ ∀ d : V, ev mem (d :> e) ε φ) ∧
    (∀ {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ} (e : Fin n → V) (ε : ξ → V)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)),
      ev mem e ε (Semiformula.exs φ) ↔ ∃ d : V, ev mem (d :> e) ε φ) :=
  ⟨fun {V} mem {ξ} {n} e ε φ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun m _ => (Fin m → V) → Prop)
        (fun {_} _ => True)
        (fun {_} _ => False)
        (fun {m k} r v e' =>
          @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {m k} r v e' =>
          ¬ @Language.Set.Rel.rec (fun k' _ => (Fin k' → Semiterm ℒₛₑₜ ξ m) → Prop)
            (fun w => exTv.choose e' ε (w 0) = exTv.choose e' ε (w 1))
            (fun w => mem (exTv.choose e' ε (w 0)) (exTv.choose e' ε (w 1))) k r v)
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∧ ih2 e')
        (fun {_} _ _ ih1 ih2 e' => ih1 e' ∨ ih2 e')
        (fun {_} _ ih e' => ∀ d : V, ih (d :> e'))
        (fun {_} _ ih e' => ∃ d : V, ih (d :> e'))
        n φ e,
    fun {_} _ {_} {_} _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ _ => Iff.rfl,
    fun {_} _ {_} {_} _ _ _ => Iff.rfl, fun {_} _ {_} {_} _ _ _ => Iff.rfl⟩

private lemma ev_verum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True :=
  exEv.choose_spec.1 mem e ε

private lemma ev_verum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.verum : Semiformula ℒₛₑₜ ξ n) ↔ True :=
  exEv.choose_spec.1 mem e ε

private lemma ev_falsum {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 mem e ε

private lemma ev_falsum_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    exEv.choose mem e ε (Semiformula.falsum : Semiformula ℒₛₑₜ ξ n) ↔ False :=
  exEv.choose_spec.2.1 mem e ε

private lemma ev_rel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) = exTv.choose e ε (v 1) :=
  exEv.choose_spec.2.2.1 mem e ε v

private lemma ev_rel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔
      mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) :=
  exEv.choose_spec.2.2.2.1 mem e ε v

private lemma ev_nrel_eq {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔
      exTv.choose e ε (v 0) ≠ exTv.choose e ε (v 1) :=
  exEv.choose_spec.2.2.2.2.1 mem e ε v

private lemma ev_nrel_mem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔
      ¬ mem (exTv.choose e ε (v 0)) (exTv.choose e ε (v 1)) :=
  exEv.choose_spec.2.2.2.2.2.1 mem e ε v

private lemma ev_and {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋏ ψ) ↔
      exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_and_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.and φ ψ) ↔
      exEv.choose mem e ε φ ∧ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ ⋎ ψ) ↔
      exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_or_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.or φ ψ) ↔
      exEv.choose mem e ε φ ∨ exEv.choose mem e ε ψ :=
  exEv.choose_spec.2.2.2.2.2.2.2.1 mem e ε φ ψ

private lemma ev_all {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∀¹ φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_all_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.all φ) ↔ ∀ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.1 mem e ε φ

private lemma ev_exs {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹ φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_exs_raw {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.exs φ) ↔ ∃ d : V, exEv.choose mem (d :> e) ε φ :=
  exEv.choose_spec.2.2.2.2.2.2.2.2.2 mem e ε φ

private lemma ev_eq_raw {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiformula ℒₛₑₜ Empty m) (e : Fin m → V),
      exEv.choose mem e Empty.elim φ ↔
        let tv {n : ℕ} (e' : Fin n → V) : Semiterm ℒₛₑₜ Empty n → V :=
          @Semiterm.rec ℒₛₑₜ Empty n (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim)
        @Semiformula.rec ℒₛₑₜ Empty (fun n _ => (Fin n → V) → Prop)
          (fun _ => True) (fun _ => False)
          (fun r v e' => @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun r v e' => ¬ @Language.Set.Rel.rec (fun k _ => (Fin k → Semiterm ℒₛₑₜ Empty _) → Prop)
            (fun w => tv e' (w 0) = tv e' (w 1)) (fun w => mem (tv e' (w 0)) (tv e' (w 1))) _ r v)
          (fun _ _ a b e' => a e' ∧ b e') (fun _ _ a b e' => a e' ∨ b e')
          (fun _ a e' => ∀ d, a (d :> e')) (fun _ a e' => ∃ d, a (d :> e')) m φ e := by
  have htv : ∀ {k : ℕ} (e' : Fin k → V) (t : Semiterm ℒₛₑₜ Empty k),
      exTv.choose e' Empty.elim t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' Empty.elim (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => exact tv_bvar e' Empty.elim i
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact ev_verum_raw mem e Empty.elim
  | falsum => intro e; exact ev_falsum_raw mem e Empty.elim
  | rel r v =>
    intro e
    cases r with
    | eq => simp only [ev_rel_eq, htv]
    | mem => simp only [ev_rel_mem, htv]
  | nrel r v =>
    intro e
    cases r with
    | eq => simp only [ev_nrel_eq, htv]
    | mem => simp only [ev_nrel_mem, htv]
  | and φ ψ ih1 ih2 =>
    intro e
    exact (ev_and_raw mem e Empty.elim φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 =>
    intro e
    exact (ev_or_raw mem e Empty.elim φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih =>
    intro e
    exact (ev_all_raw mem e Empty.elim φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih =>
    intro e
    exact (ev_exs_raw mem e Empty.elim φ).trans (exists_congr fun d => ih (d :> e))

private lemma ev_neg {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      exEv.choose mem e ε (∼φ) ↔ ¬ exEv.choose mem e ε φ
  | _, e, ε, Semiformula.verum => by
      change exEv.choose mem e ε Semiformula.falsum ↔ _
      rw [ev_falsum_raw, ev_verum_raw]; simp
  | _, e, ε, Semiformula.falsum => by
      change exEv.choose mem e ε Semiformula.verum ↔ _
      rw [ev_verum_raw, ev_falsum_raw]; simp
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq v) ↔ _
      rw [ev_nrel_eq, ev_rel_eq]
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem v) ↔ _
      rw [ev_nrel_mem, ev_rel_mem]
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq v) ↔ _
      rw [ev_rel_eq, ev_nrel_eq]; exact not_not.symm
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem v) ↔ _
      rw [ev_rel_mem, ev_nrel_mem]; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (∼φ) (∼ψ)) ↔ _
      rw [ev_or_raw, ev_and_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (∼φ) (∼ψ)) ↔ _
      rw [ev_and_raw, ev_or_raw, ev_neg mem e ε φ, ev_neg mem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.exs (∼φ)) ↔ _
      rw [ev_exs_raw, ev_all_raw]
      simp_rw [ev_neg mem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.all (∼φ)) ↔ _
      rw [ev_all_raw, ev_exs_raw]
      simp_rw [ev_neg mem _ ε φ]
      exact not_exists.symm

private lemma ev_imp {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡒 ψ) ↔ (exEv.choose mem e ε φ → exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε (∼φ ⋎ ψ) ↔ _
  rw [ev_or, ev_neg, imp_iff_not_or]

private lemma ev_iff {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (φ 🡘 ψ) ↔ (exEv.choose mem e ε φ ↔ exEv.choose mem e ε ψ) := by
  change exEv.choose mem e ε ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
  rw [ev_and, ev_imp, ev_imp]
  exact iff_iff_implies_and_implies.symm

private lemma tv_rew {V : Type} {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    exTv.choose e ε (ω t) =
      exTv.choose (fun i => exTv.choose e ε (ω #i)) (fun x => exTv.choose e ε (ω &x)) t := by
  cases t with
  | bvar i => rw [tv_bvar]
  | fvar x => rw [tv_fvar]
  | func f _ => exact (f : Empty).elim

private lemma tv_bShift {V : Type} {ξ : Type} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    exTv.choose (d :> e) ε (Rew.bShift t) = exTv.choose e ε t := by
  cases t with
  | bvar i => exact (tv_bvar (d :> e) ε i.succ).trans (tv_bvar e ε i).symm
  | fvar x => exact (tv_fvar (d :> e) ε x).trans (tv_fvar e ε x).symm
  | func f _ => exact (f : Empty).elim

private lemma ev_congr {V : Type} (mem : V → V → Prop) {ξ : Type}
    {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n)
    (he : e₁ = e₂) (hε : ε₁ = ε₂) :
    exEv.choose mem e₁ ε₁ φ ↔ exEv.choose mem e₂ ε₂ φ := by
  subst he hε; rfl

private lemma ev_rew {V : Type} (mem : V → V → Prop) {ξ₁ ξ₂ : Type} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      exEv.choose mem e ε (ω ▹ φ) ↔
        exEv.choose mem (fun i => exTv.choose e ε (ω #i))
          (fun x => exTv.choose e ε (ω &x)) φ
  | _, _, e, ε, _, Semiformula.verum => by
      change exEv.choose mem e ε Semiformula.verum ↔ _
      rw [ev_verum_raw, ev_verum_raw]
  | _, _, e, ε, _, Semiformula.falsum => by
      change exEv.choose mem e ε Semiformula.falsum ↔ _
      rw [ev_falsum_raw, ev_falsum_raw]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_rel_eq, ev_rel_eq, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.rel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_rel_mem, ev_rel_mem, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.eq (ω ∘ v)) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change exEv.choose mem e ε (Semiformula.nrel Language.Set.Rel.mem (ω ∘ v)) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, Function.comp_apply, Function.comp_apply,
        tv_rew e ε ω (v 0), tv_rew e ε ω (v 1)]
  | _, _, e, ε, ω, Semiformula.and φ ψ => by
      change exEv.choose mem e ε (Semiformula.and (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_and_raw, ev_and_raw]
      exact and_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ => by
      change exEv.choose mem e ε (Semiformula.or (ω ▹ φ) (ω ▹ ψ)) ↔ _
      rw [ev_or_raw, ev_or_raw]
      exact or_congr (ev_rew mem e ε ω φ) (ev_rew mem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change exEv.choose mem e ε (Semiformula.all (ω.q ▹ φ)) ↔ _
      rw [ev_all_raw, ev_all_raw]
      refine forall_congr' fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i =>
          change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i)
          exact tv_bShift d e ε _
      · funext x
        change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x)
        exact tv_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change exEv.choose mem e ε (Semiformula.exs (ω.q ▹ φ)) ↔ _
      rw [ev_exs_raw, ev_exs_raw]
      refine exists_congr fun d => (ev_rew mem (d :> e) ε ω.q φ).trans ?_
      refine ev_congr mem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar (d :> e) ε 0
        | succ i =>
          change exTv.choose (d :> e) ε (Rew.bShift (ω #i)) = exTv.choose e ε (ω #i)
          exact tv_bShift d e ε _
      · funext x
        change exTv.choose (d :> e) ε (Rew.bShift (ω &x)) = exTv.choose e ε (ω &x)
        exact tv_bShift d e ε _

private lemma ev_subst {V : Type} (mem : V → V → Prop) {ξ : Type} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    exEv.choose mem e ε (φ ⇜ v) ↔
      exEv.choose mem (fun i => exTv.choose e ε (v i)) ε φ := by
  change exEv.choose mem e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]
  refine ev_congr mem φ rfl ?_
  funext x
  exact tv_fvar e ε x

private lemma ev_eq_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
      exTv.choose e ε t = exTv.choose e ε u := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq Semiterm.bvar) ↔ _
  rw [ev_rel_eq, tv_bvar, tv_bvar]
  change exTv.choose _ _ (#0) = exTv.choose _ _ (#1) ↔ _
  rw [tv_bvar, tv_bvar]
  rfl

private lemma ev_mem_op {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t u : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose mem e ε (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
      mem (exTv.choose e ε t) (exTv.choose e ε u) := by
  unfold Semiformula.Operator.operator
  rw [ev_subst, ev_rew]
  change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem Semiterm.bvar) ↔ _
  rw [ev_rel_mem, tv_bvar, tv_bvar]
  change mem (exTv.choose _ _ (#0)) (exTv.choose _ _ (#1)) ↔ _
  rw [tv_bvar, tv_bvar]
  rfl

private lemma ev_ballMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (exTv.choose e ε t) → exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.ballMem ball
  rw [ev_all]
  refine forall_congr' fun d => ?_
  rw [ev_imp, ev_mem_op, tv_bvar, tv_bShift]
  rfl

private lemma ev_bexsMem {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (exTv.choose e ε t) ∧ exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.bexsMem bexs
  rw [ev_exs]
  refine exists_congr fun d => ?_
  rw [ev_and, ev_mem_op, tv_bvar, tv_bShift]
  rfl

private lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹! φ) ↔ ∃! d : V, exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) =>
      exTv.choose (y :> e) ε
        ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i
    cases i using Fin.cases with
    | zero => exact tv_bvar (y :> e) ε 0
    | succ j => exact tv_bvar (y :> e) ε j.succ
  rw [h1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op, tv_bvar, tv_bvar]
  have h2 : (fun i : Fin (n + 1) =>
      exTv.choose (z :> y :> e) ε
        ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i
    cases i using Fin.cases with
    | zero => exact tv_bvar (z :> y :> e) ε 0
    | succ j => exact tv_bvar (z :> y :> e) ε j.succ.succ
  rw [h2]
  rfl

private lemma ev_isSubsetOf {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSubsetOf ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) → mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]
  unfold isSubsetOf
  rw [ev_ballMem]
  refine forall_congr' fun z => imp_congr (by rw [tv_bvar]; rfl) ?_
  rw [ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma ev_isEmpty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isEmpty ⇜ ![t]) ↔
      ∀ y : V, ¬ mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]
  unfold isEmpty
  rw [ev_all]
  refine forall_congr' fun y => ?_
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma ev_isNonempty {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isNonempty ⇜ ![t]) ↔
      ∃ y : V, mem y (exTv.choose e Empty.elim t) := by
  rw [ev_subst]
  unfold isNonempty
  rw [ev_exs]
  refine exists_congr fun y => ?_
  rw [ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma ev_isSucc {V : Type} (mem : V → V → Prop) {n : ℕ}
    (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n) :
    exEv.choose mem e Empty.elim (isSucc ⇜ ![t, u]) ↔
      ∀ z : V, mem z (exTv.choose e Empty.elim t) ↔
        z = exTv.choose e Empty.elim u ∨ mem z (exTv.choose e Empty.elim u) := by
  rw [ev_subst]
  unfold isSucc
  rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
  rfl

private lemma ev_congr_fv {V : Type} (mem : V → V → Prop) :
    ∀ {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (exEv.choose mem e ε₁ φ ↔ exEv.choose mem e ε₂ φ) := by
  have htv : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) (e : Fin n → V) (ε₁ ε₂ : ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) →
      exTv.choose e ε₁ t = exTv.choose e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x =>
      rw [tv_fvar, tv_fvar]
      exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro n φ
  induction φ with
  | verum => intro e ε₁ ε₂ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => intro e ε₁ ε₂ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, hvi 0, hvi 1]
    | mem => rw [ev_rel_mem, ev_rel_mem, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, exTv.choose e ε₁ (v i) = exTv.choose e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, hvi 0, hvi 1]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, hvi 0, hvi 1]
  | and φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    rw [ev_and_raw, ev_and_raw]
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or φ ψ ih1 ih2 =>
    intro e ε₁ ε₂ h
    rw [ev_or_raw, ev_or_raw]
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all φ ih =>
    intro e ε₁ ε₂ h
    rw [ev_all_raw, ev_all_raw]
    exact forall_congr' fun d => ih (d :> e) ε₁ ε₂ h
  | exs φ ih =>
    intro e ε₁ ε₂ h
    rw [ev_exs_raw, ev_exs_raw]
    exact exists_congr fun d => ih (d :> e) ε₁ ε₂ h

private lemma lt_fvSup_of_mem {n : ℕ} {φ : Semiproposition ℒₛₑₜ n} {x : ℕ}
    (hx : x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

private lemma ev_toEmpty {V : Type} (mem : V → V → Prop) :
    ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exEv.choose mem e Empty.elim (φ.toEmpty h) ↔ exEv.choose mem e ε φ := by
  have htv : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (e : Fin m → V) (ε : ℕ → V),
      exTv.choose e Empty.elim (t.toEmpty ht) = exTv.choose e ε t := by
    intro m t ht e ε
    cases t with
    | bvar i => rw [Semiterm.toEmpty, tv_bvar, tv_bvar]
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ e ε; rw [Semiformula.toEmpty, ev_verum, ev_verum_raw]
  | falsum => intro _ e ε; rw [Semiformula.toEmpty, ev_falsum, ev_falsum_raw]
  | rel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.eq _) ↔ _
      rw [ev_rel_eq, ev_rel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem =>
      change exEv.choose mem e Empty.elim (Semiformula.rel Language.Set.Rel.mem _) ↔ _
      rw [ev_rel_mem, ev_rel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | nrel r v =>
    intro h e ε
    have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
      Finset.subset_empty.mp
        (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
    cases r with
    | eq =>
      change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.eq _) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
    | mem =>
      change exEv.choose mem e Empty.elim (Semiformula.nrel Language.Set.Rel.mem _) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, htv (v 0) (hvi 0) e ε, htv (v 1) (hvi 1) e ε]
  | and φ ψ ih1 ih2 =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.and _ _) ↔ _
    rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | or φ ψ ih1 ih2 =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.or _ _) ↔ _
    rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 (Finset.union_eq_empty.mp h).1 e ε) (ih2 (Finset.union_eq_empty.mp h).2 e ε)
  | all φ ih =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.all _) ↔ _
    rw [ev_all_raw, ev_all_raw]
    exact forall_congr' fun d => ih h (d :> e) ε
  | exs φ ih =>
    intro h e ε
    change exEv.choose mem e Empty.elim (Semiformula.exs _) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    exact exists_congr fun d => ih h (d :> e) ε

private lemma ev_allClosure_iff {V : Type} (mem : V → V → Prop) {ξ : Type} :
    ∀ {k : ℕ} (φ : Semiformula ℒₛₑₜ ξ k) (ε : ξ → V),
      exEv.choose mem Fin.elim0 ε (∀¹* φ) ↔ ∀ b : Fin k → V, exEv.choose mem b ε φ
  | 0, φ, ε => by
    constructor
    · intro h b
      have hb : b = Fin.elim0 := funext fun i => i.elim0
      rw [hb]; exact h
    · intro h; exact h Fin.elim0
  | k + 1, φ, ε => by
    change exEv.choose mem Fin.elim0 ε (∀¹* (∀¹ φ)) ↔ _
    rw [ev_allClosure_iff mem (∀¹ φ) ε]
    constructor
    · intro h b
      have hb : b = b 0 :> fun i => b i.succ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hb]
      exact (ev_all mem (fun i => b i.succ) ε φ).mp (h (fun i => b i.succ)) (b 0)
    · intro h b
      exact (ev_all mem b ε φ).mpr fun d => h (d :> b)

private lemma fixitr_fvar_val (n m x : ℕ) :
    Rew.fixitr (L := ℒₛₑₜ) n m (&x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then #(Fin.natAdd n ⟨x, h⟩) else &(x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m &x) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

private lemma ev_univCl_iff {V : Type} (mem : V → V → Prop) (v0 : V) (φ : Proposition ℒₛₑₜ) :
    exEv.choose mem Fin.elim0 Empty.elim φ.univCl ↔ ∀ ε : ℕ → V, exEv.choose mem Fin.elim0 ε φ := by
  unfold Semiformula.univCl
  rw [ev_toEmpty mem _ _ Fin.elim0 (fun _ => v0)]
  unfold Semiformula.univCl'
  rw [ev_allClosure_iff mem]
  constructor
  · intro h ε
    have hb := h (fun i : Fin (0 + φ.fvSup) => ε i.val)
    rw [ev_rew] at hb
    have hcongr : exEv.choose mem Fin.elim0
        (fun x => exTv.choose (fun i : Fin (0 + φ.fvSup) => ε i.val) (fun _ => v0)
          (Rew.fixitr 0 φ.fvSup &x)) φ ↔
        exEv.choose mem Fin.elim0 ε φ := by
      refine ev_congr_fv mem φ Fin.elim0 _ ε fun x hx => ?_
      have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
      rw [fixitr_fvar_val, dif_pos hlt, tv_bvar]
      exact congrArg ε (Nat.zero_add x)
    exact hcongr.mp ((ev_congr mem φ (funext fun i => i.elim0) rfl).mp hb)
  · intro h b
    rw [ev_rew]
    exact (ev_congr mem φ (funext fun i => i.elim0) rfl).mpr (h _)

private lemma exCloseFvars (φ : SetTheorySemiproposition 1) :
    ∃ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)),
      ∀ (W : Type) (mW : W → W → Prop) (ε : ℕ → W) (z : W),
        exEv.choose mW (z :> fun i : Fin k => ε i.val) Empty.elim ψ ↔
        exEv.choose mW ![z] ε φ := by
  refine ⟨φ.fvSup,
    Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty (φ.fvSup + 1)))
      (fun x : ℕ => if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) ▹ φ, ?_⟩
  intro W mW ε z
  rw [ev_rew]
  have he : (fun i : Fin 1 => exTv.choose (z :> fun i : Fin φ.fvSup => ε i.val) Empty.elim
      (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty (φ.fvSup + 1)))
        (fun x : ℕ => if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) #i)) = ![z] := by
    funext i; fin_cases i; exact tv_bvar _ Empty.elim 0
  rw [he]
  refine ev_congr_fv mW φ ![z] _ ε ?_
  intro x hx
  have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
  change exTv.choose (z :> fun i : Fin φ.fvSup => ε i.val) Empty.elim
    (if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) = ε x
  rw [dif_pos hlt, tv_bvar]
  rfl

private lemma exRelativize (φP : SetTheorySemisentence 1) :
    ∃ rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m,
      ∀ {V : Type} (mem : V → V → Prop) (P : V → Prop),
        (∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP) →
        ∀ {ξ : Type} {m : ℕ} (e : Fin m → {x // P x}) (ε : ξ → {x // P x})
          (ψ : Semiformula ℒₛₑₜ ξ m),
          exEv.choose mem (fun i => (e i).1) (fun x => (ε x).1) (rel ψ) ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1) e ε ψ := by
  let pAt0 : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ (m + 1) :=
    fun {ξ} {m} => Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ (m + 1))) Empty.elim ▹ φP
  let rel : ∀ {ξ : Type} {m : ℕ}, Semiformula ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m :=
    fun {ξ} {m} ψ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun n _ => Semiformula ℒₛₑₜ ξ n)
        Semiformula.verum
        Semiformula.falsum
        (fun r v => Semiformula.rel r v)
        (fun r v => Semiformula.nrel r v)
        (fun _ _ a b => Semiformula.and a b)
        (fun _ _ a b => Semiformula.or a b)
        (fun _ a => Semiformula.all (∼pAt0 ⋎ a))
        (fun _ a => Semiformula.exs (pAt0 ⋏ a)) m ψ
  have htv : ∀ {V : Type} (P : V → Prop) {ξ : Type} {m : ℕ}
      (e : Fin m → {x // P x}) (ε : ξ → {x // P x}) (t : Semiterm ℒₛₑₜ ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro V P ξ m e ε t
    cases t with
    | bvar i => rw [tv_bvar, tv_bvar]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  refine ⟨rel, ?_⟩
  intro V mem P hP ξ m e ε ψ
  induction ψ with
  | verum =>
    change exEv.choose mem _ _ Semiformula.verum ↔ _
    rw [ev_verum_raw, ev_verum_raw]
  | falsum =>
    change exEv.choose mem _ _ Semiformula.falsum ↔ _
    rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq =>
      change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.eq v) ↔ _
      rw [ev_rel_eq, ev_rel_eq, htv P e ε (v 0), htv P e ε (v 1), Subtype.ext_iff]
    | mem =>
      change exEv.choose mem _ _ (Semiformula.rel Language.Set.Rel.mem v) ↔ _
      rw [ev_rel_mem, ev_rel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | nrel r v =>
    cases r with
    | eq =>
      change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.eq v) ↔ _
      rw [ev_nrel_eq, ev_nrel_eq, htv P e ε (v 0), htv P e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem =>
      change exEv.choose mem _ _ (Semiformula.nrel Language.Set.Rel.mem v) ↔ _
      rw [ev_nrel_mem, ev_nrel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | and ψ₁ ψ₂ ih1 ih2 =>
    change exEv.choose mem _ _ (Semiformula.and (rel ψ₁) (rel ψ₂)) ↔ _
    rw [ev_and_raw, ev_and_raw]
    exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 =>
    change exEv.choose mem _ _ (Semiformula.or (rel ψ₁) (rel ψ₂)) ↔ _
    rw [ev_or_raw, ev_or_raw]
    exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.all (∼pAt0 ⋎ rel ψ₁)) ↔ _
    rw [ev_all_raw, ev_all_raw]
    constructor
    · intro h d
      have hd := (ev_or mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) _ _).mp (h d.1)
      have hp0 : exEv.choose mem (d.1 :> fun i => (e i).1) (fun x => (ε x).1) pAt0 := by
        dsimp only [pAt0]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d.1] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun x : Empty => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
          funext x; exact x.elim
        rw [he1, hε1]
        exact (hP d.1).mp d.2
      rcases hd with hnp | hrel
      · exact False.elim ((ev_neg mem _ _ _).mp hnp hp0)
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel
        exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d, hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (⟨d, hd⟩ :> e)).mpr (h ⟨d, hd⟩)
      · left
        intro hp0
        dsimp only [pAt0] at hp0
        rw [ev_rew] at hp0
        have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
          funext x; exact x.elim
        rw [he1, hε1] at hp0
        exact hd ((hP d).mpr hp0)
  | exs ψ₁ ih =>
    change exEv.choose mem _ _ (Semiformula.exs (pAt0 ⋏ rel ψ₁)) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    constructor
    · rintro ⟨d, hd⟩
      rcases (ev_and mem _ _ _ _).mp hd with ⟨hp0, hrel⟩
      dsimp only [pAt0] at hp0
      rw [ev_rew] at hp0
      have he1 : (fun i : Fin 1 => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun x : Empty => exTv.choose (d :> fun i => (e i).1) (fun x => (ε x).1)
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
        funext x; exact x.elim
      rw [he1, hε1] at hp0
      have hdP : P d := (hP d).mpr hp0
      refine ⟨⟨d, hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d, hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel
      exact (ih (⟨d, hdP⟩ :> e)).mp hrel
    · rintro ⟨d, hd⟩
      refine ⟨d.1, (ev_and mem _ _ _ _).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pAt0]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim #i)) = ![d.1] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun x : Empty => exTv.choose (d.1 :> fun i => (e i).1) (fun x => (ε x).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ξ _)) Empty.elim &x)) = Empty.elim := by
          funext x; exact x.elim
        rw [he1, hε1]
        exact (hP d.1).mp d.2
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (d :> e)).mpr hd

private lemma zf_empty {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ e : V, ∀ y : V, ¬ mem y e := by
  have h := hZF Axiom.empty ZermeloFraenkel.axiom_of_empty_set
  unfold Axiom.empty at h
  rw [ev_exs] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun y => ?_⟩
  rw [ev_all] at he
  have hy := he y
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hy
  exact hy

private lemma zf_ext {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, x = y ↔ ∀ z : V, mem z x ↔ mem z y := by
  have h := hZF Axiom.extentionality ZermeloFraenkel.axiom_of_extentionality
  unfold Axiom.extentionality at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all] at hxy
  refine hxy.trans (forall_congr' fun z => ?_)
  rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
  rfl

private lemma zf_pair {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x y : V, ∃ z : V, ∀ w : V, mem w z ↔ w = x ∨ w = y := by
  have h := hZF Axiom.pairing ZermeloFraenkel.axiom_of_pairing
  unfold Axiom.pairing at h
  rw [ev_all] at h
  intro x y
  have hx := h x
  rw [ev_all] at hx
  have hxy := hx y
  rw [ev_exs] at hxy
  obtain ⟨z, hz⟩ := hxy
  refine ⟨z, fun w => ?_⟩
  rw [ev_all] at hz
  have hw := hz w
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hw
  exact hw

private lemma zf_union {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∃ w : V, mem w x ∧ mem z w := by
  have h := hZF Axiom.union ZermeloFraenkel.axiom_of_union
  unfold Axiom.union at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (exists_congr fun w => and_congr Iff.rfl ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]
  rfl

private lemma zf_power {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∀ u : V, mem u z → mem u x := by
  have h := hZF Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_isSubsetOf, tv_bvar, tv_bvar, tv_bvar] at hz
  exact hz

private lemma zf_inf {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∃ I : V, (∀ e : V, (∀ y, ¬ mem y e) → mem e I) ∧
      (∀ x : V, mem x I → ∀ x' : V, (∀ z, mem z x' ↔ z = x ∨ mem z x) → mem x' I) := by
  have h := hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I, hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x (by rw [tv_bvar]; exact hx)
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at h2x'
    exact h2x' hx'

private lemma zf_found {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, (∃ y : V, mem y x) → ∃ y : V, mem y x ∧ ∀ z : V, mem z x → ¬ mem z y := by
  have h := hZF Axiom.foundation ZermeloFraenkel.axiom_of_foundation
  unfold Axiom.foundation at h
  rw [ev_all] at h
  intro x hx
  have h1 := h x
  rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar] at h1
  obtain ⟨y, hyx, hymin⟩ := h1 hx
  refine ⟨y, hyx, fun z hz => ?_⟩
  rw [ev_ballMem] at hymin
  have hmin := hymin z (by rw [tv_bvar]; exact hz)
  rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar] at hmin
  exact hmin

private lemma zf_sep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 1) (ε : ℕ → V) (x : V) :
    ∃ y : V, ∀ z : V, mem z y ↔ mem z x ∧ exEv.choose mem ![z] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.separationSchema φ) (ZermeloFraenkel.axiom_of_separation φ)
  unfold Axiom.separationSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_all] at h1
  have h2 := h1 x
  rw [ev_exs] at h2
  obtain ⟨y, hy⟩ := h2
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i; exact tv_bvar _ _ 0

private lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε
  rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]
    intro x
    rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only
      rw [ev_subst]
      refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz
      rw [ev_subst] at hz
      apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom
  rw [ev_all] at h2
  have h3 := h2 X
  rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3
  refine ⟨Y, fun y => ?_⟩
  rw [ev_all] at hY
  have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]
  refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

private lemma v_finset_of_pred {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    {P : V → Prop} {k : ℕ} (p : Fin k → {x // P x}) :
    ∃ A : V, ∀ a : V, mem a A ↔ ∃ i : Fin k, a = (p i).1 := by
  induction k with
  | zero =>
    obtain ⟨e, he⟩ := zf_empty hZF
    exact ⟨e, fun a => ⟨fun h => False.elim (he a h), fun ⟨i, _⟩ => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨A₀, hA₀⟩ := ih (fun i => p i.succ)
    obtain ⟨s0, hs0⟩ := zf_pair hZF (p 0).1 (p 0).1
    obtain ⟨d, hd⟩ := zf_pair hZF s0 A₀
    obtain ⟨U, hU⟩ := zf_union hZF d
    refine ⟨U, fun a => ?_⟩
    rw [hU]
    constructor
    · rintro ⟨w, hw, haw⟩
      rcases (hd w).mp hw with rfl | rfl
      · rcases (hs0 a).mp haw with rfl | rfl <;> exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := (hA₀ a).mp haw
        exact ⟨i.succ, hi⟩
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact ⟨s0, (hd s0).mpr (Or.inl rfl), (hs0 _).mpr (Or.inl rfl)⟩
      | succ j => exact ⟨A₀, (hd A₀).mpr (Or.inr rfl), (hA₀ _).mpr ⟨j, rfl⟩⟩

private lemma exIsFinOrd :
    ∃ φFO : SetTheorySemisentence 1,
      ∀ (V : Type) (mem : V → V → Prop) (x : V),
        exEv.choose mem ![x] Empty.elim φFO ↔
          ((∀ a, mem a x → ∀ b, mem b a → mem b x) ∧
           (∀ a, mem a x → ∀ b, mem b a → ∀ c, mem c b → mem c a)) ∧
          (((∀ a, ¬ mem a x) ∨
            ∃ y, mem y x ∧ (∀ z, mem z x → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z x)) ∧
           (∀ u, mem u x →
            (∀ a, ¬ mem a u) ∨
            ∃ y, mem y u ∧ (∀ z, mem z u → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z u))) := by
  let isTr : SetTheorySemisentence 1 :=
    Semiformula.ballMem #0 (Semiformula.ballMem #0
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]))
  let isO : SetTheorySemisentence 1 :=
    isTr ⋏
      (Semiformula.ballMem #0
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ isTr))
  let isZS : SetTheorySemisentence 1 :=
    (Semiformula.ballMem #0 ⊥) ⋎
      (Semiformula.bexsMem #0
        ((Semiformula.ballMem #1
            ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
              (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]))) ⋏
          (Semiformula.ballMem #0
            (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #2]))))
  let φFO : SetTheorySemisentence 1 :=
    isO ⋏
      (isZS ⋏
        (Semiformula.ballMem #0
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ isZS)))
  have hTr : ∀ (V : Type) (mem : V → V → Prop) (u : V),
      exEv.choose mem ![u] Empty.elim isTr ↔ ∀ a, mem a u → ∀ b, mem b a → mem b u := by
    intro V mem u
    dsimp only [isTr]
    rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun b => imp_congr Iff.rfl ?_
    rw [ev_mem_op, tv_bvar, tv_bvar]
    rfl
  have hZS : ∀ (V : Type) (mem : V → V → Prop) (u : V),
      exEv.choose mem ![u] Empty.elim isZS ↔
        (∀ a, ¬ mem a u) ∨
        ∃ y, mem y u ∧ (∀ z, mem z u → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z u) := by
    intro V mem u
    dsimp only [isZS]
    rw [ev_or]
    refine or_congr ?_ ?_
    · rw [ev_ballMem, tv_bvar]
      refine forall_congr' fun a => imp_congr Iff.rfl (ev_falsum mem _ _)
    · rw [ev_bexsMem, tv_bvar]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [ev_and]
      refine and_congr ?_ ?_
      · rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun z => imp_congr Iff.rfl ?_
        rw [ev_or, ev_eq_op, ev_mem_op, tv_bvar, tv_bvar]
        rfl
      · rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun z => imp_congr Iff.rfl ?_
        rw [ev_mem_op, tv_bvar, tv_bvar]
        rfl
  refine ⟨φFO, fun V mem x => ?_⟩
  dsimp only [φFO, isO]
  rw [ev_and, ev_and, ev_and]
  refine and_congr (and_congr (hTr V mem x) ?_) (and_congr (hZS V mem x) ?_)
  · rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_rew]
    have he1 : (fun i : Fin 1 => exTv.choose (a :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![a] := by
      funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun z : Empty => exTv.choose (a :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
      funext z; exact z.elim
    rw [he1, hε1]
    exact hTr V mem a
  · rw [ev_ballMem, tv_bvar]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_rew]
    have he1 : (fun i : Fin 1 => exTv.choose (u :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![u] := by
      funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun z : Empty => exTv.choose (u :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
      funext z; exact z.elim
    rw [he1, hε1]
    exact hZS V mem u

private lemma isFinOrd_abs_trans {V : Type} {mem : V → V → Prop} (T : V → Prop)
    (hT : ∀ u v, T v → mem u v → T u) (x : V) (hx : T x) :
    exEv.choose (fun a b : {v // T v} => mem a.1 b.1) ![⟨x, hx⟩] Empty.elim exIsFinOrd.choose ↔
    exEv.choose mem ![x] Empty.elim exIsFinOrd.choose := by
  rw [exIsFinOrd.choose_spec {v // T v} (fun a b => mem a.1 b.1) ⟨x, hx⟩,
    exIsFinOrd.choose_spec V mem x]
  have hZS_abs : ∀ (u : V) (hu : T u),
      ((∀ a : {v // T v}, ¬ mem a.1 u) ∨
        ∃ y : {v // T v}, mem y.1 u ∧
          (∀ z : {v // T v}, mem z.1 u → z = y ∨ mem z.1 y.1) ∧
          (∀ z : {v // T v}, mem z.1 y.1 → mem z.1 u)) ↔
      ((∀ a : V, ¬ mem a u) ∨
        ∃ y : V, mem y u ∧
          (∀ z : V, mem z u → z = y ∨ mem z y) ∧
          (∀ z : V, mem z y → mem z u)) := by
    intro u hu
    refine or_congr ?_ ?_
    · exact ⟨fun h a ha => h ⟨a, hT a u hu ha⟩ ha, fun h a ha => h a.1 ha⟩
    · constructor
      · rintro ⟨y, hyu, h1, h2⟩
        refine ⟨y.1, hyu, fun z hz => ?_, fun z hz => h2 ⟨z, hT z y.1 y.2 hz⟩ hz⟩
        rcases h1 ⟨z, hT z u hu hz⟩ hz with hEq | hMem
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hMem
      · rintro ⟨y, hyu, h1, h2⟩
        have hyT : T y := hT y u hu hyu
        refine ⟨⟨y, hyT⟩, hyu, fun z hz => ?_, fun z hz => h2 z.1 hz⟩
        rcases h1 z.1 hz with hEq | hMem
        · exact Or.inl (Subtype.ext hEq)
        · exact Or.inr hMem
  refine and_congr (and_congr ?_ ?_) (and_congr (hZS_abs x hx) ?_)
  · exact ⟨fun h a ha b hb => h ⟨a, hT a x hx ha⟩ ha ⟨b, hT b a (hT a x hx ha) hb⟩ hb,
      fun h a ha b hb => h a.1 ha b.1 hb⟩
  · exact ⟨fun h a ha b hb c hc =>
        have haT := hT a x hx ha
        have hbT := hT b a haT hb
        h ⟨a, haT⟩ ha ⟨b, hbT⟩ hb ⟨c, hT c b hbT hc⟩ hc,
      fun h a ha b hb c hc => h a.1 ha b.1 hb c.1 hc⟩
  · constructor
    · intro h u hu
      exact (hZS_abs u (hT u x hx hu)).mp (h ⟨u, hT u x hx hu⟩ hu)
    · intro h u hu
      exact (hZS_abs u.1 u.2).mpr (h u.1 hu)

private lemma normal_eq_axioms {W : Type} (mW : W → W → Prop) :
    ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, exEv.choose mW Fin.elim0 Empty.elim φ := by
  intro φ hφ
  cases hφ with
  | refl =>
    unfold Theory.Eq.refl
    rw [ev_all]
    intro x
    rw [ev_eq_op, tv_bvar]
  | symm =>
    unfold Theory.Eq.symm
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_imp, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar]
    exact Eq.symm
  | trans =>
    unfold Theory.Eq.trans
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_all]; intro z
    rw [ev_imp, ev_imp, ev_eq_op, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
    exact Eq.trans
  | funcExt f => exact f.elim
  | relExt r =>
    unfold Theory.Eq.relExt
    rw [ev_allClosure_iff mW]
    intro b
    rw [ev_imp, ev_imp]
    cases r with
    | eq =>
      intro hconj hrel
      rw [ev_rel_eq] at hrel ⊢
      change exEv.choose mW b Empty.elim
        (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((0 : Fin 2).addCast 2), #((0 : Fin 2).addNat 2)] ⋏
         (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((1 : Fin 2).addCast 2), #((1 : Fin 2).addNat 2)] ⋏ ⊤)) at hconj
      rw [ev_and, ev_and, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hconj
      rw [tv_bvar, tv_bvar] at hrel ⊢
      have h0 : b ((0 : Fin 2).addCast 2) = b ((0 : Fin 2).addNat 2) := hconj.1
      have h1 : b ((1 : Fin 2).addCast 2) = b ((1 : Fin 2).addNat 2) := hconj.2.1
      rw [← h0, ← h1]
      exact hrel
    | mem =>
      intro hconj hrel
      rw [ev_rel_mem] at hrel ⊢
      change exEv.choose mW b Empty.elim
        (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((0 : Fin 2).addCast 2), #((0 : Fin 2).addNat 2)] ⋏
         (Semiformula.Operator.operator Semiformula.Operator.Eq.eq
          ![#((1 : Fin 2).addCast 2), #((1 : Fin 2).addNat 2)] ⋏ ⊤)) at hconj
      rw [ev_and, ev_and, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar] at hconj
      rw [tv_bvar, tv_bvar] at hrel ⊢
      have h0 : b ((0 : Fin 2).addCast 2) = b ((0 : Fin 2).addNat 2) := hconj.1
      have h1 : b ((1 : Fin 2).addCast 2) = b ((1 : Fin 2).addNat 2) := hconj.2.1
      rw [← h0, ← h1]
      exact hrel

end ZFClosure

end OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.ZFClosure in
theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V mem hZF_sat φS S P hTransS hSTrich hSUnion hCoverS hSDef
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ := fun ψ hψ =>
    (ev_eq_raw mem ψ Fin.elim0).mpr (hZF_sat ψ hψ)
  have hDefS : ∀ X, S X → ∀ (k : ℕ) (ψ : SetTheorySemisentence (k + 1)) (p : Fin k → {x // mem x X}),
      ∃ Y, S Y ∧ ∃ Z, mem Z Y ∧ ∀ u, mem u Z ↔
        ∃ hu : mem u X, exEv.choose (fun a b : {x // mem x X} => mem a.1 b.1) (⟨u, hu⟩ :> p) Empty.elim ψ := by
    intro X hX k ψ p
    obtain ⟨Y, hY, Z, hZY, hZ⟩ := hSDef X hX k ψ p
    refine ⟨Y, hY, Z, hZY, fun u => (hZ u).trans ?_⟩
    exact exists_congr fun hu => (ev_eq_raw (fun a b : {x // mem x X} => mem a.1 b.1) ψ (⟨u, hu⟩ :> p)).symm
  have hReflS : ∀ (k : ℕ) (ψ : SetTheorySemisentence k) (X₀ : V), S X₀ →
      ∃ Y, ∃ hY : S Y, (∀ u, mem u X₀ → mem u Y) ∧
        ∀ q : Fin k → {x // mem x Y},
          exEv.choose (fun a b : {x // mem x Y} => mem a.1 b.1) q Empty.elim ψ ↔
          exEv.choose (fun a b : {x // P x} => mem a.1 b.1)
            (fun i => ⟨(q i).1, ⟨Y, hY, (q i).2⟩⟩) Empty.elim ψ := by
    intro k ψ X₀ hX₀
    obtain ⟨Y, hY, hsub, hrefl⟩ :=
      OMA.Proof_Constant14_c14_upper_bound_improved_R1_H1_R1_H1_R1_H1_R1_H2.Refl.refl_main V mem hZF_sat φS hTransS hSTrich hSUnion hCoverS k ψ X₀ hX₀
    refine ⟨Y, hY, hsub, fun q => ?_⟩
    rw [ev_eq_raw (fun a b : {x // mem x Y} => mem a.1 b.1) ψ q,
        ev_eq_raw (fun a b : {x // P x} => mem a.1 b.1) ψ _]
    exact hrefl q
  have hPTrans : ∀ x y : V, P y → mem x y → P x := by
    rintro x y ⟨X, hSX, hyX⟩ hxy
    exact ⟨X, hSX, hTransS X hSX x y hyX hxy⟩
  have hExtV := zf_ext hZF
  have hPairV := zf_pair hZF
  have hUnionV := zf_union hZF
  have hPowerV := zf_power hZF
  have hFoundV := zf_found hZF
  
  let φP : SetTheorySemisentence 1 :=
    ∃¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ φS) ⋏
        (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0]))
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose mem ![x] Empty.elim φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
    have he1 : (fun i : Fin 1 => exTv.choose (X :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![X] := by
      funext i; fin_cases i; exact tv_bvar _ _ 0
    have hε1 : (fun z : Empty => exTv.choose (X :> ![x]) Empty.elim
        (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
      funext z; exact z.elim
    rw [he1, hε1]
    exact and_congr (ev_eq_raw mem φS ![X]).symm Iff.rfl
  
  have hCoverFin : ∀ {k : ℕ} (p : Fin k → {x // P x}),
      ∃ X : V, S X ∧ ∀ i : Fin k, mem (p i).1 X := by
    intro k p
    obtain ⟨A, hA⟩ := v_finset_of_pred hZF p
    obtain ⟨X, hSX, hAX⟩ := hCoverS A (fun a ha => let ⟨i, hi⟩ := (hA a).mp ha; hi ▸ (p i).2)
    exact ⟨X, hSX, fun i => hAX (p i).1 ((hA (p i).1).mpr ⟨i, rfl⟩)⟩
  
  have hStageInP : ∀ X : V, S X → P X := by
    intro X hSX
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 ⊤ Fin.elim0
    have hZX : Z = X := (hExtV Z X).mpr fun u =>
      (hZ u).trans ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, (ev_verum _ _ _).mpr trivial⟩⟩
    rw [hZX] at hZY
    exact ⟨Y, hSY, hZY⟩
  
  let memL : {x // P x} → {x // P x} → Prop := fun a b => mem a.1 b.1
  
  have hEmptyL : ∃ e : {x // P x}, ∀ y : {x // P x}, ¬ memL y e := by
    obtain ⟨eV, heV⟩ := zf_empty hZF
    obtain ⟨X, hSX, _⟩ := hCoverS eV (fun a ha => False.elim (heV a ha))
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 ⊥ Fin.elim0
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun y hy => ?_⟩
    obtain ⟨_, hbot⟩ := (hZ y.1).mp hy
    exact (ev_falsum _ _ _).mp hbot
  obtain ⟨eL, heL⟩ := hEmptyL
  have heL_V : ∀ y : V, ¬ mem y eL.1 := fun y hy => heL ⟨y, hPTrans y eL.1 eL.2 hy⟩ hy
  
  have hExtL : ∀ x y : {x // P x}, x = y ↔ ∀ z : {x // P x}, memL z x ↔ memL z y := by
    intro x y
    refine ⟨fun h => by subst h; intro _; exact Iff.rfl, fun h => Subtype.ext ?_⟩
    exact (hExtV x.1 y.1).mpr fun z =>
      ⟨fun hzx => (h ⟨z, hPTrans z x.1 x.2 hzx⟩).mp hzx,
       fun hzy => (h ⟨z, hPTrans z y.1 y.2 hzy⟩).mpr hzy⟩
  
  have hPairL : ∀ x y : {x // P x}, ∃ z : {x // P x}, ∀ w : {x // P x}, memL w z ↔ w = x ∨ w = y := by
    intro x y
    obtain ⟨X, hSX, hxyX⟩ := hCoverFin ![x, y]
    let ψPair : SetTheorySemisentence 3 :=
      (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #1]) ⋎
      (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #2])
    let p : Fin 2 → {u // mem u X} := ![⟨x.1, hxyX 0⟩, ⟨y.1, hxyX 1⟩]
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 2 ψPair p
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun w => ?_⟩
    change mem w.1 Z ↔ w = x ∨ w = y
    rw [hZ w.1]
    constructor
    · rintro ⟨hwX, hdisj⟩
      dsimp only [ψPair] at hdisj
      rw [ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar] at hdisj
      rcases hdisj with h1 | h2
      · change (⟨w.1, hwX⟩ : {u // mem u X}) = ⟨x.1, hxyX 0⟩ at h1
        exact Or.inl (Subtype.ext (congrArg (fun q : {u // mem u X} => q.1) h1))
      · change (⟨w.1, hwX⟩ : {u // mem u X}) = ⟨y.1, hxyX 1⟩ at h2
        exact Or.inr (Subtype.ext (congrArg (fun q : {u // mem u X} => q.1) h2))
    · rintro (rfl | rfl)
      · refine ⟨hxyX 0, ?_⟩
        dsimp only [ψPair]
        rw [ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
        exact Or.inl rfl
      · refine ⟨hxyX 1, ?_⟩
        dsimp only [ψPair]
        rw [ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar]
        exact Or.inr rfl
  
  have hUnionL : ∀ x : {x // P x}, ∃ y : {x // P x}, ∀ z : {x // P x},
      memL z y ↔ ∃ w : {x // P x}, memL w x ∧ memL z w := by
    intro x
    obtain ⟨X, hSX, hxX⟩ := x.2
    let ψUn : SetTheorySemisentence 2 :=
      Semiformula.bexsMem #1
        (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 1 ψUn ![⟨x.1, hxX⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ ∃ w : {x // P x}, mem w.1 x.1 ∧ mem z.1 w.1
    rw [hZ z.1]
    constructor
    · rintro ⟨hzX, hUn⟩
      dsimp only [ψUn] at hUn
      rw [ev_bexsMem, tv_bvar] at hUn
      obtain ⟨w, hwx, hzw⟩ := hUn
      rw [ev_mem_op, tv_bvar, tv_bvar] at hzw
      exact ⟨⟨w.1, ⟨X, hSX, w.2⟩⟩, hwx, hzw⟩
    · rintro ⟨w, hwx, hzw⟩
      have hwX : mem w.1 X := hTransS X hSX w.1 x.1 hxX hwx
      have hzX : mem z.1 X := hTransS X hSX z.1 w.1 hwX hzw
      refine ⟨hzX, ?_⟩
      dsimp only [ψUn]
      rw [ev_bexsMem, tv_bvar]
      refine ⟨⟨w.1, hwX⟩, hwx, ?_⟩
      rw [ev_mem_op, tv_bvar, tv_bvar]
      exact hzw
  
  have hSepL : ∀ (φ : SetTheorySemiproposition 1) (ε : ℕ → {x // P x}) (a : {x // P x}),
      ∃ y : {x // P x}, ∀ z : {x // P x}, memL z y ↔ memL z a ∧ exEv.choose memL ![z] ε φ := by
    intro φ ε a
    obtain ⟨k, ψ, hψ⟩ := exCloseFvars φ
    let pP : Fin (k + 1) → {x // P x} := a :> fun i : Fin k => ε i.val
    obtain ⟨X₀, hSX₀, hcov⟩ := hCoverFin pP
    obtain ⟨Y, hSY, hsub, hrefl⟩ := hReflS (k + 1) ψ X₀ hSX₀
    have haY : mem a.1 Y := hsub a.1 (hcov 0)
    have hpY : ∀ i : Fin k, mem (ε i.val).1 Y := fun i => hsub (ε i.val).1 (hcov i.succ)
    let ψ' : SetTheorySemisentence (k + 2) :=
      (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0, #1]) ⋏
      (Rew.bind (#0 :> fun i : Fin k => (#(i.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim ▹ ψ)
    let paramsY : Fin (k + 1) → {u // mem u Y} := ⟨a.1, haY⟩ :> fun i : Fin k => ⟨(ε i.val).1, hpY i⟩
    obtain ⟨W, hSW, Z, hZW, hZ⟩ := hDefS Y hSY (k + 1) ψ' paramsY
    refine ⟨⟨Z, ⟨W, hSW, hZW⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ mem z.1 a.1 ∧ exEv.choose memL ![z] ε φ
    rw [hZ z.1]
    constructor
    · rintro ⟨hzY, hand⟩
      dsimp only [ψ'] at hand
      rw [ev_and, ev_mem_op, tv_bvar, tv_bvar, ev_rew] at hand
      refine ⟨hand.1, ?_⟩
      let qY : Fin (k + 1) → {u // mem u Y} := ⟨z.1, hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1, hpY j⟩
      have harg : (fun i : Fin (k + 1) =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim #i)) =
          qY := by
        funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar _ _ 0
        | succ j => exact tv_bvar _ _ j.succ.succ
      have hε0 : (fun x : Empty =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim &x)) =
          Empty.elim := by funext x; exact x.elim
      rw [harg, hε0] at hand
      have hL := (hrefl qY).mp hand.2
      have hqL : (fun i : Fin (k + 1) =>
          (⟨(qY i).1, ⟨Y, hSY, (qY i).2⟩⟩ : {x // P x})) =
          z :> fun j : Fin k => ε j.val := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext rfl
        | succ j => exact Subtype.ext rfl
      rw [hqL] at hL
      exact (hψ {x // P x} memL ε z).mp hL
    · rintro ⟨hza, hφz⟩
      have hzY : mem z.1 Y := hTransS Y hSY z.1 a.1 haY hza
      refine ⟨hzY, ?_⟩
      dsimp only [ψ']
      rw [ev_and, ev_mem_op, tv_bvar, tv_bvar, ev_rew]
      refine ⟨hza, ?_⟩
      let qY : Fin (k + 1) → {u // mem u Y} := ⟨z.1, hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1, hpY j⟩
      have harg : (fun i : Fin (k + 1) =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim #i)) =
          qY := by
        funext i
        cases i using Fin.cases with
        | zero => exact tv_bvar _ _ 0
        | succ j => exact tv_bvar _ _ j.succ.succ
      have hε0 : (fun x : Empty =>
          exTv.choose (⟨z.1, hzY⟩ :> paramsY) Empty.elim
            (Rew.bind (#0 :> fun j : Fin k => (#(j.succ.succ) : Semiterm ℒₛₑₜ Empty (k + 2))) Empty.elim &x)) =
          Empty.elim := by funext x; exact x.elim
      rw [harg, hε0]
      have hL := (hψ {x // P x} memL ε z).mpr hφz
      have hqL : (fun i : Fin (k + 1) =>
          (⟨(qY i).1, ⟨Y, hSY, (qY i).2⟩⟩ : {x // P x})) =
          z :> fun j : Fin k => ε j.val := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext rfl
        | succ j => exact Subtype.ext rfl
      rw [← hqL] at hL
      exact (hrefl qY).mpr hL
  
  have hInfL : ∃ I : {x // P x},
      (∀ e : {x // P x}, (∀ y : {x // P x}, ¬ memL y e) → memL e I) ∧
      (∀ x : {x // P x}, memL x I → ∀ x' : {x // P x},
        (∀ z : {x // P x}, memL z x' ↔ z = x ∨ memL z x) → memL x' I) := by
    obtain ⟨I₀, hI₀_emp, hI₀_succ⟩ := zf_inf hZF
    
    let isInω : SetTheorySemisentence 1 :=
      ∀¹ ((Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim ▹ SetTheory.IsInductive.dfn) 🡒
          Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#1, #0])
    obtain ⟨ωV, hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eL.1) I₀
    have hω_eval : ∀ x : V,
        exEv.choose mem ![x] (fun _ : ℕ => eL.1) (Rew.emb ▹ isInω) ↔
          ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
            (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
      intro x
      rw [ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose ![x] (fun _ : ℕ => eL.1)
          (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![x] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun z : Empty => exTv.choose ![x] (fun _ : ℕ => eL.1)
          (Rew.emb (&z : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
        funext z; exact z.elim
      rw [he1, hε1]
      dsimp only [isInω]
      rw [ev_all]
      refine forall_congr' fun J => ?_
      rw [ev_imp, ev_rew, ev_mem_op, tv_bvar, tv_bvar]
      refine imp_congr ?_ Iff.rfl
      have hJ : (fun i : Fin 1 => exTv.choose (J :> ![x]) Empty.elim
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim #i)) = ![J] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hJε : (fun z : Empty => exTv.choose (J :> ![x]) Empty.elim
          (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ Empty 2)) Empty.elim &z)) = Empty.elim := by
        funext z; exact z.elim
      rw [hJ, hJε]
      unfold SetTheory.IsInductive.dfn
      rw [ev_and]
      refine and_congr ?_ ?_
      · rw [ev_all]
        refine forall_congr' fun e => ?_
        rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
        rfl
      · rw [ev_ballMem, tv_bvar]
        refine forall_congr' fun u => imp_congr Iff.rfl ?_
        rw [ev_all]
        refine forall_congr' fun u' => ?_
        rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
        rfl
    have hω_iff : ∀ x : V, mem x ωV ↔
        ∀ J : V, ((∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
          (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J)) → mem x J := by
      intro x
      rw [hωV, hω_eval]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h I₀ ⟨hI₀_emp, hI₀_succ⟩, h⟩⟩
    have hω_emp : ∀ e : V, (∀ y, ¬ mem y e) → mem e ωV :=
      fun e he => (hω_iff e).mpr fun J hJ => hJ.1 e he
    have hω_succ : ∀ u : V, mem u ωV → ∀ u' : V, (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' ωV :=
      fun u hu u' hu' => (hω_iff u').mpr fun J hJ => hJ.2 u ((hω_iff u).mp hu J hJ) u' hu'
    
    have hω_sub_P : ∀ x : V, mem x ωV → P x := by
      obtain ⟨J, hJ⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) ωV
      have hJ_iff : ∀ x : V, mem x J ↔ mem x ωV ∧ P x := by
        intro x
        rw [hJ, ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![x] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun z : Empty => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (&z : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1, ← hφP_iff x]
      have hJ_ind : (∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
          (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) := by
        refine ⟨fun e he => (hJ_iff e).mpr ⟨hω_emp e he, ?_⟩, fun u hu u' hu' => ?_⟩
        · have heq : e = eL.1 := (hExtV e eL.1).mpr fun z => ⟨fun h => False.elim (he z h), fun h => False.elim (heL_V z h)⟩
          rw [heq]; exact eL.2
        · obtain ⟨huω, huP⟩ := (hJ_iff u).mp hu
          refine (hJ_iff u').mpr ⟨hω_succ u huω u' hu', ?_⟩
          obtain ⟨sL, hsL⟩ := hPairL ⟨u, huP⟩ ⟨u, huP⟩
          obtain ⟨dL, hdL⟩ := hPairL sL ⟨u, huP⟩
          obtain ⟨u'L, hu'L⟩ := hUnionL dL
          have heq : u' = u'L.1 := (hExtV u' u'L.1).mpr fun z => by
            rw [hu' z]
            constructor
            · rintro (rfl | hzu)
              · exact (hu'L ⟨z, huP⟩).mpr ⟨sL, (hdL sL).mpr (Or.inl rfl), (hsL ⟨z, huP⟩).mpr (Or.inl rfl)⟩
              · exact (hu'L ⟨z, hPTrans z u huP hzu⟩).mpr ⟨⟨u, huP⟩, (hdL ⟨u, huP⟩).mpr (Or.inr rfl), hzu⟩
            · intro hz
              obtain ⟨w, hwd, hzw⟩ := (hu'L ⟨z, hPTrans z u'L.1 u'L.2 hz⟩).mp hz
              rcases (hdL w).mp hwd with rfl | rfl
              · rcases (hsL ⟨z, hPTrans z u'L.1 u'L.2 hz⟩).mp hzw with h1 | h1 <;>
                  exact Or.inl (congrArg Subtype.val h1)
              · exact Or.inr hzw
          rw [heq]; exact u'L.2
      intro x hx
      exact ((hJ_iff x).mp ((hω_iff x).mp hx J hJ_ind)).2
    
    have hω_to_FO : ∀ x : V, mem x ωV → exEv.choose mem ![x] Empty.elim exIsFinOrd.choose := by
      obtain ⟨J, hJ⟩ := zf_sep hZF (Rew.emb ▹ exIsFinOrd.choose) (fun _ => eL.1) ωV
      have hJ_iff : ∀ x : V, mem x J ↔ mem x ωV ∧ exEv.choose mem ![x] Empty.elim exIsFinOrd.choose := by
        intro x
        rw [hJ, ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![x] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun z : Empty => exTv.choose ![x] (fun _ : ℕ => eL.1)
            (Rew.emb (&z : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1]
      have hJ_ind : (∀ e, (∀ y, ¬ mem y e) → mem e J) ∧
          (∀ u, mem u J → ∀ u', (∀ z, mem z u' ↔ z = u ∨ mem z u) → mem u' J) := by
        refine ⟨fun e he => (hJ_iff e).mpr ⟨hω_emp e he, ?_⟩, fun u hu u' hu' => ?_⟩
        · rw [exIsFinOrd.choose_spec]
          exact ⟨⟨fun a ha => False.elim (he a ha), fun a ha => False.elim (he a ha)⟩,
            ⟨Or.inl he, fun a ha => False.elim (he a ha)⟩⟩
        · obtain ⟨huω, huFO⟩ := (hJ_iff u).mp hu
          refine (hJ_iff u').mpr ⟨hω_succ u huω u' hu', ?_⟩
          rw [exIsFinOrd.choose_spec] at huFO ⊢
          rcases huFO with ⟨⟨hTrU, hElTrU⟩, ⟨hZSU, hElZSU⟩⟩
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · intro a ha b hb
            rcases (hu' a).mp ha with rfl | hau
            · exact (hu' b).mpr (Or.inr hb)
            · exact (hu' b).mpr (Or.inr (hTrU a hau b hb))
          · intro a ha b hb c hc
            rcases (hu' a).mp ha with rfl | hau
            · exact hTrU b hb c hc
            · exact hElTrU a hau b hb c hc
          · exact Or.inr ⟨u, (hu' u).mpr (Or.inl rfl), fun z hz => (hu' z).mp hz,
              fun z hz => (hu' z).mpr (Or.inr hz)⟩
          · intro v hv
            rcases (hu' v).mp hv with rfl | hvu
            · exact hZSU
            · exact hElZSU v hvu
      intro x hx
      exact ((hJ_iff x).mp ((hω_iff x).mp hx J hJ_ind)).2
    
    have hFO_to_ω : ∀ x : V, exEv.choose mem ![x] Empty.elim exIsFinOrd.choose → mem x ωV := by
      intro x hxFO
      by_contra hxnω
      obtain ⟨sx, hsx⟩ := hPairV x x
      obtain ⟨dx, hdx⟩ := hPairV sx x
      obtain ⟨x', hx'⟩ := hUnionV dx
      have hx'_iff : ∀ z : V, mem z x' ↔ z = x ∨ mem z x := by
        intro z
        rw [hx']
        constructor
        · rintro ⟨w, hwd, hzw⟩
          rcases (hdx w).mp hwd with rfl | rfl
          · rcases (hsx z).mp hzw with rfl | rfl <;> exact Or.inl rfl
          · exact Or.inr hzw
        · rintro (rfl | hzx)
          · exact ⟨sx, (hdx sx).mpr (Or.inl rfl), (hsx _).mpr (Or.inl rfl)⟩
          · exact ⟨x, (hdx x).mpr (Or.inr rfl), hzx⟩
      obtain ⟨B, hB⟩ := zf_sep hZF (∼(Rew.emb ▹ isInω)) (fun _ => eL.1) x'
      have hB_iff : ∀ u : V, mem u B ↔ (u = x ∨ mem u x) ∧ ¬ mem u ωV := by
        intro u
        rw [hB, hx'_iff, ev_neg, hω_eval, ← hω_iff u]
      have hBne : ∃ u, mem u B := ⟨x, (hB_iff x).mpr ⟨Or.inl rfl, hxnω⟩⟩
      obtain ⟨m, hmB, hmMin⟩ := hFoundV B hBne
      obtain ⟨hmx, hmnω⟩ := (hB_iff m).mp hmB
      rw [exIsFinOrd.choose_spec] at hxFO
      rcases hxFO with ⟨⟨hTrX, _⟩, ⟨hZSX, hElZSX⟩⟩
      have hZSm : (∀ a, ¬ mem a m) ∨
          ∃ y, mem y m ∧ (∀ z, mem z m → z = y ∨ mem z y) ∧ (∀ z, mem z y → mem z m) := by
        rcases hmx with rfl | hmx'
        · exact hZSX
        · exact hElZSX m hmx'
      rcases hZSm with hmEmp | ⟨y, hym, h1, h2⟩
      · exact hmnω (hω_emp m hmEmp)
      · have hyx : mem y x := by
          rcases hmx with rfl | hmx'
          · exact hym
          · exact hTrX m hmx' y hym
        have hyω : mem y ωV := by
          by_contra hynω
          exact hmMin y ((hB_iff y).mpr ⟨Or.inr hyx, hynω⟩) hym
        have hmSucc : ∀ z, mem z m ↔ z = y ∨ mem z y :=
          fun z => ⟨h1 z, fun h => by rcases h with rfl | hzy; exact hym; exact h2 z hzy⟩
        exact hmnω (hω_succ y hyω m hmSucc)
    
    obtain ⟨X, hSX, hωX⟩ := hCoverS ωV hω_sub_P
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 0 exIsFinOrd.choose Fin.elim0
    have hZω : Z = ωV := (hExtV Z ωV).mpr fun u => by
      rw [hZ u]
      constructor
      · rintro ⟨huX, hFO⟩
        have hFO_V := (isFinOrd_abs_trans (fun v => mem v X) (hTransS X hSX) u huX).mp
          ((ev_congr _ exIsFinOrd.choose (funext fun i => by fin_cases i; rfl) rfl).mp hFO)
        exact hFO_to_ω u hFO_V
      · intro huω
        have huX : mem u X := hωX u huω
        refine ⟨huX, ?_⟩
        have hFO_X := (isFinOrd_abs_trans (fun v => mem v X) (hTransS X hSX) u huX).mpr
          (hω_to_FO u huω)
        exact (ev_congr _ exIsFinOrd.choose (funext fun i => by fin_cases i; rfl) rfl).mpr hFO_X
    rw [hZω] at hZY
    have hωP : P ωV := ⟨Y, hSY, hZY⟩
    refine ⟨⟨ωV, hωP⟩, ?_, ?_⟩
    · intro e he
      exact hω_emp e.1 (fun y hy => he ⟨y, hPTrans y e.1 e.2 hy⟩ hy)
    · intro x hx x' hx'
      refine hω_succ x.1 hx x'.1 fun z => ?_
      constructor
      · intro hzx'
        rcases (hx' ⟨z, hPTrans z x'.1 x'.2 hzx'⟩).mp hzx' with hEq | hMem
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hMem
      · rintro (rfl | hzx)
        · exact (hx' x).mpr (Or.inl rfl)
        · exact (hx' ⟨z, hPTrans z x.1 x.2 hzx⟩).mpr (Or.inr hzx)
  
  have hPowerL : ∀ x : {x // P x}, ∃ y : {x // P x},
      ∀ z : {x // P x}, memL z y ↔ ∀ u : {x // P x}, memL u z → memL u x := by
    intro x
    obtain ⟨pV, hpV⟩ := hPowerV x.1
    obtain ⟨A, hA⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) pV
    have hA_iff : ∀ z : V, mem z A ↔ (∀ u : V, mem u z → mem u x.1) ∧ P z := by
      intro z
      rw [hA, hpV, ev_rew]
      have he1 : (fun i : Fin 1 => exTv.choose ![z] (fun _ : ℕ => eL.1)
          (Rew.emb (#i : Semiterm ℒₛₑₜ Empty 1))) = ![z] := by
        funext i; fin_cases i; exact tv_bvar _ _ 0
      have hε1 : (fun w : Empty => exTv.choose ![z] (fun _ : ℕ => eL.1)
          (Rew.emb (&w : Semiterm ℒₛₑₜ Empty 1))) = Empty.elim := by
        funext w; exact w.elim
      rw [he1, hε1, ← hφP_iff z]
    obtain ⟨sx, hsx⟩ := hPairV x.1 x.1
    obtain ⟨d, hd⟩ := hPairV sx A
    obtain ⟨Ax, hAx⟩ := hUnionV d
    have hAx_P : ∀ a : V, mem a Ax → P a := by
      intro a ha
      obtain ⟨w, hwd, haw⟩ := (hAx a).mp ha
      rcases (hd w).mp hwd with rfl | rfl
      · rcases (hsx a).mp haw with rfl | rfl <;> exact x.2
      · exact ((hA_iff a).mp haw).2
    obtain ⟨X, hSX, hAxX⟩ := hCoverS Ax hAx_P
    have hxX : mem x.1 X := hAxX x.1 ((hAx x.1).mpr ⟨sx, (hd sx).mpr (Or.inl rfl), (hsx x.1).mpr (Or.inl rfl)⟩)
    obtain ⟨Y, hSY, Z, hZY, hZ⟩ := hDefS X hSX 1 isSubsetOf ![⟨x.1, hxX⟩]
    refine ⟨⟨Z, ⟨Y, hSY, hZY⟩⟩, fun z => ?_⟩
    change mem z.1 Z ↔ ∀ u : {x // P x}, mem u.1 z.1 → mem u.1 x.1
    rw [hZ z.1]
    constructor
    · rintro ⟨hzX, hsub⟩ u huz
      unfold isSubsetOf at hsub
      rw [ev_ballMem, tv_bvar] at hsub
      have h1 := hsub ⟨u.1, hTransS X hSX u.1 z.1 hzX huz⟩ huz
      rw [ev_mem_op, tv_bvar, tv_bvar] at h1
      exact h1
    · intro hsub
      have hsubV : ∀ u : V, mem u z.1 → mem u x.1 := fun u huz => hsub ⟨u, hPTrans u z.1 z.2 huz⟩ huz
      have hzA : mem z.1 A := (hA_iff z.1).mpr ⟨hsubV, z.2⟩
      have hzX : mem z.1 X := hAxX z.1 ((hAx z.1).mpr ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩)
      refine ⟨hzX, ?_⟩
      unfold isSubsetOf
      rw [ev_ballMem, tv_bvar]
      intro u huz
      rw [ev_mem_op, tv_bvar, tv_bvar]
      exact hsubV u.1 huz
  
  have hRepL : ∀ (φ : SetTheorySemiproposition 2) (ε : ℕ → {x // P x}),
      (∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x, y] ε φ) →
      ∀ A : {x // P x}, ∃ Y : {x // P x},
        ∀ y : {x // P x}, memL y Y ↔ ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x, y] ε φ := by
    obtain ⟨rel, hrel⟩ := exRelativize φP
    intro φ ε hfunc A
    let φP0 : SetTheorySemiproposition 2 :=
      Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim ▹ φP
    let φP1 : SetTheorySemiproposition 2 :=
      Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim ▹ φP
    let isEmp1 : SetTheorySemiproposition 2 :=
      Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim ▹ isEmpty
    let ψRep : SetTheorySemiproposition 2 :=
      (φP0 ⋏ (φP1 ⋏ rel φ)) ⋎ ((∼φP0) ⋏ isEmp1)
    have hψRep_iff : ∀ x y : V,
        exEv.choose mem ![x, y] (fun j => (ε j).1) ψRep ↔
          (∃ hx : P x, ∃ hy : P y, exEv.choose memL ![⟨x, hx⟩, ⟨y, hy⟩] ε φ) ∨
          (¬ P x ∧ ∀ z : V, ¬ mem z y) := by
      intro x y
      dsimp only [ψRep]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg]
      have h0 : exEv.choose mem ![x, y] (fun j => (ε j).1) φP0 ↔ P x := by
        dsimp only [φP0]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim #i)) = ![x] := by
          funext i; fin_cases i; exact tv_bvar _ _ 0
        have hε1 : (fun z : Empty => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#0 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim &z)) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1, ← hφP_iff x]
      have h1 : exEv.choose mem ![x, y] (fun j => (ε j).1) φP1 ↔ P y := by
        dsimp only [φP1]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim #i)) = ![y] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun z : Empty => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim &z)) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1, ← hφP_iff y]
      have hemp : exEv.choose mem ![x, y] (fun j => (ε j).1) isEmp1 ↔ ∀ z : V, ¬ mem z y := by
        dsimp only [isEmp1]
        rw [ev_rew]
        have he1 : (fun i : Fin 1 => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim #i)) = ![y] := by
          funext i; fin_cases i; exact tv_bvar _ _ 1
        have hε1 : (fun z : Empty => exTv.choose ![x, y] (fun j => (ε j).1)
            (Rew.bind (fun _ : Fin 1 => (#1 : Semiterm ℒₛₑₜ ℕ 2)) Empty.elim &z)) = Empty.elim := by
          funext z; exact z.elim
        rw [he1, hε1]
        unfold isEmpty
        rw [ev_all]
        refine forall_congr' fun z => ?_
        rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
        rfl
      rw [h0, h1, hemp]
      refine or_congr ?_ Iff.rfl
      constructor
      · rintro ⟨hx, hy, hr⟩
        refine ⟨hx, hy, ?_⟩
        have hvec : (fun i : Fin 2 => ((![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → {v // P v}) i).1) = ![x, y] := by
          funext i; fin_cases i <;> rfl
        rw [← hvec] at hr
        exact (hrel mem P hφP_iff ![⟨x, hx⟩, ⟨y, hy⟩] ε φ).mp hr
      · rintro ⟨hx, hy, hr⟩
        refine ⟨hx, hy, ?_⟩
        have hvec : (fun i : Fin 2 => ((![⟨x, hx⟩, ⟨y, hy⟩] : Fin 2 → {v // P v}) i).1) = ![x, y] := by
          funext i; fin_cases i <;> rfl
        rw [← hvec]
        exact (hrel mem P hφP_iff ![⟨x, hx⟩, ⟨y, hy⟩] ε φ).mpr hr
    have hfuncV : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] (fun j => (ε j).1) ψRep := by
      intro x
      by_cases hx : P x
      · obtain ⟨yL, hyL, huniq⟩ := hfunc ⟨x, hx⟩
        refine ⟨yL.1, (hψRep_iff x yL.1).mpr (Or.inl ⟨hx, yL.2, hyL⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨_, hzP, hrz⟩ | ⟨hnx, _⟩
        · exact congrArg Subtype.val (huniq ⟨z, hzP⟩ hrz)
        · exact False.elim (hnx hx)
      · refine ⟨eL.1, (hψRep_iff x eL.1).mpr (Or.inr ⟨hx, heL_V⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨hx', _, _⟩ | ⟨_, hzEmp⟩
        · exact False.elim (hx hx')
        · exact (hExtV z eL.1).mpr fun w =>
            ⟨fun hw => False.elim (hzEmp w hw), fun hw => False.elim (heL_V w hw)⟩
    obtain ⟨B, hB⟩ := zf_rep hZF ψRep (fun j => (ε j).1) hfuncV A.1
    have hBP : ∀ y : V, mem y B → P y := by
      intro y hy
      obtain ⟨x, hxA, hxy⟩ := (hB y).mp hy
      have hxP : P x := hPTrans x A.1 A.2 hxA
      rcases (hψRep_iff x y).mp hxy with ⟨_, hyP, _⟩ | ⟨hnx, _⟩
      · exact hyP
      · exact False.elim (hnx hxP)
    obtain ⟨X, hSX, hBX⟩ := hCoverS B hBP
    have hXP : P X := hStageInP X hSX
    let K : ℕ := φ.fvSup
    let ε' : ℕ → {x // P x} := fun j => if j = K then A else ε j
    let φImg : SetTheorySemiproposition 1 :=
      Semiformula.bexsMem (&K : Semiterm ℒₛₑₜ ℕ 1) φ
    obtain ⟨Y, hY⟩ := hSepL φImg ε' ⟨X, hXP⟩
    refine ⟨Y, fun y => ?_⟩
    rw [hY y]
    have hImg_iff : exEv.choose memL ![y] ε' φImg ↔
        ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x, y] ε φ := by
      dsimp only [φImg]
      rw [ev_bexsMem, tv_fvar]
      have hK : ε' K = A := if_pos rfl
      rw [hK]
      refine exists_congr fun x => and_congr Iff.rfl ?_
      have he2 : (x :> ![y]) = ![x, y] := by funext i; fin_cases i <;> rfl
      rw [he2]
      refine ev_congr_fv memL φ ![x, y] ε' ε fun j hj => ?_
      have hne : j ≠ K := ne_of_lt (lt_fvSup_of_mem hj)
      exact if_neg hne
    rw [hImg_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hxA, hxy⟩
      have hyB : mem y.1 B :=
        (hB y.1).mpr ⟨x.1, hxA, (hψRep_iff x.1 y.1).mpr (Or.inl ⟨x.2, y.2, hxy⟩)⟩
      exact ⟨hBX y.1 hyB, ⟨x, hxA, hxy⟩⟩
  intro ψ hψZF
  refine (ev_eq_raw memL ψ Fin.elim0).mp ?_
  cases hψZF with
  | axiom_of_equality _ hφ => exact normal_eq_axioms memL ψ hφ
  | axiom_of_empty_set =>
    unfold Axiom.empty
    rw [ev_exs]
    refine ⟨eL, ?_⟩
    rw [ev_all]
    intro y
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
    exact heL y
  | axiom_of_extentionality =>
    unfold Axiom.extentionality
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all]
    refine (hExtL x y).trans (forall_congr' fun z => ?_)
    rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
    rfl
  | axiom_of_pairing =>
    unfold Axiom.pairing
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_exs]
    obtain ⟨z, hz⟩ := hPairL x y
    refine ⟨z, ?_⟩
    rw [ev_all]; intro w
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]
    exact hz w
  | axiom_of_union =>
    unfold Axiom.union
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hUnionL x
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar]
    rfl
  | axiom_of_power_set =>
    unfold Axiom.power
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hPowerL x
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_isSubsetOf, tv_bvar, tv_bvar, tv_bvar]
    exact hy z
  | axiom_of_infinity =>
    unfold Axiom.infinity
    rw [ev_exs]
    obtain ⟨I, hIemp, hIsucc⟩ := hInfL
    refine ⟨I, ?_⟩
    rw [ev_and]
    refine ⟨?_, ?_⟩
    · rw [ev_all]; intro e
      rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
      exact hIemp e
    · rw [ev_ballMem, tv_bvar]; intro x hx
      rw [ev_all]; intro x'
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      exact hIsucc x hx x'
  | axiom_of_foundation =>
    unfold Axiom.foundation
    rw [ev_all]; intro x
    rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar]
    rintro ⟨y0, hy0⟩
    obtain ⟨y, hyx, hymin⟩ := hFoundV x.1 ⟨y0.1, hy0⟩
    refine ⟨⟨y, hPTrans y x.1 x.2 hyx⟩, hyx, ?_⟩
    rw [ev_ballMem, tv_bvar]; intro z hz
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]
    exact hymin z.1 hz
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_all]; intro a
    rw [ev_exs]
    obtain ⟨y, hy⟩ := hSepL φ ε a
    refine ⟨y, ?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (and_congr Iff.rfl ?_)
    refine ev_congr memL φ ?_ rfl
    funext i; fin_cases i; exact (tv_bvar (z :> y :> a :> Fin.elim0) ε 0).symm
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_imp]
    intro hdom
    have hfunc : ∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x, y] ε φ := by
      intro x
      rw [ev_all] at hdom
      have hx := hdom x
      rw [ev_existsUnique] at hx
      obtain ⟨y, hy, huniq⟩ := hx
      refine ⟨y, ?_, fun z hz => ?_⟩
      · rw [ev_subst] at hy
        refine (ev_congr memL φ ?_ rfl).mp hy
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      · apply huniq z
        rw [ev_subst]
        refine (ev_congr memL φ ?_ rfl).mpr hz
        funext i; fin_cases i <;> exact tv_bvar _ _ _
    rw [ev_all]; intro A
    rw [ev_exs]
    obtain ⟨Y, hY⟩ := hRepL φ ε hfunc A
    refine ⟨Y, ?_⟩
    rw [ev_all]; intro y
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hY y).trans (exists_congr fun x => and_congr Iff.rfl ?_)
    rw [ev_subst]
    refine ev_congr memL φ ?_ rfl
    funext i
    fin_cases i
    · exact (tv_bvar (x :> y :> Y :> A :> Fin.elim0) ε 0).symm
    · exact (tv_bvar (x :> y :> Y :> A :> Fin.elim0) ε 1).symm
