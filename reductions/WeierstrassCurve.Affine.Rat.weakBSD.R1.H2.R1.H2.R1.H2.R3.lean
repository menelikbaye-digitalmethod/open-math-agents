import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

/-! The Selmer corank may be bounded by one more than the analytic order.
Selmer parity excludes equality at that upper bound, so a lower bound on the
Mordell–Weil rank suffices to obtain a finite-layer obstruction. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3

open WeierstrassCurve

/-- An upper bound for the 2-primary Selmer corank on the higher-order branch,
allowing one additional dimension above the analytic order. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = a ∧ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1

/-- The 2-primary Selmer parity theorem expressed using the persistent
order-two classes. See Dokchitser–Dokchitser, Annals 172 (2010), Theorem 4.19. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = a % 2

/-- A lower bound for the algebraic rank on the higher-order branch. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  2 ≤ a → a ≤ Module.finrank ℤ E.Point

/-- Finiteness of the first dyadic Tate–Shafarevich layer. -/
def H4 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H2 := by
  intro upper parity lower finiteTwo E hE hhigh
  obtain ⟨L, a, hL, ha, hupper⟩ := upper E hhigh
  have ha₂ : 2 ≤ a := by
    by_contra! h
    have hsmall : a = 0 ∨ a = 1 := by omega
    exact hhigh ⟨L, hL, hsmall.imp (fun h => by simpa [h] using ha)
      (fun h => by simpa [h] using ha)⟩
  have hlower := lower E L a hL ha ha₂
  have hparity := parity E L a hL ha
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  change Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1 at hupper
  change (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = a % 2 at hparity
  have hlog : Nat.log 2 (Nat.card V) = 0 := by omega
  have hfirst := finiteTwo E
  have : Finite ↥{x : E.tateShafarevich | (2 : ℕ) • x = 0} := hfirst
  have hfin : {x : E.tateShafarevich | (2 : ℕ) • x = 0}.Finite := Set.toFinite _
  apply (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.no_tower_iff_exists_card_obstruction
    hfin).mp
  rintro ⟨x, hx, hx₂, htower⟩
  have hdiv (j : ℕ) : (2 ^ j : ℕ) • x j = x 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_smul, htower j, ih]
  have : Finite V := Finite.of_injective
    (fun z : V => (⟨z.val, z.property.1⟩ : {x : E.tateShafarevich // (2 : ℕ) • x = 0}))
    (fun _ _ h => Subtype.ext (congrArg
      (fun z : {x : E.tateShafarevich // (2 : ℕ) • x = 0} => z.val) h))
  let zeroClass : V := ⟨0, nsmul_zero _, fun _ => ⟨0, nsmul_zero _⟩⟩
  let xClass : V := ⟨x 0, hx₂, fun j => ⟨x j, hdiv j⟩⟩
  let f : Bool → V := fun b => if b then xClass else zeroClass
  have hf : Function.Injective f := by
    intro b c hbc
    cases b <;> cases c
    · rfl
    · exfalso
      exact hx (congrArg Subtype.val hbc).symm
    · exfalso
      exact hx (congrArg Subtype.val hbc)
    · rfl
  have hcard : 2 ≤ Nat.card V := by simpa using Nat.card_le_card_of_injective f hf
  exact (Nat.log_pos (by decide) hcard).ne' hlog

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
