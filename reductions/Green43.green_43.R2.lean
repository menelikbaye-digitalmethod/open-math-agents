import FormalConjectures.GreensOpenProblems.«43»

/-! Reduce Green's Problem 43 to incidence supply and control of concentrated incidences. -/

-- Reduction Green43.green_43.R2 of Ben Green's Open Problem 43
-- Credit: @perturbedmuffin
-- H1 counts incidences of integers with congruence classes, with multiplicity.
-- H2 asks that a subpolynomial fraction survive after removing highly covered integers.
-- A common residue such as 1 can cause a large spike in the full second moment.

namespace OMA.R_Green43_green_43_R2

open Filter
open scoped BigOperators

open Classical in
/-- The incidence supply from prime counts and the lengths of residue classes. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => ((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card
    (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (r n : ℝ)

open Classical in
/-- A bound on how much of the incidence mass can concentrate at heavily covered points. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => ((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card
    let interval := Finset.Icc (1 : ℤ) N
    let light := interval.filter fun n => 0 < r n ∧ (r n : ℝ) ≤ (N : ℝ) ^ δ
    (N : ℝ) ^ (-δ) * (∑ n ∈ interval, (r n : ℝ)) ≤ ∑ n ∈ light, (r n : ℝ)

theorem main : H1 → H2 → type_of% @Green43.green_43 := by
  classical
  intro hSupply hTrim
  unfold Green43.SievedLowerBoundExp Green43.SievedLowerBound
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  filter_upwards [hSupply δ hδ, hTrim δ hδ, eventually_ge_atTop (1 : ℕ)] with
    N supply trim hN
  intro a
  let x := (N : ℝ) ^ (0.51 : ℝ)
  let r := fun n : ℤ => ((Finset.range (N + 1)).filter fun p =>
    Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card
  let interval := Finset.Icc (1 : ℤ) N
  let light := interval.filter fun n => 0 < r n ∧ (r n : ℝ) ≤ (N : ℝ) ^ δ
  change (N : ℝ) ^ (1 - ε) ≤ Green43.sievedCard N a x (2 * x)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hWeight : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hsub : light ⊆ Green43.sievedSet N a x (2 * x) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hn'.2.1
    exact Finset.mem_filter.mpr ⟨hn'.1, p, (Finset.mem_filter.mp hp).2⟩
  have hcard : (light.card : ℝ) ≤ Green43.sievedCard N a x (2 * x) := by
    exact_mod_cast Finset.card_le_card hsub
  apply le_of_mul_le_mul_left _ hWeight
  calc
    (N : ℝ) ^ δ * (N : ℝ) ^ (1 - ε) = (N : ℝ) ^ (-δ) * (N : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      dsimp [δ]
      ring
    _ ≤ (N : ℝ) ^ (-δ) * (∑ n ∈ interval, (r n : ℝ)) :=
      mul_le_mul_of_nonneg_left (supply a) (Real.rpow_nonneg hNpos.le _)
    _ ≤ ∑ n ∈ light, (r n : ℝ) := trim a
    _ ≤ ∑ _n ∈ light, (N : ℝ) ^ δ :=
      Finset.sum_le_sum fun _ hn => (Finset.mem_filter.mp hn).2.2
    _ = (N : ℝ) ^ δ * light.card := by simp [mul_comm]
    _ ≤ (N : ℝ) ^ δ * Green43.sievedCard N a x (2 * x) :=
      mul_le_mul_of_nonneg_left hcard hWeight.le

end OMA.R_Green43_green_43_R2
