import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-! Count the high crossings of the third derivative of a scalar slab integral. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7

open Arxiv.«2607.27197» MeasureTheory
open scoped BigOperators

/-- Every finite Morse sample persists in generic data and produces high crossings
of the level curvature integral. The threshold can depend on the data. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q₀ : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a₀ → (∀ j, q₀ j ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q₀ a₀) →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
        Set.InjOn (potential q a) (equilibria q a) ∧
        let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
          let u := potential q a x
          let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
          if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
        ∃ L : ℝ, ∀ M : ℝ, L < M →
          (T.card : ℕ∞) ≤ ({t : ℝ | deriv (deriv (deriv I)) t = M}).encard

/-- Arbitrarily high horizontal levels meet the scalar integral's third
derivative at polynomially many real arguments. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
        let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
          let u := potential q a x
          let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
          if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
        ∀ L : ℝ, ∃ M : ℝ, L < M ∧
          ({t : ℝ | deriv (deriv (deriv I)) t = M}).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  rintro hTransfer ⟨C, d, hCross⟩
  refine ⟨C, d, ?_⟩
  intro n hn q a ha hq hmorse
  let M : ℕ := C * n ^ d
  by_contra! hlarge
  have hsample : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hScard⟩ := Set.exists_subset_encard_eq hsample
  let hf := Set.finite_of_encard_eq_coe hScard
  let T := hf.toFinset
  have hsize : T.card = M + 1 := by
    exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hScard
  have hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a := by
    intro x hx
    have hx' := hS (hf.mem_toFinset.mp hx)
    exact ⟨hx', hmorse x hx'⟩
  obtain ⟨q', a', ha', hq', htotal, hmorse', hdistinct, L, hLower⟩ :=
    hTransfer n hn q a ha hq T hT
  obtain ⟨level, hLevel, hUpper⟩ := hCross n hn q' a' ha' hq' htotal hmorse' hdistinct L
  have hbound : (T.card : ℕ∞) ≤ (M : ℕ∞) := (hLower level hLevel).trans hUpper
  rw [hsize] at hbound
  exact (Nat.not_succ_le_self M) (by exact_mod_cast hbound)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7
