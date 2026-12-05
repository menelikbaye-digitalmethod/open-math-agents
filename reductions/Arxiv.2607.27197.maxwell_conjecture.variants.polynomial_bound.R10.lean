import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-! Transfer finite samples to arrays dominated by equal positive probes, in
which small tuples of equilibria have algebraically independent coordinates. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R10

open Arxiv.«2607.27197»
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ i, q i ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
    ∃ (q' : Fin (n + n^2) → ℝ) (a' : Fin (n + n^2) → EuclideanSpace ℝ (Fin 3)),
      (Function.Injective a' ∧ (∀ i, q' i ≠ 0) ∧ (∑ i, q' i) ≠ 0 ∧
      (∀ x ∈ equilibria q' a', HasNondegenerateHessianAt (potential q' a') x) ∧
      (∀ i, ∃ c : ℚ, q' i = c) ∧
      (∃ (I : Finset (Fin (n + n^2))) (τ : ℝ), I.card = n^2 ∧ 0 < τ ∧
        (∀ i ∈ I, q' i = τ) ∧
        ∀ i ∉ I, ∀ j, ∃ c : ℚ, a' i j = c) ∧
      ∀ k ≤ n^2, ∀ w : Fin k → EuclideanSpace ℝ (Fin 3), Function.Injective w →
        (∀ i, w i ∈ equilibria q' a') →
        AlgebraicIndependent ℚ (fun p : Fin k × Fin 3 => w p.1 p.2)) ∧
      (T.card : ℕ∞) ≤ (equilibria q' a').encard

def H2 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n →
    ∀ (q' : Fin (n + n^2) → ℝ) (a' : Fin (n + n^2) → EuclideanSpace ℝ (Fin 3)),
      (Function.Injective a' ∧ (∀ i, q' i ≠ 0) ∧ (∑ i, q' i) ≠ 0 ∧
      (∀ x ∈ equilibria q' a', HasNondegenerateHessianAt (potential q' a') x) ∧
      (∀ i, ∃ c : ℚ, q' i = c) ∧
      (∃ (I : Finset (Fin (n + n^2))) (τ : ℝ), I.card = n^2 ∧ 0 < τ ∧
        (∀ i ∈ I, q' i = τ) ∧
        ∀ i ∉ I, ∀ j, ∃ c : ℚ, a' i j = c) ∧
      ∀ k ≤ n^2, ∀ w : Fin k → EuclideanSpace ℝ (Fin 3), Function.Injective w →
        (∀ i, w i ∈ equilibria q' a') →
        AlgebraicIndependent ℚ (fun p : Fin k × Fin 3 => w p.1 p.2)) →
      (equilibria q' a').encard ≤ (C * (n + n^2)^d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  rintro transfer ⟨C, d, bound⟩
  refine ⟨C * 2^d, 2*d, ?_⟩
  intro n hn q a ha hq hmorse
  let M := C * 2^d * n^(2*d)
  by_contra! hlarge
  have hsample : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hsample
  let hf := Set.finite_of_encard_eq_coe hcard
  let T := hf.toFinset
  have hsize : T.card = M + 1 := by
    exact_mod_cast hf.encard_eq_coe_toFinset_card.symm.trans hcard
  have hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q a := by
    intro x hx
    have hx' := hS (hf.mem_toFinset.mp hx)
    exact ⟨hx', hmorse x hx'⟩
  obtain ⟨q', a', hprobe, hkeep⟩ := transfer n hn q a ha hq T hT
  have hle : n + n^2 ≤ 2 * n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
  have hbound : C * (n + n^2)^d ≤ M := by
    calc
      _ ≤ C * (2 * n^2)^d := by gcongr
      _ = M := by simp [M, mul_pow, pow_mul, Nat.mul_assoc]
  have hh := hkeep.trans (bound n hn q' a' hprobe)
  have hh' : T.card ≤ C * (n + n^2)^d := by exact_mod_cast hh
  rw [hsize] at hh'
  exact Nat.not_succ_le_self M (hh'.trans hbound)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R10
