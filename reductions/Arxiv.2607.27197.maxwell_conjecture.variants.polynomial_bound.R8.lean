import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-! Count nondegenerate equilibria through the high-value tail of the normalized
absolute Jacobian of the gradient field. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R8

open Arxiv.«2607.27197» MeasureTheory
open scoped Gradient

/-- A finite Morse sample contributes a universal amount per equilibrium to
the scaled Jacobian tail, on a compact set disjoint from the sites. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      let F := ∇ (potential q a)
      ∃ (S : Set (EuclideanSpace ℝ (Fin 3))) (L : ℝ),
        IsCompact S ∧ Disjoint S (Set.range a) ∧ 0 < L ∧
        ∀ level : ℝ, L < level →
          ENNReal.ofReal (c * (T.card : ℝ)) ≤
            ENNReal.ofReal level * volume (S ∩ {x | level * ‖F x‖ ^ 3 < |LinearMap.det (fderiv ℝ F x).toLinearMap|})

/-- On each compact set disjoint from the sites, the high tail has a uniform
polynomial bound at arbitrarily high thresholds. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    let F := ∇ (potential q a)
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), IsCompact S → Disjoint S (Set.range a) →
    ∀ L : ℝ, 0 < L → ∃ level : ℝ, L < level ∧
      ENNReal.ofReal level * volume (S ∩ {x | level * ‖F x‖ ^ 3 < |LinearMap.det (fderiv ℝ F x).toLinearMap|}) ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  rintro ⟨c, hc, hLower⟩ ⟨C, d, hUpper⟩
  obtain ⟨B, hB⟩ := exists_nat_gt ((C : ℝ) / c)
  have hBC : (C : ℝ) ≤ (B : ℝ) * c := ((div_lt_iff₀ hc).mp hB).le
  refine ⟨B, d, ?_⟩
  intro n hn q a ha hq hmorse
  let M : ℕ := B * n ^ d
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
  obtain ⟨K, L, hK, hKa, hL, hlow⟩ := hLower n hn q a ha hq T hT
  obtain ⟨level, hlevel, hup⟩ := hUpper n hn q a ha hq hmorse K hK hKa L hL
  have hbound := (hlow level hlevel).trans hup
  rw [← ENNReal.ofReal_natCast] at hbound
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
  have hcount : (T.card : ℝ) ≤ (M : ℝ) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      c * (T.card : ℝ) ≤ ((C * n ^ d : ℕ) : ℝ) := hreal
      _ = (C : ℝ) * (n : ℝ) ^ d := by simp
      _ ≤ ((B : ℝ) * c) * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right hBC (by positivity)
      _ = c * (M : ℝ) := by push_cast [M]; ring
  exact (Nat.not_succ_le_self M) (by
    have hcount' : T.card ≤ M := by exact_mod_cast hcount
    rwa [hsize] at hcount')

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R8
