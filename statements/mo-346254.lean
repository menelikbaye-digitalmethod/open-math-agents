import Mathlib

/-!
# Extension of universal approximation theorem

Source: https://mathoverflow.net/questions/346254

The question asks whether, for `I_d := [0, 1]^d` with `d ≥ 2`, there exists `L > 0` such that
the set `N_L(I_d)` of `L`-Lipschitz finite sums `∑_{k=1}^n f_k(v_k · x)` of continuous bounded
ridge functions is dense (with respect to the uniform norm) in the set `C_1(I_d)` of `1`-Lipschitz
functions on `I_d`.

This file formalizes the positive answer: for every `d ≥ 2`, there exists `L > 0` such that every
`1`-Lipschitz function on `I_d` can be uniformly approximated on `I_d` arbitrarily closely by an
`L`-Lipschitz function in `N(I_d)`.
-/

namespace OMA.S_mo_346254

/-- The unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r, x r ∈ Set.Icc (0 : ℝ) 1}

/-- The class `N(I_d)` of finite sums of at least one continuous bounded ridge function
`x ↦ f_k (⟪v_k, x⟫)`. -/
def InRidgeClass (d : ℕ) (G : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (n : ℕ), 1 ≤ n ∧
    ∃ (f : Fin n → ℝ → ℝ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ k, Continuous (f k) ∧ ∃ M, ∀ t, |f k t| ≤ M) ∧
        ∀ x, G x = ∑ k, f k (inner ℝ (v k) x)

/-- For every `d ≥ 2`, there exists `L > 0` such that `N_L(I_d)` is uniformly dense in the set
of `1`-Lipschitz functions on `I_d`. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      ∃ L : NNReal, 0 < L ∧
        ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzOnWith 1 F (unitCube d) →
          ∀ ε > 0, ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
            InRidgeClass d G ∧ LipschitzOnWith L G (unitCube d) ∧
              ∀ x ∈ unitCube d, |G x - F x| < ε := by
  sorry

end OMA.S_mo_346254
