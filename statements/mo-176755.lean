import Mathlib

/-!
# König-Wittstock norm on a Banach space

Source: https://mathoverflow.net/questions/176755
Credit: @Andyi955

Let `(E, ‖·‖)` be a real Banach space, `ℓ : E →ₗ[ℝ] ℝ` a (not necessarily continuous) linear
functional on `E`, and `a ∈ E` with `ℓ a = 1`. Following König and Wittstock
(Non-equivalent complete norms and would-be continuous linear functionals,
Expositiones Mathematicae 10 (1992), 285--288), define a new norm on `E` by

`konigWittstockNorm ℓ a x = |ℓ x| + inf_{t ∈ ℝ} ‖x - t • a‖`.

MathOverflow #176755 asks for a proof that `(E, konigWittstockNorm ℓ a)` is also a real Banach
space.

## Encoding

* `konigWittstockNorm ℓ a x` is defined directly as
  `|ℓ x| + sInf (Set.range fun t : ℝ => ‖x - t • a‖)`. Because the set
  `Set.range fun t : ℝ => ‖x - t • a‖` is nonempty and bounded below by `0`, `sInf` coincides
  with the true real infimum.
* To avoid a typeclass diamond with the given `NormedAddCommGroup E` instance, the norm
  axioms and completeness for `N = konigWittstockNorm ℓ a` are stated explicitly via
  `IsRealNorm N` (nonnegativity, definiteness, absolute homogeneity, triangle inequality) and
  `IsCompleteNorm N` (every `N`-Cauchy sequence in `E` converges in `N` to some limit in `E`).
* The original question assumes `ℓ ≠ 0` is discontinuous; note that `ℓ a = 1` already implies
  `ℓ ≠ 0`, and completeness of `konigWittstockNorm ℓ a` holds for every linear functional `ℓ`
  satisfying `ℓ a = 1` without assuming discontinuity (so omitting `¬ Continuous ℓ` gives a
  strictly stronger statement that covers the discontinuous case as a special case).
-/

namespace OMA.S_mo_176755

/-- Predicate expressing that `N : E → ℝ` is a norm on a real vector space `E`. -/
structure IsRealNorm {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  eq_zero_iff : ∀ x, N x = 0 ↔ x = 0
  smul : ∀ (c : ℝ) (x : E), N (c • x) = |c| * N x
  triangle : ∀ x y, N (x + y) ≤ N x + N y

/-- Sequential completeness of an additive group `E` with respect to a norm function
`N : E → ℝ`: every `N`-Cauchy sequence converges in `N` to some element of `E`. -/
def IsCompleteNorm {E : Type*} [AddCommGroup E] (N : E → ℝ) : Prop :=
  ∀ x : ℕ → E,
    (∀ ε > 0, ∃ K, ∀ m ≥ K, ∀ n ≥ K, N (x m - x n) < ε) →
    ∃ z : E, ∀ ε > 0, ∃ K, ∀ n ≥ K, N (x n - z) < ε

/-- The König-Wittstock norm `|ℓ x| + inf_{t ∈ ℝ} ‖x - t • a‖` on a real normed space `E`. -/
noncomputable def konigWittstockNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) (a : E) (x : E) : ℝ :=
  |ℓ x| + sInf (Set.range fun t : ℝ => ‖x - t • a‖)

/-- **MathOverflow #176755**: For any real Banach space `(E, ‖·‖)`, any linear functional
`ℓ : E →ₗ[ℝ] ℝ`, and any `a ∈ E` with `ℓ a = 1`, the König-Wittstock functional
`x ↦ |ℓ x| + inf_{t ∈ ℝ} ‖x - t • a‖` is a complete norm on `E`. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ℓ : E →ₗ[ℝ] ℝ) (a : E),
      ℓ a = 1 →
      IsRealNorm (konigWittstockNorm ℓ a) ∧ IsCompleteNorm (konigWittstockNorm ℓ a) := by
  sorry

end OMA.S_mo_176755
