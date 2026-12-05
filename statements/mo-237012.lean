import Mathlib

/-!
# Weak convergence in H¹(0, 1) implies weak convergence of positive and negative parts

Source: https://mathoverflow.net/questions/237012

Question (Buyang Li): Does weak convergence of a function in Sobolev spaces imply weak
convergence of the positive and negative parts of that function?

What is formalized: For the 1D Sobolev Hilbert space `H¹(0, 1)` (functions `u` on `[0, 1]`
with weak derivative `u' ∈ L²([0, 1])` satisfying `u(x) = u(0) + ∫₀ˣ u'(t) dt`, endowed with
the inner product `⟨u, v⟩_{H¹} = ∫₀¹ u v + ∫₀¹ u' v'`), if `u_n ⇀ u` weakly in `H¹(0, 1)`,
then the positive parts `u_n⁺ = max(u_n, 0)` and negative parts `u_n⁻ = max(-u_n, 0)` belong
to `H¹(0, 1)` and converge weakly in `H¹(0, 1)` to `u⁺` and `u⁻`, respectively.
-/

namespace OMA.S_mo_237012

open MeasureTheory Filter Topology

/-- An element of the 1D Sobolev space `H¹(0, 1)`: a function `val : ℝ → ℝ` with an `L²([0, 1])`
weak derivative `deriv : ℝ → ℝ` satisfying `val x = val 0 + ∫ t in 0..x, deriv t` for all
`x ∈ [0, 1]`. -/
structure H1 where
  val : ℝ → ℝ
  deriv : ℝ → ℝ
  deriv_memLp : MemLp deriv 2 (volume.restrict (Set.Icc (0 : ℝ) 1))
  eq_integral : ∀ x ∈ Set.Icc (0 : ℝ) 1, val x = val 0 + ∫ t in (0 : ℝ)..x, deriv t

/-- The `H¹(0, 1)` Hilbert-space inner product `⟨u, v⟩_{H¹} = ∫₀¹ u v + ∫₀¹ u' v'`. -/
noncomputable def h1Inner (u v : H1) : ℝ :=
  (∫ t in (0 : ℝ)..1, u.val t * v.val t) + (∫ t in (0 : ℝ)..1, u.deriv t * v.deriv t)

/-- Weak convergence in the Hilbert space `H¹(0, 1)`: `⟨u_n, v⟩_{H¹} → ⟨u, v⟩_{H¹}` for every
test function `v ∈ H¹(0, 1)`. -/
def WeakConvH1 (u : ℕ → H1) (limit : H1) : Prop :=
  ∀ v : H1, Tendsto (fun n => h1Inner (u n) v) atTop (nhds (h1Inner limit v))

/-- Weak convergence in `H¹(0, 1)` implies weak convergence of both the positive part
`u⁺ = max u 0` and the negative part `u⁻ = max (-u) 0` in `H¹(0, 1)`. -/
theorem main :
    ∀ (u : ℕ → H1) (limit : H1), WeakConvH1 u limit →
      (∃ (uPos : ℕ → H1) (limPos : H1),
        (∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, (uPos n).val x = max ((u n).val x) 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, limPos.val x = max (limit.val x) 0) ∧
        WeakConvH1 uPos limPos) ∧
      (∃ (uNeg : ℕ → H1) (limNeg : H1),
        (∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, (uNeg n).val x = max (-(u n).val x) 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, limNeg.val x = max (-limit.val x) 0) ∧
        WeakConvH1 uNeg limNeg) := by
  sorry

end OMA.S_mo_237012
