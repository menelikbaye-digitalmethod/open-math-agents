import Mathlib

/-!
# Alphabet growth of powers of a full shift

Source: https://mathoverflow.net/questions/266040
Credit: @harryxo

The second question asks whether the invariant $K^*(A^G)$ equals the cardinality
of the finite alphabet $A$ for every finitely generated group $G$.

Formalization notes:
* The full shift is the function space `G → A` with the product of the
  discrete topologies. Its action by `g` sends `x` to `h ↦ x (g⁻¹ * h)`.
* The `n`-fold power is `Fin n → G → A`, with the shift acting in each
  coordinate. The target alphabet of size `k` is represented by `Fin k`.
* `alphabetSize` is the least `k` for which a continuous injective equivariant
  map exists. These maps are embeddings since the domain is compact and the
  codomain is Hausdorff.
* For positive alphabet sizes, the positive `n`-th root is the exponential of
  the logarithm divided by `n`, so its limit expresses the source invariant.
  The root formulation also covers the empty alphabet by giving zero for
  every positive `n`.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_266040

/-- The power of the full shift admits an embedding into a shift on `k` symbols. -/
def admitsEmbedding (G A : Type*) [Group G] (n k : ℕ) : Prop :=
  letI : TopologicalSpace A := ⊥
  letI : TopologicalSpace (Fin k) := ⊥
  ∃ f : (Fin n → G → A) → (G → Fin k),
    Continuous f ∧ Function.Injective f ∧
      ∀ (g : G) (x : Fin n → G → A) (h : G),
        f (fun i j => x i (g⁻¹ * j)) h = f x (g⁻¹ * h)

/-- The smallest alphabet size for the `n`-fold power of the full shift. -/
noncomputable def alphabetSize (G A : Type*) [Group G] (n : ℕ) : ℕ :=
  sInf {k | admitsEmbedding G A n k}

theorem main : ∀ (G A : Type*) [Group G] [Group.FG G] [Fintype A],
    Tendsto (fun n : ℕ => (alphabetSize G A n : ℝ) ^ (n⁻¹ : ℝ)) atTop
      (𝓝 (Fintype.card A : ℝ)) := by
  sorry

end OMA.S_mo_266040
