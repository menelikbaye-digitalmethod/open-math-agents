import Mathlib

/-!
# The preimage of bounded real intervals under homomorphisms on hyperbolic groups

Source: https://mathoverflow.net/questions/312044
Credit: @marcusbuffett
-/

namespace OMA.S_mo_312044

open scoped BigOperators

open Set Filter

/-- Word length for the finite symmetric generating set `S`. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n | ∃ w : List G, w.length = n ∧ (∀ x ∈ w, x ∈ S) ∧ w.prod = g}

/-- The four-point formulation of hyperbolicity for the word metric. -/
def WordHyperbolic {G : Type*} [Group G] (S : Finset G) : Prop :=
  let d (x y : G) : ℝ := wordLength S (x⁻¹ * y)
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ a b c e : G,
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c) + 2 * δ

/-- The vanishing proportion claim quantifies over all homomorphisms to
the additive group of the reals, as in the question. The growth assumption
is the stated exponential estimate for the word spheres. -/
theorem main : ∀ {G : Type*} [Group G] (S : Finset G),
    (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ → WordHyperbolic S →
    (∃ C r : ℝ, 1 < C ∧ 1 < r ∧ ∀ n : ℕ,
      r ^ n / C ≤ (({g : G | wordLength S g = n}).ncard : ℝ) ∧
      (({g : G | wordLength S g = n}).ncard : ℝ) ≤ C * r ^ n) →
    ∀ M : ℝ, 0 ≤ M →
      ¬ ∀ φ : Additive G →+ ℝ,
        Tendsto (fun n : ℕ =>
          (({g : G | wordLength S g = n ∧ φ (Additive.ofMul g) ∈ Icc (-M) M}).ncard : ℝ) /
          (({g : G | wordLength S g = n}).ncard : ℝ)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_312044
