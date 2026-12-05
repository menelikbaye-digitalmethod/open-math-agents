import Mathlib

/-! # Metric entropy for Lipschitz functions
Source: https://mathoverflow.net/questions/154427

A multiscale bound removes the logarithmic loss in the doubling-space upper
bound. Covers use closed balls; the functional cover condition is written
pointwise, equivalently in the uniform norm. The last clause gives the
complementary lower bound from arbitrary finite separated subsets.
-/
namespace OMA.S_mo_154427
noncomputable section
abbrev Lip (X : Type) [MetricSpace X] :=
  {f : X → ℝ // LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1}
def BaseCover {X : Type} [MetricSpace X] (r : ℝ) (s : Finset X) : Prop :=
  ∀ x : X, ∃ y ∈ s, dist x y ≤ r
def FunCover {X : Type} [MetricSpace X] (r : ℝ) (M : ℕ) : Prop :=
  ∃ s : Finset (Lip X), s.card ≤ M ∧
    ∀ f : Lip X, ∃ g ∈ s, ∀ x, |f.1 x - g.1 x| ≤ r
def mesh (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

theorem main : ∀ (X : Type) [MetricSpace X] [Nonempty X],
    (∀ x y : X, dist x y ≤ 1) →
    (∀ (n : ℕ) (s : ℕ → Finset X),
      (∀ i ≤ n, BaseCover (mesh i) (s i)) →
      FunCover (X:=X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n+1), (s i).card))) ∧
    (∀ (K : ℕ), 2 ≤ K →
      (∀ (x : X) (r : ℝ), 0 < r → ∃ s : Finset X, s.card ≤ K ∧
        ∀ y : X, dist y x ≤ r → ∃ z ∈ s, dist y z ≤ r / 2) →
      ∀ n : ℕ, FunCover (X:=X) (3 * mesh n) (8 ^ (2 * K ^ n))) ∧
    (∀ (r : ℝ) (t : Finset X), 0 < r → 3*r ≤ 1 →
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → 3*r ≤ dist x y) →
      ¬ ∃ M : ℕ, M < 2 ^ t.card ∧ FunCover (X:=X) r M) := by
  sorry
end
end OMA.S_mo_154427
