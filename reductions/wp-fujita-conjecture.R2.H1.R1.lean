import OMAReductions.R_wp_fujita_conjecture_R2

namespace OMA.R_wp_fujita_conjecture_R2_H1_R1

open OMA.S_wp_fujita_conjecture
open Filter
open scoped Manifold ContDiff Topology

/-- The duality obstruction to prescribed values and first derivatives on a curve.
After multiplication by the local coordinate to the pole order, the dual section
extends holomorphically. All marked points together have length at most two. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    D.sum (fun _ k => k) ≤ 2 →
    ¬ (∃ u : M → Coordinates 1 → ℂ,
      (∃ x, D x = 0 ∧ u x (L.chart x x) ≠ 0) ∧
      (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      ∀ i p, p ∈ (L.chart i).source →
        ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart i p) ∧
          ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
            h z = (z 0 - (L.chart i p) 0) ^ D p * u i z) →
    ∀ a b : M → ℂ, ∃ s : GlobalSection L (adjointTransition L m),
      (∀ x, D x ≠ 0 → s.val x (L.chart x x) = a x) ∧
      (∀ x, 2 ≤ D x → fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1) = b x)

/-- A nonzero meromorphic section of the inverse m-th power of a positive bundle
requires total pole order at least m, by the degree on a component where it is nonzero. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    D.sum (fun _ k => k) ≤ 2 → IsPositive L → (∃ u : M → Coordinates 1 → ℂ,
      (∃ x, D x = 0 ∧ u x (L.chart x x) ≠ 0) ∧
      (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      ∀ i p, p ∈ (L.chart i).source →
        ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart i p) ∧
          ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
            h z = (z 0 - (L.chart i p) 0) ^ D p * u i z) → m ≤ D.sum (fun _ k => k)

/-- Values at points and first jets in the unit coordinate characterize generation
and very ampleness for any transition function on a complex curve. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ),
    let val := fun (s : GlobalSection L g) (x : M) => s.val x (L.chart x x)
    let jet := fun (s : GlobalSection L g) (x : M) =>
      fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1)
    let gen := ∀ (x : M) (c : ℂ), ∃ s : GlobalSection L g, val s x = c
    (SpannedBySections L g ↔ gen) ∧ (VeryAmple L g ↔
      gen ∧ (∀ x y : M, x ≠ y → ∀ c d : ℂ, ∃ s : GlobalSection L g, val s x = c ∧ val s y = d) ∧
        ∀ (x : M) (c d : ℂ), ∃ s : GlobalSection L g, val s x = c ∧ jet s x = d)

theorem main : H1 → H2 → H3 → OMA.R_wp_fujita_conjecture_R2.H1 := by
  classical
  intro hi hd hc M _ _ _ _ _ L hpos m
  have interpolate (D : M →₀ ℕ) (hD : D.sum (fun _ k => k) ≤ 2)
      (hm : D.sum (fun _ k => k) < m) := hi M L m D hD
        (fun h => (Nat.not_le_of_lt hm) (hd M L m D hD hpos h))
  obtain ⟨hspan, hamp⟩ := hc M L (adjointTransition L m)
  have gen (hm : 2 ≤ m) (x : M) (c : ℂ) :
      ∃ s : GlobalSection L (adjointTransition L m), s.val x (L.chart x x) = c := by
    let D : M →₀ ℕ := Finsupp.single x 1
    have mass : D.sum (fun _ k => k) = 1 := by simp [D]
    obtain ⟨s, hs, _⟩ := interpolate D (by omega) (by omega) (fun _ => c) (fun _ => 0)
    exact ⟨s, hs x (by simp [D])⟩
  refine ⟨fun hm => hspan.mpr (gen hm), fun hm => hamp.mpr ⟨gen (by omega), ?_, ?_⟩⟩
  · intro x y hxy c d
    let D : M →₀ ℕ := Finsupp.single x 1 + Finsupp.single y 1
    have mass : D.sum (fun _ k => k) = 2 := by
      dsimp [D]
      rw [Finsupp.sum_add_index (by simp) (by simp)]
      simp
    obtain ⟨s, hs, _⟩ := interpolate D (by omega) (by omega)
      (fun z => if z = y then d else c) (fun _ => 0)
    exact ⟨s, by simpa [hxy] using hs x (by simp [D, hxy]),
      by simpa using hs y (by simp [D, Ne.symm hxy])⟩
  · intro x c d
    let D : M →₀ ℕ := Finsupp.single x 2
    have mass : D.sum (fun _ k => k) = 2 := by simp [D]
    obtain ⟨s, hs, hs'⟩ := interpolate D (by omega) (by omega) (fun _ => c) (fun _ => d)
    exact ⟨s, hs x (by simp [D]), hs' x (by simp [D])⟩

end OMA.R_wp_fujita_conjecture_R2_H1_R1
