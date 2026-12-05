import FormalConjectures.ErdosProblems.«103»

-- Reduction Erdos103.erdos_103.R2 of Erdős Problem 103
-- Credit: @perturbedmuffin

/-! Split the diameter-minimizer count into plateau and strict-increase cases. -/

namespace OMA.R_Erdos103_erdos_103_R2

open EuclideanGeometry Filter Finset Erdos103
open scoped Classical Topology

-- The squared-distance deletion identity also appears in @tamoghnokandar’s two_le reduction.
private theorem erase_minimiser {n : ℕ} {A B : Finset ℝ²}
    (hA : IsMinimiser n A) (hB : B ∈ separatedSets (n + 1))
    (hdiam : Metric.diam (B : Set ℝ²) ≤ Metric.diam (A : Set ℝ²))
    {x : ℝ²} (hx : x ∈ B) : IsMinimiser n (B.erase x) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [card_erase_of_mem hx, hB.1]
    simp
  · intro u hu v hv huv
    exact hB.2 (mem_of_mem_erase hu) (mem_of_mem_erase hv) huv
  · intro C hC
    have hle : Metric.diam ((B.erase x : Finset ℝ²) : Set ℝ²) ≤ Metric.diam (B : Set ℝ²) :=
      Metric.diam_mono (by exact_mod_cast erase_subset x B) B.finite_toSet.isBounded
    exact hle.trans (hdiam.trans (hA.2 hC))

private theorem pair_energy_congr {X Y : Finset ℝ²} (hXY : Congruent X Y) :
    ∑ u ∈ X, ∑ w ∈ X, dist u w ^ 2 = ∑ u ∈ Y, ∑ w ∈ Y, dist u w ^ 2 := by
  obtain ⟨e, he⟩ := hXY
  have hY : Y = X.image e := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact he.symm
  subst hY
  rw [sum_image (fun a _ b _ hab => e.injective hab)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_image (fun a _ b _ hab => e.injective hab)]
  refine sum_congr rfl fun w _ => ?_
  rw [e.isometry.dist_eq]

private theorem pair_energy_insert {X : Finset ℝ²} {x : ℝ²} (hx : x ∉ X) :
    ∑ u ∈ insert x X, ∑ w ∈ insert x X, dist u w ^ 2 =
      ∑ u ∈ X, ∑ w ∈ X, dist u w ^ 2 + 2 * ∑ w ∈ X, dist x w ^ 2 := by
  have hrow : ∀ u ∈ X, ∑ w ∈ insert x X, dist u w ^ 2 =
      dist x u ^ 2 + ∑ w ∈ X, dist u w ^ 2 := by
    intro u _
    rw [sum_insert hx, dist_comm]
  rw [sum_insert hx, sum_insert hx, sum_congr rfl hrow, sum_add_distrib]
  simp only [dist_self]
  ring

private theorem moment_eq_of_congruent_erases {B : Finset ℝ²} {x y : ℝ²}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : Congruent (B.erase x) (B.erase y)) :
    ∑ z ∈ B, dist x z ^ 2 = ∑ z ∈ B, dist y z ^ 2 := by
  have energy (a : ℝ²) (ha : a ∈ B) : ∑ u ∈ B, ∑ w ∈ B, dist u w ^ 2 =
      ∑ u ∈ B.erase a, ∑ w ∈ B.erase a, dist u w ^ 2 + 2 * ∑ z ∈ B, dist a z ^ 2 := by
    have hi := pair_energy_insert (notMem_erase a B)
    rw [insert_erase ha] at hi
    rw [hi, sum_erase B (f := fun z => dist a z ^ 2) (by simp)]
  have ex := energy x hx
  have ey := energy y hy
  rw [pair_energy_congr hxy] at ex
  linarith

private theorem count_of_plateau {m n : ℕ} {A B S : Finset ℝ²}
    (hA : IsMinimiser n A) (hB : B ∈ separatedSets (n + 1))
    (hdiam : Metric.diam (B : Set ℝ²) ≤ Metric.diam (A : Set ℝ²))
    (hSB : S ⊆ B) (hcard : m ≤ S.card)
    (hinj : Set.InjOn (fun x => ∑ z ∈ B, dist x z ^ 2) (S : Set ℝ²)) : (m : ℕ∞) ≤ h n := by
  let T := S.image B.erase
  have hTcard : T.card = S.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy he
    by_contra hxy
    have hxmem : x ∈ B.erase y := mem_erase.mpr ⟨hxy, hSB hx⟩
    rw [← he] at hxmem
    exact notMem_erase x B hxmem
  have hT : (∀ X ∈ T, IsMinimiser n X) ∧ ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → ¬ Congruent X Y := by
    constructor
    · intro X hX
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
      exact erase_minimiser hA hB hdiam (hSB hx)
    · intro X hX Y hY hne hXY
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
      exact hne (congrArg B.erase (hinj hx hy (moment_eq_of_congruent_erases (hSB hx) (hSB hy) hXY)))
  have hm : (m : ℕ∞) ≤ (T.card : ℕ∞) := by exact_mod_cast hTcard ▸ hcard
  unfold h
  exact le_iSup_of_le T (le_iSup_of_le hT hm)

/-- Diameter minimizers exist and obey the upper bound supplied by a square grid. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ²,
    IsMinimiser n A ∧ Metric.diam (A : Set ℝ²) ≤ Real.sqrt (2 * n)

/-- A separated set within the square-grid diameter bound has arbitrarily many
distinct second moments for sufficiently large cardinality. Its second moment at
a point is a constant plus its cardinality times the squared distance to the
centroid. Unit separation bounds the multiplicity of each centroid radius by
packing disjoint half-unit disks in an annulus. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ B ∈ separatedSets (n + 1),
    Metric.diam (B : Set ℝ²) ≤ Real.sqrt (2 * n) →
    ∃ S : Finset ℝ², S ⊆ B ∧ m ≤ S.card ∧
      Set.InjOn (fun x => ∑ z ∈ B, dist x z ^ 2) (S : Set ℝ²)

/-- At strict increases of the optimal diameter, the number of congruence classes
of minimizers tends to infinity. -/
def H3 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∀ B ∈ separatedSets (n + 1), Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)) →
    (m : ℕ∞) ≤ h n

theorem main : H1 → H2 → H3 → type_of% @Erdos103.erdos_103 := by
  intro hexist hplateau hjump
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro m
  filter_upwards [hexist, hplateau (m + 1), hjump (m + 1)] with n hn hp hj
  obtain ⟨A, hA, hAdiam⟩ := hn
  have hm : ((m + 1 : ℕ) : ℕ∞) ≤ h n := by
    by_cases hstrict : ∀ B ∈ separatedSets (n + 1),
        Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)
    · exact hj A hA hstrict
    · push Not at hstrict
      obtain ⟨B, hB, hBdiam⟩ := hstrict
      obtain ⟨S, hSB, hcard, hinj⟩ := hp B hB (hBdiam.trans hAdiam)
      exact count_of_plateau hA hB hBdiam hSB hcard hinj
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hm

end OMA.R_Erdos103_erdos_103_R2
