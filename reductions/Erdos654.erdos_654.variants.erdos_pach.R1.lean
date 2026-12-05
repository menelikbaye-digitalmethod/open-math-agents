import FormalConjectures.ErdosProblems.«654»

/-!
# The Erdős–Pach variant of Erdős Problem 654

Count isosceles triples by their ordered base pairs and then by their centers.
-/

-- Reduction Erdos654.erdos_654.variants.erdos_pach.R1 of Erdős Problem 654 — erdos pach
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1

open Classical EuclideanGeometry Filter Finset
open scoped BigOperators

/-- Points in a fiber of size one contribute distinct image values. Every other point
contributes a collision with itself as first coordinate. -/
private theorem card_le_image_add_collisions {α β : Type*} (s : Finset α) (f : α → β) :
    s.card ≤ (s.image f).card + (s.offDiag.filter fun p ↦ f p.1 = f p.2).card := by
  let unique (y : α) := ∀ z ∈ s, f y = f z → y = z
  have hUnique : (s.filter unique).card ≤ (s.image f).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro y hy
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1
    · intro y hy z hz hyz
      exact (Finset.mem_filter.mp hy).2 z (Finset.mem_filter.mp hz).1 hyz
  have hRepeated : (s.filter fun y ↦ ¬unique y).card ≤
      (s.offDiag.filter fun p ↦ f p.1 = f p.2).card := by
    refine Finset.card_le_card_of_surjOn Prod.fst ?_
    intro y hy
    have ⟨hys, hyu⟩ := Finset.mem_filter.mp hy
    simp only [unique, not_forall] at hyu
    obtain ⟨z, hzs, heq, hne⟩ := hyu
    exact ⟨(y, z), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hys, hzs, hne⟩, heq⟩, rfl⟩
  rw [← Finset.card_filter_add_card_filter_not (s := s) (p := unique)]
  exact Nat.add_le_add hUnique hRepeated

/-- The number of ordered base pairs whose perpendicular bisector contains a point
of the configuration is subquadratic. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    InGeneralPosition A → Erdos654.AtMostTwoPerCircle A →
    ((A.offDiag.filter fun p ↦ ∃ x ∈ A, x ∈ AffineSubspace.perpBisector p.1 p.2).card :
      ℝ) < η * (n : ℝ) ^ 2

/-- In a planar set with no three collinear points, the perpendicular bisector of
two distinct points meets the set in at most two points. -/
def H2 : Prop :=
  ∀ A : Finset ℝ², NonTrilinear (A : Set ℝ²) → ∀ y z : ℝ², y ≠ z →
    (A.filter fun x ↦ x ∈ AffineSubspace.perpBisector y z).card ≤ 2

theorem main : H1 → H2 → type_of% @Erdos654.erdos_654.variants.erdos_pach := by
  intro hSparse hBisector ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  filter_upwards [hSparse (ε / 4) (by positivity), eventually_ge_atTop N] with n hn hnN
  intro A hA hGeneral hCircles
  let bases := A.offDiag.filter fun p ↦ ∃ x ∈ A, x ∈ AffineSubspace.perpBisector p.1 p.2
  let triples := (A.product A.offDiag).filter fun t ↦
    t.1 ∈ AffineSubspace.perpBisector t.2.1 t.2.2
  have hBases : (triples.image Prod.snd) ⊆ bases := by
    intro p hp
    obtain ⟨⟨x, q⟩, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hprod, hdist⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx, hq⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr ⟨hq, x, hx, hdist⟩
  have hTriples : triples.card ≤ 2 * bases.card := by
    calc
      triples.card ≤ 2 * (triples.image Prod.snd).card := by
        apply Finset.card_le_mul_card_image
        intro p hp
        have hp' := Finset.mem_offDiag.mp (Finset.mem_filter.mp (hBases hp)).1
        refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans
          (hBisector A hGeneral.1 p.1 p.2 hp'.2.2)
        · intro t ht
          obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
          obtain ⟨hprod, hdist⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, heq ▸ hdist⟩
        · intro t ht u hu hfst
          exact Prod.ext hfst ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm)
      _ ≤ 2 * bases.card := Nat.mul_le_mul_left _ (Finset.card_le_card hBases)
  have hSum : triples.card = ∑ x ∈ A, (triples.filter fun t ↦ t.1 = x).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro t ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hLocal (x : ℝ²) (hx : x ∈ A) :
      A.card - 1 ≤ distinctDistancesFrom A x + (triples.filter fun t ↦ t.1 = x).card := by
    rw [← Finset.card_erase_of_mem hx]
    refine (card_le_image_add_collisions (A.erase x) fun y ↦ dist y x).trans ?_
    apply Nat.add_le_add
    · unfold distinctDistancesFrom
      apply Finset.card_le_card
      intro r hr
      simpa only [Finset.mem_image, Finset.mem_erase] using hr
    · refine Finset.card_le_card_of_injOn (fun p ↦ (x, p)) ?_ ?_
      · intro p hp
        obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
        obtain ⟨hy, hz, hne⟩ := Finset.mem_offDiag.mp hp
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_offDiag.mpr
            ⟨Finset.mem_of_mem_erase hy, Finset.mem_of_mem_erase hz, hne⟩⟩,
            AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr heq⟩
      · intro p _ q _ heq
        exact congrArg Prod.snd heq
  have hSize : 2 / ε < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast hnN)
  have hMargin : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hSize
  have hnPos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hSize
  have hnOne : 1 ≤ n := by exact_mod_cast hnPos
  have hUpper : (triples.card : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    have hTriples' : (triples.card : ℝ) ≤ 2 * (bases.card : ℝ) := by
      exact_mod_cast hTriples
    have hBases' : (bases.card : ℝ) < (ε / 4) * (n : ℝ) ^ 2 :=
      hn A hA hGeneral hCircles
    linarith
  by_contra! hAll
  have hLower : ∀ x ∈ A, (ε / 2) * (n : ℝ) ≤
      ((triples.filter fun t ↦ t.1 = x).card : ℝ) := by
    intro x hx
    have hloc := hLocal x hx
    rw [hA] at hloc
    have hloc' : ((n - 1 : ℕ) : ℝ) ≤ (distinctDistancesFrom A x : ℝ) +
        ((triples.filter fun t ↦ t.1 = x).card : ℝ) := by exact_mod_cast hloc
    rw [Nat.cast_sub hnOne, Nat.cast_one] at hloc'
    linarith [hAll x hx]
  have hTotal := Finset.sum_le_sum hLower
  simp only [Finset.sum_const, nsmul_eq_mul, hA] at hTotal
  rw [← Nat.cast_sum, ← hSum] at hTotal
  rw [show (n : ℝ) * (ε / 2 * (n : ℝ)) = (ε / 2) * (n : ℝ) ^ 2 by ring] at hTotal
  exact hUpper.not_ge hTotal

end OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1
