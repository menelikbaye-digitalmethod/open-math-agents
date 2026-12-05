import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5

/-!
# Step H1 of reduction Erdos101.erdos_101.R1.H1.R5 (Erdős Problem 101)

AI-assisted: written with Claude Code. Credit: @timlantin. Reduction R1.H1.R5 by @mattdorman.

General `x`-position by a horizontal shear `(x, y) ↦ (x + μ y, y)`.

The shear is a linear bijection of the plane (its inverse is the shear with parameter
`-μ`), so it preserves collinearity, cardinalities, and maps the lines determined by `S`
with exactly `k` points of `S` bijectively onto those of the sheared configuration.
Two distinct points `p, q` acquire the same `x`-coordinate only when
`μ = (q 0 - p 0) / (p 1 - q 1)`, so all but finitely many `μ` work.
-/

namespace Erdos101Shear

open EuclideanGeometry
open scoped Classical

/-- The horizontal shear is a linear map. -/
lemma shear_linear (μ : ℝ) : ∃ f : ℝ² →ₗ[ℝ] ℝ², ∀ p : ℝ², f p =
    (p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
  refine ⟨{ toFun := (fun p => (p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)), map_add' := ?_, map_smul' := ?_ },
    fun p => rfl⟩
  · intro p q
    ext i
    fin_cases i <;> (simp; try ring)
  · intro c p
    ext i
    fin_cases i <;> (simp; try ring)

/-- A linear bijection of the plane preserves `NonCollinearFor`. -/
lemma nonCollinearFor_image (f g : ℝ² →ₗ[ℝ] ℝ²) (hgf : ∀ p, g (f p) = p)
    (hfg : ∀ p, f (g p) = p) (n : ℕ) (S : Set ℝ²) (h : NonCollinearFor n S) :
    NonCollinearFor n (f '' S) := by
  intro A hA hfin hcard hcol
  refine h (g '' A) ?_ (hfin.image _) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hA ha
    rw [hgf]
    exact hs
  · rw [Set.ncard_image_of_injective _ (Function.LeftInverse.injective hfg)]
    exact hcard
  · obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) A).mp hcol
    refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨g p₀, g v, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr⟩ := hv a ha
    refine ⟨r, ?_⟩
    rw [hr, vadd_eq_add, vadd_eq_add, map_add, map_smul]

/-- A linear bijection of the plane maps `k`-rich determined lines to `k`-rich determined
lines of the image configuration. -/
lemma linesWithPointsFor_map (f g : ℝ² →ₗ[ℝ] ℝ²) (hgf : ∀ p, g (f p) = p)
    (k : ℕ) (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor k S) :
    L.map f.toAffineMap ∈ linesWithPointsFor k (f '' S) := by
  have hinj : Function.Injective f := Function.LeftInverse.injective hgf
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  refine ⟨⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, fun h => hab (hinj h), ?_⟩, ?_⟩
  · rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  · rw [AffineSubspace.coe_map]
    have himg : (⇑f.toAffineMap '' (↑(affineSpan ℝ {a, b}) : Set ℝ²)) ∩ f '' S =
        f '' ((↑(affineSpan ℝ {a, b}) : Set ℝ²) ∩ S) := by
      rw [Set.image_inter hinj]
      rfl
    rw [himg, Set.ncard_image_of_injective _ hinj]
    exact hcard

/-- The full shear normalization. -/
lemma shear_normalization (τ : ℝ) (S T : Finset ℝ²)
    (hS : NonCollinearFor 5 (S : Set ℝ²)) (hT : τ * S.card ≤ T.card)
    (hA : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ μ : ℝ, ∃ sh : ℝ² → ℝ², (sh = fun p =>
        (p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)) ∧
      (∀ p ∈ S.image sh, ∀ q ∈ S.image sh, p 0 = q 0 → p = q) ∧
      NonCollinearFor 5 ((S.image sh : Finset ℝ²) : Set ℝ²) ∧
      τ * (S.image sh).card ≤ (T.image sh).card ∧
      ∀ p ∈ T.image sh, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.image sh).card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 ((S.image sh : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  obtain ⟨f, hf⟩ := shear_linear μ
  obtain ⟨g, hg⟩ := shear_linear (-μ)
  have hf0 : ∀ p : ℝ², f p 0 = p 0 + μ * p 1 := by
    intro p
    rw [hf]
    simp
  have hf1 : ∀ p : ℝ², f p 1 = p 1 := by
    intro p
    rw [hf]
    simp
  have hg0 : ∀ p : ℝ², g p 0 = p 0 + -μ * p 1 := by
    intro p
    rw [hg]
    simp
  have hg1 : ∀ p : ℝ², g p 1 = p 1 := by
    intro p
    rw [hg]
    simp
  have hgf : ∀ p, g (f p) = p := by
    intro p
    ext i
    fin_cases i
    · show g (f p) 0 = p 0
      rw [hg0, hf0, hf1]
      ring
    · show g (f p) 1 = p 1
      rw [hg1, hf1]
  have hfg : ∀ p, f (g p) = p := by
    intro p
    ext i
    fin_cases i
    · show f (g p) 0 = p 0
      rw [hf0, hg0, hg1]
      ring
    · show f (g p) 1 = p 1
      rw [hf1, hg1]
  have hinj : Function.Injective f := Function.LeftInverse.injective hgf
  have hsh : (⇑f : ℝ² → ℝ²) = fun p =>
      (p 0 + μ * p 1) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      p 1 • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := funext hf
  have hScard : (S.image f).card = S.card := Finset.card_image_of_injective _ hinj
  have hTcard : (T.image f).card = T.card := Finset.card_image_of_injective _ hinj
  refine ⟨μ, f, hsh, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    rw [hf0, hf0] at hpq
    by_cases h1 : a 1 = b 1
    · have h0 : a 0 = b 0 := by
        rw [h1] at hpq
        linarith
      have hab : a = b := by
        ext i
        fin_cases i
        · exact h0
        · exact h1
      rw [hab]
    · exfalso
      apply hμ
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      have hne : a 1 - b 1 ≠ 0 := sub_ne_zero.mpr h1
      show (b 0 - a 0) / (a 1 - b 1) = μ
      rw [div_eq_iff hne]
      linarith
  · rw [Finset.coe_image]
    exact nonCollinearFor_image f g hgf hfg 5 _ hS
  · rw [hScard, hTcard]
    exact hT
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨A, hAcard, hAL⟩ := hA a ha
    have hmapinj : Function.Injective
        (fun L : AffineSubspace ℝ ℝ² => L.map f.toAffineMap) := by
      intro L1 L2 h
      have h2 := congrArg (fun L : AffineSubspace ℝ ℝ² => L.map g.toAffineMap) h
      simp only [AffineSubspace.map_map] at h2
      have hid : g.toAffineMap.comp f.toAffineMap = AffineMap.id ℝ ℝ² := by
        ext p : 1
        exact hgf p
      rw [hid, AffineSubspace.map_id, AffineSubspace.map_id] at h2
      exact h2
    refine ⟨A.image (fun L : AffineSubspace ℝ ℝ² => L.map f.toAffineMap), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hmapinj, hScard]
      exact hAcard
    · intro L' hL'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      obtain ⟨haL, hLlines⟩ := hAL L hL
      refine ⟨AffineSubspace.mem_map_of_mem f.toAffineMap haL, ?_⟩
      rw [Finset.coe_image]
      exact linesWithPointsFor_map f g hgf 4 _ L hLlines

end Erdos101Shear

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R5.H1
  intro τ _ S T _ hS hT hA
  obtain ⟨μ, sh, hsh, h⟩ := Erdos101Shear.shear_normalization τ S T hS hT hA
  subst hsh
  exact ⟨μ, h⟩
