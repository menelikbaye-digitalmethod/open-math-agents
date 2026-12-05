import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1
-- Credit: @bnb9001
-- Reused code: chord_sum is copied from the n_five_le.R1.H3.R1 reduction; the radius colouring
-- comes from n_five_le.R1.H3.R3 (@ivillar #4882, @Genbox #1550).

/-! # A fan four-cycle is a parallelogram

If the triangles `a b₁ b₂`, `a b₂ b₃`, `a b₃ b₄`, `a b₄ b₁` have a common circumradius `r`, write
`oᵢ` for their centres. Two circles of radius `r` through `a` and `bᵢ` are swapped by the point
reflection in the midpoint of `a bᵢ`, so the sum of their centres is `a + bᵢ` (`chord_sum`).
Adding the four relations gives `b₁ + b₃ = b₂ + b₄`. The point reflection `y ↦ b₁ + b₃ - y` then
maps the face `b₁ b₂ b₃` onto `b₃ b₄ b₁` and `b₂ b₃ b₄` onto `b₄ b₁ b₂`, so these two pairs of faces
have equal circumradii. General position supplies the four circumcircles and keeps the four
centres apart (two equal centres would put four points on a circle). -/

namespace OMA.FanCycleH2
open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

theorem reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

/-- Two circles of the same radius through three common points of a set in general position,
together with a fourth point, would put four points on a circle. -/
theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

theorem fan_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  -- o₁ (a b₁ b₂) vs o₂ (a b₄ b₁): points a b₂ b₁ b₄
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₁ (a b₁ b₂) vs o₃ (a b₂ b₃)
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₂ (a b₄ b₁) vs o₄ (a b₃ b₄)
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₃ (a b₂ b₃) vs o₄ (a b₃ b₄)
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
    rw [hb, hc, hd, he]; abel
  have k := congrArg (fun z => z - (a + a)) this
  have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
  have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
  change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
  rw [l, m] at k
  exact k

end OMA.FanCycleH2

open Finset EuclideanGeometry Erdos827 OMA.FanCycleH2 in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H2 := by
  classical
  intro X gp
  obtain ⟨c, track, -⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have hNF := gp.2
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ4, a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := mem_filter.mp hQ
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
  refine mem_filter.mpr ⟨hQ4, ?_⟩
  have d := distinct4 Q4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  have par := fan_parallelogram hNF ha h₁ h₂ h₃ h₄ a1 a2 a3 a4
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41
  obtain ⟨F1, hF1⟩ : ∃ F : Finset ℝ², F = {b₁, b₂, b₃} := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : Finset ℝ², F = {b₂, b₃, b₄} := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : Finset ℝ², F = {b₃, b₄, b₁} := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F : Finset ℝ², F = {b₄, b₁, b₂} := ⟨_, rfl⟩
  have face (F : Finset ℝ²) (x y z : ℝ²) (hF : F = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) (hx : x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²))
      (hy : y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²)) (hz : z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²)) :
      F ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3 ∧ OnCircleOfRadius F (c F) := by
    have sub : F ⊆ {b₁, b₂, b₃, b₄} := by
      rw [hF]; intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have c3 : F.card = 3 := by rw [hF]; exact card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
    exact ⟨mem_powersetCard.mpr ⟨sub, c3⟩, (track F (sub.trans QX) c3 (c F)).mp rfl⟩
  obtain ⟨m1, o1⟩ := face F1 b₁ b₂ b₃ hF1 d12 d13 d23 (by simp) (by simp) (by simp)
  obtain ⟨m2, o2⟩ := face F2 b₂ b₃ b₄ hF2 d23 d24 d34 (by simp) (by simp) (by simp)
  obtain ⟨m3, -⟩ := face F3 b₃ b₄ b₁ hF3 d34 d13.symm d14.symm (by simp) (by simp) (by simp)
  obtain ⟨m4, -⟩ := face F4 b₄ b₁ b₂ hF4 d14.symm d24.symm d12 (by simp) (by simp) (by simp)
  have e2 : b₁ + b₃ - b₂ = b₄ := by rw [par]; abel
  have e4 : b₁ + b₃ - b₄ = b₂ := by rw [par]; abel
  have e1 : b₁ + b₃ - b₁ = b₃ := by abel
  have e3 : b₁ + b₃ - b₃ = b₁ := by abel
  have o3 : OnCircleOfRadius F3 (c F1) := by
    apply reflect_circle b₁ b₃ _ _ o1
    intro y hy
    rw [hF3] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e3]; simp [hF1]
    · rw [e4]; simp [hF1]
    · rw [e1]; simp [hF1]
  have o4 : OnCircleOfRadius F4 (c F2) := by
    apply reflect_circle b₁ b₃ _ _ o2
    intro y hy
    rw [hF4] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e4]; simp [hF2]
    · rw [e1]; simp [hF2]
    · rw [e2]; simp [hF2]
  have n12 : F1 ≠ F2 := fun e => by
    have : b₁ ∈ F2 := by rw [← e, hF1]; simp
    rw [hF2] at this; simp only [mem_insert, mem_singleton] at this; tauto
  have n13 : F1 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e, hF1]; simp
    rw [hF3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d23 h
    · exact d24 h
    · exact d12 h.symm
  have n14 : F1 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF1]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have n23 : F2 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e, hF2]; simp
    rw [hF3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d23 h
    · exact d24 h
    · exact d12 h.symm
  have n24 : F2 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF2]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have n34 : F3 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF3]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have sub : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      ((({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3 ×ˢ
        ({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m1, m3⟩, n13.symm, c F1, o1, o3⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m3, m1⟩, n13, c F1, o3, o1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m2, m4⟩, n24.symm, c F2, o2, o4⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m4, m2⟩, n24, c F2, o4, o2⟩
  have c4 : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; exact n24 (Prod.ext_iff.mp h).1
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n23 h.1.symm, fun h => n34 h.1⟩
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n13 h.1, fun h => n12 h.1, fun h => n14 h.1⟩
  have := card_le_card sub
  omega
