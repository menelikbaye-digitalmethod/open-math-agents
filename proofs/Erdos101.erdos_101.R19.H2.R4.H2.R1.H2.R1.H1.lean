import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R19.H2.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R19.H2.R4.H2.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1_H1

open EuclideanGeometry
open scoped BigOperators
private lemma od_zero_collinear (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) (A : Set ℝ²)
    (hA : ∀ w ∈ A, α * w 0 + β * w 1 + γ = 0) : Collinear ℝ A := by
  rcases Set.eq_empty_or_nonempty A with hE | ⟨p₀, hp₀⟩
  · rw [hE]
    first
      | exact collinear_empty ℝ ℝ²
      | exact collinear_empty ℝ _
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg β]
    · have := lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg α]
  have hD : α ^ 2 + β ^ 2 ≠ 0 := ne_of_gt hpos
  rw [collinear_iff_of_mem hp₀]
  refine ⟨(-β) • EuclideanSpace.single 0 1 + α • EuclideanSpace.single 1 1, fun p hp => ?_⟩
  have key : α * (p 0 - p₀ 0) + β * (p 1 - p₀ 1) = 0 := by
    linear_combination hA p hp - hA p₀ hp₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (α * (p 1 - p₀ 1) - β * (p 0 - p₀ 0)) / (α ^ 2 + β ^ 2) :=
    ⟨_, rfl⟩
  have e0 : r * (-β) = p 0 - p₀ 0 := by
    rw [hr, div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination (-α) * key
  have e1 : r * α = p 1 - p₀ 1 := by
    rw [hr, div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination (-β) * key
  refine ⟨r, ?_⟩
  ext i
  fin_cases i
  · simp [EuclideanSpace.single_apply]
    linarith [e0]
  · simp [EuclideanSpace.single_apply]
    linarith [e1]

private lemma od_pt_ext {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · first | exact h0 | simpa using h0
  · first | exact h1 | simpa using h1

private lemma od_ncf_iff : ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) := by
  intro S
  constructor
  · intro hS G hG hc hdet
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
    apply hS (G : Set ℝ²) (Finset.coe_subset.mpr hG) G.finite_toSet
      (by rw [Set.ncard_coe_finset]; exact hc)
    apply od_zero_collinear (b 1 - a 1) (-(b 0 - a 0)) (-(b 1 - a 1) * a 0 + (b 0 - a 0) * a 1)
    · by_contra hcon
      push_neg at hcon
      apply hab
      apply od_pt_ext <;> linarith [hcon.1, hcon.2]
    · intro w hw
      have h := hdet a ha b hb w (Finset.mem_coe.mp hw)
      linear_combination -h
  · intro h A hA hfin hcard hcol
    obtain ⟨G, rfl⟩ := hfin.exists_finset_coe
    apply h G (Finset.coe_subset.mp hA) (by rwa [Set.ncard_coe_finset] at hcard)
    intro a ha b hb c hc
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.mpr ha)).mp hcol
    obtain ⟨rb, hrb⟩ := hv b (Finset.mem_coe.mpr hb)
    obtain ⟨rc, hrc⟩ := hv c (Finset.mem_coe.mpr hc)
    have e : ∀ (r : ℝ) (i : Fin 2), (r • v +ᵥ a) i = r * v i + a i := by
      intro r i
      first
        | rfl
        | simp [vadd_eq_add, smul_eq_mul]
        | (simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul])
        | (simp; ring)
    rw [hrb, hrc]
    simp only [e]
    ring

theorem leaf : OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1.H1
  exact od_ncf_iff

end ODStep_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1.H1 := ODStep_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1_H1.leaf
