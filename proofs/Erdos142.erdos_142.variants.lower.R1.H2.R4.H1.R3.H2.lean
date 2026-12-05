import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3
-- Credit: @futurum-dev

/-! Every element x of A lies in a block (4 * 4^j, 5 * 4^j], where log_4 x = j + 1 and the weight
log_4(x) / x is at most (j + 1) / 4^(j + 1). Grouping a finite sum by L = log_4 x, the block with
L = j + 1 contributes at most |A_j| (j + 1) / 4^(j + 1) <= C / (4 L^2), so all finite sums are bounded by
(C / 4) times the sum of 1 / L^2. -/

namespace OMA142Blocks

lemma log_block {x j : ℕ} (h1 : 4 * 4 ^ j < x) (h2 : x ≤ 5 * 4 ^ j) : Nat.log 4 x = j + 1 := by
  rw [Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero j))]
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

theorem main (A : Set ℕ) (hA : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) (C : ℝ)
    (hC : ∀ j : ℕ, ((j : ℝ) + 1) ^ 3 *
        ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ) ≤ C * (4 : ℝ) ^ j) :
    Summable (A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n)) := by
  classical
  have hC0 : 0 ≤ C := by
    have h := hC 0
    norm_num at h
    exact le_trans (Nat.cast_nonneg _) h
  have hS : Summable (fun L : ℕ => 1 / ((L : ℝ)) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply summable_of_sum_le (c := C / 4 * ∑' L : ℕ, 1 / ((L : ℝ)) ^ 2)
  · intro n
    exact Set.indicator_nonneg (fun x _ => by positivity) n
  · intro u
    have e : ∑ x ∈ u, A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) x
        = ∑ x ∈ u.filter (fun x => x ∈ A), (Nat.log 4 x : ℝ) / x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ A <;> simp [hx]
    rw [e, ← Finset.sum_fiberwise_of_maps_to (g := fun x => Nat.log 4 x)
      (t := (u.filter (fun x => x ∈ A)).image (Nat.log 4))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    have key : ∀ L ∈ (u.filter (fun x => x ∈ A)).image (Nat.log 4),
        ∑ x ∈ (u.filter (fun x => x ∈ A)).filter (fun x => Nat.log 4 x = L), (Nat.log 4 x : ℝ) / x
          ≤ C / 4 * (1 / ((L : ℝ)) ^ 2) := by
      intro L hL
      obtain ⟨x0, hx0, hx0L⟩ := Finset.mem_image.mp hL
      obtain ⟨j, hj1, hj2⟩ := hA x0 (Finset.mem_filter.mp hx0).2
      have hLj : L = j + 1 := by rw [← hx0L]; exact log_block hj1 hj2
      have hsub : (((u.filter (fun x => x ∈ A)).filter (fun x => Nat.log 4 x = L) : Finset ℕ) :
          Set ℕ) ⊆ A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) := by
        intro x hx
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hxA := (Finset.mem_filter.mp hx'.1).2
        obtain ⟨i, hi1, hi2⟩ := hA x hxA
        have hi : i + 1 = j + 1 := by rw [← log_block hi1 hi2, hx'.2, hLj]
        have hij : i = j := by omega
        subst hij
        exact ⟨hxA, hi1, hi2⟩
      have hcard : (((u.filter (fun x => x ∈ A)).filter (fun x => Nat.log 4 x = L)).card : ℝ)
          ≤ ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ) := by
        have h := Set.ncard_le_ncard hsub
          ((Set.finite_Ioc (4 * 4 ^ j) (5 * 4 ^ j)).subset Set.inter_subset_right)
        rw [Set.ncard_coe_finset] at h
        exact_mod_cast h
      have hterm : ∀ x ∈ (u.filter (fun x => x ∈ A)).filter (fun x => Nat.log 4 x = L),
          (Nat.log 4 x : ℝ) / x ≤ ((j : ℝ) + 1) / (4 * (4 : ℝ) ^ j) := by
        intro x hx
        have hx' := hsub (Finset.mem_coe.mpr hx)
        have hlog : Nat.log 4 x = j + 1 := log_block hx'.2.1 hx'.2.2
        have hxge : (4 * (4 : ℝ) ^ j) ≤ (x : ℝ) := by
          have : 4 * 4 ^ j ≤ x := hx'.2.1.le
          exact_mod_cast this
        rw [hlog]
        push_cast
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hxge
      have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
      rw [nsmul_eq_mul] at hsum
      have hCj := hC j
      have hP : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      have hL0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hLr : (L : ℝ) = (j : ℝ) + 1 := by rw [hLj]; push_cast; ring
      rw [hLr]
      have hm : (((u.filter (fun x => x ∈ A)).filter (fun x => Nat.log 4 x = L)).card : ℝ)
          * (((j : ℝ) + 1) / (4 * (4 : ℝ) ^ j))
          ≤ ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ) * (((j : ℝ) + 1) / (4 * (4 : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have e1 : ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ) * (((j : ℝ) + 1) / (4 * (4 : ℝ) ^ j))
          = (((j : ℝ) + 1) ^ 3 * ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ))
            / (4 * (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2) := by
        field_simp
      have e2 : C / 4 * (1 / ((j : ℝ) + 1) ^ 2)
          = (C * (4 : ℝ) ^ j) / (4 * (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2) := by
        field_simp
      have h3 : (((j : ℝ) + 1) ^ 3 * ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ))
            / (4 * (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2)
          ≤ (C * (4 : ℝ) ^ j) / (4 * (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_right hCj (by positivity)
      linarith
    calc ∑ L ∈ (u.filter (fun x => x ∈ A)).image (Nat.log 4),
          ∑ x ∈ (u.filter (fun x => x ∈ A)).filter (fun x => Nat.log 4 x = L), (Nat.log 4 x : ℝ) / x
        ≤ ∑ L ∈ (u.filter (fun x => x ∈ A)).image (Nat.log 4), C / 4 * (1 / ((L : ℝ)) ^ 2) :=
          Finset.sum_le_sum key
      _ = C / 4 * ∑ L ∈ (u.filter (fun x => x ∈ A)).image (Nat.log 4), 1 / ((L : ℝ)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C / 4 * ∑' L : ℕ, 1 / ((L : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

end OMA142Blocks

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3.H2 :=
  fun A hA C hC => OMA142Blocks.main A hA C hC
