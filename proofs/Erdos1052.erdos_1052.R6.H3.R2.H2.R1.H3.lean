import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R6.H3.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R6.H3.R2.H2.R1
-- Credit: @zzzfu411
-- Proof: induction on K for an arbitrary rational target r = prod (1 + 1/x i); a smallest entry m
-- satisfies r <= (1 + 1/m)^(K+1) <= 1 + (2^(K+1) - 1)/m, which bounds m, and the remaining entries
-- form an instance with target r * m / (m + 1).

namespace OMA.W9Egypt

/-- A Bernoulli-type upper bound: for `0 ≤ t ≤ 1`, `(1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t`. -/
theorem bern (n : ℕ) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ (1 + t) := by linarith
    have htt : t * t ≤ t := by nlinarith
    calc (1 + t) ^ (n + 1) = (1 + t) ^ n * (1 + t) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih h3
      _ ≤ 1 + (2 ^ (n + 1) - 1) * t := by
        rw [pow_succ]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr htt)]

/-- Finitely many multisets of at most `K` positive integers have `∏ (1 + 1 / x i) = r`:
every entry is bounded in terms of `K` and `r`. Induction on `K`, removing a smallest entry. -/
theorem main_bound (K : ℕ) : ∀ r : ℚ, ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ), s.card ≤ K →
    (∀ i ∈ s, 0 < x i) → (∏ i ∈ s, (((x i : ℚ) + 1) / (x i : ℚ))) = r →
    ∀ i ∈ s, x i ≤ B := by
  induction K with
  | zero =>
    intro r
    refine ⟨0, ?_⟩
    intro s x hs _ _ i hi
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    simp [hs0] at hi
  | succ K ih =>
    intro r
    choose f hf using ih
    refine ⟨⌊((2 : ℚ) ^ (K + 1) - 1) / (r - 1)⌋₊ +
      ∑ m ∈ Finset.range (⌊((2 : ℚ) ^ (K + 1) - 1) / (r - 1)⌋₊ + 1),
        f (r * (m : ℚ) / ((m : ℚ) + 1)), ?_⟩
    intro s x hs hpos hprod i hi
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image s x ⟨i, hi⟩
    have hm1 : 1 ≤ x i0 := hpos i0 hi0
    have hmq : (1 : ℚ) ≤ (x i0 : ℚ) := by exact_mod_cast hm1
    have hm0 : (0 : ℚ) < (x i0 : ℚ) := by linarith
    have hfac_ge : ∀ j ∈ s, (1 : ℚ) ≤ ((x j : ℚ) + 1) / (x j : ℚ) := by
      intro j hj
      have hxj : (0 : ℚ) < x j := by exact_mod_cast hpos j hj
      rw [le_div_iff₀ hxj]
      linarith
    have hfac_nonneg : ∀ j ∈ s, (0 : ℚ) ≤ ((x j : ℚ) + 1) / (x j : ℚ) :=
      fun j hj => le_trans zero_le_one (hfac_ge j hj)
    have hfac_le : ∀ j ∈ s, ((x j : ℚ) + 1) / (x j : ℚ) ≤ ((x i0 : ℚ) + 1) / (x i0 : ℚ) := by
      intro j hj
      have hxj : (x i0 : ℚ) ≤ x j := by exact_mod_cast hmin j hj
      have hxj0 : (0 : ℚ) < x j := by linarith
      rw [div_le_div_iff₀ hxj0 hm0]
      nlinarith
    -- the product is at most ((m + 1) / m) ^ (K + 1)
    have hup : r ≤ (((x i0 : ℚ) + 1) / (x i0 : ℚ)) ^ (K + 1) := by
      rw [← hprod]
      calc (∏ j ∈ s, (((x j : ℚ) + 1) / (x j : ℚ)))
          ≤ ∏ _j ∈ s, (((x i0 : ℚ) + 1) / (x i0 : ℚ)) := Finset.prod_le_prod hfac_nonneg hfac_le
        _ = (((x i0 : ℚ) + 1) / (x i0 : ℚ)) ^ s.card := Finset.prod_const _
        _ ≤ (((x i0 : ℚ) + 1) / (x i0 : ℚ)) ^ (K + 1) :=
          pow_le_pow_right₀ (hfac_ge i0 hi0) hs
    -- split off the smallest entry
    have hsplit : ((x i0 : ℚ) + 1) / (x i0 : ℚ) *
        ∏ j ∈ s.erase i0, (((x j : ℚ) + 1) / (x j : ℚ)) = r := by
      rw [Finset.mul_prod_erase s (fun j => ((x j : ℚ) + 1) / (x j : ℚ)) hi0]
      exact hprod
    have hrest_ge : (1 : ℚ) ≤ ∏ j ∈ s.erase i0, (((x j : ℚ) + 1) / (x j : ℚ)) := by
      have h := Finset.prod_le_prod (s := s.erase i0) (f := fun _ => (1 : ℚ))
        (g := fun j => ((x j : ℚ) + 1) / (x j : ℚ)) (fun _ _ => zero_le_one)
        (fun j hj => hfac_ge j (Finset.mem_of_mem_erase hj))
      simpa using h
    have hfirst : ((x i0 : ℚ) + 1) / (x i0 : ℚ) = 1 + 1 / (x i0 : ℚ) := by
      field_simp
    have hlow : 1 + 1 / (x i0 : ℚ) ≤ r := by
      rw [← hsplit, ← hfirst]
      have hpos1 : (0 : ℚ) ≤ ((x i0 : ℚ) + 1) / (x i0 : ℚ) := hfac_nonneg i0 hi0
      nlinarith
    have ht0 : (0 : ℚ) ≤ 1 / (x i0 : ℚ) := by positivity
    have ht1 : 1 / (x i0 : ℚ) ≤ 1 := by
      rw [div_le_one hm0]; exact hmq
    have hb := bern (K + 1) (1 / (x i0 : ℚ)) ht0 ht1
    have hr1 : 0 < r - 1 := by
      have : (0 : ℚ) < 1 / (x i0 : ℚ) := by positivity
      linarith
    -- the smallest entry is bounded
    have hmM : x i0 ≤ ⌊((2 : ℚ) ^ (K + 1) - 1) / (r - 1)⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hr1]
      have key : r - 1 ≤ ((2 : ℚ) ^ (K + 1) - 1) * (1 / (x i0 : ℚ)) := by
        have h4 : r ≤ 1 + ((2 : ℚ) ^ (K + 1) - 1) * (1 / (x i0 : ℚ)) := by
          rw [hfirst] at hup
          exact le_trans hup hb
        linarith
      have h2 : (0 : ℚ) ≤ 2 ^ (K + 1) - 1 := by
        have : (1 : ℚ) ≤ 2 ^ (K + 1) := one_le_pow₀ (by norm_num)
        linarith
      calc (x i0 : ℚ) * (r - 1) ≤ (x i0 : ℚ) * (((2 : ℚ) ^ (K + 1) - 1) * (1 / (x i0 : ℚ))) :=
            mul_le_mul_of_nonneg_left key hm0.le
        _ = (2 : ℚ) ^ (K + 1) - 1 := by field_simp
    by_cases hii : i = i0
    · subst hii
      exact le_trans hmM (Nat.le_add_right _ _)
    · have hi' : i ∈ s.erase i0 := Finset.mem_erase.mpr ⟨hii, hi⟩
      have hcard : (s.erase i0).card ≤ K := by
        rw [Finset.card_erase_of_mem hi0]; omega
      have hne0 : (x i0 : ℚ) ≠ 0 := hm0.ne'
      have hne1 : (x i0 : ℚ) + 1 ≠ 0 := by linarith
      have e1 : r * (x i0 : ℚ) =
          ((x i0 : ℚ) + 1) * ∏ j ∈ s.erase i0, (((x j : ℚ) + 1) / (x j : ℚ)) := by
        rw [← hsplit, mul_right_comm, div_mul_cancel₀ _ hne0]
      have hrest : ∏ j ∈ s.erase i0, (((x j : ℚ) + 1) / (x j : ℚ)) =
          r * (x i0 : ℚ) / ((x i0 : ℚ) + 1) := by
        rw [e1, mul_div_cancel_left₀ _ hne1]
      have hbound := hf _ (s.erase i0) x hcard (fun j hj => hpos j (Finset.mem_of_mem_erase hj))
        hrest i hi'
      have hmem : x i0 ∈ Finset.range (⌊((2 : ℚ) ^ (K + 1) - 1) / (r - 1)⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hmM)
      have hsum := Finset.single_le_sum (f := fun m : ℕ => f (r * (m : ℚ) / ((m : ℚ) + 1)))
        (fun _ _ => Nat.zero_le _) hmem
      exact le_trans hbound (le_trans hsum (Nat.le_add_left _ _))

theorem target : ∀ K : ℕ, ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ), s.card ≤ K →
    (∀ i ∈ s, 0 < x i) →
    (∏ i ∈ s, (1 + x i)) = 2 * (∏ i ∈ s, x i) →
    ∀ i ∈ s, x i ≤ B := by
  intro K
  obtain ⟨B, hB⟩ := main_bound K 2
  refine ⟨B, fun s x hs hpos heq => hB s x hs hpos ?_⟩
  have hne : ∀ i ∈ s, (x i : ℚ) ≠ 0 := fun i hi => by exact_mod_cast (hpos i hi).ne'
  have hp : (∏ i ∈ s, (x i : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  rw [Finset.prod_div_distrib, div_eq_iff hp]
  have hc := congrArg (fun n : ℕ => (n : ℚ)) heq
  simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hc
  rw [Finset.prod_congr rfl (fun i _ => add_comm ((x i : ℚ)) 1)]
  exact hc

end OMA.W9Egypt

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1.H3 := by
  exact OMA.W9Egypt.target
