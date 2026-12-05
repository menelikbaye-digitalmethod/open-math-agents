import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7

/-! Shortened by @P46V using Codex. The square-reciprocal sum is bounded over all odd integers at least five. -/

namespace OMA.E1052R7
open Finset

lemma prod_mul_one_sub_sum_le (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hxa := hx a (mem_insert_self a s)
    have hrest : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := prod_nonneg fun i hi => by linarith [hrest i hi]
    have hT : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hrest
    nlinarith [ih hrest, mul_nonneg (mul_nonneg hP hxa) (add_nonneg hxa hT)]

lemma sum_range_le (N : ℕ) : ∑ j ∈ range N, (1 : ℚ) / (5 + 2 * (j : ℚ)) ^ 2 ≤ 1 / 8 := by
  suffices (∑ j ∈ range N, (1 : ℚ) / (5 + 2 * (j : ℚ)) ^ 2) +
      1 / (2 * (4 + 2 * (N : ℚ))) ≤ 1 / 8 by
    linarith [show (0 : ℚ) ≤ 1 / (2 * (4 + 2 * (N : ℚ))) by positivity]
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    have : (1 : ℚ) / (5 + 2 * (N : ℚ)) ^ 2 + 1 / (2 * (4 + 2 * ((N : ℚ) + 1))) ≤
        1 / (2 * (4 + 2 * (N : ℚ))) := by
      have : (0 : ℚ) ≤ N := Nat.cast_nonneg N
      field_simp
      nlinarith [sq_nonneg (N : ℚ)]
    linarith

def F (c : ℕ) : ℚ := ∏ i ∈ range c, (1 + 1 / (6 * (i : ℚ) + 7))

lemma prod_le_F (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ F S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [F]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ p ∈ s, 7 ≤ p ∧ p % 6 = 1 := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨ha7, ha6⟩ := hS a (mem_insert_self a s)
    have hcard : s.card ≤ (a - 7) / 6 := by
      simpa using card_le_card_of_injOn (fun p => (p - 7) / 6) (t := range ((a - 7) / 6))
        (fun p hp => by obtain ⟨_, _⟩ := hs p hp; have := hlt p hp; simp; omega)
        (fun p hp q hq h => by obtain ⟨_, _⟩ := hs p hp; obtain ⟨_, _⟩ := hs q hq; dsimp at h; omega)
    rw [prod_insert ha, card_insert_of_notMem ha, F, prod_range_succ, mul_comm]
    refine mul_le_mul (ih hs) ?_ (by positivity) (by positivity)
    gcongr
    exact_mod_cast (by omega : 6 * s.card + 7 ≤ a)

lemma F_mono : Monotone F := monotone_nat_of_le_succ fun c => by
  rw [F, F, prod_range_succ]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity) (by linarith [show (0 : ℚ) ≤ 1 / (6 * (c : ℚ) + 7) by positivity])

lemma one_le_v2 (p : ℕ) (h : p % 6 = 1) : 1 ≤ (1 + p).factorization 2 := by
  apply Nat.prime_two.factorization_pos_of_dvd (by omega)
  omega

end OMA.E1052R7

open Finset OMA.E1052R7 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R7.H1 := by
  refine ⟨fun R e hR => ?_, fun S hS => ⟨?_, ?_⟩⟩
  · set x : ℕ → ℚ := fun q => 1 / ((q ^ e q : ℕ) : ℚ)
    have ho : ∀ q ∈ R, q % 2 = 1 := fun q hq =>
      Nat.odd_iff.mp ((hR q hq).1.odd_of_ne_two (by have := (hR q hq).2.1; omega))
    have hinj : Set.InjOn (fun q => (q - 5) / 2) (R : Set ℕ) := by
      intro q hq q' hq' h
      have h1 := (hR q hq).2.1
      have h2 := (hR q' hq').2.1
      have h3 := ho q hq
      have h4 := ho q' hq'
      change (q - 5) / 2 = (q' - 5) / 2 at h
      omega
    set S' : Finset ℕ := R.image (fun q => (q - 5) / 2)
    have hsum : ∑ q ∈ R, x q ≤ 1 / 8 :=
      calc ∑ q ∈ R, x q ≤ ∑ q ∈ R, (1 : ℚ) / (5 + 2 * (((q - 5) / 2 : ℕ) : ℚ)) ^ 2 := sum_le_sum fun q hq => by
            obtain ⟨_, h5, he⟩ := hR q hq
            have hq' : q = 5 + 2 * ((q - 5) / 2) := by have := ho q hq; omega
            have hq'' : (q : ℚ) = 5 + 2 * (((q - 5) / 2 : ℕ) : ℚ) := by exact_mod_cast hq'
            rw [← hq'']
            exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < q) he)

        _ = ∑ j ∈ S', (1 : ℚ) / (5 + 2 * (j : ℚ)) ^ 2 :=
            (sum_image (f := fun j : ℕ => (1 : ℚ) / (5 + 2 * (j : ℚ)) ^ 2) hinj).symm
        _ ≤ ∑ j ∈ range (S'.sup id + 1), (1 : ℚ) / (5 + 2 * (j : ℚ)) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj)))
              (fun _ _ _ => by positivity)
        _ ≤ 1 / 8 := sum_range_le _
    have hP : 0 ≤ ∏ q ∈ R, (1 + x q) := prod_nonneg fun q _ => by positivity
    nlinarith [prod_mul_one_sub_sum_le R x (fun q _ => by positivity)]
  · rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
    obtain ⟨hpp, h7, h6⟩ := hS p hp
    rcases (show p = 7 ∨ 13 ≤ p by omega) with rfl | h13
    · rw [show (1 + 7 : ℕ).factorization 2 = 3 by
        rw [show (1 + 7 : ℕ) = 2 ^ 3 by norm_num, Nat.prime_two.factorization_pow]; simp]
      norm_num
    · have hv := one_le_v2 p h6
      have h1 : (1 : ℚ) + 1 / (p : ℚ) ≤ 14 / 13 := by
        have : (1 : ℚ) / p ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h13)
        linarith
      exact h1.trans (le_self_pow₀ (by norm_num) (by omega))
  · intro hb
    have hcard : S.card ≤ 14 := by
      have := card_nsmul_le_sum S _ 1 fun p hp => one_le_v2 p (hS p hp).2.2
      simp only [smul_eq_mul, mul_one] at this; omega
    have h3 : F 14 < 28224 / 16705 := by norm_num [F, prod_range_succ]
    linarith [prod_le_F S (fun p hp => ⟨(hS p hp).2.1, (hS p hp).2.2⟩), F_mono hcard]
