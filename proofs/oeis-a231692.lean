import OMAStatements.S_oeis_a231692
import Mathlib

/-!
Proof that the terms of the A231692 sequence f are distinct (after Don Reble, Nov 2013).

For m < n, f n - f m is a signed sum of 1/k over the interval m < k <= n. In such an
interval exactly one k has the largest 2-adic valuation e (two multiples of 2^e with odd
cofactors would enclose a multiple of 2^(e+1)). Every other term has 2-adic valuation
above -e, so by the ultrametric inequality the rest of the sum cannot cancel the term
1/k, whose valuation is exactly -e. Hence the sum is nonzero.
-/

namespace A231692Proof

open OMA.S_oeis_a231692

/-- Each step adds `± 1 / (n + 1)`. -/
theorem f_succ (n : ℕ) : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ f (n + 1) = f n + s / ((n : ℚ) + 1) := by
  have h : f (n + 1) = step (f n) (n + 1) := rfl
  rw [h]
  unfold step
  push_cast
  split_ifs
  · exact ⟨-1, Or.inr rfl, by ring⟩
  · exact ⟨1, Or.inl rfl, by ring⟩

/-- In an interval of naturals the 2-adic valuation is maximal at a unique point. -/
theorem unique_max (m n : ℕ) (hmn : m < n) :
    ∃ k0 ∈ Finset.Ico m n, ∀ k ∈ Finset.Ico m n, k ≠ k0 →
      padicValNat 2 (k + 1) < padicValNat 2 (k0 + 1) := by
  have hne : (Finset.Ico m n).Nonempty := ⟨m, by simp [hmn]⟩
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.Ico m n)
    (fun k => padicValNat 2 (k + 1)) hne
  refine ⟨k0, hk0, fun k hk hne' => ?_⟩
  by_contra hlt'
  have hlt := not_lt.1 hlt'
  set e := padicValNat 2 (k0 + 1) with he
  have hP : 0 < 2 ^ e := by positivity
  have hd0 : 2 ^ e ∣ k0 + 1 := pow_padicValNat_dvd
  have hd : 2 ^ e ∣ k + 1 := (padicValNat_dvd_iff_le (by omega)).2 hlt
  obtain ⟨a, ha⟩ := hd0
  obtain ⟨b, hb⟩ := hd
  have hnot : ¬ 2 ^ (e + 1) ∣ k0 + 1 := pow_succ_padicValNat_not_dvd (by omega)
  have hodd : ¬ 2 ∣ a := by
    rintro ⟨c, rfl⟩
    exact hnot ⟨c, by rw [ha, pow_succ]; ring⟩
  have hk' := Finset.mem_Ico.1 hk
  have hk0' := Finset.mem_Ico.1 hk0
  have hab : a ≠ b := by
    rintro rfl
    exact hne' (by omega)
  -- a witness with valuation at least `e + 1`
  have key : ∀ c : ℕ, 2 ∣ c → c ≠ 0 → m < 2 ^ e * c → 2 ^ e * c ≤ n →
      False := by
    intro c hc hc0 h1 h2
    have hmem : 2 ^ e * c - 1 ∈ Finset.Ico m n := by
      simp only [Finset.mem_Ico]; omega
    have hpos : 2 ^ e * c - 1 + 1 = 2 ^ e * c := by
      have : 0 < 2 ^ e * c := by positivity
      omega
    have h3 := hmax _ hmem
    simp only [hpos] at h3
    have hdv : 2 ^ (e + 1) ∣ 2 ^ e * c := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_left _ hc
    have := (padicValNat_dvd_iff_le (by positivity)).1 hdv
    omega
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · -- a < b: use 2^e * (a + 1)
    refine key (a + 1) (by omega) (by omega) ?_ ?_
    · have : 2 ^ e * a < 2 ^ e * (a + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hP
      omega
    · have : 2 ^ e * (a + 1) ≤ 2 ^ e * b := Nat.mul_le_mul_left _ (by omega)
      omega
  · -- b < a: use 2^e * (a - 1)
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hb
      · exact h0
    refine key (a - 1) (by omega) (by omega) ?_ ?_
    · have : 2 ^ e * b ≤ 2 ^ e * (a - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have : 2 ^ e * (a - 1) < 2 ^ e * a := Nat.mul_lt_mul_of_pos_left (by omega) hP
      omega

/-- If every nonzero term has 2-adic valuation above `c`, so does a nonzero sum. -/
theorem sum_val (c : ℤ) (F : ℕ → ℚ) (S : Finset ℕ)
    (hF : ∀ i ∈ S, F i ≠ 0 → c < padicValRat 2 (F i)) :
    (∑ i ∈ S, F i) ≠ 0 → c < padicValRat 2 (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S haS ih =>
    intro hsum
    rw [Finset.sum_insert haS] at hsum ⊢
    have ih' := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    by_cases ha : F a = 0
    · rw [ha, zero_add] at hsum ⊢; exact ih' hsum
    by_cases hS : ∑ i ∈ S, F i = 0
    · rw [hS, add_zero] at hsum ⊢; exact hF a (Finset.mem_insert_self a S) ha
    have h1 := hF a (Finset.mem_insert_self a S) ha
    have h2 := ih' hS
    have h3 := padicValRat.min_le_padicValRat_add (p := 2) hsum
    exact lt_of_lt_of_le (lt_min h1 h2) h3

theorem val_term (s : ℚ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    padicValRat 2 (s / ((k : ℚ) + 1)) = -(padicValNat 2 (k + 1) : ℤ) := by
  have hk : ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
  rcases hs with rfl | rfl
  · rw [hk, one_div, padicValRat.inv, padicValRat.of_nat]
  · rw [hk, neg_div, padicValRat.neg, one_div, padicValRat.inv, padicValRat.of_nat]

/-- A signed harmonic sum over a nonempty interval is never zero. -/
theorem signed_sum_ne_zero (t : ℕ → ℚ) (ht : ∀ k, t k = 1 ∨ t k = -1) (m n : ℕ)
    (hmn : m < n) : (∑ k ∈ Finset.Ico m n, t k / ((k : ℚ) + 1)) ≠ 0 := by
  obtain ⟨k0, hk0, huniq⟩ := unique_max m n hmn
  rw [← Finset.add_sum_erase _ _ hk0]
  set e : ℤ := (padicValNat 2 (k0 + 1) : ℤ)
  have hT : (∑ k ∈ (Finset.Ico m n).erase k0, t k / ((k : ℚ) + 1)) ≠ 0 →
      -e < padicValRat 2 (∑ k ∈ (Finset.Ico m n).erase k0, t k / ((k : ℚ) + 1)) := by
    apply sum_val
    intro i hi _
    rw [val_term _ (ht i)]
    have := huniq i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    omega
  have h0 : t k0 / ((k0 : ℚ) + 1) ≠ 0 := by
    rcases ht k0 with h | h <;> rw [h] <;> positivity
  intro hsum
  by_cases hz : (∑ k ∈ (Finset.Ico m n).erase k0, t k / ((k : ℚ) + 1)) = 0
  · rw [hz, add_zero] at hsum; exact h0 hsum
  have h1 := hT hz
  have h2 : (∑ k ∈ (Finset.Ico m n).erase k0, t k / ((k : ℚ) + 1)) =
      -(t k0 / ((k0 : ℚ) + 1)) := by linarith
  rw [h2, padicValRat.neg, val_term _ (ht k0)] at h1
  omega

theorem f_diff (s : ℕ → ℚ) (hs : ∀ n, f (n + 1) = f n + s n / ((n : ℚ) + 1)) (m d : ℕ) :
    f (m + d) - f m = ∑ k ∈ Finset.Ico m (m + d), s k / ((k : ℚ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, hs, Finset.sum_Ico_succ_top (by omega), ← ih]
    ring

end A231692Proof

open A231692Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a231692.main := by
  choose s hs1 hs2 using f_succ
  intro m n hmn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := f_diff s hs2 m (d + 1)
    rw [← add_assoc, ← hmn, sub_self] at this
    exact signed_sum_ne_zero s hs1 m (m + d + 1) (by omega) this.symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := f_diff s hs2 n (d + 1)
    rw [← add_assoc, hmn, sub_self] at this
    exact signed_sum_ne_zero s hs1 n (n + d + 1) (by omega) this.symm
