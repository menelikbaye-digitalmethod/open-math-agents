import OMAStatements.S_oeis_a244041

-- Reduction oeis-a244041.R1 of A244041: Sum of digits of n written in fractional base 4/3.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write f m = 3 * (m / 4). The base 4/3 digits of n are the numbers (f^[i] n) % 4 for the indices i with
f^[i] n != 0, and a n is their sum (`a_eq_sum`; the orbit reaches 0 within n steps, `iter_self`).

* `main` proves the known half of the Theta claim, a n = O(log n): a n is at most 3 times the number
  of digits, and every digit index i satisfies (4/3)^i <= n (`digits_le_log`).
* H1: the number of digits is at least a constant times log n (an elementary length estimate: each
  step loses at most 9/4 below the factor 3/4).
* H2: a positive proportion of the digits is nonzero. This is the open core of the conjecture:
  a n is at least the number of nonzero digits (`nonzero_le_a`), so H1 and H2 give log n = O(a n).
-/

namespace OMA.R_oeis_a244041_R1

open Filter

def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    Real.log n ≤ C * (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ) ≤
      (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n % 4 ≠ 0).card : ℝ)

theorem iter_le (n k : ℕ) : (fun m : ℕ => 3 * (m / 4))^[k] n ≤ n - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have : ∀ x : ℕ, 3 * (x / 4) ≤ x - 1 := fun x => by omega
    have h := this ((fun m : ℕ => 3 * (m / 4))^[k] n)
    omega

theorem iter_self (n : ℕ) : (fun m : ℕ => 3 * (m / 4))^[n] n = 0 := by
  have := iter_le n n
  omega

theorem a_zero : OMA.S_oeis_a244041.a 0 = 0 := by
  rw [OMA.S_oeis_a244041.a]
  simp

theorem a_ne_zero (n : ℕ) (h : n ≠ 0) :
    OMA.S_oeis_a244041.a n = n % 4 + OMA.S_oeis_a244041.a (3 * (n / 4)) := by
  rw [OMA.S_oeis_a244041.a]
  simp [h]

theorem a_step (n : ℕ) :
    OMA.S_oeis_a244041.a n = n % 4 + OMA.S_oeis_a244041.a (3 * (n / 4)) := by
  by_cases h : n = 0
  · subst h
    simp [a_zero]
  · exact a_ne_zero n h

theorem a_eq_sum_of (K : ℕ) : ∀ n : ℕ, (fun m : ℕ => 3 * (m / 4))^[K] n = 0 →
    OMA.S_oeis_a244041.a n = ∑ i ∈ Finset.range K, ((fun m : ℕ => 3 * (m / 4))^[i] n) % 4 := by
  induction K with
  | zero =>
    intro n hn
    simp only [Function.iterate_zero, id_eq] at hn
    subst hn
    simp [a_zero]
  | succ K ih =>
    intro n hn
    rw [Function.iterate_succ_apply] at hn
    have e : ∀ k : ℕ, (fun m : ℕ => 3 * (m / 4))^[k + 1] n =
        (fun m : ℕ => 3 * (m / 4))^[k] (3 * (n / 4)) := fun k => Function.iterate_succ_apply _ _ _
    rw [Finset.sum_range_succ']
    simp only [e, Function.iterate_zero, id_eq]
    rw [← ih _ hn, a_step n]
    ring

theorem a_eq_sum (n : ℕ) :
    OMA.S_oeis_a244041.a n = ∑ i ∈ Finset.range n, ((fun m : ℕ => 3 * (m / 4))^[i] n) % 4 :=
  a_eq_sum_of n n (iter_self n)

theorem nonzero_le_a (n : ℕ) :
    ((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n % 4 ≠ 0).card ≤
      OMA.S_oeis_a244041.a n := by
  rw [a_eq_sum, Finset.card_filter]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h <;> omega

theorem a_le_digits (n : ℕ) :
    OMA.S_oeis_a244041.a n ≤
      3 * ((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card := by
  rw [a_eq_sum, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · omega
  · simp only [not_not] at h
    simp [h]

theorem iter_real_le (n i : ℕ) :
    (((fun m : ℕ => 3 * (m / 4))^[i] n : ℕ) : ℝ) ≤ (3 / 4 : ℝ) ^ i * n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set x := (fun m : ℕ => 3 * (m / 4))^[i] n
    have hx : ((3 * (x / 4) : ℕ) : ℝ) ≤ 3 / 4 * (x : ℝ) := by
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := x) (n := 4)
      push_cast at this
      linarith
    calc ((3 * (x / 4) : ℕ) : ℝ) ≤ 3 / 4 * (x : ℝ) := hx
      _ ≤ 3 / 4 * ((3 / 4 : ℝ) ^ i * n) := by gcongr
      _ = (3 / 4 : ℝ) ^ (i + 1) * n := by ring

theorem index_le_log (n i : ℕ) (h : (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0) :
    (i : ℝ) * Real.log (4 / 3) ≤ Real.log n := by
  have h1 : (1 : ℝ) ≤ (3 / 4 : ℝ) ^ i * n := by
    have := iter_real_le n i
    have h' : (1 : ℝ) ≤ (((fun m : ℕ => 3 * (m / 4))^[i] n : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith
  have h2 : ((4 / 3 : ℝ)) ^ i ≤ n := by
    have hp : (0 : ℝ) < (4 / 3 : ℝ) ^ i := by positivity
    have : (4 / 3 : ℝ) ^ i * ((3 / 4 : ℝ) ^ i * n) = n := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    nlinarith
  have h3 : Real.log ((4 / 3 : ℝ) ^ i) ≤ Real.log n :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  exact h3

theorem digits_le_log (n : ℕ) :
    (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ) ≤
      Real.log n / Real.log (4 / 3) + 1 := by
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsub : ((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0) ⊆
      Finset.range (⌊Real.log n / Real.log (4 / 3)⌋₊ + 1) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ hl]
    exact index_le_log n i hi.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hfl : (⌊Real.log n / Real.log (4 / 3)⌋₊ : ℝ) ≤ Real.log n / Real.log (4 / 3) :=
    Nat.floor_le (div_nonneg hlogn hl.le)
  calc (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ)
      ≤ ((⌊Real.log n / Real.log (4 / 3)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (⌊Real.log n / Real.log (4 / 3)⌋₊ : ℝ) + 1 := by push_cast; ring
    _ ≤ Real.log n / Real.log (4 / 3) + 1 := by linarith

theorem upper :
    Asymptotics.IsBigO atTop (fun n : ℕ => (OMA.S_oeis_a244041.a n : ℝ))
      (fun n : ℕ => Real.log (n : ℝ)) := by
  have hl : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (3 / Real.log (4 / 3) + 3 / Real.log 2)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hlogn : 0 ≤ Real.log n := le_trans h2.le hlog2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hlogn]
  have hA : (OMA.S_oeis_a244041.a n : ℝ) ≤
      3 * (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ) := by
    exact_mod_cast a_le_digits n
  have hD := digits_le_log n
  have hone : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ h2]; linarith
  have e1 : 3 * (Real.log n / Real.log (4 / 3) + 1) ≤
      (3 / Real.log (4 / 3) + 3 / Real.log 2) * Real.log n := by
    have : 3 * (Real.log n / Real.log (4 / 3) + 1) ≤
        3 * (Real.log n / Real.log (4 / 3) + Real.log n / Real.log 2) := by linarith
    calc 3 * (Real.log n / Real.log (4 / 3) + 1)
        ≤ 3 * (Real.log n / Real.log (4 / 3) + Real.log n / Real.log 2) := this
      _ = (3 / Real.log (4 / 3) + 3 / Real.log 2) * Real.log n := by ring
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a244041.main := by
  rintro ⟨C, hC⟩ ⟨c, hc, hZ⟩
  refine ⟨upper, ?_⟩
  apply Asymptotics.IsBigO.of_bound (max C 0 / c)
  filter_upwards [hC, hZ, eventually_ge_atTop 1] with n h1 h2 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogn, abs_of_nonneg (by positivity)]
  have hZa : ((((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n % 4 ≠ 0).card : ℕ) : ℝ) ≤
      (OMA.S_oeis_a244041.a n : ℝ) := by exact_mod_cast nonzero_le_a n
  set L := (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n ≠ 0).card : ℝ)
  set Z := (((Finset.range n).filter fun i => (fun m : ℕ => 3 * (m / 4))^[i] n % 4 ≠ 0).card : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have s1 : Real.log n ≤ max C 0 * L := le_trans h1 (by gcongr; exact le_max_left _ _)
  have s2 : L ≤ Z / c := by rw [le_div_iff₀ hc]; linarith
  calc Real.log n ≤ max C 0 * L := s1
    _ ≤ max C 0 * (Z / c) := by gcongr
    _ = max C 0 / c * Z := by ring
    _ ≤ max C 0 / c * (OMA.S_oeis_a244041.a n : ℝ) := by gcongr

end OMA.R_oeis_a244041_R1
