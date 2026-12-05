import FormalConjectures.OEIS.«193279»

open Finset Nat ArithmeticFunction

theorem OMA.solution : type_of% @OeisA193279.a_eq_self_of_perfect_of_even := by
  intro n hp he
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp.2.ne'
  obtain ⟨p, hP⟩ : ∃ p, p + 1 = 2 ^ (k + 1) :=
    ⟨2 ^ (k + 1) - 1, by have := Nat.one_le_two_pow (n := k + 1); omega⟩
  have hs : sigma 1 (2 ^ k) = p := by
    rw [sigma_one_apply_prime_pow prime_two, Nat.geomSum_eq le_rfl]; omega
  have h := (perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_two_left.2 hm).pow_left k), hs] at h
  have h' : p * sigma 1 m = (p + 1) * m := by rw [h, hP]; ring
  obtain ⟨j, rfl⟩ : p ∣ m :=
    (Nat.Coprime.dvd_of_dvd_mul_left (by simp : Nat.Coprime p (p + 1)) ⟨_, h'.symm⟩)
  have hp0 : 0 < p := by have := Nat.pow_le_pow_right (n := 2) (by simp) (show 1 ≤ k + 1 by omega); omega
  have hj : ∑ d ∈ (p * j).properDivisors, d = j := by
    have := sum_divisors_eq_sum_properDivisors_add_self (n := p * j)
    rw [← sigma_one_apply] at this
    nlinarith
  rcases sum_properDivisors_dvd (by rw [hj]; exact dvd_mul_left j p) with h1 | h1
  · rw [hj] at h1
    subst h1
    rw [mul_one] at hp ⊢
    simp only [OeisA193279.a]
    have key : image (fun s : Finset ℕ => ∑ x ∈ s, x) (2 ^ k * p).properDivisors.powerset =
        range (2 ^ k * p + 1) := by
      ext x
      simp only [mem_image, mem_powerset, mem_range]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have := sum_le_sum_of_subset hs (f := fun i : ℕ => i)
        have := hp.1
        omega
      · intro hx
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hx) with rfl | hx
        · exact ⟨_, Subset.rfl, hp.1⟩
        have hq : x / p < 2 ^ k := Nat.div_lt_of_lt_mul (by linarith [mul_comm p (2 ^ k)])
        have hr : x % p < p := Nat.mod_lt _ hp0
        refine ⟨(x % p).bitIndices.toFinset.image (2 ^ ·) ∪
          (x / p).bitIndices.toFinset.image (p * 2 ^ ·), ?_, ?_⟩
        · intro a ha
          rw [mem_properDivisors]
          simp only [mem_union, mem_image, List.mem_toFinset] at ha
          rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · have := two_pow_le_of_mem_bitIndices hi
            have hik : i ≤ k := by
              by_contra hc
              have := Nat.pow_le_pow_right (n := 2) (by simp) (show k + 1 ≤ i by omega)
              omega
            exact ⟨(pow_dvd_pow 2 hik).mul_right p, by nlinarith [Nat.one_le_two_pow (n := k)]⟩
          · have := two_pow_le_of_mem_bitIndices hi
            have hik : i < k := (Nat.pow_lt_pow_iff_right (by simp)).1 (this.trans_lt hq)
            exact ⟨by rw [mul_comm p]; exact mul_dvd_mul_right (pow_dvd_pow 2 hik.le) p,
              by nlinarith [Nat.pow_lt_pow_right (a := 2) (by simp) hik]⟩
        · have d : Disjoint ((x % p).bitIndices.toFinset.image (2 ^ ·))
              ((x / p).bitIndices.toFinset.image (p * 2 ^ ·)) := by
            simp only [disjoint_left, mem_image, List.mem_toFinset]
            rintro _ ⟨i, hi, rfl⟩ ⟨l, hl, h⟩
            have := two_pow_le_of_mem_bitIndices hi
            have := Nat.one_le_two_pow (n := l)
            nlinarith
          rw [sum_union d, sum_image (fun _ _ _ _ h => Nat.pow_right_injective le_rfl h),
            sum_image (fun _ _ _ _ h => Nat.pow_right_injective le_rfl
              (Nat.eq_of_mul_eq_mul_left hp0 h)), ← mul_sum,
            sum_toFinset_bitIndices_two_pow, sum_toFinset_bitIndices_two_pow, Nat.mod_add_div]
    rw [key]
    simp
  · rw [hj] at h1
    have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    have : p = 1 := Nat.eq_of_mul_eq_mul_right hj0 (by linarith)
    subst this
    have hk : k = 0 := by
      by_contra hk
      have := Nat.pow_le_pow_right (n := 2) (by simp) (show 2 ≤ k + 1 by omega)
      omega
    subst hk
    simp at he hm
    exact absurd he (Nat.not_even_iff_odd.2 hm)
