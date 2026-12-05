import OMAStatements.S_oeis_a108348
open Finset Nat Set

-- Problem: A108348: Numbers of the form p^k + p^(k-1) + ... + p + 1 (where p is a prime and k>=0) in ascending order.
-- Credit: @sobrien032

/-- With a fixed number `k + 1 ≥ 2` of terms, `1 + p + ... + p^k` is strictly increasing in `p`. -/
theorem OMA.S_oeis_a108348_aux.sum_lt_sum_base {p q k : ℕ} (hk : 1 ≤ k) (hpq : p < q) :
    ∑ i ∈ range (k + 1), p ^ i < ∑ i ∈ range (k + 1), q ^ i :=
  Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hpq.le i)
    ⟨1, mem_range.mpr (by omega), by simpa using hpq⟩

/-- For `b ≥ 1`, `1 + b + ... + b^(k-1)` is strictly increasing in the number `k` of terms. -/
theorem OMA.S_oeis_a108348_aux.sum_lt_sum_exp {b k l : ℕ} (hb : 1 ≤ b) (hkl : k < l) :
    ∑ i ∈ range k, b ^ i < ∑ i ∈ range l, b ^ i :=
  sum_lt_sum_of_subset
    (fun i hi => mem_range.mpr (lt_trans (mem_range.mp hi) hkl))
    (mem_range.mpr hkl) (by simp) (pow_pos (by omega) k) (fun _ _ _ => zero_le _)

/-- Two representations `(p, k)` and `(q, l)` of the same number, with `q < p` and `k, l ≥ 1`:
under the Goormaghtigh conjecture the number is 31. Here `k < l`; `k = 1` would make
`p = q * (1 + q + ... + q^(l-1))` composite; so `k ≥ 2`, and the conjecture applies to
`(x, y, m, n) = (p, q, k + 1, l + 1)`, where `(90, 2, 3, 13)` is excluded because 90 is not prime. -/
theorem OMA.S_oeis_a108348_aux.key (hG : OMA.S_oeis_a108348.GoormaghtighConjecture)
    {p k q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (heq : ∑ i ∈ range (k + 1), p ^ i = ∑ i ∈ range (l + 1), q ^ i)
    (hk0 : k ≠ 0) (hl0 : l ≠ 0) :
    ∑ i ∈ range (k + 1), p ^ i = 31 := by
  have hkl : k < l := by
    by_contra hcon
    have h1 : ∑ i ∈ range (l + 1), q ^ i < ∑ i ∈ range (l + 1), p ^ i :=
      OMA.S_oeis_a108348_aux.sum_lt_sum_base (by omega) hqp
    have h2 : ∑ i ∈ range (l + 1), p ^ i ≤ ∑ i ∈ range (k + 1), p ^ i :=
      sum_le_sum_of_subset
        (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hR : ∑ i ∈ range (l + 1), q ^ i = q * ∑ i ∈ range l, q ^ i + 1 := by
      rw [sum_range_succ', mul_sum, pow_zero]
      congr 1
      exact sum_congr rfl (fun i _ => pow_succ' q i)
    have hL : ∑ i ∈ range (1 + 1), p ^ i = p + 1 := by
      rw [sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
    rw [hL, hR] at heq
    have hdvd : q ∣ p := ⟨_, add_right_cancel heq⟩
    have := (prime_dvd_prime_iff_eq hq hp).mp hdvd
    omega
  rcases hG p q (k + 1) (l + 1) hq.one_lt hqp (by omega) (by omega) heq with
    ⟨rfl, rfl, hk, hl⟩ | ⟨rfl, rfl, hk, hl⟩
  · obtain rfl : k = 2 := by omega
    decide
  · exact absurd hp (by norm_num)

theorem OMA.solution : type_of% @OMA.S_oeis_a108348.main := by
  intro hG N _hN
  constructor
  · intro h2
    obtain ⟨x, y, hxy, hs⟩ := encard_eq_two.mp h2
    have hx : x ∈ OMA.S_oeis_a108348.representations N := by rw [hs]; simp
    have hy : y ∈ OMA.S_oeis_a108348.representations N := by rw [hs]; simp
    obtain ⟨p, k⟩ := x
    obtain ⟨q, l⟩ := y
    obtain ⟨hp, hpN⟩ := hx
    obtain ⟨hq, hqN⟩ := hy
    by_cases hN1 : N = 1
    · -- 1 = p^0 for every prime p, so 1 has more than two representations
      subst hN1
      have m2 : ((2 : ℕ), (0 : ℕ)) ∈ OMA.S_oeis_a108348.representations 1 :=
        ⟨prime_two, by simp⟩
      have m3 : ((3 : ℕ), (0 : ℕ)) ∈ OMA.S_oeis_a108348.representations 1 :=
        ⟨prime_three, by simp⟩
      have m5 : ((5 : ℕ), (0 : ℕ)) ∈ OMA.S_oeis_a108348.representations 1 :=
        ⟨prime_five, by simp⟩
      rw [hs] at m2 m3 m5
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at m2 m3 m5
      omega
    · have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hpN
        exact hN1 hpN
      have hl0 : l ≠ 0 := by
        rintro rfl
        simp at hqN
        exact hN1 hqN
      have heq : ∑ i ∈ range (k + 1), p ^ i = ∑ i ∈ range (l + 1), q ^ i :=
        hpN.symm.trans hqN
      rcases lt_trichotomy q p with hlt | hpq | hgt
      · rw [hpN]
        exact OMA.S_oeis_a108348_aux.key hG hp hq hlt heq hk0 hl0
      · -- the same prime twice: the number of terms is then the same too
        subst hpq
        exfalso
        apply hxy
        have hq1 : 1 ≤ q := hq.one_lt.le
        rcases lt_trichotomy k l with h | h | h
        · have := OMA.S_oeis_a108348_aux.sum_lt_sum_exp hq1 (by omega : k + 1 < l + 1)
          omega
        · rw [h]
        · have := OMA.S_oeis_a108348_aux.sum_lt_sum_exp hq1 (by omega : l + 1 < k + 1)
          omega
      · rw [hqN]
        exact OMA.S_oeis_a108348_aux.key hG hq hp hgt heq.symm hl0 hk0
  · rintro rfl
    have hrep : OMA.S_oeis_a108348.representations 31 = {(2, 4), (5, 2)} := by
      ext ⟨p, k⟩
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, h⟩
        change Nat.Prime p at hp
        change 31 = ∑ i ∈ range (k + 1), p ^ i at h
        have hp2 : 2 ≤ p := hp.two_le
        have hk4 : k ≤ 4 := by
          have h1 : p ^ k ≤ ∑ i ∈ range (k + 1), p ^ i :=
            single_le_sum (f := fun i => p ^ i) (fun i _ => zero_le _)
              (self_mem_range_succ k)
          have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
          by_contra hk
          have h3 : 32 ≤ 2 ^ k :=
            calc (32 : ℕ) = 2 ^ 5 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rcases lt_or_ge k 2 with hk2 | hk2
        · interval_cases k
          · simp at h
          · have hp30 : p = 30 := by
              simp [sum_range_succ] at h
              omega
            subst hp30
            norm_num at hp
        · have hp5 : p ≤ 5 := by
            have h1 : p ^ 2 ≤ ∑ i ∈ range (k + 1), p ^ i :=
              single_le_sum (f := fun i => p ^ i) (fun i _ => zero_le _)
                (mem_range.mpr (by omega))
            nlinarith
          interval_cases p <;> interval_cases k <;> simp_all [sum_range_succ]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨prime_two, by decide⟩
        · exact ⟨prime_five, by decide⟩
    rw [hrep]
    exact encard_pair (by decide)
