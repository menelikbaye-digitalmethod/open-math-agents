import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

-- Reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H2
-- Credit: @bennybuoy

/-!
Cut a chain at each edge from p to q for which (p + 1) / q exceeds two.
Between cuts, reading from the smallest prime upwards gives consecutive
terms of the form 2 ^ i * a + 1. Fermat's little theorem handles small a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1

/-- For large bases, at least one of the first K + 1 terms lies outside S. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ a : ℕ, K ≤ a → ∃ i ≤ K, 2 ^ i * a + 1 ∉ S

/-- Bound the number of edges with quotient at least four. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) →
      ((l.zip l.tail).countP (fun e => 4 * e.2 ≤ e.1 + 1)) ≤ B

/-- At exponent a the prime a + 1 divides a strictly larger term of the progression. -/
lemma short_at_small_base {S : Finset ℕ} (prime : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    {a k : ℕ} (ha : 0 < a) (h : ∀ i ≤ k, 2 ^ i * a + 1 ∈ S) : k < a := by
  by_contra! hka
  have hbase : a + 1 ∈ S := by simpa using h 0 (Nat.zero_le _)
  obtain ⟨hp, hodd⟩ := prime _ hbase
  have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hodd)
  have hpow : 2 ^ a ≡ 1 [MOD a + 1] := by
    simpa using Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hmod := (hpow.mul_right a).add_right 1
  have hd : a + 1 ∣ 2 ^ a * a + 1 := (hmod.dvd_iff (dvd_refl _)).mpr (by simp)
  have he := (Nat.prime_dvd_prime_iff_eq hp (prime _ (h a hka)).1).mp hd
  have hgt : 1 < (2 : ℕ) ^ a := one_lt_pow₀ (by decide) (by omega)
  nlinarith

lemma large_or_double {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hd : q ∣ p + 1) : 4 * q ≤ p + 1 ∨ p + 1 = 2 * q := by
  obtain ⟨m, hm⟩ := hd
  have heven : m % 2 = 0 := by
    have h := congrArg (fun x : ℕ => x % 2) hm
    rw [Nat.mul_mod] at h
    simp only [hq, one_mul, Nat.mod_mod] at h
    omega
  by_cases hl : 4 ≤ m
  · left
    simpa [hm, Nat.mul_comm q] using Nat.mul_le_mul_left q hl
  · right
    have hpos : 0 < m := by
      by_contra! hz
      have : m = 0 := by omega
      simp [this] at hm
    have : m = 2 := by omega
    simpa [this, Nat.mul_comm] using hm

/-- Track the unbroken progression at the head. Each large edge finishes one such block. -/
lemma chain_blocks {S : Finset ℕ} (prime : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    {K : ℕ} (bound : ∀ a k : ℕ, 0 < a → (∀ i ≤ k, 2 ^ i * a + 1 ∈ S) → k ≤ K)
    (xs : List ℕ) (p : ℕ) (hs : ∀ x ∈ p :: xs, x ∈ S)
    (hc : (p :: xs).IsChain (fun x y => y < x ∧ y ∣ x + 1)) :
    ∃ a k : ℕ, 0 < a ∧ p = 2 ^ k * a + 1 ∧ (∀ i ≤ k, 2 ^ i * a + 1 ∈ S) ∧
      xs.length ≤ (K + 1) * (((p :: xs).zip xs).countP (fun e => 4 * e.2 ≤ e.1 + 1)) + k := by
  have start (x : ℕ) (hx : x ∈ S) : 0 < x - 1 ∧ x = 2 ^ 0 * (x - 1) + 1 ∧
      ∀ i ≤ 0, 2 ^ i * (x - 1) + 1 ∈ S := by
    have hx1 := (prime x hx).1.one_lt
    refine ⟨by omega, by simp [Nat.sub_add_cancel hx1.le], ?_⟩
    intro i hi
    have hi' : i = 0 := by omega
    simpa [hi', Nat.sub_add_cancel hx1.le] using hx
  induction xs generalizing p with
  | nil =>
    obtain ⟨ha, heq, hrun⟩ := start p (hs p (by simp))
    exact ⟨p - 1, 0, ha, heq, hrun, Nat.zero_le _⟩
  | cons q ys ih =>
    have hp := hs p (by simp)
    have hpp := prime p hp
    obtain ⟨he, htail⟩ := List.isChain_cons_cons.mp hc
    have hsub := (List.forall_mem_cons.mp hs).2
    obtain ⟨a, k, ha, hq, hrun, hlen⟩ := ih q hsub htail
    have hqq := prime q (hsub _ (by simp))
    rcases large_or_double (hpp.1.eq_two_or_odd.resolve_left hpp.2)
        (hqq.1.eq_two_or_odd.resolve_left hqq.2) he.2 with hlarge | hdouble
    · obtain ⟨ha', heq, hr⟩ := start p hp
      refine ⟨p - 1, 0, ha', heq, hr, ?_⟩
      have hk := bound a k ha hrun
      simp [hlarge, Nat.mul_add]
      omega
    · have hnot : ¬ 4 * q ≤ p + 1 := by have := hqq.1.pos; omega
      have heq : p = 2 ^ (k + 1) * a + 1 := by
        rw [hq] at hdouble
        rw [pow_succ]
        nlinarith only [hdouble]
      refine ⟨a, k + 1, ha, heq, ?_, ?_⟩
      · intro i hi
        rcases Nat.le_or_eq_of_le_succ hi with h | rfl
        · exact hrun i h
        · exact heq ▸ hp
      · simp [hnot]
        omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2.H2 := by
  rintro ⟨K, hK⟩ ⟨B, hB⟩
  refine ⟨(K + 1) * (B + 1), ?_⟩
  intro n S hn hprod hsum hmod l hs hc
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, hne⟩
  have bound (a k : ℕ) (ha : 0 < a) (h : ∀ i ≤ k, 2 ^ i * a + 1 ∈ S) : k ≤ K := by
    by_cases hsmall : a < K
    · exact (short_at_small_base prime ha h).le.trans hsmall.le
    · obtain ⟨i, hi, hmiss⟩ := hK n hn hprod hsum hmod a (by omega)
      by_contra! hlt
      exact hmiss (h i (by omega))
  have hcount := hB n hn hprod hsum hmod l hs hc
  cases l with
  | nil => exact Nat.zero_le _
  | cons p xs =>
    obtain ⟨a, k, ha, _, hrun, hlen⟩ := chain_blocks prime bound xs p hs hc
    have hk := bound a k ha hrun
    have hmul := Nat.mul_le_mul_left (K + 1) hcount
    simp only [List.tail_cons] at hmul
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1
