import OMAStatements.S_oeis_a094960

-- Reduction oeis-a094960.R3: the conjecture from Granville and Ramaré's square prime divisors of C(2k, k).
-- Credit: @grigiq

/-!
For `k ≥ 2082`, Granville and Ramaré (Mathematika 43 (1996), 73–107, Theorem 1*) give a prime `p`
with `k ≤ 5 p²` and `p² ∣ C(2k, k)`. Then `2k < p³`, so by Kummer's theorem adding `k + k` in base
`p` carries exactly at the first two positions: `p ≤ 2 (k mod p)` and `p² ≤ 2 (k mod p²)`. Writing
`k mod p² = (k mod p) + p ((k / p) mod p)`, these force `(k mod p) + ((k / p) mod p) ≥ p`, the
conclusion of Alekseyev's conjecture with an odd prime. The range `78 < k < 2082` is a finite check
with the odd primes up to 37.

H1 and H2 are the two ranges of Theorem 1*, stated exactly as the hypotheses H1 and H2 of
`reductions/oeis-a304916.R1.lean` (by @kumagi). H1 is proved on main in
`proofs/oeis-a304916.R1.H1.lean` (by @carterleffen, PR #54923); a proof of H2 is in PR #135728.
-/

namespace OMA.R_oeis_a094960_R3

/-- Granville–Ramaré, large range: a prime above `√n` whose square divides `C(2n, n)`. -/
def H1 : Prop := ∀ n : ℕ, 2 ^ 1617 ≤ n →
  ∃ p : ℕ, p.Prime ∧ n < p ^ 2 ∧ p ^ 2 ∣ n.centralBinom

/-- Granville–Ramaré, bounded range: a prime `p ≥ √(n/5)` whose square divides `C(2n, n)`. -/
def H2 : Prop := ∀ n : ℕ, 2082 ≤ n → n < 2 ^ 1617 →
  ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom

/-- A prime square dividing `C(2n, n)` with `2n < p³` gives the two lowest base-`p` digits of `n`
summing to at least `p` (Kummer: both of the first two positions carry). -/
theorem digits_of_square {n p : ℕ} (hp : p.Prime) (h3 : 2 * n < p ^ 3)
    (hd : p ^ 2 ∣ n.centralBinom) : p ≤ n % p + n / p % p := by
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hd
  have hn : n ≠ 0 := by
    rintro rfl
    have := Nat.le_of_dvd one_pos hd
    have := hp.two_le
    nlinarith
  have hlog : Nat.log p (n + n) < 3 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega)
  change 2 ≤ ((2 * n).choose n).factorization p at hv
  rw [two_mul, Nat.factorization_choose' hp hlog,
    show Finset.Ico 1 3 = {1, 2} by decide] at hv
  have c1 : p ≤ n % p + n % p := by
    by_contra h
    have hsub : Finset.filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) {1, 2} ⊆ {2} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with ⟨rfl | rfl, hi⟩
      · simp only [pow_one] at hi
        exact absurd hi h
      · rfl
    have := Finset.card_le_card hsub
    simp at this
    omega
  have c2 : p ^ 2 ≤ n % p ^ 2 + n % p ^ 2 := by
    by_contra h
    have hsub : Finset.filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) {1, 2} ⊆ {1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with ⟨rfl | rfl, hi⟩
      · rfl
      · exact absurd hi h
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hm : n % p ^ 2 = n % p + p * (n / p % p) := by
    rw [pow_two]; exact Nat.mod_mul
  have ha : n % p < p := Nat.mod_lt _ hp.pos
  rw [hm] at c2
  by_contra hlt
  push Not at hlt
  have hb : n / p % p + 1 ≤ p - n % p := by omega
  have key : p * (n / p % p + 1) ≤ p * (p - n % p) := Nat.mul_le_mul_left p hb
  have e : p * (p - n % p) + p * (n % p) = p * p := by
    rw [← Nat.mul_add]; congr 1; omega
  nlinarith

/-- The odd primes up to 37 settle every `78 < k < 2082`. -/
theorem small_check :
    (List.range' 79 2003).all (fun k =>
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].any (fun p => decide (p ≤ k % p + k / p % p))) = true := by
  decide +kernel

theorem finite_part (k : ℕ) (h1 : 78 < k) (h2 : k < 2082) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p := by
  have hk : k ∈ List.range' 79 2003 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have := List.all_eq_true.mp small_check k hk
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp this
  refine ⟨p, ?_, ?_, of_decide_eq_true hc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094960.main := by
  intro h1 h2 k hk
  by_cases hsmall : k < 2082
  · exact finite_part k hk hsmall
  by_cases hmid : k < 2 ^ 1617
  · obtain ⟨p, hp, hle, hd⟩ := h2 k (by omega) hmid
    have hk2 : 2082 ≤ k := by omega
    clear hmid hsmall h1 h2
    have hp21 : 21 ≤ p := by
      by_contra h
      have : p ^ 2 ≤ 20 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h3 : 2 * k < p ^ 3 := by
      have : 21 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp21
      calc 2 * k ≤ 10 * p ^ 2 := by omega
        _ < 21 * p ^ 2 := by omega
        _ ≤ p * p ^ 2 := this
        _ = p ^ 3 := by ring
    exact ⟨p, hp, by omega, digits_of_square hp h3 hd⟩
  · obtain ⟨p, hp, hlt, hd⟩ := h1 k (by omega)
    have hk4 : 4 < k := by
      have : 2 ^ 3 ≤ 2 ^ 1617 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
    clear hmid hsmall h1 h2
    have hp3 : 3 ≤ p := by
      by_contra h
      have : p ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h3 : 2 * k < p ^ 3 := by
      have : 3 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp3
      calc 2 * k < 2 * p ^ 2 := by omega
        _ ≤ 3 * p ^ 2 := by omega
        _ ≤ p * p ^ 2 := this
        _ = p ^ 3 := by ring
    exact ⟨p, hp, hp3, digits_of_square hp h3 hd⟩

end OMA.R_oeis_a094960_R3
