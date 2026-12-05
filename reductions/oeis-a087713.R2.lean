import OMAStatements.S_oeis_a087713

-- Reduction oeis-a087713.R2 of A087713: Greatest prime factor of the product of the neighbors of the n-th prime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The converse direction (an odd prime `q` with `2q - 1` or `2q + 1` prime is a record value)
is proved here in full: for an odd prime `r` every prime factor `t` of `(r - 1)(r + 1)` satisfies
`2t ≤ r + 1`, so the first of `2q - 1`, `2q + 1` that is prime is a strict record with value `q`
(`q = 3` is the record at `p = 2`).

For the forward direction, a record value `q = termAtPrime p` is a prime dividing `p - 1` or
`p + 1`; `q = 2` is never a record and `q = 3` is fine. What remains (for `q ≥ 5`) is that a
record position is next to `2q`, split by which neighbour of `p` the prime `q` divides:
`H1` (`q ∣ p + 1` forces `p + 1 = 2q`) and `H2` (`q ∣ p - 1` forces `p - 1 = 2q`).
-/

namespace OMA.R_oeis_a087713_R2

open OMA.S_oeis_a087713

/-- A record value `q ≥ 5` attained at a prime `p` with `q ∣ p + 1` has `p + 1 = 2q`. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ q → termAtPrime p = q →
    (∀ r < p, r.Prime → termAtPrime r < q) → q ∣ p + 1 → p + 1 = 2 * q

/-- A record value `q ≥ 5` attained at a prime `p` with `q ∣ p - 1` has `p - 1 = 2q`. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → 5 ≤ q → termAtPrime p = q →
    (∀ r < p, r.Prime → termAtPrime r < q) → q ∣ p - 1 → p - 1 = 2 * q

theorem term_mem (p : ℕ) (hp : p.Prime) :
    termAtPrime p ∈ ((p - 1) * (p + 1)).primeFactors := by
  have h2 := hp.two_le
  have h1 : 1 < (p - 1) * (p + 1) := by
    have : 1 ≤ p - 1 := by omega
    nlinarith
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.mpr h1) id
  unfold termAtPrime
  rw [he]
  exact hi

/-- Every prime factor `t` of `(r - 1)(r + 1)` for an odd prime `r` satisfies `2t ≤ r + 1`. -/
theorem fac_bound (r t : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r)
    (ht : t ∈ ((r - 1) * (r + 1)).primeFactors) : 2 * t ≤ r + 1 := by
  have htp : t.Prime := Nat.prime_of_mem_primeFactors ht
  have htd : t ∣ (r - 1) * (r + 1) := Nat.dvd_of_mem_primeFactors ht
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h <;> omega
  have ht2 := htp.two_le
  rcases htp.dvd_mul.mp htd with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · omega
      · have : t = r - 1 := by omega
        rcases htp.eq_two_or_odd with h | h <;> omega
    · have := Nat.mul_le_mul_left t hk2
      omega
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · omega
      · have : t = r + 1 := by omega
        rcases htp.eq_two_or_odd with h | h <;> omega
    · have := Nat.mul_le_mul_left t hk2
      omega

theorem term_le (r q : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (h : r + 1 ≤ 2 * q) :
    termAtPrime r ≤ q := by
  unfold termAtPrime
  apply Finset.sup_le
  intro t ht
  have := fac_bound r t hr hr3 ht
  simp only [id]
  omega

theorem term_two : termAtPrime 2 = 3 := by
  simp [termAtPrime, Nat.prime_three.primeFactors]

theorem term_ge (p q : ℕ) (hp : 2 ≤ p) (hq : q.Prime) (h : q ∣ (p - 1) * (p + 1)) :
    q ≤ termAtPrime p := by
  have hmem : q ∈ ((p - 1) * (p + 1)).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hq, h, ?_⟩
    have : 0 < p - 1 := by omega
    positivity
  exact Finset.le_sup (f := id) hmem

theorem small_lt (q r : ℕ) (hq5 : 5 ≤ q) (hr : r.Prime) (hrq : r ≤ 2 * q - 3) :
    termAtPrime r < q := by
  rcases Nat.lt_or_ge r 3 with h | h
  · have : r = 2 := by have := hr.two_le; omega
    subst this; rw [term_two]; omega
  · have := term_le r (q - 1) hr h (by omega)
    omega

/-- The converse direction, proved: odd primes `q` with `2q - 1` or `2q + 1` prime are record
values. -/
theorem rev (q : ℕ) (hq2 : q ≠ 2) (hq : q.Prime)
    (h : (2 * q - 1).Prime ∨ (2 * q + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ termAtPrime p = q ∧ ∀ r < p, r.Prime → termAtPrime r < q := by
  have hqodd : q % 2 = 1 := by rcases hq.eq_two_or_odd with h | h <;> omega
  have hq3 := hq.two_le
  by_cases h3 : q = 3
  · subst h3
    refine ⟨2, Nat.prime_two, term_two, ?_⟩
    intro r hr hrp
    have := hrp.two_le
    omega
  have hq5 : 5 ≤ q := by omega
  by_cases h1 : (2 * q - 1).Prime
  · refine ⟨2 * q - 1, h1, ?_, ?_⟩
    · apply le_antisymm
      · exact term_le _ _ h1 (by omega) (by omega)
      · apply term_ge _ _ (by omega) hq
        exact Dvd.dvd.mul_left ⟨2, by omega⟩ _
    · intro r hr hrp
      apply small_lt q r hq5 hrp
      rcases hrp.eq_two_or_odd with h | h <;> omega
  · have h2 : (2 * q + 1).Prime := h.resolve_left h1
    refine ⟨2 * q + 1, h2, ?_, ?_⟩
    · apply le_antisymm
      · unfold termAtPrime
        apply Finset.sup_le
        intro t ht
        have hb := fac_bound _ t h2 (by omega) ht
        have htp : t.Prime := Nat.prime_of_mem_primeFactors ht
        simp only [id]
        by_contra hc
        have : t = q + 1 := by omega
        rcases htp.eq_two_or_odd with h | h <;> omega
      · apply term_ge _ _ (by omega) hq
        exact Dvd.dvd.mul_right ⟨2, by omega⟩ _
    · intro r hr hrp
      apply small_lt q r hq5 hrp
      have hne : r ≠ 2 * q - 1 := by rintro rfl; exact h1 hrp
      rcases hrp.eq_two_or_odd with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087713.main := by
  intro h1 h2 q
  constructor
  · rintro ⟨p, hp, hq, hrec⟩
    have hmem := term_mem p hp
    rw [hq] at hmem
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hmem
    have hqd : q ∣ (p - 1) * (p + 1) := Nat.dvd_of_mem_primeFactors hmem
    have hp2 := hp.two_le
    have hq2 : q ≠ 2 := by
      rintro rfl
      by_cases hp2' : p = 2
      · subst hp2'; rw [term_two] at hq; omega
      · have := hrec 2 (by omega) Nat.prime_two
        rw [term_two] at this; omega
    refine ⟨hq2, hqp, ?_⟩
    have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h <;> omega
    have hq3 := hqp.two_le
    by_cases h3 : q = 3
    · subst h3; left; norm_num
    have hq5 : 5 ≤ q := by omega
    rcases hqp.dvd_mul.mp hqd with hd | hd
    · have := h2 p q hp hqp hq5 hq hrec hd
      right
      have he : 2 * q + 1 = p := by omega
      rw [he]; exact hp
    · have := h1 p q hp hqp hq5 hq hrec hd
      left
      have he : 2 * q - 1 = p := by omega
      rw [he]; exact hp
  · rintro ⟨hq2, hqp, h⟩
    exact rev q hq2 hqp h

end OMA.R_oeis_a087713_R2
