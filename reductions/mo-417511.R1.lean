import OMAStatements.S_mo_417511
import Mathlib

/-!
Reduction mo-417511.R1: totient records are primes, reduced to primes in short intervals.

Call `n ≥ 2` a totient record when `φ(m) < φ(n)` for every `1 ≤ m < n`.  A composite record
is ruled out as soon as some prime `p < n` has `p - 1 ≥ φ(n)`, since then `φ(p) ≥ φ(n)`.

Let `q` be the least prime factor of a composite `n`.  Euler's product formula gives
`q φ(n) ≤ (q - 1) n`, that is `φ(n) ≤ n - n / q` (proved below, `totient_add_div_minFac_le`).

* H1 (even `n`): for even `n ≥ 4` we have `φ(n) ≤ n / 2`, and Bertrand's postulate gives a
  prime `p` with `n / 2 < p < n`, so `φ(p) = p - 1 ≥ φ(n)`.  Even numbers are never records.
* H2 (odd composite `n`): there is a prime in the open interval `(n - n / q, n)`, where `q` is the
  least prime factor of `n`.  For `n = q²` this is a prime in `(q² - q, q²)`, an Oppermann-type
  statement, so H2 carries the open core of the question.

`main` combines them using the totient bound above.
-/

namespace OMA.R_mo_417511_R1

/-- Even numbers `n ≥ 4` are not totient records: some `1 ≤ m < n` has `φ(n) ≤ φ(m)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

/-- Every odd composite `n` has a prime in `(n - n / q, n)`, where `q` is its least prime factor. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ≤ n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ n - n / n.minFac < p ∧ p < n

/-- Euler's product formula, one prime factor at a time: `q φ(n) ≤ (q - 1) n` for a prime `q ∣ n`. -/
theorem totient_mul_le (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n) :
    n.totient * q ≤ n * (q - 1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ (fun p => p - 1) hmem] at h
  have hle : ∏ p ∈ n.primeFactors.erase q, (p - 1) ≤ ∏ p ∈ n.primeFactors.erase q, p :=
    Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)
  have hpos : 0 < ∏ p ∈ n.primeFactors.erase q, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos)
  have key : n.totient * q * ∏ p ∈ n.primeFactors.erase q, p ≤
      n * (q - 1) * ∏ p ∈ n.primeFactors.erase q, p := by
    calc n.totient * q * ∏ p ∈ n.primeFactors.erase q, p
        = n * ((q - 1) * ∏ p ∈ n.primeFactors.erase q, (p - 1)) := by rw [← h]; ring
      _ ≤ n * ((q - 1) * ∏ p ∈ n.primeFactors.erase q, p) := by gcongr
      _ = n * (q - 1) * ∏ p ∈ n.primeFactors.erase q, p := by ring
  exact Nat.le_of_mul_le_mul_right key hpos

/-- `φ(n) + n / q ≤ n` for the least prime factor `q` of `n ≥ 2`. -/
theorem totient_add_div_minFac_le (n : ℕ) (hn : 2 ≤ n) : n.totient + n / n.minFac ≤ n := by
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have h := totient_mul_le n n.minFac (by omega) hq (Nat.minFac_dvd n)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  generalize n.minFac = q at hq h hm ⊢
  subst hm
  have hq1 := hq.one_lt
  rw [Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have h' : ((r + 1) * m).totient * (r + 1) ≤ (m * r) * (r + 1) := by
    rw [show m * r * (r + 1) = (r + 1) * m * r by ring]; exact h
  have h'' := Nat.le_of_mul_le_mul_right h' (by omega)
  have e : (r + 1) * m = m * r + m := by ring
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_417511.main := by
  intro h1 h2 n hn hrec
  by_contra hnp
  rcases Nat.even_or_odd n with he | ho
  · have h4 : 4 ≤ n := by
      obtain ⟨k, rfl⟩ := he
      have hk : k ≠ 1 := by rintro rfl; exact hnp Nat.prime_two
      omega
    obtain ⟨m, hm1, hmn, hle⟩ := h1 n h4 he
    exact absurd (hrec m hm1 hmn) (not_lt.mpr hle)
  · obtain ⟨p, hp, hlo, hhi⟩ := h2 n ho hn hnp
    have hb := totient_add_div_minFac_le n hn
    have hlt := hrec p hp.one_lt.le hhi
    rw [Nat.totient_prime hp] at hlt
    omega

end OMA.R_mo_417511_R1
