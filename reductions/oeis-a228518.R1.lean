import OMAStatements.S_oeis_a228518
import Mathlib

/-!
# Reduction oeis-a228518.R1 of A228518

Write `A` for A050376, the numbers `p ^ (2 ^ k)` with `p` prime. The conjecture says that, for
`n ≥ 1`, every interval `(r n, r (n + 1))` with `r > 1` contains a term of `A` exactly when `n` is
one of `1, 2, 3, 4, 5, 6, 9, 12, 14, 24, 56`.

Proved here:
* `n = 1` satisfies the property: this is Bertrand's postulate (a prime in `(r, 2 r]`, and `2 r`
  is not prime for `r > 1`).
* An `n` with the property must have `2 n + 1 ∈ A` (the case `r = 2`), `3 n + 1 ∈ A` or
  `3 n + 2 ∈ A` (the case `r = 3`), and `4 n + 1 ∈ A` or `4 n + 3 ∈ A` (the case `r = 4`; the
  number `4 n + 2` is twice an odd number, so it is never `p ^ (2 ^ k)`). So every `n` outside the
  list that fails one of these three sieve conditions has `a(n) ≠ 0`: this settles the direction
  `property → n in the list` for all but a thin set of `n` (90 of the `n < 3000`).

Left open:
* `H1`: the property for the ten listed values `n = 2, 3, 4, 5, 6, 9, 12, 14, 24, 56`
  (Bertrand-type statements: a term of `A` in `(r n, r (n + 1))` for every `r > 1`).
* `H2`: every `n ≥ 1` outside the list that passes the three sieve conditions above still has some
  `r > 1` with no term of `A` in `(r n, r (n + 1))`.
-/

namespace OMA.R_oeis_a228518_R1

/-- The property for the ten listed values other than `1`. -/
def H1 : Prop :=
  ∀ n ∈ ({2, 3, 4, 5, 6, 9, 12, 14, 24, 56} : Finset ℕ), ∀ r : ℕ, 1 < r →
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)) ∧ r * n < q ∧ q < r * (n + 1)

/-- Every unlisted `n` that survives the sieve by `r = 2, 3, 4` has a gap interval. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 4, 5, 6, 9, 12, 14, 24, 56} : Finset ℕ) →
    (∃ p k : ℕ, p.Prime ∧ 2 * n + 1 = p ^ (2 ^ k)) →
    ((∃ p k : ℕ, p.Prime ∧ 3 * n + 1 = p ^ (2 ^ k)) ∨
      (∃ p k : ℕ, p.Prime ∧ 3 * n + 2 = p ^ (2 ^ k))) →
    ((∃ p k : ℕ, p.Prime ∧ 4 * n + 1 = p ^ (2 ^ k)) ∨
      (∃ p k : ℕ, p.Prime ∧ 4 * n + 3 = p ^ (2 ^ k))) →
    ∃ r : ℕ, 1 < r ∧ ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)) →
      ¬ (r * n < q ∧ q < r * (n + 1))

/-- `4 n + 2` is never of the form `p ^ (2 ^ k)` with `p` prime, for `n ≥ 1`. -/
lemma not_four_mul_add_two (n p k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (h : 4 * n + 2 = p ^ (2 ^ k)) : False := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    cases k with
    | zero => simp at h; omega
    | succ j =>
      have hpos : 2 ^ j ≠ 0 := by positivity
      have h4 : (4 : ℕ) ∣ 4 ^ (2 ^ j) := dvd_pow_self 4 hpos
      have heq : (2 : ℕ) ^ (2 ^ (j + 1)) = 4 ^ (2 ^ j) := by
        rw [pow_succ, pow_mul']
        norm_num
      rw [heq] at h
      rw [← h] at h4
      omega
  · have ho : Odd (p ^ (2 ^ k)) := hodd.pow
    rw [← h] at ho
    obtain ⟨m, hm⟩ := ho
    omega

/-- Bertrand's postulate gives the property for `n = 1`. -/
lemma one_ok (r : ℕ) (hr : 1 < r) :
    ∃ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)) ∧ r * 1 < q ∧ q < r * (1 + 1) := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  refine ⟨p, ⟨p, 0, hp, by simp⟩, by omega, ?_⟩
  have hne : p ≠ 2 * r := by
    intro he
    have h2 : 2 ∣ p := ⟨r, he⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    omega
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228518.main := by
  intro h1 h2 n hn
  constructor
  · intro hP
    by_contra hnot
    obtain ⟨q2, ⟨p2, k2, hp2, hq2⟩, hl2, hu2⟩ := hP 2 (by norm_num)
    obtain ⟨q3, ⟨p3, k3, hp3, hq3⟩, hl3, hu3⟩ := hP 3 (by norm_num)
    obtain ⟨q4, ⟨p4, k4, hp4, hq4⟩, hl4, hu4⟩ := hP 4 (by norm_num)
    have hA2 : ∃ p k : ℕ, p.Prime ∧ 2 * n + 1 = p ^ (2 ^ k) :=
      ⟨p2, k2, hp2, by omega⟩
    have hA3 : (∃ p k : ℕ, p.Prime ∧ 3 * n + 1 = p ^ (2 ^ k)) ∨
        (∃ p k : ℕ, p.Prime ∧ 3 * n + 2 = p ^ (2 ^ k)) := by
      have : q3 = 3 * n + 1 ∨ q3 = 3 * n + 2 := by omega
      rcases this with h | h
      · exact Or.inl ⟨p3, k3, hp3, by omega⟩
      · exact Or.inr ⟨p3, k3, hp3, by omega⟩
    have hA4 : (∃ p k : ℕ, p.Prime ∧ 4 * n + 1 = p ^ (2 ^ k)) ∨
        (∃ p k : ℕ, p.Prime ∧ 4 * n + 3 = p ^ (2 ^ k)) := by
      have : q4 = 4 * n + 1 ∨ q4 = 4 * n + 2 ∨ q4 = 4 * n + 3 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨p4, k4, hp4, by omega⟩
      · exact (not_four_mul_add_two n p4 k4 hn hp4 (by omega)).elim
      · exact Or.inr ⟨p4, k4, hp4, by omega⟩
    obtain ⟨r, hr, hno⟩ := h2 n hn hnot hA2 hA3 hA4
    obtain ⟨q, hqA, hql, hqu⟩ := hP r hr
    exact hno q hqA ⟨hql, hqu⟩
  · intro hmem r hr
    by_cases h1n : n = 1
    · subst h1n
      exact one_ok r hr
    · have hmem' : n ∈ ({2, 3, 4, 5, 6, 9, 12, 14, 24, 56} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        omega
      exact h1 n hmem' r hr

end OMA.R_oeis_a228518_R1
