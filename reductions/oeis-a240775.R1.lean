import OMAStatements.S_oeis_a240775

-- Reduction oeis-a240775.R1 of A240775: the Erdős–Straus conjecture quoted in the entry
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős–Straus: reduction to primes in six residue classes modulo 840

Say that `n` is *solvable* when `4 / n = 1 / x + 1 / y + 1 / z` with positive integers `x, y, z`.

* `H1`: every `n ≥ 2` with `n ≡ 2` or `3 (mod 5)` is solvable.
* `H2`: every `n ≥ 2` with `n ≡ 3`, `5` or `6 (mod 7)` is solvable.
* `H3`: every prime `p` with `p mod 840` in `{1, 121, 169, 289, 361, 529}` is solvable. These are
  the six residues the entry lists; this is the open rest.

`H1` and `H2` are residue classes outside the six listed by the entry, so they should be within
reach of explicit parametric identities.

The reduction proves the rest:
* solvability passes from `m` to every multiple `m * k` (scale `x, y, z` by `k`), so only primes
  matter;
* explicit identities for even `n`, for `n ≡ 3 (mod 4)`, for `n ≡ 2 (mod 3)` and for
  `n ≡ 5 (mod 8)`;
* a prime outside those classes is `≡ 1 (mod 24)`; it is not `5` or `7`, and unless `H1` or `H2`
  applies its residue modulo 840 is one of the six of `H3`.
-/

namespace OMA.R_oeis_a240775_R1

open OMA.S_oeis_a240775

/-- Residues `2, 3` modulo `5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 5 = 2 ∨ n % 5 = 3) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- Residues `3, 5, 6` modulo `7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- Primes in the six residue classes modulo `840` listed by the entry. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime →
    (p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨
      p % 840 = 529) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- Solvability passes to multiples. -/
lemma sol_mul {m k : ℕ} (hk : 0 < k)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (m : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((m * k : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := h
  refine ⟨x * k, y * k, z * k, Nat.mul_pos hx hk, Nat.mul_pos hy hk, Nat.mul_pos hz hk, ?_⟩
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have e' : (4 : ℚ) / ((m * k : ℕ) : ℚ) = (4 / (m : ℚ)) / k := by
    push_cast
    rw [div_div]
  rw [e', e]
  push_cast
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  field_simp

/-- `4 / (2 k) = 1 / k + 1 / (2 k) + 1 / (2 k)`. -/
lemma sol_even (k : ℕ) (hk : 0 < k) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((2 * k : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨k, 2 * k, 2 * k, hk, by omega, by omega, ?_⟩
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp
  ring

/-- `4 / n = 1 / (k + 1) + 1 / (2 n (k + 1)) + 1 / (2 n (k + 1))` for `n = 4 k + 3`. -/
lemma sol_mod4 (k : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((4 * k + 3 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega,
    by positivity, by positivity, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (k : ℚ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `4 / n = 1 / n + 1 / (k + 1) + 1 / (n (k + 1))` for `n = 3 k + 2`. -/
lemma sol_mod3 (k : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((3 * k + 2 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨3 * k + 2, k + 1, (3 * k + 2) * (k + 1), by omega, by omega, by positivity, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `4 / n = 1 / (2 (k + 1)) + 1 / (n (k + 1)) + 1 / (2 n (k + 1))` for `n = 8 k + 5`. -/
lemma sol_mod8 (k : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / ((8 * k + 5 : ℕ) : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  refine ⟨2 * (k + 1), (8 * k + 5) * (k + 1), 2 * (8 * k + 5) * (k + 1), by omega,
    by positivity, by positivity, ?_⟩
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (8 * (k : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma res8 (p : ℕ) (c2 : ¬ p % 2 = 0) (c4 : ¬ p % 4 = 3) (c8 : ¬ p % 8 = 5) : p % 8 = 1 := by
  omega

lemma res3 (p : ℕ) (c3 : ¬ p % 3 = 2) (n3 : p % 3 ≠ 0) : p % 3 = 1 := by
  omega

lemma res5 (p : ℕ) (n5 : p % 5 ≠ 0) (c5 : ¬ (p % 5 = 2 ∨ p % 5 = 3)) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  omega

lemma res7 (p : ℕ) (n7 : p % 7 ≠ 0) (c7 : ¬ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) :
    p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
  omega

/-- The Chinese remainder computation behind the six residues modulo `840`. -/
lemma residue840 (p : ℕ) (h8 : p % 8 = 1) (h3 : p % 3 = 1) (h5 : p % 5 = 1 ∨ p % 5 = 4)
    (h7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) :
    p % 840 = 1 ∨ p % 840 = 121 ∨ p % 840 = 169 ∨ p % 840 = 289 ∨ p % 840 = 361 ∨
      p % 840 = 529 := by
  rcases h5 with h5 | h5 <;> rcases h7 with h7 | h7 | h7
  · left; omega
  · right; left; omega
  · right; right; right; right; left; omega
  · right; right; left; omega
  · right; right; right; left; omega
  · right; right; right; right; right; omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240775.main := by
  intro h1 h2 h3
  -- every prime is solvable
  have hprime : ∀ p : ℕ, p.Prime → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
    intro p hp
    have hp2 := hp.two_le
    by_cases c2 : p % 2 = 0
    · have e : p = 2 * (p / 2) := by omega
      rw [e]
      exact sol_even (p / 2) (by omega)
    by_cases c4 : p % 4 = 3
    · have e : p = 4 * (p / 4) + 3 := by omega
      rw [e]
      exact sol_mod4 (p / 4)
    by_cases c3 : p % 3 = 2
    · have e : p = 3 * (p / 3) + 2 := by omega
      rw [e]
      exact sol_mod3 (p / 3)
    by_cases c8 : p % 8 = 5
    · have e : p = 8 * (p / 8) + 5 := by omega
      rw [e]
      exact sol_mod8 (p / 8)
    -- now `p` is odd, `p ≡ 1 (mod 8)` and `p ≢ 2 (mod 3)`
    have n3 : p % 3 ≠ 0 := by
      intro h
      have h3' : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3'
      omega
    have n5 : p % 5 ≠ 0 := by
      intro h
      have h5' : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h5'
      omega
    have n7 : p % 7 ≠ 0 := by
      intro h
      have h7' : 7 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp).mp h7'
      omega
    by_cases c5 : p % 5 = 2 ∨ p % 5 = 3
    · exact h1 p hp2 c5
    by_cases c7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6
    · exact h2 p hp2 c7
    exact h3 p hp (residue840 p (res8 p c2 c4 c8) (res3 p c3 n3) (res5 p n5 c5) (res7 p n7 c7))
  intro n hn
  have hpf := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have e : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hdvd).symm
  have hq : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hpf.pos
  have := sol_mul hq (hprime n.minFac hpf)
  rw [← e] at this
  exact this

end OMA.R_oeis_a240775_R1
