import OMAStatements.S_oeis_a088054

-- Reduction oeis-a088054.R1 of A088054: Factorial primes: primes which are within 1 of a factorial number.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target: if `n! - 1` and `n! + 1` are both prime then `n = 3`.

Proved here:
* `n ≤ 3`: for `n = 0, 1, 2` the number `n! - 1` is `0` or `1`, not prime; `n = 3` is the answer.
* `n ≥ 4` and `n + 1 = p` prime: Wilson's theorem `(p - 1)! ≡ -1 (mod p)` gives `p ∣ n! + 1`,
  and `n! + 1 > p`, so `n! + 1` is not prime.
* `n ≥ 4` and `n + 2 = p` prime: `(p - 1)! = (p - 1) * n! ≡ -n! (mod p)`, so Wilson gives
  `n! ≡ 1 (mod p)`, i.e. `p ∣ n! - 1`, and `n! - 1 > p`, so `n! - 1` is not prime.

Of `n + 1` and `n + 2` one is even, hence composite; so what is left is the case where the odd one
of the two is composite as well, split by the parity of `n`:
* `H1`: even `n ≥ 4` with `n + 1` composite;
* `H2`: odd `n ≥ 5` with `n + 2` composite.
-/

namespace OMA.R_oeis_a088054_R1

/-- Even `n ≥ 4` with `n + 1` not prime: `n! - 1` and `n! + 1` are not both prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ¬ (n + 1).Prime →
    (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

/-- Odd `n ≥ 5` with `n + 2` not prime: `n! - 1` and `n! + 1` are not both prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ¬ (n + 2).Prime →
    (n.factorial - 1).Prime → ¬ (n.factorial + 1).Prime

/-- For `n ≥ 4`, `n + 3 < n!`. -/
lemma add_three_lt_factorial (n : ℕ) (hn : 4 ≤ n) : n + 3 < n.factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : k ≤ k.factorial := Nat.self_le_factorial k
  rw [Nat.factorial_succ]
  nlinarith

/-- Wilson, case `p = n + 1`: `n! + 1` is not prime when `n ≥ 4` and `n + 1` is prime. -/
lemma succ_prime_case (n : ℕ) (hn : 4 ≤ n) (hp : (n + 1).Prime) :
    ¬ (n.factorial + 1).Prime := by
  intro hq
  have := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := n + 1)
  rw [Nat.add_sub_cancel] at hw
  have h0 : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    push_cast
    rw [hw]
    ring
  have hd : n + 1 ∣ n.factorial + 1 := (ZMod.natCast_eq_zero_iff _ _).1 h0
  rcases (Nat.Prime.eq_one_or_self_of_dvd hq (n + 1) hd) with h | h
  · omega
  · have := add_three_lt_factorial n hn
    omega

/-- Wilson, case `p = n + 2`: `n! - 1` is not prime when `n ≥ 4` and `n + 2` is prime. -/
lemma succ_succ_prime_case (n : ℕ) (hn : 4 ≤ n) (hp : (n + 2).Prime) :
    ¬ (n.factorial - 1).Prime := by
  intro hq
  have := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := n + 2)
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub, Nat.factorial_succ] at hw
  have hm1 : ((n + 1 : ℕ) : ZMod (n + 2)) = -1 := by
    have h2 : ((n + 2 : ℕ) : ZMod (n + 2)) = 0 := ZMod.natCast_self (n + 2)
    have h3 : ((n + 2 : ℕ) : ZMod (n + 2)) = ((n + 1 : ℕ) : ZMod (n + 2)) + 1 := by
      push_cast
      ring
    rw [h3] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have hf : ((n.factorial : ℕ) : ZMod (n + 2)) = 1 := by
    rw [Nat.cast_mul, hm1] at hw
    have := congrArg Neg.neg hw
    simpa using this
  have hpos : 1 ≤ n.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have h0 : ((n.factorial - 1 : ℕ) : ZMod (n + 2)) = 0 := by
    rw [Nat.cast_sub hpos, hf]
    simp
  have hd : n + 2 ∣ n.factorial - 1 := (ZMod.natCast_eq_zero_iff _ _).1 h0
  rcases (Nat.Prime.eq_one_or_self_of_dvd hq (n + 2) hd) with h | h
  · omega
  · have := add_three_lt_factorial n hn
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088054.main := by
  intro h1 h2 n hm hp
  by_contra hne
  rcases lt_or_ge n 4 with hn | hn
  · interval_cases n
    · exact absurd hm (by norm_num [Nat.factorial])
    · exact absurd hm (by norm_num [Nat.factorial])
    · exact absurd hm (by norm_num [Nat.factorial])
    · exact hne rfl
  · rcases Nat.even_or_odd n with he | ho
    · by_cases hq : (n + 1).Prime
      · exact succ_prime_case n hn hq hp
      · exact h1 n hn he hq hm hp
    · by_cases hq : (n + 2).Prime
      · exact succ_succ_prime_case n hn hq hm
      · have h5 : 5 ≤ n := by
          obtain ⟨k, rfl⟩ := ho
          omega
        exact h2 n h5 ho hq hm hp

end OMA.R_oeis_a088054_R1
