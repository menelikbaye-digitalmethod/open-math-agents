import OMAStatements.S_oeis_a090660

-- Reduction oeis-a090660.R1 of A090660: Numbers n such that n*nextprime((n-1)!)-nextprime(n!) < 0.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target: for `n > 2`, if `n! + 1` is prime then `(n + 1)! + 1` is not prime.

Proved here:
* `n + 1 = p` prime: Wilson's theorem `(p - 1)! ≡ -1 (mod p)` gives `p ∣ n! + 1`, and
  `n! + 1 > p` (as `n < n!` for `n ≥ 3`), so `n! + 1` is not prime and the hypothesis fails.
* `n + 2 = p` prime: Wilson gives `p ∣ (p - 1)! + 1 = (n + 1)! + 1`, and `(n + 1)! + 1 > p`,
  so `(n + 1)! + 1` is not prime.

Of `n + 1` and `n + 2` one is even, hence composite; so what is left is the case where the odd one
of the two is composite as well, split by the parity of `n` (`n = 3` is covered, as `5` is prime):
* `H1`: even `n ≥ 4` with `n + 1` composite;
* `H2`: odd `n ≥ 5` with `n + 2` composite.
-/

namespace OMA.R_oeis_a090660_R1

/-- Even `n ≥ 4` with `n + 1` not prime: `n! + 1` and `(n + 1)! + 1` are not both prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ¬ (n + 1).Prime →
    (n.factorial + 1).Prime → ¬ ((n + 1).factorial + 1).Prime

/-- Odd `n ≥ 5` with `n + 2` not prime: `n! + 1` and `(n + 1)! + 1` are not both prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → Odd n → ¬ (n + 2).Prime →
    (n.factorial + 1).Prime → ¬ ((n + 1).factorial + 1).Prime

/-- For `n ≥ 3`, `n < n!`. -/
lemma lt_factorial_of_three_le (n : ℕ) (hn : 3 ≤ n) : n < n.factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : k ≤ k.factorial := Nat.self_le_factorial k
  rw [Nat.factorial_succ]
  nlinarith

/-- Wilson, case `p = n + 1`: `n! + 1` is not prime when `n ≥ 3` and `n + 1` is prime. -/
lemma succ_prime_case (n : ℕ) (hn : 3 ≤ n) (hp : (n + 1).Prime) :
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
  · have := lt_factorial_of_three_le n hn
    omega

/-- Wilson, case `p = n + 2`: `(n + 1)! + 1` is not prime when `n ≥ 3` and `n + 2` is prime. -/
lemma succ_succ_prime_case (n : ℕ) (hn : 3 ≤ n) (hp : (n + 2).Prime) :
    ¬ ((n + 1).factorial + 1).Prime := by
  intro hq
  have := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := n + 2)
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub] at hw
  have h0 : (((n + 1).factorial + 1 : ℕ) : ZMod (n + 2)) = 0 := by
    rw [Nat.cast_add, hw]
    simp
  have hd : n + 2 ∣ (n + 1).factorial + 1 := (ZMod.natCast_eq_zero_iff _ _).1 h0
  rcases (Nat.Prime.eq_one_or_self_of_dvd hq (n + 2) hd) with h | h
  · omega
  · have := lt_factorial_of_three_le (n + 1) (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090660.main := by
  intro h1 h2 n hn hp
  rcases Nat.even_or_odd n with he | ho
  · by_cases hq : (n + 1).Prime
    · exact absurd hp (succ_prime_case n hn hq)
    · have h4 : 4 ≤ n := by
        obtain ⟨k, rfl⟩ := he
        omega
      exact h1 n h4 he hq hp
  · by_cases hq : (n + 2).Prime
    · exact succ_succ_prime_case n hn hq
    · have h5 : 5 ≤ n := by
        obtain ⟨k, rfl⟩ := ho
        by_contra hlt
        have hk : k = 1 := by omega
        subst hk
        exact hq (by norm_num)
      exact h2 n h5 ho hq hp

end OMA.R_oeis_a090660_R1
