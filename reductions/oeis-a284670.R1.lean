import OMAStatements.S_oeis_a284670

/-!
# Reduction of OEIS A284670 (exponents k with 5^k containing all ten digits: a(n) = n + 40 for n > 25)

`OMA.S_oeis_a284670.main` states `a n = n + 40` for `25 < n`, where `a n = Nat.nth P (n - 1)` and `P k` says
that 5^k contains all ten decimal digits. It is equivalent to: exactly 25 exponents below 66 have the
property, and every exponent k ≥ 66 has it. We split the second part by the size of k:

* `H1`: the count below 66 (written with `Nat.count` and classical decidability), and the property for
  66 ≤ k ≤ 10000. This is a finite computation; the step proof checks it in the Lean kernel (a structural
  digit list for k < 66, and a structural walk over the last 200 decimal digits of 5^k on the range).
* `H2`: every k > 10000 has the property. This is the open part of the conjecture; nothing beyond numerical
  evidence is known.
-/

namespace OMA.R_oeis_a284670_R1

/-- The verified part: the count below 66 and the range 66 ≤ k ≤ 10000. -/
def H1 : Prop :=
  @Nat.count OMA.S_oeis_a284670.P (Classical.decPred OMA.S_oeis_a284670.P) 66 = 25 ∧
    ∀ k : ℕ, 66 ≤ k → k ≤ 10000 → OMA.S_oeis_a284670.P k

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → OMA.S_oeis_a284670.P k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284670.main := by
  intro h1 h2
  classical
  have hP : ∀ k, 66 ≤ k → OMA.S_oeis_a284670.P k := fun k hk => by
    by_cases h : k ≤ 10000
    · exact h1.2 k hk h
    · exact h2 k (by omega)
  intro n hn
  have hc : @Nat.count OMA.S_oeis_a284670.P (Classical.decPred OMA.S_oeis_a284670.P) (n + 40) = n - 1 := by
    rw [show n + 40 = 66 + (n - 26) by omega, Nat.count_add, h1.1, Nat.count_eq_card_filter_range,
      Finset.filter_true_of_mem (fun k _ => hP (66 + k) (by omega)), Finset.card_range]
    omega
  unfold OMA.S_oeis_a284670.a
  rw [← hc]
  exact @Nat.nth_count OMA.S_oeis_a284670.P (Classical.decPred OMA.S_oeis_a284670.P) _ (hP _ (by omega))

end OMA.R_oeis_a284670_R1
