import OMAReductions.R_oeis_a102237_R1

/-!
# oeis-a102237.R1.H1

For each `n` with `5 < n ≤ 20` we exhibit an explicit set of `n` distinct primes whose
sum is `2 ^ n`. For even `n` the set consists of small odd primes together with one large
prime; for odd `n` it also contains `2`. The large prime is `2 ^ n` minus the sum of the
small ones, and its primality is checked by `norm_num`.
-/

namespace OMAProof.A102237H1

theorem w (n : ℕ) (S : Finset ℕ) (a : S.card = n := by decide) (b : ∀ p ∈ S, p.Prime := by norm_num)
    (c : ∑ p ∈ S, p = 2 ^ n := by decide) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, p.Prime) ∧ ∑ p ∈ S, p = 2 ^ n :=
  ⟨S, a, b, c⟩

end OMAProof.A102237H1

open OMAProof.A102237H1 in
theorem OMA.solution : OMA.R_oeis_a102237_R1.H1 := by
  intro n h1 h2
  interval_cases n
  exacts [w _ {3, 5, 7, 13, 17, 19},
    w _ {2, 3, 5, 7, 11, 17, 83},
    w _ {3, 5, 7, 11, 13, 17, 19, 181},
    w _ {2, 3, 5, 7, 11, 13, 17, 23, 431},
    w _ {3, 5, 7, 11, 13, 17, 19, 23, 43, 883},
    w _ {2, 3, 5, 7, 11, 13, 17, 19, 23, 41, 1907},
    w _ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 61, 3877},
    w _ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 83, 7949},
    w _ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 61, 16087},
    w _ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 89, 32441},
    w _ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 109, 65101},
    w _ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 101, 130643},
    w _ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 113, 261593},
    w _ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 71, 523777},
    w _ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 127, 1047883}]
