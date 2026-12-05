import Mathlib

/-!
# Birthday Inequality for non uniform distribution with specific collision entropy

Source: https://mathoverflow.net/questions/255880
Credit: @pankajarm

What is stated: the post takes a distribution D with collision entropy H_2(D) = k, draws n
independent samples, lets E_n be the event that no two samples coincide, and asks for a
non-trivial upper bound on Pr[E_n], equivalently for how many samples make a collision likely.
`main` gives such a bound: for a probability vector p on a finite set with
sum_i p_i^2 = 2^(-k) (this is H_2 = k), and n = m + M samples where M >= 2^(k/2),
  Pr[E_n] <= exp(-(m * 2^(-k/2)) / 2).
So Pr[E_n] decays exponentially in n / 2^(k/2) once n exceeds 2^(k/2); for instance
M = ceil(2^(k/2)) and m >= 2 ln 2 * 2^(k/2) give Pr[E_n] <= 1/2, i.e. about 2.4 * 2^(k/2)
samples suffice for a collision with probability at least 1/2. The order 2^(k/2) cannot be
improved: by the union bound Pr[collision] <= n(n-1)/2 * 2^(-k).
Reading choices: D is a probability vector p on a finite type (finite support); the collision
entropy is the Renyi entropy of order 2 with logarithm to base 2, so H_2(D) = k is written as
sum_i p_i^2 = 2^(-k) with a real power; Pr[E_n] is written out as the sum, over all injective
maps f from Fin n to the sample space, of the product of p (f j), which is the probability that
n independent samples are pairwise distinct.
Asks left out: the exact threshold constant for collision probability 1/2 (the bound gives the
right order 2^(k/2) with an explicit but not optimal constant) and distributions with infinite
support are not covered.
How it is settled: proved in the proof file. Conditioning on the first m samples, the last M
samples must avoid them, which has probability at most exp(-M * (sum of their probabilities));
this reduces to (sum_i p_i exp(-M p_i))^m, and each p_i is at most 2^(-k/2), which bounds the
inner sum by 1 - 2^(-k/2)/2.
-/

namespace OMA.S_mo_255880

theorem main :
    ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ (k : ℝ), ∑ i, p i ^ 2 = (2 : ℝ) ^ (-k) →
      ∀ (m M : ℕ), (2 : ℝ) ^ (k / 2) ≤ (M : ℝ) →
        (∑ f : Fin (m + M) → α, if Function.Injective f then ∏ j, p (f j) else 0) ≤
          Real.exp (-((m : ℝ) * (2 : ℝ) ^ (-k / 2)) / 2) := by sorry

end OMA.S_mo_255880
