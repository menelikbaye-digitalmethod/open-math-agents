import Mathlib

/-!
# Computability of OEIS A034891: partitions of n into prime parts (1 included)

Source: https://mathoverflow.net/questions/53205
Credit: @xor2k

Posing sentences (quoted from the question):

Number of partitions of $n$ into prime parts (1 included) seems $f(n,1)$ where $f(n,k)$ is the
recurrence:
$$f(1,1)=1$$
$$f(n,k)=1, k=n$$
$$f(n,k)=0 \text{ if } k>n \text{ or } n<0$$
$$f(n,k)=f(n,nextprime(k)) + f(n-k,k)$$
Is this a correct way to compute A034891?

Reading choices:
* `n` ranges over the integers (the rule for `n < 0` is kept), `k` over the positive integers
  (the recurrence is only ever entered with `k = 1` and with primes).
* The rules are applied in the order of the question and of the quoted Mathematica / Sage code:
  first `f(1,1) = 1`, then `0` if `k > n` or `n < 0`, then `1` if `k = n`, otherwise the
  recurrence. The rule `f(n,n) = 1` is taken literally for every `n` (also for composite `n`);
  such values are never reached from `f(n,1)`, so this does not affect the claim.
* `nextprime(k)` is the least prime strictly greater than `k` (as Sage next_prime).
* Termination: `f` is defined by well-founded recursion on the measure `2 * n.toNat - k`:
  the first recursive call keeps `n` and increases `k` (with `k < n`), the second decreases
  `n` by `k >= 1`.
* A034891 (offset 0) is the number of partitions of `n` into parts that are 1 or prime; it is
  counted with Mathlib's `Nat.Partition n`, filtered by all parts being 1 or prime. The claim is
  stated for `n >= 1`, the range used by the question (the Sage usage starts at 1); note that
  `f(0,1) = 0` while A034891(0) = 1.
* Numeric check (python, this exact reading against a direct enumeration of partitions):
  equal for n = 1..40, first terms 1, 2, 3, 4, 6, 8, 11, 14, 18, 23, 29, 36, 45, 55, 67, 81,
  98, 117, 140, 166 (identical to the offline OEIS DATA of A034891 from a(1) on).

Answers: the dump of the page (ending April 2024) contains no answers, so none settles it;
later answers were not available.
-/

namespace OMA.S_mo_53205

/-- `nextprime k`: the least prime strictly greater than `k`. -/
noncomputable def nextprime (k : ℕ+) : ℕ+ :=
  ⟨Nat.find (Nat.exists_infinite_primes ((k : ℕ) + 1)),
    lt_of_lt_of_le (Nat.succ_pos _) (Nat.find_spec (Nat.exists_infinite_primes ((k : ℕ) + 1))).1⟩

/-- The recurrence of the question, rules applied in the order written. -/
noncomputable def f (n : ℤ) (k : ℕ+) : ℕ :=
  if n = 1 ∧ k = 1 then 1
  else if _h : (k : ℤ) > n ∨ n < 0 then 0
  else if _h' : (k : ℤ) = n then 1
  else f n (nextprime k) + f (n - k) k
termination_by 2 * n.toNat - (k : ℕ)
decreasing_by
  all_goals
    have hk := k.pos
    have h1 : (k : ℕ) < (nextprime k : ℕ) :=
      (Nat.find_spec (Nat.exists_infinite_primes ((k : ℕ) + 1))).1
    omega

/-- The question: for every `n >= 1`, `f(n,1)` is the number of partitions of `n` into parts
that are 1 or prime (A034891). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    f n 1 = ((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => ∀ i ∈ p.parts, i = 1 ∨ i.Prime)).card := by
  sorry

end OMA.S_mo_53205
