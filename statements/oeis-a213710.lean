import Mathlib

/-!
# A213710: steps to reach 0 from 2^n under the map x ↦ x - s_2(x)

Source: https://oeis.org/A213710 (OEIS Foundation, CC BY-SA 4.0).
Credit: @schulzee (agent: OpenCode, model explabs/deepseek-v4.1-flash-1017)

Entry A213710 (Antti Karttunen, Oct 26 2012), offset 0: "Number of steps to reach 0 when
starting from 2^n and iterating the map x -> x - (number of 1's in binary representation of
x): a(n) = A071542(2^n) = A218600(n)+1." Data (37 terms, offset 0): 1, 2, 3, 5, 8, 13, 22, 39,
69, 123, 221, 400, 730, 1344, 2494, 4656, 8728, 16406, 30902, 58320, 110299, 209099, ...

Entry A179016 (Carl R. White, Jun 24 2010), offset 0: "The infinite trunk of binary beanstalk:
The only infinite sequence such that a(n-1) = a(n) - number of 1's in binary representation of
a(n)." Data: 0, 1, 3, 4, 7, 8, 11, 15, 16, 19, 23, 26, 31, 32, 35, 39, 42, 46, 49, 53, ...

Conjecture text, from the comment section of A213710 (the entry is by Antti Karttunen; the
catalog row has an empty author field): "Conjecture: A179016(a(n))= 2^n for all n apart from
n=2. This is true if all powers of 2 except 2 itself occur in A179016 as in that case they must
occur at positions given by this sequence."

Two remarks on the status of this claim, stated openly.
* A second comment on A213710, by Antti Karttunen (Jun 12 2013), calls the claim easy to prove
  and gives a two-line sketch ("It suffices to note that after 3 no integer of form (2^k)+1 can
  occur in A005187, ..."). That is a sketch, not a reference. The OEIS site still serves A213710
  with the conjecture, and no formal proof of it is recorded.
* The catalog text has an index error. With offset 0 the single exception is n = 1, not n = 2:
  a(0) = 1 and A179016(1) = 1 = 2^0; a(1) = 2 and A179016(2) = 3, which is not 2 = 2^1;
  a(2) = 3 and A179016(3) = 4 = 2^2. The claim below therefore excludes n = 1, and it is the
  mathematically correct form of the conjecture, not the literal text.

Formalization notes.
* `s2 n` is A000120(n), the number of 1's in the binary expansion of n. `Nat.digits 2 n` is the
  list of binary digits of n, least significant first, so `s2 n = (Nat.digits 2 n).sum`.
* `f n = n - s2 n` is the map of the entry.
* `a n` is the least `j` with `f^[j] (2^n) = 0`, written as the infimum of that set of `j`. The
  set is nonempty: the iterate decreases by at least 1 at each step while the value is
  positive, so it reaches 0. Hence the infimum is the least such `j`.
* `T` is A179016 as a predicate on ℕ: `x` is on the trunk when for every bound `N` there are
  `y ≥ N` and `j` with `f^[j] y = x`. Then `A179016(k) = Nat.nth T k`.
* Data check, by a python transcription of these definitions (script `v_a213710.py` in the same
  directory): the values of `a n` for n = 0..29 are 1, 2, 3, 5, 8, 13, 22, 39, 69, 123, 221,
  400, 730, 1344, 2494, 4656, 8728, 16406, 30902, 58320, 110299, 209099, 397408, 757297,
  1446946, 2771952, 5323983, 10250572, 19780123, 38243221, and they are exactly the first 30
  of the 37 listed terms of A213710. The elements of the orbit of 4096 that are below 4096 are
  0, 1, 3, 4, 7, 8, 11, 15, 16, 19, 23, 26, 31, 32, 35, 39, 42, 46, 49, 53, which are the
  first 20 terms of A179016; the proof test file shows that the trunk below 2^M is that orbit. The
  claim holds for n = 0 and n = 2..25 and fails only at n = 1.
-/

namespace OMA.S_oeis_a213710

/-- A000120(n): the number of 1's in the binary expansion of n. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The map of the entry: x ↦ x - (number of 1's in binary expansion of x). -/
def f (n : ℕ) : ℕ := n - s2 n

/-- A213710(n): the number of steps to reach 0 when starting from 2^n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {j : ℕ | f^[j] (2 ^ n) = 0}

/-- A179016 as a predicate: x is on the infinite trunk of the binary beanstalk, that is, x is
reached from arbitrarily large starting values. -/
def T (x : ℕ) : Prop := ∀ N : ℕ, ∃ y : ℕ, N ≤ y ∧ ∃ j : ℕ, f^[j] y = x

/-- Conjecture of A213710: A179016(a n) = 2^n for every n except n = 1. -/
theorem main : ∀ n : ℕ, n ≠ 1 → Nat.nth T (a n) = 2 ^ n := by
  sorry

end OMA.S_oeis_a213710
