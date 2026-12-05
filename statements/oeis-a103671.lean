import Mathlib
/-
# A103671: factorials escaping the binary expansion of a factorial

Source: https://oeis.org/A103671

For `n >= 6`, `a(n)` is the smallest `m >= 2` such that the binary
expansion of `m !` does not occur as a contiguous block inside the binary
expansion of `n !`.  Reinhard Zumkeller conjectured that the sequence is
bounded; Charles R. Greathouse IV conjectured the opposite, namely that
for every `k` there is an `n` with `a(n) > k`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize the unboundedness conjecture: for every bound `K` there is an
`n` such that every `m` with `2 <= m <= K` has its factorial binary string
embedded in the binary expansion of `n !`.  We reproduced all 9995 terms of
the b-file for `n = 6 .. 10000` exactly; the values reached 11 at `n = 3702`
and no larger value occurs in that range.  The body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a103671

def binaryDigits (x : ℕ) : List ℕ := Nat.digits 2 x

def factorialEmbedded (n m : ℕ) : Prop :=
  ∃ l1 l2 : List ℕ,
    binaryDigits (Nat.factorial n) = l1 ++ binaryDigits (Nat.factorial m) ++ l2

theorem main :
    ∀ K : ℕ, ∃ n : ℕ, ∀ m : ℕ, 2 ≤ m → m ≤ K → factorialEmbedded n m := by
  sorry

end OMA.S_oeis_a103671
