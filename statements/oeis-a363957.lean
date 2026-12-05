import Mathlib
/-! # A363957: Intersection of A035046 and A226777
https://oeis.org/A363957

Enumerate the common values of a sum of a positive fifth power and a positive cube and a power of exponent at least three, in increasing order up to any cutoff.
-/
namespace OMA.S_oeis_a363957

def termsUpTo (N : ℕ) : List ℕ :=
  (List.range (N+1)).filter fun n =>
    ((List.range (n+1)).any fun a => (List.range (n+1)).any fun b =>
      0 < a && 0 < b && a^5+b^3 == n) &&
    ((List.range (n+1)).any fun c => (List.range (n+1)).any fun z =>
      0 < c && 3 ≤ z && c^z == n)

theorem main : (∀ N n, n ∈ termsUpTo N ↔ n ≤ N ∧ ∃ a b c z : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ z ∧ a^5+b^3 = n ∧ c^z = n) ∧
    (∀ N, ∃ n > N, n ∈ termsUpTo n) := by sorry
end OMA.S_oeis_a363957
