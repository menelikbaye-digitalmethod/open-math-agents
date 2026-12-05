import Mathlib

/-!
# OEIS A280745: primes that end a block of terms in A280864

Source: https://oeis.org/A280745
Credit: Sudharsan Rajendiran

A280864 is the lexicographically earliest infinite sequence of distinct positive terms such that,
for any prime p, any run of consecutive multiples of p has length exactly 2 (equivalently, each
multiple of a prime p has exactly one neighbor that is also a multiple of p). Its blocks are the
maximal runs of consecutive terms with adjacent terms not coprime. A280745 lists the primes that
end a block. The entry notes that when a prime p appears as a term (naked) it either begins or
ends a block, and conjectures that in the latter case the previous term of A280864 is 2*p.

Conventions: sequences are `f : ℕ → ℕ` indexed from 1 (f 0 is ignored). `Valid f` says the terms
f 1, f 2, ... are distinct positive integers and every multiple of a prime p has exactly one
neighbor that is a multiple of p (the first term has only the right neighbor). A280864 is
characterized by `IsLexEarliest a`: each a(n) is the least value v such that some valid sequence
agrees with a below n and takes the value v at n. The prime a(k) ends a block iff a(k) and
a(k+1) are coprime; since a(1) = 1, such k satisfy k ≥ 2.
-/

namespace OMA.S_oeis_a280745

/-- The run condition and distinctness defining the admissible sequences of A280864. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧ (∀ m n, 1 ≤ m → 1 ≤ n → f m = f n → m = n) ∧
  ∀ n, 1 ≤ n → ∀ p, p.Prime → p ∣ f n →
    (if n = 1 then p ∣ f 2 else Xor' (p ∣ f (n - 1)) (p ∣ f (n + 1)))

/-- `a` is the lexicographically earliest valid sequence (this characterizes A280864). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → a n = sInf {v : ℕ | ∃ f, Valid f ∧ (∀ i, 1 ≤ i → i < n → f i = a i) ∧ f n = v}

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ k : ℕ, 2 ≤ k → (a k).Prime →
    Nat.Coprime (a k) (a (k + 1)) → a (k - 1) = 2 * a k := by
  sorry

end OMA.S_oeis_a280745
