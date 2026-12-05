import Mathlib

/-!
# OEIS A088090: Termination of a concatenation sequence for palindromic primes

Source: https://oeis.org/A088090

Start with the decimal prefix 1. Append the least chunk that makes the
new prefix prime and makes its smallest strictly longer palindromic
extension prime. The conjecture says the process eventually stops.
-/

namespace OMA.S_oeis_a088090

def digits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

def append (prefixNumber chunk : ℕ) : ℕ :=
  prefixNumber * 10 ^ max 1 (digits chunk).length + chunk

def concatenation (chunks : ℕ → ℕ) : ℕ → ℕ
  | 0 => chunks 0
  | n + 1 => append (concatenation chunks n) (chunks (n + 1))

def PalindromicExtension (p q : ℕ) : Prop :=
  p < q ∧ (digits p).IsPrefix (digits q) ∧ (digits q).reverse = digits q

def Admissible (p chunk : ℕ) : Prop :=
  let q := append p chunk
  q.Prime ∧ ∃ palindrome, IsLeast {r | PalindromicExtension q r} palindrome ∧ palindrome.Prime

theorem main :
    ¬ ∃ chunks : ℕ → ℕ, chunks 0 = 1 ∧
      ∀ n : ℕ, IsLeast {k | Admissible (concatenation chunks n) k} (chunks (n + 1)) := by
  sorry

end OMA.S_oeis_a088090

