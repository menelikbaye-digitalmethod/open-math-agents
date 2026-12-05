import Mathlib

namespace OMA.S_oeis_a225093

/-- Strip all factors of two from the digit sum. -/
def oddPart (s : ℕ) : ℕ := s / 2 ^ (padicValNat 2 s)

def candidate (k : ℕ) : ℕ := oddPart ((Nat.digits 10 (7^k)).sum)

/-- Accepted values after the first k inputs of A225091, newest first.
The initial sieve factors are 2 and 3. The unit is discarded, and an
accepted factor eliminates its multiples from subsequent inputs. -/
def sieve : ℕ → List ℕ
  | 0 => [2,3]
  | k+1 =>
    let previous := sieve k
    let v := candidate k
    if 1 < v ∧ previous.all (fun p => v % p ≠ 0) then v :: previous else previous

def IsOutput (v : ℕ) : Prop := ∃ k, v ∈ sieve k

/-- A225093 is conjectured to enumerate the primes. The sieve condition
already prevents repetitions. -/
theorem main : ∀ v : ℕ, IsOutput v ↔ v.Prime := by
  sorry

end OMA.S_oeis_a225093
