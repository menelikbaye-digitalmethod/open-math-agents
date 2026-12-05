import Mathlib

namespace OMA.S_oeis_a237424

def repunit : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 10 * repunit k

/-- Decimal digits in little-endian order. Leading zero padding is allowed. -/
def IncreasingDigits (n : ℕ) : Prop :=
  ∃ ds : List ℕ, Nat.ofDigits 10 ds = n ∧ (∀ a ∈ ds, a < 10) ∧
    ds.Pairwise (fun a b => b ≤ a)

def HasProperty (s : Set ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∀ a ∈ s, ∀ b ∈ s, IncreasingDigits (a*b)

def whole : Set ℕ := {a | ∃ i j : ℕ, 3*a = 10^i + 10^j + 1}

-- (10^k + 2)/3 and (2*10^k + 1)/3, respectively.
def leftFamily : Set ℕ := Set.range (fun k => 1 + 3 * repunit k)

def rightFamily : Set ℕ := Set.range (fun k => 1 + 6 * repunit k)

/-- The three cases listed in the conjecture in A237424. -/
theorem main :
    ∀ s : Set ℕ, Maximal HasProperty s →
      s = whole ∨ (∃ e : Set ℕ, e.Finite ∧ s = e ∪ leftFamily) ∨
        (∃ e : Set ℕ, e.Finite ∧ s = e ∪ rightFamily) := by
  sorry

end OMA.S_oeis_a237424
