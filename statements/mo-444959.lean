import Mathlib

/-!
# The signed composition and prefix-constrained occupancy sums

Source: https://mathoverflow.net/questions/444959

A block of length ℓ encodes ℓ followed by ℓ−1 zeroes. Lists here are stored
in reverse order so that adjoining the last block is a cons. Its first
position is one more than the total length of the preceding blocks.
-/
namespace OMA.S_mo_444959
open Finset

/-- All compositions of n, listed with their last block first. -/
def blocks : (n : ℕ) → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.finRange (n+1)).flatMap fun j =>
      (blocks j.val).map ((n+1-j.val) :: ·)
termination_by n => n

/-- Sequential binomial choices give the multinomial. The variable t is
the weight of position one, so a block preceded by j letters has weight t+j. -/
def blockWeight (t : ℤ) (n : ℕ) : List ℕ → ℤ
  | [] => 1
  | k :: ks => (-((-1 : ℤ)^k)) * n.choose (n-k) * (t+(n-k:ℕ))^k *
      blockWeight t (n-k) ks

def signedSum (t : ℤ) (n : ℕ) := ((blocks n).map (blockWeight t n)).sum

/-- Occupancy lists in reverse order, with total k and every prefix
in forward order bounded by its length. -/
def occupancy : (n k : ℕ) → List (List ℕ)
  | 0, k => if k=0 then [[]] else []
  | n+1, k => if k ≤ n+1 then
      (List.range (k+1)).flatMap fun j => (occupancy n j).map ((k-j) :: ·)
    else []

def labelings (k : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: as => k.choose (k-a) * labelings (k-a) as

def prefixSum (n k : ℕ) := ((occupancy n k).map (labelings k)).sum

theorem main :
    (∀ (t : ℤ) (n : ℕ), signedSum t (n+1) = t*(t+n+1)^n) ∧
    (∀ n k : ℕ, k+1 ≤ n+1 → prefixSum n (k+1) = (n-k)*(n+1)^k) ∧
    (∀ n : ℕ, signedSum 1 (n+1) = (prefixSum (n+1) (n+1) : ℤ) ∧
      signedSum 1 (n+1) = (n+2:ℤ)^n) := by
  sorry

end OMA.S_mo_444959
