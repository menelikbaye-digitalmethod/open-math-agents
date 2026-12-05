import Mathlib

namespace OMA.S_oeis_a260492

def R (d j : ℕ) := if d%2=0 then (d/2).choose j else 0
def C (d j : ℕ) := if j%2=0 then d.choose (j/2) else 0

/-- Matrix powers for a row-finite matrix. The last possible nonzero column
in row d is at most b d. Multiplication uses its ordinary finite dot product. -/
def matrixPow (M : ℕ → ℕ → ℕ) (b : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,d,j => if d=j then 1 else 0
  | n+1,d,j => ∑ k ∈ Finset.range (b d+1), M d k * matrixPow M b n k j

def rPow := matrixPow R (fun d => d/2)
def cPow := matrixPow C (fun d => 2*d)

/-- The (d,j) entry of R^n C^n. The first factor has support in columns ≤ d. -/
def entry (n d j : ℕ) := ∑ k ∈ Finset.range (d+1), rPow n d k * cPow n k j

/-- A027826, the binomial transform of its own aeration, with a(0)=1. -/
def a : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ j : Fin (n+2), if j.val%2=0 then
      (n+1).choose j.val * a (j.val/2) else 0
termination_by n => n
decreasing_by have := j.isLt; omega

def aer (d : ℕ) := if d%2=0 then a (d/2) else 0

/-- The first 2^n rows have already stabilized; at the next row the stated
off-axis column still equals one. This also gives the entrywise matrix limit. -/
theorem main :
    (∀ n d j : ℕ, d < 2^n → entry n d j = if j=0 then aer d else 0) ∧
    (∀ n : ℕ, entry n (2^n) (2^n) = 1) ∧
    (∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, entry n d j = if j=0 then aer d else 0) := by
  sorry

end OMA.S_oeis_a260492
