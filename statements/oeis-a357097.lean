import Mathlib

/-!
# A357097 · Wythoff row labels and Knuth's circle product

Peter Munn's conjecture states A357097(A019586(x),A019586(y)) =
A019586(A101330(x,y)) for positive x,y. Rows of the extended Wythoff
array have labels starting at zero. A019586 reads the unique occurrence
in columns two and later. A357097 multiplies adjacent pairs, identifying
two pairs when they belong to the same bi-infinite row. The final two
quantifiers characterize the product row in both directions.

Sources: https://oeis.org/A357097, https://oeis.org/A019586,
https://oeis.org/A101330. Conjecture by Peter Munn.
-/

namespace OMA.S_oeis_a357097

noncomputable section

/-- The pair in columns one and zero of the extended Wythoff row with label r. -/
def basePair (r : ℕ) : ℤ × ℤ := (⌊((r:ℝ)+1)*Real.goldenRatio⌋,r)

/-- Advance adjacent entries by the Fibonacci recurrence. -/
def step (p : ℤ × ℤ) : ℤ × ℤ := (p.1+p.2,p.1)

/-- Two pairs in the same bi-infinite Fibonacci row have a common forward iterate. -/
def sameRow (p q : ℤ × ℤ) : Prop := ∃ a b : ℕ, (step^[a]) p = (step^[b]) q

/-- A019586 assigns x to the row containing x in column two or later. -/
def inRow (x r : ℕ) : Prop := ∃ k : ℕ, ((step^[k+2]) (basePair r)).2 = (x:ℤ)

/-- Peter Munn's multiplication on adjacent pairs. -/
def multiply (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1*q.1+p.2*q.2, p.1*q.2+p.2*q.1-p.2*q.2)

/-- A101330, using Knuth's double sum over the two Zeckendorf representations. -/
def circle (x y : ℕ) : ℕ :=
  (x.zeckendorf.map (fun i => (y.zeckendorf.map (fun j => Nat.fib (i+j))).sum)).sum

/-- Munn's A357097 identity in terms of the defining row relations. Positive
integers have unique row labels. Multiplying the labels of x and y gives
exactly the label of their Knuth circle product. -/
def conjecture : Prop :=
  (∀ x : ℕ, 0 < x → ∃! r : ℕ, inRow x r) ∧
  ∀ x y : ℕ, 0 < x → 0 < y → ∀ r s : ℕ, inRow x r → inRow y s →
    0 < circle x y ∧ ∀ t : ℕ, inRow (circle x y) t ↔
      sameRow (multiply (basePair r) (basePair s)) (basePair t)
end

/-- The row of the circle product is the product of the row labels. -/
theorem main : conjecture := by
  sorry

end OMA.S_oeis_a357097
