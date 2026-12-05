import Mathlib

namespace OMA.S_oeis_a354749

/-- State holds the latest term followed by the earlier terms in reverse order,
and the products of consecutive terms. The finite search bound is one more
than a multiple of the latest term. Its product with the latest term exceeds
every earlier product, and it is coprime to the latest term. -/
def state : ℕ → List ℕ × List ℕ
  | 0 => ([], [])
  | 1 => ([1], [])
  | n+2 =>
    let (terms, products) := state (n+1)
    let a := terms.headD 1
    let bound := 1 + a * (products.sum + 1)
    let b := ((List.range' 2 (bound + 1 - 2)).find?
      fun x => decide (x.Coprime a) && !products.contains (x*a)).getD bound
    (b :: terms, (b*a) :: products)


/-- The externally visible index starts at one. -/
def term (n : ℕ) := ((state n).1.headD 0)

theorem main :
    (∀ n : ℕ, 0 < n → 0 < term n) ∧
    (∀ n m : ℕ, 0 < n → 0 < m → term n = term m → n = m) ∧
    (∀ x : ℕ, 0 < x → ∃ n, 0 < n ∧ term n = x) := by
  sorry

end OMA.S_oeis_a354749
