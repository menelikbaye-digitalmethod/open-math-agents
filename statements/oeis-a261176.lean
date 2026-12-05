import Mathlib

/-!
# OEIS A261176: minimal Delacorte number of an n X n arrangement

Source: https://oeis.org/A261176
Credit: @max-otc

Claim: the minimum over all arrangements of 1..n^2 in an n X n matrix of
(1/2) * sum over all (i,j),(k,l) of gcd(b(i,j),b(k,l)) * ((i-k)^2+(j-l)^2)
equals the listed data term, for every n from 1 to 23 (offset 1).
Terms beyond a(5) are conjectural per the site; the statement is the conjunction of all 23 listed values.
Not stated here: the upper bounds for a(24)..a(27), which are only inequalities.
-/

namespace OMA.S_oeis_a261176

/-- Half the sum over ordered pairs of cells of gcd of entries times squared distance. -/
def cost (n : ℕ) (f : Fin n × Fin n → ℕ) : ℕ :=
  (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
    Nat.gcd (f p) (f q) *
      ((Int.natAbs (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))) ^ 2 +
       (Int.natAbs (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))) ^ 2)) / 2

/-- Minimum cost over arrangements (injective maps into 1..n^2, hence bijections). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {c | ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ c = cost n f}

/-- The listed data terms a(1)..a(23). -/
def data : List ℕ :=
  [0, 9, 126, 802, 3158, 10040, 25464, 58837, 123422, 238203, 429467, 733923,
   1200319, 1912928, 2945116, 4369570, 6338678, 9053512, 12622814, 17359779,
   23503546, 31347788, 41161317]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 23 → a n = data.getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a261176
