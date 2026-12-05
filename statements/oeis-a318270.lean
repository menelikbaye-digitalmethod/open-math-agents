import Mathlib

/-!
# OEIS A318270: pair configurations on the ladder graph with all but 5 pairs joined by an edge

Source: https://oeis.org/A318270
Credit: Sudharsan Rajendiran

A318270(n) is the number of configurations of `n` indistinguishable pairs placed on the vertices of
the ladder graph `P_2 X P_n` such that all but 5 such pairs are joined by an edge. The OEIS entry
gives the g.f.
`x^2 (6x^13 + 20x^12 + 228x^11 + 888x^10 + 3012x^9 + 6612x^8 + 10020x^7 + 9636x^6 + 5502x^5 + 1620x^4 + 186x^3) / ((1 - x)^5 (1 - x - x^2)^6)`
(conjectured; the entry notes that the conjecture is true, see A318268). We state it as an identity
of formal power series over `ℚ` with the denominator multiplied across. The offset is 0, and
`a(0) = ... = a(4) = 0`.

Conventions: the vertices of the ladder are `Fin 2 × Fin n`; `(a, i)` and `(b, j)` are adjacent iff
they are in the same row and `i`, `j` differ by one, or in the same column and `a ≠ b`. A
configuration of `n` indistinguishable pairs covering all `2n` vertices is a fixed-point-free
involution `σ` of the vertex set (the pairs are `{v, σ v}`). Each pair joined by an edge contributes
two vertices `v` with `v` adjacent to `σ v`, so all but 5 pairs are edges iff the number `e` of such
vertices satisfies `e + 10 = 2n` (which forces `n ≥ 5`).
-/

namespace OMA.S_oeis_a318270

/-- Adjacency in the ladder graph `P_2 X P_n` on `Fin 2 × Fin n`. -/
def ladderAdj {n : ℕ} (u v : Fin 2 × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨ (u.2 = v.2 ∧ u.1 ≠ v.1)

instance {n : ℕ} (u v : Fin 2 × Fin n) : Decidable (ladderAdj u v) := by
  unfold ladderAdj; infer_instance

/-- A318270(n): the number of partitions of the vertices of the ladder `P_2 X P_n` into `n`
unordered pairs (fixed-point-free involutions) in which all but 5 pairs are edges. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin 2 × Fin n))).filter
    (fun σ => (∀ v, σ (σ v) = v ∧ σ v ≠ v) ∧
      (Finset.univ.filter (fun v => ladderAdj v (σ v))).card + 10 = 2 * n)).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) ^ 5 * (1 - X - X ^ 2) ^ 6) =
      X ^ 2 * (6 * X ^ 13 + 20 * X ^ 12 + 228 * X ^ 11 + 888 * X ^ 10 + 3012 * X ^ 9 +
        6612 * X ^ 8 + 10020 * X ^ 7 + 9636 * X ^ 6 + 5502 * X ^ 5 + 1620 * X ^ 4 + 186 * X ^ 3) := by
  sorry

end OMA.S_oeis_a318270
