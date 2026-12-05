import OMAReductions.R_OeisA160324_conjecture4_R1

-- Reduction OeisA160324.conjecture4.R1.H2.R1 of step OeisA160324.conjecture4.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- For each fixed q the covering statement is a finite check (all quantifiers are over `Fin`).
-- Checked by exhaustive search for every q ≤ 60 (all d < 3q, t < d, x, y, z ≤ q + 1): it holds.
-- Split: H1 = the finite levels q ≤ 60 (a bounded computation), H2 = the levels q > 60.

namespace OMA.R_OeisA160324_conjecture4_R1_H2_R1

open OeisA160324

/-- The levels `q ≤ 60`. -/
def H1 : Prop := ∀ q : ℕ, q ≤ 60 → ∀ d : Fin (3*q), 3 ≤ d.val → ∀ t : Fin d.val,
  ∃ x y z : Fin (q + 2),
    let s := polygonalNumber (d.val+2) x.val + polygonalNumber (d.val+3) y.val +
      polygonalNumber (d.val+4) z.val
    s ≤ d.val*q+t.val ∧ d.val*q+t.val ≤ s+(d.val-2)

/-- The levels `q > 60`. -/
def H2 : Prop := ∀ q : ℕ, 60 < q → ∀ d : Fin (3*q), 3 ≤ d.val → ∀ t : Fin d.val,
  ∃ x y z : Fin (q + 2),
    let s := polygonalNumber (d.val+2) x.val + polygonalNumber (d.val+3) y.val +
      polygonalNumber (d.val+4) z.val
    s ≤ d.val*q+t.val ∧ d.val*q+t.val ≤ s+(d.val-2)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture4_R1.H2 := by
  intro h1 h2 q
  by_cases hq : q ≤ 60
  · exact h1 q hq
  · exact h2 q (by omega)

end OMA.R_OeisA160324_conjecture4_R1_H2_R1
