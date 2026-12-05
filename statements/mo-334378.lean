import Mathlib

/-!
# Nonzero real matrices with diagonal Gram matrix
Source: https://mathoverflow.net/questions/334378 .

A square matrix is given by its columns. The polar radius is the sum of
column lengths. Its normalized link is the quotient of the orthogonal group
(times the simplex of column lengths) by forgetting the frame vectors in
the zero-length positions. This identifies how all rank strata attach.
-/
namespace OMA.S_mo_334378
open Set Topology
open scoped InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Cols (n : ℕ) := Fin n → E n
def orth {n} (x : Cols n) : Prop := Pairwise fun i j => inner ℝ (x i) (x j) = 0
noncomputable def radius {n} (x : Cols n) : ℝ := ∑ i, ‖x i‖
abbrev X (n : ℕ) := {x : Cols n // orth x ∧ x ≠ 0}
abbrev Link (n : ℕ) := {x : Cols n // orth x ∧ radius x = 1}
abbrev Frame (n : ℕ) := {u : Fin n → Metric.sphere (0 : E n) 1 //
  orth (fun i => (u i : E n))}
abbrev Delta (n : ℕ) := stdSimplex ℝ (Fin n)
noncomputable def weighted {n} (z : Frame n × Delta n) : Cols n :=
  fun i => z.2.val i • (z.1.val i : E n)

theorem main : ∀ n,
    (∃ h : X n ≃ₜ (Link n × Ioi (0:ℝ)), ∀ x, (h x).2.val = radius x.val) ∧
    ∃ q : Frame n × Delta n → Link n, IsQuotientMap q ∧
      (∀ z, (q z).val = weighted z) ∧
      (∀ a b, q a = q b ↔ a.2 = b.2 ∧
        ∀ i, a.2.val i ≠ 0 → a.1.val i = b.1.val i) := by
  sorry
end OMA.S_mo_334378
