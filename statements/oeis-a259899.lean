import Mathlib

/-!
# A259899: A formula for the modal height of Dyck paths

Sources: https://oeis.org/A259899, https://oeis.org/A080936, and
https://oeis.org/A265179 (the exact definition of the slope constant).
-/

namespace OMA.S_oeis_a259899

/-- A path is represented by its heights at times `0, ..., 2*n`. -/
def dyckHeightCount (n height : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun path : Fin (2 * n + 1) → Fin (n + 1) =>
    (path 0).val = 0 ∧
    (path (Fin.last (2 * n))).val = 0 ∧
    (∀ i : Fin (2 * n),
      (path i.castSucc).val + 1 = (path i.succ).val ∨
      (path i.succ).val + 1 = (path i.castSucc).val) ∧
    (∀ i, (path i).val ≤ height) ∧ (∃ i, (path i).val = height))).card

/-- The least height attaining the largest count, over heights `1` to `n`. -/
noncomputable def modalHeight (n : ℕ) : ℕ :=
  sInf {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h}

/-- The function on positive reals whose maximum defines A265179. -/
noncomputable def heightDensity (x : ℝ) : ℝ :=
  x * ∑' j : ℕ,
    let a := (j : ℝ) + 1
    a ^ 2 * (2 * a ^ 2 * x ^ 2 - 3) * Real.exp (-(a ^ 2 * x ^ 2))

/-- The exact candidate slope is the square of the positive maximizer in
A265179. The source conjectures existence of the remaining constants. -/
theorem main :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  sorry

end OMA.S_oeis_a259899
