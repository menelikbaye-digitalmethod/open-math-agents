import Mathlib

/-! # Scale vector in scaled pivoting (numerical methods)
Source: https://mathoverflow.net/questions/208308 -/

namespace OMA.S_mo_208308

noncomputable def rowScale {C : Type*} [Fintype C] [Nonempty C] (r : C → ℝ) : ℝ :=
  (Finset.univ.image fun j => |r j|).max' (Finset.univ_nonempty.image _)

noncomputable def divideRows {R C : Type*} (A : R → C → ℝ) (s : R → ℝ) : R → C → ℝ :=
  fun i j => A i j / s i

/-- Original row labels are retained: scales travel with rows during permutations. -/
noncomputable def eliminate {R C : Type*} [DecidableEq R]
    (A : R → C → ℝ) (U : Finset R) (k : C) (p : R) : R → C → ℝ :=
  fun i j => if i ∈ U ∧ i ≠ p then A i j - (A i k / A p k) * A p j else A i j

/-- Valid elimination traces, recording active row sets, columns, and pivots.
All maximizers are allowed, so equality of traces preserves any common tie-breaking rule. -/
noncomputable def follows {R C : Type*} [DecidableEq R]
    (s : R → ℝ) (A : R → C → ℝ) : List (Finset R × C × R) → (R → C → ℝ) → Prop
  | [], B => B = A
  | (U,k,p) :: rest, B => p ∈ U ∧ A p k ≠ 0 ∧
      (∀ i ∈ U, |A i k| / s i ≤ |A p k| / s p) ∧
      follows s (eliminate A U k p) rest B

 theorem main :
    (∀ {C : Type} [Fintype C] [Nonempty C] (r : C → ℝ) (a : ℝ), a ≠ 0 →
      rowScale (fun j => a * r j) = |a| * rowScale r ∧
      ∀ j, |a * r j| / rowScale (fun j => a * r j) = |r j| / rowScale r) ∧
    (∀ {R C : Type} [DecidableEq R] [Fintype C] [Nonempty C] (A : R → C → ℝ),
      (∀ i, ∃ j, A i j ≠ 0) →
      let s := fun i => rowScale (A i)
      ∀ (steps : List (Finset R × C × R)) (B : R → C → ℝ),
        follows s A steps B ↔ follows (fun _ => 1) (divideRows A s) steps (divideRows B s)) := by
  sorry

end OMA.S_mo_208308
