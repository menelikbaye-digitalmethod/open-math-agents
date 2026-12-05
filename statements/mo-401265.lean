import Mathlib

/-! Source: https://mathoverflow.net/questions/401265 -/

namespace OMA.S_mo_401265

open scoped LaurentSeries

/-- Adjoining a p-th root of the Laurent parameter gives an algebraic
extension on which the first Hasse derivative has no derivation extension,
so the system of Hasse derivatives cannot extend continuously. -/
theorem main : ∀ (k : Type) [Field k] [Finite k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p],
    let K := k⸨X⸩
    let x : K := HahnSeries.single 1 1
    ∃ a : AlgebraicClosure K,
      a ^ p = algebraMap K (AlgebraicClosure K) x ∧
      let L := IntermediateField.adjoin K {a}
      ¬ ∃ D : Derivation ℤ L L, ∀ f : K,
        D (algebraMap K L f) = algebraMap K L (LaurentSeries.hasseDeriv k 1 f) := by sorry

end OMA.S_mo_401265
