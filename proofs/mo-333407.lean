import OMAStatements.S_mo_333407
import Mathlib
open Polynomial IntermediateField
noncomputable section
abbrev F := ZMod 3
abbrev R := RatFunc F
abbrev L := AlgebraicClosure R
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333407.main) := by
  classical
  intro h
  let x : L := algebraMap R L RatFunc.X
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^5 - x) (by decide : 0 < 2)
  let K := IntermediateField.adjoin F ({x,y} : Set L)
  let a : K := ⟨x, subset_adjoin F _ (by simp)⟩
  let b : K := ⟨y, subset_adjoin F _ (by simp)⟩
  have hab : b^2 = a^5 - a := by
    apply Subtype.ext
    change y^2 = x^5 - x
    exact hy
  have hK : K.FG := IntermediateField.fg_adjoin_of_finite (by simp : ({x,y} : Set L).Finite)
  have fg : (⊤ : IntermediateField F K).FG := fg_top_iff.mpr (essFiniteType_iff.mpr hK)
  haveI := h K fg
  let f (n : ℕ) : {q : K × K // q.2 ^ 2 = q.1 ^ 5 - q.1} :=
    ⟨(a^(3^n), b^(3^n)), by
      have hh := congrArg (iterateFrobenius K 3 n) hab
      simpa only [map_pow, map_sub, iterateFrobenius_def] using hh⟩
  have inj : Function.Injective f := by
    intro m n e
    have eq := congrArg (fun q : {q : K × K // q.2 ^ 2 = q.1 ^ 5 - q.1} => (q.val.1 : L)) e
    change x^(3^m) = x^(3^n) at eq
    change (algebraMap R L RatFunc.X)^(3^m) = (algebraMap R L RatFunc.X)^(3^n) at eq
    rw [← map_pow, ← map_pow] at eq
    have eq' := (algebraMap R L).injective eq
    change (algebraMap (Polynomial F) R X) ^ _ = (algebraMap (Polynomial F) R X) ^ _ at eq'
    rw [← map_pow, ← map_pow] at eq'
    have eq'' := RatFunc.algebraMap_injective F eq'
    have hn := congrArg natDegree eq''
    simp at hn
    exact hn
  exact (Finite.of_injective f inj).false
