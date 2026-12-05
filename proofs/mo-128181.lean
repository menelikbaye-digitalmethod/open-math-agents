import OMAStatements.S_mo_128181
import Mathlib

/-!
Over ℚ[X], the power series form a complete module. Modulo the submodule of
polynomials, the geometric series gives a nonzero class fixed by X. The class
belongs to every power of the ideal (X), so the quotient is not separated.
-/

open PowerSeries

private abbrev R := Polynomial ℚ
private abbrev S := PowerSeries ℚ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128181.main) := by
  intro claim
  let I : Ideal R := Ideal.span {Polynomial.X}
  let K : Submodule R S := (Algebra.linearMap R S).range
  have complete : IsAdicComplete I S := by
    apply (IsAdicComplete.map_algebraMap_iff (S := S) I S).mp
    have eq : I.map (algebraMap R S) = Ideal.span {(X : S)} := by
      simp only [I,Ideal.map_span,Set.image_singleton]
      change Ideal.span {((Polynomial.X : R) : S)} = _
      rw [Polynomial.coe_X]
    rw [eq]
    exact PowerSeries.instIsAdicCompleteSpanSingletonSetX
  have separated := claim R I S (S ⧸ K) K.mkQ K.mkQ_surjective complete
  let s : S := mk (fun _ => 1)
  have geom : s = (Polynomial.X : R) • s + 1 := by
    rw [Algebra.smul_def]
    change s = ((Polynomial.X : R) : S) * s + 1
    rw [Polynomial.coe_X]
    ext n
    cases n <;> simp [s,coeff_succ_X_mul]
  have one : K.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero K).mpr ⟨1,by simp⟩
  have fixed : K.mkQ s = (Polynomial.X : R) • K.mkQ s := by
    calc
      K.mkQ s = K.mkQ ((Polynomial.X : R) • s + 1) := congrArg K.mkQ geom
      _ = _ := by rw [map_add,map_smul,one,add_zero]
  have allPowers (n : ℕ) : (Polynomial.X : R)^n • K.mkQ s = K.mkQ s := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,ih,← fixed]
  have vanishes : K.mkQ s = 0 := by
    apply separated.haus'
    intro n
    apply SModEq.zero.mpr
    rw [← allPowers n]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) Submodule.mem_top
  obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero K).mp vanishes
  have h := congrArg (coeff (p.natDegree+1)) hp
  change coeff (p.natDegree+1) (p : PowerSeries ℚ) = coeff (p.natDegree+1) s at h
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h
  simp [s] at h
