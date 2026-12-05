import OMAStatements.S_mo_359679
import Mathlib

/-!
In `𝔽_p[x^{1/p^∞}]/(x^{p-1})` the element `r = x^{(p-1)/p}` is nonzero (every multiple of
`x^{p-1}` has support in exponents `≥ p - 1 > (p-1)/p`), but `r^p = x^{p-1} = 0 = 0^p`.
-/

open OMA.S_mo_359679

theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  intro p hp
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  let a := rootMonomial p 1 ^ (p - 1)
  let b := rootMonomial p 0 ^ (p - 1)
  have hroot : rootMonomial p 1 ^ p = rootMonomial p 0 := by
    unfold rootMonomial
    rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_nsmul]
    have : (p : ℚ≥0) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [rootExponent, nsmul_eq_mul]
  have hpow : a ^ p = b := by
    simp only [a, b]
    rw [← pow_mul, mul_comm, pow_mul, hroot]
  have hne : a ∉ quotientIdeal p := by
    intro hmem
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hmem
    have hb : rootMonomial p 0 ^ (p - 1) = AddMonoidAlgebra.single ((p - 1) • rootExponent p 0) 1 := by
      simp only [rootMonomial, AddMonoidAlgebra.single_pow, one_pow]
    have ha : a = AddMonoidAlgebra.single ((p - 1) • rootExponent p 1) 1 := by
      simp only [a, rootMonomial, AddMonoidAlgebra.single_pow, one_pow]
    have := congrArg (fun f : RootPolynomialRing p => f.coeff ((p - 1) • rootExponent p 1)) hg
    rw [hb, ha, AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne] at this
    · simp at this
    · intro d hd
      have := congrArg (fun z : exponents p => ((z : ℚ≥0) : ℚ)) hd
      simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, rootExponent, pow_one,
        pow_zero, nsmul_eq_mul] at this
      push_cast at this
      have hd0 : (0 : ℚ) ≤ ((d : ℚ≥0) : ℚ) := by positivity
      have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
      have hc : (1 : ℚ) ≤ (((p : ℚ≥0) - 1 : ℚ≥0) : ℚ) := by
        rw [NNRat.coe_sub (by exact_mod_cast (by omega : 1 ≤ p))]
        push_cast
        linarith
      set c : ℚ := (((p : ℚ≥0) - 1 : ℚ≥0) : ℚ)
      have hlt : c * (1 / (p : ℚ)) < c := by
        rw [mul_one_div, div_lt_iff₀ (by linarith)]
        nlinarith
      simp only [div_one, mul_one] at this
      linarith
  intro hinj
  have h0 : (Ideal.Quotient.mk (quotientIdeal p) a) ^ p = 0 ^ p := by
    rw [← map_pow, hpow, zero_pow hp.ne_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have := hinj h0
  rw [Ideal.Quotient.eq_zero_iff_mem] at this
  exact hne this
