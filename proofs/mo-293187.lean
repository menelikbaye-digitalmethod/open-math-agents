import OMAStatements.S_mo_293187
import Mathlib

namespace Mo293187P

open MvPolynomial OMA.S_mo_293187

abbrev A1 := MvPolynomial (Fin 1) ℂ

lemma smul_apply (p : A1) (φ : Dual 1) (r : A1) : (p • φ) r = φ (p * r) := rfl

lemma fact_one (α : Fin 1 →₀ ℕ) : fact α = ((α 0).factorial : ℂ) := by
  simp [fact]

lemma fact_ne (α : Fin 1 →₀ ℕ) : fact α ≠ 0 := by
  rw [fact_one]
  exact_mod_cast Nat.factorial_ne_zero _

lemma coeff_toSeries (φ : Dual 1) (α : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff α (toSeries φ) = φ (monomial α 1) / fact α := rfl

lemma coeff_exp (y : Fin 1 → ℂ) (α : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff α (expSeries y) = y 0 ^ α 0 / fact α := by
  show (∏ i, y i ^ α i) / fact α = _
  simp

lemma fact_succ (α : Fin 1 →₀ ℕ) :
    fact (α + Finsupp.single 0 1) = ((α 0 : ℂ) + 1) * fact α := by
  rw [fact_one, fact_one]
  simp [Nat.factorial_succ]

lemma toSeries_X (φ : Dual 1) :
    toSeries ((X 0 : A1) • φ) = MvPowerSeries.pderiv ℂ 0 (toSeries φ) := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_toSeries, coeff_toSeries, smul_apply,
    show (X 0 : A1) * monomial α 1 = monomial (α + Finsupp.single 0 1) 1 by
      rw [X, monomial_mul, add_comm, one_mul], fact_succ]
  have := fact_ne α
  have h2 : (α 0 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α 0)
  field_simp

lemma toSeries_C (c : ℂ) (φ : Dual 1) :
    toSeries ((C c : A1) • φ) = MvPowerSeries.C c * toSeries φ := by
  ext α
  rw [MvPowerSeries.coeff_C_mul, coeff_toSeries, coeff_toSeries, smul_apply, C_mul',
    map_smul, smul_eq_mul, mul_div_assoc]

lemma toSeries_sub (φ ψ : Dual 1) : toSeries (φ - ψ) = toSeries φ - toSeries ψ := by
  ext α
  rw [map_sub, coeff_toSeries, coeff_toSeries, coeff_toSeries, LinearMap.sub_apply, sub_div]

lemma toSeries_zero : toSeries (0 : Dual 1) = 0 := by
  ext α
  rw [coeff_toSeries, map_zero, LinearMap.zero_apply, zero_div]

lemma eq_zero_of_toSeries (φ : Dual 1) (h : toSeries φ = 0) : φ = 0 := by
  have hm : ∀ α, φ (monomial α 1) = 0 := by
    intro α
    have := congrArg (MvPowerSeries.coeff α) h
    rw [coeff_toSeries, map_zero, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 (fact_ne α)
  refine LinearMap.ext fun r => ?_
  induction r using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [show monomial α a = a • monomial α (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, hm, smul_zero, LinearMap.zero_apply]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp

/-- The operator `d/dx - y` on power series. -/
noncomputable def T (y : ℂ) (f : MvPowerSeries (Fin 1) ℂ) : MvPowerSeries (Fin 1) ℂ :=
  MvPowerSeries.pderiv ℂ 0 f - MvPowerSeries.C y * f

lemma toSeries_T (y : ℂ) (φ : Dual 1) : toSeries ((X 0 - C y : A1) • φ) = T y (toSeries φ) := by
  rw [sub_smul, toSeries_sub, toSeries_X, toSeries_C, T]

lemma toSeries_pow (y : ℂ) (N : ℕ) (φ : Dual 1) :
    toSeries ((X 0 - C y : A1) ^ N • φ) = (T y)^[N] (toSeries φ) := by
  induction N with
  | zero => rw [pow_zero, one_smul, Function.iterate_zero_apply]
  | succ N ih => rw [pow_succ', mul_smul, toSeries_T, ih, Function.iterate_succ_apply']

lemma pderiv_exp (y : Fin 1 → ℂ) :
    MvPowerSeries.pderiv ℂ 0 (expSeries y) = MvPowerSeries.C (y 0) * expSeries y := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul, coeff_exp, coeff_exp, fact_succ]
  have := fact_ne α
  have h2 : (α 0 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α 0)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  field_simp
  ring

lemma T_mul_exp (y : Fin 1 → ℂ) (f : MvPowerSeries (Fin 1) ℂ) :
    T (y 0) (f * expSeries y) = MvPowerSeries.pderiv ℂ 0 f * expSeries y := by
  rw [T, Derivation.leibniz, pderiv_exp, smul_eq_mul, smul_eq_mul]
  ring

lemma iterT (y : Fin 1 → ℂ) (N : ℕ) (f : MvPowerSeries (Fin 1) ℂ) :
    (T (y 0))^[N] (f * expSeries y) = (MvPowerSeries.pderiv ℂ 0)^[N] f * expSeries y := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ih, T_mul_exp, Function.iterate_succ_apply']

lemma iter_add (k : ℕ) (a b : MvPowerSeries (Fin 1) ℂ) :
    (MvPowerSeries.pderiv ℂ 0)^[k] (a + b) =
      (MvPowerSeries.pderiv ℂ 0)^[k] a + (MvPowerSeries.pderiv ℂ 0)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma iter_zero (k : ℕ) : (MvPowerSeries.pderiv ℂ 0)^[k] (0 : MvPowerSeries (Fin 1) ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma deriv_kill (N : ℕ) : ∀ f : MvPowerSeries (Fin 1) ℂ,
    (MvPowerSeries.pderiv ℂ 0)^[N] f = 0 →
      (MvPowerSeries.pderiv ℂ 0)^[N + 1] (f * MvPowerSeries.X 0) = 0 := by
  induction N with
  | zero =>
    intro f hf
    rw [Function.iterate_zero_apply] at hf
    rw [hf, zero_mul, iter_zero]
  | succ N ih =>
    intro f hf
    rw [Function.iterate_succ_apply, Derivation.leibniz, MvPowerSeries.pderiv_X_self,
      smul_eq_mul, smul_eq_mul, mul_one, iter_add, hf, zero_add, mul_comm]
    exact ih _ (by rw [← Function.iterate_succ_apply]; exact hf)

lemma poly_kill (p : A1) :
    ∃ N, (MvPowerSeries.pderiv ℂ 0)^[N] (p : MvPowerSeries (Fin 1) ℂ) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨1, by rw [Function.iterate_one, coe_C, MvPowerSeries.pderiv_C]⟩
  | add p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨K, hK⟩ := hq
    refine ⟨N + K, ?_⟩
    have e1 : (MvPowerSeries.pderiv ℂ 0)^[N + K] (p : MvPowerSeries (Fin 1) ℂ) = 0 := by
      rw [add_comm, Function.iterate_add_apply, hN, iter_zero]
    have e2 : (MvPowerSeries.pderiv ℂ 0)^[N + K] (q : MvPowerSeries (Fin 1) ℂ) = 0 := by
      rw [Function.iterate_add_apply, hK, iter_zero]
    rw [coe_add, iter_add, e1, e2, add_zero]
  | mul_X p i hp =>
    obtain ⟨N, hN⟩ := hp
    rw [Fin.fin_one_eq_zero i]
    exact ⟨N + 1, by rw [coe_mul, coe_X]; exact deriv_kill N _ hN⟩

lemma X_sub_C_ne (c : ℂ) : (X 0 - C c : A1) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => c + 1)) h
  simp at this

lemma gen_torsion (y : Fin 1 → ℂ) (φ : Dual 1)
    (h : ∃ p : A1, toSeries φ = (p : MvPowerSeries (Fin 1) ℂ) * expSeries y) :
    ∃ N : ℕ, (X 0 - C (y 0) : A1) ^ N • φ = 0 := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨N, hN⟩ := poly_kill p
  refine ⟨N, eq_zero_of_toSeries _ ?_⟩
  rw [toSeries_pow, hp, iterT, hN, zero_mul]

lemma span_torsion (y : Fin 1 → ℂ) (x : Dual 1) (hx : x ∈ M 1 y) :
    ∃ q : A1, q ≠ 0 ∧ q • x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨N, hN⟩ := gen_torsion y x h
    exact ⟨_, pow_ne_zero N (X_sub_C_ne (y 0)), hN⟩
  | zero => exact ⟨1, one_ne_zero, smul_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨q1, h1, e1⟩ := ha
    obtain ⟨q2, h2, e2⟩ := hb
    refine ⟨q1 * q2, mul_ne_zero h1 h2, ?_⟩
    rw [smul_add, show (q1 * q2) • a = q2 • (q1 • a) by rw [mul_comm, mul_smul], mul_smul, e1, e2,
      smul_zero, smul_zero, add_zero]
  | smul r a _ ha =>
    obtain ⟨q, hq, e⟩ := ha
    refine ⟨q, hq, ?_⟩
    rw [← mul_smul, mul_comm, mul_smul, e, smul_zero]

lemma ds_torsion (z : DirectSum (Fin 1 → ℂ) (fun y => ↥(M 1 y))) :
    ∃ q : A1, q ≠ 0 ∧ q • z = 0 := by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨1, one_ne_zero, smul_zero _⟩
  | of y x =>
    obtain ⟨q, hq, e⟩ := span_torsion y x x.2
    refine ⟨q, hq, ?_⟩
    rw [← DirectSum.lof_eq_of A1, ← map_smul, show q • x = 0 from Subtype.ext e, map_zero]
  | add a b ha hb =>
    obtain ⟨q1, h1, e1⟩ := ha
    obtain ⟨q2, h2, e2⟩ := hb
    refine ⟨q1 * q2, mul_ne_zero h1 h2, ?_⟩
    rw [smul_add, show (q1 * q2) • a = q2 • (q1 • a) by rw [mul_comm, mul_smul], mul_smul, e1, e2,
      smul_zero, smul_zero, add_zero]

open Classical in
/-- The indicator of the perfect squares. -/
noncomputable def g (k : ℕ) : ℂ := if ∃ s : ℕ, s * s = k then 1 else 0

/-- The functional sending `x^k` to `g k`. -/
noncomputable def φ0 : Dual 1 :=
  (MvPolynomial.basisMonomials (Fin 1) ℂ).constr ℂ (fun α => g (α 0))

lemma φ0_monomial (α : Fin 1 →₀ ℕ) (c : ℂ) : φ0 (monomial α c) = c * g (α 0) := by
  rw [show monomial α c = c • monomial α (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul]
  congr 1
  have := (MvPolynomial.basisMonomials (Fin 1) ℂ).constr_basis ℂ (fun α => g (α 0)) α
  rw [coe_basisMonomials] at this
  exact this

lemma φ0_mul (q : A1) (k : ℕ) :
    φ0 (q * monomial (Finsupp.single 0 k) 1) =
      ∑ α ∈ q.support, coeff α q * g (α 0 + k) := by
  conv_lhs => rw [q.as_sum]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [monomial_mul, mul_one, φ0_monomial]
  simp

lemma φ0_not_torsion (q : A1) (hq : q ≠ 0) : q • φ0 ≠ 0 := by
  intro h
  have hne : q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hq
  obtain ⟨a, ha, had⟩ := Finset.exists_mem_eq_sup q.support hne (fun α => α 0)
  set d := q.support.sup (fun α => α 0) with hd
  have := congrArg (fun ψ : Dual 1 => ψ (monomial (Finsupp.single 0 (d * d + d + 1)) 1)) h
  simp only [smul_apply, φ0_mul, LinearMap.zero_apply] at this
  rw [Finset.sum_eq_single a] at this
  · have hg : g (a 0 + (d * d + d + 1)) = 1 := by
      rw [g, if_pos ⟨d + 1, by rw [← had]; ring⟩]
    rw [hg, mul_one] at this
    exact (mem_support_iff.mp ha) this
  · intro b hb hba
    have hle : b 0 ≤ d := Finset.le_sup (f := fun α : Fin 1 →₀ ℕ => α 0) hb
    have hlt : b 0 < d := by
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact h1
      · exfalso
        exact hba (Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i, h1, had])
    have hg : g (b 0 + (d * d + d + 1)) = 0 := by
      rw [g, if_neg]
      rintro ⟨s, hs⟩
      rcases le_or_gt s d with h1 | h1
      · have : s * s ≤ d * d := Nat.mul_le_mul h1 h1
        omega
      · have : (d + 1) * (d + 1) ≤ s * s := Nat.mul_le_mul h1 h1
        nlinarith
    rw [hg, mul_zero]
  · intro h'
    exact absurd ha h'

end Mo293187P

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293187.main) := by
  intro h
  obtain ⟨f⟩ := h 1 le_rfl
  obtain ⟨q, hq, hz⟩ := Mo293187P.ds_torsion (f Mo293187P.φ0)
  apply Mo293187P.φ0_not_torsion q hq
  apply f.injective
  rw [map_smul, hz, map_zero]
