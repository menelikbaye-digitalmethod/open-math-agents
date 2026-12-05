import OMAStatements.S_mo_503819
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

namespace OMA.S_mo_503819

open Polynomial
open scoped BigOperators

private instance : Infinite ℚ :=
  Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

private def flowTerm (z w v : Arc L) : ℕ → Arc L
  | 0 => w
  | k + 1 => ((k + 1 : ℚ)⁻¹) •
      (arcBracket z (flowTerm z w v k) + if k = 0 then v else 0)

private theorem flowTerm_rec (z w v : Arc L) (k n : ℕ) :
    (k + 1 : ℚ) • flowTerm z w v (k+1) n =
      arcBracket z (flowTerm z w v k) n + (if k = 0 then v else 0) n := by
  simp only [flowTerm, Pi.smul_apply, Pi.add_apply, smul_smul]
  have hk : (k + 1 : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hk, one_smul]

private theorem flowTerm_zero (z w v : Arc L) (k n : ℕ) (h : n + 1 < k) :
    flowTerm z w v k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hk : k ≠ 0 := by omega
    simp only [flowTerm, if_neg hk, add_zero, Pi.smul_apply]
    suffices arcBracket z (flowTerm z w v k) n = 0 by rw [this, smul_zero]
    cases n with
    | zero => rfl
    | succ n =>
      apply Finset.sum_eq_zero
      intro p hp
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih p.2 (by omega), lie_zero]

private def functional (f : L →ₗ[ℚ] ℚ) (z : L) : L →ₗ[ℚ] ℚ where
  toFun w := f ⁅z, w⁆
  map_add' a b := by simp [lie_add]
  map_smul' s a := by simp [lie_smul]

private theorem coeff_one_shift (p : ℚ[X]) (s : ℚ) :
    (p.comp (X + C s)).coeff 1 = p.derivative.eval s := by
  calc
    _ = (p.comp (X + C s)).derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    _ = p.derivative.eval s := by simp [derivative_comp, eval_comp]

/-- Solve the scalar-parameter equation `F' = v + [z,F]` in formal arcs. -/
private theorem flow_eq (z w v : Arc L) (F : ℚ → Arc L) (h0 : F 0 = w)
    (h : ∀ (n : ℕ) (f : L →ₗ[ℚ] ℚ), ∃ p : ℚ[X],
      (∀ s, p.eval s = f (F s n)) ∧
      (∀ s, p.derivative.eval s = f (v n + arcBracket z (F s) n))) :
    ∀ s n, F s n = ∑ k ∈ Finset.range (n + 2), (s ^ k) • flowTerm z w v k n := by
  classical
  choose p hp hd using h
  have he (n) (f : L →ₗ[ℚ] ℚ) :
      (p n f).derivative = C (f (v n)) +
        match n with
        | 0 => 0
        | n+1 => ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, p a.2 (functional f (z a.1)) := by
    apply Polynomial.funext
    intro s
    cases n <;>
      simp [hd, hp, arcBracket, functional, map_sum, Polynomial.eval_finsetSum]
  have hc (k n : ℕ) (f : L →ₗ[ℚ] ℚ) :
      (p n f).coeff k = f (flowTerm z w v k n) := by
    induction k generalizing n f with
    | zero => simpa [coeff_zero_eq_eval_zero, flowTerm, h0] using hp n f 0
    | succ k ih =>
      have heq := congrArg (fun q : ℚ[X] => q.coeff k) (he n f)
      have hs := congrArg f (flowTerm_rec z w v k n)
      simp only [map_smul, smul_eq_mul, map_add] at hs
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hk
      rw [← coeff_derivative, heq]
      rw [mul_comm, hs]
      cases n with
      | zero =>
        simp [arcBracket, coeff_C]
        split <;> simp_all
      | succ n =>
        simp only [coeff_add, finsetSum_coeff, ih, arcBracket, map_sum, coeff_C]
        rw [add_comm]
        congr 1
        split <;> simp_all
  intro s n
  apply Module.eval_apply_injective ℚ
  ext f
  change f (F s n) = f (∑ k ∈ Finset.range (n + 2), (s ^ k) • flowTerm z w v k n)
  have heq : p n f =
      ∑ k ∈ Finset.range (n + 2), monomial k (f (flowTerm z w v k n)) := by
    ext k
    rw [hc, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split
    · rfl
    · rw [flowTerm_zero z w v k n (by omega), map_zero]
  rw [← hp, heq]
  simp [Polynomial.eval_finsetSum, map_sum, mul_comm]

variable {G : Type*} [Group G] (c : ArcCalculus L G)

private theorem adjoint_eq (z w : Arc L) (s : ℚ) (n : ℕ) :
    c.adjoint (c.exp (s • z)) w n =
      ∑ k ∈ Finset.range (n+2), (s ^ k) • flowTerm z w 0 k n := by
  apply flow_eq z w 0 (fun s => c.adjoint (c.exp (s • z)) w)
  · simp [c.exp_zero, c.adjoint_one]
  intro n f
  obtain ⟨p, hp, _⟩ := c.adjoint_scalar_jet z w n f
  refine ⟨p, hp, fun t => ?_⟩
  obtain ⟨q, hq, hq1⟩ := c.adjoint_scalar_jet z (c.adjoint (c.exp (t • z)) w) n f
  have heq : p.comp (X + C t) = q := by
    apply Polynomial.funext
    intro r
    simp [eval_comp, hp, hq, c.exp_add_line, c.adjoint_mul]
  simpa [← coeff_one_shift, heq] using hq1

private theorem velocity_eq (z : Arc L) (s : ℚ) (n : ℕ) :
    c.velocity (c.exp (s • z)) n =
      ∑ k ∈ Finset.range (n+2), (s ^ k) • flowTerm z 0 (euler z) k n := by
  apply flow_eq z 0 (euler z) (fun s => c.velocity (c.exp (s • z)))
  · have h := c.velocity_mul 1 1
    simp only [one_mul, c.adjoint_one] at h
    have hv : c.velocity 1 = 0 := by
      apply add_left_cancel (a := c.velocity 1)
      simpa using h.symm
    simp [c.exp_zero, hv]
  intro n f
  obtain ⟨p, hp, hp1⟩ := c.velocity_scalar_jet z n f
  refine ⟨p, hp, fun t => ?_⟩
  obtain ⟨q, hq, hq1⟩ := c.adjoint_scalar_jet z (c.velocity (c.exp (t • z))) n f
  have heq : p.comp (X + C t) = p + q := by
    apply Polynomial.funext
    intro r
    simp [eval_comp, hp, hq, c.exp_add_line, c.velocity_mul]
  rw [← coeff_one_shift, heq, coeff_add, hp1, hq1, map_add]


private def adjSeries (z w : Arc L) : Arc L :=
  fun n => ∑ k ∈ Finset.range (n+2), flowTerm z w 0 k n

private def velSeries (z : Arc L) : Arc L :=
  fun n => ∑ k ∈ Finset.range (n+2), flowTerm z 0 (euler z) k n

private def forcing (x y : L) : Arc L :=
  velSeries (linearArc x) + adjSeries (linearArc x) (velSeries (linearArc y))

private def correction (z : Arc L) (n : ℕ) : L :=
  ∑ k ∈ Finset.range n, flowTerm z 0 (euler z) (k+2) n

private theorem velSeries_eq (z : Arc L) (n : ℕ) :
    velSeries z n = (n + 1 : ℚ) • z n + correction z n := by
  unfold velSeries correction
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [flowTerm, euler, arcBracket, lie_zero, Finset.sum_const_zero, add_comm]
  cases n <;> rfl

private theorem flowTerm_congr (z w v z' w' v' : Arc L) (k n : ℕ)
    (hz : ∀ i ≤ n, z i = z' i) (hw : ∀ i ≤ n, w i = w' i)
    (hv : ∀ i ≤ n, v i = v' i) : flowTerm z w v k n = flowTerm z' w' v' k n := by
  induction k generalizing n with
  | zero => exact hw n le_rfl
  | succ k ih =>
    simp only [flowTerm, Pi.smul_apply, Pi.add_apply]
    congr 1
    have hif : (if k = 0 then v else 0) n = (if k = 0 then v' else 0) n := by
      split <;> simp [hv]
    rw [hif]
    congr 1
    cases n with
    | zero => rfl
    | succ n =>
      apply Finset.sum_congr rfl
      intro p hp
      have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h₁ : p.1 ≤ n + 1 := by omega
      have h₂ : p.2 ≤ n + 1 := by omega
      rw [hz p.1 h₁, ih p.2
        (fun i hi => hz i (hi.trans h₂))
        (fun i hi => hw i (hi.trans h₂))
        (fun i hi => hv i (hi.trans h₂))]

private theorem correction_congr {z z' : Arc L} {n : ℕ} (h : ∀ i < n, z i = z' i) :
    correction z n = correction z' n := by
  apply Finset.sum_congr rfl
  intro k _
  have step (v : Arc L) :
      flowTerm v 0 (euler v) (k+2) n =
        ((↑(k+1) + 1 : ℚ)⁻¹) • arcBracket v (flowTerm v 0 (euler v) (k+1)) n := by
    rw [flowTerm]
    simp
  rw [step, step]
  congr 1
  cases n with
  | zero => rfl
  | succ n =>
    apply Finset.sum_congr rfl
    intro p hp
    have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h₁ : p.1 < n + 1 := by omega
    have h₂ : p.2 < n + 1 := by omega
    rw [h p.1 h₁, flowTerm_congr z 0 (euler z) z' 0 (euler z') (k+1) p.2
      (fun i hi => h i (hi.trans_lt h₂)) (fun _ _ => rfl)
      (fun i hi => by simp [euler, h i (hi.trans_lt h₂)])]

private def solve (b : Arc L) (n : ℕ) : L :=
  ((n + 1 : ℚ)⁻¹) • (b n - correction (fun i => if _hi : i < n then solve b i else 0) n)
termination_by n

private theorem solve_eq {b z : Arc L} (h : velSeries z = b) : z = solve b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve]
    have hc : correction (fun i => if _hi : i < n then solve b i else 0) n = correction z n := by
      apply correction_congr
      intro i hi
      simp [hi, ih i hi]
    rw [hc, ← h, velSeries_eq, add_sub_cancel_right, smul_smul]
    rw [inv_mul_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0), one_smul]

private theorem log_eq (x y : L) :
    c.exp.symm (c.exp (linearArc x) * c.exp (linearArc y)) = solve (forcing x y) := by
  apply solve_eq
  funext n
  have hv (z : Arc L) : c.velocity (c.exp z) = velSeries z := by
    funext i
    simpa [velSeries] using velocity_eq c z 1 i
  rw [← hv, Equiv.apply_symm_apply, c.velocity_mul, hv, hv]
  simp only [forcing, Pi.add_apply]
  congr 1
  simpa [adjSeries] using adjoint_eq c (linearArc x) (velSeries (linearArc y)) 1 n

variable {K : Type*} [LieRing K] [LieAlgebra ℚ K] (f : K →ₗ⁅ℚ⁆ L)

private theorem map_linearArc (x : K) (n : ℕ) : f (linearArc x n) = linearArc (f x) n := by
  cases n <;> simp [linearArc]

private theorem map_arcBracket (z w : Arc K) (n : ℕ) :
    f (arcBracket z w n) = arcBracket (fun i => f (z i)) (fun i => f (w i)) n := by
  cases n <;> simp [arcBracket, map_sum]

private theorem map_flowTerm (z w v : Arc K) (k n : ℕ) :
    f (flowTerm z w v k n) = flowTerm (fun i => f (z i)) (fun i => f (w i))
      (fun i => f (v i)) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [flowTerm, Pi.smul_apply, Pi.add_apply, map_smul, map_add, map_arcBracket, ih]
    split <;> simp_all

private theorem map_correction (z : Arc K) (n : ℕ) :
    f (correction z n) = correction (fun i => f (z i)) n := by
  unfold correction
  simp [map_sum, map_flowTerm, euler]; rfl

private theorem map_forcing (x y : K) (n : ℕ) :
    f (forcing x y n) = forcing (f x) (f y) n := by
  simp [forcing, adjSeries, velSeries, map_sum, map_flowTerm, map_linearArc, euler]; rfl

private theorem map_solve (b : Arc K) (n : ℕ) :
    f (solve b n) = solve (fun i => f (b i)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve, solve]
    simp only [map_smul, map_sub, map_correction]
    congr 2
    apply correction_congr
    intro i hi
    simp [hi, ih i hi]

omit [LieAlgebra ℚ L] in
private theorem arcBracket_zero_right (z : Arc L) : arcBracket z 0 = 0 := by
  funext n
  cases n <;> simp [arcBracket]

private theorem euler_linearArc (x : L) : euler (linearArc x) = linearArc x := by
  funext n
  cases n <;> simp [euler, linearArc]

omit [LieAlgebra ℚ L] in
private theorem arcBracket_linearArc_self (x : L) :
    arcBracket (linearArc x) (linearArc x) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ _
    cases a <;> cases b <;> simp [linearArc]

private theorem velSeries_linearArc (x : L) : velSeries (linearArc x) = linearArc x := by
  have h (k : ℕ) : flowTerm (linearArc x) 0 (linearArc x) (k + 2) = 0 := by
    induction k with
    | zero =>
      simp [flowTerm, arcBracket_zero_right, arcBracket_linearArc_self]
    | succ k ih =>
      rw [flowTerm, ih]
      simp [arcBracket_zero_right]
  funext n
  rw [velSeries_eq]
  change euler (linearArc x) n + correction (linearArc x) n = linearArc x n
  simp [correction, euler_linearArc, h]

private theorem forcing_zero (x y : L) : forcing x y 0 = x+y := by
  norm_num [forcing, adjSeries, velSeries_linearArc, Finset.sum_range_succ,
    flowTerm, arcBracket, linearArc]

private theorem forcing_one (x y : L) : forcing x y 1 = ⁅x,y⁆ := by
  norm_num [forcing, adjSeries, velSeries_linearArc, Finset.sum_range_succ,
    flowTerm, arcBracket, linearArc]

private theorem forcing_two (x y : L) :
    forcing x y 2 = (1 / 2 : ℚ) • ⁅x,⁅x,y⁆⁆ := by
  norm_num [forcing, adjSeries, velSeries_linearArc, Finset.sum_range_succ,
    flowTerm, arcBracket, Finset.Nat.antidiagonal_succ, linearArc, lie_smul]

private theorem correction_one (z : Arc L) : correction z 1 = 0 := by
  norm_num [correction, flowTerm, euler, arcBracket, Finset.sum_range_succ]

private theorem correction_two (z : Arc L) : correction z 2 = (1 / 2 : ℚ) • ⁅z 0,z 1⁆ := by
  norm_num [correction, flowTerm, euler, arcBracket, Finset.sum_range_succ,
    Finset.Nat.antidiagonal_succ, lie_smul]
  rw [← lie_skew (z 1) (z 0)]
  module

private theorem solve_zero (x y : L) : solve (forcing x y) 0 = x+y := by
  rw [solve, forcing_zero]
  norm_num [correction]

private theorem solve_one (x y : L) : solve (forcing x y) 1 = (1 / 2 : ℚ) • ⁅x,y⁆ := by
  rw [solve, correction_one, forcing_one]
  norm_num

private theorem solve_two (x y : L) : solve (forcing x y) 2 =
    (1 / 12 : ℚ) • ⁅x,⁅x,y⁆⁆ - (1 / 12 : ℚ) • ⁅y,⁅x,y⁆⁆ := by
  rw [solve, forcing_two, correction_two]
  norm_num [solve_zero, solve_one, add_lie, lie_smul]
  module

end OMA.S_mo_503819

open OMA.S_mo_503819 in
theorem OMA.solution : type_of% @OMA.S_mo_503819.main := by
  let x := FreeLieAlgebra.of ℚ false
  let y := FreeLieAlgebra.of ℚ true
  refine ⟨solve (forcing x y), solve_zero x y, solve_one x y, solve_two x y, ?_⟩
  intro L G _ _ _ c a b
  let f := evaluate a b
  have hx : f x = a := by simp [f, x, evaluate]
  have hy : f y = b := by simp [f, y, evaluate]
  rw [log_eq]
  funext n
  change solve (forcing a b) n = f (solve (forcing x y) n)
  rw [map_solve]
  congr 1
  funext i
  rw [map_forcing, hx, hy]
