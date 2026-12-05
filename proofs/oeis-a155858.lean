import OMAStatements.S_oeis_a155858
import Mathlib
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
-- oeis-a155858: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# A factorial-binomial recurrence

This proves R. J. Mathar's 2015 recurrence for Paul Barry's OEIS A155858
(https://oeis.org/A155858). Reindex n=j+2k. The contribution for fixed j
has ordinary series j! X^j/(1-X^2)^(2j+1). The proof verifies the resulting
series composition and a first-order differential equation, using only finite
truncations in each coefficient. Coefficient extraction gives both a
sixth-order recurrence and the conjectured seventh-order recurrence.

The sixth-order recurrence also appears as executable data in loader3229's
LODA program for A155858. A second derivation proves a pointwise identity of
the padded binomial summands directly from Pascal's rule.
-/

namespace Fact155
open Finset PowerSeries

/-- The even geometric series has constant term one and inverts `1-X^2`. -/
theorem even_geometric_inverse :
    expand 2 (by decide) (mk 1 : PowerSeries ℚ) * (1-X^2) = 1 := by
  simpa using congrArg (expand 2 (by decide) : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ)
    (mk_one_mul_one_sub_eq_one (S := ℚ))

theorem coeff_even_inv_pow (h : PowerSeries ℚ) (hh : h*(1-X^2)=1) (e s : ℕ) :
    coeff s (h^(e+1)) = if 2 ∣ s then ((e+s/2).choose (s/2) : ℚ) else 0 := by
  have H : h = expand 2 (by decide) (mk 1 : PowerSeries ℚ) :=
    left_inv_eq_right_inv hh ((mul_comm _ _).trans even_geometric_inverse)
  rw [H, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_expand]
  simp only [coeff_mk, Nat.choose_symm_add (a:=e)]

theorem coeff_fact_term (h : PowerSeries ℚ) (hh : h*(1-X^2)=1) (j n : ℕ) :
    coeff n (C (j.factorial : ℚ)*X^j*h^(2*j+1)) =
    if j ≤ n ∧ 2 ∣ n-j then (j.factorial : ℚ)*((2*j+(n-j)/2).choose ((n-j)/2) : ℚ) else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_even_inv_pow h hh]
  split_ifs <;> simp_all

theorem coeff_fact_trunc (h : PowerSeries ℚ) (hh : h*(1-X^2)=1) (N n : ℕ) (hn : n ≤ N) :
    coeff n (∑ j ∈ range (N+1), C (j.factorial : ℚ)*X^j*h^(2*j+1)) =
      ∑ k ∈ range (n/2+1), ((2*n-3*k).choose k : ℚ) * ((n-2*k).factorial : ℚ) := by
  rw [map_sum]
  simp_rw [coeff_fact_term h hh]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun k _ => n-2*k)
  · intro k hk
    simp only [mem_range] at hk
    simp only [mem_filter,mem_range]
    refine ⟨by omega,by omega,⟨k,by omega⟩⟩
  · intro k hk l hl he
    simp only [mem_range] at hk hl
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    obtain ⟨u,hu⟩ := hj.2.2
    exact ⟨u,by simp only [mem_range]; omega,by omega⟩
  · intro k hk
    simp only [mem_range] at hk
    have he : (n - (n-2*k))/2 = k := by omega
    rw [he, show 2*(n-2*k)+k = 2*n-3*k by omega, mul_comm]

theorem native_trunc (h : PowerSeries ℚ) (hh : h*(1-X^2)=1) (N n : ℕ) (hn : n ≤ N) :
    coeff n (∑ j ∈ range (N+1), C (j.factorial : ℚ)*X^j*h^(2*j+1)) =
      (OMA.S_oeis_a155858.a n : ℚ) := by
  rw [coeff_fact_trunc h hh N n hn]
  simp [OMA.S_oeis_a155858.a]

end Fact155

namespace Fact155
open Finset PowerSeries

end Fact155

namespace Fact155
open PowerSeries Finset

noncomputable def den : ℚ⟦X⟧ := 1-X^2
noncomputable def factor : ℚ⟦X⟧ := 1+3*X^2
noncomputable def geom : ℚ⟦X⟧ := den⁻¹
noncomputable def arg : ℚ⟦X⟧ := X*geom^2
noncomputable def row (j : ℕ) : ℚ⟦X⟧ := C (j.factorial:ℚ)*X^j*geom^(2*j+1)
noncomputable def op (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (-X^2*den)*derivative ℚ f + (2*X^3+(den^2-X)*factor)*f

theorem geom_den : geom*den=1 := PowerSeries.inv_mul_cancel _ (by simp [den])

theorem den_arg : den^2*arg=X := by
  calc
    _ = X*(geom*den)^2 := by unfold arg; ring
    _ = _ := by rw [geom_den]; ring

theorem dgeom : derivative ℚ geom=2*X*geom^2 := by
  unfold geom
  rw [derivative_inv']
  change -(den⁻¹)^2 * derivative ℚ (1-X^2) = _
  rw [map_sub,derivative_one,derivative_pow,derivative_X]
  norm_num
  ring

theorem darg : derivative ℚ arg = factor*geom^3 := by
  unfold arg
  rw [Derivation.leibniz,derivative_pow,derivative_X,dgeom]
  simp only [smul_eq_mul]
  norm_num
  have h : geom*(1-X^2)=1 := geom_den
  unfold factor
  linear_combination -(geom^2)*h

theorem arg_differential : X^2*den*derivative ℚ arg = factor*den^2*arg^2 := by
  rw [darg]
  calc
    _ = factor*X^2*geom^2*(geom*den) := by ring
    _ = factor*(den^2*arg)*arg := by rw [geom_den,den_arg]; unfold arg; ring
    _ = _ := by ring

theorem row_zero : row 0 = geom := by simp [row]

theorem row_succ (j : ℕ) : row (j+1) = C ((j:ℚ)+1)*arg*row j := by
  simp only [row,arg,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,map_mul]
  rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add geom (2*j+1) 2,pow_succ X j]
  ring

theorem op_factor (c : ℚ) (f : ℚ⟦X⟧) :
    op (C c*arg*f) = C c*(arg*op f - X^2*den*derivative ℚ arg*f) := by
  unfold op
  simp only [Derivation.leibniz,derivative_C,smul_eq_mul]
  ring

theorem row_telescopes (j : ℕ) : op (row j) = factor*den^2*(row j-row (j+1)) := by
  induction j with
  | zero =>
    rw [row_succ,row_zero]
    simp only [Nat.cast_zero,zero_add,map_one,one_mul]
    unfold op
    rw [dgeom]
    calc
      _ = -2*X^3*geom*(geom*den)+2*X^3*geom+factor*den^2*geom-factor*X*geom := by ring
      _ = factor*den^2*geom - factor*(den^2*arg)*geom := by rw [geom_den,den_arg]; ring
      _ = _ := by ring
  | succ j ih =>
    calc
      op (row (j+1)) = C ((j:ℚ)+1)*(arg*op (row j)-X^2*den*derivative ℚ arg*row j) := by rw [row_succ,op_factor]
      _ = C ((j:ℚ)+1)*(arg*(factor*den^2*(row j-C ((j:ℚ)+1)*arg*row j))-factor*den^2*arg^2*row j) := by
        rw [ih,row_succ j,arg_differential]
      _ = factor*den^2*(row (j+1)-row (j+1+1)) := by
        rw [row_succ (j+1),row_succ j]
        simp only [Nat.cast_add,Nat.cast_one,map_add,map_one]
        ring

theorem finite_telescopes (N : ℕ) : op (∑ j ∈ range N, row j) = den*factor - factor*den^2*row N := by
  induction N with
  | zero =>
    simp only [range_zero,sum_empty,row_zero,op,map_zero,mul_zero,add_zero]
    calc
      (0 : ℚ⟦X⟧) = den*factor-den*factor*(geom*den) := by rw [geom_den]; ring
      _ = _ := by ring
  | succ N ih =>
    rw [sum_range_succ]
    have add (f g : ℚ⟦X⟧) : op (f+g)=op f + op g := by unfold op; rw [map_add]; ring
    rw [add,ih,row_telescopes]
    ring

end Fact155

namespace Fact155
open PowerSeries Finset

noncomputable def series : ℚ⟦X⟧ := mk (fun n => (OMA.S_oeis_a155858.a n : ℚ))

theorem coeff_multiple_agree (u f g : ℚ⟦X⟧) (n : ℕ)
    (h : ∀ j ≤ n, coeff j f = coeff j g) : coeff n (u*f) = coeff n (u*g) := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro j hj
  have hj' := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [h j.2 (by omega)]

/-- The nth coefficient uses only rows up to n+1 even after differentiation.
The explicit boundary row in the finite telescoping identity has no coefficient there. -/
theorem series_equation : op series = den*factor := by
  ext n
  let N := n+1
  let f := ∑ j ∈ range (N+1), row j
  have upto (k : ℕ) (hk : k ≤ n+1) : coeff k series = coeff k f := by
    rw [series,coeff_mk]
    exact (native_trunc geom geom_den N k hk).symm
  have deriv (k : ℕ) (hk : k ≤ n) : coeff k (derivative ℚ series) = coeff k (derivative ℚ f) := by
    rw [coeff_derivative,coeff_derivative,upto (k+1) (by omega)]
  have same : coeff n (op series) = coeff n (op f) := by
    unfold op
    simp only [map_add]
    rw [coeff_multiple_agree _ _ _ n deriv,coeff_multiple_agree _ series f n (fun j hj => upto j (by omega))]
  have tail : coeff n (factor*den^2*row (N+1))=0 := by
    rw [show factor*den^2*row (N+1) = (factor*den^2*C ((N+1).factorial:ℚ)*geom^(2*(N+1)+1))*X^(N+1) by
      unfold row; ring,coeff_mul_X_pow',if_neg (by dsimp [N]; omega)]
  rw [same]
  change coeff n (op (∑ j ∈ range (N+1), row j)) = _
  rw [finite_telescopes,map_sub,tail,sub_zero]

end Fact155

namespace Fact155
open PowerSeries

/-- Multiply the differential equation by 1 + X before taking its nth
coefficient, so that the shifts agree with the proposed seven-step recurrence. -/
theorem recurrence_of_ode {R : Type*} [CommRing R] (A : PowerSeries R)
    (ode : (-X^2*(1-X^2))*derivative R A +
      (2*X^3+((1-X^2)^2-X)*(1+3*X^2))*A = (1-X^2)*(1+3*X^2))
    (n : ℕ) (hn : 7 ≤ n) :
    coeff n A - ((n : R)-1)*coeff (n-1) A - ((n : R)-2)*coeff (n-2) A +
      ((n : R)-3)*coeff (n-3) A + ((n : R)-10)*coeff (n-4) A -
      5*coeff (n-5) A + 3*coeff (n-6) A + 3*coeff (n-7) A = 0 := by
  let D := derivative R A
  have expanded : A - X^2*D - X^3*D + X^4*D + X^5*D -
      C (6:R)*(X^4*A) - C (5:R)*(X^5*A) + C (3:R)*(X^6*A) + C (3:R)*(X^7*A) =
      1+X + C (2:R)*X^2 + C (2:R)*X^3 - C (3:R)*X^4 - C (3:R)*X^5 := by
    simp only [map_ofNat,D]
    linear_combination (1+X) * ode
  have heq := congrArg (PowerSeries.coeff n) expanded
  simp (disch := omega) only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',if_pos,if_neg,
    D, coeff_derivative, coeff_one, coeff_X, coeff_X_pow, Nat.cast_sub,
    Nat.cast_ofNat, mul_zero, add_zero, sub_zero] at heq
  rw [show n-2+1=n-1 by omega, show n-3+1=n-2 by omega,
    show n-4+1=n-3 by omega, show n-5+1=n-4 by omega] at heq
  linear_combination heq

end Fact155

namespace Fact155
open PowerSeries

end Fact155

namespace Fact155

/-- Zero-padded binomial row of the reciprocal power `(1-X)^(-a-1)`. -/
def pascalKernel (a : ℕ) : ℤ → ℤ
  | Int.ofNat k => ((a+k).choose k : ℤ)
  | Int.negSucc _ => 0

end Fact155

namespace Fact155

/-- The factorial index and binomial summation index, both padded by zero. -/
def factorialBlock : ℤ → ℤ → ℤ
  | Int.ofNat j, k => (j.factorial : ℤ) * pascalKernel (2*j) k
  | Int.negSucc _, _ => 0

def diagonalTerm (v k : ℤ) := factorialBlock (v-2*k) k

end Fact155

namespace Fact155
open OMA.S_oeis_a155858

end Fact155

open Fact155 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a155858.main := by
  intro n hn
  have h := Fact155.recurrence_of_ode Fact155.series Fact155.series_equation n hn
  simp only [Fact155.series,coeff_mk] at h
  exact_mod_cast h
