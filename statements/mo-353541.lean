import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Deterministic finite differences for accelerated proximal optimization

Source: https://mathoverflow.net/questions/353541

Use two centered value queries per coordinate. With smooth Taylor
remainders bounded by L h²/2 and observation errors bounded by δ, each
coordinate error is at most L h/2+δ/h. The Euclidean error is at most
the same bound times √n, and the formula is exact on quadratics when
values are exact.

Use θ=√(μ/L), the momentum point y=(x+θv)/(1+θ), an exact proximal
step p with the estimated gradient, and r=L(y-p). Then update the
auxiliary variable to (1-θ)v+θy-(θ/μ)r. For the potential consisting
of objective gap plus μ/2 times the squared auxiliary error, its
square root contracts by √(1-θ) up to √(2/L) times the gradient
error. The geometric sum gives O(n√(L/μ) log(P₀/ε)) exact value
queries with h chosen for the target ε, plus exact proximal steps.

The proof uses the smooth and strongly convex secant inequalities
and the proximal subgradient condition as inputs. For existing
inexact proximal analyses see Schmidt, Le Roux and Bach,
https://arxiv.org/abs/1109.2415.
-/

open Finset
open scoped InnerProductSpace BigOperators

namespace ZerothOrderProximal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def potential (F : E → ℝ) (μ : ℝ) (z x v : E) : ℝ :=
  F x - F z + (μ/2)*‖v-z‖^2

def certified (F : E → ℝ) (μ L : ℝ) (y p r e : E) : Prop :=
  ∀ u, F p ≤ F u + ⟪r,y-u⟫_ℝ - ‖r‖^2/(2*L) - (μ/2)*‖u-y‖^2 + ⟪e,u-p⟫_ℝ

def centered (h fp fm : ℝ) : ℝ := (fp-fm)/(2*h)

end

end ZerothOrderProximal

namespace OMA.S_mo_353541

open ZerothOrderProximal

theorem main :
    (∀ (L h δ f0 fp fm g ηp ηm : ℝ)
    (hpos : 0<h)
    (plusTaylor : |fp-f0-h*g| ≤ L/2*h^2)
    (minusTaylor : |fm-f0+h*g| ≤ L/2*h^2)
    (plusObs : |ηp|≤δ) (minusObs : |ηm|≤δ),
      |centered h (fp+ηp) (fm+ηm)-g| ≤ L*h/2+δ/h) ∧
    (∀ (c g q h : ℝ) (hn : h≠0),
      centered h (c+g*h+q*h^2) (c-g*h+q*h^2) = g) ∧
    (∀ (I : Type*) [Fintype I] (errors : I→ℝ) (b : ℝ)
    (h : ∀ i, |errors i|≤b),
      (∑ i, (errors i)^2) ≤ (Fintype.card I : ℝ)*b^2) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f regularizer : E → ℝ) (μ L : ℝ) (hL : 0<L) (y p r e gradient subgrad : E)
    (primal : p = y-L⁻¹ • r)
    (balance : gradient+subgrad = r-e)
    (strong : ∀ u, f y + ⟪gradient,u-y⟫_ℝ + (μ/2)*‖u-y‖^2 ≤ f u)
    (smooth : f p ≤ f y + ⟪gradient,p-y⟫_ℝ + (L/2)*‖p-y‖^2)
    (support : ∀ u, regularizer p+⟪subgrad,u-p⟫_ℝ≤regularizer u),
      certified (fun x => f x+regularizer x) μ L y p r e) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (x y v z p r e : E)
    (mix : x = (1+θ) • y-θ • v)
    (primal : p = y-L⁻¹ • r) (hcert : certified F μ L y p r e),
      let w := (1-θ) • v+θ • y;
    let v' := w-(θ/μ) • r;
    potential F μ z p v' ≤ (1-θ)*potential F μ z x v - θ*⟪e,v'-z⟫_ℝ) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0≤θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (x y v z p r e : E)
    (minimizer : ∀ u, F z≤F u)
    (mix : x=(1+θ) • y-θ • v) (primal : p=y-L⁻¹ • r)
    (hcert : certified F μ L y p r e),
      let v' := (1-θ) • v+θ • y-(θ/μ) • r;
    Real.sqrt (potential F μ z p v') ≤
      Real.sqrt (1-θ)*Real.sqrt (potential F μ z x v)+Real.sqrt (2/L)*‖e‖) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → ℝ) (μ L θ : ℝ) (hμ : 0<μ) (hL : 0<L)
    (θ0 : 0<θ) (θ1 : θ≤1) (scale : θ^2*L=μ) (z : E) (minimizer : ∀ u, F z≤F u)
    (x v y r error : ℕ→E) (B : ℝ) (B0 : 0≤B) (bounded : ∀ k, ‖error k‖≤B)
    (mix : ∀ k, x k=(1+θ) • y k-θ • v k)
    (primal : ∀ k, x (k+1)=y k-L⁻¹ • r k)
    (auxiliary : ∀ k, v (k+1)=(1-θ) • v k+θ • y k-(θ/μ) • r k)
    (certificate : ∀ k, certified F μ L (y k) (x (k+1)) (r k) (error k)),
      ∀ k, Real.sqrt (potential F μ z (x k) (v k)) ≤
      (Real.sqrt (1-θ))^k*Real.sqrt (potential F μ z (x 0) (v 0))+
        Real.sqrt (2/L)*B/(1-Real.sqrt (1-θ))) ∧
    (∀ (θ : ℝ) (θ1 : θ≤1),
      θ/2≤1-Real.sqrt (1-θ)) := by
  sorry

end OMA.S_mo_353541
