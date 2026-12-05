import OMAReductions.R_oeis_a364118_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
Peter Bala proposed these congruences. Dabish proved the prime-level defect
formula. This formalization specializes the transfer to the four cubic
monomials and proves the required finite harmonic sum identities in Lean.
The research leading to this proof included Carbon's work on scaling the
Legendre coefficients. Contributor: Laurits Rognerud, with OpenAI Codex.
-/

section
open Polynomial PowerSeries
namespace BalaCubic
noncomputable def t : PowerSeries ℚ := PowerSeries.X*(1-PowerSeries.X)⁻¹
noncomputable def kernelPoly (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range (n+1),
  monomial k ((n.choose k : ℚ)*((n+k).choose k : ℚ))
theorem legBridge (n : ℕ) : OMA.S_oeis_a364118.legP n = aeval t (kernelPoly n) := by
  unfold OMA.S_oeis_a364118.legP kernelPoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [aeval_monomial]
  simp [t]
noncomputable def theta (g : PowerSeries ℚ) := PowerSeries.X * (PowerSeries.derivative ℚ g)
theorem thetaT : theta t=t*(1+t) := by
  let X : PowerSeries ℚ := PowerSeries.X
  let F : PowerSeries ℚ := 1-X
  have hd : PowerSeries.derivative ℚ F = -1 := by simp [F,X]
  unfold theta t
  change X*((PowerSeries.derivative ℚ) (X*F⁻¹))=X*F⁻¹*(1+X*F⁻¹)
  rw [Derivation.leibniz,PowerSeries.derivative_inv']
  simp only [X,PowerSeries.derivative_X,smul_eq_mul,hd]
  ring
theorem thetaEval (f : ℚ[X]) :
    theta (aeval t f) = aeval t (Polynomial.derivative f)*theta t := by
  unfold theta
  rw [Derivation.map_aeval]
  simp only [smul_eq_mul]
  ring

theorem kernelCoeff (n k : ℕ) : (kernelPoly n).coeff k =
    (n.choose k : ℚ)*((n+k).choose k : ℚ) := by
  classical
  by_cases h : k < n+1
  · simp [kernelPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.mem_range,h]
  · have hn : n < k := by omega
    simp [kernelPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.mem_range,h,Nat.choose_eq_zero_of_lt hn]

def coeffZ (n k : ℕ) : ℚ := (n.choose k : ℚ)*( (n+k).choose k : ℚ)
theorem coeffZrec (n k : ℕ) : ((k:ℚ)+1)^2*coeffZ n (k+1) =
    ((n:ℚ)-k)*(n+k+1)*coeffZ n k := by
  by_cases h : k ≤ n
  · have h1 := Nat.choose_succ_right_eq n k
    have h2 := Nat.add_one_mul_choose_eq (n+k) k
    have h1q := congrArg (fun n : ℕ => (n:ℚ)) h1
    have h2q := congrArg (fun n : ℕ => (n:ℚ)) h2
    push_cast [Nat.cast_sub h] at h1q h2q
    unfold coeffZ
    rw [show n+(k+1)=n+k+1 by omega]
    calc
     _ = ((n.choose (k+1):ℚ)*((k:ℚ)+1)) *
       (((n+k+1).choose (k+1):ℚ)*((k:ℚ)+1)) := by ring
     _ = _ := by rw [h1q,←h2q]; ring
  · simp [coeffZ,Nat.choose_eq_zero_of_lt (show n < k by omega),
        Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

theorem legendreODE {f : ℚ[X]} (n : ℕ) (rec : ∀ k : ℕ,
    ((k:ℚ)+1)^2*f.coeff (k+1)=((n:ℚ)-k)*(n+k+1)*f.coeff k) :
    Polynomial.derivative (Polynomial.X*(1+Polynomial.X)*Polynomial.derivative f) = Polynomial.C ((n:ℚ)*(n+1))*f := by
  ext k
  rw [Polynomial.coeff_derivative,show (Polynomial.X*(1+Polynomial.X)*Polynomial.derivative f : ℚ[X]) =
    Polynomial.X * Polynomial.derivative f + Polynomial.X*(Polynomial.X*Polynomial.derivative f) by ring, coeff_add,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    simpa [Polynomial.coeff_derivative] using rec 0
  | succ k =>
    rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Polynomial.coeff_derivative]
    have h := rec (k+1)
    push_cast at *
    linear_combination h

theorem kernelODE (n : ℕ) : Polynomial.derivative
    (Polynomial.X*(1+Polynomial.X)*Polynomial.derivative (kernelPoly n)) =
    Polynomial.C ((n:ℚ)*(n+1))*kernelPoly n := by
  apply legendreODE
  intro k
  simpa only [kernelCoeff,coeffZ] using coeffZrec n k

theorem catalogueODE (n : ℕ) : theta (theta (OMA.S_oeis_a364118.legP n)) =
    PowerSeries.C ((n:ℚ)*(n+1)) * t * (1+t) * OMA.S_oeis_a364118.legP n := by
  rw [legBridge]
  let D := Polynomial.X * (1+Polynomial.X) * Polynomial.derivative (kernelPoly n)
  have hD : theta (aeval t (kernelPoly n)) = aeval t D := by
    rw [thetaEval,thetaT]
    simp only [D,map_mul,map_add,map_one,aeval_X]
    ring
  rw [hD,thetaEval,show Polynomial.derivative D = _ from kernelODE n,thetaT,map_mul,aeval_C]
  rw [PowerSeries.algebraMap_eq]
  ring
theorem theta_mul (f g : PowerSeries ℚ) :
    theta (f*g)=theta f*g+f*theta g := by
  unfold theta
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem cubicSystem (g h t : PowerSeries ℚ) (z : ℚ)
    (h0 : theta g = PowerSeries.C z*(h+t*g)) (h1 : theta h = PowerSeries.C z*t*(g-h)) :
    theta (g^3) = PowerSeries.C z*(3*g^2*h+3*t*g^3) ∧
    theta (g^2*h) = PowerSeries.C z*(2*g*h^2+t*(g^3+g^2*h)) ∧
    theta (g*h^2) = PowerSeries.C z*(h^3+t*(2*g^2*h-g*h^2)) ∧
    theta (h^3) = PowerSeries.C z*t*(3*g*h^2-3*h^3) := by
  simp only [pow_succ, pow_zero, one_mul, theta_mul,h0,h1]
  refine ⟨by ring,by ring,by ring,by ring⟩
theorem reduceOrder (z : ℚ) (hz : z ≠ 0) (t g : PowerSeries ℚ)
    (ht : theta t=t*(1+t))
    (hg : theta (theta g) = PowerSeries.C z*(PowerSeries.C z+1)*t*(1+t)*g) :
    let h := PowerSeries.C z⁻¹*theta g-t*g
    theta g = PowerSeries.C z*(h+t*g) ∧ theta h = PowerSeries.C z*t*(g-h) := by
  dsimp only
  have hi : PowerSeries.C z*PowerSeries.C z⁻¹ = (1:PowerSeries ℚ) := by rw [←map_mul,mul_inv_cancel₀ hz,map_one]
  have hi' : PowerSeries.C z⁻¹*PowerSeries.C z = (1:PowerSeries ℚ) := by rw [mul_comm,hi]
  have hh (a b : PowerSeries ℚ) : theta (a-b)=theta a-theta b := by simp [theta,mul_sub]
  have hconst : theta (PowerSeries.C z⁻¹) = 0 := by simp [theta]
  constructor
  · rw [sub_add_cancel,←mul_assoc,hi,one_mul]
  · rw [hh,theta_mul,theta_mul,hconst,hg,ht]
    linear_combination t*theta g*(hi) + (PowerSeries.C z+1)*t*(1+t)*g*(hi')
theorem catalogueFirstOrder (n : ℕ) (z : ℚ) (hz : z ≠ 0)
    (hparam : (n:ℚ)*(n+1) = z*(z+1)) :
    let g := OMA.S_oeis_a364118.legP n
    let h := PowerSeries.C z⁻¹*theta g-t*g
    theta g=PowerSeries.C z*(h+t*g) ∧ theta h=PowerSeries.C z*t*(g-h) := by
  apply reduceOrder z hz t _ thetaT
  rw [catalogueODE, hparam,map_mul,map_add,map_one]
theorem coeffShift (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k+1) (PowerSeries.X*g) = PowerSeries.coeff k g := by
  simpa only [pow_one, mul_comm g] using coeff_mul_X_pow g 1 k

theorem coeffEuler (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k+1) (theta g) = (k+1:ℚ)*PowerSeries.coeff (k+1) g := by
  rw [theta,coeffShift,PowerSeries.coeff_derivative,mul_comm]

theorem coeffPrefix (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k ((1-PowerSeries.X)⁻¹*g) = ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i g := by
  let f := (1-PowerSeries.X)⁻¹*g
  have hf : (1-PowerSeries.X)*f=g := by
    dsimp [f]; rw [←mul_assoc,PowerSeries.mul_inv_cancel,one_mul]; simp
  induction k with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih]
    change PowerSeries.coeff (k+1) f=PowerSeries.coeff k f+PowerSeries.coeff (k+1) g
    have hh := congrArg (PowerSeries.coeff (k+1)) hf
    rw [sub_mul,one_mul,map_sub,coeffShift] at hh
    linarith

theorem coeffT (g : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff (k+1) (t*g) = ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i g := by
  rw [t,mul_assoc,coeffShift,coeffPrefix]

theorem coefficientStep (z : ℚ) (g a b : PowerSeries ℚ)
    (h : theta g = PowerSeries.C z*(a+t*b)) (k : ℕ) :
    (k+1:ℚ)*PowerSeries.coeff (k+1) g = z*(PowerSeries.coeff (k+1) a+∑ i ∈ Finset.range (k+1), PowerSeries.coeff i b) := by
  rw [←coeffEuler,h,PowerSeries.coeff_C_mul,map_add,coeffT]

theorem catalogueConstant (n : ℕ) : constantCoeff (OMA.S_oeis_a364118.legP n)=1 := by
  classical
  unfold OMA.S_oeis_a364118.legP
  simp only [map_sum,map_mul,map_pow,constantCoeff_X,zero_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hb0
    simp [zero_pow hb0]
  · simp

theorem cataloguePartial (n : ℕ) :
    OMA.S_oeis_a364118.u n =
      ∑ i ∈ Finset.range (n+1), PowerSeries.coeff i (OMA.S_oeis_a364118.legP n^3) := by
  exact coeffPrefix _ _

theorem cubicCatalogue (n : ℕ) (z : ℚ) (hz : z ≠ 0)
    (hparam : (n:ℚ)*(n+1)=z*(z+1)) :
    let g := OMA.S_oeis_a364118.legP n
    let h := PowerSeries.C z⁻¹*theta g-t*g
    constantCoeff g = 1 ∧ constantCoeff h = 0 ∧
    theta (g^3)=PowerSeries.C z*(3*g^2*h+3*t*g^3) ∧
    theta (g^2*h)=PowerSeries.C z*(2*g*h^2+t*(g^3+g^2*h)) ∧
    theta (g*h^2)=PowerSeries.C z*(h^3+t*(2*g^2*h-g*h^2)) ∧
    theta (h^3)=PowerSeries.C z*t*(3*g*h^2-3*h^3) := by
  dsimp only
  obtain ⟨hg,hh⟩ := catalogueFirstOrder n z hz hparam
  refine ⟨catalogueConstant n,?_,cubicSystem _ _ t z hg hh⟩
  simp [theta,t]

noncomputable def legendrePrefixSum (k : ℕ) : ℚ⟦X⟧ →ₗ[ℚ] ℚ := ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i

theorem prefix_spec (k : ℕ) (g : ℚ⟦X⟧) :
    legendrePrefixSum k g = ∑ i ∈ Finset.range (k+1), PowerSeries.coeff i g := by
  simp [legendrePrefixSum,LinearMap.sum_apply]

theorem prefix_step (z : ℚ) (k : ℕ) (g a b : ℚ⟦X⟧)
    (h : theta g = PowerSeries.C z*(a+t*b)) :
    PowerSeries.coeff (k+1) g =
     z/((k:ℚ)+1)*(PowerSeries.coeff (k+1) a + legendrePrefixSum k b) := by
  have he := coefficientStep z g a b h k
  rw [prefix_spec]
  have hp : (k:ℚ)+1≠0 := by positivity
  field_simp
  linear_combination he

noncomputable def transfer (w : ℚ) (S : Fin 4 → ℚ) : Fin 4 → ℚ :=
  let c3 := w*(3*S 2-3*S 3)
  let c2 := w*(c3+2*S 1-S 2)
  let c1 := w*(2*c2+S 0+S 1)
  let c0 := w*(3*c1+3*S 0)
  ![S 0+c0,S 1+c1,S 2+c2,S 3+c3]

noncomputable def states (g h : ℚ⟦X⟧) (k : ℕ) : Fin 4 → ℚ :=
  ![legendrePrefixSum k (g^3),legendrePrefixSum k (g^2*h),legendrePrefixSum k (g*h^2),legendrePrefixSum k (h^3)]

theorem prefix_succ (k : ℕ) (f : ℚ⟦X⟧) : legendrePrefixSum (k+1) f = legendrePrefixSum k f + PowerSeries.coeff (k+1) f := by
  rw [prefix_spec,prefix_spec,Finset.sum_range_succ]

theorem states_step {g h : ℚ⟦X⟧} {z : ℚ}
    (hg : theta g = PowerSeries.C z*(h+t*g))
    (hh : theta h = PowerSeries.C z*t*(g-h)) (k : ℕ) :
    states g h (k+1) = transfer (z/((k:ℚ)+1)) (states g h k) := by
  obtain ⟨h0,h1,h2,h3⟩ := cubicSystem _ _ t _ hg hh
  let y0 := g^3
  let y1 := g^2*h
  let y2 := g*h^2
  let y3 := h^3
  let c := PowerSeries.coeff (R := ℚ) (k+1)
  let s := legendrePrefixSum k
  let w := z/((k:ℚ)+1)
  have step (f a b : ℚ⟦X⟧) (hf : theta f=PowerSeries.C z*(a+t*b)) :
      c f=w*(c a+s b) := prefix_step z k f a b hf
  have thr (L : ℚ⟦X⟧ →ₗ[ℚ] ℚ) (f : ℚ⟦X⟧) : L (3*f)=3*L f := by
    rw [show 3*f=f+f+f by ring, map_add,map_add]; ring
  have two (L : ℚ⟦X⟧ →ₗ[ℚ] ℚ) (f : ℚ⟦X⟧) : L (2*f)=2*L f := by
    rw [show 2*f=f+f by ring, map_add]; ring
  have c0 := step y0 (3*y1) (3*y0) (by rw [h0]; dsimp [y0,y1]; ring)
  have c1 := step y1 (2*y2) (y0+y1) (by rw [h1]; dsimp [y0,y1,y2]; ring)
  have c2 := step y2 y3 (2*y1-y2) (by rw [h2]; dsimp [y1,y2,y3]; ring)
  have c3 := step y3 0 (3*y2-3*y3) (by rw [h3]; dsimp [y2,y3]; ring)
  simp only [thr,two,map_add,map_sub,map_zero,zero_add] at c0 c1 c2 c3
  dsimp [c,s,w,y0,y1,y2,y3] at c0 c1 c2 c3
  funext i
  fin_cases i <;> simp [states,transfer,prefix_succ,c0,c1,c2,c3] <;> ring_nf <;> simp
noncomputable def orbit (z : ℚ) : ℕ → Fin 4 → ℚ
  | 0 => ![1,0,0,0]
  | k+1 => transfer (z/((k:ℚ)+1)) (orbit z k)

theorem catalogueOrbit (n : ℕ) (z : ℚ) (hz : z ≠ 0)
    (hparam : (n:ℚ)*(n+1)=z*(z+1)) :
    OMA.S_oeis_a364118.u n = orbit z n 0 := by
  let g := OMA.S_oeis_a364118.legP n
  let h := PowerSeries.C z⁻¹*theta g-t*g
  obtain ⟨hg,hh⟩ := catalogueFirstOrder n z hz hparam
  have hstates : ∀ k, states g h k=orbit z k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨gc,hc,_⟩ := cubicCatalogue n z hz hparam
      change constantCoeff g = 1 at gc
      change constantCoeff h = 0 at hc
      simp [states,prefix_spec,orbit,coeff_zero_eq_constantCoeff,gc,hc]
    | succ k ih =>
      rw [states_step (g := g) (h := h) hg hh,ih]; rfl
  calc
    OMA.S_oeis_a364118.u n = legendrePrefixSum n (g^3) := by rw [cataloguePartial,prefix_spec]
    _ = states g h n 0 := rfl
    _ = _ := congrFun (hstates n) 0

theorem catalogueOrbitPlus (L : ℕ) (h : 0 < L) :
    OMA.S_oeis_a364118.u L = orbit (L:ℚ) L 0 := by
  exact catalogueOrbit L _ (by positivity) rfl

theorem catalogueOrbitMinus (L : ℕ) (h : 0 < L) :
    OMA.S_oeis_a364118.u (L-1) = orbit (-(L:ℚ)) (L-1) 0 := by
  apply catalogueOrbit
  · have : (L:ℚ) ≠ 0 := by positivity
    exact neg_ne_zero.mpr this
  · rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    ring
end BalaCubic
end

section
namespace BalaCubic
def modTransfer {R : Type*} [CommRing R] (w : R) (S : Fin 4 → R) : Fin 4 → R :=
  let c3 := w*(3*S 2-3*S 3)
  let c2 := w*(c3+2*S 1-S 2)
  let c1 := w*(2*c2+S 0+S 1)
  let c0 := w*(3*c1+3*S 0)
  ![S 0+c0,S 1+c1,S 2+c2,S 3+c3]
def modOrbit {R : Type*} [CommRing R] (P : R) (w : ℕ → R) : ℕ → Fin 4 → R
  | 0 => ![1,0,0,0]
  | k+1 => modTransfer (P*w k) (modOrbit P w k)
end BalaCubic
end

section
namespace BalaCubic

def Reduces {R : Type*} [CommRing R] (q : ℚ) (v : R) : Prop :=
  ∃ a b : ℤ, IsUnit (b:R) ∧ q*b=a ∧ v*b=a

namespace Reduces
variable {R : Type*} [CommRing R] {q r : ℚ} {u v : R}

theorem ofInt (a : ℤ) : Reduces (a:ℚ) (a:R) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem mul (h : Reduces q u) (j : Reduces r v) : Reduces (q*r) (u*v) := by
  obtain ⟨a,b,hb,hq,hu⟩ := h
  obtain ⟨c,d,hd,hr,hv⟩ := j
  refine ⟨a*c,b*d,by push_cast; exact hb.mul hd,?_,?_⟩
  · push_cast
    calc
      q*r*(b*d) = (q*b)*(r*d) := by ring
      _ = _ := by rw [hq,hr]
  · push_cast
    calc
      u*v*(b*d) = (u*b)*(v*d) := by ring
      _ = _ := by rw [hu,hv]

theorem add (h : Reduces q u) (j : Reduces r v) : Reduces (q+r) (u+v) := by
  obtain ⟨a,b,hb,hq,hu⟩ := h
  obtain ⟨c,d,hd,hr,hv⟩ := j
  refine ⟨a*d+c*b,b*d,by push_cast; exact hb.mul hd,?_,?_⟩
  · push_cast
    linear_combination d*hq+b*hr
  · push_cast
    linear_combination d*hu+b*hv

theorem neg (h : Reduces q u) : Reduces (-q) (-u) := by
  obtain ⟨a,b,hb,hq,hu⟩ := h
  exact ⟨-a,b,hb,by push_cast; rw [neg_mul,hq],by push_cast; rw [neg_mul,hu]⟩

theorem sub (h : Reduces q u) (j : Reduces r v) : Reduces (q-r) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem eq_int {a : ℤ} (h : Reduces (a:ℚ) u) : u=(a:R) := by
  obtain ⟨c,b,hb,hq,hu⟩ := h
  have hZ : a*b=c := by exact_mod_cast hq
  have hR : (a:R)*b=c := by exact_mod_cast congrArg (Int.castRingHom R) hZ
  exact hb.mul_left_inj.mp (hu.trans hR.symm)

theorem transfer (hr : Reduces r v) {S : Fin 4 → ℚ} {T : Fin 4 → R}
    (h : ∀ i, Reduces (S i) (T i)) (i : Fin 4) :
    Reduces (modTransfer r S i) (modTransfer v T i) := by
  have h2 : Reduces 2 (2:R) := by simpa using (ofInt (R:=R) 2)
  have h3 : Reduces 3 (3:R) := by simpa using (ofInt (R:=R) 3)
  fin_cases i <;> simp only [modTransfer]
  all_goals
    repeat first | exact hr | exact h2 | exact h3 | exact h _ | apply add | apply sub | apply mul

theorem orbit (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n < p)
    (u : ZMod (p^5)) (hc : Reduces q u) (i : Fin 4) :
    Reduces (modOrbit q (fun k => ((k+1:ℕ):ℚ)⁻¹) n i)
      (modOrbit u (fun k => ((k+1:ℕ):ZMod (p^5))⁻¹) n i) := by
  induction n generalizing i with
  | zero =>
    fin_cases i <;> simp [modOrbit] <;> first
      | simpa using (ofInt (R:=ZMod (p^5)) 1)
      | simpa using (ofInt (R:=ZMod (p^5)) 0)
  | succ k ih =>
    have hUnit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5) (a:=k+1)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hn)
    have hr : Reduces (((k+1:ℕ):ℚ)⁻¹) (((k+1:ℕ):ZMod (p^5))⁻¹) := by
      refine ⟨1,(k+1:ℕ),by simpa using hUnit,?_,?_⟩
      · push_cast; rw [inv_mul_cancel₀ (by positivity)]
      · simpa only [Int.cast_natCast,Int.cast_one] using ZMod.inv_mul_of_unit _ hUnit
    exact transfer (hc.mul hr) (ih (by omega)) i
end Reduces
end BalaCubic
end

section
namespace BalaCubic
open PowerSeries
open OMA.S_oeis_a364118

theorem uIntegral (n : ℕ) : ∃ z : ℤ, u n = (z : ℚ) := by
  let f := Int.castRingHom ℚ
  let G := invUnitsSub (1 : ℤˣ)
  let L : PowerSeries ℤ := ∑ k ∈ Finset.range (n + 1),
    (((n.choose k) * ((n + k).choose k) : ℕ) : PowerSeries ℤ) * (X * G)^k
  have hG : map f G = (1 - (X : PowerSeries ℚ))⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp)).2
    have h : G * (1 - X) = 1 := by simpa [G] using (invUnitsSub_mul_sub (1 : ℤˣ))
    simpa using congrArg (map f) h
  have hL : map f L = legP n := by simp [L,legP,hG]
  refine ⟨coeff n (G*L^3), ?_⟩
  change coeff n ((1-X)⁻¹*(legP n)^3) = f (coeff n (G*L^3))
  rw [← coeff_map, map_mul (map f), map_pow (map f), hL, hG]

end BalaCubic
end

section
namespace BalaCubic

theorem liftPairedDefects (p d q : ℕ) (U V U₀ V₀ : ℤ) (K : ZMod (p^(d+q)))
    (hK : (p : ZMod (p^(d+q)))^d ∣ K)
    (hU : (U : ZMod (p^(d+q))) = U₀+33*K)
    (hV : (V : ZMod (p^(d+q))) = V₀+9*K) :
    ∃ j x y : ℤ, U-U₀=(p:ℤ)^d*(33*j+(p:ℤ)^q*x) ∧
      V-V₀=(p:ℤ)^d*(9*j+(p:ℤ)^q*y) := by
  obtain ⟨residue,hresidue⟩ := hK
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective residue
  rw [hresidue] at hU hV
  have liftOne (A B c : ℤ)
      (h : (A : ZMod (p^(d+q))) = B+c*((p:ZMod (p^(d+q)))^d*j)) :
      ∃ x : ℤ, A-B=(p:ℤ)^d*(c*j+(p:ℤ)^q*x) := by
    have he : ((B+c*((p:ℤ)^d*j):ℤ):ZMod (p^(d+q))) = (A : ZMod (p^(d+q))) := by
      push_cast
      exact h.symm
    obtain ⟨x,hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    push_cast at hx
    rw [pow_add] at hx
    exact ⟨x,by linear_combination hx⟩
  obtain ⟨x,hx⟩ := liftOne U U₀ 33 (by simpa using hU)
  obtain ⟨y,hy⟩ := liftOne V V₀ 9 (by simpa using hV)
  exact ⟨j,x,y,hx,hy⟩

theorem liftPrimeDefects (p : ℕ) (U V : ℤ) (K : ZMod (p^5))
    (hK : (p : ZMod (p^5))^3 ∣ K)
    (hU : (U : ZMod (p^5)) = 7+33*K)
    (hV : (V : ZMod (p^5)) = 1+9*K) :
    ∃ j x y : ℤ, U-7=(p:ℤ)^3*(33*j+(p:ℤ)^2*x) ∧
      V-1=(p:ℤ)^3*(9*j+(p:ℤ)^2*y) :=
  liftPairedDefects p 3 2 U V 7 1 K hK (by simpa using hU) (by simpa using hV)

end BalaCubic
end

section
open scoped BigOperators
namespace BalaCubic
-- The leftmost letter carries the largest index.
def strictWord {R : Type*} [CommRing R] (w : ℕ → R) : List ℕ → ℕ → R
  | [], _ => 1
  | a::l, n => ∑ i ∈ Finset.range n, w i^a * strictWord w l i

theorem strictStep {R : Type*} [CommRing R] (w : ℕ → R) (a n : ℕ) (l : List ℕ) :
    strictWord w (a::l) (n+1)=strictWord w (a::l) n+w n^a * strictWord w l n := by
  simp only [strictWord,Finset.sum_range_succ]

theorem strictTwo {R : Type*} [CommRing R] (w : ℕ → R) (a b n : ℕ) :
    strictWord w [a] n*strictWord w [b] n =
    strictWord w [a,b] n + strictWord w [b,a] n + strictWord w [a+b] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    simp only [strictStep,show strictWord w [] n=(1:R) from rfl,mul_one,pow_add]
    linear_combination ih

theorem strictThree {R : Type*} [CommRing R] (w : ℕ → R) (a b c n : ℕ) :
    strictWord w [a] n * strictWord w [b,c] n =
      strictWord w [a,b,c] n + strictWord w [b,a,c] n + strictWord w [b,c,a] n +
      strictWord w [a+b,c] n + strictWord w [b,a+c] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    simp only [strictStep,show strictWord w [] n=(1:R) from rfl,mul_one,pow_add]
    linear_combination ih + (w n ^ b)* strictTwo w a c n

theorem strictFour {R : Type*} [CommRing R] (w : ℕ → R) (a b c d n : ℕ) :
    strictWord w [a] n * strictWord w [b,c,d] n =
      strictWord w [a,b,c,d] n + strictWord w [b,a,c,d] n + strictWord w [b,c,a,d] n +
      strictWord w [b,c,d,a] n + strictWord w [a+b,c,d] n + strictWord w [b,a+c,d] n +
      strictWord w [b,c,a+d] n := by
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    simp only [strictStep,show strictWord w [] n=(1:R) from rfl,mul_one,pow_add]
    linear_combination ih + (w n ^ b)* strictThree w a c d n
end BalaCubic
end

section
namespace BalaCubic
-- Each entry is (A^(s1-1)B)…(A^(sk-1)B) E0, with largest index first.
def wordVector {R : Type*} [CommRing R] (P:R) (w:ℕ → R) (n:ℕ) : Fin 4 → R := ![
1+
    (3:R) * (P^1 * strictWord w [1] n)+
    (3:R) * (P^2 * strictWord w [2] n)+
    (9:R) * (P^2 * strictWord w [1,1] n)+
    (9:R) * (P^3 * strictWord w [1,2] n)+
    (12:R) * (P^3 * strictWord w [2,1] n)+
    (27:R) * (P^3 * strictWord w [1,1,1] n)+
    (9:R) * (P^4 * strictWord w [2,2] n)+
    (12:R) * (P^4 * strictWord w [3,1] n)+
    (27:R) * (P^4 * strictWord w [1,1,2] n)+
    (36:R) * (P^4 * strictWord w [1,2,1] n)+
    (39:R) * (P^4 * strictWord w [2,1,1] n)+
    (81:R) * (P^4 * strictWord w [1,1,1,1] n),
  (1:R) * (P^1 * strictWord w [1] n)+
    (4:R) * (P^2 * strictWord w [1,1] n)+
    (3:R) * (P^3 * strictWord w [1,2] n)+
    (4:R) * (P^3 * strictWord w [2,1] n)+
    (13:R) * (P^3 * strictWord w [1,1,1] n)+
    (12:R) * (P^4 * strictWord w [1,1,2] n)+
    (16:R) * (P^4 * strictWord w [1,2,1] n)+
    (12:R) * (P^4 * strictWord w [2,1,1] n)+
    (40:R) * (P^4 * strictWord w [1,1,1,1] n),
  (2:R) * (P^2 * strictWord w [1,1] n)+
    (6:R) * (P^3 * strictWord w [1,1,1] n)+
    (6:R) * (P^4 * strictWord w [1,1,2] n)+
    (8:R) * (P^4 * strictWord w [1,2,1] n)+
    (6:R) * (P^4 * strictWord w [2,1,1] n)+
    (20:R) * (P^4 * strictWord w [1,1,1,1] n),
  (6:R) * (P^3 * strictWord w [1,1,1] n)]

set_option maxHeartbeats 3000000 in
theorem orbitFour {R : Type*} [CommRing R] (P:R) (nil:P^5=0) (w:ℕ → R) (n:ℕ) :
    modOrbit P w n = wordVector P w n := by
  have vanish (m:ℕ) (hm:5 ≤ m) : P^m=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add,nil,zero_mul]
  induction n with
  | zero =>
    funext i; fin_cases i <;> simp [modOrbit,wordVector,strictWord]
  | succ n ih =>
    rw [modOrbit,ih]
    funext i
    fin_cases i <;>
      simp [wordVector,modTransfer,strictStep, show strictWord w [] n=1 from rfl] <;>
      ring_nf <;> simp only [nil,vanish 6 (by decide),vanish 7 (by decide),vanish 8 (by decide),
        zero_mul,mul_zero,zero_add,add_zero,sub_zero] <;> ring
end BalaCubic
end

section
namespace BalaCubic.BinomialDual
open Finset
namespace Modular
variable {R : Type*} [CommRing R]

def B' (u : ℕ → R) (n : ℕ) := ∑ k ∈ range n, (-1:R)^k * n.choose (k+1) * u (k+1)
def D' (a u : ℕ → R) (n : ℕ) := a n * u n
def V' (a u : ℕ → R) (n : ℕ) := ∑ k ∈ range n, a (k+1) * u (k+1)

private theorem invChoose (a : ℕ → R) {n k : ℕ}
    (hn : ((n+1:ℕ):R)*a (n+1)=1) (hk : ((k+1:ℕ):R)*a (k+1)=1) :
    (n.choose k:R)*a (k+1) = ((n+1).choose (k+1):R)*a (n+1) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n k)
  push_cast at *
  linear_combination a (n+1)*a (k+1)*h - (n.choose k:R)*a (k+1)*hn +
    ((n+1).choose (k+1):R)*a (n+1)*hk

theorem BD'_eq_VB' (a u : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) : B' (D' a u) n = V' a (B' u) n := by
  induction n with
  | zero => simp [B',V']
  | succ n ih =>
    rw [V',sum_range_succ]
    change B' (D' a u) (n+1) = V' a (B' u) n + a (n+1)*B' u (n+1)
    rw [←ih (fun k hk => h k (by omega))]
    unfold B' D'
    rw [Finset.mul_sum]
    have padd : ∑ k ∈ range n, (-1:R)^k * n.choose (k+1) * (a (k+1)*u (k+1)) =
      ∑ k ∈ range (n+1), (-1:R)^k * n.choose (k+1) * (a (k+1)*u (k+1)) := by
      rw [sum_range_succ]; simp
    rw [padd, ←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hkey := invChoose a (h n (by omega)) (h k (mem_range.mp hk))
    have hsum := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ n k)
    push_cast at hsum
    linear_combination ((-1:R)^k)*a (k+1)*u (k+1)*hsum + ((-1:R)^k)*u (k+1)*hkey

private theorem nParts (a s : ℕ → R) (n : ℕ) :
    ∑ k ∈ range n, (a k-a (k+1))*s (k+1) =
      (∑ k ∈ range n, a k*(s (k+1)-s k)) + a 0*s 0 - a n*s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring

theorem BV'_eq_DB' (a u : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) : B' (V' a u) n = D' a (B' u) n := by
  cases n with
  | zero => simp [B',D']
  | succ n =>
    let w (k : ℕ) : R := (-1:R)^k*(n.choose k:R)
    have hw (k : ℕ) : (-1:R)^k*((n+1).choose (k+1):R) = w k-w (k+1) := by
      dsimp [w]; rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
    have hs (k : ℕ) : V' a u (k+1)-V' a u k = a (k+1)*u (k+1) := by
      rw [V',V',sum_range_succ]; ring
    unfold D' B'
    simp_rw [hw]
    rw [nParts, show w (n+1)=0 by simp [w], zero_mul, sub_zero,
      show V' a u 0=0 by simp [V'], mul_zero, add_zero, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [hs,←hw]
    dsimp [w]
    linear_combination ((-1:R)^k)*u (k+1)*(invChoose a (h n (by omega)) (h k (mem_range.mp hk)))

theorem B'_one_succ (n : ℕ) : B' (fun _ => (1:R)) (n+1) = 1 := by
  have h := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
  have hq := congrArg (Int.castRingHom R) h
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero,
    map_natCast] at hq
  rw [sum_range_succ'] at hq
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hq
  unfold B'
  simp only [mul_one]
  simp only [pow_succ, mul_neg, mul_one, neg_mul, sum_neg_distrib] at hq
  linear_combination -hq

private theorem vCong {a u v : ℕ → R} {n : ℕ}
    (h : ∀ k < n, u (k+1)=v (k+1)) : V' a u n = V' a v n := by
  apply sum_congr rfl
  intro k hk
  rw [h k (mem_range.mp hk)]

theorem BD2'_at (a u : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) :
    B' (D' a (D' a u)) n = V' a (V' a (B' u)) n := by
  rw [BD'_eq_VB' a _ h]
  apply vCong
  intro k hk
  exact BD'_eq_VB' a u (fun j hj => h j (by omega))

theorem dualTwo (a : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) :
    B' (D' a (D' a (fun _ => 1))) n = V' a (V' a (fun _ => 1)) n := by
  rw [BD2'_at a _ h]
  apply vCong
  intro k hk
  apply vCong
  exact fun j _ => B'_one_succ j

theorem dualFour (a : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1) :
    B' (D' a (D' a (V' a (V' a (fun _ => 1))))) n =
    V' a (V' a (D' a (D' a (fun _ => 1)))) n := by
  rw [BD2'_at a _ h]
  apply vCong
  intro k hk
  apply vCong
  intro j hj
  have hh : ∀ i < j+1, ((i+1:ℕ):R)*a (i+1)=1 := fun i hi => h i (by omega)
  rw [BV'_eq_DB' a _ hh]
  dsimp [D']
  rw [BV'_eq_DB' a _ hh]
  simp [D',B'_one_succ]

def single (a : ℕ → R) (s n : ℕ) : R := ∑ i ∈ range n, a (i+1)^s
def duo (a : ℕ → R) (s t n : ℕ) : R := ∑ j ∈ range n, a (j+1)^t * single a s j
def trio (a : ℕ → R) (s t v n : ℕ) : R := ∑ j ∈ range n, a (j+1)^v * duo a s t j

private theorem vv11 (a : ℕ → R) (n : ℕ) :
    V' a (V' a (fun _ => 1)) n = duo a 1 1 n + single a 2 n := by
  unfold V'
  simp only [mul_one]
  unfold duo
  rw [show single a 2 n = ∑ j ∈ range n, a (j+1)^2 by rfl, ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ]
  simp [single]
  ring

theorem weightFourDuality (a : ℕ → R) {n : ℕ}
    (h : ∀ k < n, ((k+1:ℕ):R)*a (k+1)=1)
    (c : ∀ k < n, (-1:R)^k*(n.choose (k+1):R)= -1) :
    trio a 1 1 2 n + duo a 1 3 n + duo a 2 2 n + duo a 3 1 n + 2*single a 4 n=0 := by
  have hd := dualFour a h
  have lhs : B' (D' a (D' a (V' a (V' a (fun _ => 1))))) n =
      -(trio a 1 1 2 n + duo a 1 3 n + duo a 2 2 n + single a 4 n) := by
    unfold B' D' trio
    change _ = -( (∑ k ∈ range n, _) + (∑ k ∈ range n, a (k+1)^3*single a 1 k)
        + (∑ k ∈ range n, a (k+1)^2*single a 2 k) + (∑ k ∈ range n, a (k+1)^4))
    simp only [←sum_add_distrib,←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [c k (mem_range.mp hk), vv11,show duo a 1 1 (k+1) =
      duo a 1 1 k+a (k+1)^1*single a 1 k by exact sum_range_succ _ _,
      show single a 2 (k+1)=single a 2 k+a (k+1)^2 by exact sum_range_succ _ _]
    ring
  have rhs : V' a (V' a (D' a (D' a (fun _ => 1)))) n = duo a 3 1 n+single a 4 n := by
    unfold V' D' duo
    rw [show single a 4 n = ∑ k ∈ range n, a (k+1)^4 by rfl, ←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [sum_range_succ]
    simp only [mul_one,←pow_succ',←pow_succ,pow_one]
    unfold single
    ring
  rw [lhs,rhs] at hd
  linear_combination -hd
end Modular
end BalaCubic.BinomialDual
end

section
open scoped BigOperators
namespace BalaCubic
noncomputable def pairSum {n : ℕ} {R : Type*} [CommRing R] (f g : Fin n → R) : R :=
  ∑ i, ∑ j, if i < j then f i*g j else 0

theorem pairStuffle {n : ℕ} {R : Type*} [CommRing R] (f g : Fin n → R) :
    pairSum f g + pairSum g f + (∑ i, f i*g i)=(∑ i, f i)*(∑ i, g i) := by
  classical
  unfold pairSum
  rw [Finset.sum_comm (f:=fun i j => if i < j then g i*f j else 0)]
  rw [Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd : f i*g i = ∑ j : Fin n, if i=j then f i*g j else 0 := by simp
  rw [hd,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt,mul_comm]

theorem pairRev {n : ℕ} {R : Type*} [CommRing R] (f g : Fin n → R) :
    pairSum (fun i => f i.rev) (fun i => g i.rev)=pairSum g f := by
  classical
  unfold pairSum
  rw [Finset.sum_comm (f:=fun i j => if i < j then g i*f j else 0)]
  have h : ∀ i : Fin n, (∑ j : Fin n, if i < j then f i.rev*g j.rev else 0) =
      ∑ j : Fin n, if j < i.rev then g j*f i.rev else 0 := by
    intro i
    have k := Equiv.sum_comp (M:=R) (Fin.revPerm (n:=n))
      (fun j => if j < i.rev then g j*f i.rev else 0)
    simpa [Fin.rev_lt_iff,mul_comm] using k
  simp_rw [h]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin n => ∑ j : Fin n, if j < i then g j*f i else 0)

theorem weightFourPairs {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → R)
    (rev : ∀ i, w i.rev= -w i) (h1 : ∑i, w i=0) (h2 : ∑i, w i^2=0)
    (h4 : ∑i, w i^4=0) (htwo : IsUnit (2:R)) :
    pairSum w (fun i => w i^3)=0 ∧ pairSum (fun i => w i^2) (fun i => w i^2)=0 := by
  have h13 := pairStuffle w (fun i => w i^3)
  have h22 := pairStuffle (fun i => w i^2) (fun i => w i^2)
  have hrev := pairRev w (fun i => w i^3)
  have eq : pairSum (fun i => w i.rev) (fun i => (w i.rev)^3)=pairSum w (fun i => w i^3) := by
    simp [pairSum,rev,pow_succ]
  rw [eq] at hrev
  rw [←hrev,h1,zero_mul] at h13
  rw [h2,zero_mul] at h22
  have hw1 (i : Fin n) : w i * w i^3 = w i^4 := by ring
  have hw2 (i : Fin n) : w i^2*w i^2 = w i^4 := by ring
  simp_rw [hw1] at h13
  simp_rw [hw2] at h22
  rw [h4,add_zero] at h13 h22
  constructor <;> apply htwo.mul_right_injective
  · linear_combination h13
  · linear_combination h22
end BalaCubic
end

section
namespace BalaCubic
open scoped BigOperators

theorem finStrictPrefixSum {R : Type*} [AddCommMonoid R] (f : ℕ→R) {k n : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ i ∈ Finset.range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0),←Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem strictPair {R : Type*} [CommRing R] (w : ℕ→R) (a b n : ℕ) :
    strictWord w [a,b] n = pairSum (fun i : Fin n => w i.val^b) (fun j => w j.val^a) := by
  unfold pairSum
  rw [Finset.sum_comm]
  simp only [strictWord,mul_one]
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [←finStrictPrefixSum (fun i => w i^b) (Nat.le_of_lt j.isLt), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = if i.val < j.val then _ else _
  split <;> simp_all [mul_comm]

end BalaCubic
end

section
namespace BalaCubic
open scoped BigOperators

/-- The complete inverse-power sum, indexed by the integers from one to p-1. -/
theorem harmonicSum_field (p s : ℕ) [Fact p.Prime] (hs : 0 < s) (hsp : s < p-1) :
    (∑ i : Fin (p-1), (((i.val+1 : ℕ) : ZMod p)⁻¹)^s) = 0 := by
  have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) s (by simpa using hsp)
  have hi := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^s)
  change (∑ x : ZMod p, x⁻¹^s) = _ at hi
  have hall := hi.trans h
  cases p with
  | zero => omega
  | succ n =>
    let f : Fin (n+1) → ZMod (n+1) := fun i => ((i.val : ZMod (n+1))⁻¹)^s
    let e := (ZMod.finEquiv (n+1)).toEquiv
    have hf (i : Fin (n+1)) : f i = (e i)⁻¹^s :=
      congrArg (fun z : ZMod (n+1) => z⁻¹^s) (ZMod.natCast_zmod_val (e i))
    have hsum : (∑ i, f i) = 0 := by
      simp only [hf]
      exact (Equiv.sum_comp e (fun z => z⁻¹^s)).trans hall
    rw [Fin.sum_univ_succ] at hsum
    simpa [f, Nat.ne_of_gt hs] using hsum

/-- Descending from a prime power preserves the inverses of each denominator in the block. -/
theorem cast_reciprocal (p m : ℕ) [hp : Fact p.Prime] (hm : 0 < m) (i : Fin (p-1)) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)
      (((i.val+1 : ℕ) : ZMod (p^m))⁻¹) = (((i.val+1 : ℕ) : ZMod p)⁻¹) := by
  have hlt : i.val+1 < p := by have := i.isLt; omega
  have hcop := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i.val) hlt)).symm
  have hi := congrArg (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p))
    (ZMod.coe_mul_inv_eq_one (i.val+1) (hcop.pow_right m))
  rw [map_mul, map_natCast, map_one] at hi
  exact (ZMod.inv_eq_of_mul_eq_one p _ _ hi).symm

theorem dvd_of_zero_reduction (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (S : ZMod (p^m))
    (hS : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) S=0) : (p : ZMod (p^m)) ∣ S := by
  change (ZMod.cast S : ZMod p) = 0 at hS
  rw [ZMod.cast_eq_val] at hS
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff S.val p).mp hS
  refine ⟨(c : ZMod (p^m)), ?_⟩
  rw [← ZMod.natCast_zmod_val S, hc, Nat.cast_mul]

theorem harmonicSum_primePower_dvd (p m s : ℕ) [Fact p.Prime] (hm : 0 < m)
    (hs : 0 < s) (hsp : s < p-1) :
    (p : ZMod (p^m)) ∣ ∑ i : Fin (p-1), (((i.val+1 : ℕ) : ZMod (p^m))⁻¹)^s := by
  apply dvd_of_zero_reduction p m hm
  simp only [map_sum, map_pow, cast_reciprocal p m hm]
  exact harmonicSum_field p s hs hsp
end BalaCubic
end

section
namespace BalaCubic

noncomputable def invBlockPair (p modulus a b : ℕ) : ZMod modulus :=
  pairSum (fun i : Fin (p-1) => (((i.val+1 : ℕ) : ZMod modulus)⁻¹)^a)
    (fun i : Fin (p-1) => (((i.val+1 : ℕ) : ZMod modulus)⁻¹)^b)

theorem pairFieldFour (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    invBlockPair p p 1 3 = 0 ∧ invBlockPair p p 3 1 = 0 ∧ invBlockPair p p 2 2 = 0 := by
  let w (i : Fin (p-1)) : ZMod p := ((i.val+1 : ℕ) : ZMod p)⁻¹
  have rev (i : Fin (p-1)) : w i.rev = -w i := by
    have hi : i.rev.val+1+(i.val+1)=p := by rw [Fin.val_rev]; have := i.isLt; omega
    have hc := congrArg (fun a : ℕ => (a : ZMod p)) hi
    rw [Nat.cast_add, ZMod.natCast_self] at hc
    have he := eq_neg_of_add_eq_zero_left hc
    dsimp only [w]
    rw [he,inv_neg]
  have h1 : (∑ i, w i)=0 := by simpa only [pow_one,w] using harmonicSum_field p 1 (by decide) (by omega)
  have h2 := harmonicSum_field p 2 (by decide) (by omega)
  have h4 := harmonicSum_field p 4 (by decide) (by omega)
  have hu : IsUnit (2:ZMod p) := isUnit_iff_ne_zero.mpr (by
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  obtain ⟨h13,h22⟩ := weightFourPairs w rev h1 h2 h4 hu
  have hrev := pairRev w (fun i => w i^3)
  have h31 : pairSum (fun i => w i^3) w = 0 := by
    rw [←hrev]
    simpa [pairSum,rev,pow_succ] using h13
  simpa only [invBlockPair,pow_one,w] using And.intro h13 (And.intro h31 h22)

theorem map_invBlockPair (p m a b : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) (invBlockPair p (p^m) a b) =
      invBlockPair p p a b := by
  classical
  simp only [invBlockPair,pairSum,map_sum,apply_ite,map_mul,map_pow,cast_reciprocal p m hm,map_zero]

theorem pairPrimePowerFour (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (h7 : 7 ≤ p) :
    (p : ZMod (p^m)) ∣ invBlockPair p (p^m) 1 3 ∧
    (p : ZMod (p^m)) ∣ invBlockPair p (p^m) 3 1 ∧
    (p : ZMod (p^m)) ∣ invBlockPair p (p^m) 2 2 := by
  obtain ⟨h13,h31,h22⟩ := pairFieldFour p h7
  refine ⟨dvd_of_zero_reduction p m hm _ ?_,dvd_of_zero_reduction p m hm _ ?_,
    dvd_of_zero_reduction p m hm _ ?_⟩ <;> rw [map_invBlockPair] <;> assumption

end BalaCubic
end

section
open scoped BigOperators
namespace BalaCubic

theorem signedChooseProduct (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (k : ℕ) (hk : k < p) :
    ((-1:ZMod (p^m))^k)*((p-1).choose k:ZMod (p^m)) =
      ∏ j ∈ Finset.range k, (1-(p:ZMod (p^m))*((j+1 : ℕ):ZMod (p^m))⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : IsUnit ((k+1:ℕ):ZMod (p^m)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).2
      (Nat.not_dvd_of_pos_of_lt (by omega) hk)
    have hinv := ZMod.mul_inv_of_unit _ hu
    have h := congrArg (fun t : ℕ => (t:ZMod (p^m))) (Nat.choose_succ_right_eq (p-1) k)
    push_cast [Nat.cast_sub (show k ≤ p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega)] at h
    rw [Finset.prod_range_succ,←ih (by omega),pow_succ]
    apply hu.mul_right_injective
    push_cast at *
    linear_combination -((-1:ZMod (p^m))^k)*h+
      (p:ZMod (p^m))*(-1)^k*((p-1).choose k:ZMod (p^m))*hinv

theorem truncatedProduct {R : Type*} [CommRing R] (P : R) (w : ℕ → R) (k : ℕ) :
    ∃ a : R, ∏ i ∈ Finset.range k, (1-P*w i) =
      1-P*(∑ i ∈ Finset.range k, w i)+
      P^2*(∑ j ∈ Finset.range k, (∑ i ∈ Finset.range j, w i)*w j)+P^3*a := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a*(1-P*w k)-(∑ j ∈ Finset.range k, (∑ i ∈ Finset.range j, w i)*w j)*w k,?_⟩
    rw [Finset.prod_range_succ, ha,Finset.sum_range_succ,Finset.sum_range_succ]
    ring
end BalaCubic
end

section
namespace BalaCubic
open BinomialDual.Modular

theorem field112 (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    strictWord (fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹) [2,1,1] (p-1)=0 := by
  let a (i : ℕ) : ZMod p := (i : ZMod p)⁻¹
  let w (i : ℕ) : ZMod p := a (i+1)
  have hrec (k : ℕ) (hk : k < p-1) : ((k+1 : ℕ):ZMod p)*a (k+1) = 1 := by
    apply mul_inv_cancel₀
    exact (ZMod.natCast_eq_zero_iff (k+1) p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hsig (k : ℕ) (hk : k < p-1) : (-1:ZMod p)^k*((p-1).choose (k+1): ZMod p) = -1 := by
    have h := signedChooseProduct p 1 hp.out (by decide) (k+1) (by omega)
    rw [pow_one p] at h
    simp only [ZMod.natCast_self,zero_mul,sub_zero,Finset.prod_const_one,pow_succ] at h
    linear_combination -h
  have H := weightFourDuality a hrec hsig
  have HH : strictWord w [2,1,1] (p-1)+strictWord w [3,1] (p-1)+
      strictWord w [2,2] (p-1)+strictWord w [1,3] (p-1)+2*strictWord w [4] (p-1)=0 := by
    simpa only [strictWord,trio,duo,single,w,mul_one] using H
  have h4 : strictWord w [4] (p-1)=0 := by
    simp only [strictWord,mul_one]
    rw [←Fin.sum_univ_eq_sum_range]
    exact harmonicSum_field p 4 (by decide) (by omega)
  have Hpair (i j : ℕ) : strictWord w [j,i] (p-1)=invBlockPair p p i j :=
    strictPair w j i (p-1)
  obtain ⟨h13,h31,h22⟩ := pairFieldFour p h7
  rw [Hpair 1 3,Hpair 2 2,Hpair 3 1,h13,h22,h31,h4] at HH
  simpa only [add_zero,mul_zero] using HH

theorem strictMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (b : ℕ → S) (l : List ℕ) (n : ℕ)
    (h : ∀ k < n, f (a k) = b k) :
    f (strictWord a l n) = strictWord b l n := by
  induction l generalizing n with
  | nil => simp [strictWord]
  | cons s l ih =>
    simp only [strictWord,map_sum,map_mul,map_pow]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [h k hkn,ih k (fun i hi => h i (by omega))]

theorem primePower112 (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (h7 : 7 ≤ p) :
    (p : ZMod (p^m)) ∣ strictWord (fun i : ℕ => ((i+1 : ℕ) : ZMod (p^m))⁻¹) [2,1,1] (p-1) := by
  apply dvd_of_zero_reduction p m hm
  have h := strictMap (ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p))
    (fun i : ℕ => ((i+1 : ℕ) : ZMod (p^m))⁻¹)
    (fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹) [2,1,1] (p-1)
    (fun k hk => cast_reciprocal p m hm ⟨k,hk⟩)
  rw [h,field112 p h7]
end BalaCubic
end

section
namespace BalaCubic
open scoped BigOperators

noncomputable def reciprocal (p : ℕ) (i : Fin (p-1)) : ZMod (p^5) :=
  ((i.val+1 : ℕ) : ZMod (p^5))⁻¹

noncomputable def harmonicFive (p s : ℕ) : ZMod (p^5) := ∑ i : Fin (p-1), reciprocal p i ^ s

theorem reciprocalComplement (p : ℕ) (hp : p.Prime) (i : Fin (p-1)) :
    reciprocal p i + reciprocal p i.rev = (p : ZMod (p^5))*reciprocal p i*reciprocal p i.rev := by
  have hi (k : Fin (p-1)) : (((k.val+1 : ℕ) : ZMod (p^5)))*reciprocal p k=1 := by
    apply ZMod.mul_inv_of_unit
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5)).mpr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := k.isLt; omega)
  have hc : i.val+1+(i.rev.val+1)=p := by rw [Fin.val_rev]; have := i.isLt; omega
  have hc' := congrArg (fun a : ℕ => (a : ZMod (p^5))) hc
  push_cast at hc'
  rw [←hc']
  have ha := hi i
  have hb := hi i.rev
  push_cast at ha hb
  linear_combination -reciprocal p i.rev * ha - reciprocal p i * hb

theorem weightedReflection {R : Type*} [CommRing R] (P x y : R)
    (zero5 : P^5=0) (h : x+y=P*x*y) :
    P*(x+y)+P^2*x^2+P^3*x^3+P^4*x^4=0 ∧
    P^3*(x^3+y^3+3*P*x^4)=0 := by
  constructor
  · linear_combination (P+P^2*x+P^3*x^2+P^4*x^3)*h + x^4*y*zero5
  · have hy : y = -x-P*x^2+P^2*x^2*y := by linear_combination (1+P*x)*h
    rw [show y^3=(-x-P*x^2+P^2*x^2*y)^3 from congrArg (fun a:R => a^3) hy]
    have hz (n : ℕ) (hn : 5 ≤ n) : P^n=0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add,zero5,zero_mul]
    ring_nf
    simp [hz 5 (by decide),hz 6 (by decide),hz 7 (by decide),hz 8 (by decide),hz 9 (by decide)]

theorem sumReflection (p : ℕ) (hp : p.Prime) :
    let P := (p : ZMod (p^5))
    2*P*harmonicFive p 1+P^2*harmonicFive p 2+P^3*harmonicFive p 3+P^4*harmonicFive p 4=0 ∧
    2*P^3*harmonicFive p 3+3*P^4*harmonicFive p 4=0 := by
  let P := (p : ZMod (p^5))
  have hn : P^5=0 := by dsimp [P]; rw [← Nat.cast_pow, ZMod.natCast_self]
  have h (i : Fin (p-1)) := weightedReflection P (reciprocal p i) (reciprocal p i.rev) hn (reciprocalComplement p hp i)
  have perm (s : ℕ) : (∑ i : Fin (p-1), reciprocal p i.rev^s) = harmonicFive p s :=
    Equiv.sum_comp Fin.revPerm (fun i => reciprocal p i^s)
  have h1 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (h i).1)
  have h3 := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (h i).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero,←Finset.mul_sum] at h1 h3
  change _ ∧ _
  have e := perm 1
  simp only [pow_one,harmonicFive] at e
  rw [e] at h1
  rw [perm 3] at h3
  dsimp [harmonicFive] at *
  simp only [pow_one] at *
  constructor
  · linear_combination h1
  · linear_combination h3
theorem scalarReflection (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p)
    (h4 : (p:ZMod (p^5)) ∣ harmonicFive p 4) :
    (p:ZMod (p^5))^3 * harmonicFive p 3=0 ∧
    2*(p:ZMod (p^5))*harmonicFive p 1= -(p:ZMod (p^5))^2*harmonicFive p 2 := by
  let P := (p:ZMod (p^5))
  have hn : P^5=0 := by dsimp [P]; rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨t,ht⟩ := h4
  have hv : P^4*harmonicFive p 4=0 := by
    rw [ht]; change P^4*(P*t)=0; rw [←mul_assoc,←pow_succ,hn,zero_mul]
  have htwo : IsUnit (2:ZMod (p^5)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5) (a:=2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨a,b⟩ := sumReflection p hp
  have h3 : P^3*harmonicFive p 3=0 := by
    apply htwo.mul_right_injective
    change 2*(P^3*harmonicFive p 3)=2*0
    linear_combination b-3*hv
  exact ⟨h3,by linear_combination a-h3-hv⟩
end BalaCubic
end

section
open scoped BigOperators
namespace BalaCubic
theorem primeScalarWords (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
   let P := (p:ZMod (p^5))
   let w := reciprocal p
   let h := harmonicFive p
   2*P*h 1= -P^2*h 2 ∧ P^3*h 3=0 ∧ P^4*h 4=0 ∧
   P^2*(h 1)^2=0 ∧ 2*P^2*pairSum w w= -P^2*h 2 ∧
   P^3*(pairSum w (fun i => w i^2)+pairSum (fun i => w i^2) w)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let P := (p:ZMod (p^5))
  let w := reciprocal p
  let h := harmonicFive p
  have hn : P^5=0 := by dsimp [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have htwo : IsUnit (2:ZMod (p^5)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5) (a:=2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have field (s:ℕ) (hs:0 < s) (hsp:s < p-1) : P ∣ h s :=
    harmonicSum_primePower_dvd p 5 s (by decide) hs hsp
  obtain ⟨h3,hr⟩ := scalarReflection p hp h7 (field 4 (by decide) (by omega))
  obtain ⟨b,hb⟩ := field 2 (by decide) (by omega)
  obtain ⟨a,ha⟩ := field 1 (by decide) (by omega)
  obtain ⟨c,hc⟩ := field 4 (by decide) (by omega)
  change 2*P*h 1= -P^2*h 2 at hr
  have hh4 : P^4*h 4=0 := by rw [hc,←mul_assoc,←pow_succ,hn,zero_mul]
  have hh11 : P^2*(h 1)^2=0 := by
    apply htwo.mul_right_injective
    apply htwo.mul_right_injective
    have eq := congrArg (fun z : ZMod (p^5) => z^2) hr
    change (2*P*h 1)^2=(-(P^2)*(h 2))^2 at eq
    rw [hb] at eq
    linear_combination eq + (P*b^2)*hn
  have hh12 : P^3*(h 1*h 2)=0 := by rw [ha,hb]; linear_combination (a*b)*hn
  have h11 := pairStuffle w w
  have h12 := pairStuffle w (fun i => w i^2)
  have e (i : Fin (p-1)) : w i*w i=w i^2 := by ring
  have f (i : Fin (p-1)) : w i*w i^2=w i^3 := by ring
  simp_rw [e] at h11
  simp_rw [f] at h12
  have one : ∑ i, w i = h 1 := by simp [h,harmonicFive,w]
  rw [one] at h11 h12
  change pairSum w w+pairSum w w+h 2 = h 1*h 1 at h11
  change pairSum w (fun i => w i^2)+pairSum (fun i => w i^2) w+h 3 = h 1*h 2 at h12
  change P^3*h 3=0 at h3
  refine ⟨hr,h3,hh4,hh11,?_,?_⟩
  · linear_combination P^2*h11 + hh11
  · linear_combination P^3*h12 + hh12 - h3
end BalaCubic
end

section
namespace BalaCubic

theorem strictNewton {R : Type*} [CommRing R] (w : ℕ→R) (n : ℕ) :
    let W := fun s => strictWord w s n
    2*W [1,1] = W [1] ^ 2-W [2] ∧
    6*W [1,1,1] = W [1] ^ 3-3*W [1]*W [2]+2*W [3] ∧
    24*W [1,1,1,1] = W [1] ^ 4-6*W [1] ^ 2*W [2]+3*W [2] ^ 2+
       8*W [1]*W [3]-6*W [4] := by
  dsimp only
  induction n with
  | zero => simp [strictWord]
  | succ n ih =>
    obtain ⟨e2,e3,e4⟩ := ih
    simp only [strictStep,show strictWord w [] n = 1 from rfl,mul_one,pow_one]
    refine ⟨?_,?_,?_⟩
    · linear_combination e2
    · linear_combination e3+3*w n*e2
    · linear_combination e4+4*w n*e3
end BalaCubic
end

section
namespace BalaCubic

theorem fieldFourWords (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p)
    (l : List ℕ) (hl : l ∈ [[4],[3,1],[1,3],[2,2],[2,1,1],[1,2,1],[1,1,2],[1,1,1,1]]) :
    strictWord (fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹) l (p-1)=0 := by
  let w := fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹
  let W := fun s => strictWord w s (p-1)
  change W l = 0
  have single (s : ℕ) (hs : 0 < s) (hn : s < p-1) : W [s] = 0 := by
    simp only [W,strictWord,mul_one]
    rw [← Fin.sum_univ_eq_sum_range]
    exact harmonicSum_field p s hs hn
  have h1 := single 1 (by decide) (by omega)
  have h4 := single 4 (by decide) (by omega)
  obtain ⟨ha,hb,hc⟩ := pairFieldFour p h7
  have pair (i j : ℕ) : W [j,i] = invBlockPair p p i j := strictPair w j i (p-1)
  have h31 := (pair 1 3).trans ha
  have h13 := (pair 3 1).trans hb
  have h22 := (pair 2 2).trans hc
  have h211 : W [2,1,1] = 0 := field112 p h7
  have sh := strictThree w 1 2 1 (p-1)
  change W [1]*W [2,1] = W [1,2,1]+W [2,1,1]+W [2,1,1]+W [3,1]+W [2,2] at sh
  rw [h1,h211,h31,h22] at sh
  have h121 : W [1,2,1] = 0 := by simpa using sh.symm
  have sh' := strictThree w 1 1 2 (p-1)
  change W [1]*W [1,2] = W [1,1,2]+W [1,1,2]+W [1,2,1]+W [2,2]+W [1,3] at sh'
  rw [h1,h121,h22,h13] at sh'
  have hn (s : ℕ) (hs : 0 < s) (hp' : s < p) : (s : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff s p).not.mpr (Nat.not_dvd_of_pos_of_lt hs hp')
  have h112 : W [1,1,2] = 0 := by
    apply (mul_eq_zero.mp (show (2:ZMod p)*W [1,1,2]=0 by linear_combination -sh')).resolve_left
    exact hn 2 (by decide) (by omega)
  have sh4 := strictFour w 1 1 1 1 (p-1)
  change W [1]*W [1,1,1]=W [1,1,1,1]+W [1,1,1,1]+W [1,1,1,1]+W [1,1,1,1]+W [2,1,1]+W [1,2,1]+W [1,1,2] at sh4
  rw [h1,h211,h121,h112] at sh4
  have h1111 : W [1,1,1,1]=0 := by
    apply (mul_eq_zero.mp (show (4:ZMod p)*W [1,1,1,1]=0 by linear_combination -sh4)).resolve_left
    exact hn 4 (by decide) (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem primeWeightedVanishing (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    let P := (p : ZMod (p^5))
    let W := fun l => strictWord (fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹) l (p-1)
    P^3*W [1,1,1] = 0 ∧ ∀ l ∈ [[4],[3,1],[1,3],[2,2],[2,1,1],[1,2,1],[1,1,2],[1,1,1,1]], P^4*W l=0 := by
  let P := (p : ZMod (p^5))
  let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
  let W := fun l => strictWord w l (p-1)
  change P^3*W [1,1,1]=0 ∧ _
  have nilp : P^5=0 := by dsimp [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have sing (s : ℕ) : W [s]=harmonicFive p s := by
    simp only [W,strictWord,mul_one,harmonicFive]
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  have dv (s : ℕ) (hs : 0 < s) (hn : s < p-1) : P ∣ W [s] := by
    rw [sing]
    exact harmonicSum_primePower_dvd p 5 s (by decide) hs hn
  constructor
  · obtain ⟨a,ha⟩ := dv 1 (by decide) (by omega)
    obtain ⟨b,hb⟩ := dv 2 (by decide) (by omega)
    have h3 : P^3 * W [3]=0 := by rw [sing]; exact (primeScalarWords p hp.out h7).2.1
    have h6 : IsUnit (6:ZMod (p^5)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide : 0 < 5) (a:=6)).mpr
       (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    apply h6.mul_right_injective
    obtain ⟨_,e,_⟩ := strictNewton w (p-1)
    change 6*W [1,1,1]=W [1] ^ 3-3*W [1]*W [2]+2*W [3] at e
    rw [ha,hb] at e
    linear_combination P^3*e + (P*a^3-3*a*b)*nilp + 2*h3
  · intro l hl
    have hred := strictMap (ZMod.castHom (dvd_pow_self p (by decide : (5:ℕ)≠0)) (ZMod p)) w
        (fun i : ℕ => ((i+1 : ℕ) : ZMod p)⁻¹) l (p-1) (fun k hk => cast_reciprocal p 5 (by decide) ⟨k,hk⟩)
    have h := dvd_of_zero_reduction p 5 (by decide) (W l) (hred.trans (fieldFourWords p h7 l hl))
    obtain ⟨j,hj⟩ := h
    change P^4*W l=0
    rw [hj]; change P^4*(P*j)=0
    rw [←mul_assoc,←pow_succ,nilp,zero_mul]
end BalaCubic
end

section
namespace BalaCubic
open scoped BigOperators

theorem weightedBinomialTwo {R : Type*} [CommRing R] (P : R) (w c : ℕ→R) (n : ℕ)
    (nil : P^5=0) (hc : ∀ k < n, c k= -(∏ i ∈ Finset.range (k+1), (1-P*w i))) :
    P^2*(∑ k ∈ Finset.range n, c k*w k^2) =
    -P^2*strictWord w [2] n +
     P^3*(strictWord w [2,1] n +strictWord w [3] n)-
     P^4*(strictWord w [2,1,1] n+strictWord w [3,1] n) := by
  have term (k:ℕ) (hk:k < n) : P^2*(c k*w k^2) = -P^2*(w k^2)+
      P^3*(w k^2*strictWord w [1] k +w k^3)-
      P^4*(w k^2*strictWord w [1,1] k+w k^3*strictWord w [1] k) := by
    obtain ⟨e,he⟩ := truncatedProduct P w (k+1)
    rw [hc k hk,he]
    simp only [strictWord,pow_one,mul_one]
    rw [Finset.sum_range_succ (fun i => w i),
      Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range j, w i)*w j)]
    have comm (j : ℕ) : (∑ i ∈ Finset.range j, w i)*w j = w j*(∑ i ∈ Finset.range j, w i) := mul_comm _ _
    simp_rw [comm]
    linear_combination -(w k^2*e)*nil
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => term k (Finset.mem_range.mp hk))]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,strictWord,pow_one,mul_one]

theorem identifyOrdered12 {R : Type*} [CommRing R] (P : R) (w c : ℕ→R) (n : ℕ)
    (nil : P^5=0) (hc : ∀ k < n, c k= -(∏ i ∈ Finset.range (k+1), (1-P*w i)))
    (dual : (∑ k ∈ Finset.range n, c k*w k^2)=strictWord w [1,1] n+strictWord w [2] n)
    (h11 : 2*P^2*strictWord w [1,1] n= -P^2*strictWord w [2] n)
    (h3 : P^3*strictWord w [3] n=0) (h112 : P^4*strictWord w [2,1,1] n=0)
    (h13 : P^4*strictWord w [3,1] n=0) :
    2*P^3*strictWord w [2,1] n = 3*P^2*strictWord w [2] n := by
  have h := weightedBinomialTwo P w c n nil hc
  rw [dual] at h
  linear_combination -2*h + h11 - 2*h3 + 2*h112 + 2*h13
end BalaCubic
end

section
namespace BalaCubic
open BinomialDual.Modular

theorem weightedOrdered12 (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    let P := (p : ZMod (p^5))
    let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
    2*P^3*strictWord w [2,1] (p-1)=3*P^2*strictWord w [2] (p-1) := by
  let P := (p : ZMod (p^5))
  let a := fun i : ℕ => (i : ZMod (p^5))⁻¹
  let w := fun i : ℕ => a (i+1)
  let c := fun i : ℕ => (-1:ZMod (p^5))^i*((p-1).choose (i+1):ZMod (p^5))
  have nil : P^5=0 := by dsimp [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hc (k : ℕ) (hk : k < p-1) : c k= -(∏ i ∈ Finset.range (k+1), (1-P*w i)) := by
    have h := signedChooseProduct p 5 hp.out (by decide) (k+1) (by omega)
    dsimp [c,P,w,a]
    rw [pow_succ (-1 : ZMod (p^5)) k] at h
    linear_combination -h
  have inv (k : ℕ) (hk : k < p-1) : ((k+1:ℕ):ZMod (p^5))*a (k+1)=1 := by
    apply ZMod.mul_inv_of_unit
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide : 0 < 5)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have dual := dualTwo a inv
  have heq : (∑ k ∈ Finset.range (p-1), c k*w k^2)=strictWord w [1,1] (p-1)+strictWord w [2] (p-1) := by
    have hl : B' (D' a (D' a (fun _ => 1))) (p-1) = ∑ k ∈ Finset.range (p-1), c k*w k^2 := by
      unfold B' D'
      apply Finset.sum_congr rfl
      intro k _
      simp [c,w,pow_two]
    have hr : V' a (V' a (fun _ => 1)) (p-1)=strictWord w [1,1] (p-1)+strictWord w [2] (p-1) := by
      simp only [V',strictWord,pow_one,mul_one,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_range_succ]
      dsimp [w]
      ring
    exact hl.symm.trans (dual.trans hr)
  obtain ⟨_,h3,_,_,h11,_⟩ := primeScalarWords p hp.out h7
  have singleEq (s : ℕ) : strictWord w [s] (p-1)=harmonicFive p s := by
    simp only [strictWord,mul_one,harmonicFive]
    rw [←Fin.sum_univ_eq_sum_range]
    rfl
  have hpair : strictWord w [1,1] (p-1)=pairSum (reciprocal p) (reciprocal p) := by
    have one (i : Fin (p-1)) : w i.val^1 = reciprocal p i := by rw [pow_one]; rfl
    rw [strictPair]; simp only [one]
  have kill (S : ZMod (p^5)) (h : P ∣ S) : P^4*S=0 := by
    obtain ⟨j,rfl⟩ := h
    rw [←mul_assoc,←pow_succ,nil,zero_mul]
  have h13 : P^4*strictWord w [3,1] (p-1)=0 := by
    rw [strictPair]
    apply kill
    exact (pairPrimePowerFour p 5 (by decide) h7).1
  apply identifyOrdered12 P w c (p-1) nil hc heq
  · rw [hpair,singleEq]; exact h11
  · rw [singleEq]; exact h3
  · exact kill _ (primePower112 p 5 (by decide) h7)
  · exact h13

theorem weightedOrdered21 (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    let P := (p : ZMod (p^5))
    let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
    2*P^3*strictWord w [1,2] (p-1)= -(3*P^2*strictWord w [2] (p-1)) := by
  let P := (p : ZMod (p^5))
  let w := fun i : ℕ => ((i+1 : ℕ) : ZMod (p^5))⁻¹
  have h12 := weightedOrdered12 p h7
  change 2*P^3*strictWord w [2,1] (p-1)= _ at h12
  have hpair := (primeScalarWords p hp.out h7).2.2.2.2.2
  have hsum : P^3*(strictWord w [2,1] (p-1) + strictWord w [1,2] (p-1))=0 := by
    rw [strictPair w 2 1,strictPair w 1 2]
    have one (i : Fin (p-1)) : w i.val^1 = reciprocal p i := by rw [pow_one]; rfl
    simp only [one]; exact hpair
  change 2*P^3*strictWord w [1,2] (p-1)= -(3*P^2*strictWord w [2] (p-1))
  linear_combination 2*hsum-h12

end BalaCubic
end

section
namespace BalaCubic

abbrev basePrime (p : ℕ) : ZMod (p^5) := (p : ZMod (p^5))
noncomputable def baseRecip (p i : ℕ) : ZMod (p^5) := ((i+1 : ℕ) : ZMod (p^5))⁻¹
abbrev baseLength (p : ℕ) : ℕ := p-1
noncomputable def baseWord (p : ℕ) (l : List ℕ) : ZMod (p^5) :=
  strictWord (baseRecip p) l (baseLength p)
noncomputable def baseDefect (p : ℕ) : ZMod (p^5) := basePrime p*baseWord p [1]

theorem baseWord_single (p s : ℕ) : baseWord p [s] = harmonicFive p s := by
  simp only [baseWord,baseLength,strictWord,mul_one,harmonicFive]
  rw [←Fin.sum_univ_eq_sum_range]
  rfl

theorem primeFiveCoefficients (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    let P := basePrime p
    let K := baseDefect p
    let W := baseWord p
    P*W [1]=K ∧ P^2*W [2] = -2*K ∧ P^2*W [1,1]=K ∧
    P^3*W [2,1]= -3*K ∧ P^3*W [1,2]=3*K ∧ P^3 ∣ K := by
  let P := basePrime p
  let K := baseDefect p
  let W := baseWord p
  have two : IsUnit (2 : ZMod (p^5)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (by decide : 0 < 5) (a:=2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨hr,_,_,_,h11,_⟩ := primeScalarWords p hp.out h7
  have hr' : 2*K = -P^2*W [2] := by
    change 2*(P*baseWord p [1]) = -P^2*baseWord p [2]
    rw [baseWord_single,baseWord_single,←mul_assoc]
    exact hr
  have h11' : 2*P^2*W [1,1]= -P^2*W [2] := by
    have pair : W [1,1]=pairSum (reciprocal p) (reciprocal p) := by
      have one (i : Fin (p-1)) : baseRecip p i.val^1 = reciprocal p i := by rw [pow_one]; rfl
      change strictWord _ [1,1] (p-1)=_
      rw [strictPair]; simp only [one]
    rw [pair,show W [2]=harmonicFive p 2 from baseWord_single p 2]
    exact h11
  have h12 := weightedOrdered12 p h7
  have h21 := weightedOrdered21 p h7
  change 2*P^3*W [2,1]=3*P^2*W [2] at h12
  change 2*P^3*W [1,2]= -(3*P^2*W [2]) at h21
  have hdiv : P ∣ W [2] := by
    change P ∣ baseWord p [2]
    rw [baseWord_single]
    exact harmonicSum_primePower_dvd p 5 2 (by decide) (by decide) (by omega)
  obtain ⟨x,hx⟩ := hdiv
  have hu := ZMod.mul_inv_of_unit (2:ZMod (p^5)) two
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · change P^2*W [2] = -2*K
    linear_combination hr'
  · apply two.mul_right_injective
    change 2*(P^2*W [1,1])=2*K
    linear_combination h11'-hr'
  · apply two.mul_right_injective
    change 2*(P^3*W [2,1])=2*(-3*K)
    linear_combination h12+3*hr'
  · apply two.mul_right_injective
    change 2*(P^3*W [1,2])=2*(3*K)
    linear_combination h21-3*hr'
  · refine ⟨-((2:ZMod (p^5))⁻¹)*x,?_⟩
    change K=P^3*(-((2:ZMod (p^5))⁻¹)*x)
    apply two.mul_right_injective
    rw [hx] at hr'
    linear_combination hr'+P^3*x*hu
end BalaCubic
end

section
namespace BalaCubic

theorem primeModEndpoints (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) :
    modTransfer 1 (modOrbit (basePrime p) (baseRecip p) (p-1)) 0 = 7+33*baseDefect p ∧
    modOrbit (-(basePrime p)) (baseRecip p) (p-1) 0 = 1+9*baseDefect p := by
  let P := basePrime p
  let W := baseWord p
  let K := baseDefect p
  have nil : P^5=0 := by dsimp [P,basePrime]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have negnil : (-P)^5=0 := by rw [show (-P)^5= -(P^5) by ring,nil,neg_zero]
  obtain ⟨h1,h2,h11,h21,h12,_⟩ := primeFiveCoefficients p h7
  obtain ⟨h111,hfour⟩ := primeWeightedVanishing p h7
  change P*W [1]=K at h1
  change P^2*W [2]= -2*K at h2
  change P^2*W [1,1]=K at h11
  change P^3*W [2,1]= -3*K at h21
  change P^3*W [1,2]=3*K at h12
  change P^3*W [1,1,1]=0 at h111
  have vanish (l : List ℕ) (hl : l ∈ [[4],[3,1],[1,3],[2,2],[2,1,1],[1,2,1],[1,1,2],[1,1,1,1]]) :
    P^4*W l=0 := hfour l hl
  have v22 := vanish [2,2] (by decide)
  have v31 := vanish [3,1] (by decide)
  have v112 := vanish [1,1,2] (by decide)
  have v121 := vanish [1,2,1] (by decide)
  have v211 := vanish [2,1,1] (by decide)
  have v1111 := vanish [1,1,1,1] (by decide)
  have foldW (l : List ℕ) : strictWord (baseRecip p) l (p-1) = W l := rfl
  change modTransfer 1 (modOrbit P _ _) 0=7+33*K ∧ modOrbit (-P) _ _ 0=1+9*K
  rw [orbitFour P nil, orbitFour (-P) negnil]
  have hn2 : (-P)^2=P^2 := by ring
  have hn3 : (-P)^3= -(P^3) := by ring
  have hn4 : (-P)^4=P^4 := by ring
  constructor <;> simp only [modTransfer,wordVector,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
    hn2,hn3,hn4,pow_one,neg_mul,foldW,h1,h2,h11,h21,h12,h111,
    v22,v31,v112,v121,v211,v1111] <;> ring
end BalaCubic
end

section
namespace BalaCubic
open PowerSeries OMA.S_oeis_a364118

theorem orbit_generic (z : ℚ) (k : ℕ) :
    orbit z k=modOrbit z (fun j => ((j+1:ℕ):ℚ)⁻¹) k := by
  induction k with
  | zero => rfl
  | succ j h =>
    rw [orbit,h,modOrbit]
    change modTransfer (z/((j:ℚ)+1)) _ = modTransfer (z*((j+1:ℕ):ℚ)⁻¹) _
    simp [div_eq_mul_inv]

theorem reduceCatalogue (p : ℕ) (hp : p.Prime) :
    Reduces (OMA.S_oeis_a364118.u p)
      (modTransfer 1 (modOrbit (basePrime p) (baseRecip p) (p-1)) 0) ∧
    Reduces (OMA.S_oeis_a364118.u (p-1))
      (modOrbit (-(basePrime p)) (baseRecip p) (p-1) 0) := by
  have hp0 := hp.pos
  have hlt : p-1 < p := by omega
  have hc : Reduces (p:ℚ) (basePrime p) := by
    simpa [basePrime] using (Reduces.ofInt (R:=ZMod (p^5)) (p:ℤ))
  have e := Nat.sub_add_cancel (show 1 ≤ p by omega)
  have hu : (p:ℚ) / (((p-1:ℕ):ℚ)+1)=1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,sub_add_cancel,div_self (by positivity)]
  constructor
  · rw [catalogueOrbitPlus p hp0]
    rw [show orbit (p:ℚ) p=transfer ((p:ℚ)/(((p-1:ℕ):ℚ)+1)) (orbit (p:ℚ) (p-1)) by
      calc
        _ = orbit (p:ℚ) ((p-1)+1) := congrArg (orbit (p:ℚ)) e.symm
        _ = _ := rfl]
    rw [hu,orbit_generic]
    exact Reduces.transfer (by simpa using (Reduces.ofInt (R:=ZMod (p^5)) 1))
      (Reduces.orbit p hp (p-1) hlt _ hc) 0
  · rw [catalogueOrbitMinus p hp0,orbit_generic]
    exact Reduces.orbit p hp (p-1) hlt _ hc.neg 0

theorem liftCatalogue (p : ℕ) (hp : p.Prime) (K : ZMod (p^5))
    (hK : (p : ZMod (p^5))^3 ∣ K)
    (hU : modTransfer 1 (modOrbit (basePrime p) (baseRecip p) (p-1)) 0 = 7+33*K)
    (hV : modOrbit (-(basePrime p)) (baseRecip p) (p-1) 0 = 1+9*K) :
    ∃ j a b : ℤ,
      OMA.S_oeis_a364118.u p - OMA.S_oeis_a364118.u 1 = (p:ℚ)^3*(33*j+(p:ℚ)^2*a) ∧
      OMA.S_oeis_a364118.u (p-1) - OMA.S_oeis_a364118.u 0 = (p:ℚ)^3*(9*j+(p:ℚ)^2*b) := by
  obtain ⟨U,hu⟩ := uIntegral p
  obtain ⟨V,hv⟩ := uIntegral (p-1)
  obtain ⟨hru,hrv⟩ := reduceCatalogue p hp
  rw [hu] at hru
  rw [hv] at hrv
  obtain ⟨j,a,b,ha,hb⟩ := liftPrimeDefects p U V K hK (hru.eq_int.symm.trans hU)
    (hrv.eq_int.symm.trans hV)
  rw [hu,hv,OMA.R_oeis_a364118_R1.base_one,OMA.R_oeis_a364118_R1.base_zero]
  exact ⟨j,a,b,by exact_mod_cast ha,by exact_mod_cast hb⟩
theorem primeRowDefects (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ j a b : ℤ,
      OMA.S_oeis_a364118.u p - OMA.S_oeis_a364118.u 1 = (p:ℚ)^3*(33*j+(p:ℚ)^2*a) ∧
      OMA.S_oeis_a364118.u (p-1) - OMA.S_oeis_a364118.u 0 = (p:ℚ)^3*(9*j+(p:ℚ)^2*b) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hU,hV⟩ := primeModEndpoints p h7
  obtain ⟨_,_,_,_,_,hK⟩ := primeFiveCoefficients p h7
  exact liftCatalogue p hp (baseDefect p) hK hU hV
end BalaCubic
end

theorem OMA.solution : OMA.R_oeis_a364118_R1.H1 := BalaCubic.primeRowDefects
