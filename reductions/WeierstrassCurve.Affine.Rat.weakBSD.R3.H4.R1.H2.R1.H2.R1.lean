import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1
import Mathlib

/-!
# Finite ordinary modular-symbol moments and a rational descent cover

The real Abel limits fix the plus symbols up to one positive period. Ordinary
unit-root stabilization gives masses at conductor p^(n+1). On p-units the
additive coordinate on the principal units is normalized at 1+p. Its j-th
power is constant on the children of each residue once n reaches the desired
precision k. A surviving moment at that one level therefore rules out
eventual vanishing. The Iwasawa input is modeled on Stein and Wuthrich,
Algorithms for the arithmetic of elliptic curves using Iwasawa theory,
sections 3, 6 and 7. The complex-to-p-adic nonvanishing certificate remains
an arithmetic hypothesis.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H2.R1.H2.R1
-- Credit: @andrewleber

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1
open WeierstrassCurve Filter Finset
open scoped BigOperators Topology

theorem sum_blocks {R : Type*} [AddCommMonoid R] (p N : ℕ) (f : ℕ → R) :
    ∑ a : Fin (p*N), f a = ∑ a : Fin N, ∑ b : Fin p, f (a.val + N*b.val) := by
  rw [← Equiv.sum_comp (@finProdFinEquiv p N) (fun a => f a.val),
      Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem stable_moment {R : Type*} [CommRing R] (p k j : ℕ)
    (w : ℕ → ℕ → R) (u : ℕ → R)
    (hd : ∀ n a, w n a = ∑ b : Fin p, w (n+1) (a+p^(n+1)*b.val))
    (hu : ∀ a b, a ≡ b [MOD p^(k+1)] → u a = u b)
    (n : ℕ) (hn : k ≤ n) :
    (∑ a : Fin (p^(n+1)), u a ^ j * w n a) =
      ∑ a : Fin (p^(k+1)), u a ^ j * w k a := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show p^(n+1+1) = p*p^(n+1) by rw [pow_succ'],
        sum_blocks p (p^(n+1)) (fun a => u a ^ j * w (n+1) a)]
    rw [← ih]
    apply Finset.sum_congr rfl
    intro a _
    rw [hd,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hh : a.val+p^(n+1)*b.val ≡ a.val [MOD p^(k+1)] := by
      simpa only [Nat.add_zero] using (Nat.ModEq.refl a.val).add (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (pow_dvd_pow p (Nat.succ_le_succ hn)) b.val))
    rw [hu _ _ hh]

open Polynomial

/-- Euler differentiation acts diagonally on the monomials of a finite
group-ring representative, including in rings of nonprime characteristic. -/
theorem euler_monomial {R : Type*} [CommRing R] (D : R[X] →+ R[X])
    (hD : ∀ F, D F = X * F.derivative) (j l : ℕ) (b : R) :
    (D^[j]) (C b * X^l) = C ((l:R)^j*b) * X^l := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,hD,Polynomial.derivative_C_mul_X_pow]
    cases l with
    | zero => simp
    | succ l =>
      simp only [Nat.add_one_sub_one,pow_succ]
      ring_nf

theorem vanishing_euler {R : Type*} [CommRing R] (D : R[X] →+ R[X])
    (hD : ∀ F, D F = X * F.derivative) (j : ℕ) (F : R[X]) :
    (X-1) ∣ (D^[j]) ((X-1)^(j+1)*F) := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,hD,Polynomial.derivative_mul,
      Polynomial.derivative_pow_succ]
    let Z : R[X] := C (((j+1 : ℕ) : R)+1) * derivative (X-1)*F + (X-1)*derivative F
    have he : X * (C (((j+1 : ℕ) : R)+1) * (X-1)^(j+1) * derivative (X-1) * F +
        (X-1)^(j+1+1)*derivative F) = (X-1)^(j+1)*(X*Z) := by dsimp [Z]; ring
    rw [he]
    exact ih _

theorem wrap_euler {R : Type*} [CommRing R] (D : R[X] →+ R[X])
    (hD : ∀ F, D F = X * F.derivative) (m j : ℕ) (hm : (m:R)=0) (F : R[X]) :
    (X^m-1) ∣ (D^[j]) ((X^m-1)*F) := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,hD,Polynomial.derivative_mul]
    have hzero : derivative (X^m-1 : R[X]) = 0 := by simp [derivative_X_pow,hm]
    rw [hzero,zero_mul,zero_add,← mul_assoc,mul_comm X (X^m-1),mul_assoc]
    exact ih _

/-- The power moment kills augmentation order j+1 even in the finite
cyclic quotient, where X^m=1 and the coefficients have characteristic
dividing m. No division by j! is used. -/
theorem moment_of_augmentation {R : Type*} [CommRing R] {I : Type*} [Fintype I]
    (m j : ℕ) (hm : (m:R)=0) (b : I → R) (l : I → ℕ) (P Q : R[X])
    (h : ∑ i, C (b i) * X^(l i) = (X-1)^(j+1)*P + (X^m-1)*Q) :
    ∑ i, (l i : R)^j * b i = 0 := by
  let D : R[X] →+ R[X] :=
    { toFun := fun F => X * F.derivative
      map_zero' := by simp
      map_add' := by intro F G; simp [mul_add] }
  let f : Module.End ℤ R[X] := D.toIntLinearMap ^ j
  have hf (F) : f F = (D^[j]) F := congrFun (Module.End.coe_pow D.toIntLinearMap j) F
  have he := congrArg (fun F => (f F).eval 1) h
  rw [map_sum,map_add,Polynomial.eval_finsetSum,Polynomial.eval_add] at he
  have term (i : I) : (f (C (b i)*X^(l i))).eval 1 = (l i : R)^j*b i := by
    rw [hf,euler_monomial D (fun _ => rfl)]; simp
  obtain ⟨U,hU⟩ := vanishing_euler D (fun _ => rfl) j P
  obtain ⟨V,hV⟩ := wrap_euler D (fun _ => rfl) m j hm Q
  simp only [term] at he
  simpa only [hf,hU,hV,eval_mul,eval_sub,eval_X,eval_one,eval_pow,one_pow,
    sub_self,zero_mul,add_zero] using he

/-- Unit-root stabilization of the integral Hecke distribution, at arbitrary
precision. This step only needs arithmetic of finite residue classes. -/
def H1 : Prop := ∀ (p k : ℕ) (A : ℤ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k)),
    (∀ n a b, s n (a+p^n*b) = s n a) →
    (∀ n a, ∑ b : Fin p, s (n+2) (a+p^(n+1)*b.val) = A*s (n+1) a - s n a) →
    (A : ZMod (p^k))*β - (p : ZMod (p^k))*β^2 = 1 →
    let w := fun (n a : ℕ) => if p ∣ a then (0 : ZMod (p^k)) else
      β^(n+1)*(s (n+1) a : ZMod (p^k)) - β^(n+2)*(s n a : ZMod (p^k))
    ∀ n a, w n a = ∑ b : Fin p, w (n+1) (a+p^(n+1)*b.val)

/-- The ordinary Iwasawa rank bound projected to a power of the
augmentation ideal at finite cyclotomic level. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    let Normalized := fun (s : ℕ → ℕ → ℤ) (p : ℕ) =>
      ∃ Ω : ℝ, 0 < Ω ∧ ∀ n a : ℕ,
        let f := fun (y : ℝ) (m : ℕ) =>
          (E.LFunction (m+1) : ℝ) / (m+1) *
            Real.cos (2*Real.pi*(m+1)*a/(p:ℝ)^n) * Real.exp (-(m+1)*y)
        (∀ y > 0, Summable (f y)) ∧
          Tendsto (fun y => ∑' m, f y m) (𝓝[>] (0 : ℝ)) (𝓝 (Ω*s n a))
    let Admissible := fun (p k : ℕ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k)) (u : ℕ → ZMod (p^k)) =>
      p.Prime ∧ 2 < p ∧ 0 < k ∧ E.LFunction (p*p) = E.LFunction p ^ 2 - (p:ℤ) ∧
      (E.LFunction p : ZMod p) ≠ 0 ∧ Normalized s p ∧
      (∀ n a b, s n (a+p^n*b) = s n a) ∧
      (∀ n a, ∑ b : Fin p, s (n+2) (a+p^(n+1)*b.val) = E.LFunction p*s (n+1) a - s n a) ∧
      IsUnit β ∧ (E.LFunction p : ZMod (p^k))*β - (p : ZMod (p^k))*β^2 = 1 ∧
      (∀ a b, a ≡ b [MOD p^(k+1)] → u a = u b) ∧
      (∀ a b, ¬p ∣ a → ¬p ∣ b → u (a*b) = u a + u b) ∧ u (1+p) = 1
    ∀ (p k j : ℕ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k)) (u : ℕ → ZMod (p^k)),
      Admissible p k s β u → (∃ v : Fin (j+1) → E.Point, LinearIndependent ℤ v) →
        ∀ᶠ n in atTop,
          let w := fun (n a : ℕ) => if p ∣ a then (0 : ZMod (p^k)) else
      β^(n+1)*(s (n+1) a : ZMod (p^k)) - β^(n+2)*(s n a : ZMod (p^k))
          ∃ P Q : (ZMod (p^k))[X], (∑ a : Fin (p^(n+1)), C (w n a)*X^(u a).val) =
            (X-1)^(j+1)*P + (X^(p^k)-1)*Q

/-- For some ordinary prime the complex finite order admits a nonzero
power moment of degree at most one above it, at one explicit level. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    let Normalized := fun (s : ℕ → ℕ → ℤ) (p : ℕ) =>
      ∃ Ω : ℝ, 0 < Ω ∧ ∀ n a : ℕ,
        let f := fun (y : ℝ) (m : ℕ) =>
          (E.LFunction (m+1) : ℝ) / (m+1) *
            Real.cos (2*Real.pi*(m+1)*a/(p:ℝ)^n) * Real.exp (-(m+1)*y)
        (∀ y > 0, Summable (f y)) ∧
          Tendsto (fun y => ∑' m, f y m) (𝓝[>] (0 : ℝ)) (𝓝 (Ω*s n a))
    let Admissible := fun (p k : ℕ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k)) (u : ℕ → ZMod (p^k)) =>
      p.Prime ∧ 2 < p ∧ 0 < k ∧ E.LFunction (p*p) = E.LFunction p ^ 2 - (p:ℤ) ∧
      (E.LFunction p : ZMod p) ≠ 0 ∧ Normalized s p ∧
      (∀ n a b, s n (a+p^n*b) = s n a) ∧
      (∀ n a, ∑ b : Fin p, s (n+2) (a+p^(n+1)*b.val) = E.LFunction p*s (n+1) a - s n a) ∧
      IsUnit β ∧ (E.LFunction p : ZMod (p^k))*β - (p : ZMod (p^k))*β^2 = 1 ∧
      (∀ a b, a ≡ b [MOD p^(k+1)] → u a = u b) ∧
      (∀ a b, ¬p ∣ a → ¬p ∣ b → u (a*b) = u a + u b) ∧ u (1+p) = 1
    let moment := fun (p k j n : ℕ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k)) (u : ℕ → ZMod (p^k)) =>
      let w := fun (n a : ℕ) => if p ∣ a then (0 : ZMod (p^k)) else
      β^(n+1)*(s (n+1) a : ZMod (p^k)) - β^(n+2)*(s n a : ZMod (p^k))
      ∑ a : Fin (p^(n+1)), u a ^ j * w n a
    ∀ (L : ℂ → ℂ) (r : ℕ), HasseWeil.HasMeromorphicContinuation E L →
      2 ≤ r → meromorphicOrderAt L 1 = r →
      ∃ (p k j : ℕ) (s : ℕ → ℕ → ℤ) (β : ZMod (p^k)) (u : ℕ → ZMod (p^k)),
        Admissible p k s β u ∧ j ≤ r+1 ∧ moment p k j k s β u ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1.H2 := by
  intro dist vanish detect E _ L r hL hr ho
  obtain ⟨p,k,j,s,β,u,hdata,hj,hnz⟩ := detect E L r hL hr ho
  have h := hdata
  obtain ⟨hp,_,_,_,_,_,hper,hHecke,_,hβ,hu,_,_⟩ := h
  let w := fun (n a : ℕ) => if p ∣ a then (0 : ZMod (p^k)) else
      β^(n+1)*(s (n+1) a : ZMod (p^k)) - β^(n+2)*(s n a : ZMod (p^k))
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd := dist p k (E.LFunction p) s β hper hHecke hβ
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1.cover_of_not_indep (r := r+1) E
  rintro ⟨v,hv⟩
  let ι : Fin (j+1) ↪ Fin (r+1+1) := Fin.castLEEmb (Nat.succ_le_succ hj)
  obtain ⟨n,hn,h0⟩ := (eventually_ge_atTop k |>.and
    (vanish E p k j s β u hdata ⟨v ∘ ι,hv.comp ι ι.injective⟩)).exists
  obtain ⟨P,Q,hpoly⟩ := h0
  have hzero := moment_of_augmentation (p^k) j (ZMod.natCast_self _) (fun a : Fin (p^(n+1)) => w n a)
    (fun a => (u a.val).val) P Q hpoly
  exact hnz ((stable_moment p k j w u hd hu n hn).symm.trans (by simpa only [ZMod.natCast_zmod_val] using hzero))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1
