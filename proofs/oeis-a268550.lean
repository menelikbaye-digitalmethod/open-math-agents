import OMAStatements.S_oeis_a268550

-- Problem: A268550 Mathar recurrence for the diagonal via a symmetric Euler-operator certificate
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a268550.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A268550

noncomputable section
open MvPowerSeries

abbrev S := MvPowerSeries (Fin 3) ℚ
abbrev x : S := X 0
abbrev y : S := X 1
abbrev z : S := X 2
def s : S := x + y + z
def q : S := x*y+y*z+z*x
def t : S := x*y*z
def den : S := 1-s-q
def eu (i : Fin 3) (f : S) : S := X i * pderiv ℚ i f
def e (f : S) : S := eu 0 f + eu 1 f + eu 2 f
def vert (i j : Fin 3) (f : S) : S := eu i f - eu j f

def ea (i : Fin 3) : Derivation ℚ S S := (X i : S) • (pderiv ℚ i : Derivation ℚ S S)
def et : Derivation ℚ S S := ea 0 + ea 1 + ea 2
def ev (i j : Fin 3) : Derivation ℚ S S := ea i - ea j

theorem d_const (a : Derivation ℚ S S) (n : ℕ) [n.AtLeastTwo] :
    a (OfNat.ofNat n : S) = 0 := a.map_natCast n

theorem ea_X (i j : Fin 3) : ea i (X j) = if i = j then X i else 0 := by
  by_cases h : i = j
  · subst j
    simp [ea]
  · simp [ea, h, pderiv_X_of_ne, Ne.symm h]

def l0 (u : S) := -1944*u^2-1944*u^3
def l1 (u : S) := -216*u-2376*u^2-1674*u^3
def l2 (u : S) := -6-321*u-972*u^2-405*u^3
def l3 (u : S) := 2-107*u-108*u^2-27*u^3

def f0 (u : S) := 1134*u^3+948*u^2+26*u-2
def f1 (u : S) := 756*u^3+306*u^2-19*u+4
def f2 (u : S) := -279*u^2+15*u+12
def f3 (u : S) := 27*u^2
def f4 (u : S) := 81*u^2
def f5 (u : S) := -63*u^2-57*u+6
def g0 (u : S) := -1134*u^3-918*u^2-29*u-10
def g1 (u : S) := 405*u^2+210*u+24
def g2 (u : S) := -621*u^2-515*u+74
def g4 (u : S) := -144*u^2-57*u+6
def g5 (u : S) := -27*u^2
def ff (v w u : S) := f0 u + v*f1 u + w*f2 u + v^2*f3 u + v*w*f4 u + w^2*f5 u
def gg (v w u : S) := g0 u + v*g1 u + w*g2 u + v*w*g4 u + w^2*g5 u
def fs (v w u : S) := f1 u + 2*v*f3 u + w*f4 u
def fq (v w u : S) := f2 u + v*f4 u + 2*w*f5 u
def gs (_v w u : S) := g1 u + w*g4 u
def gq (v w u : S) := g2 u + v*g4 u + 2*w*g5 u

theorem d_cert (a : Derivation ℚ S S) (v w u : S) (hu : a u = 0) :
    a (ff v w u) = a v * fs v w u + a w * fq v w u ∧
    a (gg v w u) = a v * gs v w u + a w * gq v w u := by
  have ho : a (1:S) = 0 := by simp
  constructor <;>
    simp only [ff,gg,fs,fq,gs,gq,f0,f1,f2,f3,f4,f5,g0,g1,g2,g4,g5,
      pow_succ, pow_zero, Derivation.leibniz, smul_eq_mul, map_add, map_sub,
      map_neg, hu, ho, d_const a 2, d_const a 4, d_const a 6, d_const a 10,
      d_const a 12, d_const a 15, d_const a 19, d_const a 24, d_const a 26,
      d_const a 27, d_const a 29, d_const a 57, d_const a 63, d_const a 74,
      d_const a 81, d_const a 144, d_const a 210, d_const a 279, d_const a 306,
      d_const a 405, d_const a 515, d_const a 621, d_const a 756, d_const a 918,
      d_const a 948, d_const a 1134] <;> ring

theorem d_recip (a : Derivation ℚ S S) (f : S) (hf : den*f=1) :
    a f = -(a den)*f^2 := by
  have h := congrArg (fun v : S => a v) hf
  simp [Derivation.leibniz, smul_eq_mul] at h
  linear_combination f*h - (a f)*hf

theorem e_coord : et s = s ∧ et q = 2*q := by
  have h (i : Fin 3) : et (X i) = X i := by
    fin_cases i <;> norm_num [et, ea_X, Derivation.add_apply, Fin.ext_iff]
    rfl
  constructor
  · simp [s,x,y,z,h]
  · simp [q,x,y,z,h,Derivation.leibniz,smul_eq_mul]
    ring

theorem e_derivs (f : S) (hf : den*f=1) :
    et f = (s+2*q)*f^2 ∧
    et (et f) = (s+4*q)*f^2 + 2*(s+2*q)^2*f^3 ∧
    et (et (et f)) = (s+8*q)*f^2+6*(s+2*q)*(s+4*q)*f^3+6*(s+2*q)^3*f^4 := by
  have es := e_coord.1
  have eq := e_coord.2
  have ho : et (1:S) = 0 := by simp
  have h1 : et f = (s+2*q)*f^2 := by
    rw [d_recip et f hf]
    simp only [den,map_sub,ho,es,eq]
    ring
  have h2 : et (et f) = (s+4*q)*f^2 + 2*(s+2*q)^2*f^3 := by
    conv_lhs => rw [h1]
    simp only [es,eq,Derivation.leibniz,smul_eq_mul,pow_succ,pow_zero,h1,ho,
      map_add,d_const et 2]
    ring
  refine ⟨h1,h2,?_⟩
  conv_lhs => rw [h2]
  simp only [es,eq,Derivation.leibniz,smul_eq_mul,pow_succ,pow_zero,h1,ho,
    map_add,d_const et 2,d_const et 4]
  ring

def flux (a b c f : S) := (a-b)*(ff s q t+c*gg s q t)*f^3
def fl3 (a b c : S) := (a+b)*(ff s q t+c*gg s q t) +
  (a-b)^2*(fs s q t+c*fq s q t+c*gs s q t+c^2*gq s q t)
def fl4 (a b c : S) := 3*(a-b)^2*(1+c)*(ff s q t+c*gg s q t)

theorem v_flux (a : Derivation ℚ S S) (v w u f : S)
    (hv : a v=v) (hw : a w= -w) (hu : a u=0)
    (hs : a s=v-w) (hq : a q=u*(v-w)) (ht : a t=0) (hf : den*f=1) :
    a (flux v w u f) = fl3 v w u*f^3 + fl4 v w u*f^4 := by
  have hd := d_recip a f hf
  simp [den,hs,hq] at hd
  have hh := d_cert a s q t ht
  have ho : a (1:S) = 0 := by simp
  simp only [flux,fl3,fl4,pow_succ,pow_zero,Derivation.leibniz,smul_eq_mul,map_add,map_sub,
    hv,hw,hu,hh.1,hh.2,hs,hq,hd,ho]
  ring

theorem v_coord (i j k : Fin 3) (h : i ≠ j ∧ j ≠ k ∧ k ≠ i)
    (hsum : s=X i+X j+X k) (hpair : q=X i*X j+X j*X k+X k*X i)
    (hprod : t=X i*X j*X k) :
    ev i j (X i)=X i ∧ ev i j (X j)= -X j ∧ ev i j (X k)=0 ∧
    ev i j s=X i-X j ∧ ev i j q=X k*(X i-X j) ∧ ev i j t=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have v₁ : ev i j (X i)=X i := by simp [ev,ea_X,Ne.symm h₁]
  have v₂ : ev i j (X j)= -X j := by simp [ev,ea_X,h₁]
  have v₃ : ev i j (X k)=0 := by simp [ev,ea_X,h₂,Ne.symm h₃]
  refine ⟨v₁,v₂,v₃,?_,?_,?_⟩ <;>
    simp only [hsum,hpair,hprod,v₁,v₂,v₃,Derivation.leibniz,smul_eq_mul,map_add] <;> ring

def sym3 (v w u : S) :=
  2*v*ff v w u + 2*w*gg v w u +
  (2*(v^2-3*w))*fs v w u + (v*w-9*u)*(fq v w u+gs v w u) +
  2*(w^2-3*v*u)*gq v w u
def sym4 (v w u : S) := 3*((2*(v^2-3*w)+(v*w-9*u))*ff v w u +
    ((v*w-9*u)+2*(w^2-3*v*u))*gg v w u)

theorem flux_sym :
    fl3 x y z + fl3 y z x + fl3 z x y = sym3 s q t ∧
    fl4 x y z + fl4 y z x + fl4 z x y = sym4 s q t := by
  constructor <;> simp only [fl3,fl4,sym3,sym4] <;>
    generalize ff s q t = F <;> generalize gg s q t = G <;>
    generalize fs s q t = A <;> generalize fq s q t = B <;>
    generalize gs s q t = C <;> generalize gq s q t = D <;> unfold s q t <;> ring

theorem sym_poly (v w u : S) :
    l0 u * (1-v-w)^3 +
    (l1 u*(v+2*w)+l2 u*(v+4*w)+l3 u*(v+8*w))*(1-v-w)^2 +
    (l2 u*2*(v+2*w)^2+l3 u*6*(v+2*w)*(v+4*w))*(1-v-w) +
    l3 u*6*(v+2*w)^3 = sym3 v w u*(1-v-w)+sym4 v w u := by
  unfold l0 l1 l2 l3 sym3 sym4 ff gg fs fq gs gq f0 f1 f2 f3 f4 f5 g0 g1 g2 g4 g5
  ring

theorem cert_eq (f : S) (hf : den*f=1) :
    l0 t * f + l1 t * e f + l2 t * e (e f) + l3 t * e (e (e f)) =
    vert 0 1 (flux x y z f) + vert 1 2 (flux y z x f) + vert 2 0 (flux z x y f) := by
  change l0 t*f + l1 t*et f + l2 t*et (et f) + l3 t*et (et (et f)) =
    ev 0 1 (flux x y z f) + ev 1 2 (flux y z x f) + ev 2 0 (flux z x y f)
  have v₀ := v_coord 0 1 2 (by decide) rfl rfl rfl
  have v₁ := v_coord 1 2 0 (by decide) (by unfold s x y z; ring)
    (by unfold q x y z; ring) (by unfold t x y z; ring)
  have v₂ := v_coord 2 0 1 (by decide) (by unfold s x y z; ring)
    (by unfold q x y z; ring) (by unfold t x y z; ring)
  have de := e_derivs f hf
  rw [v_flux _ x y z f v₀.1 v₀.2.1 v₀.2.2.1 v₀.2.2.2.1 v₀.2.2.2.2.1 v₀.2.2.2.2.2 hf,
      v_flux _ y z x f v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2.1 v₁.2.2.2.2.1 v₁.2.2.2.2.2 hf,
      v_flux _ z x y f v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2.1 v₂.2.2.2.2.1 v₂.2.2.2.2.2 hf,
      de.2.2,de.2.1,de.1]
  have hf1 : f = den^3*f^4 := by linear_combination -(den^2*f^3+den*f^2+f)*hf
  have hf2 : f^2 = den^2*f^4 := by linear_combination -(den*f^3+f^2)*hf
  have hf3 : f^3 = den*f^4 := by linear_combination -f^3*hf
  have p := sym_poly s q t
  unfold den at hf1 hf2 hf3
  linear_combination f^4*p + l0 t*hf1 +
    (l1 t*(s+2*q)+l2 t*(s+4*q)+l3 t*(s+8*q))*hf2 +
    (l2 t*2*(s+2*q)^2+l3 t*6*(s+2*q)*(s+4*q)-sym3 s q t)*hf3 -
    f^3*flux_sym.1-f^4*flux_sym.2

end
end A268550

noncomputable section

namespace A268550

open MvPowerSeries

def diagIndex (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 n + Finsupp.single 2 n

theorem diagIndex_apply (i : Fin 3) (n : ℕ) : diagIndex n i = n := by
  fin_cases i <;> simp [diagIndex]

theorem diagIndex_degree (n : ℕ) : (diagIndex n).degree = 3*n := by
  simp [diagIndex, Finsupp.degree_single]
  omega

def toSeries : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] S := MvPolynomial.coeToMvPowerSeries.algHom ℚ

theorem coeff_toSeries (d : Fin 3 →₀ ℕ) (p : MvPolynomial (Fin 3) ℤ) :
    coeff d (toSeries p) = ((MvPolynomial.coeff d p : ℤ) : ℚ) := by
  rw [toSeries, MvPolynomial.coeToMvPowerSeries.algHom_apply, coeff_map, MvPolynomial.coeff_coe]
  rfl

theorem toSeries_step : toSeries OMA.S_oeis_a268550.P = 1-den := by
  simp [toSeries, OMA.S_oeis_a268550.P, den, s, q, x, y, z]
  ring

theorem den_inverse : den * den⁻¹ = 1 := by
  apply MvPowerSeries.mul_inv_cancel
  simp [den, s, q, x, y, z]

theorem diag_inverse (n : ℕ) : coeff (diagIndex n) den⁻¹ = (OMA.S_oeis_a268550.a n : ℚ) := by
  let p := toSeries OMA.S_oeis_a268550.P
  have hp : constantCoeff p = 0 := by
    simp [p, toSeries_step, den, s, q, x, y, z]
  have hdeg : ((diagIndex n).degree : ℕ∞) < (p^(3*n+1)).order := by
    apply lt_of_lt_of_le _ (le_order_pow_of_constantCoeff_eq_zero (3*n+1) hp)
    rw [diagIndex_degree, Nat.cast_lt]
    omega
  have hgeom : (∑ j ∈ Finset.range (3*n+1), p^j) = den⁻¹ * (1 - p^(3*n+1)) := by
    have hden : 1-p = den := by
      change 1 - toSeries OMA.S_oeis_a268550.P = den
      rw [toSeries_step]
      ring
    have h := geom_sum_mul_neg p (3*n+1)
    rw [hden] at h
    rw [← h]
    linear_combination -(∑ j ∈ Finset.range (3*n+1), p^j) * den_inverse
  unfold OMA.S_oeis_a268550.a
  change _ = ((MvPolynomial.coeff (diagIndex n) _ : ℤ) : ℚ)
  rw [← coeff_toSeries, map_sum]
  simp only [map_pow]
  change _ = coeff (diagIndex n) (∑ j ∈ Finset.range (3*n+1), p^j)
  rw [hgeom, coeff_mul_left_one_sub_of_lt_order _ hdeg]

theorem coeff_eu (i : Fin 3) (d : Fin 3 →₀ ℕ) (f : S) :
    coeff d (eu i f) = (d i : ℚ) * coeff d f := by
  classical
  unfold eu X
  rw [coeff_monomial_mul]
  by_cases h : d i = 0
  · have hn : ¬ Finsupp.single i 1 ≤ d := by
      intro ht
      have h1 := ht i
      simp [h] at h1
    simp [h, hn]
  · have hl : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases hj : i = j
      · subst j
        simp [Nat.one_le_iff_ne_zero, h]
      · simp [Ne.symm hj]
    rw [if_pos hl, one_mul, coeff_pderiv, tsub_add_cancel_of_le hl]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one]
    ring

theorem diag_e (n : ℕ) (f : S) :
    coeff (diagIndex n) (e f) = (3*n : ℚ) * coeff (diagIndex n) f := by
  simp only [e, map_add, coeff_eu, diagIndex_apply]
  ring

theorem diag_vert (n : ℕ) (i j : Fin 3) (f : S) :
    coeff (diagIndex n) (vert i j f) = 0 := by
  simp [vert, coeff_eu, diagIndex_apply]

theorem diag_shift (n k : ℕ) (hk : k ≤ n) (f : S) :
    coeff (diagIndex n) (t^k*f) = coeff (diagIndex (n-k)) f := by
  have h : diagIndex n = diagIndex k + diagIndex (n-k) := by
    ext i
    simp only [Finsupp.add_apply, diagIndex_apply]
    omega
  rw [h]
  change coeff _ (((X 0 * X 1) * X 2)^k * f) = _
  rw [mul_pow, mul_pow, X_pow_eq, X_pow_eq, X_pow_eq,
    monomial_mul_monomial, one_mul, monomial_mul_monomial, one_mul]
  exact (coeff_add_monomial_mul (diagIndex k) (diagIndex (n-k)) f 1).trans (one_mul _)

def cubic (a b c d : ℚ) : S :=
  C a + C b * t^1 + C c * t^2 + C d * t^3

theorem diag_cubic (n : ℕ) (hn : 3 ≤ n) (a b c d : ℚ) (f : S) :
    coeff (diagIndex n) (cubic a b c d * f) =
      a * coeff (diagIndex n) f + b * coeff (diagIndex (n-1)) f +
      c * coeff (diagIndex (n-2)) f + d * coeff (diagIndex (n-3)) f := by
  simp (disch := omega) only [cubic, add_mul, mul_assoc, map_add, coeff_C_mul, diag_shift]

theorem extract_recurrence (f : S)
    (hf : ∀ n, coeff (diagIndex n) f = (OMA.S_oeis_a268550.a n : ℚ))
    (he : ∀ n, coeff (diagIndex n)
      (cubic 0 0 (-1944) (-1944) * f +
       cubic 0 (-216) (-2376) (-1674) * e f +
       cubic (-6) (-321) (-972) (-405) * e (e f) +
       cubic 2 (-107) (-108) (-27) * e (e (e f))) = 0)
    (n : ℕ) (hn : 3 ≤ n) :
    2 * (n : ℤ)^2 * (n-1) * OMA.S_oeis_a268550.a n -
    ((n : ℤ)-1) * (107*(n : ℤ)^2-107*n+24) * OMA.S_oeis_a268550.a (n-1) +
    12 * (-9*(n : ℤ)^3+27*n^2-22*n+2) * OMA.S_oeis_a268550.a (n-2) -
    3 * (n : ℤ) * (3*n-5) * (3*n-7) * OMA.S_oeis_a268550.a (n-3) = 0 := by
  have h := he n
  simp (disch := omega) only [map_add, diag_cubic n hn, diag_e, hf,
    Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one] at h
  qify
  linear_combination h / 27

end A268550

open A268550 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268550.main := by
  intro n hn
  refine extract_recurrence den⁻¹ diag_inverse ?_ n hn
  intro k
  have h₀ : cubic 0 0 (-1944) (-1944) = l0 t := by
    simp only [cubic, l0, map_neg, map_ofNat, map_zero]
    ring
  have h₁ : cubic 0 (-216) (-2376) (-1674) = l1 t := by
    simp only [cubic, l1, map_neg, map_ofNat, map_zero]
    ring
  have h₂ : cubic (-6) (-321) (-972) (-405) = l2 t := by
    simp only [cubic, l2, map_neg, map_ofNat]
    ring
  have h₃ : cubic 2 (-107) (-108) (-27) = l3 t := by
    simp only [cubic, l3, map_neg, map_ofNat]
    ring
  rw [h₀, h₁, h₂, h₃, cert_eq _ den_inverse]
  simp only [map_add, diag_vert, add_zero]
