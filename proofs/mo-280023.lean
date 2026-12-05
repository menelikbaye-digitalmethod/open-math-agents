import OMAStatements.S_mo_280023
import Mathlib

-- Problem: finiteness of supersingular genus 2 curves (MathOverflow 280023)
-- Credit: @LordMike
-- Disproof in characteristic 2 over k = AlgebraicClosure (ZMod 2): the curves y^2 + y = x^5 + s x^3
-- (h = 1, f = x^5 + s x^3) are smooth and supersingular under the statement's definitions. If a fixed
-- curve c' is IsIso-related to the members with parameters s and t, the two substitutions differ by an
-- affine map x -> u x + v (both send infinity to the triple root of h of c'), and comparing the
-- coefficients of x^6, x^5, x^3 gives u^5 = 1 and t = s u^3, so t^5 = s^5. Hence each c' in a finite
-- list covers at most 5 parameters, and an infinite field leaves some s uncovered.
namespace OMA.P280023

open OMA.S_mo_280023 Polynomial

variable {k : Type} [Field k]

def Hh (h : Fin 4 → k) (u v : k) : k :=
  h 0 * v ^ 3 + h 1 * u * v ^ 2 + h 2 * u ^ 2 * v + h 3 * u ^ 3

def Fh (f : Fin 7 → k) (u v : k) : k :=
  f 0 * v ^ 6 + f 1 * u * v ^ 5 + f 2 * u ^ 2 * v ^ 4 + f 3 * u ^ 3 * v ^ 3 + f 4 * u ^ 4 * v ^ 2 +
    f 5 * u ^ 5 * v + f 6 * u ^ 6

lemma coeffs [Infinite k] (c0 c1 c2 c3 c4 c5 c6 : k)
    (h : ∀ x : k, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 + c6 * x ^ 6 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 := by
  have hp : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5 +
      C c6 * X ^ 6 : k[X]) = 0 := Polynomial.funext (fun x => by simpa using h x)
  have e := fun n => congrArg (fun p => coeff p n) hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeff_X, coeff_X_pow] using e 0
  · simpa [coeff_X, coeff_X_pow] using e 1
  · simpa [coeff_X, coeff_X_pow] using e 2
  · simpa [coeff_X, coeff_X_pow] using e 3
  · simpa [coeff_X, coeff_X_pow] using e 4
  · simpa [coeff_X, coeff_X_pow] using e 5
  · simpa [coeff_X, coeff_X_pow] using e 6

lemma extract [CharP k 2] (h1 : Fin 4 → k) (f1 : Fin 7 → k) (s : k)
    (H : IsIso h1 f1 ![1, 0, 0, 0] ![0, 0, 0, s, 0, 1, 0]) :
    ∃ a b c d e p0 p1 p2 p3 : k, a * d - b * c ≠ 0 ∧ e ≠ 0 ∧
      (∀ x, Hh h1 (a * x + b) (c * x + d) = e) ∧
      (∀ x, e ^ 2 * (x ^ 5 + s * x ^ 3) = Fh f1 (a * x + b) (c * x + d)
        - (p0 + p1 * x + p2 * x ^ 2 + p3 * x ^ 3) ^ 2
        - e * (p0 + p1 * x + p2 * x ^ 2 + p3 * x ^ 3)) := by
  obtain ⟨a, b, c, d, e, t, hD, he, E1, E2⟩ := H
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  refine ⟨a, b, c, d, e, t 0, t 1, t 2, t 3, hD, he, fun x => ?_, fun x => ?_⟩
  · have := congrArg (eval x) E1
    simp [Hpoly, Fin.sum_univ_four] at this
    simp only [Hh]
    linear_combination (-1 : k) * this - (t 0 + t 1 * x + t 2 * x ^ 2 + t 3 * x ^ 3) * h2
  · have h1' := congrArg (eval x) E1
    have h2' := congrArg (eval x) E2
    simp [Hpoly, Fpoly, Fin.sum_univ_four, Fin.sum_univ_seven] at h1' h2'
    simp only [Fh]
    linear_combination h2' + (t 0 + t 1 * x + t 2 * x ^ 2 + t 3 * x ^ 3) * h1' +
      (t 0 + t 1 * x + t 2 * x ^ 2 + t 3 * x ^ 3) ^ 2 * h2

lemma hcoef [Infinite k] (h1 : Fin 4 → k) (a b c d e : k)
    (A : ∀ x, Hh h1 (a * x + b) (c * x + d) = e) :
    ∀ u v, (a * d - b * c) ^ 3 * Hh h1 u v = e * (a * v - c * u) ^ 3 ∧ Hh h1 a c = 0 := by
  have H := coeffs (b^3*h1 3 + b^2*d*h1 2 + b*d^2*h1 1 + d^3*h1 0 - e)
    (3*a*b^2*h1 3 + 2*a*b*d*h1 2 + a*d^2*h1 1 + b^2*c*h1 2 + 2*b*c*d*h1 1 + 3*c*d^2*h1 0)
    (3*a^2*b*h1 3 + a^2*d*h1 2 + 2*a*b*c*h1 2 + 2*a*c*d*h1 1 + b*c^2*h1 1 + 3*c^2*d*h1 0)
    (a^3*h1 3 + a^2*c*h1 2 + a*c^2*h1 1 + c^3*h1 0) 0 0 0
    (fun x => by have := A x; simp only [Hh] at this; linear_combination this)
  obtain ⟨H0, H1, H2, H3, -⟩ := H
  intro u v
  constructor
  · simp only [Hh]
    linear_combination (-c*u+a*v)^3 * H0 + (d*u-b*v)*(-c*u+a*v)^2 * H1 +
      (d*u-b*v)^2*(-c*u+a*v) * H2 + (d*u-b*v)^3 * H3
  · simp only [Hh]; linear_combination H3

lemma tail2 [CharP k 2] [Infinite k] (e m t k0 k1 k2 k3 k4 k5 q0 q1 q2 q3 r0 r1 r2 r3 : k)
    (he : e ≠ 0) (hm0 : m ≠ 0)
    (E : ∀ x, e^2*m^6*(x^5+t*x^3) - m^6*e^2*(k0 + k1*x + k2*x^2 + k3*x^3 + k4*x^4 + k5*x^5)
      + (q0 + q1*x + q2*x^2 + q3*x^3)^2 + e*m^3*(q0 + q1*x + q2*x^2 + q3*x^3)
      - m^6*(r0 + r1*x + r2*x^2 + r3*x^3)^2
      - m^6*e*(r0 + r1*x + r2*x^2 + r3*x^3) = 0) : k5 = 1 ∧ t = k3 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  obtain ⟨-, -, -, C3, -, C5, C6⟩ := coeffs
    (-m^6*e^2*k0 + q0^2 + e*m^3*q0 - m^6*r0^2 - m^6*e*r0)
    (-m^6*e^2*k1 + 2*q0*q1 + e*m^3*q1 - m^6*(2*r0*r1) - m^6*e*r1)
    (-m^6*e^2*k2 + 2*q0*q2 + q1^2 + e*m^3*q2 - m^6*(2*r0*r2 + r1^2) - m^6*e*r2)
    (e^2*m^6*t - m^6*e^2*k3 + 2*q0*q3 + 2*q1*q2 + e*m^3*q3 - m^6*(2*r0*r3 + 2*r1*r2) - m^6*e*r3)
    (-m^6*e^2*k4 + 2*q1*q3 + q2^2 - m^6*(2*r1*r3 + r2^2))
    (e^2*m^6 - m^6*e^2*k5 + 2*q2*q3 - m^6*(2*r2*r3))
    (q3^2 - m^6*r3^2)
    (fun x => by linear_combination E x)
  have hq3 : q3 = m^3*r3 := by
    have : (q3 - m^3*r3) ^ 2 = 0 := by
      linear_combination C6 + (m^3*r3*(m^3*r3 - q3)) * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  have hne : e^2*m^6 ≠ 0 := by positivity
  have hu5 : e^2*m^6*(1 - k5) = 0 := by
    linear_combination C5 + (m^6*r2*r3 - q2*q3) * h2
  have ht : e^2*m^6*(t - k3) = 0 := by
    linear_combination C3 - e*m^3*hq3 + (m^6*r0*r3 + m^6*r1*r2 - q0*q3 - q1*q2) * h2
  constructor
  · linear_combination -((mul_eq_zero.1 hu5).resolve_left hne)
  · linear_combination (mul_eq_zero.1 ht).resolve_left hne

lemma tail [CharP k 2] [Infinite k] (e m u v s t p0 p1 p2 p3 q0 q1 q2 q3 : k) (he : e ≠ 0) (hm0 : m ≠ 0)
    (E : ∀ x, e^2*m^6*(x^5+t*x^3) - m^6*e^2*((u*x+v)^5+s*(u*x+v)^3)
      + (q0 + q1*x + q2*x^2 + q3*x^3)^2 + e*m^3*(q0 + q1*x + q2*x^2 + q3*x^3)
      - m^6*(p0 + p1*(u*x+v) + p2*(u*x+v)^2 + p3*(u*x+v)^3)^2
      - m^6*e*(p0 + p1*(u*x+v) + p2*(u*x+v)^2 + p3*(u*x+v)^3) = 0) : t ^ 5 = s ^ 5 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hR : ∀ x, p0 + p1*(u*x+v) + p2*(u*x+v)^2 + p3*(u*x+v)^3 =
      (p0 + p1*v + p2*v^2 + p3*v^3) + (p1*u + 2*p2*u*v + 3*p3*u*v^2)*x +
        (p2*u^2 + 3*p3*u^2*v)*x^2 + (p3*u^3)*x^3 := fun x => by ring
  have hS : ∀ x, (u*x+v)^5+s*(u*x+v)^3 = (v^5 + s*v^3) + (5*u*v^4 + 3*s*u*v^2)*x +
      (10*u^2*v^3 + 3*s*u^2*v)*x^2 + (10*u^3*v^2 + s*u^3)*x^3 + (5*u^4*v)*x^4 + u^5*x^5 :=
    fun x => by ring
  simp only [hR, hS] at E
  obtain ⟨h5, h3⟩ := tail2 e m t _ _ _ _ _ _ q0 q1 q2 q3 _ _ _ _ he hm0 E
  have ht' : t = s*u^3 := by linear_combination h3 + (5*u^3*v^2) * h2
  rw [ht']; linear_combination s^5*(u^10 + u^5 + 1) * h5

lemma key [CharP k 2] [Infinite k] (h1 : Fin 4 → k) (f1 : Fin 7 → k) (s t : k)
    (Hs : IsIso h1 f1 ![1, 0, 0, 0] ![0, 0, 0, s, 0, 1, 0])
    (Ht : IsIso h1 f1 ![1, 0, 0, 0] ![0, 0, 0, t, 0, 1, 0]) : t ^ 5 = s ^ 5 := by
  obtain ⟨a, b, c, d, e, p0, p1, p2, p3, hD, he, A1, A2⟩ := extract h1 f1 s Hs
  obtain ⟨a', b', c', d', e', q0, q1, q2, q3, hD', he', B1, B2⟩ := extract h1 f1 t Ht
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have HA := hcoef h1 a b c d e A1
  have HB := hcoef h1 a' b' c' d' e' B1
  have hac : a * c' = c * a' := by
    have h := (HA a' c').1
    rw [(HB 0 0).2, mul_zero] at h
    have : (a * c' - c * a') ^ 3 = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact absurd h he
      · exact h
    linear_combination pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this
  have hDD : (d*a' - b*c') * (a*d' - c*b') = (a*d-b*c)*(a'*d'-b'*c') := by
    linear_combination (d*b' - b*d') * hac
  have hm' : a*d' - c*b' ≠ 0 := fun h => by
    rw [h, mul_zero] at hDD; exact mul_ne_zero hD hD' hDD.symm
  obtain ⟨m, hm⟩ : ∃ m, m = (a*d' - c*b') / (a*d-b*c) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (d*a' - b*c') / (a*d-b*c) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (d*b' - b*d') / (a*d-b*c) := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by rw [hm]; exact div_ne_zero hm' hD
  have hα1 : a * α = a' := by
    rw [hα, mul_div_assoc', div_eq_iff hD]; linear_combination (-b) * hac
  have hα2 : c * α = c' := by
    rw [hα, mul_div_assoc', div_eq_iff hD]; linear_combination (-d) * hac
  have hβ1 : a * β + b * m = b' := by
    rw [hβ, hm, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]; ring
  have hβ2 : c * β + d * m = d' := by
    rw [hβ, hm, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = α / m := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = β / m := ⟨_, rfl⟩
  have hmu : m * u = α := by rw [hu]; field_simp
  have hmv : m * v = β := by rw [hv]; field_simp
  have hy1 : ∀ x, m * (a * (u * x + v) + b) = a' * x + b' := fun x => by
    linear_combination (a*x)*hmu + a*hmv + x*hα1 + hβ1
  have hy2 : ∀ x, m * (c * (u * x + v) + d) = c' * x + d' := fun x => by
    linear_combination (c*x)*hmu + c*hmv + x*hα2 + hβ2
  have hB0 : Hh h1 b' d' = e' := by simpa using B1 0
  have he3 : e' * (a*d-b*c)^3 = e * (a*d' - c*b')^3 := by
    rw [← hB0]; linear_combination (HA b' d').1
  have hem : e' = e * m ^ 3 := by
    rw [hm, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 3 hD)]; exact he3
  subst hem
  have hF : ∀ x, Fh f1 (a' * x + b') (c' * x + d') =
      m ^ 6 * Fh f1 (a * (u * x + v) + b) (c * (u * x + v) + d) := fun x => by
    rw [← hy1, ← hy2]; simp only [Fh]; ring
  exact tail e m u v s t p0 p1 p2 p3 q0 q1 q2 q3 he hm0 (fun x => by linear_combination B2 x - m ^ 6 * A2 (u * x + v) + hF x)

lemma smooth [CharP k 2] (s : k) : IsSmooth ![1, 0, 0, 0] ![0, 0, 0, s, 0, 1, 0] := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  constructor
  · rintro x y ⟨-, h, -⟩
    simp [Hpoly, Fin.sum_univ_four] at h
    exact one_ne_zero (by linear_combination h - y * h2 : (1 : k) = 0)
  · rintro x y ⟨h1, h, h3⟩
    simp [Hpoly, Fpoly, Fin.sum_univ_four, Fin.sum_univ_seven, Fin.rev] at h h3
    have hx3 : x ^ 3 = 0 := by linear_combination h - y * h2
    have hx : x = 0 := (pow_eq_zero_iff (n := 3) (by norm_num)).1 hx3
    subst hx
    exact one_ne_zero (by linear_combination -h3 : (1 : k) = 0)

lemma ss (s : k) : IsSupersingular 2 ![1, 0, 0, 0] ![0, 0, 0, s, 0, 1, 0] := by
  have : IsEmpty {x : k // (Hpoly ![(1 : k), 0, 0, 0]).eval x = 0} :=
    ⟨fun ⟨x, hx⟩ => by simp [Hpoly, Fin.sum_univ_four] at hx⟩
  simp [IsSupersingular, Nat.card_of_isEmpty]

end OMA.P280023

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280023.main) := by
  intro H
  obtain ⟨R, hR⟩ := H 2 (AlgebraicClosure (ZMod 2))
  classical
  let B : Finset (AlgebraicClosure (ZMod 2)) := R.biUnion fun c' =>
    if h : ∃ s, OMA.S_mo_280023.IsIso c'.1 c'.2 ![1, 0, 0, 0] ![0, 0, 0, s, 0, 1, 0] then
      Polynomial.nthRootsFinset 5 (h.choose ^ 5) else ∅
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset B
  obtain ⟨c', hc', hiso⟩ := hR (![1, 0, 0, 0], ![0, 0, 0, s, 0, 1, 0])
    (OMA.P280023.smooth s) (OMA.P280023.ss s)
  apply hs
  rw [Finset.mem_biUnion]
  refine ⟨c', hc', ?_⟩
  have hex : ∃ s, OMA.S_mo_280023.IsIso c'.1 c'.2 ![1, 0, 0, 0] ![0, 0, 0, s, 0, 1, 0] := ⟨s, hiso⟩
  rw [dif_pos hex, Polynomial.mem_nthRootsFinset (by norm_num)]
  exact OMA.P280023.key _ _ _ _ hex.choose_spec hiso