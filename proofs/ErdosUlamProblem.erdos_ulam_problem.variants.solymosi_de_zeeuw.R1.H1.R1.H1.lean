import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic

namespace OMA.UlamGenus

open Polynomial
noncomputable section

section Sextic

def quad (v : ℚ × ℚ) : ℚ[X] := (X - C v.1) ^ 2 + C v.2

lemma quad_eq (v : ℚ × ℚ) : quad v = X ^ 2 - C (2 * v.1) * X + C (v.1 ^ 2 + v.2) := by
  unfold quad
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

lemma quad_monic (v : ℚ × ℚ) : (quad v).Monic := by
  unfold quad
  have h1 : ((X - C v.1) ^ 2 : ℚ[X]).Monic := (monic_X_sub_C v.1).pow 2
  have hdeg : (C v.2 : ℚ[X]).degree < ((X - C v.1) ^ 2 : ℚ[X]).degree := by
    rw [degree_pow, degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  exact h1.add_of_left hdeg

lemma quad_natDegree (v : ℚ × ℚ) : (quad v).natDegree = 2 := by
  unfold quad
  have h1 : ((X - C v.1) ^ 2 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C]
  have hlt : (C v.2 : ℚ[X]).natDegree < ((X - C v.1) ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_C, h1]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1]

lemma quad_ne_zero (v : ℚ × ℚ) : quad v ≠ 0 := (quad_monic v).ne_zero

lemma quad_eval_pos {v : ℚ × ℚ} (hv : 0 < v.2) (x : ℚ) : 0 < (quad v).eval x := by
  unfold quad
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  nlinarith [sq_nonneg (x - v.1)]

lemma quad_irreducible {v : ℚ × ℚ} (hv : 0 < v.2) : Irreducible (quad v) := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [quad_natDegree] at this
    omega
  · intro f g hfg
    have hne : f * g ≠ 0 := hfg ▸ quad_ne_zero v
    have hf0 : f ≠ 0 := left_ne_zero_of_mul hne
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hne
    have hdeg : f.natDegree + g.natDegree = 2 := by
      rw [← natDegree_mul hf0 hg0, ← hfg, quad_natDegree]
    by_cases hf : f.natDegree = 0
    · left
      exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hf0, hf]; rfl)
    · by_cases hg : g.natDegree = 0
      · right
        exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0, hg]; rfl)
      · exfalso
        have hf1 : f.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hf0, hf1]; rfl)
        have hroot : (quad v).eval r = 0 := by
          rw [hfg, eval_mul, IsRoot.def.mp hr, zero_mul]
        linarith [quad_eval_pos hv r]

lemma quad_injective : Function.Injective quad := by
  intro v w hvw
  have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) hvw
  have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) hvw
  rw [quad_eq, quad_eq] at h1 h0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1 h0
  norm_num at h1 h0
  have hv1 : v.1 = w.1 := by linarith
  rw [hv1] at h0
  have hv2 : v.2 = w.2 := by linarith
  exact Prod.ext hv1 hv2

lemma isCoprime_of_irreducible_not_dvd {f g : ℚ[X]} (hf : Irreducible f) (hnd : ¬ f ∣ g) :
    IsCoprime f g := by
  let g0 := EuclideanDomain.gcd f g
  have hg0f : g0 ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hg0g : g0 ∣ g := EuclideanDomain.gcd_dvd_right f g
  obtain ⟨c, hc⟩ := hg0f
  have hu : IsUnit g0 := by
    rcases hf.isUnit_or_isUnit hc with h | h
    · exact h
    · exfalso
      obtain ⟨u, huEq⟩ := h
      apply hnd
      have hfd : f ∣ g0 := ⟨((u⁻¹ : ℚ[X]ˣ) : ℚ[X]), by
        have := congrArg (· * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) hc
        rw [mul_assoc, ← huEq, u.mul_inv, mul_one] at this
        exact this.symm⟩
      exact hfd.trans hg0g
  obtain ⟨u, huEq⟩ := hu
  have hab : g0 = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
    EuclideanDomain.gcd_eq_gcd_ab f g
  refine ⟨EuclideanDomain.gcdA f g * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]),
    EuclideanDomain.gcdB f g * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]), ?_⟩
  have h1 : g0 * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) = 1 := by rw [← huEq]; exact u.mul_inv
  linear_combination h1 - ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * hab

lemma quad_isCoprime {v w : ℚ × ℚ} (hv : 0 < v.2) (hw : 0 < w.2) (hne : v ≠ w) :
    IsCoprime (quad v) (quad w) := by
  have hirrv := quad_irreducible hv
  have hirrw := quad_irreducible hw
  refine isCoprime_of_irreducible_not_dvd hirrv ?_
  intro hdvd
  obtain ⟨c, hc⟩ := hdvd
  have huc : IsUnit c := (hirrw.isUnit_or_isUnit hc).resolve_left hirrv.not_isUnit
  have h1 : quad v = quad w := by
    have hlc := congrArg leadingCoeff hc
    rw [leadingCoeff_mul, (quad_monic v).leadingCoeff, (quad_monic w).leadingCoeff, one_mul] at hlc
    have hc0 : c.natDegree = 0 := natDegree_eq_zero_of_isUnit huc
    have hc_eq : c = 1 := by
      rw [eq_C_of_natDegree_eq_zero hc0]
      have : c.coeff 0 = 1 := by
        rw [← coeff_natDegree, hc0] at hlc
        exact hlc.symm
      rw [this, map_one]
    rw [hc_eq, mul_one] at hc
    exact hc.symm
  exact hne (quad_injective h1)

lemma isCoprime_of_dvd {a b c d : ℚ[X]} (h : IsCoprime a b) (hac : c ∣ a) (hbd : d ∣ b) :
    IsCoprime c d := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨x, rfl⟩ := hac
  obtain ⟨y, rfl⟩ := hbd
  exact ⟨u * x, v * y, by linear_combination huv⟩

lemma squarefree_mul_of_isCoprime {f g : ℚ[X]} (hcop : IsCoprime f g)
    (hf : Squarefree f) (hg : Squarefree g) : Squarefree (f * g) := by
  intro d hd
  let d1 := EuclideanDomain.gcd d f
  let d2 := EuclideanDomain.gcd d g
  have hd1f : d1 ∣ f := EuclideanDomain.gcd_dvd_right d f
  have hd2g : d2 ∣ g := EuclideanDomain.gcd_dvd_right d g
  have hd1d : d1 ∣ d := EuclideanDomain.gcd_dvd_left d f
  have hd2d : d2 ∣ d := EuclideanDomain.gcd_dvd_left d g
  obtain ⟨c, hc⟩ := hd
  have hdd : d ∣ d1 * d2 := by
    have hab1 := EuclideanDomain.gcd_eq_gcd_ab d f
    have h1 : d ∣ d1 * g := by
      refine ⟨EuclideanDomain.gcdA d f * g + EuclideanDomain.gcdB d f * (d * c), ?_⟩
      linear_combination g * hab1 + EuclideanDomain.gcdB d f * hc
    obtain ⟨q1, hq1⟩ := hd1d
    have hq1_dvd : q1 ∣ g := by
      have : d1 * q1 ∣ d1 * g := hq1 ▸ h1
      have hd10 : d1 ≠ 0 := by
        intro h0
        have hf0 : f = 0 := zero_dvd_iff.mp (h0 ▸ hd1f)
        exact hf.ne_zero hf0
      exact (mul_dvd_mul_iff_left hd10).mp this
    have hq1d2 : q1 ∣ d2 := EuclideanDomain.dvd_gcd (⟨d1, by rw [hq1, mul_comm]⟩) hq1_dvd
    obtain ⟨r, hr⟩ := hq1d2
    exact ⟨r, by rw [hq1, hr]; ring⟩
  have hd1sq : d1 * d1 ∣ f := by
    have hdd1 : d1 * d1 ∣ d * d := mul_dvd_mul hd1d hd1d
    have hfg : d1 * d1 ∣ f * g := hdd1.trans ⟨c, hc⟩
    have hcop_g : IsCoprime (d1 * d1) g :=
      (isCoprime_of_dvd hcop hd1f (dvd_refl g)).mul_left (isCoprime_of_dvd hcop hd1f (dvd_refl g))
    exact hcop_g.dvd_of_dvd_mul_right hfg
  have hd2sq : d2 * d2 ∣ g := by
    have hdd2 : d2 * d2 ∣ d * d := mul_dvd_mul hd2d hd2d
    have hfg : d2 * d2 ∣ f * g := hdd2.trans ⟨c, hc⟩
    have hcop_f : IsCoprime (d2 * d2) f :=
      (isCoprime_of_dvd hcop.symm hd2g (dvd_refl f)).mul_left
        (isCoprime_of_dvd hcop.symm hd2g (dvd_refl f))
    exact hcop_f.dvd_of_dvd_mul_left hfg
  exact isUnit_of_dvd_unit hdd ((hf d1 hd1sq).mul (hg d2 hd2sq))

lemma sextic_monic (a b c : ℚ × ℚ) : (quad a * quad b * quad c).Monic :=
  ((quad_monic a).mul (quad_monic b)).mul (quad_monic c)

lemma sextic_natDegree (a b c : ℚ × ℚ) : (quad a * quad b * quad c).natDegree = 6 := by
  have hab : quad a * quad b ≠ 0 := mul_ne_zero (quad_ne_zero a) (quad_ne_zero b)
  rw [natDegree_mul hab (quad_ne_zero c), natDegree_mul (quad_ne_zero a) (quad_ne_zero b),
    quad_natDegree, quad_natDegree, quad_natDegree]

lemma sextic_squarefree {a b c : ℚ × ℚ} (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Squarefree (quad a * quad b * quad c) := by
  have sa := (quad_irreducible ha).squarefree
  have sb := (quad_irreducible hb).squarefree
  have sc := (quad_irreducible hc).squarefree
  have cab := quad_isCoprime ha hb hab
  have cac := quad_isCoprime ha hc hac
  have cbc := quad_isCoprime hb hc hbc
  have sab : Squarefree (quad a * quad b) := squarefree_mul_of_isCoprime cab sa sb
  exact squarefree_mul_of_isCoprime (cac.mul_left cbc) sab sc

lemma not_isSquare_of_squarefree_of_natDegree_pos {p : ℚ[X]} (hs : Squarefree p)
    (hd : 0 < p.natDegree) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  have hunit : IsUnit r := hs r (by rw [hr])
  have hr0 : r.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have hp0 : p.natDegree = 0 := by
    rw [hr]
    by_cases hrz : r = 0
    · simp [hrz]
    · rw [natDegree_mul hrz hrz, hr0]
  omega

end Sextic

section CoverAlgebra

abbrev CoverRing (p : ℚ[X]) : Type := AdjoinRoot ((X : Polynomial (ℚ[X])) ^ 2 - C p)
abbrev Chart (p : ℚ[X]) : Type := QuadraticAlgebra ℚ[X] p 0

def chartToCover (p : ℚ[X]) : Chart p →ₐ[ℚ[X]] CoverRing p :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root _, by
    have h := AdjoinRoot.eval₂_root ((X : Polynomial (ℚ[X])) ^ 2 - C p)
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    rw [← sq, h]
    simp [Algebra.smul_def]⟩

def coverToChart (p : ℚ[X]) : CoverRing p →ₐ[ℚ[X]] Chart p :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ[X] (Chart p)) QuadraticAlgebra.omega (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp)

def chartEquiv (p : ℚ[X]) : Chart p ≃ₐ[ℚ[X]] CoverRing p :=
  AlgEquiv.ofAlgHom (chartToCover p) (coverToChart p)
    (by
      apply AdjoinRoot.algHom_ext
      simp [chartToCover, coverToChart])
    (by
      apply QuadraticAlgebra.algHom_ext
      simp [chartToCover, coverToChart])

lemma chart_isDomain {p : ℚ[X]} (hp : ¬ IsSquare p) : IsDomain (Chart p) := by
  have : Nontrivial (Chart p) := ⟨⟨0, 1, fun h => by
    have := congrArg QuadraticAlgebra.re h
    simp [QuadraticAlgebra.re_one] at this⟩⟩
  have : NoZeroDivisors (Chart p) := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨hx, hy⟩ := h
    have hre : x.re * y.re + p * x.im * y.im = 0 := by
      have := congrArg QuadraticAlgebra.re hxy
      simpa [mul_assoc] using this
    have him : x.re * y.im + x.im * y.re = 0 := by
      have := congrArg QuadraticAlgebra.im hxy
      simpa using this
    by_cases hxi : x.im = 0
    · have hxr : x.re ≠ 0 := fun h0 => hx (QuadraticAlgebra.ext h0 hxi)
      simp [hxi] at hre him
      have hyr : y.re = 0 := hre.resolve_left hxr
      have hyi : y.im = 0 := him.resolve_left hxr
      exact hy (QuadraticAlgebra.ext hyr hyi)
    · by_cases hyi : y.im = 0
      · have hyr : y.re ≠ 0 := fun h0 => hy (QuadraticAlgebra.ext h0 hyi)
        rw [hyi, mul_zero, add_zero] at hre
        rw [hyi, mul_zero, zero_add] at him
        have hxr : x.re = 0 := (mul_eq_zero.mp hre).resolve_right hyr
        have hxi' : x.im = 0 := (mul_eq_zero.mp him).resolve_right hyr
        exact hxi hxi'
      · have hsq : (x.re ^ 2 - p * x.im ^ 2) * y.im = 0 := by
          linear_combination x.re * him - x.im * hre
        have hsq0 : x.re ^ 2 = p * x.im ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hyi)
        let g := EuclideanDomain.gcd x.re x.im
        have hg0 : g ≠ 0 := fun h0 => hxi ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
        obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left x.re x.im
        obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right x.re x.im
        have hcop : IsCoprime a b := by
          have huv := EuclideanDomain.gcd_eq_gcd_ab x.re x.im
          refine ⟨EuclideanDomain.gcdA x.re x.im, EuclideanDomain.gcdB x.re x.im, ?_⟩
          apply mul_left_cancel₀ hg0
          linear_combination -huv - EuclideanDomain.gcdA x.re x.im * ha - EuclideanDomain.gcdB x.re x.im * hb
        have habsq : a ^ 2 = p * b ^ 2 := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
          calc
            g ^ 2 * a ^ 2 = (g * a) ^ 2 := by ring
            _ = x.re ^ 2 := by rw [← ha]
            _ = p * x.im ^ 2 := hsq0
            _ = p * (g * b) ^ 2 := by rw [← hb]
            _ = g ^ 2 * (p * b ^ 2) := by ring
        have hbdvd : b ∣ a ^ 2 := ⟨p * b, by linear_combination habsq⟩
        have hbu : IsUnit b := by
          have hcb : IsCoprime b (a ^ 2) := hcop.symm.pow_right
          exact hcb.isUnit_of_dvd' (dvd_refl b) hbdvd
        obtain ⟨u, rfl⟩ := hbu
        exact hp ⟨a * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]), by
          apply mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero)
          have hu : (u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) = 1 := u.mul_inv
          calc
            (u : ℚ[X]) ^ 2 * p = p * (u : ℚ[X]) ^ 2 := by ring
            _ = a ^ 2 := habsq.symm
            _ = (a * 1) * (a * 1) := by ring
            _ = (a * ((u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]))) *
                (a * ((u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]))) := by rw [hu]
            _ = (u : ℚ[X]) ^ 2 * (a * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) *
                (a * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]))) := by ring⟩⟩
  exact NoZeroDivisors.to_isDomain _

lemma coverRing_isDomain {p : ℚ[X]} (hp : ¬ IsSquare p) : IsDomain (CoverRing p) := by
  have := chart_isDomain hp
  exact Function.Injective.isDomain (chartEquiv p).symm.toRingEquiv.toRingHom
    (chartEquiv p).symm.injective

lemma chart_isNoetherianRing (p : ℚ[X]) : IsNoetherianRing (Chart p) := by
  have hfg : Algebra.FiniteType ℚ[X] (Chart p) := by
    refine ⟨⟨{QuadraticAlgebra.omega}, ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨r, i⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega r i, Algebra.smul_def]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))
  exact Algebra.FiniteType.isNoetherianRing ℚ[X] (Chart p)

end CoverAlgebra

section DVRTool

def locSubring {K : Type*} [Field K] (R : Subring K) (m : Ideal R) [hm : m.IsPrime] : Subring K where
  carrier := {z : K | ∃ a s : R, s ∉ m ∧ z * (s : K) = (a : K)}
  zero_mem' := ⟨0, 1, fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h), by simp⟩
  one_mem' := ⟨1, 1, fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h), by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, hxs⟩ ⟨b, t, ht, hyt⟩
    refine ⟨a * t + b * s, s * t, fun h => (hm.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (t : K) * hxs + (s : K) * hyt
  neg_mem' := by
    rintro x ⟨a, s, hs, hxs⟩
    refine ⟨-a, s, hs, ?_⟩
    push_cast
    linear_combination -hxs
  mul_mem' := by
    rintro x y ⟨a, s, hs, hxs⟩ ⟨b, t, ht, hyt⟩
    refine ⟨a * b, s * t, fun h => (hm.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (y * (t : K)) * hxs + (a : K) * hyt

lemma le_locSubring {K : Type*} [Field K] (R : Subring K) (m : Ideal R) [hm : m.IsPrime] :
    R ≤ locSubring R m := by
  intro x hx
  refine ⟨⟨x, hx⟩, 1, fun h => hm.ne_top ((Ideal.eq_top_iff_one m).mpr h), by simp⟩

lemma locSubring_isLocalization {K : Type*} [Field K] (R : Subring K) (m : Ideal R) [hm : m.IsPrime] :
    let : Algebra R (locSubring R m) := (Subring.inclusion (le_locSubring R m)).toAlgebra
    IsLocalization.AtPrime (locSubring R m) m := by
  let : Algebra R (locSubring R m) := (Subring.inclusion (le_locSubring R m)).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hs0 : (s : K) ≠ 0 := by
      intro h0
      have : s = 0 := Subtype.ext h0
      exact hs (this ▸ m.zero_mem)
    have hinv : (s : K)⁻¹ ∈ locSubring R m := ⟨1, s, hs, by simp [inv_mul_cancel₀ hs0]⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(s : K)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    change (s : K) * (s : K)⁻¹ = 1
    exact mul_inv_cancel₀ hs0
  · rintro ⟨z, a, s, hs, hzs⟩
    refine ⟨(a, ⟨s, hs⟩), ?_⟩
    apply Subtype.ext
    change z * (s : K) = (a : K)
    exact hzs
  · intro a b hab
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext (congrArg (fun x : locSubring R m => (x : K)) hab)

lemma dvr_decomp {K : Type*} [Field K] (R : Subring K) [hnoeth : IsNoetherianRing R]
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b) :
    ∀ x : locSubring R m, x ≠ 0 →
      ∃ (k : ℕ) (u : (locSubring R m)ˣ), (x : K) = (π : K) ^ k * (u : K) := by
  classical
  let S := locSubring R m
  let : Algebra R S := (Subring.inclusion (le_locSubring R m)).toAlgebra
  have hloc : IsLocalization.AtPrime S m := locSubring_isLocalization R m
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing m.primeCompl S hnoeth
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S m
  let πS : S := algebraMap R S π
  have hmax : IsLocalRing.maximalIdeal S = Ideal.span {πS} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m S]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      obtain ⟨b, s, hs, hEq⟩ := hgen a ha
      have hsu : IsUnit (algebraMap R S s) := IsLocalization.map_units S (⟨s, hs⟩ : m.primeCompl)
      obtain ⟨us, hus⟩ := hsu
      have hmap : algebraMap R S s * algebraMap R S a = πS * algebraMap R S b := by
        rw [← map_mul, ← map_mul, hEq]
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨(us⁻¹ : Sˣ) * algebraMap R S b, ?_⟩
      apply mul_left_cancel₀ (show algebraMap R S s ≠ 0 from by
        rw [← hus]; exact us.ne_zero)
      calc
        algebraMap R S s * algebraMap R S a = πS * algebraMap R S b := hmap
        _ = (algebraMap R S s * (us⁻¹ : Sˣ)) * (πS * algebraMap R S b) := by
          rw [← hus, Units.mul_inv, one_mul]
        _ = algebraMap R S s * (πS * ((us⁻¹ : Sˣ) * algebraMap R S b)) := by ring
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ hπm
  have hinf : (⨅ k : ℕ, (Ideal.span {πS}) ^ k) = ⊥ := by
    rw [← hmax]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S) Ideal.IsPrime.ne_top'
  intro x hx0
  have hex : ∃ k : ℕ, x ∉ (Ideal.span {πS}) ^ k := by
    by_contra hall
    push Not at hall
    have hxbot : x ∈ (⊥ : Ideal S) := by
      rw [← hinf, Ideal.mem_iInf]
      exact hall
    exact hx0 (Ideal.mem_bot.mp hxbot)
  let k := Nat.find hex
  have hk_not : x ∉ (Ideal.span {πS}) ^ k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq, pow_zero, Ideal.one_eq_top] at hk_not
    exact hk_not trivial
  have hk_mem : x ∈ (Ideal.span {πS}) ^ (k - 1) := by
    by_contra hnot
    exact Nat.find_min hex (show k - 1 < k by omega) hnot
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hk_mem hk_not
  obtain ⟨v, hv⟩ := hk_mem
  have hv_unit : IsUnit v := by
    by_contra hnu
    have hvm : v ∈ IsLocalRing.maximalIdeal S := (IsLocalRing.mem_maximalIdeal v).mpr hnu
    rw [hmax, Ideal.mem_span_singleton] at hvm
    obtain ⟨w, hw⟩ := hvm
    apply hk_not
    refine ⟨w, ?_⟩
    rw [hv, hw, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk_pos]
  obtain ⟨u, rfl⟩ := hv_unit
  refine ⟨k - 1, u, ?_⟩
  have hval := congrArg Subtype.val hv
  have hπval : (πS : K) = (π : K) := rfl
  simpa [hπval] using hval

lemma dvr_mem_or_inv_mem {K : Type*} [Field K] (R : Subring K) [IsNoetherianRing R]
    (hfrac : ∀ z : K, ∃ a b : R, b ≠ 0 ∧ z * (b : K) = (a : K))
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b)
    (z : K) : z ∈ locSubring R m ∨ z⁻¹ ∈ locSubring R m := by
  by_cases hz : z = 0
  · left; rw [hz]; exact (locSubring R m).zero_mem
  obtain ⟨a, b, hb0, hzb⟩ := hfrac z
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : z * (b : K) = 0 := by simpa [h0] using hzb
    have hbK : (b : K) ≠ 0 := fun hb => hb0 (Subtype.ext hb)
    exact hz ((mul_eq_zero.mp h1).resolve_right hbK)
  let aS : locSubring R m := ⟨(a : K), le_locSubring R m a.2⟩
  let bS : locSubring R m := ⟨(b : K), le_locSubring R m b.2⟩
  have haS : aS ≠ 0 := fun h => ha0 (Subtype.ext (show (a : K) = 0 from congrArg Subtype.val h))
  have hbS : bS ≠ 0 := fun h => hb0 (Subtype.ext (show (b : K) = 0 from congrArg Subtype.val h))
  obtain ⟨i, ua, hua⟩ := dvr_decomp R m π hπ0 hπm hgen aS haS
  obtain ⟨j, ub, hub⟩ := dvr_decomp R m π hπ0 hπm hgen bS hbS
  have hπK : (π : K) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have hba : z = (a : K) / (b : K) := eq_div_of_mul_eq (fun h => hb0 (Subtype.ext h)) hzb
  have hubK : ((ub : locSubring R m) : K) ≠ 0 := fun h0 => ub.ne_zero (Subtype.ext h0)
  have huaK : ((ua : locSubring R m) : K) ≠ 0 := fun h0 => ua.ne_zero (Subtype.ext h0)
  have hpiS : (π : K) ∈ locSubring R m := le_locSubring R m π.2
  have hinvb : (((ub⁻¹ : (locSubring R m)ˣ) : locSubring R m) : K) = ((ub : locSubring R m) : K)⁻¹ := by
    apply mul_left_cancel₀ hubK
    rw [mul_inv_cancel₀ hubK]
    exact congrArg Subtype.val ub.mul_inv
  have hinva : (((ua⁻¹ : (locSubring R m)ˣ) : locSubring R m) : K) = ((ua : locSubring R m) : K)⁻¹ := by
    apply mul_left_cancel₀ huaK
    rw [mul_inv_cancel₀ huaK]
    exact congrArg Subtype.val ua.mul_inv
  have hdiv : z = (π : K) ^ (i : ℤ) / (π : K) ^ (j : ℤ) *
      (((ua : locSubring R m) : K) * (((ub⁻¹ : (locSubring R m)ˣ) : locSubring R m) : K)) := by
    rw [hba, show (a : K) = (aS : K) from rfl, show (b : K) = (bS : K) from rfl, hua, hub, hinvb]
    simp only [zpow_natCast]
    field_simp
  by_cases hij : j ≤ i
  · left
    have hpow : (π : K) ^ (i : ℤ) / (π : K) ^ (j : ℤ) = (π : K) ^ (i - j) := by
      rw [← zpow_sub₀ hπK, ← Nat.cast_sub hij, zpow_natCast]
    rw [hdiv, hpow]
    exact mul_mem (pow_mem hpiS (i - j)) (mul_mem ua.1.2 (ub⁻¹).1.2)
  · right
    have hji : i ≤ j := by omega
    have hpow : (π : K) ^ (j : ℤ) / (π : K) ^ (i : ℤ) = (π : K) ^ (j - i) := by
      rw [← zpow_sub₀ hπK, ← Nat.cast_sub hji, zpow_natCast]
    have hinvz : z⁻¹ = (π : K) ^ (j - i) *
        (((ub : locSubring R m) : K) * (((ua⁻¹ : (locSubring R m)ˣ) : locSubring R m) : K)) := by
      rw [hdiv, hinva, hinvb, mul_inv, inv_div, hpow]
      simp only [mul_inv, inv_inv]
      ring
    rw [hinvz]
    exact mul_mem (pow_mem hpiS (j - i)) (mul_mem ub.1.2 (ua⁻¹).1.2)

def dvrVal {K : Type*} [Field K] (R : Subring K) [IsNoetherianRing R]
    (hfrac : ∀ z : K, ∃ a b : R, b ≠ 0 ∧ z * (b : K) = (a : K))
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b) : ValuationSubring K where
  toSubring := locSubring R m
  mem_or_inv_mem' := dvr_mem_or_inv_mem R hfrac m π hπ0 hπm hgen

lemma dvrVal_inv_pi_not_mem {K : Type*} [Field K] (R : Subring K) [IsNoetherianRing R]
    (hfrac : ∀ z : K, ∃ a b : R, b ≠ 0 ∧ z * (b : K) = (a : K))
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b) :
    (π : K)⁻¹ ∉ dvrVal R hfrac m π hπ0 hπm hgen := by
  rintro ⟨a, s, hs, hEq⟩
  have hπK : (π : K) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have hsEq : s = π * a := by
    apply Subtype.ext
    push_cast
    apply mul_left_cancel₀ (inv_ne_zero hπK)
    calc
      (π : K)⁻¹ * (s : K) = (a : K) := hEq
      _ = (π : K)⁻¹ * ((π : K) * (a : K)) := by rw [← mul_assoc, inv_mul_cancel₀ hπK, one_mul]
  exact hs (hsEq ▸ Ideal.mul_mem_right a m hπm)

lemma dvrVal_ne_top {K : Type*} [Field K] (R : Subring K) [IsNoetherianRing R]
    (hfrac : ∀ z : K, ∃ a b : R, b ≠ 0 ∧ z * (b : K) = (a : K))
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b) :
    dvrVal R hfrac m π hπ0 hπm hgen ≠ ⊤ := by
  intro htop
  have hmem : (π : K)⁻¹ ∈ dvrVal R hfrac m π hπ0 hπm hgen := by
    rw [htop]; exact ValuationSubring.mem_top _
  exact dvrVal_inv_pi_not_mem R hfrac m π hπ0 hπm hgen hmem

lemma dvrVal_unique {K : Type*} [Field K] (R : Subring K) [IsNoetherianRing R]
    (hfrac : ∀ z : K, ∃ a b : R, b ≠ 0 ∧ z * (b : K) = (a : K))
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b)
    (W : ValuationSubring K) (hRW : R ≤ W.toSubring)
    (hmW : ∀ a ∈ m, a ≠ 0 → (a : K)⁻¹ ∉ W) :
    W = dvrVal R hfrac m π hπ0 hπm hgen := by
  have hle : (dvrVal R hfrac m π hπ0 hπm hgen).toSubring ≤ W.toSubring := by
    rintro z ⟨a, s, hs, hzs⟩
    have hs0 : (s : K) ≠ 0 := fun h0 => hs (by
      have : s = 0 := Subtype.ext h0
      exact this ▸ m.zero_mem)
    have hsinv : (s : K)⁻¹ ∈ W := by
      by_contra hnot
      have htop : m ⊔ Ideal.span {s} = ⊤ := by
        by_contra hne
        have heq := hm.eq_of_le hne le_sup_left
        have hsm : s ∈ m ⊔ Ideal.span {s} := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton s))
        rw [← heq] at hsm
        exact hs hsm
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨x, hx, y, hy, hxy⟩ := htop
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      have hxW : (⟨(x : K), hRW x.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
        by_cases hx0 : (x : K) = 0
        · have : (⟨(x : K), hRW x.2⟩ : W) = 0 := Subtype.ext hx0
          exact this ▸ (IsLocalRing.maximalIdeal W).zero_mem
        · rw [IsLocalRing.mem_maximalIdeal]
          intro hu
          obtain ⟨u, huEq⟩ := hu
          have : ((u⁻¹ : Wˣ) : K) = (x : K)⁻¹ := by
            apply mul_left_cancel₀ hx0
            rw [mul_inv_cancel₀ hx0, ← show ((u : W) : K) = (x : K) from congrArg Subtype.val huEq]
            exact congrArg Subtype.val u.mul_inv
          exact hmW x hx (fun h => hx0 (congrArg Subtype.val h)) (this ▸ (u⁻¹).1.2)
      have hsW : (⟨(s : K), hRW s.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        obtain ⟨u, huEq⟩ := hu
        have : ((u⁻¹ : Wˣ) : K) = (s : K)⁻¹ := by
          apply mul_left_cancel₀ hs0
          rw [mul_inv_cancel₀ hs0, ← show ((u : W) : K) = (s : K) from congrArg Subtype.val huEq]
          exact congrArg Subtype.val u.mul_inv
        exact hnot (this ▸ (u⁻¹).1.2)
      have h1 : (1 : W) ∈ IsLocalRing.maximalIdeal W := by
        have hsum : (⟨(x : K), hRW x.2⟩ : W) + ⟨(s : K), hRW s.2⟩ * ⟨(r : K), hRW r.2⟩ = 1 := by
          apply Subtype.ext
          have := congrArg Subtype.val hxy
          simpa using this
        rw [← hsum]
        exact Ideal.add_mem _ hxW (Ideal.mul_mem_right _ _ hsW)
      exact (IsLocalRing.maximalIdeal.isMaximal W).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hzEq : z = (a : K) * (s : K)⁻¹ := by
      apply mul_right_cancel₀ hs0
      rw [hzs, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    rw [hzEq]
    exact mul_mem (hRW a.2) hsinv
  apply ValuationSubring.ext
  intro z
  constructor
  · intro hzW
    by_contra hzV
    have hinvV : z⁻¹ ∈ dvrVal R hfrac m π hπ0 hπm hgen :=
      (dvrVal R hfrac m π hπ0 hπm hgen).mem_or_inv_mem z |>.resolve_left hzV
    have hz0 : z ≠ 0 := fun h0 => hzV (h0 ▸ (dvrVal R hfrac m π hπ0 hπm hgen).zero_mem)
    have hinv0 : (⟨z⁻¹, hinvV⟩ : locSubring R m) ≠ 0 := fun h =>
      inv_ne_zero hz0 (congrArg Subtype.val h)
    obtain ⟨k, u, hu⟩ := dvr_decomp R m π hπ0 hπm hgen ⟨z⁻¹, hinvV⟩ hinv0
    have hkpos : 0 < k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      rw [hkeq, pow_zero, one_mul] at hu
      have hzEq : z = ((u⁻¹ : (locSubring R m)ˣ) : K) := by
        apply mul_left_cancel₀ (inv_ne_zero hz0)
        rw [inv_mul_cancel₀ hz0, show z⁻¹ = ((u : locSubring R m) : K) from hu]
        exact (congrArg Subtype.val u.mul_inv).symm
      exact hzV (hzEq ▸ (u⁻¹).1.2)
    have hπinvW : (π : K)⁻¹ ∈ W := by
      have hπK : (π : K) ≠ 0 := fun h => hπ0 (Subtype.ext h)
      have huW : ((u : locSubring R m) : K) ∈ W := hle u.1.2
      have hzinv : z⁻¹ = (π : K) * ((π : K) ^ (k - 1) * ((u : locSubring R m) : K)) := by
        have : (π : K) ^ k = (π : K) * (π : K) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
        simpa [this, mul_assoc] using hu
      have hEq : (π : K)⁻¹ = z * ((π : K) ^ (k - 1) * ((u : locSubring R m) : K)) := by
        have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
        have h2 : (π : K) * (π : K)⁻¹ = 1 := mul_inv_cancel₀ hπK
        linear_combination -(π : K)⁻¹ * h1 + (π : K)⁻¹ * z * hzinv +
          (z * ((π : K) ^ (k - 1) * ((u : locSubring R m) : K))) * h2
      rw [hEq]
      exact mul_mem hzW (mul_mem (pow_mem (hRW π.2) (k - 1)) huW)
    exact hmW π hπm hπ0 hπinvW
  · exact fun hz => hle hz

lemma dvrVal_div_pow_mem {K : Type*} [Field K] (R : Subring K) [IsNoetherianRing R]
    (hfrac : ∀ z : K, ∃ a b : R, b ≠ 0 ∧ z * (b : K) = (a : K))
    (m : Ideal R) [hm : m.IsMaximal] (π : R) (hπ0 : π ≠ 0) (hπm : π ∈ m)
    (hgen : ∀ a ∈ m, ∃ b s : R, s ∉ m ∧ s * a = π * b) :
    ∀ (k : ℕ) (a : R), a ∈ m ^ k →
      (a : K) / (π : K) ^ k ∈ dvrVal R hfrac m π hπ0 hπm hgen := by
  intro k
  induction k with
  | zero =>
    intro a _
    simp only [pow_zero, div_one]
    exact le_locSubring R m a.2
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    have hπK : (π : K) ≠ 0 := fun h => hπ0 (Subtype.ext h)
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      have hxmem := ih x hx
      obtain ⟨b, s, hs, hEq⟩ := hgen y hy
      have hymem : (y : K) / (π : K) ∈ dvrVal R hfrac m π hπ0 hπm hgen := by
        refine ⟨b, s, hs, ?_⟩
        have hEqK : (s : K) * (y : K) = (π : K) * (b : K) := by
          have := congrArg Subtype.val hEq
          simpa using this
        rw [div_mul_eq_mul_div, mul_comm (y : K) (s : K), hEqK, mul_div_cancel_left₀ _ hπK]
      have hprod : ((x * y : R) : K) / (π : K) ^ (k + 1) =
          ((x : K) / (π : K) ^ k) * ((y : K) / (π : K)) := by
        push_cast
        rw [pow_succ]
        field_simp [hπK]
      rw [hprod]
      exact mul_mem hxmem hymem
    · intro x y hx hy
      have hadd : ((x + y : R) : K) / (π : K) ^ (k + 1) =
          (x : K) / (π : K) ^ (k + 1) + (y : K) / (π : K) ^ (k + 1) := by
        push_cast
        rw [add_div]
      rw [hadd]
      exact add_mem hx hy

end DVRTool

section DoubleCoverField

variable {p : ℚ[X]} [IsDomain (CoverRing p)]

abbrev KField (p : ℚ[X]) [IsDomain (CoverRing p)] : Type := FractionRing (CoverRing p)

def ι (p : ℚ[X]) [IsDomain (CoverRing p)] : Chart p →+* KField p :=
  (algebraMap (CoverRing p) (KField p)).comp (chartEquiv p).toRingHom

lemma ι_injective : Function.Injective (ι p) :=
  (IsFractionRing.injective (CoverRing p) (KField p)).comp (chartEquiv p).injective

def polyMap (p : ℚ[X]) [IsDomain (CoverRing p)] : ℚ[X] →+* KField p :=
  (ι p).comp (algebraMap ℚ[X] (Chart p))

lemma polyMap_injective : Function.Injective (polyMap p) := by
  intro a b hab
  have h1 : algebraMap ℚ[X] (Chart p) a = algebraMap ℚ[X] (Chart p) b := ι_injective hab
  have h2 := congrArg QuadraticAlgebra.re h1
  simpa using h2

lemma polyMap_C (q : ℚ) : polyMap p (C q) = algebraMap ℚ (KField p) q := by
  have h1 : ((polyMap p).comp C) q = (q : KField p) := map_ratCast ((polyMap p).comp C) q
  have h2 : algebraMap ℚ (KField p) q = (q : KField p) := map_ratCast (algebraMap ℚ (KField p)) q
  exact h1.trans h2.symm

lemma two_ne_zero_K : (2 : KField p) ≠ 0 := by
  intro h
  have h1 : polyMap p (C (2 : ℚ)) = polyMap p 0 := by
    simpa [map_ofNat] using h
  have h2 : (C (2 : ℚ) : ℚ[X]) = 0 := polyMap_injective h1
  have h3 : (2 : ℚ) = 0 := Polynomial.C_injective (by simpa using h2)
  norm_num at h3

def xK (p : ℚ[X]) [IsDomain (CoverRing p)] : KField p := polyMap p X

def yK (p : ℚ[X]) [IsDomain (CoverRing p)] : KField p := ι p QuadraticAlgebra.omega

lemma ι_mk (f g : ℚ[X]) : ι p ⟨f, g⟩ = polyMap p f + polyMap p g * yK p := by
  rw [QuadraticAlgebra.mk_eq_add_smul_omega f g, Algebra.smul_def, map_add, map_mul]
  rfl

lemma yK_sq : yK p ^ 2 = polyMap p p := by
  unfold yK polyMap
  rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

lemma xK_ne_zero : xK p ≠ 0 := by
  intro h
  have : (X : ℚ[X]) = 0 := polyMap_injective (by simpa [xK] using h)
  exact Polynomial.X_ne_zero this

lemma yK_ne_zero (hp0 : p ≠ 0) : yK p ≠ 0 := by
  intro h
  have hsq : polyMap p p = 0 := by rw [← yK_sq, h, zero_pow (by norm_num)]
  exact hp0 (polyMap_injective (by simpa using hsq))

def conjChart (p : ℚ[X]) : Chart p ≃+* Chart p where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext <;> simp <;> ring
  map_add' x y := by
    ext <;> simp <;> ring

def conjCover (p : ℚ[X]) : CoverRing p ≃+* CoverRing p :=
  (chartEquiv p).toRingEquiv.symm.trans ((conjChart p).trans (chartEquiv p).toRingEquiv)

def σ (p : ℚ[X]) [IsDomain (CoverRing p)] : KField p ≃+* KField p :=
  IsFractionRing.ringEquivOfRingEquiv (conjCover p)

lemma σ_ι (x : Chart p) : σ p (ι p x) = ι p (conjChart p x) := by
  change IsFractionRing.ringEquivOfRingEquiv (conjCover p)
    (algebraMap (CoverRing p) (KField p) (chartEquiv p x)) =
    algebraMap (CoverRing p) (KField p) (chartEquiv p (conjChart p x))
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [conjCover]

lemma σ_polyMap (f : ℚ[X]) : σ p (polyMap p f) = polyMap p f := by
  change σ p (ι p ⟨f, 0⟩) = ι p ⟨f, 0⟩
  rw [σ_ι]
  simp [conjChart]

lemma σ_xK : σ p (xK p) = xK p := σ_polyMap X

lemma σ_yK : σ p (yK p) = -yK p := by
  change σ p (ι p ⟨0, 1⟩) = -ι p ⟨0, 1⟩
  rw [σ_ι, ← map_neg]
  congr 1

lemma σ_involutive (z : KField p) : σ p (σ p z) = z := by
  have heq : ((σ p).toRingHom.comp (σ p).toRingHom) = RingHom.id (KField p) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (CoverRing p))
    apply RingHom.ext
    intro a
    obtain ⟨x, rfl⟩ := (chartEquiv p).surjective a
    change σ p (σ p (ι p x)) = ι p x
    rw [σ_ι, σ_ι]
    congr 1
    ext <;> simp [conjChart]
  exact congrArg (fun f : KField p →+* KField p => f z) heq

lemma chart_isDomain_of_cover : IsDomain (Chart p) :=
  Function.Injective.isDomain (ι p) ι_injective

lemma exists_poly_denom (z : KField p) :
    ∃ f g d : ℚ[X], d ≠ 0 ∧ z * polyMap p d = polyMap p f + polyMap p g * yK p := by
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (CoverRing p)) z
  let x : Chart p := (chartEquiv p).symm a
  let y : Chart p := (chartEquiv p).symm b.1
  have hy0 : y ≠ 0 := by
    intro h0
    have hb0 : (b : CoverRing p) = 0 := by
      have := congrArg (chartEquiv p) h0
      simpa [y] using this
    exact nonZeroDivisors.ne_zero b.2 hb0
  haveI : IsDomain (Chart p) := chart_isDomain_of_cover
  have hyc0 : conjChart p y ≠ 0 := by
    intro h0
    exact hy0 ((conjChart p).injective (by simpa using h0))
  have hprod : y * conjChart p y = ⟨y.re ^ 2 - p * y.im ^ 2, 0⟩ := by
    ext <;> simp [conjChart] <;> ring
  let d : ℚ[X] := y.re ^ 2 - p * y.im ^ 2
  have hd0 : d ≠ 0 := by
    intro h0
    have hmul0 : y * conjChart p y = 0 := by
      rw [hprod]
      ext <;> simp [d, h0]
    exact (mul_ne_zero hy0 hyc0) hmul0
  let num : Chart p := x * conjChart p y
  refine ⟨num.re, num.im, d, hd0, ?_⟩
  have hz' : z * ι p y = ι p x := by
    simpa [ι, x, y] using hz
  calc
    z * polyMap p d = z * ι p ⟨d, 0⟩ := rfl
    _ = z * ι p (y * conjChart p y) := by rw [hprod]
    _ = (z * ι p y) * ι p (conjChart p y) := by rw [map_mul, mul_assoc]
    _ = ι p x * ι p (conjChart p y) := by rw [hz']
    _ = ι p num := by rw [← map_mul]
    _ = polyMap p num.re + polyMap p num.im * yK p := by rw [← ι_mk]

lemma chartRange_hfrac :
    ∀ z : KField p, ∃ a b : (ι p).range, b ≠ 0 ∧ z * (b : KField p) = (a : KField p) := by
  intro z
  obtain ⟨f, g, d, hd0, hEq⟩ := exists_poly_denom (p := p) z
  refine ⟨⟨ι p ⟨f, g⟩, ⟨⟨f, g⟩, rfl⟩⟩, ⟨polyMap p d, ⟨⟨d, 0⟩, rfl⟩⟩, ?_, ?_⟩
  · intro h0
    have : polyMap p d = 0 := congrArg Subtype.val h0
    exact hd0 (polyMap_injective (by simpa using this))
  · simpa [ι_mk] using hEq

lemma chartRange_isNoetherian : IsNoetherianRing (ι p).range := by
  haveI : IsNoetherianRing (Chart p) := chart_isNoetherianRing p
  let e : Chart p ≃+* (ι p).range :=
    RingEquiv.ofBijective (ι p).rangeRestrict
      ⟨fun a b h => ι_injective (congrArg Subtype.val h), (ι p).rangeRestrict_surjective⟩
  exact isNoetherianRing_of_ringEquiv (Chart p) e

lemma poly_dvd_of_isIntegral {a b : ℚ[X]} (hb : b ≠ 0)
    (hint : IsIntegral (polyMap p).range (polyMap p a / polyMap p b)) : b ∣ a := by
  let g := EuclideanDomain.gcd a b
  have hg0 : g ≠ 0 := fun h0 => hb ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a b
  have hb'0 : b' ≠ 0 := fun h0 => hb (by rw [hb', h0, mul_zero])
  have hcop : IsCoprime a' b' := by
    have huv := EuclideanDomain.gcd_eq_gcd_ab a b
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    apply mul_left_cancel₀ hg0
    linear_combination -huv - EuclideanDomain.gcdA a b * ha' - EuclideanDomain.gcdB a b * hb'
  have hfrac : polyMap p a / polyMap p b = polyMap p a' / polyMap p b' := by
    have hgK : polyMap p g ≠ 0 := fun h => hg0 (polyMap_injective (by simpa using h))
    have haK : polyMap p a = polyMap p g * polyMap p a' := by rw [← map_mul, ← ha']
    have hbK : polyMap p b = polyMap p g * polyMap p b' := by rw [← map_mul, ← hb']
    rw [haK, hbK]
    exact mul_div_mul_left _ _ hgK
  rw [hfrac] at hint
  obtain ⟨P, hPmon, hPeval⟩ := hint
  let n := P.natDegree
  have hcoeff : ∀ i : ℕ, ∃ r : ℚ[X], polyMap p r = ((P.coeff i : (polyMap p).range) : KField p) :=
    fun i => (P.coeff i).2
  choose r hr using hcoeff
  have hb'K : polyMap p b' ≠ 0 := fun h => hb'0 (polyMap_injective (by simpa using h))
  have hsumK :
      (polyMap p a') ^ n +
        ∑ i ∈ Finset.range n, polyMap p (r i) * (polyMap p a') ^ i * (polyMap p b') ^ (n - i) = 0 := by
    have h0 : Polynomial.eval₂ (algebraMap (polyMap p).range (KField p))
        (polyMap p a' / polyMap p b') P = 0 := by
      simpa [Polynomial.aeval_def] using hPeval
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
    have hlead : P.coeff n = 1 := hPmon.coeff_natDegree
    rw [hlead, map_one, one_mul] at h0
    have hmul := congrArg (fun t : KField p => t * (polyMap p b') ^ n) h0
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hterm1 : (polyMap p a' / polyMap p b') ^ n * (polyMap p b') ^ n = (polyMap p a') ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hb'K)]
    rw [hterm1] at hmul
    have hterm2 :
        ∑ i ∈ Finset.range n,
          algebraMap (polyMap p).range (KField p) (P.coeff i) *
            (polyMap p a' / polyMap p b') ^ i * (polyMap p b') ^ n =
        ∑ i ∈ Finset.range n,
          polyMap p (r i) * (polyMap p a') ^ i * (polyMap p b') ^ (n - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n := le_of_lt (Finset.mem_range.mp hi)
      have hci : algebraMap (polyMap p).range (KField p) (P.coeff i) = polyMap p (r i) := (hr i).symm
      rw [div_pow, hci]
      have hpow : (polyMap p b') ^ n = (polyMap p b') ^ i * (polyMap p b') ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp [hb'K]
    rw [hterm2] at hmul
    rw [add_comm]
    exact hmul
  have hsumP :
      a' ^ n + ∑ i ∈ Finset.range n, r i * a' ^ i * b' ^ (n - i) = 0 := by
    apply polyMap_injective (p := p)
    simpa [map_add, map_sum, map_mul, map_pow] using hsumK
  have hdvdSum : b' ∣ ∑ i ∈ Finset.range n, r i * a' ^ i * b' ^ (n - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hpos : 1 ≤ n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    have hpow : b' ∣ b' ^ (n - i) := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      exact dvd_mul_right b' _
    exact dvd_mul_of_dvd_right hpow _
  have hdvdPow : b' ∣ a' ^ n := by
    have heq : a' ^ n = -(∑ i ∈ Finset.range n, r i * a' ^ i * b' ^ (n - i)) := by
      linear_combination hsumP
    rw [heq]
    exact dvd_neg.mpr hdvdSum
  have hunit : IsUnit b' := (hcop.symm.pow_right).isUnit_of_dvd' (dvd_refl b') hdvdPow
  obtain ⟨u, huEq⟩ := hunit
  refine ⟨a' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]), ?_⟩
  have hu : (u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) = 1 := u.mul_inv
  calc
    a = g * a' := ha'
    _ = g * (a' * 1) := by ring
    _ = g * (a' * ((u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]))) := by rw [hu]
    _ = (g * (u : ℚ[X])) * (a' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) := by ring
    _ = (g * b') * (a' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) := by rw [huEq]
    _ = b * (a' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) := by rw [← hb']

def comapσ (V : ValuationSubring (KField p)) : ValuationSubring (KField p) where
  toSubring := V.toSubring.comap (σ p).toRingHom
  mem_or_inv_mem' z := by
    change σ p z ∈ V ∨ σ p z⁻¹ ∈ V
    rw [map_inv₀]
    exact V.mem_or_inv_mem (σ p z)

lemma mem_chart_of_forall_val (hsqf : Squarefree p) (z : KField p)
    (hz : ∀ V : ValuationSubring (KField p), (polyMap p).range ≤ V.toSubring → z ∈ V) :
    z ∈ (ι p).range := by
  have hz_int : z ∈ integralClosure (polyMap p).range (KField p) := by
    have hmem : z ∈ ⨅ V : {V : ValuationSubring (KField p) //
        ((polyMap p).range : Set (KField p)) ⊆ V.toSubring}, V.1.toSubring := by
      rw [Subring.mem_iInf]
      intro V
      exact hz V.1 V.2
    rw [iInf_valuationSubring_superset, Subring.closure_eq] at hmem
    exact hmem
  have hσz_int : σ p z ∈ integralClosure (polyMap p).range (KField p) := by
    have hmem : σ p z ∈ ⨅ V : {V : ValuationSubring (KField p) //
        ((polyMap p).range : Set (KField p)) ⊆ V.toSubring}, V.1.toSubring := by
      rw [Subring.mem_iInf]
      intro V
      have hle : (polyMap p).range ≤ (comapσ V.1).toSubring := by
        rintro _ ⟨f, rfl⟩
        change σ p (polyMap p f) ∈ V.1
        rw [σ_polyMap]
        exact V.2 ⟨f, rfl⟩
      exact hz (comapσ V.1) hle
    rw [iInf_valuationSubring_superset, Subring.closure_eq] at hmem
    exact hmem
  obtain ⟨f, g, d, hd0, hEq⟩ := exists_poly_denom (p := p) z
  have hdK : polyMap p d ≠ 0 := fun h => hd0 (polyMap_injective (by simpa using h))
  have hzEq : z = (polyMap p f + polyMap p g * yK p) / polyMap p d := by
    rw [eq_div_iff hdK]
    exact hEq
  have hσzEq : σ p z = (polyMap p f - polyMap p g * yK p) / polyMap p d := by
    rw [hzEq, map_div₀, map_add, map_mul, σ_polyMap, σ_polyMap, σ_polyMap, σ_yK]
    ring
  have hsum_int : IsIntegral (polyMap p).range (polyMap p (2 * f) / polyMap p d) := by
    have hsum : z + σ p z = polyMap p (2 * f) / polyMap p d := by
      rw [hσzEq, hzEq, map_mul, map_ofNat]
      field_simp [hdK]
      ring
    rw [← hsum]
    exact Subalgebra.add_mem _ hz_int hσz_int
  have hdvd_2f : d ∣ 2 * f := poly_dvd_of_isIntegral (p := p) hd0 hsum_int
  have hdvd_f : d ∣ f := by
    obtain ⟨q, hq⟩ := hdvd_2f
    refine ⟨C (2⁻¹ : ℚ) * q, ?_⟩
    have h2 : (C (2⁻¹ : ℚ) : ℚ[X]) * 2 = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
      norm_num
    calc
      f = 1 * f := (one_mul f).symm
      _ = (C (2⁻¹ : ℚ) * 2) * f := by rw [h2]
      _ = C (2⁻¹ : ℚ) * (2 * f) := by ring
      _ = C (2⁻¹ : ℚ) * (d * q) := by rw [hq]
      _ = d * (C (2⁻¹ : ℚ) * q) := by ring
  obtain ⟨f₀, rfl⟩ := hdvd_f
  have hrem_int : (polyMap p g / polyMap p d) * yK p ∈ integralClosure (polyMap p).range (KField p) := by
    have hrem : z - polyMap p f₀ = (polyMap p g / polyMap p d) * yK p := by
      rw [hzEq, map_mul]
      field_simp [hdK]
      ring
    rw [← hrem]
    exact Subalgebra.sub_mem _ hz_int
      (Subalgebra.algebraMap_mem (integralClosure (polyMap p).range (KField p))
        ⟨polyMap p f₀, ⟨f₀, rfl⟩⟩)
  have hsq_int : IsIntegral (polyMap p).range (polyMap p (g ^ 2 * p) / polyMap p (d ^ 2)) := by
    have hsq : ((polyMap p g / polyMap p d) * yK p) ^ 2 = polyMap p (g ^ 2 * p) / polyMap p (d ^ 2) := by
      rw [mul_pow, div_pow, yK_sq, map_mul, map_pow, map_pow]
      ring
    rw [← hsq]
    exact Subalgebra.pow_mem _ hrem_int 2
  have hdvd_sq : d ^ 2 ∣ g ^ 2 * p := poly_dvd_of_isIntegral (p := p) (pow_ne_zero 2 hd0) hsq_int
  let h := EuclideanDomain.gcd g d
  have hh0 : h ≠ 0 := fun h0 => hd0 ((EuclideanDomain.gcd_eq_zero_iff.mp h0).2)
  obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_left g d
  obtain ⟨d', hd'⟩ := EuclideanDomain.gcd_dvd_right g d
  have hcop : IsCoprime g' d' := by
    have huv := EuclideanDomain.gcd_eq_gcd_ab g d
    refine ⟨EuclideanDomain.gcdA g d, EuclideanDomain.gcdB g d, ?_⟩
    apply mul_left_cancel₀ hh0
    linear_combination -huv - EuclideanDomain.gcdA g d * hg' - EuclideanDomain.gcdB g d * hd'
  have hd'sq_dvd : d' ^ 2 ∣ g' ^ 2 * p := by
    obtain ⟨q, hq⟩ := hdvd_sq
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hh0)
    calc
      h ^ 2 * (g' ^ 2 * p) = (h * g') ^ 2 * p := by ring
      _ = g ^ 2 * p := by rw [← hg']
      _ = d ^ 2 * q := hq
      _ = (h * d') ^ 2 * q := by rw [hd']
      _ = h ^ 2 * (d' ^ 2 * q) := by ring
  have hd'sq_dvd_p : d' ^ 2 ∣ p :=
    ((hcop.symm.pow_left).pow_right).dvd_of_dvd_mul_left hd'sq_dvd
  have hd'u : IsUnit d' := hsqf d' (by simpa [sq] using hd'sq_dvd_p)
  obtain ⟨u, huEq⟩ := hd'u
  have hdvd_g : d ∣ g := by
    refine ⟨g' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]), ?_⟩
    have hu : (u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) = 1 := u.mul_inv
    calc
      g = h * g' := hg'
      _ = h * (g' * 1) := by ring
      _ = h * (g' * ((u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]))) := by rw [hu]
      _ = (h * (u : ℚ[X])) * (g' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) := by ring
      _ = (h * d') * (g' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) := by rw [huEq]
      _ = d * (g' * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X])) := by rw [← hd']
  obtain ⟨g₀, rfl⟩ := hdvd_g
  refine ⟨⟨f₀, g₀⟩, ?_⟩
  rw [ι_mk, hzEq, map_mul, map_mul]
  field_simp [hdK]

end DoubleCoverField

section InfinityPlaces

variable {p : ℚ[X]} [IsDomain (CoverRing p)]

def tK (p : ℚ[X]) [IsDomain (CoverRing p)] : KField p := (xK p)⁻¹

def uK (p : ℚ[X]) [IsDomain (CoverRing p)] : KField p := yK p * tK p ^ 3

lemma tK_ne_zero : tK p ≠ 0 := inv_ne_zero (xK_ne_zero (p := p))

lemma xK_mul_tK : xK p * tK p = 1 := mul_inv_cancel₀ (xK_ne_zero (p := p))

lemma tK_mul_xK : tK p * xK p = 1 := inv_mul_cancel₀ (xK_ne_zero (p := p))

lemma σ_tK : σ p (tK p) = tK p := by
  unfold tK
  rw [map_inv₀, σ_xK]

lemma σ_uK : σ p (uK p) = -uK p := by
  unfold uK
  rw [map_mul, map_pow, σ_yK, σ_tK]
  ring

def infPoly (p : ℚ[X]) [IsDomain (CoverRing p)] : ℚ[X] →+* KField p :=
  Polynomial.eval₂RingHom ((polyMap p).comp C) (tK p)

lemma infPoly_C (q : ℚ) : infPoly p (C q) = polyMap p (C q) := by
  unfold infPoly
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

lemma infPoly_X : infPoly p X = tK p := by
  simp [infPoly]

lemma σ_infPoly (h : ℚ[X]) : σ p (infPoly p h) = infPoly p h := by
  induction h using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n q =>
    rw [show monomial n q = C q * X ^ n by simp [C_mul_X_pow_eq_monomial]]
    rw [map_mul, map_pow, infPoly_C, infPoly_X, map_mul, map_pow, σ_polyMap, σ_tK]

lemma infPoly_reverse_mul_xK_pow (h : ℚ[X]) :
    infPoly p h.reverse * xK p ^ h.natDegree = polyMap p h := by
  have hrev : infPoly p h.reverse =
      ∑ i ∈ Finset.range (h.natDegree + 1), polyMap p (C (h.coeff (h.natDegree - i))) * tK p ^ i := by
    have hdegle : h.reverse.natDegree ≤ h.natDegree := Polynomial.reverse_natDegree_le h
    rw [infPoly, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_eq_sum_range' ((polyMap p).comp C) (Nat.lt_succ_of_le hdegle)]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ h.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hle, RingHom.comp_apply]
  rw [hrev, Finset.sum_mul]
  have h1 :
      ∑ i ∈ Finset.range (h.natDegree + 1),
        polyMap p (C (h.coeff (h.natDegree - i))) * tK p ^ i * xK p ^ h.natDegree =
      ∑ i ∈ Finset.range (h.natDegree + 1),
        polyMap p (C (h.coeff (h.natDegree - i))) * xK p ^ (h.natDegree - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ h.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    congr 1
    conv_lhs => rw [← Nat.add_sub_of_le hle, pow_add, ← mul_assoc, ← mul_pow, tK_mul_xK, one_pow, one_mul]
  rw [h1]
  have hrefl :
      ∑ i ∈ Finset.range (h.natDegree + 1),
        polyMap p (C (h.coeff (h.natDegree - i))) * xK p ^ (h.natDegree - i) =
      ∑ j ∈ Finset.range (h.natDegree + 1), polyMap p (C (h.coeff j)) * xK p ^ j := by
    rw [← Finset.sum_range_reflect (fun j => polyMap p (C (h.coeff j)) * xK p ^ j) (h.natDegree + 1)]
    apply Finset.sum_congr rfl
    intro i _
    have : h.natDegree + 1 - 1 - i = h.natDegree - i := by omega
    rw [this]
  rw [hrefl]
  have h2 :
      ∑ j ∈ Finset.range (h.natDegree + 1), polyMap p (C (h.coeff j)) * xK p ^ j =
      polyMap p (∑ j ∈ Finset.range (h.natDegree + 1), C (h.coeff j) * X ^ j) := by
    simp [map_sum, map_mul, map_pow, xK]
  rw [h2, ← Polynomial.as_sum_range_C_mul_X_pow h]

lemma infPoly_reverse (h : ℚ[X]) :
    infPoly p h.reverse = polyMap p h * tK p ^ h.natDegree := by
  have h1 := infPoly_reverse_mul_xK_pow (p := p) h
  calc
    infPoly p h.reverse = infPoly p h.reverse * (xK p ^ h.natDegree * tK p ^ h.natDegree) := by
      rw [← mul_pow, xK_mul_tK, one_pow, mul_one]
    _ = (infPoly p h.reverse * xK p ^ h.natDegree) * tK p ^ h.natDegree := by ring
    _ = polyMap p h * tK p ^ h.natDegree := by rw [h1]

lemma polyMap_mul_tK_pow_eq_infPoly (h : ℚ[X]) {k : ℕ} (hk : h.natDegree ≤ k) :
    polyMap p h * tK p ^ k = infPoly p (h.reverse * X ^ (k - h.natDegree)) := by
  rw [map_mul, map_pow, infPoly_reverse, infPoly_X, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]

lemma infPoly_injective : Function.Injective (infPoly p) := by
  intro f g hfg
  have hsub : infPoly p (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  suffices h0 : ∀ h : ℚ[X], infPoly p h = 0 → h = 0 from sub_eq_zero.mp (h0 (f - g) hsub)
  intro h hh
  have hmul : polyMap p (∑ i ∈ Finset.range (h.natDegree + 1), C (h.coeff i) * X ^ (h.natDegree - i)) = 0 := by
    have h1 : infPoly p h * xK p ^ h.natDegree = 0 := by rw [hh, zero_mul]
    rw [infPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Finset.sum_mul] at h1
    rw [map_sum]
    rw [← h1]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ h.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
    congr 1
    conv_rhs => rw [← Nat.add_sub_of_le hle, pow_add, ← mul_assoc, ← mul_pow, tK_mul_xK, one_pow, one_mul]
    rfl
  have hpoly0 : ∑ i ∈ Finset.range (h.natDegree + 1), C (h.coeff i) * X ^ (h.natDegree - i) = 0 :=
    polyMap_injective (by rw [hmul, map_zero])
  ext j
  by_cases hj : j ≤ h.natDegree
  · have hcoeff := congrArg (fun q : ℚ[X] => q.coeff (h.natDegree - j)) hpoly0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    have hsingle :
        ∑ i ∈ Finset.range (h.natDegree + 1),
          (if h.natDegree - j = h.natDegree - i then h.coeff i else 0) = h.coeff j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        have hi' : i ≤ h.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [if_neg]
        omega
      · intro hjnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjnot
    rw [hsingle] at hcoeff
    simpa using hcoeff
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma uK_sq (hdeg : p.natDegree = 6) : uK p ^ 2 = infPoly p p.reverse := by
  rw [infPoly_reverse, hdeg, uK, mul_pow, yK_sq, ← pow_mul]

lemma uK_ne_zero (hp0 : p ≠ 0) : uK p ≠ 0 :=
  mul_ne_zero (yK_ne_zero hp0) (pow_ne_zero 3 (tK_ne_zero (p := p)))

def jInf (p : ℚ[X]) [IsDomain (CoverRing p)] (hdeg : p.natDegree = 6) :
    Chart p.reverse →+* KField p where
  toFun x := infPoly p x.re + infPoly p x.im * uK p
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    have hu : uK p * uK p = infPoly p p.reverse := by rw [← pow_two, uK_sq hdeg]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      map_add, map_mul]
    linear_combination -(infPoly p x.im * infPoly p y.im) * hu
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring

lemma jInf_injective (hp0 : p ≠ 0) (hdeg : p.natDegree = 6) :
    Function.Injective (jInf p hdeg) := by
  intro x y hxy
  have hsub : jInf p hdeg (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  change infPoly p (x - y).re + infPoly p (x - y).im * uK p = 0 at hsub
  have hconj : infPoly p (x - y).re - infPoly p (x - y).im * uK p = 0 := by
    have := congrArg (σ p) hsub
    rw [map_add, map_mul, σ_infPoly, σ_infPoly, σ_uK, map_zero] at this
    linear_combination this
  have hreK : infPoly p (x - y).re = 0 := by
    have h2 : (2 : KField p) * infPoly p (x - y).re = 0 := by linear_combination hsub + hconj
    exact (mul_eq_zero.mp h2).resolve_left (two_ne_zero_K (p := p))
  have himK : infPoly p (x - y).im = 0 := by
    have h2 : (2 : KField p) * infPoly p (x - y).im * uK p = 0 := by linear_combination hsub - hconj
    have h2' : (2 : KField p) * infPoly p (x - y).im = 0 :=
      (mul_eq_zero.mp h2).resolve_right (uK_ne_zero hp0)
    exact (mul_eq_zero.mp h2').resolve_left (two_ne_zero_K (p := p))
  have hre : (x - y).re = 0 := infPoly_injective (by rw [hreK, map_zero])
  have him : (x - y).im = 0 := infPoly_injective (by rw [himK, map_zero])
  have hxy0 : x - y = 0 := QuadraticAlgebra.ext hre him
  exact sub_eq_zero.mp hxy0

def infRing (p : ℚ[X]) [IsDomain (CoverRing p)] (hdeg : p.natDegree = 6) : Subring (KField p) :=
  (jInf p hdeg).range

def jInfEquiv (p : ℚ[X]) [IsDomain (CoverRing p)] (hp0 : p ≠ 0) (hdeg : p.natDegree = 6) :
    Chart p.reverse ≃+* infRing p hdeg :=
  RingEquiv.ofBijective (jInf p hdeg).rangeRestrict
    ⟨fun a b h => jInf_injective hp0 hdeg (congrArg Subtype.val h),
     (jInf p hdeg).rangeRestrict_surjective⟩

lemma infRing_isNoetherian (hp0 : p ≠ 0) (hdeg : p.natDegree = 6) :
    IsNoetherianRing (infRing p hdeg) := by
  haveI : IsNoetherianRing (Chart p.reverse) := chart_isNoetherianRing p.reverse
  exact isNoetherianRing_of_ringEquiv (Chart p.reverse) (jInfEquiv p hp0 hdeg)

lemma infRing_hfrac (hdeg : p.natDegree = 6) :
    ∀ z : KField p, ∃ a b : infRing p hdeg, b ≠ 0 ∧ z * (b : KField p) = (a : KField p) := by
  intro z
  obtain ⟨f, g, d, hd0, hEq⟩ := exists_poly_denom (p := p) z
  let N := max (max d.natDegree f.natDegree) (g.natDegree + 3)
  have hdN : d.natDegree ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hfN : f.natDegree ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hgN : g.natDegree ≤ N - 3 := by omega
  have hN3 : 3 ≤ N := by omega
  let b_ch : Chart p.reverse := ⟨d.reverse * X ^ (N - d.natDegree), 0⟩
  let a_ch : Chart p.reverse :=
    ⟨f.reverse * X ^ (N - f.natDegree), g.reverse * X ^ (N - 3 - g.natDegree)⟩
  refine ⟨⟨jInf p hdeg a_ch, ⟨a_ch, rfl⟩⟩, ⟨jInf p hdeg b_ch, ⟨b_ch, rfl⟩⟩, ?_, ?_⟩
  · intro h0
    have hbK : jInf p hdeg b_ch = 0 := congrArg Subtype.val h0
    have hbEq : jInf p hdeg b_ch = polyMap p d * tK p ^ N := by
      simp [jInf, b_ch, polyMap_mul_tK_pow_eq_infPoly d hdN]
    rw [hbEq] at hbK
    have hdK : polyMap p d = 0 := (mul_eq_zero.mp hbK).resolve_right (pow_ne_zero N (tK_ne_zero (p := p)))
    exact hd0 (polyMap_injective (by simpa using hdK))
  · have hbEq : jInf p hdeg b_ch = polyMap p d * tK p ^ N := by
      simp [jInf, b_ch, polyMap_mul_tK_pow_eq_infPoly d hdN]
    have haEq : jInf p hdeg a_ch = (polyMap p f + polyMap p g * yK p) * tK p ^ N := by
      change infPoly p (f.reverse * X ^ (N - f.natDegree)) +
          infPoly p (g.reverse * X ^ (N - 3 - g.natDegree)) * uK p = _
      rw [← polyMap_mul_tK_pow_eq_infPoly f hfN, ← polyMap_mul_tK_pow_eq_infPoly g hgN, uK]
      have hpow : tK p ^ (N - 3) * tK p ^ 3 = tK p ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN3]
      calc
        polyMap p f * tK p ^ N + polyMap p g * tK p ^ (N - 3) * (yK p * tK p ^ 3)
            = polyMap p f * tK p ^ N + polyMap p g * yK p * (tK p ^ (N - 3) * tK p ^ 3) := by ring
        _ = (polyMap p f + polyMap p g * yK p) * tK p ^ N := by rw [hpow]; ring
    change z * jInf p hdeg b_ch = jInf p hdeg a_ch
    rw [hbEq, haEq, ← mul_assoc, hEq]

omit [IsDomain (CoverRing p)] in
lemma reverse_eval_zero (hmon : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, hmon.leadingCoeff]

def evalInf (p : ℚ[X]) (hmon : p.Monic) (s : ℚ) (hs : s ^ 2 = 1) :
    Chart p.reverse →+* ℚ where
  toFun x := x.re.eval 0 + s * x.im.eval 0
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      Polynomial.eval_add, Polynomial.eval_mul, reverse_eval_zero hmon]
    linear_combination -(x.im.eval 0 * y.im.eval 0) * hs
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Polynomial.eval_add]
    ring

def ψSign (p : ℚ[X]) [IsDomain (CoverRing p)] (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) : infRing p hdeg →+* ℚ :=
  (evalInf p hmon s hs).comp (jInfEquiv p hmon.ne_zero hdeg).symm.toRingHom

lemma ψSign_jInf (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1)
    (x : Chart p.reverse) :
    ψSign p hmon hdeg s hs ⟨jInf p hdeg x, ⟨x, rfl⟩⟩ = x.re.eval 0 + s * x.im.eval 0 := by
  unfold ψSign
  have h1 : (jInfEquiv p hmon.ne_zero hdeg).symm ⟨jInf p hdeg x, ⟨x, rfl⟩⟩ = x := by
    apply (jInfEquiv p hmon.ne_zero hdeg).injective
    simp only [RingEquiv.apply_symm_apply]
    rfl
  simp [h1, evalInf]

lemma ψSign_surjective (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1) :
    Function.Surjective (ψSign p hmon hdeg s hs) := by
  intro q
  refine ⟨⟨jInf p hdeg ⟨C q, 0⟩, ⟨⟨C q, 0⟩, rfl⟩⟩, ?_⟩
  rw [ψSign_jInf]
  simp

def mSign (p : ℚ[X]) [IsDomain (CoverRing p)] (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) : Ideal (infRing p hdeg) :=
  RingHom.ker (ψSign p hmon hdeg s hs)

instance mSign_isMaximal (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1) :
    (mSign p hmon hdeg s hs).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ψSign_surjective hmon hdeg s hs)

def πInf (p : ℚ[X]) [IsDomain (CoverRing p)] (hdeg : p.natDegree = 6) : infRing p hdeg :=
  ⟨tK p, ⟨⟨X, 0⟩, by simp [jInf, infPoly_X]⟩⟩

lemma πInf_ne_zero (hdeg : p.natDegree = 6) : πInf p hdeg ≠ 0 := by
  intro h
  exact tK_ne_zero (p := p) (congrArg Subtype.val h)

lemma πInf_mem_mSign (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1) :
    πInf p hdeg ∈ mSign p hmon hdeg s hs := by
  change ψSign p hmon hdeg s hs (πInf p hdeg) = 0
  have hEq : πInf p hdeg = ⟨jInf p hdeg ⟨X, 0⟩, ⟨⟨X, 0⟩, rfl⟩⟩ := by
    apply Subtype.ext
    simp [πInf, jInf, infPoly_X]
  rw [hEq, ψSign_jInf]
  simp

lemma poly_eq_C_add_X_mul (h : ℚ[X]) : ∃ h₁ : ℚ[X], h = C (h.eval 0) + X * h₁ := by
  have hdvd : X ∣ h - C (h.eval 0) := by
    have hX : (X : ℚ[X]) = X - C 0 := by simp
    rw [hX, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_self]
  obtain ⟨h₁, hh₁⟩ := hdvd
  exact ⟨h₁, by linear_combination hh₁⟩

lemma mSign_loc_gen (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1) :
    ∀ a ∈ mSign p hmon hdeg s hs,
      ∃ b t : infRing p hdeg, t ∉ mSign p hmon hdeg s hs ∧ t * a = πInf p hdeg * b := by
  intro a ha
  obtain ⟨x, hx⟩ := a.2
  have haEq : a = ⟨jInf p hdeg x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  have hker : x.re.eval 0 + s * x.im.eval 0 = 0 := by
    have : ψSign p hmon hdeg s hs a = 0 := ha
    rw [haEq, ψSign_jInf] at this
    exact this
  obtain ⟨f₁, hf₁⟩ := poly_eq_C_add_X_mul x.re
  obtain ⟨g₁, hg₁⟩ := poly_eq_C_add_X_mul x.im
  obtain ⟨r, hr⟩ := poly_eq_C_add_X_mul p.reverse
  rw [reverse_eval_zero hmon] at hr
  have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; norm_num at hs
  let t_ch : Chart p.reverse := ⟨C s, 1⟩
  let b_ch : Chart p.reverse :=
    ⟨C (x.im.eval 0) * r, 0⟩ + t_ch * ⟨f₁, g₁⟩
  let t : infRing p hdeg := ⟨jInf p hdeg t_ch, ⟨t_ch, rfl⟩⟩
  let b : infRing p hdeg := ⟨jInf p hdeg b_ch, ⟨b_ch, rfl⟩⟩
  refine ⟨b, t, ?_, ?_⟩
  · intro ht
    have hval : ψSign p hmon hdeg s hs t = 0 := ht
    rw [ψSign_jInf] at hval
    simp [t_ch] at hval
    exact hs0 (by linarith)
  · apply Subtype.ext
    have hπ : (πInf p hdeg : KField p) = jInf p hdeg ⟨X, 0⟩ := by simp [πInf, jInf, infPoly_X]
    have hch : t_ch * x = ⟨X, 0⟩ * b_ch := by
      let c := x.im.eval 0
      have hre0 : C (x.re.eval 0) = C (-s * c) := by
        congr 1; linarith
      have hsC : (C s : ℚ[X]) * C s = 1 := by rw [← map_mul, ← pow_two, hs, map_one]
      have hf₁' : x.re = C (-s * c) + X * f₁ := by rw [← hre0]; exact hf₁
      have hg₁' : x.im = C c + X * g₁ := hg₁
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.im_mul, zero_mul, add_zero, t_ch, b_ch]
        change C s * x.re + p.reverse * 1 * x.im =
          X * (C c * r + (C s * f₁ + p.reverse * 1 * g₁)) + p.reverse * 0 * (0 + (C s * g₁ + 1 * f₁))
        rw [hf₁', hg₁', hr, map_one, map_mul, map_neg]
        linear_combination (C c * (-1)) * hsC
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
          QuadraticAlgebra.re_mul, zero_mul, add_zero, t_ch, b_ch]
        change C s * x.im + 1 * x.re = X * (0 + (C s * g₁ + 1 * f₁))
        rw [hf₁', hg₁', map_mul, map_neg]
        ring
    change jInf p hdeg t_ch * (a : KField p) = (πInf p hdeg : KField p) * jInf p hdeg b_ch
    rw [← hx, hπ, ← map_mul, ← map_mul, hch]

def vSign (p : ℚ[X]) [IsDomain (CoverRing p)] (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) : ValuationSubring (KField p) :=
  letI : IsNoetherianRing (infRing p hdeg) := infRing_isNoetherian hmon.ne_zero hdeg
  dvrVal (infRing p hdeg) (infRing_hfrac hdeg) (mSign p hmon hdeg s hs)
    (πInf p hdeg) (πInf_ne_zero hdeg) (πInf_mem_mSign hmon hdeg s hs)
    (mSign_loc_gen hmon hdeg s hs)

lemma vSign_ne_top (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1) :
    vSign p hmon hdeg s hs ≠ ⊤ := by
  letI : IsNoetherianRing (infRing p hdeg) := infRing_isNoetherian hmon.ne_zero hdeg
  exact dvrVal_ne_top _ _ _ _ _ _ _

lemma algebraMap_mem_vSign (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1)
    (q : ℚ) : algebraMap ℚ (KField p) q ∈ vSign p hmon hdeg s hs := by
  have h1 : algebraMap ℚ (KField p) q ∈ infRing p hdeg :=
    ⟨⟨C q, 0⟩, by simp [jInf, infPoly_C, polyMap_C]⟩
  exact le_locSubring (infRing p hdeg) (mSign p hmon hdeg s hs) h1

lemma xK_not_mem_vSign (hmon : p.Monic) (hdeg : p.natDegree = 6) (s : ℚ) (hs : s ^ 2 = 1) :
    xK p ∉ vSign p hmon hdeg s hs := by
  letI : IsNoetherianRing (infRing p hdeg) := infRing_isNoetherian hmon.ne_zero hdeg
  have h := dvrVal_inv_pi_not_mem (infRing p hdeg) (infRing_hfrac hdeg) (mSign p hmon hdeg s hs)
    (πInf p hdeg) (πInf_ne_zero hdeg) (πInf_mem_mSign hmon hdeg s hs)
    (mSign_loc_gen hmon hdeg s hs)
  have hinv : ((πInf p hdeg : KField p))⁻¹ = xK p := by
    change (tK p)⁻¹ = xK p
    exact inv_inv (xK p)
  simpa [vSign, hinv] using h

lemma vPlus_ne_vMinus (hmon : p.Monic) (hdeg : p.natDegree = 6) :
    vSign p hmon hdeg 1 (by norm_num) ≠ vSign p hmon hdeg (-1) (by norm_num) := by
  intro heq
  let a : infRing p hdeg := ⟨uK p - 1, ⟨⟨-1, 1⟩, by simp [jInf]; ring⟩⟩
  have haM1 : a ∈ mSign p hmon hdeg 1 (by norm_num) := by
    have hEq : a = ⟨jInf p hdeg ⟨-1, 1⟩, ⟨⟨-1, 1⟩, rfl⟩⟩ := Subtype.ext (by simp [a, jInf]; ring)
    change ψSign p hmon hdeg 1 (by norm_num) a = 0
    rw [hEq, ψSign_jInf]
    simp
  have haNotM2 : a ∉ mSign p hmon hdeg (-1) (by norm_num) := by
    have hEq : a = ⟨jInf p hdeg ⟨-1, 1⟩, ⟨⟨-1, 1⟩, rfl⟩⟩ := Subtype.ext (by simp [a, jInf]; ring)
    change ψSign p hmon hdeg (-1) (by norm_num) a ≠ 0
    rw [hEq, ψSign_jInf]
    norm_num
  have hinv_mem : (uK p - 1)⁻¹ ∈ vSign p hmon hdeg (-1) (by norm_num) := by
    refine ⟨1, a, haNotM2, ?_⟩
    have ha0 : uK p - 1 ≠ 0 := fun h0 => haNotM2 (by
      have : a = 0 := Subtype.ext h0
      exact this ▸ (mSign p hmon hdeg (-1) (by norm_num)).zero_mem)
    simpa [a] using inv_mul_cancel₀ ha0
  rw [← heq] at hinv_mem
  obtain ⟨b, s, hs, hEq⟩ := hinv_mem
  have ha0 : uK p - 1 ≠ 0 := fun h0 => haNotM2 (by
    have : a = 0 := Subtype.ext h0
    exact this ▸ (mSign p hmon hdeg (-1) (by norm_num)).zero_mem)
  have hsEq : s = a * b := by
    apply Subtype.ext
    push_cast
    apply mul_left_cancel₀ (inv_ne_zero ha0)
    calc
      (uK p - 1)⁻¹ * (s : KField p) = (b : KField p) := hEq
      _ = (uK p - 1)⁻¹ * ((uK p - 1) * (b : KField p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  exact hs (hsEq ▸ Ideal.mul_mem_right b _ haM1)

lemma mem_vMinus_iff_σ_mem_vPlus (hmon : p.Monic) (hdeg : p.natDegree = 6) (z : KField p) :
    z ∈ vSign p hmon hdeg (-1) (by norm_num) ↔ σ p z ∈ vSign p hmon hdeg 1 (by norm_num) := by
  letI : IsNoetherianRing (infRing p hdeg) := infRing_isNoetherian hmon.ne_zero hdeg
  have hW : comapσ (vSign p hmon hdeg 1 (by norm_num)) = vSign p hmon hdeg (-1) (by norm_num) := by
    apply dvrVal_unique
    · rintro _ ⟨x, rfl⟩
      change σ p (jInf p hdeg x) ∈ vSign p hmon hdeg 1 (by norm_num)
      have hσ : σ p (jInf p hdeg x) = jInf p hdeg ⟨x.re, -x.im⟩ := by
        simp [jInf, σ_infPoly, σ_uK]
      rw [hσ]
      exact le_locSubring (infRing p hdeg) _ ⟨⟨x.re, -x.im⟩, rfl⟩
    · intro a ha ha0 hinv
      obtain ⟨x, hx⟩ := a.2
      have haEq : a = ⟨jInf p hdeg x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      have hker : x.re.eval 0 + (-1) * x.im.eval 0 = 0 := by
        have : ψSign p hmon hdeg (-1) (by norm_num) a = 0 := ha
        rw [haEq, ψSign_jInf] at this
        exact this
      let a' : infRing p hdeg := ⟨jInf p hdeg ⟨x.re, -x.im⟩, ⟨⟨x.re, -x.im⟩, rfl⟩⟩
      have ha'M : a' ∈ mSign p hmon hdeg 1 (by norm_num) := by
        change ψSign p hmon hdeg 1 (by norm_num) a' = 0
        rw [ψSign_jInf]
        simp only [Polynomial.eval_neg]
        linarith
      have hσa : σ p (a : KField p) = (a' : KField p) := by
        rw [← hx]
        simp [a', jInf, σ_infPoly, σ_uK]
      have ha'0 : (a' : KField p) ≠ 0 := by
        intro h0
        rw [← hσa] at h0
        have haK0 : (a : KField p) = 0 := (σ p).injective (by simpa using h0)
        exact ha0 (Subtype.ext haK0)
      have hinv' : (a' : KField p)⁻¹ ∈ vSign p hmon hdeg 1 (by norm_num) := by
        change σ p (a : KField p)⁻¹ ∈ vSign p hmon hdeg 1 (by norm_num) at hinv
        rw [map_inv₀, hσa] at hinv
        exact hinv
      obtain ⟨b, s, hs, hEq⟩ := hinv'
      have hsEq : s = a' * b := by
        apply Subtype.ext
        push_cast
        apply mul_left_cancel₀ (inv_ne_zero ha'0)
        calc
          (a' : KField p)⁻¹ * (s : KField p) = (b : KField p) := hEq
          _ = (a' : KField p)⁻¹ * ((a' : KField p) * (b : KField p)) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha'0, one_mul]
      exact hs (hsEq ▸ Ideal.mul_mem_right b _ ha'M)
  rw [← hW]
  rfl

lemma val_eq_vPlus_or_vMinus_of_xK_not_mem (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (W : ValuationSubring (KField p)) (hQ : ∀ q : ℚ, algebraMap ℚ (KField p) q ∈ W)
    (hxW : xK p ∉ W) :
    W = vSign p hmon hdeg 1 (by norm_num) ∨ W = vSign p hmon hdeg (-1) (by norm_num) := by
  letI : IsNoetherianRing (infRing p hdeg) := infRing_isNoetherian hmon.ne_zero hdeg
  have htW : tK p ∈ W := (W.mem_or_inv_mem (xK p)).resolve_left hxW
  have hinfPolyW : ∀ h : ℚ[X], infPoly p h ∈ W := by
    intro h
    induction h using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n q =>
      rw [show monomial n q = C q * X ^ n by simp [C_mul_X_pow_eq_monomial]]
      rw [map_mul, map_pow, infPoly_C, infPoly_X, polyMap_C]
      exact mul_mem (hQ q) (pow_mem htW n)
  have huW : uK p ∈ W := by
    by_contra hu
    have huinv : (uK p)⁻¹ ∈ W := (W.mem_or_inv_mem (uK p)).resolve_left hu
    have hu0 : uK p ≠ 0 := uK_ne_zero hmon.ne_zero
    have hsqW : uK p ^ 2 ∈ W := by rw [uK_sq hdeg]; exact hinfPolyW p.reverse
    have hEq : uK p = uK p ^ 2 * (uK p)⁻¹ := by
      rw [pow_two (uK p), mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    exact hu (hEq ▸ mul_mem hsqW huinv)
  have hRW : infRing p hdeg ≤ W.toSubring := by
    rintro _ ⟨x, rfl⟩
    change infPoly p x.re + infPoly p x.im * uK p ∈ W
    exact add_mem (hinfPolyW x.re) (mul_mem (hinfPolyW x.im) huW)
  obtain ⟨r, hr⟩ := poly_eq_C_add_X_mul p.reverse
  rw [reverse_eval_zero hmon] at hr
  have hprod : (uK p - 1) * (uK p + 1) = tK p * infPoly p r := by
    have h1 : uK p ^ 2 - 1 = tK p * infPoly p r := by
      rw [uK_sq hdeg]
      have h2 := congrArg (infPoly p) hr
      simp only [map_add, map_one, map_mul, infPoly_X] at h2
      linear_combination h2
    linear_combination h1
  have hor : (uK p - 1)⁻¹ ∉ W ∨ (uK p + 1)⁻¹ ∉ W := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h1, h2⟩ := hboth
    have hne1 : uK p - 1 ≠ 0 := by
      intro h0
      have hj : jInf p hdeg ⟨-1, 1⟩ = jInf p hdeg 0 := by
        change infPoly p (-1) + infPoly p 1 * uK p = infPoly p 0 + infPoly p 0 * uK p
        simp only [map_zero, zero_mul, add_zero, map_neg, map_one, one_mul]
        linear_combination h0
      have hch := jInf_injective hmon.ne_zero hdeg hj
      have := congrArg QuadraticAlgebra.im hch
      simp at this
    have hne2 : uK p + 1 ≠ 0 := by
      intro h0
      have hj : jInf p hdeg ⟨1, 1⟩ = jInf p hdeg 0 := by
        change infPoly p 1 + infPoly p 1 * uK p = infPoly p 0 + infPoly p 0 * uK p
        simp only [map_zero, zero_mul, add_zero, map_one, one_mul]
        linear_combination h0
      have hch := jInf_injective hmon.ne_zero hdeg hj
      have := congrArg QuadraticAlgebra.im hch
      simp at this
    have hxEq : xK p = infPoly p r * (uK p - 1)⁻¹ * (uK p + 1)⁻¹ := by
      apply mul_left_cancel₀ (tK_ne_zero (p := p))
      rw [tK_mul_xK]
      calc
        (1 : KField p) = ((uK p - 1) * (uK p + 1)) * ((uK p - 1)⁻¹ * (uK p + 1)⁻¹) := by
          field_simp [hne1, hne2]
        _ = (tK p * infPoly p r) * ((uK p - 1)⁻¹ * (uK p + 1)⁻¹) := by rw [hprod]
        _ = tK p * (infPoly p r * (uK p - 1)⁻¹ * (uK p + 1)⁻¹) := by ring
    exact hxW (hxEq ▸ mul_mem (mul_mem (hinfPolyW r) h1) h2)
  have hcase : ∀ (s : ℚ) (hs : s ^ 2 = 1), (uK p - algebraMap ℚ (KField p) s)⁻¹ ∉ W →
      W = vSign p hmon hdeg s hs := by
    intro s hs hnotW
    apply dvrVal_unique
    · exact hRW
    · intro a ha ha0 hinvW
      obtain ⟨x, hx⟩ := a.2
      have haEq : a = ⟨jInf p hdeg x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      have hker : x.re.eval 0 + s * x.im.eval 0 = 0 := by
        have : ψSign p hmon hdeg s hs a = 0 := ha
        rw [haEq, ψSign_jInf] at this
        exact this
      obtain ⟨f₁, hf₁⟩ := poly_eq_C_add_X_mul x.re
      obtain ⟨g₁, hg₁⟩ := poly_eq_C_add_X_mul x.im
      have hdecom : (a : KField p) =
          algebraMap ℚ (KField p) (x.im.eval 0) * (uK p - algebraMap ℚ (KField p) s) +
          tK p * (infPoly p f₁ + infPoly p g₁ * uK p) := by
        rw [← hx]
        change infPoly p x.re + infPoly p x.im * uK p = _
        have hre0 : x.re.eval 0 = -s * x.im.eval 0 := by linarith
        conv_lhs => rw [hf₁, hg₁]
        rw [map_add, map_mul, map_add, map_mul, infPoly_C, infPoly_C,
          polyMap_C, polyMap_C, infPoly_X, hre0, map_mul, map_neg]
        ring
      have hmemM : ∀ z : KField p, (hzW : z ∈ W) → z⁻¹ ∉ W →
          (⟨z, hzW⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
        intro z hzW hzinv
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        obtain ⟨u, huEq⟩ := hu
        by_cases hz0 : z = 0
        · exact hzinv (by rw [hz0, inv_zero]; exact W.zero_mem)
        · have : ((u⁻¹ : Wˣ) : KField p) = z⁻¹ := by
            apply mul_left_cancel₀ hz0
            rw [mul_inv_cancel₀ hz0, ← show ((u : W) : KField p) = z from congrArg Subtype.val huEq]
            exact congrArg Subtype.val u.mul_inv
          exact hzinv (this ▸ (u⁻¹).1.2)
      have h1M : (⟨uK p - algebraMap ℚ (KField p) s, sub_mem huW (hQ s)⟩ : W) ∈
          IsLocalRing.maximalIdeal W := hmemM _ (sub_mem huW (hQ s)) hnotW
      have h2M : (⟨tK p, htW⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
        hmemM _ htW (by simpa [tK] using hxW)
      have haM : (⟨(a : KField p), hRW a.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
        have hsub : (⟨(a : KField p), hRW a.2⟩ : W) =
            ⟨algebraMap ℚ (KField p) (x.im.eval 0), hQ _⟩ *
              ⟨uK p - algebraMap ℚ (KField p) s, sub_mem huW (hQ s)⟩ +
            ⟨tK p, htW⟩ * ⟨infPoly p f₁ + infPoly p g₁ * uK p,
              add_mem (hinfPolyW f₁) (mul_mem (hinfPolyW g₁) huW)⟩ := by
          apply Subtype.ext
          simpa using hdecom
        rw [hsub]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1M) (Ideal.mul_mem_right _ _ h2M)
      have haK0 : (a : KField p) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
      have haU : IsUnit (⟨(a : KField p), hRW a.2⟩ : W) := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨(a : KField p)⁻¹, hinvW⟩, ?_⟩
        apply Subtype.ext
        exact mul_inv_cancel₀ haK0
      exact (IsLocalRing.mem_maximalIdeal _).mp haM haU
  rcases hor with h1 | h2
  · left
    exact hcase 1 (by norm_num) (by simpa using h1)
  · right
    exact hcase (-1) (by norm_num) (by simpa [sub_neg_eq_add] using h2)

lemma vSign_sub_const_mul_xK (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) {z : KField p} (hz : z ∈ vSign p hmon hdeg s hs) :
    ∃ c : ℚ, (z - algebraMap ℚ (KField p) c) * xK p ∈ vSign p hmon hdeg s hs := by
  obtain ⟨a, b, hb, hab⟩ := hz
  have hbψ : ψSign p hmon hdeg s hs b ≠ 0 := hb
  let c : ℚ := ψSign p hmon hdeg s hs a / ψSign p hmon hdeg s hs b
  let c_el : infRing p hdeg := ⟨algebraMap ℚ (KField p) c,
    ⟨⟨C c, 0⟩, by simp [jInf, infPoly_C, polyMap_C]⟩⟩
  have hψc : ψSign p hmon hdeg s hs c_el = c := by
    have hEq : c_el = ⟨jInf p hdeg ⟨C c, 0⟩, ⟨⟨C c, 0⟩, rfl⟩⟩ :=
      Subtype.ext (by simp [c_el, jInf, infPoly_C, polyMap_C])
    rw [hEq, ψSign_jInf]
    simp
  have hmem : a - c_el * b ∈ mSign p hmon hdeg s hs := by
    change ψSign p hmon hdeg s hs (a - c_el * b) = 0
    rw [map_sub, map_mul, hψc]
    simp only [c]
    field_simp [hbψ]
    ring
  obtain ⟨d, t, ht, htd⟩ := mSign_loc_gen hmon hdeg s hs (a - c_el * b) hmem
  refine ⟨c, d, b * t, fun h => ((mSign_isMaximal hmon hdeg s hs).isPrime.mem_or_mem h).elim hb ht, ?_⟩
  have htdK : (t : KField p) * ((a : KField p) - algebraMap ℚ (KField p) c * (b : KField p)) =
      tK p * (d : KField p) := by
    have := congrArg Subtype.val htd
    simpa [c_el, πInf] using this
  push_cast
  calc
    (z - algebraMap ℚ (KField p) c) * xK p * ((b : KField p) * (t : KField p))
        = xK p * ((t : KField p) * (z * (b : KField p) - algebraMap ℚ (KField p) c * (b : KField p))) := by ring
    _ = xK p * ((t : KField p) * ((a : KField p) - algebraMap ℚ (KField p) c * (b : KField p))) := by rw [hab]
    _ = xK p * (tK p * (d : KField p)) := by rw [htdK]
    _ = (xK p * tK p) * (d : KField p) := by ring
    _ = (d : KField p) := by rw [xK_mul_tK, one_mul]

lemma polyMap_mem_vSign_iff (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) (h : ℚ[X]) :
    polyMap p h ∈ vSign p hmon hdeg s hs ↔ h.natDegree = 0 := by
  constructor
  · intro hmem
    by_contra hpos
    have hdpos : 0 < h.natDegree := Nat.pos_of_ne_zero hpos
    have hh0 : h ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hpos
      exact hpos rfl
    let b : infRing p hdeg := ⟨jInf p hdeg ⟨h.reverse, 0⟩, ⟨⟨h.reverse, 0⟩, rfl⟩⟩
    have hbNotM : b ∉ mSign p hmon hdeg s hs := by
      change ψSign p hmon hdeg s hs b ≠ 0
      rw [ψSign_jInf]
      simp only [Polynomial.eval_zero, mul_zero, add_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.coeff_zero_reverse]
      exact Polynomial.leadingCoeff_ne_zero.mpr hh0
    have hbinv : (b : KField p)⁻¹ ∈ vSign p hmon hdeg s hs := by
      refine ⟨1, b, hbNotM, ?_⟩
      have hb0 : (b : KField p) ≠ 0 := fun h0 => hbNotM (by
        have : b = 0 := Subtype.ext h0
        exact this ▸ (mSign p hmon hdeg s hs).zero_mem)
      simpa using inv_mul_cancel₀ hb0
    have hbEq : (b : KField p) = infPoly p h.reverse := by simp [b, jInf]
    have hxpow : xK p ^ h.natDegree ∈ vSign p hmon hdeg s hs := by
      have hb0 : infPoly p h.reverse ≠ 0 := by
        rw [← hbEq]
        intro h0
        exact hbNotM (by
          have : b = 0 := Subtype.ext h0
          exact this ▸ (mSign p hmon hdeg s hs).zero_mem)
      have hEq : xK p ^ h.natDegree = polyMap p h * (b : KField p)⁻¹ := by
        rw [hbEq, ← infPoly_reverse_mul_xK_pow (p := p) h]
        field_simp [hb0]
      rw [hEq]
      exact mul_mem hmem hbinv
    have htW : tK p ∈ vSign p hmon hdeg s hs :=
      le_locSubring (infRing p hdeg) _ (πInf p hdeg).2
    have hxmem : xK p ∈ vSign p hmon hdeg s hs := by
      have hEq : xK p = xK p ^ h.natDegree * tK p ^ (h.natDegree - 1) := by
        have hpow : xK p ^ h.natDegree = xK p * xK p ^ (h.natDegree - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hdpos]
          rw [pow_succ']
        rw [hpow, mul_assoc, ← mul_pow, xK_mul_tK, one_pow, mul_one]
      rw [hEq]
      exact mul_mem hxpow (pow_mem htW _)
    exact xK_not_mem_vSign hmon hdeg s hs hxmem
  · intro hd0
    have hC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [hC, polyMap_C]
    exact algebraMap_mem_vSign hmon hdeg s hs (h.coeff 0)

lemma two_mul_yK_sub_quad_not_mem_vPlus (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (g : ℚ[X]) (hg : g ≠ 0) (c₁ c₂ : ℚ) :
    2 * polyMap p g * yK p -
      (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) ∉
      vSign p hmon hdeg 1 (by norm_num) := by
  intro hmem
  let N := g.natDegree + 3
  let w_ch : Chart p.reverse :=
    ⟨-(C c₁ * X ^ (g.natDegree + 2) + C c₂ * X ^ (g.natDegree + 1)), 2 * g.reverse⟩
  let w : infRing p hdeg := ⟨jInf p hdeg w_ch, ⟨w_ch, rfl⟩⟩
  have hwNotM : w ∉ mSign p hmon hdeg 1 (by norm_num) := by
    change ψSign p hmon hdeg 1 (by norm_num) w ≠ 0
    rw [ψSign_jInf]
    simp only [w_ch, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero, neg_zero, zero_add, one_mul,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    exact mul_ne_zero two_ne_zero hlc
  have hw0 : (w : KField p) ≠ 0 := fun h0 => hwNotM (by
    have : w = 0 := Subtype.ext h0
    exact this ▸ (mSign p hmon hdeg 1 (by norm_num)).zero_mem)
  have hwinv : (w : KField p)⁻¹ ∈ vSign p hmon hdeg 1 (by norm_num) := by
    refine ⟨1, w, hwNotM, ?_⟩
    simpa using inv_mul_cancel₀ hw0
  have hwEq : (w : KField p) =
      (2 * polyMap p g * yK p -
        (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2)) *
      tK p ^ N := by
    change infPoly p w_ch.re + infPoly p w_ch.im * uK p = _
    simp only [w_ch, map_neg, map_add, map_mul, map_pow, map_ofNat, infPoly_C, infPoly_X,
      polyMap_C, infPoly_reverse, uK, N]
    have hpow1 : xK p * tK p ^ (g.natDegree + 3) = tK p ^ (g.natDegree + 2) := by
      rw [show g.natDegree + 3 = 1 + (g.natDegree + 2) by omega, pow_add, pow_one,
        ← mul_assoc, xK_mul_tK, one_mul]
    have hpow2 : xK p ^ 2 * tK p ^ (g.natDegree + 3) = tK p ^ (g.natDegree + 1) := by
      rw [show g.natDegree + 3 = 2 + (g.natDegree + 1) by omega, pow_add,
        ← mul_assoc, ← mul_pow, xK_mul_tK, one_pow, one_mul]
    have hpow3 : tK p ^ g.natDegree * tK p ^ 3 = tK p ^ (g.natDegree + 3) := by
      rw [← pow_add]
    calc
      -(algebraMap ℚ (KField p) c₁ * tK p ^ (g.natDegree + 2) +
          algebraMap ℚ (KField p) c₂ * tK p ^ (g.natDegree + 1)) +
        2 * (polyMap p g * tK p ^ g.natDegree) * (yK p * tK p ^ 3)
          = 2 * polyMap p g * yK p * (tK p ^ g.natDegree * tK p ^ 3) -
            (algebraMap ℚ (KField p) c₁ * (xK p * tK p ^ (g.natDegree + 3)) +
              algebraMap ℚ (KField p) c₂ * (xK p ^ 2 * tK p ^ (g.natDegree + 3))) := by
        rw [hpow1, hpow2]; ring
      _ = (2 * polyMap p g * yK p -
            (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2)) *
          tK p ^ (g.natDegree + 3) := by rw [hpow3]; ring
  have hxpow : xK p ^ N ∈ vSign p hmon hdeg 1 (by norm_num) := by
    have hEq : xK p ^ N =
        (2 * polyMap p g * yK p -
          (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2)) *
        (w : KField p)⁻¹ := by
      apply mul_right_cancel₀ hw0
      rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one, hwEq]
      calc
        xK p ^ N *
            ((2 * polyMap p g * yK p -
              (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2)) *
              tK p ^ N)
            = (2 * polyMap p g * yK p -
                (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2)) *
              (xK p ^ N * tK p ^ N) := by ring
        _ = 2 * polyMap p g * yK p -
              (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) := by
            rw [← mul_pow, xK_mul_tK, one_pow, mul_one]
    rw [hEq]
    exact mul_mem hmem hwinv
  have htW : tK p ∈ vSign p hmon hdeg 1 (by norm_num) :=
    le_locSubring (infRing p hdeg) _ (πInf p hdeg).2
  have hxmem : xK p ∈ vSign p hmon hdeg 1 (by norm_num) := by
    have hEq : xK p = xK p ^ N * tK p ^ (g.natDegree + 2) := by
      rw [show N = 1 + (g.natDegree + 2) by omega, pow_add, pow_one,
        mul_assoc, ← mul_pow, xK_mul_tK, one_pow, mul_one]
    rw [hEq]
    exact mul_mem hxpow (pow_mem htW _)
  exact xK_not_mem_vSign hmon hdeg 1 (by norm_num) hxmem

end InfinityPlaces

section PrincipalParts

abbrev Place (K : Type) [Field K] [Algebra ℚ K] : Type :=
  {v : ValuationSubring K // v ≠ ⊤ ∧ ∀ c : ℚ, algebraMap ℚ K c ∈ v}

def integralSubmod (K : Type) [Field K] [Algebra ℚ K] : Submodule ℚ (Place K → K) :=
  ⨅ v : Place K, (Submodule.span ℚ (v.val : Set K)).comap (LinearMap.proj v)

def constantsMap (K : Type) [Field K] [Algebra ℚ K] : K →ₗ[ℚ] (Place K → K) :=
  LinearMap.pi fun _ => LinearMap.id

def principalPartsMap (K : Type) [Field K] [Algebra ℚ K] :
    (Place K →₀ K) →ₗ[ℚ] (Place K → K) ⧸ (integralSubmod K ⊔ (constantsMap K).range) :=
  (integralSubmod K ⊔ (constantsMap K).range).mkQ.comp Finsupp.lcoeFun

lemma mem_span_val_iff {K : Type} [Field K] [Algebra ℚ K] (v : Place K) (x : K) :
    x ∈ Submodule.span ℚ (v.val : Set K) ↔ x ∈ v.val := by
  constructor
  · intro hx
    let S : Submodule ℚ K :=
      { carrier := v.val
        add_mem' := fun ha hb => add_mem ha hb
        zero_mem' := v.val.zero_mem
        smul_mem' := fun c y hy => by
          rw [Algebra.smul_def]
          exact mul_mem (v.2.2 c) hy }
    have hle : Submodule.span ℚ (v.val : Set K) ≤ S := Submodule.span_le.mpr (le_refl _)
    exact hle hx
  · exact fun hx => Submodule.subset_span hx

lemma mem_integralSubmod_iff {K : Type} [Field K] [Algebra ℚ K] (f : Place K → K) :
    f ∈ integralSubmod K ↔ ∀ v : Place K, f v ∈ v.val := by
  simp [integralSubmod, Submodule.mem_iInf, mem_span_val_iff]

lemma principalParts_eq_zero_iff {K : Type} [Field K] [Algebra ℚ K] (a : Place K →₀ K) :
    principalPartsMap K a = 0 ↔ ∃ z : K, ∀ v : Place K, a v - z ∈ v.val := by
  change (integralSubmod K ⊔ (constantsMap K).range).mkQ (a : Place K → K) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
  constructor
  · rintro ⟨f, hf, g, ⟨z, rfl⟩, hfg⟩
    refine ⟨z, fun v => ?_⟩
    have hfv : f v ∈ v.val := (mem_integralSubmod_iff f).mp hf v
    have hEq : f v + z = a v := congrFun hfg v
    have : a v - z = f v := by linear_combination -hEq
    rw [this]
    exact hfv
  · rintro ⟨z, hz⟩
    refine ⟨fun v => a v - z, (mem_integralSubmod_iff _).mpr hz, constantsMap K z, ⟨z, rfl⟩, ?_⟩
    ext v
    change (a v - z) + z = a v
    ring

lemma principalParts_eq_iff {K : Type} [Field K] [Algebra ℚ K] (a b : Place K →₀ K) :
    principalPartsMap K a = principalPartsMap K b ↔ ∃ z : K, ∀ v : Place K, a v - b v - z ∈ v.val := by
  rw [← sub_eq_zero, ← map_sub, principalParts_eq_zero_iff]
  simp only [Finsupp.coe_sub, Pi.sub_apply]

lemma principalParts_smul_add_smul {K : Type} [Field K] [Algebra ℚ K]
    (v : Place K) (x y : K) (c₁ c₂ : ℚ) :
    c₁ • principalPartsMap K (Finsupp.single v x) +
    c₂ • principalPartsMap K (Finsupp.single v y) =
    principalPartsMap K (Finsupp.single v (algebraMap ℚ K c₁ * x + algebraMap ℚ K c₂ * y)) := by
  rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← LinearMap.map_add]
  congr 1
  ext w
  rw [Finsupp.add_apply]
  change c₁ • Finsupp.single v x w + c₂ • Finsupp.single v y w =
    Finsupp.single v (algebraMap ℚ K c₁ * x + algebraMap ℚ K c₂ * y) w
  by_cases hw : w = v
  · subst hw
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_same,
      Algebra.smul_def, Algebra.smul_def]
  · rw [Finsupp.single_eq_of_ne hw, Finsupp.single_eq_of_ne hw,
      Finsupp.single_eq_of_ne hw, Algebra.smul_def, Algebra.smul_def,
      mul_zero, mul_zero, add_zero]

end PrincipalParts

section GenusProof

variable {p : ℚ[X]} [IsDomain (CoverRing p)]

def vPlus (p : ℚ[X]) [IsDomain (CoverRing p)] (hmon : p.Monic) (hdeg : p.natDegree = 6) :
    Place (KField p) :=
  ⟨vSign p hmon hdeg 1 (by norm_num),
    vSign_ne_top hmon hdeg 1 (by norm_num),
    algebraMap_mem_vSign hmon hdeg 1 (by norm_num)⟩

def vMinus (p : ℚ[X]) [IsDomain (CoverRing p)] (hmon : p.Monic) (hdeg : p.natDegree = 6) :
    Place (KField p) :=
  ⟨vSign p hmon hdeg (-1) (by norm_num),
    vSign_ne_top hmon hdeg (-1) (by norm_num),
    algebraMap_mem_vSign hmon hdeg (-1) (by norm_num)⟩

lemma vPlus_ne_vMinus_place (hmon : p.Monic) (hdeg : p.natDegree = 6) :
    vPlus p hmon hdeg ≠ vMinus p hmon hdeg := fun h =>
  vPlus_ne_vMinus hmon hdeg (congrArg Subtype.val h)

lemma chartRange_le_of_xK_mem (W : ValuationSubring (KField p))
    (hQ : ∀ q : ℚ, algebraMap ℚ (KField p) q ∈ W) (hx : xK p ∈ W) :
    (ι p).range ≤ W.toSubring := by
  have hpolyW : ∀ h : ℚ[X], polyMap p h ∈ W := by
    intro h
    induction h using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n q =>
      rw [show monomial n q = C q * X ^ n by simp [C_mul_X_pow_eq_monomial]]
      rw [map_mul, map_pow, polyMap_C]
      exact mul_mem (hQ q) (pow_mem hx n)
  have hyW : yK p ∈ W := by
    by_contra hy
    have hyinv : (yK p)⁻¹ ∈ W := (W.mem_or_inv_mem (yK p)).resolve_left hy
    by_cases hy0 : yK p = 0
    · exact hy (hy0 ▸ W.zero_mem)
    · have hsqW : yK p ^ 2 ∈ W := by rw [yK_sq]; exact hpolyW p
      have hEq : yK p = yK p ^ 2 * (yK p)⁻¹ := by
        rw [pow_two (yK p), mul_assoc, mul_inv_cancel₀ hy0, mul_one]
      exact hy (hEq ▸ mul_mem hsqW hyinv)
  rintro _ ⟨x, rfl⟩
  rw [ι_mk]
  exact add_mem (hpolyW x.re) (mul_mem (hpolyW x.im) hyW)

lemma xK_mem_of_ne_inf (hmon : p.Monic) (hdeg : p.natDegree = 6) (w : Place (KField p))
    (hw1 : w ≠ vPlus p hmon hdeg) (hw2 : w ≠ vMinus p hmon hdeg) :
    xK p ∈ w.val := by
  by_contra hx
  rcases val_eq_vPlus_or_vMinus_of_xK_not_mem hmon hdeg w.val w.2.2 hx with h1 | h2
  · exact hw1 (Subtype.ext h1)
  · exact hw2 (Subtype.ext h2)

lemma linear_indep_e1_e2 (hmon : p.Monic) (hdeg : p.natDegree = 6) (hsqf : Squarefree p)
    (c₁ c₂ : ℚ)
    (h0 : c₁ • principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p)) +
          c₂ • principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2)) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hcomb :
      c₁ • principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p)) +
      c₂ • principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2)) =
      principalPartsMap (KField p)
        (Finsupp.single (vPlus p hmon hdeg)
          (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2)) :=
    principalParts_smul_add_smul (vPlus p hmon hdeg) (xK p) (xK p ^ 2) c₁ c₂
  rw [hcomb, principalParts_eq_zero_iff] at h0
  obtain ⟨z, hz⟩ := h0
  have hz_chart : z ∈ (ι p).range := by
    apply mem_chart_of_forall_val hsqf z
    intro V hV
    by_cases htop : V = ⊤
    · rw [htop]; exact ValuationSubring.mem_top z
    · have hQ : ∀ q : ℚ, algebraMap ℚ (KField p) q ∈ V := fun q =>
        polyMap_C (p := p) q ▸ hV ⟨C q, rfl⟩
      let w : Place (KField p) := ⟨V, htop, hQ⟩
      have hwne : w ≠ vPlus p hmon hdeg := by
        intro heq
        have hxV : xK p ∈ V := hV ⟨X, rfl⟩
        have hxPlus : xK p ∈ (vPlus p hmon hdeg).val := by
          have : V = (vPlus p hmon hdeg).val := congrArg Subtype.val heq
          exact this ▸ hxV
        exact xK_not_mem_vSign hmon hdeg 1 (by norm_num) hxPlus
      have hzw := hz w
      rw [Finsupp.single_eq_of_ne hwne, zero_sub] at hzw
      exact neg_mem_iff.mp hzw
  obtain ⟨⟨f, g⟩, hfg⟩ := hz_chart
  have hzEq : z = polyMap p f + polyMap p g * yK p := by
    rw [← hfg, ι_mk]
  have hzvMinus : z ∈ (vMinus p hmon hdeg).val := by
    have h := hz (vMinus p hmon hdeg)
    rw [Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg).symm, zero_sub] at h
    exact neg_mem_iff.mp h
  have hσzPlus : σ p z ∈ (vPlus p hmon hdeg).val :=
    (mem_vMinus_iff_σ_mem_vPlus hmon hdeg z).mp hzvMinus
  have hzPlus : z - (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) ∈
      (vPlus p hmon hdeg).val := by
    have h := hz (vPlus p hmon hdeg)
    rw [Finsupp.single_eq_same] at h
    have hneg : -(algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2 - z) =
        z - (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) := by ring
    exact hneg ▸ neg_mem h
  have hdiff :
      2 * polyMap p g * yK p -
        (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) ∈
        vSign p hmon hdeg 1 (by norm_num) := by
    have hσzEq : σ p z = polyMap p f - polyMap p g * yK p := by
      rw [hzEq, map_add, map_mul, σ_polyMap, σ_polyMap, σ_yK]
      ring
    have hsub := sub_mem hzPlus hσzPlus
    have hEq :
        z - (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) - σ p z =
        2 * polyMap p g * yK p -
          (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2) := by
      rw [hσzEq, hzEq]
      ring
    exact hEq ▸ hsub
  have hg0 : g = 0 := by
    by_contra hg
    exact two_mul_yK_sub_quad_not_mem_vPlus hmon hdeg g hg c₁ c₂ hdiff
  have hz_f : z = polyMap p f := by
    rw [hzEq, hg0, map_zero, zero_mul, add_zero]
  have hfdeg : f.natDegree = 0 :=
    (polyMap_mem_vSign_iff hmon hdeg (-1) (by norm_num) f).mp (hz_f ▸ hzvMinus)
  have hzInPlus : z ∈ (vPlus p hmon hdeg).val := by
    rw [hz_f]
    exact (polyMap_mem_vSign_iff hmon hdeg 1 (by norm_num) f).mpr hfdeg
  have hquadPlus : polyMap p (C c₁ * X + C c₂ * X ^ 2) ∈ vSign p hmon hdeg 1 (by norm_num) := by
    have h := hz (vPlus p hmon hdeg)
    rw [Finsupp.single_eq_same] at h
    have hadd := add_mem h hzInPlus
    have hEq : polyMap p (C c₁ * X + C c₂ * X ^ 2) =
        (algebraMap ℚ (KField p) c₁ * xK p + algebraMap ℚ (KField p) c₂ * xK p ^ 2 - z) + z := by
      rw [map_add, map_mul, map_mul, map_pow, polyMap_C, polyMap_C]
      change _ = (algebraMap ℚ (KField p) c₁ * polyMap p X +
        algebraMap ℚ (KField p) c₂ * polyMap p X ^ 2 - z) + z
      ring
    exact hEq ▸ hadd
  have hqdeg : (C c₁ * X + C c₂ * X ^ 2).natDegree = 0 :=
    (polyMap_mem_vSign_iff hmon hdeg 1 (by norm_num) _).mp hquadPlus
  have hcoeff1 : (C c₁ * X + C c₂ * X ^ 2).coeff 1 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff2 : (C c₁ * X + C c₂ * X ^ 2).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow] at hcoeff1 hcoeff2
  norm_num at hcoeff1 hcoeff2
  exact ⟨hcoeff1, hcoeff2⟩

lemma exists_pow_mul_not_dvd {f₀ : ℚ[X]} (hf₀ : Irreducible f₀) :
    ∀ D : ℚ[X], D ≠ 0 → ∃ m : ℕ, ∃ d : ℚ[X], D = f₀ ^ m * d ∧ ¬ f₀ ∣ d := by
  intro D
  induction hn : D.natDegree using Nat.strong_induction_on generalizing D with
  | h n ih =>
    intro hD0
    by_cases hdvd : f₀ ∣ D
    · obtain ⟨D₁, hD₁⟩ := hdvd
      have hD₁0 : D₁ ≠ 0 := fun h0 => hD0 (by rw [hD₁, h0, mul_zero])
      have hf₀deg : 0 < f₀.natDegree := by
        by_contra h0
        have hdeg0 : f₀.natDegree = 0 := by omega
        have hu : IsUnit f₀ := Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hf₀.ne_zero, hdeg0]; rfl)
        exact hf₀.not_isUnit hu
      have hlt : D₁.natDegree < n := by
        rw [← hn, hD₁, Polynomial.natDegree_mul hf₀.ne_zero hD₁0]
        omega
      obtain ⟨m, d, hEq, hnd⟩ := ih D₁.natDegree hlt D₁ rfl hD₁0
      refine ⟨m + 1, d, ?_, hnd⟩
      rw [hD₁, hEq, pow_succ']
      ring
    · exact ⟨0, D, by simp, hdvd⟩

lemma maximal_ideal_of_ramified {f₀ : ℚ[X]} (hf₀ : Irreducible f₀) (hfdvd : f₀ ∣ p) :
    let R := (ι p).range
    let m : Ideal R :=
      { carrier := {r : R | ∃ a b : ℚ[X], f₀ ∣ a ∧ (r : KField p) = ι p ⟨a, b⟩}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, ha₁, h₁⟩ ⟨a₂, b₂, ha₂, h₂⟩
          refine ⟨a₁ + a₂, b₁ + b₂, dvd_add ha₁ ha₂, ?_⟩
          push_cast
          rw [h₁, h₂, ← map_add]
          rfl
        zero_mem' := ⟨0, 0, dvd_zero f₀, by rw [ι_mk, map_zero, zero_mul, add_zero]; rfl⟩
        smul_mem' := by
          rintro c _ ⟨a, b, ha, h⟩
          obtain ⟨⟨c₁, c₂⟩, hc⟩ := c.2
          refine ⟨c₁ * a + p * c₂ * b, c₁ * b + c₂ * a, ?_, ?_⟩
          · exact dvd_add (dvd_mul_of_dvd_right ha c₁)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hfdvd c₂) b)
          · change (c : KField p) * _ = _
            rw [← hc, h, ← map_mul]
            congr 1
            apply QuadraticAlgebra.ext <;> simp <;> ring }
    m.IsMaximal := by
  intro R m
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, h1⟩
    have hch : (⟨a, b⟩ : Chart p) = 1 := ι_injective (by simpa using h1.symm)
    have ha1 : a = 1 := by
      have := congrArg QuadraticAlgebra.re hch
      simpa [QuadraticAlgebra.re_one] using this
    exact hf₀.not_isUnit (isUnit_of_dvd_one (ha1 ▸ ha))
  · intro J x hmJ hx hxJ
    obtain ⟨⟨a, b⟩, hab⟩ := x.2
    have hnda : ¬ f₀ ∣ a := fun ha => hx ⟨a, b, ha, hab.symm⟩
    have hcop : IsCoprime f₀ a := isCoprime_of_irreducible_not_dvd hf₀ hnda
    obtain ⟨v, u, huv⟩ := hcop
    let y : R := ⟨ι p ⟨v * f₀, -u * b⟩, ⟨⟨v * f₀, -u * b⟩, rfl⟩⟩
    have hym : y ∈ m := ⟨v * f₀, -u * b, dvd_mul_left f₀ v, rfl⟩
    let u_el : R := ⟨ι p ⟨u, 0⟩, ⟨⟨u, 0⟩, rfl⟩⟩
    have hsum : y + u_el * x = 1 := by
      apply Subtype.ext
      change ι p ⟨v * f₀, -u * b⟩ + ι p ⟨u, 0⟩ * (x : KField p) = 1
      rw [← hab, ← map_mul, ← map_add]
      have hch : (⟨v * f₀, -u * b⟩ : Chart p) + ⟨u, 0⟩ * ⟨a, b⟩ = 1 := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
            mul_zero, zero_mul, add_zero]
          linear_combination huv
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one,
            zero_mul, add_zero]
          ring
      rw [hch, map_one]
    rw [← hsum]
    exact Ideal.add_mem J (hmJ hym) (Ideal.mul_mem_left J u_el hxJ)

lemma maximal_ideal_of_inert {f₀ : ℚ[X]} (hf₀ : Irreducible f₀)
    (hnsq : ¬ ∃ r₀ : ℚ[X], f₀ ∣ p - r₀ ^ 2) :
    let R := (ι p).range
    let π : R := ⟨polyMap p f₀, ⟨⟨f₀, 0⟩, rfl⟩⟩
    (Ideal.span {π}).IsMaximal := by
  intro R π
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    obtain ⟨⟨a, b⟩, hab⟩ := c.2
    have hch : (1 : Chart p) = ⟨f₀, 0⟩ * ⟨a, b⟩ := by
      apply ι_injective
      have h1 : (1 : KField p) = polyMap p f₀ * (c : KField p) := congrArg Subtype.val hc
      rw [map_one, map_mul, show ι p ⟨f₀, 0⟩ = polyMap p f₀ from rfl, hab]
      exact h1
    have ha1 : f₀ * a = 1 := by
      have := congrArg QuadraticAlgebra.re hch
      simpa [QuadraticAlgebra.re_one] using this.symm
    exact hf₀.not_isUnit (isUnit_of_dvd_one ⟨a, ha1.symm⟩)
  · intro J x hmJ hx hxJ
    obtain ⟨⟨a, b⟩, hab⟩ := x.2
    have hnotboth : ¬ (f₀ ∣ a ∧ f₀ ∣ b) := by
      rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
      apply hx
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨ι p ⟨a₁, b₁⟩, ⟨⟨a₁, b₁⟩, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (x : KField p) = polyMap p f₀ * ι p ⟨a₁, b₁⟩
      rw [← hab, show polyMap p f₀ = ι p ⟨f₀, 0⟩ from rfl, ← map_mul]
      congr 1
      apply QuadraticAlgebra.ext <;> simp [ha₁, hb₁]
    have hndnorm : ¬ f₀ ∣ a ^ 2 - p * b ^ 2 := by
      intro hdvd
      by_cases hb : f₀ ∣ b
      · have hfa2 : f₀ ∣ a ^ 2 := by
          obtain ⟨q, hq⟩ := hdvd
          have hpb2 : f₀ ∣ p * b ^ 2 :=
            dvd_mul_of_dvd_right (dvd_pow hb (by norm_num)) p
          obtain ⟨q', hq'⟩ := hpb2
          exact ⟨q + q', by linear_combination hq + hq'⟩
        have hfa : f₀ ∣ a := (hf₀.prime.dvd_or_dvd (by simpa [pow_two] using hfa2)).elim id id
        exact hnotboth ⟨hfa, hb⟩
      · have hcopb : IsCoprime f₀ b := isCoprime_of_irreducible_not_dvd hf₀ hb
        obtain ⟨v, u, huv⟩ := hcopb
        apply hnsq
        refine ⟨u * a, ?_⟩
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨-(u ^ 2 * q) + p * (v * (1 + u * b)), ?_⟩
        have h1 : 1 - (u * b) ^ 2 = (1 - u * b) * (1 + u * b) := by ring
        have h2 : 1 - u * b = v * f₀ := by linear_combination -huv
        linear_combination -(u ^ 2) * hq + p * (h1.trans (by rw [h2]))
    have hcopN : IsCoprime f₀ (a ^ 2 - p * b ^ 2) := isCoprime_of_irreducible_not_dvd hf₀ hndnorm
    obtain ⟨t, s, hst⟩ := hcopN
    let s_el : R := ⟨ι p ⟨s * a, -(s * b)⟩, ⟨⟨s * a, -(s * b)⟩, rfl⟩⟩
    let t_el : R := ⟨ι p ⟨t, 0⟩, ⟨⟨t, 0⟩, rfl⟩⟩
    have hsum : t_el * π + s_el * x = 1 := by
      apply Subtype.ext
      change ι p ⟨t, 0⟩ * ι p ⟨f₀, 0⟩ + ι p ⟨s * a, -(s * b)⟩ * (x : KField p) = 1
      rw [← hab, ← map_mul, ← map_mul, ← map_add]
      have hch : (⟨t, 0⟩ : Chart p) * ⟨f₀, 0⟩ + ⟨s * a, -(s * b)⟩ * ⟨a, b⟩ = 1 := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one,
            mul_zero, zero_mul, add_zero]
          linear_combination hst
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one,
            zero_mul, add_zero]
          ring
      rw [hch, map_one]
    rw [← hsum]
    have hπJ : π ∈ J := hmJ (Ideal.subset_span (Set.mem_singleton π))
    exact Ideal.add_mem J (Ideal.mul_mem_left J t_el hπJ) (Ideal.mul_mem_left J s_el hxJ)

def splitIdeal {f₀ r₀ : ℚ[X]} (hsq : f₀ ∣ p - r₀ ^ 2) (ε : ℚ) (hε : ε ^ 2 = 1) :
    Ideal (ι p).range where
  carrier := {r : (ι p).range | ∃ a b : ℚ[X], f₀ ∣ a + C ε * r₀ * b ∧ (r : KField p) = ι p ⟨a, b⟩}
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁, rfl_⟩ ⟨a₂, b₂, h₂, rfl2⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_⟩
    · have : (a₁ + a₂) + C ε * r₀ * (b₁ + b₂) = (a₁ + C ε * r₀ * b₁) + (a₂ + C ε * r₀ * b₂) := by ring
      rw [this]
      exact dvd_add h₁ h₂
    · push_cast
      rw [rfl_, rfl2, ← map_add]
      rfl
  zero_mem' := ⟨0, 0, by simp, by rw [ι_mk, map_zero, zero_mul, add_zero]; rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, b, ha, h⟩
    obtain ⟨⟨c₁, c₂⟩, hc⟩ := c.2
    refine ⟨c₁ * a + p * c₂ * b, c₁ * b + c₂ * a, ?_, ?_⟩
    · have hεC : (C ε : ℚ[X]) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
      have hid : (c₁ * a + p * c₂ * b) + C ε * r₀ * (c₁ * b + c₂ * a) =
          (c₁ + C ε * r₀ * c₂) * (a + C ε * r₀ * b) + (p - r₀ ^ 2) * (c₂ * b) := by
        linear_combination -(r₀ ^ 2 * c₂ * b) * hεC
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_left hsq _)
    · change (c : KField p) * _ = _
      rw [← hc, h, ← map_mul]
      congr 1
      apply QuadraticAlgebra.ext <;> simp <;> ring

lemma splitIdeal_isMaximal {f₀ r₀ : ℚ[X]} (hf₀ : Irreducible f₀) (hsq : f₀ ∣ p - r₀ ^ 2)
    (ε : ℚ) (hε : ε ^ 2 = 1) :
    (splitIdeal (p := p) hsq ε hε).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, h1⟩
    have hch : (⟨a, b⟩ : Chart p) = 1 := ι_injective (by simpa using h1.symm)
    have ha1 : a = 1 := by
      have := congrArg QuadraticAlgebra.re hch
      simpa [QuadraticAlgebra.re_one] using this
    have hb0 : b = 0 := by
      have := congrArg QuadraticAlgebra.im hch
      simpa [QuadraticAlgebra.im_one] using this
    rw [ha1, hb0, mul_zero, add_zero] at ha
    exact hf₀.not_isUnit (isUnit_of_dvd_one ha)
  · intro J x hmJ hx hxJ
    obtain ⟨⟨a, b⟩, hab⟩ := x.2
    let t := a + C ε * r₀ * b
    have hndt : ¬ f₀ ∣ t := fun ht => hx ⟨a, b, ht, hab.symm⟩
    have hcop : IsCoprime f₀ t := isCoprime_of_irreducible_not_dvd hf₀ hndt
    obtain ⟨v, u, huv⟩ := hcop
    let y : (ι p).range := ⟨ι p ⟨1 - u * a, -(u * b)⟩, ⟨⟨1 - u * a, -(u * b)⟩, rfl⟩⟩
    have hym : y ∈ splitIdeal (p := p) hsq ε hε := by
      refine ⟨1 - u * a, -(u * b), ?_, rfl⟩
      have hEq : (1 - u * a) + C ε * r₀ * -(u * b) = f₀ * v := by
        linear_combination -huv
      rw [hEq]
      exact dvd_mul_right f₀ v
    let u_el : (ι p).range := ⟨ι p ⟨u, 0⟩, ⟨⟨u, 0⟩, rfl⟩⟩
    have hsum : y + u_el * x = 1 := by
      apply Subtype.ext
      change ι p ⟨1 - u * a, -(u * b)⟩ + ι p ⟨u, 0⟩ * (x : KField p) = 1
      rw [← hab, ← map_mul, ← map_add]
      have hch : (⟨1 - u * a, -(u * b)⟩ : Chart p) + ⟨u, 0⟩ * ⟨a, b⟩ = 1 := by
        apply QuadraticAlgebra.ext <;>
          simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
      rw [hch, map_one]
    rw [← hsum]
    exact Ideal.add_mem J (hmJ hym) (Ideal.mul_mem_left J u_el hxJ)

lemma splitIdeal_loc_gen {f₀ r₀ : ℚ[X]} (hf₀ : Irreducible f₀) (hndp : ¬ f₀ ∣ p)
    (hsq : f₀ ∣ p - r₀ ^ 2) (ε : ℚ) (hε : ε ^ 2 = 1) :
    let π : (ι p).range := ⟨polyMap p f₀, ⟨⟨f₀, 0⟩, rfl⟩⟩
    ∀ a ∈ splitIdeal (p := p) hsq ε hε,
      ∃ b s : (ι p).range, s ∉ splitIdeal (p := p) hsq ε hε ∧ s * a = π * b := by
  intro π a ha
  obtain ⟨f, g, hfg, haEq⟩ := ha
  obtain ⟨q, hq⟩ := hfg
  obtain ⟨q₀, hq₀⟩ := hsq
  have hndr₀ : ¬ f₀ ∣ r₀ := by
    intro hr
    apply hndp
    have : p = (p - r₀ ^ 2) + r₀ ^ 2 := by ring
    rw [this]
    exact dvd_add ⟨q₀, hq₀⟩ (dvd_pow hr (by norm_num))
  have hε0 : ε ≠ 0 := fun h0 => by rw [h0] at hε; norm_num at hε
  let s : (ι p).range := ⟨ι p ⟨C ε * r₀, 1⟩, ⟨⟨C ε * r₀, 1⟩, rfl⟩⟩
  let b : (ι p).range := ⟨ι p ⟨C ε * r₀ * q + q₀ * g, q⟩, ⟨⟨C ε * r₀ * q + q₀ * g, q⟩, rfl⟩⟩
  refine ⟨b, s, ?_, ?_⟩
  · rintro ⟨a', b', hdvd, hEq⟩
    have hch : (⟨C ε * r₀, 1⟩ : Chart p) = ⟨a', b'⟩ := ι_injective hEq
    have ha' : a' = C ε * r₀ := congrArg QuadraticAlgebra.re hch |>.symm
    have hb' : b' = 1 := congrArg QuadraticAlgebra.im hch |>.symm
    rw [ha', hb', mul_one] at hdvd
    have h2 : f₀ ∣ C (2 * ε) * r₀ := by
      have : C (2 * ε) * r₀ = C ε * r₀ + C ε * r₀ := by
        rw [map_mul, map_ofNat]
        ring
      exact this ▸ hdvd
    have h2ε0 : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε0
    have hunit : IsUnit (C (2 * ε) : ℚ[X]) := by
      refine isUnit_iff_exists_inv.mpr ⟨C ((2 * ε)⁻¹), ?_⟩
      rw [← map_mul, mul_inv_cancel₀ h2ε0, map_one]
    obtain ⟨c, hc⟩ := h2
    obtain ⟨u, hu⟩ := hunit
    apply hndr₀
    refine ⟨((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * c, ?_⟩
    have hinv : ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * C (2 * ε) = 1 := by
      rw [← hu]
      exact u.inv_mul
    calc
      r₀ = 1 * r₀ := (one_mul r₀).symm
      _ = (((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * C (2 * ε)) * r₀ := by rw [hinv]
      _ = ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * (C (2 * ε) * r₀) := by ring
      _ = ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * (f₀ * c) := by rw [hc]
      _ = f₀ * (((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) * c) := by ring
  · apply Subtype.ext
    change ι p ⟨C ε * r₀, 1⟩ * (a : KField p) =
      polyMap p f₀ * ι p ⟨C ε * r₀ * q + q₀ * g, q⟩
    rw [haEq, show polyMap p f₀ = ι p ⟨f₀, 0⟩ from rfl, ← map_mul, ← map_mul]
    congr 1
    have hεC : (C ε : ℚ[X]) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, zero_mul, mul_zero, add_zero]
      linear_combination (C ε * r₀) * hq + g * hq₀ - (r₀ ^ 2 * g) * hεC
    · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]
      linear_combination hq

set_option maxHeartbeats 1600000 in
lemma finite_place_reduction (hmon : p.Monic) (hdeg : p.natDegree = 6) (hsqf : Squarefree p)
    (v : Place (KField p)) (hv1 : v ≠ vPlus p hmon hdeg) (hv2 : v ≠ vMinus p hmon hdeg)
    (x : KField p) :
    ∃ z : KField p, x - z ∈ v.val ∧
      ∀ w : Place (KField p), w ≠ v → w ≠ vPlus p hmon hdeg → w ≠ vMinus p hmon hdeg →
        z ∈ w.val := by
  haveI : IsNoetherianRing (ι p).range := chartRange_isNoetherian
  have hxV : xK p ∈ v.val := xK_mem_of_ne_inf hmon hdeg v hv1 hv2
  have hRv : (ι p).range ≤ v.val.toSubring := chartRange_le_of_xK_mem v.val v.2.2 hxV
  let polyToV : ℚ[X] →+* v.val :=
    (polyMap p).codRestrict v.val.toSubring (fun h => hRv ⟨⟨h, 0⟩, rfl⟩)
  let P₀ : Ideal ℚ[X] := (IsLocalRing.maximalIdeal v.val).comap polyToV
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap polyToV
  have hP₀_ne_bot : P₀ ≠ ⊥ := by
    intro hbot
    apply v.2.1
    apply ValuationSubring.ext
    intro z
    simp only [ValuationSubring.mem_top, iff_true]
    obtain ⟨f, g, d, hd0, hEq⟩ := exists_poly_denom (p := p) z
    have hdNotP : d ∉ P₀ := by rw [hbot]; exact hd0
    have hdUnit : IsUnit (polyToV d) :=
      not_not.mp (mt (IsLocalRing.mem_maximalIdeal _).mpr hdNotP)
    obtain ⟨u, hu⟩ := hdUnit
    have hdK0 : polyMap p d ≠ 0 := fun h0 => hd0 (polyMap_injective (by simpa using h0))
    have hdinv : (polyMap p d)⁻¹ ∈ v.val := by
      have : ((u⁻¹ : v.valˣ) : KField p) = (polyMap p d)⁻¹ := by
        apply mul_left_cancel₀ hdK0
        rw [mul_inv_cancel₀ hdK0, ← show ((u : v.val) : KField p) = polyMap p d from congrArg Subtype.val hu]
        exact congrArg Subtype.val u.mul_inv
      exact this ▸ (u⁻¹).1.2
    have hzEq : z = (polyMap p f + polyMap p g * yK p) * (polyMap p d)⁻¹ := by
      apply mul_right_cancel₀ hdK0
      rw [hEq, mul_assoc, inv_mul_cancel₀ hdK0, mul_one]
    rw [hzEq]
    exact mul_mem (hRv ⟨⟨f, g⟩, by rw [ι_mk]⟩) hdinv
  let f₀ : ℚ[X] := Submodule.IsPrincipal.generator P₀
  have hP₀_eq : P₀ = Ideal.span {f₀} := (Submodule.IsPrincipal.span_singleton_generator P₀).symm
  have hf₀0 : f₀ ≠ 0 := fun h0 => hP₀_ne_bot (by rw [hP₀_eq, h0, Ideal.span_singleton_eq_bot])
  have hf₀_prime : Prime f₀ := (Ideal.span_singleton_prime hf₀0).mp (hP₀_eq ▸ hP₀_prime)
  have hf₀_irr : Irreducible f₀ := hf₀_prime.irreducible
  have hf₀_not_inv_v : (polyMap p f₀)⁻¹ ∉ v.val := by
    have hf₀P : f₀ ∈ P₀ := hP₀_eq ▸ Ideal.subset_span (Set.mem_singleton f₀)
    intro hinv
    have hf₀K0 : polyMap p f₀ ≠ 0 := fun h0 => hf₀0 (polyMap_injective (by simpa using h0))
    have hu : IsUnit (polyToV f₀) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(polyMap p f₀)⁻¹, hinv⟩, ?_⟩
      apply Subtype.ext
      exact mul_inv_cancel₀ hf₀K0
    exact (IsLocalRing.mem_maximalIdeal _).mp hf₀P hu
  have hnotdvd_inv : ∀ d : ℚ[X], ¬ f₀ ∣ d → (polyMap p d)⁻¹ ∈ v.val := by
    intro d hnd
    have hdNotP : d ∉ P₀ := by
      rw [hP₀_eq, Ideal.mem_span_singleton]
      exact hnd
    have hdUnit : IsUnit (polyToV d) :=
      not_not.mp (mt (IsLocalRing.mem_maximalIdeal _).mpr hdNotP)
    obtain ⟨u, hu⟩ := hdUnit
    have hd0 : d ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero f₀)
    have hdK0 : polyMap p d ≠ 0 := fun h0 => hd0 (polyMap_injective (by simpa using h0))
    have : ((u⁻¹ : v.valˣ) : KField p) = (polyMap p d)⁻¹ := by
      apply mul_left_cancel₀ hdK0
      rw [mul_inv_cancel₀ hdK0, ← show ((u : v.val) : KField p) = polyMap p d from congrArg Subtype.val hu]
      exact congrArg Subtype.val u.mul_inv
    exact this ▸ (u⁻¹).1.2
  obtain ⟨H, K_poly, D, hD0, hxEq⟩ := exists_poly_denom (p := p) x
  obtain ⟨m, d, hDfact, hnd⟩ := exists_pow_mul_not_dvd hf₀_irr D hD0
  have hd0 : d ≠ 0 := fun h0 => hD0 (by rw [hDfact, h0, mul_zero])
  have hcop : IsCoprime (f₀ ^ m) d := (isCoprime_of_irreducible_not_dvd hf₀_irr hnd).pow_left
  obtain ⟨v₀, u, huv⟩ := hcop
  let A_num : KField p := ι p ⟨u * H, u * K_poly⟩
  have hA_mem : A_num ∈ (ι p).range := ⟨⟨u * H, u * K_poly⟩, rfl⟩
  have hf₀K0 : polyMap p f₀ ≠ 0 := fun h0 => hf₀0 (polyMap_injective (by simpa using h0))
  have hdK0 : polyMap p d ≠ 0 := fun h0 => hd0 (polyMap_injective (by simpa using h0))
  have hDK0 : polyMap p D ≠ 0 := fun h0 => hD0 (polyMap_injective (by simpa using h0))
  have hx_sub_A : x - A_num / polyMap p f₀ ^ m ∈ v.val := by
    have hrem : x - A_num / polyMap p f₀ ^ m =
        ι p ⟨v₀ * H, v₀ * K_poly⟩ * (polyMap p d)⁻¹ := by
      apply mul_right_cancel₀ hDK0
      have hDmap : polyMap p D = polyMap p f₀ ^ m * polyMap p d := by
        rw [hDfact, map_mul, map_pow]
      have huvK : polyMap p v₀ * polyMap p f₀ ^ m + polyMap p u * polyMap p d = 1 := by
        have := congrArg (polyMap p) huv
        simpa [map_add, map_mul, map_pow] using this
      rw [sub_mul, hxEq, hDmap]
      simp only [A_num, ι_mk, map_mul]
      field_simp [hf₀K0, hdK0]
      linear_combination -(polyMap p H + polyMap p K_poly * yK p) * huvK
    rw [hrem]
    exact mul_mem (hRv ⟨⟨v₀ * H, v₀ * K_poly⟩, rfl⟩) (hnotdvd_inv d hnd)
  -- Helper: any element in maximalIdeal W has non-invertible value in W (if nonzero)
  have hmemM_of_inv : ∀ (W : ValuationSubring (KField p)) (z : KField p) (hzW : z ∈ W),
      z⁻¹ ∉ W → (⟨z, hzW⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
    intro W z hzW hzinv
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    obtain ⟨u', hu'⟩ := hu
    by_cases hz0 : z = 0
    · exact hzinv (by rw [hz0, inv_zero]; exact W.zero_mem)
    · have : ((u'⁻¹ : Wˣ) : KField p) = z⁻¹ := by
        apply mul_left_cancel₀ hz0
        rw [mul_inv_cancel₀ hz0, ← show ((u' : W) : KField p) = z from congrArg Subtype.val hu']
        exact congrArg Subtype.val u'.mul_inv
      exact hzinv (this ▸ (u'⁻¹).1.2)
  have hinv_not_mem_of_M : ∀ (W : ValuationSubring (KField p)) (z : KField p) (hzW : z ∈ W),
      z ≠ 0 → (⟨z, hzW⟩ : W) ∈ IsLocalRing.maximalIdeal W → z⁻¹ ∉ W := by
    intro W z hzW hz0 hzM hinv
    have hu : IsUnit (⟨z, hzW⟩ : W) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨z⁻¹, hinv⟩, ?_⟩
      apply Subtype.ext
      exact mul_inv_cancel₀ hz0
    exact (IsLocalRing.mem_maximalIdeal _).mp hzM hu
  by_cases hfdvd : f₀ ∣ p
  · -- Case 1: ramified (f₀ ∣ p)
    obtain ⟨p₁, hp₁⟩ := hfdvd
    have hndp₁ : ¬ f₀ ∣ p₁ := by
      intro h
      obtain ⟨q, rfl⟩ := h
      have hsqdvd : f₀ * f₀ ∣ p := ⟨q, by linear_combination hp₁⟩
      exact hf₀_irr.not_isUnit (hsqf f₀ hsqdvd)
    let R := (ι p).range
    let m₁ : Ideal R :=
      { carrier := {r : R | ∃ a b : ℚ[X], f₀ ∣ a ∧ (r : KField p) = ι p ⟨a, b⟩}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, ha₁, h₁⟩ ⟨a₂, b₂, ha₂, h₂⟩
          refine ⟨a₁ + a₂, b₁ + b₂, dvd_add ha₁ ha₂, ?_⟩
          push_cast; rw [h₁, h₂, ← map_add]; rfl
        zero_mem' := ⟨0, 0, dvd_zero f₀, by rw [ι_mk, map_zero, zero_mul, add_zero]; rfl⟩
        smul_mem' := by
          rintro c _ ⟨a, b, ha, h⟩
          obtain ⟨⟨c₁, c₂⟩, hc⟩ := c.2
          refine ⟨c₁ * a + p * c₂ * b, c₁ * b + c₂ * a,
            dvd_add (dvd_mul_of_dvd_right ha c₁)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨p₁, hp₁⟩ c₂) b), ?_⟩
          change (c : KField p) * _ = _
          rw [← hc, h, ← map_mul]
          congr 1
          apply QuadraticAlgebra.ext <;> simp <;> ring }
    haveI : m₁.IsMaximal := maximal_ideal_of_ramified (p := p) hf₀_irr ⟨p₁, hp₁⟩
    let π₁ : R := ⟨yK p, ⟨QuadraticAlgebra.omega, rfl⟩⟩
    have hπ₁0 : π₁ ≠ 0 := fun h0 => yK_ne_zero hmon.ne_zero (congrArg Subtype.val h0)
    have hπ₁m : π₁ ∈ m₁ := ⟨0, 1, dvd_zero f₀, by simp [π₁, ι_mk]⟩
    have hgen₁ : ∀ a ∈ m₁, ∃ b s : R, s ∉ m₁ ∧ s * a = π₁ * b := by
      rintro a ⟨f, g, ⟨f₁, rfl⟩, haEq⟩
      let s : R := ⟨ι p ⟨p₁, 0⟩, ⟨⟨p₁, 0⟩, rfl⟩⟩
      let b : R := ⟨ι p ⟨p₁ * g, f₁⟩, ⟨⟨p₁ * g, f₁⟩, rfl⟩⟩
      refine ⟨b, s, ?_, ?_⟩
      · rintro ⟨a', b', hdvd, hEq⟩
        have hch : (⟨p₁, 0⟩ : Chart p) = ⟨a', b'⟩ := ι_injective hEq
        have : p₁ = a' := congrArg QuadraticAlgebra.re hch
        exact hndp₁ (this ▸ hdvd)
      · apply Subtype.ext
        change ι p ⟨p₁, 0⟩ * (a : KField p) = yK p * ι p ⟨p₁ * g, f₁⟩
        rw [haEq, show yK p = ι p ⟨0, 1⟩ from rfl, ← map_mul, ← map_mul]
        congr 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, zero_mul, mul_zero, add_zero]
          linear_combination -f₁ * hp₁
        · simp only [QuadraticAlgebra.im_mul, zero_mul, mul_zero, add_zero, one_mul]
          ring
    have huniq₁ : ∀ W : ValuationSubring (KField p), R ≤ W.toSubring →
        (polyMap p f₀)⁻¹ ∉ W → W = dvrVal R chartRange_hfrac m₁ π₁ hπ₁0 hπ₁m hgen₁ := by
      intro W hRW hf₀W
      apply dvrVal_unique
      · exact hRW
      · intro a ha ha0
        obtain ⟨f, g, ⟨f₁, rfl⟩, haEq⟩ := ha
        have hyinv : (yK p)⁻¹ ∉ W := by
          intro hyW
          have hp₁W : polyMap p p₁ ∈ W := hRW ⟨⟨p₁, 0⟩, rfl⟩
          have hy0 : yK p ≠ 0 := yK_ne_zero hmon.ne_zero
          have hEq : (polyMap p f₀)⁻¹ = polyMap p p₁ * (yK p)⁻¹ ^ 2 := by
            apply mul_left_cancel₀ hf₀K0
            rw [mul_inv_cancel₀ hf₀K0]
            have hpK : polyMap p f₀ * polyMap p p₁ = yK p ^ 2 := by
              rw [← map_mul, ← hp₁, yK_sq]
            calc
              (1 : KField p) = yK p ^ 2 * (yK p)⁻¹ ^ 2 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
              _ = (polyMap p f₀ * polyMap p p₁) * (yK p)⁻¹ ^ 2 := by rw [hpK]
              _ = polyMap p f₀ * (polyMap p p₁ * (yK p)⁻¹ ^ 2) := by ring
          exact hf₀W (hEq ▸ mul_mem hp₁W (pow_mem hyW 2))
        have hf₀M : (⟨polyMap p f₀, hRW ⟨⟨f₀, 0⟩, rfl⟩⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
          hmemM_of_inv W _ _ hf₀W
        have hyM : (⟨yK p, hRW ⟨QuadraticAlgebra.omega, rfl⟩⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
          hmemM_of_inv W _ _ hyinv
        have haM : (⟨(a : KField p), hRW a.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
          have hsub : (⟨(a : KField p), hRW a.2⟩ : W) =
              ⟨polyMap p f₀, hRW ⟨⟨f₀, 0⟩, rfl⟩⟩ * ⟨polyMap p f₁, hRW ⟨⟨f₁, 0⟩, rfl⟩⟩ +
              ⟨polyMap p g, hRW ⟨⟨g, 0⟩, rfl⟩⟩ * ⟨yK p, hRW ⟨QuadraticAlgebra.omega, rfl⟩⟩ := by
            apply Subtype.ext
            change (a : KField p) = polyMap p f₀ * polyMap p f₁ + polyMap p g * yK p
            rw [haEq, ι_mk, map_mul]
          rw [hsub]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf₀M) (Ideal.mul_mem_left _ _ hyM)
        exact hinv_not_mem_of_M W (a : KField p) (hRW a.2) (fun h0 => ha0 (Subtype.ext h0)) haM
    refine ⟨A_num / polyMap p f₀ ^ m, hx_sub_A, fun w hwv hw1 hw2 => ?_⟩
    have hRw : R ≤ w.val.toSubring := chartRange_le_of_xK_mem w.val w.2.2 (xK_mem_of_ne_inf hmon hdeg w hw1 hw2)
    have hf₀inv_w : (polyMap p f₀)⁻¹ ∈ w.val := by
      by_contra hnot
      have hvEq := huniq₁ v.val hRv hf₀_not_inv_v
      have hwEq := huniq₁ w.val hRw hnot
      exact hwv (Subtype.ext (hwEq.trans hvEq.symm))
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem (hRw hA_mem) (pow_mem hf₀inv_w m)
  · by_cases hsq : ∃ r₀ : ℚ[X], f₀ ∣ p - r₀ ^ 2
    · -- Case 3: split (¬ f₀ ∣ p, f₀ ∣ p - r₀^2)
      obtain ⟨r₀, hr₀⟩ := hsq
      let R := (ι p).range
      let π : R := ⟨polyMap p f₀, ⟨⟨f₀, 0⟩, rfl⟩⟩
      have hπ0 : π ≠ 0 := fun h0 => hf₀K0 (congrArg Subtype.val h0)
      let mP : Ideal R := splitIdeal (p := p) hr₀ 1 (by norm_num)
      let mM : Ideal R := splitIdeal (p := p) hr₀ (-1) (by norm_num)
      haveI : mP.IsMaximal := splitIdeal_isMaximal hf₀_irr hr₀ 1 (by norm_num)
      haveI : mM.IsMaximal := splitIdeal_isMaximal hf₀_irr hr₀ (-1) (by norm_num)
      have hπmP : π ∈ mP := ⟨f₀, 0, by simp, rfl⟩
      have hπmM : π ∈ mM := ⟨f₀, 0, by simp, rfl⟩
      have hgenP := splitIdeal_loc_gen (p := p) hf₀_irr hfdvd hr₀ 1 (by norm_num)
      have hgenM := splitIdeal_loc_gen (p := p) hf₀_irr hfdvd hr₀ (-1) (by norm_num)
      let VP : ValuationSubring (KField p) := dvrVal R chartRange_hfrac mP π hπ0 hπmP hgenP
      let VM : ValuationSubring (KField p) := dvrVal R chartRange_hfrac mM π hπ0 hπmM hgenM
      have hcase_split : ∀ W : ValuationSubring (KField p), R ≤ W.toSubring →
          (polyMap p f₀)⁻¹ ∉ W → W = VP ∨ W = VM := by
        intro W hRW hf₀W
        obtain ⟨q₀, hq₀⟩ := hr₀
        have hprod : (yK p - polyMap p r₀) * (yK p + polyMap p r₀) =
            polyMap p f₀ * polyMap p q₀ := by
          have h1 : yK p ^ 2 - polyMap p r₀ ^ 2 = polyMap p f₀ * polyMap p q₀ := by
            rw [yK_sq, ← map_pow, ← map_sub, hq₀, map_mul]
          linear_combination h1
        have hor : (yK p - polyMap p r₀)⁻¹ ∉ W ∨ (yK p + polyMap p r₀)⁻¹ ∉ W := by
          by_contra hboth
          push Not at hboth
          obtain ⟨h1, h2⟩ := hboth
          have hne1 : yK p - polyMap p r₀ ≠ 0 := by
            intro h0
            have hj : ι p ⟨-r₀, 1⟩ = ι p 0 := by
              rw [ι_mk, map_zero, map_neg, map_one, one_mul]
              linear_combination h0
            have := congrArg QuadraticAlgebra.im (ι_injective hj)
            simp at this
          have hne2 : yK p + polyMap p r₀ ≠ 0 := by
            intro h0
            have hj : ι p ⟨r₀, 1⟩ = ι p 0 := by
              rw [ι_mk, map_zero, map_one, one_mul]
              linear_combination h0
            have := congrArg QuadraticAlgebra.im (ι_injective hj)
            simp at this
          have hf₀Eq : (polyMap p f₀)⁻¹ =
              polyMap p q₀ * (yK p - polyMap p r₀)⁻¹ * (yK p + polyMap p r₀)⁻¹ := by
            apply mul_left_cancel₀ hf₀K0
            rw [mul_inv_cancel₀ hf₀K0]
            calc
              (1 : KField p) = ((yK p - polyMap p r₀) * (yK p + polyMap p r₀)) *
                  ((yK p - polyMap p r₀)⁻¹ * (yK p + polyMap p r₀)⁻¹) := by
                field_simp [hne1, hne2]
              _ = (polyMap p f₀ * polyMap p q₀) *
                  ((yK p - polyMap p r₀)⁻¹ * (yK p + polyMap p r₀)⁻¹) := by rw [hprod]
              _ = polyMap p f₀ * (polyMap p q₀ * (yK p - polyMap p r₀)⁻¹ *
                  (yK p + polyMap p r₀)⁻¹) := by ring
          exact hf₀W (hf₀Eq ▸ mul_mem (mul_mem (hRW ⟨⟨q₀, 0⟩, rfl⟩) h1) h2)
        have hf₀M : (⟨polyMap p f₀, hRW ⟨⟨f₀, 0⟩, rfl⟩⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
          hmemM_of_inv W _ _ hf₀W
        rcases hor with h1 | h2
        · left
          apply dvrVal_unique
          · exact hRW
          · intro a ha ha0
            obtain ⟨f, g, ⟨q, hq⟩, haEq⟩ := ha
            have h1M : (⟨yK p - polyMap p r₀, sub_mem (hRW ⟨QuadraticAlgebra.omega, rfl⟩)
                (hRW ⟨⟨r₀, 0⟩, rfl⟩)⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
              hmemM_of_inv W _ _ h1
            have haM : (⟨(a : KField p), hRW a.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
              have hsub : (⟨(a : KField p), hRW a.2⟩ : W) =
                  ⟨polyMap p f₀, hRW ⟨⟨f₀, 0⟩, rfl⟩⟩ * ⟨polyMap p q, hRW ⟨⟨q, 0⟩, rfl⟩⟩ +
                  ⟨polyMap p g, hRW ⟨⟨g, 0⟩, rfl⟩⟩ *
                    ⟨yK p - polyMap p r₀, sub_mem (hRW ⟨QuadraticAlgebra.omega, rfl⟩)
                      (hRW ⟨⟨r₀, 0⟩, rfl⟩)⟩ := by
                apply Subtype.ext
                change (a : KField p) = polyMap p f₀ * polyMap p q + polyMap p g * (yK p - polyMap p r₀)
                rw [haEq, ι_mk]
                have hqK := congrArg (polyMap p) hq
                simp only [map_add, map_mul, map_one, one_mul] at hqK
                linear_combination hqK
              rw [hsub]
              exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf₀M) (Ideal.mul_mem_left _ _ h1M)
            exact hinv_not_mem_of_M W (a : KField p) (hRW a.2) (fun h0 => ha0 (Subtype.ext h0)) haM
        · right
          apply dvrVal_unique
          · exact hRW
          · intro a ha ha0
            obtain ⟨f, g, ⟨q, hq⟩, haEq⟩ := ha
            have h2M : (⟨yK p + polyMap p r₀, add_mem (hRW ⟨QuadraticAlgebra.omega, rfl⟩)
                (hRW ⟨⟨r₀, 0⟩, rfl⟩)⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
              hmemM_of_inv W _ _ h2
            have haM : (⟨(a : KField p), hRW a.2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
              have hsub : (⟨(a : KField p), hRW a.2⟩ : W) =
                  ⟨polyMap p f₀, hRW ⟨⟨f₀, 0⟩, rfl⟩⟩ * ⟨polyMap p q, hRW ⟨⟨q, 0⟩, rfl⟩⟩ +
                  ⟨polyMap p g, hRW ⟨⟨g, 0⟩, rfl⟩⟩ *
                    ⟨yK p + polyMap p r₀, add_mem (hRW ⟨QuadraticAlgebra.omega, rfl⟩)
                      (hRW ⟨⟨r₀, 0⟩, rfl⟩)⟩ := by
                apply Subtype.ext
                change (a : KField p) = polyMap p f₀ * polyMap p q + polyMap p g * (yK p + polyMap p r₀)
                rw [haEq, ι_mk]
                have hqK := congrArg (polyMap p) hq
                simp only [map_add, map_mul, map_neg, map_one] at hqK
                linear_combination hqK
              rw [hsub]
              exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf₀M) (Ideal.mul_mem_left _ _ h2M)
            exact hinv_not_mem_of_M W (a : KField p) (hRW a.2) (fun h0 => ha0 (Subtype.ext h0)) haM
      have hmP_ne_mM : mP ≠ mM := by
        intro heq
        let el : R := ⟨ι p ⟨-r₀, 1⟩, ⟨⟨-r₀, 1⟩, rfl⟩⟩
        have helP : el ∈ mP := ⟨-r₀, 1, by simp, rfl⟩
        have helM : el ∈ mM := heq ▸ helP
        obtain ⟨a', b', hdvd, hEq⟩ := helM
        have hch : (⟨-r₀, 1⟩ : Chart p) = ⟨a', b'⟩ := ι_injective hEq
        have ha' : a' = -r₀ := (congrArg QuadraticAlgebra.re hch).symm
        have hb' : b' = 1 := (congrArg QuadraticAlgebra.im hch).symm
        rw [ha', hb', mul_one, map_neg, map_one] at hdvd
        have h2r : f₀ ∣ C (-2 : ℚ) * r₀ := by
          have : C (-2 : ℚ) * r₀ = -r₀ + -1 * r₀ := by
            rw [map_neg, map_ofNat]
            ring
          exact this ▸ hdvd
        have hr₀dvd : f₀ ∣ r₀ := by
          obtain ⟨c, hc⟩ := h2r
          refine ⟨C ((-2 : ℚ)⁻¹) * c, ?_⟩
          have hinv2 : (C ((-2 : ℚ)⁻¹) : ℚ[X]) * C (-2 : ℚ) = 1 := by
            rw [← map_mul]; norm_num
          calc
            r₀ = 1 * r₀ := (one_mul r₀).symm
            _ = (C ((-2 : ℚ)⁻¹) * C (-2 : ℚ)) * r₀ := by rw [hinv2]
            _ = C ((-2 : ℚ)⁻¹) * (C (-2 : ℚ) * r₀) := by ring
            _ = C ((-2 : ℚ)⁻¹) * (f₀ * c) := by rw [hc]
            _ = f₀ * (C ((-2 : ℚ)⁻¹) * c) := by ring
        apply hfdvd
        have : p = (p - r₀ ^ 2) + r₀ ^ 2 := by ring
        rw [this]
        exact dvd_add hr₀ (dvd_pow hr₀dvd (by norm_num))
      have hcop_ideals : IsCoprime mP mM := by
        rw [Ideal.isCoprime_iff_sup_eq]
        exact Ideal.IsMaximal.coprime_of_ne (inferInstance) (inferInstance) hmP_ne_mM
      have hcop_pow : (mP ^ m) ⊔ (mM ^ m) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp ((hcop_ideals.pow_left).pow_right)
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop_pow
      obtain ⟨eP, heP, eM, heM, hsum_e⟩ := hcop_pow
      have heP_VP : (eP : KField p) / polyMap p f₀ ^ m ∈ VP :=
        dvrVal_div_pow_mem R chartRange_hfrac mP π hπ0 hπmP hgenP m eP heP
      have heM_VM : (eM : KField p) / polyMap p f₀ ^ m ∈ VM :=
        dvrVal_div_pow_mem R chartRange_hfrac mM π hπ0 hπmM hgenM m eM heM
      rcases hcase_split v.val hRv hf₀_not_inv_v with hvVP | hvVM
      · refine ⟨(eM : KField p) * A_num / polyMap p f₀ ^ m, ?_, fun w hwv hw1 hw2 => ?_⟩
        · have hEq : x - (eM : KField p) * A_num / polyMap p f₀ ^ m =
              (x - A_num / polyMap p f₀ ^ m) + ((eP : KField p) / polyMap p f₀ ^ m) * A_num := by
            have h1 : (eP : KField p) + (eM : KField p) = 1 := by
              have := congrArg Subtype.val hsum_e
              simpa using this
            field_simp [hf₀K0]
            linear_combination -A_num * h1
          rw [hEq]
          exact add_mem hx_sub_A (mul_mem (hvVP ▸ heP_VP) (hRv hA_mem))
        · have hRw : R ≤ w.val.toSubring :=
            chartRange_le_of_xK_mem w.val w.2.2 (xK_mem_of_ne_inf hmon hdeg w hw1 hw2)
          by_cases hinvw : (polyMap p f₀)⁻¹ ∈ w.val
          · rw [div_eq_mul_inv, ← inv_pow]
            exact mul_mem (mul_mem (hRw eM.2) (hRw hA_mem)) (pow_mem hinvw m)
          · rcases hcase_split w.val hRw hinvw with hwVP | hwVM
            · exact absurd (Subtype.ext (hwVP.trans hvVP.symm)) hwv
            · have hEq : (eM : KField p) * A_num / polyMap p f₀ ^ m =
                  ((eM : KField p) / polyMap p f₀ ^ m) * A_num := by ring
              rw [hEq]
              exact mul_mem (hwVM ▸ heM_VM) (hRw hA_mem)
      · refine ⟨(eP : KField p) * A_num / polyMap p f₀ ^ m, ?_, fun w hwv hw1 hw2 => ?_⟩
        · have hEq : x - (eP : KField p) * A_num / polyMap p f₀ ^ m =
              (x - A_num / polyMap p f₀ ^ m) + ((eM : KField p) / polyMap p f₀ ^ m) * A_num := by
            have h1 : (eP : KField p) + (eM : KField p) = 1 := by
              have := congrArg Subtype.val hsum_e
              simpa using this
            field_simp [hf₀K0]
            linear_combination -A_num * h1
          rw [hEq]
          exact add_mem hx_sub_A (mul_mem (hvVM ▸ heM_VM) (hRv hA_mem))
        · have hRw : R ≤ w.val.toSubring :=
            chartRange_le_of_xK_mem w.val w.2.2 (xK_mem_of_ne_inf hmon hdeg w hw1 hw2)
          by_cases hinvw : (polyMap p f₀)⁻¹ ∈ w.val
          · rw [div_eq_mul_inv, ← inv_pow]
            exact mul_mem (mul_mem (hRw eP.2) (hRw hA_mem)) (pow_mem hinvw m)
          · rcases hcase_split w.val hRw hinvw with hwVP | hwVM
            · have hEq : (eP : KField p) * A_num / polyMap p f₀ ^ m =
                  ((eP : KField p) / polyMap p f₀ ^ m) * A_num := by ring
              rw [hEq]
              exact mul_mem (hwVP ▸ heP_VP) (hRw hA_mem)
            · exact absurd (Subtype.ext (hwVM.trans hvVM.symm)) hwv
    · -- Case 2: inert (¬ f₀ ∣ p, ¬ ∃ r₀, f₀ ∣ p - r₀^2)
      let R := (ι p).range
      let π : R := ⟨polyMap p f₀, ⟨⟨f₀, 0⟩, rfl⟩⟩
      have hπ0 : π ≠ 0 := fun h0 => hf₀K0 (congrArg Subtype.val h0)
      let m₂ : Ideal R := Ideal.span {π}
      haveI : m₂.IsMaximal := maximal_ideal_of_inert (p := p) hf₀_irr hsq
      have hπm₂ : π ∈ m₂ := Ideal.subset_span (Set.mem_singleton π)
      have hgen₂ : ∀ a ∈ m₂, ∃ b s : R, s ∉ m₂ ∧ s * a = π * b := by
        intro a ha
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨b, rfl⟩ := ha
        refine ⟨b, 1, fun h1 => (inferInstance : m₂.IsMaximal).ne_top ((Ideal.eq_top_iff_one m₂).mpr h1),
          by rw [one_mul]⟩
      have huniq₂ : ∀ W : ValuationSubring (KField p), R ≤ W.toSubring →
          (polyMap p f₀)⁻¹ ∉ W → W = dvrVal R chartRange_hfrac m₂ π hπ0 hπm₂ hgen₂ := by
        intro W hRW hf₀W
        apply dvrVal_unique
        · exact hRW
        · intro a ha ha0
          rw [Ideal.mem_span_singleton] at ha
          obtain ⟨b, rfl⟩ := ha
          have hf₀M : (⟨polyMap p f₀, hRW π.2⟩ : W) ∈ IsLocalRing.maximalIdeal W :=
            hmemM_of_inv W _ _ hf₀W
          have haM : (⟨((π * b : R) : KField p), hRW (π * b).2⟩ : W) ∈ IsLocalRing.maximalIdeal W := by
            have hsub : (⟨((π * b : R) : KField p), hRW (π * b).2⟩ : W) =
                ⟨polyMap p f₀, hRW π.2⟩ * ⟨(b : KField p), hRW b.2⟩ := by
              apply Subtype.ext; rfl
            rw [hsub]
            exact Ideal.mul_mem_right _ _ hf₀M
          exact hinv_not_mem_of_M W _ _ (fun h0 => ha0 (Subtype.ext h0)) haM
      refine ⟨A_num / polyMap p f₀ ^ m, hx_sub_A, fun w hwv hw1 hw2 => ?_⟩
      have hRw : R ≤ w.val.toSubring :=
        chartRange_le_of_xK_mem w.val w.2.2 (xK_mem_of_ne_inf hmon hdeg w hw1 hw2)
      have hf₀inv_w : (polyMap p f₀)⁻¹ ∈ w.val := by
        by_contra hnot
        have hvEq := huniq₂ v.val hRv hf₀_not_inv_v
        have hwEq := huniq₂ w.val hRw hnot
        exact hwv (Subtype.ext (hwEq.trans hvEq.symm))
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hRw hA_mem) (pow_mem hf₀inv_w m)

lemma exists_tK_pow_mul_mem_vSign (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) (x : KField p) :
    ∃ k : ℕ, tK p ^ k * x ∈ vSign p hmon hdeg s hs := by
  letI : IsNoetherianRing (infRing p hdeg) := infRing_isNoetherian hmon.ne_zero hdeg
  obtain ⟨a, b, hb0, hEq⟩ := infRing_hfrac (p := p) hdeg x
  have hbL : (⟨(b : KField p), le_locSubring (infRing p hdeg) _ b.2⟩ :
      locSubring (infRing p hdeg) (mSign p hmon hdeg s hs)) ≠ 0 := by
    intro h
    have h0 : (b : KField p) = 0 := congrArg Subtype.val h
    exact hb0 (Subtype.ext h0)
  obtain ⟨k, u, hu⟩ := dvr_decomp (infRing p hdeg) (mSign p hmon hdeg s hs) (πInf p hdeg)
    (πInf_ne_zero hdeg) (πInf_mem_mSign hmon hdeg s hs) (mSign_loc_gen hmon hdeg s hs)
    ⟨(b : KField p), le_locSubring (infRing p hdeg) _ b.2⟩ hbL
  refine ⟨k, ?_⟩
  have hbK0 : (b : KField p) ≠ 0 := fun h => hb0 (Subtype.ext h)
  have huinv : ((u⁻¹ : (locSubring (infRing p hdeg) (mSign p hmon hdeg s hs))ˣ) : KField p) ∈
      vSign p hmon hdeg s hs := (u⁻¹).1.2
  have haV : (a : KField p) ∈ vSign p hmon hdeg s hs :=
    le_locSubring (infRing p hdeg) _ a.2
  have hprod : tK p ^ k * x =
      (a : KField p) * ((u⁻¹ : (locSubring (infRing p hdeg) (mSign p hmon hdeg s hs))ˣ) : KField p) := by
    apply mul_right_cancel₀ hbK0
    have hmul : ((u : locSubring (infRing p hdeg) (mSign p hmon hdeg s hs)) : KField p) *
        ((u⁻¹ : (locSubring (infRing p hdeg) (mSign p hmon hdeg s hs))ˣ) : KField p) = 1 :=
      congrArg Subtype.val u.mul_inv
    have hb_eq : (b : KField p) =
        tK p ^ k * ((u : locSubring (infRing p hdeg) (mSign p hmon hdeg s hs)) : KField p) := hu
    calc
      tK p ^ k * x * (b : KField p) = tK p ^ k * (x * (b : KField p)) := by ring
      _ = tK p ^ k * (a : KField p) := by rw [hEq]
      _ = (a : KField p) * (tK p ^ k * 1) := by ring
      _ = (a : KField p) * (tK p ^ k *
            (((u : locSubring (infRing p hdeg) (mSign p hmon hdeg s hs)) : KField p) *
             ((u⁻¹ : (locSubring (infRing p hdeg) (mSign p hmon hdeg s hs))ˣ) : KField p))) := by rw [hmul]
      _ = (a : KField p) *
            ((u⁻¹ : (locSubring (infRing p hdeg) (mSign p hmon hdeg s hs))ˣ) : KField p) *
            (tK p ^ k * ((u : locSubring (infRing p hdeg) (mSign p hmon hdeg s hs)) : KField p)) := by ring
      _ = (a : KField p) *
            ((u⁻¹ : (locSubring (infRing p hdeg) (mSign p hmon hdeg s hs))ˣ) : KField p) *
            (b : KField p) := by rw [← hb_eq]
  rw [hprod]
  exact mul_mem haV huinv

lemma xK_mul_uK_sub_sign_mem_vSign (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (s : ℚ) (hs : s ^ 2 = 1) :
    xK p * (uK p - algebraMap ℚ (KField p) s) ∈ vSign p hmon hdeg s hs := by
  let a : infRing p hdeg :=
    ⟨jInf p hdeg ⟨-C s, 1⟩, ⟨⟨-C s, 1⟩, rfl⟩⟩
  have haM : a ∈ mSign p hmon hdeg s hs := by
    change ψSign p hmon hdeg s hs a = 0
    rw [ψSign_jInf]
    simp
  obtain ⟨b, t, ht, hEq⟩ := mSign_loc_gen hmon hdeg s hs a haM
  refine ⟨b, t, ht, ?_⟩
  have haVal : (a : KField p) = uK p - algebraMap ℚ (KField p) s := by
    change infPoly p (-C s) + infPoly p 1 * uK p = uK p - algebraMap ℚ (KField p) s
    rw [map_neg, infPoly_C, polyMap_C, map_one, one_mul]
    ring
  have hEqK : (t : KField p) * (uK p - algebraMap ℚ (KField p) s) = tK p * (b : KField p) := by
    have := congrArg Subtype.val hEq
    simpa [haVal, πInf] using this
  calc
    xK p * (uK p - algebraMap ℚ (KField p) s) * (t : KField p)
        = xK p * ((t : KField p) * (uK p - algebraMap ℚ (KField p) s)) := by ring
    _ = xK p * (tK p * (b : KField p)) := by rw [hEqK]
    _ = (xK p * tK p) * (b : KField p) := by ring
    _ = (b : KField p) := by rw [xK_mul_tK, one_mul]

set_option maxHeartbeats 1600000 in
lemma inf_pair_in_span (hmon : p.Monic) (hdeg : p.natDegree = 6) :
    let e₁ := principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p))
    let e₂ := principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2))
    ∀ (k : ℕ) (x₁ x₂ : KField p),
      tK p ^ k * x₁ ∈ (vPlus p hmon hdeg).val →
      tK p ^ k * x₂ ∈ (vMinus p hmon hdeg).val →
      ∃ c₁ c₂ : ℚ,
        principalPartsMap (KField p)
          (Finsupp.single (vPlus p hmon hdeg) x₁ + Finsupp.single (vMinus p hmon hdeg) x₂) =
        c₁ • e₁ + c₂ • e₂ := by
  intro e₁ e₂ k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x₁ x₂ hx₁ hx₂
    by_cases hk3 : 3 ≤ k
    · obtain ⟨c₁, hc₁⟩ := vSign_sub_const_mul_xK hmon hdeg 1 (by norm_num) hx₁
      obtain ⟨c₂, hc₂⟩ := vSign_sub_const_mul_xK hmon hdeg (-1) (by norm_num) hx₂
      let z : KField p :=
        algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p ^ k +
        algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * xK p ^ (k - 3) * yK p
      have hz_chart : z ∈ (ι p).range := by
        refine ⟨⟨C ((c₁ + c₂) / 2) * X ^ k + 0, C ((c₁ - c₂) / 2) * X ^ (k - 3)⟩, ?_⟩
        rw [ι_mk, add_zero, map_mul, map_mul, map_pow, map_pow, polyMap_C, polyMap_C]
        rfl
      have hpp_eq :
          principalPartsMap (KField p)
            (Finsupp.single (vPlus p hmon hdeg) x₁ + Finsupp.single (vMinus p hmon hdeg) x₂) =
          principalPartsMap (KField p)
            (Finsupp.single (vPlus p hmon hdeg) (x₁ - z) +
              Finsupp.single (vMinus p hmon hdeg) (x₂ - z)) := by
        rw [principalParts_eq_iff]
        refine ⟨z, fun w => ?_⟩
        by_cases hw1 : w = vPlus p hmon hdeg
        · subst hw1
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg), add_zero]
          have : x₁ - (x₁ - z) - z = 0 := by ring
          rw [this]; exact (vPlus p hmon hdeg).val.zero_mem
        · by_cases hw2 : w = vMinus p hmon hdeg
          · subst hw2
            simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg).symm, zero_add]
            have : x₂ - (x₂ - z) - z = 0 := by ring
            rw [this]; exact (vMinus p hmon hdeg).val.zero_mem
          · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hw1,
              Finsupp.single_eq_of_ne hw2, add_zero, sub_self, zero_sub]
            exact neg_mem (chartRange_le_of_xK_mem w.val w.2.2
              (xK_mem_of_ne_inf hmon hdeg w hw1 hw2) hz_chart)
      have hpow_step : ∀ y : KField p, tK p ^ (k - 1) * y = (tK p ^ k * y) * xK p := by
        intro y
        have hk1 : 1 ≤ k := by omega
        have htk : tK p ^ k = tK p ^ (k - 1) * tK p := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        have : tK p ^ k * xK p = tK p ^ (k - 1) := by
          rw [htk, mul_assoc, tK_mul_xK, mul_one]
        calc
          tK p ^ (k - 1) * y = (tK p ^ k * xK p) * y := by rw [this]
          _ = (tK p ^ k * y) * xK p := by ring
      have hpow_k : tK p ^ (k - 1) * xK p ^ k = xK p := by
        have hk1 : 1 ≤ k := by omega
        have hxk : xK p ^ k = xK p ^ (k - 1) * xK p := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [hxk, ← mul_assoc, ← mul_pow, tK_mul_xK, one_pow, one_mul]
      have hpow_k3 : tK p ^ (k - 1) * (xK p ^ (k - 3) * yK p) = xK p * uK p := by
        have h1 : tK p ^ (k - 1) * xK p ^ (k - 3) = tK p ^ 2 := by
          have : k - 1 = (k - 3) + 2 := by omega
          rw [this, pow_add, mul_assoc, mul_comm (tK p ^ 2), ← mul_assoc, ← mul_pow,
            tK_mul_xK, one_pow, one_mul]
        calc
          tK p ^ (k - 1) * (xK p ^ (k - 3) * yK p) = (tK p ^ (k - 1) * xK p ^ (k - 3)) * yK p := by ring
          _ = tK p ^ 2 * yK p := by rw [h1]
          _ = (xK p * tK p) * (tK p ^ 2 * yK p) := by rw [xK_mul_tK, one_mul]
          _ = xK p * (yK p * (tK p * tK p ^ 2)) := by ring
          _ = xK p * uK p := by rw [← pow_succ', uK]
      have hx₁' : tK p ^ (k - 1) * (x₁ - z) ∈ (vPlus p hmon hdeg).val := by
        have hdiff : tK p ^ (k - 1) * (x₁ - z) =
            (tK p ^ k * x₁ - algebraMap ℚ (KField p) c₁) * xK p -
            algebraMap ℚ (KField p) ((c₁ - c₂) / 2) *
              (xK p * (uK p - algebraMap ℚ (KField p) 1)) := by
          have hrat : algebraMap ℚ (KField p) ((c₁ + c₂) / 2) +
              algebraMap ℚ (KField p) ((c₁ - c₂) / 2) = algebraMap ℚ (KField p) c₁ := by
            rw [← map_add]; congr 1; ring
          rw [mul_sub, hpow_step x₁]
          simp only [z, mul_add, ← mul_assoc]
          have hA : tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p ^ k =
              algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p := by
            calc
              tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p ^ k
                  = algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * (tK p ^ (k - 1) * xK p ^ k) := by ring
              _ = algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p := by rw [hpow_k]
          have hB : tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * xK p ^ (k - 3) * yK p =
              algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * (xK p * uK p) := by
            calc
              tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * xK p ^ (k - 3) * yK p
                  = algebraMap ℚ (KField p) ((c₁ - c₂) / 2) *
                      (tK p ^ (k - 1) * (xK p ^ (k - 3) * yK p)) := by ring
              _ = algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * (xK p * uK p) := by rw [hpow_k3]
          rw [hA, hB, map_one]
          linear_combination -xK p * hrat
        rw [hdiff]
        exact sub_mem hc₁ (mul_mem (algebraMap_mem_vSign hmon hdeg 1 (by norm_num) _)
          (xK_mul_uK_sub_sign_mem_vSign hmon hdeg 1 (by norm_num)))
      have hx₂' : tK p ^ (k - 1) * (x₂ - z) ∈ (vMinus p hmon hdeg).val := by
        have hdiff : tK p ^ (k - 1) * (x₂ - z) =
            (tK p ^ k * x₂ - algebraMap ℚ (KField p) c₂) * xK p -
            algebraMap ℚ (KField p) ((c₁ - c₂) / 2) *
              (xK p * (uK p - algebraMap ℚ (KField p) (-1))) := by
          have hrat : algebraMap ℚ (KField p) ((c₁ + c₂) / 2) -
              algebraMap ℚ (KField p) ((c₁ - c₂) / 2) = algebraMap ℚ (KField p) c₂ := by
            rw [← map_sub]; congr 1; ring
          rw [mul_sub, hpow_step x₂]
          simp only [z, mul_add, ← mul_assoc]
          have hA : tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p ^ k =
              algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p := by
            calc
              tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p ^ k
                  = algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * (tK p ^ (k - 1) * xK p ^ k) := by ring
              _ = algebraMap ℚ (KField p) ((c₁ + c₂) / 2) * xK p := by rw [hpow_k]
          have hB : tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * xK p ^ (k - 3) * yK p =
              algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * (xK p * uK p) := by
            calc
              tK p ^ (k - 1) * algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * xK p ^ (k - 3) * yK p
                  = algebraMap ℚ (KField p) ((c₁ - c₂) / 2) *
                      (tK p ^ (k - 1) * (xK p ^ (k - 3) * yK p)) := by ring
              _ = algebraMap ℚ (KField p) ((c₁ - c₂) / 2) * (xK p * uK p) := by rw [hpow_k3]
          rw [hA, hB, map_neg, map_one]
          linear_combination -xK p * hrat
        rw [hdiff]
        exact sub_mem hc₂ (mul_mem (algebraMap_mem_vSign hmon hdeg (-1) (by norm_num) _)
          (xK_mul_uK_sub_sign_mem_vSign hmon hdeg (-1) (by norm_num)))
      rw [hpp_eq]
      exact ih (k - 1) (by omega) (x₁ - z) (x₂ - z) hx₁' hx₂'
    · -- Base case: k ≤ 2
      have hk2 : k ≤ 2 := by omega
      have htP : tK p ∈ (vPlus p hmon hdeg).val :=
        le_locSubring (infRing p hdeg) _ (πInf p hdeg).2
      have htM : tK p ∈ (vMinus p hmon hdeg).val :=
        le_locSubring (infRing p hdeg) _ (πInf p hdeg).2
      have hx₁2 : tK p ^ 2 * x₁ ∈ (vPlus p hmon hdeg).val := by
        have : tK p ^ 2 * x₁ = tK p ^ (2 - k) * (tK p ^ k * x₁) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk2]
        rw [this]
        exact mul_mem (pow_mem htP _) hx₁
      have hx₂2 : tK p ^ 2 * x₂ ∈ (vMinus p hmon hdeg).val := by
        have : tK p ^ 2 * x₂ = tK p ^ (2 - k) * (tK p ^ k * x₂) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk2]
        rw [this]
        exact mul_mem (pow_mem htM _) hx₂
      obtain ⟨a₂, ha₂⟩ := vSign_sub_const_mul_xK hmon hdeg (-1) (by norm_num) hx₂2
      obtain ⟨a₁, ha₁⟩ := vSign_sub_const_mul_xK hmon hdeg (-1) (by norm_num) ha₂
      let z : KField p :=
        algebraMap ℚ (KField p) a₂ * xK p ^ 2 + algebraMap ℚ (KField p) a₁ * xK p
      have hz_chart : z ∈ (ι p).range := by
        refine ⟨⟨C a₂ * X ^ 2 + C a₁ * X, 0⟩, ?_⟩
        rw [ι_mk, map_zero, zero_mul, add_zero, map_add, map_mul, map_mul, map_pow,
          polyMap_C, polyMap_C]
        rfl
      have hx₂_sub : x₂ - z ∈ (vMinus p hmon hdeg).val := by
        have hEq : x₂ - z =
            ((tK p ^ 2 * x₂ - algebraMap ℚ (KField p) a₂) * xK p - algebraMap ℚ (KField p) a₁) *
            xK p := by
          simp only [z]
          have h1 : tK p ^ 2 * x₂ * xK p * xK p = x₂ := by
            calc
              tK p ^ 2 * x₂ * xK p * xK p = (tK p ^ 2 * xK p ^ 2) * x₂ := by ring
              _ = x₂ := by rw [← mul_pow, tK_mul_xK, one_pow, one_mul]
          linear_combination -h1
        exact hEq ▸ ha₁
      have hx₁z2 : tK p ^ 2 * (x₁ - z) ∈ (vPlus p hmon hdeg).val := by
        have hz_t2 : tK p ^ 2 * z =
            algebraMap ℚ (KField p) a₂ + algebraMap ℚ (KField p) a₁ * tK p := by
          simp only [z, mul_add]
          have h1 : tK p ^ 2 * (algebraMap ℚ (KField p) a₂ * xK p ^ 2) =
              algebraMap ℚ (KField p) a₂ := by
            calc
              tK p ^ 2 * (algebraMap ℚ (KField p) a₂ * xK p ^ 2)
                  = algebraMap ℚ (KField p) a₂ * (tK p ^ 2 * xK p ^ 2) := by ring
              _ = algebraMap ℚ (KField p) a₂ := by rw [← mul_pow, tK_mul_xK, one_pow, mul_one]
          have h2 : tK p ^ 2 * (algebraMap ℚ (KField p) a₁ * xK p) =
              algebraMap ℚ (KField p) a₁ * tK p := by
            calc
              tK p ^ 2 * (algebraMap ℚ (KField p) a₁ * xK p)
                  = algebraMap ℚ (KField p) a₁ * (tK p * (tK p * xK p)) := by ring
              _ = algebraMap ℚ (KField p) a₁ * tK p := by rw [tK_mul_xK, mul_one]
          rw [h1, h2]
        rw [mul_sub, hz_t2]
        exact sub_mem hx₁2 (add_mem (algebraMap_mem_vSign hmon hdeg 1 (by norm_num) a₂)
          (mul_mem (algebraMap_mem_vSign hmon hdeg 1 (by norm_num) a₁) htP))
      obtain ⟨d₂, hd₂⟩ := vSign_sub_const_mul_xK hmon hdeg 1 (by norm_num) hx₁z2
      obtain ⟨d₁, hd₁⟩ := vSign_sub_const_mul_xK hmon hdeg 1 (by norm_num) hd₂
      refine ⟨d₁, d₂, ?_⟩
      have hcomb :
          d₁ • e₁ + d₂ • e₂ =
          principalPartsMap (KField p)
            (Finsupp.single (vPlus p hmon hdeg)
              (algebraMap ℚ (KField p) d₁ * xK p + algebraMap ℚ (KField p) d₂ * xK p ^ 2)) :=
        principalParts_smul_add_smul (vPlus p hmon hdeg) (xK p) (xK p ^ 2) d₁ d₂
      rw [hcomb, principalParts_eq_iff]
      refine ⟨z, fun w => ?_⟩
      by_cases hw1 : w = vPlus p hmon hdeg
      · subst hw1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg), add_zero]
        have hEq : x₁ - (algebraMap ℚ (KField p) d₁ * xK p + algebraMap ℚ (KField p) d₂ * xK p ^ 2) - z =
            ((tK p ^ 2 * (x₁ - z) - algebraMap ℚ (KField p) d₂) * xK p -
              algebraMap ℚ (KField p) d₁) * xK p := by
          have h1 : tK p ^ 2 * (x₁ - z) * xK p * xK p = x₁ - z := by
            calc
              tK p ^ 2 * (x₁ - z) * xK p * xK p = (tK p ^ 2 * xK p ^ 2) * (x₁ - z) := by ring
              _ = x₁ - z := by rw [← mul_pow, tK_mul_xK, one_pow, one_mul]
          linear_combination -h1
        exact hEq ▸ hd₁
      · by_cases hw2 : w = vMinus p hmon hdeg
        · subst hw2
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg).symm, zero_add, sub_zero]
          exact hx₂_sub
        · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hw1,
            Finsupp.single_eq_of_ne hw2, add_zero, sub_self, zero_sub]
          exact neg_mem (chartRange_le_of_xK_mem w.val w.2.2
            (xK_mem_of_ne_inf hmon hdeg w hw1 hw2) hz_chart)

set_option maxHeartbeats 800000 in
lemma spanning_e1_e2 (hmon : p.Monic) (hdeg : p.natDegree = 6) (hsqf : Squarefree p)
    (a : Place (KField p) →₀ KField p) :
    ∃ c₁ c₂ : ℚ,
      principalPartsMap (KField p) a =
      c₁ • principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p)) +
      c₂ • principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2)) := by
  let e₁ := principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p))
  let e₂ := principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2))
  let S : Submodule ℚ _ := Submodule.span ℚ {e₁, e₂}
  suffices hmem : principalPartsMap (KField p) a ∈ S by
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨c₁, c₂, hc⟩ := hmem
    exact ⟨c₁, c₂, hc.symm⟩
  have hsingle_inf : ∀ x₁ x₂ : KField p,
      principalPartsMap (KField p)
        (Finsupp.single (vPlus p hmon hdeg) x₁ + Finsupp.single (vMinus p hmon hdeg) x₂) ∈ S := by
    intro x₁ x₂
    obtain ⟨k₁, hk₁⟩ := exists_tK_pow_mul_mem_vSign hmon hdeg 1 (by norm_num) x₁
    obtain ⟨k₂, hk₂⟩ := exists_tK_pow_mul_mem_vSign hmon hdeg (-1) (by norm_num) x₂
    let k := max k₁ k₂
    have htP : tK p ∈ (vPlus p hmon hdeg).val := le_locSubring (infRing p hdeg) _ (πInf p hdeg).2
    have htM : tK p ∈ (vMinus p hmon hdeg).val := le_locSubring (infRing p hdeg) _ (πInf p hdeg).2
    have hx₁ : tK p ^ k * x₁ ∈ (vPlus p hmon hdeg).val := by
      have : tK p ^ k * x₁ = tK p ^ (k - k₁) * (tK p ^ k₁ * x₁) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
      rw [this]
      exact mul_mem (pow_mem htP _) hk₁
    have hx₂ : tK p ^ k * x₂ ∈ (vMinus p hmon hdeg).val := by
      have : tK p ^ k * x₂ = tK p ^ (k - k₂) * (tK p ^ k₂ * x₂) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
      rw [this]
      exact mul_mem (pow_mem htM _) hk₂
    obtain ⟨c₁, c₂, hc⟩ := inf_pair_in_span hmon hdeg k x₁ x₂ hx₁ hx₂
    rw [hc]
    exact add_mem (Submodule.smul_mem S c₁ (Submodule.subset_span (Set.mem_insert e₁ {e₂})))
      (Submodule.smul_mem S c₂ (Submodule.subset_span (Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂))))
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | single v x =>
    by_cases hv1 : v = vPlus p hmon hdeg
    · subst hv1
      simpa using hsingle_inf x 0
    · by_cases hv2 : v = vMinus p hmon hdeg
      · subst hv2
        simpa using hsingle_inf 0 x
      · obtain ⟨z, hvz, hfin⟩ := finite_place_reduction hmon hdeg hsqf v hv1 hv2 x
        have hEq : principalPartsMap (KField p) (Finsupp.single v x) =
            principalPartsMap (KField p)
              (Finsupp.single (vPlus p hmon hdeg) (-z) +
                Finsupp.single (vMinus p hmon hdeg) (-z)) := by
          rw [principalParts_eq_iff]
          refine ⟨z, fun w => ?_⟩
          by_cases hwv : w = v
          · subst hwv
            simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2,
              add_zero, sub_zero]
            exact hvz
          · by_cases hw1 : w = vPlus p hmon hdeg
            · subst hw1
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hwv,
                Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg), add_zero,
                sub_neg_eq_add, zero_add, sub_self]
              exact (vPlus p hmon hdeg).val.zero_mem
            · by_cases hw2 : w = vMinus p hmon hdeg
              · subst hw2
                simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hwv,
                  Finsupp.single_eq_of_ne (vPlus_ne_vMinus_place hmon hdeg).symm, zero_add,
                  sub_neg_eq_add, sub_self]
                exact (vMinus p hmon hdeg).val.zero_mem
              · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hwv,
                  Finsupp.single_eq_of_ne hw1, Finsupp.single_eq_of_ne hw2,
                  add_zero, sub_self, zero_sub]
                exact neg_mem (hfin w hwv hw1 hw2)
        rw [hEq]
        exact hsingle_inf (-z) (-z)

set_option maxHeartbeats 800000 in
lemma finrank_principalParts_eq_two (hmon : p.Monic) (hdeg : p.natDegree = 6)
    (hsqf : Squarefree p) :
    Module.finrank ℚ (principalPartsMap (KField p)).range = 2 := by
  let e₁ : (principalPartsMap (KField p)).range :=
    ⟨principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p)),
      ⟨Finsupp.single (vPlus p hmon hdeg) (xK p), rfl⟩⟩
  let e₂ : (principalPartsMap (KField p)).range :=
    ⟨principalPartsMap (KField p) (Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2)),
      ⟨Finsupp.single (vPlus p hmon hdeg) (xK p ^ 2), rfl⟩⟩
  let Φ : (Fin 2 → ℚ) →ₗ[ℚ] (principalPartsMap (KField p)).range :=
    { toFun := fun v => v 0 • e₁ + v 1 • e₂
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hbij : Function.Bijective Φ := by
    constructor
    · intro u v huv
      have hsub : Φ (u - v) = 0 := by rw [Φ.map_sub, huv, sub_self]
      have hval : (u 0 - v 0) • e₁.1 + (u 1 - v 1) • e₂.1 = 0 := by
        have := congrArg Subtype.val hsub
        simpa [Φ] using this
      obtain ⟨h0, h1⟩ := linear_indep_e1_e2 hmon hdeg hsqf (u 0 - v 0) (u 1 - v 1) hval
      ext i
      fin_cases i
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1
    · rintro ⟨_, ⟨a, rfl⟩⟩
      obtain ⟨c₁, c₂, hc⟩ := spanning_e1_e2 hmon hdeg hsqf a
      refine ⟨![c₁, c₂], Subtype.ext ?_⟩
      simpa [Φ, e₁, e₂] using hc.symm
  let eqv : (Fin 2 → ℚ) ≃ₗ[ℚ] (principalPartsMap (KField p)).range :=
    LinearEquiv.ofBijective Φ hbij
  rw [← eqv.finrank_eq, Module.finrank_fin_fun]

end GenusProof

end
end OMA.UlamGenus


open Polynomial in
theorem OMA.solution :
    OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1.H1 := by
  intro a b c ha hb hc hab hac hbc
  let p : ℚ[X] := OMA.UlamGenus.quad a * OMA.UlamGenus.quad b * OMA.UlamGenus.quad c
  have hmon : p.Monic := OMA.UlamGenus.sextic_monic a b c
  have hdeg : p.natDegree = 6 := OMA.UlamGenus.sextic_natDegree a b c
  have hsqf : Squarefree p := OMA.UlamGenus.sextic_squarefree ha hb hc hab hac hbc
  have hnsq : ¬ IsSquare p :=
    OMA.UlamGenus.not_isSquare_of_squarefree_of_natDegree_pos hsqf (by omega)
  let dom : IsDomain (OMA.UlamGenus.CoverRing p) := OMA.UlamGenus.coverRing_isDomain hnsq
  refine ⟨dom, ?_⟩
  letI : IsDomain (OMA.UlamGenus.CoverRing p) := dom
  have hfin : Module.finrank ℚ (OMA.UlamGenus.principalPartsMap (OMA.UlamGenus.KField p)).range = 2 :=
    OMA.UlamGenus.finrank_principalParts_eq_two hmon hdeg hsqf
  exact le_of_eq hfin.symm
