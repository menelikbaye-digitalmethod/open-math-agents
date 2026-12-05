import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/- AngularBlocks -/
section

namespace A263979Uniform

def vectorNorm (v : ℕ × ℕ) : ℕ := v.1^2 + v.2^2

end A263979Uniform
end

/- GaussianPositive -/
section

namespace A263979Uniform

theorem gaussian_prime_of_prime_norm (z : GaussianInt) (hp : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · exact fun h => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr h)
  · intro a b hab
    rw [hab,Zsqrtd.norm_mul,Int.natAbs_mul] at hp
    rcases Nat.prime_mul_iff.mp hp with h | h
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h.2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h.2)

end A263979Uniform
end

/- PrimeRepresentation -/
section

namespace A263979Uniform

private theorem pair_of_dvd {z w : GaussianInt}
    (hz : z.norm.natAbs ≠ 0) (hn : z.norm.natAbs = w.norm.natAbs) (hd : z ∣ w) :
    (w.re.natAbs, w.im.natAbs) = (z.re.natAbs, z.im.natAbs) ∨
      (w.re.natAbs, w.im.natAbs) = (z.im.natAbs, z.re.natAbs) := by
  obtain ⟨t,rfl⟩ := hd
  rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
  have ht : t.norm.natAbs = 1 := by
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz) (by simpa using hn.symm)
  rw [GaussianInt.natAbs_norm_eq] at ht
  have h : t.re.natAbs = 0 ∨ t.im.natAbs = 0 := by
    by_contra! hab
    have ha : 1 ≤ t.re.natAbs := by omega
    have hb : 1 ≤ t.im.natAbs := by omega
    nlinarith [Nat.mul_self_le_mul_self ha, Nat.mul_self_le_mul_self hb]
  rcases h with h | h
  · have hre := Int.natAbs_eq_zero.mp h
    have him : t.im.natAbs = 1 := by
      simpa [h] using ht
    right
    simp [Zsqrtd.re_mul,Zsqrtd.im_mul,hre,Int.natAbs_mul,him]
  · have him := Int.natAbs_eq_zero.mp h
    have hre : t.re.natAbs = 1 := by
      simpa [h] using ht
    left
    simp [Zsqrtd.re_mul,Zsqrtd.im_mul,him,Int.natAbs_mul,hre]

/-- Any two ordered natural representations of a rational prime as a sum
of two squares agree up to interchanging their coordinates. -/
theorem prime_representation_unique {p a b x y : ℕ} (hp : p.Prime)
    (hab : a^2 + b^2 = p) (hxy : x^2 + y^2 = p) :
    (x,y) = (a,b) ∨ (x,y) = (b,a) := by
  let z : GaussianInt := ⟨a,b⟩
  let w : GaussianInt := ⟨x,y⟩
  have hz : z.norm.natAbs = p := by
    simpa [z,GaussianInt.natAbs_norm_eq,sq] using hab
  have hw : w.norm.natAbs = p := by
    simpa [w,GaussianInt.natAbs_norm_eq,sq] using hxy
  have norms : z.norm = w.norm := by
    have hz' := GaussianInt.abs_natCast_norm z
    have hw' := GaussianInt.abs_natCast_norm w
    rw [hz] at hz'
    rw [hw] at hw'
    exact hz'.symm.trans hw'
  have he : z * star z = w * star w := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, norms]
  have primez := gaussian_prime_of_prime_norm z (hz ▸ hp)
  have hd : z ∣ w * star w := he ▸ dvd_mul_right z _
  rcases primez.dvd_or_dvd hd with hd | hd
  · simpa [z,w] using pair_of_dvd (hz ▸ hp.ne_zero) (hz.trans hw.symm) hd
  · have hws : (star w).norm.natAbs = p := by simpa using hw
    simpa [z,w] using pair_of_dvd (hz ▸ hp.ne_zero) (hz.trans hws.symm) hd

theorem coordinates_below_floor {a b : ℕ} {Y : ℝ}
    (h : ((a^2+b^2 : ℕ) : ℝ) < 2*Y) :
    a ≤ ⌊Real.sqrt (2*Y)⌋₊ ∧ b ≤ ⌊Real.sqrt (2*Y)⌋₊ := by
  push_cast at h
  constructor
  · exact Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (b:ℝ)]))
  · exact Nat.le_floor (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (a:ℝ)]))

end A263979Uniform
end

/- PrimeMassReindex -/
section

namespace A263979Uniform

open Finset
noncomputable section

def splitPrimes (Y : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*Y⌋₊).filter (fun p => p.Prime ∧ p%4=1 ∧ Y < (p:ℝ) ∧ (p:ℝ) < 2*Y)

def latticePairs (Y : ℝ) : Finset (ℕ × ℕ) :=
  let cap := ⌊Real.sqrt (2*Y)⌋₊
  ((Icc 1 cap) ×ˢ (Icc 1 cap)).filter
    (fun v => (vectorNorm v).Prime ∧ Y < (vectorNorm v : ℝ) ∧ (vectorNorm v : ℝ) < 2*Y)

theorem positive_representation_in_annulus {Y : ℝ} {p : ℕ} (hp : p ∈ splitPrimes Y) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a^2+b^2=p ∧ (a,b) ∈ latticePairs Y ∧ (b,a) ∈ latticePairs Y := by
  obtain ⟨prime,hm,hl,hu⟩ := (mem_filter.mp hp).2
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,b,hn⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have ha : 0<a := by
    by_contra! h
    have hh : a=0 := by omega
    have eq : b^2=p := by simpa [hh] using hn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ prime)
  have hb : 0<b := by
    by_contra! h
    have hh : b=0 := by omega
    have eq : a^2=p := by simpa [hh] using hn
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ prime)
  have cap := coordinates_below_floor (a:=a) (b:=b) (Y:=Y) (hn ▸ hu)
  let I := Icc 1 ⌊Real.sqrt (2*Y)⌋₊
  have hbox : (a,b) ∈ I ×ˢ I :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨ha,cap.1⟩,mem_Icc.mpr ⟨hb,cap.2⟩⟩
  have hbox' : (b,a) ∈ I ×ˢ I :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨hb,cap.2⟩,mem_Icc.mpr ⟨ha,cap.1⟩⟩
  have hnorm : vectorNorm (a,b)=p := hn
  have hnorm' : vectorNorm (b,a)=p := by simpa [vectorNorm,add_comm] using hn
  exact ⟨a,b,ha,hb,hn,mem_filter.mpr ⟨hbox,hnorm ▸ prime,hnorm ▸ hl,hnorm ▸ hu⟩,
    mem_filter.mpr ⟨hbox',hnorm' ▸ prime,hnorm' ▸ hl,hnorm' ▸ hu⟩⟩

end
end A263979Uniform
end

/- HeckePrimePowers -/
section

namespace A263979Hecke

open Finset
open scoped ComplexConjugate
noncomputable section

open A263979Uniform

/-- One positive representative for each split prime. The Fourier moment
does not depend on choosing either of the two possible coordinate orders. -/
def primePoint (p : ℕ) : ℕ×ℕ := by
  classical
  exact if h : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ vectorNorm v=p then Classical.choose h else (0,0)

end
end A263979Hecke
end

/- GaussianCharacter -/
section

namespace A263979Hecke

open scoped ComplexConjugate
noncomputable section

/-- The Gaussian infinity character of mode j, extended by zero at zero,
including for j=0. -/
def elementCharacter (j : ℕ) : GaussianInt →*₀ ℂ where
  toFun z := if z=0 then 0 else ((z:ℂ) / conj (z:ℂ))^(2*j)
  map_zero' := by simp
  map_one' := by simp [GaussianInt.toComplex_one]
  map_mul' x y := by
    by_cases hx : x=0
    · simp [hx]
    by_cases hy : y=0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy),if_neg hx,if_neg hy,map_mul,mul_div_mul_comm,mul_pow]

theorem elementCharacter_unit (j : ℕ) (u : GaussianIntˣ) : elementCharacter j u = 1 := by
  have small := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rw [GaussianInt.natAbs_norm_eq] at small
  have axis : (u:GaussianInt).re = 0 ∨ (u:GaussianInt).im = 0 := by
    by_contra! hn
    have h₁ := Int.natAbs_pos.mpr hn.1
    have h₂ := Int.natAbs_pos.mpr hn.2
    nlinarith [Nat.mul_self_le_mul_self h₁,Nat.mul_self_le_mul_self h₂]
  let z : ℂ := ((u:GaussianInt):ℂ)
  have hz : z ≠ 0 := by
    exact fun he => u.ne_zero (GaussianInt.toComplex_eq_zero.mp he)
  have hu : conj z = z ∨ conj z = -z := by
    rcases axis with h | h
    · right
      have : z.re = 0 := by rw [← GaussianInt.intCast_re]; simp [h]
      apply Complex.ext <;> simp [this]
    · left
      have : z.im = 0 := by rw [← GaussianInt.intCast_im]; simp [h]
      apply Complex.ext <;> simp [this]
  change (if (u:GaussianInt)=0 then 0 else (z/conj z)^(2*j))=1
  rw [if_neg u.ne_zero]
  rcases hu with h | h
  · simp [h,div_self hz]
  · rw [h, div_neg, div_self hz,pow_mul]
    norm_num

theorem elementCharacter_associated (j : ℕ) {z w : GaussianInt} (h : Associated z w) :
    elementCharacter j z = elementCharacter j w := by
  obtain ⟨u,rfl⟩ := h
  rw [map_mul,elementCharacter_unit,mul_one]

theorem norm_elementCharacter (j : ℕ) {z : GaussianInt} (hz : z ≠ 0) :
    ‖elementCharacter j z‖ = 1 := by
  change ‖if z=0 then 0 else ((z:ℂ)/conj (z:ℂ))^(2*j)‖=1
  simp [hz,norm_pow]

theorem elementCharacter_star (j : ℕ) (z : GaussianInt) :
    elementCharacter j (star z) = conj (elementCharacter j z) := by
  by_cases hz : z=0
  · simp [hz]
  have hs : star z ≠ 0 := by simpa using hz
  change (if star z=0 then 0 else _) = conj (if z=0 then 0 else _)
  simp [hs,hz,GaussianInt.toComplex_star]

/-- The corresponding character on all integral ideals of the Gaussian PID. -/
def idealCharacter (j : ℕ) : Ideal GaussianInt →*₀ ℂ where
  toFun I := elementCharacter j (Submodule.IsPrincipal.generator I)
  map_zero' := by
    change elementCharacter j (Submodule.IsPrincipal.generator (⊥ : Ideal GaussianInt))=0
    simp
  map_one' := by
    refine (elementCharacter_associated j (w:=1) ?_).trans (map_one _)
    rw [← Ideal.span_singleton_eq_span_singleton, Ideal.span_singleton_generator,
      Ideal.span_singleton_one]
    exact Ideal.one_eq_top
  map_mul' I J := by
    rw [← map_mul]
    apply elementCharacter_associated
    rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    simp

@[simp] theorem idealCharacter_span (j : ℕ) (z : GaussianInt) :
    idealCharacter j (Ideal.span {z}) = elementCharacter j z :=
  elementCharacter_associated j (Submodule.IsPrincipal.associated_generator_span_self z)

theorem norm_idealCharacter (j : ℕ) {I : Ideal GaussianInt} (hI : I ≠ 0) :
    ‖idealCharacter j I‖ = 1 := by
  apply norm_elementCharacter
  intro h
  apply hI
  rw [← Ideal.span_singleton_generator I,h,Ideal.span_singleton_zero,Ideal.zero_eq_bot]

/-- The local parameter at any positive rational generator, in particular
the norm-p² Gaussian prime above p≡3 mod 4, is one. -/
theorem idealCharacter_nat (j p : ℕ) (hp : 0<p) :
    idealCharacter j (Ideal.span {(p:GaussianInt)}) = 1 := by
  rw [idealCharacter_span]
  have h : (p:GaussianInt)≠0 := by exact_mod_cast hp.ne'
  have hr : ((p:GaussianInt):ℂ) = (p:ℂ) := map_natCast GaussianInt.toComplex _
  change (if (p:GaussianInt)=0 then 0 else _) = 1
  rw [if_neg h,hr]
  simp [hp.ne']

/-- The local parameter of the ramified ideal (1+i) is (−1)^j. -/
theorem idealCharacter_ramified (j : ℕ) :
    idealCharacter j (Ideal.span {(⟨1,1⟩:GaussianInt)}) = (-1:ℂ)^j := by
  rw [idealCharacter_span]
  let z : GaussianInt := ⟨1,1⟩
  have hz : z ≠ 0 := by decide
  have ec : (z:ℂ) = 1+Complex.I := by simp [GaussianInt.toComplex_def',z]
  have q : (1+Complex.I)/conj (1+Complex.I) = Complex.I := by
    have hn : conj (1+Complex.I) ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr
    apply (div_eq_iff hn).mpr
    simp [mul_add,add_comm]
  change (if z=0 then 0 else ((z:ℂ)/conj (z:ℂ))^(2*j)) = _
  rw [if_neg hz,ec,q,pow_mul,Complex.I_sq]

end
end A263979Hecke
end

/- GaussianLatticeSeries -/
section

namespace A263979Hecke

noncomputable section

/-- Coordinate indexing of the Gaussian lattice, including its origin. -/
def latticeEquiv : (ℤ × ℤ) ≃ GaussianInt where
  toFun v := ⟨v.1,v.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The square-shell radius in the integer lattice. -/
def latticeRadius (z : GaussianInt) : ℕ := max z.re.natAbs z.im.natAbs

/-- The Gaussian integer norm, regarded as a natural number. -/
def latticeNorm (z : GaussianInt) : ℕ := z.norm.natAbs

@[simp] theorem latticeNorm_zero : latticeNorm 0 = 0 := rfl

theorem latticeNorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < latticeNorm z :=
  Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr hz).ne'

theorem latticeRadius_sq_le (z : GaussianInt) : latticeRadius z ^ 2 ≤ latticeNorm z := by
  rw [latticeNorm,GaussianInt.natAbs_norm_eq,latticeRadius,pow_two]
  rcases max_choice z.re.natAbs z.im.natAbs with h | h <;> rw [h] <;> omega

theorem latticeRadius_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < latticeRadius z := by
  by_contra! h
  have : z.re = 0 ∧ z.im = 0 := by simpa [latticeRadius,max_le_iff] using h
  exact hz (Zsqrtd.ext this.1 this.2)

theorem summable_latticeRadius {σ : ℝ} (hσ : 1 < σ) :
    Summable fun z : GaussianInt => (latticeRadius z : ℝ) ^ (-(2*σ)) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2*σ) (by linarith)
  let e := latticeEquiv.symm.trans (finTwoArrowEquiv ℤ).symm
  apply (e.summable_iff.mpr h).congr
  intro z
  simp [e,latticeEquiv,latticeRadius,EisensteinSeries.norm_eq_max_natAbs,Function.comp_def]

/-- The sum over the whole lattice agrees with the punctured convention,
since the angular character is zero at the origin, including in mode zero. -/
def latticeTerm (j : ℕ) (z : GaussianInt) (s : ℂ) : ℂ :=
  elementCharacter j z * (latticeNorm z : ℂ)^(-s)

@[simp] theorem latticeTerm_zero (j : ℕ) (s : ℂ) : latticeTerm j 0 s = 0 := by
  simp [latticeTerm]

theorem norm_latticeTerm {z : GaussianInt} (hz : z ≠ 0) (j : ℕ) (s : ℂ) :
    ‖latticeTerm j z s‖ = (latticeNorm z : ℝ)^(-s.re) := by
  rw [latticeTerm,norm_mul,norm_elementCharacter j hz,one_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast latticeNorm_pos hz),Complex.neg_re]

theorem latticeTerm_majorant (j : ℕ) {σ : ℝ} (hσ : 1<σ) (z : GaussianInt)
    (s : ℂ) (hs : σ ≤ s.re) :
    ‖latticeTerm j z s‖ ≤ (latticeRadius z : ℝ)^(-(2*σ)) := by
  by_cases hz : z=0
  · subst z
    simp only [latticeTerm_zero,norm_zero]
    positivity
  have hnorm : (1:ℝ) ≤ latticeNorm z := by exact_mod_cast latticeNorm_pos hz
  have hradius : 0 < (latticeRadius z : ℝ) := by exact_mod_cast latticeRadius_pos hz
  rw [norm_latticeTerm hz]
  calc
    _ ≤ (latticeNorm z : ℝ)^(-σ) := Real.rpow_le_rpow_of_exponent_le hnorm (by linarith)
    _ ≤ ((latticeRadius z:ℝ)^2)^(-σ) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      exact_mod_cast latticeRadius_sq_le z
    _ = (latticeRadius z:ℝ)^(-(2*σ)) := by
      rw [← Real.rpow_natCast_mul hradius.le]
      congr 1
      push_cast
      ring

theorem summable_norm_latticeTerm (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun z : GaussianInt => ‖latticeTerm j z s‖ :=
  (summable_latticeRadius hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => latticeTerm_majorant j hs z s le_rfl)

theorem summable_latticeTerm (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun z : GaussianInt => latticeTerm j z s :=
  (summable_norm_latticeTerm j hs).of_norm

/-- One fourth of the lattice series gives one copy per associate class. -/
def latticeL (j : ℕ) (s : ℂ) : ℂ := (1/4:ℂ) * ∑' z : GaussianInt, latticeTerm j z s

theorem differentiableOn_latticeL (j : ℕ) :
    DifferentiableOn ℂ (latticeL j) {s : ℂ | 1 < s.re} := by
  intro s hs
  obtain ⟨σ,hσ,hσs⟩ := exists_between (show 1 < s.re from hs)
  let U : Set ℂ := {w | σ < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hterms (z : GaussianInt) : DifferentiableOn ℂ (latticeTerm j z) U := by
    by_cases hz : z=0
    · subst z
      change DifferentiableOn ℂ (fun w => latticeTerm j 0 w) U
      simp only [latticeTerm_zero]
      exact differentiableOn_const _
    have hn : (latticeNorm z : ℂ) ≠ 0 := by exact_mod_cast (latticeNorm_pos hz).ne'
    change DifferentiableOn ℂ (fun w => elementCharacter j z * (latticeNorm z:ℂ)^(-w)) U
    apply Differentiable.differentiableOn
    apply Differentiable.mul (differentiable_const _)
    exact differentiable_id.neg.const_cpow (Or.inl hn)
  have h := Complex.differentiableOn_tsum_of_summable_norm (summable_latticeRadius hσ)
    hterms hU (fun z w hw => latticeTerm_majorant j hσ z w (le_of_lt hw))
  exact ((differentiableAt_const (1/4:ℂ)).mul
    (h.differentiableAt (hU.mem_nhds hσs))).differentiableWithinAt

end
end A263979Hecke
end

/- GaussianIdealSeries -/
section

namespace A263979Hecke

noncomputable section

private def rotations : Fin 4 → GaussianInt :=
  ![⟨1,0⟩,⟨0,1⟩,⟨-1,0⟩,⟨0,-1⟩]

private theorem rotation_unit (i : Fin 4) : IsUnit (rotations i) := by
  apply Zsqrtd.norm_eq_one_iff.mp
  fin_cases i <;> decide

private theorem rotation_injective : Function.Injective rotations := by
  intro i k h
  fin_cases i <;> fin_cases k <;> first | rfl | contradiction

private theorem rotation_surjective_unit (z : GaussianInt) (hu : IsUnit z) :
    ∃ i, rotations i = z := by
  have he := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) z).mpr hu
  change z.re * z.re - -1 * z.im * z.im = 1 at he
  have hr : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> by_contra! hn <;> nlinarith [sq_nonneg z.im]
  have hi : -1 ≤ z.im ∧ z.im ≤ 1 := by
    constructor <;> by_contra! hn <;> nlinarith [sq_nonneg z.re]
  have casesRe : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
  have casesIm : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases casesRe with h | h | h <;> rcases casesIm with t | t | t <;>
    norm_num [h,t] at he <;>
    first | exact ⟨0,Zsqrtd.ext h.symm t.symm⟩ | exact ⟨1,Zsqrtd.ext h.symm t.symm⟩ |
      exact ⟨2,Zsqrtd.ext h.symm t.symm⟩ | exact ⟨3,Zsqrtd.ext h.symm t.symm⟩

private theorem generator_ne {I : Ideal GaussianInt} (hI : I ≠ 0) :
    Submodule.IsPrincipal.generator I ≠ 0 := by
  intro he
  exact hI (by rw [← Ideal.span_singleton_generator I,he,Ideal.span_singleton_zero,Ideal.zero_eq_bot])

abbrev NonzeroGaussianIdeal := {I : Ideal GaussianInt // I ≠ 0}
abbrev NonzeroGaussian := {z : GaussianInt // z ≠ 0}

private def asLattice (v : NonzeroGaussianIdeal × Fin 4) : NonzeroGaussian :=
  ⟨Submodule.IsPrincipal.generator v.1.1 * rotations v.2,
    mul_ne_zero (generator_ne v.1.2) (rotation_unit v.2).ne_zero⟩

private theorem span_asLattice (v : NonzeroGaussianIdeal × Fin 4) :
    Ideal.span {(asLattice v).1} = v.1.1 := by
  rw [← Ideal.span_singleton_generator v.1.1]
  apply Ideal.span_singleton_eq_span_singleton.mpr
  exact associated_mul_unit_left _ _ (rotation_unit _)

private theorem asLattice_bijective : Function.Bijective asLattice := by
  constructor
  · rintro ⟨I,i⟩ ⟨J,k⟩ h
    have hf := congrArg (fun z : NonzeroGaussian => Ideal.span {z.1}) h
    change Ideal.span {(asLattice (I,i)).1} = Ideal.span {(asLattice (J,k)).1} at hf
    rw [span_asLattice,span_asLattice] at hf
    obtain rfl : I=J := Subtype.ext hf
    have hrot : rotations i = rotations k :=
      mul_left_cancel₀ (generator_ne I.2) (congrArg Subtype.val h)
    rw [rotation_injective hrot]
  · rintro ⟨z,hz⟩
    let I : NonzeroGaussianIdeal := ⟨Ideal.span {z},by
      rw [Ideal.zero_eq_bot]
      simpa only [ne_eq,Ideal.span_singleton_eq_bot] using hz⟩
    have h : Associated (Submodule.IsPrincipal.generator I.1) z :=
      Submodule.IsPrincipal.associated_generator_span_self z
    obtain ⟨u,hu⟩ := h
    obtain ⟨i,hi⟩ := rotation_surjective_unit u u.isUnit
    exact ⟨(I,i), Subtype.ext (by change _ * rotations i = z; rw [hi]; exact hu)⟩

/-- Nonzero Gaussian integers form a four-element fibre over each nonzero ideal. -/
def idealLatticeEquiv : (NonzeroGaussianIdeal × Fin 4) ≃ NonzeroGaussian :=
  Equiv.ofBijective asLattice asLattice_bijective

/-- The integral ideal series term evaluated using any principal generator. -/
def idealTerm (j : ℕ) (I : NonzeroGaussianIdeal) (s : ℂ) : ℂ :=
  idealCharacter j I.1 * (latticeNorm (Submodule.IsPrincipal.generator I.1):ℂ)^(-s)

theorem idealLatticeEquiv_term (j : ℕ) (s : ℂ) (v : NonzeroGaussianIdeal × Fin 4) :
    latticeTerm j (idealLatticeEquiv v).1 s = idealTerm j v.1 s := by
  have hr := rotation_unit v.2
  obtain ⟨u,hu⟩ := hr
  change elementCharacter j (_ * rotations v.2) * _ =
    elementCharacter j (Submodule.IsPrincipal.generator v.1.1) * _
  rw [map_mul,←hu,elementCharacter_unit,mul_one]
  congr 2
  have hN : latticeNorm ((Submodule.IsPrincipal.generator v.1.1) * rotations v.2) =
      latticeNorm (Submodule.IsPrincipal.generator v.1.1) := by
    rw [latticeNorm,latticeNorm,Zsqrtd.norm_mul, Int.natAbs_mul, Zsqrtd.norm_eq_one_iff.mpr (rotation_unit v.2),mul_one]
  simp only [idealLatticeEquiv, Equiv.ofBijective_apply, asLattice, hN]

theorem latticeL_eq_ideal_tsum (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    latticeL j s = ∑' I : NonzeroGaussianIdeal, idealTerm j I s := by
  have hsum := (summable_latticeTerm j hs).subtype (fun z => z ≠ 0)
  have hprod := (idealLatticeEquiv.summable_iff.mpr hsum).congr (idealLatticeEquiv_term j s)
  have hp : (∑' z : NonzeroGaussian, latticeTerm j z.1 s) =
      ∑' v : NonzeroGaussianIdeal × Fin 4, idealTerm j v.1 s := by
    rw [← idealLatticeEquiv.tsum_eq (fun z => latticeTerm j z.1 s)]
    exact tsum_congr (idealLatticeEquiv_term j s)
  have hsub : (∑' z : NonzeroGaussian, latticeTerm j z.1 s) =
      ∑' z : GaussianInt, latticeTerm j z s := by
    apply tsum_subtype_eq_of_support_subset (f := fun z => latticeTerm j z s) (s := {z | z ≠ 0})
    intro z hz h
    subst z
    exact hz (latticeTerm_zero j s)
  rw [latticeL,← hsub,hp,hprod.tsum_prod]
  simp [tsum_fintype,tsum_mul_left,nsmul_eq_mul]

/-- The integral basis (1,i), used to identify the generator norm with the
intrinsic ideal norm, the index of the ideal as an additive subgroup. -/
private def gaussianCoordinates : GaussianInt ≃+ (Fin 2 → ℤ) where
  toEquiv := latticeEquiv.symm.trans (finTwoArrowEquiv ℤ).symm
  map_add' z w := by ext i; fin_cases i <;> rfl

private def gaussianBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  (Pi.basisFun ℤ (Fin 2)).map gaussianCoordinates.toIntLinearEquiv.symm

private theorem gaussianBasis_repr (z : GaussianInt) (i : Fin 2) :
    gaussianBasis.repr z i = ![z.re,z.im] i := by
  rw [gaussianBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr]
  rfl

private theorem gaussianBasis_zero : gaussianBasis 0 = (⟨1,0⟩ : GaussianInt) := by
  rw [gaussianBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  exact Zsqrtd.ext (by decide) (by decide)

private theorem gaussianBasis_one : gaussianBasis 1 = (⟨0,1⟩ : GaussianInt) := by
  rw [gaussianBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  exact Zsqrtd.ext (by decide) (by decide)

private theorem gaussian_algebra_norm (z : GaussianInt) : Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_eq_matrix_det gaussianBasis,Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,gaussianBasis_repr,gaussianBasis_zero,gaussianBasis_one]
  simp [Zsqrtd.norm,Zsqrtd.re_mul,Zsqrtd.im_mul]

theorem norm_generator_eq_card_quot (I : Ideal GaussianInt) :
    latticeNorm (Submodule.IsPrincipal.generator I) = Nat.card (GaussianInt ⧸ I) := by
  let : Module.Free ℤ GaussianInt := Module.Free.of_basis gaussianBasis
  let : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussianBasis
  calc
    _ = Ideal.absNorm (Ideal.span {Submodule.IsPrincipal.generator I}) := by
      rw [Ideal.absNorm_span_singleton,gaussian_algebra_norm,latticeNorm]
    _ = _ := by rw [Ideal.span_singleton_generator,Ideal.absNorm_apply,Submodule.cardQuot_apply]

theorem latticeL_eq_intrinsic_ideal_series (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    latticeL j s = ∑' I : NonzeroGaussianIdeal,
      idealCharacter j I.1 * (Nat.card (GaussianInt ⧸ I.1) : ℂ)^(-s) := by
  rw [latticeL_eq_ideal_tsum j hs]
  apply tsum_congr
  intro I
  rw [idealTerm,norm_generator_eq_card_quot]

theorem summable_norm_idealTerm (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : NonzeroGaussianIdeal => ‖idealTerm j I s‖ := by
  have h := (summable_norm_latticeTerm j hs).subtype (fun z => z ≠ 0)
  have h' := (idealLatticeEquiv.summable_iff.mpr h).congr
    (fun v => congrArg norm (idealLatticeEquiv_term j s v))
  exact h'.comp_injective (i := fun I : NonzeroGaussianIdeal => (I, (0:Fin 4)))
    (fun _ _ he => congrArg Prod.fst he)

theorem summable_norm_intrinsic_ideal_series (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : NonzeroGaussianIdeal =>
      ‖idealCharacter j I.1 * (Nat.card (GaussianInt ⧸ I.1) : ℂ)^(-s)‖ := by
  simpa only [idealTerm,norm_generator_eq_card_quot] using summable_norm_idealTerm j hs

end
end A263979Hecke
end

/- GaussianThetaGenerator -/
section

namespace A263979Hecke

open Complex
open scoped Real
noncomputable section

/-- The one-coordinate Gaussian generating function with linear parameter b. -/
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)

/-- Coupling the two coordinates through b and ib generates harmonic powers of x+iy. -/
def thetaGenerator (t b : ℂ) : ℂ := thetaLine t b * thetaLine t (I*b)

def thetaGeneratorTerm (t b : ℂ) (v : ℤ×ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*t*((v.1:ℂ)^2+(v.2:ℂ)^2) +
    2*(Real.pi:ℂ)*b*((v.1:ℂ)+I*(v.2:ℂ)))

private def lineTerm (t b : ℂ) (n : ℤ) : ℂ := jacobiTheta₂_term n (-I*b) (I*t)

private theorem term_factors (t b : ℂ) (v : ℤ×ℤ) :
    thetaGeneratorTerm t b v = lineTerm t b v.1 * lineTerm t (I*b) v.2 := by
  unfold thetaGeneratorTerm lineTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem im_I_mul (t : ℂ) : (I*t).im = t.re := by simp [Complex.mul_im]

private theorem line_abs (t b : ℂ) (ht : 0 < t.re) :
    Summable fun n => ‖lineTerm t b n‖ :=
  ((summable_jacobiTheta₂_term_iff _ _).mpr (by rwa [im_I_mul])).norm

theorem thetaGenerator_tsum (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = ∑' v : ℤ×ℤ, thetaGeneratorTerm t b v := by
  simpa only [thetaGenerator,thetaLine,jacobiTheta₂,lineTerm,term_factors] using
    tsum_mul_tsum_of_summable_norm (line_abs t b ht) (line_abs t (I*b) ht)

private theorem theta_uniform_on_ball (t : ℂ) (ht : 0<t.re) :
    HasSumUniformlyOn (fun v b => thetaGeneratorTerm t b v) (thetaGenerator t)
      (Metric.ball 0 1) := by
  let u (n : ℤ) := Real.exp (-Real.pi * (t.re * (n:ℝ)^2 - 2*1*|(n:ℝ)|))
  have hu : Summable u := by
    simpa [u] using summable_pow_mul_jacobiTheta₂_term_bound 1 ht 0
  have hsum := hu.mul_of_nonneg hu (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hline (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℤ) : ‖lineTerm t b n‖ ≤ u n := by
    have hh : |(-I*b).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by simpa using hb)
    simpa only [lineTerm,u,Int.cast_abs] using norm_jacobiTheta₂_term_le ht hh
      (show t.re ≤ (I*t).im by rw [im_I_mul]) n
  apply HasSumUniformlyOn.congr_right (g := fun b => ∑' v, thetaGeneratorTerm t b v)
  · apply HasSumUniformlyOn.of_norm_le_summable hsum
    intro v b hb
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_ball] using (le_of_lt hb : dist b 0 ≤ 1)
    rw [term_factors,norm_mul]
    exact mul_le_mul (hline b hb' v.1) (hline (I*b) (by simpa using hb') v.2) (norm_nonneg _)
      (Real.exp_pos _).le
  · exact fun b _ => (thetaGenerator_tsum t b ht).symm

/-- Locally uniform convergence of holomorphic sums can be differentiated any
finite number of times. This needs only a bound on the original summands. -/
private theorem locally_sum_derivatives {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (h : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    HasSumLocallyUniformlyOn (fun i => iteratedDeriv k (f i)) (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd (i : ι) : Differentiable ℂ (iteratedDeriv k (f i)) :=
      ContDiff.differentiable_iteratedDeriv k ((hf i).contDiff (n := ⊤)) (by simp)
    have hs := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ih).deriv
      (Filter.Eventually.of_forall fun S => (Differentiable.fun_sum (fun i _ => hd i)).differentiableOn) hU
    apply hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
    simp only [iteratedDeriv_succ]
    convert! hs using 1
    funext S w
    exact (deriv_fun_sum (fun i _ => hd i w)).symm

private def frequency (v : ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((v.1:ℂ)+I*(v.2:ℂ))

private theorem theta_term_exp (t : ℂ) (v : ℤ×ℤ) :
    (fun b => thetaGeneratorTerm t b v) =
      fun b => thetaGeneratorTerm t 0 v * Complex.exp (frequency v*b) := by
  funext b
  unfold thetaGeneratorTerm frequency
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaGenerator_coefficient (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((2*(Real.pi:ℂ))*((v.1:ℂ)+I*(v.2:ℂ)))^k *
      thetaGeneratorTerm t 0 v) (iteratedDeriv k (thetaGenerator t) 0) := by
  have hhol (v : ℤ×ℤ) : Differentiable ℂ (fun b => thetaGeneratorTerm t b v) := by
    rw [theta_term_exp]
    fun_prop
  have h := (locally_sum_derivatives Metric.isOpen_ball
    (theta_uniform_on_ball t ht).hasSumLocallyUniformlyOn hhol k).hasSum
    (x := (0:ℂ)) (Metric.mem_ball_self (by norm_num))
  convert! h using 1
  funext v
  rw [theta_term_exp,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp [frequency,mul_comm]

/-- The harmonic polynomial of degree k in the Gaussian theta series. -/
def harmonicTheta (k : ℕ) (t : ℂ) : ℂ :=
  ∑' v : ℤ×ℤ, ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v

theorem derivative_eq_harmonicTheta (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 = (2*(Real.pi:ℂ))^k * harmonicTheta k t := by
  rw [←(thetaGenerator_coefficient t ht k).tsum_eq,harmonicTheta,←tsum_mul_left]
  exact tsum_congr fun v => by rw [mul_pow,mul_assoc]

theorem harmonicTheta_hasSum (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v)
      (harmonicTheta k t) := by
  have hp : ((2*(Real.pi:ℂ))^k) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h := (thetaGenerator_coefficient t ht k).mul_left ((2*(Real.pi:ℂ))^k)⁻¹
  have hprod (w : ℂ) : (2*(Real.pi:ℂ)*w)^k = (2*(Real.pi:ℂ))^k*w^k := mul_pow _ _ _
  simpa only [derivative_eq_harmonicTheta t ht,hprod,←mul_assoc,inv_mul_cancel₀ hp,one_mul]
    using h

end
end A263979Hecke
end

/- GaussianThetaMellin -/
section

namespace A263979Hecke

open Complex
open scoped Real ComplexConjugate
noncomputable section

theorem latticeNorm_real (z : GaussianInt) :
    (latticeNorm z : ℝ) = (z.re:ℝ)^2 + (z.im:ℝ)^2 := by
  rw [latticeNorm,GaussianInt.natCast_natAbs_norm,Zsqrtd.norm]
  push_cast
  ring

theorem latticeNorm_complex (z : GaussianInt) :
    (latticeNorm z : ℂ) = (z:ℂ)*conj (z:ℂ) := by
  rw [Complex.mul_conj,latticeNorm,GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_complex_norm]

theorem gaussian_coordinate (z : GaussianInt) :
    (z:ℂ) = (z.re:ℂ) + I * (z.im:ℂ) := by
  rw [GaussianInt.toComplex_def']
  ring

theorem harmonic_power_eq (j : ℕ) {z : GaussianInt} (hz : z ≠ 0) :
    (z:ℂ)^(4*j) = elementCharacter j z * (latticeNorm z:ℂ)^(2*j) := by
  have hn : conj (z:ℂ) ≠ 0 := by simpa using hz
  change _ = (if z=0 then 0 else ((z:ℂ)/conj (z:ℂ))^(2*j)) * _
  rw [if_neg hz,← mul_pow,latticeNorm_complex,show 4*j=2*(2*j) by omega,pow_mul]
  congr 1
  field_simp

/-- The terms in the Mellin–Dirichlet interchange agree exactly with the
angular-character terms after the shift by half the harmonic degree. -/
theorem weighted_term_eq_latticeTerm (j : ℕ) (hj : 0<j) (z : GaussianInt) (s : ℂ) :
    (z:ℂ)^(4*j) / (latticeNorm z:ℂ)^(s+(2*j:ℕ)) = latticeTerm j z s := by
  by_cases hz : z=0
  · subst z
    simp [show 4*j ≠ 0 by omega]
  have hn : (latticeNorm z:ℂ) ≠ 0 := by exact_mod_cast (latticeNorm_pos hz).ne'
  rw [harmonic_power_eq j hz,latticeTerm,Complex.cpow_add _ _ hn,Complex.cpow_natCast,
    Complex.cpow_neg]
  field_simp

private theorem theta_hasSum_gaussian (j : ℕ) (t : ℝ) (ht : 0<t) :
    HasSum (fun z : GaussianInt => (z:ℂ)^(4*j) *
      (Real.exp (-Real.pi*(latticeNorm z:ℝ)*t):ℂ)) (harmonicTheta (4*j) (t:ℂ)) := by
  apply latticeEquiv.hasSum_iff.mp
  apply (harmonicTheta_hasSum (t:ℂ) ht (4*j)).congr_fun
  intro v
  simp only [Function.comp_apply]
  rw [gaussian_coordinate,latticeNorm_real]
  simp only [latticeEquiv,Equiv.coe_fn_mk,thetaGeneratorTerm,mul_zero,zero_mul,
    add_zero,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,
    Complex.ofReal_pow,Complex.ofReal_intCast]
  congr 2
  ring

/-- The completed Gaussian lattice L-series agrees with the Mellin transform
on Re(s)>1. For the positive modes the origin contributes zero. -/
theorem mellin_harmonicTheta (j : ℕ) (hj : 0<j) {s : ℂ} (hs : 1<s.re) :
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) (s+(2*j:ℕ)) =
      4 * (Real.pi:ℂ)^(-(s+(2*j:ℕ))) * Gamma (s+(2*j:ℕ)) * latticeL j s := by
  let : Countable GaussianInt := Countable.of_equiv _ latticeEquiv
  let w : ℂ := s+(2*j:ℕ)
  have hw : 0 < w.re := by dsimp [w]; push_cast; linarith [show 0≤(j:ℝ) by positivity]
  have hq (z : GaussianInt) : (z:ℂ)^(4*j)=0 ∨ 0<(latticeNorm z:ℝ) := by
    by_cases hz : z=0
    · left; subst z; simp [show 4*j ≠ 0 by omega]
    · right; exact_mod_cast latticeNorm_pos hz
  have habs : Summable fun z : GaussianInt => ‖(z:ℂ)^(4*j)‖/(latticeNorm z:ℝ)^w.re := by
    apply (summable_norm_latticeTerm j hs).congr
    intro z
    by_cases hz : z=0
    · subst z
      simp [show 4*j ≠ 0 by omega]
    rw [←weighted_term_eq_latticeTerm j hj,norm_div,← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast latticeNorm_pos hz)]
  have h := hasSum_mellin_pi_mul hq hw (fun t ht => theta_hasSum_gaussian j t ht) habs
  rw [← h.tsum_eq,latticeL]
  have ee (z : GaussianInt) : (Real.pi:ℂ)^(-w) * Gamma w * (z:ℂ)^(4*j) /
      (latticeNorm z:ℂ)^w = ((Real.pi:ℂ)^(-w)*Gamma w)*latticeTerm j z s := by
    rw [← weighted_term_eq_latticeTerm j hj]
    change _ = _ * (_ / (latticeNorm z:ℂ)^w)
    ring
  simp only [← Complex.ofReal_natCast] at ee
  simp_rw [ee]
  rw [tsum_mul_left]
  dsimp only [w]
  ring

end
end A263979Hecke
end

/- GaussianCompleted -/
section

namespace A263979Hecke

open Complex MeasureTheory Asymptotics Filter
open scoped Real Topology ComplexConjugate
noncomputable section

/-- The completed function in the normalization π⁻ˢ Γ(s+2j) Lⱼ(s). -/
def completedGaussian (j : ℕ) (s : ℂ) : ℂ :=
  ((Real.pi:ℂ)^(2*j)/4) *
    mellin (fun t : ℝ => harmonicTheta (4*j) (t:ℂ)) (s+(2*j:ℕ))

theorem completedGaussian_eq (j : ℕ) (hj : 0<j) {s : ℂ} (hs : 1<s.re) :
    completedGaussian j s = (Real.pi:ℂ)^(-s)*Gamma (s+(2*j:ℕ))*latticeL j s := by
  rw [completedGaussian,mellin_harmonicTheta j hj hs]
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [neg_add,Complex.cpow_add _ _ hp,Complex.cpow_neg _ ((2*j:ℕ):ℂ),Complex.cpow_natCast]
  field_simp

end
end A263979Hecke
end

/- GaussianEulerProduct -/
section

namespace A263979Hecke

open Complex
noncomputable section

private theorem latticeNorm_associated {z w : GaussianInt} (h : Associated z w) :
    latticeNorm z = latticeNorm w := by
  obtain ⟨u,rfl⟩ := h
  rw [latticeNorm,latticeNorm,Zsqrtd.norm_mul,Int.natAbs_mul,Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one]

/-- The actual additive index, bundled multiplicatively on Gaussian ideals, including zero. -/
def intrinsicNorm : Ideal GaussianInt →*₀ ℕ where
  toFun I := Nat.card (GaussianInt ⧸ I)
  map_zero' := by
    rw [← norm_generator_eq_card_quot,Ideal.zero_eq_bot]
    simp
  map_one' := by
    rw [← norm_generator_eq_card_quot]
    have h : Associated (Submodule.IsPrincipal.generator (1 : Ideal GaussianInt)) 1 := by
      rw [←Ideal.span_singleton_eq_span_singleton,Ideal.span_singleton_generator,Ideal.span_singleton_one,
        Ideal.one_eq_top]
    exact (latticeNorm_associated h).trans (by decide)
  map_mul' I J := by
    simp only [← norm_generator_eq_card_quot]
    have h : Associated (Submodule.IsPrincipal.generator (I*J))
        (Submodule.IsPrincipal.generator I * Submodule.IsPrincipal.generator J) := by
      rw [←Ideal.span_singleton_eq_span_singleton,←Ideal.span_singleton_mul_span_singleton]
      simp
    rw [latticeNorm_associated h,latticeNorm,Zsqrtd.norm_mul,Int.natAbs_mul]
    rfl

/-- Multiplicative coefficient of the Gaussian ideal Dirichlet series. -/
def idealEulerWeight (j : ℕ) (s : ℂ) : Ideal GaussianInt →*₀ ℂ where
  toFun I := idealCharacter j I * (intrinsicNorm I : ℂ)^(-s)
  map_zero' := by rw [map_zero,zero_mul]
  map_one' := by rw [map_one,map_one,Nat.cast_one,Complex.one_cpow,one_mul]
  map_mul' I J := by
    simp only [map_mul,Nat.cast_mul]
    rw [show (intrinsicNorm I : ℂ) * (intrinsicNorm J : ℂ) =
      ((intrinsicNorm I:ℝ):ℂ) * ((intrinsicNorm J:ℝ):ℂ) by norm_cast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    push_cast
    ring

theorem latticeL_eq_eulerWeight_tsum (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    latticeL j s = ∑' I : NonzeroGaussianIdeal, idealEulerWeight j s I.1 :=
  latticeL_eq_intrinsic_ideal_series j hs

theorem one_lt_intrinsicNorm {I : Ideal GaussianInt} (h₀ : I ≠ 0) (h₁ : I ≠ 1) :
    1 < intrinsicNorm I := by
  change 1 < Nat.card (GaussianInt ⧸ I)
  rw [←norm_generator_eq_card_quot]
  let z := Submodule.IsPrincipal.generator I
  have hz : z ≠ 0 := by
    intro e
    exact h₀ (by rw [←Ideal.span_singleton_generator I,show Submodule.IsPrincipal.generator I=0 from e,
      Ideal.span_singleton_zero,Ideal.zero_eq_bot])
  have hn := latticeNorm_pos hz
  have hnu : ¬IsUnit z := by
    intro h
    apply h₁
    rw [←Ideal.span_singleton_generator I,Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.mpr h
  change 1 < latticeNorm z
  have he : latticeNorm z ≠ 1 := fun he => hnu (Zsqrtd.norm_eq_one_iff.mp he)
  omega

theorem norm_idealEulerWeight_lt_one (j : ℕ) {s : ℂ} (hs : 0<s.re) {I : Ideal GaussianInt}
    (h₀ : I ≠ 0) (h₁ : I ≠ 1) : ‖idealEulerWeight j s I‖ < 1 := by
  have hN : (1:ℝ) < intrinsicNorm I := by exact_mod_cast one_lt_intrinsicNorm h₀ h₁
  change ‖idealCharacter j I * (intrinsicNorm I:ℂ)^(-s)‖ < 1
  rw [norm_mul,norm_idealCharacter j h₀,one_mul,←Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hN (neg_lt_zero.mpr hs)

end
end A263979Hecke
end

/- GaussianGlobalEuler -/
section

namespace A263979Hecke

open Filter
open scoped Topology
noncomputable section

namespace EulerSieve

variable {M : Type*} [CommMonoidWithZero M]
abbrev Nonzero (M : Type*) [Zero M] := {x : M // x ≠ 0}
abbrev Primes (M : Type*) [CommMonoidWithZero M] := {p : M // Prime p}

private def coprimeTo (S : Finset (Primes M)) (x : Nonzero M) :=
  ∀ p∈S, ¬p.1 ∣ x.1

private def sieve (W : M →*₀ ℂ) (S : Finset (Primes M)) (x : Nonzero M) : ℂ :=
  (Set.indicator {x | coprimeTo S x} (fun x : Nonzero M => W x.1)) x

private theorem sieve_norm_le (W : M →*₀ ℂ) (S : Finset (Primes M)) (x : Nonzero M) :
    ‖sieve W S x‖ ≤ ‖W x.1‖ := by
  classical
  by_cases h : coprimeTo S x <;> simp [sieve,Set.indicator,h]

variable [UniqueFactorizationMonoid M] [Nontrivial M]

private def multiplesEquiv (p : Primes M) :
    Nonzero M ≃ {x : Nonzero M // p.1 ∣ x.1} :=
  Equiv.ofBijective (fun x => ⟨⟨p.1*x.1,mul_ne_zero p.2.ne_zero x.2⟩, dvd_mul_right _ _⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (mul_left_cancel₀ p.2.ne_zero (congrArg (fun a : {x : Nonzero M // p.1∣x.1} => a.1.1) h))
    · intro v
      obtain ⟨y,hy⟩ := v.2
      have hx : p.1*y ≠ 0 := hy ▸ v.1.2
      exact ⟨⟨y,right_ne_zero_of_mul hx⟩,Subtype.ext (Subtype.ext hy.symm)⟩)

variable [Subsingleton Mˣ]

private theorem prime_sieve_mul (W : M →*₀ ℂ) (S : Finset (Primes M)) (p : Primes M)
    (hp : p ∉ S) (x : Nonzero M) :
    sieve W S ((multiplesEquiv p x).1) = W p.1 * sieve W S x := by
  classical
  have he : coprimeTo S (multiplesEquiv p x).1 ↔ coprimeTo S x := by
    constructor
    · intro h q hq hqx
      exact h q hq (dvd_mul_of_dvd_right hqx _)
    · intro h q hq hd
      rcases q.2.dvd_or_dvd hd with hqp | hqx
      · have heq : q=p := Subtype.ext ((prime_dvd_prime_iff_eq q.2 p.2).mp hqp)
        exact hp (heq ▸ hq)
      · exact h q hq hqx
  by_cases hx : coprimeTo S x
  · have hh := he.mpr hx
    simp only [sieve,Set.indicator,Set.mem_ofPred_eq,if_pos hx,if_pos hh]
    change W (p.1*x.1) = W p.1 * W x.1
    exact W.map_mul p.1 x.1
  · have hh := mt he.mp hx
    simp [sieve,Set.indicator,hx,hh]

/-- Multiplication by the reciprocal Euler factors for a finite set of primes
removes the terms divisible by any of those primes. -/
private theorem finite_sieve (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖)
    (S : Finset (Primes M)) :
    (∏ p ∈ S, (1-W p.1)) * (∑' x : Nonzero M, W x.1) = ∑' x, sieve W S x := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [sieve,coprimeTo]
  | insert p S hp ih =>
    let D : Set (Nonzero M) := {x | p.1 ∣ x.1}
    have hs : Summable (sieve W S) := hW.of_norm_bounded (sieve_norm_le W S)
    have hdiv : (∑' x : D, sieve W S x.1) = W p.1 * ∑' x, sieve W S x := by
      calc _ = ∑' x, sieve W S ((multiplesEquiv p x).1) := ((multiplesEquiv p).tsum_eq _).symm
           _ = _ := by rw [←tsum_mul_left]; exact tsum_congr (prime_sieve_mul W S p hp)
    have hrest : (∑' x : ↥(Dᶜ), sieve W S x.1) = ∑' x, sieve W (insert p S) x := by
      rw [tsum_subtype]
      apply tsum_congr
      intro x
      have he : coprimeTo (insert p S) x ↔ ¬ p.1 ∣ x.1 ∧ coprimeTo S x := by
        simp [coprimeTo]
      by_cases hd : p.1 ∣ x.1 <;> by_cases hx : coprimeTo S x <;>
        simp [sieve,Set.indicator,D,he,hd,hx]
    have hparts := hs.tsum_subtype_add_tsum_subtype_compl D
    rw [hdiv,hrest] at hparts
    rw [Finset.prod_insert hp,mul_assoc,ih]
    linear_combination -hparts

private def oneIndex : Nonzero M := ⟨1,one_ne_zero⟩

private theorem coprime_sum_limit (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖) :
    Tendsto (fun S : Finset (Primes M) => ∑' x, sieve W S x) atTop (𝓝 1) := by
  classical
  let g (x : Nonzero M) : ℂ := if x = oneIndex then 1 else 0
  have hg : (∑' x, g x) = 1 := by simp [g]
  rw [←hg]
  apply tendsto_tsum_of_dominated_convergence hW _ (Eventually.of_forall (sieve_norm_le W))
  intro x
  apply tendsto_const_nhds.congr'
  by_cases h : x=oneIndex
  · subst x
    filter_upwards with S
    have hc : coprimeTo S (oneIndex : Nonzero M) := fun p _ hh => p.2.not_isUnit (isUnit_of_dvd_one hh)
    simp only [sieve,Set.indicator,Set.mem_ofPred_eq,if_pos hc,g,if_pos rfl]
    exact (map_one W).symm
  · have hnu : ¬IsUnit x.1 := by
      intro hu
      apply h
      apply Subtype.ext
      exact (isUnit_iff_eq_one.mp hu)
    obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu x.2
    let P : Primes M := ⟨p,UniqueFactorizationMonoid.irreducible_iff_prime.mp hp⟩
    filter_upwards [eventually_finset_mem_atTop P] with S hPS
    have hc : ¬coprimeTo S x := fun hh => hh P hPS hd
    simp [sieve,Set.indicator,hc,g,h]

theorem tsum_ne_zero (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖) :
    (∑' x : Nonzero M, W x.1) ≠ 0 := by
  classical
  have hpartial : Tendsto (fun S : Finset (Primes M) =>
      (∏ p ∈ S, (1-W p.1))*(∑' x : Nonzero M, W x.1)) atTop (𝓝 1) := by
    simpa only [finite_sieve W hW] using coprime_sum_limit W hW
  intro h
  simp only [h,mul_zero] at hpartial
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hpartial)

/-- Euler product for an absolutely summable multiplicative weight on a unique
factorization monoid with trivial units. -/
theorem hasProd (W : M →*₀ ℂ) (hW : Summable fun x : Nonzero M => ‖W x.1‖) :
    HasProd (fun p : Primes M => (1-W p.1)⁻¹) (∑' x : Nonzero M, W x.1) := by
  classical
  let L := ∑' x : Nonzero M, W x.1
  have hpartial : Tendsto (fun S : Finset (Primes M) => (∏ p ∈ S, (1-W p.1))*L) atTop (𝓝 1) := by
    simpa only [L,finite_sieve W hW] using coprime_sum_limit W hW
  have hL : L ≠ 0 := tsum_ne_zero W hW
  have hd := hpartial.div_const L
  have ht : Tendsto (fun S : Finset (Primes M) => ∏ p ∈ S, (1-W p.1)) atTop (𝓝 L⁻¹) := by
    simpa only [mul_div_cancel_right₀ _ hL,one_div] using hd
  have hInv := ht.inv₀ (inv_ne_zero hL)
  change Tendsto (fun S : Finset (Primes M) => ∏ p ∈ S, (1-W p.1)⁻¹) atTop (𝓝 L)
  simpa only [inv_inv,Finset.prod_inv_distrib] using hInv

end EulerSieve

theorem gaussianIdealEulerProduct (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasProd (fun P : EulerSieve.Primes (Ideal GaussianInt) => (1-idealEulerWeight j s P.1)⁻¹)
      (latticeL j s) := by
  rw [latticeL_eq_eulerWeight_tsum j hs]
  exact EulerSieve.hasProd _ (summable_norm_intrinsic_ideal_series j hs)

theorem latticeL_ne_zero (j : ℕ) {s : ℂ} (hs : 1 < s.re) : latticeL j s ≠ 0 := by
  rw [latticeL_eq_eulerWeight_tsum j hs]
  exact EulerSieve.tsum_ne_zero _ (summable_norm_intrinsic_ideal_series j hs)

end
end A263979Hecke
end

/- GaussianEulerDerivative -/
section

namespace A263979Hecke

open Complex Filter
open scoped Topology
noncomputable section

abbrev GaussianPrimeIdeal := EulerSieve.Primes (Ideal GaussianInt)

private theorem primeNorm_gt (P : GaussianPrimeIdeal) : 1 < intrinsicNorm P.1 :=
  one_lt_intrinsicNorm P.2.ne_zero P.2.ne_one

private def denFactor (j : ℕ) (P : GaussianPrimeIdeal) (s : ℂ) :=
  1-idealEulerWeight j s P.1

private theorem prime_weight_norm (j : ℕ) (P : GaussianPrimeIdeal) (s : ℂ) :
    ‖idealEulerWeight j s P.1‖ = (intrinsicNorm P.1:ℝ)^(-s.re) := by
  change ‖idealCharacter j P.1 * (intrinsicNorm P.1:ℂ)^(-s)‖=_
  rw [norm_mul,norm_idealCharacter j P.2.ne_zero,one_mul,←Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (lt_trans Nat.zero_lt_one (primeNorm_gt P))),
    Complex.neg_re]

private theorem prime_weight_differentiable (j : ℕ) (P : GaussianPrimeIdeal) :
    Differentiable ℂ (fun s => idealEulerWeight j s P.1) := by
  have hn : (intrinsicNorm P.1:ℂ) ≠ 0 := by exact_mod_cast (lt_trans Nat.zero_lt_one (primeNorm_gt P)).ne'
  exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hn))

private theorem denFactor_ne_zero (j : ℕ) (P : GaussianPrimeIdeal) {s : ℂ} (hs : 0<s.re) :
    denFactor j P s ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have ht := norm_idealEulerWeight_lt_one j hs P.2.ne_zero P.2.ne_one
  rw [←h,norm_one] at ht
  exact lt_irrefl _ ht

/-- Locally uniform Euler product for the reciprocal ideal L-series. -/
theorem hasProdLocallyUniformlyOn_reciprocal (j : ℕ) {σ : ℝ} (hσ : 1<σ) :
    HasProdLocallyUniformlyOn (fun P : GaussianPrimeIdeal => denFactor j P) (fun s => (latticeL j s)⁻¹)
      {s : ℂ | σ < s.re} := by
  let U : Set ℂ := {s | σ < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let bound (P : GaussianPrimeIdeal) := ‖idealEulerWeight j (σ:ℂ) P.1‖
  have hum : Summable bound := by
    let i (P : GaussianPrimeIdeal) : NonzeroGaussianIdeal := ⟨P.1,P.2.ne_zero⟩
    exact (summable_norm_intrinsic_ideal_series j (show 1<(σ:ℂ).re from hσ)).comp_injective
      (i := i) (fun _ _ e => Subtype.ext (congrArg (fun I : NonzeroGaussianIdeal => I.1) e))
  have hbound (P : GaussianPrimeIdeal) (w : ℂ) (hw : w∈U) : ‖-(idealEulerWeight j w P.1)‖ ≤ bound P := by
    change ‖-(idealEulerWeight j w P.1)‖ ≤ ‖idealEulerWeight j (σ:ℂ) P.1‖
    rw [norm_neg,prime_weight_norm,prime_weight_norm,Complex.ofReal_re]
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (primeNorm_gt P).le
    · exact neg_le_neg (le_of_lt hw)
  have h := Summable.hasProdLocallyUniformlyOn_one_add (ι := GaussianPrimeIdeal) (f := fun (P : GaussianPrimeIdeal) (s : ℂ) => -(idealEulerWeight j s P.1))
    hU hum (Eventually.of_forall hbound)
    (fun P => (prime_weight_differentiable j P).neg.continuous.continuousOn)
  have h' : HasProdLocallyUniformlyOn (denFactor j)
      (fun s => ∏' P, denFactor j P s) U := by
    change HasProdLocallyUniformlyOn (fun (P : GaussianPrimeIdeal) w => 1-idealEulerWeight j w P.1)
      (fun w => ∏' P : GaussianPrimeIdeal, (1-idealEulerWeight j w P.1)) U
    simpa only [sub_eq_add_neg] using h
  apply hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
  apply (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp h').congr_right
  intro w hw
  have hw' : 1 < w.re := hσ.trans hw
  have hprod := (gaussianIdealEulerProduct j hw').inv₀ (latticeL_ne_zero j hw')
  simpa only [inv_inv,denFactor] using hprod.tprod_eq

private theorem denFactor_logDeriv (j : ℕ) (P : GaussianPrimeIdeal) {s : ℂ} :
    logDeriv (denFactor j P) s = Complex.log (intrinsicNorm P.1) * idealEulerWeight j s P.1 /
      (1-idealEulerWeight j s P.1) := by
  have hn : (intrinsicNorm P.1:ℂ) ≠ 0 := by exact_mod_cast (lt_trans Nat.zero_lt_one (primeNorm_gt P)).ne'
  have h := (hasDerivAt_const s (1:ℂ)).sub
    (((hasDerivAt_id s).neg.const_cpow (Or.inl hn)).const_mul (idealCharacter j P.1))
  rw [logDeriv_apply]
  change HasDerivAt (denFactor j P) (0-idealCharacter j P.1*((intrinsicNorm P.1:ℂ)^(-s)*
    Complex.log (intrinsicNorm P.1)*(-1))) s at h
  rw [h.deriv]
  change _ = Complex.log _ * (idealCharacter j P.1*(intrinsicNorm P.1:ℂ)^(-s)) / _
  unfold denFactor
  ring

/-- The actual negative logarithmic derivative of the Gaussian L-series as an
unconditionally convergent sum over all prime ideals, throughout Re(s)>1. -/
theorem hasSum_primeIdeal_logDeriv (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun P : GaussianPrimeIdeal => Complex.log (intrinsicNorm P.1) *
      idealEulerWeight j s P.1 / (1-idealEulerWeight j s P.1)) (-logDeriv (latticeL j) s) := by
  obtain ⟨σ,hσ,hσs⟩ := exists_between hs
  let U : Set ℂ := {w | σ<w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd (P : GaussianPrimeIdeal) : Differentiable ℂ (denFactor j P) :=
    (differentiable_const _).sub (prime_weight_differentiable j P)
  have huv := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp <|
    hasProdLocallyUniformlyOn_reciprocal j hσ)
  have hF (S : Finset GaussianPrimeIdeal) : DifferentiableOn ℂ (fun w => ∏ P ∈ S, denFactor j P w) U :=
    (Differentiable.fun_finsetProd (fun P _ => hd P)).differentiableOn
  have h := Complex.logDeriv_tendsto hU hσs huv (Eventually.of_forall hF) (inv_ne_zero (latticeL_ne_zero j hs))
  have hdiff : DifferentiableAt ℂ (latticeL j) s := (differentiableOn_latticeL j).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hinv : logDeriv (fun w => (latticeL j w)⁻¹) s = -logDeriv (latticeL j) s := by
    simpa using logDeriv_fun_zpow hdiff (-1)
  rw [hinv] at h
  apply h.congr
  intro S
  rw [logDeriv_prod (fun P _ => denFactor_ne_zero j P (by linarith)) (fun P _ => hd P s)]
  exact Finset.sum_congr rfl fun P _ => denFactor_logDeriv j P

end
end A263979Hecke
end

/- GaussianRationalEuler -/
section

namespace A263979Hecke

open Finset Complex
open scoped ComplexConjugate
noncomputable section

def rationalSpan (n : ℕ) : Ideal GaussianInt := Ideal.span {(n:GaussianInt)}

theorem intrinsicNorm_span (z : GaussianInt) : intrinsicNorm (Ideal.span {z}) = latticeNorm z := by
  change Nat.card (GaussianInt ⧸ Ideal.span {z}) = latticeNorm z
  rw [← norm_generator_eq_card_quot]
  obtain ⟨u,hu⟩ := Submodule.IsPrincipal.associated_generator_span_self z
  conv_rhs => rw [← hu]
  simp only [latticeNorm,Zsqrtd.norm_mul,Int.natAbs_mul,Zsqrtd.norm_eq_one_iff.mpr u.isUnit,mul_one]

theorem intrinsicNorm_rationalSpan (n : ℕ) : intrinsicNorm (rationalSpan n) = n^2 := by
  rw [rationalSpan,intrinsicNorm_span,latticeNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,Int.natAbs_natCast,sq]

private theorem cast_norm (z : GaussianInt) : (latticeNorm z : GaussianInt) = z * star z := by
  rw [latticeNorm,GaussianInt.natCast_natAbs_norm,Zsqrtd.norm_eq_mul_conj]

private theorem rationalSpan_mul (a b : ℕ) : rationalSpan (a*b) = rationalSpan a * rationalSpan b := by
  simp [rationalSpan,Ideal.span_singleton_mul_span_singleton]

theorem exists_rational_below (P : GaussianPrimeIdeal) :
    ∃ p : Nat.Primes, P.1 ∣ rationalSpan p := by
  have findp (n : ℕ) : n ≠ 0 → P.1 ∣ rationalSpan n → ∃ p : Nat.Primes, P.1 ∣ rationalSpan p := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one =>
      intro _ h
      have e : rationalSpan 1 = 1 := by simp [rationalSpan,Ideal.one_eq_top]
      exact (P.2.not_isUnit (isUnit_of_dvd_one (e ▸ h))).elim
    | prime p hp => exact fun _ h => ⟨⟨p,hp⟩,h⟩
    | mul a b ha hb =>
      intro hn hd
      rw [rationalSpan_mul] at hd
      rcases P.2.dvd_or_dvd hd with h | h
      · exact ha (left_ne_zero_of_mul hn) h
      · exact hb (right_ne_zero_of_mul hn) h
  let z := Submodule.IsPrincipal.generator P.1
  have hz : 1 < latticeNorm z := by
    rw [norm_generator_eq_card_quot]
    exact one_lt_intrinsicNorm P.2.ne_zero P.2.ne_one
  apply findp (latticeNorm z) (by omega)
  rw [rationalSpan,cast_norm,← Ideal.span_singleton_mul_span_singleton]
  change P.1 ∣ Ideal.span {Submodule.IsPrincipal.generator P.1} * _
  rw [Ideal.span_singleton_generator]
  exact dvd_mul_right _ _

theorem unique_rational_below (P : GaussianPrimeIdeal) {p q : Nat.Primes}
    (hp : P.1 ∣ rationalSpan p) (hq : P.1 ∣ rationalSpan q) : p = q := by
  have h := one_lt_intrinsicNorm P.2.ne_zero P.2.ne_one
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : intrinsicNorm P.1 ≠ 1)
  have one (t : Nat.Primes) (ht : P.1 ∣ rationalSpan t) : r = t.val := by
    have ht' := dvd_trans hd (map_dvd intrinsicNorm ht)
    rw [intrinsicNorm_rationalSpan] at ht'
    exact (Nat.prime_dvd_prime_iff_eq hr t.2).mp (hr.dvd_of_dvd_pow ht')
  exact Subtype.ext ((one p hp).symm.trans (one q hq))

def rationalBelow (P : GaussianPrimeIdeal) : Nat.Primes := (exists_rational_below P).choose

theorem rationalBelow_eq_iff (P : GaussianPrimeIdeal) (p : Nat.Primes) :
    rationalBelow P = p ↔ P.1 ∣ rationalSpan p := by
  have h := (exists_rational_below P).choose_spec
  exact ⟨fun e => e ▸ h,unique_rational_below P h⟩

private theorem in_annulus (p : Nat.Primes) (hm : p.val%4=1) :
    p.val ∈ A263979Uniform.splitPrimes (3*(p.val:ℝ)/4) := by
  have h : (0:ℝ)<p.val := by exact_mod_cast p.2.pos
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.2.one_le,Nat.le_floor (by linarith)⟩,p.2,hm,by linarith,by linarith⟩

def splitElement (p : ℕ) : GaussianInt := ⟨(primePoint p).1,(primePoint p).2⟩

private theorem splitPoint_spec (p : Nat.Primes) (hm : p.val%4=1) :
    0<(primePoint p).1 ∧ 0<(primePoint p).2 ∧ A263979Uniform.vectorNorm (primePoint p)=p.val := by
  obtain ⟨a,b,ha,hb,hab,_,_⟩ := A263979Uniform.positive_representation_in_annulus (in_annulus p hm)
  have hex : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ A263979Uniform.vectorNorm v=p.val :=
    ⟨(a,b),ha,hb,hab⟩
  simpa only [primePoint,dif_pos hex] using Classical.choose_spec hex

private theorem split_norm (p : Nat.Primes) (hm : p.val%4=1) :
    latticeNorm (splitElement p) = p := by
  simpa [splitElement,latticeNorm,A263979Uniform.vectorNorm,GaussianInt.natAbs_norm_eq,sq]
    using (splitPoint_spec p hm).2.2

def splitIdeal (p : Nat.Primes) (hm : p.val%4=1) (c : Bool) : GaussianPrimeIdeal :=
  ⟨Ideal.span {if c then star (splitElement p) else splitElement p},Ideal.prime_span_singleton_iff.mpr
    (A263979Uniform.gaussian_prime_of_prime_norm _ (by
      have h := split_norm p hm
      change (splitElement p).norm.natAbs = p.val at h
      cases c <;> simpa [h] using p.2))⟩

theorem split_factor (p : Nat.Primes) (hm : p.val%4=1) :
    rationalSpan p = (splitIdeal p hm false).1 * (splitIdeal p hm true).1 := by
  change Ideal.span {(p.val:GaussianInt)} = Ideal.span {splitElement p} * Ideal.span {star (splitElement p)}
  rw [Ideal.span_singleton_mul_span_singleton,← cast_norm,split_norm p hm]

theorem split_distinct (p : Nat.Primes) (hm : p.val%4=1) :
    splitIdeal p hm false ≠ splitIdeal p hm true := by
  intro e
  have he := congrArg Subtype.val e
  change Ideal.span {splitElement p} = Ideal.span {star (splitElement p)} at he
  have d : splitElement p ∣ star (splitElement p) :=
    Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp (dvd_of_eq he)
  have hd := dvd_add (dvd_refl (splitElement p)) d
  let a := (primePoint p).1
  let b := (primePoint p).2
  have heq : splitElement p + star (splitElement p) = ((2*a:ℕ):GaussianInt) := by
    ext <;> simp [splitElement,a]
    ring
  rw [heq] at hd
  have hd' := map_dvd intrinsicNorm (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr hd)
  change intrinsicNorm (Ideal.span {splitElement p}) ∣ intrinsicNorm (rationalSpan (2*a)) at hd'
  rw [intrinsicNorm_span,split_norm p hm,intrinsicNorm_rationalSpan] at hd'
  have hd'' := p.2.dvd_of_dvd_pow hd'
  have hna : ¬ p.val ∣ 2 := by
    intro h
    have ep := (Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp h
    omega
  have da := (p.2.dvd_mul.mp hd'').resolve_left hna
  obtain ⟨ha,hb,h⟩ := splitPoint_spec p hm
  change a^2+b^2=p.val at h
  change 0<a at ha
  change 0<b at hb
  have pa := Nat.le_of_dvd ha da
  nlinarith [Nat.mul_self_le_mul_self pa, Nat.mul_self_le_mul_self hb, p.2.two_le]

def ramifiedIdeal : GaussianPrimeIdeal :=
  ⟨Ideal.span {(⟨1,1⟩:GaussianInt)},Ideal.prime_span_singleton_iff.mpr
    (A263979Uniform.gaussian_prime_of_prime_norm _ (by decide))⟩

theorem ramified_factor : rationalSpan 2 = ramifiedIdeal.1 ^ 2 := by
  change Ideal.span {(2:GaussianInt)} = Ideal.span {(⟨1,1⟩:GaussianInt)}^2
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton]
  let u : GaussianIntˣ := (Zsqrtd.norm_eq_one_iff.mp (by decide : (⟨0,1⟩:GaussianInt).norm.natAbs=1)).unit
  exact ⟨u,by change (2:GaussianInt)* (⟨0,1⟩:GaussianInt) = _; decide⟩

def inertIdeal (p : Nat.Primes) (hm : p.val%4=3) : GaussianPrimeIdeal :=
  ⟨rationalSpan p,Ideal.prime_span_singleton_iff.mpr (by
    let : Fact p.val.Prime := ⟨p.2⟩
    exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p.val hm)⟩

theorem rationalBelow_split (P : GaussianPrimeIdeal) (p : Nat.Primes) (hm : p.val%4=1) :
    rationalBelow P = p ↔ P = splitIdeal p hm false ∨ P = splitIdeal p hm true := by
  rw [rationalBelow_eq_iff,split_factor p hm]
  constructor
  · intro h
    exact (P.2.dvd_or_dvd h).imp
      (fun h => Subtype.ext ((prime_dvd_prime_iff_eq P.2 (splitIdeal p hm false).2).mp h))
      (fun h => Subtype.ext ((prime_dvd_prime_iff_eq P.2 (splitIdeal p hm true).2).mp h))
  · rintro (rfl|rfl)
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _

theorem rationalBelow_ramified (P : GaussianPrimeIdeal) (p : Nat.Primes) (h : p.val=2) :
    rationalBelow P = p ↔ P = ramifiedIdeal := by
  rw [rationalBelow_eq_iff,h,ramified_factor]
  constructor
  · intro hd
    exact Subtype.ext ((prime_dvd_prime_iff_eq P.2 ramifiedIdeal.2).mp (P.2.dvd_of_dvd_pow hd))
  · rintro rfl
    exact dvd_pow_self _ (by decide)

theorem rationalBelow_inert (P : GaussianPrimeIdeal) (p : Nat.Primes) (hm : p.val%4=3) :
    rationalBelow P = p ↔ P = inertIdeal p hm := by
  rw [rationalBelow_eq_iff]
  change P.1 ∣ (inertIdeal p hm).1 ↔ _
  rw [prime_dvd_prime_iff_eq P.2 (inertIdeal p hm).2,Subtype.ext_iff]

private theorem mod_four_cases (p : Nat.Primes) (h2 : p.val ≠ 2) (h1 : p.val%4≠1) : p.val%4=3 := by
  have h := p.2.mod_two_eq_one_iff_ne_two.mpr h2
  omega

private theorem splitIdeal_norm (p : Nat.Primes) (hm : p.val%4=1) (c : Bool) :
    intrinsicNorm (splitIdeal p hm c).1 = p.val := by
  have h := split_norm p hm
  change (splitElement p).norm.natAbs = p.val at h
  cases c <;> simp [splitIdeal,intrinsicNorm_span,latticeNorm,h]

/-- The Cartesian parameter used in the numerical Euler sum. -/
def splitDirection (p : ℕ) : ℂ := ((splitElement p : GaussianInt):ℂ)^4/(p:ℂ)^2

theorem splitIdeal_character (p : Nat.Primes) (hm : p.val%4=1) (j : ℕ) :
    idealCharacter j (splitIdeal p hm false).1 = splitDirection p ^ j := by
  have hz : splitElement p ≠ 0 := by
    intro h
    have H := split_norm p hm
    rw [h,latticeNorm_zero] at H
    exact p.2.ne_zero H.symm
  have h := harmonic_power_eq j hz
  rw [split_norm p hm] at h
  change idealCharacter j (Ideal.span {splitElement p}) = _
  rw [idealCharacter_span,splitDirection,div_pow,←pow_mul,←pow_mul]
  exact (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))).mpr h.symm

def localFraction (w : ℂ) := w/(1-w)

/-- Each rational prime is summed over every exponent before truncation in p. -/
def rationalEulerRow (j : ℕ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  let w := (p.val:ℂ)^(-s)
  let α := splitDirection p ^ j
  Complex.log (p.val:ℂ) * (if p.val=2 then localFraction (((-1:ℂ)^j)*w)
    else if p.val%4=1 then localFraction (α*w) + localFraction (conj α*w)
    else 2*localFraction (w^2))

private def idealRow (j : ℕ) (s : ℂ) (P : GaussianPrimeIdeal) : ℂ :=
  Complex.log (intrinsicNorm P.1) * localFraction
    (idealCharacter j P.1 * (intrinsicNorm P.1:ℂ)^(-s))

private theorem finite_fiber_sum {α β : Type*} (g : α → β) (b : β) (S : Finset α)
    (he : ∀ x, g x=b ↔ x∈S) (f : α → ℂ) :
    (∑' v : g ⁻¹' {b}, f v.1) = ∑ v ∈ S, f v := by
  let e : {v // g v = b} ≃ ↥S := Equiv.subtypeEquivRight he
  exact (e.tsum_eq (fun v => f v.1)).trans (Finset.tsum_subtype' _ _)

theorem hasSum_rationalEulerRow_logDeriv (j : ℕ) {s : ℂ} (hs : 1<s.re) :
    HasSum (rationalEulerRow j s) (-logDeriv (latticeL j) s) := by
  classical
  have sums : HasSum (idealRow j s) (-logDeriv (latticeL j) s) := by
    apply (hasSum_primeIdeal_logDeriv j hs).congr_fun
    intro P
    change Complex.log (intrinsicNorm P.1) * (idealEulerWeight j s P.1 / (1-idealEulerWeight j s P.1)) = _
    ring
  apply (sums.tsum_fiberwise rationalBelow).congr_fun
  intro p
  symm
  by_cases h2 : p.val=2
  · rw [finite_fiber_sum _ p {ramifiedIdeal} (fun P => (rationalBelow_ramified P p h2).trans mem_singleton.symm)]
    have hn : intrinsicNorm ramifiedIdeal.1 = 2 := (intrinsicNorm_span _).trans (by decide)
    have hc : idealCharacter j ramifiedIdeal.1 = (-1:ℂ)^j := idealCharacter_ramified j
    simp [idealRow,rationalEulerRow,h2,hn,hc]
  by_cases h1 : p.val%4=1
  · let A := splitIdeal p h1 false
    let B := splitIdeal p h1 true
    rw [finite_fiber_sum _ p {A,B} (fun P => (rationalBelow_split P p h1).trans (by simp [A,B]))]
    have ha : idealCharacter j A.1 = splitDirection p ^ j := splitIdeal_character p h1 j
    have hb : idealCharacter j B.1 = conj (splitDirection p ^ j) := by
      rw [←ha]
      exact (idealCharacter_span j _).trans ((elementCharacter_star j _).trans (congrArg conj (idealCharacter_span j _).symm))
    have na : intrinsicNorm A.1=p.val := splitIdeal_norm p h1 false
    have nb : intrinsicNorm B.1=p.val := splitIdeal_norm p h1 true
    have ne : A ≠ B := split_distinct p h1
    simp [ne,idealRow,rationalEulerRow,h2,h1,na,nb,ha,hb,mul_add]
  have h3 := mod_four_cases p h2 h1
  let A := inertIdeal p h3
  rw [finite_fiber_sum _ p {A} (fun P => (rationalBelow_inert P p h3).trans mem_singleton.symm)]
  have hn : intrinsicNorm A.1 = p.val^2 := intrinsicNorm_rationalSpan _
  have hc : idealCharacter j A.1 = 1 := idealCharacter_nat j _ p.2.pos
  have logpow : Complex.log ((p.val^2:ℕ):ℂ) = 2*Complex.log (p.val:ℂ) := by
    rw [←Complex.natCast_log,←Complex.natCast_log,Nat.cast_pow,Real.log_pow]
    push_cast
    ring
  have cpow : (((p.val^2:ℕ):ℂ)^(-s)) = ((p.val:ℂ)^(-s))^2 := by
    rw [sq,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,sq]
  simp only [sum_singleton,idealRow,hn,hc,one_mul,logpow,cpow,rationalEulerRow, if_neg h2, if_neg h1]
  ring

end
end A263979Hecke
end

/- GaussianCompletedLogDeriv -/
section

namespace A263979Hecke

open Complex

/-- The completed logarithmic derivative splits into the gamma factor,
the normalization and the uncompleted ideal Dirichlet series. -/
theorem completedGaussian_logDeriv (j : ℕ) (hj : 0 < j) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (completedGaussian j) s =
      -(Real.log Real.pi:ℂ) + digamma (s+(2*j:ℕ)) + logDeriv (latticeL j) s := by
  let A := fun z : ℂ => (Real.pi:ℂ)^(-z)
  let shift := fun z : ℂ => z+((2*j:ℕ):ℂ)
  let B := fun z : ℂ => Gamma (shift z)
  let L := latticeL j
  have heq : completedGaussian j =ᶠ[nhds s] (fun z => A z*B z*L z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact completedGaussian_eq j hj hz
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA : A = fun z => exp (-((Real.log Real.pi:ℂ)*z)) := by
    funext z
    unfold A
    rw [cpow_def_of_ne_zero hp, ←ofReal_log Real.pi_nonneg, mul_neg]
  have hAne : A s ≠ 0 := by rw [hA]; exact exp_ne_zero _
  have hAd : HasDerivAt A
      (exp (-((Real.log Real.pi:ℂ)*s)) * -(Real.log Real.pi:ℂ)) s := by
    rw [hA]
    simpa using (((hasDerivAt_id s).const_mul (Real.log Real.pi:ℂ)).neg).cexp
  have hAl : logDeriv A s = -(Real.log Real.pi:ℂ) := by
    rw [logDeriv_apply,hAd.deriv,hA]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)
  have hShift : HasDerivAt shift 1 s := (hasDerivAt_id s).add_const _
  have hPos : 0 < (shift s).re := by
    unfold shift
    rw [Complex.add_re,Complex.natCast_re]
    linarith [Nat.cast_nonneg (α:=ℝ) (2*j)]
  have hBdAt : DifferentiableAt ℂ Gamma (shift s) :=
    differentiableAt_Gamma _ (fun n h => by
      rw [h,Complex.neg_re,Complex.natCast_re] at hPos
      linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hBd : DifferentiableAt ℂ B s := by
    change DifferentiableAt ℂ (Gamma ∘ shift) s
    exact hBdAt.comp s hShift.differentiableAt
  have hBl : logDeriv B s = digamma (shift s) := by
    change logDeriv (Gamma ∘ shift) s = logDeriv Gamma (shift s)
    rw [logDeriv_comp (f:=Gamma) (g:=shift) (x:=s) hBdAt hShift.differentiableAt,hShift.deriv,mul_one]
  have hBne : B s ≠ 0 := Gamma_ne_zero_of_re_pos hPos
  have hLd : DifferentiableAt ℂ L s :=
    ((differentiableOn_latticeL j) s hs).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hLne : L s ≠ 0 := latticeL_ne_zero j hs
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_mul (f:=fun z=>A z*B z) (g:=L) s (mul_ne_zero hAne hBne) hLne (hAd.differentiableAt.mul hBd) hLd,
    logDeriv_mul (f:=A) (g:=B) s hAne hBne hAd.differentiableAt hBd, hAl,hBl]

end A263979Hecke
end

/- GaussianEulerTruncation -/
section

namespace A263979Hecke

open Finset Complex
open scoped ComplexConjugate
noncomputable section

private def tailPrimitive (x : ℝ) := (Real.log x+1)/x
private def logOverSquare (x : ℝ) := Real.log x / x^2

/-- Discrete integral estimate, with the primitive retained explicitly to telescope. -/
private theorem primitive_step {x : ℝ} (hx : 3≤x) :
    logOverSquare (x+1) ≤ tailPrimitive x - tailPrimitive (x+1) := by
  have hxp : 0<x := by linarith
  have hyp : 0<x+1 := by linarith
  have hxlog : 1≤Real.log x := (Real.le_log_iff_exp_le hxp).mpr (Real.exp_one_lt_three.le.trans hx)
  have hinc := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [Real.log_div hyp.ne' hxp.ne'] at hinc
  have hi : x*(Real.log (x+1)-Real.log x) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hinc hxp.le
    field_simp at hh
    nlinarith
  unfold logOverSquare tailPrimitive
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hi (show 0≤x+2 by linarith)]

private theorem primitive_range (B L : ℕ) (hB : 3≤B) :
    (∑ k ∈ range L, logOverSquare (B+k+1)) ≤ tailPrimitive B - tailPrimitive (B+L) := by
  induction L with
  | zero => simp
  | succ k hk =>
    rw [sum_range_succ]
    have hh := primitive_step (x:=(B:ℝ)+k) (by exact_mod_cast (by omega : 3≤B+k))
    push_cast
    simpa only [←add_assoc] using (add_le_add hk hh).trans_eq (by ring)

private theorem tail_primitive_nonneg {x : ℝ} (hx : 1≤x) : 0≤tailPrimitive x := by
  exact div_nonneg (by linarith [Real.log_nonneg hx]) (by linarith)

private theorem tail_finite_bound (B : ℕ) (hB : 3≤B) (S : Finset ℕ) :
    (∑ k ∈ S, logOverSquare (B+k+1)) ≤ tailPrimitive B := by
  obtain ⟨L,hL⟩ := S.bddAbove
  have hs : S ⊆ range (L+1) := fun i hi => mem_range.mpr (by have := hL hi; omega)
  calc
    _ ≤ ∑ k ∈ range (L+1), logOverSquare (B+k+1) := sum_le_sum_of_subset_of_nonneg hs
      (fun i _ _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1≤B+i+1))) (sq_nonneg _))
    _ ≤ tailPrimitive B - tailPrimitive (B+(L+1)) := by simpa only [Nat.cast_add,Nat.cast_one] using primitive_range B (L+1) hB
    _ ≤ _ := sub_le_self _ (tail_primitive_nonneg (by exact_mod_cast (by omega : 1≤B+(L+1))))

private theorem fraction_norm_le {w : ℂ} {r : ℝ} (h : ‖w‖ ≤ r) (hr : r<1) :
    ‖localFraction w‖ ≤ r / (1-r) := by
  have hd : 1-r ≤ ‖1-w‖ := by
    have := norm_sub_norm_le (1:ℂ) w
    simpa using (by linarith [norm_one (α:=ℂ)] : 1-r ≤ ‖1-w‖)
  unfold localFraction
  rw [norm_div]
  exact div_le_div₀ (le_trans (norm_nonneg _) h) h (by linarith) hd

/-- Uniform bound at the line of evaluation, valid for every ordinate and infinity type. -/
theorem norm_rationalEulerRow_two (j : ℕ) {s : ℂ} (hs : s.re=2) (p : Nat.Primes)
    (hp : 16≤p.val) : ‖rationalEulerRow j s p‖ ≤ (201/100:ℝ)*logOverSquare p.val := by
  let x : ℝ := p.val
  let w := (p.val:ℂ)^(-s)
  have hx : 16 ≤ x := by change (16:ℝ) ≤ p.val; exact_mod_cast hp
  have hxp : 0 < x := by linarith
  have hx2 : 256 ≤ x^2 := by nlinarith [sq_nonneg (x-16)]
  have hw : ‖w‖ = 1/x^2 := by
    rw [show w=(p.val:ℂ)^(-s) from rfl,Complex.norm_natCast_cpow_of_pos p.2.pos,Complex.neg_re,hs,
      Real.rpow_neg (by positivity)]
    norm_num [x,one_div]
  have hr : 1/x^2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog : ‖Complex.log (p.val:ℂ)‖=Real.log x := by
    rw [←Complex.natCast_log,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith : 1≤x))]
  have hfrac {y : ℂ} (hy : ‖y‖ ≤ 1/x^2) : ‖localFraction y‖ ≤ (201/200:ℝ)/x^2 := by
    apply (fraction_norm_le hy hr).trans
    rw [div_le_div_iff₀ (by linarith) (sq_pos_of_pos hxp)]
    field_simp
    nlinarith
  have h2 : p.val ≠ 2 := by omega
  have hgap : ‖(if p.val=2 then localFraction (((-1:ℂ)^j)*w)
    else if p.val%4=1 then localFraction ((splitDirection p ^ j)*w) + localFraction (conj (splitDirection p ^ j)*w)
    else 2*localFraction (w^2))‖ ≤ 2*((201/200:ℝ)/x^2) := by
    rw [if_neg h2]
    by_cases h1 : p.val%4=1
    · have hα : ‖splitDirection p ^ j‖=1 := by
        rw [←splitIdeal_character p h1 j]
        exact norm_idealCharacter j (splitIdeal p h1 false).2.ne_zero
      rw [if_pos h1]
      apply (norm_add_le _ _).trans
      have hleft := hfrac (y:=splitDirection p ^ j *w) (by rw [norm_mul,hα,hw,one_mul])
      have hright := hfrac (y:=conj (splitDirection p ^ j) *w) (by rw [norm_mul,Complex.norm_conj,hα,hw,one_mul])
      linarith
    · rw [if_neg h1,norm_mul]
      norm_num
      apply hfrac
      rw [norm_pow,hw]
      nlinarith [mul_nonneg (show 0≤1/x^2 by positivity) (sub_nonneg.mpr hr.le)]
  change ‖Complex.log (p.val:ℂ) * _‖ ≤ _
  rw [norm_mul,hlog]
  apply (mul_le_mul_of_nonneg_left hgap (Real.log_nonneg (by linarith : 1≤x))).trans_eq
  change Real.log x * (2*(201/200 / x^2)) = (201/100)*(Real.log x / x^2)
  ring

def primesThrough (B : ℕ) : Finset Nat.Primes := (range (B+1)).subtype Nat.Prime

/-- Uniform error of the rational-prime truncation used in the zero-height audit.
All powers of primes p≤B are retained in their closed local factors. -/
theorem gaussianEulerTruncation (j B : ℕ) (hB : 16≤B) {s : ℂ} (hs : s.re=2) :
    ‖-logDeriv (latticeL j) s - ∑ p ∈ primesThrough B, rationalEulerRow j s p‖ ≤
      (201/100:ℝ)*(Real.log B+1)/B := by
  classical
  let F := rationalEulerRow j s
  let S := primesThrough B
  have hsum := hasSum_rationalEulerRow_logDeriv j (s:=s) (by linarith)
  change ‖-logDeriv (latticeL j) s - ∑ p ∈ S, F p‖ ≤ _
  rw [←hsum.tsum_eq,←hsum.summable.sum_add_tsum_subtype_compl S,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (hsum.summable.norm.subtype ((S:Set Nat.Primes)ᶜ))).trans
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro T
  let idx : ↥((S:Set Nat.Primes)ᶜ) → ℕ := fun p => p.val.val-B-1
  have hlarge (p : ↥((S:Set Nat.Primes)ᶜ)) : B < p.val.val := by
    have h := p.property
    change p.val ∉ primesThrough B at h
    by_contra! hn
    apply h
    exact Finset.mem_subtype.mpr (mem_range.mpr (by omega : p.val.val < B+1))
  have at_idx (p : ↥((S:Set Nat.Primes)ᶜ)) : B + idx p + 1 = p.val.val := by
    have := hlarge p
    dsimp [idx]
    omega
  have inject : Function.Injective idx := by
    intro a b hab
    exact Subtype.ext (Subtype.ext ((at_idx a).symm.trans ((congrArg (fun i => B+i+1) hab).trans (at_idx b))))
  let C : ℝ := 201/100
  calc
    _ ≤ ∑ p ∈ T, C * logOverSquare (B+(idx p)+1) := by
      apply sum_le_sum
      intro p _
      have he : (B:ℝ)+(idx p:ℝ)+1=p.val.val := by exact_mod_cast at_idx p
      rw [he]
      exact norm_rationalEulerRow_two j hs p.val (by have := hlarge p; omega)
    _ = C * ∑ k ∈ T.image idx, logOverSquare (B+k+1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => inject h),mul_sum]
      rfl
    _ ≤ C * tailPrimitive B := mul_le_mul_of_nonneg_left
      (tail_finite_bound B (by omega) _) (by norm_num [C])
    _ = _ := by unfold tailPrimitive C; ring

end
end A263979Hecke
end

/- GaussianZeroAuditBounds -/
section

namespace A263979Hecke

open Finset Complex
noncomputable section

/-- The sign is that of the positive logarithmic derivative -L'/L.
The numerical audit uses the negative of this sum. -/
def gridEulerSum (j B : ℕ) (t : ℝ) : ℝ :=
  (∑ p ∈ primesThrough B, rationalEulerRow j (⟨2,t⟩:ℂ) p).re

/-- Isolate the sign and error of the rational-prime truncation. -/
theorem audit_lattice_logDeriv_upper (j B : ℕ) (hB : 16 ≤ B) (t : ℝ) :
    (logDeriv (latticeL j) ⟨2,t⟩).re ≤
      -gridEulerSum j B t + (201/100:ℝ)*(Real.log B+1)/B := by
  have h := gaussianEulerTruncation j B hB (s := (⟨2,t⟩:ℂ)) rfl
  have hr := (Complex.re_le_norm
    (-(-logDeriv (latticeL j) ⟨2,t⟩ - ∑ p ∈ primesThrough B, rationalEulerRow j ⟨2,t⟩ p))).trans
    (by simpa only [norm_neg] using h)
  simp only [Complex.neg_re, Complex.sub_re, neg_sub] at hr
  unfold gridEulerSum
  linarith

private theorem audit_completed_re (j : ℕ) (hj : 0 < j) (t : ℝ) :
    (logDeriv (completedGaussian j) ⟨2,t⟩).re = -Real.log Real.pi +
        (digamma ⟨2+2*(j:ℝ),t⟩).re + (logDeriv (latticeL j) ⟨2,t⟩).re := by
  rw [completedGaussian_logDeriv j hj (by norm_num)]
  have he : (⟨2,t⟩:ℂ)+(2*j:ℕ) = ⟨2+2*(j:ℝ),t⟩ := by
    apply Complex.ext <;> simp
  rw [he]
  rfl

/-- At the origin the digamma contribution is an exact rational harmonic
number minus Euler's constant. No digamma truncation is needed. -/
theorem digamma_nat_succ_exact (n : ℕ) :
    (digamma ((n:ℂ)+1)).re = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
  induction n with
  | zero => simp [Complex.digamma_one]
  | succ n ih =>
    rw [Nat.cast_succ, Complex.digamma_apply_add_one ((n:ℂ)+1) (by
      intro m he
      have hr := congrArg Complex.re he
      simp at hr
      linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) m])]
    rw [Complex.add_re, ih, harmonic_succ]
    have hinv : ((n:ℂ)+1)⁻¹ = ((((n:ℝ)+1)⁻¹:ℝ):ℂ) := by push_cast; rfl
    rw [hinv, Complex.ofReal_re]
    push_cast
    ring

theorem audit_completed_zero_upper (j B : ℕ) (hj : 0 < j) (hB : 16 ≤ B)
    (normLower eulerLower tailUpper U : ℚ)
    (hn : (normLower:ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant)
    (he : (eulerLower:ℝ) ≤ gridEulerSum j B 0)
    (ht : (201/100:ℝ)*(Real.log B+1)/B ≤ tailUpper)
    (hU : -normLower + harmonic (1+2*j) - eulerLower + tailUpper ≤ U) :
    (logDeriv (completedGaussian j) 2).re ≤ (U:ℝ) := by
  change (logDeriv (completedGaussian j) ⟨2,0⟩).re ≤ (U:ℝ)
  rw [audit_completed_re j hj]
  have z : (⟨2+2*(j:ℝ),0⟩:ℂ) = ((1+2*j:ℕ):ℂ)+1 := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [z,digamma_nat_succ_exact]
  have hu' : -(normLower:ℝ) + (harmonic (1+2*j):ℝ) - eulerLower + tailUpper ≤ U := by
    exact_mod_cast hU
  linarith only [hu',hn,he,ht,audit_lattice_logDeriv_upper j B hB 0]

/-- Integer lower Riemann sum for a harmonic number, rounded downwards
one summand at a time at a fixed scale. -/
private def harmonicFloor (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicFloor D n + D/(n+1)

private theorem harmonicFloor_le (D n : ℕ) :
    (harmonicFloor D n:ℝ) ≤ (D:ℝ)*(harmonic n:ℝ) := by
  induction n with
  | zero => simp [harmonicFloor]
  | succ n ih =>
    have hd : ((D/(n+1):ℕ):ℝ)*((n:ℝ)+1) ≤ D := by
      exact_mod_cast Nat.div_mul_le_self D (n+1)
    have hd' := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 hd
    simp only [harmonicFloor, Nat.cast_add, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_one, mul_add, ← div_eq_mul_inv]
    exact add_le_add ih (by simpa using hd')

private def harmonicRun (D lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicRun D lo n + D/(lo+n+1)

private theorem harmonic_append (D lo n : ℕ) :
    harmonicFloor D (lo+n) = harmonicFloor D lo + harmonicRun D lo n := by
  induction n with
  | zero => simp [harmonicRun]
  | succ n ih => rw [Nat.add_succ, harmonicFloor, ih, harmonicRun, Nat.add_assoc]

private theorem harmonic_extend (lo n old step : ℕ)
    (h : harmonicFloor 100000000 lo = old) (hh : harmonicRun 100000000 lo n = step) :
    harmonicFloor 100000000 (lo+n) = old+step :=
  (harmonic_append _ _ _).trans (congrArg₂ Nat.add h hh)

private def harm_0 : harmonicFloor 100000000 0 = 0 := rfl


private def harm_32 : harmonicFloor 100000000 32 = 405849508 :=
  harmonic_extend 0 32 0 405849508 harm_0 (by decide +kernel)

private def harm_64 : harmonicFloor 100000000 64 = 474389064 :=
  harmonic_extend 32 32 405849508 68539556 harm_32 (by decide +kernel)

private def harm_96 : harmonicFloor 100000000 96 = 514676274 :=
  harmonic_extend 64 32 474389064 40287210 harm_64 (by decide +kernel)

private def harm_128 : harmonicFloor 100000000 128 = 543314654 :=
  harmonic_extend 96 32 514676274 28638380 harm_96 (by decide +kernel)

private def harm_160 : harmonicFloor 100000000 160 = 565551049 :=
  harmonic_extend 128 32 543314654 22236395 harm_128 (by decide +kernel)

private def harm_192 : harmonicFloor 100000000 192 = 583731205 :=
  harmonic_extend 160 32 565551049 18180156 harm_160 (by decide +kernel)

private def harm_224 : harmonicFloor 100000000 224 = 599109114 :=
  harmonic_extend 192 32 583731205 15377909 harm_192 (by decide +kernel)

private def harm_256 : harmonicFloor 100000000 256 = 612434375 :=
  harmonic_extend 224 32 599109114 13325261 harm_224 (by decide +kernel)

private def harm_288 : harmonicFloor 100000000 288 = 624190987 :=
  harmonic_extend 256 32 612434375 11756612 harm_256 (by decide +kernel)

private def harm_320 : harmonicFloor 100000000 320 = 634709680 :=
  harmonic_extend 288 32 624190987 10518693 harm_288 (by decide +kernel)

private def harm_352 : harmonicFloor 100000000 352 = 644226493 :=
  harmonic_extend 320 32 634709680 9516813 harm_320 (by decide +kernel)

private def harm_384 : harmonicFloor 100000000 384 = 652915790 :=
  harmonic_extend 352 32 644226493 8689297 harm_352 (by decide +kernel)

private def harm_416 : harmonicFloor 100000000 416 = 660910038 :=
  harmonic_extend 384 32 652915790 7994248 harm_384 (by decide +kernel)

private def harm_448 : harmonicFloor 100000000 448 = 668312242 :=
  harmonic_extend 416 32 660910038 7402204 harm_416 (by decide +kernel)

private def harm_480 : harmonicFloor 100000000 480 = 675204080 :=
  harmonic_extend 448 32 668312242 6891838 harm_448 (by decide +kernel)

private def harm_512 : harmonicFloor 100000000 512 = 681651410 :=
  harmonic_extend 480 32 675204080 6447330 harm_480 (by decide +kernel)

private def harm_544 : harmonicFloor 100000000 544 = 687708113 :=
  harmonic_extend 512 32 681651410 6056703 harm_512 (by decide +kernel)

private def harm_576 : harmonicFloor 100000000 576 = 693418838 :=
  harmonic_extend 544 32 687708113 5710725 harm_544 (by decide +kernel)

private def harm_608 : harmonicFloor 100000000 608 = 698820979 :=
  harmonic_extend 576 32 693418838 5402141 harm_576 (by decide +kernel)

private def harm_640 : harmonicFloor 100000000 640 = 703946182 :=
  harmonic_extend 608 32 698820979 5125203 harm_608 (by decide +kernel)

private def harm_672 : harmonicFloor 100000000 672 = 708821465 :=
  harmonic_extend 640 32 703946182 4875283 harm_640 (by decide +kernel)

private def harm_704 : harmonicFloor 100000000 704 = 713470069 :=
  harmonic_extend 672 32 708821465 4648604 harm_672 (by decide +kernel)

private def harm_736 : harmonicFloor 100000000 736 = 717912144 :=
  harmonic_extend 704 32 713470069 4442075 harm_704 (by decide +kernel)

private def harm_768 : harmonicFloor 100000000 768 = 722165261 :=
  harmonic_extend 736 32 717912144 4253117 harm_736 (by decide +kernel)

private def harm_800 : harmonicFloor 100000000 800 = 726244843 :=
  harmonic_extend 768 32 722165261 4079582 harm_768 (by decide +kernel)

private def harm_832 : harmonicFloor 100000000 832 = 730164497 :=
  harmonic_extend 800 32 726244843 3919654 harm_800 (by decide +kernel)

private def harm_864 : harmonicFloor 100000000 864 = 733936292 :=
  harmonic_extend 832 32 730164497 3771795 harm_832 (by decide +kernel)

private def harm_896 : harmonicFloor 100000000 896 = 737570974 :=
  harmonic_extend 864 32 733936292 3634682 harm_864 (by decide +kernel)

private def harm_928 : harmonicFloor 100000000 928 = 741078168 :=
  harmonic_extend 896 32 737570974 3507194 harm_896 (by decide +kernel)

private def harm_960 : harmonicFloor 100000000 960 = 744466514 :=
  harmonic_extend 928 32 741078168 3388346 harm_928 (by decide +kernel)

private def harm_992 : harmonicFloor 100000000 992 = 747743802 :=
  harmonic_extend 960 32 744466514 3277288 harm_960 (by decide +kernel)

private def harm_1024 : harmonicFloor 100000000 1024 = 750917082 :=
  harmonic_extend 992 32 747743802 3173280 harm_992 (by decide +kernel)

private def harm_1056 : harmonicFloor 100000000 1056 = 753992752 :=
  harmonic_extend 1024 32 750917082 3075670 harm_1024 (by decide +kernel)

private def harm_1088 : harmonicFloor 100000000 1088 = 756976636 :=
  harmonic_extend 1056 32 753992752 2983884 harm_1056 (by decide +kernel)

private def harm_1120 : harmonicFloor 100000000 1120 = 759874063 :=
  harmonic_extend 1088 32 756976636 2897427 harm_1088 (by decide +kernel)

private def harm_1152 : harmonicFloor 100000000 1152 = 762689896 :=
  harmonic_extend 1120 32 759874063 2815833 harm_1120 (by decide +kernel)

private def harm_1184 : harmonicFloor 100000000 1184 = 765428606 :=
  harmonic_extend 1152 32 762689896 2738710 harm_1152 (by decide +kernel)

private def harm_1216 : harmonicFloor 100000000 1216 = 768094306 :=
  harmonic_extend 1184 32 765428606 2665700 harm_1184 (by decide +kernel)

private def harm_1248 : harmonicFloor 100000000 1248 = 770690787 :=
  harmonic_extend 1216 32 768094306 2596481 harm_1216 (by decide +kernel)

private def harm_1280 : harmonicFloor 100000000 1280 = 773221554 :=
  harmonic_extend 1248 32 770690787 2530767 harm_1248 (by decide +kernel)

private def harm_1312 : harmonicFloor 100000000 1312 = 775689849 :=
  harmonic_extend 1280 32 773221554 2468295 harm_1280 (by decide +kernel)

private def harm_1344 : harmonicFloor 100000000 1344 = 778098680 :=
  harmonic_extend 1312 32 775689849 2408831 harm_1312 (by decide +kernel)

private def harm_1376 : harmonicFloor 100000000 1376 = 780450850 :=
  harmonic_extend 1344 32 778098680 2352170 harm_1344 (by decide +kernel)

private def harm_1408 : harmonicFloor 100000000 1408 = 782748961 :=
  harmonic_extend 1376 32 780450850 2298111 harm_1376 (by decide +kernel)

private def harm_1440 : harmonicFloor 100000000 1440 = 784995444 :=
  harmonic_extend 1408 32 782748961 2246483 harm_1408 (by decide +kernel)

private def harm_1472 : harmonicFloor 100000000 1472 = 787192567 :=
  harmonic_extend 1440 32 784995444 2197123 harm_1440 (by decide +kernel)

private def harm_1504 : harmonicFloor 100000000 1504 = 789342449 :=
  harmonic_extend 1472 32 787192567 2149882 harm_1472 (by decide +kernel)

private def harm_1536 : harmonicFloor 100000000 1536 = 791447084 :=
  harmonic_extend 1504 32 789342449 2104635 harm_1504 (by decide +kernel)

private def harm_1568 : harmonicFloor 100000000 1568 = 793508331 :=
  harmonic_extend 1536 32 791447084 2061247 harm_1536 (by decide +kernel)

private def harm_1600 : harmonicFloor 100000000 1600 = 795527951 :=
  harmonic_extend 1568 32 793508331 2019620 harm_1568 (by decide +kernel)

private def harm_1632 : harmonicFloor 100000000 1632 = 797507586 :=
  harmonic_extend 1600 32 795527951 1979635 harm_1600 (by decide +kernel)

private def harm_1664 : harmonicFloor 100000000 1664 = 799448791 :=
  harmonic_extend 1632 32 797507586 1941205 harm_1632 (by decide +kernel)

private def harm_1696 : harmonicFloor 100000000 1696 = 801353029 :=
  harmonic_extend 1664 32 799448791 1904238 harm_1664 (by decide +kernel)

private def harm_1728 : harmonicFloor 100000000 1728 = 803221684 :=
  harmonic_extend 1696 32 801353029 1868655 harm_1696 (by decide +kernel)

private def harm_1760 : harmonicFloor 100000000 1760 = 805056057 :=
  harmonic_extend 1728 32 803221684 1834373 harm_1728 (by decide +kernel)

private def harm_1792 : harmonicFloor 100000000 1792 = 806857386 :=
  harmonic_extend 1760 32 805056057 1801329 harm_1760 (by decide +kernel)

private def harm_1824 : harmonicFloor 100000000 1824 = 808626839 :=
  harmonic_extend 1792 32 806857386 1769453 harm_1792 (by decide +kernel)

private def harm_1856 : harmonicFloor 100000000 1856 = 810365523 :=
  harmonic_extend 1824 32 808626839 1738684 harm_1824 (by decide +kernel)

private def harm_1888 : harmonicFloor 100000000 1888 = 812074494 :=
  harmonic_extend 1856 32 810365523 1708971 harm_1856 (by decide +kernel)

private def harm_1920 : harmonicFloor 100000000 1920 = 813754751 :=
  harmonic_extend 1888 32 812074494 1680257 harm_1888 (by decide +kernel)

private def harm_1952 : harmonicFloor 100000000 1952 = 815407241 :=
  harmonic_extend 1920 32 813754751 1652490 harm_1920 (by decide +kernel)

private def harm_1984 : harmonicFloor 100000000 1984 = 817032865 :=
  harmonic_extend 1952 32 815407241 1625624 harm_1952 (by decide +kernel)

private def harm_2016 : harmonicFloor 100000000 2016 = 818632488 :=
  harmonic_extend 1984 32 817032865 1599623 harm_1984 (by decide +kernel)

private def harm_2048 : harmonicFloor 100000000 2048 = 820206918 :=
  harmonic_extend 2016 32 818632488 1574430 harm_2016 (by decide +kernel)

private def harm_2080 : harmonicFloor 100000000 2080 = 821756946 :=
  harmonic_extend 2048 32 820206918 1550028 harm_2048 (by decide +kernel)

private def harm_2112 : harmonicFloor 100000000 2112 = 823283311 :=
  harmonic_extend 2080 32 821756946 1526365 harm_2080 (by decide +kernel)

private def harm_2144 : harmonicFloor 100000000 2144 = 824786729 :=
  harmonic_extend 2112 32 823283311 1503418 harm_2112 (by decide +kernel)

private def harm_2176 : harmonicFloor 100000000 2176 = 826267880 :=
  harmonic_extend 2144 32 824786729 1481151 harm_2144 (by decide +kernel)

private def harm_2208 : harmonicFloor 100000000 2208 = 827727409 :=
  harmonic_extend 2176 32 826267880 1459529 harm_2176 (by decide +kernel)

private def harm_2240 : harmonicFloor 100000000 2240 = 829165941 :=
  harmonic_extend 2208 32 827727409 1438532 harm_2208 (by decide +kernel)

private def harm_2272 : harmonicFloor 100000000 2272 = 830584074 :=
  harmonic_extend 2240 32 829165941 1418133 harm_2240 (by decide +kernel)

private def harm_2304 : harmonicFloor 100000000 2304 = 831982379 :=
  harmonic_extend 2272 32 830584074 1398305 harm_2272 (by decide +kernel)

private def harm_2336 : harmonicFloor 100000000 2336 = 833361398 :=
  harmonic_extend 2304 32 831982379 1379019 harm_2304 (by decide +kernel)

private def harm_2368 : harmonicFloor 100000000 2368 = 834721657 :=
  harmonic_extend 2336 32 833361398 1360259 harm_2336 (by decide +kernel)

private def harm_2400 : harmonicFloor 100000000 2400 = 836063663 :=
  harmonic_extend 2368 32 834721657 1342006 harm_2368 (by decide +kernel)

private def harm_2432 : harmonicFloor 100000000 2432 = 837387900 :=
  harmonic_extend 2400 32 836063663 1324237 harm_2400 (by decide +kernel)

private def harm_2464 : harmonicFloor 100000000 2464 = 838694825 :=
  harmonic_extend 2432 32 837387900 1306925 harm_2432 (by decide +kernel)

private def harm_2496 : harmonicFloor 100000000 2496 = 839984891 :=
  harmonic_extend 2464 32 838694825 1290066 harm_2464 (by decide +kernel)

private def harm_2528 : harmonicFloor 100000000 2528 = 841258528 :=
  harmonic_extend 2496 32 839984891 1273637 harm_2496 (by decide +kernel)

private def harm_2560 : harmonicFloor 100000000 2560 = 842516144 :=
  harmonic_extend 2528 32 841258528 1257616 harm_2528 (by decide +kernel)

private def harm_2592 : harmonicFloor 100000000 2592 = 843758137 :=
  harmonic_extend 2560 32 842516144 1241993 harm_2560 (by decide +kernel)

private def harm_2624 : harmonicFloor 100000000 2624 = 844984893 :=
  harmonic_extend 2592 32 843758137 1226756 harm_2592 (by decide +kernel)

private def harm_2656 : harmonicFloor 100000000 2656 = 846196783 :=
  harmonic_extend 2624 32 844984893 1211890 harm_2624 (by decide +kernel)

private def harm_2688 : harmonicFloor 100000000 2688 = 847394165 :=
  harmonic_extend 2656 32 846196783 1197382 harm_2656 (by decide +kernel)

private def harm_2720 : harmonicFloor 100000000 2720 = 848577374 :=
  harmonic_extend 2688 32 847394165 1183209 harm_2688 (by decide +kernel)

private def harm_2752 : harmonicFloor 100000000 2752 = 849746750 :=
  harmonic_extend 2720 32 848577374 1169376 harm_2720 (by decide +kernel)

private def harm_2784 : harmonicFloor 100000000 2784 = 850902614 :=
  harmonic_extend 2752 32 849746750 1155864 harm_2752 (by decide +kernel)

private def harm_2816 : harmonicFloor 100000000 2816 = 852045263 :=
  harmonic_extend 2784 32 850902614 1142649 harm_2784 (by decide +kernel)

private def harm_2848 : harmonicFloor 100000000 2848 = 853175003 :=
  harmonic_extend 2816 32 852045263 1129740 harm_2816 (by decide +kernel)

private def harm_2880 : harmonicFloor 100000000 2880 = 854292124 :=
  harmonic_extend 2848 32 853175003 1117121 harm_2848 (by decide +kernel)

private def harm_2912 : harmonicFloor 100000000 2912 = 855396906 :=
  harmonic_extend 2880 32 854292124 1104782 harm_2880 (by decide +kernel)

private def harm_2944 : harmonicFloor 100000000 2944 = 856489612 :=
  harmonic_extend 2912 32 855396906 1092706 harm_2912 (by decide +kernel)

private def harm_2976 : harmonicFloor 100000000 2976 = 857570505 :=
  harmonic_extend 2944 32 856489612 1080893 harm_2944 (by decide +kernel)

private def harm_3008 : harmonicFloor 100000000 3008 = 858639839 :=
  harmonic_extend 2976 32 857570505 1069334 harm_2976 (by decide +kernel)

private def harm_3040 : harmonicFloor 100000000 3040 = 859697858 :=
  harmonic_extend 3008 32 858639839 1058019 harm_3008 (by decide +kernel)

private def harm_3072 : harmonicFloor 100000000 3072 = 860744801 :=
  harmonic_extend 3040 32 859697858 1046943 harm_3040 (by decide +kernel)

private def harm_3104 : harmonicFloor 100000000 3104 = 861780894 :=
  harmonic_extend 3072 32 860744801 1036093 harm_3072 (by decide +kernel)

private def harm_3136 : harmonicFloor 100000000 3136 = 862806366 :=
  harmonic_extend 3104 32 861780894 1025472 harm_3104 (by decide +kernel)

private def harm_3168 : harmonicFloor 100000000 3168 = 863821424 :=
  harmonic_extend 3136 32 862806366 1015058 harm_3136 (by decide +kernel)

private def harm_3200 : harmonicFloor 100000000 3200 = 864826283 :=
  harmonic_extend 3168 32 863821424 1004859 harm_3168 (by decide +kernel)

private def harm_3232 : harmonicFloor 100000000 3232 = 865821144 :=
  harmonic_extend 3200 32 864826283 994861 harm_3200 (by decide +kernel)

private def harm_3264 : harmonicFloor 100000000 3264 = 866806207 :=
  harmonic_extend 3232 32 865821144 985063 harm_3232 (by decide +kernel)

private def harm_3296 : harmonicFloor 100000000 3296 = 867781661 :=
  harmonic_extend 3264 32 866806207 975454 harm_3264 (by decide +kernel)

private def harm_3328 : harmonicFloor 100000000 3328 = 868747693 :=
  harmonic_extend 3296 32 867781661 966032 harm_3296 (by decide +kernel)

private def harm_3360 : harmonicFloor 100000000 3360 = 869704485 :=
  harmonic_extend 3328 32 868747693 956792 harm_3328 (by decide +kernel)

private def harm_3392 : harmonicFloor 100000000 3392 = 870652204 :=
  harmonic_extend 3360 32 869704485 947719 harm_3360 (by decide +kernel)

private def harm_3424 : harmonicFloor 100000000 3424 = 871591025 :=
  harmonic_extend 3392 32 870652204 938821 harm_3392 (by decide +kernel)

private def harm_3444 : harmonicFloor 100000000 3444 = 872173346 :=
  harmonic_extend 3424 20 871591025 582321 harm_3424 (by decide +kernel)

private theorem harmonic_3444 : (872173346:ℕ) = harmonicFloor 100000000 3444 := harm_3444.symm


/-- A single certified normalization constant usable at every audit point. -/
theorem audit_norm_lower : (17217/10000:ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
  have h := harmonicFloor_le 100000000 3444
  rw [← harmonic_3444] at h
  norm_num only [Nat.cast_ofNat] at h
  have hlog : Real.log 3445 - Real.log Real.pi ≤ 7 := by
    rw [← Real.log_div (by norm_num) Real.pi_ne_zero, Real.log_le_iff_le_exp (by positivity),
      div_le_iff₀ Real.pi_pos]
    rw [show (7:ℝ) = (7:ℕ)*1 by norm_num, Real.exp_nat_mul]
    calc
      (3445:ℝ) ≤ (2.7182818283:ℝ)^7*3.141592 := by norm_num
      _ ≤ _ := by gcongr
                  · exact Real.exp_one_gt_d9.le
                  · exact Real.pi_gt_d6.le
  have hγ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 3444).le
  unfold Real.eulerMascheroniSeq at hγ
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, reduceCtorEq, OfNat.ofNat] at hγ
  linarith only [hγ,hlog,h]

private theorem log_origin_cutoff : Real.log 30000 ≤ 11 := by
  rw [Real.log_le_iff_le_exp (by norm_num), show (11:ℝ) = (11:ℕ)*1 by norm_num, Real.exp_nat_mul]
  exact (by norm_num : (30000:ℝ) ≤ 2.7182818283^11).trans (by gcongr; exact Real.exp_one_gt_d9.le)

/-- At the origin only the Euler sum requires an enclosure. -/
theorem audit_origin_upper (j : ℕ) (hj : 0 < j) (eulerLower U : ℚ)
    (he : (eulerLower:ℝ) ≤ gridEulerSum j 30000 0)
    (hU : -(17217/10000:ℚ) + harmonic (1+2*j) - eulerLower + 201/250000 ≤ U) :
    (logDeriv (completedGaussian j) 2).re ≤ (U:ℝ) :=
  audit_completed_zero_upper j 30000 hj (by decide) (17217/10000) eulerLower (201/250000) U
    (by push_cast; exact audit_norm_lower) he (by push_cast; linarith only [log_origin_cutoff]) hU

end
end A263979Hecke
end

/- GaussianUniformEulerBound -/

/- GaussianIntervalArithmetic -/
section

namespace A263979IntervalArithmetic

open Finset

/-- A rational enclosure of log x on the dyadic unit interval. -/
def logSeries (n : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ k ∈ range n, ((x-1)/(x+1))^(2*k+1) / (2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

theorem logSeries_enclosure (n : ℕ) (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logSeries n x:ℝ) ∧
    Real.log (x:ℝ) - (logSeries n x:ℝ) ≤ (logError n:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ 2 := by exact_mod_cast hx'
  let u : ℝ := ((x:ℝ)-1)/((x:ℝ)+1)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h₁ : u < 1 := by linarith
  have hs : (1+u)/(1-u) = (x:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hu₀ h₁ n
  have hhigh := Real.log_div_le_sum_range_add hu₀ h₁ n
  rw [hs] at hlow hhigh
  have he : u^(2*n+1)/(1-u^2) ≤ (logError n:ℝ)/2 := by
    have hsq : u^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hu₀ hu 2
    have hpos : 0 < 1-u^2 := by nlinarith only [hsq]
    simp only [logError]
    push_cast
    have hh : u^(2*n+1)/(1-u^2) ≤ (1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu₀ hu _) (by norm_num) (by linarith)
    exact hh.trans_eq (by ring)
  have hcast : (logSeries n x:ℝ) = 2 * ∑ k ∈ range n, u^(2*k+1)/(2*k+1) := by
    unfold logSeries u
    push_cast
    rfl
  rw [hcast]
  constructor <;> linarith only [hlow,hhigh,he]

/-- Range reduction for rational logarithms, with an explicit accumulated error. -/
def logDyadic (n k : ℕ) (x : ℚ) : ℚ :=
  k * logSeries n 2 + logSeries n (x/2^k)

theorem logDyadic_enclosure (n k : ℕ) (x : ℚ)
    (hx : 1 ≤ x/2^k) (hx' : x/2^k ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logDyadic n k x:ℝ) ∧
    Real.log (x:ℝ) - (logDyadic n k x:ℝ) ≤ ((k:ℝ)+1)*(logError n:ℝ) := by
  have hl₁ := logSeries_enclosure n 2 (by norm_num) (by norm_num)
  have hl₂ := logSeries_enclosure n (x/2^k) hx hx'
  have hpow : (2:ℝ)^k ≠ 0 := by positivity
  have hunit : (1:ℝ) ≤ (x:ℝ)/2^k := by exact_mod_cast hx
  have hlog : Real.log (x:ℝ) = (k:ℝ)*Real.log 2 + Real.log ((x/2^k:ℚ):ℝ) := by
    rw [show (x:ℝ) = (2:ℝ)^k * ((x/2^k:ℚ):ℝ) by push_cast; field_simp]
    rw [Real.log_mul hpow (by push_cast; linarith),Real.log_pow]
  rw [hlog,logDyadic]
  push_cast at hl₁ hl₂ ⊢
  constructor
  · nlinarith only [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hl₁.1, hl₂.1]
  · have hh := mul_le_mul_of_nonneg_left hl₁.2 (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hh,hl₂.2]

end A263979IntervalArithmetic
end

/- GaussianEulerOrigin -/
section

namespace A263979Hecke

open Complex A263979Uniform
open scoped ComplexConjugate

private def coordinate (a b : ℕ) : ℂ := ⟨(a:ℝ),(b:ℝ)⟩

private noncomputable def direction (p a b : ℕ) : ℂ :=
  (coordinate a b)^4/(p:ℂ)^2

private theorem direction_swap (p a b : ℕ) : direction p b a = conj (direction p a b) := by
  have h : coordinate b a = I*conj (coordinate a b) := by
    apply Complex.ext <;> simp [coordinate]
  rw [direction,direction,h,mul_pow,Complex.I_pow_four,one_mul,map_div₀,map_pow,map_pow]
  simp

private theorem direction_chosen (p : Nat.Primes) {a b : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a^2+b^2=p.val) :
    splitDirection p = direction p a b ∨ splitDirection p = conj (direction p a b) := by
  let h : ∃ v : ℕ×ℕ, 0<v.1 ∧ 0<v.2 ∧ vectorNorm v=p.val := ⟨(a,b),ha,hb,hab⟩
  have hp := Classical.choose_spec h
  have he := prime_representation_unique p.2 hab hp.2.2
  have hs : splitDirection p =
      direction p (Classical.choose h).1 (Classical.choose h).2 := by
    unfold splitDirection splitElement primePoint direction
    rw [dif_pos h]
    congr 2
    apply Complex.ext <;> simp [coordinate]
  rw [hs]
  rcases he with h₁ | h₂
  · left
    simpa only [Prod.eta] using congrArg (fun v : ℕ × ℕ => direction p v.1 v.2) h₁
  · right
    have hh := congrArg (fun v : ℕ × ℕ => direction p v.1 v.2) h₂
    exact hh.trans (direction_swap p a b)

private theorem direction_norm (p : Nat.Primes) {a b : ℕ} (hab : a^2+b^2=p.val) :
    ‖direction p a b‖ = 1 := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.2.pos
  have h : ‖coordinate a b‖^2 = (p.val:ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (a:ℝ)*a+(b:ℝ)*b = _
    exact_mod_cast (by simpa [pow_two] using hab)
  unfold direction
  rw [norm_div,norm_pow,norm_pow,show ‖(p.val:ℂ)‖ = (p.val:ℝ) by simp,
    show (4:ℕ)=2*2 by decide,pow_mul,h]
  exact div_self (by positivity)

private theorem fraction_re (z : ℂ) :
    (localFraction z).re = (z.re-Complex.normSq z)/(1-2*z.re+Complex.normSq z) := by
  rw [localFraction,Complex.div_re,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
  ring

/-- Rational Cartesian powering keeps both coordinates exact. -/
def rationalPower (x y : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | k+1 =>
    let z := rationalPower x y k
    (z.1*x-z.2*y,z.1*y+z.2*x)

theorem rationalPower_cast (x y : ℚ) (k : ℕ) :
    (⟨(rationalPower x y k).1,(rationalPower x y k).2⟩:ℂ) =
      (⟨(x:ℝ),(y:ℝ)⟩:ℂ)^k := by
  induction k with
  | zero => apply Complex.ext <;> simp [rationalPower]
  | succ k ih =>
    rw [pow_succ,←ih]
    apply Complex.ext <;> simp [rationalPower,Complex.mul_re,Complex.mul_im]

/-- Exact real coefficient multiplying log p in the central Euler sum. -/
def originFactor (j p a b : ℕ) : ℚ :=
  let w := 1/(p:ℚ)^2
  if p=2 then
    let z := (-1:ℚ)^j*w
    z/(1-z)
  else if p%4=1 then
    let c := (rationalPower a b (4*j)).1/(p:ℚ)^(2*j)
    2*w*(c-w)/(1-2*w*c+w^2)
  else 2/((p:ℚ)^4-1)

private theorem phase_at_two (p : Nat.Primes) :
    (p.val:ℂ)^(-(2:ℂ)) = ((1/(p.val:ℝ)^2:ℝ):ℂ) := by
  rw [Complex.cpow_neg]
  norm_num [one_div]

private theorem split_centred_fraction (p : Nat.Primes) {a b : ℕ}
    (hab : a^2+b^2=p.val) (j : ℕ) :
    let w : ℝ := 1/(p.val:ℝ)^2
    let u : ℂ := direction p a b ^ j
    let c : ℝ := (u.re)
    (localFraction (u*(w:ℂ)) + localFraction (conj u*(w:ℂ))).re =
      2*w*(c-w)/(1-2*w*c+w^2) := by
  dsimp only
  let w : ℝ := 1/(p.val:ℝ)^2
  let u : ℂ := direction p a b ^ j
  have hn : ‖u‖ = 1 := by dsimp [u]; rw [norm_pow,direction_norm p hab,one_pow]
  have huw : Complex.normSq (u*(w:ℂ)) = w^2 := by
    rw [Complex.normSq_mul,←Complex.sq_norm,hn,one_pow,one_mul,←Complex.sq_norm,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have huv : Complex.normSq (conj u*(w:ℂ)) = w^2 := by
    rw [Complex.normSq_mul,Complex.normSq_conj,←Complex.normSq_mul]
    exact huw
  change (localFraction (u*(w:ℂ)) + localFraction (conj u*(w:ℂ))).re = _
  rw [Complex.add_re,fraction_re,fraction_re,huw,huv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.conj_re]
  ring

/-- Verified split-prime Euler row at t=0 for either positive Cartesian
representation. Every operation after the single scalar log is rational. -/
theorem origin_row_split (p : Nat.Primes) {a b : ℕ} (hm : p.val%4=1)
    (ha : 0<a) (hb : 0<b) (hab : a^2+b^2=p.val) (j : ℕ) :
    (rationalEulerRow j 2 p).re = Real.log p.val*(originFactor j p a b:ℝ) := by
  have hp2 : p.val ≠ 2 := by omega
  rw [rationalEulerRow,if_neg hp2,if_pos hm,phase_at_two,←Complex.natCast_log]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  let v : ℂ := direction p a b
  let w : ℂ := ((1/(p.val:ℝ)^2:ℝ):ℂ)
  have hsum : (localFraction (splitDirection p ^ j*w) +
      localFraction (conj (splitDirection p ^ j)*w)).re =
        (localFraction (v^j*w) + localFraction (conj (v^j)*w)).re := by
    rcases direction_chosen p ha hb hab with h | h
    · rw [h]
    · rw [h,←map_pow,Complex.conj_conj,add_comm]
  rw [hsum,split_centred_fraction p hab j,originFactor,if_neg hp2,if_pos hm]
  push_cast
  have hdir : (direction p a b ^ j).re =
      ((rationalPower a b (4*j)).1:ℝ)/(p.val:ℝ)^(2*j) := by
    have hh := congrArg Complex.re (rationalPower_cast (a:ℚ) (b:ℚ) (4*j))
    push_cast at hh
    change ((rationalPower a b (4*j)).1:ℝ) = ((coordinate a b)^(4*j)).re at hh
    unfold direction
    rw [div_pow,←pow_mul,←pow_mul,←Complex.ofReal_natCast,←Complex.ofReal_pow,
      Complex.div_ofReal_re,hh]
  rw [hdir]

private theorem localFraction_real (z : ℝ) :
    localFraction (z:ℂ) = ((z/(1-z):ℝ):ℂ) := by
  unfold localFraction
  push_cast
  rfl

theorem origin_row_ramified (p : Nat.Primes) (h : p.val=2) (j a b : ℕ) :
    (rationalEulerRow j 2 p).re = Real.log p.val*(originFactor j p a b:ℝ) := by
  rw [rationalEulerRow,if_pos h,phase_at_two,←Complex.natCast_log,originFactor,if_pos h]
  have he : ((-1:ℂ)^j)*((1/(p.val:ℝ)^2:ℝ):ℂ) =
      (((-1:ℝ)^j)* (1/(p.val:ℝ)^2):ℝ) := by push_cast; rfl
  rw [he,localFraction_real,←Complex.ofReal_mul,Complex.ofReal_re]
  push_cast
  rfl

theorem origin_row_inert (p : Nat.Primes) (h2 : p.val≠2) (h1 : p.val%4≠1) (j a b : ℕ) :
    (rationalEulerRow j 2 p).re = Real.log p.val*(originFactor j p a b:ℝ) := by
  rw [rationalEulerRow,if_neg h2,if_neg h1,phase_at_two,←Complex.natCast_log,
    originFactor,if_neg h2,if_neg h1,←Complex.ofReal_pow,localFraction_real,
    ←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  push_cast
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.2.pos
  have hp2 : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.2.two_le
  have hp4 : (1:ℝ)<(p.val:ℝ)^4 :=
    one_lt_pow₀ (by linarith) (by decide)
  congr 1
  field_simp [hp.ne',show (p.val:ℝ)^4-1 ≠ 0 by linarith]

/-- A single row formula parametrized by the independently verifiable
Cartesian certificate, which is required only at split primes. -/
theorem origin_row (p : Nat.Primes) (j a b : ℕ)
    (h : p.val%4=1 → 0<a ∧ 0<b ∧ a^2+b^2=p.val) :
    (rationalEulerRow j 2 p).re = Real.log p.val*(originFactor j p a b:ℝ) := by
  by_cases h2 : p.val=2
  · exact origin_row_ramified p h2 j a b
  by_cases h1 : p.val%4=1
  · exact origin_row_split p h1 (h h1).1 (h h1).2.1 (h h1).2.2 j
  exact origin_row_inert p h2 h1 j a b

/-- Choose the log endpoint according to the sign of its exact coefficient. -/
def originRowLower (n k j p a b : ℕ) : ℚ :=
  let c := originFactor j p a b
  let l := A263979IntervalArithmetic.logDyadic n k p
  if 0≤c then l*c else (l+(k+1)*A263979IntervalArithmetic.logError n)*c

theorem originRowLower_sound (n k j : ℕ) (p : Nat.Primes) (a b : ℕ)
    (h : p.val%4=1 → 0<a ∧ 0<b ∧ a^2+b^2=p.val)
    (hlo : (1:ℚ) ≤ (p.val:ℚ)/2^k) (hhi : (p.val:ℚ)/2^k ≤ 2) :
    (originRowLower n k j p a b:ℝ) ≤ (rationalEulerRow j 2 p).re := by
  rw [origin_row p j a b h]
  have ⟨hl,hu⟩ := A263979IntervalArithmetic.logDyadic_enclosure n k (p.val:ℚ) hlo hhi
  push_cast at hl hu
  dsimp only [originRowLower]
  split_ifs with hc
  · push_cast
    apply mul_le_mul_of_nonneg_right (by linarith only [hl])
    exact_mod_cast hc
  · push_cast
    apply mul_le_mul_of_nonpos_right (by linarith only [hu])
    exact_mod_cast (le_of_lt (lt_of_not_ge hc))

end A263979Hecke
end

/- GaussianOriginEval -/
section

namespace A263979Hecke.OriginInteger

def gaussianPower (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let z := gaussianPower a b n
    (z.1*a-z.2*b,z.1*b+z.2*a)

def factorParts (j p a b : ℕ) : ℤ × ℤ :=
  let q : ℤ := p
  if p=2 then
    let e := (-1:ℤ)^j
    (e,q^2-e)
  else if p%4=1 then
    let c := (gaussianPower a b (4*j)).1
    let d := q^(2*j)
    (2*(q^2*c-d),d*(q^4+1)-2*q^2*c)
  else (2,q^4-1)

def seriesNum (u v : ℤ) : ℤ :=
  2*(105*u*v^6 + 35*u^3*v^4 + 21*u^5*v^2 + 15*u^7)

def logParts (k p : ℕ) : ℤ × ℤ :=
  let v := (p:ℤ)+2^k
  let d := 105*v^7
  (53056*k*d + 76545*seriesNum ((p:ℤ)-2^k) v, 76545*d)

def rowParts (k j p a b : ℕ) : ℤ × ℤ :=
  let c := factorParts j p a b
  let l := logParts k p
  let r := if 0 ≤ c.1 then 0 else ((k:ℤ)+1)*l.2
  (c.1*(8748*l.1+r), c.2*(8748*l.2))

def fixedRow (k j p a b : ℕ) : ℤ :=
  let r := rowParts k j p a b
  (1000000000*r.1)/r.2

def primeB (p : ℕ) : Bool :=
  decide (2≤p) && (List.range (p.sqrt+1)).all (fun d => decide (d<2 ∨ p%d≠0))

def checkedSlot (j p code : ℕ) : Option ℤ :=
  if primeB p then
    let a := code%256
    let b := code/256
    let k := p.log2
    if (p%4=1 → 0<a ∧ 0<b ∧ a^2+b^2=p) ∧ 2^k≤p ∧ p≤2*2^k ∧ 0<(factorParts j p a b).2 then
      some (fixedRow k j p a b)
    else none
  else some 0

def checkedBlock (j start word : ℕ) : ℕ → Option ℤ
  | 0 => some 0
  | i+1 => do
      let acc ← checkedBlock j start word i
      let x ← checkedSlot j (start+i) ((word >>> (16*i)) % 65536)
      return acc+x

/-- A binary verification tree records certified contiguous intervals. -/
inductive Certificate (j : ℕ) : ℕ → ℕ → ℤ → Prop
  | leaf (start word len : ℕ) (v : ℤ) (h : checkedBlock j start word len = some v) :
      Certificate j start len v
  | join {start m n : ℕ} {v w : ℤ}
      (l : Certificate j start m v) (r : Certificate j (start+m) n w) :
      Certificate j start (m+n) (v+w)

end A263979Hecke.OriginInteger
end

/- GaussianOriginInteger -/
section

namespace A263979Hecke.OriginInteger

open A263979IntervalArithmetic

private theorem gaussianPower_cast (a b : ℤ) (n : ℕ) :
    rationalPower a b n = (((gaussianPower a b n).1:ℚ),((gaussianPower a b n).2:ℚ)) := by
  induction n with
  | zero => simp [gaussianPower,rationalPower]
  | succ n ih => simp [gaussianPower,rationalPower,ih]

private theorem div_rescale {x y k n d : ℚ} (hk : k ≠ 0) (hx : x*k=n) (hy : y*k=d) :
    x/y = n/d := by rw [←hx,←hy,mul_div_mul_right _ _ hk]

private theorem factorParts_cast (j p a b : ℕ) (hp : 0<p) :
    originFactor j p a b = ((factorParts j p a b).1:ℚ)/(factorParts j p a b).2 := by
  have hq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold originFactor factorParts
  split_ifs with h₂ h₁
  · push_cast
    apply div_rescale (k := (p:ℚ)^2) (by positivity)
    · field_simp
    · field_simp
  · rw [show rationalPower (a:ℚ) (b:ℚ) (4*j) = _ from gaussianPower_cast (a:ℤ) (b:ℤ) (4*j)]
    push_cast
    apply div_rescale (k := (p:ℚ)^4*(p:ℚ)^(2*j)) (by positivity)
    · field_simp
    · field_simp; ring
  · push_cast
    rfl

/-- Common integer numerator of the four terms of 2 atanh(u/v). -/

private theorem seriesNum_cast (p k : ℕ) :
    logSeries 4 ((p:ℚ)/2^k) =
      ((seriesNum ((p:ℤ)-2^k) ((p:ℤ)+2^k):ℤ):ℚ)/(105*((p:ℚ)+2^k)^7) := by
  have hn : (p:ℚ)+2^k ≠ 0 := by positivity
  unfold logSeries seriesNum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul,
    Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_succ]
  push_cast
  field_simp [hn]
  ring

private theorem logParts_cast (k p : ℕ) :
    logDyadic 4 k (p:ℚ) = ((logParts k p).1:ℚ)/(logParts k p).2 := by
  have h2 : logSeries 4 2 = (53056/76545:ℚ) := by decide +kernel
  rw [logDyadic,h2,seriesNum_cast]
  unfold logParts
  push_cast
  have hn : (p:ℚ)+2^k ≠ 0 := by positivity
  field_simp [hn]

theorem rowParts_cast (k j p a b : ℕ) (hp : 0<p)
    (hd : 0 < (factorParts j p a b).2) :
    originRowLower 4 k j p a b = ((rowParts k j p a b).1:ℚ)/(rowParts k j p a b).2 := by
  have he : logError 4 = (1/8748:ℚ) := by decide +kernel
  have hc : 0 < ((factorParts j p a b).2:ℚ) := by exact_mod_cast hd
  have hl : 0 < ((logParts k p).2:ℚ) := by unfold logParts; push_cast; positivity
  rw [originRowLower, factorParts_cast j p a b hp, logParts_cast, he]
  dsimp only [rowParts]
  by_cases h : 0 ≤ (factorParts j p a b).1
  · have h' : (0:ℚ) ≤ (factorParts j p a b).1 := by exact_mod_cast h
    rw [if_pos (div_nonneg h' hc.le),if_pos h]
    push_cast
    field_simp; ring
  · have h' : ((factorParts j p a b).1:ℚ) < 0 := by exact_mod_cast lt_of_not_ge h
    rw [if_neg (not_le.mpr (div_neg_of_neg_of_pos h' hc)),if_neg h]
    push_cast
    field_simp

theorem fixedRow_le (k j p a b : ℕ) (hp : 0<p) (hd : 0 < (factorParts j p a b).2) :
    (fixedRow k j p a b:ℚ)/1000000000 ≤ originRowLower 4 k j p a b := by
  rw [rowParts_cast k j p a b hp hd]
  have hdl : 0 < (logParts k p).2 := by unfold logParts; dsimp; positivity
  have hdr : 0 < (rowParts k j p a b).2 := by unfold rowParts; dsimp only; positivity
  have hq : (0:ℚ) < (rowParts k j p a b).2 := by exact_mod_cast hdr
  have hmul := Int.ediv_mul_le (1000000000*(rowParts k j p a b).1) hdr.ne'
  change fixedRow k j p a b * (rowParts k j p a b).2 ≤ 1000000000*(rowParts k j p a b).1 at hmul
  have hc : (fixedRow k j p a b:ℚ) * (rowParts k j p a b).2 ≤ 1000000000*(rowParts k j p a b).1 := by
    exact_mod_cast hmul
  rw [div_le_div_iff₀ (by norm_num) hq]
  linarith only [hc]

end A263979Hecke.OriginInteger
end

/- GaussianOriginBlocks -/
section

namespace A263979Hecke.OriginInteger

open Finset

theorem primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  rw [primeB,Bool.and_eq_true,List.all_eq_true,Nat.prime_def_le_sqrt]
  simp only [decide_eq_true_eq,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨h,hd⟩
    exact ⟨h,fun d h₂ hs => fun hc => (hd d hs).elim (by omega)
      (fun hm => hm (Nat.mod_eq_zero_of_dvd hc))⟩
  · rintro ⟨h,hd⟩
    exact ⟨h,fun d hs => if h' : d<2 then Or.inl (by omega) else
      Or.inr (fun he => hd d (by omega) hs (Nat.dvd_of_mod_eq_zero he))⟩

noncomputable def exactRow (j p : ℕ) : ℝ :=
  if h : p.Prime then (rationalEulerRow j 2 ⟨p,h⟩).re else 0

theorem checkedSlot_sound (j p code : ℕ) (x : ℤ) (hx : checkedSlot j p code = some x) :
    (x:ℝ)/1000000000 ≤ exactRow j p := by
  by_cases hp : p.Prime
  · rw [checkedSlot,if_pos ((primeB_iff p).2 hp)] at hx
    dsimp only at hx
    split at hx
    next hh =>
      have eq := Option.some.inj hx
      rw [←eq,exactRow,dif_pos hp]
      have hk : (0:ℚ) < 2^p.log2 := by positivity
      have hlow : (1:ℚ) ≤ (p:ℚ)/2^p.log2 := by
        rw [le_div_iff₀ hk,one_mul]; exact_mod_cast hh.2.1
      have hhi : (p:ℚ)/2^p.log2 ≤ 2 := by
        rw [div_le_iff₀ hk]; exact_mod_cast hh.2.2.1
      apply LE.le.trans _ (originRowLower_sound 4 p.log2 j ⟨p,hp⟩ (code%256) (code/256)
        hh.1 hlow hhi)
      exact_mod_cast fixedRow_le p.log2 j p (code%256) (code/256) hp.pos hh.2.2.2
    next => contradiction
  · have hb : primeB p = false := Bool.eq_false_iff.mpr (fun h => hp ((primeB_iff p).1 h))
    simp [checkedSlot,hb] at hx
    simp [exactRow,hp,←hx]

theorem checkedBlock_sound (j start word len : ℕ) (x : ℤ) (hx : checkedBlock j start word len = some x) :
    (x:ℝ)/1000000000 ≤ ∑ i ∈ range len, exactRow j (start+i) := by
  induction len generalizing x with
  | zero =>
    simp [checkedBlock] at hx
    simp [←hx]
  | succ n ih =>
    rw [checkedBlock] at hx
    cases hs : checkedBlock j start word n with
    | none => simp [hs] at hx
    | some s =>
      cases ht : checkedSlot j (start+n) ((word >>> (16*n)) % 65536) with
      | none => simp [hs,ht] at hx
      | some t =>
        simp [hs,ht] at hx
        rw [←hx, Int.cast_add, add_div, Finset.sum_range_succ]
        exact add_le_add (ih s hs) (checkedSlot_sound _ _ _ _ ht)

noncomputable def BlockBound (j start len : ℕ) (v : ℤ) : Prop :=
  (v:ℝ)/1000000000 ≤ ∑ i ∈ range len, exactRow j (start+i)

theorem append_bound {j start m n : ℕ} {v w : ℤ}
    (h : BlockBound j start m v) (h' : BlockBound j (start+m) n w) :
    BlockBound j start (m+n) (v+w) := by
  unfold BlockBound at *
  rw [Int.cast_add, add_div, Finset.sum_range_add]
  simpa only [Nat.add_assoc] using add_le_add h h'

theorem certificate_sound {j start len : ℕ} {v : ℤ} (h : Certificate j start len v) :
    BlockBound j start len v := by
  induction h with
  | leaf start word len v h => exact checkedBlock_sound j start word len v h
  | join _ _ ih₁ ih₂ => exact append_bound ih₁ ih₂

theorem exactRow_sum (j B : ℕ) :
    (∑ i ∈ range (B+1), exactRow j i) = gridEulerSum j B 0 := by
  classical
  unfold gridEulerSum
  rw [Complex.re_sum]
  change (∑ i ∈ range (B+1), exactRow j i) = ∑ p ∈ primesThrough B, (rationalEulerRow j 2 p).re
  let f (p : ℕ) := exactRow j p
  calc
    _ = ∑ p ∈ (range (B+1)).filter Nat.Prime, f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p.Prime <;> simp [f,exactRow,h]
    _ = ∑ p ∈ primesThrough B, f p.val := by
      change _ = ∑ p ∈ (range (B+1)).subtype Nat.Prime, f p.val
      rw [Finset.sum_subtype_eq_sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp [f,exactRow,p.2]
      rfl
end A263979Hecke.OriginInteger
end

/- GaussianOriginData0 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_0_2 : Certificate 2 0 64 (142290933) :=
  Certificate.leaf 0 984188773437761033523990512252725833702548686843651730918878160417073829820721884297585424279928938719208666014473583535308459479590329721099063376729776654201321074374200008228608103110100439117086407015508681367491334952176011494992407410670144360652022849474437423375742207769677467512194727936 64 (142290933) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_64_2 : Certificate 2 64 64 (-2050322) :=
  Certificate.leaf 64 209087671807374580904549449848660849579644634942141880874321424281493834439889380760619012737864105379511244325988461536993953239058975085487595648271224647400150861860172249799478826115197891007215103405891232573332435016546548693824700416 64 (-2050322) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_128_2 : Certificate 2 128 64 (-276598) :=
  Certificate.leaf 128 4821702683299818722698976029940820219195844720993298264136147548648045064031576581082477624173365736439383761116499856471636158089818049584601680080419719213471880332445658961275366271420410290630902251455633933254966212259141451494798653199225609871979184128 64 (-276598) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_192_2 : Certificate 2 192 64 (45876) :=
  Certificate.leaf 192 391110953979342038414962009941597213322293421781612587677702765022492472220459795221173717170247710941159992501634978508139147425676747927980719907987331941711243948876982485348462007457694630975177682810451618913922302104977253415134887936 64 (45876) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_256_2 : Certificate 2 256 64 (353773) :=
  Certificate.leaf 256 2296014692088741671445129685788552324737718710086875055709426403419173449053810891588434460435106228637501017850949811998839027062539893624857652410636590887700118254109374855341234993363372798373559155815878831509550472178080569885649645913416639899242938023595846517779172111234526438677547122688 64 (353773) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_320_2 : Certificate 2 320 64 (-284437) :=
  Certificate.leaf 320 8661797541233422890329223191193805103738442631057739705442126422092386165371938583044324516612061161760297365325023884332195437970561141803467234697665864205871244405683471221155134872085105480151517453147963505068235864263284432783411576884871519980421644288 64 (-284437) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_384_2 : Certificate 2 384 64 (80854) :=
  Certificate.leaf 384 444018783341792054017402240214654068401179890725503894225667771944990389200330287262201485485579214913232209654140698908845181851860639961963541437723657450510989559058292531699307478974140294697222857714291771564497191255252319131196719104 64 (80854) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_448_2 : Certificate 2 448 64 (-104017) :=
  Certificate.leaf 448 3600176583951108985058231354684370879015111281623895731663954817797940299028912140425538576474235983052999479315428190620887242540983899988987747656618110309230039033096086386729395243450199730799557431030078111856129849131365230844298319990533209535563452934772990120979077764617668987261106454528 64 (-104017) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_512_2 : Certificate 2 512 64 (-58029) :=
  Certificate.leaf 512 177716319244738213283532643760634576323296842517277033960782748878160605300599150900711443841248999400033118622434915997229108325915418122090231436306833379843777606484793892751706245220036243852839850746070541719062719325062898881774698715280786093435998474047084155490185248768 64 (-58029) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_576_2 : Certificate 2 576 64 (60473) :=
  Certificate.leaf 576 1459140048584462347017441807081834422960703358572222265107345701400842572633284907074493206691784859346538568660331915429804922937900152475264179810532771024905752406798579325089176812956936674427863040 64 (60473) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_640_2 : Certificate 2 640 64 (-6286) :=
  Certificate.leaf 640 4254173536579445972941791565292282140344093710643386458863509498199765891756534285501953602606862849585955212297333295366045967117779018010827501589850065193116388356333274850786809073314543050228590300296909012230326694724255631432992775915478117086013156902390172011618285976213394123688251752448 64 (-6286) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_704_2 : Certificate 2 704 64 (24198) :=
  Certificate.leaf 704 177924053107093255041551725317496141075435199097573952766361631147333686679813247146716923140659438866449565974663628875563864243387035755189981326022605655209769238875423740512842374756362204968146494964570043631916271949331791400901665483301001112579899805225322075344317972480 64 (24198) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_768_2 : Certificate 2 768 64 (-56876) :=
  Certificate.leaf 768 4420866119231785771611331814285118897394085543149944209548560995252870922342543570784569920805872939770493927338177176637792106268433346888892365791401666187645245986149505570318417559175466621885586621432503177993675635394596685236535839792460993009638975191610304705292452610013094459872799096832 64 (-56876) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_832_2 : Certificate 2 832 64 (15042) :=
  Certificate.leaf 832 652801217672075577166474599068564654461353300007158753055787074960409350691418913928362508258340554058183603518535956788069179045894862738625632356153711627448216151706665415668498093719464385206030812680265065676892287429983008432460922880 64 (15042) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_896_2 : Certificate 2 896 64 (-5140) :=
  Certificate.leaf 896 248622810928592462417503977176138104924526519796720510592713458524174356578193546052104749982835931311621391052541722672982141703150981655503117417829354622769441737314186646131911143752976031574671858812485393982150285010830575555478583928761982459063638264224563928101579390976 64 (-5140) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_960_2 : Certificate 2 960 64 (-800) :=
  Certificate.leaf 960 4912002502602089622863732011509224131731018002197472209133262295068167547679272059026551615258751800685587839763429032307451804308842499519057458144478778652068915277428793522039507752943506034714307705501297861771101136646508807748891297321582438196385807946642173515375810193011028103392485441536 64 (-800) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1024_2 : Certificate 2 1024 64 (-8355) :=
  Certificate.leaf 1024 42431912860043588289120106099766019829742011221278989526340019999797819472618339561130243909045012090492409142759382694604778430584954652197835215136847306778922786486735365684632839129431222352059885224861660557896318976 64 (-8355) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1088_2 : Certificate 2 1088 64 (24621) :=
  Certificate.leaf 1088 2072696478849896104304351744538340194003180585762620534867873997536617904622714845811458429047794009632905782672569472278005039138012376118485254166152399455067719770196641546307568180491139711779209216 64 (24621) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1152_2 : Certificate 2 1152 64 (6907) :=
  Certificate.leaf 1152 4428530146020399095688092285503180357475746252755028029689825640483358374361418670979839294389673447133510994381394013473302774156866111941945806110403957384153112654425876790995702619348649527445208725496974745295815587908186607957989792179063893714744908622374455872899002415630635092554820354048 64 (6907) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1216_2 : Certificate 2 1216 64 (-19110) :=
  Certificate.leaf 1216 5565999455230426610747292222117135393048908075102403991742303749708896524044166986661090774165862443197958215759084030736390335062032061212511885087621721014615293652533236903344814256905798847120950698027756587148380256649706796844202754051035836537954826596709668855227882431190942691642592722944 64 (-19110) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1280_2 : Certificate 2 1280 64 (18447) :=
  Certificate.leaf 1280 2757116882786337561712410189900178149005096390842054811311848437025945440539850452564116899965009654440804202851754021893411043105626770211115530970907360615199829714424223208854268590150252515181985792 64 (18447) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1344_2 : Certificate 2 1344 64 (-1498) :=
  Certificate.leaf 1344 141326665019817881270584703763762633108566592906031439012939699311732448340365655940080622118901243488056209956318205755795283304092640243602404074609617811888247158803884824890179584 64 (-1498) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1408_2 : Certificate 2 1408 64 (14741) :=
  Certificate.leaf 1408 53672812172245438403929254186510222145062548664507228306043328494579831373525044145671990478915225847939405063041480959187652482423446200061397230225048612062431573930062315898676873936909205966861300389154520969084731392 64 (14741) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1472_2 : Certificate 2 1472 64 (-7923) :=
  Certificate.leaf 1472 1362744691568807749425303632034017009893646508110353787724693153829580680095905207178287634814374672072704 64 (-7923) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1536_2 : Certificate 2 1536 64 (-4833) :=
  Certificate.leaf 1536 5572386144220937714144592614798853276460323919135797455875111900884695602098147671671602639655438877441444111588985446721171046863594913500783767660811249325533455838879431208836965318272661460213968172030766635851719564000206705745109220312458166788702382491361639416869680201930107287445184708608 64 (-4833) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1600_2 : Certificate 2 1600 64 (3247) :=
  Certificate.leaf 1600 319737036474801753296984992232507366519705112146318606785034135002240351607937700806409804717917215093684605198075807207951619728535346259709805940885070988102963211431910452780839735258029959656553375270550116683894043527659733856160980834300821099381646179410989362798154285056 64 (3247) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1664_2 : Certificate 2 1664 64 (-10074) :=
  Certificate.leaf 1664 354913303833588822203291083419104820161721397359167519020448558146067988149859722959932605015992395598531824650654527246457112026486533255752898906697160998310029371073334956214800366798064432292860780872031781785692622947667391423099624688407906327726096745284916768377285902336 64 (-10074) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1728_2 : Certificate 2 1728 64 (1815) :=
  Certificate.leaf 1728 6870161347092793924476032407723927185660023426721349367662745678064038455274762101005172492811983468537955742516029263972252437693520507798968611204937919864071967966848817000495637400958656832141193293521664460514043991857508341039910745082534219578698939247774408871936172493578448053368436817920 64 (1815) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1792_2 : Certificate 2 1792 64 (443) :=
  Certificate.leaf 1792 200349894863599118303556892961472879769728057344 64 (443) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1856_2 : Certificate 2 1856 64 (1795) :=
  Certificate.leaf 1856 381399371283856644755775492629485776890208068803881512977194775474157697729446420973589722840265506652371277571066684498612944120769167445288980218120196488707546823422258788411087616886514485333119005586586389125152627587174898418367901209483410872539329632099584685968076046336 64 (1795) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1920_2 : Certificate 2 1920 64 (-5373) :=
  Certificate.leaf 1920 18301449149418657985612189672227690913662741949175302246536549239831605091775032096048799211589202823663562560267516266332455441415467340179423543883546999147733522202459732618000344769125282973814462432850878829546400674644812430568567051188391540230490947584 64 (-5373) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_1984_2 : Certificate 2 1984 64 (4196) :=
  Certificate.leaf 1984 63551345375461097655952406406018988752996679242878664530092243501797943083406389523389050244251062177070599525179145879551058498033870681200710545412092795001846141975861027808540405331114224153110896343235916307395248128 64 (4196) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_0_2 : Certificate 2 0 2048 (140047690) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_0_2 leaf_64_2) (Certificate.join leaf_128_2 leaf_192_2)) (Certificate.join (Certificate.join leaf_256_2 leaf_320_2) (Certificate.join leaf_384_2 leaf_448_2))) (Certificate.join (Certificate.join (Certificate.join leaf_512_2 leaf_576_2) (Certificate.join leaf_640_2 leaf_704_2)) (Certificate.join (Certificate.join leaf_768_2 leaf_832_2) (Certificate.join leaf_896_2 leaf_960_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_1024_2 leaf_1088_2) (Certificate.join leaf_1152_2 leaf_1216_2)) (Certificate.join (Certificate.join leaf_1280_2 leaf_1344_2) (Certificate.join leaf_1408_2 leaf_1472_2))) (Certificate.join (Certificate.join (Certificate.join leaf_1536_2 leaf_1600_2) (Certificate.join leaf_1664_2 leaf_1728_2)) (Certificate.join (Certificate.join leaf_1792_2 leaf_1856_2) (Certificate.join leaf_1920_2 leaf_1984_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData1 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2048_2 : Certificate 2 2048 64 (-6364) :=
  Certificate.leaf 2048 3446919360672475806465748256064337241277080190304431323926760770320726543922508983344137011044471229715049870258384623772130880375312411909596879201823101155393415449585982063250599498231243241009709056 64 (-6364) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2112_2 : Certificate 2 2112 64 (4665) :=
  Certificate.leaf 2112 1147591168036680242269083379326554362399015604907319750270285189424741185154982253149869761660113028160592619448972196952115998705153838782060508036328091439932303263431134773293946614042223872072768671510693749581914218569435751571634782208 64 (4665) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2176_2 : Certificate 2 2176 64 (-299) :=
  Certificate.leaf 2176 7527990313115437574397972853940869177035855362160876173340967790914373302227097039423538470885246579947969922864517760297275015976572616990086175313271503526946825745854580963478552703105288694047284124320733328211158893892311793657832818544444720598377430326912982717652817384438435486743218094080 64 (-299) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2240_2 : Certificate 2 2240 64 (-4872) :=
  Certificate.leaf 2240 390643528158656002451179699105603556365419595468040144087109299046193589357924243361445740706670564991841074887649177327576545500982920494656289515911759857829455908410841047140575609699039144189061144077566882949046415226813395047363031629607328063296372099182880590212404084736 64 (-4872) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2304_2 : Certificate 2 2304 64 (-5430) :=
  Certificate.leaf 2304 19748523018170763954939130318037100173680583610831969053231214347401102325470080128607508917162334430920249404032288509486116709219326725074326317949294185327955151766924511891975083882473970844414436363404791461287467668758738789551862739578146120455463895040 64 (-5430) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2368_2 : Certificate 2 2368 64 (3501) :=
  Certificate.leaf 2368 1276706620846197684191192325896764264504584158758850335642276657440416553651972156272139453987674915164829780855200224448853303422267106754781008010396978537020028022422103387355750937471203548083233428482540681343561143310977948759063789568 64 (3501) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2432_2 : Certificate 2 2432 64 (-1612) :=
  Certificate.leaf 2432 65057118443287940192183398743048749393324617204400695171614452999441328889200622954870874607330291420165928345570701399521893174759880934645973841365897197441519176784888661592950583904721442169900785975183590722749071360 64 (-1612) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2496_2 : Certificate 2 2496 64 (1211) :=
  Certificate.leaf 2496 7534377002105948677795273246622587060471308398200895086435086096241769143436719033179494841001877941414685566140316562366726332907009927811668660936321800719905802395458099703532503979601153730387069183719191366582879381982903779073196186772064400627443200390177736254858253104888071152952577884160 64 (1211) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2560_2 : Certificate 2 2560 64 (-2949) :=
  Certificate.leaf 2560 8181987265743774562733700438274921304424244829464779050703887181377387947654268004556492364657538897408790434368115649882687602021946577229843685632050897465163390564838066696223157036096046256603830731372074260364559929523418830621671387093110313709932081998218989923372081570725500087701568749568 64 (-2949) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2624_2 : Certificate 2 2624 64 (-158) :=
  Certificate.leaf 2624 18802575897741371725962764448402933809155301902044731607609799024165010748579865812554288842344450979733105779826721413232019715948001507974824913229920217764333559491694000248621462098980463292414335228484284983395480478426063965019111011351341949789765894144 64 (-158) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2688_2 : Certificate 2 2688 64 (1917) :=
  Certificate.leaf 2688 7049627307726155929940173442080199709542957695583886776647109675838198541038965133343866550203556072475039721485971301720111784091496074095401417075431047643014434996441283998747822634796090649545680188576948847862446619316415299494147882152576247156674414520946639846123008232777881027128246468608 64 (1917) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2752_2 : Certificate 2 2752 64 (-3996) :=
  Certificate.leaf 2752 1278334554057349992435664677291601295578349680942256536216804189738196472159467809218415716903446129475044509397634455426808220859662773787752821242593836385563398351390058055903874253806794069994113190284321138940805732822080288454372425728 64 (-3996) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2816_2 : Certificate 2 2816 64 (-3718) :=
  Certificate.leaf 2816 70705146360704375186312148594970017511316802119136605600320041083847469641726667622500321607183914270514505784611194706045241796209599712133334082179632445615203407765506517151989410329725492916256972849438900047075868672 64 (-3718) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2880_2 : Certificate 2 2880 64 (2375) :=
  Certificate.leaf 2880 224090049764764561138414213732540245753565014754770251754491115546070709873230270039656801848143936145149818516609705745038135578840368405247567955415818625603337638685466848885997568 64 (2375) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_2944_2 : Certificate 2 2944 64 (-801) :=
  Certificate.leaf 2944 452721330692420977380766189326720771479335576223634228729951959858071991080172536626379491769516385167655723921036424944357577633828511159752330292912547319813798753751338408029849415471128328143754058273991223289535012495395509593413180459348454067062451748494116007817991159808 64 (-801) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3008_2 : Certificate 2 3008 64 (2888) :=
  Certificate.leaf 3008 26437720512635751859843431824735848037109361408684576704414676800029879119286550580620605779724931609892000807171813628006665549788867486984076282785227183502942909879573079295151975971441911767373463719863590450804713209184561498133111587509158757173404106752 64 (2888) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3072_2 : Certificate 2 3072 64 (2044) :=
  Certificate.leaf 3072 1045845342339660981495159859570675794934859783860553283397307544251422889053592341446894429716864100020120597367937678053790855830089968157423316849770431523705721519247817702056294471332413720777264390470324506169198587882779655215423422464 64 (2044) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3136_2 : Certificate 2 3136 64 (2095) :=
  Certificate.leaf 3136 63727846247880361249511725708656777994456138862369388125387433161146161695968640778862301501590637816759501950950271252376096042005939823663536692420382379510931809742687616606452765730675974856332115880881502643030130688 64 (2095) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3200_2 : Certificate 2 3200 64 (-1265) :=
  Certificate.leaf 3200 496726287201297320498624925400005826153230520770119995942728194712164694949625860969922038222968452417216749472560228051644652789021220578319371275445607336879548153516424010256409610961053594735049356349751105513825088234660851197373301796602672731891276080115298310168059576320 64 (-1265) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3264_2 : Certificate 2 3264 64 (184) :=
  Certificate.leaf 3264 1485489055176481207299283388435827084935203117459293504971293962249729915331043609747791925258861957589284913535594862849387210889793753698329306899581849742874000999737926323869245586418087387736504514221343483393239874117219921928759803904 64 (184) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3328_2 : Certificate 2 3328 64 (358) :=
  Certificate.leaf 3328 9486149157606141876010273250155572230975953142799312276459946941414370633577593359065033139281251202192209632653351738282574261864868104883689096988453651898941975947983939490707962649612049461621195278804319328116556251038907517378252274326280354988051013110331703943418271297290321004504100175872 64 (358) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3392_2 : Certificate 2 3392 64 (1046) :=
  Certificate.leaf 3392 382507285216416867398493794714103019524602282511372817299518908879778170499678673690215075381828522242763073262157005351770545479896246888991307403461522423371691357360040877668950378785123910977518072427373677699377514966924651807968250199645456763311944387245532007381117960192 64 (1046) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3456_2 : Certificate 2 3456 64 (2809) :=
  Certificate.leaf 3456 9650287064662277233320893342075721834649340334457524304673116426632406939564815050883428754749992141907188598981039553003655532161480704068406043479066816883531291429853089463097598390727783915625565510531218781292553134712600432509110078412379607969185214461925119896712258807077463678890510057472 64 (2809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3520_2 : Certificate 2 3520 64 (-597) :=
  Certificate.leaf 3520 9652841740258481674679813499148408988013906672070881690326239687102726570786407324887633500945822715604582957313000323274938228542767692278706279882347361446455196136221217420645934780538818450463835144585618300889033532722232807008289412884756242787279412200828682901252214568038007751415210967040 64 (-597) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3584_2 : Certificate 2 3584 64 (2500) :=
  Certificate.leaf 3584 22175327833081883304277307043110467454099609899446846071462345325465122978086555657349662874056663749818222549564306253977977296872500996995444699439977285603525687991055186847567442618446549098931023899428471138927178328639381320296229451992617738209335443456 64 (2500) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3648_2 : Certificate 2 3648 64 (-1083) :=
  Certificate.leaf 3648 8684619689296998399649073968599977862869739974705212303154797218952068234424887355379215969326793242741428988355695896865588516792929386623088490373144055311965927888322709292525824755044550605875573733207786115809067796016245778465050786318079428243012571001800543083249432025422389734683581612032 64 (-1083) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3712_2 : Certificate 2 3712 64 (-2454) :=
  Certificate.leaf 3712 532248777664009458953389310838152219330906400717329310724313217387781678904152909728450435795748249653930989450878707148066394856582216209792990577718215931207775587803479280164323693280935937623267994787538575532654519152249977168420165004170735551714836271161443427707191820288 64 (-2454) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3776_2 : Certificate 2 3776 64 (708) :=
  Certificate.leaf 3776 470863421338094623155278385962328119617540825683804337008907436746363803593752212417978881692177792311211747609408521648934850327185015587827148427089015983320335926973432818775847450066960777047899521939338259931248048577726906474099003216852859588780350672783206401201676484608 64 (708) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3840_2 : Certificate 2 3840 64 (-1140) :=
  Certificate.leaf 3840 1564545561743065172920621963286144731857167229721271459510705129442745160091271877852022159754272004107610080057796715683969951514661252298646206903419063932160877256644109587718321324606779897765458722911515041631693043338401236642248523776 64 (-1140) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3904_2 : Certificate 2 3904 64 (-223) :=
  Certificate.leaf 3904 34465289122825968946137553188724199486678583216891646225757240240805756423668499966802719377328219676569962849636295483850752 64 (-223) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_3968_2 : Certificate 2 3968 64 (163) :=
  Certificate.leaf 3968 24097252141255886563149923413160837210683036491594894045092193417075396723760313851322016894619002831524101233104701653471341327449328527904627098608625201881248484037171735478086529020340091181058824646514537193421775989453361667700317865448269495781845630976 64 (163) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4032_2 : Certificate 2 4032 64 (-2195) :=
  Certificate.leaf 4032 9500199873385266303484334114055351574481067999672777897552124874001128605296268953136399915744949928591111963779149173897869370650380994061938905714469373297062654326280002309313921895274152272423869329189533184319135239345134485378107453828493511895492836959821739282496886944960370780069108383744 64 (-2195) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_1_2 : Certificate 2 2048 2048 (-10692) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_2048_2 leaf_2112_2) (Certificate.join leaf_2176_2 leaf_2240_2)) (Certificate.join (Certificate.join leaf_2304_2 leaf_2368_2) (Certificate.join leaf_2432_2 leaf_2496_2))) (Certificate.join (Certificate.join (Certificate.join leaf_2560_2 leaf_2624_2) (Certificate.join leaf_2688_2 leaf_2752_2)) (Certificate.join (Certificate.join leaf_2816_2 leaf_2880_2) (Certificate.join leaf_2944_2 leaf_3008_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_3072_2 leaf_3136_2) (Certificate.join leaf_3200_2 leaf_3264_2)) (Certificate.join (Certificate.join leaf_3328_2 leaf_3392_2) (Certificate.join leaf_3456_2 leaf_3520_2))) (Certificate.join (Certificate.join (Certificate.join leaf_3584_2 leaf_3648_2) (Certificate.join leaf_3712_2 leaf_3776_2)) (Certificate.join (Certificate.join leaf_3840_2 leaf_3904_2) (Certificate.join leaf_3968_2 leaf_4032_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData2 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4096_2 : Certificate 2 4096 64 (-1558) :=
  Certificate.leaf 4096 9663060442643299440542421836889160895452152741443536824336078017330107395647465746157579261655239194329605902495378169094322009596252544056746904324054169193452473175193899396483320506269911652685948133245001743014211667442794056519128378768036301387110509306609779096523314283246583744349389979648 64 (-1558) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4160_2 : Certificate 2 4160 64 (1152) :=
  Certificate.leaf 4160 567632778885151569605205083665615405965410429197497948916148851473928593894117462560302647905270033305864434937340980521258648559871419645194206934433114305492856413771576157850688181501374450586134301682858587468636566189488590701456243025601282137172242923255235228024180834304 64 (1152) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4224_2 : Certificate 2 4224 64 (2112) :=
  Certificate.leaf 4224 1487930954993209669557857552909968170554274684227719740869942579426485235230936053230315693528544757635662093485959225166954868111045610095624313606753214568170545312689763201598762057693601176922646798879769131964313071982343375552629440512 64 (2112) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4288_2 : Certificate 2 4288 64 (1147) :=
  Certificate.leaf 4288 8202424670513410093152894321130277665281368492087225985766789331532630023182015908267075847670217535678975575071195130267883146311841837815256461361602783460162334821879412757112411874594263943699136896517525997358615744570588976744974731662393244817445950344446752654254102452482529315438237057024 64 (1147) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4352_2 : Certificate 2 4352 64 (-445) :=
  Certificate.leaf 4352 471140399821234678815957961483482430276139379110677163089500949261014190032572652240754323861053350052748416020408392798725983654604490919275224496228987461922639411769510111099164113492495222078102339940401106186254073567994163267948896937877018959594114211063442853620720074752 64 (-445) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4416_2 : Certificate 2 4416 64 (-1443) :=
  Certificate.leaf 4416 4904564388715355712478978890026311916075327632467435752082013871872528257366395553600624666783215834412952513020462067562896426028465806755268941646380731590508316117364103593998275993739116278055960576 64 (-1443) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4480_2 : Certificate 2 4480 64 (2134) :=
  Certificate.leaf 4480 204071878953951958400179375338500918985723037845889101103137544837961038981067986572580713180168659820733123967151771205002421703525933122185083351303972306561573365867492388440637440 64 (2134) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4544_2 : Certificate 2 4544 64 (-718) :=
  Certificate.leaf 4544 26022930207844292172137525362058961595521886691140966634009768763230971653928911907672710600829073648866300368998985309803742001522070150706080663867640571260987703445430716175488466612514953920303497870235974869053086834008479349370120497515862301301364752384 64 (-718) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4608_2 : Certificate 2 4608 64 (-317) :=
  Certificate.leaf 4608 1462596244394651873625150596490754407261613737543412552202064479374183079458048149356746919181220551244975282202540311336304491333567177718777460341874263293244228187793423637553052562522129219181176929336264880004064142473096980113970429952 64 (-317) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4672_2 : Certificate 2 4672 64 (283) :=
  Certificate.leaf 4672 9506586562375777407344084706649784890354620123213437295049212337773332317211084936321180944074873693747499685621801667101453523841916225517974207926656072215918547492679896842805712939718281753678471373811767330995782333613736308453003371439355793386618427802570468297311334308977376996820794146816 64 (283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4736_2 : Certificate 2 4736 64 (400) :=
  Certificate.leaf 4736 603155269347863708113865932417750742092588078437933325101116680604423291631139286522256415830997046581749136725082625843699567284930936752788751778540044982359470183527588991120464581782294197888152169932950945888127893889631758807017639356101747711196551473354317736652411240448 64 (400) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4800_2 : Certificate 2 4800 64 (-533) :=
  Certificate.leaf 4800 11287834121829324144388714025668187141336362744619608508325126388107290552605462687578671066277389881936972289767762611501430038082197879795169319156123555367275449684395996238966707740418454859349188936672982180159701786604229359141098561130089274288546809743963260382536228324162379934413008404480 64 (-533) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4864_2 : Certificate 2 4864 64 (-251) :=
  Certificate.leaf 4864 98857035511576918355114995661784267958684211254132468700977759388382932659304220144165973214838925662139833155514895459470786967218223179071762570857708301445427327667927508888122209828934762676859755593187736230266142720 64 (-251) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4928_2 : Certificate 2 4928 64 (-1965) :=
  Certificate.leaf 4928 94725811966513529872970944490167482123288752396168750126711220403892687571354237853810359205404606572020542460014621261196185942137818030658650294312572858847838392351564717766937919106444775102242683602897379716656791552 64 (-1965) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_4992_2 : Certificate 2 4992 64 (-1017) :=
  Certificate.leaf 4992 854127094356018931593374937857380142644929707277307093903561902263595870552500354701069945431431105621160078333926999034196973181175586235613184 64 (-1017) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5056_2 : Certificate 2 5056 64 (1808) :=
  Certificate.leaf 5056 471417378304374734476637537004636740934737932537549989170080385831089140199806736349144402337922515889630699224683670117017973242463259651950332225043998380114383231265388075625565207346297670634485617723170556820384691205106393788275361315437444970654690398718560625230545420288 64 (1808) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5120_2 : Certificate 2 5120 64 (-555) :=
  Certificate.leaf 5120 15316516865758292216556737642084833941788611419750138443667826247304090013414981458502187148335336236519584256494707563064969391721351784742013169554230599835713536 64 (-555) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5184_2 : Certificate 2 5184 64 (155) :=
  Certificate.leaf 5184 34140432778989374297669930900355683726225602532445012238461939964618540519926156963850031878106912755293560271869379694761235065306845367991302948851188105389646330139406102129618255204882270939857817455905234144310917847112495269105762581768336268794829733888 64 (155) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5248_2 : Certificate 2 5248 64 (-421) :=
  Certificate.leaf 5248 8697393067278020606443674753963413629666096404675219456059991231264264668302896063986457366604444400389560027970873909444484588775381828208956558544767181228186744250897902350577602154340918917477255283832432714367183638346743056461785980793318017809773170571711081033636983131944520213259238768640 64 (-421) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5312_2 : Certificate 2 5312 64 (589) :=
  Certificate.leaf 5312 2616301826956447543457412263989013972380847146457224987955049768563329379522325504323037521827896062115840 64 (589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5376_2 : Certificate 2 5376 64 (-611) :=
  Certificate.leaf 5376 11298052824214141909824394653958935754794628095073038050937619429988569077491831783595490051060716706040782501258644377762276709311206512288933294904054471755901108939854114697172081596787979503238482953325271448786540381872881093802242460454806544839884295982429060568730862526328246950906134790144 64 (-611) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5440_2 : Certificate 2 5440 64 (867) :=
  Certificate.leaf 5440 12102136968119489827544514092587217276291882858877275185258165663021673004488000026418933916198385247981424008080193456641331935165882774671121907613292539753929566033987658014236296683179912057904217531420233846670281691822389550193490778899093675757036308204068180836905524208948128209639224639488 64 (867) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5504_2 : Certificate 2 5504 64 (-34) :=
  Certificate.leaf 5504 35572491614083870864660837950746736323110444894135935132664056788281039001580574640181816373423255165305661081401930658255342384049606604135041242140886530624558236090966344263611945086503876010288217409512788396378788729109252888609198309899524977086812913664 64 (-34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5568_2 : Certificate 2 5568 64 (-134) :=
  Certificate.leaf 5568 6965009415001334874931445807469625349983682185343695068147132923904 64 (-134) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5632_2 : Certificate 2 5632 64 (629) :=
  Certificate.leaf 5632 10164415528398421057468600290973285090559976605437198058659299374205888142415071852607872440324703150168823194773945866269300767842147318528495213964137520751705387650527363008058808281912768247429464622423932612107011704602241251057912768898331601134331789486450150433047483643448116099517079617536 64 (629) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5696_2 : Certificate 2 5696 64 (-101) :=
  Certificate.leaf 5696 27481265351839605191809422744411634740930696434658375266038634434588139622214875350496630058068318739132406676894874966615800343271181030849560347662418203199871164939567695896391383549259554187948981861056454801398653056318018212720724416388969461683232702464 64 (-101) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5760_2 : Certificate 2 5760 64 (135) :=
  Certificate.leaf 5760 12271384226368034067572974498652741186729519135728935970103271759301093121887273934696326154464977448753044403883316934288274442929639574276355675164091862825766536661287407697567512687217515655919146069222922958331778186806780985836175315704452203995166435317460852676707429924832679228169634447360 64 (135) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5824_2 : Certificate 2 5824 64 (-503) :=
  Certificate.leaf 5824 665302316502413696952340401812654201953725331348528245585492875279524484802665576991021782614981869472996694505754873820039459037378223492443668127731148543425724562741874390394609846791541926033538938137426402717762246507119439661237796394674470371269062760509850775553553989632 64 (-503) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5888_2 : Certificate 2 5888 64 (204) :=
  Certificate.leaf 5888 434128606779795640696275827613645653436920758272 64 (204) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_5952_2 : Certificate 2 5952 64 (841) :=
  Certificate.leaf 5952 721847191337410679235179510807581210286167240203017773744501717623335011750407840077257060025393025679870869662686095632287881827452617468674048 64 (841) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6016_2 : Certificate 2 6016 64 (491) :=
  Certificate.leaf 6016 682890450181807231405493447405952928774733473954952701703087523420052917716834132182525932675278720944519172403893457073072212215545799559916812566690700472138528311615346913910112724505774202348340642618192192874437826314642195449562606107883024358093578125145628641122574139392 64 (491) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6080_2 : Certificate 2 6080 64 (-610) :=
  Certificate.leaf 6080 37490662163843471773418468741949351451175599470287833286290172421116422950235099391015787121608220579651928692712821266174083786733042661076827717238249428571929100925350677952388872807219765692964713159514851834556624202515160027261681690297357275180298141696 64 (-610) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_2_2 : Certificate 2 4096 2048 (1731) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_4096_2 leaf_4160_2) (Certificate.join leaf_4224_2 leaf_4288_2)) (Certificate.join (Certificate.join leaf_4352_2 leaf_4416_2) (Certificate.join leaf_4480_2 leaf_4544_2))) (Certificate.join (Certificate.join (Certificate.join leaf_4608_2 leaf_4672_2) (Certificate.join leaf_4736_2 leaf_4800_2)) (Certificate.join (Certificate.join leaf_4864_2 leaf_4928_2) (Certificate.join leaf_4992_2 leaf_5056_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_5120_2 leaf_5184_2) (Certificate.join leaf_5248_2 leaf_5312_2)) (Certificate.join (Certificate.join leaf_5376_2 leaf_5440_2) (Certificate.join leaf_5504_2 leaf_5568_2))) (Certificate.join (Certificate.join (Certificate.join leaf_5632_2 leaf_5696_2) (Certificate.join leaf_5760_2 leaf_5824_2)) (Certificate.join (Certificate.join leaf_5888_2 leaf_5952_2) (Certificate.join leaf_6016_2 leaf_6080_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData3 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6144_2 : Certificate 2 6144 64 (14) :=
  Certificate.leaf 6144 34177970363133397796943695408805891861121785549634114850726136976446880188824052350430584929036958611313042172338372328369592569903486223331437134700377368068060285689837499637283975441780859290116270464876332105559383494067037560501244468416201680770119499776 64 (14) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6208_2 : Certificate 2 6208 64 (-301) :=
  Certificate.leaf 6208 11468577420260788370532315138560803241879431130764643543285655180944603767140050998333778771295010456552278387577161396990480696733885529551739415844203539884310896277891314715604039012500586356340343615093044174113250757396590887077281696507437152834229180669351248287000619872968392725069431832576 64 (-301) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6272_2 : Certificate 2 6272 64 (-658) :=
  Certificate.leaf 6272 683167428664947287066173022927107239433332027381825527783785596154654928528876572505929642676977363654474372693958973012632485948733696326122625430549529651040609191155025714421492401057143016899213105246376669213162338448907433326598852824948080240665448611642025563814851772416 64 (-658) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6336_2 : Certificate 2 6336 64 (-241) :=
  Certificate.leaf 6336 9680943171816730529627935226947967675052107516642732044392410593060286127974954627239552771901736709931054773508995276204256153319797301928259449903676837426727199146667118819245902795441916093750952873819344347757337476914166671301708049028550674232451965691279880742727800627289282282828205391872 64 (-241) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6400_2 : Certificate 2 6400 64 (66) :=
  Certificate.leaf 6400 2084466731054833595475371149238684211579966182697845618927583828576810163744656803119805625904167675086218339207880657913435728141600701860918741664228497668903828861270463490620050761964693279084078559640009086718651899305672630027174281216 64 (66) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6464_2 : Certificate 2 6464 64 (620) :=
  Certificate.leaf 6464 709445762252860067873147750496622463167869783756384902179982074751587119090227550322051251594460098537047525150348530401868394256254207875075328849194784841428484197044952313344916031321384826043759569987536616791929202906875743148580836098184456317854767873997138998113991655424 64 (620) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6528_2 : Certificate 2 6528 64 (128) :=
  Certificate.leaf 6528 33710627440540305209738199267216620089956302314672579744721744179611975022135414908805222467325961424429920359733391610165242586511304394710057601944744501491783537782453945080390414730021176739704257931805340025024267787537836912170630854567630765131553570816 64 (128) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6592_2 : Certificate 2 6592 64 (675) :=
  Certificate.leaf 6592 10170802217388932160200875345635729332679731623179091631496980747460031800964327309511108600291442611922299551537182134895702907699423653506565527320625438379852165011589192088104727637762423216718698365466071450705461677436515858715620908351826729436049595064438775960630223106191945061098030366720 64 (675) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6656_2 : Certificate 2 6656 64 (-209) :=
  Certificate.leaf 6656 37524445989573092924453338951579143107156183952760218669142883162528154520788421262945469372399796610790050246304116252541198604528283850138361046249688684461780644260188823325429760933398447678608099767026609566760583444891829017673068424443076839952896491520 64 (-209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6720_2 : Certificate 2 6720 64 (-501) :=
  Certificate.leaf 6720 12284157604349056274367575284016176953517234413828988913043197971531946729026449549218522082651319753205988418923705221068711455847821167636188436620069733580058723124682123702061023424703030012722663245065960516043955964557571470141746529886736724344122788799926764388664117300867688106098750914560 64 (-501) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6784_2 : Certificate 2 6784 64 (-405) :=
  Certificate.leaf 6784 709791985356785137448997219898065351492893948927517405977641580126171859927295886325847504604504842520930671179153574761731628499370685758520803394383657144698701735701523073710900625563581962210949036085406391303055321661560979594957540189675186691996308358998037886769947475968 64 (-405) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6848_2 : Certificate 2 6848 64 (686) :=
  Certificate.leaf 6848 2229525906791617978846773950163350751102715489653516446397357397969395942693775608844346184830077133389824 64 (686) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6912_2 : Certificate 2 6912 64 (-392) :=
  Certificate.leaf 6912 2111836358167331776623556576053015546227059993560623012957871129953072518326219415823500704623391821043524730583169582896686091953993154720069351067998505426709652816916321512895483765971035045459456626088018214620070062014657477989701255168 64 (-392) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_6976_2 : Certificate 2 6976 64 (-735) :=
  Certificate.leaf 6976 340535830416487426036668659407373455553205011301489675125084568286557092384439997274106891842907278284005463662131252737286004913493160295994264245578244381414263328048900167388889088 64 (-735) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7040_2 : Certificate 2 7040 64 (63) :=
  Certificate.leaf 7040 916384866500534950978380851848769125213493821237010421756578926475096038408725013658460177503995038615351066033587307572719048326132241256153088 64 (63) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7104_2 : Certificate 2 7104 64 (-7) :=
  Certificate.leaf 7104 52954198249928234448073934460265764507004024872921147359637257339759810110114575370563801797176193168321962080658172692922368 64 (-7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7168_2 : Certificate 2 7168 64 (645) :=
  Certificate.leaf 7168 13898712581150263213205114553954457879923159785470856645817098588773953661072884015736948805278130965808065730844238868213162826560391556609381807821307803811712124389125025555413790058256550831007229003438830439891483545362929462170239268043402540912272479910107454909421047254102119757831882145792 64 (645) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7232_2 : Certificate 2 7232 64 (-465) :=
  Certificate.leaf 7232 2941764734804159717804040595384116031545398757774134998495204434797130385803217741416563121499851720753152 64 (-465) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7296_2 : Certificate 2 7296 64 (-183) :=
  Certificate.leaf 7296 39446370297747096183325955321629512863547312844407478957589852873914556887892360561088140613047059602486334115982450737336821418385228483815343514024738372083552775729949336476682537785003026746880623772717950189605159404154391490389140771054893630723006595072 64 (-183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7360_2 : Certificate 2 7360 64 (46) :=
  Certificate.leaf 7360 745175986577927248100812992725528538127083175822979466576533804835215927196279711365063153973332912049820598497435544998279086337715608213694139090815447086202893456280637497688426216779103470869467947775989201910557461515049323160414530480555037836618954897953027251635207798784 64 (46) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7424_2 : Certificate 2 7424 64 (197) :=
  Certificate.leaf 7424 753935431107231508411142833120639493346541115008730436967898723452971222567235647544250292563313992512569967334388854652417137294514231672083036089389250039891868661790898916902670292011476495294037275425929475283462005904860856937681876900839363223484674805653177327125270626304 64 (197) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7488_2 : Certificate 2 7488 64 (-670) :=
  Certificate.leaf 7488 13908931283535080978640795182245206493415633136354734805029516581123441725070982538991003075841203497580421150486745304374939781484313834008313179922283865632446554498673544296996482941748165309176747003515606975242904535332448092441683779470706103532488202295874514875489324909305538003592449949696 64 (-670) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7552_2 : Certificate 2 7552 64 (737) :=
  Certificate.leaf 7552 270658636598339142270469478546543003514085262445250825609915452478395854307367596801494091609775050463812609731132078759442256876649884371601855062122975308188577965005568717717766144 64 (737) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7616_2 : Certificate 2 7616 64 (184) :=
  Certificate.leaf 7616 736624275910978029619151721004745779173907172711115276684148987493470727730488442384849087000285527416872897864508589563823239715092564483403856073579399452433283557883021185543811324220492935217657173520826023163560144564803435611140291042848823045997607133576378599250509955072 64 (184) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7680_2 : Certificate 2 7680 64 (-599) :=
  Certificate.leaf 7680 12291821631137669598444335755234238413610933426669061070002567752942905622691226371231136321238805345012955114228265540970826549140315909957733680518068329341938552195204860806599033958231378177758272451231814709270766351896259337808767408012989449070648602587180983385603080255284308047358875729920 64 (-599) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7744_2 : Certificate 2 7744 64 (197) :=
  Certificate.leaf 7744 2292842182082329041657728566553007603483089759067932732682916315929549348071405903567538662108016210892632526435285805809297028158277255441623223724524410806571272186604338825887529103480711957675440811497960015322129566769339316676847468544 64 (197) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7808_2 : Certificate 2 7808 64 (318) :=
  Certificate.leaf 7808 94924375447985201411121412449886026422415626607354783593379812166133248347004596598851689558528753519745467322442938076540284946135721345391363257866143627174197402967462558508918236631556626711775778618765299074446917632 64 (318) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7872_2 : Certificate 2 7872 64 (-178) :=
  Certificate.leaf 7872 12780403338911769008337815795385656494584245495223661076162391317891535093820748774535294031191402564639626145215723527144682386107438144878416501393752884734404122742483890949869590966703112125521497725273630328238034246008347536983751921939734876712555982878226213248038161017035242850713370951680 64 (-178) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_7936_2 : Certificate 2 7936 64 (82) :=
  Certificate.leaf 7936 639993407605491110957744188567179065524282511968023762471180940499882284729044764418677340575061974596521570562890663436559331795757114468340610696274735141955274529421499366169575561904045605707130663423723688282204728274550020844001880367136523616209688893760467147287949475840 64 (82) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8000_2 : Certificate 2 8000 64 (-610) :=
  Certificate.leaf 8000 41843145045342996731744247415920843116521092094648157961674272254415527014258287924244890741787476951159415825925955895908014726428635552819427502363157511409481418003060395678205130116236353292481860999945428937920452214597324735825830632284772796108250284032 64 (-610) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8064_2 : Certificate 2 8064 64 (391) :=
  Certificate.leaf 8064 42789092165772388960720613285555009481046373803435395407295687577651618591148684592056508907116243566043159054390419152198845980073035091726163566778672612075827092911130715971461068309158168341080198389542154260155446280396063247983304309067843287887766355968 64 (391) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8128_2 : Certificate 2 8128 64 (-234) :=
  Certificate.leaf 8128 18255748631919814072123388288219523261694692837859496087754159721988972182818521873778982284080944618778663445180084007242143542103310462956804865507354422705913856 64 (-234) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_3_2 : Certificate 2 6144 2048 (-1339) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_6144_2 leaf_6208_2) (Certificate.join leaf_6272_2 leaf_6336_2)) (Certificate.join (Certificate.join leaf_6400_2 leaf_6464_2) (Certificate.join leaf_6528_2 leaf_6592_2))) (Certificate.join (Certificate.join (Certificate.join leaf_6656_2 leaf_6720_2) (Certificate.join leaf_6784_2 leaf_6848_2)) (Certificate.join (Certificate.join leaf_6912_2 leaf_6976_2) (Certificate.join leaf_7040_2 leaf_7104_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_7168_2 leaf_7232_2) (Certificate.join leaf_7296_2 leaf_7360_2)) (Certificate.join (Certificate.join leaf_7424_2 leaf_7488_2) (Certificate.join leaf_7552_2 leaf_7616_2))) (Certificate.join (Certificate.join (Certificate.join leaf_7680_2 leaf_7744_2) (Certificate.join leaf_7808_2 leaf_7872_2)) (Certificate.join (Certificate.join leaf_7936_2 leaf_8000_2) (Certificate.join leaf_8064_2 leaf_8128_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData4 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8192_2 : Certificate 2 8192 64 (-17) :=
  Certificate.leaf 8192 121592554140083310006383134513148301176554481659440505834839987678978686955810189874892365890473722913569760629168788314414605241487629192940179834646922316960829994859331018973902976190314616151701560372966624296223899648 64 (-17) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8256_2 : Certificate 2 8256 64 (362) :=
  Certificate.leaf 8256 14882262685688973136389375026939011925281199766613450122269553869847011681385792211494748963811014040966558237011010130780314919054480620300241296402911625106000258454700528546429169019040132766292586815542594908740757425452605024492694633105611762930415279752492451594987708657231059932357513445376 64 (362) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8320_2 : Certificate 2 8320 64 (-323) :=
  Certificate.leaf 8320 675377408826633221609559961394642252162542385857972169655225187394297701158272393813130626286980156940288979780855592783085246370116185049865982681655384618475748451934262841918743099576544459748239243097638371463399224679071200917005921128586482927122973254308038309881998999552 64 (-323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8384_2 : Certificate 2 8384 64 (-8) :=
  Certificate.leaf 8384 109000320023421472997477126835249718428807531261739990317955837808024522413277353037382578958413545312771257066361500664798579282545876488099601449481794978428291781952893429638196005891798451424118134142426239234887122944 64 (-8) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8448_2 : Certificate 2 8448 64 (73) :=
  Certificate.leaf 8448 35658828057615124917305506264245092777015530129461754423335852631274809264550695804823211590706928976185419452622554771075462984992269079932551498941312889533898692950576139516704650504885968431652746299485480530089389123024977083761453681222095796253331816448 64 (73) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8512_2 : Certificate 2 8512 64 (-185) :=
  Certificate.leaf 8512 13434400291540105996221376005993567755913227924243151803361945998293360686548370919611709057324029431172581878197628523986227274587474957649167513208614857256458022185768347965972259068548309181382664012653086875558009793770368133870019582258554839290099928497001738196069082452339880315702036856832 64 (-185) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8576_2 : Certificate 2 8576 64 (-126) :=
  Certificate.leaf 8576 43286465155680700350956202482882497748108277876508050016600598412289642932171835220097780352464563696081351232245494808581698549910329232967897116551116782308917771381711101483012401875824927940993987769077033673275626998242778465886937507466389441013860007936 64 (-126) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8640_2 : Certificate 2 8640 64 (-7) :=
  Certificate.leaf 8640 35183977618193227630157674414205785199196616925256538524008764325911125949335637742636798030647550508087733292363205226951387446049906183137673011595739336397583447600937338277849754703601969321190552070572555739217375383609599828495183246049500646374536642560 64 (-7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8704_2 : Certificate 2 8704 64 (48) :=
  Certificate.leaf 8704 666687208918113975255738279418425755249116145848745422945552807400649876462445752521641302543608587351532870737287467379839727092619762998932385838391642096578067432643082114980338761156778834214956481103960153291325716996644233511780973629892037670341962319169179097218007695360 64 (48) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8768_2 : Certificate 2 8768 64 (-201) :=
  Certificate.leaf 8768 42819122233087607761640497916337046508491620841809593421442399175214669117398788046278054067602920030669727848419967606048508476215254844443456492281020699080286582502997212849839459793592740859167004606319757628271223088741358713739725725305871045288456617984 64 (-201) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8832_2 : Certificate 2 8832 64 (683) :=
  Certificate.leaf 8832 12786790027902280111735116188067374377995661339257054540295199469067334171874729459545805896680978998883112041045624943129463097909001004378130866743507396303697803077339761551783874510779023455123230624586519286948881931312495478394025430554673650337701565735424547714016756282881123686825756459008 64 (683) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8896_2 : Certificate 2 8896 64 (-139) :=
  Certificate.leaf 8896 127240582057499744994373031017223750351224583415256672536402575790511504367369693563443578949425755815229997229457584301938409925196851054074472424510631345537995175634026718439594343860947003433868109566409860367071051776 64 (-139) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_8960_2 : Certificate 2 8960 64 (-486) :=
  Certificate.leaf 8960 41873175112658215532664132046702880143966339133022355975827122705326423359452427956337372341976356744744883377577040619532765363040961717181433867594397301050081118196129574995759470080178951003541927885091992584740195755521654170666462563393171797131955011584 64 (-486) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9024_2 : Certificate 2 9024 64 (402) :=
  Certificate.leaf 9024 61529850095054857874321242030487766941712813530497623152483033145391079951031236922952002922158095389442583526251365614485504 64 (402) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9088_2 : Certificate 2 9088 64 (179) :=
  Certificate.leaf 9088 1855843860713631316647802993776945427823096337187017958672127933390231247660582105867699380081452825553954077728282358576866504629953356635729577198844890612468433198207234349312273130357169955774492055123072926444631970768833108338014158848 64 (179) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9152_2 : Certificate 2 9152 64 (-167) :=
  Certificate.leaf 9152 710899899289345360091715521982682594125512189247467239103097552138711547327101766178452898784297945598613871158660210567642562064499910842161915478940442118467554284545332986925855576447267784955578918671183840111692399631057302516331232445328690274721200161226681864444629221376 64 (-167) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9216_2 : Certificate 2 9216 64 (352) :=
  Certificate.leaf 9216 15382340433645992532397995773917522196395060354428158363868432106912079493012479847817828031644847710500953902584507239999897557230460719036245591961025610419496394932770552626031909015031873151990165872000924011246154987825851121636333141237977008109504028077124188675671782759978055879649751203840 64 (352) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9280_2 : Certificate 2 9280 64 (127) :=
  Certificate.leaf 9280 13926814012708512069004495027374585133074479916545417408371783592262741459954097031951419530856714065186946814695959736954052280829859049741179936468427489264971156251523097969741590864009602522181648368305316356154346370686998880746460353523967170401217733839244005676512589018493768537801237725184 64 (127) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9344_2 : Certificate 2 9344 64 (258) :=
  Certificate.leaf 9344 34238030497763835398783464670369965916012279626382510879019560171572981241325006204094164210625619082276188677933771800892152948227440497086192666462645210006387066830893002175430035414887062283077259996446557388247350593954613380854503540396136238120089681920 64 (258) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9408_2 : Certificate 2 9408 64 (-395) :=
  Certificate.leaf 9408 45212143222269105959943804431780622133034744212253497673758479606020257927983668153186291068400400658315204442035093583561987443607856613048167822571591574016142822038466479087846497367932638505764041115624890244066555188431851099559228299955155778037769830400 64 (-395) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9472_2 : Certificate 2 9472 64 (69) :=
  Certificate.leaf 9472 13440786980530617099618676398675285639324643768276545267497076396194868532210255635037129095237342925412841124367082005832453640471007263474571654689849659780417301457208298392616788517043968825052693626358241777120653294330626548683528853771423042668967432603380049657856394699468296486135265755136 64 (69) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9536_2 : Certificate 2 9536 64 (0) :=
  Certificate.leaf 9536 0 64 (0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9600_2 : Certificate 2 9600 64 (535) :=
  Certificate.leaf 9600 11489014825030423901403676395142300468795961831671502628510672704167301195864368332735021307339000592553576742020040179296317473758934373559072762321664884953591410184651255233836685209480353648430171222293693516876882913047617551044503530176794468495201994550486134161199542274752978623738467057664 64 (535) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9664_2 : Certificate 2 9664 64 (-155) :=
  Certificate.leaf 9664 666964187401254030916417854939580065905316651909765202068965628227737751312973672802888844405625852238430702478957320971559372243123478759520478532538384481642900553200862805999072094553624482286797498599517610096801014495869155587047725145143383006238216480374820057025154646016 64 (-155) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9728_2 : Certificate 2 9728 64 (-319) :=
  Certificate.leaf 9728 43320248981410321501991072692512289403984180794679022782522398379285102862022788256137476755657527288160529191770305111768674748431296894223552978351241241020621133564075536892340867288166254047367555173216278981721986512836363087625871347407968135317769158656 64 (-319) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9792_2 : Certificate 2 9792 64 (56) :=
  Certificate.leaf 9792 7053207911077639816395838722870051810930010491626617806119532924843702533269042923401448164902424822419508723495379520301087716777783951760931564085745653999538650633079091163521264224072645217815101440 64 (56) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9856_2 : Certificate 2 9856 64 (-34) :=
  Certificate.leaf 9856 139843847478687785971968174971203388373848099767743938595357368271665506591753567903542045689283322935937782191100571189925269665502892039230710208995113342934465633014556219767575221808554697738101843930129630241521139712 64 (-34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9920_2 : Certificate 2 9920 64 (-17) :=
  Certificate.leaf 9920 39506430432377533785165724583193586918437806921155874985883276069040657940393052055146259317479348808870303387454717420205785247748554231395721204987170610250312823215512962764534424352797912522187912021329842797258218970523571532486117264279570823697787781120 64 (-17) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_9984_2 : Certificate 2 9984 64 (35) :=
  Certificate.leaf 9984 42849152300402826562560382547119083535936867880183791435589110772777719643649264973109843708397241356193122064496706427898985206977920119529847166783767879661425302203800594923606220113601896444187790035592495735960946512907517483577101037190332021933193822208 64 (35) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10048_2 : Certificate 2 10048 64 (-450) :=
  Certificate.leaf 10048 131526243865929989125485252834397570370071065199243589167188286022171478669517850446788026406352059585484434571625159730977649323511708844844440554902502658854796590112729512264146206130072766995879795804912707672716869632 64 (-450) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10112_2 : Certificate 2 10112 64 (9) :=
  Certificate.leaf 10112 886781236083280704623245977915669862335593615311711800279921959914713819787125969762271177936113733045210007402072954427946668395170516206934949012421999448968662444028554750511227394746774355583939685093675317595095442855803861532373733622777509212349847661637445551118476115968 64 (9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10176_2 : Certificate 2 10176 64 (-420) :=
  Certificate.leaf 10176 188651361955982908996319621107940156324727476636078861321592162906399803000021950857216 64 (-420) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_4_2 : Certificate 2 8192 2048 (-261) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_8192_2 leaf_8256_2) (Certificate.join leaf_8320_2 leaf_8384_2)) (Certificate.join (Certificate.join leaf_8448_2 leaf_8512_2) (Certificate.join leaf_8576_2 leaf_8640_2))) (Certificate.join (Certificate.join (Certificate.join leaf_8704_2 leaf_8768_2) (Certificate.join leaf_8832_2 leaf_8896_2)) (Certificate.join (Certificate.join leaf_8960_2 leaf_9024_2) (Certificate.join leaf_9088_2 leaf_9152_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_9216_2 leaf_9280_2) (Certificate.join leaf_9344_2 leaf_9408_2)) (Certificate.join (Certificate.join leaf_9472_2 leaf_9536_2) (Certificate.join leaf_9600_2 leaf_9664_2))) (Certificate.join (Certificate.join (Certificate.join leaf_9728_2 leaf_9792_2) (Certificate.join leaf_9856_2 leaf_9920_2)) (Certificate.join (Certificate.join leaf_9984_2 leaf_10048_2) (Certificate.join leaf_10112_2 leaf_10176_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData5 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10240_2 : Certificate 2 10240 64 (120) :=
  Certificate.leaf 10240 16519809742856020047457195710531477231968222176775534325924170254138775836829685446995577616601061327780067107165252203793053662248193913429808156484824215130327464878515911913788074983390287047514181614745577054997870170872271485367944234201585791622930474125491117252248500283055550464112960995328 64 (120) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10304_2 : Certificate 2 10304 64 (-485) :=
  Certificate.leaf 10304 45238419531169922410748703483714904532049335370830920936136852253887927138452835464164107004095449645094085258517907024466864492983158705111173021590523649059098833622594293194331692364659638881872407615543050435502659509087695465047530325416545123718274220032 64 (-485) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10368_2 : Certificate 2 10368 64 (257) :=
  Certificate.leaf 10368 16680115636517848742729435566842596105594759862013710275655048425834452153581355041953839099126773313712114138953528127451785012141720155404007983953857581505439228211348321476354730454707977003599794469791121172138822648530045367022915274574738422163716312551959718572663512582377886242333047848960 64 (257) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10432_2 : Certificate 2 10432 64 (-25) :=
  Certificate.leaf 10432 139932097914897417768747834622522282994577829577489300393003724582004965773952355356664104249314490681311968613896427799002461639332424368960778501899608781022835407015892002662688579325392868113301396230681545313018183680 64 (-25) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10496_2 : Certificate 2 10496 64 (15) :=
  Certificate.leaf 10496 22514778937027406429053599254382404915980126809033205056629035163483030142489504412217410662810039924777317124503218384138276907009434426535466222005438070980083712 64 (15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10560_2 : Certificate 2 10560 64 (299) :=
  Certificate.leaf 10560 49493304693894986266084857107644775858197775120475102065556788763909446024864639219941384920702286236029895484136129722921488032214136325681900927176019039110148249327167733429459457810746107936526241688077651874008212671102113495359981976154376143260702736384 64 (299) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10624_2 : Certificate 2 10624 64 (97) :=
  Certificate.leaf 10624 18276837290331735305167812687474301301658144543101536321971819513735590171477919473171102787297056607171553699448678636438033580850445592486597092922264728161484800 64 (97) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10688_2 : Certificate 2 10688 64 (97) :=
  Certificate.leaf 10688 117538549726703349343571776384179415723157826037997287828198039464547041979274732749722777480020841838302929923396918202638297046006584250021029117987509543522916416771538374902762351946628846406403520576255750696484208640 64 (97) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10752_2 : Certificate 2 10752 64 (-164) :=
  Certificate.leaf 10752 394884758941713868965934688965797140473632437283135690011650863015796116809603446158777010755294641011205713172948620050645071379545757920710552535696160295932439625250127618807431168 64 (-164) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10816_2 : Certificate 2 10816 64 (-355) :=
  Certificate.leaf 10816 132976860411125811785050908352951900698719117900831685805368250621696648265291979901996978852890203110449589277612907346767948226891119165687424310934670790395211142229848207275653690907217863875367087566294014763909251072 64 (-355) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10880_2 : Certificate 2 10880 64 (153) :=
  Certificate.leaf 10880 922165237304422815275061750743133048971558815594715332075731909668074906884398555601377926222168011543324426937657171795118085062482594763214341134733169071652180779729040981719391032151086487168645209916262672357308898037423930072299731542389292575288710743698125791213440204800 64 (153) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_10944_2 : Certificate 2 10944 64 (-212) :=
  Certificate.leaf 10944 2297929473367180004579062693686517446113805644371105740395347330912640091188220525135979404551454652257711772461814929170239214151942715360539868985627092482142177145359220368931330448869426371663491430960962089300361515016370553262083932160 64 (-212) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11008_2 : Certificate 2 11008 64 (15) :=
  Certificate.leaf 11008 13937032715093329833588916910044765180391654849671217430616271370487668049312727243130217137834511247176207514507687749592544772656845210672707803652933616171574931078353559759740556460052416631606829400081396140671041330844813438019754079416522471904571288653851920222040231517417944415675961311232 64 (15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11072_2 : Certificate 2 11072 64 (160) :=
  Certificate.leaf 11072 121769055012502573599949629914385686134474314106667657613147137162620430319173317278497106680247851235307856010550213105491890503550107095206320892526913205509892290079360675364001917405829655097752167834321852324397449216 64 (160) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11136_2 : Certificate 2 11136 64 (-173) :=
  Certificate.leaf 11136 14912918792843426432696416911811257765655995817973738750107032995490847256044899499545205918160981924906024639014542299032143038461800716515044390958224887816486077610430929912019071503303451254589237647298057723089988544888266833333251756456594450959664227922758968458581508908625897437360107290624 64 (-173) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11200_2 : Certificate 2 11200 64 (235) :=
  Certificate.leaf 11200 17334112589146185731535507237858855251774653511177776940149410113614584110985450877028596753152578311050352952250419670851312981370916920961728073166498744408443389158074853590987378867228445018529410911771547962105432080327142894211118907666813201182538113593247736193227893542352248678563132211200 64 (235) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11264_2 : Certificate 2 11264 64 (101) :=
  Certificate.leaf 11264 755597302006071842384829907788435373592495517420219242233938321317999647936325319743171200608995577169104190683785010448889172263982619463933969396611543868177266194742808246399612919143492902063782833634125273799937109556229623522209016975688692413248278486970818065394149883904 64 (101) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11328_2 : Certificate 2 11328 64 (-344) :=
  Certificate.leaf 11328 7665568324909807620607424361617055330879910657414354104500798002389563307571924322859085510476919967188375458097635591638425247973336635817448491003097011230435228507138665127114459828091283155153059840 64 (-344) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11392_2 : Certificate 2 11392 64 (-172) :=
  Certificate.leaf 11392 133009954324704423708843280722196486181089647625587484390117651489753636170234964502402635946874944095611722707990465971643443952970033979886746733845434971399567671379112693842986371930003018693473454538734559962217578496 64 (-172) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11456_2 : Certificate 2 11456 64 (-187) :=
  Certificate.leaf 11456 7741814372530512107998885656316604775429045658024795741374781632124071315957250803652219315230952678887951326441468894745048762889186766347844746540905656874744231626019805774759279836380246325491400704 64 (-187) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11520_2 : Certificate 2 11520 64 (103) :=
  Certificate.leaf 11520 1305269680416241746892067371990849962007493382344139701474649337885352117723681907997690244081814681911034813943310307015702292321225854400069632 64 (103) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11584_2 : Certificate 2 11584 64 (-45) :=
  Certificate.leaf 11584 2686089798401308484431580921555194180978723445268859488441233251138448442794788121645685123260940927865845236891798204472875356289704583023405864645568826628224887272525048056816650531040780922856568915560676920155114603555347984437445918720 64 (-45) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11648_2 : Certificate 2 11648 64 (-140) :=
  Certificate.leaf 11648 50499311948954816096900992238843016277613550906010735539472158612572117053761540825399731723454714171019521100410975865756280768667682024697159909490257658004439619807817594779489032927513161961230034323518102529152420448876965474513908279684268304230462259200 64 (-140) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11712_2 : Certificate 2 11712 64 (131) :=
  Certificate.leaf 11712 24538776286537742988185960448 64 (131) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11776_2 : Certificate 2 11776 64 (-159) :=
  Certificate.leaf 11776 957687727767134953757217311331173390936823292591155276911965988636473001393770903872366597684942454482586157489861516572209912032753614028635713215747351495646959634789021198645254306986584517056732780449156220651077075485363425499119222324508598143855172296211600875525098110976 64 (-159) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11840_2 : Certificate 2 11840 64 (126) :=
  Certificate.leaf 11840 966239438434084172280699205546812732521053629645853782150160545711155791302038479058504042237967518909371057141961192057749409345739223726397065908122007483997176173497170912148256141824079240685669599936666523794339474544663631299051649803930203192417979119415726706364323463168 64 (126) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11904_2 : Certificate 2 11904 64 (-143) :=
  Certificate.leaf 11904 2814798267908037849310594174046380568817287277021325672262395695149626494548823719856772485012156647313245722829749880903487617803320539125774901677967643178892528097715740390717882597363458431023115965985320719714163869960520436207845376000 64 (-143) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_11968_2 : Certificate 2 11968 64 (145) :=
  Certificate.leaf 11968 11483153553266036365178452440476470499022022238323937076379748728832 64 (145) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12032_2 : Certificate 2 12032 64 (25) :=
  Certificate.leaf 12032 6374767589307528122297861972527035911158079931976207415374537325386959851676565627227738022693198773831640943172585775435650743619628274631645285131580457796694669257704654534885251641130810133473918976 64 (25) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12096_2 : Certificate 2 12096 64 (455) :=
  Certificate.leaf 12096 14105002635543771852937917237573945514164757604378701035151201271454616191719484928833332150258956624773503701143351177267640689517428253620266180197432460305084173803879346514573251352330933655177957549842195308058461193495891176027863442357576051151184382087370915969765777798700082216726994288640 64 (455) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12160_2 : Certificate 2 12160 64 (-139) :=
  Certificate.leaf 12160 440351130702304436343385095441006933552949714028633918992898526076976425498650295364222036713851440544638562443629720858273941676819186327302198158665523638618715336144565662652039168 64 (-139) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12224_2 : Certificate 2 12224 64 (-58) :=
  Certificate.leaf 12224 966793395400364283644945046473668203901960974835196064131746213388944056157525384114271772722303203435096738870073959428507960888061810447769494217799843821108713133093809447042300588705334850658595897801909004695126858188364217872202878293314373254216900492085408614969254084608 64 (-58) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_5_2 : Certificate 2 10240 2048 (-267) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_10240_2 leaf_10304_2) (Certificate.join leaf_10368_2 leaf_10432_2)) (Certificate.join (Certificate.join leaf_10496_2 leaf_10560_2) (Certificate.join leaf_10624_2 leaf_10688_2))) (Certificate.join (Certificate.join (Certificate.join leaf_10752_2 leaf_10816_2) (Certificate.join leaf_10880_2 leaf_10944_2)) (Certificate.join (Certificate.join leaf_11008_2 leaf_11072_2) (Certificate.join leaf_11136_2 leaf_11200_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_11264_2 leaf_11328_2) (Certificate.join leaf_11392_2 leaf_11456_2)) (Certificate.join (Certificate.join leaf_11520_2 leaf_11584_2) (Certificate.join leaf_11648_2 leaf_11712_2))) (Certificate.join (Certificate.join (Certificate.join leaf_11776_2 leaf_11840_2) (Certificate.join leaf_11904_2 leaf_11968_2)) (Certificate.join (Certificate.join leaf_12032_2 leaf_12096_2) (Certificate.join leaf_12160_2 leaf_12224_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData6 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12288_2 : Certificate 2 12288 64 (-12) :=
  Certificate.leaf 12288 6146627454662047636495175824073089926157441330283062656559773161256085068992268273870572726665294896512994506041221462824440804341010598352047402330285727672823504401616400356610395438429362869497298944 64 (-12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12352_2 : Certificate 2 12352 64 (-197) :=
  Certificate.leaf 12352 16056774791043965051908791521596142582635135081584621963611034851695707356471885366326588063088497192382096643253356632384484708316565569634295958132733051127899205103587118357161009507078521035186859537590934329235055729310766432610378592699959375648650295917355262794218982923131828717083795914752 64 (-197) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12416_2 : Certificate 2 12416 64 (86) :=
  Certificate.leaf 12416 949482240204110804809584886516976937675841147320047804274258377726198094477115389776231647027604811380434836260861058415029121007848185126073052161785034106417049341459378144796597074366642982527879354051878041300850070290255754356262985931654545075083546617711956351130124943360 64 (86) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12480_2 : Certificate 2 12480 64 (-49) :=
  Certificate.leaf 12480 17998328244159340483932236616349167241710990070506121272666650828519381863922968428123488136175349341567603038245180847533678706447692053440973166907686884789457117794473222030457139648887192326321857982570169911076191217676925728237618223357107852003209512593442526494013086642739473345855132532736 64 (-49) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12544_2 : Certificate 2 12544 64 (227) :=
  Certificate.leaf 12544 888096883878195969011473961641152837963936744089357724162868175346574657241000080259799869613899282770524521576921944383949472299676703401548029113639254130164852322177727239426162612585589029817830395019963401507901653380735025091634431889918891944725431831139384627985196777472 64 (227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12608_2 : Certificate 2 12608 64 (154) :=
  Certificate.leaf 12608 116209277531295770396915574602361922759667335095314232163210633980891206385398595993208130896136243697885269544840546901892763193211914763882015404798165005886942842764087400789897083587417415728888701472635013314719514624 64 (154) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12672_2 : Certificate 2 12672 64 (74) :=
  Certificate.leaf 12672 2893244299520439699367289207778162944338538292304076964115041862340987961163407386177390731267935789670466179450470470725863984811545923101125048706080156766841319366789483369456676883379947155980407744180318091035285194375471508048343728128 64 (74) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12736_2 : Certificate 2 12736 64 (-175) :=
  Certificate.leaf 12736 154074230317490913202688293746375145966517031589183528465832323313903299721308044719473988494298349092548947216463021695498679633730446237271108039634645717031176275919362775669136918801606169162878010333495923360906870784 64 (-175) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12800_2 : Certificate 2 12800 64 (-227) :=
  Certificate.leaf 12800 47194127665073546820656190063395065944421048744950566607449419185746285083943548780038690828026108838624038532159922827030278081966396026922178268873619813651144654756170934188778314286016847043764609385615312762307175786560939207210070733138435202719246450688 64 (-227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12864_2 : Certificate 2 12864 64 (-309) :=
  Certificate.leaf 12864 51007946214106334537481538172713768429967422618473714404073817935689009494325715031721691741704416484330288144845686396003817286093503988846151753759742095146999423335006570715669502827813094393096083830115599612807613785864319871896453582762670849186909388800 64 (-309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12928_2 : Certificate 2 12928 64 (90) :=
  Certificate.leaf 12928 117626800162912981132688857751671667605138620164349106037887167143706657473208826580063803201453722934303167174569769143750738830078324178768550269299432005552403729526648235386540247296628476518613610261869253014694395904 64 (90) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_12992_2 : Certificate 2 12992 64 (-220) :=
  Certificate.leaf 12992 949759218687250860470264462038131248334439700746920630355005898283338814605290860490016654264852177581322547843625505947663904437487782075226273385103222568753715669538209228971244001401999540670464189887187182665208698012594375044208524230251767152362815621033146307042007318528 64 (-220) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13056_2 : Certificate 2 13056 64 (-66) :=
  Certificate.leaf 13056 49583394895840642668844510999990886940533516235597696107989186526291800155319185002160767645672927902306550036700220064855261180421637205845214606199618714720129587086184517894009864186943840221931656416444369414936517276872761205298892802451403845030404685824 64 (-66) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13120_2 : Certificate 2 13120 64 (-88) :=
  Certificate.leaf 13120 967347352366644394923417507631429975155447843353345086472534242768012498530133119711000535334986830956278749338770091231672584818688329902376881950441768994656768750448292793658530765463837393749376831812758444704523610390493831822255378225663246280498722108229733559404607832064 64 (-88) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13184_2 : Certificate 2 13184 64 (110) :=
  Certificate.leaf 13184 1019419307196974859131177705608440378971975887605436389624260396274207986960630401594218891858864791227097966466682377249032971923900238682771185726191953989239535534452263308767594196963533315567594313882151535247531142571408504300145968669941232352342086638328520042640366895104 64 (110) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13248_2 : Certificate 2 13248 64 (145) :=
  Certificate.leaf 13248 13947251417478147599024597538335513793849920200124646973228636517866045420988303517282702983258534668656288623730341750762838268918375071096953204590157784829744212810352927570613181199724309486746925765404680832311033583320578869334946641627997671279007879088949768724035894841303979283724736462848 64 (145) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13312_2 : Certificate 2 13312 64 (-155) :=
  Certificate.leaf 13312 66911258840987975375164177584942043687631336503790839664468045246681261181700389035243370394194931488167122992157834779820032 64 (-155) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13376_2 : Certificate 2 13376 64 (59) :=
  Certificate.leaf 13376 162458021757405933904731895211012457293359912676210473488490477776708457340001285371824577684282599877121024070577612554619803428977961490459646186103859666884798729238824932348453833109186112579641942862269890695400521728 64 (59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13440_2 : Certificate 2 13440 64 (-57) :=
  Certificate.leaf 13440 461147335682282225272179702039115370104093511086141608627268041392386481726160977686875466467778576238380601747449324452978147150253429996940697564755461919099559662450340992022282240 64 (-57) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13504_2 : Certificate 2 13504 64 (-58) :=
  Certificate.leaf 13504 2946152128882889714969729438051219799409845306106253611639923724326163669712052381255694689952670040846951673674160152924625631235452033034574006670891796121501702420017104665407194005969043072347254632359519186699905816293272259315506348032 64 (-58) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13568_2 : Certificate 2 13568 64 (212) :=
  Certificate.leaf 13568 117648862771965389081883772664501391260321052616785446487298756221291522268759672997143218840004526962520916546333183742316166439573356661006997061164604753743468934142990145205521426896978222299800300058642289997769605120 64 (212) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13632_2 : Certificate 2 13632 64 (60) :=
  Certificate.leaf 13632 19130688202176959116273596238817747970555019217626782463416559002215842542150597922182708795595094271281682031169318078648345810184349663020513849954912578657886804776301290185736620295656859053782039151551918069024687928360216527177104007289877428239593118322159226458275509622628995030286524809216 64 (60) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13696_2 : Certificate 2 13696 64 (35) :=
  Certificate.leaf 13696 14925692170824448639491017697174693532478827506040525678372649297842445412152860869566229649140126827026538554479609156432523480252402674497461336953903631311967827494687911509587100660453850066403601732333958942372423340589639493545577682259734899711551561833915973119072795776963464967785858990080 64 (35) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13760_2 : Certificate 2 13760 64 (-20) :=
  Certificate.leaf 13760 1427212983162960193430411013779645520829745687384124903088955808480362619839285785325359348203589499074233046850187235648848611757932590061846528 64 (-20) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13824_2 : Certificate 2 13824 64 (-131) :=
  Certificate.leaf 13824 45298479665800360015406323387957927014073641327218373890271402184495886658089018201140751033324444955962328304026250277737878384543597266148403616994749377001038004715870211199971739419872550492853957212964453357627451871631323771159546194901833800413391880192 64 (-131) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13888_2 : Certificate 2 13888 64 (-99) :=
  Certificate.leaf 13888 166633370520574138281893607874695336679116705138570329293404409848411319196619323337956695814774474619373537787175515530766140219301124457309789259046299321904839129113703939031918334281475636415251205772238314721459044352 64 (-99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_13952_2 : Certificate 2 13952 64 (-131) :=
  Certificate.leaf 13952 1020250242646395026113216432171903310947771547886054867866032439713673969216651678821105774758246227957519980626658505466128456410911656637585694018264710578682268587639122475040469329706432368609729501862599250477680825057708058984081076508779669094947713531515422950445052592128 64 (-131) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14016_2 : Certificate 2 14016 64 (167) :=
  Certificate.leaf 14016 6988324019572961879659738743991645558892431715297744827023156021057412085055567159454347704802319031050333589297827110642544700025815231949730528207002163873211212776788278374913116886348693010900844544 64 (167) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14080_2 : Certificate 2 14080 64 (-13) :=
  Certificate.leaf 14080 1947795456 64 (-13) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14144_2 : Certificate 2 14144 64 (150) :=
  Certificate.leaf 14144 57188509443419804001805293745541764141042328703863343190643898609134345928251997535289397187685701065665714175144845186061070481457727088545772299064168804421025125927625277503739584474343207306210509336872917264370358269725879171489258446664405864762168049664 64 (150) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14208_2 : Certificate 2 14208 64 (-123) :=
  Certificate.leaf 14208 8812249080303539813337832460333808741728467718349098731046827582260998158940513234786861867017540068591281513939138928460471828843618441107546966633891648967415820697439485342748914482447406779236089856 64 (-123) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14272_2 : Certificate 2 14272 64 (268) :=
  Certificate.leaf 14272 2326316558736648378334987355698407566435512608054060732716370218020217092978856501514679349376330830437413779843265649559857201553646627323500061342601415716050428119345311388097456259156992737023494880918625533155948900417515456959896092672 64 (268) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_6_2 : Certificate 2 12288 2048 (-293) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_12288_2 leaf_12352_2) (Certificate.join leaf_12416_2 leaf_12480_2)) (Certificate.join (Certificate.join leaf_12544_2 leaf_12608_2) (Certificate.join leaf_12672_2 leaf_12736_2))) (Certificate.join (Certificate.join (Certificate.join leaf_12800_2 leaf_12864_2) (Certificate.join leaf_12928_2 leaf_12992_2)) (Certificate.join (Certificate.join leaf_13056_2 leaf_13120_2) (Certificate.join leaf_13184_2 leaf_13248_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_13312_2 leaf_13376_2) (Certificate.join leaf_13440_2 leaf_13504_2)) (Certificate.join (Certificate.join leaf_13568_2 leaf_13632_2) (Certificate.join leaf_13696_2 leaf_13760_2))) (Certificate.join (Certificate.join (Certificate.join leaf_13824_2 leaf_13888_2) (Certificate.join leaf_13952_2 leaf_14016_2)) (Certificate.join (Certificate.join leaf_14080_2 leaf_14144_2) (Certificate.join leaf_14208_2 leaf_14272_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData7 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14336_2 : Certificate 2 14336 64 (-63) :=
  Certificate.leaf 14336 50559372083585253698740761500407090332504044982759131567757313447090942258459215937171833982339267138335290231127683558258786347386448343454559701038467156668925708872500326309539813069710296949259122283945308953275776945064220655360095916737082421057085767680 64 (-63) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14400_2 : Certificate 2 14400 64 (138) :=
  Certificate.leaf 14400 15416828554194752490743417894398798766816705912208483070188722467247586825329775894866130986030938455021163650068018006115669383348262025284772704905598844346728989824894086874212567723193853740934597151785094212487920082307870019598489425759241104595034619212138151393864069106961017537130039148544 64 (138) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14464_2 : Certificate 2 14464 64 (0) :=
  Certificate.leaf 14464 66278607620856682770698477387801305778420558584547679903824533704328802514306262942559107282641297719465326715024509912481792 64 (0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14528_2 : Certificate 2 14528 64 (-124) :=
  Certificate.leaf 14528 26786110959541952839827828995293035571897995062346473358367438647997753611118172155099971046662220586941734208454841985273441150758383469392205358340060165988941824 64 (-124) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14592_2 : Certificate 2 14592 64 (173) :=
  Certificate.leaf 14592 19310154162810321121737737273174020494415804434965138805545445080028512496210601129282625307734355695961499185821301883038989277699699560353795642123688146892143884359993329970168098477294767084482194342736885623606029243195758640018240925051762723193083856645759429111517051181496502951159970398208 64 (173) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14656_2 : Certificate 2 14656 64 (-91) :=
  Certificate.leaf 14656 17368600709694945689996533252740712553572436902099882057599145366504944917864627028361752871627791216549107741323996158563653332760134935439231986810706403845280449021906063479364464870298627434785644922187108464853238312802773755326928207466218777645844545534713347454914913049403633812195128901632 64 (-91) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14720_2 : Certificate 2 14720 64 (-22) :=
  Certificate.leaf 14720 25235215872165245491784346758248772071265396785256395270711485844458070769631154538976186532301665257019848330767361797064059984964207735812644714874667549702750208 64 (-22) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14784_2 : Certificate 2 14784 64 (-220) :=
  Certificate.leaf 14784 461406680405337287332086727530596067675996206300988089574313026733142057572797224466585587113267784885298519295373369076907391015288149451641965386737920173135833957411537122685353984 64 (-220) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14848_2 : Certificate 2 14848 64 (4) :=
  Certificate.leaf 14848 3153306630002020929905437724274188562761083220294412623703015473971420930091004229135013225851611489543226376176630904966720363477546197658330993328733272522942006967462215804444938277043137866315828351287657285651357357069960053411266166784 64 (4) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14912_2 : Certificate 2 14912 64 (44) :=
  Certificate.leaf 14912 782914304905759831868405157482803365361136080234402020057537870028997101901816933811782448653052382499841651751900403908417859767333087567396919321596835779206032403866137764305422361637654567171554081048446245702563389203875253561407839044578688034863086232285559037247721832448 64 (44) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_14976_2 : Certificate 2 14976 64 (-117) :=
  Certificate.leaf 14976 8360154868529009676824522048558091446421967719682859750709436739002923805966060788515512463450461603948683412122550308171761540504211378417989651038332752497485698457373858810775684239311755814419562496 64 (-117) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15040_2 : Certificate 2 15040 64 (13) :=
  Certificate.leaf 15040 16558129876799086667840998066621784532436717240975895110718412738376689762750323958253062468275863419661533528602411473477451461629576585377781412921540898192613546670104245360321977444671906831998317832740523523779156271919203070940296686988802188196156523839979804346428836727051294407167441895424 64 (13) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15104_2 : Certificate 2 15104 64 (-244) :=
  Certificate.leaf 15104 1020804199612675137434575583214211932264968654739800520027231935632741615687574984121133660392089213384332958887688174621542034362339533537799517029082981535577250351144135401969434595708200316349804634757247273201077415969208135047042942033327224845639887596736786586835802390528 64 (-244) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15168_2 : Certificate 2 15168 64 (109) :=
  Certificate.leaf 15168 3154120596607597083991629112432235591300773742550554702335876345286333532292886264299993869430819442947858081487982723753371640988177302557518718543432058149719648949787335116161501362771228548512387568679988388636730550097204364932619960320 64 (109) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15232_2 : Certificate 2 15232 64 (-153) :=
  Certificate.leaf 15232 1038392333292068671887728628807510659085976797346224976144887763388172375844861038365914634148207452688952779944199942664552493343260288868341264074346540132068779140836588189898554052030254106007666627670120853040142088825505897879634991722733364636114685923374507310447721709568 64 (-153) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15296_2 : Certificate 2 15296 64 (44) :=
  Certificate.leaf 15296 52959900589595556597274039173546175213908480112796585323610071777287293700606715275788018393335325202064554242076039739164788992158595170180475739722875800134939865461305737784841723171039801674633262273111484884982995620201503211749249910427467461067832033280 64 (44) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15360_2 : Certificate 2 15360 64 (199) :=
  Certificate.leaf 15360 58661859621072726421937133443285455800074761524097433259726429446006452555828537462465903871762287492197336087912500103359762135138044260326872548296334780701782966349499093927190580556747705830851617014461792029128503758886384654160002807443657618597164810240 64 (199) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15424_2 : Certificate 2 15424 64 (-102) :=
  Certificate.leaf 15424 2948594028699618177228303602525360885028916872874679847538947240509140272760893072666991769096704526832896343989312613954593442175291889705481353406445014317852731078445845398750257771833058975462093549705548913735196627608063582002558795776 64 (-102) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15488_2 : Certificate 2 15488 64 (83) :=
  Certificate.leaf 15488 58194516698479633832621428876740004560458104489398976664558737127496538557642974584154350154295438698647566479710244393492594626699841838643543964217819224848047943240463381328224874654165710663598323171015622207343451786884212747489560730461486873672916402176 64 (83) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15552_2 : Certificate 2 15552 64 (-81) :=
  Certificate.leaf 15552 3231345678311634702919037063926947424003912041602034412628551511288666666196444350577532429008175366399033392296167352914630279313555280079318964961042494816143560642651736641325819713041960508073504685349072517059885670824291678608938762240 64 (-81) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15616_2 : Certificate 2 15616 64 (217) :=
  Certificate.leaf 15616 176533966332842205483111675007033826942233268169378105966853683343915847148736166068667798631419249327569155106080623485920947619160966099042223411529902227938999036512091124010536535789437481604770954744596851247032565760 64 (217) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15680_2 : Certificate 2 15680 64 (46) :=
  Certificate.leaf 15680 1099708444997198493819815741843608950013680253284424322464478969268635677713542419050720821886308912628432835488739758718186801350664736498636354445105058031222275391537726554493062270793204938576040093345076939098484257277753170645213593091554004384461972031762456999590109380608 64 (46) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15744_2 : Certificate 2 15744 64 (-123) :=
  Certificate.leaf 15744 58202024215308438532851400034435513817319416248992526168095415026887301189205593815862297564494019030028415033729430539934452633991963700040519691637495322773874696804701106745077321612175676240858091222843883739021180753352183584268302638754981618268831219712 64 (-123) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15808_2 : Certificate 2 15808 64 (72) :=
  Certificate.leaf 15808 708383171231325244090882090930675203239100547072 64 (72) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15872_2 : Certificate 2 15872 64 (142) :=
  Certificate.leaf 15872 9423413477702441665212918289219608995124673880683027809708099498029747846751498289052819329893076818943071000753874252927179217686784796772274318174285488279458343951033626503386843659874237023558565888 64 (142) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_15936_2 : Certificate 2 15936 64 (-92) :=
  Certificate.leaf 15936 506775797894782206437071999446500599165641138480702303431110259424915078706345989051511097208325000501642605175399684272607751556143551386722981022220988572952999410481828889759055872 64 (-92) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16000_2 : Certificate 2 16000 64 (65) :=
  Certificate.leaf 16000 15423215243185263595170628154326421117507538384714036429484800373085438269984530180332493655594733413650751719536225569752038422671472043090817624570870726061931203183023393228545858670620492811475876706912187769290878483177632787592193474378959187343648947489460979247060113590236518870183937900544 64 (65) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16064_2 : Certificate 2 16064 64 (-126) :=
  Certificate.leaf 16064 26807199617953874071637482186032018466874359313506811063015205275242566584204248427283846338214355912095661551095206758554017405717516987977890256161169436894560256 64 (-126) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16128_2 : Certificate 2 16128 64 (-144) :=
  Certificate.leaf 16128 19161344309331412412580638123689993810929815268987071091251015157632393977552851168537698841827218017306384668870228237539091547048891071043038922333485283927181059263961111189401333350007609069265269122895938178447331512087851633102515027297880943412158830530974282432123495568897451037875016564736 64 (-144) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16192_2 : Certificate 2 16192 64 (-17) :=
  Certificate.leaf 16192 19970537804429169214083684011068341175341925427676780345686220295467230756654142789372142338665159435729473206256397435555792152428430053405746354173201337384927056534297120065853365772548609381220511403123667191085345470837766685403386318451833500432014998859453296671062819653487770493958041894912 64 (-17) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16256_2 : Certificate 2 16256 64 (47) :=
  Certificate.leaf 16256 176644279378104245229086249571182445218145430431559808213887949683219985568647935855440465222252413833964795000875084520333938877786370068076980645920131916354903888050943956548318713705513479622606800568193552144326983680 64 (47) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16320_2 : Certificate 2 16320 64 (-20) :=
  Certificate.leaf 16320 14935910873209266404926698325465442145937092856493955220988091747719029131370544460573732041837026548636425712869152587423046503450347523356903480868890535578497201094978366946697647179056567711594229027394397730119690230607299792257723492684019074063991689915248996852711893707628370590650058407936 64 (-20) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_7_2 : Certificate 2 14336 2048 (-343) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_14336_2 leaf_14400_2) (Certificate.join leaf_14464_2 leaf_14528_2)) (Certificate.join (Certificate.join leaf_14592_2 leaf_14656_2) (Certificate.join leaf_14720_2 leaf_14784_2))) (Certificate.join (Certificate.join (Certificate.join leaf_14848_2 leaf_14912_2) (Certificate.join leaf_14976_2 leaf_15040_2)) (Certificate.join (Certificate.join leaf_15104_2 leaf_15168_2) (Certificate.join leaf_15232_2 leaf_15296_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_15360_2 leaf_15424_2) (Certificate.join leaf_15488_2 leaf_15552_2)) (Certificate.join (Certificate.join leaf_15616_2 leaf_15680_2) (Certificate.join leaf_15744_2 leaf_15808_2))) (Certificate.join (Certificate.join (Certificate.join leaf_15872_2 leaf_15936_2) (Certificate.join leaf_16000_2 leaf_16064_2)) (Certificate.join (Certificate.join leaf_16128_2 leaf_16192_2) (Certificate.join leaf_16256_2 leaf_16320_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData8 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16384_2 : Certificate 2 16384 64 (94) :=
  Certificate.leaf 16384 3334719437219806271865343359998920048544608368132078399002277766239497261125118520747123679156258838856685876167385032924715237833782763550124438543620630394394473266408226747891500073544848554190882579455538515560284827866796898543055405056 64 (94) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16448_2 : Certificate 2 16448 64 (-36) :=
  Certificate.leaf 16448 138834483114540122296300817709243531149251815068781363034803310000341820053869023968448073217784534465379875301440916547154302698153938396553026968382362060412459476787168149382362648109525949396210866165896901337987153920 64 (-36) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16512_2 : Certificate 2 16512 64 (64) :=
  Certificate.leaf 16512 20134675711485304570329217968383799242829589899676235025093590331373898624615442694050557859929650435424808006317736849885540336594862270883691038701241335704080796373491191610351370721949131644483219252778519965679007937457883195094903568920407999889896184372854673883808150124787394400040276459520 64 (64) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16576_2 : Certificate 2 16576 64 (1) :=
  Certificate.leaf 16576 950867132619811083112982764122748490968833914454411934677225499047268978512225340005115200516824564258526827911237716019565349658570375534677118320935316523595329168300354806193195738822434866926731757655891121165534589683769599039599917952384230345297670149621381620452550508544 64 (1) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16640_2 : Certificate 2 16640 64 (32) :=
  Certificate.leaf 16640 49635947513642275570454309103859451738562698552752542632745931822027138576257050437094302527913889732466299682740736893353791688425265688164984244162534152915093048922812872295727480242027298952451288846173092021053312148631226563422920097810012540785802608640 64 (32) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16704_2 : Certificate 2 16704 64 (-1) :=
  Certificate.leaf 16704 535449598837557505435542505348335224463066987640221330290927289068691577851725639429685858829149752669378229861716080769799425337543949256374654643347125077886929435258946882992340992 64 (-1) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16768_2 : Certificate 2 16768 64 (57) :=
  Certificate.leaf 16768 16077212195813600582024278497688427911557104185261367261517958954839019185285578376961518996910757921127045572610834458488485818074186218630971894937031699629988960897663257515192312659814063832431658543785729343578917277307762454495839729175245636984616561468410690187604188928138703923812686102528 64 (57) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16832_2 : Certificate 2 16832 64 (50) :=
  Certificate.leaf 16832 889204797810756191654192263725770080598330957796849028485114422226587866848582996189607256585843478147820584082592421370903614742246684927800481715576089945947379807364477588386973716872145160474776133552150148008098779014282501170042407980304550974303818178441812706018163949568 64 (50) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16896_2 : Certificate 2 16896 64 (-31) :=
  Certificate.leaf 16896 8896867242957105969933062054059191066440369060785743510528581525182410430892963130124136834287824441949693550406805823426187168319666949270110624383697300213634522740774088039537763433953542264871452672 64 (-31) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_16960_2 : Certificate 2 16960 64 (111) :=
  Certificate.leaf 16960 21261926318310514319952737276707005664944486371570181444531616079352710749507098468495051401348907239988895807324803954933467658582915584857372845737264987654138281405547245960752553725962236720137155714502394672101948702193743338508005672958448905785411636572940034723185289487383908998014939693056 64 (111) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17024_2 : Certificate 2 17024 64 (-147) :=
  Certificate.leaf 17024 57278599645365460404564947637887875223378069818985937233084033401823497507003428315784766110068638270184042889369711756552474427899717267970566129172646710059731918818240013682874086106118758002957010769787718770380352739908745314086677878172546233102298513408 64 (-147) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17088_2 : Certificate 2 17088 64 (62) :=
  Certificate.leaf 17088 2509560790816980066988823614778744866433341430968046184939173872789916663677549668030946735145522491256875597039480284089339186809249412492298862448255751434681653023575811165207608519225073113533070186500745859029123222984017400236001460224 64 (62) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17152_2 : Certificate 2 17152 64 (-32) :=
  Certificate.leaf 17152 1065432357708616605761572189060200237131660575644684622262680610332857860317386774977330689830478340321653096912595991487295577957404687847020420073709480061028303413287698802062494598343085724807576509018921694668549630004716576524488689395307933940306718884210824095853780664320 64 (-32) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17216_2 : Certificate 2 17216 64 (48) :=
  Certificate.leaf 17216 7756166569729703540919631311789461141437176052320019716454760704528036517471393638381215961944726838329867076261579255030694871070964374678711437533747231853330873834071999958558294445056124646158499840 64 (48) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17280_2 : Certificate 2 17280 64 (60) :=
  Certificate.leaf 17280 21268313007301025423350037669388723548405545670634045988935108510790064788556503163817909358974775105771011374029960861292224829981477437754402254017342516999416366426955289970807228200461830604636041563842427932312060674209508426625336977133985904106674127583136777520944663995089546070573291929600 64 (60) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17344_2 : Certificate 2 17344 64 (-106) :=
  Certificate.leaf 17344 1100608625067403674667878280246797690776627082819444304983622910796714083628525779520703811005484061339536633236923489222111390536793433110077896167473790122194274495042559179861121332499054825839859641451220711522693406415333022543453833860156548042475841709675776417993590833152 64 (-106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17408_2 : Certificate 2 17408 64 (97) :=
  Certificate.leaf 17408 10105441848772351217134185792002637555788444064774853753161971762950425990014675820985734613178332033733019181820069162770716829513700191635173880274790100784742835089616483165214849605700517795540762624 64 (97) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17472_2 : Certificate 2 17472 64 (210) :=
  Certificate.leaf 17472 403961824248641041062680581167621555490360097656039111022297180617705462610245483279206029051168810328117752615082078069299824603505419182134303037889443232841622631838711509466218496 64 (210) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17536_2 : Certificate 2 17536 64 (26) :=
  Certificate.leaf 17536 16568348579183904433276678694912533145894982591429324653330905780257968287636855799105556540296422004305599418472707088307940186081332846915810936000845265630702492252133130702246650600218559070524995754769294945034261199858733767378084533827465961873609707731478752948262509303045629591583079792640 64 (26) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17600_2 : Certificate 2 17600 64 (-25) :=
  Certificate.leaf 17600 968732244782344673226815385237201528448440610487709216875501364089083382565251420526621151706260971014913364584781215199076554159874712622351652003341470882981259471637195145546374045013535085079010871657873345842253780197781582476991570097576950171511447010744926328182043312128 64 (-25) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17664_2 : Certificate 2 17664 64 (-23) :=
  Certificate.leaf 17664 3439924620990524187505580279426498487299608369738442062299149785735020980428715861603822346180212082149165608936361456699143287584291406463653636242267655148762024252280419546408222974638786965816300691381891004552381241978568565846806888448 64 (-23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17728_2 : Certificate 2 17728 64 (-8) :=
  Certificate.leaf 17728 21751785363882715950525677395394767322600081608931460143518001274536500036247417008801311484399419746464264017478242560966148253762786910948444231755736692658007919895534944493994092910929229175008764833322765592439192239230002135785837415257089854568232327215592202429207368473192746297788002205696 64 (-8) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17792_2 : Certificate 2 17792 64 (0) :=
  Certificate.leaf 17792 185116321254228897719933576097796328808199492167114540787938155475808067059731531355158086985238103824877488597369936510068308768384004994109848388194919697703184332856138512575505229720703351166923329099274696304950771712 64 (0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17856_2 : Certificate 2 17856 64 (-114) :=
  Certificate.leaf 17856 58721919755703164023776902704849529854965255600845829288010359559697613424916975611637655720745706978152177399557969952241592210719149650711751704483470159205076929137477872228297370286415924543678136714305012922477762835277090513314921759336246472239717810176 64 (-114) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17920_2 : Certificate 2 17920 64 (50) :=
  Certificate.leaf 17920 21912091257544544646898733610635644912640007256057299517019111644976745049460822762651378255602447606792197440925300737342629188899104640567089036381417168437805738262541372552824641535820686743842606124979905363752816005130303372229576949591484828208859514533179266790523859428177872791482974928896 64 (50) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_17984_2 : Certificate 2 17984 64 (44) :=
  Certificate.leaf 17984 924727288273468330136347824313810422563595434793288973321221084112056042349367412110276066509025170651798465142777751134815428343677403317856673951246646418663731328168223970702736967584757538051217786431301320841628596154888033242464854717577941242006148620764069945502028791808 64 (44) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18048_2 : Certificate 2 18048 64 (64) :=
  Certificate.leaf 18048 2898942065759472777970628924884492144117981487212139170449492417033092547791861367054292193382288085610392003095401133443658008045058513023269693329392606027622564338493389890591048681386827356477265521731890386092511359092329859625485139968 64 (64) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18112_2 : Certificate 2 18112 64 (-143) :=
  Certificate.leaf 18112 995287556853397509694469688327871062841576920289141417352395915420617583938644838666146470625443097335657177295403240110466640974473306745777198530553698218690641414233459868345713969986464217806280581320444669686204684908804258691103184772086877650671724690256594683983476817920 64 (-143) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18176_2 : Certificate 2 18176 64 (19) :=
  Certificate.leaf 18176 1135992626288545785384562752233547889746707849208584800204019700409483887215338491076369652234558499719760901445417428709599902598352297862970344121905017440558855289147803066513413051295862851082841354433107427793639834880714906216798818996104962472796787267207659803163033075712 64 (19) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18240_2 : Certificate 2 18240 64 (84) :=
  Certificate.leaf 18240 16570903254780108874635598851985220299259548929042682038987546190430982480664718316505007409575019034817295242034805739063772194449327531906773697378813003778558313656126265662075027782694139587743868413169581294211598458878645702033725647002789738351862552697560872984186109109136015509621561098240 64 (84) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18304_2 : Certificate 2 18304 64 (-26) :=
  Certificate.leaf 18304 2691787564640341563034920638661523380756557101061854038871359165643122475218247446394358530111574723449675613763707480460269011155205003339685292854553320553320114188943587799121392728653665195951733155271243169983957766251825841013744730112 64 (-26) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18368_2 : Certificate 2 18368 64 (-71) :=
  Certificate.leaf 18368 166986372265412665469012246479970915162035624377551776483992772564147116453835587806297421550740417260275978953463735840292281617534189926003593164834450494556313824602937135443673980442564237707281017729611147822386642944 64 (-71) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_8_2 : Certificate 2 16384 2048 (410) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_16384_2 leaf_16448_2) (Certificate.join leaf_16512_2 leaf_16576_2)) (Certificate.join (Certificate.join leaf_16640_2 leaf_16704_2) (Certificate.join leaf_16768_2 leaf_16832_2))) (Certificate.join (Certificate.join (Certificate.join leaf_16896_2 leaf_16960_2) (Certificate.join leaf_17024_2 leaf_17088_2)) (Certificate.join (Certificate.join leaf_17152_2 leaf_17216_2) (Certificate.join leaf_17280_2 leaf_17344_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_17408_2 leaf_17472_2) (Certificate.join leaf_17536_2 leaf_17600_2)) (Certificate.join (Certificate.join leaf_17664_2 leaf_17728_2) (Certificate.join leaf_17792_2 leaf_17856_2))) (Certificate.join (Certificate.join (Certificate.join leaf_17920_2 leaf_17984_2) (Certificate.join leaf_18048_2 leaf_18112_2)) (Certificate.join (Certificate.join leaf_18176_2 leaf_18240_2) (Certificate.join leaf_18304_2 leaf_18368_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData9 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18432_2 : Certificate 2 18432 64 (-74) :=
  Certificate.leaf 18432 20147449089466326777123818753747235009652421587743021953360111662845071767047988113779810130766361901691653048858231551412285715926730733781983273884918629346798905861742662199111060394372066965483644987914555781650850630313799902988717115881130880474343992043713123666610858077599058471242186096640 64 (-74) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18496_2 : Certificate 2 18496 64 (-11) :=
  Certificate.leaf 18496 960111289494610440788163597141273609199560635076292505117207832583058600547513448603343805305883871607511498869721737575213159050126976004407112491743133558552251878078416531653420859297149814402415854394139250216386829038914768009801599595955209060103326247010904103897117229056 64 (-11) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18560_2 : Certificate 2 18560 64 (-9) :=
  Certificate.leaf 18560 1205791204039839811810947084405147163376477524712489238603398356223391957276626562640480159059111895551693629320735389153797913937256372746810480206005499978080438569076132417700704308153781487271786493575126411214011959197504964540385434974750248363189466062986782698219642028032 64 (-9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18624_2 : Certificate 2 18624 64 (75) :=
  Certificate.leaf 18624 457759645237375477114644181556648758069306617362338517549911557217944242371531011572164557692637336931613267639803704164976941118275074875425083786713553814608326697180289521957208064 64 (75) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18688_2 : Certificate 2 18688 64 (-73) :=
  Certificate.leaf 18688 21282363723080149850824098533288502891861017072477040529756602163115267799279836660528689370915551829568050673980488486084765936347916710898179654986958539974183535692719689047553126882542807238477743880038144574509897450594655001751074089996823613263383485885355712432319871803856910954656895598592 64 (-73) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18752_2 : Certificate 2 18752 64 (-38) :=
  Certificate.leaf 18752 189368889149080529937368435525964042183694696936537037545162976729016043487053107530175007337466918079281537011540433304327194362491327200390603513215250181052531312285304889052178661583400118742302317761582580122345537536 64 (-38) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18816_2 : Certificate 2 18816 64 (46) :=
  Certificate.leaf 18816 65844676347031623366962038568463937302134787515225920768433516606683660119951971694552761146648796375732243025259459259901541788488803824527278892881685288206128424974583511054530898942702749838752382554523964982686554238591406434444510296098034891330307489792 64 (46) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18880_2 : Certificate 2 18880 64 (28) :=
  Certificate.leaf 18880 556537566630972239212560619446186301620072609508698516946016082421303853272060729031678230506299737496089592220165851321054409271904631482114952295874418139491032869336189452853182464 64 (28) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_18944_2 : Certificate 2 18944 64 (-49) :=
  Certificate.leaf 18944 1021912113545235360077293885298829174899362868447291824349438822818205329513794171846452820363187949266482590031608375547388976861431810572238760182724003193369007242048811363317134731550536808211208431710260521509933163768480079250983981214699652798085793301820802174240828686336 64 (-49) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19008_2 : Certificate 2 19008 64 (153) :=
  Certificate.leaf 19008 22566088210172881633681477462313797457555601723189126820451040549450882488129954347641574334320415112508715735790673099025689008462051470340767090287615344779838326731149205262786718963541457766596134690639373093136931354646118639805016741005435272178078108674786533125575423167207370843155448201216 64 (153) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19072_2 : Certificate 2 19072 64 (47) :=
  Certificate.leaf 19072 3544926313109848064624269351814565168919685740780770205938202185358746664471498397886325367898038071346655594100735588537219417395495190410841975223072180933166525043149532794668763894034630012193179861025523923911834541430209032686399127552 64 (47) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19136_2 : Certificate 2 19136 64 (-37) :=
  Certificate.leaf 19136 189401983062659141851045797914970148827386996052873673086139333796668053595260147047398055806748443097624339459659328339378506399180520125770044995574625667824774019164257409638375727329697497295299871518121427281943461888 64 (-37) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19200_2 : Certificate 2 19200 64 (30) :=
  Certificate.leaf 19200 3519591602511290268691562395395351405621818235558348008490881890971514438504111258811127814810667385745048885156024373186286960534114277881141379351345869173089311338623975452843787431829035859232254327313394932008679688447199554858454614016 64 (30) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19264_2 : Certificate 2 19264 64 (-131) :=
  Certificate.leaf 19264 162811023502244461083874599226945713419300514021143231644986676325357269344933681564785942888314755166057052681386700757800382014754151816463611448492382252717208911910146366629250899179281542884606659341421361323678105600 64 (-131) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19328_2 : Certificate 2 19328 64 (-26) :=
  Certificate.leaf 19328 64928759293917449938905557329611807965227387244995710437421723345174999240201163758384432033955327582100890243896415724416208429628354215839953628034338483075233814752146811092966462090884541532404769801875710416705497052925121176265536921286992685559718084608 64 (-26) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19392_2 : Certificate 2 19392 64 (140) :=
  Certificate.leaf 19392 3132855719036920058489879096803256970709956711743483515836895066863268817255639225618161422890168152345091074283846990498608970207661748764460277717158909765946493884175206318400972674748629425095955959077510101982775977756037981132201918464 64 (140) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19456_2 : Certificate 2 19456 64 (-99) :=
  Certificate.leaf 19456 183842205581452338653927239881879787721414018038915879834442586382560722595806296454737527912034676515829063836847862713479675851081523217450884545932689091523197248254178612579786220537651180884894450539004138636481331200 64 (-99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19520_2 : Certificate 2 19520 64 (2) :=
  Certificate.leaf 19520 1232554249973247690024111069136682430763562749584076058640737975753086791255287725902348570433984652184807568949900361831695641090683948248229257193618127156915658341965636511971892932142616497423803503546210642523163612179648992990913210142295772657968690581597096334161981997056 64 (2) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19584_2 : Certificate 2 19584 64 (3) :=
  Certificate.leaf 19584 92555582380269064579037110882103954611599644732377858370402617759181170069865719473878554871687362060899497493130147654533120 64 (3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19648_2 : Certificate 2 19648 64 (-54) :=
  Certificate.leaf 19648 21288750412070660954221398925970220775272432916510433993892439796251195625823360918339932520751288926333615368722068957494736989469609301527861161864922795078020891438975157352345245633673538756346073480205163003773055536526126164085055467428963225563279202917788247723719796101147861217621309390848 64 (-54) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19712_2 : Certificate 2 19712 64 (-5) :=
  Certificate.leaf 19712 9435373642035101192646873002113655966815401985621069474650980292678747893034976779211937197190740173875762739341187161594009535524878635596045417224939385056426717606321358195299731216754505738792992768 64 (-5) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19776_2 : Certificate 2 19776 64 (34) :=
  Certificate.leaf 19776 424822865409382595506451944138600166433145325393914174656262388403141641144786620626918188393778366062092461582981578632273158600672452966290807524813035707040297792731285478849380352 64 (34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19840_2 : Certificate 2 19840 64 (115) :=
  Certificate.leaf 19840 3648300072018019633570575647886537793460382067310814192311532842352647144110516863838867102457448153734882168642406245463077312635982640398344658337908666835387655408364968643577097384848894782365149917379831532005542839229474448135008747520 64 (115) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19904_2 : Certificate 2 19904 64 (66) :=
  Certificate.leaf 19904 1241521428364906992038612326634053238335690916779083803000112919393132062251711793197631836875058651779673113354704618700906338933386035618871873178893488945122768771646700420088870660334858601494441076107454577340466059669289836920779341651528088695122194967871569921231783198720 64 (66) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_19968_2 : Certificate 2 19968 64 (-82) :=
  Certificate.leaf 19968 20155113116254940101200579224965296469799140561307320104515077289021840772021044730362890093357214680565203454755996233900421901046995954492991871377274455037619514293702774980604385928984061699650520553045102512376216810718498025862140489563829280859424552969267979650704303939344438741266293850112 64 (-82) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20032_2 : Certificate 2 20032 64 (4) :=
  Certificate.leaf 20032 1039777225707768950191126506413282212378969564480589106547714687860019733566820252367958771552624356022869126705151874726900181362736146157057355717096177754027633468627885797392734285913026650289237115712267774207811491311643191026699123796460938163777295001945431576807129219072 64 (4) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20096_2 : Certificate 2 20096 64 (-66) :=
  Certificate.leaf 20096 62569522130465572891637121023798023996387532392539949850557782997463462100759331861960703447518158323443587448189326176510193094054263190425381092599486464472874441098708358474234991097443090282693363197927481807482406628240035831157172387674567467964993372160 64 (-66) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20160_2 : Certificate 2 20160 64 (22) :=
  Certificate.leaf 20160 7760950635462767351893213196947079930113467294295236382432527711901685267829124644480448785976766762362761365899982960874034991259886877166829837682730139789049773733678174556552497060373294168650022912 64 (22) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20224_2 : Certificate 2 20224 64 (-59) :=
  Certificate.leaf 20224 195050010980075576844944015599379404554531092386171352820089150855800370979823246872796498176956883339564624770342049129885919887053174102515992631463024568315034308966404489706143657361409079132950101142083239324420145152 64 (-59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20288_2 : Certificate 2 20288 64 (-55) :=
  Certificate.leaf 20288 64951281844403864039595470802698335735839264818141233615687116780446132144177572154518899443730846143004667169517660918148837769270200456875704866687789470616231067960107044598629480018798027072108875079069017718822971352587327243096681038809959907855903490048 64 (-55) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20352_2 : Certificate 2 20352 64 (-136) :=
  Certificate.leaf 20352 10196040093592247138035867088634008487135634212722927402533393965588745695000699210352690479193889776981416300632722582544254281213220296295647311839558478665350142321607320384558853878467334921953148928 64 (-136) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20416_2 : Certificate 2 20416 64 (-21) :=
  Certificate.leaf 20416 22748108846402448080504538653742757134780953278140840548236072857961156212668403870441162500773343488448063766942863454591939294806592966082626502755618920169266547858934966373007251617069026883159123903944725875466443261164376633406582298780995933898745172558301393986453483737007481233075488161792 64 (-21) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_9_2 : Certificate 2 18432 2048 (-260) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_18432_2 leaf_18496_2) (Certificate.join leaf_18560_2 leaf_18624_2)) (Certificate.join (Certificate.join leaf_18688_2 leaf_18752_2) (Certificate.join leaf_18816_2 leaf_18880_2))) (Certificate.join (Certificate.join (Certificate.join leaf_18944_2 leaf_19008_2) (Certificate.join leaf_19072_2 leaf_19136_2)) (Certificate.join (Certificate.join leaf_19200_2 leaf_19264_2) (Certificate.join leaf_19328_2 leaf_19392_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_19456_2 leaf_19520_2) (Certificate.join leaf_19584_2 leaf_19648_2)) (Certificate.join (Certificate.join leaf_19712_2 leaf_19776_2) (Certificate.join leaf_19840_2 leaf_19904_2))) (Certificate.join (Certificate.join (Certificate.join leaf_19968_2 leaf_20032_2) (Certificate.join leaf_20096_2 leaf_20160_2)) (Certificate.join (Certificate.join leaf_20224_2 leaf_20288_2) (Certificate.join leaf_20352_2 leaf_20416_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData10 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20480_2 : Certificate 2 20480 64 (-90) :=
  Certificate.leaf 20480 65904736481662060968801807830028011357025281591974316796737363384029782267099802929371324715240200838435158219453621872636644525525752786420423905817184865000649612058357947498883981423742661167802678898756225238606380337591339193645604057608738196573013409792 64 (-90) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20544_2 : Certificate 2 20544 64 (75) :=
  Certificate.leaf 20544 3725932137024845329541079293460273140433365627490364941920638444012436579115015967698895983824406709701631062712578205339484373727017992389570710733586959782226633767117358598799406842500162194604106123213137319449931214112544548438763634688 64 (75) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20608_2 : Certificate 2 20608 64 (-3) :=
  Certificate.leaf 20608 27062899601198419022301128026996202201431211239566548902904330250170309696699444319913307439709713771359455884101916025175720973875618932836283839659270738588729344 64 (-3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20672_2 : Certificate 2 20672 64 (66) :=
  Certificate.leaf 20672 154427232062329440389806932351650724449435950828164975656417748555261136450103194531962222734422752842170309449650308482924171798076102106668872685626166505240641035354280683342080044748434173474462299885730262860896927744 64 (66) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20736_2 : Certificate 2 20736 64 (35) :=
  Certificate.leaf 20736 68275234920357145066415200872385059210984469683637572538432986534443062088350541632489898617377063330010148140799870863798338557615063085726075923076267805836730488403173630946997351294843730338788052198236136762077141799697437863314191521445384320221400006656 64 (35) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20800_2 : Certificate 2 20800 64 (33) :=
  Certificate.leaf 20800 1276697695723694060944918417820650691981433948095563136718942238543839540043656620550002224288901365869113279097821805453398113033600184639847405284936608241935477087031731807862901707153633011079384227207707312963154979073381369575351199652144103770564643309139875157351229030400 64 (33) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20864_2 : Certificate 2 20864 64 (-107) :=
  Certificate.leaf 20864 1233385185422667857006149795700145362739358409864694536882518248545729321676358706391720940256749136219988338097507036005644909078667037653558543188989640314445738946368351204173193343468039310559692814448690525948960818650265505446737689887942256912200132857043073420354287304704 64 (-107) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20928_2 : Certificate 2 20928 64 (-91) :=
  Certificate.leaf 20928 64487692680225173800394751815000639124452686968691848004178986291803314465008545563341266753255401478643866886291823747533124517150869694057715508822810125348451244333325205413677303368460286805475546211472804083009159029809079689900203217137916334054432833536 64 (-91) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_20992_2 : Certificate 2 20992 64 (73) :=
  Certificate.leaf 20992 69010627991872632062259817579620897182302355886276418383016868573036381022700959982795717289193102834158718872117650573492224 64 (73) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21056_2 : Certificate 2 21056 64 (63) :=
  Certificate.leaf 21056 176909030686733140619425228525139129080334619860795893606859642768801605262764022760453782530169176434190252918100268342845155965323634006677919136756829756625171055068782760216132907701839476966947315063168298730985095168 64 (63) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21120_2 : Certificate 2 21120 64 (56) :=
  Certificate.leaf 21120 3778025999781719191057328135575282966973559051883457974424196328045236858743463049305289340879714689492311149944593210322903627294783418294198225903097301202121328616270511340830633381638954743885946723107474867041310881358609966464135266304 64 (56) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21184_2 : Certificate 2 21184 64 (63) :=
  Certificate.leaf 21184 601906684120417158286717787540263977272250696828479108767338825315362115230495824642213756076569344910538829380562669943355709140759144642586682550147390008287943632603211120513122304 64 (63) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21248_2 : Certificate 2 21248 64 (-15) :=
  Certificate.leaf 21248 1394488354652415047816410200533980462663458551942142389036941543563414874940296422595523599940420133004329275964280669234930118629463194119176192 64 (-15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21312_2 : Certificate 2 21312 64 (60) :=
  Certificate.leaf 21312 1780610390615266503925712372541783900073064379439686379856355992244812331677576578456377600686895650847251747318257201107265793983850429792387072 64 (60) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21376_2 : Certificate 2 21376 64 (62) :=
  Certificate.leaf 21376 1040054204190909005851806081934436523037568117907461932628308112124233910373843912531082894826879184034596049754354099520380975230973422701052309727676118214520778702381346194806869877136400720285430663162169735590194352803249668859453998563108494753893370828685645360356851777536 64 (62) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21440_2 : Certificate 2 21440 64 (-11) :=
  Certificate.leaf 21440 56860055582159598366744055596363234153359939221645552410925045323246605414471240835695180025723188565702762842910949783665420606116842092178883197618026150134142634928307020637192309391380793580181805152261256262725795197817244721470733628027808124111543074816 64 (-11) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21504_2 : Certificate 2 21504 64 (-72) :=
  Certificate.leaf 21504 57338659779995898006404716899451949278268563895734333261377456596949598559504382169448345391657280921230831321523187970754007799963883464428167309121992633917859836162366867539181306667719476263798646258456591185485633356589897018262350693305838410360418205696 64 (-72) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21568_2 : Certificate 2 21568 64 (34) :=
  Certificate.leaf 21568 3237857411156243935816144226460903842321793177009626051475354210555276602100469106568246856666169008452646734052962694370404513113861164434416254168576063436621765580924985505492815306609681519799251395661591580081599223401192550127789604864 64 (34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21632_2 : Certificate 2 21632 64 (-30) :=
  Certificate.leaf 21632 11254514637032615315351384833298200360975146746697206712698473396197474401512819669581942966268855521994713196287913153540886579979635500609835811246643192224518096386034527594377811456210046524111978496 64 (-30) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21696_2 : Certificate 2 21696 64 (24) :=
  Certificate.leaf 21696 23884300817814373374884278511820368593671831931681537817462642952135812198471567733811223371369000046799579058315917238510252298733269464033356834653788993115766250396364168676729800122123697968207288914137422127113995012846795418659928501834268216814874393089760139690691723363138218695348145094656 64 (24) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21760_2 : Certificate 2 21760 64 (-69) :=
  Certificate.leaf 21760 22758327548787265847191469579618707195359201045408868491067531005740426556635567080045525211286050570150868091716891263143963308460144045831655787077122926003343329082861131940225667127276772749951737381707089136349427031983801848492143614651091941458486300129296816419195523237990063109683286114304 64 (-69) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21824_2 : Certificate 2 21824 64 (80) :=
  Certificate.leaf 21824 969563180231764840208854111800664460424236270768327695117281636881725912986322401015993521529025455050094133732387889579518935764586542254336514035081292015975953904350536556679080012743353700081560738486110541406496413698270772621939030947968913868609059899899127077891890741248 64 (80) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21888_2 : Certificate 2 21888 64 (15) :=
  Certificate.leaf 21888 3238060902807637974130116016230835409467689012891643248176024848029048681818890142699053058780109963451107197802724380966471538380846079833507531034778520953251804394282721458009209622404389559913639299221786469231929234962163749792717471744 64 (15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_21952_2 : Certificate 2 21952 64 (-120) :=
  Certificate.leaf 21952 23244354580965160814474779165112236675847964359535512711355266204320744577462902442462027481338383082861790841012604345033389155918685562320950736291733746661786004099247777443031304470933298541385810435788692693967911848619557088315967844119824994950927299094323580886527055599684776428932742250496 64 (-120) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22016_2 : Certificate 2 22016 64 (40) :=
  Certificate.leaf 22016 1312220186186406199427073978408691033942971678988372660071421629747689395375467980320924527191529559057763810976690237214446050007627286744093994373790031734663070594514700976876887904172739626382448111681060210966188673844243679252232306886833508954517455933790847782017856176128 64 (40) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22080_2 : Certificate 2 22080 64 (8) :=
  Certificate.leaf 22080 65934766548977279773578164492204169425584551799655580153359884533691962501369103156189675226273607709585092371329559454179605016774596239320275143353319413837596114273231794687211400419898860889616073076235368321063116154338983365658875145376143173775024717824 64 (8) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22144_2 : Certificate 2 22144 64 (15) :=
  Certificate.leaf 22144 3856675523045515079836324211766700131332985285449049291742664391801644142100719780287992849640263408525821566439199835398397606458261840655109849190904300151035990838698900194683186084533601894481844801635923482486583960114691344221272539136 64 (15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22208_2 : Certificate 2 22208 64 (-24) :=
  Certificate.leaf 22208 4668887899116018989670148273987457625511952641829204121094958530277834392466994250705525439567994508279808 64 (-24) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22272_2 : Certificate 2 22272 64 (34) :=
  Certificate.leaf 22272 45222288134324433540052615168 64 (34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22336_2 : Certificate 2 22336 64 (-51) :=
  Certificate.leaf 22336 24370327849992268343418838394899099521280577662622780437969343256614122038379697231877878419558657634903267105547879165582681082874667134579952070968947971715986794800260702789528348861951509789653470054145311489740339277789151924335125006329449534579195184523292974355110648313754377289313988640768 64 (-51) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22400_2 : Certificate 2 22400 64 (12) :=
  Certificate.leaf 22400 58781979890333601625616671966413603909855749677594225316312614140166950272475161625302199286230816574057259728184153290445974094166228693837853549501885568040081661984984973081618676852157873304750126230426422647773629748507826398319031986169170507298047524864 64 (12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22464_2 : Certificate 2 22464 64 (47) :=
  Certificate.leaf 22464 622443544377339885155605368646891716250113077204460232018489207490042025824480803632402931197725744837929903673653567840167274905854044404454320635911281030430386597935632731487600640 64 (47) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_10_2 : Certificate 2 20480 2048 (212) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_20480_2 leaf_20544_2) (Certificate.join leaf_20608_2 leaf_20672_2)) (Certificate.join (Certificate.join leaf_20736_2 leaf_20800_2) (Certificate.join leaf_20864_2 leaf_20928_2))) (Certificate.join (Certificate.join (Certificate.join leaf_20992_2 leaf_21056_2) (Certificate.join leaf_21120_2 leaf_21184_2)) (Certificate.join (Certificate.join leaf_21248_2 leaf_21312_2) (Certificate.join leaf_21376_2 leaf_21440_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_21504_2 leaf_21568_2) (Certificate.join leaf_21632_2 leaf_21696_2)) (Certificate.join (Certificate.join leaf_21760_2 leaf_21824_2) (Certificate.join leaf_21888_2 leaf_21952_2))) (Certificate.join (Certificate.join (Certificate.join leaf_22016_2 leaf_22080_2) (Certificate.join leaf_22144_2 leaf_22208_2)) (Certificate.join (Certificate.join leaf_22272_2 leaf_22336_2) (Certificate.join leaf_22400_2 leaf_22464_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData11 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22528_2 : Certificate 2 22528 64 (46) :=
  Certificate.leaf 22528 167129779224253317138779193413364118920721435318387989405140159974747042487841163565718526718899344019951516059499035416042492243489498437996042223605280148491936392403737471104099247460021839617289327337957144567054598144 64 (46) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22592_2 : Certificate 2 22592 64 (-29) :=
  Certificate.leaf 22592 185381072562857793110272555051753012670388681596350626180877224406826444606329723388040592431835306761165678016873596919573853667729548873050945340558899519483117036140849925901526812427887394922528778707701133473910620160 64 (-29) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22656_2 : Certificate 2 22656 64 (74) :=
  Certificate.leaf 22656 21952966067083815707540639764868880650112726933016481074351376744061215526615622151980557651935367667261416528284823256017138500812213782641496304046030657100320119832907886948363441812615445263601522180556988549747934457415900508793846542618251750204725581060256964856645306309171986259441166057472 64 (74) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22720_2 : Certificate 2 22720 64 (24) :=
  Certificate.leaf 22720 1321464343061205557102254811427216152176651877438586305612972616497311189366149698271603673789120115515310244833343454292999810587202450328631727199135321198720978228372739912568901638266076032395142769183807495360705576050414754154359439738654782324141782016164995348538150944768 64 (24) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22784_2 : Certificate 2 22784 64 (37) :=
  Certificate.leaf 22784 33970313925203119562393636466238292707793455194053143952280314538510476732179633020807443930620394636214051250994515196379537415176837817573646327518017038015528960 64 (37) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22848_2 : Certificate 2 22848 64 (55) :=
  Certificate.leaf 22848 72571411425640634773016195863640231449870124111046275937296914460806978000058803304873640684576773292972547426448957172602027073952023278465132426825315930216692988832821094621324958929910070116495133851157482331177548443905108386048955703309456533071985639424 64 (55) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22912_2 : Certificate 2 22912 64 (-121) :=
  Certificate.leaf 22912 23250741269955671917872079557793954559259380203568906175491855637362747679324085874456653785884141184551311795045060070287607807118433003069064635528509519655376525111495464136308194691126796046398285449719167238477847915140705988861480424571113347567770140722586831600330027491577614139790374993920 64 (-121) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_22976_2 : Certificate 2 22976 64 (-28) :=
  Certificate.leaf 22976 72115329778290749234045448033638044095722409934252033961921551642605634113570375165347580082982160008675992784062142439519621667123495023842116541098838642019559192026287978348641140337990670286496591896258958800256610982417046010154269891183709955264780173312 64 (-28) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23040_2 : Certificate 2 23040 64 (-41) :=
  Certificate.leaf 23040 10733948484453609383788505954584805918136205979268943245991112356663530568261586747272446870387577053554506483065321560864069307353305350504108976813620896890558409519893419125797253782188219785873981440 64 (-41) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23104_2 : Certificate 2 23104 64 (37) :=
  Certificate.leaf 23104 11522645662641745310190171700857846911141607899099142993098634690560 64 (37) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23168_2 : Certificate 2 23168 64 (28) :=
  Certificate.leaf 23168 11264082768498742937298548603613437938361713603678451111704903745350736298095504484246616738825075162283123730930223429132046546439752637224561336186394628283689326512893509505880393752802409151348080640 64 (28) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23232_2 : Certificate 2 23232 64 (-7) :=
  Certificate.leaf 23232 19192000416485865708887680008562239651304611320347359719088494283276229552211958456588155796177184901675116968853755607952775406684610689726244124532879664654631150162696083405626508906264284863881306884828906970169053613132539296569053406134763627184852037297396191172670326151102049677695336316928 64 (-7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23296_2 : Certificate 2 23296 64 (-11) :=
  Certificate.leaf 23296 24383101227973290550213439180262535288103409350689567366234959558965720194487459233132200066104910654780453099397626437910916027485167840659973989951518703413257806299381551885837489089705693664711645459489727411341603508322847410146054322195948906334343242638604257701940440942227799622365430218752 64 (-11) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23360_2 : Certificate 2 23360 64 (-28) :=
  Certificate.leaf 23360 1234216120872088023988188522263608294715154070145313015124298521338371852097429686881093310079513620255169107245113679750417476865304280041515071144214322874786130723549776002445930734690582512969856309966399893945127332254843382849669048122540450757313287666736374909100481314816 64 (-28) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23424_2 : Certificate 2 23424 64 (33) :=
  Certificate.leaf 23424 3985994467506426560079227809956298758864487488327759065119686829127012982616326202910211607381347822481460909689458322566347346398952945654118573558137704435513670247421890782811730269300555820202361045412284752185588329240664334831888367616 64 (33) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23488_2 : Certificate 2 23488 64 (27) :=
  Certificate.leaf 23488 18053253769477735973149019993411941039049166329193305064212350535252345846137822189047613514968729582305335329540409716375057543604867267942681498219556029326042680013979676500708643248848003405666490977638864834402586264968645120272046643100203944962989014058807174564258877198358548925641226452992 64 (27) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23552_2 : Certificate 2 23552 64 (14) :=
  Certificate.leaf 23552 1137446763325031077538261824560321008367284466631619403216970919028543830143547859939343375833642190903905217014236222366913703044379406751694567422551175603633538717300071016879664997575397631370817326561797685869324928527130714034613924450019201236498942786875594399896945295360 64 (14) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23616_2 : Certificate 2 23616 64 (-18) :=
  Certificate.leaf 23616 22768546251172083611375899910324254361763441268147163327331470547657609838596196526383929633661471763124763733191939245913409544871221617828157443210380586684851454245874783755888275641032577844563238514620179459804569042316566700554507747304459837831670122672464311671695274516031843064379357528064 64 (-18) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23680_2 : Certificate 2 23680 64 (63) :=
  Certificate.leaf 23680 25182076020686229585215718304745442502871531439267089729249259271058184859040442927947234438850922578640538667718293086391868562382198721423771137547063237782975201177212274284611198342025532230919948544985799161322572968139187455540319575801484138588301628470611581475742728400229543429560625790976 64 (63) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23744_2 : Certificate 2 23744 64 (-99) :=
  Certificate.leaf 23744 1322018300027485668423613962469524773490895506463998882672598031800719771526177445150624905595256973450262120445648650882695094140002080225883831518619690508410334639063035298991627997247137284852987410708106506003879679459289261285906643926519884770789927269536642696643019276288 64 (-99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23808_2 : Certificate 2 23808 64 (-23) :=
  Certificate.leaf 23808 24548516472827528128203519350719028468459079711154458087277852120714974098556326326510312041133098290129593634802104244888742498619272883632890914513059391920498362005680830027535510706887495099445481133065042287992843901673626039733027319917254129645502750139742943520923221605643381913023061950464 64 (-23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23872_2 : Certificate 2 23872 64 (-21) :=
  Certificate.leaf 23872 1313328100118966422069792280493308276577365892695863964394001761121797220682192141084040537099177603734763928294102941701784635144638275947539068347521161997297202688210452819460370723786564432431062880978168984091017978517915301445284428763862355788082783781516255314975905021952 64 (-21) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_23936_2 : Certificate 2 23936 64 (27) :=
  Certificate.leaf 23936 996395470785957732337187990412488305475971133996632721674925534451299921245698053724895552437350259496076749627365887563396467141531056047531347075416437701016701074853732573664623199137861202340691107988119943198512843321288956300732511381295511050176625571383468587893892579328 64 (27) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24000_2 : Certificate 2 24000 64 (11) :=
  Certificate.leaf 24000 25346213927742364942526338396665592106544918630925301757466159572212879467281804760339797937244708447459153407960477280872634767874690518745119106881053838639328200517743255331408668418154941862630598809142738203711079676671176503937597488748974259873470412749066333982826164836821674053105835835392 64 (11) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24064_2 : Certificate 2 24064 64 (-72) :=
  Certificate.leaf 24064 1208007031904960257096383688574381648649125680025288272905812379867622834274851535105129276063993768730086754484084443069060301580999160203316935593876825694530118077447298670743245479965986428323832925067352175846240962415712706318178482003227548254757627752299578574351565324288 64 (-72) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24128_2 : Certificate 2 24128 64 (-49) :=
  Certificate.leaf 24128 72149113604020370385080318243267835751421337633909116363370650691143878023734184782906361670915339151329835006994161175678179590425772326687014907895519190108874294678298558571361990302781555148237191747308023525983980592286145257902426310026666204445336928256 64 (-49) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24192_2 : Certificate 2 24192 64 (-9) :=
  Certificate.leaf 24192 528447291315070829818052817078356390020733484623312218022103204150682277178451685112981442225677648052280576169146985659861119981877244916358312083366341620181998991569544966622412800 64 (-9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24256_2 : Certificate 2 24256 64 (-3) :=
  Certificate.leaf 24256 24390765254761903874290199651480596748197108363529639523194329340376679088152236055144814304692402375872636174393507645877538370168560429409161270712479267821446725328000627938090516146765194568743137593935281749729698320558797698174386739702197861620591085197149183242054291378123302706711191617536 64 (-3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24320_2 : Certificate 2 24320 64 (0) :=
  Certificate.leaf 24320 66443400814128798210302238394680800536824400342811493675483579083096979987070855423261567109985577803354915208289439520545421608069441428427404369388989820642641593196660135838137430791180401003004237553557896524935448000226204947440789080114989071694204764160 64 (0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24384_2 : Certificate 2 24384 64 (23) :=
  Certificate.leaf 24384 462379223116793770056738073123648683571082944192274629169185499360080942736763638418027565683207462051597411549305022835422654597004993200660351974300612634926164261987838182215909376 64 (23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24448_2 : Certificate 2 24448 64 (33) :=
  Certificate.leaf 24448 25356432630127182707962019024956340720003183981378731300074921798157499689914115628734208366716359233487703623874601742776381994564864811951936200498055815526334448191149987514232317524020411131303378688453404859638872499592109403331073954174848528619869425556427221082386350652952579513976214257664 64 (33) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24512_2 : Certificate 2 24512 64 (16) :=
  Certificate.leaf 24512 4243056430009463964137914560394382157134074791667466378272098102457093462958907719879293555183902477254656 64 (16) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_11_2 : Certificate 2 22528 2048 (-11) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_22528_2 leaf_22592_2) (Certificate.join leaf_22656_2 leaf_22720_2)) (Certificate.join (Certificate.join leaf_22784_2 leaf_22848_2) (Certificate.join leaf_22912_2 leaf_22976_2))) (Certificate.join (Certificate.join (Certificate.join leaf_23040_2 leaf_23104_2) (Certificate.join leaf_23168_2 leaf_23232_2)) (Certificate.join (Certificate.join leaf_23296_2 leaf_23360_2) (Certificate.join leaf_23424_2 leaf_23488_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_23552_2 leaf_23616_2) (Certificate.join leaf_23680_2 leaf_23744_2)) (Certificate.join (Certificate.join leaf_23808_2 leaf_23872_2) (Certificate.join leaf_23936_2 leaf_24000_2))) (Certificate.join (Certificate.join (Certificate.join leaf_24064_2 leaf_24128_2) (Certificate.join leaf_24192_2 leaf_24256_2)) (Certificate.join (Certificate.join leaf_24320_2 leaf_24384_2) (Certificate.join leaf_24448_2 leaf_24512_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData12 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24576_2 : Certificate 2 24576 64 (9) :=
  Certificate.leaf 24576 247417095945811213391633343789351603250660283517406081839430046121590762948557101072384 64 (9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24640_2 : Certificate 2 24640 64 (17) :=
  Certificate.leaf 24640 1383334411732615490306554993465060295538150271337970756263783309584679290578792727203043177856457290596529312451459804921312773860216840961931612861079916390203571255325283211855847268179344739310872022350147846108962395163480373470447364841392471252210788841551576999390462607360 64 (17) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24704_2 : Certificate 2 24704 64 (22) :=
  Certificate.leaf 24704 221740252281226093383492331395137596411037363211439686811176024266683627672229828971578232307852946020855359703254258250678244807370491800841011214621756647649088602305667832988684943839651705276417906719422066167119872000 64 (22) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24768_2 : Certificate 2 24768 64 (3) :=
  Certificate.leaf 24768 62629582265096010493476890285362098051278026469288345878863079047722594266143972559114203157904155251655843727333932416084429587411258917053974706896004768816551206439181093096120080673943470545093331672587398979436676279613633254274171412777511379998921981952 64 (3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24832_2 : Certificate 2 24832 64 (79) :=
  Certificate.leaf 24832 1023020027477795582720012187383446417533757082154783128671974089876805083255830473134329587218022009770694712424570694433735513448390232799381666914446724890264710803128966622971242645813036490876502781671574830035603931389375086245442742446772592454948998694834401102481233805312 64 (79) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24896_2 : Certificate 2 24896 64 (-44) :=
  Certificate.leaf 24896 1348712101340108532721608053320771463213331092978867496189605276557907189700835206812527768574603149602785922709083353755540642147888471415429185267697176492013401097842277950191036434697175303459483750571269998748464373195821061899999907487876234156703779547221201541171985252352 64 (-44) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_24960_2 : Certificate 2 24960 64 (88) :=
  Certificate.leaf 24960 75929148327323536950870796142956746581091808589261291394076104963325564966440254686253119895891826503057063211529316799507112849054954084513382663583099995842269165270256294052479859637651741041420093206374760128375245460717428328955557508646217108582727417856 64 (88) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25024_2 : Certificate 2 25024 64 (-68) :=
  Certificate.leaf 25024 3731629903263878408144419010566602340211199283283359492350664543216824794528220877641785522848427020128252749444565558122157839643420744203915246862255248902082530227514495585476508799811636830734284010533132709059166240471470460801380253696 64 (-68) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25088_2 : Certificate 2 25088 64 (-84) :=
  Certificate.leaf 25088 32673361432869963731981063364537861695694163770514705780605799721787998139900699175400436756014282239537315208886396526703751697495568143190054963413416291631890432 64 (-84) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25152_2 : Certificate 2 25152 64 (-24) :=
  Certificate.leaf 25152 655866595561061008126123278861466615833658640215725485486422978637784705891408212217856821568541910613204103924927206225047670540238253742844660067270329517106967739353393804619612160 64 (-24) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25216_2 : Certificate 2 25216 64 (28) :=
  Certificate.leaf 25216 185469322999067424907052214703071907291774310419747430869407192374213805491556832092598236104887211769209523744673724909393747284940073912858721303588758105210705665575420134316845388130209299403021236025445045787869315072 64 (28) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25280_2 : Certificate 2 25280 64 (-64) :=
  Certificate.leaf 25280 11875247165897644789173634432499238191723935392981569123313985727388251030331203533593218295571435078311298974557308767770415249355185795770974670556318753048467642028321937920537318275562091449249955840 64 (-64) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25344_2 : Certificate 2 25344 64 (-23) :=
  Certificate.leaf 25344 1444027821393269416722612305010678658428478282087533576023793689438524540135531157153595433853319278131803145095625459816281331991754762918821888 64 (-23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25408_2 : Certificate 2 25408 64 (-6) :=
  Certificate.leaf 25408 25366651332512000473397699653247089333461449331832160842690577100301441573425546174741445423685617487923443933555720145626000447226707177254087069861054086360844500146561560625869267571898717027983568114416595129778607677548462138334103975387042854032271546055109605460007387376045936111054567178240 64 (-6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25472_2 : Certificate 2 25472 64 (0) :=
  Certificate.leaf 25472 0 64 (0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25536_2 : Certificate 2 25536 64 (13) :=
  Certificate.leaf 25536 75962932153053158101905666352586538236967711507432264160000677296413335374750398424741656387122718906814680125119520444009910538280684269175307108911701918824037106912827878156409995855925062755631465847759497319345263142906558340441934957497783885928820899840 64 (13) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25600_2 : Certificate 2 25600 64 (6) :=
  Certificate.leaf 25600 1252358211517761669762700718899215642853359319605483123403167810644400432957479427565723384543204855023282566967859435953909081454463729901808086556304828420526470755949026140408284382377552841154954767725715418742644475910065988509679638250745351851388956499918881245821419978752 64 (6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25664_2 : Certificate 2 25664 64 (-25) :=
  Certificate.leaf 25664 72653994110757486475545878598290833275344553466575320476200371354105366947247614853661062196761156938161881520659989042487444658231391380829329897885040170811007119108365693340520265364736419968410722389290418053041151116588263292249910717397597073356613484544 64 (-25) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25728_2 : Certificate 2 25728 64 (-5) :=
  Certificate.leaf 25728 16236604843227670319453619666589016770330323541150573964013730791424 64 (-5) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25792_2 : Certificate 2 25792 64 (-9) :=
  Certificate.leaf 25792 1067301962469811981471159323827991834080855419589287433134424783022414956029439464693214437233414094283275324530798066215421539109011812509176688403283134995224809523854828486511543835036444398956095920284966532722991513401770231613086107593092501888038409961589968798176472268800 64 (-9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25856_2 : Certificate 2 25856 64 (-39) :=
  Certificate.leaf 25856 1349058324444033602297457522722214351536579284762458528790347056888174910709614782016432922667421684617444576520586170753639790537200336319531555407578084562449761406584400909632268073237650905744014260588835758007210923060575096126321010768546274168174433828905082314973195010048 64 (-39) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25920_2 : Certificate 2 25920 64 (-45) :=
  Certificate.leaf 25920 24562567188606652555677580214618807811964194568027923708370393896374424611151611384040085166967408108913758114776776169533025997766952444251008865962425272305567787119792632213028741596175431326173435083562869488170711801306934929213898322048166286062271650744884132174436859231876282430441450897408 64 (-45) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_25984_2 : Certificate 2 25984 64 (53) :=
  Certificate.leaf 25984 1418856902195327628788710554053100637503414748334410701100067034939097566075840932756626934974305623453754076945579633913820063705341369530101506013998218773713460134958534952367617412420989055421647743660766589008278083603625012248001211585455638950590857981810845478597706121216 64 (53) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26048_2 : Certificate 2 26048 64 (-3) :=
  Certificate.leaf 26048 48938526103819803621280710656 64 (-3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26112_2 : Certificate 2 26112 64 (-59) :=
  Certificate.leaf 26112 3654811804862628866260106753150914021788114245617875728039300160327017052063609582723330812121174025267820127575047109938498328920795056708007215500680201715489360422449466556837624640196353661361236354279242416100556070737905189717376499712 64 (-59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26176_2 : Certificate 2 26176 64 (-11) :=
  Certificate.leaf 26176 21967016782862940135014700628768659993564795552856819884793635969160928966666566093655561351398145580469738706945920279653258241475455281947950606154579643054287488926471426085681850592321529415584432581349574091520054221599726249409599552472520048076703510833849770159097813242431617716212724662272 64 (-11) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26240_2 : Certificate 2 26240 64 (12) :=
  Certificate.leaf 26240 1322849235476905835483503761668485245676434579257624477251781904932118394644466586288173556487529362011272139896554005000825807741673373590895624236332131414617187788876155684081094818335783390916723879766242492354962649647887025465729479467575141348399934396010854181580117639168 64 (12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26304_2 : Certificate 2 26304 64 (-25) :=
  Certificate.leaf 26304 70283495672062402377932485555933785421385365374912064734494324621472066031350592441876667426559417304658950589102416364675133554345255025855795356642736132132001913517565382516302643110122222581724593652426208422926093293609840332044596202585975873156352573440 64 (-25) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26368_2 : Certificate 2 26368 64 (-32) :=
  Certificate.leaf 26368 3551438045954457297313800457078941397237209918829906835001089155878047482086554679206170516531701698583709236591549586195386478466976061743715440937282725443366781678651706437186890494203709416620330923808022691756314567311217236027962818560 64 (-32) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26432_2 : Certificate 2 26432 64 (-10) :=
  Certificate.leaf 26432 1243737256230027437324048930803287723604479344194066411644697480420734179838868004988485047632023333158282087061440157026319766085960661241341615257899773357017004431723479671674853281594754141118243539959585468275802740447636454491295036352690260865894601665925378600892364750848 64 (-10) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26496_2 : Certificate 2 26496 64 (-48) :=
  Certificate.leaf 26496 24403538632742926081084800436844032515019940051596426451459945642728277244260197425165838035671555244359607966053310477847099793771686148408590001411988290742536773364307514783915237227644515116879739123586887467718067916263481383503116657403660600356839133053618531644343021229892844216869811912704 64 (-48) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26560_2 : Certificate 2 26560 64 (37) :=
  Certificate.leaf 26560 668493441764804342167846582477933078867403544961494463396956639027741809563637335053971555127642401109507254842278404461493250584154427114715491138576831085445735643946475386174373888 64 (37) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_12_2 : Certificate 2 24576 2048 (-257) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_24576_2 leaf_24640_2) (Certificate.join leaf_24704_2 leaf_24768_2)) (Certificate.join (Certificate.join leaf_24832_2 leaf_24896_2) (Certificate.join leaf_24960_2 leaf_25024_2))) (Certificate.join (Certificate.join (Certificate.join leaf_25088_2 leaf_25152_2) (Certificate.join leaf_25216_2 leaf_25280_2)) (Certificate.join (Certificate.join leaf_25344_2 leaf_25408_2) (Certificate.join leaf_25472_2 leaf_25536_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_25600_2 leaf_25664_2) (Certificate.join leaf_25728_2 leaf_25792_2)) (Certificate.join (Certificate.join leaf_25856_2 leaf_25920_2) (Certificate.join leaf_25984_2 leaf_26048_2))) (Certificate.join (Certificate.join (Certificate.join leaf_26112_2 leaf_26176_2) (Certificate.join leaf_26240_2 leaf_26304_2)) (Certificate.join (Certificate.join leaf_26368_2 leaf_26432_2) (Certificate.join leaf_26496_2 leaf_26560_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData13 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26624_2 : Certificate 2 26624 64 (94) :=
  Certificate.leaf 26624 1032125695111024912564853232641394380435184526063227286071551554855260450018665980019576617581335823623859871890325641037052522461844693549097281185986455503873828747946245962292825381566157906493926947608979366607131055021907247829657690142832044876752850631582313376914209767424 64 (94) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26688_2 : Certificate 2 26688 64 (9) :=
  Certificate.leaf 26688 4068306840495315142045331937438804519952571582711757475467889657165206737262047235603835975118043730693896374659718097868514234106543824490487764717807215943750801061533076530868325545555550947671740072789954184123955661673106017247813435392 64 (9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26752_2 : Certificate 2 26752 64 (-37) :=
  Certificate.leaf 26752 25860342391478508766009020007543881721163894075613475620157269463660673276796938535304434213039230978528673399457310085154266299645824922793014240012519734247691865750237874633236855673933708838474994340643641114397685263041991950505485371881797497653550072924228612207299710511081088220893485727744 64 (-37) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26816_2 : Certificate 2 26816 64 (16) :=
  Certificate.leaf 26816 177085531559152404212984547827776918321794079480286617202151968764076305071222449886044895386165381694404829963733253996449267341585662707291673412507040654783335722333087499289421267738022672614588931518671991392461389824 64 (16) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26880_2 : Certificate 2 26880 64 (32) :=
  Certificate.leaf 26880 12554883504101022435608110992703457358049559956085786733778679538258586173172950943792940517582773138574895476682631123341705741765563746101003553446703347704750294014948499233043918949831633885437886464 64 (32) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_26944_2 : Certificate 2 26944 64 (3) :=
  Certificate.leaf 26944 3344487036486720120899640017895484391020894635205783342596770199007041564745468599127432168754148596776187643941788015815990023243467171663705334146530303327036165968112181996583460392783799283116661546128806237776114897934174359935600558080 64 (3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27008_2 : Certificate 2 27008 64 (28) :=
  Certificate.leaf 27008 65041372046349520442355124695044446817974429238716123890008981371872058542751713901802388255400700917981447745206695775401289240587509484498270416564674818354004174193866284478755879709264611279634144719356749402624560686925918699241541471271968195823685074944 64 (28) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27072_2 : Certificate 2 27072 64 (-51) :=
  Certificate.leaf 27072 602944063012637406526345889506186767560003808386539717992337739647784778433349051678813682838806120859110878852215495140651307928527996944932718633122543882802962874427396237551403008 64 (-51) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27136_2 : Certificate 2 27136 64 (-27) :=
  Certificate.leaf 27136 25216564141234989543561140425226719073293176997047414435566423287407499880531938627003998512494635323555362505199760732709684406110638162722228710435737599669918330875240869045101421393852090823338464794990344880329177724543851944180639575220522920790673169525176152253492876949497495214074456178688 64 (-27) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27200_2 : Certificate 2 27200 64 (-1) :=
  Certificate.leaf 27200 73629971298502097505442129098707036667315082213736755935981129404456230777311114547981628529379177969297259345501798165855910351841758539643224991492464279284938770011104962996755454173516275475735583453853890070095414747530263949330469758931058827878427787264 64 (-1) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27264_2 : Certificate 2 27264 64 (-21) :=
  Certificate.leaf 27264 311138153320887178283512761636026698516989815959481781613311808412060478676180599308288 64 (-21) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27328_2 : Certificate 2 27328 64 (-39) :=
  Certificate.leaf 27328 35139855772964251278315672941576191507433214347267958608268030489124999353248724887095460171480605325836423268973659943944407878307198602954552982164342789334171648 64 (-39) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27392_2 : Certificate 2 27392 64 (-40) :=
  Certificate.leaf 27392 1419618593023962781855579386736274991814560770258310972821739673726345034267382512405573736415058706950990448966107049568733469029701211839795192116338664456317943019235952860659245093735949237369710549381492616890947882607231761579867410232077717211395176960517637621012292960256 64 (-40) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27456_2 : Certificate 2 27456 64 (52) :=
  Certificate.leaf 27456 62655858573996826944281789337296380450292617627865769141229578840457232363729453026602098664801800621716819705610755614654043940628292055817396560801999352989922083123482786860855147842756093497211241129706751785869022697376224848827307806873864752641893466112 64 (52) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27520_2 : Certificate 2 27520 64 (-22) :=
  Certificate.leaf 27520 27144066878571240548866398936569176286858478726325561910847923312263661637223309363176479517248803178239405866664008076916503227822309159736024172991649158462406579553950109548054998623714198827225310349320099731887187011533278214943526871341716944988166393750799617715339754671869329721203779174400 64 (-22) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27584_2 : Certificate 2 27584 64 (26) :=
  Certificate.leaf 27584 26870465593189637770770755383796352586764714429232931765668184650482420550182441225460207847862691877274332313900990033763224370308010875876929764498214201306644480 64 (26) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27648_2 : Certificate 2 27648 64 (58) :=
  Certificate.leaf 27648 72684024178072705279706876506651418854743134226773030256837491652634948268291340885958117629906881619428182058058444634902698651775492232549618776639885543302807393646854480553728304972439181161464137388925320455495181222755963139953522684485002244860657270784 64 (58) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27712_2 : Certificate 2 27712 64 (-43) :=
  Certificate.leaf 27712 25866729080469019869406320400225599604575309919646869084286293077103846026427172361074106419333516329542226700683725482969260060910909301115796982097688819341779634841767483723743632171249980619736465393287809807923945493975920072924396054446191013138019649237681517347780414198512171873471687557120 64 (-43) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27776_2 : Certificate 2 27776 64 (-23) :=
  Certificate.leaf 27776 11958669312117944993025468554935215819302796533903478653109995883494305788373276978545230817779946567648509791369765718485018878012990132616228458285662035221767664806704398780252048332553208676883628032 64 (-23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27840_2 : Certificate 2 27840 64 (34) :=
  Certificate.leaf 27840 26993979687294229619029839708548806026770450485165494542134978478660833994916894007845104546795538701155653702118380459384552394393107833456936356906473863476803649316530959432284217161962203351506933189584878779478540963220554517253750537917782513215233270948882537084017155556543590815209671884800 64 (34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27904_2 : Certificate 2 27904 64 (1) :=
  Certificate.leaf 27904 1279259746692739575806204491391328065574094472697310900071497112010963722884298262368233267847847022919453371974790194030155187197409030872424623494541006966194564547758510581693238948322905220879756106068596404643393533859351040895357889322408955301953512391525892307707125301248 64 (1) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_27968_2 : Certificate 2 27968 64 (-6) :=
  Certificate.leaf 27968 36034366367269910248641933685050563756509555148498386866286054668889523688457778414893878719692399062037311086629138725365909625986661480800805727078600672674840576 64 (-6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28032_2 : Certificate 2 28032 64 (-37) :=
  Certificate.leaf 28032 3785351699231904577833050628997706223830773752188736682120056223008855256311659944991528011987260409344764002950272901392657809378913896790414738528635838612108781948061210870926619620565446240719509241584851255103731320667434142117966905344 64 (-37) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28096_2 : Certificate 2 28096 64 (50) :=
  Certificate.leaf 28096 12895407839586961450857954741406316569923455295003956994099249414144 64 (50) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28160_2 : Certificate 2 28160 64 (-12) :=
  Certificate.leaf 28160 12262457486167496989847918262444008900211257790350668025887671212544306307556643195977334148624338734325868406436023091654598492478098185214055875911061251308297175839221268118547744677502916860682698752 64 (-12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28224_2 : Certificate 2 28224 64 (-2) :=
  Certificate.leaf 28224 72691531694901509976695734386768379559651112264543067993883760851059180105060711012200799247754058595066124290755910641810236402376471470382005345228540881712084655927986414205061903997801650454788204102865092177739303507800158805296717202050665837339032420352 64 (-2) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28288_2 : Certificate 2 28288 64 (15) :=
  Certificate.leaf 28288 21323238532619420912566821046451497345694078474290758700206574330640381898825313044595965310048841008726360407291857548387362491877919011696351593225387413321671689408901727194205130209876143062474213251019920757782714958781877096454196683752079605242880280624401264220374213417600718650969542623232 64 (15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28352_2 : Certificate 2 28352 64 (-2) :=
  Certificate.leaf 28352 1419964816127887851431428856137717880137808962041902005422263668527004173307684647231952364514901059762122246985583352223538352013617207009644963419958085247145642160678953297641607181452145015646099603654592676674761255296254317099192940040815779510267606541859787221683513851904 64 (-2) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28416_2 : Certificate 2 28416 64 (-69) :=
  Certificate.leaf 28416 25222950830225500646958440817908436956704592841080807899699231438583298958585919312014510377984211757798848401029662148694465117912201022221943075785492111130463354893394312519266277514560712784897449285731927421181796018931917892816850126916936483625844467982516617408513762884956106191692072222720 64 (-69) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28480_2 : Certificate 2 28480 64 (-16) :=
  Certificate.leaf 28480 23925175627353644437862325059788011294135800157843481525262163403513730617463716336273727869827804647056104171570228042211166114440564442739705625401525204610021405472330401738613180451875362122041316756455766131021708678585555709606818322137889277732610642063461227482191447214097779003909935726592 64 (-16) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28544_2 : Certificate 2 28544 64 (42) :=
  Certificate.leaf 28544 81212563295594844737712998371171386097239959403221754508013176659574766928633539000721109823142734712329233102530552835164492274593888786224271180291941781502860214798918108584433326780923148930883337186144186704350431110683254461702181467477808992977736957952 64 (42) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28608_2 : Certificate 2 28608 64 (7) :=
  Certificate.leaf 28608 27001643714082842943106600179766867486865125475193311310128004324069191044717020154430419201546208417600335561954827251699020900002336140135422054623937494397835584592475498421758119020562059845839302004448520768302218002185797602390207952798568029485099233137448287213754467318341579609110334144512 64 (7) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_13_2 : Certificate 2 26624 2048 (19) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_26624_2 leaf_26688_2) (Certificate.join leaf_26752_2 leaf_26816_2)) (Certificate.join (Certificate.join leaf_26880_2 leaf_26944_2) (Certificate.join leaf_27008_2 leaf_27072_2))) (Certificate.join (Certificate.join (Certificate.join leaf_27136_2 leaf_27200_2) (Certificate.join leaf_27264_2 leaf_27328_2)) (Certificate.join (Certificate.join leaf_27392_2 leaf_27456_2) (Certificate.join leaf_27520_2 leaf_27584_2)))) (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_27648_2 leaf_27712_2) (Certificate.join leaf_27776_2 leaf_27840_2)) (Certificate.join (Certificate.join leaf_27904_2 leaf_27968_2) (Certificate.join leaf_28032_2 leaf_28096_2))) (Certificate.join (Certificate.join (Certificate.join leaf_28160_2 leaf_28224_2) (Certificate.join leaf_28288_2 leaf_28352_2)) (Certificate.join (Certificate.join leaf_28416_2 leaf_28480_2) (Certificate.join leaf_28544_2 leaf_28608_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginData14 -/
section

namespace A263979Hecke.OriginInteger

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28672_2 : Certificate 2 28672 64 (-13) :=
  Certificate.leaf 28672 1349820015272668755364326355405388705847725306686358800511978973614763896928929847465024261671622461649693614905892252929463817620837577591409001310016938092837412667953987051299378223930762912681394954255363663925286009247981386654036492199144015326445376025296217629276235628544 64 (-13) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28736_2 : Certificate 2 28736 64 (-1) :=
  Certificate.leaf 28736 1314643747913881686538316910461271923515365538605829145036774016792372157513463479682162331719253296892725913436125638441268705866893473779493310434385945682037099061722247193971634093839846935780799993039895521536960308172887781461000764767251051350125172918174814986060152438784 64 (-1) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28800_2 : Certificate 2 28800 64 (-6) :=
  Certificate.leaf 28800 668947295030150700772683877088024299618295531268145979932893664048176724714885621882484023086121319019467118398447565632715801044324971312292986063950269226319766975844545479804190720 64 (-6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28864_2 : Certificate 2 28864 64 (34) :=
  Certificate.leaf 28864 1455141083486674920337734947324315333779825247254750917657868607815651615592879194930744152368147770449558570669717704359993124357178617952631572811273885393272886696213511220037623232103075626661124922099207306923333845717557564220964963178397457160924069337432487131375466446848 64 (34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28928_2 : Certificate 2 28928 64 (12) :=
  Certificate.leaf 28928 38033395445899943795619404055992195074085150404019562411555527500612590877465628865573471467388833620549956860304513243887538066006759835046925612114580463327117312 64 (12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_28992_2 : Certificate 2 28992 64 (-1) :=
  Certificate.leaf 28992 11657871179151557878061507525649934481244952085732661862949439215821268684495459538586776049013046092756973352235509794700134009356045532736220534714445362176967725352293099187411902656447756237413548032 64 (-1) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29056_2 : Certificate 2 29056 64 (15) :=
  Certificate.leaf 29056 178547179408874430847147660802746110477630229454194171975637507624914574184809290313384852922923027796767450789150301370687095148238704037717687651070872596377715813092894426976995657529400403587132277936841786000677011456 64 (15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29120_2 : Certificate 2 29120 64 (27) :=
  Certificate.leaf 29120 66017349234094131472251375195460650209944957985877559349777108292671200645892214023835551581216172889832478200286696390486445338571297036768968720021759292341993528114016004328369989150638282697787946581567379364107330656621144296284989631040466849698305540096 64 (27) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29184_2 : Certificate 2 29184 64 (-22) :=
  Certificate.leaf 29184 541236227970723577647218011626998289036939813050028166124145594502234132766382626772490378069406549958033675760579059167091903845315109914828949542014820834700878959586680632816697344 64 (-22) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29248_2 : Certificate 2 29248 64 (-38) :=
  Certificate.leaf 29248 4276682291522810588110327305898843826101465249052498896880125497465176043963448011203923945605988182110558669005947561579315856932489008383047196194861151580471115652141878292414791722970156565930778799533459821275801179609696473910660300800 64 (-38) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29312_2 : Certificate 2 29312 64 (-6) :=
  Certificate.leaf 29312 5989917344861765135609559699095233166301575676666915849898158351890040885487442928302984246068254280253440 64 (-6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29376_2 : Certificate 2 29376 64 (19) :=
  Certificate.leaf 29376 27967311089448121776778419553242611458671705973549140203095302528708052691259444148026940486979596995517732155671082898919525499612957591578278013489345593216366943468849673105295150774685432818033066537353782767400284671294787324894481573548503942376293398890037251236818255946805143991494230671360 64 (19) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29440_2 : Certificate 2 29440 64 (-57) :=
  Certificate.leaf 29440 25389643412877840445627981066901273713742546370352377313565524184271654895794815190788870067262156691553830282190089105897241695932991688532896477776952562834711885942035337698240129201634679966194926903175537588744417529764421353275731754676280312589644078000607450767430232337076710139577430441984 64 (-57) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29504_2 : Certificate 2 29504 64 (23) :=
  Certificate.leaf 29504 27997830124126927020603943060624695306477570171963665953220581017603707193932737892963983082290678590110923823342944586193512691665276341990405921720294280452374528 64 (23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29568_2 : Certificate 2 29568 64 (-29) :=
  Certificate.leaf 29568 27812114546978701964224020011076866891692576012218518259139655925252245201669689015276020647458498200108030570471696188924565682265784263406146788575971057235416091852800296945698948849836056000909761832369489362604024576924527533721482106063284589816456666120942997428689637077553316852575319818240 64 (-29) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29632_2 : Certificate 2 29632 64 (54) :=
  Certificate.leaf 29632 541268646061105460404706389813433376233432097786217560162324160977968630201215788018458662052697800791663250107856122082686411249457912745653227384126732002800012953130244454446727168 64 (54) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29696_2 : Certificate 2 29696 64 (23) :=
  Certificate.leaf 29696 1524939661237968946828987978655201619746660710826703089967411665804583011614511322984956610684122409781828260321855201792631560059204109706969457513608892701496418867459369357013594597585241991761826140878181705415049577478426311530581269357037976182940462120106116710850334031872 64 (23) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29760_2 : Certificate 2 29760 64 (14) :=
  Certificate.leaf 29760 1627085677821253397209664889149093241451425405229951241623643240766654172586144318421469358344158306135213749896926993177226439716386862308196352 64 (14) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29824_2 : Certificate 2 29824 64 (13) :=
  Certificate.leaf 29824 1253189146967181836744739445462678574833636781762229603062778640558769658396653884912696057078330404127286487914303798976630902967124115745247169276406824145350467016680485780566844075146885231303464201196952262618784698837964138331156301390925382268042811184854584726560652132352 64 (13) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29888_2 : Certificate 2 29888 64 (-12) :=
  Certificate.leaf 29888 36939421290781529833526357308287991046009424521789046772195590040023540939929136336881867536372957776065008087181948275296402109296089037525667465861749045582626816 64 (-12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private def leaf_29952_2 : Certificate 2 29952 49 (0) :=
  Certificate.leaf 29952 705952545201069868445667576903676334414238557628339274630901811250066413654165580078697035557785982627476103732742122153362718807763316601501551014258458829931936137045101344863551488 49 (0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cut_14_2 : Certificate 2 28672 1329 (49) :=
  (Certificate.join (Certificate.join (Certificate.join (Certificate.join leaf_28672_2 leaf_28736_2) (Certificate.join leaf_28800_2 (Certificate.join leaf_28864_2 leaf_28928_2))) (Certificate.join (Certificate.join leaf_28992_2 leaf_29056_2) (Certificate.join leaf_29120_2 (Certificate.join leaf_29184_2 leaf_29248_2)))) (Certificate.join (Certificate.join (Certificate.join leaf_29312_2 leaf_29376_2) (Certificate.join leaf_29440_2 (Certificate.join leaf_29504_2 leaf_29568_2))) (Certificate.join (Certificate.join leaf_29632_2 (Certificate.join leaf_29696_2 leaf_29760_2)) (Certificate.join leaf_29824_2 (Certificate.join leaf_29888_2 leaf_29952_2)))))

end A263979Hecke.OriginInteger
end

/- GaussianOriginFinite -/
section

namespace A263979Hecke.OriginInteger

theorem origin_euler_lower_2 : ((140036388)/1000000000:ℝ) ≤ gridEulerSum 2 30000 0 := by
  have h : BlockBound 2 0 30001 (140036388) := certificate_sound (Certificate.join (Certificate.join (Certificate.join cut_0_2 (Certificate.join cut_1_2 cut_2_2)) (Certificate.join (Certificate.join cut_3_2 cut_4_2) (Certificate.join cut_5_2 cut_6_2))) (Certificate.join (Certificate.join (Certificate.join cut_7_2 cut_8_2) (Certificate.join cut_9_2 cut_10_2)) (Certificate.join (Certificate.join cut_11_2 cut_12_2) (Certificate.join cut_13_2 cut_14_2))))
  simpa only [BlockBound,Nat.zero_add,exactRow_sum,Int.cast_neg,Int.cast_ofNat, Nat.cast_ofNat] using h

end A263979Hecke.OriginInteger
end

/- GaussianOriginAudit -/
section

namespace A263979Hecke.OriginInteger

theorem origin_derivative_two :
    (logDeriv (completedGaussian 2) 2).re ≤ (422400946/1000000000:ℝ) := by
  have h := audit_origin_upper 2 (by decide) (140036388/1000000000) (422400946/1000000000)
    (by push_cast; exact origin_euler_lower_2) (by decide +kernel)
  push_cast at h
  exact h



end A263979Hecke.OriginInteger
end

namespace A263979LocationPack
open Complex Finset A263979Hecke
noncomputable section
private theorem theta_eq (j : ℕ) :
  (fun x : ℝ => harmonicTheta (4*j) (x:ℂ)) = (fun x : ℝ => ∑' z : ℤ×ℤ,
    ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2))) := by
  simp [harmonicTheta,thetaGeneratorTerm]

private theorem completed_eqf (j : ℕ) : completedGaussian j = fun s : ℂ =>
    (Real.pi:ℂ)^(2*j)/4 * mellin (fun x : ℝ => ∑' z : ℤ×ℤ,
      ((z.1:ℂ)+Complex.I*(z.2:ℂ))^(4*j) * Complex.exp (-(Real.pi:ℂ)*x*((z.1:ℂ)^2+(z.2:ℂ)^2)))
       (s+(2*j:ℕ)) := by
  funext s
  simp only [completedGaussian,theta_eq]

theorem origin2 : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3]
  simpa [completed_eqf, Matrix.cons_val] using OriginInteger.origin_derivative_two

end
end A263979LocationPack
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := A263979LocationPack.origin2
