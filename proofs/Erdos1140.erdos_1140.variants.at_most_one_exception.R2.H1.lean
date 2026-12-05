import OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2
import Mathlib
/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
The quadratic field, integrality, discriminant, real-place lemmas, `near`, and
class-group infrastructure below are adapted from WangFrankie/QuadraticNumberFields,
revision a458ae67e9a10e91355afaebfdd55ecbceebc4bc, and from the merged proofs
proofs/Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H1.R1.H1.lean
and proofs/Erdos1140.erdos_1140.R1.H1.R1.H1.lean, under the Apache 2.0 license.
The residue bounds for the two real-quadratic shapes 2n = t²+1 and 2n = t²-2
(Epure–Gica Theorem 4.1 and Remark 2) are new.
-/

noncomputable section
section
lemma Squarefree.not_mul_self_dvd_of_not_isUnit {R : Type*} [Monoid R]
    {r p : R} (hr : Squarefree r) (hp : ¬ IsUnit p) : ¬ p * p ∣ r := by
  intro h
  have hp2 : p ^ 2 ∣ r := by simpa [pow_two] using h
  have hsq : Squarefree (p ^ 2) := Squarefree.squarefree_of_dvd hp2 hr
  have hbad : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 :=
    Squarefree.eq_zero_or_one_of_pow_of_not_isUnit hsq hp
  omega
lemma squarefree_int_not_dvd_four (d : ℤ) (hd : Squarefree d) : ¬ (4 : ℤ) ∣ d := by
  intro h
  exact Squarefree.not_mul_self_dvd_of_not_isUnit hd (p := (2 : ℤ))
    (fun hunit => absurd (Int.isUnit_iff.mp hunit) (by omega)) (by simpa using h)
lemma squarefree_int_emod_four (d : ℤ) (hd : Squarefree d) :
    d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
  have hnd : ¬ (4 : ℤ) ∣ d := squarefree_int_not_dvd_four d hd
  omega
lemma eq_one_of_squarefree_isSquare {d : ℤ} (hd : Squarefree d) (hsq : IsSquare d) :
    d = 1 ∨ d = -1 := by
  obtain ⟨z, rfl⟩ := hsq
  have hsqz2 : Squarefree (z ^ 2) := by simpa [pow_two] using hd
  have huz : IsUnit z := by
    by_contra hne
    have h01 : (2 : ℕ) = 0 ∨ (2 : ℕ) = 1 :=
      Squarefree.eq_zero_or_one_of_pow_of_not_isUnit (x := z) (n := 2) hsqz2 hne
    norm_num at h01
  rcases Int.isUnit_iff.mp huz with rfl | rfl <;> simp
end

section
namespace QuadraticAlgebra

section CommSemiring

variable {R : Type*} [CommSemiring R] {a b : R}
theorem leftMulMatrix_eq (x : QuadraticAlgebra R a b) :
    Algebra.leftMulMatrix (basis a b) x = !![x.re, a * x.im; x.im, x.re + b * x.im] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    simp [QuadraticAlgebra.basis]

end CommSemiring
section Int

open Matrix
theorem trace_int (a b : ℤ) (x : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) x = 2 * x.re + b * x.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b)]
  rw [leftMulMatrix_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring
theorem traceMatrix_basis_int (a b : ℤ) :
    Algebra.traceMatrix ℤ (QuadraticAlgebra.basis a b) =
      !![2, b; b, 2 * a + b ^ 2] := by
  ext i j
  simp only [Algebra.traceMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [trace_int, QuadraticAlgebra.basis, pow_two]
theorem discr_basis_int (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis a b) = 4 * a + b ^ 2 := by
  rw [Algebra.discr_def, traceMatrix_basis_int]
  simp [Matrix.det_fin_two]
  ring

end Int

end QuadraticAlgebra
end

section
lemma nat_eq_one_of_squarefree_intcast_of_isSquare (m : ℕ)
    (hsm : Squarefree (m : ℤ)) (hsq : IsSquare (m : ℤ)) : m = 1 := by
  have hmz : (m : ℤ) = 1 ∨ (m : ℤ) = -1 :=
    eq_one_of_squarefree_isSquare hsm hsq
  cases hmz with
  | inl h => exact_mod_cast h
  | inr h => omega
lemma int_dvd_of_ratio_square (d₁ d₂ : ℤ) (hd₂ : d₂ ≠ 0)
    (hsq_d₂ : Squarefree d₂) (hr : IsSquare ((d₁ : ℚ) / (d₂ : ℚ))) : d₂ ∣ d₁ := by
  have hsq_den_nat : IsSquare (((d₁ : ℚ) / (d₂ : ℚ)).den) := (Rat.isSquare_iff.mp hr).2
  have hsq_den_int : IsSquare ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) := by
    rcases hsq_den_nat with ⟨n, hn⟩
    refine ⟨(n : ℤ), by exact_mod_cast hn⟩
  have hden_dvd : ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) ∣ d₂ := by
    simpa [← Rat.divInt_eq_div] using (Rat.den_dvd d₁ d₂)
  have hsqf_den_int : Squarefree ((((d₁ : ℚ) / (d₂ : ℚ)).den : ℤ)) :=
    Squarefree.squarefree_of_dvd hden_dvd hsq_d₂
  have hden1_nat : ((d₁ : ℚ) / (d₂ : ℚ)).den = 1 :=
    nat_eq_one_of_squarefree_intcast_of_isSquare _ hsqf_den_int hsq_den_int
  exact (Rat.den_div_intCast_eq_one_iff d₁ d₂ hd₂).1 hden1_nat
end

section
lemma Int.sq_emod_four_of_even (n : ℤ) (h : 2 ∣ n) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := h
  ring_nf
  omega
lemma Int.sq_emod_four_of_odd (n : ℤ) (h : ¬ 2 ∣ n) : n ^ 2 % 4 = 1 := by
  set k := n / 2
  have hk : n = 2 * k + 1 := by omega
  rw [hk]
  ring_nf
  omega

private lemma div4_iff_mod (a' b' d : ℤ) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔ (a' ^ 2 - d * b' ^ 2) % 4 = 0 := by
  omega

private lemma sq_eq_four_mul_div_of_even (n : ℤ) (h : 2 ∣ n) :
    n ^ 2 = 4 * (n ^ 2 / 4) := by
  have hn2 : n ^ 2 % 4 = 0 := Int.sq_emod_four_of_even n h
  omega

private lemma sq_eq_four_mul_div_add_one_of_odd (n : ℤ) (h : ¬ 2 ∣ n) :
    n ^ 2 = 4 * (n ^ 2 / 4) + 1 := by
  have hn2 : n ^ 2 % 4 = 1 := Int.sq_emod_four_of_odd n h
  omega

private lemma odd_eq_two_mul_div_add_one (n : ℤ) (h : ¬ 2 ∣ n) :
    n = 2 * (n / 2) + 1 := by
  omega

private lemma even_odd_impossible_of_mod_eq_zero
    (d a' b' : ℤ) (hd : Squarefree d)
    (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : 2 ∣ a') (hb : ¬ 2 ∣ b') : False := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) := sq_eq_four_mul_div_of_even a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd b' hb
  rw [hb_eq] at hmod'
  ring_nf at hmod'
  have hdvd : (4 : ℤ) ∣ d := by omega
  exact squarefree_int_not_dvd_four d hd hdvd

private lemma odd_even_impossible_of_mod_eq_zero
    (d a' b' : ℤ) (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : ¬ 2 ∣ a') (hb : 2 ∣ b') : False := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) := sq_eq_four_mul_div_of_even b' hb
  rw [ha_eq, hb_eq] at hmod'
  ring_nf at hmod'
  omega

private lemma mod_four_eq_one_of_odd_odd_of_mod_eq_zero
    (d a' b' : ℤ) (hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0)
    (ha : ¬ 2 ∣ a') (hb : ¬ 2 ∣ b') : d % 4 = 1 := by
  have hmod' := hmod
  have ha_eq : a' ^ 2 = 4 * (a' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd a' ha
  have hb_eq : b' ^ 2 = 4 * (b' ^ 2 / 4) + 1 := sq_eq_four_mul_div_add_one_of_odd b' hb
  rw [ha_eq, hb_eq] at hmod'
  ring_nf at hmod'
  omega
theorem dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one
    (d a' b' : ℤ) (hd : Squarefree d) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔
      (2 ∣ a' ∧ 2 ∣ b') ∨ (¬ 2 ∣ a' ∧ ¬ 2 ∣ b' ∧ d % 4 = 1) := by
  constructor
  · intro hdvd
    have hmod : (a' ^ 2 - d * b' ^ 2) % 4 = 0 := (div4_iff_mod a' b' d).1 hdvd
    by_cases ha : 2 ∣ a' <;> by_cases hb : 2 ∣ b'
    · exact Or.inl ⟨ha, hb⟩
    · exact (even_odd_impossible_of_mod_eq_zero d a' b' hd hmod ha hb).elim
    · exact (odd_even_impossible_of_mod_eq_zero d a' b' hmod ha hb).elim
    · exact Or.inr ⟨ha, hb, mod_four_eq_one_of_odd_odd_of_mod_eq_zero d a' b' hmod ha hb⟩
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hd1⟩
    · obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p ^ 2 - d * q ^ 2, by ring⟩
    · have ha_eq : a' = 2 * (a' / 2) + 1 := odd_eq_two_mul_div_add_one a' ha
      have hb_eq : b' = 2 * (b' / 2) + 1 := odd_eq_two_mul_div_add_one b' hb
      rw [ha_eq, hb_eq]
      ring_nf
      have hd_eq : d = 4 * (d / 4) + 1 := by omega
      rw [hd_eq]
      ring_nf
      omega
theorem even_even_of_dvd_four_sub_sq_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1)
    (h : 4 ∣ (a' ^ 2 - d * b' ^ 2)) :
    2 ∣ a' ∧ 2 ∣ b' := by
  rcases (dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one d a' b' hd).mp h with
      hab | ⟨_, _, hd1⟩
  · exact hab
  · exact absurd hd1 hd4
theorem dvd_four_sub_sq_iff_even_even_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔ (2 ∣ a' ∧ 2 ∣ b') := by
  constructor
  · exact even_even_of_dvd_four_sub_sq_of_ne_one_mod_four d a' b' hd hd4
  · exact fun h => (dvd_four_sub_sq_iff_even_even_or_odd_odd_mod_four_one d a' b' hd).2 (Or.inl h)
end

section
abbrev Qsqrtd (d : ℚ) : Type := QuadraticAlgebra ℚ d 0
namespace Qsqrtd

open QuadraticAlgebra

variable {d : ℚ}

@[simp] theorem trace_eq_re_add_re_star (x : Qsqrtd d) :
    Algebra.trace ℚ (Qsqrtd d) x = x.re + (star x).re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis d 0),
    QuadraticAlgebra.leftMulMatrix_eq, Matrix.trace_fin_two_of]
  simp

theorem trace_eq_two_re (x : Qsqrtd d) :
    Algebra.trace ℚ (Qsqrtd d) x = 2 * x.re := by
  rw [trace_eq_re_add_re_star]
  simp
  ring

abbrev norm {d : ℚ} (x : Qsqrtd d) : ℚ := QuadraticAlgebra.norm x

instance instFact_of_not_isSquare (d : ℚ) [Fact (¬ IsSquare d)] :
    Fact (∀ r : ℚ, r ^ 2 ≠ d + 0 * r) :=
  ⟨by intro r hr; exact (Fact.out : ¬ IsSquare d) ⟨r, by nlinarith [hr]⟩⟩

theorem finrank_ratAlgebra_eq_finrank_quadraticAlgebra (d : ℚ)
    [Fact (¬ IsSquare d)] :
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra) =
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ QuadraticAlgebra.instAlgebra) := by
  symm
  refine @Algebra.finrank_eq_of_equiv_equiv ℚ (Qsqrtd d) _ _
    QuadraticAlgebra.instAlgebra ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra
    (RingEquiv.refl ℚ) (RingEquiv.refl (Qsqrtd d)) ?_
  exact RingHom.ext_rat _ _

section RatAlgebra

local instance ratAlg1140 (d:ℚ) [Fact (¬IsSquare d)] : Algebra ℚ (Qsqrtd d) := DivisionRing.toRatAlgebra

theorem finrank_ratAlgebra_eq_two (d : ℚ) [Fact (¬ IsSquare d)] :
    @Module.finrank ℚ (Qsqrtd d) _ _
      (@Algebra.toModule ℚ (Qsqrtd d) _ _ DivisionRing.toRatAlgebra) = 2 := by
  rw [finrank_ratAlgebra_eq_finrank_quadraticAlgebra]
  exact QuadraticAlgebra.finrank_eq_two d 0

instance instRatAlgebraIsQuadraticExtension (d : ℚ) [Fact (¬ IsSquare d)] :
    Algebra.IsQuadraticExtension ℚ (Qsqrtd d) where
  finrank_eq_two' := finrank_ratAlgebra_eq_two d

end RatAlgebra
end Qsqrtd

lemma not_isSquare_int_of_squarefree_ne_one {d : ℤ}
    (hd : Squarefree d) (h1 : d ≠ 1) : ¬ IsSquare d := by
  intro hsq
  rcases eq_one_of_squarefree_isSquare hd hsq with rfl | rfl <;> simp_all

lemma not_isSquare_ratCast_of_squarefree_ne_one {d : ℤ}
    (hd : Squarefree d) (h1 : d ≠ 1) : ¬ IsSquare ((d : ℤ) : ℚ) := by
  intro hsqQ
  exact not_isSquare_int_of_squarefree_ne_one hd h1 (Rat.isSquare_intCast_iff.mp hsqQ)

instance instFact_not_isSquare_ratCast_of_squarefree_ne_one
    (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    Fact (¬ IsSquare ((d : ℤ) : ℚ)) :=
  ⟨not_isSquare_ratCast_of_squarefree_ne_one
    (d := d) (Fact.out : Squarefree d) (Fact.out : d ≠ 1)⟩
end

section

class QuadraticField (K : Type*) [Field K] [Algebra ℚ K] : Prop where

  isQuadratic : Algebra.IsQuadraticExtension ℚ K

instance (K : Type*) [Field K] [Algebra ℚ K] [QuadraticField K] :
    Algebra.IsQuadraticExtension ℚ K :=
  QuadraticField.isQuadratic

namespace QuadraticField

theorem finrank_eq_two (K : Type*) [Field K] [Algebra ℚ K] [QuadraticField K] :
    Module.finrank ℚ K = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two ℚ K

end QuadraticField

instance QuadraticField.instNumberField (K : Type*) [Field K] [Algebra ℚ K]
    [QuadraticField K] : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := by
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
    convert FiniteDimensional.of_finrank_pos (K := ℚ) (V := K) (by
      rw [QuadraticField.finrank_eq_two K]; omega) using 1
    congr 1
    exact Subsingleton.elim _ _

namespace Qsqrtd

instance instQuadraticField (d : ℚ) [Fact (¬ IsSquare d)] :
    QuadraticField (Qsqrtd d) where
  isQuadratic := inferInstance

section RatAlgebra

local instance ratAlgB1140 (d:ℚ) [Fact (¬IsSquare d)] : Algebra ℚ (Qsqrtd d) := DivisionRing.toRatAlgebra

instance instRatAlgebraQuadraticField (d : ℚ) [Fact (¬ IsSquare d)] :
    QuadraticField (Qsqrtd d) where
  isQuadratic := @Qsqrtd.instRatAlgebraIsQuadraticExtension d _

end RatAlgebra

end Qsqrtd
end

section
namespace QuadraticNumberFields

abbrev Zsqrtd (d : ℤ) : Type := QuadraticAlgebra ℤ d 0

namespace Zsqrtd

variable {d : ℤ}
theorem ext {x y : Zsqrtd d} (hre : x.re = y.re) (him : x.im = y.im) : x = y :=
  QuadraticAlgebra.ext hre him

def toQsqrtd (z : Zsqrtd d) : Qsqrtd (d : ℚ) := ⟨(z.re : ℚ), (z.im : ℚ)⟩

def toQsqrtdHom (d : ℤ) : Zsqrtd d →+* Qsqrtd (d : ℚ) where
  toFun := fun z => ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by
    change ({ re := ((1 : ℤ) : ℚ), im := ((0 : ℤ) : ℚ) } : Qsqrtd (d : ℚ)) = 1
    rfl
  map_mul' := by
    intro x y
    ext <;> simp [mul_assoc, mul_comm, mul_left_comm]
  map_zero' := by
    change ({ re := ((0 : ℤ) : ℚ), im := ((0 : ℤ) : ℚ) } : Qsqrtd (d : ℚ)) = 0
    rfl
  map_add' := by
    intro x y
    ext <;> simp

@[simp] theorem toQsqrtdHom_apply (d : ℤ) (z : Zsqrtd d) :
    toQsqrtdHom d z = toQsqrtd z := rfl

theorem toQsqrtdHom_injective (d : ℤ) : Function.Injective (toQsqrtdHom d) := by
  intro x y hxy
  ext
  · simpa [toQsqrtdHom] using congrArg QuadraticAlgebra.re hxy
  · simpa [toQsqrtdHom] using congrArg QuadraticAlgebra.im hxy

def halfInt (a' b' : ℤ) : Qsqrtd (d : ℚ) :=
  ⟨(a' : ℚ) / 2, (b' : ℚ) / 2⟩

theorem halfInt_mem_range_toQsqrtdHom_iff_even_even (d a' b' : ℤ) :
    (∃ z : Zsqrtd d, toQsqrtdHom d z = halfInt (d := d) a' b') ↔ (2 ∣ a' ∧ 2 ∣ b') := by
  constructor
  · rintro ⟨z, hz⟩
    have hm : (a' : ℚ) / 2 = z.re := by
      simpa [toQsqrtdHom, halfInt] using congrArg QuadraticAlgebra.re hz.symm
    have hn : (b' : ℚ) / 2 = z.im := by
      simpa [toQsqrtdHom, halfInt] using congrArg QuadraticAlgebra.im hz.symm
    refine ⟨?_, ?_⟩
    · refine ⟨z.re, ?_⟩
      have hq : (a' : ℚ) = 2 * z.re := by nlinarith [hm]
      exact_mod_cast hq
    · refine ⟨z.im, ?_⟩
      have hq : (b' : ℚ) = 2 * z.im := by nlinarith [hn]
      exact_mod_cast hq
  · rintro ⟨ha, hb⟩
    rcases ha with ⟨m, hm⟩
    rcases hb with ⟨n, hn⟩
    refine ⟨⟨m, n⟩, ?_⟩
    ext <;> simp [toQsqrtdHom, halfInt, hm, hn]
end Zsqrtd
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers

abbrev halfInt (d : ℤ) (a' b' : ℤ) : Qsqrtd (d : ℚ) :=
  Zsqrtd.halfInt (d := d) a' b'

abbrev omegaHalf (d : ℤ) : Qsqrtd (d : ℚ) := halfInt d 1 1

@[simp] theorem halfInt_re (d a' b' : ℤ) :
    (halfInt d a' b').re = (a' : ℚ) / 2 := rfl

@[simp] theorem halfInt_im (d a' b' : ℤ) :
    (halfInt d a' b').im = (b' : ℚ) / 2 := rfl

theorem norm_halfInt (d a' b' : ℤ) :
    Qsqrtd.norm (halfInt d a' b') = (a' ^ 2 - (d : ℚ) * b' ^ 2) / 4 := by
  simp [halfInt, Qsqrtd.norm, QuadraticAlgebra.norm]
  ring

end RingOfIntegers
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers
namespace TraceNorm

namespace Qsqrtd

theorem add_star_eq_trace_image {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    x + star x =
      algebraMap ℚ (Qsqrtd (d : ℚ)) (Algebra.trace ℚ (Qsqrtd (d : ℚ)) x) := by
  ext
  · simp [Qsqrtd.trace_eq_re_add_re_star, star]
  · simp [star]

theorem norm_image_eq_mul_star {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    algebraMap ℚ (Qsqrtd (d : ℚ)) (Qsqrtd.norm x) = x * star x := by
  simpa [Qsqrtd.norm, mul_comm] using
    (QuadraticAlgebra.algebraMap_norm_eq_mul_star (a := (d : ℚ)) (b := (0 : ℚ)) x)

end Qsqrtd

private lemma isIntegral_star {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (star x) :=
  map_isIntegral_int (starRingEnd (Qsqrtd (d : ℚ))) hx

theorem norm_eq_sqr_minus_d_sqr {d : ℤ} (x : Qsqrtd (d : ℚ)) :
    Qsqrtd.norm x = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := by
  simp [Qsqrtd.norm, QuadraticAlgebra.norm]
  ring

private lemma isIntegral_trace_image {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ (Qsqrtd (d : ℚ)) (Algebra.trace ℚ (Qsqrtd d) x)) := by
  simpa [Qsqrtd.add_star_eq_trace_image x] using hx.add (isIntegral_star hx)

private lemma isIntegral_trace {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (Algebra.trace ℚ (Qsqrtd d) x) :=
  (isIntegral_algHom_iff (algebraMap ℚ (Qsqrtd (d : ℚ))).toIntAlgHom
    (algebraMap ℚ (Qsqrtd (d : ℚ))).injective).1 (isIntegral_trace_image hx)

lemma exists_int_trace {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ a' : ℤ, (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x := by
  obtain ⟨a', ha'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (isIntegral_trace hx)
  exact ⟨a', by simpa using ha'⟩

private lemma isIntegral_norm_image {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ (Qsqrtd (d : ℚ)) (Qsqrtd.norm x)) := by
  simpa [Qsqrtd.norm_image_eq_mul_star x] using hx.mul (isIntegral_star hx)

private lemma isIntegral_norm {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (Qsqrtd.norm x) :=
  (isIntegral_algHom_iff (algebraMap ℚ (Qsqrtd (d : ℚ))).toIntAlgHom
    (algebraMap ℚ (Qsqrtd (d : ℚ))).injective).1 (isIntegral_norm_image hx)

lemma exists_int_norm {d : ℤ} {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ n' : ℤ, (n' : ℚ) = Qsqrtd.norm x := by
  obtain ⟨n', hn'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (isIntegral_norm hx)
  exact ⟨n', by simpa using hn'⟩

lemma re_eq_half_trace_int {d : ℤ} {x : Qsqrtd (d : ℚ)} {a' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x) :
    x.re = (a' : ℚ) / 2 := by
  nlinarith [show 2 * x.re = (a' : ℚ) by
    calc
      2 * x.re = Algebra.trace ℚ (Qsqrtd d) x := (Qsqrtd.trace_eq_two_re x).symm
      _ = (a' : ℚ) := ha'trace.symm]

lemma isIntegral_of_sq_int {q : ℚ} {k : ℤ} (hq2 : q ^ 2 = (k : ℚ)) :
    IsIntegral ℤ q := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C k,
    Polynomial.monic_X_pow_sub_C (R := ℤ) (n := 2) k (by decide), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp [hq2]

private lemma double_im_sq_mul_eq
    (d : ℤ) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (d : ℚ) * (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) := by
  have hre : x.re = (a' : ℚ) / 2 := re_eq_half_trace_int ha'trace
  have hnorm' :
      (n' : ℚ) = ((a' : ℚ) / 2) ^ 2 - (d : ℚ) * x.im ^ 2 := by
    calc
      (n' : ℚ) = Qsqrtd.norm x := hn'norm
      _ = x.re ^ 2 - (d : ℚ) * x.im ^ 2 := norm_eq_sqr_minus_d_sqr x
      _ = ((a' : ℚ) / 2) ^ 2 - (d : ℚ) * x.im ^ 2 := by simp [hre]
  have haux : (a' : ℚ) ^ 2 - 4 * (n' : ℚ) = 4 * (d : ℚ) * x.im ^ 2 := by
    nlinarith [hnorm']
  have hmcast : ((a' ^ 2 - 4 * n' : ℤ) : ℚ) = (a' : ℚ) ^ 2 - 4 * (n' : ℚ) := by
    norm_cast
  calc
    (d : ℚ) * (2 * x.im) ^ 2 = 4 * (d : ℚ) * x.im ^ 2 := by ring
    _ = (a' : ℚ) ^ 2 - 4 * (n' : ℚ) := by linarith [haux]
    _ = (a' ^ 2 - 4 * n' : ℤ) := hmcast.symm

private lemma double_im_sq_eq_ratio
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) := by
  calc
    (2 * x.im) ^ 2 = ((d : ℚ) * (2 * x.im) ^ 2) / (d : ℚ) := by field_simp [hd0Q]
    _ = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) := by
      simp [double_im_sq_mul_eq d ha'trace hn'norm]

private lemma isSquare_trace_norm_ratio
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    IsSquare ((a' ^ 2 - 4 * n' : ℤ) / (d : ℚ)) :=
  ⟨2 * x.im, by simpa [pow_two] using (double_im_sq_eq_ratio d hd0Q ha'trace hn'norm).symm⟩

private lemma dvd_trace_norm_delta
    (d : ℤ) (hd0 : d ≠ 0) (hd_sf : Squarefree d) (hd0Q : (d : ℚ) ≠ 0)
    {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    d ∣ (a' ^ 2 - 4 * n') :=
  int_dvd_of_ratio_square (a' ^ 2 - 4 * n') d hd0 hd_sf
    (isSquare_trace_norm_ratio d hd0Q ha'trace hn'norm)

private lemma double_im_sq_eq_int
    (d : ℤ) (hd0Q : (d : ℚ) ≠ 0) {x : Qsqrtd (d : ℚ)} {a' n' k : ℤ}
    (hk : a' ^ 2 - 4 * n' = d * k)
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (2 * x.im) ^ 2 = (k : ℚ) := by
  have hmk : ((a' ^ 2 - 4 * n' : ℤ) : ℚ) = (d : ℚ) * k := by
    exact_mod_cast hk
  calc
    (2 * x.im) ^ 2 = (a' ^ 2 - 4 * n' : ℤ) / (d : ℚ) :=
      double_im_sq_eq_ratio d hd0Q ha'trace hn'norm
    _ = ((d : ℚ) * k) / (d : ℚ) := by simp [hmk]
    _ = (k : ℚ) := by field_simp [hd0Q]

private lemma exists_int_of_isIntegral_rat {q : ℚ} (hq : IsIntegral ℤ q) :
    ∃ b' : ℤ, (b' : ℚ) = q := by
  obtain ⟨b', hb'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hq
  exact ⟨b', by simpa using hb'⟩

private lemma im_eq_half_of_double_im_eq {d : ℤ} {x : Qsqrtd (d : ℚ)} {b' : ℤ}
    (hb' : (b' : ℚ) = 2 * x.im) :
    x.im = (b' : ℚ) / 2 := by
  nlinarith [hb']

lemma exists_int_double_im
    (d : ℤ) (hd_sf : Squarefree d) {x : Qsqrtd (d : ℚ)} {a' n' : ℤ}
    (ha'trace : (a' : ℚ) = Algebra.trace ℚ (Qsqrtd d) x)
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    ∃ b' : ℤ, x.im = (b' : ℚ) / 2 := by
  have hd0 : d ≠ 0 := hd_sf.ne_zero
  have hd0Q : (d : ℚ) ≠ 0 := by
    exact_mod_cast hd0
  rcases dvd_trace_norm_delta d hd0 hd_sf hd0Q ha'trace hn'norm with ⟨k, hk⟩
  rcases exists_int_of_isIntegral_rat
      (isIntegral_of_sq_int (double_im_sq_eq_int d hd0Q hk ha'trace hn'norm)) with
    ⟨b', hb'⟩
  exact ⟨b', im_eq_half_of_double_im_eq hb'⟩

lemma dvd_four_sub_sq_of_norm_eq_int
    (a' b' d n' : ℤ)
    (hnorm :
      (n' : ℚ) = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ))) :
    (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) :=
  (Rat.den_div_intCast_eq_one_iff (a' ^ 2 - d * b' ^ 2) 4 (by norm_num)).1 <| by
    rw [← hnorm]
    simp

end TraceNorm
end RingOfIntegers
end QuadraticNumberFields
end

section
namespace QuadraticNumberFields
namespace RingOfIntegers

open scoped NumberField

section RingOfIntegersEquiv

noncomputable def ringOfIntegers_equiv_of_integralClosure
    (K : Type*) [Field K] (R : Type*) [CommRing R] [Algebra R K] [IsIntegralClosure R ℤ K] :
    𝓞 K ≃+* R :=
  NumberField.RingOfIntegers.equiv (K := K) (R := R)

@[simp]
lemma ringOfIntegers_equiv_of_integralClosure_apply
    {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra R K] [IsIntegralClosure R ℤ K]
    (α : 𝓞 K) :
    algebraMap R K (ringOfIntegers_equiv_of_integralClosure K R α) = (algebraMap (𝓞 K) K) α := by
  change algebraMap R K ((IsIntegralClosure.equiv ℤ R K (𝓞 K)).symm α) =
    algebraMap (𝓞 K) K α
  have key := IsIntegralClosure.algebraMap_equiv ℤ R K (𝓞 K)
    ((IsIntegralClosure.equiv ℤ R K (𝓞 K)).symm α)
  rw [(IsIntegralClosure.equiv ℤ R K (𝓞 K)).apply_symm_apply α] at key
  exact key.symm

noncomputable def ringOfIntegers_equiv_of_embedding
    (K : Type*) [Field K]
    (R : Type*) [CommRing R]
    (φ : R →+* K)
    (h_inj : Function.Injective φ)
    (h_exists : ∀ x : K, IsIntegral ℤ x → ∃ z : R, φ z = x)
    (h_integral : ∀ z : R, IsIntegral ℤ (φ z)) :
    𝓞 K ≃+* R :=
  letI : Algebra R K := φ.toAlgebra
  letI : IsIntegralClosure R ℤ K :=
    { algebraMap_injective := by
        exact h_inj
      isIntegral_iff := by
        intro x
        refine ⟨fun hx => ?_, ?_⟩
        · rcases h_exists x hx with ⟨z, hz⟩
          exact ⟨z, hz⟩
        · rintro ⟨z, rfl⟩
          exact h_integral z }
  ringOfIntegers_equiv_of_integralClosure K R

lemma ringOfIntegers_equiv_of_embedding_apply
    {K : Type*} [Field K]
    {R : Type*} [CommRing R]
    (φ : R →+* K)
    (h_inj : Function.Injective φ)
    (h_exists : ∀ x : K, IsIntegral ℤ x → ∃ z : R, φ z = x)
    (h_integral : ∀ z : R, IsIntegral ℤ (φ z))
    (α : 𝓞 K) :
    φ (ringOfIntegers_equiv_of_embedding K R φ h_inj h_exists h_integral α) = (α : K) := by
  letI : Algebra R K := φ.toAlgebra
  letI : IsIntegralClosure R ℤ K :=
    { algebraMap_injective := h_inj
      isIntegral_iff := by
        intro x
        refine ⟨fun hx => ?_, ?_⟩
        · rcases h_exists x hx with ⟨z, hz⟩
          exact ⟨z, hz⟩
        · rintro ⟨z, rfl⟩
          exact h_integral z }
  change algebraMap R K _ = algebraMap (𝓞 K) K α
  exact ringOfIntegers_equiv_of_integralClosure_apply (R := R) α

end RingOfIntegersEquiv

theorem dvd_four_sub_sq_iff_exists_zsqrtd_image_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1) :
    4 ∣ (a' ^ 2 - d * b' ^ 2) ↔
      ∃ z : Zsqrtd d, Zsqrtd.toQsqrtdHom d z = Zsqrtd.halfInt (d := d) a' b' := by
  rw [dvd_four_sub_sq_iff_even_even_of_ne_one_mod_four d a' b' hd hd4,
    (Zsqrtd.halfInt_mem_range_toQsqrtdHom_iff_even_even d a' b').symm]

theorem exists_zsqrtd_image_of_dvd_four_sub_sq_of_ne_one_mod_four
    (d a' b' : ℤ) (hd : Squarefree d) (hd4 : d % 4 ≠ 1)
    (hdiv : 4 ∣ (a' ^ 2 - d * b' ^ 2)) :
    ∃ z : Zsqrtd d, Zsqrtd.toQsqrtdHom d z = Zsqrtd.halfInt (d := d) a' b' :=
  (dvd_four_sub_sq_iff_exists_zsqrtd_image_of_ne_one_mod_four d a' b' hd hd4).1 hdiv
private lemma isIntegral_of_intModel_image
    (R S : Type*) [CommRing R] [CommRing S]
    [Algebra.IsIntegral ℤ R] (φ : R →+* S) (z : R) :
    IsIntegral ℤ (φ z) :=
  map_isIntegral_int φ (Algebra.IsIntegral.isIntegral (R := ℤ) z)

lemma isIntegral_toQsqrtd (d : ℤ) (z : Zsqrtd d) :
    IsIntegral ℤ (Zsqrtd.toQsqrtdHom d z) :=
  isIntegral_of_intModel_image (Zsqrtd d) (Qsqrtd (d : ℚ)) (Zsqrtd.toQsqrtdHom d) z

private lemma eq_halfInt_of_re_im
    (d a' b' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hre : x.re = (a' : ℚ) / 2) (him : x.im = (b' : ℚ) / 2) :
    x = Zsqrtd.halfInt (d := d) a' b' := by
  ext <;> simp [Zsqrtd.halfInt, hre, him]

private lemma int_norm_eq_norm_halfInt
    (d a' b' n' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hxHalf : x = Zsqrtd.halfInt (d := d) a' b')
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (n' : ℚ) = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ)) := by
  calc
    (n' : ℚ) = Qsqrtd.norm x := hn'norm
    _ = Qsqrtd.norm (Zsqrtd.halfInt (d := d) a' b') := by simp [hxHalf]
    _ = (a' ^ 2 - (d : ℚ) * b' ^ 2) / 4 := norm_halfInt d a' b'
    _ = (((a' ^ 2 - d * b' ^ 2 : ℤ) : ℚ) / (4 : ℤ)) := by norm_num

private lemma dvd_four_sub_sq_of_int_norm_halfInt
    (d a' b' n' : ℤ) {x : Qsqrtd (d : ℚ)}
    (hxHalf : x = Zsqrtd.halfInt (d := d) a' b')
    (hn'norm : (n' : ℚ) = Qsqrtd.norm x) :
    (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) :=
  TraceNorm.dvd_four_sub_sq_of_norm_eq_int a' b' d n'
    (int_norm_eq_norm_halfInt d a' b' n' hxHalf hn'norm)

lemma exists_halfInt_with_div_four_of_isIntegral
    (d : ℤ) (hd_sf : Squarefree d) (_hd_ne : d ≠ 1)
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ a' b' : ℤ,
      x = Zsqrtd.halfInt (d := d) a' b' ∧
      (4 : ℤ) ∣ (a' ^ 2 - d * b' ^ 2) := by
  obtain ⟨a', ha'trace⟩ := TraceNorm.exists_int_trace hx
  obtain ⟨n', hn'norm⟩ := TraceNorm.exists_int_norm hx
  obtain ⟨b', him⟩ := TraceNorm.exists_int_double_im d hd_sf ha'trace hn'norm
  have hxHalf : x = Zsqrtd.halfInt (d := d) a' b' :=
    eq_halfInt_of_re_im d a' b'
      (TraceNorm.re_eq_half_trace_int ha'trace) him
  exact ⟨a', b', hxHalf, dvd_four_sub_sq_of_int_norm_halfInt d a' b' n' hxHalf hn'norm⟩

private lemma exists_intModel_of_isIntegral
    (d : ℤ) (hd_sf : Squarefree d) (hd_ne : d ≠ 1)
    (R : Type*) [CommRing R]
    (φ : R →+* Qsqrtd (d : ℚ))
    (h_lift :
      ∀ a' b' : ℤ, 4 ∣ (a' ^ 2 - d * b' ^ 2) →
        ∃ z : R, φ z = Zsqrtd.halfInt (d := d) a' b')
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ z : R, φ z = x := by
  rcases exists_halfInt_with_div_four_of_isIntegral d hd_sf hd_ne (x := x) hx with
    ⟨a', b', hxHalf, hdiv⟩
  rcases h_lift a' b' hdiv with ⟨z, hz⟩
  exact ⟨z, by simpa [hxHalf] using hz⟩

lemma exists_zsqrtd_of_isIntegral_of_ne_one_mod_four
    (d : ℤ) (hd_sf : Squarefree d) (hd_ne : d ≠ 1) (hd4 : d % 4 ≠ 1)
    {x : Qsqrtd (d : ℚ)} (hx : IsIntegral ℤ x) :
    ∃ z : Zsqrtd d, Zsqrtd.toQsqrtdHom d z = x :=
  exists_intModel_of_isIntegral d hd_sf hd_ne (Zsqrtd d) (Zsqrtd.toQsqrtdHom d)
    (fun a' b' hdiv =>
      exists_zsqrtd_image_of_dvd_four_sub_sq_of_ne_one_mod_four d a' b' hd_sf hd4 hdiv)
    hx
end RingOfIntegers
end QuadraticNumberFields
end

section
open scoped NumberField

namespace QuadraticNumberFields
namespace RingOfIntegers

section SquarefreeIntegerParameter

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

noncomputable def ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    𝓞 (Qsqrtd (d : ℚ)) ≃+* Zsqrtd d :=
  let hd_sf : Squarefree d := Fact.out
  let hd_ne : d ≠ 1 := Fact.out
  ringOfIntegers_equiv_of_embedding (Qsqrtd (d : ℚ)) (Zsqrtd d)
    (Zsqrtd.toQsqrtdHom d)
    (Zsqrtd.toQsqrtdHom_injective d)
    (fun _ hx => exists_zsqrtd_of_isIntegral_of_ne_one_mod_four d hd_sf hd_ne hd4 hx)
    (fun z => isIntegral_toQsqrtd d z)

end SquarefreeIntegerParameter

end RingOfIntegers
end QuadraticNumberFields
end

section
open scoped NumberField
namespace QuadraticNumberFields.RingOfIntegers

open Module

variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]

def ringEquivToIntAlgEquiv {R S : Type*} [CommRing R] [Algebra ℤ R]
    [CommRing S] [Algebra ℤ S] (e : R ≃+* S) : R ≃ₐ[ℤ] S :=
  AlgEquiv.ofRingEquiv (f := e) fun n => by
    simp only [eq_intCast, map_intCast]

end QuadraticNumberFields.RingOfIntegers
end

section
open scoped NumberField

namespace QuadraticNumberFields
namespace RingOfIntegers

theorem discr_zsqrtd_basis (d : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis d 0 :
      Module.Basis (Fin 2) ℤ (Zsqrtd d)) = 4 * d := by
  rw [QuadraticAlgebra.discr_basis_int]
  ring
section SquarefreeIntegerParameter

variable (d : ℤ) [Fact (Squarefree d)] [Fact (d ≠ 1)]

theorem discr_of_mod_four_ne_one (hd4 : d % 4 ≠ 1) :
    NumberField.discr (Qsqrtd (d : ℚ)) = 4 * d := by
  let e := ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d hd4
  let f : Zsqrtd d ≃ₐ[ℤ] 𝓞 (Qsqrtd (d : ℚ)) :=
    ringEquivToIntAlgEquiv e.symm
  let b' : Module.Basis (Fin 2) ℤ (𝓞 (Qsqrtd (d : ℚ))) :=
    (QuadraticAlgebra.basis d 0).map f.toLinearEquiv
  rw [← NumberField.discr_eq_discr (Qsqrtd (d : ℚ)) b']
  change Algebra.discr ℤ (⇑f ∘ ⇑(QuadraticAlgebra.basis d 0)) = 4 * d
  rw [← Algebra.discr_eq_discr_of_algEquiv _ f]
  exact discr_zsqrtd_basis d

end SquarefreeIntegerParameter

end RingOfIntegers
end QuadraticNumberFields
end

section

namespace Qsqrtd
section InternalLemmas

variable {d : ℤ} [Fact (¬ IsSquare ((d : ℤ) : ℚ))]

instance : Algebra.IsQuadraticExtension ℚ (Qsqrtd (d : ℚ)) where
  finrank_eq_two' := QuadraticAlgebra.finrank_eq_two (d : ℚ) 0

theorem embedding_omega_sq
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    v.embedding QuadraticAlgebra.omega ^ 2 = ((d : ℚ) : ℂ) := by
  rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_add]
  simp [Algebra.smul_def]

private theorem embedding_omega_sq_re
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    (v.embedding QuadraticAlgebra.omega).re ^ 2 -
    (v.embedding QuadraticAlgebra.omega).im ^ 2 = (d : ℝ) := by
  have := congr_arg Complex.re (embedding_omega_sq v)
  simp [sq, Complex.mul_re] at this; linarith

private theorem embedding_omega_sq_im
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ))) :
    2 * (v.embedding QuadraticAlgebra.omega).re *
    (v.embedding QuadraticAlgebra.omega).im = 0 := by
  have := congr_arg Complex.im (embedding_omega_sq v)
  simp [sq, Complex.mul_im] at this; linarith

private theorem embedding_omega_im_eq_zero
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ)))
    (hd : 0 < d) :
    (v.embedding QuadraticAlgebra.omega).im = 0 := by
  have hre := embedding_omega_sq_re v
  have him := embedding_omega_sq_im v
  rcases mul_eq_zero.mp him with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · rw [h] at hre; simp at hre
      nlinarith [sq_nonneg (v.embedding QuadraticAlgebra.omega).im,
                 (show (d : ℝ) > 0 from by exact_mod_cast hd)]
  · exact h

private theorem conjugate_embedding_eq
    (v : NumberField.InfinitePlace (Qsqrtd (d : ℚ)))
    (hω_im : (v.embedding QuadraticAlgebra.omega).im = 0) :
    NumberField.ComplexEmbedding.conjugate v.embedding = v.embedding := by
  rw [← @RingHom.toRatAlgHom_toRingHom (Qsqrtd (d : ℚ)) ℂ _ _ _ _
    (NumberField.ComplexEmbedding.conjugate v.embedding),
    ← @RingHom.toRatAlgHom_toRingHom (Qsqrtd (d : ℚ)) ℂ _ _ _ _
    v.embedding]
  congr 1
  apply QuadraticAlgebra.algHom_ext
  change (NumberField.ComplexEmbedding.conjugate v.embedding).toRatAlgHom
    QuadraticAlgebra.omega = v.embedding.toRatAlgHom QuadraticAlgebra.omega
  simp only [RingHom.toRatAlgHom_apply, NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact Complex.conj_eq_iff_im.mpr hω_im

end InternalLemmas

section InfinitePlaceClassification

variable (d : ℤ) [Fact (¬ IsSquare ((d : ℤ) : ℚ))]

theorem isTotallyReal (hd : 0 < d) :
    NumberField.IsTotallyReal (Qsqrtd (d : ℚ)) := {
    isReal := fun v => by
      rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
      simpa using conjugate_embedding_eq v (embedding_omega_im_eq_zero v hd)
  }

theorem nrComplexPlaces_eq_zero_of_pos (hd : 0 < d) :
    NumberField.InfinitePlace.nrComplexPlaces (Qsqrtd (d : ℚ)) = 0 := by
  haveI := isTotallyReal d hd
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (Qsqrtd (d : ℚ))

end InfinitePlaceClassification

end Qsqrtd
end

end
open NumberField Ideal
namespace SmallPrimes1140
noncomputable section
lemma of_le_same {K : Type} [Field K] [NumberField K] {I J:Ideal (𝓞 K)}
    (ij:I≤J) (h:I.absNorm=J.absNorm) (nz:J.absNorm≠0) : I=J := by
  obtain ⟨D,e⟩ := Ideal.dvd_iff_le.mpr ij
  have eq : J.absNorm * D.absNorm=J.absNorm*1 := by simpa only [e,map_mul,mul_one] using h
  have one : D.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nz) eq
  simpa [Ideal.absNorm_eq_one_iff.mp one] using e

end
end SmallPrimes1140
open scoped nonZeroDivisors
open Ideal
namespace ClassGroup

section General

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- If every nonzero prime ideal divisor of a nonzero ideal has class in a subgroup
of the class group, then the ideal's class also lies in that subgroup. -/
theorem mk0_mem_subgroup_of_forall_prime_dvd_mem
    (H : Subgroup (ClassGroup R)) (I : Ideal R) (hI0 : I ≠ 0)
    (h : ∀ P : (Ideal R)⁰, (P : Ideal R).IsPrime → (P : Ideal R) ∣ I →
      mk0 P ∈ H) :
    mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ ∈ H := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
      exact (hI0 rfl).elim
  | h₂ J hJ =>
      have hJtop : J = ⊤ := Ideal.isUnit_iff.mp hJ
      subst J
      have hmk : mk0 ⟨(⊤ : Ideal R), mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩ = 1 := by
        rw [mk0_eq_one_iff]
        exact ⟨1, Ideal.span_singleton_one.symm⟩
      rw [hmk]
      exact H.one_mem
  | h₃ J P _hJ hP ih =>
      have hP0 : P ≠ 0 := hP.ne_zero
      have hJ0 : J ≠ 0 := right_ne_zero_of_mul hI0
      have hPmem : mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ ∈ H :=
        h ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
          (Ideal.isPrime_of_prime hP) (dvd_mul_right P J)
      have hJmem : mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩ ∈ H :=
        ih hJ0 fun Q hQ hQdvd => h Q hQ (hQdvd.mul_left P)
      have hmul := H.mul_mem hPmem hJmem
      rw [← map_mul (mk0 : (Ideal R)⁰ →* ClassGroup R)] at hmul
      simpa using hmul

end General

end ClassGroup
namespace NearSquare1140
lemma no_two {t:ℕ} (ht:2≤t) (x y:ℤ) : (x^2-((t:ℤ)^2+1)*y^2).natAbs≠2 := by
  have go : ∀ b a:ℕ, ((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2).natAbs≠2 := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a eq
      have e : (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2=2 ∨ (a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2= -2 := by omega
      by_cases bz:b=0
      · subst b; simp at e
        rcases e with e|e
        · have : (a:ℤ)≤1 := by nlinarith [show (0:ℤ)≤a by positivity]
          have aa : a≤1 := by omega
          interval_cases a <;> norm_num at e
        · nlinarith [sq_nonneg (a:ℤ)]
      have bpos : (1:ℤ)≤b := by omega
      have tpos : (2:ℤ)≤t := by omega
      have b2 : (1:ℤ)≤(b:ℤ)^2 := by nlinarith
      have gap := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℤ)≤t)
      have lo : ((t:ℤ)-1)*b<a := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0:ℤ)≤a) (mul_nonneg (by omega) (by positivity) : 0≤((t:ℤ)-1)*b)).mpr hh
        rcases e with e|e <;> nlinarith
      have hi : (a:ℤ)<((t:ℤ)+1)*b := by
        by_contra! hh
        have h := (sq_le_sq₀ (by positivity : (0:ℤ)≤((t:ℤ)+1)*b) (by positivity : (0:ℤ)≤a)).mpr hh
        rcases e with e|e <;> nlinarith
      let A:ℤ := ((t:ℤ)^2+1)*b-t*a
      let B:ℤ := t*b-a
      have bsmall : B.natAbs<b := by dsimp [B]; ring_nf at lo hi; omega
      apply ih B.natAbs bsmall A.natAbs
      have E : A^2-((t:ℤ)^2+1)*B^2= -((a:ℤ)^2-((t:ℤ)^2+1)*(b:ℤ)^2) := by dsimp [A,B]; ring
      simpa only [Int.natCast_natAbs,sq_abs] using (show (A^2-((t:ℤ)^2+1)*B^2).natAbs=2 by rw [E,Int.natAbs_neg,eq])
  simpa only [Int.natCast_natAbs,sq_abs] using go y.natAbs x.natAbs
end NearSquare1140


open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
noncomputable section
lemma coordinate_norm {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (a b:ℤ) :
    Algebra.norm ℤ (j ⟨a,b⟩)=a^2-d*b^2 := by
  rw [Algebra.norm_eq_of_algEquiv j,Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis d 0),QuadraticAlgebra.leftMulMatrix_eq,Matrix.det_fin_two]
  simp; ring

lemma prime_quot {K:Type} [Field K] [NumberField K] (P:Ideal (𝓞 K)) {p:ℕ} (hp:p.Prime) (norm:P.absNorm=p) :
    ∃ f:𝓞 K →+* ZMod p, ∀ z, f z=0 ↔ z∈P := by
  letI := (Ideal.absNorm_ne_zero_iff P).mp (norm ▸ hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  let u := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp (by rw [←Nat.card_eq_fintype_card]; exact norm)
  refine ⟨u.symm.toRingHom.comp (Ideal.Quotient.mk P),fun z => ?_⟩
  change u.symm (Ideal.Quotient.mk P z)=0 ↔ _
  rw [map_eq_zero_iff _ u.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

lemma coord_eval {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (f:𝓞 K→+*ZMod p) (a b:ℤ) :
    f (j ⟨a,b⟩)=(a:ZMod p)+(b:ZMod p)*f (j QuadraticAlgebra.omega) := by
  have z : (⟨a,b⟩:QuadraticAlgebra ℤ d 0)=(a:QuadraticAlgebra ℤ d 0)+(b:QuadraticAlgebra ℤ d 0)*QuadraticAlgebra.omega := by
    ext <;> simp
  rw [z]; simp only [map_add,map_mul,map_intCast]

lemma omega_eval {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) {p:ℕ} (f:𝓞 K→+*ZMod p) :
    f (j QuadraticAlgebra.omega)^2=(d:ZMod p) := by
  have z : (QuadraticAlgebra.omega:QuadraticAlgebra ℤ d 0)^2=d := by ext <;> simp [pow_two]
  simpa only [map_pow,map_intCast] using congrArg (fun x => f (j x)) z

lemma unique_norm_two {K:Type} [Field K] [NumberField K] {d:ℤ}
    (j:QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K) (even:(d:ZMod 2)=0) :
    ∃ Q:(Ideal (𝓞 K))⁰,Q.val.absNorm=2 ∧ ∀ D:Ideal (𝓞 K), D.absNorm=2 → D=Q.val := by
  classical
  let h : QuadraticAlgebra ℤ d 0 →+* ZMod 2 := {
    toFun := fun z => z.re
    map_one' := by change ((1:ℤ):ZMod 2)=1; norm_num
    map_zero' := by simp
    map_add' := by intro a b; simp
    map_mul' := by intro a b; simp [even] }
  let f := h.comp j.symm.toRingHom
  have sur : Function.Surjective f := fun z => ⟨(z.val:ℕ),by simp⟩
  have size : (RingHom.ker f).absNorm=2 := (Nat.card_congr (f.quotientKerEquivOfSurjective sur).toEquiv).trans (by simp [Nat.card_eq_fintype_card])
  refine ⟨⟨RingHom.ker f,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)⟩,size,?_⟩
  intro D norm
  obtain ⟨g,hg⟩ := prime_quot D Nat.prime_two norm
  have gz : g (j QuadraticAlgebra.omega)=0 := by simpa only [even,pow_eq_zero_iff (by decide : 2≠0)] using omega_eval j g
  ext x
  obtain ⟨⟨a,b⟩,rfl⟩ := j.surjective x
  rw [←hg,coord_eval j g,gz,mul_zero,add_zero]
  change (a:ZMod 2)=0 ↔ h (j.symm (j ⟨a,b⟩))=0
  rw [j.symm_apply_apply]; rfl

end
end NearSquare1140


open NumberField Ideal
open scoped nonZeroDivisors
namespace NearSquare1140
noncomputable section
lemma factor_at_two {K:Type} [Field K] [NumberField K] (Q:(Ideal (𝓞 K))⁰)
    (unique : ∀ D:Ideal (𝓞 K), D.absNorm=2 → D=Q.val)
    (P:(Ideal (𝓞 K))⁰) (x:𝓞 K) (mem:x∈P.val)
    (norm :(Ideal.span {x}).absNorm=P.val.absNorm*2) :
    ClassGroup.mk0 P=(ClassGroup.mk0 Q)⁻¹ := by
  obtain ⟨D,hd⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr mem)
  have h : D=Q.val := unique D (Nat.eq_of_mul_eq_mul_left (Ideal.absNorm_pos_of_nonZeroDivisors P) (by simpa only [hd,map_mul] using norm))
  apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
  refine ⟨x,?_,by simpa only [h] using hd.symm⟩
  intro hx; simp [hx] at norm
  exact (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P)) (by omega)

lemma class_two {K:Type} [Field K] [NumberField K] (Q:(Ideal (𝓞 K))⁰)
    (nontrivial : ¬ Q.val.IsPrincipal) (selfinv:ClassGroup.mk0 Q=(ClassGroup.mk0 Q)⁻¹)
    (M:ℕ) (mink : ∀ c:ClassGroup (𝓞 K), ∃ I:(Ideal (𝓞 K))⁰,ClassGroup.mk0 I=c ∧ I.val.absNorm≤M)
    (small : ∀ P:(Ideal (𝓞 K))⁰, P.val.IsPrime → P.val.absNorm≤M →
      ClassGroup.mk0 P=1 ∨ ClassGroup.mk0 P=ClassGroup.mk0 Q) : NumberField.classNumber K=2 := by
  classical
  let g:=ClassGroup.mk0 Q
  have inv:g⁻¹=g := selfinv.symm
  have gs:g*g=1 := (congrArg (g*·) inv.symm).trans (mul_inv_cancel g)
  let H:Subgroup (ClassGroup (𝓞 K)) := {
    carrier := {x | x=1 ∨ x=g}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [gs]
    inv_mem' := by rintro _ (rfl|rfl) <;> simp [inv] }
  have all (c:ClassGroup (𝓞 K)) : c∈H := by
    obtain ⟨I,hi,hB⟩ := mink c
    rw [←hi]
    apply ClassGroup.mk0_mem_subgroup_of_forall_prime_dvd_mem H I.val (nonZeroDivisors.coe_ne_zero I)
    intro P hp dvd
    exact small P hp ((Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd dvd))).trans hB)
  change Fintype.card (ClassGroup (𝓞 K))=2
  rw [←Nat.card_eq_fintype_card,Nat.card_eq_two_iff' 1]
  exact ⟨g,fun e => nontrivial ((ClassGroup.mk0_eq_one_iff Q.prop).mp e), fun c hc => (show c=1 ∨ c=g from all c).resolve_left hc⟩
end
end NearSquare1140



open Erdos1140
open NumberField NumberField.InfinitePlace NumberField.Units
open QuadraticNumberFields
open scoped Real

namespace Erdos1140Residue
open QuadraticAlgebra Qsqrtd

noncomputable section

lemma n_prime {n : ℕ} (hp : Erdos1140Prop n) : n.Prime :=
  hp.2 0 (by have := hp.1; simp; omega)

lemma n_odd {n : ℕ} (hp : Erdos1140Prop n) (hlarge : 2 ^ 29 < n) : Odd n := by
  have hn := n_prime hp
  have : n ≠ 2 := by omega
  exact hn.odd_of_ne_two this

lemma two_not_dvd_n {n : ℕ} (hp : Erdos1140Prop n) (hlarge : 2 ^ 29 < n) : ¬ 2 ∣ n := by
  have hodd := n_odd hp hlarge
  intro h
  have : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have : n % 2 = 1 := Nat.odd_iff.mp hodd
  omega

lemma squarefree_two_n {n : ℕ} (hp : Erdos1140Prop n) (hlarge : 2 ^ 29 < n) :
    Squarefree (2 * n) :=
  (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr (two_not_dvd_n hp hlarge))).mpr
    ⟨Nat.prime_two.squarefree, (n_prime hp).squarefree⟩

lemma not_isSquare_rat_two_n {n : ℕ} (hp : Erdos1140Prop n) (hlarge : 2 ^ 29 < n) :
    ¬ IsSquare ((2 * n : ℤ) : ℚ) := by
  have sf : Squarefree (2 * n : ℤ) := by
    exact_mod_cast (Int.squarefree_natCast.mpr (squarefree_two_n hp hlarge))
  have hne : (2 * n : ℤ) ≠ 1 := by
    have : 1 < (2 * n : ℤ) := by have := hp.1; omega
    omega
  exact not_isSquare_ratCast_of_squarefree_ne_one sf hne

/-- The real quadratic field of discriminant `8n`. -/
abbrev FieldOf (n : ℕ) : Type := Qsqrtd ((2 * n : ℤ) : ℚ)

lemma torsionOrder_eq_two_of_real_place {K : Type} [Field K] [NumberField K]
    (hR : 0 < nrRealPlaces K) : torsionOrder K = 2 := by
  classical
  let := Fintype.ofFinite (torsion K)
  have hall (x : torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
    by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
    · have hc' : 2 < orderOf (x.1 : K) := by
        have : orderOf (x.1 : K) = orderOf (x : (𝓞 K)ˣ) := by
          simpa [orderOf_units] using
            (orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom
              (IsIntegralClosure.algebraMap_injective (𝓞 K) ℤ K)
              ((x : (𝓞 K)ˣ) : 𝓞 K))
        rwa [this]
      have hzero : nrRealPlaces K = 0 :=
        IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc' (IsPrimitiveRoot.orderOf (x.1 : K))
      omega
    · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
      · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
      · exact Or.inl (orderOf_eq_one_iff.1 hi)
      · refine Or.inr ?_
        apply Units.ext
        have : orderOf ((x : (𝓞 K)ˣ) : 𝓞 K) = 2 := by
          rw [orderOf_units, hi]
        rwa [CharP.orderOf_eq_two_iff 0 (by decide)] at this
  rw [torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact hall x

/-- Field data: degree 2, totally real, discriminant `8n`. -/
theorem field_data (n : ℕ) (hlarge : 2 ^ 29 < n) (hp : Erdos1140Prop n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ nrComplexPlaces K = 0 ∧ discr K = 8 * (n : ℤ) := by
  let d : ℤ := 2 * n
  have sf : Squarefree d := by
    dsimp [d]; exact_mod_cast (Int.squarefree_natCast.mpr (squarefree_two_n hp hlarge))
  haveI : Fact (Squarefree d) := ⟨sf⟩
  haveI : Fact (d ≠ 1) := ⟨by dsimp [d]; have := hp.1; omega⟩
  haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨not_isSquare_rat_two_n hp hlarge⟩
  have pos : 0 < d := by dsimp [d]; have := hp.1; omega
  have md : d % 4 ≠ 1 := by
    dsimp [d]
    have hodd := n_odd hp hlarge
    obtain ⟨u, hu⟩ := hodd
    have : (n : ℤ) = 2 * u + 1 := by exact_mod_cast hu
    have : d = 4 * u + 2 := by dsimp [d]; omega
    omega
  let K := Qsqrtd (d : ℚ)
  refine ⟨K, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  · exact Qsqrtd.nrComplexPlaces_eq_zero_of_pos d pos
  · have hdisc : discr K = 4 * d :=
      RingOfIntegers.discr_of_mod_four_ne_one d md
    dsimp [d] at hdisc
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdisc

/-- The residue bound reduces to `R h ≤ 2 log(8n)`. -/
theorem residue_bound_iff (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hfin : Module.finrank ℚ K = 2) (hC : nrComplexPlaces K = 0)
    (hD : discr K = 8 * (n : ℤ)) (hn : 0 < n) :
    dedekindZeta_residue K ≤ 4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) ↔
      regulator K * classNumber K ≤ 2 * Real.log (8 * (n : ℝ)) := by
  have hR : nrRealPlaces K = 2 := by
    have := card_add_two_mul_card_eq_rank K
    omega
  have htor : torsionOrder K = 2 :=
    torsionOrder_eq_two_of_real_place (by omega)
  have hposD : (0 : ℝ) < 8 * (n : ℝ) := by positivity
  have habs : |(discr K : ℝ)| = 8 * (n : ℝ) := by
    have : (0 : ℤ) ≤ 8 * (n : ℤ) := by positivity
    simp [hD, abs_of_nonneg (by exact_mod_cast this : (0 : ℝ) ≤ (8 * (n : ℤ) : ℝ))]
  rw [dedekindZeta_residue_def, hR, hC, htor, habs]
  simp only [pow_two, pow_zero, mul_one]
  -- (4 * R * h) / (2 * √(8n)) ≤ 4 log / √(8n)
  -- iff 2 * R * h ≤ 4 log iff R * h ≤ 2 log
  have hsqrt : 0 < Real.sqrt (8 * (n : ℝ)) := Real.sqrt_pos.2 hposD
  have hreg : 0 < regulator K := regulator_pos K
  have hcl : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  constructor
  · intro h
    have : (4 * regulator K * classNumber K) / (2 * Real.sqrt (8 * (n : ℝ))) ≤
        4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
      convert h using 1
      ring
    field_simp at this ⊢
    nlinarith
  · intro h
    have : 4 * regulator K * classNumber K / (2 * Real.sqrt (8 * (n : ℝ))) ≤
        4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
      field_simp
      nlinarith
    convert this using 1
    ring

end
end Erdos1140Residue

/-
Shape lemmas for 2n under Erdos1140Prop.

`shapeOne`, `square_mod`, `no_root`, `nearest`, and `shapeThree` are copied
from OMAReductions.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2
(themselves copied from the merged H1.R1 and H2.R1 reductions of R1).
The inert-condition lemma is the formalization of Epure–Gica, Theorem 4.1 (ii).
-/

namespace Erdos1140Residue

open Erdos1140

noncomputable section

/-- If `n - 2x² = 1` with `2x² < n`, then `n-2x²` is not prime, contradicting
`Erdos1140Prop`. -/
lemma ne_two_sq_add_one {n : ℕ} (hp : Erdos1140Prop n) (x : ℕ) : n ≠ 2 * x ^ 2 + 1 := by
  intro e
  have hx : 2 * x ^ 2 < n := by omega
  have pr := hp.2 x hx
  have : n - 2 * x ^ 2 = 1 := by omega
  rw [this] at pr
  exact Nat.not_prime_one pr

/-- n ≡ 1 (mod 4) (equivalently not 3, since n is odd) gives 2n = t² + 1 with t an odd prime.
Copied from the official R2 reduction's `shapeOne`. -/
lemma shapeOne (n : ℕ) (hbig : 199 < n) (hp : n.Prime) (hm : n % 4 ≠ 3)
    (good : Erdos1140Prop n) : ∃ t : ℕ, t.Prime ∧ Odd t ∧ 2 * n = t ^ 2 + 1 := by
  letI : Fact n.Prime := ⟨hp⟩
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq hm
  have go (a b : ℕ) (hle : b ≤ a) (eq : a ^ 2 + b ^ 2 = n) :
      ∃ t : ℕ, t.Prime ∧ Odd t ∧ 2 * n = t ^ 2 + 1 := by
    have hne : a ≠ b := by
      rintro rfl
      have dvd : 2 ∣ n := ⟨a ^ 2, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp dvd
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have dp : 0 < d := by omega
    have lt : 2 * b ^ 2 < n := by
      nlinarith [Nat.pow_lt_pow_left (show b < a by omega) (by decide : 2 ≠ 0)]
    have diff : n - 2 * b ^ 2 = d * (a + b) := by
      apply Nat.sub_eq_of_eq_add
      rw [← eq, hd]
      ring
    have pm := good.2 b lt
    rw [diff] at pm
    rcases Nat.prime_mul_iff.mp pm with ⟨_, one⟩ | ⟨pt, one⟩
    · have small : a = 1 ∧ b = 0 := by omega
      rw [small.1, small.2] at eq
      norm_num at eq
      omega
    · refine ⟨a + b, pt, pt.odd_of_ne_two (by omega), ?_⟩
      rw [one] at hd
      rw [← eq, hd]
      ring
  rcases le_total a b with ab | ba
  · exact go b a ab (by rwa [add_comm])
  · exact go a b ba h

lemma square_mod (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : ∀ a : Fin 8, a.val ^ 2 % 8 = 0 ∨ a.val ^ 2 % 8 = 1 ∨ a.val ^ 2 % 8 = 4 := by
    decide
  simpa [Nat.pow_mod] using h ⟨x % 8, Nat.mod_lt _ (by decide)⟩

lemma no_root {n : ℕ} (res : n % 4 = 3) (prop : Erdos1140Prop n) {p : ℕ}
    (hp : p.Prime) (odd : p ≠ 2) (le : p ^ 2 ≤ 2 * n) (a : ZMod p) :
    2 * a ^ 2 ≠ (n : ZMod p) := by
  intro eq
  let _ : Fact p.Prime := ⟨hp⟩
  let r := a.valMinAbs.natAbs
  have hr : r ≤ p / 2 := ZMod.natAbs_valMinAbs_le a
  have oddp := hp.eq_two_or_odd.resolve_left odd
  have pr : 2 * r + 1 ≤ p := by omega
  have sp := square_mod p
  have gap : p ^ 2 + 1 < 2 * n := by omega
  have hsq := Nat.pow_le_pow_left pr 2
  have room : 2 * r ^ 2 + p < n := by
    zify at pr gap ⊢
    nlinarith [mul_nonneg (show 0 ≤ (p : ℤ) - (2 * r + 1) by omega)
      (show 0 ≤ (p : ℤ) + (2 * r + 1) - 2 by omega)]
  have er : 2 * (r : ZMod p) ^ 2 = (n : ZMod p) := by
    change 2 * (a.valMinAbs.natAbs : ZMod p) ^ 2 = _
    rw [ZMod.natCast_natAbs_valMinAbs]
    split <;> simpa using eq
  have hd : p ∣ n - 2 * r ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [er, sub_self]
  have prime := prop.2 r (by omega)
  have e := (Nat.prime_dvd_prime_iff_eq hp prime).mp hd
  omega

lemma nearest (n : ℕ) : ∃ k d : ℕ, d ≤ (2 * n).sqrt ∧ (n = 2 * k ^ 2 + d ∨ 2 * k ^ 2 = n + d) := by
  let s := (2 * n).sqrt
  let j := s / 2
  have lo : s ^ 2 ≤ 2 * n := Nat.sqrt_le' _
  have hi : 2 * n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have cases : s = 2 * j ∨ s = 2 * j + 1 := by dsimp [j]; omega
  rcases cases with e | e
  · rw [e] at lo hi
    have low : 2 * j ^ 2 ≤ n := by nlinarith
    refine ⟨j, n - 2 * j ^ 2, ?_, Or.inl (by omega)⟩
    change n - 2 * j ^ 2 ≤ s
    rw [e]
    have up : n ≤ 2 * j ^ 2 + 2 * j := by nlinarith
    omega
  · rw [e] at lo hi
    have up : n ≤ 2 * (j + 1) ^ 2 := by nlinarith
    refine ⟨j + 1, 2 * (j + 1) ^ 2 - n, ?_, Or.inr (by omega)⟩
    change 2 * (j + 1) ^ 2 - n ≤ s
    rw [e]
    have h : 2 * (j + 1) ^ 2 ≤ n + (2 * j + 1) := by nlinarith
    omega

/-- n ≡ 3 (mod 4) gives 2n + 2 = (4y)², i.e. 2n = t² - 2 with t = 4y.
Copied from the official R2 reduction's `shapeThree`. The side condition
`n ≠ 2x²+1` is `ne_two_sq_add_one`. -/
lemma shapeThree {n : ℕ} (res : n % 4 = 3) (prop : Erdos1140Prop n)
    (one : ∀ x : ℕ, n ≠ 2 * x ^ 2 + 1) : ∃ y : ℕ, 2 * n + 2 = (4 * y) ^ 2 := by
  obtain ⟨k, d, le, h⟩ := nearest n
  have odd : d % 2 = 1 := by rcases h with h | h <;> omega
  have d1 : d = 1 := by
    by_contra hn
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hn
    have pd : p ∣ d := Nat.minFac_dvd _
    have pn : p ≠ 2 := by intro e; rw [e] at pd; omega
    have small : p ^ 2 ≤ 2 * n := Nat.le_sqrt'.mp ((Nat.le_of_dvd (by omega) pd).trans le)
    apply no_root res prop hp pn small (k : ZMod p)
    have zero := (ZMod.natCast_eq_zero_iff d p).mpr pd
    rcases h with h | h
    · have e := congrArg (fun x : ℕ => (x : ZMod p)) h
      push_cast at e
      simpa [zero] using e.symm
    · have e := congrArg (fun x : ℕ => (x : ZMod p)) h
      push_cast at e
      simpa [zero] using e
  subst d
  rcases h with h | h
  · exact (one k h).elim
  have ke : k % 2 = 0 := by
    have ks := square_mod k
    by_contra hn
    have : k ^ 2 % 2 = 1 := by rw [Nat.pow_mod]; simp [show k % 2 = 1 by omega]
    omega
  refine ⟨k / 2, ?_⟩
  have ek : k = 2 * (k / 2) := by omega
  conv_lhs at h => rw [ek]
  nlinarith

/-- An even representative of a square root modulo an odd prime. -/
lemma even_lift_of_isSquare {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {a : ZMod p}
    (hs : IsSquare a) : ∃ c : ℕ, Even c ∧ c < p ∧ (c : ZMod p) ^ 2 = a := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx⟩ := hs
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hodd)
  by_cases hv : Even x.val
  · refine ⟨x.val, hv, ZMod.val_lt x, ?_⟩
    have hxval : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    rw [hxval, pow_two, hx]
  · have hx2 : x.val % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hv)
    have hxpos : 0 < x.val := by
      have : x.val ≠ 0 := by
        intro hz
        exact hv ⟨0, by simp [hz]⟩
      omega
    refine ⟨p - x.val, Nat.even_iff.mpr (by omega), Nat.sub_lt hp.pos hxpos, ?_⟩
    have hle : x.val ≤ p := (ZMod.val_lt x).le
    have hxval : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have : ((p - x.val : ℕ) : ZMod p) = -x := by
      rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, hxval]
    rw [this, pow_two, neg_mul_neg, hx]

/-- Epure–Gica Theorem 4.1 (ii): if 2n = t²+1 with t prime, then 2n is a
quadratic nonresidue modulo every prime q with 2 < q < t. -/
lemma inert_of_shape {n t : ℕ} (hp : Erdos1140Prop n) ( _pt : t.Prime)
    (shape : 2 * n = t ^ 2 + 1) :
    ∀ q : ℕ, q.Prime → 2 < q → q < t → ¬ IsSquare ((2 * n : ℕ) : ZMod q) := by
  intro q hq hq2 hqt hs
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨c, hc_even, hc_lt, hc_sq⟩ := even_lift_of_isSquare hq (by omega) hs
  have c2_lt : c ^ 2 < 2 * n := by
    have h1 : c ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hc_lt (by decide : 2 ≠ 0)
    have h2 : q ^ 2 < t ^ 2 := Nat.pow_lt_pow_left hqt (by decide : 2 ≠ 0)
    nlinarith
  obtain ⟨k, hk⟩ := hc_even
  have hck : c = 2 * k := by rw [hk, two_mul]
  have hc4 : c ^ 2 = 4 * k ^ 2 := by rw [hck]; ring
  have hk2 : 2 * k ^ 2 < n := by nlinarith
  have pr := hp.2 k hk2
  have hc_sq' : (c : ZMod q) ^ 2 = 2 * (n : ZMod q) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hc_sq
  have hc4' : (c : ZMod q) ^ 2 = 4 * (k : ZMod q) ^ 2 := by
    simp [hck, pow_two]
    ring
  have two_n_eq : (2 : ZMod q) * (n : ZMod q) = 4 * (k : ZMod q) ^ 2 :=
    hc_sq'.symm.trans hc4'
  have two_ne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h | h <;> omega
  have zmod_zero : (n : ZMod q) - 2 * (k : ZMod q) ^ 2 = 0 := by
    have : (2 : ZMod q) * ((n : ZMod q) - 2 * (k : ZMod q) ^ 2) = 0 := by
      calc
        (2 : ZMod q) * ((n : ZMod q) - 2 * (k : ZMod q) ^ 2)
          = (2 : ZMod q) * n - 4 * (k : ZMod q) ^ 2 := by ring
        _ = 0 := by rw [two_n_eq, sub_self]
    exact (mul_eq_zero.mp this).resolve_left two_ne
  have dvd : q ∣ n - 2 * k ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff (n - 2 * k ^ 2) q).mp
    rw [Nat.cast_sub (Nat.le_of_lt hk2)]
    push_cast
    exact zmod_zero
  have eqp : n - 2 * k ^ 2 = q := ((Nat.prime_dvd_prime_iff_eq hq pr).mp dvd).symm
  have hsum : 2 * n = c ^ 2 + 2 * q := by
    have hle' : 2 * k ^ 2 ≤ n := Nat.le_of_lt hk2
    have hn : n = q + 2 * k ^ 2 := by
      rw [← eqp]
      exact (Nat.sub_add_cancel hle').symm
    linarith [hn, hc4]
  have c_le : c ≤ q - 1 := Nat.le_pred_of_lt hc_lt
  have bound : 2 * n ≤ (q - 1) ^ 2 + 2 * q := by
    have : c ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left c_le 2
    nlinarith [hsum]
  have iden : (q - 1) ^ 2 + 2 * q = q ^ 2 + 1 := by
    cases q with
    | zero => omega
    | succ q => simp; ring
  have : 2 * n < 2 * n := by
    calc
      2 * n ≤ (q - 1) ^ 2 + 2 * q := bound
      _ = q ^ 2 + 1 := iden
      _ < t ^ 2 + 1 := by
        have : q ^ 2 < t ^ 2 := Nat.pow_lt_pow_left hqt (by decide : 2 ≠ 0)
        omega
      _ = 2 * n := shape.symm
  exact (lt_irrefl _ this)

end
end Erdos1140Residue

/-
`near` is copied from the merged proof
proofs/Erdos1140.erdos_1140.variants.at_most_one_exception.R1.H1.R1.H1.lean
(WangFrankie/QuadraticNumberFields, Apache 2.0), and extended to also
return the standard field data (degree 2, totally real, discr = 8n).
`class_one` is the Minkowski criterion for class number one.
-/

open NumberField Ideal
open scoped nonZeroDivisors
open QuadraticNumberFields

namespace NearSquare1140

set_option maxHeartbeats 1800000 in
lemma near (n t : ℕ) (pn : n.Prime) (pt : t.Prime) (ot : Odd t) (shape : 2 * n = t ^ 2 + 1)
    (inert : ∀ q : ℕ, q.Prime → 2 < q → q < t → ¬ IsSquare ((2 * n : ℕ) : ZMod q)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (s : K),
      s ^ 2 = ((t ^ 2 + 1 : ℕ) : K) ∧ Algebra.adjoin ℚ ({s} : Set K) = ⊤ ∧
      NumberField.classNumber K = 2 ∧ Module.finrank ℚ K = 2 ∧
      NumberField.InfinitePlace.nrComplexPlaces K = 0 ∧ discr K = 8 * (n : ℤ) := by
  classical
  have tl : 3 ≤ t := by have := pt.two_le; obtain ⟨u, e⟩ := ot; omega
  have oddn : n % 2 = 1 := by
    obtain ⟨u, e⟩ := ot
    rw [e] at shape
    have he : n = 2 * u ^ 2 + 2 * u + 1 := by nlinarith
    omega
  let d : ℤ := 2 * n
  have sf : Squarefree (2 * n) :=
    (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).mpr
      ⟨Nat.prime_two.squarefree, pn.squarefree⟩
  letI : Fact (Squarefree d) := ⟨by dsimp [d]; exact_mod_cast (Int.squarefree_natCast.mpr sf)⟩
  letI : Fact (d ≠ 1) := ⟨by dsimp [d]; omega⟩
  have pos : 0 < d := by dsimp [d]; omega
  have md : d % 4 ≠ 1 := by dsimp [d]; omega
  have form : d = (t : ℤ) ^ 2 + 1 := by dsimp [d]; exact_mod_cast shape
  let K := Qsqrtd (d : ℚ)
  let s : K := QuadraticAlgebra.omega
  refine ⟨K, inferInstance, inferInstance, s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← shape]
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (d : ℚ) 0) ^ 2 =
      ((2 * n : ℕ) : QuadraticAlgebra ℚ (d : ℚ) 0)
    ext <;> simp [pow_two, d, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  · apply top_unique
    rintro ⟨a, b⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton s)) b)
  · let e := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d md
    let j : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K :=
      QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv e.symm
    have rk := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
    obtain ⟨Q, qn, uni⟩ := unique_norm_two j (by simp [d, show (2 : ZMod 2) = 0 from rfl])
    have notp : ¬ Q.val.IsPrincipal := by
      rintro ⟨x, hx⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := j.surjective x
      apply no_two (show 2 ≤ t by omega) a b
      rw [submodule_span_eq] at hx
      simpa only [hx, Ideal.absNorm_span_singleton, coordinate_norm, form] using qn
    have qinv : ClassGroup.mk0 Q = (ClassGroup.mk0 Q)⁻¹ := by
      apply factor_at_two Q uni Q (2 : 𝓞 K)
      · simpa only [qn, Nat.cast_ofNat] using Ideal.absNorm_mem Q.val
      · change (Ideal.span {((2 : ℕ) : 𝓞 K)}).absNorm = _
        rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, rk, qn]; decide
    apply class_two Q notp qinv t
    · intro c
      obtain ⟨I, hc, B⟩ := NumberField.exists_ideal_in_class_of_norm_le c
      refine ⟨I, hc, ?_⟩
      rw [show NumberField.InfinitePlace.nrComplexPlaces K = 0 from
            Qsqrtd.nrComplexPlaces_eq_zero_of_pos d pos, rk,
          show NumberField.discr K = 4 * d from
            QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d md] at B
      have dp : (0 : ℝ) ≤ d := by exact_mod_cast pos.le
      norm_num [abs_of_nonneg dp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at B
      have aux : ((I.val.absNorm : ℝ)) ^ 2 ≤ d := by
        nlinarith [Real.sq_sqrt dp, Nat.cast_nonneg (α := ℝ) I.val.absNorm, Real.sqrt_nonneg (d : ℝ)]
      have ee : (d : ℝ) = (t : ℝ) ^ 2 + 1 := by exact_mod_cast form
      have bound : I.val.absNorm ^ 2 ≤ t ^ 2 + 1 := by exact_mod_cast (aux.trans_eq ee)
      by_contra! no; nlinarith [Nat.pow_le_pow_left (show t + 1 ≤ I.val.absNorm by omega) 2]
    · intro P hP bound
      letI : P.val.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero P)
      obtain ⟨p, i, _, pm, hp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
      have le : Ideal.span {(p : 𝓞 K)} ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr pm
      have size : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
        rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, rk]
      obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow hp).mp (size ▸ Ideal.absNorm_dvd_absNorm_of_le le)
      interval_cases k
      · exact (hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using eq))).elim
      · have nP : P.val.absNorm = p := by simpa using eq
        by_cases two : p = 2
        · right; have ePQ : P = Q := Subtype.ext (uni P.val (nP.trans two)); rw [ePQ]
        obtain ⟨f, hf⟩ := prime_quot P.val hp nP
        letI : Fact p.Prime := ⟨hp⟩
        let u := f (j QuadraticAlgebra.omega)
        have ur : u ^ 2 = ((2 * n : ℕ) : ZMod p) := by
          simpa only [d, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul,
            Nat.cast_ofNat] using omega_eval j f
        have eqp : p = t := by
          by_contra! hn
          exact inert p hp (by have := hp.two_le; omega) (by omega)
            ⟨u, by simpa [sq] using ur.symm⟩
        have tp : (t : ZMod p) = 0 := by rw [← eqp]; exact ZMod.natCast_self _
        have u1 : u ^ 2 = 1 := by rw [ur, shape]; push_cast; simp [tp]
        obtain ⟨b, hb, hz⟩ : ∃ b : ℤ, b ^ 2 = 1 ∧ ((t : ZMod p) + 1) + (b : ZMod p) * u = 0 := by
          rcases sq_eq_one_iff.mp u1 with v | v
          · exact ⟨-1, by norm_num, by simp [v, tp]⟩
          · exact ⟨1, by norm_num, by simp [v, tp]⟩
        let x := j ⟨(t : ℤ) + 1, b⟩
        have mem : x ∈ P.val := (hf x).mp (by simpa only [x, coord_eval, Int.cast_add,
          Int.cast_natCast, Int.cast_one, u] using hz)
        right
        rw [qinv]
        apply factor_at_two Q uni P x mem
        rw [Ideal.absNorm_span_singleton, coordinate_norm, nP, eqp]
        have nx : ((t : ℤ) + 1) ^ 2 - d * b ^ 2 = 2 * t := by rw [form, hb]; ring
        rw [nx, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_comm 2 t
      · left; apply (ClassGroup.mk0_eq_one_iff P.prop).mpr
        exact ⟨(p : 𝓞 K),
          (SmallPrimes1140.of_le_same le (size.trans eq.symm)
            (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P))).symm⟩
  · exact Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  · exact Qsqrtd.nrComplexPlaces_eq_zero_of_pos d pos
  · have hdisc : discr K = 4 * d :=
      QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d md
    dsimp [d] at hdisc
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdisc
-- `near_qsqrtd` deferred: Field instances are not in scope in a bare `let K := Qsqrtd` type.
-- Use `near`'s existentially packed field together with the integral element `t+s` instead.


lemma class_one {K : Type} [Field K] [NumberField K] (M : ℕ)
    (mink : ∀ c : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ I.val.absNorm ≤ M)
    (small : ∀ P : (Ideal (𝓞 K))⁰, P.val.IsPrime → P.val.absNorm ≤ M → P.val.IsPrincipal) :
    NumberField.classNumber K = 1 := by
  classical
  let H : Subgroup (ClassGroup (𝓞 K)) := ⊥
  have all (c : ClassGroup (𝓞 K)) : c ∈ H := by
    obtain ⟨I, hi, hB⟩ := mink c
    rw [← hi]
    apply ClassGroup.mk0_mem_subgroup_of_forall_prime_dvd_mem H I.val
      (nonZeroDivisors.coe_ne_zero I)
    intro P hp dvd
    have hle : P.val.absNorm ≤ M :=
      (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd dvd))).trans hB
    exact Subgroup.mem_bot.mpr ((ClassGroup.mk0_eq_one_iff P.prop).mpr (small P hp hle))
  change Fintype.card (ClassGroup (𝓞 K)) = 1
  rw [Fintype.card_eq_one_iff]
  exact ⟨1, fun c => Subgroup.mem_bot.mp (all c)⟩

end NearSquare1140

/-
Regulator bound from any infinite-order unit of a real quadratic field.
-/

open Erdos1140 NumberField NumberField.InfinitePlace NumberField.Units
open QuadraticNumberFields
open scoped Real nonZeroDivisors

namespace Erdos1140Residue

noncomputable section

lemma units_rank_eq_one_of_real_quadratic {K : Type} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hC : nrComplexPlaces K = 0) :
    Units.rank K = 1 := by
  have hR : nrRealPlaces K = 2 := by
    have := card_add_two_mul_card_eq_rank K
    omega
  have hcard : Fintype.card (InfinitePlace K) = 2 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hR, hC]
  simp [Units.rank, hcard]

lemma exists_ne_place {K : Type} [Field K] [NumberField K]
    (hcard : Fintype.card (InfinitePlace K) = 2) (w : InfinitePlace K) :
    ∃ w' : InfinitePlace K, w' ≠ w := by
  by_contra h
  push_neg at h
  haveI : Unique (InfinitePlace K) := ⟨⟨w⟩, fun v => h v⟩
  have : Fintype.card (InfinitePlace K) = 1 := Fintype.card_unique
  omega

/-- For a real quadratic field, the regulator is at most `log(w(u))`
whenever `w` is an infinite place with `1 < w(u)`. -/
lemma regulator_le_log_of_unit {K : Type} [Field K] [NumberField K]
    (hfin : Module.finrank ℚ K = 2) (hC : nrComplexPlaces K = 0)
    (u : (𝓞 K)ˣ) {w : InfinitePlace K} (hw : 1 < w (u : K)) :
    regulator K ≤ Real.log (w (u : K)) := by
  classical
  have hrank : Units.rank K = 1 := units_rank_eq_one_of_real_quadratic hfin hC
  have hcard : Fintype.card (InfinitePlace K) = 2 := by
    have hR : nrRealPlaces K = 2 := by
      have := card_add_two_mul_card_eq_rank K
      omega
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hR, hC]
  obtain ⟨w', hw'ne⟩ := exists_ne_place hcard w
  have hall : ∀ v : InfinitePlace K, v = w ∨ v = w' := by
    intro v
    by_contra hv
    push_neg at hv
    have hinj : Function.Injective (![w, w', v] : Fin 3 → InfinitePlace K) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [hw'ne, hw'ne.symm, hv.1, hv.2, hv.1.symm, hv.2.symm] at hij ⊢
    have : 3 ≤ Fintype.card (InfinitePlace K) := Fintype.card_le_of_injective _ hinj
    omega
  haveI : Unique {v : InfinitePlace K // v ≠ w'} :=
    { default := ⟨w, hw'ne.symm⟩
      uniq := fun ⟨v, hv⟩ => Subtype.ext ((hall v).resolve_right hv) }
  haveI : Unique (Fin (Units.rank K)) := by
    rw [hrank]; infer_instance
  let e : {v : InfinitePlace K // v ≠ w'} ≃ Fin (Units.rank K) := Equiv.ofUnique _ _
  let fam : Fin (Units.rank K) → (𝓞 K)ˣ := fun _ => u
  have hreal : IsReal w := by
    refine (or_iff_not_imp_right.mp (isReal_or_isComplex w)) ?_
    intro hc
    have : 0 < nrComplexPlaces K := Fintype.card_pos_iff.mpr ⟨⟨w, hc⟩⟩
    omega
  have hmult : (mult w : ℝ) = 1 := by simp [IsReal.mult_eq_one hreal]
  have hlogpos : 0 < Real.log (w (u : K)) := Real.log_pos hw
  have hdef : (default : {v : InfinitePlace K // v ≠ w'}).val = w := by
    have : (default : {v : InfinitePlace K // v ≠ w'}) = ⟨w, hw'ne.symm⟩ :=
      Subsingleton.elim _ _
    rw [this]
  have hdet : regOfFamily fam = Real.log (w (u : K)) := by
    rw [regOfFamily_eq_det fam w' e, Matrix.det_unique, Matrix.of_apply,
      show e default = default from Equiv.ofUnique_apply _ _ _]
    -- (of f) default default = f default default = mult(default) * log(default (fam default))
    simp only [fam, Matrix.of_apply]
    rw [hdef, hmult, one_mul, abs_of_pos hlogpos]
  have hmax : IsMaxRank fam :=
    (regOfFamily_ne_zero_iff (u := fam)).mp (by rw [hdet]; exact hlogpos.ne')
  have idx := regOfFamily_div_regulator fam
  have hRpos := regulator_pos K
  have hone : (1 : ℝ) ≤ regOfFamily fam / regulator K := by
    rw [idx]
    have hne : (Subgroup.closure (Set.range fam) ⊔ torsion K).index ≠ 0 := by
      rw [← Subgroup.finiteIndex_iff, ← finiteIndex_iff_sup_torsion_finiteIndex,
        ← isMaxRank_iff_closure_finiteIndex]
      exact hmax
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have : regulator K ≤ regOfFamily fam := by linarith [(le_div_iff₀ hRpos).mp hone]
  rwa [hdet] at this

lemma isUnit_of_norm_int {K : Type} [Field K] [NumberField K] {x : 𝓞 K}
    (h : Algebra.norm ℤ x = 1 ∨ Algebra.norm ℤ x = -1) : IsUnit x := by
  rw [NumberField.isUnit_iff_norm]
  have : (RingOfIntegers.norm ℚ x : ℚ) = Algebra.norm ℚ (x : K) := by
    simp [RingOfIntegers.coe_norm]
  have h' : (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (x : K) := Algebra.coe_norm_int x
  rcases h with h | h <;> simp [this, ← h', h]

end
end Erdos1140Residue

/-
In the case 2n = t²+1, the element t + s (with s² = t²+1) is an algebraic
integer of norm -1, hence a unit, and some infinite place takes a value
strictly between 1 and 2t+1. Combined with h = 2 this gives the residue bound.
-/

open Erdos1140 NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial Algebra
open scoped Real

namespace Erdos1140Residue

noncomputable section

lemma isIntegral_of_sq_eq_nat {K : Type} [Field K] (s : K) (m : ℕ)
    (hs : s ^ 2 = (m : K)) : IsIntegral ℤ s := by
  refine ⟨X ^ 2 - C (m : ℤ), ?_, ?_⟩
  · exact monic_X_pow_sub_C _ (by decide)
  · simp [hs]

/-- `t + s` is integral over ℤ when `s² = t² + 1`. -/
lemma isIntegral_t_add_s {K : Type} [Field K] [NumberField K] (t : ℕ) (s : K)
    (hs : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K)) :
    IsIntegral ℤ ((t : K) + s) := by
  have : (t : K) = algebraMap ℤ K (t : ℤ) := by simp
  rw [this]
  exact (isIntegral_algebraMap (x := (t : ℤ))).add
    (isIntegral_of_sq_eq_nat s (t ^ 2 + 1) hs)

lemma t_add_s_eval {K : Type} [Field K] (t : ℕ) (s : K)
    (hs : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K)) :
    ((t : K) + s) ^ 2 - 2 * (t : K) * ((t : K) + s) - 1 = 0 := by
  have : s ^ 2 = (t : K) ^ 2 + 1 := by
    simpa [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hs
  linear_combination this

/-- The monic polynomial `X² - 2t X - 1`. -/
def pUnit (t : ℕ) : ℚ[X] := X ^ 2 - C (2 * (t : ℚ)) * X - 1

lemma pUnit_eq (t : ℕ) : pUnit t = X ^ 2 - (C (2 * (t : ℚ)) * X + 1) := by
  unfold pUnit
  ring

lemma degree_lower (t : ℕ) : degree (C (2 * (t : ℚ)) * X + 1 : ℚ[X]) < 2 := by
  have h1 : degree (C (2 * (t : ℚ)) * X : ℚ[X]) ≤ 1 := degree_C_mul_X_le _
  have h2 : degree (1 : ℚ[X]) ≤ 0 := degree_one_le
  exact lt_of_le_of_lt (degree_add_le_of_degree_le h1 (h2.trans (by decide))) (by decide)

lemma monic_pUnit (t : ℕ) : (pUnit t).Monic := by
  have hdeg : (C (2 * (t : ℚ)) * X + 1).degree < (X ^ 2 : ℚ[X]).degree := by
    rw [degree_X_pow]
    exact degree_lower t
  rw [pUnit_eq, Monic, leadingCoeff_sub_of_degree_lt hdeg]
  simp

lemma natDegree_pUnit (t : ℕ) : (pUnit t).natDegree = 2 := by
  have hlt : (C (2 * (t : ℚ)) * X + 1).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    have hne : C (2 * (t : ℚ)) * X + 1 ≠ 0 := by
      intro h0
      apply_fun (eval (0 : ℚ)) at h0
      simpa [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero] using h0
    exact (natDegree_lt_iff_degree_lt hne).mpr (degree_lower t)
  rw [pUnit_eq, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

lemma aeval_pUnit {K : Type} [Field K] [Algebra ℚ K] (t : ℕ) (s : K)
    (hs : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K)) :
    aeval ((t : K) + s) (pUnit t) = 0 := by
  simp [pUnit, t_add_s_eval t s hs]

lemma not_isSquare_t_sq_add_one {t : ℕ} (ht : 1 ≤ t) : ¬ IsSquare (t ^ 2 + 1) := by
  rintro ⟨k, hk⟩
  have hk' : k ^ 2 = t ^ 2 + 1 := by simpa [pow_two] using hk.symm
  have hlt : t < k := lt_of_pow_lt_pow_left' 2 (by omega)
  have : (t + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
  nlinarith

lemma irreducible_pUnit {t : ℕ} (ht : 1 ≤ t) : Irreducible (pUnit t) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?deg ?root
  · rw [natDegree_pUnit]; decide
  · intro r hr
    have heval : r ^ 2 - 2 * (t : ℚ) * r - 1 = 0 := by
      simpa [pUnit, eval, IsRoot] using hr
    have hsq : (r - (t : ℚ)) ^ 2 = ((t ^ 2 + 1 : ℕ) : ℚ) := by
      have : ((t ^ 2 + 1 : ℕ) : ℚ) = (t : ℚ) ^ 2 + 1 := by simp [Nat.cast_add, Nat.cast_pow]
      nlinarith
    have : IsSquare ((t ^ 2 + 1 : ℕ) : ℚ) := ⟨r - (t : ℚ), by simpa [pow_two] using hsq.symm⟩
    exact (not_isSquare_t_sq_add_one ht) (Rat.isSquare_natCast_iff.mp this)

lemma minpoly_t_add_s {K : Type} [Field K] [NumberField K] {t : ℕ} (ht : 1 ≤ t) (s : K)
    (hs : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K)) :
    minpoly ℚ ((t : K) + s) = pUnit t :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_pUnit ht) (aeval_pUnit t s hs)
    (monic_pUnit t)).symm

lemma adjoin_t_add_s_eq_top {K : Type} [Field K] [NumberField K] {t : ℕ} (s : K)
    (hadj : Algebra.adjoin ℚ ({s} : Set K) = ⊤) :
    Algebra.adjoin ℚ ({(t : K) + s} : Set K) = ⊤ := by
  apply le_antisymm
  · rw [← hadj]
    apply Algebra.adjoin_le
    simp only [Set.singleton_subset_iff]
    have htmem : (t : K) ∈ Algebra.adjoin ℚ ({s} : Set K) := by
      have : (t : K) = algebraMap ℚ K (t : ℚ) := by simp
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    exact add_mem htmem (subset_adjoin (Set.mem_singleton s))
  · rw [← hadj]
    apply Algebra.adjoin_le
    simp only [Set.singleton_subset_iff]
    have hts : (t : K) + s ∈ Algebra.adjoin ℚ ({(t : K) + s} : Set K) :=
      subset_adjoin (Set.mem_singleton _)
    have htmem : (t : K) ∈ Algebra.adjoin ℚ ({(t : K) + s} : Set K) := by
      have : (t : K) = algebraMap ℚ K (t : ℚ) := by simp
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    set S := Algebra.adjoin ℚ ({(t : K) + s} : Set K)
    have hsub : ((t : K) + s) - (t : K) ∈ S := sub_mem hts htmem
    have hs' : s = ((t : K) + s) - (t : K) := by ring
    show s ∈ S
    rw [hs']
    exact hsub

lemma norm_t_add_s {K : Type} [Field K] [NumberField K] {t : ℕ} (ht : 1 ≤ t) (s : K)
    (hs : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K))
    (hadj : Algebra.adjoin ℚ ({s} : Set K) = ⊤) :
    Algebra.norm ℚ ((t : K) + s) = -1 := by
  have hinter : IsIntegral ℚ ((t : K) + s) := (isIntegral_t_add_s t s hs).tower_top
  have htop := adjoin_t_add_s_eq_top (t := t) s hadj
  let pb := PowerBasis.ofAdjoinEqTop' hinter htop
  have hgen : pb.gen = (t : K) + s := PowerBasis.ofAdjoinEqTop'_gen hinter htop
  have hdim : pb.dim = 2 := by
    rw [PowerBasis.ofAdjoinEqTop'_dim, minpoly_t_add_s ht s hs, natDegree_pUnit]
  have hcoeff : (minpoly ℚ ((t : K) + s)).coeff 0 = -1 := by
    rw [minpoly_t_add_s ht s hs]
    simp [pUnit]
  rw [← hgen, PowerBasis.norm_gen_eq_coeff_zero_minpoly, hgen, hdim, hcoeff]
  norm_num

lemma isReal_of_nrComplexPlaces_eq_zero {K : Type} [Field K] [NumberField K]
    (hC : nrComplexPlaces K = 0) (w : InfinitePlace K) : IsReal w := by
  classical
  refine (or_iff_not_imp_right.mp (isReal_or_isComplex w)) ?_
  intro hc
  have : 0 < nrComplexPlaces K := Fintype.card_pos_iff.mpr ⟨⟨w, hc⟩⟩
  omega

/-- The infinite-place values of `t + s` are `t + √(t²+1)` or `√(t²+1) - t`. -/
lemma place_value_t_add_s {K : Type} [Field K] [NumberField K]
    (hC : nrComplexPlaces K = 0) {t : ℕ} (s : K)
    (hs : s ^ 2 = ((t ^ 2 + 1 : ℕ) : K)) (w : InfinitePlace K) :
    w ((t : K) + s) = (t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 1) ∨
      w ((t : K) + s) = Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ) := by
  have hreal := isReal_of_nrComplexPlaces_eq_zero hC w
  let φ := embedding_of_isReal hreal
  have hnorm : w ((t : K) + s) = ‖φ ((t : K) + s)‖ := (norm_embedding_of_isReal hreal _).symm
  have hφ : φ ((t : K) + s) = (t : ℝ) + φ s := by
    simp [φ, map_add]
  have hφs2 : φ s ^ 2 = (t : ℝ) ^ 2 + 1 := by
    have := congrArg φ hs
    simp [map_pow, φ] at this
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using this
  have hsq : (Real.sqrt ((t : ℝ) ^ 2 + 1)) ^ 2 = (t : ℝ) ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hsign : φ s = Real.sqrt ((t : ℝ) ^ 2 + 1) ∨
      φ s = -Real.sqrt ((t : ℝ) ^ 2 + 1) :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (hφs2.trans hsq.symm)
  have habs : w ((t : K) + s) = |(t : ℝ) + φ s| := by
    rw [hnorm, hφ, Real.norm_eq_abs]
  rcases hsign with hp | hn
  · left
    have : 0 ≤ (t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 1) := by positivity
    rw [habs, hp, abs_of_nonneg this]
  · right
    have hgt : (t : ℝ) < Real.sqrt ((t : ℝ) ^ 2 + 1) := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [hsq]
      linarith
    have : (t : ℝ) + φ s = - (Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ)) := by
      rw [hn]; ring
    rw [habs, this, abs_neg, abs_of_nonneg (sub_nonneg.mpr hgt.le)]

lemma sqrt_t_sq_add_one_lt_t_add_one {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt ((t : ℝ) ^ 2 + 1) < (t : ℝ) + 1 := by
  have htℝ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  nlinarith

lemma residue_bound_of_shapeOne {n t : ℕ} (hlarge : 2 ^ 29 < n)
    (hp : Erdos1140Prop n) (pt : t.Prime) (ot : Odd t) (shape : 2 * n = t ^ 2 + 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ nrComplexPlaces K = 0 ∧ discr K = 8 * (n : ℤ) ∧
      dedekindZeta_residue K ≤
        4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
  have ht : 1 ≤ t := le_trans (by decide : 1 ≤ 2) pt.two_le
  have htℝ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨K, _, _, s, hs, hadj, hclass, hfin, hC, hD⟩ :=
    NearSquare1140.near n t (n_prime hp) pt ot shape (inert_of_shape hp pt shape)
  refine ⟨K, inferInstance, inferInstance, hfin, hC, hD, ?_⟩
  rw [residue_bound_iff K n hfin hC hD (by have := hp.1; omega)]
  have hinter := isIntegral_t_add_s t s hs
  let α : 𝓞 K := ⟨(t : K) + s, hinter⟩
  have hαK : (α : K) = (t : K) + s := rfl
  have hNℚ : Algebra.norm ℚ ((t : K) + s) = -1 := norm_t_add_s ht s hs hadj
  have hN : Algebra.norm ℤ α = -1 := by
    have hcoeN := Algebra.coe_norm_int α
    have : ((Algebra.norm ℤ α : ℤ) : ℚ) = -1 := by
      rw [hcoeN, hαK, hNℚ]
    exact Int.cast_injective this
  have hunit : IsUnit α := isUnit_of_norm_int (Or.inr hN)
  let u : (𝓞 K)ˣ := hunit.unit
  have hcoe : (u : K) = (t : K) + s := by
    change algebraMap (𝓞 K) K (hunit.unit : 𝓞 K) = _
    rw [IsUnit.unit_spec]
    rfl
  have hA : 1 < (t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 1) := by
    have : 0 < Real.sqrt ((t : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
    linarith
  have hprod : ∀ w : InfinitePlace K,
      w ((t : K) + s) = (t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 1) ∨
        w ((t : K) + s) = Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ) :=
    fun w => place_value_t_add_s hC s hs w
  have ⟨w, hwA⟩ : ∃ w : InfinitePlace K,
      w ((t : K) + s) = (t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 1) := by
    have hprod_abs : (∏ w : InfinitePlace K, w ((t : K) + s) ^ (mult w)) =
        |(Algebra.norm ℚ ((t : K) + s) : ℝ)| := by
      simpa using (prod_eq_abs_norm ((t : K) + s))
    have habsN : |(Algebra.norm ℚ ((t : K) + s) : ℝ)| = 1 := by
      simp [hNℚ]
    have hcard : Fintype.card (InfinitePlace K) = 2 := by
      have hR : nrRealPlaces K = 2 := by
        have := card_add_two_mul_card_eq_rank K
        omega
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hR, hC]
    by_contra hnone
    push_neg at hnone
    have hall : ∀ w : InfinitePlace K,
        w ((t : K) + s) = Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ) :=
      fun w => (hprod w).resolve_left (hnone w)
    have hsmall : Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ) < 1 := by
      linarith [sqrt_t_sq_add_one_lt_t_add_one ht]
    have hpos : 0 < Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ) := by
      have : (t : ℝ) < Real.sqrt ((t : ℝ) ^ 2 + 1) := by
        apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
        rw [Real.sq_sqrt (by positivity)]
        linarith
      linarith
    have : (∏ w : InfinitePlace K, w ((t : K) + s) ^ (mult w)) < 1 := by
      have hmul (w : InfinitePlace K) : (mult w : ℕ) = 1 :=
        IsReal.mult_eq_one (isReal_of_nrComplexPlaces_eq_zero hC w)
      have heq : (∏ w : InfinitePlace K, w ((t : K) + s) ^ (mult w)) =
          ∏ _w : InfinitePlace K, (Real.sqrt ((t : ℝ) ^ 2 + 1) - (t : ℝ)) := by
        refine Finset.prod_congr rfl ?_
        intro w _
        rw [hall, hmul, pow_one]
      rw [heq, Finset.prod_const, Finset.card_univ, hcard, pow_two]
      nlinarith [hsmall, hpos]
    linarith
  have hw1 : 1 < w (u : K) := by
    rw [hcoe, hwA]; exact hA
  have hwlt : w (u : K) < 2 * (t : ℝ) + 1 := by
    rw [hcoe, hwA]
    linarith [sqrt_t_sq_add_one_lt_t_add_one ht]
  have hRle : regulator K ≤ Real.log (w (u : K)) :=
    regulator_le_log_of_unit hfin hC u hw1
  have hRle' : regulator K ≤ Real.log (2 * (t : ℝ) + 1) :=
    hRle.trans <| (Real.log_le_log_iff (by linarith) (by positivity)).mpr hwlt.le
  have ht_le : 2 * (t : ℝ) + 1 ≤ 8 * (n : ℝ) := by
    have htn : t < n := by
      have : t ^ 2 = 2 * n - 1 := by omega
      have : t ^ 2 < n ^ 2 := by
        have : 1 < n := by omega
        nlinarith
      exact lt_of_pow_lt_pow_left' 2 this
    have : 2 * t + 1 ≤ 2 * n + 1 := by omega
    have : (2 * (t : ℝ) + 1) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hlogle : Real.log (2 * (t : ℝ) + 1) ≤ Real.log (8 * (n : ℝ)) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mpr ht_le
  have hcl : (classNumber K : ℝ) = 2 := by exact_mod_cast hclass
  have hreg := regulator_pos K
  have : regulator K * classNumber K ≤ 2 * Real.log (8 * (n : ℝ)) := by
    rw [hcl, mul_comm (regulator K)]
    nlinarith
  exact this

end
end Erdos1140Residue

/-
In the case n ≡ 3 (mod 4), Epure–Gica Remark 2 gives 2n = t² - 2 with 4 ∣ t.
The unique ideal of norm 2 is generated by t + √(2n), all Minkowski-small
prime ideals are principal (odd ones are inert), and the explicit unit
(t²-1) + t √(t²-2) has infinite-place value < 2t²-1 = 4n+3 ≤ 8n, so h = 1
yields the residue bound.
-/

open Erdos1140 NumberField NumberField.InfinitePlace NumberField.Units
open QuadraticNumberFields QuadraticAlgebra
open scoped Real nonZeroDivisors

namespace Erdos1140Residue
open Qsqrtd NearSquare1140

noncomputable section

lemma t_of_shapeThree {n : ℕ} (res : n % 4 = 3) (prop : Erdos1140Prop n) :
    ∃ t : ℕ, 4 ∣ t ∧ 2 * n = t ^ 2 - 2 ∧ 2 ≤ t := by
  obtain ⟨y, hy⟩ := shapeThree res prop (fun x => ne_two_sq_add_one prop x)
  have hypos : 0 < 4 * y := by
    have : 0 < 2 * n + 2 := by
      have := prop.1
      omega
    nlinarith
  have ht2 : 2 ≤ 4 * y := by omega
  have hsub : 2 * n = (4 * y) ^ 2 - 2 := by
    have : 2 ≤ (4 * y) ^ 2 := Nat.le_trans (by decide : 2 ≤ 4) (Nat.pow_le_pow_left ht2 2)
    omega
  exact ⟨4 * y, ⟨y, rfl⟩, hsub, ht2⟩

/-- Analogue of Epure–Gica 4.1 (ii) for the shape 2n = t² - 2:
2n is a quadratic nonresidue modulo every prime q with 2 < q < t. -/
lemma inert_of_shapeThree {n t : ℕ} (hp : Erdos1140Prop n)
    (shape : 2 * n = t ^ 2 - 2) (ht : 3 ≤ t) :
    ∀ q : ℕ, q.Prime → 2 < q → q < t → ¬ IsSquare ((2 * n : ℕ) : ZMod q) := by
  intro q hq hq2 hqt hs
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨c, hc_even, hc_lt, hc_sq⟩ := even_lift_of_isSquare hq (by omega) hs
  have hshape' : t ^ 2 = 2 * n + 2 := by
    have hle : 2 ≤ t ^ 2 :=
      Nat.le_trans (by decide : 2 ≤ 9) (Nat.pow_le_pow_left ht 2)
    calc
      t ^ 2 = t ^ 2 - 2 + 2 := (Nat.sub_add_cancel hle).symm
      _ = 2 * n + 2 := by rw [shape]
  have c2_lt : c ^ 2 < 2 * n := by
    have h1 : c ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hc_lt (by decide : 2 ≠ 0)
    have h2 : q ^ 2 < t ^ 2 := Nat.pow_lt_pow_left hqt (by decide : 2 ≠ 0)
    nlinarith
  obtain ⟨k, hk⟩ := hc_even
  have hck : c = 2 * k := by rw [hk, two_mul]
  have hc4 : c ^ 2 = 4 * k ^ 2 := by rw [hck]; ring
  have hk2 : 2 * k ^ 2 < n := by nlinarith
  have pr := hp.2 k hk2
  have hc_sq' : (c : ZMod q) ^ 2 = 2 * (n : ZMod q) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hc_sq
  have hc4' : (c : ZMod q) ^ 2 = 4 * (k : ZMod q) ^ 2 := by
    simp [hck, pow_two]
    ring
  have two_n_eq : (2 : ZMod q) * (n : ZMod q) = 4 * (k : ZMod q) ^ 2 :=
    hc_sq'.symm.trans hc4'
  have two_ne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h | h <;> omega
  have zmod_zero : (n : ZMod q) - 2 * (k : ZMod q) ^ 2 = 0 := by
    have : (2 : ZMod q) * ((n : ZMod q) - 2 * (k : ZMod q) ^ 2) = 0 := by
      calc
        (2 : ZMod q) * ((n : ZMod q) - 2 * (k : ZMod q) ^ 2)
          = (2 : ZMod q) * n - 4 * (k : ZMod q) ^ 2 := by ring
        _ = 0 := by rw [two_n_eq, sub_self]
    exact (mul_eq_zero.mp this).resolve_left two_ne
  have dvd : q ∣ n - 2 * k ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff (n - 2 * k ^ 2) q).mp
    rw [Nat.cast_sub (Nat.le_of_lt hk2)]
    push_cast
    exact zmod_zero
  have eqp : n - 2 * k ^ 2 = q := ((Nat.prime_dvd_prime_iff_eq hq pr).mp dvd).symm
  have hsum : 2 * n = c ^ 2 + 2 * q := by
    have hle' : 2 * k ^ 2 ≤ n := Nat.le_of_lt hk2
    have hn : n = q + 2 * k ^ 2 := by
      rw [← eqp]
      exact (Nat.sub_add_cancel hle').symm
    linarith [hn, hc4]
  have c_le : c ≤ q - 1 := Nat.le_pred_of_lt hc_lt
  have bound : 2 * n ≤ (q - 1) ^ 2 + 2 * q := by
    have : c ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left c_le 2
    nlinarith [hsum]
  have iden : (q - 1) ^ 2 + 2 * q = q ^ 2 + 1 := by
    cases q with
    | zero => omega
    | succ q => simp; ring
  have : 2 * n < 2 * n := by
    calc
      2 * n ≤ (q - 1) ^ 2 + 2 * q := bound
      _ = q ^ 2 + 1 := iden
      _ ≤ (t - 1) ^ 2 + 1 := by
        have : q ≤ t - 1 := Nat.le_pred_of_lt hqt
        exact Nat.add_le_add_right (Nat.pow_le_pow_left this 2) 1
      _ < t ^ 2 - 2 := by
        have : (t - 1) ^ 2 + 1 < t ^ 2 - 2 := by
          have h1 : 1 ≤ t := le_trans (by decide : 1 ≤ 3) ht
          have h2 : 2 ≤ t ^ 2 :=
            Nat.le_trans (by decide : 2 ≤ 9) (Nat.pow_le_pow_left ht 2)
          zify
          nlinarith
        exact this
      _ = 2 * n := shape.symm
  exact (lt_irrefl _ this)

lemma sqrt_t_sq_sub_two_lt_t {t : ℕ} (ht : 2 ≤ t) :
    Real.sqrt ((t : ℝ) ^ 2 - 2) < (t : ℝ) := by
  have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 ≤ (t : ℝ) ^ 2 - 2 := by nlinarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [Real.sq_sqrt hpos]
  nlinarith

set_option maxHeartbeats 800000 in
lemma residue_bound_of_shapeThree {n : ℕ} (hlarge : 2 ^ 29 < n)
    (hp : Erdos1140Prop n) (res : n % 4 = 3) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ nrComplexPlaces K = 0 ∧ NumberField.discr K = 8 * (n : ℤ) ∧
      dedekindZeta_residue K ≤
        4 * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
  classical
  obtain ⟨t, _ht4, shape, ht⟩ := t_of_shapeThree res hp
  have ht3 : 4 ≤ t := by
    -- t = 4y and 2 ≤ t already; actually 4 ∣ t and 2 ≤ t imply 4 ≤ t
    obtain ⟨y, rfl⟩ := _ht4
    have : 1 ≤ y := by omega
    exact Nat.mul_le_mul_left 4 this
  have inert := inert_of_shapeThree hp shape (le_trans (by decide : 3 ≤ 4) ht3)
  have oddn : n % 2 = 1 := by omega
  let d : ℤ := 2 * n
  have sf : Squarefree (2 * n) := squarefree_two_n hp hlarge
  letI : Fact (Squarefree d) := ⟨by dsimp [d]; exact_mod_cast (Int.squarefree_natCast.mpr sf)⟩
  letI : Fact (d ≠ 1) := ⟨by dsimp [d]; omega⟩
  haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨not_isSquare_rat_two_n hp hlarge⟩
  have pos : 0 < d := by dsimp [d]; have := hp.1; omega
  have md : d % 4 ≠ 1 := by
    dsimp [d]
    obtain ⟨u, hu⟩ := n_odd hp hlarge
    have : (n : ℤ) = 2 * u + 1 := by exact_mod_cast hu
    have : d = 4 * u + 2 := by dsimp [d]; omega
    omega
  have form : d = (t : ℤ) ^ 2 - 2 := by
    dsimp [d]
    have h2 : 2 ≤ t ^ 2 :=
      Nat.le_trans (by decide : 2 ≤ 16) (Nat.pow_le_pow_left ht3 2)
    have hcast : ((t ^ 2 - 2 : ℕ) : ℤ) = (t : ℤ) ^ 2 - 2 := by
      simp [Nat.cast_sub h2, Nat.cast_pow]
    calc
      (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) := by simp
      _ = ((t ^ 2 - 2 : ℕ) : ℤ) := by rw [shape]
      _ = (t : ℤ) ^ 2 - 2 := hcast
  let K := Qsqrtd (d : ℚ)
  let s : K := QuadraticAlgebra.omega
  have hfin : Module.finrank ℚ K = 2 := Qsqrtd.finrank_ratAlgebra_eq_two (d : ℚ)
  have hC : nrComplexPlaces K = 0 := Qsqrtd.nrComplexPlaces_eq_zero_of_pos d pos
  have hD : NumberField.discr K = 8 * (n : ℤ) := by
    have hdisc : NumberField.discr K = 4 * d :=
      QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d md
    dsimp [d] at hdisc
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdisc
  refine ⟨K, inferInstance, inferInstance, hfin, hC, hD, ?_⟩
  rw [residue_bound_iff K n hfin hC hD (by have := hp.1; omega)]
  let e := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d md
  let j : QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] 𝓞 K :=
    QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv e.symm
  have coe_j (a b : ℤ) :
      (algebraMap (𝓞 K) K (j ⟨a, b⟩)) =
        (a : K) + (b : K) * QuadraticAlgebra.omega := by
    have hφ := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_of_embedding_apply
      (Zsqrtd.toQsqrtdHom d) (Zsqrtd.toQsqrtdHom_injective d)
      (fun _ hx =>
        QuadraticNumberFields.RingOfIntegers.exists_zsqrtd_of_isIntegral_of_ne_one_mod_four
          d Fact.out Fact.out md hx)
      (fun z => QuadraticNumberFields.RingOfIntegers.isIntegral_toQsqrtd d z)
      (j ⟨a, b⟩)
    have he : e (j ⟨a, b⟩) = ⟨a, b⟩ := by
      simp [j, QuadraticNumberFields.RingOfIntegers.ringEquivToIntAlgEquiv]
    have hto : Zsqrtd.toQsqrtdHom d ⟨a, b⟩ =
        (a : K) + (b : K) * QuadraticAlgebra.omega := by
      change (⟨(a : ℚ), (b : ℚ)⟩ : K) = (a : K) + (b : K) * QuadraticAlgebra.omega
      rw [QuadraticAlgebra.mk_eq_add_smul_omega]
      simp [Algebra.smul_def]
    have hφ' : Zsqrtd.toQsqrtdHom d (e (j ⟨a, b⟩)) = (j ⟨a, b⟩ : K) := by
      simpa [e, QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one]
        using hφ
    rw [he] at hφ'
    exact hφ'.symm.trans hto
  obtain ⟨Q, qn, uni⟩ := unique_norm_two j (by simp [d, show (2 : ZMod 2) = 0 from rfl])
  have hQprin : Q.val.IsPrincipal := by
    let x2 := j ⟨(t : ℤ), 1⟩
    have hN2 : Algebra.norm ℤ x2 = 2 := by
      rw [coordinate_norm]
      have : (t : ℤ) ^ 2 - d * (1 : ℤ) ^ 2 = 2 := by rw [form]; ring
      exact this
    have hsp : (Ideal.span {x2}).absNorm = 2 := by
      rw [Ideal.absNorm_span_singleton, hN2]
      norm_num
    exact ⟨x2, (uni _ hsp).symm⟩
  have hclass : NumberField.classNumber K = 1 := by
    apply NearSquare1140.class_one (t - 1)
    · intro c
      obtain ⟨I, hc, B⟩ := NumberField.exists_ideal_in_class_of_norm_le c
      refine ⟨I, hc, ?_⟩
      rw [show NumberField.InfinitePlace.nrComplexPlaces K = 0 from hC, hfin,
        show NumberField.discr K = 4 * d from
          QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_ne_one d md] at B
      have dp : (0 : ℝ) ≤ d := by exact_mod_cast pos.le
      norm_num [abs_of_nonneg dp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at B
      have aux : ((I.val.absNorm : ℝ)) ^ 2 ≤ d := by
        nlinarith [Real.sq_sqrt dp, Nat.cast_nonneg (α := ℝ) I.val.absNorm,
          Real.sqrt_nonneg (d : ℝ)]
      have ee : (d : ℝ) = (t : ℝ) ^ 2 - 2 := by exact_mod_cast form
      by_contra! no
      have hge : (t : ℝ) ≤ (I.val.absNorm : ℝ) := by
        exact_mod_cast (show t ≤ I.val.absNorm by omega)
      nlinarith [aux, ee, hge, sq_nonneg ((I.val.absNorm : ℝ) - t)]
    · intro P hP bound
      letI : P.val.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero P)
      obtain ⟨p, i, _, pm, hpP, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
      have le : Ideal.span {(p : 𝓞 K)} ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr pm
      have size : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
        rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hfin]
      obtain ⟨k, hk, eq⟩ := (Nat.dvd_prime_pow hpP).mp (size ▸ Ideal.absNorm_dvd_absNorm_of_le le)
      interval_cases k
      · exact (hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using eq))).elim
      · have nP : P.val.absNorm = p := by simpa using eq
        by_cases two : p = 2
        · have ePQ : P = Q := Subtype.ext (uni P.val (nP.trans two))
          rw [ePQ]; exact hQprin
        · obtain ⟨f, hf⟩ := prime_quot P.val hpP nP
          letI : Fact p.Prime := ⟨hpP⟩
          let u := f (j QuadraticAlgebra.omega)
          have ur : u ^ 2 = ((2 * n : ℕ) : ZMod p) := by
            simpa only [d, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul,
              Nat.cast_ofNat] using omega_eval j f
          exact (inert p hpP (by have := hpP.two_le; omega)
            (by
              have : p = P.val.absNorm := nP.symm
              have : p ≤ t - 1 := by exact_mod_cast (this ▸ bound)
              omega) ⟨u, by simpa [sq] using ur.symm⟩).elim
      · exact ⟨(p : 𝓞 K),
          (SmallPrimes1140.of_le_same le (size.trans eq.symm)
            (Nat.ne_of_gt (Ideal.absNorm_pos_of_nonZeroDivisors P))).symm⟩
  -- The fundamental-type unit ε = (t²-1) + t √(t²-2)
  let x := j ⟨(t : ℤ) ^ 2 - 1, t⟩
  have hN : Algebra.norm ℤ x = 1 := by
    rw [coordinate_norm]
    have : ((t : ℤ) ^ 2 - 1) ^ 2 - d * (t : ℤ) ^ 2 = 1 := by rw [form]; ring
    exact this
  have hunit : IsUnit x := isUnit_of_norm_int (Or.inl hN)
  let u : (𝓞 K)ˣ := hunit.unit
  have hcoe : (u : K) =
      algebraMap ℤ K ((t : ℤ) ^ 2 - 1) + algebraMap ℤ K t * s := by
    change algebraMap (𝓞 K) K (hunit.unit : 𝓞 K) = _
    rw [IsUnit.unit_spec]
    exact coe_j ((t : ℤ) ^ 2 - 1) (t : ℤ)
  have hA : 1 < ((t : ℝ) ^ 2 - 1) + (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by
    have hsqrtpos : 0 < Real.sqrt ((t : ℝ) ^ 2 - 2) := by
      apply Real.sqrt_pos.2
      have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
      nlinarith
    have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hprod : ∀ w : InfinitePlace K,
      w ((u : K)) =
          ((t : ℝ) ^ 2 - 1) + (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) ∨
        w ((u : K)) =
          ((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by
    intro w
    have hreal := isReal_of_nrComplexPlaces_eq_zero hC w
    let φ := embedding_of_isReal hreal
    have hnorm : w (u : K) = ‖φ (u : K)‖ := (norm_embedding_of_isReal hreal _).symm
    have hφ : φ (u : K) = ((t : ℝ) ^ 2 - 1) + (t : ℝ) * φ s := by
      rw [hcoe]
      have h1 : φ ((t : ℤ) ^ 2 - 1 : K) = (t : ℝ) ^ 2 - 1 := by
        simp [map_intCast, Int.cast_sub, Int.cast_pow, Int.cast_one]
      have h2 : φ ((t : ℤ) : K) = (t : ℝ) := by simp [map_intCast]
      simp [map_add, map_mul, h1, h2]
    have hs2 : s ^ 2 = (d : K) := by
      change (QuadraticAlgebra.omega : K) ^ 2 = (d : K)
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
      simp
    have hφs2 : φ s ^ 2 = (t : ℝ) ^ 2 - 2 := by
      have hφd : φ (d : K) = (d : ℝ) := map_intCast (φ : K →+* ℝ) d
      have hmap := congrArg φ hs2
      rw [map_pow] at hmap
      have : φ s ^ 2 = (d : ℝ) := hmap.trans hφd
      have : (d : ℝ) = (t : ℝ) ^ 2 - 2 := by exact_mod_cast form
      exact ‹φ s ^ 2 = (d : ℝ)›.trans this
    have hsq : (Real.sqrt ((t : ℝ) ^ 2 - 2)) ^ 2 = (t : ℝ) ^ 2 - 2 :=
      Real.sq_sqrt (by
        have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
        nlinarith)
    have hsign : φ s = Real.sqrt ((t : ℝ) ^ 2 - 2) ∨
        φ s = -Real.sqrt ((t : ℝ) ^ 2 - 2) :=
      eq_or_eq_neg_of_sq_eq_sq _ _ (hφs2.trans hsq.symm)
    have habs : w (u : K) = |((t : ℝ) ^ 2 - 1) + (t : ℝ) * φ s| := by
      rw [hnorm, hφ, Real.norm_eq_abs]
    have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hposL : 0 ≤ ((t : ℝ) ^ 2 - 1) + (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by
      have : 0 ≤ Real.sqrt ((t : ℝ) ^ 2 - 2) := Real.sqrt_nonneg _
      nlinarith
    have hposS : 0 ≤ ((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by
      have hL : 0 ≤ (t : ℝ) ^ 2 - 1 := by nlinarith [htℝ]
      have hR : 0 ≤ (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) :=
        mul_nonneg (by nlinarith [htℝ]) (Real.sqrt_nonneg _)
      have hsq : ((t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2)) ^ 2 ≤ ((t : ℝ) ^ 2 - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [htℝ])]
        nlinarith
      exact sub_nonneg.mpr ((sq_le_sq₀ hR hL).mp hsq)
    rcases hsign with hp' | hn
    · left
      rw [habs, hp', abs_of_nonneg hposL]
    · right
      rw [habs, hn]
      have : ((t : ℝ) ^ 2 - 1) + (t : ℝ) * (-Real.sqrt ((t : ℝ) ^ 2 - 2)) =
          ((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by ring
      rw [this, abs_of_nonneg hposS]
  have ⟨w, hwA⟩ : ∃ w : InfinitePlace K,
      w (u : K) = ((t : ℝ) ^ 2 - 1) + (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by
    have hNℚ : Algebra.norm ℚ (u : K) = 1 := by
      have h' : (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (x : K) := Algebra.coe_norm_int x
      have hx : (u : K) = (x : K) := by
        change algebraMap (𝓞 K) K (hunit.unit : 𝓞 K) = algebraMap (𝓞 K) K x
        rw [IsUnit.unit_spec]
      rw [hx, ← h', hN]
      norm_num
    have hprod_abs : (∏ w : InfinitePlace K, w (u : K) ^ (mult w)) = 1 := by
      have hpn := prod_eq_abs_norm (u : K)
      simpa [hNℚ] using hpn
    have hcard : Fintype.card (InfinitePlace K) = 2 := by
      have hR : nrRealPlaces K = 2 := by
        have := card_add_two_mul_card_eq_rank K
        omega
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hR, hC]
    by_contra hnone
    push_neg at hnone
    have hall : ∀ w : InfinitePlace K,
        w (u : K) = ((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) :=
      fun w => (hprod w).resolve_left (hnone w)
    have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hposd : (0 : ℝ) < (t : ℝ) ^ 2 - 2 := by nlinarith [htℝ]
    have hsmall :
        ((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) < 1 := by
      have hlt := sqrt_t_sq_sub_two_lt_t ht
      have hsq : (Real.sqrt ((t : ℝ) ^ 2 - 2)) ^ 2 = (t : ℝ) ^ 2 - 2 :=
        Real.sq_sqrt hposd.le
      nlinarith [hlt, hsq, hposd, htℝ]
    have hposS' : 0 ≤ ((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) := by
      have hL : 0 ≤ (t : ℝ) ^ 2 - 1 := by nlinarith [htℝ]
      have hR : 0 ≤ (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2) :=
        mul_nonneg (by nlinarith [htℝ]) (Real.sqrt_nonneg _)
      have hsq : ((t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2)) ^ 2 ≤ ((t : ℝ) ^ 2 - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hposd.le]
        nlinarith
      exact sub_nonneg.mpr ((sq_le_sq₀ hR hL).mp hsq)
    have : (∏ w : InfinitePlace K, w (u : K) ^ (mult w)) < 1 := by
      have hmul (w : InfinitePlace K) : (mult w : ℕ) = 1 :=
        IsReal.mult_eq_one (isReal_of_nrComplexPlaces_eq_zero hC w)
      have heq : (∏ w : InfinitePlace K, w (u : K) ^ (mult w)) =
          ∏ _w : InfinitePlace K,
            (((t : ℝ) ^ 2 - 1) - (t : ℝ) * Real.sqrt ((t : ℝ) ^ 2 - 2)) := by
        refine Finset.prod_congr rfl ?_
        intro w _
        rw [hall, hmul, pow_one]
      rw [heq, Finset.prod_const, Finset.card_univ, hcard, pow_two]
      nlinarith [hsmall, hposS']
    linarith
  have hw1 : 1 < w (u : K) := by
    rw [hwA]; exact hA
  have hwlt : w (u : K) < 2 * (t : ℝ) ^ 2 - 1 := by
    rw [hwA]
    have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have := sqrt_t_sq_sub_two_lt_t ht
    nlinarith
  have hRle : regulator K ≤ Real.log (w (u : K)) :=
    regulator_le_log_of_unit hfin hC u hw1
  have hpos_bound : 0 < 2 * (t : ℝ) ^ 2 - 1 := by
    have htℝ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hRle' : regulator K ≤ Real.log (2 * (t : ℝ) ^ 2 - 1) :=
    hRle.trans <| (Real.log_le_log_iff (by linarith [hw1]) hpos_bound).mpr hwlt.le
  have ht_le : 2 * (t : ℝ) ^ 2 - 1 ≤ 8 * (n : ℝ) := by
    -- 2t² - 1 = 2(2n+2) - 1 = 4n + 3 ≤ 8n
    have ht2 : t ^ 2 = 2 * n + 2 := by
      have hle : 2 ≤ t ^ 2 :=
        Nat.le_trans (by decide : 2 ≤ 16) (Nat.pow_le_pow_left ht3 2)
      calc
        t ^ 2 = t ^ 2 - 2 + 2 := (Nat.sub_add_cancel hle).symm
        _ = 2 * n + 2 := by rw [shape]
    have hnat : 2 * t ^ 2 - 1 = 4 * n + 3 := by
      have : 1 ≤ 2 * t ^ 2 := by
        have : 4 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
        omega
      omega
    have hle : 4 * n + 3 ≤ 8 * n := by
      have : 3 ≤ 4 * n := by
        have : 1 ≤ n := by have := hp.1; omega
        omega
      omega
    have hcast : ((2 * t ^ 2 - 1 : ℕ) : ℝ) = 2 * (t : ℝ) ^ 2 - 1 := by
      have : 1 ≤ 2 * t ^ 2 := by
        have : 4 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
        omega
      simp [Nat.cast_sub this, Nat.cast_mul, Nat.cast_pow]
    have hR : (2 * (t : ℝ) ^ 2 - 1) = 4 * (n : ℝ) + 3 := by
      rw [← hcast, hnat]
      simp
    have hle' : 4 * (n : ℝ) + 3 ≤ 8 * (n : ℝ) := by exact_mod_cast hle
    linarith [hR, hle']
  have hlogle : Real.log (2 * (t : ℝ) ^ 2 - 1) ≤ Real.log (8 * (n : ℝ)) :=
    (Real.log_le_log_iff hpos_bound (by positivity)).mpr ht_le
  have hcl : (classNumber K : ℝ) = 1 := by exact_mod_cast hclass
  have hreg := regulator_pos K
  have hlogpos : 0 ≤ Real.log (8 * (n : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ 8 * (n : ℝ) := by
        have : 1 ≤ 8 * n := by
          have := hp.1
          omega
        exact_mod_cast this
      exact this)
  have : regulator K * classNumber K ≤ 2 * Real.log (8 * (n : ℝ)) := by
    rw [hcl, mul_one]
    nlinarith [hRle', hlogle, hlogpos, hreg]
  exact this

end
end Erdos1140Residue


open Erdos1140Residue

theorem OMA.solution :
    OMA.R_Erdos1140_erdos_1140_variants_at_most_one_exception_R2.H1 := by
  intro n hlarge hp
  have hodd : n % 2 = 1 := Nat.odd_iff.mp (n_odd hp hlarge)
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have h2 : n % 4 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), hodd]
    interval_cases n % 4 <;> simp at h2 ⊢
  rcases hn4 with h1 | h3
  · have hbig : 199 < n := Nat.lt_trans (by decide : 199 < 2 ^ 29) hlarge
    have hm : n % 4 ≠ 3 := by omega
    obtain ⟨t, pt, ot, shape⟩ := shapeOne n hbig (n_prime hp) hm hp
    exact residue_bound_of_shapeOne hlarge hp pt ot shape
  · exact residue_bound_of_shapeThree hlarge hp h3

