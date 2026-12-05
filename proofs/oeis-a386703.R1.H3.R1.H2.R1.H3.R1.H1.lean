import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Order
import Mathlib.Algebra.Ring.Associated
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.Algebra.Divisibility.Units
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Int.NatAbs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
Known result: Ken Ono and David Penniston, The 2-Adic Behavior of the Number
of Partitions into Distinct Parts, Corollary5, JCTA92(2)(2000),138–157,
DOI10.1006/jcta.2000.3057 (refereed).
Credits: @AlfredMelson PR36154 (parent reduction), @connoranderson PR20671,
@maaaakks PR13242, @bcrowther86-eng PR9205 (imported definitions and lemmas),
@ignacio-rocco PR37179 (finite-product functional-equation idea).
Extends our own PR61467; all new proof code is independent. Transparent proof
helpers serialize elaboration to lower peak memory. The proof uses finite
characters of the norm-Euclidean rings Z[sqrt(-2)] and Z[i], and finite
q-binomial specializations, rather than a modular-form comparison.
-/

namespace PartitionModFourResearch

abbrev R := Zsqrtd (-2)

def norm_formula (z : R) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [Zsqrtd.norm, pow_two]
  ring

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) a).mp ha)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) b).mp hb)

instance : IsDomain R := NoZeroDivisors.to_isDomain R

def roundQuot (a n : ℤ) : ℤ := (2 * a + n) / (2 * n)

def roundQuot_bounds (a : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2 * (a - n * roundQuot a n) ∧ 2 * (a - n * roundQuot a n) ≤ n := by
  have hmod := Int.emod_nonneg (2 * a + n) (by omega : 2 * n ≠ 0)
  have hlt := Int.emod_lt_of_pos (2 * a + n) (by omega : 0 < 2 * n)
  have heq := Int.mul_ediv_add_emod (2 * a + n) (2 * n)
  dsimp [roundQuot]
  constructor <;> nlinarith

def quotient (x y : R) : R :=
  ⟨roundQuot (x * star y).re y.norm, roundQuot (x * star y).im y.norm⟩

def remainder (x y : R) : R := x - y * quotient x y

def norm_remainder_lt (x : R) {y : R} (hy : y ≠ 0) :
    (remainder x y).norm < y.norm := by
  have hn0 : y.norm ≠ 0 := by
    exact fun hz => hy ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) y).mp hz)
  have hn : 0 < y.norm := lt_of_le_of_ne
    (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) y) (Ne.symm hn0)
  let a := (x * star y).re - y.norm * (quotient x y).re
  let b := (x * star y).im - y.norm * (quotient x y).im
  have ha : -y.norm ≤ 2 * a ∧ 2 * a ≤ y.norm := by
    exact roundQuot_bounds (x * star y).re hn
  have hb : -y.norm ≤ 2 * b ∧ 2 * b ≤ y.norm := by
    exact roundQuot_bounds (x * star y).im hn
  have hax : 4 * a ^ 2 ≤ y.norm ^ 2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ y.norm - 2 * a)
      (by omega : 0 ≤ y.norm + 2 * a)]
  have hbx : 4 * b ^ 2 ≤ y.norm ^ 2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ y.norm - 2 * b)
      (by omega : 0 ≤ y.norm + 2 * b)]
  have hmul : remainder x y * star y = (⟨a, b⟩ : R) := by
    calc
      remainder x y * star y = x * star y - (y * star y) * quotient x y := by
        dsimp [remainder]
        ring
      _ = x * star y - (y.norm : R) * quotient x y := by
        rw [Zsqrtd.norm_eq_mul_conj]
      _ = _ := by ext <;> simp [a, b]
  have heq : (remainder x y).norm * y.norm = a ^ 2 + 2 * b ^ 2 := by
    rw [← Zsqrtd.norm_conj y, ← Zsqrtd.norm_mul, hmul, norm_formula]
  nlinarith

def natAbs_norm_remainder_lt (x : R) {y : R} (hy : y ≠ 0) :
    (remainder x y).norm.natAbs < y.norm.natAbs := by
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt
    (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) _) (norm_remainder_lt x hy)

instance : EuclideanDomain R where
  toCommRing := inferInstance
  toNontrivial := inferInstance
  quotient := quotient
  remainder := remainder
  quotient_zero x := by ext <;> simp [quotient, roundQuot]
  quotient_mul_add_remainder_eq x y := by dsimp [remainder]; ring
  r := fun x y => x.norm.natAbs < y.norm.natAbs
  r_wellFounded := (measure fun x : R => x.norm.natAbs).wf
  remainder_lt := natAbs_norm_remainder_lt
  mul_left_not_lt x y hy := by
    apply not_lt_of_ge
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    apply Nat.le_mul_of_pos_right
    exact Int.natAbs_pos.mpr (fun hz => hy
      ((Zsqrtd.norm_eq_zero_iff (by decide : (-2 : ℤ) < 0) y).mp hz))

def unit_values (u : Rˣ) : (u : R) = 1 ∨ (u : R) = -1 := by
  have hn : (u : R).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-2 : ℤ) ≤ 0) _).mpr u.isUnit
  rw [norm_formula] at hn
  have hi : (u : R).im = 0 := by nlinarith [sq_nonneg (u : R).re]
  rw [hi] at hn
  have hr : (u : R).re = 1 ∨ (u : R).re = -1 := by
    have h : (u : R).re * (u : R).re = 1 := by nlinarith
    exact mul_self_eq_one_iff.mp h
  rcases hr with h | h
  · left; ext <;> simp [h, hi]
  · right; ext <;> simp [h, hi]

end PartitionModFourResearch

namespace PartitionModFourResearch

open UniqueFactorizationMonoid

abbrev A := Associates R

noncomputable instance : StrongNormalizationMonoid A :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

def associated_cases {x y : R} (h : Associated x y) : x = y ∨ x = -y := by
  obtain ⟨u, hu⟩ := h
  rcases unit_values u with h | h
  · left; simpa [h] using hu
  · right
    have hy : -x = y := by simpa [h] using hu
    simpa using congrArg Neg.neg hy

def aNat : ℕ →* A :=
  Associates.mkMonoidHom.comp (Nat.castRingHom R).toMonoidHom

@[simp] lemma aNat_apply (n : ℕ) : aNat n = Associates.mk (n : R) := rfl

noncomputable def aNorm : A →* ℕ where
  toFun := Quotient.lift (fun z : R => z.norm.natAbs) (by
    intro x y h
    exact congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by decide : (-2 : ℤ) ≤ 0) h))
  map_one' := by change (1 : R).norm.natAbs = 1; simp
  map_mul' x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ x y => exact (congrArg Int.natAbs (Zsqrtd.norm_mul x y)).trans (Int.natAbs_mul _ _)

@[simp] lemma aNorm_mk (z : R) : aNorm (Associates.mk z) = z.norm.natAbs := rfl

@[simp] lemma aNorm_nat (n : ℕ) : aNorm (aNat n) = n ^ 2 := by
  simp [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]

def aNat_injective : Function.Injective aNat := by
  intro m n h
  have he := congrArg aNorm h
  rw [aNorm_nat, aNorm_nat] at he
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) he

def aConjFun : A → A := Quotient.map star (by
  intro x y h
  rcases associated_cases h with h | h
  · rw [h]
  · rw [h, star_neg]
    exact (Associated.refl (star y)).neg_left)

def aConjFun_involutive : Function.Involutive aConjFun := by
  intro x
  induction x using Quotient.inductionOn with
  | _ z => change Associates.mk (star (star z)) = Associates.mk z; rw [star_star]

def aConj : A ≃* A where
  toFun := aConjFun
  invFun := aConjFun
  left_inv := aConjFun_involutive
  right_inv := aConjFun_involutive
  map_mul' x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ z w =>
      change Associates.mk (star (z * w)) = Associates.mk (star z * star w)
      simp [mul_comm]

@[simp] lemma aConj_mk (z : R) : aConj (Associates.mk z) = Associates.mk (star z) := rfl
@[simp] lemma aConj_nat (n : ℕ) : aConj (aNat n) = aNat n := by simp [aNat_apply]
@[simp] lemma aConj_zero : aConj 0 = 0 := by
  change Associates.mk (star (0 : R)) = Associates.mk (0 : R)
  simp
@[simp] lemma aConj_aConj (x : A) : aConj (aConj x) = x := aConjFun_involutive x
@[simp] lemma aNorm_conj (x : A) : aNorm (aConj x) = aNorm x := by
  induction x using Quotient.inductionOn with
  | _ z => simp [Zsqrtd.norm_conj]

def mul_conj (x : A) : x * aConj x = aNat (aNorm x) := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change Associates.mk (z * star z) = Associates.mk ((z.norm.natAbs : ℕ) : R)
    rw [← Zsqrtd.norm_eq_mul_conj]
    have hz : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := by
      rw [Int.natCast_natAbs, abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : R)) hz.symm

def mk_int_natAbs (m : ℤ) : Associates.mk (m : R) = aNat m.natAbs := by
  apply Associates.mk_eq_mk_iff_associated.mpr
  have hm : ((m.natAbs : ℕ) : ℤ) = |m| := Int.natCast_natAbs m
  change Associated (m : R) ((m.natAbs : ℕ) : R)
  rcases le_total 0 m with h | h
  · have he : ((m.natAbs : ℕ) : ℤ) = m := hm.trans (abs_of_nonneg h)
    have he' : ((m.natAbs : ℕ) : R) = (m : R) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : R)) he
    simpa only [he'] using (Associated.refl (m : R))
  · have he : ((m.natAbs : ℕ) : ℤ) = -m := hm.trans (abs_of_nonpos h)
    have he' : ((m.natAbs : ℕ) : R) = -(m : R) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : R)) he
    rw [he']
    exact (Associated.refl (m : R)).neg_right

def fixed_conj_iff_nat (x : A) (hodd : Odd (aNorm x)) :
    aConj x = x ↔ ∃ n : ℕ, x = aNat n := by
  constructor
  · induction x using Quotient.inductionOn with
    | _ z =>
      intro hz
      have ho : Odd z.norm := by
        have he : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := by
          rw [Int.natCast_natAbs,
            abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)]
        rw [aNorm_mk] at hodd
        have ho' : Odd (((z.norm.natAbs : ℕ) : ℤ)) := by exact_mod_cast hodd
        rwa [he] at ho'
      have ha : Associated (star z) z := Associates.mk_eq_mk_iff_associated.mp hz
      rcases associated_cases ha with h | h
      · have hi : z.im = 0 := by
          have := congrArg Zsqrtd.im h
          simp at this
          omega
        refine ⟨z.re.natAbs, ?_⟩
        have hz' : z = (z.re : R) := by ext <;> simp [hi]
        exact (congrArg Associates.mk hz').trans (mk_int_natAbs z.re)
      · have hr : z.re = 0 := by
          have := congrArg Zsqrtd.re h
          simp at this
          omega
        obtain ⟨k, hk⟩ := ho
        rw [norm_formula, hr] at hk
        omega
  · rintro ⟨n, rfl⟩
    exact aConj_nat n

def aNat_dvd_aNat (m n : ℕ) : aNat m ∣ aNat n ↔ m ∣ n := by
  rw [aNat_apply, aNat_apply, Associates.mk_dvd_mk]
  constructor
  · rintro ⟨z, hz⟩
    have he : (n : ℤ) = (m : ℤ) * z.re := by
      simpa using congrArg Zsqrtd.re hz
    exact_mod_cast (show (m : ℤ) ∣ (n : ℤ) from ⟨z.re, he⟩)
  · rintro ⟨k, rfl⟩
    exact ⟨(k : R), by simp⟩

def odd_norm_of_dvd_nat {x : A} {N : ℕ} (hN : Odd N) (hx : x ∣ aNat N) :
    Odd (aNorm x) := by
  have hn2 : Odd (N ^ 2) := hN.pow
  apply hn2.of_dvd_nat
  have hd : aNorm x ∣ aNorm (aNat N) := map_dvd aNorm hx
  rw [aNorm_nat] at hd
  exact hd

end PartitionModFourResearch

namespace PartitionModEightResearch

open scoped Classical BigOperators

variable {C : Type*} [CommMonoidWithZero C] [IsCancelMulZero C]
    [UniqueFactorizationMonoid C] [Subsingleton Cˣ]

/-- The elementary multiplicative data of a quadratic norm, after taking associates. -/
structure NormSystem (C : Type*) [CommMonoidWithZero C] where
  rat : ℕ →* C
  norm : C →* ℕ
  conj : C ≃* C
  rat_zero : rat 0 = 0
  norm_zero : norm 0 = 0
  norm_rat : ∀ n, norm (rat n) = n^2
  norm_one_iff : ∀ a, norm a = 1 ↔ a = 1
  mul_conj : ∀ a, a * conj a = rat (norm a)

namespace NormSystem

variable (S : NormSystem C)

def Fiber (n : ℕ) := {a : C // S.norm a = n}

def rat_ne_zero {n : ℕ} (hn : n ≠ 0) : S.rat n ≠ 0 := by
  intro h
  have he := congrArg S.norm h
  rw [S.norm_rat, S.norm_zero] at he
  exact (pow_ne_zero 2 hn) he

def fiber_dvd {n : ℕ} (a : S.Fiber n) : a.val ∣ S.rat n := by
  refine ⟨S.conj a.val, ?_⟩
  rw [S.mul_conj, a.property]

noncomputable instance fiberFintype (n : ℕ) [NeZero n] : Fintype (S.Fiber n) := by
  letI : Fintype Cˣ := Fintype.ofFinite _
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd (S.rat n)
    (S.rat_ne_zero (NeZero.ne n))
  exact Fintype.ofInjective (fun a : S.Fiber n =>
    (⟨a.val, S.fiber_dvd a⟩ : {x : C // x ∣ S.rat n}))
      (fun a b h => Subtype.ext
        (congrArg (fun x : {x : C // x ∣ S.rat n} => x.val) h))

def relPrime_of_norm {a b : C} (h : (S.norm a).Coprime (S.norm b)) :
    IsRelPrime a b := by
  intro d hda hdb
  have hd : S.norm d = 1 := Nat.eq_one_of_dvd_coprimes h
    (map_dvd S.norm hda) (map_dvd S.norm hdb)
  rw [(S.norm_one_iff d).mp hd]
  exact isUnit_one

def rat_relPrime {m n : ℕ} (h : m.Coprime n) :
    IsRelPrime (S.rat m) (S.rat n) := by
  apply S.relPrime_of_norm
  simpa only [S.norm_rat] using (h.pow_left 2).pow_right 2

def norms_of_factors {m n a b : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) (ha : a ∣ m^2) (hb : b ∣ n^2)
    (he : a*b = m*n) : a = m ∧ b = n := by
  have han : a.Coprime n := (hc.pow_left 2).of_dvd_left ha
  have hbm : b.Coprime m := (hc.symm.pow_left 2).of_dvd_left hb
  have ham : a ∣ m := han.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_right a b)
  have hbn : b ∣ n := hbm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left b a)
  obtain ⟨x, hx⟩ := ham
  obtain ⟨y, hy⟩ := hbn
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx; exact hm hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hy; exact hn hy
  have hfact : (a*b)*1 = (a*b)*(x*y) := by
    simpa only [hx, hy, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, mul_one] using he
  have hxy : x*y = 1 := (Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (mul_ne_zero ha0 hb0)) hfact).symm
  have hx1 : x = 1 := Nat.dvd_one.mp ⟨y, hxy.symm⟩
  have hy1 : y = 1 := Nat.dvd_one.mp ⟨x, by simpa only [mul_comm] using hxy.symm⟩
  constructor <;> simp_all

def multiplyFiber {m n : ℕ} (a : S.Fiber m) (b : S.Fiber n) : S.Fiber (m*n) :=
  ⟨a.val*b.val, by rw [map_mul, a.property, b.property]⟩

def multiplyFiber_bijective {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) :
    Function.Bijective (fun z : S.Fiber m × S.Fiber n => S.multiplyFiber z.1 z.2) := by
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    have he' : a.val*b.val = a'.val*b'.val := congrArg Subtype.val he
    have cross (x : S.Fiber m) (y : S.Fiber n) : IsRelPrime x.val y.val := by
      apply S.relPrime_of_norm
      simpa only [x.property, y.property] using hc
    have haa' : a.val ∣ a'.val := (cross a b').dvd_of_dvd_mul_right
      (by rw [← he']; exact dvd_mul_right _ _)
    have ha'a : a'.val ∣ a.val := (cross a' b).dvd_of_dvd_mul_right
      (by rw [he']; exact dvd_mul_right _ _)
    have haeq : a.val = a'.val := associated_iff_eq.mp (associated_of_dvd_dvd haa' ha'a)
    have ha0 : a.val ≠ 0 := ne_zero_of_dvd_ne_zero (S.rat_ne_zero hm) (S.fiber_dvd a)
    have hbeq : b.val = b'.val := mul_left_cancel₀ ha0 (by simpa only [← haeq] using he')
    exact Prod.ext (Subtype.ext haeq) (Subtype.ext hbeq)
  · intro z
    have hz : z.val ∣ S.rat m * S.rat n := by
      rw [← map_mul]
      exact S.fiber_dvd z
    obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hz
    have han : S.norm a ∣ m^2 := by simpa only [S.norm_rat] using map_dvd S.norm ha
    have hbn : S.norm b ∣ n^2 := by simpa only [S.norm_rat] using map_dvd S.norm hb
    have he : S.norm a * S.norm b = m*n := by
      rw [← map_mul, ← hab, z.property]
    obtain ⟨ham,hbn'⟩ := norms_of_factors hm hn hc han hbn he
    refine ⟨(⟨a,ham⟩,⟨b,hbn'⟩), ?_⟩
    exact Subtype.ext hab.symm

noncomputable def multiplyEquiv {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) : S.Fiber m × S.Fiber n ≃ S.Fiber (m*n) :=
  Equiv.ofBijective _ (S.multiplyFiber_bijective hm hn hc)

variable {B : Type*} [CommSemiring B]

noncomputable def weight (f : C →* B) : ArithmeticFunction B where
  toFun n := if hn : n = 0 then 0 else by
    letI : NeZero n := ⟨hn⟩
    exact ∑ a : S.Fiber n, f a.val
  map_zero' := by simp

def weight_nonzero (f : C →* B) (n : ℕ) [NeZero n] :
    S.weight f n = ∑ a : S.Fiber n, f a.val := by
  simp only [weight, ArithmeticFunction.coe_mk, dif_neg (NeZero.ne n)]

def weight_one (f : C →* B) : S.weight f 1 = 1 := by
  rw [S.weight_nonzero f 1]
  have he (x : S.Fiber 1) : x = ⟨1, by simp⟩ :=
    Subtype.ext ((S.norm_one_iff x.val).mp x.property)
  letI : Unique (S.Fiber 1) := { default := ⟨1, by simp⟩, uniq := he }
  rw [Fintype.sum_unique]
  exact map_one f

def weight_mul (f : C →* B) {m n : ℕ} (hc : m.Coprime n) :
    S.weight f (m*n) = S.weight f m * S.weight f n := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  letI : NeZero m := ⟨hm⟩
  letI : NeZero n := ⟨hn⟩
  letI : NeZero (m*n) := ⟨mul_ne_zero hm hn⟩
  simp only [S.weight_nonzero]
  calc
    _ = ∑ z : S.Fiber m × S.Fiber n, f (z.1.val*z.2.val) := by
      exact (Equiv.sum_comp (S.multiplyEquiv hm hn hc) (fun a => f a.val)).symm
    _ = (∑ a : S.Fiber m, f a.val) * ∑ b : S.Fiber n, f b.val := by
      simp only [map_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]

def weight_multiplicative (f : C →* B) : (S.weight f).IsMultiplicative :=
  ⟨S.weight_one f, fun hc => S.weight_mul f hc⟩

end NormSystem

end PartitionModEightResearch


namespace PartitionModEightResearch.NormSystem

open scoped Classical BigOperators
open UniqueFactorizationMonoid

variable {C : Type*} [CommMonoidWithZero C] [IsCancelMulZero C]
    [UniqueFactorizationMonoid C] [Subsingleton Cˣ]

variable (S : NormSystem C)

def prime_of_prime_norm {p : ℕ} (hp : p.Prime) {a : C} (ha : S.norm a = p) :
    Prime a := by
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro h
    have he := congrArg S.norm h.eq_one
    rw [ha, map_one] at he
    exact hp.ne_one he
  · intro b c he
    have hbc : S.norm b * S.norm c = p := by rw [← map_mul, ← he, ha]
    have hb : S.norm b ∣ p := ⟨S.norm c, hbc.symm⟩
    rcases hp.eq_one_or_self_of_dvd (S.norm b) hb with hb | hb
    · exact Or.inl (by rw [(S.norm_one_iff b).mp hb]; exact isUnit_one)
    · have hc : S.norm c = 1 := Nat.eq_of_mul_eq_mul_left hp.pos
        (by simpa only [hb, mul_one] using hbc)
      exact Or.inr (by rw [(S.norm_one_iff c).mp hc]; exact isUnit_one)

def factors_prime_square {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 1) (hb : b ≠ 1)
    (he : a*b = p^2) : a = p ∧ b = p := by
  obtain ⟨i,hi,hai⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p^2 from ⟨b,he.symm⟩)
  have hi1 : i = 1 := by
    interval_cases i
    · simp only [pow_zero] at hai
      exact False.elim (ha hai)
    · rfl
    · have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        (by simpa only [hai, mul_one] using he)
      exact False.elim (hb hb1)
  have hap : a = p := by simpa only [hi1, pow_one] using hai
  refine ⟨hap, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [hap,pow_two] using he)

def norm_conj_of_prime {p : ℕ} (hp : p.Prime) {a : C} (ha : S.norm a = p) :
    S.norm (S.conj a) = p := by
  have he := congrArg S.norm (S.mul_conj a)
  rw [map_mul, ha, S.norm_rat] at he
  exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa only [pow_two] using he)

def prime_cases {p : ℕ} (hp : p.Prime)
    (hunram : ∀ a : C, S.norm a = p → S.conj a ≠ a) :
    Prime (S.rat p) ∨ ∃ a : C,
      Prime a ∧ Prime (S.conj a) ∧ a ≠ S.conj a ∧
        S.norm a = p ∧ S.norm (S.conj a) = p ∧ S.rat p = a*S.conj a := by
  have hnu : ¬IsUnit (S.rat p) := by
    intro h
    have he := congrArg S.norm h.eq_one
    rw [S.norm_rat, map_one] at he
    nlinarith [hp.two_le]
  rcases irreducible_or_factor hnu with hirr | ⟨a,b,hau,hbu,hab⟩
  · exact Or.inl (irreducible_iff_prime.mp hirr)
  · right
    have ha1 : S.norm a ≠ 1 := fun h => hau (by rw [(S.norm_one_iff a).mp h]; exact isUnit_one)
    have hb1 : S.norm b ≠ 1 := fun h => hbu (by rw [(S.norm_one_iff b).mp h]; exact isUnit_one)
    have he : S.norm a * S.norm b = p^2 := by rw [← map_mul, ← hab, S.norm_rat]
    obtain ⟨ha,hb⟩ := factors_prime_square hp ha1 hb1 he
    have hca := S.norm_conj_of_prime hp ha
    exact ⟨a,S.prime_of_prime_norm hp ha,S.prime_of_prime_norm hp hca,
      Ne.symm (hunram a ha),ha,hca,by rw [S.mul_conj,ha]⟩

noncomputable instance : StrongNormalizationMonoid C :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

def factorization_of_prime {a : C} (ha : Prime a) : factorization a = Finsupp.single a 1 := by
  have hn (x : C) : normalize x = x :=
    (associated_iff_eq.mp (associated_normalize x)).symm
  ext x
  simp [factorization, normalizedFactors_irreducible ha.irreducible, hn]

def splitElement {p e : ℕ} (a b : C) (ha : S.norm a = p) (hb : S.norm b = p)
    (j : Fin (e+1)) : S.Fiber (p^e) :=
  ⟨a^j.val*b^(e-j.val), by
    rw [map_mul,map_pow,map_pow,ha,hb,←pow_add,Nat.add_sub_of_le (by omega)]⟩

def splitElement_bijective {p e : ℕ} (hp : p.Prime) {a b : C}
    (ha : Prime a) (hb : Prime b) (hne : a ≠ b)
    (han : S.norm a = p) (hbn : S.norm b = p) (hab : S.rat p = a*b) :
    Function.Bijective (S.splitElement a b han hbn (e := e)) := by
  constructor
  · intro j k h
    apply Fin.ext
    have he : a^j.val*b^(e-j.val) = a^k.val*b^(e-k.val) := congrArg Subtype.val h
    have hf := congrArg (fun x : C => factorization x a) he
    simpa only [factorization_mul (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero),
      factorization_pow,factorization_of_prime ha,factorization_of_prime hb,
      Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne,nsmul_eq_mul,Nat.cast_id,mul_one,mul_zero,add_zero] using hf
  · intro z
    have hz : z.val ∣ a^e*b^e := by
      have hd := S.fiber_dvd z
      rwa [map_pow,hab,mul_pow] at hd
    obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hz
    obtain ⟨j,hj,huj⟩ := (dvd_prime_pow ha e).mp hu
    obtain ⟨k,hk,hvk⟩ := (dvd_prime_pow hb e).mp hv
    have hu' : u = a^j := associated_iff_eq.mp huj
    have hv' : v = b^k := associated_iff_eq.mp hvk
    have he : p^(j+k) = p^e := by
      calc
        p^(j+k) = S.norm (a^j*b^k) := by rw [map_mul,map_pow,map_pow,han,hbn,pow_add]
        _ = p^e := by rw [←hu',←hv',←huv,z.property]
    have hsum : j+k=e := Nat.pow_right_injective hp.two_le he
    refine ⟨⟨j,by omega⟩, ?_⟩
    apply Subtype.ext
    change a^j*b^(e-j)=z.val
    rw [show e-j=k by omega,←hu',←hv',←huv]

variable {B : Type*} [CommSemiring B]

def split_weight {p e : ℕ} (hp : p.Prime) {a b : C}
    (ha : Prime a) (hb : Prime b) (hne : a ≠ b)
    (han : S.norm a = p) (hbn : S.norm b = p) (hab : S.rat p = a*b)
    (f : C →* B) :
    S.weight f (p^e) = ∑ j ∈ Finset.range (e+1), f a ^ j * f b ^ (e-j) := by
  letI : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [S.weight_nonzero]
  let E := Equiv.ofBijective _ (S.splitElement_bijective hp ha hb hne han hbn hab (e := e))
  calc
    _ = ∑ j : Fin (e+1), f (a^j.val*b^(e-j.val)) :=
      (Equiv.sum_comp E (fun a => f a.val)).symm
    _ = _ := by
      simp only [map_mul,map_pow]
      exact Fin.sum_univ_eq_sum_range (fun j => f a ^ j * f b ^ (e-j)) (e+1)

def inert_fiber {p e : ℕ} (hp : p.Prime) (hi : Prime (S.rat p)) (z : S.Fiber (p^e)) :
    ∃ j : ℕ, e = 2*j ∧ z.val = S.rat p ^ j := by
  have hd := S.fiber_dvd z
  rw [map_pow] at hd
  obtain ⟨j,hj,he⟩ := (dvd_prime_pow hi e).mp hd
  have hz : z.val = S.rat p ^ j := associated_iff_eq.mp he
  have hn : p^e = p^(2*j) := by
    rw [←z.property,hz,map_pow,S.norm_rat,←pow_mul]
  exact ⟨j,Nat.pow_right_injective hp.two_le hn,hz⟩

def inert_weight_odd {p e : ℕ} (hp : p.Prime) (hi : Prime (S.rat p))
    (he : Odd e) (f : C →* B) : S.weight f (p^e) = 0 := by
  letI : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : IsEmpty (S.Fiber (p^e)) := ⟨fun z => by
    obtain ⟨j,hj,_⟩ := S.inert_fiber hp hi z
    obtain ⟨k,hk⟩ := he
    omega⟩
  rw [S.weight_nonzero]
  simp

def inert_weight_even {p k : ℕ} (hp : p.Prime) (hi : Prime (S.rat p))
    (f : C →* B) : S.weight f (p^(2*k))=f (S.rat p)^k := by
  letI : NeZero (p^(2*k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let z : S.Fiber (p^(2*k)) := ⟨S.rat p^k,by rw [map_pow,S.norm_rat,←pow_mul]⟩
  have hz (a : S.Fiber (p^(2*k))) : a=z := by
    obtain ⟨j,hj,haj⟩ := S.inert_fiber hp hi a
    have he : j=k := by omega
    apply Subtype.ext
    simpa only [he] using haj
  letI : Unique (S.Fiber (p^(2*k))) := { default := z, uniq := hz }
  rw [S.weight_nonzero,Fintype.sum_unique]
  exact map_pow f (S.rat p) k

end PartitionModEightResearch.NormSystem


namespace PartitionModEightResearch

abbrev I : GaussianInt := ⟨0, 1⟩

def fourthRoot (k : ZMod 4) : GaussianInt :=
  if k = 0 then 1 else if k = 1 then I else if k = 2 then -1 else -I

def minusTwoResidue (a b : ZMod 4) : GaussianInt :=
  if a.val % 2 = 1 then fourthRoot (a*b) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def minusTwoResidue_mul : ∀ a b c d : ZMod 4,
    minusTwoResidue (a*c - 2*b*d) (a*d+b*c) =
      minusTwoResidue a b * minusTwoResidue c d := by
  decide +kernel

def minusTwoResidue_one : minusTwoResidue 1 0 = 1 := by decide +kernel
def minusTwoResidue_zero : minusTwoResidue 0 0 = 0 := by decide +kernel
def minusTwoResidue_neg : ∀ a b : ZMod 4,
    minusTwoResidue (-a) (-b) = minusTwoResidue a b := by decide +kernel
def minusTwoResidue_conj : ∀ a b : ZMod 4,
    minusTwoResidue a (-b) = star (minusTwoResidue a b) := by decide +kernel

def gaussianModThree (a b : ℕ) : GaussianInt :=
  if b % 3 = 0 then 1 else if a % 3 = 0 then -1
  else if a % 3 = b % 3 then I else -I

def gaussianResidue (a b : ZMod 6) : GaussianInt :=
  if (a.val+b.val) % 2 = 1 ∧ (a.val^2+b.val^2) % 3 ≠ 0
  then if a.val % 2 = 1 then gaussianModThree a.val b.val
    else -gaussianModThree a.val b.val
  else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def gaussianResidue_mul : ∀ a b c d : ZMod 6,
    gaussianResidue (a*c - b*d) (a*d+b*c) =
      gaussianResidue a b * gaussianResidue c d := by
  decide +kernel

def gaussianResidue_one : gaussianResidue 1 0 = 1 := by decide +kernel
def gaussianResidue_zero : gaussianResidue 0 0 = 0 := by decide +kernel
def gaussianResidue_neg : ∀ a b : ZMod 6,
    gaussianResidue (-a) (-b) = gaussianResidue a b := by decide +kernel
def gaussianResidue_rotate : ∀ a b : ZMod 6,
    gaussianResidue (-b) a = gaussianResidue a b := by decide +kernel
def gaussianResidue_conj : ∀ a b : ZMod 6,
    gaussianResidue a (-b) = star (gaussianResidue a b) := by decide +kernel

end PartitionModEightResearch


namespace PartitionModEightResearch

def minusTwoChar : Zsqrtd (-2) →* GaussianInt where
  toFun z := minusTwoResidue (z.re : ZMod 4) (z.im : ZMod 4)
  map_one' := by simpa using minusTwoResidue_one
  map_mul' z w := by
    simpa only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,
      Int.cast_neg,Int.cast_ofNat,sub_eq_add_neg,neg_mul] using
      minusTwoResidue_mul (z.re : ZMod 4) (z.im : ZMod 4) (w.re : ZMod 4) (w.im : ZMod 4)

def gaussianChar : GaussianInt →* GaussianInt where
  toFun z := gaussianResidue (z.re : ZMod 6) (z.im : ZMod 6)
  map_one' := by simpa using gaussianResidue_one
  map_mul' z w := by
    simpa only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,
      Int.cast_neg,Int.cast_one,sub_eq_add_neg,neg_one_mul,neg_mul,one_mul] using
      gaussianResidue_mul (z.re : ZMod 6) (z.im : ZMod 6) (w.re : ZMod 6) (w.im : ZMod 6)

def minusTwoChar_unit (u : (Zsqrtd (-2))ˣ) : minusTwoChar u = 1 := by
  have hn : (u : Zsqrtd (-2)).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-2 : ℤ) ≤ 0) _).mpr u.isUnit
  let a := (u : Zsqrtd (-2)).re
  let b := (u : Zsqrtd (-2)).im
  have hnorm : a^2 + 2*b^2 = 1 := by simpa [a,b,Zsqrtd.norm,pow_two,mul_assoc] using hn
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  have ha : a = 1 ∨ a = -1 := by
    apply mul_self_eq_one_iff.mp
    nlinarith
  change minusTwoResidue (a : ZMod 4) (b : ZMod 4) = 1
  rcases ha with ha | ha <;> rw [ha,hb] <;> decide +kernel

def gaussianChar_unit (u : GaussianIntˣ) : gaussianChar u = 1 := by
  have hn : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr u.isUnit
  let a := (u : GaussianInt).re
  let b := (u : GaussianInt).im
  have hnorm : a^2+b^2 = 1 := by simpa [a,b,Zsqrtd.norm,pow_two] using hn
  have haB : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hbB : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  have ha : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = -1 := by omega
  change gaussianResidue (a : ZMod 6) (b : ZMod 6) = 1
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    norm_num [ha,hb] at hnorm
  all_goals rw [ha,hb]; decide +kernel

noncomputable def descendCharacter {R B : Type*} [CommMonoid R] [Monoid B]
    (f : R →* B) (hu : ∀ u : Rˣ, f u = 1) : Associates R →* B where
  toFun := Quotient.lift f (by
    rintro x y ⟨u,h⟩
    rw [←h,map_mul,hu u,mul_one])
  map_one' := by change f 1 = 1; exact f.map_one
  map_mul' x y := by
    induction x,y using Quotient.inductionOn₂ with
    | _ x y => exact f.map_mul x y

@[simp] lemma descendCharacter_mk {R B : Type*} [CommMonoid R] [Monoid B]
    (f : R →* B) (hu : ∀ u : Rˣ, f u = 1) (x : R) :
    descendCharacter f hu (Associates.mk x) = f x := rfl

noncomputable def minusTwoAssociatesChar : Associates (Zsqrtd (-2)) →* GaussianInt :=
  descendCharacter minusTwoChar minusTwoChar_unit

noncomputable def gaussianAssociatesChar : Associates GaussianInt →* GaussianInt :=
  descendCharacter gaussianChar gaussianChar_unit

def minusTwoChar_conj (z : Zsqrtd (-2)) : minusTwoChar (star z) = star (minusTwoChar z) := by
  simpa [minusTwoChar] using minusTwoResidue_conj (z.re : ZMod 4) (z.im : ZMod 4)

def gaussianChar_conj (z : GaussianInt) : gaussianChar (star z) = star (gaussianChar z) := by
  simpa [gaussianChar] using gaussianResidue_conj (z.re : ZMod 6) (z.im : ZMod 6)

end PartitionModEightResearch


namespace PartitionModEightResearch

namespace QuadraticSystem

variable (d : ℤ)

def rat : ℕ →* Associates (Zsqrtd d) :=
  Associates.mkMonoidHom.comp (Nat.castRingHom (Zsqrtd d)).toMonoidHom

@[simp] lemma rat_apply (n : ℕ) : rat d n = Associates.mk (n : Zsqrtd d) := rfl

noncomputable def norm (hd : d ≤ 0) : Associates (Zsqrtd d) →* ℕ where
  toFun := Quotient.lift (fun z : Zsqrtd d => z.norm.natAbs) (by
    intro x y h
    exact congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated hd h))
  map_one' := by change (1 : Zsqrtd d).norm.natAbs = 1; simp
  map_mul' x y := by
    induction x,y using Quotient.inductionOn₂ with
    | _ x y => exact (congrArg Int.natAbs (Zsqrtd.norm_mul x y)).trans (Int.natAbs_mul _ _)

@[simp] lemma norm_mk (hd : d ≤ 0) (z : Zsqrtd d) :
    norm d hd (Associates.mk z) = z.norm.natAbs := rfl

@[simp] lemma norm_rat (hd : d ≤ 0) (n : ℕ) : norm d hd (rat d n) = n^2 := by
  simp [Zsqrtd.norm_natCast,Int.natAbs_mul,pow_two]

def conjFun : Associates (Zsqrtd d) → Associates (Zsqrtd d) :=
  Quotient.map star (by
    rintro x y ⟨u,h⟩
    refine ⟨Units.map (starMulAut : (Zsqrtd d) ≃* Zsqrtd d).toMonoidHom u, ?_⟩
    change star x * star (u : Zsqrtd d) = star y
    simpa only [star_mul,mul_comm] using congrArg star h)

def conjFun_involutive : Function.Involutive (conjFun d) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ z => change Associates.mk (star (star z)) = Associates.mk z; rw [star_star]

def conj : Associates (Zsqrtd d) ≃* Associates (Zsqrtd d) where
  toFun := conjFun d
  invFun := conjFun d
  left_inv := conjFun_involutive d
  right_inv := conjFun_involutive d
  map_mul' x y := by
    induction x,y using Quotient.inductionOn₂ with
    | _ x y =>
      change Associates.mk (star (x*y)) = Associates.mk (star x * star y)
      simp [mul_comm]

@[simp] lemma conj_mk (z : Zsqrtd d) :
    conj d (Associates.mk z) = Associates.mk (star z) := rfl

def mul_conj (hd : d ≤ 0) (x : Associates (Zsqrtd d)) :
    x * conj d x = rat d (norm d hd x) := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change Associates.mk (z * star z) = Associates.mk ((z.norm.natAbs : ℕ) : Zsqrtd d)
    rw [← Zsqrtd.norm_eq_mul_conj]
    have hz : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := by
      rw [Int.natCast_natAbs,abs_of_nonneg (Zsqrtd.norm_nonneg hd z)]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : Zsqrtd d)) hz.symm

noncomputable def system (hd : d ≤ 0) : NormSystem (Associates (Zsqrtd d)) where
  rat := rat d
  norm := norm d hd
  conj := conj d
  rat_zero := by change Associates.mk (0 : Zsqrtd d) = 0; rfl
  norm_zero := by change (0 : Zsqrtd d).norm.natAbs = 0; simp
  norm_rat := norm_rat d hd
  norm_one_iff x := by
    induction x using Quotient.inductionOn with
    | _ z =>
      change z.norm.natAbs = 1 ↔ Associates.mk z = 1
      rw [Zsqrtd.norm_eq_one_iff,Associates.mk_eq_one]
  mul_conj := mul_conj d hd

end QuadraticSystem

end PartitionModEightResearch

namespace PartitionModEightResearch

noncomputable abbrev minusTwoSystem := QuadraticSystem.system (-2) (by decide)
noncomputable abbrev gaussianSystem := QuadraticSystem.system (-1) (by decide)


end PartitionModEightResearch

namespace PartitionModEightResearch

def norm_eq_nat {d : ℤ} (hd : d ≤ 0) {z : Zsqrtd d} {p : ℕ} (h : z.norm.natAbs=p) :
    z.norm=(p : ℤ) := by
  have he : ((z.norm.natAbs : ℕ) : ℤ)=z.norm :=
    Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg hd z)
  rw [h] at he
  exact he.symm

def gaussian_unit_values (u : GaussianIntˣ) :
    (u : GaussianInt)=1 ∨ (u : GaussianInt)=-1 ∨
      (u : GaussianInt)=I ∨ (u : GaussianInt)=-I := by
  have hn : (u : GaussianInt).norm=1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr u.isUnit
  let a := (u : GaussianInt).re
  let b := (u : GaussianInt).im
  have hab : a^2+b^2=1 := by simpa [a,b,Zsqrtd.norm,pow_two] using hn
  have haB : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hbB : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  have ha : a=0 ∨ a=1 ∨ a=-1 := by omega
  have hb : b=0 ∨ b=1 ∨ b=-1 := by omega
  have hc : (a=1 ∧ b=0) ∨ (a=-1 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=0 ∧ b=-1) := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    all_goals norm_num [ha,hb] at hab
    all_goals omega
  rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl (Zsqrtd.ext ha hb)
  · exact Or.inr (Or.inl (Zsqrtd.ext ha hb))
  · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext ha hb)))
  · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext ha hb)))


end PartitionModEightResearch

namespace PartitionModEightResearch

open scoped BigOperators Classical

namespace NormSystem

variable {C : Type*} [CommMonoidWithZero C] [IsCancelMulZero C]
    [UniqueFactorizationMonoid C] [Subsingleton Cˣ]
variable (S : NormSystem C)
variable (hc : Function.Involutive S.conj) (hn : ∀ a, S.norm (S.conj a) = S.norm a)

def conjugateFiber (n : ℕ) : S.Fiber n ≃ S.Fiber n where
  toFun a := ⟨S.conj a.val,(hn a.val).trans a.property⟩
  invFun a := ⟨S.conj a.val,(hn a.val).trans a.property⟩
  left_inv a := Subtype.ext (hc a.val)
  right_inv a := Subtype.ext (hc a.val)

include hc hn

def weight_star (f : C →* GaussianInt) (hf : ∀ a, f (S.conj a) = star (f a)) (n : ℕ) :
    star (S.weight f n) = S.weight f n := by
  classical
  by_cases hz : n=0
  · simp [hz]
  letI : NeZero n := ⟨hz⟩
  rw [S.weight_nonzero,star_sum]
  calc
    _ = ∑ a : S.Fiber n, f (S.conj a.val) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (hf a.val).symm
    _ = ∑ a : S.Fiber n, f a.val :=
      Equiv.sum_comp (S.conjugateFiber hc hn n) (fun a => f a.val)

def weight_im_zero (f : C →* GaussianInt) (hf : ∀ a, f (S.conj a) = star (f a)) (n : ℕ) :
    (S.weight f n).im = 0 := by
  have he := congrArg Zsqrtd.im (S.weight_star hc hn f hf n)
  simp only [Zsqrtd.im_star] at he
  omega

noncomputable def realWeight (f : C →* GaussianInt) : ArithmeticFunction (ZMod 8) where
  toFun n := ((S.weight f n).re : ZMod 8)
  map_zero' := by simp

def realWeight_multiplicative (f : C →* GaussianInt)
    (hf : ∀ a, f (S.conj a) = star (f a)) :
    (S.realWeight f).IsMultiplicative := by
  constructor
  · change ((S.weight f 1).re : ZMod 8)=1
    rw [S.weight_one]
    rfl
  · intro m n hmn
    change ((S.weight f (m*n)).re : ZMod 8)=
      ((S.weight f m).re : ZMod 8)*((S.weight f n).re : ZMod 8)
    rw [S.weight_mul f hmn,Zsqrtd.re_mul,S.weight_im_zero hc hn f hf m,
      mul_zero,zero_mul,add_zero,Int.cast_mul]

end NormSystem

namespace QuadraticSystem

variable (d : ℤ) (hd : d ≤ 0)

def norm_conj (a : Associates (Zsqrtd d)) :
    norm d hd (conj d a)=norm d hd a := by
  induction a using Quotient.inductionOn with
  | _ z =>
    change (star z).norm.natAbs=z.norm.natAbs
    rw [Zsqrtd.norm_conj]

end QuadraticSystem

def minusTwoAssociatesChar_conj (a : Associates (Zsqrtd (-2))) :
    minusTwoAssociatesChar (QuadraticSystem.conj (-2) a)=star (minusTwoAssociatesChar a) := by
  induction a using Quotient.inductionOn with
  | _ z =>
    change minusTwoChar (star z)=star (minusTwoChar z)
    exact minusTwoChar_conj z

def gaussianAssociatesChar_conj (a : Associates GaussianInt) :
    gaussianAssociatesChar (QuadraticSystem.conj (-1) a)=star (gaussianAssociatesChar a) := by
  induction a using Quotient.inductionOn with
  | _ z =>
    change gaussianChar (star z)=star (gaussianChar z)
    exact gaussianChar_conj z

end PartitionModEightResearch


namespace PartitionModEightResearch

def reduceEight : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)
def reduceTwelve : ZMod 12 →+* ZMod 6 := ZMod.castHom (by decide) (ZMod 6)

set_option maxRecDepth 8192 in
def minusTwo_real_table : ∀ a b : ZMod 8, a^2+2*b^2=1 →
    minusTwoResidue (reduceEight a) (reduceEight b)=1 ∨
      minusTwoResidue (reduceEight a) (reduceEight b)=-1 := by decide +kernel

set_option maxRecDepth 8192 in
def minusTwo_imaginary_table : ∀ a b : ZMod 8, a^2+2*b^2=3 →
    minusTwoResidue (reduceEight a) (reduceEight b)=I ∨
      minusTwoResidue (reduceEight a) (reduceEight b)=-I := by decide +kernel

def minusTwo_norm_five : ∀ a b : ZMod 8, a^2+2*b^2≠5 := by decide +kernel
def minusTwo_norm_seven : ∀ a b : ZMod 8, a^2+2*b^2≠7 := by decide +kernel

def minusTwo_norm_odd_table : ∀ a b : ZMod 8,
    (a^2+2*b^2).val%2=1 → a^2+2*b^2=1 ∨ a^2+2*b^2=3 := by decide +kernel

set_option maxRecDepth 8192 in
def gaussian_real_table : ∀ a b : ZMod 12, a^2+b^2=1 →
    gaussianResidue (reduceTwelve a) (reduceTwelve b)=1 ∨
      gaussianResidue (reduceTwelve a) (reduceTwelve b)=-1 := by decide +kernel

set_option maxRecDepth 8192 in
def gaussian_imaginary_table : ∀ a b : ZMod 12, a^2+b^2=5 →
    gaussianResidue (reduceTwelve a) (reduceTwelve b)=I ∨
      gaussianResidue (reduceTwelve a) (reduceTwelve b)=-I := by decide +kernel

set_option maxRecDepth 8192 in
def gaussian_norm_unit_table : ∀ a b : ZMod 12,
    (a^2+b^2).val%2=1 → (a^2+b^2).val%3≠0 → a^2+b^2=1 ∨ a^2+b^2=5 := by decide +kernel

def cast_norm {d : ℤ} (hd : d ≤ 0) (z : Zsqrtd d) (m : ℕ) :
    (z.norm.natAbs : ZMod m)=(z.re : ZMod m)^2-(d : ZMod m)*(z.im : ZMod m)^2 := by
  have he : ((z.norm.natAbs : ℕ) : ℤ)=z.norm :=
    Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg hd z)
  calc
    _=(z.norm : ZMod m) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ZMod m)) he
    _=_ := by simp [Zsqrtd.norm,pow_two];ring

def minusTwoChar_norm_one {p : ℕ} (z : Zsqrtd (-2))
    (hz : z.norm.natAbs=p) (hp : p%8=1) : minusTwoChar z=1 ∨ minusTwoChar z=-1 := by
  have he : (z.re : ZMod 8)^2+2*(z.im : ZMod 8)^2=1 := by
    have hn := cast_norm (by decide : (-2 : ℤ) ≤ 0) z 8
    have hc : (p : ZMod 8)=1 := by rw [←ZMod.natCast_mod p 8,hp];rfl
    rw [hz,hc] at hn
    simpa using hn.symm
  have ht := minusTwo_real_table (z.re : ZMod 8) (z.im : ZMod 8) he
  simpa only [minusTwoChar,MonoidHom.coe_mk,OneHom.coe_mk,reduceEight,map_intCast] using ht

def minusTwoChar_norm_three {p : ℕ} (z : Zsqrtd (-2))
    (hz : z.norm.natAbs=p) (hp : p%8=3) : minusTwoChar z=I ∨ minusTwoChar z=-I := by
  have he : (z.re : ZMod 8)^2+2*(z.im : ZMod 8)^2=3 := by
    have hn := cast_norm (by decide : (-2 : ℤ) ≤ 0) z 8
    have hc : (p : ZMod 8)=3 := by rw [←ZMod.natCast_mod p 8,hp];rfl
    rw [hz,hc] at hn
    simpa using hn.symm
  have ht := minusTwo_imaginary_table (z.re : ZMod 8) (z.im : ZMod 8) he
  simpa only [minusTwoChar,MonoidHom.coe_mk,OneHom.coe_mk,reduceEight,map_intCast] using ht

def gaussianChar_norm_one {p : ℕ} (z : GaussianInt)
    (hz : z.norm.natAbs=p) (hp : p%12=1) : gaussianChar z=1 ∨ gaussianChar z=-1 := by
  have he : (z.re : ZMod 12)^2+(z.im : ZMod 12)^2=1 := by
    have hn := cast_norm (by decide : (-1 : ℤ) ≤ 0) z 12
    have hc : (p : ZMod 12)=1 := by rw [←ZMod.natCast_mod p 12,hp];rfl
    rw [hz,hc] at hn
    simpa using hn.symm
  have ht := gaussian_real_table (z.re : ZMod 12) (z.im : ZMod 12) he
  simpa only [gaussianChar,MonoidHom.coe_mk,OneHom.coe_mk,reduceTwelve,map_intCast] using ht

def gaussianChar_norm_five {p : ℕ} (z : GaussianInt)
    (hz : z.norm.natAbs=p) (hp : p%12=5) : gaussianChar z=I ∨ gaussianChar z=-I := by
  have he : (z.re : ZMod 12)^2+(z.im : ZMod 12)^2=5 := by
    have hn := cast_norm (by decide : (-1 : ℤ) ≤ 0) z 12
    have hc : (p : ZMod 12)=5 := by rw [←ZMod.natCast_mod p 12,hp];rfl
    rw [hz,hc] at hn
    simpa using hn.symm
  have ht := gaussian_imaginary_table (z.re : ZMod 12) (z.im : ZMod 12) he
  simpa only [gaussianChar,MonoidHom.coe_mk,OneHom.coe_mk,reduceTwelve,map_intCast] using ht

end PartitionModEightResearch


namespace PartitionModEightResearch

open Finset
open scoped BigOperators

def geometric_same {R : Type*} [CommSemiring R] (a : R) (e : ℕ) :
    (∑ j ∈ range (e+1), a^j*a^(e-j))=(e+1)*a^e := by
  simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using geom_sum₂_self a (e+1)

def geometric_opposite {R : Type*} [CommRing R] (a : R) (e : ℕ) :
    (∑ j ∈ range (e+1), a^j*(-a)^(e-j))=if Even e then a^e else 0 := by
  have hrev : (∑ j ∈ range (e+1), a^j*(-a)^(e-j))=
      ∑ j ∈ range (e+1), a^(e-j)*(-a)^j := by
    rw [←sum_range_reflect (fun j => a^(e-j)*(-a)^j) (e+1)]
    apply sum_congr rfl
    intro j hj
    have hjle : j ≤ e := by simpa using mem_range.mp hj
    rw [show e+1-1-j=e-j by omega,show e-(e-j)=j by omega]
  have hterm (j : ℕ) (hj : j ∈ range (e+1)) :
      a^(e-j)*(-a)^j=a^e*(-1)^j := by
    have hjle : j ≤ e := by simpa using mem_range.mp hj
    rw [neg_pow,mul_left_comm,←pow_add,Nat.sub_add_cancel hjle]
    ring
  rw [hrev]
  simp_rw [sum_congr rfl hterm,←mul_sum]
  have halt : (∑ j ∈ range (e+1), (-1 : R)^j)=if Even e then 1 else 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [Nat.even_add_one,ite_not] using Fin.sum_neg_one_pow R (e+1)
  rw [halt]
  split_ifs <;> simp

def real_root_power (a : GaussianInt) (ha : a=1 ∨ a=-1) (e : ℕ) :
    a^e=1 ∨ a^e=-1 := by
  rcases ha with rfl | rfl
  · left;simp
  · exact neg_one_pow_eq_or GaussianInt e

def imaginary_even_power (a : GaussianInt) (ha : a=I ∨ a=-I) {e : ℕ} (he : Even e) :
    a^e=1 ∨ a^e=-1 := by
  obtain ⟨k,hk⟩ := he
  have he' : e=2*k := by omega
  have hi : I^2=(-1 : GaussianInt) := by decide +kernel
  rcases ha with rfl | rfl
  · rw [he',pow_mul,hi]
    exact neg_one_pow_eq_or GaussianInt k
  · rw [Even.neg_pow (by rw [he']; exact even_two.mul_right k),he',pow_mul,hi]
    exact neg_one_pow_eq_or GaussianInt k

def geometric_real_root (a : GaussianInt) (ha : a=1 ∨ a=-1) (e : ℕ) :
    (∑ j ∈ range (e+1), a^j*(star a)^(e-j))=(e+1)*a^e := by
  have hs : star a=a := by rcases ha with rfl | rfl <;> rfl
  rw [hs,geometric_same]

def geometric_imaginary_root (a : GaussianInt) (ha : a=I ∨ a=-I) (e : ℕ) :
    (∑ j ∈ range (e+1), a^j*(star a)^(e-j))=if Even e then a^e else 0 := by
  have hs : star a=-a := by rcases ha with rfl | rfl <;> rfl
  rw [hs,geometric_opposite]

end PartitionModEightResearch


namespace PartitionModEightResearch

def prime_not_int_square {p : ℕ} (hp : p.Prime) {a : ℤ} : (p : ℤ) ≠ a^2 := by
  intro h
  apply (Nat.prime_iff.mp hp).not_isSquare
  apply Int.isSquare_natCast_iff.mp
  exact ⟨a,by nlinarith⟩

def minusTwo_unramified {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (a : Associates (Zsqrtd (-2))) (ha : minusTwoSystem.norm a=p) :
    minusTwoSystem.conj a ≠ a := by
  obtain ⟨z,rfl⟩ := Associates.mk_surjective a
  change z.norm.natAbs=p at ha
  have hn := norm_eq_nat (by decide : (-2 : ℤ) ≤ 0) ha
  intro hc
  have hass : Associated (star z) z := Associates.mk_eq_mk_iff_associated.mp hc
  obtain ⟨u,hu⟩ := hass
  rcases PartitionModFourResearch.unit_values u with hu1 | hu1
  · have hz : star z=z := by simpa [hu1] using hu
    have hi : z.im=0 := by
      have h := congrArg Zsqrtd.im hz
      simp only [Zsqrtd.im_star] at h
      omega
    have hs : (p : ℤ)=z.re^2 := by
      rw [PartitionModFourResearch.norm_formula,hi] at hn
      nlinarith
    exact prime_not_int_square hp hs
  · have hz : -star z=z := by simpa [hu1] using hu
    have hr : z.re=0 := by
      have h := congrArg Zsqrtd.re hz
      simp only [Zsqrtd.re_star,Zsqrtd.re_neg] at h
      omega
    obtain ⟨k,hk⟩ := ho
    have hk' : (p : ℤ)=2*(k : ℤ)+1 := by exact_mod_cast hk
    rw [PartitionModFourResearch.norm_formula,hr] at hn
    omega

def gaussian_unramified {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (a : Associates GaussianInt) (ha : gaussianSystem.norm a=p) :
    gaussianSystem.conj a ≠ a := by
  obtain ⟨z,rfl⟩ := Associates.mk_surjective a
  change z.norm.natAbs=p at ha
  have hn := norm_eq_nat (by decide : (-1 : ℤ) ≤ 0) ha
  have hnorm : (p : ℤ)=z.re^2+z.im^2 := by simpa [Zsqrtd.norm,pow_two] using hn.symm
  intro hc
  have hass : Associated (star z) z := Associates.mk_eq_mk_iff_associated.mp hc
  obtain ⟨u,hu⟩ := hass
  obtain ⟨k,hk⟩ := ho
  have hk' : (p : ℤ)=2*(k : ℤ)+1 := by exact_mod_cast hk
  rcases gaussian_unit_values u with hu1 | hu1 | hu1 | hu1
  · have hz : star z=z := by simpa [hu1] using hu
    have hi : z.im=0 := by
      have h := congrArg Zsqrtd.im hz
      simp only [Zsqrtd.im_star] at h
      omega
    exact prime_not_int_square hp (by simpa only [hi,pow_two,mul_zero,add_zero] using hnorm)
  · have hz : -star z=z := by simpa [hu1] using hu
    have hr : z.re=0 := by
      have h := congrArg Zsqrtd.re hz
      simp only [Zsqrtd.re_star,Zsqrtd.re_neg] at h
      omega
    exact prime_not_int_square hp (by simpa only [hr,pow_two,mul_zero,zero_add] using hnorm)
  · have he := congrArg Zsqrtd.re hu
    simp only [hu1,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,I] at he
    have hr : z.re=z.im := by nlinarith
    rw [hr] at hnorm
    omega
  · have he := congrArg Zsqrtd.re hu
    simp only [hu1,Zsqrtd.re_mul,Zsqrtd.re_star,Zsqrtd.im_star,Zsqrtd.re_neg,Zsqrtd.im_neg,I] at he
    have hr : z.re=-z.im := by nlinarith
    rw [hr] at hnorm
    simp only [neg_sq] at hnorm
    omega

def square_neg_two_one_mod_eight {p : ℕ} (hp : p.Prime) (hmod : p%8=1) :
    IsSquare (-2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hp2 : 2 ≤ p := hp.two_le
  have hord : orderOf g=p-1 := by rw [hg,Nat.card_eq_fintype_card,ZMod.card_units]
  have hdiv : 8 ∣ orderOf g := by rw [hord];omega
  have hnon : orderOf g ≠ 0 := by rw [hord];omega
  let u := g^(orderOf g/8)
  have hu : orderOf u=8 := orderOf_pow_orderOf_div hnon hdiv
  let z : ZMod p := u
  have hz8 : z^8=1 := by
    have he := pow_orderOf_eq_one u
    rw [hu] at he
    have hv := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) he
    exact hv
  have hz4ne : z^4 ≠ 1 := by
    intro h
    have he : u^4=1 := by apply Units.ext;exact h
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hu] at hd
    norm_num at hd
  have hz4 : z^4=-1 := by
    have he : (z^4)^2=1 := by rw [←pow_mul];exact hz8
    exact (sq_eq_one_iff.mp he).resolve_left hz4ne
  have hz6 : z^6=-z^2 := by
    calc
      z^6=z^2*z^4 := by ring
      _=-z^2 := by rw [hz4];ring
  refine ⟨z+z^3,?_⟩
  calc
    (-2 : ZMod p)=z^2+2*z^4+z^6 := by rw [hz4,hz6];ring
    _=(z+z^3)*(z+z^3) := by ring

def minusTwo_inert_classes {p : ℕ} (hp : p.Prime) (_hne : p ≠ 2)
    (hi : Prime (minusTwoSystem.rat p)) : p%8 ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpi : Prime (p : Zsqrtd (-2)) := Associates.prime_mk.mp hi
  have hnot : ¬IsSquare (-2 : ZMod p) := by
    rintro ⟨a,ha⟩
    let k := a.val
    have hk : (k : ZMod p)^2+2=0 := by
      have he : (k : ZMod p)=a := ZMod.natCast_zmod_val a
      rw [he]
      have ha' : a^2=(-2 : ZMod p) := by simpa [pow_two] using ha.symm
      rw [ha'];ring
    have hd : p ∣ k^2+2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hk)
    let x : Zsqrtd (-2) := ⟨(k : ℤ),1⟩
    have hprod : x*star x=((k^2+2 : ℕ) : Zsqrtd (-2)) := by
      ext <;> simp [x,Zsqrtd.re_mul,Zsqrtd.im_mul,pow_two] <;> ring
    have hdR : (p : Zsqrtd (-2)) ∣ x*star x := by
      obtain ⟨t,ht⟩ := hd
      refine ⟨(t : Zsqrtd (-2)), ?_⟩
      rw [hprod,ht,Nat.cast_mul]
    have impossible (z : Zsqrtd (-2)) (hz : z.im=1 ∨ z.im=-1) :
        ¬(p : Zsqrtd (-2)) ∣ z := by
      rintro ⟨t,ht⟩
      have him : z.im=(p : ℤ)*t.im := by simpa using congrArg Zsqrtd.im ht
      have hdiv : (p : ℤ) ∣ z.im := ⟨t.im,him⟩
      have hdiv' := Int.natAbs_dvd_natAbs.mpr hdiv
      rcases hz with hz | hz <;> simp only [hz,Int.natAbs_one,Int.natAbs_neg,Int.natAbs_natCast] at hdiv'
      all_goals exact hp.not_dvd_one hdiv'
    rcases hpi.dvd_or_dvd hdR with hx | hx
    · exact impossible x (Or.inl rfl) hx
    · exact impossible (star x) (Or.inr rfl) hx
  intro hmod
  exact hnot (square_neg_two_one_mod_eight hp hmod)

end PartitionModEightResearch


namespace PartitionModEightResearch.AdicModel

open Finset
open scoped BigOperators Classical

def parity : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)
def moduloFour : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)
def OddResidue (x : ZMod 8) : Prop := x.val%2=1

instance (x : ZMod 8) : Decidable (OddResidue x) :=
  inferInstanceAs (Decidable (x.val%2=1))

def residue_one : OddResidue 1 := by decide +kernel
def odd_mul : ∀ a b : ZMod 8, OddResidue a → OddResidue b → OddResidue (a*b) := by decide +kernel
def odd_neg : ∀ a : ZMod 8, OddResidue a → OddResidue (-a) := by decide +kernel
def odd_linear : ∀ a : ZMod 8, OddResidue (2*a+1) := by decide +kernel
def triple_even_zero : ∀ a b c : ZMod 8,
    parity a=0 → parity b=0 → parity c=0 → a*b*c=0 := by decide +kernel
def four_times_odd : ∀ a : ZMod 8, OddResidue a → 4*a=4 := by decide +kernel
def double_times_odd : ∀ a b : ZMod 8,
    moduloFour a=2 → OddResidue b → moduloFour (a*b)=2 := by decide +kernel
def four_even_zero : ∀ a b : ZMod 8,
    moduloFour a=0 → parity b=0 → a*b=0 := by decide +kernel

def odd_cast {n : ℕ} (hn : Odd n) : OddResidue (n : ZMod 8) := by
  obtain ⟨k,hk⟩ := hn
  have he : n=2*k+1 := by omega
  rw [he,Nat.cast_add,Nat.cast_mul]
  exact odd_linear _

def odd_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod 8)
    (hf : ∀ i ∈ s, OddResidue (f i)) : OddResidue (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using residue_one
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact odd_mul _ _ (hf a (mem_insert_self _ _))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

def LocalRule (f : ArithmeticFunction (ZMod 8)) (m p e : ℕ) : Prop :=
  if Even e then OddResidue (f (p^e))
  else if p%m=1 then f (p^e)=(e+1 : ℕ) ∨ f (p^e)=-((e+1 : ℕ) : ZMod 8)
  else f (p^e)=0

def local_even {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Even e) : OddResidue (f (p^e)) := by
  simpa only [LocalRule,if_pos he] using h

def local_odd {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Odd e) :
    if p%m=1 then f (p^e)=(e+1 : ℕ) ∨ f (p^e)=-((e+1 : ℕ) : ZMod 8)
      else f (p^e)=0 := by
  simpa only [LocalRule,if_neg (Nat.not_even_iff_odd.mpr he)] using h

def local_odd_even {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Odd e) : parity (f (p^e))=0 := by
  have hvalues := local_odd h he
  have heven : Even (e+1) := he.add_odd odd_one
  obtain ⟨k,hk⟩ := heven
  have hc : parity ((e+1 : ℕ) : ZMod 8)=0 := by
    rw [map_natCast,hk,Nat.cast_add]
    exact (by decide +kernel : ∀ a : ZMod 2,a+a=0) _
  split_ifs at hvalues with hp
  · rcases hvalues with hv | hv <;> rw [hv]
    · exact hc
    · rw [map_neg,hc,neg_zero]
  · rw [hvalues,map_zero]

def arithmetic_factorization {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N : ℕ} (hN : N ≠ 0) :
    f N=∏ p ∈ N.primeFactors, f (p^N.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply hf.map_prod (fun p => p^N.factorization p)
  intro p hp q hq hne
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow_left _).pow_right _

def product_zero_three {ι : Type*} (s : Finset ι) (f : ι → ZMod 8)
    {p q r : ι} (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hfp : parity (f p)=0) (hfq : parity (f q)=0) (hfr : parity (f r)=0) :
    (∏ i ∈ s, f i)=0 := by
  have hsub : ({p,q,r} : Finset ι) ⊆ s := by simp_all [Finset.insert_subset_iff]
  have hd := Finset.prod_dvd_prod_of_subset {p,q,r} s f hsub
  have hsmall : (∏ i ∈ ({p,q,r} : Finset ι), f i)=0 := by
    simpa only [prod_insert,mem_insert,mem_singleton,hpq,hpr,hqr,or_self,
      not_false_eq_true,prod_singleton,mul_assoc] using triple_even_zero (f p) (f q) (f r) hfp hfq hfr
  rw [hsmall,zero_dvd_iff] at hd
  exact hd

def oddPrimes (N : ℕ) : Finset ℕ := N.primeFactors.filter fun p => Odd (N.factorization p)

def vanish_three {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m : ℕ} (hN : N ≠ 0) (hl : ∀ p ∈ N.primeFactors, LocalRule f m p (N.factorization p))
    {p q r : ℕ} (hp : p ∈ oddPrimes N) (hq : q ∈ oddPrimes N) (hr : r ∈ oddPrimes N)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : f N=0 := by
  obtain ⟨hp,hpe⟩ := mem_filter.mp hp
  obtain ⟨hq,hqe⟩ := mem_filter.mp hq
  obtain ⟨hr,hre⟩ := mem_filter.mp hr
  rw [arithmetic_factorization hf hN]
  exact product_zero_three N.primeFactors _ hp hq hr hpq hpr hqr
    (local_odd_even (hl p hp) hpe) (local_odd_even (hl q hq) hqe) (local_odd_even (hl r hr) hre)

def at_most_two {F W T : ArithmeticFunction (ZMod 8)}
    (hF : F.IsMultiplicative) (hW : W.IsMultiplicative) (hT : T.IsMultiplicative)
    {N : ℕ} (hN : N ≠ 0)
    (lF : ∀ p ∈ N.primeFactors, LocalRule F 4 p (N.factorization p))
    (lW : ∀ p ∈ N.primeFactors, LocalRule W 8 p (N.factorization p))
    (lT : ∀ p ∈ N.primeFactors, LocalRule T 12 p (N.factorization p))
    (hq : -W N+F N+T N=4) : (oddPrimes N).card ≤ 2 := by
  by_contra h
  have hc : 2<(oddPrimes N).card := by omega
  obtain ⟨p,q,r,hp,hq',hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp hc
  have hf0 := vanish_three hF hN lF hp hq' hr hpq hpr hqr
  have hw0 := vanish_three hW hN lW hp hq' hr hpq hpr hqr
  have ht0 := vanish_three hT hN lT hp hq' hr hpq hpr hqr
  rw [hf0,hw0,ht0] at hq
  exact (by decide +kernel : ¬(-(0 : ZMod 8)+0+0=4)) hq

def square_part {N : ℕ} (hN : N ≠ 0) :
    ∃ s : ℕ, N=(∏ p ∈ oddPrimes N,p)*s^2 := by
  let s := ∏ p ∈ N.primeFactors,p^(N.factorization p/2)
  refine ⟨s,?_⟩
  have hodd : (∏ p ∈ N.primeFactors,p^(N.factorization p%2))=∏ p ∈ oddPrimes N,p := by
    rw [oddPrimes,Finset.prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases he : Odd (N.factorization p)
    · have hr : N.factorization p%2=1 := Nat.odd_iff.mp he
      simp [he,hr]
    · have hr : N.factorization p%2=0 := by
        have := Nat.mod_lt (N.factorization p) (by decide : 0<2)
        have hn : N.factorization p%2 ≠ 1 := fun h => he (Nat.odd_iff.mpr h)
        omega
      simp [he,hr]
  rw [←hodd]
  change N=(∏ p ∈ N.primeFactors,p^(N.factorization p%2)) *
    (∏ p ∈ N.primeFactors,p^(N.factorization p/2))^2
  rw [←Finset.prod_pow,←prod_mul_distrib]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
  apply prod_congr rfl
  intro p hp
  rw [←pow_mul,←pow_add]
  congr 1
  omega

def oddPrimes_nonempty {N : ℕ} (hN : N ≠ 0) (hns : ¬IsSquare N) :
    (oddPrimes N).Nonempty := by
  by_contra h
  have hz : oddPrimes N=∅ := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨s,hs⟩ := square_part hN
  rw [hz,prod_empty,one_mul] at hs
  exact hns ⟨s,by simpa only [pow_two] using hs⟩

end PartitionModEightResearch.AdicModel


namespace PartitionModEightResearch

noncomputable def minusTwoWeight := minusTwoSystem.realWeight minusTwoAssociatesChar
noncomputable def gaussianWeight := gaussianSystem.realWeight
  (1 : Associates GaussianInt →* GaussianInt)
noncomputable def gaussianTwistWeight := gaussianSystem.realWeight gaussianAssociatesChar

def minusTwoWeight_multiplicative : minusTwoWeight.IsMultiplicative :=
  minusTwoSystem.realWeight_multiplicative
    (QuadraticSystem.conjFun_involutive (-2)) (QuadraticSystem.norm_conj (-2) (by decide))
      minusTwoAssociatesChar minusTwoAssociatesChar_conj

def gaussianWeight_multiplicative : gaussianWeight.IsMultiplicative :=
  gaussianSystem.realWeight_multiplicative
    (QuadraticSystem.conjFun_involutive (-1)) (QuadraticSystem.norm_conj (-1) (by decide))
      (1 : Associates GaussianInt →* GaussianInt) (by intro a;rfl)

def gaussianTwistWeight_multiplicative : gaussianTwistWeight.IsMultiplicative :=
  gaussianSystem.realWeight_multiplicative
    (QuadraticSystem.conjFun_involutive (-1)) (QuadraticSystem.norm_conj (-1) (by decide))
      gaussianAssociatesChar gaussianAssociatesChar_conj


end PartitionModEightResearch

namespace PartitionModEightResearch.NormSystem

open scoped BigOperators Classical
open AdicModel

variable {C : Type*} [CommMonoidWithZero C] [IsCancelMulZero C]
    [UniqueFactorizationMonoid C] [Subsingleton Cˣ]
variable (S : NormSystem C)

def realWeight_apply (f : C →* GaussianInt) (n : ℕ) :
    S.realWeight f n=((S.weight f n).re : ZMod 8) := rfl

def real_split_values {p e : ℕ} (hp : p.Prime) {a b : C}
    (ha : Prime a) (hb : Prime b) (hne : a ≠ b)
    (han : S.norm a=p) (hbn : S.norm b=p) (hab : S.rat p=a*b)
    (f : C →* GaussianInt) (hfb : f b=star (f a)) (hfa : f a=1 ∨ f a=-1) :
    S.realWeight f (p^e)=((e+1 : ℕ) : ZMod 8) ∨
      S.realWeight f (p^e)=-((e+1 : ℕ) : ZMod 8) := by
  have he := S.split_weight hp ha hb hne han hbn hab f (e := e)
  rw [hfb,geometric_real_root _ hfa] at he
  rcases real_root_power (f a) hfa e with hv | hv
  · left
    rw [S.realWeight_apply,he,hv]
    simp
  · right
    rw [S.realWeight_apply,he,hv]
    simp

def imaginary_split_odd {p e : ℕ} (hp : p.Prime) {a b : C}
    (ha : Prime a) (hb : Prime b) (hne : a ≠ b)
    (han : S.norm a=p) (hbn : S.norm b=p) (hab : S.rat p=a*b)
    (f : C →* GaussianInt) (hfb : f b=star (f a)) (hfa : f a=I ∨ f a=-I)
    (he : Odd e) : S.realWeight f (p^e)=0 := by
  have hsum := S.split_weight hp ha hb hne han hbn hab f (e := e)
  rw [hfb,geometric_imaginary_root _ hfa,if_neg (Nat.not_even_iff_odd.mpr he)] at hsum
  rw [S.realWeight_apply,hsum]
  rfl

def imaginary_split_even {p e : ℕ} (hp : p.Prime) {a b : C}
    (ha : Prime a) (hb : Prime b) (hne : a ≠ b)
    (han : S.norm a=p) (hbn : S.norm b=p) (hab : S.rat p=a*b)
    (f : C →* GaussianInt) (hfb : f b=star (f a)) (hfa : f a=I ∨ f a=-I)
    (he : Even e) : S.realWeight f (p^e)=1 ∨ S.realWeight f (p^e)=-1 := by
  have hsum := S.split_weight hp ha hb hne han hbn hab f (e := e)
  rw [hfb,geometric_imaginary_root _ hfa,if_pos he] at hsum
  rcases imaginary_even_power (f a) hfa he with hv | hv
  · left
    rw [S.realWeight_apply,hsum,hv]
    rfl
  · right
    rw [S.realWeight_apply,hsum,hv]
    rfl

def local_rule {p m e : ℕ} (hp : p.Prime) (f : C →* GaussianInt)
    (hunram : ∀ a : C, S.norm a=p → S.conj a ≠ a)
    (hfconj : ∀ a, f (S.conj a)=star (f a))
    (hfrat : f (S.rat p)=1)
    (hinert : Prime (S.rat p) → p%m ≠ 1)
    (hsplit : ∀ a : C, S.norm a=p →
      if p%m=1 then f a=1 ∨ f a=-1 else f a=I ∨ f a=-I) :
    LocalRule (S.realWeight f) m p e := by
  have hcastOdd (h : Even e) : OddResidue ((e+1 : ℕ) : ZMod 8) :=
    odd_cast (h.add_odd odd_one)
  rcases S.prime_cases hp hunram with hi | ⟨a,ha,hb,hne,han,hbn,hab⟩
  · by_cases he : Even e
    · have heven : Even e := he
      obtain ⟨k,hk⟩ := he
      have he' : e=2*k := by omega
      have hv : S.realWeight f (p^e)=1 := by
        rw [S.realWeight_apply,he',S.inert_weight_even hp hi f,hfrat,one_pow]
        rfl
      simp only [LocalRule,if_pos heven,hv]
      exact residue_one
    · have ho : Odd e := Nat.not_even_iff_odd.mp he
      have hv : S.realWeight f (p^e)=0 := by
        rw [S.realWeight_apply,S.inert_weight_odd hp hi ho f]
        rfl
      simp only [LocalRule,if_neg he,if_neg (hinert hi)]
      exact hv
  · have hroot := hsplit a han
    by_cases hpmod : p%m=1
    · rw [if_pos hpmod] at hroot
      have hv := S.real_split_values hp ha hb hne han hbn hab f (hfconj a) hroot (e := e)
      by_cases he : Even e
      · simp only [LocalRule,if_pos he]
        rcases hv with hv | hv
        · rw [hv]
          exact hcastOdd he
        · rw [hv]
          exact odd_neg _ (hcastOdd he)
      · simpa only [LocalRule,if_neg he,if_pos hpmod] using hv
    · rw [if_neg hpmod] at hroot
      by_cases he : Even e
      · simp only [LocalRule,if_pos he]
        rcases S.imaginary_split_even hp ha hb hne han hbn hab f (hfconj a) hroot he with hv | hv
        · rw [hv]
          exact residue_one
        · rw [hv]
          exact odd_neg _ residue_one
      · simp only [LocalRule,if_neg he,if_neg hpmod]
        exact S.imaginary_split_odd hp ha hb hne han hbn hab f (hfconj a) hroot
          (Nat.not_even_iff_odd.mp he)

end PartitionModEightResearch.NormSystem


namespace PartitionModEightResearch

open AdicModel

def prime_mod_three {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : p%3 ≠ 0 := by
  intro h
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  have he : 3=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  exact h3 he.symm

def minusTwo_norm_odd_classes {p : ℕ} (ho : Odd p) (z : Zsqrtd (-2))
    (hz : z.norm.natAbs=p) : p%8=1 ∨ p%8=3 := by
  have he : (p : ZMod 8)=(z.re : ZMod 8)^2+2*(z.im : ZMod 8)^2 := by
    have h := cast_norm (by decide : (-2 : ℤ) ≤ 0) z 8
    rw [hz] at h
    simpa using h
  have hpOdd : (p : ZMod 8).val%2=1 := odd_cast ho
  have hc := minusTwo_norm_odd_table (z.re : ZMod 8) (z.im : ZMod 8) (by rwa [←he])
  rw [←he] at hc
  rcases hc with hc | hc
  · left
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 8).mp hc
  · right
    simpa using (ZMod.natCast_eq_natCast_iff' p 3 8).mp hc

def gaussian_norm_prime_classes {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (z : GaussianInt) (hz : z.norm.natAbs=p) : p%12=1 ∨ p%12=5 := by
  have he : (p : ZMod 12)=(z.re : ZMod 12)^2+(z.im : ZMod 12)^2 := by
    have h := cast_norm (by decide : (-1 : ℤ) ≤ 0) z 12
    rw [hz] at h
    simpa using h
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  have hodd : (p : ZMod 12).val%2=1 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd p (by decide : 2 ∣ 12)]
    exact Nat.odd_iff.mp ho
  have hthree : (p : ZMod 12).val%3≠0 := by
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd p (by decide : 3 ∣ 12)]
    exact prime_mod_three hp h3
  have hc := gaussian_norm_unit_table (z.re : ZMod 12) (z.im : ZMod 12)
    (by rwa [←he]) (by rwa [←he])
  rw [←he] at hc
  rcases hc with hc | hc
  · left
    simpa using (ZMod.natCast_eq_natCast_iff' p 1 12).mp hc
  · right
    simpa using (ZMod.natCast_eq_natCast_iff' p 5 12).mp hc

def minusTwo_rational_character {p : ℕ} (ho : Odd p) :
    minusTwoAssociatesChar (minusTwoSystem.rat p)=1 := by
  have hm : p%4=1 ∨ p%4=3 := by
    have h := Nat.mod_lt p (by decide : 0<4)
    have h2 := Nat.odd_iff.mp ho
    have hmod := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 4)
    omega
  change minusTwoResidue (p : ZMod 4) 0=1
  rw [←ZMod.natCast_mod p 4]
  rcases hm with hm | hm <;> rw [hm] <;> decide +kernel

def gaussian_rational_character {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    gaussianAssociatesChar (gaussianSystem.rat p)=1 := by
  have hm : p%6=1 ∨ p%6=5 := by
    have ho := (hp.eq_two_or_odd.resolve_left h2)
    have ht := prime_mod_three hp h3
    have hlt := Nat.mod_lt p (by decide : 0<6)
    have he2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
    have he3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
    omega
  change gaussianResidue (p : ZMod 6) 0=1
  rw [←ZMod.natCast_mod p 6]
  rcases hm with hm | hm <;> rw [hm] <;> decide +kernel

def gaussian_inert_mod_four {p : ℕ} (hp : p.Prime)
    (hi : Prime (gaussianSystem.rat p)) : p%4=3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact GaussianInt.mod_four_eq_three_of_nat_prime_of_prime p (Associates.prime_mk.mp hi)

def minusTwo_local_rule {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (e : ℕ) :
    LocalRule minusTwoWeight 8 p e := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  apply minusTwoSystem.local_rule hp minusTwoAssociatesChar (minusTwo_unramified hp ho)
    minusTwoAssociatesChar_conj (minusTwo_rational_character ho)
  · intro hi
    exact minusTwo_inert_classes hp h2 hi
  · intro a ha
    obtain ⟨z,rfl⟩ := Associates.mk_surjective a
    change z.norm.natAbs=p at ha
    change if p%8=1 then minusTwoChar z=1 ∨ minusTwoChar z=-1
      else minusTwoChar z=I ∨ minusTwoChar z=-I
    by_cases hm : p%8=1
    · rw [if_pos hm]
      exact minusTwoChar_norm_one z ha hm
    · rw [if_neg hm]
      have hm3 := (minusTwo_norm_odd_classes ho z ha).resolve_left hm
      exact minusTwoChar_norm_three z ha hm3

def gaussian_local_rule {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (e : ℕ) :
    LocalRule gaussianWeight 4 p e := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  apply gaussianSystem.local_rule hp (1 : Associates GaussianInt →* GaussianInt)
    (gaussian_unramified hp ho) (by intro a;rfl) (by rfl)
  · intro hi hm
    have h := gaussian_inert_mod_four hp hi
    omega
  · intro a ha
    obtain ⟨z,rfl⟩ := Associates.mk_surjective a
    change z.norm.natAbs=p at ha
    have hm : p%4=1 := by
      have hc := gaussian_norm_prime_classes hp h2 h3 z ha
      have h := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 12)
      rcases hc with hc | hc <;> omega
    rw [if_pos hm]
    exact Or.inl rfl

def gaussianTwist_local_rule {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (e : ℕ) :
    LocalRule gaussianTwistWeight 12 p e := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  apply gaussianSystem.local_rule hp gaussianAssociatesChar (gaussian_unramified hp ho)
    gaussianAssociatesChar_conj (gaussian_rational_character hp h2 h3)
  · intro hi hm
    have h := gaussian_inert_mod_four hp hi
    have hmod := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 12)
    omega
  · intro a ha
    obtain ⟨z,rfl⟩ := Associates.mk_surjective a
    change z.norm.natAbs=p at ha
    change if p%12=1 then gaussianChar z=1 ∨ gaussianChar z=-1 else gaussianChar z=I ∨ gaussianChar z=-I
    by_cases hm : p%12=1
    · rw [if_pos hm]
      exact gaussianChar_norm_one z ha hm
    · rw [if_neg hm]
      have hm5 := (gaussian_norm_prime_classes hp h2 h3 z ha).resolve_left hm
      exact gaussianChar_norm_five z ha hm5

end PartitionModEightResearch


namespace PartitionModEightResearch.AdicModel

open Finset
open scoped BigOperators Classical

def two_doubles_four : ∀ a b : ZMod 8,
    moduloFour a=2 → moduloFour b=2 → a*b=4 := by decide +kernel

def split_even_part {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m : ℕ} (hN : N ≠ 0) (hl : ∀ p ∈ N.primeFactors,LocalRule f m p (N.factorization p)) :
    ∃ u : ZMod 8,OddResidue u ∧ f N=(∏ p ∈ oddPrimes N,f (p^N.factorization p))*u := by
  let E := N.primeFactors \ oddPrimes N
  refine ⟨∏ p ∈ E,f (p^N.factorization p),?_,?_⟩
  · apply odd_prod
    intro p hp
    obtain ⟨hp,hpo⟩ := mem_sdiff.mp hp
    have he : Even (N.factorization p) := by
      apply Nat.not_odd_iff_even.mp
      intro ho
      exact hpo (mem_filter.mpr ⟨hp,ho⟩)
    exact local_even (hl p hp) he
  · have hsub : oddPrimes N ⊆ N.primeFactors := filter_subset _ _
    rw [arithmetic_factorization hf hN]
    simpa only [E,mul_comm] using (Finset.prod_sdiff
      (f := fun p => f (p^N.factorization p)) hsub).symm

def local_zero {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Odd e) (hp : p%m ≠ 1) : f (p^e)=0 := by
  simpa only [if_neg hp] using local_odd h he

def local_double {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Odd e) (hp : p%m=1) (he4 : e%4=1) :
    moduloFour (f (p^e))=2 := by
  have hc : ((e+1 : ℕ) : ZMod 4)=2 :=
    (ZMod.natCast_eq_natCast_iff' (e+1) 2 4).mpr (by omega)
  have hv := local_odd h he
  rw [if_pos hp] at hv
  rcases hv with hv | hv <;> rw [hv]
  · rw [map_natCast,hc]
  · rw [map_neg,map_natCast,hc]
    decide +kernel

def local_four_multiple {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Odd e) (he4 : e%4=3) :
    moduloFour (f (p^e))=0 := by
  have hc : ((e+1 : ℕ) : ZMod 4)=0 :=
    (ZMod.natCast_eq_natCast_iff' (e+1) 0 4).mpr (by omega)
  have hv := local_odd h he
  split_ifs at hv with hp
  · rcases hv with hv | hv <;> rw [hv]
    · rw [map_natCast,hc]
    · rw [map_neg,map_natCast,hc,neg_zero]
  · rw [hv,map_zero]

def local_eight_multiple {f : ArithmeticFunction (ZMod 8)} {m p e : ℕ}
    (h : LocalRule f m p e) (he : Odd e) (he8 : e%8=7) : f (p^e)=0 := by
  have hc : ((e+1 : ℕ) : ZMod 8)=0 :=
    (ZMod.natCast_eq_natCast_iff' (e+1) 0 8).mpr (by omega)
  have hv := local_odd h he
  split_ifs at hv with hp
  · rcases hv with hv | hv <;> rw [hv,hc] <;> simp
  · exact hv

def one_double {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m p : ℕ} (hN : N ≠ 0) (hl : ∀ r ∈ N.primeFactors,LocalRule f m r (N.factorization r))
    (hset : oddPrimes N={p}) (hpmod : p%m=1) (he4 : N.factorization p%4=1) :
    moduloFour (f N)=2 := by
  have hpm : p ∈ oddPrimes N := by rw [hset];simp
  obtain ⟨hpf,hpe⟩ := mem_filter.mp hpm
  obtain ⟨u,hu,hfu⟩ := split_even_part hf hN hl
  rw [hset,prod_singleton] at hfu
  rw [hfu]
  exact double_times_odd _ _ (local_double (hl p hpf) hpe hpmod he4) hu

def one_zero_eight {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m p : ℕ} (hN : N ≠ 0) (hl : ∀ r ∈ N.primeFactors,LocalRule f m r (N.factorization r))
    (hset : oddPrimes N={p}) (he8 : N.factorization p%8=7) : f N=0 := by
  have hpm : p ∈ oddPrimes N := by rw [hset];simp
  obtain ⟨hpf,hpe⟩ := mem_filter.mp hpm
  obtain ⟨u,hu,hfu⟩ := split_even_part hf hN hl
  rw [hset,prod_singleton,local_eight_multiple (hl p hpf) hpe he8,zero_mul] at hfu
  exact hfu

def pair_zero_multiple {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m p q : ℕ} (hN : N ≠ 0) (hl : ∀ r ∈ N.primeFactors,LocalRule f m r (N.factorization r))
    (hne : p ≠ q) (hset : oddPrimes N={p,q}) (he4 : N.factorization p%4=3) : f N=0 := by
  have hpm : p ∈ oddPrimes N := by rw [hset];simp
  have hqm : q ∈ oddPrimes N := by rw [hset];simp
  obtain ⟨hpf,hpe⟩ := mem_filter.mp hpm
  obtain ⟨hqf,hqe⟩ := mem_filter.mp hqm
  obtain ⟨u,hu,hfu⟩ := split_even_part hf hN hl
  rw [hset,prod_pair hne] at hfu
  have hz : f (p^N.factorization p)*f (q^N.factorization q)=0 :=
    four_even_zero _ _ (local_four_multiple (hl p hpf) hpe he4) (local_odd_even (hl q hqf) hqe)
  rw [hz,zero_mul] at hfu
  exact hfu

def pair_zero_class {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m p q : ℕ} (hN : N ≠ 0) (hl : ∀ r ∈ N.primeFactors,LocalRule f m r (N.factorization r))
    (hne : p ≠ q) (hset : oddPrimes N={p,q}) (hpmod : p%m ≠ 1) : f N=0 := by
  have hpm : p ∈ oddPrimes N := by rw [hset];simp
  obtain ⟨hpf,hpe⟩ := mem_filter.mp hpm
  obtain ⟨u,hu,hfu⟩ := split_even_part hf hN hl
  rw [hset,prod_pair hne,local_zero (hl p hpf) hpe hpmod,zero_mul,zero_mul] at hfu
  exact hfu

def pair_four {f : ArithmeticFunction (ZMod 8)} (hf : f.IsMultiplicative)
    {N m p q : ℕ} (hN : N ≠ 0) (hl : ∀ r ∈ N.primeFactors,LocalRule f m r (N.factorization r))
    (hne : p ≠ q) (hset : oddPrimes N={p,q}) (hpmod : p%m=1) (hqmod : q%m=1)
    (he4 : N.factorization p%4=1) (hf4 : N.factorization q%4=1) : f N=4 := by
  have hpm : p ∈ oddPrimes N := by rw [hset];simp
  have hqm : q ∈ oddPrimes N := by rw [hset];simp
  obtain ⟨hpf,hpe⟩ := mem_filter.mp hpm
  obtain ⟨hqf,hqe⟩ := mem_filter.mp hqm
  obtain ⟨u,hu,hfu⟩ := split_even_part hf hN hl
  rw [hset,prod_pair hne] at hfu
  have hv : f (p^N.factorization p)*f (q^N.factorization q)=4 :=
    two_doubles_four _ _ (local_double (hl p hpf) hpe hpmod he4) (local_double (hl q hqf) hqe hqmod hf4)
  rw [hfu,hv]
  exact four_times_odd _ hu

end PartitionModEightResearch.AdicModel


namespace PartitionModEightResearch.AdicModel

open Finset
open scoped BigOperators Classical

def Shape (N : ℕ) : Prop :=
  (∃ l s : ℕ,l.Prime ∧ N=l*s^2 ∧ N.factorization l%8=3) ∨
  (∃ l r s : ℕ,l.Prime ∧ r.Prime ∧ l ≠ r ∧ l%24=r%24 ∧
    (l%24=1 ∨ l%24=5) ∧ N=l*r*s^2 ∧
    N.factorization l%4=1 ∧ N.factorization r%4=1)

set_option maxRecDepth 8192 in
def inverse_twenty_four : ∀ a b : ZMod 24,a*b=1 → a=b ∧
    (a.val=1 ∨ a.val=5 ∨ a.val=7 ∨ a.val=11 ∨ a.val=13 ∨ a.val=17 ∨ a.val=19 ∨ a.val=23) := by
  decide +kernel

section Classification

variable {F W T : ArithmeticFunction (ZMod 8)}
variable (hF : F.IsMultiplicative) (hW : W.IsMultiplicative) (hT : T.IsMultiplicative)
variable {N : ℕ} (hN : N ≠ 0)
variable (lF : ∀ p ∈ N.primeFactors,LocalRule F 4 p (N.factorization p))
variable (lW : ∀ p ∈ N.primeFactors,LocalRule W 8 p (N.factorization p))
variable (lT : ∀ p ∈ N.primeFactors,LocalRule T 12 p (N.factorization p))
variable (hq : -W N+F N+T N=4)

include hF hW hT hN lF lW lT hq

def pair_exponent {p q : ℕ} (hne : p ≠ q) (hset : oddPrimes N={p,q}) :
    N.factorization p%4=1 := by
  have hpm : p ∈ oddPrimes N := by rw [hset];simp
  have hpe : Odd (N.factorization p) := (mem_filter.mp hpm).2
  by_contra hn
  have he3 : N.factorization p%4=3 := by
    have h2 := Nat.odd_iff.mp hpe
    have hmod := Nat.mod_mod_of_dvd (N.factorization p) (by decide : 2 ∣ 4)
    have hlt := Nat.mod_lt (N.factorization p) (by decide : 0<4)
    omega
  have hf0 := pair_zero_multiple hF hN lF hne hset he3
  have hw0 := pair_zero_multiple hW hN lW hne hset he3
  have ht0 := pair_zero_multiple hT hN lT hne hset he3
  rw [hf0,hw0,ht0] at hq
  exact (by decide +kernel : ¬(-(0 : ZMod 8)+0+0=4)) hq

def shape_of_models (hns : ¬IsSquare N)
    (hres : ∀ l s : ℕ,N=l*s^2 → l%24=1) : Shape N := by
  have hcard := at_most_two hF hW hT hN lF lW lT hq
  have hnon := oddPrimes_nonempty hN hns
  have hpos : 0<(oddPrimes N).card := Finset.card_pos.mpr hnon
  have hcases : (oddPrimes N).card=1 ∨ (oddPrimes N).card=2 := by omega
  obtain ⟨s,hs⟩ := square_part hN
  rcases hcases with hc | hc
  · obtain ⟨p,hset⟩ := Finset.card_eq_one.mp hc
    have hpm : p ∈ oddPrimes N := by rw [hset];simp
    obtain ⟨hpf,hpe⟩ := mem_filter.mp hpm
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    rw [hset,prod_singleton] at hs
    have hp24 := hres p s hs
    have hpm4 : p%4=1 := by
      have h := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)
      omega
    have hpm8 : p%8=1 := by
      have h := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)
      omega
    have hpm12 : p%12=1 := by
      have h := Nat.mod_mod_of_dvd p (by decide : 12 ∣ 24)
      omega
    have hnot4 : N.factorization p%4 ≠ 1 := by
      intro he4
      have hf2 := one_double hF hN lF hset hpm4 he4
      have hw2 := one_double hW hN lW hset hpm8 he4
      have ht2 := one_double hT hN lT hset hpm12 he4
      have heq := congrArg moduloFour hq
      rw [map_add,map_add,map_neg,hw2,hf2,ht2] at heq
      exact (by decide +kernel : ¬(-(2 : ZMod 4)+2+2=moduloFour (4 : ZMod 8))) heq
    have hnot8 : N.factorization p%8 ≠ 7 := by
      intro he8
      have hf0 := one_zero_eight hF hN lF hset he8
      have hw0 := one_zero_eight hW hN lW hset he8
      have ht0 := one_zero_eight hT hN lT hset he8
      rw [hf0,hw0,ht0] at hq
      exact (by decide +kernel : ¬(-(0 : ZMod 8)+0+0=4)) hq
    have he3 : N.factorization p%8=3 := by
      have ho := Nat.odd_iff.mp hpe
      have h2 := Nat.mod_mod_of_dvd (N.factorization p) (by decide : 2 ∣ 8)
      have h4 := Nat.mod_mod_of_dvd (N.factorization p) (by decide : 4 ∣ 8)
      have hlt := Nat.mod_lt (N.factorization p) (by decide : 0<8)
      omega
    exact Or.inl ⟨p,s,hp,hs,he3⟩
  · obtain ⟨p,q,hne,hset⟩ := Finset.card_eq_two.mp hc
    have hpm : p ∈ oddPrimes N := by rw [hset];simp
    have hqm : q ∈ oddPrimes N := by rw [hset];simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hpm).1
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hqm).1
    have hset' : oddPrimes N={q,p} := by rw [hset,Finset.pair_comm]
    have he4 := pair_exponent hF hW hT hN lF lW lT hq hne hset
    have hf4 := pair_exponent hF hW hT hN lF lW lT hq hne.symm hset'
    rw [hset,prod_pair hne] at hs
    have hpq24 := hres (p*q) s hs
    have hcast : (p : ZMod 24)*(q : ZMod 24)=1 := by
      rw [←Nat.cast_mul,←ZMod.natCast_mod (p*q) 24,hpq24]
      rfl
    obtain ⟨heq,hunit⟩ := inverse_twenty_four _ _ hcast
    have hmodEq : p%24=q%24 := (ZMod.natCast_eq_natCast_iff' p q 24).mp heq
    rw [ZMod.val_natCast] at hunit
    have same (d : ℕ) (hd : d ∣ 24) : p%d=q%d := by
      rw [←Nat.mod_mod_of_dvd p hd,←Nat.mod_mod_of_dvd q hd,hmodEq]
    have hallow : p%24=1 ∨ p%24=5 := by
      by_contra hbad
      by_cases hp4 : p%4=1
      · have h13or17 : p%24=13 ∨ p%24=17 := by
          have hm4 := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)
          omega
        rcases h13or17 with hp13 | hp17
        · have hp12 : p%12=1 := by
            have h := Nat.mod_mod_of_dvd p (by decide : 12 ∣ 24)
            omega
          have hp8 : p%8 ≠ 1 := by
            have h := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)
            omega
          have hfN := pair_four hF hN lF hne hset hp4 ((same 4 (by decide)).symm.trans hp4) he4 hf4
          have htN := pair_four hT hN lT hne hset hp12 ((same 12 (by decide)).symm.trans hp12) he4 hf4
          have hwN := pair_zero_class hW hN lW hne hset hp8
          rw [hfN,htN,hwN] at hq
          exact (by decide +kernel : ¬(-(0 : ZMod 8)+4+4=4)) hq
        · have hp8 : p%8=1 := by
            have h := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)
            omega
          have hp12 : p%12 ≠ 1 := by
            have h := Nat.mod_mod_of_dvd p (by decide : 12 ∣ 24)
            omega
          have hfN := pair_four hF hN lF hne hset hp4 ((same 4 (by decide)).symm.trans hp4) he4 hf4
          have hwN := pair_four hW hN lW hne hset hp8 ((same 8 (by decide)).symm.trans hp8) he4 hf4
          have htN := pair_zero_class hT hN lT hne hset hp12
          rw [hfN,htN,hwN] at hq
          exact (by decide +kernel : ¬(-(4 : ZMod 8)+4+0=4)) hq
      · have hp8 : p%8 ≠ 1 := by
          have h := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)
          omega
        have hp12 : p%12 ≠ 1 := by
          have h := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 12)
          omega
        have hfN := pair_zero_class hF hN lF hne hset hp4
        have hwN := pair_zero_class hW hN lW hne hset hp8
        have htN := pair_zero_class hT hN lT hne hset hp12
        rw [hfN,htN,hwN] at hq
        exact (by decide +kernel : ¬(-(0 : ZMod 8)+0+0=4)) hq
    exact Or.inr ⟨p,q,s,hp,hqprime,hne,hmodEq,hallow,hs,he4,hf4⟩

end Classification

end PartitionModEightResearch.AdicModel


namespace PartitionModFourResearch

open Finset

def PositiveQuadraticReps (n : ℕ) :=
  {uv : ℕ × ℕ // 0 < uv.1 ∧ 0 < uv.2 ∧
    24 * n + 1 = uv.1 ^ 2 + 72 * uv.2 ^ 2}

noncomputable def quadraticIndices (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun j =>
    3 * j ^ 2 ≤ n ∧ IsSquare (24 * (n - 3 * j ^ 2) + 1)

noncomputable def quadraticIndicesEquiv (n : ℕ) :
    PositiveQuadraticReps n ≃ ↥(quadraticIndices n) := by
  classical
  let f : PositiveQuadraticReps n → ↥(quadraticIndices n) := fun uv =>
    ⟨uv.val.2, by
      have hu := uv.property.1
      have hv := uv.property.2.1
      have he := uv.property.2.2
      have hu2 : 0 < uv.val.1 ^ 2 := pow_pos hu 2
      have hs : 3 * uv.val.2 ^ 2 ≤ n := by nlinarith
      have hj : uv.val.2 ≤ n :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) uv.val.2).trans (by omega)
      have hsub := Nat.sub_add_cancel hs
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hv, hj⟩, hs, uv.val.1, ?_⟩
      nlinarith [hsub]⟩
  apply Equiv.ofBijective f
  constructor
  · intro uv xy he
    have hv : uv.val.2 = xy.val.2 := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext
    · apply Nat.pow_left_injective (by decide : 2 ≠ 0)
      change uv.val.1 ^ 2 = xy.val.1 ^ 2
      have h1 := uv.property.2.2
      have h2 := xy.property.2.2
      rw [hv] at h1
      omega
    · exact hv
  · intro j
    obtain ⟨hj, hs, hsq⟩ := mem_filter.mp j.property
    obtain ⟨u, hu⟩ := hsq
    obtain ⟨hjp, hjn⟩ := mem_Icc.mp hj
    have hup : 0 < u := by nlinarith
    have hsub := Nat.sub_add_cancel hs
    refine ⟨⟨(u, j.val), hup, hjp, ?_⟩, ?_⟩
    · nlinarith [hu, hsub]
    · rfl

def card_quadratic_reps (n : ℕ) :
    Nat.card (PositiveQuadraticReps n) = (quadraticIndices n).card := by
  rw [Nat.card_congr (quadraticIndicesEquiv n), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

end PartitionModFourResearch

namespace PartitionModFourResearch

def PosNorm (N : ℕ) := {z : R // z.norm = (N : ℤ) ∧ 0 < z.re}

def norm_eq_nat_of_abs {z : R} {N : ℕ} (h : z.norm.natAbs = N) :
    z.norm = (N : ℤ) := by
  have he := congrArg (fun n : ℕ => (n : ℤ)) h
  rwa [Int.natCast_natAbs,
    abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)] at he

def norm_re_ne_zero {z : R} {N : ℕ} (hN : Odd N)
    (h : z.norm = (N : ℤ)) : z.re ≠ 0 := by
  intro hr
  obtain ⟨k, hk⟩ := hN
  rw [norm_formula, hr] at h
  have hk' : (N : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  omega

noncomputable def positiveNormEquiv (N : ℕ) (hN : Odd N) :
    PosNorm N ≃ {a : A // aNorm a = N} := by
  classical
  let f : PosNorm N → {a : A // aNorm a = N} := fun z =>
    ⟨Associates.mk z.val, by simp [z.property.1]⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w h
    have he : Associates.mk z.val = Associates.mk w.val := congrArg Subtype.val h
    rcases associated_cases (Associates.mk_eq_mk_iff_associated.mp he) with he | he
    · exact Subtype.ext he
    · have hr := congrArg Zsqrtd.re he
      simp only [Zsqrtd.re_neg] at hr
      have hz := z.property.2
      have hw := w.property.2
      omega
  · intro a
    obtain ⟨z, hz⟩ := Associates.mk_surjective a.val
    have hn : z.norm = (N : ℤ) := norm_eq_nat_of_abs (by
      change aNorm (Associates.mk z) = N
      rw [hz, a.property])
    have hr : z.re ≠ 0 := norm_re_ne_zero hN hn
    by_cases hp : 0 < z.re
    · refine ⟨⟨z, hn, hp⟩, ?_⟩
      exact Subtype.ext hz
    · refine ⟨⟨-z, ?_, ?_⟩, ?_⟩
      · simpa only [Zsqrtd.norm_neg] using hn
      · simp only [Zsqrtd.re_neg]
        omega
      · apply Subtype.ext
        change Associates.mk (-z) = a.val
        rw [← hz]
        apply Associates.mk_eq_mk_iff_associated.mpr
        exact (Associated.refl z).neg_left

def PosBothNorm (N : ℕ) :=
  {z : R // z.norm = (N : ℤ) ∧ 0 < z.re ∧ 0 < z.im}

def norm_im_ne_zero {z : R} {N : ℕ} (hN : ¬ IsSquare N)
    (h : z.norm = (N : ℤ)) : z.im ≠ 0 := by
  intro hi
  apply hN
  apply Int.isSquare_natCast_iff.mp
  refine ⟨z.re, ?_⟩
  rw [norm_formula, hi] at h
  nlinarith

noncomputable def bothSignsEquiv (N : ℕ) (hN : ¬ IsSquare N) :
    PosBothNorm N × Bool ≃ PosNorm N := by
  classical
  let f : PosBothNorm N × Bool → PosNorm N := fun z =>
    if z.2 then ⟨z.1.val, z.1.property.1, z.1.property.2.1⟩
    else ⟨star z.1.val, by simpa only [Zsqrtd.norm_conj] using z.1.property.1,
      by simpa only [Zsqrtd.re_star] using z.1.property.2.1⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨z, b⟩ ⟨w, c⟩ he
    have he' := congrArg Subtype.val he
    have hz := z.property.2.2
    have hw := w.property.2.2
    cases b <;> cases c
    · have he'' : star z.val = star w.val := he'
      exact Prod.ext (Subtype.ext (star_injective he'')) rfl
    · have he'' : star z.val = w.val := he'
      have him := congrArg Zsqrtd.im he''
      simp only [Zsqrtd.im_star] at him
      omega
    · have he'' : z.val = star w.val := he'
      have him := congrArg Zsqrtd.im he''
      simp only [Zsqrtd.im_star] at him
      omega
    · have he'' : z.val = w.val := he'
      exact Prod.ext (Subtype.ext he'') rfl
  · intro z
    have hi : z.val.im ≠ 0 := norm_im_ne_zero hN z.property.1
    by_cases hp : 0 < z.val.im
    · refine ⟨(⟨z.val, z.property.1, z.property.2, hp⟩, true), ?_⟩
      rfl
    · refine ⟨(⟨star z.val, ?_, ?_, ?_⟩, false), ?_⟩
      · simpa only [Zsqrtd.norm_conj] using z.property.1
      · simpa only [Zsqrtd.re_star] using z.property.2
      · simp only [Zsqrtd.im_star]
        omega
      · apply Subtype.ext
        exact star_star z.val

def norm_fiber_card (N : ℕ) (hN : Odd N) (hns : ¬ IsSquare N) :
    Nat.card {a : A // aNorm a = N} = 2 * Nat.card (PosBothNorm N) := by
  calc
    _ = Nat.card (PosNorm N) := Nat.card_congr (positiveNormEquiv N hN).symm
    _ = Nat.card (PosBothNorm N × Bool) := Nat.card_congr (bothSignsEquiv N hns).symm
    _ = 2 * Nat.card (PosBothNorm N) := by simp [Nat.card_prod, mul_comm]


end PartitionModFourResearch

namespace PartitionModFourResearch

private def norm_eight_imaginary :
    ∀ x y : ZMod 8, x ^ 2 + 2 * y ^ 2 = 1 → y.val % 2 = 0 := by decide

private def norm_three_imaginary :
    ∀ x y : ZMod 3, x ^ 2 + 2 * y ^ 2 = 1 → y = 0 := by decide

def six_dvd_imaginary {z : R} {n : ℕ} (hz : z.norm = (24 * n + 1 : ℕ)) :
    (6 : ℤ) ∣ z.im := by
  have h : z.re ^ 2 + 2 * z.im ^ 2 = (24 : ℤ) * n + 1 := by
    simpa only [norm_formula, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hz
  have h8 : (z.re : ZMod 8) ^ 2 + 2 * (z.im : ZMod 8) ^ 2 = 1 := by
    have he : (z.re ^ 2 + 2 * z.im ^ 2) % 8 = (1 : ℤ) % 8 := by rw [h]; omega
    have hc := (ZMod.intCast_eq_intCast_iff' (z.re ^ 2 + 2 * z.im ^ 2) 1 8).mpr he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hc
  have h3 : (z.re : ZMod 3) ^ 2 + 2 * (z.im : ZMod 3) ^ 2 = 1 := by
    have he : (z.re ^ 2 + 2 * z.im ^ 2) % 3 = (1 : ℤ) % 3 := by rw [h]; omega
    have hc := (ZMod.intCast_eq_intCast_iff' (z.re ^ 2 + 2 * z.im ^ 2) 1 3).mpr he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hc
  have hb2 := norm_eight_imaginary (z.re : ZMod 8) (z.im : ZMod 8) h8
  have hb2' : (((z.im : ZMod 8).val : ℤ) % 2) = 0 := by exact_mod_cast hb2
  rw [ZMod.val_intCast] at hb2'
  have hb3 : (3 : ℤ) ∣ z.im :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (norm_three_imaginary _ _ h3)
  omega

noncomputable def quadraticNormEquiv (n : ℕ) :
    PositiveQuadraticReps n ≃ PosBothNorm (24 * n + 1) := by
  classical
  let f : PositiveQuadraticReps n → PosBothNorm (24 * n + 1) := fun uv =>
    ⟨⟨(uv.val.1 : ℤ), 6 * (uv.val.2 : ℤ)⟩, by
      constructor
      · rw [norm_formula]
        have he : (24 * n + 1 : ℕ) = uv.val.1 ^ 2 + 72 * uv.val.2 ^ 2 :=
          uv.property.2.2
        have he' : ((24 * n + 1 : ℕ) : ℤ) =
            (uv.val.1 : ℤ) ^ 2 + 72 * (uv.val.2 : ℤ) ^ 2 := by exact_mod_cast he
        change (uv.val.1 : ℤ) ^ 2 + 2 * (6 * (uv.val.2 : ℤ)) ^ 2 = _
        nlinarith
      · constructor
        · change (0 : ℤ) < (uv.val.1 : ℤ)
          exact_mod_cast uv.property.1
        · change 0 < 6 * (uv.val.2 : ℤ)
          have hp : (0 : ℤ) < uv.val.2 := by exact_mod_cast uv.property.2.1
          omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro uv xy he
    have hv := congrArg Subtype.val he
    have hr := congrArg Zsqrtd.re hv
    have hi := congrArg Zsqrtd.im hv
    apply Subtype.ext
    apply Prod.ext
    · change (uv.val.1 : ℤ) = (xy.val.1 : ℤ) at hr
      exact_mod_cast hr
    · change 6 * (uv.val.2 : ℤ) = 6 * (xy.val.2 : ℤ) at hi
      exact_mod_cast (show (uv.val.2 : ℤ) = xy.val.2 by omega)
  · intro z
    obtain ⟨v, hv⟩ := six_dvd_imaginary z.property.1
    have hr : 0 < z.val.re := z.property.2.1
    have hvp : 0 < v := by
      have hi := z.property.2.2
      rw [hv] at hi
      omega
    have hu : ((z.val.re.toNat : ℕ) : ℤ) = z.val.re :=
      Int.toNat_of_nonneg (le_of_lt hr)
    have hvn : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hvp)
    have hrep : 24 * n + 1 = z.val.re.toNat ^ 2 + 72 * v.toNat ^ 2 := by
      have he := z.property.1
      rw [norm_formula, hv] at he
      have he' : ((24 * n + 1 : ℕ) : ℤ) =
          (z.val.re.toNat : ℤ) ^ 2 + 72 * (v.toNat : ℤ) ^ 2 := by
        rw [hu, hvn]
        nlinarith
      exact_mod_cast he'
    refine ⟨⟨(z.val.re.toNat, v.toNat), ?_, ?_, hrep⟩, ?_⟩
    · omega
    · omega
    · apply Subtype.ext
      change (⟨(z.val.re.toNat : ℤ), 6 * (v.toNat : ℤ)⟩ : R) = z.val
      ext <;> simp only [hu, hvn, hv]


end PartitionModFourResearch

namespace PartitionModEightResearch

open Finset
open scoped BigOperators Classical
open PartitionModFourResearch

def realCoefficient : GaussianInt →+ ZMod 8 where
  toFun z := (z.re : ZMod 8)
  map_zero' := rfl
  map_add' z w := by simp [Int.cast_add]

@[simp] lemma realCoefficient_apply (z : GaussianInt) :
    realCoefficient z=(z.re : ZMod 8) := rfl

def realCoefficient_neg_pow (v : ℕ) : realCoefficient ((-1 : GaussianInt)^v)=(-1 : ZMod 8)^v := by
  have he : (-1 : GaussianInt)^v=(((-1 : ℤ)^v : ℤ) : GaussianInt) := by simp
  rw [he,realCoefficient_apply,Zsqrtd.re_intCast]
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one]

private def real_odd_zero : ∀ a : ZMod 4,minusTwoResidue (2*a+1) 0=1 := by decide +kernel
private def real_odd_two : ∀ a : ZMod 4,minusTwoResidue (2*a+1) 2=-1 := by decide +kernel

def minusTwo_six_character (u v : ℕ) (hu : Odd u) :
    minusTwoChar (⟨(u : ℤ),6*(v : ℤ)⟩ : Zsqrtd (-2))=(-1 : GaussianInt)^v := by
  obtain ⟨k,hk⟩ := hu
  have hU : (u : ZMod 4)=2*(k : ZMod 4)+1 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun t : ℕ => (t : ZMod 4)) hk
  change minusTwoResidue ((u : ℤ) : ZMod 4) ((6*(v : ℤ) : ℤ) : ZMod 4)=_
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_ofNat]
  rw [hU]
  by_cases hv : Even v
  · have hvpow : (-1 : GaussianInt)^v=1 := hv.neg_one_pow
    obtain ⟨j,hj⟩ := hv
    have him : (6 : ZMod 4)*(v : ZMod 4)=0 := by
      have hm : ((6*v : ℕ) : ZMod 4)=0 :=
        (ZMod.natCast_eq_natCast_iff' (6*v) 0 4).mpr (by omega)
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hm
    rw [him,real_odd_zero,hvpow]
  · have hvo : Odd v := Nat.not_even_iff_odd.mp hv
    have hvpow : (-1 : GaussianInt)^v=-1 := hvo.neg_one_pow
    obtain ⟨j,hj⟩ := hvo
    have him : (6 : ZMod 4)*(v : ZMod 4)=2 := by
      have hm : ((6*v : ℕ) : ZMod 4)=2 :=
        (ZMod.natCast_eq_natCast_iff' (6*v) 2 4).mpr (by omega)
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hm
    rw [him,real_odd_two,hvpow]

def quadratic_real_odd {n : ℕ} (uv : PositiveQuadraticReps n) : Odd uv.val.1 := by
  have heq := congrArg (fun t : ℕ => (t : ZMod 2)) uv.property.2.2
  push_cast at heq
  simp only [show (24 : ZMod 2)=0 by decide,show (72 : ZMod 2)=0 by decide,
    zero_mul,zero_add,add_zero] at heq
  have hu : (uv.val.1 : ZMod 2)=1 := by
    have ht : ∀ a : ZMod 2,a^2=1 → a=1 := by decide +kernel
    exact ht _ heq.symm
  apply Nat.odd_iff.mpr
  simpa using (ZMod.natCast_eq_natCast_iff' uv.val.1 1 2).mp hu

noncomputable instance positiveQuadraticFintype (n : ℕ) : Fintype (PositiveQuadraticReps n) :=
  Fintype.ofEquiv ↥(quadraticIndices n) (quadraticIndicesEquiv n).symm

def minusTwo_weighted_representations (n : ℕ) (hns : ¬IsSquare (24*n+1)) :
    minusTwoWeight (24*n+1)=2*∑ j ∈ quadraticIndices n,(-1 : ZMod 8)^j := by
  let N := 24*n+1
  have hN0 : N ≠ 0 := by dsimp [N];omega
  have hOdd : Odd N := ⟨12*n,by dsimp [N];omega⟩
  letI : NeZero N := ⟨hN0⟩
  let E0 : PosNorm N ≃ minusTwoSystem.Fiber N := positiveNormEquiv N hOdd
  let E : PositiveQuadraticReps n × Bool ≃ minusTwoSystem.Fiber N :=
    ((Equiv.prodCongr (quadraticNormEquiv n) (Equiv.refl Bool)).trans
      (bothSignsEquiv N hns)).trans E0
  have hpoint (uv : PositiveQuadraticReps n) (b : Bool) :
      realCoefficient (minusTwoAssociatesChar (E (uv,b)).val)=(-1 : ZMod 8)^uv.val.2 := by
    have hu := quadratic_real_odd uv
    cases b
    · change realCoefficient (minusTwoChar (star
        (⟨(uv.val.1 : ℤ),6*(uv.val.2 : ℤ)⟩ : Zsqrtd (-2))))=_
      rw [minusTwoChar_conj,minusTwo_six_character _ _ hu]
      simp only [star_pow,star_neg,star_one]
      exact realCoefficient_neg_pow _
    · change realCoefficient (minusTwoChar
        (⟨(uv.val.1 : ℤ),6*(uv.val.2 : ℤ)⟩ : Zsqrtd (-2)))=_
      rw [minusTwo_six_character _ _ hu]
      exact realCoefficient_neg_pow _
  have hsum : (∑ uv : PositiveQuadraticReps n,(-1 : ZMod 8)^uv.val.2)=
      ∑ j ∈ quadraticIndices n,(-1 : ZMod 8)^j := by
    calc
      _=∑ j : ↥(quadraticIndices n),(-1 : ZMod 8)^j.val := by
        apply Fintype.sum_equiv (quadraticIndicesEquiv n)
        intro uv
        rfl
      _=_ := Finset.sum_coe_sort _ _
  change realCoefficient (minusTwoSystem.weight minusTwoAssociatesChar N)=_
  rw [NormSystem.weight_nonzero,map_sum]
  calc
    _=∑ z : PositiveQuadraticReps n × Bool,
        realCoefficient (minusTwoAssociatesChar (E z).val) :=
      (Equiv.sum_comp E (fun a => realCoefficient (minusTwoAssociatesChar a.val))).symm
    _=2*(∑ uv : PositiveQuadraticReps n,(-1 : ZMod 8)^uv.val.2) := by
      simp only [Fintype.sum_prod_type,hpoint,Fintype.sum_bool,←Finset.sum_add_distrib,←two_mul]
      exact (Finset.mul_sum _ _ _).symm
    _=_ := by rw [hsum]

end PartitionModEightResearch


namespace PartitionModEightResearch

open Finset

def PositiveGaussianReps (n : ℕ) :=
  {uv : ℕ × ℕ // 0 < uv.1 ∧ 0 < uv.2 ∧
    24 * n + 1 = uv.1 ^ 2 + 144 * uv.2 ^ 2}

noncomputable def gaussianIndices (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun j =>
    6 * j ^ 2 ≤ n ∧ IsSquare (24 * (n - 6 * j ^ 2) + 1)

noncomputable def gaussianIndicesEquiv (n : ℕ) :
    PositiveGaussianReps n ≃ ↥(gaussianIndices n) := by
  classical
  let f : PositiveGaussianReps n → ↥(gaussianIndices n) := fun uv =>
    ⟨uv.val.2, by
      have hu := uv.property.1
      have hv := uv.property.2.1
      have he := uv.property.2.2
      have hu2 : 0 < uv.val.1 ^ 2 := pow_pos hu 2
      have hs : 6 * uv.val.2 ^ 2 ≤ n := by nlinarith
      have hj : uv.val.2 ≤ n :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) uv.val.2).trans (by omega)
      have hsub := Nat.sub_add_cancel hs
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hv, hj⟩, hs, uv.val.1, ?_⟩
      nlinarith [hsub]⟩
  apply Equiv.ofBijective f
  constructor
  · intro uv xy he
    have hv : uv.val.2 = xy.val.2 := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext
    · apply Nat.pow_left_injective (by decide : 2 ≠ 0)
      change uv.val.1 ^ 2 = xy.val.1 ^ 2
      have h1 := uv.property.2.2
      have h2 := xy.property.2.2
      rw [hv] at h1
      omega
    · exact hv
  · intro j
    obtain ⟨hj, hs, hsq⟩ := mem_filter.mp j.property
    obtain ⟨u, hu⟩ := hsq
    obtain ⟨hjp, hjn⟩ := mem_Icc.mp hj
    have hup : 0 < u := by nlinarith
    have hsub := Nat.sub_add_cancel hs
    refine ⟨⟨(u, j.val), hup, hjp, ?_⟩, ?_⟩
    · nlinarith [hu, hsub]
    · rfl

def card_gaussian_reps (n : ℕ) :
    Nat.card (PositiveGaussianReps n) = (gaussianIndices n).card := by
  rw [Nat.card_congr (gaussianIndicesEquiv n), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

end PartitionModEightResearch

namespace PartitionModEightResearch

open scoped Classical

def GPosNorm (N : ℕ) := {z : GaussianInt // z.norm=(N : ℤ) ∧ 0<z.re ∧ Odd z.re}
def GPosBoth (N : ℕ) := {z : GPosNorm N // 0<z.val.im}

def gaussian_parity {N : ℕ} (ho : Odd N) (z : GaussianInt) (hn : z.norm=(N : ℤ)) :
    (Odd z.re ∧ Even z.im) ∨ (Even z.re ∧ Odd z.im) := by
  have habs : z.norm.natAbs=N := by rw [hn,Int.natAbs_natCast]
  have he := cast_norm (by decide : (-1 : ℤ) ≤ 0) z 2
  have hNcast : (N : ZMod 2)=1 := ho.natCast_zmod_two
  rw [habs,hNcast] at he
  have he' : (z.re : ZMod 2)^2-((-1 : ℤ) : ZMod 2)*(z.im : ZMod 2)^2=1 := he.symm
  have ht : ∀ a b : ZMod 2,a^2-((-1 : ℤ) : ZMod 2)*b^2=1 →
      (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by decide +kernel
  rcases ht _ _ he' with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨ZMod.intCast_eq_one_iff_odd.mp ha,ZMod.intCast_eq_zero_iff_even.mp hb⟩
  · exact Or.inr ⟨ZMod.intCast_eq_zero_iff_even.mp ha,ZMod.intCast_eq_one_iff_odd.mp hb⟩

def gaussian_im_even {N : ℕ} (ho : Odd N) (z : GPosNorm N) : Even z.val.im := by
  rcases gaussian_parity ho z.val z.property.1 with ⟨_,hb⟩ | ⟨ha,_⟩
  · exact hb
  · obtain ⟨k,hk⟩ := ha
    obtain ⟨j,hj⟩ := z.property.2.2
    omega

noncomputable def gaussianPositiveEquiv (N : ℕ) (ho : Odd N) : GPosNorm N ≃ gaussianSystem.Fiber N := by
  classical
  let f : GPosNorm N → gaussianSystem.Fiber N := fun z =>
    ⟨Associates.mk z.val,by change z.val.norm.natAbs=N;rw [z.property.1,Int.natAbs_natCast]⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have hm : Associates.mk x.val=Associates.mk y.val := congrArg Subtype.val h
    obtain ⟨u,hu⟩ := Associates.mk_eq_mk_iff_associated.mp hm
    rcases gaussian_unit_values u with hu1 | hu1 | hu1 | hu1
    · apply Subtype.ext
      simpa [hu1] using hu
    · have hr := congrArg Zsqrtd.re hu
      simp only [hu1,mul_neg_one,Zsqrtd.re_neg] at hr
      have hx := x.property.2.1
      have hy := y.property.2.1
      omega
    · have hr := congrArg Zsqrtd.re hu
      have hr' : -x.val.im=y.val.re := by
        simpa [hu1,I,Zsqrtd.re_mul] using hr
      have hx := (gaussian_im_even ho x).intCast_zmod_two
      have hy := y.property.2.2.intCast_zmod_two
      have he := congrArg (fun a : ℤ => (a : ZMod 2)) hr'
      rw [Int.cast_neg,hx,hy] at he
      norm_num at he
    · have hr := congrArg Zsqrtd.re hu
      have hr' : x.val.im=y.val.re := by
        simpa [hu1,I,Zsqrtd.re_mul] using hr
      have hx := (gaussian_im_even ho x).intCast_zmod_two
      have hy := y.property.2.2.intCast_zmod_two
      have he := congrArg (fun a : ℤ => (a : ZMod 2)) hr'
      rw [hx,hy] at he
      norm_num at he
  · intro a
    obtain ⟨z,hz⟩ := Associates.mk_surjective a.val
    have hn : z.norm=(N : ℤ) := norm_eq_nat (by decide : (-1 : ℤ) ≤ 0) (by
      change gaussianSystem.norm (Associates.mk z)=N
      rw [hz,a.property])
    have hrep : ∃ w : GaussianInt,w.norm=(N : ℤ) ∧ Odd w.re ∧ Associates.mk w=a.val := by
      rcases gaussian_parity ho z hn with ⟨hodd,_⟩ | ⟨_,hodd⟩
      · exact ⟨z,hn,hodd,hz⟩
      · refine ⟨I*z,?_,?_,?_⟩
        · rw [Zsqrtd.norm_mul,show I.norm=1 by decide,one_mul,hn]
        · simpa [I,Zsqrtd.re_mul] using hodd.neg
        · have hI : Associates.mk I=(1 : Associates GaussianInt) :=
            Associates.mk_eq_one.mpr ((Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) I).mp (by decide))
          rw [←Associates.mk_mul_mk,hI,one_mul,hz]
    obtain ⟨w,hw,hwodd,hwclass⟩ := hrep
    have hw0 : w.re ≠ 0 := by
      intro h
      have he := hwodd.intCast_zmod_two
      rw [h,Int.cast_zero] at he
      exact zero_ne_one he
    by_cases hp : 0<w.re
    · exact ⟨⟨w,hw,hp,hwodd⟩,Subtype.ext hwclass⟩
    · refine ⟨⟨-w,by simpa only [Zsqrtd.norm_neg] using hw,?_,hwodd.neg⟩,?_⟩
      · simp only [Zsqrtd.re_neg]
        omega
      · apply Subtype.ext
        change Associates.mk (-w)=a.val
        rw [←hwclass]
        exact Associates.mk_eq_mk_iff_associated.mpr (Associated.refl w).neg_left

def gaussianConjugate (N : ℕ) : GPosNorm N ≃ GPosNorm N where
  toFun z := ⟨star z.val,by simpa only [Zsqrtd.norm_conj,Zsqrtd.re_star] using z.property⟩
  invFun z := ⟨star z.val,by simpa only [Zsqrtd.norm_conj,Zsqrtd.re_star] using z.property⟩
  left_inv z := Subtype.ext (star_star z.val)
  right_inv z := Subtype.ext (star_star z.val)

def gaussian_im_nonzero {N : ℕ} (hns : ¬IsSquare N) (z : GPosNorm N) : z.val.im ≠ 0 := by
  intro h
  apply hns
  apply Int.isSquare_natCast_iff.mp
  refine ⟨z.val.re,?_⟩
  have hn := z.property.1
  simp [Zsqrtd.norm,h] at hn
  nlinarith

noncomputable def signedEquiv {X : Type*} (c : X ≃ X) (hc : Function.Involutive c)
    (h : X → ℤ) (hneg : ∀ x,h (c x)=-h x) (hne : ∀ x,h x ≠ 0) :
    {x : X // 0<h x} × Bool ≃ X := by
  classical
  let f : {x : X // 0<h x} × Bool → X := fun z => if z.2 then z.1.val else c z.1.val
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨x,b⟩ ⟨y,d⟩ he
    have hx := x.property
    have hy := y.property
    cases b <;> cases d
    · exact Prod.ext (Subtype.ext (c.injective he)) rfl
    · have hh := congrArg h he
      change h (c x.val)=h y.val at hh
      rw [hneg] at hh
      omega
    · have hh := congrArg h he
      change h x.val=h (c y.val) at hh
      rw [hneg] at hh
      omega
    · exact Prod.ext (Subtype.ext he) rfl
  · intro x
    by_cases hp : 0<h x
    · exact ⟨(⟨x,hp⟩,true),rfl⟩
    · refine ⟨(⟨c x,by rw [hneg];have := hne x;omega⟩,false),?_⟩
      exact hc x

noncomputable def gaussianBothSignsEquiv (N : ℕ) (hns : ¬IsSquare N) :
    GPosBoth N × Bool ≃ GPosNorm N :=
  signedEquiv (gaussianConjugate N) (by intro z;exact Subtype.ext (star_star z.val))
    (fun z => z.val.im) (by intro z;rfl) (gaussian_im_nonzero hns)

end PartitionModEightResearch


namespace PartitionModEightResearch

open scoped Classical

def GFiltered (N : ℕ) := {z : GPosBoth N // (3 : ℤ) ∣ z.val.val.im}

private def four_divides_table : ∀ a b : ZMod 8,a^2+b^2=1 → AdicModel.parity a=1 → reduceEight b=0 := by
  decide +kernel

def gaussian_four_dvd_im {n : ℕ} (z : GPosNorm (24*n+1)) : (4 : ℤ) ∣ z.val.im := by
  have habs : z.val.norm.natAbs=24*n+1 := by rw [z.property.1,Int.natAbs_natCast]
  have hn := cast_norm (by decide : (-1 : ℤ) ≤ 0) z.val 8
  rw [habs] at hn
  have hN : ((24*n+1 : ℕ) : ZMod 8)=1 :=
    (ZMod.natCast_eq_natCast_iff' (24*n+1) 1 8).mpr (by omega)
  rw [hN] at hn
  have hn' : (z.val.re : ZMod 8)^2+(z.val.im : ZMod 8)^2=1 := by simpa using hn.symm
  have hr : AdicModel.parity (z.val.re : ZMod 8)=1 := by
    simpa only [map_intCast] using z.property.2.2.intCast_zmod_two
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [map_intCast] using four_divides_table _ _ hn' hr

def gaussian_rep_real_odd {n : ℕ} (uv : PositiveGaussianReps n) : Odd uv.val.1 := by
  have heq := congrArg (fun t : ℕ => (t : ZMod 2)) uv.property.2.2
  push_cast at heq
  simp only [show (24 : ZMod 2)=0 by decide,show (144 : ZMod 2)=0 by decide,
    zero_mul,zero_add,add_zero] at heq
  have hu : (uv.val.1 : ZMod 2)=1 := by
    have ht : ∀ a : ZMod 2,a^2=1 → a=1 := by decide +kernel
    exact ht _ heq.symm
  exact ZMod.natCast_eq_one_iff_odd.mp hu

noncomputable def gaussianCoordinatesEquiv (n : ℕ) : PositiveGaussianReps n ≃ GFiltered (24*n+1) := by
  classical
  let f : PositiveGaussianReps n → GFiltered (24*n+1) := fun uv => by
    let w : GaussianInt := ⟨(uv.val.1 : ℤ),12*(uv.val.2 : ℤ)⟩
    refine ⟨⟨⟨w,?_,?_,?_⟩,?_⟩,?_⟩
    · have he : ((24*n+1 : ℕ) : ℤ)=(uv.val.1 : ℤ)^2+144*(uv.val.2 : ℤ)^2 := by
        exact_mod_cast uv.property.2.2
      push_cast at he
      change w.re*w.re-(-1)*w.im*w.im=(24*n+1 : ℕ)
      dsimp [w]
      nlinarith
    · change (0 : ℤ)<(uv.val.1 : ℤ)
      exact_mod_cast uv.property.1
    · change Odd (uv.val.1 : ℤ)
      exact_mod_cast gaussian_rep_real_odd uv
    · change 0<12*(uv.val.2 : ℤ)
      have hv : (0 : ℤ)<uv.val.2 := by exact_mod_cast uv.property.2.1
      omega
    · change (3 : ℤ) ∣ 12*(uv.val.2 : ℤ)
      exact ⟨4*(uv.val.2 : ℤ),by ring⟩
  apply Equiv.ofBijective f
  constructor
  · intro uv xy h
    have hw := congrArg (fun z : GFiltered (24*n+1) => z.val.val.val) h
    have hr := congrArg Zsqrtd.re hw
    have hi := congrArg Zsqrtd.im hw
    apply Subtype.ext
    apply Prod.ext
    · change (uv.val.1 : ℤ)=(xy.val.1 : ℤ) at hr
      exact_mod_cast hr
    · change 12*(uv.val.2 : ℤ)=12*(xy.val.2 : ℤ) at hi
      exact_mod_cast (show (uv.val.2 : ℤ)=(xy.val.2 : ℤ) by omega)
  · intro z
    let w := z.val.val.val
    have hnorm : w.norm=(24*n+1 : ℕ) := z.val.val.property.1
    have hre : 0<w.re := z.val.val.property.2.1
    have him : 0<w.im := z.val.property
    have h3 : (3 : ℤ) ∣ w.im := z.property
    have h4 : (4 : ℤ) ∣ w.im := gaussian_four_dvd_im z.val.val
    have h12 : (12 : ℤ) ∣ w.im := by omega
    obtain ⟨v,hv⟩ := h12
    have hvp : 0<v := by rw [hv] at him;omega
    have hu : ((w.re.toNat : ℕ) : ℤ)=w.re := Int.toNat_of_nonneg hre.le
    have hvn : ((v.toNat : ℕ) : ℤ)=v := Int.toNat_of_nonneg hvp.le
    have heq : 24*n+1=w.re.toNat^2+144*v.toNat^2 := by
      have he : ((24*n+1 : ℕ) : ℤ)=(w.re.toNat : ℤ)^2+144*(v.toNat : ℤ)^2 := by
        rw [hu,hvn]
        simp only [Zsqrtd.norm] at hnorm
        rw [hv] at hnorm
        nlinarith
      exact_mod_cast he
    refine ⟨⟨(w.re.toNat,v.toNat),?_,?_,heq⟩,?_⟩
    · omega
    · omega
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      change (⟨(w.re.toNat : ℤ),12*(v.toNat : ℤ)⟩ : GaussianInt)=w
      ext <;> simp only [hu,hvn,hv]

end PartitionModEightResearch


namespace PartitionModEightResearch

open Finset
open scoped BigOperators Classical

def sixToTwo : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)
def sixToThree : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)

set_option maxRecDepth 8192 in
private def gaussian_filter_table : ∀ a b : ZMod 6,
    sixToTwo a=1 → sixToTwo b=0 → sixToThree (a^2+b^2)=1 →
    gaussianResidue a b=if sixToThree b=0 then 1 else -1 := by decide +kernel

def gaussian_character_filter (n : ℕ) (z : GPosNorm (24*n+1)) :
    gaussianChar z.val=if (3 : ℤ) ∣ z.val.im then 1 else -1 := by
  have hOdd : Odd (24*n+1) := ⟨12*n,by omega⟩
  have heven := gaussian_im_even hOdd z
  have hn := cast_norm (by decide : (-1 : ℤ) ≤ 0) z.val 3
  have habs : z.val.norm.natAbs=24*n+1 := by rw [z.property.1,Int.natAbs_natCast]
  rw [habs] at hn
  have hN : ((24*n+1 : ℕ) : ZMod 3)=1 :=
    (ZMod.natCast_eq_natCast_iff' (24*n+1) 1 3).mpr (by omega)
  rw [hN] at hn
  have hn' : (z.val.re : ZMod 3)^2+(z.val.im : ZMod 3)^2=1 := by simpa using hn.symm
  have ha : sixToTwo (z.val.re : ZMod 6)=1 := by
    simpa only [map_intCast] using z.property.2.2.intCast_zmod_two
  have hb : sixToTwo (z.val.im : ZMod 6)=0 := by
    simpa only [map_intCast] using heven.intCast_zmod_two
  have hn6 : sixToThree ((z.val.re : ZMod 6)^2+(z.val.im : ZMod 6)^2)=1 := by
    simpa only [map_add,map_pow,map_intCast] using hn'
  have ht := gaussian_filter_table (z.val.re : ZMod 6) (z.val.im : ZMod 6) ha hb hn6
  change gaussianResidue (z.val.re : ZMod 6) (z.val.im : ZMod 6)=_
  simpa only [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using ht

def indicator_card {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (∑ x : X,if P x then (1 : ZMod 8) else 0)=(Nat.card {x : X // P x} : ZMod 8) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←Finset.sum_filter]
  simp

noncomputable instance positiveGaussianFintype (n : ℕ) : Fintype (PositiveGaussianReps n) :=
  Fintype.ofEquiv ↥(gaussianIndices n) (gaussianIndicesEquiv n).symm

def gaussian_weighted_representations (n : ℕ) (hns : ¬IsSquare (24*n+1)) :
    gaussianWeight (24*n+1)+gaussianTwistWeight (24*n+1)=
      4*((gaussianIndices n).card : ZMod 8) := by
  let N := 24*n+1
  have hN0 : N ≠ 0 := by dsimp [N];omega
  have hOdd : Odd N := ⟨12*n,by dsimp [N];omega⟩
  letI : NeZero N := ⟨hN0⟩
  let E0 : GPosNorm N ≃ gaussianSystem.Fiber N := gaussianPositiveEquiv N hOdd
  letI : Fintype (GPosNorm N) := Fintype.ofEquiv (gaussianSystem.Fiber N) E0.symm
  letI : Fintype (GPosBoth N) := Fintype.ofInjective
    (fun z : GPosBoth N => z.val) (fun x y h => Subtype.ext h)
  letI : Fintype (GFiltered N) := Fintype.ofInjective
    (fun z : GFiltered N => z.val) (fun x y h => Subtype.ext h)
  let E : GPosBoth N × Bool ≃ gaussianSystem.Fiber N :=
    (gaussianBothSignsEquiv N hns).trans E0
  have hpoint0 (z : GPosNorm N) :
      realCoefficient (1+gaussianChar z.val)=if (3 : ℤ) ∣ z.val.im then 2 else 0 := by
    rw [gaussian_character_filter n z]
    split_ifs <;> norm_num only [one_add_one_eq_two,add_neg_cancel,
      realCoefficient_apply,Zsqrtd.re_ofNat,Zsqrtd.re_zero,Int.cast_ofNat,Int.cast_zero]
  have hpoint (z : GPosBoth N) (b : Bool) :
      realCoefficient (1+gaussianAssociatesChar (E (z,b)).val)=
        if (3 : ℤ) ∣ z.val.val.im then 2 else 0 := by
    cases b
    · change realCoefficient (1+gaussianChar (star z.val.val))=_
      have ht := hpoint0 (gaussianConjugate N z.val)
      change realCoefficient (1+gaussianChar (star z.val.val))=
        (if (3 : ℤ) ∣ -z.val.val.im then 2 else 0) at ht
      simpa only [dvd_neg] using ht
    · change realCoefficient (1+gaussianChar z.val.val)=_
      exact hpoint0 z.val
  have hcard : Nat.card (GFiltered N)=(gaussianIndices n).card :=
    (Nat.card_congr (gaussianCoordinatesEquiv n).symm).trans (card_gaussian_reps n)
  have hind : (∑ z : GPosBoth N,if (3 : ℤ) ∣ z.val.val.im then (1 : ZMod 8) else 0)=
      ((gaussianIndices n).card : ZMod 8) := by
    rw [indicator_card]
    change (Nat.card (GFiltered N) : ZMod 8)=_
    rw [hcard]
  change realCoefficient (gaussianSystem.weight (1 : Associates GaussianInt →* GaussianInt) N)+
    realCoefficient (gaussianSystem.weight gaussianAssociatesChar N)=_
  simp only [NormSystem.weight_nonzero,map_sum,MonoidHom.one_apply]
  calc
    _=∑ a : gaussianSystem.Fiber N,realCoefficient (1+gaussianAssociatesChar a.val) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_add]
    _=∑ z : GPosBoth N × Bool,realCoefficient (1+gaussianAssociatesChar (E z).val) :=
      (Equiv.sum_comp E (fun a => realCoefficient (1+gaussianAssociatesChar a.val))).symm
    _=4*(∑ z : GPosBoth N,if (3 : ℤ) ∣ z.val.val.im then (1 : ZMod 8) else 0) := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Fintype.sum_bool,hpoint,hpoint]
      split_ifs <;> norm_num
    _=_ := by rw [hind]

end PartitionModEightResearch


/- A private, independent finite-product route to the one Jacobi specialization
needed here. The coefficient recurrence is the usual finite q-binomial proof. -/
namespace PartitionModFourResearch.FiniteQBinomial

open Polynomial Finset
open scoped BigOperators

variable {C : Type*} [CommRing C] (q : C)

noncomputable def P (N : ℕ) : C[X] :=
  ∏ i ∈ range N, (1 + Polynomial.C (q ^ i) * X)

def E (N : ℕ) : C := ∏ i ∈ range N, (1 - q ^ (i + 1))

def P_succ (N : ℕ) :
    P q (N + 1) = P q N * (1 + Polynomial.C (q ^ N) * X) := by
  simp only [P, prod_range_succ]

def P_zero_coefficient (N : ℕ) : (P q N).coeff 0 = 1 := by
  change Polynomial.constantCoeff (P q N) = 1
  simp [P]

def functional (N : ℕ) :
    (1 + X) * (P q N).comp (Polynomial.C q * X) =
      (1 + Polynomial.C (q ^ N) * X) * P q N := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hs : (1 + Polynomial.C (q ^ N) * X).comp (Polynomial.C q * X) =
        1 + Polynomial.C (q ^ (N + 1)) * X := by
      simp only [add_comp, one_comp, mul_comp, C_comp, X_comp, pow_succ,
        map_mul]
      ring
    calc
      _ = ((1 + X) * (P q N).comp (Polynomial.C q * X)) *
          (1 + Polynomial.C (q ^ (N + 1)) * X) := by
        rw [P_succ, mul_comp, hs]
        ring
      _ = ((1 + Polynomial.C (q ^ N) * X) * P q N) *
          (1 + Polynomial.C (q ^ (N + 1)) * X) := by rw [ih]
      _ = _ := by rw [P_succ]; ring

def coefficient_recurrence (N r : ℕ) :
    (P q N).coeff (r + 1) * (1 - q ^ (r + 1)) =
      (P q N).coeff r * (q ^ r - q ^ N) := by
  have he := congrArg (fun p : C[X] => p.coeff (r + 1)) (functional q N)
  simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
    Nat.add_sub_cancel, Polynomial.coeff_C_mul, mul_assoc,
    comp_C_mul_X_coeff] at he
  linear_combination -he

def coefficient_product (N r : ℕ) (hr : r ≤ N) :
    (P q N).coeff r * E q r =
      q ^ (r.choose 2) * ∏ i ∈ range r, (1 - q ^ (N - i)) := by
  induction r with
  | zero => simp [P_zero_coefficient, E]
  | succ r ih =>
    have hrN : r ≤ N := by omega
    have hpow : q ^ r * (1 - q ^ (N - r)) = q ^ r - q ^ N := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hrN]
    have htri : (r + 1).choose 2 = r.choose 2 + r := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change r + r.choose 2 = r.choose 2 + r
      omega
    calc
      _ = ((P q N).coeff (r + 1) * (1 - q ^ (r + 1))) * E q r := by
        rw [show E q (r + 1) = E q r * (1 - q ^ (r + 1)) by
          simp only [E, prod_range_succ]]
        ring
      _ = ((P q N).coeff r * (q ^ r - q ^ N)) * E q r := by
        rw [coefficient_recurrence]
      _ = ((P q N).coeff r * E q r) * q ^ r * (1 - q ^ (N - r)) := by
        rw [← hpow]
        ring
      _ = _ := by
        rw [ih hrN, htri, pow_add, prod_range_succ]
        ring

def coefficient_common_product (N r : ℕ) (hr : r ≤ N) :
    (P q N).coeff r * E q N =
      q ^ (r.choose 2) *
        (∏ i ∈ range r, (1 - q ^ (N - i))) *
        ∏ i ∈ Ico r N, (1 - q ^ (i + 1)) := by
  rw [show E q N = E q r * ∏ i ∈ Ico r N, (1 - q ^ (i + 1)) from
    (prod_range_mul_prod_Ico (fun i => 1 - q ^ (i + 1)) hr).symm]
  rw [← mul_assoc, coefficient_product q N r hr]

def degree_bound (N : ℕ) : (P q N).natDegree ≤ N := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [P_succ]
    apply (Polynomial.natDegree_mul_le).trans
    have hfactor : (1 + Polynomial.C (q ^ N) * X).natDegree ≤ 1 := by
      apply Polynomial.natDegree_add_le_of_degree_le (by simp)
      simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (q ^ N) 1
    omega

end PartitionModFourResearch.FiniteQBinomial

namespace PartitionModFourResearch.UnsignedPentagonal

open Polynomial Finset
open scoped BigOperators

abbrev L := LaurentPolynomial ℤ

private def twice_choose (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

private def pentagonal_exponent (N r : ℕ) :
    (3 : ℤ) * (r.choose 2 : ℤ) +
        (3 * (N.choose 2 : ℤ) + 2 * N) + r * (1 - 3 * N) =
      (pentagonal ((r : ℤ) - N) : ℤ) := by
  have hp := two_mul_natCast_pentagonal ((r : ℤ) - N)
  nlinarith [twice_choose r, twice_choose N]

noncomputable def correction (N r : ℕ) : L :=
  (∏ i ∈ range r, (1 - LaurentPolynomial.T (3 * ((2 * N - i : ℕ) : ℤ)))) *
    ∏ i ∈ Ico r (2 * N), (1 - LaurentPolynomial.T (3 * (i + 1 : ℕ)))

def finite_specialization (N : ℕ) :
    LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) *
      FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N) *
      (FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).eval
        (LaurentPolynomial.T (1 - 3 * (N : ℤ))) =
    ∑ r ∈ range (2 * N + 1),
      LaurentPolynomial.T (pentagonal ((r : ℤ) - N)) * correction N r := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * N + 1) (by
    have := FiniteQBinomial.degree_bound (LaurentPolynomial.T 3 : L) (2 * N)
    omega)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrN : r ≤ 2 * N := by simpa using mem_range.mp hr
  calc
    _ = ((FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).coeff r *
          FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N)) *
        LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) *
        LaurentPolynomial.T (1 - 3 * (N : ℤ)) ^ r := by ring
    _ = _ := by
      rw [FiniteQBinomial.coefficient_common_product
        (LaurentPolynomial.T 3 : L) (2 * N) r hrN]
      simp only [LaurentPolynomial.T_pow]
      simp_rw [show ∀ i : ℕ, ((i : ℤ) * 3) = 3 * (i : ℤ) from fun i => by ring]
      calc
        _ = LaurentPolynomial.T (3 * (r.choose 2 : ℤ)) * correction N r *
            LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) *
            LaurentPolynomial.T (r * (1 - 3 * (N : ℤ))) := by
          dsimp [correction]
          ring
        _ = LaurentPolynomial.T
            (3 * (r.choose 2 : ℤ) + (3 * (N.choose 2 : ℤ) + 2 * N) +
              r * (1 - 3 * (N : ℤ))) * correction N r := by
          simp only [LaurentPolynomial.T_add]
          ring
        _ = _ := by rw [pentagonal_exponent]

noncomputable def A (N : ℕ) : ℤ[X] :=
  (∏ i ∈ range N, (1 + X ^ (3 * i + 2))) *
    ∏ i ∈ range N, (1 + X ^ (3 * i + 1))

private def t_sum (s : Finset ℕ) (f : ℕ → ℤ) :
    (LaurentPolynomial.T (∑ i ∈ s, f i) : L) =
      ∏ i ∈ s, LaurentPolynomial.T (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, LaurentPolynomial.T_add, ih]

private def sum_choose (N : ℕ) : ∑ i ∈ range N, i = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    change N.choose 2 + N = N + N.choose 2
    omega

private def negative_shift (N : ℕ) :
    (LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) : L) =
      ∏ i ∈ range N, LaurentPolynomial.T (3 * ((N : ℤ) - i) - 1) := by
  rw [← t_sum]
  congr 1
  have href :
      (∑ i ∈ range N, ((3 : ℤ) * ((N : ℤ) - i) - 1)) =
        ∑ i ∈ range N, ((3 : ℤ) * i + 2) := by
    calc
      _ = ∑ i ∈ range N, ((3 : ℤ) * (N - 1 - i : ℕ) + 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i < N := mem_range.mp hi
        have he : ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i := by omega
        rw [he]
        ring
      _ = _ := Finset.sum_range_reflect (fun i : ℕ => (3 : ℤ) * i + 2) N
  have hc : (∑ i ∈ range N, (i : ℤ)) = (N.choose 2 : ℤ) := by
    have he := congrArg (fun k : ℕ => (k : ℤ)) (sum_choose N)
    simpa only [Nat.cast_sum] using he
  calc
    _ = ∑ i ∈ range N, ((3 : ℤ) * i + 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        card_range, nsmul_eq_mul, hc]
      ring
    _ = _ := href.symm

def normalized_product (N : ℕ) :
    (LaurentPolynomial.T (3 * (N.choose 2 : ℤ) + 2 * N) : L) *
      (FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).eval
        (LaurentPolynomial.T (1 - 3 * (N : ℤ))) =
      (A N).toLaurent := by
  let K : ℕ → ℤ := fun i => 3 * ((N : ℤ) - i) - 1
  have heval :
      (FiniteQBinomial.P (LaurentPolynomial.T 3 : L) (2 * N)).eval
          (LaurentPolynomial.T (1 - 3 * (N : ℤ))) =
        (∏ i ∈ range N, (1 + LaurentPolynomial.T (-K i))) *
          ∏ i ∈ range N, (1 + LaurentPolynomial.T (3 * (i : ℤ) + 1)) := by
    simp only [FiniteQBinomial.P, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      LaurentPolynomial.T_pow]
    rw [show 2 * N = N + N by omega, Finset.prod_range_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      rw [← LaurentPolynomial.T_add]
      congr 2
      dsimp [K]
      ring
    · apply Finset.prod_congr rfl
      intro i hi
      rw [← LaurentPolynomial.T_add]
      push_cast
      congr 2
      ring
  have hterm (i : ℕ) :
      (LaurentPolynomial.T (K i) : L) * (1 + LaurentPolynomial.T (-K i)) =
        1 + LaurentPolynomial.T (K i) := by
    rw [mul_add, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero]
    ring
  have href :
      (∏ i ∈ range N, (1 + LaurentPolynomial.T (K i) : L)) =
        ∏ i ∈ range N, (1 + LaurentPolynomial.T (3 * (i : ℤ) + 2)) := by
    rw [← Finset.prod_range_reflect
      (fun i : ℕ => (1 + LaurentPolynomial.T (3 * (i : ℤ) + 2) : L)) N]
    apply Finset.prod_congr rfl
    intro i hi
    have hiN : i < N := mem_range.mp hi
    have he : ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i := by omega
    rw [he]
    congr 2
    dsimp [K]
    ring
  rw [heval, negative_shift]
  change (∏ i ∈ range N, LaurentPolynomial.T (K i)) *
    ((∏ i ∈ range N, (1 + LaurentPolynomial.T (-K i))) *
      ∏ i ∈ range N, (1 + LaurentPolynomial.T (3 * (i : ℤ) + 1))) = _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [href]
  simp only [A, map_mul, map_prod, map_add, map_one, map_pow,
    Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

noncomputable def correctionPolynomial (N r : ℕ) : ℤ[X] :=
  (∏ i ∈ range r, (1 - X ^ (3 * (2 * N - i)))) *
    ∏ i ∈ Ico r (2 * N), (1 - X ^ (3 * (i + 1)))

def finite_polynomial_identity (N : ℕ) :
    FiniteQBinomial.E (X ^ 3 : ℤ[X]) (2 * N) * A N =
      ∑ r ∈ range (2 * N + 1),
        X ^ pentagonal ((r : ℤ) - N) * correctionPolynomial N r := by
  apply Polynomial.toLaurent_injective
  have he := finite_specialization N
  have hn := normalized_product N
  rw [mul_right_comm, hn] at he
  rw [mul_comm (A N).toLaurent (FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N))] at he
  have hE : (FiniteQBinomial.E (X ^ 3 : ℤ[X]) (2 * N)).toLaurent =
      FiniteQBinomial.E (LaurentPolynomial.T 3 : L) (2 * N) := by
    simp only [FiniteQBinomial.E, map_prod, map_sub, map_one, map_pow,
      Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one, Nat.cast_ofNat]
  have hB (r : ℕ) : (correctionPolynomial N r).toLaurent = correction N r := by
    simp only [correctionPolynomial, correction, map_prod, map_mul, map_sub,
      map_one, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow,
      mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  simpa only [map_mul, hE, map_sum, map_pow, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one, hB] using he

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModFourResearch.UnsignedPentagonal

open Finset Polynomial
open scoped BigOperators Classical

def product_high_coeff {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℕ)
    (he : ∀ i ∈ s, d < e i) :
    (∏ i ∈ s, (1 - X ^ e i : ℤ[X])).coeff d = if d = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one, eq_comm]
  | @insert a s ha ih =>
    rw [prod_insert ha, sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr (he a (mem_insert_self a s))),
      sub_zero]
    exact ih (fun i hi => he i (mem_insert_of_mem hi))

def pentagonal_bound {k : ℤ} {d : ℕ} (hk : pentagonal k ≤ d) :
    -(d : ℤ) - 1 ≤ k ∧ k ≤ (d : ℤ) + 1 := by
  have h : (pentagonal k : ℤ) ≤ d := by exact_mod_cast hk
  have hp := two_mul_natCast_pentagonal k
  constructor
  · by_contra hl
    have hk' : k ≤ -(d : ℤ) - 2 := by omega
    nlinarith [sq_nonneg (k + 1)]
  · by_contra hr
    have hk' : (d : ℤ) + 2 ≤ k := by omega
    nlinarith [sq_nonneg (k - 1)]

def correction_as_product (N r : ℕ) (hr : r ≤ 2 * N) :
    correctionPolynomial N r =
      ∏ i ∈ range (2 * N),
        (1 - X ^ (if i < r then 3 * (2 * N - i) else 3 * (i + 1)) : ℤ[X]) := by
  rw [← prod_range_mul_prod_Ico
    (fun i => (1 - X ^ (if i < r then 3 * (2 * N - i) else 3 * (i + 1)) : ℤ[X])) hr]
  dsimp [correctionPolynomial]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi)]
  · apply prod_congr rfl
    intro i hi
    rw [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]

def correction_low_coeff {N r d : ℕ} (hN : 2 * d + 3 ≤ N)
    (hr : r ≤ 2 * N) (hp : pentagonal ((r : ℤ) - N) ≤ d)
    {a : ℕ} (ha : a ≤ d) :
    (correctionPolynomial N r).coeff a = if a = 0 then 1 else 0 := by
  have hb := pentagonal_bound hp
  rw [correction_as_product N r hr]
  apply product_high_coeff
  intro i hi
  have hiN : i < 2 * N := mem_range.mp hi
  split_ifs with hir <;> omega

def summand_coeff {N r d : ℕ} (hN : 2 * d + 3 ≤ N) (hr : r ≤ 2 * N) :
    (X ^ pentagonal ((r : ℤ) - N) * correctionPolynomial N r).coeff d =
      if pentagonal ((r : ℤ) - N) = d then 1 else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hp he
  · rw [he, Nat.sub_self, correction_low_coeff hN hr hp (Nat.zero_le d), if_pos rfl]
  · rw [correction_low_coeff hN hr hp (Nat.sub_le _ _)]
    have hn : d - pentagonal ((r : ℤ) - N) ≠ 0 := by omega
    rw [if_neg hn]
  all_goals omega

def finite_unsigned_coeff {N d : ℕ} (hN : 2 * d + 3 ≤ N) :
    (FiniteQBinomial.E (X ^ 3 : ℤ[X]) (2 * N) * A N).coeff d =
      if d ∈ Set.range pentagonal then 1 else 0 := by
  classical
  rw [finite_polynomial_identity, Polynomial.finsetSum_coeff]
  have hs : (∑ r ∈ range (2 * N + 1),
      (X ^ pentagonal ((r : ℤ) - N) * correctionPolynomial N r).coeff d) =
      ∑ r ∈ range (2 * N + 1),
        if pentagonal ((r : ℤ) - N) = d then (1 : ℤ) else 0 := by
    apply sum_congr rfl
    intro r hr
    apply summand_coeff hN
    exact Nat.le_of_lt_succ (mem_range.mp hr)
  rw [hs]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have hb := pentagonal_bound (le_of_eq hk)
    have hr0 : 0 ≤ k + N := by omega
    have hrN : (k + N).toNat ≤ 2 * N := by omega
    have he : ((k + N).toNat : ℤ) - N = k := by omega
    rw [sum_eq_single (k + N).toNat]
    · rw [he, hk, if_pos rfl]
    · intro r hr hne
      have hn : pentagonal ((r : ℤ) - N) ≠ d := by
        intro hp
        have := pentagonal_injective (hp.trans hk.symm)
        omega
      rw [if_neg hn]
    · intro hn
      exact False.elim (hn (mem_range.mpr (by omega)))
  · apply sum_eq_zero
    intro r hr
    rw [if_neg (fun he => hd ⟨(r : ℤ) - N, he⟩)]

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModFourResearch.UnsignedPentagonal

open PowerSeries PowerSeries.WithPiTopology Finset Filter
open scoped BigOperators Topology Polynomial PowerSeries.WithPiTopology Classical

variable (C : Type*) [CommRing C] [TopologicalSpace C] [T2Space C]
    [IsTopologicalRing C] [Nontrivial C]

noncomputable def liftPolynomial : ℤ[X] →+* C⟦X⟧ :=
  (PowerSeries.map (Int.castRingHom C)).comp Polynomial.coeToPowerSeries.ringHom

@[simp] lemma liftPolynomial_X : liftPolynomial C Polynomial.X = X := by
  simp [liftPolynomial, PowerSeries.map_X]

@[simp] lemma coeff_liftPolynomial (p : ℤ[X]) (n : ℕ) :
    (liftPolynomial C p).coeff n = (p.coeff n : C) := by
  simp [liftPolynomial, PowerSeries.coeff_map, Polynomial.coeff_coe]

noncomputable def side (b : ℕ) : C⟦X⟧ :=
  ∏' i : ℕ, (1 + (X : C⟦X⟧) ^ (3 * i + b))

noncomputable def eulerThree : C⟦X⟧ :=
  ∏' i : ℕ, (1 - (X : C⟦X⟧) ^ (3 * (i + 1)))

noncomputable def unsignedProduct : C⟦X⟧ :=
  eulerThree C * (side C 2 * side C 1)

def multipliable_side (b : ℕ) :
    Multipliable (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (3 * i + b))) := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro i hi
  rw [PowerSeries.order_X_pow]
  norm_cast
  omega

def multipliable_eulerThree :
    Multipliable (fun i : ℕ => (1 - (X : C⟦X⟧) ^ (3 * (i + 1)))) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro i hi
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  norm_cast
  omega

def unsigned_product_coeff (d : ℕ) :
    (unsignedProduct C).coeff d = if d ∈ Set.range pentagonal then 1 else 0 := by
  classical
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b, by intro N hN; omega⟩
  have hE := (multipliable_eulerThree C).tendsto_prod_tprod_nat.comp hdouble
  have hA := (multipliable_side C 2).tendsto_prod_tprod_nat.mul
    (multipliable_side C 1).tendsto_prod_tprod_nat
  have hlimit := hE.mul hA
  have heq (N : ℕ) :
      liftPolynomial C (FiniteQBinomial.E (Polynomial.X ^ 3 : ℤ[X]) (2 * N) * A N) =
        (∏ i ∈ range (2 * N), (1 - (X : C⟦X⟧) ^ (3 * (i + 1)))) *
          ((∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 2))) *
            ∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 1))) := by
    simp only [FiniteQBinomial.E, A, map_mul, map_prod, map_sub, map_one,
      map_add, map_pow, liftPolynomial_X, ← pow_mul]
  have hlimit' := hlimit.congr fun N => (heq N).symm
  have hc := ((continuous_coeff C d).tendsto _).comp hlimit'
  have hevent :
      (fun N : ℕ => (liftPolynomial C
        (FiniteQBinomial.E (Polynomial.X ^ 3 : ℤ[X]) (2 * N) * A N)).coeff d)
        =ᶠ[atTop] fun _ => if d ∈ Set.range pentagonal then (1 : C) else 0 := by
    apply eventually_atTop.mpr
    refine ⟨2 * d + 3, ?_⟩
    intro N hN
    dsimp only
    rw [coeff_liftPolynomial, finite_unsigned_coeff hN]
    split_ifs <;> simp
  have hconst := (tendsto_const_nhds : Tendsto
    (fun _ : ℕ => if d ∈ Set.range pentagonal then (1 : C) else 0) atTop
      (nhds (if d ∈ Set.range pentagonal then (1 : C) else 0))).congr' hevent.symm
  exact tendsto_nhds_unique hc hconst

def three_block_product (N : ℕ) :
    (∏ i ∈ range (3 * N), (1 + (X : C⟦X⟧) ^ (i + 1))) =
      ((∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 1))) *
        ∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 2))) *
          ∏ i ∈ range N, (1 + (X : C⟦X⟧) ^ (3 * i + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = (3 * N + 1 + 1) + 1 by omega,
      prod_range_succ, prod_range_succ, prod_range_succ, ih,
      prod_range_succ, prod_range_succ, prod_range_succ]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    ring

def strict_factorization (Q : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (i + 1))) Q) :
    Q = side C 1 * side C 2 * side C 3 := by
  have htriple : Tendsto (fun N : ℕ => 3 * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b, by intro N hN; omega⟩
  have hleft := hQ.tendsto_prod_nat.comp htriple
  have hright := ((multipliable_side C 1).tendsto_prod_tprod_nat.mul
    (multipliable_side C 2).tendsto_prod_tprod_nat).mul
      (multipliable_side C 3).tendsto_prod_tprod_nat
  exact tendsto_nhds_unique hleft (hright.congr fun N => (three_block_product C N).symm)

def continuous_expand_three :
    Continuous (PowerSeries.expand (R := C) 3 (by decide)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (tendsto_iff_coeff_tendsto C _ _ _).mpr
  intro d
  change Tendsto (fun z : C⟦X⟧ => (z.expand 3 (by decide)).coeff d) _
    (nhds ((x.expand 3 (by decide)).coeff d))
  simp only [PowerSeries.coeff_expand]
  split
  · exact (continuous_coeff C _).continuousAt
  · exact tendsto_const_nhds

def side_three_eq_expand (Q : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (i + 1))) Q) :
    side C 3 = Q.expand 3 (by decide) := by
  have he := hQ.map (PowerSeries.expand (R := C) 3 (by decide)).toMonoidHom
    (continuous_expand_three C)
  change HasProd (fun i : ℕ =>
    (PowerSeries.expand (R := C) 3 (by decide)) (1 + (X : C⟦X⟧) ^ (i + 1)))
      ((PowerSeries.expand (R := C) 3 (by decide)) Q) at he
  simp_rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
    Nat.mul_add, Nat.mul_one] at he
  exact he.tprod_eq

def euler_three_eq_expand (E : C⟦X⟧)
    (hE : HasProd (fun i : ℕ => (1 - (X : C⟦X⟧) ^ (i + 1))) E) :
    eulerThree C = E.expand 3 (by decide) := by
  have he := hE.map (PowerSeries.expand (R := C) 3 (by decide)).toMonoidHom
    (continuous_expand_three C)
  change HasProd (fun i : ℕ =>
    (PowerSeries.expand (R := C) 3 (by decide)) (1 - (X : C⟦X⟧) ^ (i + 1)))
      ((PowerSeries.expand (R := C) 3 (by decide)) E) at he
  simp_rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] at he
  exact he.tprod_eq

def unsigned_times_strict_expand (Q : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1 + (X : C⟦X⟧) ^ (i + 1))) Q) :
    unsignedProduct C * Q.expand 3 (by decide) = Q * eulerThree C := by
  rw [← side_three_eq_expand C Q hQ, strict_factorization C Q hQ, unsignedProduct]
  ring

def euler_three_isUnit : IsUnit (eulerThree C) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have he : PowerSeries.constantCoeff (eulerThree C) = 1 := by
    rw [eulerThree, (multipliable_eulerThree C).map_tprod _ (continuous_constantCoeff C)]
    simp
  rw [he]
  exact isUnit_one

end PartitionModFourResearch.UnsignedPentagonal

namespace PartitionModEightResearch.GaussTheta

open Polynomial Finset
open scoped BigOperators
open PartitionModFourResearch

abbrev L := LaurentPolynomial ℤ

private def twice_choose (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ)-1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    nlinarith

def index (N r : ℕ) : ℕ := ((r : ℤ)-N).natAbs^2

private def exponent_identity (N r : ℕ) :
    (2 : ℤ)*(r.choose 2 : ℤ) + (N : ℤ)^2 + r*(1-2*(N : ℤ)) = (index N r : ℤ) := by
  simp only [index,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  nlinarith [twice_choose r]

noncomputable def correction (N r : ℕ) : L :=
  (∏ i ∈ range r, (1-LaurentPolynomial.T (2*((2*N-i : ℕ) : ℤ)))) *
    ∏ i ∈ Ico r (2*N), (1-LaurentPolynomial.T (2*(i+1 : ℕ)))

def finite_specialization (N : ℕ) :
    (-1 : L)^N * LaurentPolynomial.T ((N : ℤ)^2) *
      FiniteQBinomial.E (LaurentPolynomial.T 2 : L) (2*N) *
      (FiniteQBinomial.P (LaurentPolynomial.T 2 : L) (2*N)).eval
        (-LaurentPolynomial.T (1-2*(N : ℤ))) =
    ∑ r ∈ range (2*N+1),
      (-1 : L)^(N+r) * LaurentPolynomial.T (index N r) * correction N r := by
  rw [Polynomial.eval_eq_sum_range' (n := 2*N+1) (by
    have := FiniteQBinomial.degree_bound (LaurentPolynomial.T 2 : L) (2*N)
    omega)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrN : r ≤ 2*N := by simpa using mem_range.mp hr
  have hz : (-LaurentPolynomial.T (1-2*(N : ℤ)) : L)^r =
      (-1)^r * LaurentPolynomial.T (r*(1-2*(N : ℤ))) := by
    rw [show -LaurentPolynomial.T (1-2*(N : ℤ)) =
      (-1 : L)*LaurentPolynomial.T (1-2*(N : ℤ)) by ring,mul_pow,LaurentPolynomial.T_pow]
  rw [hz]
  calc
    _ = ((FiniteQBinomial.P (LaurentPolynomial.T 2 : L) (2*N)).coeff r *
        FiniteQBinomial.E (LaurentPolynomial.T 2 : L) (2*N)) *
        ((-1 : L)^N * (-1)^r) * LaurentPolynomial.T ((N : ℤ)^2) *
        LaurentPolynomial.T (r*(1-2*(N : ℤ))) := by ring
    _ = _ := by
      rw [FiniteQBinomial.coefficient_common_product (LaurentPolynomial.T 2 : L) (2*N) r hrN]
      simp only [LaurentPolynomial.T_pow]
      simp_rw [show ∀ i : ℕ, (i : ℤ)*2 = 2*(i : ℤ) from fun i => by ring]
      calc
        _ = (-1 : L)^(N+r) *
            (LaurentPolynomial.T (2*(r.choose 2 : ℤ)) *
              LaurentPolynomial.T ((N : ℤ)^2) *
              LaurentPolynomial.T (r*(1-2*(N : ℤ)))) * correction N r := by
          dsimp [correction]
          rw [pow_add]
          ring
        _ = _ := by
          rw [←LaurentPolynomial.T_add,←LaurentPolynomial.T_add,exponent_identity]

noncomputable def oddProduct (N : ℕ) : ℤ[X] :=
  ∏ i ∈ range N, (1-X^(2*i+1))

private def shift_product (N : ℕ) :
    (-1 : L)^N * LaurentPolynomial.T ((N : ℤ)^2) =
      ∏ i ∈ range N, -LaurentPolynomial.T (2*((N : ℤ)-i)-1) := by
  have href (M : ℕ) :
      (∏ i ∈ range M, -LaurentPolynomial.T (2*((M : ℤ)-i)-1) : L) =
        ∏ i ∈ range M, -LaurentPolynomial.T (2*(i : ℤ)+1) := by
    rw [←Finset.prod_range_reflect (fun i => (-LaurentPolynomial.T (2*(i : ℤ)+1) : L)) M]
    apply prod_congr rfl
    intro i hi
    have hiM := mem_range.mp hi
    have hi' : ((M-1-i : ℕ) : ℤ) = (M : ℤ)-1-i := by omega
    rw [hi']
    congr 2
    ring
  rw [href]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ,←ih,pow_succ]
    have hs : (((N+1 : ℕ) : ℤ)^2) = (N : ℤ)^2+(2*N+1) := by push_cast;ring
    rw [hs,LaurentPolynomial.T_add]
    ring

def normalized_product (N : ℕ) :
    (-1 : L)^N * LaurentPolynomial.T ((N : ℤ)^2) *
      (FiniteQBinomial.P (LaurentPolynomial.T 2 : L) (2*N)).eval
        (-LaurentPolynomial.T (1-2*(N : ℤ))) =
      ((oddProduct N)^2).toLaurent := by
  let K : ℕ → ℤ := fun i => 2*((N : ℤ)-i)-1
  have heval :
      (FiniteQBinomial.P (LaurentPolynomial.T 2 : L) (2*N)).eval
          (-LaurentPolynomial.T (1-2*(N : ℤ))) =
        (∏ i ∈ range N, (1-LaurentPolynomial.T (-K i))) *
          ∏ i ∈ range N, (1-LaurentPolynomial.T (2*(i : ℤ)+1)) := by
    simp only [FiniteQBinomial.P,Polynomial.eval_prod,Polynomial.eval_add,
      Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      LaurentPolynomial.T_pow,mul_neg,←sub_eq_add_neg]
    rw [show 2*N=N+N by omega,Finset.prod_range_add]
    congr 1
    · apply prod_congr rfl
      intro i hi
      rw [←LaurentPolynomial.T_add]
      congr 2
      dsimp [K]
      ring
    · apply prod_congr rfl
      intro i hi
      rw [←LaurentPolynomial.T_add]
      congr 2
      push_cast
      ring
  have hterm (i : ℕ) :
      (-LaurentPolynomial.T (K i) : L)*(1-LaurentPolynomial.T (-K i)) =
        1-LaurentPolynomial.T (K i) := by
    rw [neg_mul,mul_sub,mul_one,←LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero]
    ring
  have href :
      (∏ i ∈ range N, (1-LaurentPolynomial.T (K i)) : L) =
        ∏ i ∈ range N, (1-LaurentPolynomial.T (2*(i : ℤ)+1)) := by
    rw [←Finset.prod_range_reflect (fun i => (1-LaurentPolynomial.T (2*(i : ℤ)+1) : L)) N]
    apply prod_congr rfl
    intro i hi
    have hiN := mem_range.mp hi
    have hi' : ((N-1-i : ℕ) : ℤ) = (N : ℤ)-1-i := by omega
    rw [hi']
    congr 2
    dsimp [K]
    ring
  rw [heval,shift_product]
  change (∏ i ∈ range N, -LaurentPolynomial.T (K i)) *
    ((∏ i ∈ range N, (1-LaurentPolynomial.T (-K i))) *
      ∏ i ∈ range N, (1-LaurentPolynomial.T (2*(i : ℤ)+1))) = _
  rw [←mul_assoc,←prod_mul_distrib]
  simp_rw [hterm]
  rw [href]
  simp only [oddProduct,map_pow,map_mul,map_prod,map_sub,map_one,Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_two]

noncomputable def correctionPolynomial (N r : ℕ) : ℤ[X] :=
  (∏ i ∈ range r, (1-X^(2*(2*N-i)))) *
    ∏ i ∈ Ico r (2*N), (1-X^(2*(i+1)))

def finite_polynomial_identity (N : ℕ) :
    FiniteQBinomial.E (X^2 : ℤ[X]) (2*N) * (oddProduct N)^2 =
      ∑ r ∈ range (2*N+1),
        (-1 : ℤ[X])^(N+r) * X^(index N r) * correctionPolynomial N r := by
  apply Polynomial.toLaurent_injective
  have he := finite_specialization N
  have hn := normalized_product N
  rw [mul_right_comm,hn] at he
  rw [mul_comm] at he
  have hE : (FiniteQBinomial.E (X^2 : ℤ[X]) (2*N)).toLaurent =
      FiniteQBinomial.E (LaurentPolynomial.T 2 : L) (2*N) := by
    simp only [FiniteQBinomial.E,map_prod,map_sub,map_one,map_pow,
      Polynomial.toLaurent_X,LaurentPolynomial.T_pow,mul_one,Nat.cast_ofNat]
  have hB (r : ℕ) : (correctionPolynomial N r).toLaurent = correction N r := by
    simp only [correctionPolynomial,correction,map_prod,map_mul,map_sub,map_one,map_pow,
      Polynomial.toLaurent_X,LaurentPolynomial.T_pow,mul_one,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_one]
  simpa only [map_mul,map_sum,map_pow,map_neg,map_one,Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow,mul_one,hE,hB] using he

end PartitionModEightResearch.GaussTheta


namespace PartitionModEightResearch.GaussTheta

open Polynomial Finset
open scoped BigOperators Classical
open PartitionModFourResearch

private def high_product {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℕ)
    (he : ∀ i ∈ s, d<e i) :
    (∏ i ∈ s, (1-X^e i : ℤ[X])).coeff d=if d=0 then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one,eq_comm]
  | @insert a s ha ih =>
    rw [prod_insert ha,sub_mul,one_mul,Polynomial.coeff_sub,Polynomial.coeff_X_pow_mul',
      if_neg (not_le.mpr (he a (mem_insert_self a s))),sub_zero]
    exact ih (fun i hi => he i (mem_insert_of_mem hi))

private def index_bound {N r d : ℕ} (h : index N r ≤ d) :
    -(d : ℤ) ≤ (r : ℤ)-N ∧ (r : ℤ)-N ≤ d := by
  have hb : ((r : ℤ)-N).natAbs ≤ d :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h
  have hb' : (((r : ℤ)-N).natAbs : ℤ) ≤ d := by exact_mod_cast hb
  rw [Int.natCast_natAbs] at hb'
  exact abs_le.mp hb'

private def correction_as_product (N r : ℕ) (hr : r ≤ 2*N) :
    correctionPolynomial N r = ∏ i ∈ range (2*N),
      (1-X^(if i<r then 2*(2*N-i) else 2*(i+1)) : ℤ[X]) := by
  rw [←prod_range_mul_prod_Ico
    (fun i => (1-X^(if i<r then 2*(2*N-i) else 2*(i+1)) : ℤ[X])) hr]
  dsimp [correctionPolynomial]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [if_pos (mem_range.mp hi)]
  · apply prod_congr rfl
    intro i hi
    rw [if_neg (not_lt.mpr (mem_Ico.mp hi).1)]

private def correction_coefficient {N r d : ℕ} (hN : 2*d+3 ≤ N)
    (hr : r ≤ 2*N) (hidx : index N r ≤ d) {k : ℕ} (hk : k ≤ d) :
    (correctionPolynomial N r).coeff k=if k=0 then 1 else 0 := by
  have hb := index_bound hidx
  rw [correction_as_product N r hr]
  apply high_product
  intro i hi
  have hiN := mem_range.mp hi
  split_ifs with hir <;> omega

private def shifted_correction_coefficient {N r d : ℕ} (hN : 2*d+3 ≤ N) (hr : r ≤ 2*N) :
    (X^(index N r)*correctionPolynomial N r).coeff d=if index N r=d then 1 else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hidx he
  · rw [he,Nat.sub_self,correction_coefficient hN hr hidx (Nat.zero_le d),if_pos rfl]
  · rw [correction_coefficient hN hr hidx (Nat.sub_le _ _),if_neg (by omega)]
  all_goals omega

def term (d j : ℕ) : ℤ := if j^2=d then (-1)^j else 0

private def sign_index (N r : ℕ) : (-1 : ℤ)^(N+r)=(-1)^((r : ℤ)-N).natAbs := by
  rcases le_total N r with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h,
      show N+r=(r-N)+2*N by omega,pow_add,pow_mul]
    norm_num
  · rw [Int.natAbs_natCast_sub_natCast_of_le h,
      show N+r=(N-r)+2*r by omega,pow_add,pow_mul]
    norm_num

def summand_coefficient {N r d : ℕ} (hN : 2*d+3 ≤ N) (hr : r ≤ 2*N) :
    ((-1 : ℤ[X])^(N+r)*X^(index N r)*correctionPolynomial N r).coeff d=
      term d ((r : ℤ)-N).natAbs := by
  have hC : (-1 : ℤ[X])^(N+r)=Polynomial.C ((-1 : ℤ)^(N+r)) := by simp
  rw [hC,mul_assoc,Polynomial.coeff_C_mul,shifted_correction_coefficient hN hr,sign_index]
  simp only [term,index]
  split_ifs <;> simp_all

def symmetric_sum (N d : ℕ) :
    (∑ r ∈ range (2*N+1), term d ((r : ℤ)-N).natAbs) =
      term d 0 + 2*∑ j ∈ range N, term d (j+1) := by
  rw [show 2*N+1=N+(N+1) by omega,sum_range_add]
  have hneg : (∑ r ∈ range N, term d ((r : ℤ)-N).natAbs)=
      ∑ j ∈ range N, term d (j+1) := by
    rw [←sum_range_reflect (fun j => term d (j+1)) N]
    apply sum_congr rfl
    intro r hr
    have hrN := mem_range.mp hr
    rw [Int.natAbs_natCast_sub_natCast_of_le (by omega : r ≤ N)]
    congr 1
    omega
  have hpos : (∑ r ∈ range (N+1), term d (((N+r : ℕ) : ℤ)-N).natAbs)=
      ∑ r ∈ range (N+1), term d r := by
    apply sum_congr rfl
    intro r hr
    simp
  rw [hneg,hpos,sum_range_succ']
  ring

def positive_sum_stable {N d : ℕ} (hN : d ≤ N) :
    (∑ j ∈ range N, term d (j+1))=∑ j ∈ range d, term d (j+1) := by
  symm
  apply sum_subset (range_mono hN)
  intro j hj hjd
  have hjge : d ≤ j := by simpa using hjd
  have hsq : (j+1)^2 ≠ d := by nlinarith
  simp only [term,if_neg hsq]

def finite_theta_coefficient {N d : ℕ} (hN : 2*d+3 ≤ N) :
    (FiniteQBinomial.E (X^2 : ℤ[X]) (2*N)*(oddProduct N)^2).coeff d=
      (if d=0 then 1 else 0)+2*∑ j ∈ range d, term d (j+1) := by
  rw [finite_polynomial_identity,Polynomial.finsetSum_coeff]
  have hs : (∑ r ∈ range (2*N+1),
      ((-1 : ℤ[X])^(N+r)*X^(index N r)*correctionPolynomial N r).coeff d)=
      ∑ r ∈ range (2*N+1), term d ((r : ℤ)-N).natAbs := by
    apply sum_congr rfl
    intro r hr
    exact summand_coefficient hN (by simpa using mem_range.mp hr)
  rw [hs,symmetric_sum,positive_sum_stable (by omega : d ≤ N)]
  simp [term,eq_comm]

end PartitionModEightResearch.GaussTheta


namespace PartitionModEightResearch.GaussTheta

open scoped BigOperators
open Finset PowerSeries

variable (C : Type*) [CommRing C]

noncomputable def squares : C⟦X⟧ := PowerSeries.mk fun d =>
  ∑ j ∈ range d, if (j+1)^2=d then (-1 : C)^(j+1) else 0


end PartitionModEightResearch.GaussTheta

namespace PartitionModEightResearch.GaussTheta

open PowerSeries PowerSeries.WithPiTopology Finset Filter
open scoped BigOperators Topology Polynomial PowerSeries.WithPiTopology Classical
open PartitionModFourResearch

variable (C : Type*) [CommRing C] [TopologicalSpace C] [T2Space C]
    [IsTopologicalRing C] [Nontrivial C]

noncomputable def liftPolynomial : ℤ[X] →+* C⟦X⟧ :=
  (PowerSeries.map (Int.castRingHom C)).comp Polynomial.coeToPowerSeries.ringHom

@[simp] lemma liftPolynomial_X : liftPolynomial C Polynomial.X=X := by
  simp [liftPolynomial,PowerSeries.map_X]

@[simp] lemma coeff_liftPolynomial (p : ℤ[X]) (n : ℕ) :
    (liftPolynomial C p).coeff n=(p.coeff n : C) := by
  simp [liftPolynomial,PowerSeries.coeff_map,Polynomial.coeff_coe]

noncomputable def oddSeries : C⟦X⟧ := ∏' i : ℕ, (1-(X : C⟦X⟧)^(2*i+1))
noncomputable def evenSeries : C⟦X⟧ := ∏' i : ℕ, (1-(X : C⟦X⟧)^(2*(i+1)))
noncomputable def theta : C⟦X⟧ := evenSeries C*(oddSeries C)^2


def multipliable_odd : Multipliable (fun i : ℕ => (1-(X : C⟦X⟧)^(2*i+1))) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    eventually_atTop.mpr ⟨n+1,?_⟩
  intro i hi
  rw [PowerSeries.order_neg,PowerSeries.order_X_pow]
  norm_cast
  omega

def multipliable_even : Multipliable (fun i : ℕ => (1-(X : C⟦X⟧)^(2*(i+1)))) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    eventually_atTop.mpr ⟨n+1,?_⟩
  intro i hi
  rw [PowerSeries.order_neg,PowerSeries.order_X_pow]
  norm_cast
  omega

def theta_eq_squares : theta C=1+2*squares C := by
  have hdouble : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b,by intro N hN;omega⟩
  have hE := (multipliable_even C).tendsto_prod_tprod_nat.comp hdouble
  have hO := (multipliable_odd C).tendsto_prod_tprod_nat
  have hlimit := hE.mul (hO.pow 2)
  have heq (N : ℕ) :
      liftPolynomial C (FiniteQBinomial.E (Polynomial.X^2 : ℤ[X]) (2*N)*(oddProduct N)^2)=
        (∏ i ∈ range (2*N), (1-(X : C⟦X⟧)^(2*(i+1)))) *
          (∏ i ∈ range N, (1-(X : C⟦X⟧)^(2*i+1)))^2 := by
    simp only [FiniteQBinomial.E,oddProduct,map_mul,map_prod,map_sub,map_one,map_pow,
      liftPolynomial_X,←pow_mul]
  have hlimit' := hlimit.congr fun N => (heq N).symm
  ext d
  have hc := ((continuous_coeff C d).tendsto _).comp hlimit'
  let K : ℤ := (if d=0 then 1 else 0)+2*∑ j ∈ range d, term d (j+1)
  have hevent :
      (fun N : ℕ => (liftPolynomial C
        (FiniteQBinomial.E (Polynomial.X^2 : ℤ[X]) (2*N)*(oddProduct N)^2)).coeff d)
        =ᶠ[atTop] fun _ => (K : C) := by
    apply eventually_atTop.mpr
    refine ⟨2*d+3,?_⟩
    intro N hN
    dsimp only
    rw [coeff_liftPolynomial,finite_theta_coefficient hN]
  have hconst := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (K : C)) atTop
    (nhds (K : C))).congr' hevent.symm
  have hcoeff : (theta C).coeff d=(K : C) := tendsto_nhds_unique hc hconst
  rw [hcoeff]
  simp [K,squares,term,two_mul,PowerSeries.coeff_mk]

def two_blocks (N : ℕ) :
    (∏ i ∈ range (2*N), (1-(X : C⟦X⟧)^(i+1)))=
      (∏ i ∈ range N, (1-(X : C⟦X⟧)^(2*i+1))) *
        ∏ i ∈ range N, (1-(X : C⟦X⟧)^(2*(i+1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega,prod_range_succ,prod_range_succ,ih,
      prod_range_succ,prod_range_succ]
    simp only [Nat.add_assoc,Nat.reduceAdd,Nat.mul_add,Nat.mul_one]
    ring

def euler_factorization (E : C⟦X⟧)
    (hE : HasProd (fun i : ℕ => (1-(X : C⟦X⟧)^(i+1))) E) :
    E=oddSeries C*evenSeries C := by
  have hdouble : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b,by intro N hN;omega⟩
  have hleft := hE.tendsto_prod_nat.comp hdouble
  have hright := (multipliable_odd C).tendsto_prod_tprod_nat.mul
    (multipliable_even C).tendsto_prod_tprod_nat
  exact tendsto_nhds_unique hleft (hright.congr fun N => (two_blocks C N).symm)

def strict_euler (Q E : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1+(X : C⟦X⟧)^(i+1))) Q)
    (hE : HasProd (fun i : ℕ => (1-(X : C⟦X⟧)^(i+1))) E) :
    Q*E=evenSeries C := by
  have hp := hQ.mul hE
  apply hp.unique
  apply (multipliable_even C).hasProd.congr_fun
  intro i
  change (1+(X : C⟦X⟧)^(i+1))*(1-X^(i+1))=1-X^(2*(i+1))
  rw [Nat.mul_comm 2 (i+1),pow_mul]
  ring

def gauss_times_strict (Q E : C⟦X⟧)
    (hQ : HasProd (fun i : ℕ => (1+(X : C⟦X⟧)^(i+1))) Q)
    (hE : HasProd (fun i : ℕ => (1-(X : C⟦X⟧)^(i+1))) E) :
    Q*theta C=E := by
  have he := euler_factorization C E hE
  have hqe := strict_euler C Q E hQ hE
  calc
    _=Q*(oddSeries C*evenSeries C)*oddSeries C := by dsimp [theta];ring
    _=(Q*E)*oddSeries C := by rw [he]
    _=evenSeries C*oddSeries C := by rw [hqe]
    _=E := by rw [he];ring

end PartitionModEightResearch.GaussTheta


namespace PartitionModEightResearch

open PowerSeries

def reduceTwo : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

def four_equal_of_reduce : ∀ a b : ZMod 8, reduceTwo a=reduceTwo b → 4*a=4*b := by
  decide +kernel

def frobenius_two (F : (ZMod 2)⟦X⟧) : F^2=F.expand 2 (by decide) := by
  have he := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (σ := Unit) 2 (by decide) (f := F)
  have hf : frobenius (ZMod 2) 2=RingHom.id (ZMod 2) := Subsingleton.elim _ _
  rw [hf] at he
  simpa only [PowerSeries.expand,MvPowerSeries.map_id,RingHom.id_apply] using he.symm

def scaled_frobenius (F : (ZMod 8)⟦X⟧) : 4*F^2=4*F.expand 2 (by decide) := by
  have he : PowerSeries.map reduceTwo (F^2)=PowerSeries.map reduceTwo (F.expand 2 (by decide)) := by
    rw [map_pow,PowerSeries.map_expand,frobenius_two]
  ext n
  have hc := congrArg (fun G : (ZMod 2)⟦X⟧ => G.coeff n) he
  simp only [PowerSeries.coeff_map] at hc
  have hfour : (4 : (ZMod 8)⟦X⟧)=PowerSeries.C (4 : ZMod 8) := (map_ofNat _ _).symm
  rw [hfour,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
  exact four_equal_of_reduce _ _ hc

def eight_zero : (8 : (ZMod 8)⟦X⟧)=0 := by
  have he := congrArg (PowerSeries.C (R := ZMod 8)) (show (8 : ZMod 8)=0 by decide)
  simpa only [map_ofNat,map_zero] using he

def first_order_inverse (A : (ZMod 8)⟦X⟧) :
    (1+2*A)*(1-2*A+4*A.expand 2 (by decide))=1 := by
  rw [←scaled_frobenius]
  calc
    _=1+8*A^3 := by ring
    _=1 := by rw [eight_zero];simp

def solve_unsigned_product (Q U A : (ZMod 8)⟦X⟧) (hU : U=Q*(1+2*A)) :
    Q=U-2*(U*A)+4*(U*A.expand 2 (by decide)) := by
  calc
    Q=Q*((1+2*A)*(1-2*A+4*A.expand 2 (by decide))) := by rw [first_order_inverse,mul_one]
    _=U*(1-2*A+4*A.expand 2 (by decide)) := by rw [hU];ring
    _=_ := by ring

end PartitionModEightResearch


namespace PartitionModEightResearch

open PowerSeries Finset
open scoped BigOperators Classical

def sum_succ_Icc {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ j ∈ range n,f (j+1))=∑ j ∈ Icc 1 n,f j := by
  apply Finset.sum_bij (fun j _ => j+1)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega,by have := mem_range.mp hj;omega⟩
  · intro i hi j hj h
    omega
  · intro j hj
    obtain ⟨hj0,hjn⟩ := mem_Icc.mp hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  · intro j hj
    rfl

def expanded_square_coefficient {C : Type*} [CommRing C]
    (b : ℕ) (hb : b ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    ((GaussTheta.squares C).expand b hb).coeff k=
      ∑ j ∈ range n,if b*(j+1)^2=k then (-1 : C)^(j+1) else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases hdiv : b ∣ k
  · rw [if_pos hdiv]
    simp only [GaussTheta.squares,PowerSeries.coeff_mk]
    have hbk : b*(k/b)=k := Nat.mul_div_cancel' hdiv
    have hpred (j : ℕ) : b*(j+1)^2=k ↔ (j+1)^2=k/b := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb) (h.trans hbk.symm)
      · intro h
        rw [h]
        exact hbk
    simp_rw [hpred]
    apply Finset.sum_subset (range_mono ((Nat.div_le_self k b).trans hk))
    intro j hj hjk
    have hjge : k/b ≤ j := by simpa using hjk
    have hn : (j+1)^2 ≠ k/b := by
      have hs : j+1 ≤ (j+1)^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    rw [if_neg hn]
  · rw [if_neg hdiv]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by
      intro h
      apply hdiv
      rw [←h]
      exact dvd_mul_right _ _)]

set_option maxHeartbeats 800000 in
def unsigned_square_convolution {C : Type*} [CommRing C] (U : C⟦X⟧)
    (hu : ∀ k : ℕ,U.coeff k=if IsSquare (24*k+1) then 1 else 0)
    (b : ℕ) (hb : b ≠ 0) (n : ℕ) :
    (U*(GaussTheta.squares C).expand b hb).coeff n=
      ∑ j ∈ Icc 1 n,if b*j^2 ≤ n ∧ IsSquare (24*(n-b*j^2)+1) then (-1 : C)^j else 0 := by
  rw [mul_comm U,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm (k : ℕ) (hk : k ∈ range (n+1)) :
      ((GaussTheta.squares C).expand b hb).coeff k*U.coeff (n-k)=
        ∑ j ∈ range n,if b*(j+1)^2=k then (-1 : C)^(j+1)*U.coeff (n-k) else 0 := by
    rw [expanded_square_coefficient b hb (n := n) (k := k)
      (by have := mem_range.mp hk;omega),Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> simp
  calc
    _=∑ k ∈ range (n+1),∑ j ∈ range n,
        if b*(j+1)^2=k then (-1 : C)^(j+1)*U.coeff (n-k) else 0 := sum_congr rfl hterm
    _=∑ j ∈ range n,∑ k ∈ range (n+1),
        if b*(j+1)^2=k then (-1 : C)^(j+1)*U.coeff (n-k) else 0 := Finset.sum_comm
    _=∑ j ∈ range n,if b*(j+1)^2 ≤ n then
        (-1 : C)^(j+1)*U.coeff (n-b*(j+1)^2) else 0 := by
      apply sum_congr rfl
      intro j hj
      by_cases hle : b*(j+1)^2 ≤ n
      · rw [if_pos hle]
        calc
          _=(if b*(j+1)^2=b*(j+1)^2 then
            (-1 : C)^(j+1)*U.coeff (n-b*(j+1)^2) else 0) := by
            apply sum_eq_single (b*(j+1)^2)
            · intro k hk hne
              rw [if_neg (Ne.symm hne)]
            · intro hn
              exact False.elim (hn (mem_range.mpr (by omega)))
          _=_ := if_pos rfl
      · rw [if_neg hle]
        apply sum_eq_zero
        intro k hk
        rw [if_neg (by have := mem_range.mp hk;omega)]
    _=∑ j ∈ range n,if b*(j+1)^2 ≤ n ∧ IsSquare (24*(n-b*(j+1)^2)+1)
        then (-1 : C)^(j+1) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [hu]
      split_ifs <;> simp_all
    _=_ := sum_succ_Icc n (fun j =>
      if b*j^2 ≤ n ∧ IsSquare (24*(n-b*j^2)+1) then (-1 : C)^j else 0)

def convolution_three {C : Type*} [CommRing C] (U : C⟦X⟧)
    (hu : ∀ k : ℕ,U.coeff k=if IsSquare (24*k+1) then 1 else 0) (n : ℕ) :
    (U*(GaussTheta.squares C).expand 3 (by decide)).coeff n=
      ∑ j ∈ PartitionModFourResearch.quadraticIndices n,(-1 : C)^j := by
  rw [unsigned_square_convolution U hu 3 (by decide) n,←Finset.sum_filter]
  rfl

def four_neg_power (j : ℕ) : (4 : ZMod 8)*(-1)^j=4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc,ih]
    decide +kernel

def convolution_six (U : (ZMod 8)⟦X⟧)
    (hu : ∀ k : ℕ,U.coeff k=if IsSquare (24*k+1) then 1 else 0) (n : ℕ) :
    4*(U*(GaussTheta.squares (ZMod 8)).expand 6 (by decide)).coeff n=
      4*((gaussianIndices n).card : ZMod 8) := by
  rw [unsigned_square_convolution U hu 6 (by decide) n,←Finset.sum_filter]
  change 4*(∑ j ∈ gaussianIndices n,(-1 : ZMod 8)^j)=_
  rw [Finset.mul_sum]
  simp only [four_neg_power,Finset.sum_const,nsmul_eq_mul]
  ring

end PartitionModEightResearch


namespace PartitionModEightResearch

open PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open PartitionModFourResearch

variable [TopologicalSpace (ZMod 8)] [T2Space (ZMod 8)] [IsTopologicalRing (ZMod 8)]

def unsigned_mod_eight (Q E : (ZMod 8)⟦X⟧)
    (hQ : HasProd (fun i : ℕ => 1+(X : (ZMod 8)⟦X⟧)^(i+1)) Q)
    (hE : HasProd (fun i : ℕ => 1-(X : (ZMod 8)⟦X⟧)^(i+1)) E) :
    UnsignedPentagonal.unsignedProduct (ZMod 8)=
      Q*(1+2*(GaussTheta.squares (ZMod 8)).expand 3 (by decide)) := by
  haveI : Fact (1<(8 : ℕ)) := ⟨by decide⟩
  have hcc : Q.constantCoeff=1 := by
    rw [←hQ.tprod_eq,hQ.multipliable.map_tprod _ (continuous_constantCoeff (ZMod 8))]
    simp
  have hQunit : IsUnit Q := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hcc]
    exact isUnit_one
  have hQ3unit : IsUnit (Q.expand 3 (by decide)) := hQunit.map
    (PowerSeries.expand (R := ZMod 8) 3 (by decide)).toMonoidHom
  have hgauss := GaussTheta.gauss_times_strict (ZMod 8) Q E hQ hE
  have hE3 : E.expand 3 (by decide)=Q.expand 3 (by decide)*
      (1+2*(GaussTheta.squares (ZMod 8)).expand 3 (by decide)) := by
    rw [←hgauss]
    simp only [map_mul,GaussTheta.theta_eq_squares,map_add,map_one,map_ofNat]
  have he := UnsignedPentagonal.unsigned_times_strict_expand (ZMod 8) Q hQ
  rw [UnsignedPentagonal.euler_three_eq_expand (ZMod 8) E hE,hE3] at he
  apply hQ3unit.mul_right_cancel
  calc
    _=Q*(Q.expand 3 (by decide)*(1+2*(GaussTheta.squares (ZMod 8)).expand 3 (by decide))) := he
    _=_ := by ring

end PartitionModEightResearch


namespace PartitionModEightResearch

open PowerSeries
open scoped BigOperators

def coefficient_nat_mul {C : Type*} [CommSemiring C] (c n : ℕ) (F : C⟦X⟧) :
    ((c : C⟦X⟧)*F).coeff n=(c : C)*F.coeff n := by
  have he : (c : C⟦X⟧)=PowerSeries.C (c : C) := (map_natCast (PowerSeries.C (R := C)) c).symm
  rw [he,PowerSeries.coeff_C_mul]

def nonpentagonal_coefficient (Q U : (ZMod 8)⟦X⟧) (n : ℕ)
    (hU : U=Q*(1+2*(GaussTheta.squares (ZMod 8)).expand 3 (by decide)))
    (hu : ∀ k : ℕ,U.coeff k=if IsSquare (24*k+1) then 1 else 0)
    (hUn : U.coeff n=0) :
    Q.coeff n=-2*(∑ j ∈ PartitionModFourResearch.quadraticIndices n,(-1 : ZMod 8)^j)+
      4*((gaussianIndices n).card : ZMod 8) := by
  have he := solve_unsigned_product Q U ((GaussTheta.squares (ZMod 8)).expand 3 (by decide)) hU
  have hc := congrArg (fun F : (ZMod 8)⟦X⟧ => F.coeff n) he
  have hexp : ((GaussTheta.squares (ZMod 8)).expand 3 (by decide)).expand 2 (by decide)=
      (GaussTheta.squares (ZMod 8)).expand 6 (by decide) :=
    (PowerSeries.expand_mul 2 (by decide) 3 (by decide) (GaussTheta.squares (ZMod 8))).symm
  simp only [map_add,map_sub,hUn,hexp] at hc
  have htwo : (2 : (ZMod 8)⟦X⟧)=PowerSeries.C (2 : ZMod 8) := (map_ofNat _ _).symm
  have hfour : (4 : (ZMod 8)⟦X⟧)=PowerSeries.C (4 : ZMod 8) := (map_ofNat _ _).symm
  rw [htwo,hfour,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul] at hc
  rw [convolution_three U hu n,convolution_six U hu n] at hc
  calc
    _=0-2*(∑ j ∈ PartitionModFourResearch.quadraticIndices n,(-1 : ZMod 8)^j)+
        4*((gaussianIndices n).card : ZMod 8) := hc
    _=_ := by ring

end PartitionModEightResearch


open PowerSeries
open scoped BigOperators Topology PowerSeries.WithPiTopology

theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  intro n hq
  haveI : Fact (1<(8 : ℕ)) := ⟨by decide⟩
  letI : TopologicalSpace (ZMod 8) := ⊥
  letI : DiscreteTopology (ZMod 8) := ⟨rfl⟩
  let N := 24*n+1
  have hN0 : N ≠ 0 := by dsimp [N];omega
  have heven : Even (OMA.S_oeis_a386703.q n) := Nat.even_iff.mpr (by omega)
  have hns : ¬IsSquare N := (OMA.R_oeis_a386703_R1.even_q_iff_nonsquare n).mp heven
  let Q : (ZMod 8)⟦X⟧ := PowerSeries.mk fun k => (OMA.S_oeis_a386703.q k : ZMod 8)
  let E : (ZMod 8)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 8)
  let U := PartitionModFourResearch.UnsignedPentagonal.unsignedProduct (ZMod 8)
  have hQ : HasProd (fun i : ℕ => 1+(PowerSeries.X : (ZMod 8)⟦X⟧)^(i+1)) Q := by
    have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted (ZMod 8) (m := 2) (by decide)
    simp_rw [Nat.Partition.countRestricted_two] at hp
    have hfactor (i : ℕ) :
        (∑ j ∈ Finset.range 2,(PowerSeries.X : (ZMod 8)⟦X⟧)^((i+1)*j))=1+PowerSeries.X^(i+1) := by
      rw [Finset.sum_range_succ,Finset.sum_range_one]
      simp
    simp_rw [hfactor] at hp
    exact hp
  have hE : HasProd (fun i : ℕ => 1-(PowerSeries.X : (ZMod 8)⟦X⟧)^(i+1)) E :=
    PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 8)
  have hU : U=Q*(1+2*(PartitionModEightResearch.GaussTheta.squares (ZMod 8)).expand 3 (by decide)) :=
    PartitionModEightResearch.unsigned_mod_eight Q E hQ hE
  have hu (k : ℕ) : U.coeff k=if IsSquare (24*k+1) then 1 else 0 := by
    simpa only [U,OMA.R_oeis_a386703_R1.pentagonal_iff_square k] using
      PartitionModFourResearch.UnsignedPentagonal.unsigned_product_coeff (ZMod 8) k
  have hUn : U.coeff n=0 := by rw [hu,if_neg hns]
  have hcoef := PartitionModEightResearch.nonpentagonal_coefficient Q U n hU hu hUn
  have hqn : Q.coeff n=4 := by
    simpa only [Q,PowerSeries.coeff_mk,Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff' (OMA.S_oeis_a386703.q n) 4 8).mpr (by simpa using hq)
  have hmodel : -PartitionModEightResearch.minusTwoWeight N+
      PartitionModEightResearch.gaussianWeight N+PartitionModEightResearch.gaussianTwistWeight N=4 := by
    calc
      _=-PartitionModEightResearch.minusTwoWeight N+
          (PartitionModEightResearch.gaussianWeight N+PartitionModEightResearch.gaussianTwistWeight N) := by ring
      _=-2*(∑ j ∈ PartitionModFourResearch.quadraticIndices n,(-1 : ZMod 8)^j)+
          4*((PartitionModEightResearch.gaussianIndices n).card : ZMod 8) := by
        rw [PartitionModEightResearch.minusTwo_weighted_representations n hns,
          PartitionModEightResearch.gaussian_weighted_representations n hns]
        ring
      _=Q.coeff n := hcoef.symm
      _=4 := hqn
  have hlocal (p : ℕ) (hp : p ∈ N.primeFactors) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hprime,?_,?_⟩
    · rintro rfl
      dsimp [N] at hd
      omega
    · rintro rfl
      dsimp [N] at hd
      omega
  change PartitionModEightResearch.AdicModel.Shape N
  apply PartitionModEightResearch.AdicModel.shape_of_models
    PartitionModEightResearch.gaussianWeight_multiplicative
    PartitionModEightResearch.minusTwoWeight_multiplicative
    PartitionModEightResearch.gaussianTwistWeight_multiplicative hN0
    (fun p hp => PartitionModEightResearch.gaussian_local_rule (hlocal p hp).1
      (hlocal p hp).2.1 (hlocal p hp).2.2 (N.factorization p))
    (fun p hp => PartitionModEightResearch.minusTwo_local_rule (hlocal p hp).1
      (hlocal p hp).2.1 (N.factorization p))
    (fun p hp => PartitionModEightResearch.gaussianTwist_local_rule (hlocal p hp).1
      (hlocal p hp).2.1 (hlocal p hp).2.2 (N.factorization p)) hmodel hns
  intro l s hs
  exact OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H3_R1.square_residue hs
