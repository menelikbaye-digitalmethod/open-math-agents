import OMAReductions.R_OeisA262813_conjecture_2_R2
import Mathlib

/-!
The divisor sum counts elements of norm `8 * m + 1` in `ℤ[√-2]` up to units.
Completing the square converts these norm representations into representations by a square
and a triangular number, with separate corrections on the two axes.
-/

namespace OMA.OeisA262813Norm

open Finset
open scoped Classical

-- The Euclidean division and associates lemmas are from oeis-a386703.R1.H3.R1.H2.R1.H3.R1.H1.
abbrev R := Zsqrtd (-2)

theorem norm_formula (z : R) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [Zsqrtd.norm, pow_two]
  ring

def roundQuot (a n : ℤ) : ℤ := (2 * a + n) / (2 * n)

theorem roundQuot_bounds (a : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2 * (a - n * roundQuot a n) ∧ 2 * (a - n * roundQuot a n) ≤ n := by
  have hmod := Int.emod_nonneg (2 * a + n) (by omega : 2 * n ≠ 0)
  have hlt := Int.emod_lt_of_pos (2 * a + n) (by omega : 0 < 2 * n)
  have heq := Int.mul_ediv_add_emod (2 * a + n) (2 * n)
  dsimp [roundQuot]
  constructor <;> nlinarith

def quotient (x y : R) : R :=
  ⟨roundQuot (x * star y).re y.norm, roundQuot (x * star y).im y.norm⟩

def remainder (x y : R) : R := x - y * quotient x y

theorem norm_remainder_lt (x : R) {y : R} (hy : y ≠ 0) :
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

theorem natAbs_norm_remainder_lt (x : R) {y : R} (hy : y ≠ 0) :
    (remainder x y).norm.natAbs < y.norm.natAbs := by
  exact Int.natAbs_lt_natAbs_of_nonneg_of_lt
    (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) _) (norm_remainder_lt x hy)

local instance : EuclideanDomain R where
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

theorem unit_values (u : Rˣ) : (u : R) = 1 ∨ (u : R) = -1 := by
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

open UniqueFactorizationMonoid

abbrev A := Associates R

theorem associated_cases {x y : R} (h : Associated x y) : x = y ∨ x = -y := by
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

def aConj : A → A := Quotient.map star (by
  intro x y h
  rcases associated_cases h with h | h
  · rw [h]
  · rw [h, star_neg]
    exact (Associated.refl (star y)).neg_left)

@[simp] lemma aConj_mk (z : R) : aConj (Associates.mk z) = Associates.mk (star z) := rfl
@[simp] lemma aNorm_conj (x : A) : aNorm (aConj x) = aNorm x := by
  induction x using Quotient.inductionOn with
  | _ z => simp [Zsqrtd.norm_conj]

theorem mul_conj (x : A) : x * aConj x = aNat (aNorm x) := by
  induction x using Quotient.inductionOn with
  | _ z =>
    change Associates.mk (z * star z) = Associates.mk ((z.norm.natAbs : ℕ) : R)
    rw [← Zsqrtd.norm_eq_mul_conj]
    have hz : ((z.norm.natAbs : ℕ) : ℤ) = z.norm := by
      rw [Int.natCast_natAbs, abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : R)) hz.symm

theorem aNorm_one_iff (a : A) : aNorm a = 1 ↔ a = 1 := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  rw [aNorm_mk, Zsqrtd.norm_eq_one_iff, Associates.mk_eq_one]

theorem norm_natAbs_eq (z : R) : z.norm.natAbs = z.re.natAbs ^ 2 + 2 * z.im.natAbs ^ 2 := by
  rw [← Int.natCast_inj]
  push_cast
  rw [abs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z), norm_formula]
  simp [sq_abs]

theorem norm_eq_nat {z : R} {n : ℕ} (h : z.norm.natAbs = n) : z.norm = (n : ℤ) := by
  rw [← h, Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-2 : ℤ) ≤ 0) z)]

abbrev Fiber (n : ℕ) := {a : A // aNorm a = n}

theorem fiber_dvd {n : ℕ} (a : Fiber n) : a.val ∣ aNat n := by
  refine ⟨aConj a.val, ?_⟩
  rw [mul_conj, a.property]

theorem aNat_ne_zero {n : ℕ} (hn : n ≠ 0) : aNat n ≠ 0 := by
  simp [hn]

-- The coprime product of norm fibers uses the divisor decomposition from
-- oeis-a386703.R1.H3.R1.H2.R1.H3.R1.H1.
theorem relPrime_of_norm {a b : A} (h : (aNorm a).Coprime (aNorm b)) : IsRelPrime a b := by
  intro d hda hdb
  have hd : aNorm d = 1 := Nat.eq_one_of_dvd_coprimes h (map_dvd aNorm hda) (map_dvd aNorm hdb)
  rw [(aNorm_one_iff d).mp hd]
  exact isUnit_one

theorem norms_of_factors {m n a b : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) (ha : a ∣ m ^ 2) (hb : b ∣ n ^ 2)
    (he : a * b = m * n) : a = m ∧ b = n := by
  have han : a.Coprime n := (hc.pow_left 2).of_dvd_left ha
  have hbm : b.Coprime m := (hc.symm.pow_left 2).of_dvd_left hb
  have ham : a ∣ m := han.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_right a b)
  have hbn : b ∣ n := hbm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left b a)
  obtain ⟨x, hx⟩ := ham
  obtain ⟨y, hy⟩ := hbn
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx; exact hm hx
  have hb0 : b ≠ 0 := by rintro rfl; simp at hy; exact hn hy
  have hfact : (a * b) * 1 = (a * b) * (x * y) := by
    simpa only [hx, hy, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, mul_one] using he
  have hxy : x * y = 1 := (Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (mul_ne_zero ha0 hb0)) hfact).symm
  have hx1 : x = 1 := Nat.dvd_one.mp ⟨y, hxy.symm⟩
  have hy1 : y = 1 := Nat.dvd_one.mp ⟨x, by simpa only [mul_comm] using hxy.symm⟩
  constructor <;> simp_all

noncomputable def coprimeFiberEquiv {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) :
    Fiber m × Fiber n ≃ Fiber (m * n) := by
  refine Equiv.ofBijective
    (fun z => ⟨z.1.val * z.2.val, by rw [map_mul, z.1.property, z.2.property]⟩) ⟨?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    have he' : a.val * b.val = a'.val * b'.val := congrArg Subtype.val he
    have cross (x : Fiber m) (y : Fiber n) : IsRelPrime x.val y.val := by
      apply relPrime_of_norm
      simpa only [x.property, y.property] using hc
    have haa' : a.val ∣ a'.val := (cross a b').dvd_of_dvd_mul_right
      (by rw [← he']; exact dvd_mul_right _ _)
    have ha'a : a'.val ∣ a.val := (cross a' b).dvd_of_dvd_mul_right
      (by rw [he']; exact dvd_mul_right _ _)
    have haeq : a.val = a'.val := associated_iff_eq.mp (associated_of_dvd_dvd haa' ha'a)
    have ha0 : a.val ≠ 0 := ne_zero_of_dvd_ne_zero (aNat_ne_zero hm) (fiber_dvd a)
    have hbeq : b.val = b'.val := mul_left_cancel₀ ha0 (by simpa only [← haeq] using he')
    exact Prod.ext (Subtype.ext haeq) (Subtype.ext hbeq)
  · intro z
    have hz : z.val ∣ aNat m * aNat n := by rw [← map_mul]; exact fiber_dvd z
    obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hz
    have han : aNorm a ∣ m ^ 2 := by simpa only [aNorm_nat] using map_dvd aNorm ha
    have hbn : aNorm b ∣ n ^ 2 := by simpa only [aNorm_nat] using map_dvd aNorm hb
    have he : aNorm a * aNorm b = m * n := by rw [← map_mul, ← hab, z.property]
    obtain ⟨ham,hbn'⟩ := norms_of_factors hm hn hc han hbn he
    exact ⟨(⟨a,ham⟩,⟨b,hbn'⟩), Subtype.ext hab.symm⟩

theorem cardFiber_one : Nat.card (Fiber 1) = 1 := by
  let : Unique (Fiber 1) :=
    { default := ⟨1, map_one _⟩
      uniq := fun x => Subtype.ext ((aNorm_one_iff x.val).mp x.property) }
  exact Nat.card_unique

theorem prime_of_prime_norm {p : ℕ} (hp : p.Prime) {a : A} (ha : aNorm a = p) :
    Prime a := by
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro h
    have he := congrArg aNorm h.eq_one
    rw [ha, map_one] at he
    exact hp.ne_one he
  · intro b c he
    have hbc : aNorm b * aNorm c = p := by rw [← map_mul, ← he, ha]
    have hb : aNorm b ∣ p := ⟨aNorm c, hbc.symm⟩
    rcases hp.eq_one_or_self_of_dvd (aNorm b) hb with hb | hb
    · exact Or.inl (by rw [(aNorm_one_iff b).mp hb]; exact isUnit_one)
    · have hc : aNorm c = 1 := Nat.eq_of_mul_eq_mul_left hp.pos
        (by simpa only [hb, mul_one] using hbc)
      exact Or.inr (by rw [(aNorm_one_iff c).mp hc]; exact isUnit_one)

theorem factors_prime_square {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 1) (hb : b ≠ 1)
    (he : a * b = p ^ 2) : a = p := by
  obtain ⟨i,hi,hai⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p ^ 2 from ⟨b,he.symm⟩)
  have hi1 : i = 1 := by
    interval_cases i
    · simp only [pow_zero] at hai
      exact False.elim (ha hai)
    · rfl
    · have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        (by simpa only [hai, mul_one] using he)
      exact False.elim (hb hb1)
  simpa only [hi1, pow_one] using hai

theorem norm_prime_of_not_prime {p : ℕ} (hp : p.Prime) (h : ¬ Prime (aNat p)) :
    ∃ a : A, aNorm a = p := by
  have hnu : ¬ IsUnit (aNat p) := by
    intro h
    have he := congrArg aNorm h.eq_one
    rw [aNorm_nat, map_one] at he
    nlinarith [hp.two_le]
  rcases irreducible_or_factor hnu with hirr | ⟨a,b,hau,hbu,hab⟩
  · exact False.elim (h (irreducible_iff_prime.mp hirr))
  · have ha1 : aNorm a ≠ 1 := fun h => hau (by rw [(aNorm_one_iff a).mp h]; exact isUnit_one)
    have hb1 : aNorm b ≠ 1 := fun h => hbu (by rw [(aNorm_one_iff b).mp h]; exact isUnit_one)
    have he : aNorm a * aNorm b = p ^ 2 := by rw [← map_mul, ← hab, aNorm_nat]
    exact ⟨a, factors_prime_square hp ha1 hb1 he⟩

theorem prime_not_int_square {p : ℕ} (hp : p.Prime) {a : ℤ} : (p : ℤ) ≠ a ^ 2 := by
  intro h
  apply (Nat.prime_iff.mp hp).not_isSquare
  exact Int.isSquare_natCast_iff.mp ⟨a, by simpa [pow_two] using h⟩

theorem conjugates_distinct {p : ℕ} (hp : p.Prime) (ho : Odd p) {a : A} (ha : aNorm a = p) :
    aConj a ≠ a := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  have hn := norm_eq_nat (aNorm_mk z ▸ ha)
  rw [norm_formula] at hn
  intro hc
  change Associates.mk (star z) = Associates.mk z at hc
  rcases associated_cases (Associates.mk_eq_mk_iff_associated.mp hc) with h | h
  · have hi : z.im = 0 := by
      have hh := congrArg Zsqrtd.im h
      simp only [Zsqrtd.im_star] at hh
      omega
    exact prime_not_int_square hp (by simpa [hi] using hn.symm)
  · have hr : z.re = 0 := by
      have hh := congrArg Zsqrtd.re h
      simp only [Zsqrtd.re_star, Zsqrtd.re_neg] at hh
      omega
    obtain ⟨k, hk⟩ := ho
    have hk' : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    rw [hr] at hn
    omega

theorem not_prime_of_square {p : ℕ} (hp : p.Prime) (hs : IsSquare (-2 : ZMod p)) :
    ¬ Prime (aNat p) := by
  rintro h
  have hpR : Prime (p : R) := Associates.prime_mk.mp h
  obtain ⟨a, ha⟩ := hs
  let k := a.val
  have : NeZero p := ⟨hp.ne_zero⟩
  have hk : (k : ZMod p) ^ 2 + 2 = 0 := by
    rw [ZMod.natCast_zmod_val a, pow_two, ← ha]
    ring
  have hd : p ∣ k ^ 2 + 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hk)
  let x : R := ⟨(k : ℤ), 1⟩
  have hprod : x * star x = ((k ^ 2 + 2 : ℕ) : R) := by
    ext <;> simp [x, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_two]
  have hdR : (p : R) ∣ x * star x := by
    obtain ⟨t, ht⟩ := hd
    exact ⟨(t : R), by rw [hprod, ht, Nat.cast_mul]⟩
  have impossible (z : R) (hz : z.im.natAbs = 1) : ¬ (p : R) ∣ z := by
    rintro ⟨t, ht⟩
    have him : z.im = (p : ℤ) * t.im := by simpa using congrArg Zsqrtd.im ht
    have hdiv : (p : ℤ) ∣ z.im := ⟨t.im, him⟩
    exact hp.not_dvd_one (by simpa [hz] using Int.natAbs_dvd_natAbs.mpr hdiv)
  rcases hpR.dvd_or_dvd hdR with hx | hx
  · exact impossible x rfl hx
  · exact impossible (star x) rfl hx

theorem chi_of_odd_norm (a b : ZMod 8) :
    (a ^ 2 + 2 * b ^ 2).val % 2 = 1 → ZMod.χ₈' (a ^ 2 + 2 * b ^ 2) = 1 := by
  revert a b
  decide +kernel

theorem chi_one_of_norm {p : ℕ} (ho : Odd p) {a : A} (ha : aNorm a = p) :
    ZMod.χ₈' (p : ZMod 8) = 1 := by
  obtain ⟨z, rfl⟩ := Associates.mk_surjective a
  have hn := norm_eq_nat (aNorm_mk z ▸ ha)
  rw [norm_formula] at hn
  have hcast : ((z.re : ZMod 8) ^ 2 + 2 * (z.im : ZMod 8) ^ 2) = (p : ZMod 8) := by
    simpa using congrArg (fun t : ℤ => (t : ZMod 8)) hn
  have h := chi_of_odd_norm (z.re : ZMod 8) (z.im : ZMod 8)
  rw [hcast, ZMod.val_natCast] at h
  have := Nat.odd_iff.mp ho
  exact h (by omega)

-- Divisors of the two distinct prime factors are indexed by their exponents.
-- The prime-power enumeration uses oeis-a386703.R1.H3.R1.H2.R1.H3.R1.H1.
noncomputable local instance : StrongNormalizationMonoid A :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

theorem factorization_of_prime {a : A} (ha : Prime a) : factorization a = Finsupp.single a 1 := by
  have hn (x : A) : normalize x = x :=
    (associated_iff_eq.mp (associated_normalize x)).symm
  ext x
  simp [factorization, normalizedFactors_irreducible ha.irreducible, hn]

noncomputable def splitFiberEquiv {p e : ℕ} (hp : p.Prime) {a b : A}
    (ha : Prime a) (hb : Prime b) (hne : a ≠ b)
    (han : aNorm a = p) (hbn : aNorm b = p) (hab : aNat p = a * b) :
    Fin (e + 1) ≃ Fiber (p ^ e) := by
  refine Equiv.ofBijective
    (fun j => ⟨a ^ j.val * b ^ (e - j.val), ?_⟩) ⟨?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, han, hbn, ← pow_add, Nat.add_sub_of_le (by omega)]
  · intro j k h
    apply Fin.ext
    have he : a ^ j.val * b ^ (e-j.val) = a ^ k.val * b ^ (e-k.val) := congrArg Subtype.val h
    have hf := congrArg (fun x : A => factorization x a) he
    simpa only [factorization_mul (pow_ne_zero _ ha.ne_zero) (pow_ne_zero _ hb.ne_zero),
      factorization_pow, factorization_of_prime ha, factorization_of_prime hb,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, nsmul_eq_mul, Nat.cast_id, mul_one, mul_zero, add_zero] using hf
  · intro z
    have hz : z.val ∣ a ^ e * b ^ e := by
      have hd := fiber_dvd z
      rwa [map_pow, hab, mul_pow] at hd
    obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hz
    obtain ⟨j,hj,huj⟩ := (dvd_prime_pow ha e).mp hu
    obtain ⟨k,_,hvk⟩ := (dvd_prime_pow hb e).mp hv
    have hu' : u = a ^ j := associated_iff_eq.mp huj
    have hv' : v = b ^ k := associated_iff_eq.mp hvk
    have he : p ^ (j + k) = p ^ e := by
      calc
        p ^ (j + k) = aNorm (a ^ j * b ^ k) := by rw [map_mul, map_pow, map_pow, han, hbn, pow_add]
        _ = p ^ e := by rw [← hu', ← hv', ← huv, z.property]
    have hsum : j + k = e := Nat.pow_right_injective hp.two_le he
    refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
    change a ^ j * b ^ (e - j) = z.val
    rw [show e - j = k by omega, ← hu', ← hv', ← huv]

theorem inert_fiber {p e : ℕ} (hp : p.Prime) (hi : Prime (aNat p)) (z : Fiber (p ^ e)) :
    ∃ j : ℕ, e = 2 * j ∧ z.val = aNat p ^ j := by
  have hd := fiber_dvd z
  rw [map_pow] at hd
  obtain ⟨j, _, he⟩ := (dvd_prime_pow hi e).mp hd
  have hz : z.val = aNat p ^ j := associated_iff_eq.mp he
  have hn : p ^ e = p ^ (2 * j) := by rw [← z.property, hz, map_pow, aNorm_nat, ← pow_mul]
  exact ⟨j, Nat.pow_right_injective hp.two_le hn, hz⟩

theorem inert_card {p e : ℕ} (hp : p.Prime) (hi : Prime (aNat p)) :
    Nat.card (Fiber (p ^ e)) = if Even e then 1 else 0 := by
  by_cases h : Even e
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := h
    have he : e = 2 * k := by omega
    let z : Fiber (p ^ e) := ⟨aNat p ^ k, by rw [map_pow, aNorm_nat, ← pow_mul, ← he]⟩
    have hz (a : Fiber (p ^ e)) : a = z := by
      obtain ⟨j, hj, haj⟩ := inert_fiber hp hi a
      have hjk : j = k := by omega
      exact Subtype.ext (by simpa only [hjk] using haj)
    let : Unique (Fiber (p ^ e)) := { default := z, uniq := hz }
    exact Nat.card_unique
  · rw [if_neg h]
    have : IsEmpty (Fiber (p ^ e)) := ⟨fun z => by
      obtain ⟨j, hj, _⟩ := inert_fiber hp hi z
      exact h ⟨j, by omega⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty _›)

theorem prime_pow_count {p e : ℕ} (hp : p.Prime) (ho : Odd p) :
    (Nat.card (Fiber (p ^ e)) : ℤ) =
      ∑ d ∈ (p ^ e).divisors, ZMod.χ₈' (d : ZMod 8) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by intro h; subst p; exact (by decide : ¬ Odd (2 : ℕ)) ho
  have hodd := Nat.odd_iff.mp ho
  simp only [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk,
    Nat.cast_pow, map_pow]
  by_cases h : p % 8 = 1 ∨ p % 8 = 3
  · have hc : ZMod.χ₈' (p : ZMod 8) = 1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega), if_pos h]
    have hs := (ZMod.exists_sq_eq_neg_two_iff hne).mpr h
    obtain ⟨a, ha⟩ := norm_prime_of_not_prime hp (not_prime_of_square hp hs)
    have hca : aNorm (aConj a) = p := by simpa using ha
    have hab : aNat p = a * aConj a := by rw [mul_conj, ha]
    let E := splitFiberEquiv (e := e) hp (prime_of_prime_norm hp ha)
      (prime_of_prime_norm hp hca) (conjugates_distinct hp ho ha).symm ha hca hab
    rw [← Nat.card_congr E]
    simp [hc]
  · have hc : ZMod.χ₈' (p : ZMod 8) = -1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega), if_neg h]
    have hi : Prime (aNat p) := by
      by_contra hn
      obtain ⟨a, ha⟩ := norm_prime_of_not_prime hp hn
      have hh := chi_one_of_norm ho ha
      rw [hc] at hh
      norm_num at hh
    rw [inert_card hp hi, hc, ← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
    by_cases he : Even e <;> simp [Nat.even_add_one, he]

private def chi : ArithmeticFunction ℤ :=
  ⟨fun n => ZMod.χ₈' (n : ZMod 8), by decide⟩

private theorem chi_multiplicative : chi.IsMultiplicative := by
  constructor
  · change ZMod.χ₈' (1 : ZMod 8) = 1
    exact map_one _
  · intro m n _
    change ZMod.χ₈' ((m * n : ℕ) : ZMod 8) =
      ZMod.χ₈' (m : ZMod 8) * ZMod.χ₈' (n : ZMod 8)
    rw [Nat.cast_mul, map_mul]

theorem norm_count (n : ℕ) (hn : Odd n) :
    (Nat.card (Fiber n) : ℤ) = ∑ d ∈ n.divisors, ZMod.χ₈' (d : ZMod 8) := by
  let f : ArithmeticFunction ℤ := ArithmeticFunction.zeta * chi
  have hf : f.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul chi_multiplicative
  have char_sum (k : ℕ) : f k = ∑ d ∈ k.divisors, ZMod.χ₈' (d : ZMod 8) :=
    ArithmeticFunction.coe_zeta_mul_apply
  rw [← char_sum]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hn
  | one => rw [cardFiber_one, hf.map_one]; norm_num
  | prime_pow p e hp he =>
    rw [char_sum]
    exact prime_pow_count hp (hn.of_dvd_nat (dvd_pow_self _ he.ne'))
  | coprime a b ha hb hc ih₁ ih₂ =>
    have h₁ : Odd a := hn.of_dvd_nat (dvd_mul_right _ _)
    have h₂ : Odd b := hn.of_dvd_nat (dvd_mul_left _ _)
    rw [← Nat.card_congr (coprimeFiberEquiv (by omega : a ≠ 0) (by omega : b ≠ 0) hc),
      Nat.card_prod, Nat.cast_mul, ih₁ h₁, ih₂ h₂, hf.map_mul_of_coprime hc]

/-- The factor 8 in the norm comes from completing the triangular number's square. -/
theorem twice_triangular (z : ℕ) : 2 * Nat.triangular z = z * (z + 1) := by
  unfold Nat.triangular
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self z
  exact Nat.mul_div_cancel' ⟨k, by omega⟩

theorem completes_square (y z m : ℕ) :
    (2 * z + 1) ^ 2 + 2 * (2 * y) ^ 2 = 8 * m + 1 ↔ y ^ 2 + Nat.triangular z = m := by
  constructor <;> intro h <;> nlinarith only [h, twice_triangular z]

theorem norm_one_mod_eight_parity :
    ∀ a b : ZMod 8, a ^ 2 + 2 * b ^ 2 = 1 → a.val % 2 = 1 ∧ b.val % 2 = 0 := by
  decide +kernel

theorem norm_parity {u v m : ℕ} (h : u ^ 2 + 2 * v ^ 2 = 8 * m + 1) :
    u % 2 = 1 ∧ v % 2 = 0 := by
  have hc : (u : ZMod 8) ^ 2 + 2 * (v : ZMod 8) ^ 2 = 1 := by
    simpa [show (8 : ZMod 8) = 0 by decide] using congrArg (fun t : ℕ => (t : ZMod 8)) h
  have hh := norm_one_mod_eight_parity (u : ZMod 8) (v : ZMod 8) hc
  rw [ZMod.val_natCast, ZMod.val_natCast] at hh
  omega

abbrev Binary (m : ℕ) := {q : ℕ × ℕ // q.1 ^ 2 + Nat.triangular q.2 = m}
abbrev ZeroY (m : ℕ) := {q : Binary m // q.val.1 = 0}
abbrev PosY (m : ℕ) := {q : Binary m // q.val.1 ≠ 0}

theorem mem_binary_bounds {m : ℕ} (q : Binary m) :
    q.val ∈ range (m + 1) ×ˢ range (m + 1) := by
  rw [mem_product, mem_range, mem_range]
  have hy : q.val.1 ≤ q.val.1 ^ 2 := Nat.le_self_pow (by decide) _
  have hz := OMA.R_OeisA262813_conjecture_2_R2.le_triangular_index q.val.2
  have he := q.property
  omega

noncomputable def binaryEquiv (m : ℕ) :
    Binary m ≃ ↥((range (m + 1) ×ˢ range (m + 1)).filter
      (fun q => q.1 ^ 2 + Nat.triangular q.2 = m)) where
  toFun q := ⟨q.val, mem_filter.mpr ⟨mem_binary_bounds q, q.property⟩⟩
  invFun q := ⟨q.val, (mem_filter.mp q.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance binaryFinite (m : ℕ) : Finite (Binary m) :=
  Finite.of_equiv _ (binaryEquiv m).symm

theorem cardBinary (m : ℕ) :
    Nat.card (Binary m) =
      ∑ y ∈ range (m + 1), ∑ z ∈ range (m + 1),
        if y ^ 2 + Nat.triangular z = m then 1 else 0 := by
  rw [Nat.card_congr (binaryEquiv m), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_filter, Finset.sum_product]

theorem square_count (m : ℕ) :
    (∑ y ∈ range (m + 1), if y ^ 2 = m then 1 else 0 : ℕ) =
      if IsSquare m then 1 else 0 := by
  by_cases hm : IsSquare m
  · rw [if_pos hm]
    obtain ⟨y, hy⟩ := hm
    have hy' : y ^ 2 = m := by simpa [pow_two] using hy.symm
    have hym : y ∈ range (m + 1) := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) y
      simp only [mem_range]
      omega
    rw [Finset.sum_eq_single_of_mem y hym]
    · simp [hy']
    · intro a _ ha
      apply if_neg
      intro he
      exact ha (Nat.pow_left_injective (by decide : 2 ≠ 0) (he.trans hy'.symm))
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro y _
    apply if_neg
    intro he
    exact hm ⟨y, by simpa [pow_two] using he.symm⟩

theorem cardBinary_positive_z (m : ℕ) :
    Nat.card (Binary m) =
      (∑ y ∈ range (m + 1), ∑ z ∈ Ico 1 (m + 1),
        if y ^ 2 + Nat.triangular z = m then 1 else 0) +
      (if IsSquare m then 1 else 0) := by
  rw [cardBinary, ← square_count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_range_add_sum_Ico
    (fun z => if y ^ 2 + Nat.triangular z = m then (1 : ℕ) else 0)
    (Nat.le_add_left 1 m), Finset.sum_range_one]
  rw [show Nat.triangular 0 = 0 by decide, add_zero, add_comm]

theorem zeroY_square {m : ℕ} (q : ZeroY m) :
    (2 * q.val.val.2 + 1) ^ 2 = 8 * m + 1 := by
  have h := (completes_square _ _ m).mpr q.val.property
  have hz := q.property
  simpa [hz] using h

theorem cardZeroY (m : ℕ) :
    Nat.card (ZeroY m) = if IsSquare (8 * m + 1) then 1 else 0 := by
  by_cases hs : IsSquare (8 * m + 1)
  · rw [if_pos hs, Nat.card_eq_one_iff_unique]
    obtain ⟨u, hu⟩ := hs
    have hu' : u ^ 2 + 2 * 0 ^ 2 = 8 * m + 1 := by simpa [pow_two] using hu.symm
    have hp := (norm_parity hu').1
    have he : u = 2 * (u / 2) + 1 := by omega
    have hz : (0 : ℕ) ^ 2 + Nat.triangular (u / 2) = m := by
      apply (completes_square _ _ m).mp
      rw [← he]
      exact hu'
    refine ⟨⟨fun q r => ?_⟩, ⟨⟨⟨(0, u / 2), hz⟩, rfl⟩⟩⟩
    apply Subtype.ext (Subtype.ext (Prod.ext (q.property.trans r.property.symm) ?_))
    have hv := Nat.pow_left_injective (by decide : 2 ≠ 0)
      ((zeroY_square q).trans (zeroY_square r).symm)
    omega
  · rw [if_neg hs]
    apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun q => hs ⟨_, by simpa [pow_two] using (zeroY_square q).symm⟩⟩

def binaryRep {m : ℕ} (q : Binary m) (neg : Bool) : R :=
  ⟨2 * (q.val.2 : ℤ) + 1, if neg then -(2 * (q.val.1 : ℤ)) else 2 * (q.val.1 : ℤ)⟩

@[simp] theorem binaryRep_re {m : ℕ} (q : Binary m) (neg : Bool) :
    (binaryRep q neg).re = 2 * (q.val.2 : ℤ) + 1 := rfl

@[simp] theorem binaryRep_im_natAbs {m : ℕ} (q : Binary m) (neg : Bool) :
    (binaryRep q neg).im.natAbs = 2 * q.val.1 := by
  cases neg <;> simp [binaryRep, Int.natAbs_mul]

def binaryLift {m : ℕ} (q : Binary m) (neg : Bool) : Fiber (8 * m + 1) :=
  ⟨Associates.mk (binaryRep q neg), by
    rw [aNorm_mk, norm_natAbs_eq, binaryRep_re, binaryRep_im_natAbs]
    have he : (2 * (q.val.2 : ℤ) + 1).natAbs = 2 * q.val.2 + 1 := by
      exact_mod_cast Int.natAbs_of_nonneg (show 0 ≤ 2 * (q.val.2 : ℤ) + 1 by positivity)
    rw [he]
    exact (completes_square _ _ m).mpr q.property⟩

theorem binaryRep_eq {m : ℕ} {q r : Binary m} {s t : Bool} (h : binaryLift q s = binaryLift r t) :
    binaryRep q s = binaryRep r t := by
  have he : Associates.mk (binaryRep q s) = Associates.mk (binaryRep r t) :=
    congrArg Subtype.val h
  rcases associated_cases (Associates.mk_eq_mk_iff_associated.mp he) with h | h
  · exact h
  · have hh := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_neg, binaryRep_re] at hh
    omega

theorem binary_eq_of_rep_eq {m : ℕ} {q r : Binary m} {s t : Bool}
    (h : binaryRep q s = binaryRep r t) : q = r := by
  have hy := congrArg (fun z : R => z.im.natAbs) h
  have hz := congrArg Zsqrtd.re h
  simp only [binaryRep_im_natAbs] at hy
  simp only [binaryRep_re] at hz
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem no_opposite_sign {m : ℕ} {q r : Binary m} (hr : r.val.1 ≠ 0) :
    binaryLift q false ≠ binaryLift r true := by
  intro h
  have he := binaryRep_eq h
  have hqr := binary_eq_of_rep_eq he
  subst r
  have hh := congrArg Zsqrtd.im he
  simp [binaryRep] at hh
  omega

/-- Each associate has a unique representative with positive real part.
A nonzero imaginary part gives two possible signs. -/
noncomputable def signedBinaryEquiv (m : ℕ) : Binary m ⊕ PosY m ≃ Fiber (8 * m + 1) := by
  refine Equiv.ofBijective
    (Sum.elim (fun q => binaryLift q false) (fun q => binaryLift q.val true)) ⟨?_, ?_⟩
  · rintro (q | q) (r | r) h
    · exact congrArg Sum.inl (binary_eq_of_rep_eq (binaryRep_eq h))
    · exact False.elim (no_opposite_sign r.property h)
    · exact False.elim (no_opposite_sign q.property h.symm)
    · exact congrArg Sum.inr (Subtype.ext (binary_eq_of_rep_eq (binaryRep_eq h)))
  · intro f
    obtain ⟨w, hw⟩ := Associates.mk_surjective f.val
    have hn : w.norm.natAbs = 8 * m + 1 := by
      rw [← aNorm_mk, hw, f.property]
    have hne : w.re ≠ 0 := by
      intro hz
      rw [norm_natAbs_eq, hz] at hn
      simp only [Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hn
      omega
    obtain ⟨v, hv, hpos⟩ : ∃ v : R, Associates.mk v = f.val ∧ 0 < v.re := by
      by_cases h : 0 < w.re
      · exact ⟨w, hw, h⟩
      · refine ⟨-w, ?_, ?_⟩
        · rw [← hw]
          exact Associates.mk_eq_mk_iff_associated.mpr (Associated.refl w).neg_left
        · rw [Zsqrtd.re_neg]
          omega
    have hn : v.re.natAbs ^ 2 + 2 * v.im.natAbs ^ 2 = 8 * m + 1 := by
      rw [← norm_natAbs_eq, ← aNorm_mk, hv, f.property]
    have hp := norm_parity hn
    obtain ⟨z, hz⟩ : ∃ z, v.re.natAbs = 2 * z + 1 := ⟨v.re.natAbs / 2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, v.im.natAbs = 2 * y := ⟨v.im.natAbs / 2, by omega⟩
    have hq : y ^ 2 + Nat.triangular z = m :=
      (completes_square y z m).mp (by rwa [← hz, ← hy])
    let q : Binary m := ⟨(y, z), hq⟩
    have hre : 2 * (z : ℤ) + 1 = v.re := by
      exact (by exact_mod_cast hz :
        (v.re.natAbs : ℤ) = 2 * (z : ℤ) + 1).symm.trans (Int.natAbs_of_nonneg hpos.le)
    by_cases him : 0 ≤ v.im
    · refine ⟨Sum.inl q, Subtype.ext ?_⟩
      change Associates.mk (binaryRep q false) = f.val
      rw [← hv]
      congr 1
      ext
      · exact hre
      · exact (by exact_mod_cast hy :
          (v.im.natAbs : ℤ) = 2 * (y : ℤ)).symm.trans (Int.natAbs_of_nonneg him)
    · have hyne : y ≠ 0 := by omega
      refine ⟨Sum.inr ⟨q, hyne⟩, Subtype.ext ?_⟩
      change Associates.mk (binaryRep q true) = f.val
      rw [← hv]
      congr 1
      ext
      · exact hre
      · have hy' : (v.im.natAbs : ℤ) = 2 * (y : ℤ) := by exact_mod_cast hy
        have hcast : (v.im.natAbs : ℤ) = -v.im := by
          rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]
        change -(2 * (y : ℤ)) = v.im
        omega

theorem cardFiber_binary (m : ℕ) :
    Nat.card (Fiber (8 * m + 1)) + Nat.card (ZeroY m) = 2 * Nat.card (Binary m) := by
  have h := Nat.card_congr (Equiv.Set.sumCompl ({q | q.val.1 = 0} : Set (Binary m)))
  change Nat.card (ZeroY m ⊕ PosY m) = Nat.card (Binary m) at h
  rw [Nat.card_sum] at h
  rw [← Nat.card_congr (signedBinaryEquiv m), Nat.card_sum]
  omega

end OMA.OeisA262813Norm

open OMA.OeisA262813Norm in
theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R2.H1 := by
  intro m
  have h := congrArg (fun n : ℕ => (n : ℤ)) (cardFiber_binary m)
  rw [cardZeroY, cardBinary_positive_z] at h
  push_cast at h ⊢
  rw [norm_count (8 * m + 1) (Nat.odd_iff.mpr (by omega))] at h
  omega
