import OMAStatements.S_mo_131903
import Mathlib

namespace OMA.P_mo_131903

open scoped CharTwo TensorProduct nonZeroDivisors IntermediateField

private abbrev F1 := RatFunc (ZMod 2)
private abbrev L := RatFunc F1

private instance charP_F1 : CharP F1 2 :=
  CharP.of_ringHom_of_ne_zero (RatFunc.C : ZMod 2 →+* F1) 2 (by simp)

private instance charP_L : CharP L 2 :=
  CharP.of_ringHom_of_ne_zero (RatFunc.C : F1 →+* L) 2 (by simp)

private lemma poly_sq_coeff {R : Type*} [Field R] [CharP R 2] (p : Polynomial R) :
    ∀ m : ℕ, (p ^ 2).coeff m = if m % 2 = 0 then (p.coeff (m / 2)) ^ 2 else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m
    have h2 : (2 * p * q).coeff m = 0 := by
      rw [mul_assoc, two_mul, Polynomial.coeff_add, CharTwo.add_self_eq_zero]
    rw [add_sq, Polynomial.coeff_add, Polynomial.coeff_add, h2, add_zero, hp m, hq m]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, Polynomial.coeff_add, CharTwo.add_sq]
    · simp only [hm, ↓reduceIte, add_zero]
  | monomial k a =>
    intro m
    rw [sq, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial]
    by_cases hm : m % 2 = 0
    · by_cases hk : k = m / 2
      · subst hk
        have hkm : m / 2 + m / 2 = m := by omega
        simp [hm, hkm, sq]
      · have hkm : k + k ≠ m := by omega
        simp [hm, hk, hkm]
    · have hkm : k + k ≠ m := by omega
      simp [hm, hkm]

private lemma poly_sq_coeff_odd {R : Type*} [Field R] [CharP R 2] (p : Polynomial R) (n : ℕ) :
    (p ^ 2).coeff (2 * n + 1) = 0 := by
  rw [poly_sq_coeff]
  simp

private lemma poly_sq_coeff_even {R : Type*} [Field R] [CharP R 2] (p : Polynomial R) (n : ℕ) :
    (p ^ 2).coeff (2 * n) = (p.coeff n) ^ 2 := by
  rw [poly_sq_coeff]
  have hn : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hn, hdiv]

private lemma ratfunc_sq_add_X_mul_sq {R : Type*} [Field R] [CharP R 2] {a b : RatFunc R}
    (h : a ^ 2 + RatFunc.X * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have ha := RatFunc.num_div_denom a
  have hb := RatFunc.num_div_denom b
  have hda : (algebraMap (Polynomial R) (RatFunc R)) a.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero a.denom_ne_zero
  have hdb : (algebraMap (Polynomial R) (RatFunc R)) b.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero b.denom_ne_zero
  have heq : algebraMap (Polynomial R) (RatFunc R)
      ((a.num * b.denom) ^ 2 + Polynomial.X * (b.num * a.denom) ^ 2) = 0 := by
    have hmul : (algebraMap (Polynomial R) (RatFunc R) a.denom) ^ 2 *
        (algebraMap (Polynomial R) (RatFunc R) b.denom) ^ 2 *
        (a ^ 2 + RatFunc.X * b ^ 2) = 0 := by rw [h, mul_zero]
    conv_lhs at hmul => rhs; rw [← ha, ← hb]
    convert hmul using 1
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
    field_simp [hda, hdb]
  have hpoly : (a.num * b.denom) ^ 2 + Polynomial.X * (b.num * a.denom) ^ 2 = 0 :=
    RatFunc.algebraMap_injective R (heq.trans (map_zero _).symm)
  have hb0 : b.num * a.denom = 0 := by
    ext n
    have hcoeff := congrArg (fun p : Polynomial R => p.coeff (2 * n + 1)) hpoly
    simp only [Polynomial.coeff_add, poly_sq_coeff_odd, zero_add, Polynomial.coeff_X_mul,
      poly_sq_coeff_even, Polynomial.coeff_zero, sq_eq_zero_iff] at hcoeff
    exact hcoeff
  rcases mul_eq_zero.1 hb0 with hbn | had
  · have hb_eq : b = 0 := RatFunc.num_eq_zero_iff.1 hbn
    rw [hb_eq, zero_pow two_ne_zero, mul_zero, add_zero, sq_eq_zero_iff] at h
    exact ⟨h, hb_eq⟩
  · exact absurd had a.denom_ne_zero

private noncomputable def kSub : Subfield L := (frobenius L 2).fieldRange
private abbrev k : Type := ↥kSub

private instance charP_k : CharP k 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (Subtype.ext (by simp))

private noncomputable def sL : L := algebraMap F1 L RatFunc.X
private noncomputable def tL : L := RatFunc.X
private noncomputable def u : k := ⟨sL ^ 2, sL, rfl⟩
private noncomputable def v : k := ⟨tL ^ 2, tL, rfl⟩

private lemma linIndep_L {a0 a1 a2 a3 : k}
    (h : (a0 : L) + (a1 : L) * sL + (a2 : L) * tL + (a3 : L) * (sL * tL) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  obtain ⟨x0, hx0⟩ := a0.2
  obtain ⟨x1, hx1⟩ := a1.2
  obtain ⟨x2, hx2⟩ := a2.2
  obtain ⟨x3, hx3⟩ := a3.2
  have hsub : (a0 : L) = x0 ^ 2 ∧ (a1 : L) = x1 ^ 2 ∧ (a2 : L) = x2 ^ 2 ∧ (a3 : L) = x3 ^ 2 :=
    ⟨hx0.symm, hx1.symm, hx2.symm, hx3.symm⟩
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2] at h
  let D : Polynomial F1 := x0.denom * x1.denom * x2.denom * x3.denom
  let P0 : Polynomial F1 := x0.num * (x1.denom * x2.denom * x3.denom)
  let P1 : Polynomial F1 := x1.num * (x0.denom * x2.denom * x3.denom)
  let P2 : Polynomial F1 := x2.num * (x0.denom * x1.denom * x3.denom)
  let P3 : Polynomial F1 := x3.num * (x0.denom * x1.denom * x2.denom)
  have hd0 : algebraMap (Polynomial F1) L x0.denom ≠ 0 := RatFunc.algebraMap_ne_zero x0.denom_ne_zero
  have hd1 : algebraMap (Polynomial F1) L x1.denom ≠ 0 := RatFunc.algebraMap_ne_zero x1.denom_ne_zero
  have hd2 : algebraMap (Polynomial F1) L x2.denom ≠ 0 := RatFunc.algebraMap_ne_zero x2.denom_ne_zero
  have hd3 : algebraMap (Polynomial F1) L x3.denom ≠ 0 := RatFunc.algebraMap_ne_zero x3.denom_ne_zero
  have heqL : algebraMap (Polynomial F1) L
      ((P0 ^ 2 + Polynomial.C RatFunc.X * P1 ^ 2) +
        Polynomial.X * (P2 ^ 2 + Polynomial.C RatFunc.X * P3 ^ 2)) = 0 := by
    have hmul : (algebraMap (Polynomial F1) L D) ^ 2 *
        (x0 ^ 2 + x1 ^ 2 * sL + x2 ^ 2 * tL + x3 ^ 2 * (sL * tL)) = 0 := by rw [h, mul_zero]
    conv_lhs at hmul =>
      rw [← RatFunc.num_div_denom x0, ← RatFunc.num_div_denom x1,
          ← RatFunc.num_div_denom x2, ← RatFunc.num_div_denom x3]
    convert hmul using 1
    simp only [D, P0, P1, P2, P3, sL, tL, map_add, map_mul, map_pow,
      RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp [hd0, hd1, hd2, hd3]
    ring
  have hpoly : (P0 ^ 2 + Polynomial.C RatFunc.X * P1 ^ 2) +
      Polynomial.X * (P2 ^ 2 + Polynomial.C RatFunc.X * P3 ^ 2) = 0 :=
    RatFunc.algebraMap_injective F1 (heqL.trans (map_zero _).symm)
  have hP01 : ∀ n, P0.coeff n = 0 ∧ P1.coeff n = 0 := by
    intro n
    have hc := congrArg (fun p : Polynomial F1 => p.coeff (2 * n)) hpoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      poly_sq_coeff_even, Polynomial.coeff_zero] at hc
    cases n with
    | zero =>
      simp only [Nat.mul_zero, Polynomial.coeff_X_mul_zero, add_zero] at hc
      exact ratfunc_sq_add_X_mul_sq hc
    | succ m =>
      have ho : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [ho, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        poly_sq_coeff_odd, poly_sq_coeff_odd, mul_zero, add_zero, add_zero] at hc
      exact ratfunc_sq_add_X_mul_sq hc
  have hP23 : ∀ n, P2.coeff n = 0 ∧ P3.coeff n = 0 := by
    intro n
    have hc := congrArg (fun p : Polynomial F1 => p.coeff (2 * n + 1)) hpoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      poly_sq_coeff_odd, poly_sq_coeff_even, mul_zero, add_zero, zero_add,
      Polynomial.coeff_zero] at hc
    exact ratfunc_sq_add_X_mul_sq hc
  have hzero0 : P0 = 0 := by ext n; exact (hP01 n).1
  have hzero1 : P1 = 0 := by ext n; exact (hP01 n).2
  have hzero2 : P2 = 0 := by ext n; exact (hP23 n).1
  have hzero3 : P3 = 0 := by ext n; exact (hP23 n).2
  have hx0_0 : x0 = 0 := RatFunc.num_eq_zero_iff.1 ((mul_eq_zero.1 hzero0).resolve_right
    (mul_ne_zero (mul_ne_zero x1.denom_ne_zero x2.denom_ne_zero) x3.denom_ne_zero))
  have hx1_0 : x1 = 0 := RatFunc.num_eq_zero_iff.1 ((mul_eq_zero.1 hzero1).resolve_right
    (mul_ne_zero (mul_ne_zero x0.denom_ne_zero x2.denom_ne_zero) x3.denom_ne_zero))
  have hx2_0 : x2 = 0 := RatFunc.num_eq_zero_iff.1 ((mul_eq_zero.1 hzero2).resolve_right
    (mul_ne_zero (mul_ne_zero x0.denom_ne_zero x1.denom_ne_zero) x3.denom_ne_zero))
  have hx3_0 : x3 = 0 := RatFunc.num_eq_zero_iff.1 ((mul_eq_zero.1 hzero3).resolve_right
    (mul_ne_zero (mul_ne_zero x0.denom_ne_zero x1.denom_ne_zero) x2.denom_ne_zero))
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2, hx0_0, hx1_0, hx2_0, hx3_0]

private lemma zmod2_poly_decomp (f : Polynomial (ZMod 2)) :
    ∃ g0 g1 : Polynomial (ZMod 2), f = g0 ^ 2 + Polynomial.X * g1 ^ 2 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p0, p1, hp'⟩ := hp
    obtain ⟨q0, q1, hq'⟩ := hq
    refine ⟨p0 + q0, p1 + q1, ?_⟩
    rw [hp', hq', CharTwo.add_sq, CharTwo.add_sq]
    ring
  | monomial n a =>
    induction n with
    | zero =>
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases ha with rfl | rfl
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨g0, g1, hg⟩ := ih
      have hX : Polynomial.monomial (n + 1) a = Polynomial.X * Polynomial.monomial n a := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          pow_succ']
        ring
      rw [hX, hg]
      exact ⟨Polynomial.X * g1, g0, by ring⟩

private lemma f1_decomp (r : F1) : ∃ a b : F1, r = a ^ 2 + RatFunc.X * b ^ 2 := by
  obtain ⟨g0, g1, hg⟩ := zmod2_poly_decomp (r.num * r.denom)
  let d : F1 := algebraMap (Polynomial (ZMod 2)) F1 r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  refine ⟨algebraMap (Polynomial (ZMod 2)) F1 g0 / d,
    algebraMap (Polynomial (ZMod 2)) F1 g1 / d, ?_⟩
  have heq : algebraMap (Polynomial (ZMod 2)) F1 (r.num * r.denom) =
      algebraMap (Polynomial (ZMod 2)) F1 (g0 ^ 2 + Polynomial.X * g1 ^ 2) := congrArg _ hg
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X] at heq
  conv_lhs => rw [← RatFunc.num_div_denom r]
  dsimp only [d]
  have hd' : algebraMap (Polynomial (ZMod 2)) F1 r.denom ≠ 0 := hd
  field_simp [hd']
  exact heq

private lemma f1_poly_decomp (p : Polynomial F1) :
    ∃ p0 p1 p2 p3 : Polynomial F1,
      p = (p0 ^ 2 + Polynomial.C RatFunc.X * p1 ^ 2) +
        Polynomial.X * (p2 ^ 2 + Polynomial.C RatFunc.X * p3 ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨f0, f1, f2, f3, hf'⟩ := hf
    obtain ⟨g0, g1, g2, g3, hg'⟩ := hg
    refine ⟨f0 + g0, f1 + g1, f2 + g2, f3 + g3, ?_⟩
    rw [hf', hg', CharTwo.add_sq, CharTwo.add_sq, CharTwo.add_sq, CharTwo.add_sq]
    ring
  | monomial n r =>
    induction n with
    | zero =>
      obtain ⟨a, b, hr⟩ := f1_decomp r
      refine ⟨Polynomial.C a, Polynomial.C b, 0, 0, ?_⟩
      simp only [Polynomial.monomial_zero_left, hr, map_add, map_mul, map_pow, zero_pow two_ne_zero,
        mul_zero, add_zero]
    | succ n ih =>
      obtain ⟨p0, p1, p2, p3, hp⟩ := ih
      have hX : Polynomial.monomial (n + 1) r = Polynomial.X * Polynomial.monomial n r := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          pow_succ']
        ring
      rw [hX, hp]
      refine ⟨Polynomial.X * p2, Polynomial.X * p3, p0, p1, ?_⟩
      ring

private lemma exists_decomp_L (c : L) :
    ∃ c0 c1 c2 c3 : k, c = (c0 : L) + (c1 : L) * sL + (c2 : L) * tL + (c3 : L) * (sL * tL) := by
  obtain ⟨p0, p1, p2, p3, hp⟩ := f1_poly_decomp (c.num * c.denom)
  let d : L := algebraMap (Polynomial F1) L c.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero c.denom_ne_zero
  let q0 : L := algebraMap (Polynomial F1) L p0 / d
  let q1 : L := algebraMap (Polynomial F1) L p1 / d
  let q2 : L := algebraMap (Polynomial F1) L p2 / d
  let q3 : L := algebraMap (Polynomial F1) L p3 / d
  refine ⟨⟨q0 ^ 2, q0, rfl⟩, ⟨q1 ^ 2, q1, rfl⟩, ⟨q2 ^ 2, q2, rfl⟩, ⟨q3 ^ 2, q3, rfl⟩, ?_⟩
  have heq : algebraMap (Polynomial F1) L (c.num * c.denom) =
      algebraMap (Polynomial F1) L ((p0 ^ 2 + Polynomial.C RatFunc.X * p1 ^ 2) +
        Polynomial.X * (p2 ^ 2 + Polynomial.C RatFunc.X * p3 ^ 2)) := congrArg _ hp
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at heq
  change c = q0 ^ 2 + q1 ^ 2 * sL + q2 ^ 2 * tL + q3 ^ 2 * (sL * tL)
  rw [← RatFunc.num_div_denom c]
  dsimp only [q0, q1, q2, q3, d, sL, tL]
  rw [RatFunc.algebraMap_eq_C]
  have hd' : algebraMap (Polynomial F1) L c.denom ≠ 0 := hd
  field_simp [hd']
  rw [heq]
  ring

private noncomputable abbrev R0 := RatFunc k
private noncomputable def P : Polynomial R0 :=
  Polynomial.X ^ 2 - Polynomial.C (RatFunc.C u * RatFunc.X ^ 2 + RatFunc.C v)

private lemma u_ne_zero : u ≠ 0 := by
  intro hu
  have h1 : (1 : k) = 0 := by
    have := linIndep_L (a0 := 0) (a1 := 1) (a2 := 0) (a3 := 0) (by
      have hu' : sL ^ 2 = 0 := congrArg Subtype.val hu
      rw [sq_eq_zero_iff] at hu'
      simp [hu'])
    exact this.2.1
  exact one_ne_zero h1

private lemma irreducible_X_sq_sub_C {F : Type*} [Field F] {w : F}
    (hw : ∀ r : F, r ^ 2 ≠ w) : Irreducible (Polynomial.X ^ 2 - Polynomial.C w) := by
  let f : Polynomial F := Polynomial.X ^ 2 - Polynomial.C w
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C w (by omega)
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    change f.natDegree = 0 at h0
    omega
  · by_contra hnu
    rw [not_or] at hnu
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at hab; exact hmon.ne_zero hab
    have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hab; exact hmon.ne_zero hab
    have hdeg_pos : ∀ {q : Polynomial F}, q ≠ 0 → ¬ IsUnit q → 0 < q.natDegree := by
      intro q hq0 hqnu
      by_contra h0
      have h0' : q.natDegree = 0 := by omega
      have hqc : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hq0' : q.coeff 0 ≠ 0 := fun hz => hq0 (by rw [hqc, hz, map_zero])
      exact hqnu (by rw [hqc]; exact Polynomial.isUnit_C.2 (Ne.isUnit hq0'))
    have ha_pos := hdeg_pos ha0 hnu.1
    have hb_pos := hdeg_pos hb0 hnu.2
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have ha1 : a.natDegree = 1 := by omega
    have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
      simpa [Polynomial.C_mul, add_comm] using Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
    have hlc : a.coeff 1 ≠ 0 := by
      rw [← ha1]
      exact Polynomial.leadingCoeff_ne_zero.2 ha0
    let r : F := -(a.coeff 0) / a.coeff 1
    have har : a.eval r = 0 := by
      rw [ha_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [r]
      rw [mul_div_cancel₀ _ hlc, neg_add_cancel]
    have hfr : f.eval r = 0 := by
      change (Polynomial.X ^ 2 - Polynomial.C w).eval r = 0
      rw [hab, Polynomial.eval_mul, har, zero_mul]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hfr
    exact hw r hfr

private lemma P_irreducible : Irreducible P := by
  refine irreducible_X_sq_sub_C fun r hr => ?_
  have hr_eq := RatFunc.num_div_denom r
  have hd : algebraMap (Polynomial k) R0 r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have heq : algebraMap (Polynomial k) R0 (r.num ^ 2) =
      algebraMap (Polynomial k) R0
        ((Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v) * r.denom ^ 2) := by
    have hmul : (algebraMap (Polynomial k) R0 r.denom) ^ 2 * r ^ 2 =
        (algebraMap (Polynomial k) R0 r.denom) ^ 2 * (RatFunc.C u * RatFunc.X ^ 2 + RatFunc.C v) :=
      congrArg ((algebraMap (Polynomial k) R0 r.denom) ^ 2 * ·) hr
    conv_lhs at hmul => rhs; rw [← hr_eq]
    convert hmul using 1
    · simp only [map_pow]; field_simp [hd]
    · simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      ring
  have hpoly : r.num ^ 2 = (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v) * r.denom ^ 2 :=
    RatFunc.algebraMap_injective k heq
  have hq_deg : (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp [Polynomial.natDegree_C_mul_X_pow 2 u u_ne_zero]
    · simp [Polynomial.natDegree_C_mul_X_pow 2 u u_ne_zero]
  have hq_ne : Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  have hq_lc : (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v).leadingCoeff = u := by
    rw [Polynomial.leadingCoeff, hq_deg]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hrn_ne : r.num ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hpoly
    exact mul_ne_zero hq_ne (pow_ne_zero 2 r.denom_ne_zero) hpoly.symm
  have hlc := congrArg Polynomial.leadingCoeff hpoly
  rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
    hq_lc] at hlc
  have hdl : r.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 r.denom_ne_zero
  let c : k := r.num.leadingCoeff / r.denom.leadingCoeff
  have hc2 : c ^ 2 = u := by
    dsimp [c]
    field_simp [hdl]
    rw [hlc, mul_comm]
  obtain ⟨x, hx⟩ := c.2
  rw [frobenius_def] at hx
  have hx2 : (x ^ 2) ^ 2 = sL ^ 2 := by
    have := congrArg Subtype.val hc2
    rw [hx]
    simpa [u] using this
  have hxs : x ^ 2 + sL = 0 := by
    rw [← sq_eq_zero_iff, CharTwo.add_sq, hx2, CharTwo.add_self_eq_zero]
  have h1 : (1 : k) = 0 := (linIndep_L (a0 := ⟨x ^ 2, x, rfl⟩) (a1 := 1) (a2 := 0) (a3 := 0)
    (by simp [hxs])).2.1
  exact one_ne_zero h1

private instance fact_P : Fact (Irreducible P) := ⟨P_irreducible⟩

private noncomputable abbrev K : Type := AdjoinRoot P

private lemma not_geometrically_reduced :
    ¬ @Algebra.IsGeometricallyReduced k K _ _ (inferInstance : Algebra k K) := by
  have : CharP K 2 := CharP.of_ringHom_of_ne_zero (algebraMap k K) 2 (by simp)
  intro hGR
  rw [Algebra.isGeometricallyReduced_field_iff] at hGR
  let E := AlgebraicClosure k
  have : CharP E 2 := CharP.of_ringHom_of_ne_zero (algebraMap k E) 2 (by simp)
  have hdeg_u : (Polynomial.X ^ 2 - Polynomial.C (algebraMap k E u)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 2)]; decide
  have hdeg_v : (Polynomial.X ^ 2 - Polynomial.C (algebraMap k E v)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 2)]; decide
  obtain ⟨su, hsu⟩ := IsAlgClosed.exists_root _ hdeg_u
  obtain ⟨sv, hsv⟩ := IsAlgClosed.exists_root _ hdeg_v
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hsu hsv
  let XK : K := algebraMap R0 K RatFunc.X
  let YK : K := AdjoinRoot.root P
  let z : E ⊗[k] K := su ⊗ₜ[k] XK + sv ⊗ₜ[k] 1 + 1 ⊗ₜ[k] YK
  have htwo_t : ∀ a b : E ⊗[k] K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    have h2 : (2 : E ⊗[k] K) = 0 :=
      calc (2 : E ⊗[k] K) = 1 + 1 := one_add_one_eq_two.symm
        _ = ((1 : E) + 1) ⊗ₜ[k] (1 : K) := by
            rw [Algebra.TensorProduct.one_def, TensorProduct.add_tmul]
        _ = 0 := by rw [CharTwo.add_self_eq_zero, TensorProduct.zero_tmul]
    calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
  have hYK2 : YK ^ 2 = algebraMap k K u * XK ^ 2 + algebraMap k K v := by
    have he : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.C u * RatFunc.X ^ 2 + RatFunc.C v)).eval₂
        (AdjoinRoot.of P) YK = 0 := AdjoinRoot.eval₂_root P
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      ← AdjoinRoot.algebraMap_eq, CharTwo.sub_eq_add] at he
    have hmul : algebraMap R0 K (RatFunc.C u * RatFunc.X ^ 2 + RatFunc.C v) =
        algebraMap k K u * XK ^ 2 + algebraMap k K v := by
      simp only [map_add, map_mul, map_pow, XK]
      rfl
    have he' : YK ^ 2 = algebraMap R0 K (RatFunc.C u * RatFunc.X ^ 2 + RatFunc.C v) := by
      rw [← CharTwo.add_eq_zero]; exact he
    exact he'.trans hmul
  have hz2 : z ^ 2 = 0 := by
    dsimp [z]
    rw [htwo_t, htwo_t, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, hsu, hsv, one_pow, one_pow, hYK2]
    have hu_t : (algebraMap k E u) ⊗ₜ[k] (XK ^ 2) =
        (1 : E) ⊗ₜ[k] (algebraMap k K u * XK ^ 2) := by
      rw [← mul_one (algebraMap k E u), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def]
    have hv_t : (algebraMap k E v) ⊗ₜ[k] (1 : K) = (1 : E) ⊗ₜ[k] algebraMap k K v := by
      rw [← mul_one (algebraMap k E v), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one]
    rw [hu_t, hv_t, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add,
      CharTwo.add_self_eq_zero, TensorProduct.tmul_zero]
  have hz0 : z = 0 := IsReduced.eq_zero z ⟨2, hz2⟩
  have hP0 : P ≠ 0 := P_irreducible.ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C
  let projY : K →ₗ[R0] R0 := pb.basis.coord ⟨1, by omega⟩
  have hp1 : projY (1 : K) = 0 := by
    have h0 : (1 : K) = pb.basis ⟨0, by omega⟩ := by
      rw [pb.basis_eq_pow]; simp
    change (pb.basis.repr (1 : K)) ⟨1, by omega⟩ = 0
    rw [h0, Module.Basis.repr_self]
    simp
  have hpX : projY XK = 0 := by
    have hX : XK = (RatFunc.X : R0) • (1 : K) := by
      rw [Algebra.smul_def, mul_one]
    rw [hX, projY.map_smul, hp1, smul_zero]
  have hpY : projY YK = 1 := by
    have hY : YK = pb.basis ⟨1, by omega⟩ := by
      rw [pb.basis_eq_pow]; simp [pb, AdjoinRoot.powerBasis_gen, YK]
    change (pb.basis.repr YK) ⟨1, by omega⟩ = 1
    rw [hY, Module.Basis.repr_self]
    simp
  have hmap := congrArg (LinearMap.lTensor E (projY.restrictScalars k)) hz0
  simp only [z, map_add, map_zero, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
    hpX, hp1, hpY, TensorProduct.tmul_zero, zero_add] at hmap
  rw [← Algebra.TensorProduct.one_def] at hmap
  have : Nontrivial (E ⊗[k] R0) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k E R0
      (RingHom.injective _) (RingHom.injective _)
  exact one_ne_zero hmap

private lemma ratfunc_isAlgebraic_iff_mem_range {F : Type*} [Field F] {f : RatFunc F} :
    IsAlgebraic F f → ∃ c : F, f = RatFunc.C c := by
  intro hf
  by_contra hnc
  have halg1 : Algebra.IsAlgebraic F F⟮f⟯ :=
    IntermediateField.isAlgebraic_adjoin_simple (isAlgebraic_iff_isIntegral.1 hf)
  have halg2 : Algebra.IsAlgebraic F⟮f⟯ (RatFunc F) := RatFunc.isAlgebraic_adjoin_simple_X' f hnc
  have halg : Algebra.IsAlgebraic F (RatFunc F) := Algebra.IsAlgebraic.trans F F⟮f⟯ (RatFunc F)
  exact RatFunc.transcendental_X (halg.isAlgebraic (RatFunc.X : RatFunc F))

private lemma purely_transcendental :
    ∀ x : K, x ∉ Set.range (algebraMap k K) → Transcendental k x := by
  let i0 : Polynomial k →+* RatFunc L :=
    (algebraMap (Polynomial L) (RatFunc L)).comp (Polynomial.mapRingHom (algebraMap k L))
  have hi0 : (Polynomial k)⁰ ≤ (RatFunc L)⁰.comap i0 := by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff]
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hq
    have hiq : i0 q ≠ 0 := by
      simp only [i0, RingHom.comp_apply, Polynomial.coe_mapRingHom]
      exact RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hq0)
    constructor <;> intro y hy
    · have h' : (i0 q)⁻¹ * (i0 q * y) = y := inv_mul_cancel_left₀ hiq y
      rw [← h', hy, mul_zero]
    · have h' : y * i0 q * (i0 q)⁻¹ = y := mul_inv_cancel_right₀ hiq y
      rw [← h', hy, zero_mul]
  let j : R0 →+* RatFunc L := RatFunc.liftRingHom i0 hi0
  have hj_C : ∀ c : k, j (RatFunc.C c) = RatFunc.C (algebraMap k L c) := by
    intro c
    simp [j, i0, RatFunc.liftRingHom_C]
  have hj_X : j RatFunc.X = RatFunc.X := by
    simp [j, i0, RatFunc.liftRingHom_X]
  let α : RatFunc L := RatFunc.C sL * RatFunc.X + RatFunc.C tL
  have hroot : P.eval₂ j α = 0 := by
    dsimp only [P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_add, map_mul,
      map_pow, hj_C, hj_C, hj_X, CharTwo.sub_eq_add]
    have ha2 : α ^ 2 = RatFunc.C (algebraMap k L u) * RatFunc.X ^ 2 + RatFunc.C (algebraMap k L v) := by
      dsimp [α]
      rw [CharTwo.add_sq, mul_pow, ← map_pow, ← map_pow]
      rfl
    rw [ha2, CharTwo.add_self_eq_zero]
  let φ : K →+* RatFunc L := AdjoinRoot.lift j α hroot
  have hφ_k : ∀ c : k, φ (algebraMap k K c) = RatFunc.C (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k R0 K, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      RatFunc.algebraMap_eq_C, hj_C]
  intro x hnx hx_alg
  apply hnx
  obtain ⟨f, hf0, hfev⟩ := hx_alg
  have hfevL : Polynomial.aeval (φ x) (f.map (algebraMap k L)) = 0 := by
    have h0 := congrArg φ hfev
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
    have hcomp : φ.comp (algebraMap k K) = (algebraMap L (RatFunc L)).comp (algebraMap k L) := by
      ext c
      simp [hφ_k c, RatFunc.algebraMap_eq_C]
    rw [hcomp, ← Polynomial.eval₂_map] at h0
    simpa [Polynomial.aeval_def] using h0
  have hfL0 : f.map (algebraMap k L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hf0
  obtain ⟨c, hc⟩ := ratfunc_isAlgebraic_iff_mem_range ⟨f.map (algebraMap k L), hfL0, hfevL⟩
  have hP0 : P ≠ 0 := P_irreducible.ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim]
    exact Polynomial.natDegree_X_pow_sub_C
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let a : R0 := pb.basis.repr x (e.symm 0)
  let b : R0 := pb.basis.repr x (e.symm 1)
  have hx_ab : x = algebraMap R0 K a + algebraMap R0 K b * AdjoinRoot.root P := by
    have hsum := pb.basis.sum_repr x
    rw [Fintype.sum_equiv e _ (fun i : Fin 2 => pb.basis.repr x (e.symm i) • pb.basis (e.symm i))
      (fun i => by simp), Fin.sum_univ_two] at hsum
    have h0' : pb.basis (e.symm 0) = 1 := by
      rw [pb.basis_eq_pow]; simp [e]
    have h1' : pb.basis (e.symm 1) = AdjoinRoot.root P := by
      rw [pb.basis_eq_pow]; simp [e, pb, AdjoinRoot.powerBasis_gen]
    rw [h0', h1', Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
    exact hsum.symm
  have hφx : j a + j b * α = RatFunc.C c := by
    rw [← hc, hx_ab, map_add, map_mul, AdjoinRoot.algebraMap_eq]
    simp only [φ, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  let d : Polynomial k := a.denom * b.denom
  have hd_ne : d ≠ 0 := mul_ne_zero a.denom_ne_zero b.denom_ne_zero
  let A : Polynomial k := a.num * b.denom
  let B : Polynomial k := b.num * a.denom
  have hda : algebraMap (Polynomial k) R0 a.denom ≠ 0 := RatFunc.algebraMap_ne_zero a.denom_ne_zero
  have hdb : algebraMap (Polynomial k) R0 b.denom ≠ 0 := RatFunc.algebraMap_ne_zero b.denom_ne_zero
  have heq_M : algebraMap (Polynomial L) (RatFunc L)
      (A.map (algebraMap k L) + B.map (algebraMap k L) * (Polynomial.C sL * Polynomial.X + Polynomial.C tL)) =
      algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c * d.map (algebraMap k L)) := by
    have hjd : j (algebraMap (Polynomial k) R0 d) ≠ 0 := by
      simp only [j, i0, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply,
        Polynomial.coe_mapRingHom]
      exact RatFunc.algebraMap_ne_zero ((Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hd_ne)
    have hmul := congrArg (j (algebraMap (Polynomial k) R0 d) * ·) hφx
    have hA : algebraMap (Polynomial k) R0 d * a = algebraMap (Polynomial k) R0 A := by
      conv_lhs => rw [← RatFunc.num_div_denom a]
      simp only [d, A, map_mul]; field_simp [hda]
    have hB : algebraMap (Polynomial k) R0 d * b = algebraMap (Polynomial k) R0 B := by
      conv_lhs => rw [← RatFunc.num_div_denom b]
      simp only [d, B, map_mul]; field_simp [hdb]
    rw [mul_add, ← map_mul, hA, ← mul_assoc, ← map_mul, hB] at hmul
    convert hmul using 1
    · simp only [j, i0, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, α]
    · simp only [j, i0, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply,
        Polynomial.coe_mapRingHom, map_mul, RatFunc.algebraMap_C, mul_comm]
  have hpolyL : A.map (algebraMap k L) +
      B.map (algebraMap k L) * (Polynomial.C sL * Polynomial.X + Polynomial.C tL) =
      Polynomial.C c * d.map (algebraMap k L) :=
    RatFunc.algebraMap_injective L heq_M
  obtain ⟨c0, c1, c2, c3, hc_dec⟩ := exists_decomp_L c
  have hpoly4 : (A - Polynomial.C c0 * d).map (algebraMap k L) +
      (Polynomial.X * B - Polynomial.C c1 * d).map (algebraMap k L) * Polynomial.C sL +
      (B - Polynomial.C c2 * d).map (algebraMap k L) * Polynomial.C tL +
      (Polynomial.C c3 * d).map (algebraMap k L) * Polynomial.C (sL * tL) = 0 := by
    simp only [CharTwo.sub_eq_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    have h0 : A.map (algebraMap k L) +
        B.map (algebraMap k L) * (Polynomial.C sL * Polynomial.X + Polynomial.C tL) +
        Polynomial.C c * d.map (algebraMap k L) = 0 := by
      rw [hpolyL, CharTwo.add_self_eq_zero]
    have hcoe : ∀ y : k, (y : L) = algebraMap k L y := fun _ => rfl
    rw [hc_dec, hcoe c0, hcoe c1, hcoe c2, hcoe c3] at h0
    simp only [map_add, map_mul] at h0
    rw [← h0, Polynomial.map_X, Polynomial.C_mul]
    ring
  have hcoeffs : ∀ n,
      (A - Polynomial.C c0 * d).coeff n = 0 ∧
      (Polynomial.X * B - Polynomial.C c1 * d).coeff n = 0 ∧
      (B - Polynomial.C c2 * d).coeff n = 0 ∧
      (Polynomial.C c3 * d).coeff n = 0 := by
    intro n
    have hn := congrArg (fun p : Polynomial L => p.coeff n) hpoly4
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_map,
      Polynomial.coeff_zero] at hn
    exact linIndep_L hn
  have hA_eq : A = Polynomial.C c0 * d :=
    sub_eq_zero.1 (Polynomial.ext fun n => (hcoeffs n).1)
  have hXB_eq : Polynomial.X * B = Polynomial.C c1 * d :=
    sub_eq_zero.1 (Polynomial.ext fun n => (hcoeffs n).2.1)
  have hB_eq : B = Polynomial.C c2 * d :=
    sub_eq_zero.1 (Polynomial.ext fun n => (hcoeffs n).2.2.1)
  have hc2_mul : (Polynomial.C c2 * Polynomial.X - Polynomial.C c1) * d = 0 := by
    rw [sub_mul, mul_assoc, mul_comm Polynomial.X d, ← mul_assoc, ← hB_eq,
      mul_comm B Polynomial.X, hXB_eq, sub_self]
  have hc21 : Polynomial.C c2 * Polynomial.X - Polynomial.C c1 = 0 :=
    (mul_eq_zero.1 hc2_mul).resolve_right hd_ne
  have hc2_zero : c2 = 0 := by
    have h1 := congrArg (fun p : Polynomial k => p.coeff 1) hc21
    simpa [Polynomial.coeff_C_mul] using h1
  have hB0 : B = 0 := by rw [hB_eq, hc2_zero, map_zero, zero_mul]
  have hb0 : b = 0 := RatFunc.num_eq_zero_iff.1 ((mul_eq_zero.1 hB0).resolve_right a.denom_ne_zero)
  have ha_num : a.num = Polynomial.C c0 * a.denom := by
    have he := hA_eq
    dsimp [A, d] at he
    rw [← mul_assoc] at he
    exact mul_right_cancel₀ b.denom_ne_zero he
  have ha_eq : a = RatFunc.C c0 := by
    rw [← RatFunc.num_div_denom a, ha_num, map_mul, RatFunc.algebraMap_C]
    field_simp [hda]
  refine ⟨c0, ?_⟩
  rw [hx_ab, ha_eq, hb0, map_zero, zero_mul, add_zero, IsScalarTower.algebraMap_apply k R0 K,
    RatFunc.algebraMap_eq_C]

end OMA.P_mo_131903

theorem OMA.solution : type_of% @OMA.S_mo_131903.main := by
  refine ⟨OMA.P_mo_131903.k, OMA.P_mo_131903.K, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_131903.purely_transcendental, OMA.P_mo_131903.not_geometrically_reduced⟩
