import OMAStatements.S_mo_409547
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_409547
open scoped nonZeroDivisors

namespace OMA.S_mo_409547

private theorem dvd_eval {f : Form} {d : ℤ} :
    (∀ x y : ℤ, d ∣ f.eval x y) ↔ d ∣ f.a ∧ d ∣ f.b ∧ d ∣ f.c := by
  constructor
  · intro h
    have ha : d ∣ f.a := by simpa [Form.eval] using h 1 0
    have hc : d ∣ f.c := by simpa [Form.eval] using h 0 1
    have hb := dvd_sub (dvd_sub (h 1 1) ha) hc
    have he : f.eval 1 1 - f.a - f.c = f.b := by unfold Form.eval; ring
    exact ⟨ha, he ▸ hb, hc⟩
  · rintro ⟨ha, hb, hc⟩ x y
    exact dvd_add (dvd_add (ha.mul_right _) ((hb.mul_right _).mul_right _)) (hc.mul_right _)

private def transform (f : Form) (p q r s : ℤ) : Form :=
  ⟨f.eval p r, 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s, f.eval q s⟩

private theorem transform_eval (f : Form) (p q r s x y : ℤ) :
    (transform f p q r s).eval x y = f.eval (p * x + q * y) (r * x + s * y) := by
  simp only [transform, Form.eval]
  ring

private theorem transform_discr (f : Form) (p q r s : ℤ) :
    (transform f p q r s).discr = f.discr * (p * s - q * r) ^ 2 := by
  simp only [transform, Form.eval, Form.discr]
  ring

private theorem transform_primitive {f : Form} (hf : f.Primitive) {p q r s : ℤ}
    (hd : p * s - q * r = 1) : (transform f p q r s).Primitive := by
  intro d ha hb hc
  have hx := dvd_eval.mpr ⟨ha, hb, hc⟩
  have h : ∀ x y : ℤ, d ∣ f.eval x y := by
    intro x y
    specialize hx (s * x - q * y) (-r * x + p * y)
    rw [transform_eval] at hx
    have h1 : p * (s * x - q * y) + q * (-r * x + p * y) = x := by
      linear_combination x * hd
    have h2 : r * (s * x - q * y) + s * (-r * x + p * y) = y := by
      linear_combination y * hd
    simpa only [h1, h2] using hx
  have coeffs := dvd_eval.mp h
  exact hf d coeffs.1 coeffs.2.1 coeffs.2.2

private theorem norm_pos {K : Type*} [Field K] [NumberField K] {D : ℤ}
    {σ : K →+* ℂ} {I : FracIdeal K} {u v : K} {f : Form}
    (h : Associated D σ I u v f) : 0 < (FractionalIdeal.absNorm I : ℝ) := by
  have hu : σ u ≠ 0 := by
    intro he
    have := h.oriented
    simp [area, he] at this
  have hn := Complex.normSq_pos.mpr hu
  have he := h.norm_eq 1 0
  simp [Form.eval] at he
  rw [he] at hn
  have ha : (0 : ℝ) < f.a := by exact_mod_cast h.leading_pos
  exact pos_of_mul_pos_left hn ha.le

private theorem area_change (u v : ℂ) (p q r s : ℤ) :
    area ((p : ℂ) * u - (r : ℂ) * v) (-(q : ℂ) * u + (s : ℂ) * v) =
      ((p : ℝ) * s - (q : ℝ) * r) * area u v := by
  simp only [area, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.neg_re, Complex.neg_im]
  ring

private theorem rebase {K : Type*} [Field K] [NumberField K] {D : ℤ}
    {σ : K →+* ℂ} {I : FracIdeal K} {u v : K} {f : Form}
    (h : Associated D σ I u v f) {p q r s : ℤ} (hd : p * s - q * r = 1) :
    Associated D σ I ((p : K) * u - (r : K) * v) (-(q : K) * u + (s : K) * v)
      (transform f p q r s) := by
  have form_change (x y : ℤ) :
      (x : K) * ((p : K) * u - (r : K) * v) -
        (y : K) * (-(q : K) * u + (s : K) * v) =
      ((p * x + q * y : ℤ) : K) * u - ((r * x + s * y : ℤ) : K) * v := by
    push_cast
    ring
  have ho : 0 < area (σ ((p : K) * u - (r : K) * v)) (σ (-(q : K) * u + (s : K) * v)) := by
    simp only [map_sub, map_add, map_mul, map_neg, map_intCast, area_change]
    have hdR : (p : ℝ) * s - (q : ℝ) * r = 1 := by exact_mod_cast hd
    simpa [hdR] using h.oriented
  have hn (x y : ℤ) := h.norm_eq (p * x + q * y) (r * x + s * y)
  refine ⟨?_, ho, ?_, ?_, transform_primitive h.primitive hd, ?_⟩
  · intro z
    rw [h.spans z]
    constructor
    · rintro ⟨x, y, hz⟩
      refine ⟨s * x - q * y, -r * x + p * y, ?_⟩
      rw [form_change]
      have h1 : p * (s * x - q * y) + q * (-r * x + p * y) = x := by
        linear_combination x * hd
      have h2 : r * (s * x - q * y) + s * (-r * x + p * y) = y := by
        linear_combination y * hd
      simpa only [h1, h2] using hz
    · rintro ⟨x, y, hz⟩
      exact ⟨p * x + q * y, r * x + s * y, hz.trans (form_change x y)⟩
  · have hu : σ ((p : K) * u - (r : K) * v) ≠ 0 := by
      intro he
      simp [area, he] at ho
    have hpos := Complex.normSq_pos.mpr hu
    have he : Complex.normSq (σ ((p : K) * u - (r : K) * v)) =
        (FractionalIdeal.absNorm I : ℝ) * (f.eval p r : ℝ) := by simpa using hn 1 0
    rw [he] at hpos
    exact_mod_cast (pos_of_mul_pos_right hpos (norm_pos h).le)
  · simp [transform_discr, hd, h.discriminant]
  · intro x y
    rw [form_change, transform_eval]
    exact hn x y

private theorem coprime_leading (f : Form) (hf : f.Primitive) {m : ℕ} (hm : m ≠ 0) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧ m.Coprime (f.eval p r).natAbs := by
  classical
  -- Each prime permits one of the vectors (1,0), (0,1), (1,1).
  -- The first column (1 + X*Y,Y) realizes all three and has a determinant-one completion.
  let t := m.primeFactors
  let x (l : ℕ) : ℕ := if ¬ (l : ℤ) ∣ f.a then 0 else if ¬ (l : ℤ) ∣ f.c then l - 1 else 0
  let y (l : ℕ) : ℕ := if ¬ (l : ℤ) ∣ f.a then 0 else 1
  have hnonzero : ∀ l ∈ t, l ≠ 0 := fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero
  have hpair : Set.Pairwise (t : Set ℕ) (fun a b => a.Coprime b) := by
    intro a ha b hb hab
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab
  obtain ⟨X, hX⟩ := Nat.chineseRemainderOfFinset x id t hnonzero hpair
  obtain ⟨Y, hY⟩ := Nat.chineseRemainderOfFinset y id t hnonzero hpair
  refine ⟨1 + (X : ℤ) * Y, (X : ℤ), (Y : ℤ), 1, by ring, ?_⟩
  by_contra h
  obtain ⟨l, hl, hlm, hld⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hlt : l ∈ t := hl.mem_primeFactors hlm hm
  have hXd : (X : ZMod l) = (x l : ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hX l hlt)
  have hYd : (Y : ZMod l) = (y l : ℕ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hY l hlt)
  have hld' : (l : ℤ) ∣ f.eval (1 + (X : ℤ) * Y) Y := by
    exact Int.natCast_dvd.mpr hld
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hld'
  push_cast [Form.eval] at he
  rw [hXd, hYd] at he
  by_cases ha : (l : ℤ) ∣ f.a
  · by_cases hc : (l : ℤ) ∣ f.c
    · have hb : ¬ (l : ℤ) ∣ f.b := by
        intro hdb
        have hu := Int.isUnit_iff.mp (hf l ha hdb hc)
        have hl₁ := hl.one_lt
        omega
      have ha0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr ha
      have hc0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hc
      simp [x, y, ha, hc, ha0, hc0] at he
      exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp he)
    · have hs : ((l - 1 : ℕ) : ZMod l) = -1 := by
        rw [Nat.cast_sub hl.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
      simp [x, y, ha, hc, hs] at he
      exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp he)
  · simp [x, y, ha] at he
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp he)

private theorem middle_terms {D B : ℤ} {f : Form} (hf : f.discr = D)
    (h : B ≡ f.b [ZMOD 2 * f.a]) :
    ∃ k : ℤ, B = f.b + 2 * f.a * k ∧
      B ^ 2 - D = 4 * f.a * (f.c + f.b * k + f.a * k ^ 2) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp h.symm
  refine ⟨k, hk, ?_⟩
  rw [hk]
  unfold Form.discr at hf
  linear_combination hf

private theorem square_mod_four {D B : ℤ} {f : Form} (hf : f.discr = D)
    (h : B ≡ f.b [ZMOD 2 * f.a]) : B ^ 2 ≡ D [ZMOD 4 * f.a] := by
  obtain ⟨k, _, hk⟩ := middle_terms hf h
  exact (Int.modEq_iff_dvd.mpr ⟨_, hk⟩).symm

private theorem exists_unique_middle {D : ℤ} {f g : Form} (hf : f.discr = D)
    (hg : g.discr = D) (ha : 0 < f.a) (hc : 0 < g.a) (hcop : f.a.natAbs.Coprime g.a.natAbs) :
    ∃! B, Middle D f g B := by
  have hpar {j : Form} (hj : j.discr = D) : (j.b : ZMod 2) = (D : ZMod 2) := by
    unfold Form.discr at hj
    have he := congrArg (Int.cast : ℤ → ZMod 2) hj
    push_cast at he
    have hfour : (4 : ZMod 2) = 0 := by decide
    have hsq (z : ZMod 2) : z ^ 2 = z := by decide +revert
    simpa [hfour, hsq] using he
  have ht : (2 : ℤ) ∣ g.b - f.b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    rw [hpar hf, hpar hg, sub_self]
  obtain ⟨t, ht⟩ := ht
  have hbez : f.a * f.a.gcdA g.a + g.a * f.a.gcdB g.a = 1 := by
    have h := Int.gcd_eq_gcd_ab f.a g.a
    rw [Int.gcd_def, hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let B₀ := f.b + 2 * f.a * (f.a.gcdA g.a * t)
  have h₁ : B₀ ≡ f.b [ZMOD 2 * f.a] :=
    (Int.modEq_iff_add_fac.mpr ⟨_, rfl⟩).symm
  have h₂ : B₀ ≡ g.b [ZMOD 2 * g.a] := by
    apply (Int.modEq_iff_add_fac.mpr ⟨-(f.a.gcdB g.a * t), ?_⟩).symm
    dsimp [B₀]
    linear_combination 2 * t * hbez - ht
  let M := 2 * f.a * g.a
  have hM : 0 < M := by dsimp [M]; positivity
  have hMa : 2 * f.a ∣ M := ⟨g.a, rfl⟩
  have hMc : 2 * g.a ∣ M := ⟨f.a, by dsimp [M]; ring⟩
  have hred := Int.mod_modEq B₀ M
  have hB₁ := (hred.of_dvd hMa).trans h₁
  have hB₂ := (hred.of_dvd hMc).trans h₂
  refine ⟨B₀ % M, ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM, hB₁, hB₂, ?_⟩, ?_⟩
  · have hs₁ := square_mod_four hf hB₁
    have hs₂ := square_mod_four hg hB₂
    have h₁' : 4 * f.a ∣ (B₀ % M) ^ 2 - D := hs₁.symm.dvd
    have h₂' : 4 * g.a ∣ (B₀ % M) ^ 2 - D := hs₂.symm.dvd
    obtain ⟨k, hk⟩ := h₁'
    rw [hk] at h₂'
    have hdiv : g.a ∣ f.a * k := by
      apply (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp
      simpa only [mul_assoc] using h₂'
    have hgcd : Int.gcd g.a f.a = 1 := hcop.symm.gcd_eq_one
    obtain ⟨b, hb⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdiv hgcd
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-b, by linear_combination -hk - 4 * f.a * hb⟩
  · intro B hB
    have h₁' := (hB.2.2.1.trans hB₁.symm).symm.dvd
    have h₂' := (hB.2.2.2.1.trans hB₂.symm).symm.dvd
    obtain ⟨k, hk⟩ := h₁'
    rw [hk] at h₂'
    have hdiv : g.a ∣ f.a * k := by
      apply (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp
      simpa only [mul_assoc] using h₂'
    have hgcd : Int.gcd g.a f.a = 1 := hcop.symm.gcd_eq_one
    obtain ⟨b, hb⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdiv hgcd
    have hcong : B₀ % M ≡ B [ZMOD M] := Int.modEq_iff_dvd.mpr
      ⟨b, by dsimp [M]; linear_combination hk + 2 * f.a * hb⟩
    have hB_eq : B % M = B := Int.emod_eq_of_lt hB.1 hB.2.1
    have hR_eq : (B₀ % M) % M = B₀ % M := Int.emod_emod _ _
    exact (hR_eq.symm.trans (hcong.eq.trans hB_eq)).symm


private noncomputable def beta (D B : ℤ) : ℂ :=
  ⟨-(B : ℝ) / 2, Real.sqrt (-(D : ℝ)) / 2⟩

private theorem beta_sq (D B A C : ℤ) (hD : D < 0) (hC : B ^ 2 - D = 4 * A * C) :
    beta D B * beta D B = -(B : ℂ) * beta D B - (A : ℂ) * C := by
  have hs := Real.sq_sqrt (by exact_mod_cast (neg_nonneg.mpr hD.le) : (0 : ℝ) ≤ -(D : ℝ))
  have hC' : (B : ℝ) ^ 2 - D = 4 * (A : ℝ) * C := by exact_mod_cast hC
  apply Complex.ext
  · simp only [beta, Complex.mul_re, Complex.sub_re, Complex.intCast_re, Complex.intCast_im,
      Complex.neg_re, Complex.neg_im]
    linear_combination -(hC' + hs) / 4
  · simp only [beta, Complex.mul_im, Complex.sub_im, Complex.intCast_re, Complex.intCast_im,
      Complex.neg_re, Complex.neg_im]
    ring

-- The discriminant and the orientation fix the imaginary part of the ratio of basis vectors.
private theorem basis_shape {K : Type*} [Field K] [NumberField K] {D : ℤ}
    {σ : K →+* ℂ} {I : FracIdeal K} {u v : K} {f : Form}
    (h : Associated D σ I u v f) (hD : D < 0) :
    (f.a : ℂ) * σ v = σ u * beta D f.b := by
  let N : ℝ := FractionalIdeal.absNorm I
  have hN : 0 < N := norm_pos h
  have hs0 : 0 ≤ -(D : ℝ) := by exact_mod_cast neg_nonneg.mpr hD.le
  have hs := Real.sq_sqrt hs0
  have ha : Complex.normSq (σ u) = N * f.a := by simpa [Form.eval] using h.norm_eq 1 0
  have hc : Complex.normSq (σ v) = N * f.c := by simpa [Form.eval] using h.norm_eq 0 1
  have habc : Complex.normSq (σ u - σ v) = N * ((f.a : ℝ) + f.b + f.c) := by
    simpa [Form.eval] using h.norm_eq 1 1
  have hd : (f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * f.c = D := by
    exact_mod_cast (show f.b ^ 2 - 4 * f.a * f.c = D from h.discriminant)
  let dot := (σ u).re * (σ v).re + (σ u).im * (σ v).im
  have hdot : dot = -(N * f.b) / 2 := by
    rw [Complex.normSq_sub, ha, hc] at habc
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at habc
    dsimp [dot]
    linarith
  have harea_sq : area (σ u) (σ v) ^ 2 = (N * Real.sqrt (-(D : ℝ)) / 2) ^ 2 := by
    calc
      _ = Complex.normSq (σ u) * Complex.normSq (σ v) - dot ^ 2 := by
        simp only [Complex.normSq_apply, dot, area]
        ring
      _ = _ := by rw [ha, hc, hdot]; linear_combination -(N ^ 2 / 4) * (hd + hs)
  have harea : area (σ u) (σ v) = N * Real.sqrt (-(D : ℝ)) / 2 := by
    have hpos := h.oriented
    have hnonneg : 0 ≤ N * Real.sqrt (-(D : ℝ)) / 2 := by positivity
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp harea_sq).resolve_right (by linarith)
  simp only [Complex.normSq_apply] at ha
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, beta, zero_mul, sub_zero]
    apply mul_left_cancel₀ hN.ne'
    dsimp [dot] at hdot
    unfold area at harea
    linear_combination -(σ v).re * ha + (σ u).re * hdot - (σ u).im * harea
  · simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, beta, zero_mul, add_zero]
    apply mul_left_cancel₀ hN.ne'
    dsimp [dot] at hdot
    unfold area at harea
    linear_combination -(σ v).im * ha + (σ u).im * hdot + (σ u).re * harea

private theorem adjust_basis {K : Type*} [Field K] [NumberField K] {D B k : ℤ}
    {σ : K →+* ℂ} {I : FracIdeal K} {u v : K} {f : Form}
    (h : Associated D σ I u v f) (hD : D < 0) (hk : B = f.b + 2 * f.a * k) :
    (∀ z : K, z ∈ I ↔ ∃ x y : ℤ, z = (x : K) * u - (y : K) * (v - (k : K) * u)) ∧
    (f.a : ℂ) * σ (v - (k : K) * u) = σ u * beta D B := by
  constructor
  · intro z
    have h' := rebase h (p := 1) (q := k) (r := 0) (s := 1) (by ring)
    simpa [sub_eq_add_neg, neg_mul, add_comm] using h'.spans z
  · have hshape := basis_shape h hD
    simp only [map_sub, map_mul, map_intCast]
    have hβ : beta D B = beta D f.b - (f.a : ℂ) * (k : ℂ) := by
      apply Complex.ext
      · simp only [beta, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          mul_zero, sub_zero]
        have hk' : (B : ℝ) = f.b + 2 * (f.a : ℝ) * k := by exact_mod_cast hk
        linarith
      · simp [beta, Complex.mul_im]
    rw [hβ]
    linear_combination hshape

private theorem product_primitive {B C : ℤ} {f g : Form}
    (hf : f.Primitive) (hg : g.Primitive)
    {k l : ℤ} (hk : B = f.b + 2 * f.a * k) (hl : B = g.b + 2 * g.a * l)
    (hfC : g.a * C = f.c + f.b * k + f.a * k ^ 2)
    (hgC : f.a * C = g.c + g.b * l + g.a * l ^ 2) :
    (Form.mk (f.a * g.a) B C).Primitive := by
  intro d ha hb hc
  by_cases hd : d.natAbs = 1
  · exact Int.isUnit_iff_natAbs_eq.mpr hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have hpd' : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpa : (p : ℤ) ∣ f.a * g.a := dvd_trans hpd' ha
  have hpb : (p : ℤ) ∣ B := dvd_trans hpd' hb
  have hpc : (p : ℤ) ∣ C := dvd_trans hpd' hc
  have hu {f g : Form} {k : ℤ} (hf : f.Primitive)
      (hk : B = f.b + 2 * f.a * k) (hfC : g.a * C = f.c + f.b * k + f.a * k ^ 2)
      (ha' : (p : ℤ) ∣ f.a) : False := by
    have hb' : (p : ℤ) ∣ f.b := by
      have he : f.b = B - 2 * f.a * k := by rw [hk]; ring
      rw [he]
      exact dvd_sub hpb ((ha'.mul_left 2).mul_right k)
    have hc' : (p : ℤ) ∣ f.c := by
      have he : f.c = g.a * C - f.b * k - f.a * k ^ 2 := by rw [hfC]; ring
      rw [he]
      exact dvd_sub (dvd_sub (hpc.mul_left _) (hb'.mul_right _)) (ha'.mul_right _)
    have := Int.isUnit_iff_natAbs_eq.mp (hf p ha' hb' hc')
    exact hp.ne_one (by simpa using this)
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact False.elim ((hp'.dvd_mul.mp hpa).elim (hu hf hk hfC) (hu hg hl hgC))

private theorem same_ideal_equivalent {K : Type*} [Field K] [NumberField K] {D : ℤ}
    {σ : K →+* ℂ} {I : FracIdeal K} {u v U V : K} {f g : Form}
    (hf : Associated D σ I u v f) (hg : Associated D σ I U V g) :
    ProperEquivalent f g := by
  have mu : u ∈ I := (hf.spans u).mpr ⟨1, 0, by simp⟩
  have mv : v ∈ I := (hf.spans v).mpr ⟨0, -1, by simp⟩
  have mU : U ∈ I := (hg.spans U).mpr ⟨1, 0, by simp⟩
  have mV : V ∈ I := (hg.spans V).mpr ⟨0, -1, by simp⟩
  obtain ⟨p, r, hp⟩ := (hf.spans U).mp mU
  obtain ⟨q₀, s₀, hq₀⟩ := (hf.spans V).mp mV
  obtain ⟨p', r', hp'⟩ := (hg.spans u).mp mu
  obtain ⟨q₀', s₀', hq₀'⟩ := (hg.spans v).mp mv
  let q := -q₀
  let s := -s₀
  let q' := -q₀'
  let s' := -s₀'
  have hq : V = -(q : K) * u + (s : K) * v := by
    rw [hq₀]
    push_cast [q, s]
    ring
  have hq' : v = -(q' : K) * U + (s' : K) * V := by
    rw [hq₀']
    push_cast [q', s']
    ring
  have harea : area (σ U) (σ V) = ((p : ℝ) * s - (q : ℝ) * r) * area (σ u) (σ v) := by
    simp only [hp, hq, map_sub, map_add, map_mul, map_neg, map_intCast, area_change]
  have harea' : area (σ u) (σ v) = ((p' : ℝ) * s' - (q' : ℝ) * r') * area (σ U) (σ V) := by
    simp only [hp', hq', map_sub, map_add, map_mul, map_neg, map_intCast, area_change]
  have hdet : 0 < p * s - q * r := by
    have hpos := hg.oriented
    rw [harea] at hpos
    exact_mod_cast (pos_of_mul_pos_left hpos hf.oriented.le)
  have hdet' : 0 < p' * s' - q' * r' := by
    have hpos := hf.oriented
    rw [harea'] at hpos
    exact_mod_cast (pos_of_mul_pos_left hpos hg.oriented.le)
  have hprodR : ((p' : ℝ) * s' - (q' : ℝ) * r') * ((p : ℝ) * s - (q : ℝ) * r) = 1 := by
    rw [harea, ← mul_assoc] at harea'
    have he : (1 : ℝ) * area (σ u) (σ v) =
        (((p' : ℝ) * s' - (q' : ℝ) * r') * ((p : ℝ) * s - (q : ℝ) * r)) *
          area (σ u) (σ v) := by simpa only [one_mul] using harea'
    exact (mul_right_cancel₀ hf.oriented.ne' he).symm
  have hprod : (p' * s' - q' * r') * (p * s - q * r) = 1 := by exact_mod_cast hprodR
  have hOne : p * s - q * r = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with h | h
    · exact h.2
    · omega
  refine ⟨p, q, r, s, hOne, fun x y => ?_⟩
  have he : (x : K) * U - (y : K) * V =
      ((p * x + q * y : ℤ) : K) * u - ((r * x + s * y : ℤ) : K) * v := by
    rw [hp, hq]
    push_cast
    ring
  have h1 := hg.norm_eq x y
  rw [he, hf.norm_eq] at h1
  exact_mod_cast (mul_left_cancel₀ (norm_pos hf).ne' h1.symm)


private theorem product_basis {K : Type*} [Field K] [NumberField K]
    {I J : FracIdeal K} {u v w z U V : K} {a a' B C m n : ℤ}
    (hI : ∀ t : K, t ∈ I ↔ ∃ x y : ℤ, t = (x : K) * u - (y : K) * v)
    (hJ : ∀ t : K, t ∈ J ↔ ∃ x y : ℤ, t = (x : K) * w - (y : K) * z)
    (hU : U = u * w) (hV : V = (m : K) * (v * w) + (n : K) * (u * z))
    (hvw : v * w = (a' : K) * V) (huz : u * z = (a : K) * V)
    (hvz : v * z = -(B : K) * V - (C : K) * U) :
    ∀ t : K, t ∈ I * J ↔ ∃ x y : ℤ, t = (x : K) * U - (y : K) * V := by
  let P : Submodule ℤ K := Submodule.span ℤ ({U, V} : Set K)
  have hP (t : K) : t ∈ P ↔ ∃ x y : ℤ, t = (x : K) * U - (y : K) * V := by
    simp only [P, Submodule.mem_span_pair, zsmul_eq_mul]
    constructor
    · rintro ⟨x, y, rfl⟩
      exact ⟨x, -y, by push_cast; ring⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨x, -y, by push_cast; ring⟩
  let I₀ := (I : Submodule (NumberField.RingOfIntegers K) K).restrictScalars ℤ
  let J₀ := (J : Submodule (NumberField.RingOfIntegers K) K).restrictScalars ℤ
  have he : ((I * J : FracIdeal K) : Submodule (NumberField.RingOfIntegers K) K).restrictScalars ℤ =
      I₀ * J₀ := by
    rw [FractionalIdeal.coe_mul, Submodule.restrictScalars_mul]
  have hle : I₀ * J₀ ≤ P := by
    apply Submodule.mul_le.mpr
    intro a₁ ha₁ a₂ ha₂
    obtain ⟨x, y, rfl⟩ := (hI a₁).mp ha₁
    obtain ⟨x', y', rfl⟩ := (hJ a₂).mp ha₂
    apply (hP _).mpr
    refine ⟨x * x' - y * y' * C, x * y' * a + y * x' * a' + y * y' * B, ?_⟩
    push_cast
    calc
      _ = (x : K) * x' * (u * w) - (x : K) * y' * (u * z) -
            (y : K) * x' * (v * w) + (y : K) * y' * (v * z) := by ring
      _ = _ := by rw [← hU, huz, hvw, hvz]; ring
  have hge : P ≤ I₀ * J₀ := by
    apply Submodule.span_le.mpr
    intro t ht
    have hu : u ∈ I₀ := (hI u).mpr ⟨1, 0, by simp⟩
    have hv : v ∈ I₀ := (hI v).mpr ⟨0, -1, by simp⟩
    have hw : w ∈ J₀ := (hJ w).mpr ⟨1, 0, by simp⟩
    have hz : z ∈ J₀ := (hJ z).mpr ⟨0, -1, by simp⟩
    rcases (show t = U ∨ t = V from by simpa using ht) with rfl | rfl
    · rw [hU]
      exact Submodule.mul_mem_mul hu hw
    · rw [hV]
      exact (I₀ * J₀).add_mem
        (by simpa only [zsmul_eq_mul] using (I₀ * J₀).smul_mem m (Submodule.mul_mem_mul hv hw))
        (by simpa only [zsmul_eq_mul] using (I₀ * J₀).smul_mem n (Submodule.mul_mem_mul hu hz))
  intro t
  change t ∈ ((I * J : FracIdeal K) : Submodule (NumberField.RingOfIntegers K) K).restrictScalars ℤ ↔ _
  rw [he, le_antisymm hle hge, hP]

private theorem compose_basis {K : Type*} [Field K] [NumberField K] {D B : ℤ}
    {σ : K →+* ℂ} {I J : FracIdeal K} {u v w z : K} {f g : Form}
    (hD : D < 0) (hf : Associated D σ I u v f) (hg : Associated D σ J w z g)
    (hcop : f.a.natAbs.Coprime g.a.natAbs) (hB : Middle D f g B) :
    ∃ U V : K, Associated D σ (I * J) U V (composed D f g B) := by
  let A : ℤ := f.a * g.a
  let C : ℤ := (B ^ 2 - D) / (4 * f.a * g.a)
  have ha := hf.leading_pos
  have ha' := hg.leading_pos
  have hA : 0 < A := mul_pos ha ha'
  have hdiv : 4 * f.a * g.a ∣ B ^ 2 - D := hB.2.2.2.2.symm.dvd
  have hC : B ^ 2 - D = 4 * A * C := by
    have h := Int.ediv_mul_cancel hdiv
    dsimp [A, C]
    linear_combination -h
  obtain ⟨k, hk, hkC⟩ := middle_terms hf.discriminant hB.2.2.1
  obtain ⟨l, hl, hlC⟩ := middle_terms hg.discriminant hB.2.2.2.1
  have hkC' : g.a * C = f.c + f.b * k + f.a * k ^ 2 := by
    apply mul_left_cancel₀ (show 4 * f.a ≠ 0 by positivity)
    dsimp [A] at hC
    linear_combination hkC - hC
  have hlC' : f.a * C = g.c + g.b * l + g.a * l ^ 2 := by
    apply mul_left_cancel₀ (show 4 * g.a ≠ 0 by positivity)
    dsimp [A] at hC
    linear_combination hlC - hC
  let v₀ := v - (k : K) * u
  let z₀ := z - (l : K) * w
  obtain ⟨hI, hv₀⟩ := adjust_basis hf hD hk
  obtain ⟨hJ, hz₀⟩ := adjust_basis hg hD hl
  let m := g.a.gcdA f.a
  let n := g.a.gcdB f.a
  have hbez : g.a * m + f.a * n = 1 := by
    have h := Int.gcd_eq_gcd_ab g.a f.a
    rw [Int.gcd_def, hcop.symm.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hbezC : (g.a : ℂ) * m + (f.a : ℂ) * n = 1 := by exact_mod_cast hbez
  -- The two shifted second basis vectors have the same numerator in the complex embedding.
  -- Bézout's identity gives the second generator of the product lattice.
  let U := u * w
  let V := (m : K) * (v₀ * w) + (n : K) * (u * z₀)
  let β := beta D B
  have hAZ : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hAe : (A : ℂ) = (f.a : ℂ) * g.a := by simp [A]
  have hV : (A : ℂ) * σ V = σ U * β := by
    rw [hAe]
    simp only [U, V, map_add, map_mul, map_intCast]
    linear_combination (g.a : ℂ) * (m : ℂ) * σ w * hv₀ +
      (f.a : ℂ) * (n : ℂ) * σ u * hz₀ + (σ u * σ w * β) * hbezC
  have hUw : σ U = σ u * σ w := map_mul σ u w
  have hV' := hV
  rw [hAe, hUw] at hV'
  have hvw : v₀ * w = (g.a : K) * V := by
    apply σ.injective
    simp only [map_mul, map_intCast]
    apply mul_left_cancel₀ hAZ
    rw [hAe]
    linear_combination (g.a : ℂ) * σ w * hv₀ - (g.a : ℂ) * hV'
  have huz : u * z₀ = (f.a : K) * V := by
    apply σ.injective
    simp only [map_mul, map_intCast]
    apply mul_left_cancel₀ hAZ
    rw [hAe]
    linear_combination (f.a : ℂ) * σ u * hz₀ - (f.a : ℂ) * hV'
  have hvz : v₀ * z₀ = -(B : K) * V - (C : K) * U := by
    apply σ.injective
    simp only [map_mul, map_intCast, map_neg, map_sub]
    apply mul_left_cancel₀ hAZ
    have hβ := beta_sq D B A C hD hC
    have h1 : (A : ℂ) * (σ v₀ * σ z₀) = σ U * (β * β) := by
      rw [hAe, hUw]
      calc
        _ = ((f.a : ℂ) * σ v₀) * ((g.a : ℂ) * σ z₀) := by ring
        _ = _ := by rw [hv₀, hz₀]; ring
    linear_combination h1 + σ U * hβ + (B : ℂ) * hV
  have hN : (FractionalIdeal.absNorm (I * J) : ℝ) =
      (FractionalIdeal.absNorm I : ℝ) * (FractionalIdeal.absNorm J : ℝ) := by
    rw [map_mul, Rat.cast_mul]
  have hUn : Complex.normSq (σ U) = (FractionalIdeal.absNorm (I * J) : ℝ) * (A : ℝ) := by
    have hn₁ : Complex.normSq (σ u) = (FractionalIdeal.absNorm I : ℝ) * f.a := by
      simpa [Form.eval] using hf.norm_eq 1 0
    have hn₂ : Complex.normSq (σ w) = (FractionalIdeal.absNorm J : ℝ) * g.a := by
      simpa [Form.eval] using hg.norm_eq 1 0
    rw [hUw, Complex.normSq_mul, hn₁, hn₂, hN]
    push_cast [A]
    ring
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hUnpos : 0 < Complex.normSq (σ U) := by
    rw [hUn, hN]
    exact mul_pos (mul_pos (norm_pos hf) (norm_pos hg)) hAr
  have hβpos : 0 < β.im := by
    have hDr : (0 : ℝ) < -(D : ℝ) := by exact_mod_cast neg_pos.mpr hD
    exact div_pos (Real.sqrt_pos.2 hDr) (by norm_num)
  have harea : 0 < area (σ U) (σ V) := by
    have h1 := congrArg Complex.re hV
    have h2 := congrArg Complex.im hV
    simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, add_zero] at h1 h2
    have he : (A : ℝ) * area (σ U) (σ V) = Complex.normSq (σ U) * β.im := by
      simp only [area, Complex.normSq_apply]
      linear_combination (σ U).re * h2 - (σ U).im * h1
    have hp : 0 < (A : ℝ) * area (σ U) (σ V) := by
      rw [he]
      exact mul_pos hUnpos hβpos
    exact pos_of_mul_pos_right hp hAr.le
  have hd : (composed D f g B).discr = D := by
    change B ^ 2 - 4 * A * C = D
    linarith
  refine ⟨U, V, ⟨product_basis (m := m) (n := n) hI hJ rfl rfl hvw huz hvz, harea, hA, hd,
    product_primitive hf.primitive hg.primitive hk hl hkC' hlC', ?_⟩⟩
  intro x y
  let T : ℂ := (x : ℂ) * (A : ℂ) - (y : ℂ) * β
  have hform : (A : ℂ) * σ ((x : K) * U - (y : K) * V) = σ U * T := by
    simp only [T, map_sub, map_mul, map_intCast]
    linear_combination -(y : ℂ) * hV
  have hnorm := congrArg Complex.normSq hform
  rw [Complex.normSq_mul, Complex.normSq_mul, hUn] at hnorm
  have hAn : Complex.normSq (A : ℂ) = (A : ℝ) ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have hT : Complex.normSq T = (A : ℝ) * ((composed D f g B).eval x y : ℝ) := by
    have hDr : (0 : ℝ) ≤ -(D : ℝ) := by exact_mod_cast neg_nonneg.mpr hD.le
    have hs := Real.sq_sqrt hDr
    have hCr : (B : ℝ) ^ 2 - D = 4 * (A : ℝ) * C := by exact_mod_cast hC
    change Complex.normSq T = (A : ℝ) * ((A * x ^ 2 + B * x * y + C * y ^ 2 : ℤ) : ℝ)
    simp only [T, β, beta, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    push_cast
    linear_combination ((y : ℝ) ^ 2 / 4) * (hCr + hs)
  rw [hAn, hT] at hnorm
  apply mul_left_cancel₀ (pow_ne_zero 2 hAr.ne')
  linear_combination hnorm

end OMA.S_mo_409547

theorem OMA.solution : type_of% @OMA.S_mo_409547.main := by
  intro K _ _ degree D fieldDiscr hD σ I J u v u' v' f g hI hJ
  constructor
  · have hn : f.a.natAbs ≠ 0 := by simpa using hI.leading_pos.ne'
    obtain ⟨p, q, r, s, hd, hcop⟩ := coprime_leading g hJ.primitive hn
    exact ⟨_, _, transform g p q r s, rebase hJ hd,
      ⟨p, q, r, s, hd, transform_eval g p q r s⟩, hcop⟩
  · intro p q r s f' g' hf hg hcop
    obtain ⟨B, hB, huniq⟩ := exists_unique_middle
      hf.discriminant hg.discriminant hf.leading_pos hg.leading_pos hcop
    obtain ⟨U, V, hIJ⟩ := compose_basis hD hf hg hcop hB
    exact ⟨B, ⟨hB, ⟨U, V, hIJ⟩, fun _ _ _ h => same_ideal_equivalent hIJ h⟩,
      fun B' hB' => huniq B' hB'.1⟩
