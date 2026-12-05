import OMAStatements.S_mo_405101

/-!
Normalize the line to A c^n + B c^m = 1. Three distinct points make c algebraic
because the collinearity determinant vanishes at c and is nonzero at its inverse.

The finite places force c to have absolute value one as soon as there are four
points. An infinite place of largest modulus then confines the normalized
exponents to three strips. A quotient of consecutive differences bounds the
length of each strip after removing its first point.

When three exponent pairs are close in the height scale, the determinant of
their reciprocals is small at the infinite places. The product formula
precludes this. A finite grid of boxes in the strips gives the uniform bound.
-/

namespace Proof_S_mo_405101

open Finset
open scoped Real

abbrev Point := ℤ × ℤ

def OnLine {K : Type*} [Field K] (c A B : K) (p : Point) : Prop :=
  A * c ^ p.1 + B * c ^ p.2 = 1

def det3 {K : Type*} [Ring K] (x y u v : K) : K :=
  (x - 1) * (v - 1) - (u - 1) * (y - 1)

lemma first_inj {K : Type*} [Field K] {c A B : K}
    (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hB : B ≠ 0)
    {p q : Point} (hp : OnLine c A B p) (hq : OnLine c A B q)
    (h : p.1 = q.1) : p = q := by
  have h' : c ^ p.2 = c ^ q.2 := by
    apply (mul_right_inj' hB).mp
    unfold OnLine at hp hq
    rw [h] at hp
    linear_combination hp - hq
  exact Prod.ext h (hc h')

lemma swap_line {K : Type*} [Field K] {c A B : K} {p : Point}
    (hp : OnLine c A B p) : OnLine c B A p.swap := by
  unfold OnLine at *
  exact (add_comm _ _).trans hp

lemma rotate_line {K : Type*} [Field K] {c A B : K} (hc : c ≠ 0) (hB : B ≠ 0)
    {p : Point} (hp : OnLine c A B p) :
    OnLine c (B⁻¹) (-A / B) (-p.2, p.1 - p.2) := by
  unfold OnLine at *
  simp only [zpow_neg, zpow_sub₀ hc]
  field_simp [zpow_ne_zero _ hc]
  linear_combination -hp

lemma rotate_inj : Function.Injective (fun p : Point ↦ (-p.2, p.1 - p.2)) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp at h₁ h₂
  exact Prod.ext (by omega) (by omega)

lemma second_inj {K : Type*} [Field K] {c A B : K}
    (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hA : A ≠ 0)
    {p q : Point} (hp : OnLine c A B p) (hq : OnLine c A B q)
    (h : p.2 = q.2) : p = q :=
  Prod.swap_injective <| first_inj hc hA (swap_line hp) (swap_line hq) h

lemma diff_inj {K : Type*} [Field K] {c A B : K} (hc₀ : c ≠ 0)
    (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hB : B ≠ 0)
    {p q : Point} (hp : OnLine c A B p) (hq : OnLine c A B q)
    (h : p.1 - p.2 = q.1 - q.2) : p = q :=
  rotate_inj <| second_inj hc (inv_ne_zero hB) (rotate_line hc₀ hB hp)
    (rotate_line hc₀ hB hq) h

lemma relative_line {K : Type*} [Field K] {c A B : K} (hc : c ≠ 0)
    {p q : Point} (hq : OnLine c A B q) :
    OnLine c (A * c ^ p.1) (B * c ^ p.2) (q.1 - p.1, q.2 - p.2) := by
  unfold OnLine at hq ⊢
  convert hq using 1
  simp only [zpow_sub₀ hc]
  field_simp [zpow_ne_zero _ hc]

lemma det_zero {K : Type*} [Field K] {A B x y u v : K} (hB : B ≠ 0)
    (hp : A + B = 1) (hq : A*x + B*y = 1) (hr : A*u + B*v = 1) :
    det3 x y u v = 0 := by
  apply (mul_left_cancel₀ hB : B * _ = B * _ → _)
  unfold det3
  linear_combination (x - 1) * (hr - hp) - (u - 1) * (hq - hp)

/-- Coordinatewise reciprocation cannot preserve collinearity of three distinct points. -/
lemma det_inv_ne {K : Type*} [Field K] {A B x y u v : K} (hB : B ≠ 0)
    (hp : A + B = 1) (hq : A*x + B*y = 1) (hr : A*u + B*v = 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx1 : x ≠ 1) (hv1 : v ≠ 1) (hxu : x ≠ u) :
    det3 x⁻¹ y⁻¹ u⁻¹ v⁻¹ ≠ 0 := by
  intro h
  have h₀ := det_zero hB hp hq hr
  unfold det3 at h h₀
  field_simp at h
  have H : (x - 1) * (v - 1) * (u*y - x*v) = 0 := by
    linear_combination h - (x*v) * h₀
  have E : u*y - x*v = 0 :=
    (mul_eq_zero.mp H).resolve_left (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hv1))
  apply hxu
  linear_combination u * hq - x * hr - B * E

lemma relative_dets {K : Type*} [Field K] {c A B : K} (hc₀ : c ≠ 0)
    (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hA : A ≠ 0) (hB : B ≠ 0)
    {p q r : Point} (hp : OnLine c A B p) (hq : OnLine c A B q) (hr : OnLine c A B r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let x := c ^ (q.1 - p.1)
    let y := c ^ (q.2 - p.2)
    let u := c ^ (r.1 - p.1)
    let v := c ^ (r.2 - p.2)
    det3 x y u v = 0 ∧ det3 x⁻¹ y⁻¹ u⁻¹ v⁻¹ ≠ 0 := by
  dsimp
  have H := relative_line hc₀ (p := p) hp
  simp [OnLine] at H
  have Q := relative_line hc₀ (p := p) hq
  have R := relative_line hc₀ (p := p) hr
  unfold OnLine at Q R
  have B₀ : B * c ^ p.2 ≠ 0 := mul_ne_zero hB (zpow_ne_zero _ hc₀)
  refine ⟨det_zero B₀ H Q R, det_inv_ne B₀ H Q R
    (zpow_ne_zero _ hc₀) (zpow_ne_zero _ hc₀) (zpow_ne_zero _ hc₀) (zpow_ne_zero _ hc₀)
    ?_ ?_ ?_⟩
  · intro he
    rw [← zpow_zero c] at he
    exact hpq (first_inj hc hB hp hq (by have := hc he; omega))
  · intro he
    rw [← zpow_zero c] at he
    exact hpr (second_inj hc hA hp hr (by have := hc he; omega))
  · intro he
    exact hqr (first_inj hc hB hq hr (by have := hc he; omega))

open Polynomial in
lemma integral_of_dets (c : ℝ) (hc : c ≠ 0) (a b d e : ℤ)
    (h : det3 (c^a) (c^b) (c^d) (c^e) = 0)
    (h' : det3 (c^a)⁻¹ (c^b)⁻¹ (c^d)⁻¹ (c^e)⁻¹ ≠ 0) : IsIntegral ℚ c := by
  let k : ℕ := a.natAbs + b.natAbs + d.natAbs + e.natAbs
  let f (i : ℤ) : ℚ[X] := X ^ (i + k).toNat - X ^ k
  let P := f a * f e - f d * f b
  have F (i : ℤ) (hi : 0 ≤ i + (k : ℤ)) (t : ℝ) (ht : t ≠ 0) :
      (f i).eval₂ (algebraMap ℚ ℝ) t = t ^ k * (t ^ i - 1) := by
    simp only [f, eval₂_sub, eval₂_pow, eval₂_X]
    rw [← zpow_natCast t (i + k).toNat, Int.toNat_of_nonneg hi, zpow_add₀ ht, zpow_natCast]
    ring
  have ha : 0 ≤ a + (k : ℤ) := by dsimp [k]; omega
  have hb : 0 ≤ b + (k : ℤ) := by dsimp [k]; omega
  have hd : 0 ≤ d + (k : ℤ) := by dsimp [k]; omega
  have he : 0 ≤ e + (k : ℤ) := by dsimp [k]; omega
  have E (t : ℝ) (ht : t ≠ 0) :
      P.eval₂ (algebraMap ℚ ℝ) t = (t ^ k)^2 * det3 (t^a) (t^b) (t^d) (t^e) := by
    simp only [P, eval₂_sub, eval₂_mul, F _ ha t ht, F _ hb t ht, F _ hd t ht,
      F _ he t ht, det3]
    ring
  apply (isAlgebraic_iff_isIntegral).mp
  refine ⟨P, ?_, ?_⟩
  · intro hp
    have h₀ := E c⁻¹ (inv_ne_zero hc)
    rw [hp, eval₂_zero] at h₀
    simp only [inv_zpow] at h₀
    exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hc))) h') h₀.symm
  · simp [aeval_def, E c hc, h]

open Real Height NumberField

def Close (C x y : ℝ) : Prop := x ≤ C*y ∧ y ≤ C*x

lemma some_pair_close {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : 1 ≤ C) (hv : ∀ x y, v (x+y) ≤ C * max (v x) (v y))
    {x y : K} (h : x + y = 1) : Close C (v x) 1 ∨ Close C (v y) 1 ∨ Close C (v x) (v y) := by
  have h₁ : 1 ≤ C * max (v x) (v y) := by simpa [h] using hv x y
  have h₂ : v x ≤ C * max 1 (v y) := by
    have he : (1 : K) + -y = x := by linear_combination -h
    simpa [he] using hv 1 (-y)
  have h₃ : v y ≤ C * max 1 (v x) := by
    have he : (1 : K) + -x = y := by linear_combination -h
    simpa [he] using hv 1 (-x)
  have hX := v.nonneg x
  have hY := v.nonneg y
  have hXX : v x ≤ C * v x := le_mul_of_one_le_left hX hC
  have hYY : v y ≤ C * v y := le_mul_of_one_le_left hY hC
  rcases le_total (v x) (v y) with hxy | hyx
  · rw [max_eq_right hxy] at h₁
    rcases le_total (v x) 1 with hx | hx
    · rw [max_eq_left hx] at h₃
      exact Or.inr (Or.inl ⟨h₃, h₁⟩)
    · rw [max_eq_right hx] at h₃
      exact Or.inr (Or.inr ⟨hxy.trans hYY, h₃⟩)
  · rw [max_eq_left hyx] at h₁
    rcases le_total (v y) 1 with hy | hy
    · rw [max_eq_left hy] at h₂
      exact Or.inl ⟨h₂, h₁⟩
    · rw [max_eq_right hy] at h₂
      exact Or.inr (Or.inr ⟨h₂, hyx.trans hXX⟩)

lemma card_cover {s : Finset Point} (F G H : Point → Prop) [DecidablePred F]
    [DecidablePred G] [DecidablePred H] (hs : ∀ p ∈ s, F p ∨ G p ∨ H p) :
    s.card ≤ (s.filter F).card + (s.filter G).card + (s.filter H).card := by
  classical
  have h : s ⊆ s.filter F ∪ s.filter G ∪ s.filter H := by
    intro p hp
    simpa [hp, or_assoc] using hs p hp
  calc
    s.card ≤ _ := card_le_card h
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)

lemma absval_zpow {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (c : K) (n : ℤ) :
    v (c ^ n) = (v c) ^ n :=
  map_zpow₀ v c n

/-- The strong triangle inequality gives three possible ties, each with at most one point. -/
lemma finite_unit {K : Type*} [Field K] [NumberField K] {c A B : K}
    (hc₀ : c ≠ 0) (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hA : A ≠ 0) (hB : B ≠ 0)
    {s : Finset Point} (hs : ∀ p ∈ s, OnLine c A B p) (hcard : 3 < s.card)
    (v : FinitePlace K) : v c = 1 := by
  classical
  let w := v.val
  change w c = 1
  by_contra hn
  have hw : 0 < w c := w.pos hc₀
  have hi : Function.Injective (fun n : ℤ ↦ w c ^ n) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact (zpow_right_strictAnti₀ hw h).injective
    · exact (zpow_right_strictMono₀ h).injective
  let F (p : Point) := Close 1 (w (A * c ^ p.1)) 1
  let G (p : Point) := Close 1 (w (B * c ^ p.2)) 1
  let H (p : Point) := Close 1 (w (A * c ^ p.1)) (w (B * c ^ p.2))
  have hcov := card_cover (s := s) F G H (fun p hp ↦
    some_pair_close w (by norm_num) (fun x y ↦ by
      rw [one_mul]
      exact v.add_le x y) (hs p hp))
  have cc (x y : ℝ) : Close 1 x y ↔ x = y := by
    simp [Close, le_antisymm_iff]
  have hF : (s.filter F).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    apply first_inj hc hB (hs p hp) (hs q hq)
    exact hi <| (mul_right_inj' (w.ne_zero_iff.mpr hA)).mp <| by
      simpa [map_mul, absval_zpow] using (cc ..).mp hp' |>.trans ((cc ..).mp hq').symm
  have hG : (s.filter G).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    apply second_inj hc hA (hs p hp) (hs q hq)
    exact hi <| (mul_right_inj' (w.ne_zero_iff.mpr hB)).mp <| by
      simpa [map_mul, absval_zpow] using (cc ..).mp hp' |>.trans ((cc ..).mp hq').symm
  have hH' (p : Point) (hp : H p) : w A * w c ^ (p.1-p.2) = w B := by
    have ht := (cc ..).mp hp
    simp only [map_mul, absval_zpow] at ht
    rw [zpow_sub₀ hw.ne', ← mul_div_assoc, div_eq_iff (zpow_ne_zero _ hw.ne')]
    exact ht
  have hH : (s.filter H).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    exact diff_inj hc₀ hc hB (hs p hp) (hs q hq) (hi ((mul_right_inj'
      (w.ne_zero_iff.mpr hA)).mp ((hH' p hp').trans (hH' q hq').symm)))
  omega

lemma arch_height {K : Type*} [Field K] [NumberField K] {c : K}
    (hfin : ∀ v : FinitePlace K, v c = 1) :
    logHeight₁ c = ∑ v : InfinitePlace K, v.mult * log⁺ (v c) := by
  simp [NumberField.logHeight₁_eq, hfin]

lemma inv_conj_close {z : ℂ} (hz : z ≠ 0)
    (h₁ : ‖z‖ ≤ 101/100) (h₂ : ‖z⁻¹‖ ≤ 101/100) :
    ‖z⁻¹ - starRingEnd ℂ z‖ ≤ 3/100 := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_inv] at h₂
  have hl : (99/100 : ℝ) ≤ ‖z‖ := by
    have ht := (inv_le_iff_one_le_mul₀ hz').mp h₂
    linarith
  have he : z * (z⁻¹ - starRingEnd ℂ z) = ((1 - ‖z‖^2 : ℝ) : ℂ) := by
    rw [mul_sub, mul_inv_cancel₀ hz, Complex.mul_conj, Complex.sq_norm]
    push_cast
    rfl
  have hn := congrArg norm he
  rw [Complex.norm_mul, Complex.norm_real] at hn
  have hq : |1 - ‖z‖^2| ≤ (21/1000 : ℝ) := by
    apply abs_le.mpr
    have hh := pow_le_pow_left₀ hz'.le h₁ 2
    have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) hl 2
    constructor <;> norm_num at * <;> linarith
  have hab : (21/1000 : ℝ) ≤ ‖z‖ * (3/100) := by linarith
  exact (mul_le_mul_iff_right₀ hz').mp (hn.trans_le (hq.trans hab))

lemma norm_product_sub {a b x y : ℂ}
    (hb : ‖b - 1‖ ≤ 3) (hx : ‖x - 1‖ ≤ 3)
    (hax : ‖a - x‖ ≤ 3/100) (hby : ‖b - y‖ ≤ 3/100) :
    ‖(a - 1) * (b - 1) - (x - 1) * (y - 1)‖ ≤ 18/100 := by
  have he : (a - 1) * (b - 1) - (x - 1) * (y - 1) =
      (a - x) * (b - 1) + (x - 1) * (b - y) := by ring
  rw [he]
  calc
    _ ≤ ‖(a - x) * (b - 1)‖ + ‖(x - 1) * (b - y)‖ := norm_add_le _ _
    _ ≤ (3/100)*3+3*(3/100) := by
      simp only [norm_mul]
      gcongr
    _ = _ := by norm_num

def DetBound (J : ℕ) : Prop :=
    ∀ (M : ℝ), 1 ≤ M → ∀ (x y u v : ℂ),
    x ≠ 0 → y ≠ 0 → u ≠ 0 → v ≠ 0 →
    ‖x‖ ≤ M → ‖y‖ ≤ M → ‖u‖ ≤ M → ‖v‖ ≤ M →
    ‖x⁻¹‖ ≤ M → ‖y⁻¹‖ ≤ M → ‖u⁻¹‖ ≤ M → ‖v⁻¹‖ ≤ M →
    det3 x y u v = 0 →
    ‖det3 x⁻¹ y⁻¹ u⁻¹ v⁻¹‖ ≤ (1/2) * M ^ J

/-- Near the unit circle, reciprocation is close to complex conjugation. -/
lemma det_bound_of_pow {N : ℕ} (hpow : (16:ℝ) ≤ (101/100)^N) : DetBound (N + 2) := by
  let b : ℝ := 101/100
  have hb : 1 < b := by norm_num [b]
  intro M hM x y u v hx hy hu hv hX hY hU hV hx' hy' hu' hv' hd
  by_cases hm : M ≤ b
  · have he (z : ℂ) (hz : z ≠ 0) (h₁ : ‖z‖ ≤ M) (h₂ : ‖z⁻¹‖ ≤ M) :=
      inv_conj_close hz (h₁.trans hm) (h₂.trans hm)
    have hs (z : ℂ) (hz : ‖z‖ ≤ M) : ‖z - 1‖ ≤ 3 := by
      have h := norm_sub_le z 1
      rw [norm_one] at h
      dsimp [b] at hm
      linarith
    have hs' (z : ℂ) (hz : ‖z‖ ≤ M) : ‖starRingEnd ℂ z - 1‖ ≤ 3 :=
      hs _ ((Complex.norm_conj z).trans_le hz)
    have hf := norm_product_sub (hs _ hv') (hs' _ hX) (he x hx hX hx') (he v hv hV hv')
    have hg := norm_product_sub (hs _ hy') (hs' _ hU) (he u hu hU hu') (he y hy hY hy')
    have hh : det3 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ u) (starRingEnd ℂ v) = 0 := by
      simpa only [det3, map_sub, map_one, map_mul, map_zero] using congrArg (starRingEnd ℂ) hd
    have hdif :
        det3 x⁻¹ y⁻¹ u⁻¹ v⁻¹ -
          det3 (starRingEnd ℂ x) (starRingEnd ℂ y) (starRingEnd ℂ u) (starRingEnd ℂ v) =
        ((x⁻¹ - 1)*(v⁻¹ - 1) - (starRingEnd ℂ x - 1)*(starRingEnd ℂ v - 1)) -
        ((u⁻¹ - 1)*(y⁻¹ - 1) - (starRingEnd ℂ u - 1)*(starRingEnd ℂ y - 1)) := by
      unfold det3
      ring
    rw [hh, sub_zero] at hdif
    rw [hdif]
    have hconst := one_le_pow₀ hM (n := N+2)
    have ht := norm_sub_le
      ((x⁻¹ - 1)*(v⁻¹ - 1) - (starRingEnd ℂ x - 1)*(starRingEnd ℂ v - 1))
      ((u⁻¹ - 1)*(y⁻¹ - 1) - (starRingEnd ℂ u - 1)*(starRingEnd ℂ y - 1))
    apply ht.trans
    calc
      _ ≤ (1/2 : ℝ) := by linarith only [hf, hg]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hconst (by norm_num : (0:ℝ) ≤ 1/2)
  · have hs (z : ℂ) (hz : ‖z‖ ≤ M) : ‖z - 1‖ ≤ 2*M := by
      have h := norm_sub_le z 1
      rw [norm_one] at h
      linarith
    have hm' : 16 ≤ M ^ N :=
      hpow.trans (pow_le_pow_left₀ (by positivity) (le_of_not_ge hm) _)
    unfold det3
    calc
      _ ≤ ‖(x⁻¹ - 1)*(v⁻¹ - 1)‖ + ‖(u⁻¹ - 1)*(y⁻¹ - 1)‖ := norm_sub_le _ _
      _ ≤ (2*M)*(2*M)+(2*M)*(2*M) := by
        simp only [norm_mul]
        gcongr <;> apply hs <;> assumption
      _ = (1/2) * (16 * M^2) := by ring
      _ ≤ (1/2) * (M ^ N * M^2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' (sq_nonneg M))
          (by norm_num)
      _ = _ := by rw [pow_add]

lemma det_bound : DetBound 402 := by
  apply det_bound_of_pow (N := 400)
  let b : ℝ := 101/100
  change (16:ℝ) ≤ b^(100*4)
  have hbase : (2 : ℝ) ≤ b ^ 100 := by
    have hleft : (2 : ℝ) ≤ 1 + (100:ℕ) * (1/100:ℝ) := by norm_num
    have hr : b = 1 + 1/100 := by norm_num [b]
    rw [hr]
    exact hleft.trans (one_add_mul_le_pow (by norm_num) 100)
  rw [pow_mul, show (16:ℝ) = 2^4 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) hbase 4

lemma norm_le_exp_posLog {x : ℝ} (hx : 0 < x) : x ≤ exp (log⁺ x) :=
  (log_le_iff_le_exp hx).mp (le_max_right ..)

lemma posLog_zpow_le (x : ℝ) (m : ℤ) :
    log⁺ (x ^ m) ≤ (m.natAbs : ℝ) * (log⁺ x + log⁺ x⁻¹) := by
  have h₁ := (posLog_nonneg (x := x))
  have h₂ := (posLog_nonneg (x := x⁻¹))
  cases m with
  | ofNat n =>
    change log⁺ (x ^ n) ≤ (n : ℝ) * _
    rw [posLog_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  | negSucc n =>
    rw [Int.natAbs_negSucc, zpow_negSucc, ← inv_pow, posLog_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma sum_arch_log_nonneg {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    (hfin : ∀ v : FinitePlace K, v x ≤ 1) :
    0 ≤ ∑ v : InfinitePlace K, v.mult * log (v x) := by
  have hF : ∏ᶠ v : FinitePlace K, v x ≤ 1 := by
    rw [← finprod_one (α := FinitePlace K)]
    exact finprod_le_finprod (FinitePlace.hasFiniteMulSupport hx)
      (fun v ↦ v.val.nonneg x) (by fun_prop) hfin
  have P : (1 : ℝ) ≤ ∏ v : InfinitePlace K, v x ^ v.mult := by
    calc
      1 = (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ᶠ v : FinitePlace K, v x :=
        (prod_abs_eq_one hx).symm
      _ ≤ (∏ v : InfinitePlace K, v x ^ v.mult) * 1 :=
        mul_le_mul_of_nonneg_left hF (Finset.prod_nonneg fun v _ ↦ pow_nonneg (v.val.nonneg x) _)
      _ = _ := mul_one _
  have he := log_nonneg P
  rw [log_prod (fun v _ ↦ pow_ne_zero _ (v.val.ne_zero_iff.mpr hx))] at he
  simpa only [log_pow] using he

lemma weight_sum {K : Type*} [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (v.mult : ℝ)) = (totalWeight K : ℝ) := by
  rw [totalWeight_eq_sum_mult, Nat.cast_sum]

lemma arch_height_inv {K : Type*} [Field K] [NumberField K] {c : K}
    (hfin : ∀ v : FinitePlace K, v c = 1) :
    logHeight₁ c = ∑ v : InfinitePlace K, v.mult * log⁺ (v c)⁻¹ := by
  have hh (v : FinitePlace K) : v c⁻¹ = 1 := by
    change v.val c⁻¹ = 1
    rw [map_inv₀]
    simp [show v.val c = 1 from hfin v]
  rw [← logHeight₁_inv, arch_height hh]
  congr 1
  funext v
  change _ * log⁺ (v.val c⁻¹) = _ * log⁺ (v.val c)⁻¹
  rw [map_inv₀]

lemma infinite_zpow {K : Type*} [Field K] [NumberField K] (v : InfinitePlace K) (c : K) (i : ℤ) :
    v (c ^ i) = (v c) ^ i :=
  absval_zpow v.val c i

lemma finite_det_le {K : Type*} [Field K] [NumberField K] {c : K} (v : FinitePlace K)
    (hc : v c = 1) (a b d e : ℤ) :
    v (det3 (c^a) (c^b) (c^d) (c^e)) ≤ 1 := by
  have hs (x y : K) : v (x-y) ≤ max (v x) (v y) := by
    have hh := v.add_le x (-y)
    change v.val (x + -y) ≤ max (v.val x) (v.val (-y)) at hh
    change v.val (x-y) ≤ max (v.val x) (v.val y)
    simpa [sub_eq_add_neg, v.val.map_neg] using hh
  have hh (n : ℤ) : v (c^n - 1) ≤ 1 := by
    refine (hs ..).trans_eq ?_
    change max (v.val (c^n)) (v.val 1) = 1
    simp [show v.val c = 1 from hc]
  have hm (n m : ℤ) : v ((c^n - 1)*(c^m - 1)) ≤ 1 := by
    change v.val ((c^n - 1)*(c^m - 1)) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ (hh _) (v.val.nonneg _) (hh _)
  exact (hs ..).trans (max_le (hm ..) (hm ..))

/-- The product formula gives a minimum height-scaled separation for a triple. -/
lemma separation {K : Type*} [Field K] [NumberField K]
    {c : K} (hc : c ≠ 0) (hfin : ∀ v : FinitePlace K, v c = 1)
    {J : ℕ} (hJ : DetBound J) {a b d e : ℤ} {N : ℕ}
    (ha : a.natAbs ≤ N) (hb : b.natAbs ≤ N) (hd : d.natAbs ≤ N) (he : e.natAbs ≤ N)
    (h : det3 (c^a) (c^b) (c^d) (c^e) = 0)
    (h' : det3 (c^a)⁻¹ (c^b)⁻¹ (c^d)⁻¹ (c^e)⁻¹ ≠ 0) :
    (totalWeight K : ℝ) * log 2 ≤ 2 * J * N * logHeight₁ c := by
  let D := det3 (c^a)⁻¹ (c^b)⁻¹ (c^d)⁻¹ (c^e)⁻¹
  have hf (v : FinitePlace K) : v D ≤ 1 := by
    simpa only [D, zpow_neg] using finite_det_le v (hfin v) (-a) (-b) (-d) (-e)
  have hsum := sum_arch_log_nonneg h' hf
  let L (v : InfinitePlace K) := (N : ℝ) * (log⁺ (v c) + log⁺ (v c)⁻¹)
  have hs (v : InfinitePlace K) : log (v D) ≤ - log 2 + J * L v := by
    have hM : 1 ≤ exp (L v) := one_le_exp (by
      dsimp [L]
      exact mul_nonneg (by positivity) (add_nonneg posLog_nonneg posLog_nonneg))
    have hp (i : ℤ) (hi : i.natAbs ≤ N) : ‖v.embedding (c^i)‖ ≤ exp (L v) := by
      rw [InfinitePlace.norm_embedding_eq, infinite_zpow]
      apply (norm_le_exp_posLog (zpow_pos (v.val.pos hc) _)).trans
      apply exp_le_exp.mpr
      apply (posLog_zpow_le (v c) i).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi)
        (add_nonneg posLog_nonneg posLog_nonneg)
    have hp' (i : ℤ) (hi : i.natAbs ≤ N) : ‖(v.embedding (c^i))⁻¹‖ ≤ exp (L v) := by
      simpa only [zpow_neg, map_inv₀] using hp (-i) (by simpa using hi)
    have ht : det3 (v.embedding (c^a)) (v.embedding (c^b))
        (v.embedding (c^d)) (v.embedding (c^e)) = 0 := by
      simpa only [det3, map_mul, map_one, map_sub, map_zero] using congrArg v.embedding h
    have hn (i : ℤ) : v.embedding (c^i) ≠ 0 := (map_ne_zero v.embedding).mpr (zpow_ne_zero _ hc)
    have hv : v D ≤ (1/2) * exp (L v) ^ J := by
      rw [← InfinitePlace.norm_embedding_eq]
      simpa only [D, det3, map_inv₀, map_sub, map_mul, map_one] using
        hJ _ hM _ _ _ _ (hn _) (hn _) (hn _) (hn _) (hp _ ha) (hp _ hb)
          (hp _ hd) (hp _ he) (hp' _ ha) (hp' _ hb) (hp' _ hd) (hp' _ he) ht
    have hh := log_le_log (v.val.pos h') hv
    rw [log_mul (by norm_num) (by positivity), log_pow, log_exp,
      show (1/2:ℝ) = 2⁻¹ by norm_num, log_inv] at hh
    exact hh
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (InfinitePlace K)))
    (fun v _ ↦ mul_le_mul_of_nonneg_left (hs v) (by positivity : (0:ℝ) ≤ v.mult))
  have hs' : (∑ v : InfinitePlace K, (v.mult : ℝ) * (-log 2 + J * L v)) =
      -(totalWeight K : ℝ) * log 2 + 2 * J * N * logHeight₁ c := by
    simp only [L]
    calc
      _ = (∑ v : InfinitePlace K, (v.mult : ℝ)) * (-log 2) +
          ((J : ℝ) * N) * ((∑ v : InfinitePlace K, v.mult * log⁺ (v c)) +
            (∑ v : InfinitePlace K, v.mult * log⁺ (v c)⁻¹)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [weight_sum, ← arch_height hfin, ← arch_height_inv hfin]; ring
  rw [hs'] at ht
  linarith

def differenceRatio {K : Type*} [Field K] (c : K) (a b d : ℤ) : K :=
  (c^d - c^b) / (c^b - c^a)

lemma differenceRatio_eq {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {a b d : ℤ}
    (hab : c^b ≠ c^a) :
    differenceRatio c a b d = (c^(d-b) - 1) / (1 - c^(a-b)) := by
  unfold differenceRatio
  rw [zpow_sub₀ hc, zpow_sub₀ hc]
  have hb := zpow_ne_zero b hc
  have hh : 1 - c^a / c^b ≠ 0 := by
    intro he
    rw [sub_eq_zero, eq_comm, div_eq_iff hb, one_mul] at he
    exact hab he.symm
  field_simp [sub_ne_zero.mpr hab]

lemma ratio_of_line {K : Type*} [Field K] {c A B : K}
    (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hA : A ≠ 0)
    {p q r : Point} (hp : OnLine c A B p) (hq : OnLine c A B q) (hr : OnLine c A B r)
    (h₁ : p.1 ≠ q.1) (h₂ : p.2 ≠ q.2) :
    differenceRatio c p.1 q.1 r.1 = differenceRatio c p.2 q.2 r.2 := by
  unfold differenceRatio
  rw [div_eq_div_iff (sub_ne_zero.mpr (hc.ne h₁.symm)) (sub_ne_zero.mpr (hc.ne h₂.symm))]
  apply (mul_left_cancel₀ hA : A * _ = A * _ → _)
  unfold OnLine at hp hq hr
  linear_combination (c^q.2 - c^p.2) * (hr - hq) - (c^r.2 - c^q.2) * (hq - hp)

lemma ratio_height_le {K : Type*} [Field K] [NumberField K] {c : K}
    (hc₀ : c ≠ 0) {a b d : ℤ} (hab : c^b ≠ c^a) :
    logHeight₁ (differenceRatio c a b d) ≤
      2 * (totalWeight K : ℝ) * log 2 + ((d-b).natAbs + (a-b).natAbs : ℕ) * logHeight₁ c := by
  rw [differenceRatio_eq hc₀ hab, div_eq_mul_inv]
  have hh := logHeight₁_mul_le (c^(d-b) - 1) (1 - c^(a-b))⁻¹
  have h₁ := logHeight₁_sub_le (c^(d-b)) 1
  have h₂ := logHeight₁_sub_le 1 (c^(a-b))
  rw [logHeight₁_inv] at hh
  simp only [logHeight₁_zpow, logHeight₁_one, add_zero] at h₁ h₂
  push_cast
  linarith

/-- At expanding places, the quotient controls the second exponent gap. -/
lemma gap_height_le {K : Type*} [Field K] [NumberField K] {c : K}
    (hc₀ : c ≠ 0) (hc : Function.Injective (fun n : ℤ ↦ c ^ n))
    (hf : ∀ v : FinitePlace K, v c = 1)
    {a b d : ℤ} (hab : a < b) (hbd : b ≤ d) :
    (d-b).natAbs * logHeight₁ c ≤ (totalWeight K : ℝ) * log 4 + logHeight₁ (differenceRatio c a b d) := by
  let R := differenceRatio c a b d
  have hr : R * (1 - c^(a-b)) + 1 = c^(d-b) := by
    have hh : 1 - c^(a-b) ≠ 0 := by
      rw [sub_ne_zero, ← zpow_zero c]
      exact hc.ne (by omega)
    dsimp [R]
    rw [differenceRatio_eq hc₀ (hc.ne hab.ne'), div_mul_cancel₀ _ hh, sub_add_cancel]
  have hs (v : InfinitePlace K) : (d-b).natAbs * log⁺ (v c) ≤ log 4 + log⁺ (v R) := by
    by_cases hv : 1 ≤ v c
    · let w := v.val
      have hn : w (1 - c^(a-b)) ≤ 2 := by
        have hh := w.add_le 1 (-c^(a-b))
        have hz : w c ^ (a-b) ≤ 1 :=
          zpow_le_one_of_nonpos₀ hv (by omega)
        simp only [map_one, w.map_neg, absval_zpow] at hh
        rw [sub_eq_add_neg]
        linarith
      have hpw := w.add_le (R * (1 - c^(a-b))) 1
      rw [hr, absval_zpow, map_mul, map_one] at hpw
      have hx : w c ^ (d-b) ≤ 4 * max 1 (w R) := by
        have hh := mul_le_mul_of_nonneg_left hn (w.nonneg R)
        have h₁ := le_max_left 1 (w R)
        have h₂ := le_max_right 1 (w R)
        linarith
      have he := (posLog_le_posLog (zpow_nonneg (w.nonneg c) _) hx).trans
        (posLog_nat_mul (n := 4) (x := max 1 (w R)))
      have he' : log⁺ (max 1 (w R)) = log⁺ (w R) := by
        rw [posLog_eq_log (x := max 1 (w R)) (by
          rw [abs_of_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left ..))]
          exact le_max_left ..), posLog_eq_log_max_one (w.nonneg R)]
      rw [← Int.natAbs_of_nonneg (sub_nonneg.mpr hbd), zpow_natCast, posLog_pow, he'] at he
      exact he
    · change ¬ (1 ≤ v.val c) at hv
      change (d-b).natAbs * log⁺ (v.val c) ≤ log 4 + log⁺ (v.val R)
      rw [(posLog_eq_zero_iff _).mpr (by
            rw [abs_of_nonneg (v.val.nonneg c)]
            exact le_of_not_ge hv), mul_zero]
      exact add_nonneg (log_nonneg (by norm_num)) posLog_nonneg
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (InfinitePlace K)))
    (fun v _ ↦ mul_le_mul_of_nonneg_left (hs v) (by positivity : (0:ℝ) ≤ v.mult))
  have hL : (∑ v : InfinitePlace K, (v.mult : ℝ) * ((d-b).natAbs * log⁺ (v c))) =
      (d-b).natAbs * logHeight₁ c := by
    rw [arch_height hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (∑ v : InfinitePlace K, (v.mult : ℝ) * (log 4 + log⁺ (v R))) =
      (totalWeight K : ℝ) * log 4 + ∑ v : InfinitePlace K, v.mult * log⁺ (v R) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum]
  rw [hL, hR] at hsum
  change _ ≤ _ + logHeight₁ R
  rw [NumberField.logHeight₁_eq R]
  exact hsum.trans (by linarith [show
    0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v R) from finsum_nonneg (fun _ ↦ posLog_nonneg)])

lemma abs_sub_natAbs (a b : ℤ) : |(a:ℝ) - b| = ((a-b).natAbs : ℝ) := by
  rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

def Thin (μ : ℝ) (f : Point → ℤ) (s : Finset Point) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, |(f p : ℝ) - f q| * μ ≤ 2 * log 2

def Boxed (μ : ℝ) (s : Finset Point) : Prop :=
  ∃ o : Point, ∀ p ∈ s, |(p.1:ℝ) - o.1| * μ ≤ 10 ∧ |(p.2:ℝ) - o.2| * μ ≤ 10

def Separated (μ δ : ℝ) (s : Finset Point) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → p ≠ r → q ≠ r →
    ¬ (|(q.1:ℝ) - p.1| * μ < δ ∧ |(q.2:ℝ) - p.2| * μ < δ ∧
        |(r.1:ℝ) - p.1| * μ < δ ∧ |(r.2:ℝ) - p.2| * μ < δ)

lemma packed_card {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) {N : ℕ}
    (hN : 10 / δ < N) {s : Finset Point} (hb : Boxed μ s) (hs : Separated μ δ s) :
    s.card ≤ 2 * (2*N+1)^2 := by
  obtain ⟨o, ho⟩ := hb
  let t := μ / δ
  have ht : 0 < t := div_pos hμ hδ
  let b (a n : ℤ) : ℤ := ⌊((n:ℝ)-a)*t⌋
  let f (p : Point) : Point := (b o.1 p.1, b o.2 p.2)
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have hI (a n : ℤ) (h : |(n:ℝ)-a| * μ ≤ 10) : b a n ∈ I := by
    have h' : |((n:ℝ)-a)*t| ≤ 10 / δ := by
      rw [abs_mul, abs_of_pos ht, show |(n:ℝ)-a| * t = (|(n:ℝ)-a| *μ)/δ by
        simp [t, mul_div_assoc]]
      exact div_le_div_of_nonneg_right h hδ.le
    have hn := abs_lt.mp (h'.trans_lt hN)
    change b a n ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      exact hn.1.le
    · apply Int.floor_le_iff.mpr
      exact hn.2.trans_le (by push_cast; linarith)
  have hi : s.image f ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hI _ _ (ho q hq).1, hI _ _ (ho q hq).2⟩
  have hc (a n m : ℤ) (he : b a n = b a m) : |(n:ℝ) - m| * μ < δ := by
    have h₁ := Int.floor_le (((n:ℝ)-a)*t)
    have h₂ := Int.lt_floor_add_one (((n:ℝ)-a)*t)
    have h₃ := Int.floor_le (((m:ℝ)-a)*t)
    have h₄ := Int.lt_floor_add_one (((m:ℝ)-a)*t)
    change (b a n : ℝ) ≤ _ at h₁
    change _ < (b a n : ℝ) + 1 at h₂
    change (b a m : ℝ) ≤ _ at h₃
    change _ < (b a m : ℝ) + 1 at h₄
    rw [he] at h₁ h₂
    have hi' : |((n:ℝ)-m)*t| < 1 := by
      apply abs_lt.mpr
      constructor <;> linarith
    rw [abs_mul, abs_of_pos ht, show |(n:ℝ)-m| * t = (|(n:ℝ)-m| *μ)/δ by
      simp [t, mul_div_assoc], div_lt_iff₀ hδ, one_mul] at hi'
    exact hi'
  have hcard : s.card ≤ 2 * (s.image f).card := by
    apply Finset.card_le_mul_card_image
    intro k _
    by_contra! hh
    obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card.mp hh
    obtain ⟨hp,hpk⟩ := mem_filter.mp hp
    obtain ⟨hq,hqk⟩ := mem_filter.mp hq
    obtain ⟨hr,hrk⟩ := mem_filter.mp hr
    have hqp := hqk.trans hpk.symm
    have hrp := hrk.trans hpk.symm
    exact hs p hp q hq r hr hpq hpr hqr
      ⟨hc _ _ _ (congrArg Prod.fst hqp), hc _ _ _ (congrArg Prod.snd hqp),
        hc _ _ _ (congrArg Prod.fst hrp), hc _ _ _ (congrArg Prod.snd hrp)⟩
  apply hcard.trans
  have ht' := Finset.card_le_card hi
  have hcardI : I.card = 2*N+1 := by
    change (Finset.Icc (-(N:ℤ)) (N:ℤ)).card = _
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, hcardI, ← pow_two] at ht'
  exact Nat.mul_le_mul_left _ ht'

lemma line_separated {K : Type*} [Field K] [NumberField K] {c A B : K}
    (hc₀ : c ≠ 0) (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hA : A ≠ 0) (hB : B ≠ 0)
    (hf : ∀ v : FinitePlace K, v c = 1)
    {J : ℕ} (hJ₀ : 0 < J) (hJ : DetBound J)
    {s : Finset Point} (hs : ∀ p ∈ s, OnLine c A B p) :
    Separated (logHeight₁ c / totalWeight K) (log 2 / (2*J)) s := by
  intro p hp q hq r hr hpq hpr hqr hsmall
  obtain ⟨hq₁,hq₂,hr₁,hr₂⟩ := hsmall
  let U := max (max (q.1-p.1).natAbs (q.2-p.2).natAbs)
    (max (r.1-p.1).natAbs (r.2-p.2).natAbs)
  obtain ⟨hd,hd'⟩ := relative_dets hc₀ hc hA hB (hs p hp) (hs q hq) (hs r hr) hpq hpr hqr
  have H := separation hc₀ hf hJ (le_max_left .. |>.trans (le_max_left ..))
    (le_max_right .. |>.trans (le_max_left ..)) (le_max_left .. |>.trans (le_max_right ..))
    (le_max_right .. |>.trans (le_max_right ..)) hd hd' (N := U)
  simp only [abs_sub_natAbs] at hq₁ hq₂ hr₁ hr₂
  have hm : (U:ℝ) * (logHeight₁ c / totalWeight K) < log 2 / (2 * J) := by
    dsimp [U]
    push_cast
    have hw : (0:ℝ) ≤ (totalWeight K : ℝ) := by positivity
    have hh := div_nonneg (zero_le_logHeight₁ c) hw
    simp only [max_mul_of_nonneg _ _ hh, max_lt_iff]
    exact ⟨⟨hq₁,hq₂⟩,⟨hr₁,hr₂⟩⟩
  have hW : (0:ℝ) < totalWeight K := by exact_mod_cast totalWeight_pos K
  have hJ' : (0:ℝ) < 2 * (J:ℝ) := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hW, div_mul_eq_mul_div, lt_div_iff₀ hJ'] at hm
  linarith only [hm, H]

/-- Remove the point of least first coordinate, then control the width in both directions. -/
lemma thin_card {K : Type*} [Field K] [NumberField K] {c A B : K}
    (hc₀ : c ≠ 0) (hc : Function.Injective (fun n : ℤ ↦ c ^ n)) (hA : A ≠ 0) (hB : B ≠ 0)
    (hf : ∀ v : FinitePlace K, v c = 1) (hpos : 0 < logHeight₁ c)
    {J : ℕ} (hJ₀ : 0 < J) (hJ : DetBound J) {N : ℕ} (hN : 10 / (log 2 / (2*J)) < N)
    {s : Finset Point} (hs : ∀ p ∈ s, OnLine c A B p)
    (hthin : Thin (logHeight₁ c / totalWeight K) Prod.snd s) :
    s.card ≤ 1 + 2*(2*N+1)^2 := by
  classical
  by_cases hsmall : s.card ≤ 2
  · have : 0 < (2*N+1)^2 := by positivity
    omega
  have hW : (0:ℝ) < totalWeight K := by exact_mod_cast totalWeight_pos K
  have hJ' : (0:ℝ) < 2 * (J:ℝ) := by positivity
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  obtain ⟨p, hp, hpmin⟩ := s.exists_min_image Prod.fst (by
    apply Finset.card_pos.mp
    omega)
  let t := s.erase p
  have htcard : t.card + 1 = s.card := Finset.card_erase_add_one hp
  have ht : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q,hq,hqmin⟩ := t.exists_min_image Prod.fst ht
  obtain ⟨r,hr,hrmax⟩ := t.exists_max_image Prod.fst ht
  have hqs := (mem_erase.mp hq).2
  have hrs := (mem_erase.mp hr).2
  have hpq : p.1 < q.1 := lt_of_le_of_ne (hpmin _ hqs) (fun h ↦
    (mem_erase.mp hq).1 (first_inj hc hB (hs p hp) (hs q hqs) h).symm)
  have hpq₂ : p.2 ≠ q.2 := fun h ↦
    (mem_erase.mp hq).1 (second_inj hc hA (hs p hp) (hs q hqs) h).symm
  have hqr := hrmax _ hq
  have hratio := ratio_of_line hc hA (hs p hp) (hs q hqs) (hs r hrs) hpq.ne hpq₂
  have hgap := gap_height_le hc₀ hc hf hpq hqr
  rw [hratio] at hgap
  have hupper := ratio_height_le hc₀ (hc.ne hpq₂.symm) (d := r.2)
  have hm₁ := hthin r hrs q hqs
  have hm₂ := hthin p hp q hqs
  simp only [abs_sub_natAbs, ← mul_div_assoc, div_le_iff₀ hW] at hm₁ hm₂
  have hl₂ : log (2:ℝ) ≤ 1 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hl₄ : log (4:ℝ) ≤ 3 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hspan : (r.1-q.1).natAbs * logHeight₁ c ≤ 10 * (totalWeight K : ℝ) := by
    push_cast at hupper
    linarith only [hgap, hupper, hm₁, hm₂,
      mul_le_mul_of_nonneg_left hl₂ hW.le, mul_le_mul_of_nonneg_left hl₄ hW.le]
  have hbox : Boxed (logHeight₁ c / totalWeight K) t := by
    refine ⟨q, fun u hu ↦ ⟨?_, ?_⟩⟩
    · rw [abs_sub_natAbs, ← mul_div_assoc, div_le_iff₀ hW]
      apply (mul_le_mul_of_nonneg_right _ hpos.le).trans hspan
      exact_mod_cast (show (u.1-q.1).natAbs ≤ (r.1-q.1).natAbs by
        have := hqmin _ hu
        have := hrmax _ hu
        omega)
    · exact (hthin u (mem_erase.mp hu).2 q hqs).trans (by linarith)
  have hct := packed_card (div_pos hpos hW) (div_pos hlog hJ') hN hbox
    (line_separated hc₀ hc hA hB hf hJ₀ hJ (s := t) (fun u hu ↦ hs u (mem_erase.mp hu).2))
  omega

lemma close_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Close 2 x y) :
    |log x - log y| ≤ log 2 := by
  have h₁ := log_le_log hx h.1
  have h₂ := log_le_log hy h.2
  rw [log_mul (by norm_num) hy.ne'] at h₁
  rw [log_mul (by norm_num) hx.ne'] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma thin_of_center {s : Finset Point} (f : Point → ℤ) {μ l b : ℝ}
    (hμ : μ ≤ l) (hl : 0 ≤ l)
    (hs : ∀ p ∈ s, |(f p:ℝ)*l + b| ≤ log 2) : Thin μ f s := by
  intro p hp q hq
  apply (mul_le_mul_of_nonneg_left hμ (abs_nonneg _)).trans
  rw [← abs_of_nonneg hl, ← abs_mul]
  rw [abs_le]
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp (hs p hp)
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp (hs q hq)
  exact ⟨by linarith, by linarith⟩

lemma term_log {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {c A : K}
    (hc : c ≠ 0) (hA : A ≠ 0) (n : ℤ) :
    log (w (A*c^n)) = (n:ℝ)*log (w c) + log (w A) := by
  rw [map_mul, absval_zpow, log_mul (w.ne_zero_iff.mpr hA) (zpow_ne_zero _ (w.ne_zero_iff.mpr hc)),
    log_zpow, add_comm]

lemma number_field_bound {K : Type*} [Field K] [NumberField K]
    {c A B : K} (hc₀ : c ≠ 0) (hc : Function.Injective (fun n : ℤ ↦ c ^ n))
    (hA : A ≠ 0) (hB : B ≠ 0) (hcgt : ∃ v : InfinitePlace K, 1 < v c)
    {J N : ℕ} (hJ₀ : 0 < J) (hJ : DetBound J) (hN : 10 / (log 2 / (2*J)) < N)
    {s : Finset Point} (hs : ∀ p ∈ s, OnLine c A B p) :
    s.card ≤ 3 * (1 + 2*(2*N+1)^2) := by
  classical
  let C := 1 + 2*(2*N+1)^2
  by_cases hsmall : s.card ≤ 3
  · exact hsmall.trans (by omega)
  have hf := finite_unit hc₀ hc hA hB hs (by omega)
  obtain ⟨v, _, hv⟩ := (Finset.univ : Finset (InfinitePlace K)).exists_max_image
    (fun v ↦ log⁺ (v c)) Finset.univ_nonempty
  let w := v.val
  obtain ⟨v₀,hv₀⟩ := hcgt
  have hlog : 0 < log (w c) := by
    have hh := hv v₀ (Finset.mem_univ _)
    have he : log (v₀ c) ≤ log⁺ (v₀ c) := le_max_right ..
    have ht : 0 < log⁺ (v c) := (log_pos hv₀).trans_le (he.trans hh)
    change 0 < max 0 (log (w c)) at ht
    simpa using ht
  have hineq (u : InfinitePlace K) : log⁺ (u c) ≤ log (w c) :=
    (hv u (mem_univ _)).trans_eq (max_eq_right hlog.le)
  have hupper : logHeight₁ c ≤ (totalWeight K : ℝ) * log (w c) := by
    rw [arch_height hf, ← weight_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_left (hineq u) (by positivity))
  have hpos : 0 < logHeight₁ c := by
    rw [arch_height hf]
    have hh : 0 < (v₀.mult : ℝ) * log⁺ (v₀ c) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero v₀.mult_ne_zero)
        ((log_pos hv₀).trans_le (le_max_right ..))
    exact hh.trans_le (Finset.single_le_sum (f := fun u : InfinitePlace K ↦ (u.mult : ℝ) * log⁺ (u c))
      (fun u _ ↦ mul_nonneg (Nat.cast_nonneg u.mult) posLog_nonneg)
      (Finset.mem_univ v₀))
  let μ := logHeight₁ c / totalWeight K
  have hW : (0:ℝ) < totalWeight K := by exact_mod_cast totalWeight_pos K
  have hμ : μ ≤ log (w c) := (div_le_iff₀ hW).mpr (by linarith only [hupper])
  let F (p : Point) := Close 2 (w (A * c ^ p.1)) 1
  let G (p : Point) := Close 2 (w (B * c ^ p.2)) 1
  let H (p : Point) := Close 2 (w (A * c ^ p.1)) (w (B * c ^ p.2))
  have hcov := card_cover (s := s) F G H (fun p hp ↦
    some_pair_close w (by norm_num) (fun x y ↦ (w.add_le x y).trans (by
      have h₁ := le_max_left (w x) (w y)
      have h₂ := le_max_right (w x) (w y)
      linarith)) (hs p hp))
  have FR : Thin μ Prod.fst (s.filter F) := by
    apply thin_of_center _ hμ hlog.le (b := log (w A))
    intro p hp
    have ht := close_log (w.pos (mul_ne_zero hA (zpow_ne_zero _ hc₀))) zero_lt_one (mem_filter.mp hp).2
    simpa only [term_log w hc₀ hA, log_one, sub_zero] using ht
  have GR : Thin μ Prod.snd (s.filter G) := by
    apply thin_of_center _ hμ hlog.le (b := log (w B))
    intro p hp
    have ht := close_log (w.pos (mul_ne_zero hB (zpow_ne_zero _ hc₀))) zero_lt_one (mem_filter.mp hp).2
    simpa only [term_log w hc₀ hB, log_one, sub_zero] using ht
  have HR : Thin μ (fun p ↦ p.1-p.2) (s.filter H) := by
    apply thin_of_center _ hμ hlog.le (b := log (w A) - log (w B))
    intro p hp
    have ht := close_log (w.pos (mul_ne_zero hA (zpow_ne_zero _ hc₀)))
      (w.pos (mul_ne_zero hB (zpow_ne_zero _ hc₀))) (mem_filter.mp hp).2
    rw [term_log w hc₀ hA, term_log w hc₀ hB] at ht
    convert ht using 2
    push_cast
    ring
  have transfer (E : Point ↪ Point) {A' B' : K} (hA' : A' ≠ 0) (hB' : B' ≠ 0)
      {t : Finset Point} (hl : ∀ p ∈ t, OnLine c A' B' (E p))
      (ht : Thin μ (fun p ↦ (E p).2) t) : t.card ≤ C := by
    rw [← Finset.card_map E]
    apply thin_card hc₀ hc hA' hB' hf hpos hJ₀ hJ hN
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
      exact hl p hp
    · intro p hp q hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hq
      exact ht u hu v hv
  have hF : (s.filter F).card ≤ C :=
    transfer ⟨Prod.swap, Prod.swap_injective⟩ hB hA
      (fun p hp ↦ swap_line (hs p (mem_filter.mp hp).1)) FR
  have hG : (s.filter G).card ≤ C := thin_card hc₀ hc hA hB hf hpos hJ₀ hJ hN
    (fun p hp ↦ hs p (mem_filter.mp hp).1) GR
  have hH : (s.filter H).card ≤ C :=
    transfer ⟨fun p ↦ (-p.2,p.1-p.2), rotate_inj⟩ (inv_ne_zero hB)
      (div_ne_zero (neg_ne_zero.mpr hA) hB)
      (fun p hp ↦ rotate_line hc₀ hB (hs p (mem_filter.mp hp).1)) HR
  change s.card ≤ 3 * C
  omega

lemma recover_coeffs {K : Type*} [Field K] {c A B : K}
    (hc : Function.Injective (fun n : ℤ ↦ c^n)) (hA : A ≠ 0)
    {p q : Point} (hp : OnLine c A B p) (hq : OnLine c A B q) (hpq : p ≠ q) :
    let d := c^p.1 * c^q.2 - c^q.1 * c^p.2
    d ≠ 0 ∧ A = (c^q.2 - c^p.2) / d ∧ B = (c^p.1 - c^q.1) / d := by
  dsimp
  unfold OnLine at hp hq
  have he : A * (c^p.1 * c^q.2 - c^q.1 * c^p.2) = c^q.2 - c^p.2 := by
    linear_combination c^q.2 * hp - c^p.2 * hq
  have hd : c^p.1 * c^q.2 - c^q.1 * c^p.2 ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at he
    exact hpq (second_inj hc hA hp hq (hc (sub_eq_zero.mp he.symm).symm))
  refine ⟨hd,(eq_div_iff hd).mpr he,(eq_div_iff hd).mpr ?_⟩
  linear_combination c^p.1 * hq - c^q.1 * hp

open IntermediateField in
lemma real_bound {c A B : ℝ} (hc : 1 < c) (hA : A ≠ 0) (hB : B ≠ 0)
    {J N : ℕ} (hJ₀ : 0 < J) (hJ : DetBound J) (hN : 10 / (log 2 / (2*J)) < N)
    {s : Finset Point} (hs : ∀ p ∈ s, OnLine c A B p) :
    s.card ≤ 3 * (1 + 2*(2*N+1)^2) := by
  by_cases hsmall : s.card ≤ 2
  · exact hsmall.trans (by omega)
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  have hc₀ : c ≠ 0 := by linarith
  have hi := (zpow_right_strictMono₀ hc).injective
  obtain ⟨hd,hd'⟩ := relative_dets hc₀ hi hA hB (hs p hp) (hs q hq) (hs r hr) hpq hpr hqr
  have hint := integral_of_dets c hc₀ _ _ _ _ hd hd'
  let K := ℚ⟮c⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  let : NumberField K := {}
  let C := AdjoinSimple.gen ℚ c
  let σ : K →+* ℝ := algebraMap K ℝ
  have hσ : σ C = c := AdjoinSimple.algebraMap_gen ℚ c
  have hC : C ≠ 0 := by
    intro he
    exact hc₀ (hσ.symm.trans (he ▸ σ.map_zero))
  have hiC : Function.Injective (fun n : ℤ ↦ C^n) := by
    intro n m he
    apply hi
    simpa only [map_zpow₀, hσ] using congrArg σ he
  let d := C^p.1 * C^q.2 - C^q.1 * C^p.2
  let A' := (C^q.2 - C^p.2) / d
  let B' := (C^p.1 - C^q.1) / d
  obtain ⟨_,hA',hB'⟩ := recover_coeffs hi hA (hs p hp) (hs q hq) hpq
  have hσA : σ A' = A := by
    dsimp [A', d]
    simpa only [map_mul, map_sub, map_div₀, map_zpow₀, hσ] using hA'.symm
  have hσB : σ B' = B := by
    dsimp [B', d]
    simpa only [map_mul, map_sub, map_div₀, map_zpow₀, hσ] using hB'.symm
  have hAz : A' ≠ 0 := by
    intro he
    exact hA (hσA.symm.trans (he ▸ σ.map_zero))
  have hBz : B' ≠ 0 := by
    intro he
    exact hB (hσB.symm.trans (he ▸ σ.map_zero))
  have hs' (p : Point) (hp : p ∈ s) : OnLine C A' B' p := by
    apply σ.injective
    simpa only [OnLine, map_add, map_mul, map_zpow₀, hσA, hσB, hσ, map_one] using hs p hp
  let v := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have hv : 1 < v C := by
    change 1 < ‖((σ C : ℝ) : ℂ)‖
    rw [hσ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hc])]
    exact hc
  exact number_field_bound hC hiC hAz hBz ⟨v,hv⟩ hJ₀ hJ hN hs'

end Proof_S_mo_405101

theorem OMA.solution : type_of% @OMA.S_mo_405101.main := by
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hN : 10 / (Real.log 2 / (2*(402:ℝ))) < (20000:ℕ) := by
    apply (div_lt_iff₀ (div_pos (by linarith only [hlog]) (by norm_num))).mpr
    norm_num [div_eq_mul_inv]
    linarith only [hlog]
  refine ⟨3 * (1 + 2*(2*20000+1)^2), ?_⟩
  intro c α β hc hα hβ s hs
  apply Proof_S_mo_405101.real_bound hc (div_ne_zero (neg_ne_zero.mpr hα) hβ)
    (inv_ne_zero hβ) (by decide : (0:ℕ) < 402) Proof_S_mo_405101.det_bound hN
  intro p hp
  unfold Proof_S_mo_405101.OnLine
  field_simp
  linear_combination hs p hp
