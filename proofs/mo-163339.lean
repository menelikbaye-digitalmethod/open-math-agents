import OMAStatements.S_mo_163339
import Mathlib

namespace OMA.P163339

open OMA.S_mo_163339

lemma zmod_aniso : ∀ x y : ZMod 3, x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

lemma toZMod_eq_zero_iff (z : ℤ_[3]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

lemma norm_three : ‖(3 : ℤ_[3])‖ = 1 / 3 := by
  have := PadicInt.norm_p (p := 3)
  simpa using this

lemma norm_eq_one_of_toZMod_ne (z : ℤ_[3]) (h : PadicInt.toZMod z ≠ 0) : ‖z‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff, not_lt] at h
  exact le_antisymm z.norm_le_one h

/-- The core anisotropy computation over the 3-adic integers. -/
lemma core (A B C D : ℤ_[3]) (h1 : ‖A‖ = 1 ∨ ‖B‖ = 1 ∨ ‖C‖ = 1 ∨ ‖D‖ = 1) :
    ‖A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * D ^ 2‖ = 1 ∨
      ‖A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * D ^ 2‖ = 1 / 3 := by
  set φ := (PadicInt.toZMod : ℤ_[3] →+* ZMod 3)
  by_cases hab : φ A = 0 ∧ φ B = 0
  · obtain ⟨ha, hb⟩ := hab
    have ha' := (toZMod_eq_zero_iff A).1 ha
    have hb' := (toZMod_eq_zero_iff B).1 hb
    obtain ⟨A1, rfl⟩ := ((PadicInt.norm_lt_one_iff_dvd A).1 ha')
    obtain ⟨B1, rfl⟩ := ((PadicInt.norm_lt_one_iff_dvd B).1 hb')
    set R := 3 * A1 ^ 2 - 6 * B1 ^ 2 - C ^ 2 + 2 * D ^ 2 with hR
    by_cases hcd : φ C = 0 ∧ φ D = 0
    · exfalso
      have hc' := (toZMod_eq_zero_iff C).1 hcd.1
      have hd' := (toZMod_eq_zero_iff D).1 hcd.2
      have hA : ‖((3 : ℕ) : ℤ_[3]) * A1‖ < 1 := ha'
      have hB : ‖((3 : ℕ) : ℤ_[3]) * B1‖ < 1 := hb'
      rcases h1 with h | h | h | h <;> linarith
    · right
      have hQ : (((3 : ℕ) : ℤ_[3]) * A1) ^ 2 - 2 * (((3 : ℕ) : ℤ_[3]) * B1) ^ 2 - 3 * C ^ 2 +
          6 * D ^ 2 = 3 * R := by rw [hR]; push_cast; ring
      rw [hQ, norm_mul, norm_three]
      have hRn : φ R ≠ 0 := by
        intro hz
        rw [hR] at hz
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hz
        have h3' : (3 : ZMod 3) = 0 := by decide
        have h6' : (6 : ZMod 3) = 0 := by decide
        rw [h3', h6'] at hz
        have : φ C ^ 2 - 2 * φ D ^ 2 = 0 := by linear_combination -hz
        exact hcd (zmod_aniso _ _ this)
      rw [norm_eq_one_of_toZMod_ne R hRn]
      norm_num
  · left
    apply norm_eq_one_of_toZMod_ne
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    have h3' : (3 : ZMod 3) = 0 := by decide
    have h6' : (6 : ZMod 3) = 0 := by decide
    rw [h3', h6']
    intro hz
    apply hab
    exact zmod_aniso _ _ (by linear_combination hz)

lemma pick2 (x y : ℚ_[3]) : ∃ l, (l = x ∨ l = y) ∧ ‖x‖ ≤ ‖l‖ ∧ ‖y‖ ≤ ‖l‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact ⟨y, Or.inr rfl, h, le_rfl⟩
  · exact ⟨x, Or.inl rfl, le_rfl, h⟩

lemma integral (a b c d : ℚ_[3]) (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 1) :
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  obtain ⟨l1, hl1, ha1, hb1⟩ := pick2 a b
  obtain ⟨l2, hl2, hc2, hd2⟩ := pick2 c d
  obtain ⟨l, hl, h1l, h2l⟩ := pick2 l1 l2
  have hal : ‖a‖ ≤ ‖l‖ := ha1.trans h1l
  have hbl : ‖b‖ ≤ ‖l‖ := hb1.trans h1l
  have hcl : ‖c‖ ≤ ‖l‖ := hc2.trans h2l
  have hdl : ‖d‖ ≤ ‖l‖ := hd2.trans h2l
  by_contra hcon
  have hl1' : 1 < ‖l‖ := by
    by_contra hle
    push Not at hle
    exact hcon ⟨hal.trans hle, hbl.trans hle, hcl.trans hle, hdl.trans hle⟩
  have hl0 : l ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hl1'; linarith
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hs : ∀ x : ℚ_[3], ‖x‖ ≤ ‖l‖ → ‖x / l‖ ≤ 1 := fun x hx => by
    rw [norm_div, div_le_one hlpos]; exact hx
  let A : ℤ_[3] := ⟨a / l, hs a hal⟩
  let B : ℤ_[3] := ⟨b / l, hs b hbl⟩
  let C : ℤ_[3] := ⟨c / l, hs c hcl⟩
  let D : ℤ_[3] := ⟨d / l, hs d hdl⟩
  have hone : ‖A‖ = 1 ∨ ‖B‖ = 1 ∨ ‖C‖ = 1 ∨ ‖D‖ = 1 := by
    have key : ∀ x : ℚ_[3], x = l → ‖x / l‖ = 1 := fun x hx => by
      rw [hx, div_self hl0, norm_one]
    rcases hl with rfl | rfl
    · rcases hl1 with rfl | rfl
      · left; exact key _ rfl
      · right; left; exact key _ rfl
    · rcases hl2 with rfl | rfl
      · right; right; left; exact key _ rfl
      · right; right; right; exact key _ rfl
  have hQ : ((A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * D ^ 2 : ℤ_[3]) : ℚ_[3]) = 1 / l ^ 2 := by
    have c2 : ((2 : ℤ_[3]) : ℚ_[3]) = 2 := by exact_mod_cast PadicInt.coe_natCast 2
    have c3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := by exact_mod_cast PadicInt.coe_natCast 3
    have c6 : ((6 : ℤ_[3]) : ℚ_[3]) = 6 := by exact_mod_cast PadicInt.coe_natCast 6
    have hcoe : ((A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * D ^ 2 : ℤ_[3]) : ℚ_[3]) =
        (a / l) ^ 2 - 2 * (b / l) ^ 2 - 3 * (c / l) ^ 2 + 6 * (d / l) ^ 2 := by
      simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, c2, c3, c6]
      rfl
    rw [hcoe]
    field_simp
    linear_combination h
  have hn : ‖A ^ 2 - 2 * B ^ 2 - 3 * C ^ 2 + 6 * D ^ 2‖ = 1 / ‖l‖ ^ 2 := by
    rw [PadicInt.norm_def, hQ, norm_div, norm_one, norm_pow]
  have hlz := Padic.norm_eq_zpow_neg_valuation hl0
  rcases core A B C D hone with h' | h'
  · rw [hn] at h'
    have : ‖l‖ ^ 2 = 1 := by field_simp at h'; linarith
    nlinarith
  · rw [hn, hlz] at h'
    push_cast at h'
    have e1 : ((3 : ℝ) ^ (-l.valuation)) ^ 2 = (3 : ℝ) ^ (-2 * l.valuation) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [e1] at h'
    have e2 : (1 : ℝ) / (3 : ℝ) ^ (-2 * l.valuation) = (3 : ℝ) ^ (2 * l.valuation) := by
      rw [one_div, ← zpow_neg]; congr 1; ring
    have e3 : (1 : ℝ) / 3 = (3 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [e2, e3] at h'
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) h'
    omega

def Integral (x : D) : Prop := ‖x.re‖ ≤ 1 ∧ ‖x.imI‖ ≤ 1 ∧ ‖x.imJ‖ ≤ 1 ∧ ‖x.imK‖ ≤ 1

lemma integral_of_mem (x : D) (hx : x ∈ unitary D) : Integral x := by
  have h := (Unitary.mem_iff.1 hx).1
  have h' := congrArg QuaternionAlgebra.re h
  simp [QuaternionAlgebra.re_mul] at h'
  exact integral x.re x.imI x.imJ x.imK (by linear_combination h')

def Rel (x y : D) : Prop := ‖x.re - y.re‖ < 1 ∧ ‖x.imI - y.imI‖ < 1

lemma nonarch3 (p q r : ℚ_[3]) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hr : ‖r‖ < 1) :
    ‖p + q + r‖ < 1 := by
  calc ‖p + q + r‖ ≤ max ‖p + q‖ ‖r‖ := Padic.nonarchimedean _ _
    _ < 1 := max_lt ((Padic.nonarchimedean _ _).trans_lt (max_lt hp hq)) hr

lemma three_mul_lt (t : ℚ_[3]) (ht : ‖t‖ ≤ 1) : ‖3 * t‖ < 1 := by
  rw [norm_mul]
  have : ‖(3 : ℚ_[3])‖ = 1 / 3 := by
    have := Padic.norm_p (p := 3)
    simpa using this
  rw [this]; nlinarith [norm_nonneg t]

lemma int_le_one (k : ℤ) : ‖(k : ℚ_[3])‖ ≤ 1 := Padic.norm_int_le_one k

lemma mul_le (x y : ℚ_[3]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

lemma mul_lt (x y : ℚ_[3]) (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

lemma sub_le (x y : ℚ_[3]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le hx (by rw [norm_neg]; exact hy))

lemma two_le : ‖(2 : ℚ_[3])‖ ≤ 1 := by exact_mod_cast int_le_one 2

lemma rel_mul_right (x x' y : D) (hx : Integral x) (hx' : Integral x') (hy : Integral y)
    (h : Rel x x') : Rel (x * y) (x' * y) := by
  obtain ⟨xr, xi, xj, xk⟩ := hx
  obtain ⟨xr', xi', xj', xk'⟩ := hx'
  obtain ⟨yr, yi, yj, yk⟩ := hy
  obtain ⟨h1, h2⟩ := h
  constructor
  · have e : (x * y).re - (x' * y).re = (x.re - x'.re) * y.re + 2 * ((x.imI - x'.imI) * y.imI) +
        3 * ((x.imJ - x'.imJ) * y.imJ - 2 * ((x.imK - x'.imK) * y.imK)) := by
      simp [QuaternionAlgebra.re_mul]; ring
    rw [e]
    refine nonarch3 _ _ _ (mul_lt _ _ h1 yr) ?_ (three_mul_lt _ ?_)
    · rw [norm_mul]
      have := mul_lt _ _ h2 yi
      nlinarith [two_le, norm_nonneg ((x.imI - x'.imI) * y.imI), norm_nonneg (2 : ℚ_[3])]
    · apply sub_le _ _ (mul_le _ _ (sub_le _ _ xj xj') yj)
      exact mul_le _ _ two_le (mul_le _ _ (sub_le _ _ xk xk') yk)
  · have e : (x * y).imI - (x' * y).imI = (x.re - x'.re) * y.imI + (x.imI - x'.imI) * y.re +
        3 * ((x.imK - x'.imK) * y.imJ - (x.imJ - x'.imJ) * y.imK) := by
      simp [QuaternionAlgebra.imI_mul]; ring
    rw [e]
    refine nonarch3 _ _ _ (mul_lt _ _ h1 yi) (mul_lt _ _ h2 yr) (three_mul_lt _ ?_)
    exact sub_le _ _ (mul_le _ _ (sub_le _ _ xk xk') yj) (mul_le _ _ (sub_le _ _ xj xj') yk)

lemma rel_comm (x y : D) (hx : Integral x) (hy : Integral y) : Rel (x * y) (y * x) := by
  obtain ⟨xr, xi, xj, xk⟩ := hx
  obtain ⟨yr, yi, yj, yk⟩ := hy
  constructor
  · have e : (x * y).re - (y * x).re = 0 := by simp [QuaternionAlgebra.re_mul]; ring
    rw [e, norm_zero]; norm_num
  · have e : (x * y).imI - (y * x).imI = 3 * (2 * (x.imK * y.imJ) - 2 * (x.imJ * y.imK)) := by
      simp [QuaternionAlgebra.imI_mul]; ring
    rw [e]
    apply three_mul_lt
    exact sub_le _ _ (mul_le _ _ two_le (mul_le _ _ xk yj)) (mul_le _ _ two_le (mul_le _ _ xj yk))

lemma rel_trans (x y z : D) (h1 : Rel x y) (h2 : Rel y z) : Rel x z := by
  constructor
  · have : x.re - z.re = (x.re - y.re) + (y.re - z.re) := by ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt h1.1 h2.1)
  · have : x.imI - z.imI = (x.imI - y.imI) + (y.imI - z.imI) := by ring
    rw [this]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt h1.2 h2.2)

lemma integ (g : unitary D) : Integral (g : D) := integral_of_mem _ g.2

noncomputable def N : Subgroup (unitary D) where
  carrier := {g | Rel (g : D) 1}
  one_mem' := by
    show Rel ((1 : unitary D) : D) 1
    constructor <;> simp
  mul_mem' := by
    intro g h hg hh
    show Rel ((g * h : unitary D) : D) 1
    rw [Submonoid.coe_mul]
    have h1 := rel_mul_right (g : D) 1 (h : D) (integ g) (integral_of_mem 1 (one_mem _)) (integ h) hg
    rw [one_mul] at h1
    exact rel_trans _ _ _ h1 hh
  inv_mem' := by
    intro g hg
    show Rel ((g⁻¹ : unitary D) : D) 1
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    obtain ⟨h1, h2⟩ := hg
    constructor
    · simpa using h1
    · simpa using h2

lemma comm_mem (g h : unitary D) : g * h * g⁻¹ * h⁻¹ ∈ N := by
  show Rel ((g * h * g⁻¹ * h⁻¹ : unitary D) : D) 1
  have r1 := rel_comm (g : D) (h : D) (integ g) (integ h)
  have r2 := rel_mul_right _ _ ((g⁻¹ : unitary D) : D) (integ (g * h)) (integ (h * g))
    (integ g⁻¹) r1
  have r3 := rel_mul_right _ _ ((h⁻¹ : unitary D) : D) (integ (g * h * g⁻¹))
    (integ (h * g * g⁻¹)) (integ h⁻¹) r2
  have e : ((h * g * g⁻¹ * h⁻¹ : unitary D) : D) = 1 := by
    rw [show h * g * g⁻¹ * h⁻¹ = 1 by group]; rfl
  have e2 : ((h * g * g⁻¹ : unitary D) : D) * ((h⁻¹ : unitary D) : D) =
      ((h * g * g⁻¹ * h⁻¹ : unitary D) : D) := rfl
  have e1 : ((g * h * g⁻¹ : unitary D) : D) * ((h⁻¹ : unitary D) : D) =
      ((g * h * g⁻¹ * h⁻¹ : unitary D) : D) := rfl
  rw [e1, e2, e] at r3
  exact r3

theorem disproof : ¬ (type_of% @OMA.S_mo_163339.main) := by
  intro hP
  have hle : commutator (unitary D) ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    rw [commutatorElement_def]
    exact comm_mem g h
  have hm : (-1 : D) ∈ unitary D := by
    rw [Unitary.mem_iff]; constructor <;> simp
  have hmem : (⟨-1, hm⟩ : unitary D) ∈ N := hle (by rw [hP.commutator_eq_top]; trivial)
  have h1 := hmem.1
  have : ((⟨-1, hm⟩ : unitary D) : D).re - (1 : D).re = -2 := by simp; norm_num
  rw [this] at h1
  have h2 : ‖(-2 : ℚ_[3])‖ = 1 := by
    rw [norm_neg]
    apply le_antisymm two_le
    by_contra hlt
    push Not at hlt
    have := (Padic.norm_intCast_lt_one_iff (p := 3) (k := 2)).1 (by exact_mod_cast hlt)
    omega
  rw [h2] at h1
  exact lt_irrefl _ h1

end OMA.P163339

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163339.main) := OMA.P163339.disproof
