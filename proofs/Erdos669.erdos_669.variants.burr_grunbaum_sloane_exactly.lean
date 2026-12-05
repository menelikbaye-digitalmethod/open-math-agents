import FormalConjectures.ErdosProblems.«669»
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The orchard asymptotic from the nodal cubic and extension by a generic point.

The construction and count use @jes5199's shorter proof of Erdős 211 sharpness
(PR #62762). The upper bound and extension step are from @luciusacarr's
original proof of this statement (PR #835). The line API is adapted from
Formal Conjectures, Erdős 211. -/

namespace OrchardCubic

open EuclideanGeometry
open scoped Classical

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration. -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-- Membership means that two distinct points of the configuration generate the line. -/
theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

/-- A span of two distinct points is a geometric line. -/
theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line. -/
theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

/-- Every determined line is one-dimensional. -/
theorem isLine_of_mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ determinedLines s) : IsLine L := by
  obtain ⟨a, _, b, _, hab, rfl⟩ := mem_determinedLines.mp hL
  exact isLine_pair hab

/-- The finite image counts precisely all geometric lines containing at least two points. -/
theorem determinedLines_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ IsLine L ∧ 2 ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by
  classical
  have hcard : ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard =
      (s.filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hcard]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab, heq⟩ := mem_determinedLines.mp h
    refine ⟨isLine_of_mem_determinedLines h, ?_⟩
    apply Nat.succ_le_iff.mpr
    apply Finset.one_lt_card.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, heq ▸ left_mem_affineSpan_pair ℝ a b⟩,
      b, Finset.mem_filter.mpr ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ a b⟩, hab⟩
  · rintro ⟨hL, hcard⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hcard)
    exact mem_determinedLines.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      b, (Finset.mem_filter.mp hb).1,
      hab, line_pair_eq hL (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab⟩

open scoped Classical in
/-- The fiber over a geometric line consists of the ordered pairs of distinct incident points. -/
theorem pair_fiber_eq {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L) :
    (s.offDiag.filter fun p => line[ℝ, p.1, p.2] = L) =
      (s.filter fun p => p ∈ L).offDiag := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨ha, hb, hab⟩, heq⟩
    exact ⟨⟨ha, heq ▸ left_mem_affineSpan_pair ℝ p.1 p.2⟩,
      ⟨hb, heq ▸ right_mem_affineSpan_pair ℝ p.1 p.2⟩, hab⟩
  · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
    exact ⟨⟨ha, hb, hab⟩, line_pair_eq hL haL hbL hab⟩

open scoped Classical in
/-- Exact double counting: each ordered pair belongs to its unique determined line. -/
theorem ordered_pair_count (s : Finset ℝ²) :
    s.card * (s.card - 1) = ∑ L ∈ determinedLines s,
      (s.filter fun p => p ∈ L).card * ((s.filter fun p => p ∈ L).card - 1) := by
  classical
  have h := Finset.card_eq_sum_card_image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) s.offDiag
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hoff] at h
  calc
    s.card * (s.card - 1) = _ := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [pair_fiber_eq (isLine_of_mem_determinedLines hL), Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]

noncomputable def X (t : ℝ) : ℝ := t / (1 + t ^ 2)

noncomputable def pt (t : ℝ) : ℝ² := WithLp.toLp 2 ![X t, t - X t]

lemma pt0 (t : ℝ) : pt t 0 = X t := rfl
lemma pt1 (t : ℝ) : pt t 1 = t - X t := rfl

lemma pt_inj {a b : ℝ} (h : pt a = pt b) : a = b := by
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [pt0, pt1] at h0 h1
  linarith

lemma key (a b c : ℝ) :
    (X b - X a) * (c - a) - (X c - X a) * (b - a) =
      (b - a) * (c - a) * (c - b) * (a + b + c - a * b * c) /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
  have ha : (1 + a ^ 2) ≠ 0 := by positivity
  have hb : (1 + b ^ 2) ≠ 0 := by positivity
  have hc : (1 + c ^ 2) ≠ 0 := by positivity
  unfold X
  field_simp
  ring

lemma mem_line_iff {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pt c ∈ line[ℝ, pt a, pt b] ↔ a + b + c = a * b * c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hden : ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) ≠ 0 := by positivity
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun p : ℝ² => p 0) hr
    have h1 := congrArg (fun p : ℝ² => p 1) hr
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pt0, pt1] at h0 h1
    have hs : c - a = r * (b - a) := by linarith
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [hs, ← h0]; ring
    rw [key, div_eq_zero_iff] at hD
    linarith [(mul_eq_zero.mp (hD.resolve_right hden)).resolve_left
      (mul_ne_zero (mul_ne_zero hba hca) hcb)]
  · intro h
    refine ⟨(c - a) / (b - a), ?_⟩
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [key]
      have : a + b + c - a * b * c = 0 := by linarith
      rw [this]; simp
    set r := (c - a) / (b - a) with hrdef
    have hr : r * (b - a) = c - a := div_mul_cancel₀ _ hba
    have e0 : (1 - r) * X a + r * X b = X c := by
      have : (r * (X b - X a)) * (b - a) = (X c - X a) * (b - a) := by
        rw [mul_right_comm, hr]; linarith
      have := mul_right_cancel₀ hba this
      linarith
    ext i
    fin_cases i <;> simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, pt0, pt1] <;> linarith

lemma tan_identity {α β γ : ℝ} (ha : Real.cos α ≠ 0) (hb : Real.cos β ≠ 0)
    (hc : Real.cos γ ≠ 0) :
    Real.tan α + Real.tan β + Real.tan γ - Real.tan α * Real.tan β * Real.tan γ =
      Real.sin (α + β + γ) / (Real.cos α * Real.cos β * Real.cos γ) := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.sin_add, Real.sin_add, Real.cos_add]
  field_simp
  ring

/-- the parameter of index k -/
noncomputable def θ (m : ℕ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / (2 * m + 1)

noncomputable def P (m : ℕ) (k : ℤ) : ℝ² := pt (Real.tan (θ m k))

def I (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m

noncomputable def S (m : ℕ) : Finset ℝ² := (I m).image (P m)

lemma θ_mem {m : ℕ} {k : ℤ} (hk : k ∈ I m) : θ m k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  simp only [I, Finset.mem_Icc] at hk
  have hk1 : (-(m : ℝ)) ≤ k := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  unfold θ
  constructor
  · rw [lt_div_iff₀ hn]; nlinarith
  · rw [div_lt_iff₀ hn]; nlinarith

lemma cos_ne {m : ℕ} {k : ℤ} (hk : k ∈ I m) : Real.cos (θ m k) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo (θ_mem hk)).ne'

lemma tan_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m)
    (h : Real.tan (θ m k) = Real.tan (θ m l)) : k = l := by
  have := Real.injOn_tan (θ_mem hk) (θ_mem hl) h
  unfold θ at this
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  have hpi := Real.pi_pos
  rw [div_left_inj' hn.ne'] at this
  exact_mod_cast mul_right_cancel₀ hpi.ne' this

lemma P_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m) (h : P m k = P m l) : k = l :=
  tan_inj hk hl (pt_inj h)

lemma uniq {m : ℕ} {a b : ℤ} (ha : a ∈ I m) (hb : b ∈ I m) (h : (2 * (m : ℤ) + 1) ∣ a - b) :
    a = b := by
  simp only [I, Finset.mem_Icc] at ha hb
  obtain ⟨u, hu⟩ := h
  rcases lt_trichotomy u 0 with hu0 | hu0 | hu0
  · nlinarith
  · subst hu0; linarith
  · nlinarith

lemma sin_zero_iff (m : ℕ) (i j l : ℤ) :
    Real.sin (θ m i + θ m j + θ m l) = 0 ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  have hpi := Real.pi_pos
  have hsum : θ m i + θ m j + θ m l = ((i + j + l : ℤ) : ℝ) * Real.pi / (2 * m + 1) := by
    unfold θ; push_cast; ring
  rw [hsum, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [eq_div_iff hn.ne'] at hu
    have : ((u : ℝ) * (2 * m + 1)) * Real.pi = ((i + j + l : ℤ) : ℝ) * Real.pi := by
      linarith
    have := mul_right_cancel₀ hpi.ne' this
    have : (((i + j + l : ℤ)) : ℝ) = ((2 * (m : ℤ) + 1) * u : ℤ) := by
      push_cast at this ⊢; linarith
    exact_mod_cast this
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu, eq_div_iff hn.ne']
    push_cast
    ring

lemma idx_line {m : ℕ} {i j l : ℤ} (hi : i ∈ I m) (hj : j ∈ I m) (hl : l ∈ I m)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    P m l ∈ line[ℝ, P m i, P m j] ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  unfold P
  rw [mem_line_iff (fun h => hij (tan_inj hi hj h)) (fun h => hil (tan_inj hi hl h))
    (fun h => hjl (tan_inj hj hl h)), ← sin_zero_iff]
  have e := tan_identity (cos_ne hi) (cos_ne hj) (cos_ne hl)
  have hc : Real.cos (θ m i) * Real.cos (θ m j) * Real.cos (θ m l) ≠ 0 := by
    have := cos_ne hi; have := cos_ne hj; have := cos_ne hl; positivity
  constructor
  · intro h
    have : Real.sin (θ m i + θ m j + θ m l) / (Real.cos (θ m i) * Real.cos (θ m j) *
        Real.cos (θ m l)) = 0 := by rw [← e]; linarith
    exact (div_eq_zero_iff.mp this).resolve_right hc
  · intro h
    have : Real.tan (θ m i) + Real.tan (θ m j) + Real.tan (θ m l) -
        Real.tan (θ m i) * Real.tan (θ m j) * Real.tan (θ m l) = 0 := by rw [e, h]; simp
    linarith

/-- reduction into the window -/
def w (m : ℕ) (z : ℤ) : ℤ := (z + m) % (2 * (m : ℤ) + 1) - m

lemma w_mem (m : ℕ) (z : ℤ) : w m z ∈ I m := by
  have hn : (0 : ℤ) < (2 * (m : ℤ) + 1) := by positivity
  have h1 := Int.emod_nonneg (z + m) hn.ne'
  have h2 := Int.emod_lt_of_pos (z + m) hn
  simp only [I, Finset.mem_Icc, w]
  constructor <;> omega

lemma w_dvd (m : ℕ) (z : ℤ) : (2 * (m : ℤ) + 1) ∣ z - w m z := by
  unfold w
  rw [Int.emod_def]
  exact ⟨(z + m) / (2 * (m : ℤ) + 1), by ring⟩

lemma filter_card (m : ℕ) (L : AffineSubspace ℝ ℝ²) :
    ((S m).filter fun p => p ∈ L).card = ((I m).filter fun k => P m k ∈ L).card := by
  unfold S
  rw [Finset.filter_image]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact P_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab

lemma card_S (m : ℕ) : (S m).card = 2 * m + 1 := by
  unfold S
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => P_inj ha hb hab)]
  simp only [I, Int.card_Icc]
  omega

lemma le_three (m : ℕ) (L : AffineSubspace ℝ ℝ²) (hL : IsLine L) :
    ((S m).filter fun p => p ∈ L).card ≤ 3 := by
  rw [filter_card]
  by_contra hc
  push Not at hc
  set J := (I m).filter fun k => P m k ∈ L with hJ
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  have hc2 : 1 < ((J.erase i).erase j).card := by
    have h1 := Finset.card_erase_of_mem hi
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)
    omega
  obtain ⟨l, hl, q, hq, hlq⟩ := Finset.one_lt_card.mp hc2
  simp only [Finset.mem_erase] at hl hq
  have hiJ := Finset.mem_filter.mp hi
  have hjJ := Finset.mem_filter.mp hj
  have hlJ := Finset.mem_filter.mp hl.2.2
  have hqJ := Finset.mem_filter.mp hq.2.2
  have hLeq : line[ℝ, P m i, P m j] = L :=
    line_pair_eq hL hiJ.2 hjJ.2 (fun h => hij (P_inj hiJ.1 hjJ.1 h))
  have d1 := (idx_line hiJ.1 hjJ.1 hlJ.1 hij (Ne.symm hl.2.1) (Ne.symm hl.1)).mp
    (hLeq ▸ hlJ.2)
  have d2 := (idx_line hiJ.1 hjJ.1 hqJ.1 hij (Ne.symm hq.2.1) (Ne.symm hq.1)).mp
    (hLeq ▸ hqJ.2)
  apply hlq
  apply uniq hlJ.1 hqJ.1
  have := dvd_sub d1 d2
  rwa [show i + j + l - (i + j + q) = l - q by ring] at this

lemma ge_two (m : ℕ) {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m)) :
    2 ≤ ((S m).filter fun p => p ∈ L).card := by
  have h := (determinedLines_eq.mp hL).2
  have hc : (((S m) : Set ℝ²) ∩ (L : Set ℝ²)).ncard = ((S m).filter fun p => p ∈ L).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rwa [hc] at h

/-- the index set of the points of `S m` on `L` -/
noncomputable def g (m : ℕ) (L : AffineSubspace ℝ ℝ²) : Finset ℤ :=
  (I m).filter fun k => P m k ∈ L

lemma g_two {m : ℕ} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m))
    (h3 : ((S m).filter fun p => p ∈ L).card ≠ 3) :
    ∃ i j, i ≠ j ∧ g m L = {i, j} := by
  have h2 := ge_two m hL
  have h3' := le_three m L (isLine_of_mem_determinedLines hL)
  rw [filter_card] at h2 h3 h3'
  have : (g m L).card = 2 := by unfold g; omega
  exact Finset.card_eq_two.mp this

lemma D2_le (m : ℕ) :
    ((determinedLines (S m)).filter fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3).card ≤
      2 * m + 1 := by
  set T : Finset (Finset ℤ) := (I m).image (fun i => ({i, w m (-2 * i)} : Finset ℤ)) with hT
  have hTc : T.card ≤ 2 * m + 1 := by
    refine Finset.card_image_le.trans ?_
    simp only [I, Int.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn (g m) ?_ ?_) hTc
  · intro L hL
    have hL' := Finset.mem_filter.mp hL
    obtain ⟨i, j, hij, hg⟩ := g_two hL'.1 hL'.2
    have hi : i ∈ g m L := by rw [hg]; simp
    have hj : j ∈ g m L := by rw [hg]; simp
    have hiJ := Finset.mem_filter.mp hi
    have hjJ := Finset.mem_filter.mp hj
    have hLeq : line[ℝ, P m i, P m j] = L :=
      line_pair_eq (isLine_of_mem_determinedLines hL'.1) hiJ.2 hjJ.2
        (fun h => hij (P_inj hiJ.1 hjJ.1 h))
    set l := w m (-(i + j)) with hl
    have hlI : l ∈ I m := w_mem m _
    have hdl : (2 * (m : ℤ) + 1) ∣ i + j + l := by
      have := w_dvd m (-(i + j))
      have e : i + j + l = -(-(i + j) - w m (-(i + j))) := by rw [hl]; ring
      rw [e]
      exact (dvd_neg).mpr this
    have hlij : l = i ∨ l = j := by
      by_contra hne
      push Not at hne
      have hmem := (idx_line hiJ.1 hjJ.1 hlI hij (Ne.symm hne.1) (Ne.symm hne.2)).mpr hdl
      rw [hLeq] at hmem
      have : l ∈ g m L := Finset.mem_filter.mpr ⟨hlI, hmem⟩
      rw [hg] at this
      simp at this
      tauto
    have key : ∀ a b, b ∈ I m → l = a → a + b = i + j → b = w m (-2 * a) := fun a b hb h hs =>
      uniq hb (w_mem m _) (by
        rw [show b - w m (-2 * a) = (i + j + l) + (-2 * a - w m (-2 * a)) by rw [h, ← hs]; ring]
        exact dvd_add hdl (w_dvd m _))
    rw [hT, Finset.mem_coe, Finset.mem_image]
    rcases hlij with h | h
    · exact ⟨i, hiJ.1, by rw [hg, key i j hjJ.1 h rfl]⟩
    · exact ⟨j, hjJ.1, by rw [hg, key j i hiJ.1 h (add_comm _ _), Finset.pair_comm]⟩
  · intro L hL L' hL' hgg
    have hL1 := Finset.mem_filter.mp hL
    have hL1' := Finset.mem_filter.mp hL'
    obtain ⟨i, j, hij, hg⟩ := g_two hL1.1 hL1.2
    have hi : i ∈ g m L := by rw [hg]; simp
    have hj : j ∈ g m L := by rw [hg]; simp
    have hi' : i ∈ g m L' := by rw [← hgg]; exact hi
    have hj' : j ∈ g m L' := by rw [← hgg]; exact hj
    have hiJ := Finset.mem_filter.mp hi
    have hjJ := Finset.mem_filter.mp hj
    have hiJ' := Finset.mem_filter.mp hi'
    have hjJ' := Finset.mem_filter.mp hj'
    have hne : P m i ≠ P m j := fun h => hij (P_inj hiJ.1 hjJ.1 h)
    rw [← line_pair_eq (isLine_of_mem_determinedLines hL1.1) hiJ.2 hjJ.2 hne,
      ← line_pair_eq (isLine_of_mem_determinedLines hL1'.1) hiJ'.2 hjJ'.2 hne]

lemma count (m : ℕ) :
    6 * ((determinedLines (S m)).filter fun L => ((S m).filter fun p => p ∈ L).card = 3).card +
      2 * ((determinedLines (S m)).filter
        fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3).card = (2 * m + 1) * (2 * m) := by
  have h := ordered_pair_count (S m)
  rw [card_S, ← Finset.sum_filter_add_sum_filter_not _
    (fun L => ((S m).filter fun p => p ∈ L).card = 3)] at h
  have e1 : ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ((S m).filter fun p => p ∈ L).card = 3),
      ((S m).filter fun p => p ∈ L).card * (((S m).filter fun p => p ∈ L).card - 1) =
      ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ((S m).filter fun p => p ∈ L).card = 3), 6 := by
    apply Finset.sum_congr rfl
    intro L hL
    rw [(Finset.mem_filter.mp hL).2]
  have e2 : ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3),
      ((S m).filter fun p => p ∈ L).card * (((S m).filter fun p => p ∈ L).card - 1) =
      ∑ L ∈ (determinedLines (S m)).filter
      (fun L => ¬ ((S m).filter fun p => p ∈ L).card = 3), 2 := by
    apply Finset.sum_congr rfl
    intro L hL
    have hL' := Finset.mem_filter.mp hL
    have h2 := ge_two m hL'.1
    have h3 := le_three m L (isLine_of_mem_determinedLines hL'.1)
    have : ((S m).filter fun p => p ∈ L).card = 2 := by omega
    rw [this]
  rw [e1, e2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
  have e3 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [e3] at h
  linarith

end OrchardCubic

namespace OrchardProof

open Filter Erdos669
open scoped EuclideanGeometry

lemma ncard_lines_three_le (S : Finset ℝ²) :
    3 * (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard ≤ S.card.choose 2 := by
  classical
  have hfin : (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).Finite := by
    refine ((S.finite_toSet.prod S.finite_toSet).image
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset ?_
    rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
    exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩
  let TF : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hTF_card : TF.card = (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset TF, Set.Finite.coe_toFinset]
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ (L : Set ℝ²))
  have hpts_card : ∀ L ∈ TF, 3 ≤ ((pts L).powersetCard 2).card := by
    intro L hL
    have hLT : L ∈ linesWithAtLeastPointsFor 3 (S : Set ℝ²) := hfin.mem_toFinset.mp hL
    have hnc : 3 ≤ ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := hLT.2
    have heq : (L : Set ℝ²) ∩ (S : Set ℝ²) = ((pts L : Finset ℝ²) : Set ℝ²) := by
      ext p
      simp [pts, and_comm]
    rw [heq, Set.ncard_coe_finset] at hnc
    rw [Finset.card_powersetCard]
    have hch : Nat.choose 3 2 ≤ Nat.choose (pts L).card 2 := Nat.choose_le_choose 2 hnc
    exact le_trans (by decide) hch
  have hdisj : (TF : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (pts L).powersetCard 2) := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_powersetCard] at he₁ he₂
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he₁.2
    have ha₁ : a ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp (he₁.1 (by simp))).2
    have hb₁ : b ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp (he₁.1 (by simp))).2
    have ha₂ : a ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp (he₂.1 (by simp))).2
    have hb₂ : b ∈ (L₂ : Set ℝ²) := (Finset.mem_filter.mp (he₂.1 (by simp))).2
    have h1T : L₁ ∈ linesWithAtLeastPointsFor 3 (S : Set ℝ²) := hfin.mem_toFinset.mp hL₁
    have h2T : L₂ ∈ linesWithAtLeastPointsFor 3 (S : Set ℝ²) := hfin.mem_toFinset.mp hL₂
    rcases h1T.1 with ⟨p₁, -, q₁, -, hpq₁, rfl⟩
    rcases h2T.1 with ⟨p₂, -, q₂, -, hpq₂, rfl⟩
    have hspan₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne ha₁ hb₁ hab
    have hspan₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne ha₂ hb₂ hab
    exact hne (hspan₁.symm.trans hspan₂)
  have hsub : TF.biUnion (fun L => (pts L).powersetCard 2) ⊆ S.powersetCard 2 := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨L, _, heL⟩
    rw [Finset.mem_powersetCard] at heL ⊢
    exact ⟨heL.1.trans (Finset.filter_subset _ _), heL.2⟩
  calc 3 * (linesWithAtLeastPointsFor 3 (S : Set ℝ²)).ncard
      = 3 * TF.card := by rw [hTF_card]
    _ = ∑ _L ∈ TF, 3 := by simp [mul_comm]
    _ ≤ ∑ L ∈ TF, ((pts L).powersetCard 2).card := Finset.sum_le_sum hpts_card
    _ = (TF.biUnion (fun L => (pts L).powersetCard 2)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

lemma three_mul_maxLinesAtLeast_le (n : ℕ) :
    3 * maxLinesAtLeast 3 n ≤ n.choose 2 := by
  have hsup : maxLinesAtLeast 3 n ≤ n.choose 2 / 3 := by
    refine csSup_le' ?_
    rintro m ⟨S, rfl, rfl⟩
    exact Nat.le_div_iff_mul_le (by decide : 0 < 3) |>.mpr
      (by simpa [Nat.mul_comm] using ncard_lines_three_le S)
  have hmul := Nat.mul_le_mul_left 3 hsup
  exact hmul.trans (Nat.mul_div_le (n.choose 2) 3)


lemma lower_bound_odd_exactly {n : ℕ} (hn : Odd n) (_hn3 : 3 ≤ n) :
    n.choose 2 ≤ 3 * maxLinesExactly 3 n + 2 * n := by
  classical
  obtain ⟨m, rfl⟩ := hn
  let s := OrchardCubic.S m
  let T := (OrchardCubic.determinedLines s).filter (fun L =>
    (s.filter (fun p => p ∈ L)).card = 3)
  have hset : (T : Set (AffineSubspace ℝ ℝ²)) = EuclideanGeometry.linesWithPointsFor 3 (s : Set ℝ²) := by
    ext L
    simp only [T, Finset.mem_coe, Finset.mem_filter, OrchardCubic.mem_determinedLines]
    have hcard : ((L : Set ℝ²) ∩ (s : Set ℝ²)).ncard = (s.filter (fun p => p ∈ L)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext p
      simp [and_comm]
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, heq⟩, hthree⟩
      exact ⟨⟨a, ha, b, hb, hab, heq⟩, hcard.trans hthree⟩
    · rintro ⟨⟨a, ha, b, hb, hab, heq⟩, hthree⟩
      exact ⟨⟨a, ha, b, hb, hab, heq⟩, hcard.symm.trans hthree⟩
  have hmax : T.card ≤ maxLinesExactly 3 (2 * m + 1) := by
    apply le_csSup (lineCountsExactly_bddAbove _ _)
    exact ⟨s, OrchardCubic.card_S m, by rw [← hset, Set.ncard_coe_finset]⟩
  have hcount := OrchardCubic.count m
  have hD2 := OrchardCubic.D2_le m
  change 6 * T.card + _ = _ at hcount
  rw [Nat.choose_two_right, show 2 * m + 1 - 1 = 2 * m by omega]
  omega

lemma collinear_iff_det_zero {a b c : ℝ²} (hab : a ≠ b) :
    Collinear ℝ ({a, b, c} : Set ℝ²) ↔
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  constructor
  · intro hcol
    have hc : c ∈ line[ℝ, a, b] :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
    have h0 := congrArg (fun p : ℝ² => p 0) ht
    have h1 := congrArg (fun p : ℝ² => p 1) ht
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have h0' : c 0 - a 0 = t * (b 0 - a 0) := by linarith
    have h1' : c 1 - a 1 = t * (b 1 - a 1) := by linarith
    rw [h0', h1']
    ring
  · intro hdet
    have hdiff : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not, sub_eq_zero] at hc
      apply hab
      ext i
      fin_cases i <;> [exact hc.1.symm; exact hc.2.symm]
    have hmem : c ∈ line[ℝ, a, b] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      have heq_coords : ∀ t : ℝ, (AffineMap.lineMap a b t) 0 = c 0 →
          (AffineMap.lineMap a b t) 1 = c 1 → AffineMap.lineMap a b t = c := by
        intro t h0 h1
        ext i
        fin_cases i
        · exact h0
        · exact h1
      rcases hdiff with hdx | hdy
      · refine ⟨(c 0 - a 0) / (b 0 - a 0), heq_coords _ ?_ ?_⟩
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          linarith
      · refine ⟨(c 1 - a 1) / (b 1 - a 1), heq_coords _ ?_ ?_⟩
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp
          ring
    refine ((collinear_insert_iff_of_mem_affineSpan hmem).2 (collinear_pair ℝ a b)).subset ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto

noncomputable def parabola (t : ℝ) : ℝ² := !₂[t, t ^ 2]

lemma parabola_injective : Function.Injective parabola := by
  intro t₁ t₂ h
  exact congrArg (fun p : ℝ² => p 0) h

lemma parabola_not_collinear {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    ¬ Collinear ℝ ({parabola t₁, parabola t₂, parabola t₃} : Set ℝ²) := by
  have hab : parabola t₁ ≠ parabola t₂ := fun h => h12 (parabola_injective h)
  rw [collinear_iff_det_zero hab]
  dsimp [parabola]
  intro hdet
  have hfac : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) = 0 := by
    have : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) =
        (t₂ - t₁) * (t₃ ^ 2 - t₁ ^ 2) - (t₂ ^ 2 - t₁ ^ 2) * (t₃ - t₁) := by ring
    linarith
  rcases mul_eq_zero.mp hfac with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact h12 (sub_eq_zero.mp h'').symm
    · exact h13 (sub_eq_zero.mp h'').symm
  · exact h23 (sub_eq_zero.mp h').symm

lemma maxLinesExactly_le_succ (k m : ℕ) :
    maxLinesExactly k m ≤ maxLinesExactly k (m + 1) := by
  classical
  refine csSup_le' ?_
  rintro c ⟨S, rfl, rfl⟩
  have hfin : (EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²)).Finite := by
    refine ((S.finite_toSet.prod S.finite_toSet).image
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset ?_
    rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
    exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩
  let TF : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  let N := 2 * TF.card + S.card + 1
  let badS : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => parabola (i.val : ℝ) ∈ S)
  let badL : AffineSubspace ℝ ℝ² → Finset (Fin N) :=
    fun L => Finset.univ.filter (fun i : Fin N => parabola (i.val : ℝ) ∈ (L : Set ℝ²))
  have hbadS : badS.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun i => parabola (i.val : ℝ)) ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext (by exact_mod_cast parabola_injective hij)
  have hbadL : ∀ L ∈ TF, (badL L).card ≤ 2 := by
    intro L hL
    by_contra! hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp ht_card
    have hi₁ : parabola (i₁.val : ℝ) ∈ (L : Set ℝ²) :=
      (Finset.mem_filter.mp (ht_sub (by simp))).2
    have hi₂ : parabola (i₂.val : ℝ) ∈ (L : Set ℝ²) :=
      (Finset.mem_filter.mp (ht_sub (by simp))).2
    have hi₃ : parabola (i₃.val : ℝ) ∈ (L : Set ℝ²) :=
      (Finset.mem_filter.mp (ht_sub (by simp))).2
    have hLT := hfin.mem_toFinset.mp hL
    rcases hLT.1 with ⟨p, -, q, -, hpq, rfl⟩
    have hp12 : parabola (i₁.val : ℝ) ≠ parabola (i₂.val : ℝ) :=
      fun h => h12 (Fin.ext (by exact_mod_cast parabola_injective h))
    have hsp : line[ℝ, parabola (i₁.val : ℝ), parabola (i₂.val : ℝ)] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hi₁ hi₂ hp12
    rw [← hsp] at hi₃
    have hcol : Collinear ℝ ({parabola (i₁.val : ℝ), parabola (i₂.val : ℝ),
        parabola (i₃.val : ℝ)} : Set ℝ²) := by
      refine ((collinear_insert_iff_of_mem_affineSpan hi₃).2 (collinear_pair ℝ _ _)).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hn12 : (i₁.val : ℝ) ≠ (i₂.val : ℝ) := by
      intro h; exact h12 (Fin.ext (by exact_mod_cast h))
    have hn13 : (i₁.val : ℝ) ≠ (i₃.val : ℝ) := by
      intro h; exact h13 (Fin.ext (by exact_mod_cast h))
    have hn23 : (i₂.val : ℝ) ≠ (i₃.val : ℝ) := by
      intro h; exact h23 (Fin.ext (by exact_mod_cast h))
    exact parabola_not_collinear hn12 hn13 hn23 hcol
  let badAll : Finset (Fin N) := badS ∪ TF.biUnion badL
  have hbadAll : badAll.card < N := by
    calc badAll.card ≤ badS.card + (TF.biUnion badL).card := Finset.card_union_le _ _
      _ ≤ S.card + ∑ L ∈ TF, (badL L).card := Nat.add_le_add hbadS Finset.card_biUnion_le
      _ ≤ S.card + ∑ _L ∈ TF, 2 := Nat.add_le_add_left (Finset.sum_le_sum hbadL) _
      _ = S.card + 2 * TF.card := by simp [mul_comm]
      _ < N := by omega
  have hne_univ : badAll ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hbadAll
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, i₀ ∉ badAll := by
    by_contra hc
    push Not at hc
    apply hne_univ
    ext x
    simp [hc x]
  let q := parabola (i₀.val : ℝ)
  have hqS : q ∉ S := by
    intro h
    apply hi₀
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hqL : ∀ L ∈ TF, q ∉ (L : Set ℝ²) := by
    intro L hL hmem
    apply hi₀
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨L, hL,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
  let T : Finset ℝ² := insert q S
  have hT_card : T.card = S.card + 1 := Finset.card_insert_of_notMem hqS
  have hsub : EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²) ⊆
      EuclideanGeometry.linesWithPointsFor k (T : Set ℝ²) := by
    intro L hL
    have hL_TF : L ∈ TF := hfin.mem_toFinset.mpr hL
    have hq_not_L : q ∉ (L : Set ℝ²) := hqL L hL_TF
    rcases hL with ⟨⟨p, hp, r, hr, hpr, rfl⟩, hnc⟩
    refine ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp),
        r, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hr), hpr, rfl⟩, ?_⟩
    have hinter : ↑(affineSpan ℝ {p, r}) ∩ (T : Set ℝ²) =
        ↑(affineSpan ℝ {p, r}) ∩ (S : Set ℝ²) := by
      ext z
      simp only [Set.mem_inter_iff, SetLike.mem_coe, T, Finset.mem_insert]
      constructor
      · rintro ⟨hzL, rfl | hzS⟩
        · exact absurd hzL hq_not_L
        · exact ⟨hzL, hzS⟩
      · rintro ⟨hzL, hzS⟩
        exact ⟨hzL, Or.inr hzS⟩
    rw [hinter]
    exact hnc
  have hfinT : (EuclideanGeometry.linesWithPointsFor k (T : Set ℝ²)).Finite := by
    refine ((T.finite_toSet.prod T.finite_toSet).image
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset ?_
    rintro L ⟨⟨p, hp, r, hr, -, rfl⟩, -⟩
    exact ⟨(p, r), Set.mk_mem_prod hp hr, rfl⟩
  exact le_csSup_of_le (lineCountsExactly_bddAbove k (S.card + 1)) ⟨T, hT_card, rfl⟩
    (Set.ncard_le_ncard hsub hfinT)

end OrchardProof

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
  have hup_nat : 3 * Erdos669.maxLinesExactly 3 n ≤ n.choose 2 := by
    have h1 := Erdos669.erdos_669.variants.exactly_le_atLeast 3 n
    have h2 := OrchardProof.three_mul_maxLinesAtLeast_le n
    omega
  have hlow_nat : (n - 1).choose 2 ≤ 3 * Erdos669.maxLinesExactly 3 n + 2 * n := by
    rcases Nat.even_or_odd n with hev | hod
    · have hod' : Odd (n - 1) := by
        rcases hev with ⟨k, rfl⟩
        refine ⟨k - 1, ?_⟩
        omega
      have h1 : (n - 1).choose 2 ≤ 3 * Erdos669.maxLinesExactly 3 (n - 1) + 2 * (n - 1) :=
        OrchardProof.lower_bound_odd_exactly hod' (by omega)
      have hmono := OrchardProof.maxLinesExactly_le_succ 3 (n - 1)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at hmono
      omega
    · have h1 : n.choose 2 ≤ 3 * Erdos669.maxLinesExactly 3 n + 2 * n :=
        OrchardProof.lower_bound_odd_exactly hod (by omega)
      have h2 : (n - 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n 1)
      omega
  have hup : (Erdos669.maxLinesExactly 3 n : ℝ) ≤ (n : ℝ) ^ 2 / 6 := by
    have h1 : (3 * Erdos669.maxLinesExactly 3 n : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hup_nat
    rw [Nat.cast_choose_two] at h1
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hlow : (n : ℝ) ^ 2 / 6 - 2 * (n : ℝ) ≤ (Erdos669.maxLinesExactly 3 n : ℝ) := by
    have h1 : (((n - 1).choose 2 : ℕ) : ℝ) ≤ (3 * Erdos669.maxLinesExactly 3 n + 2 * n : ℝ) := by
      exact_mod_cast hlow_nat
    rw [Nat.cast_choose_two] at h1
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn1] at h1
    linarith
  conv_rhs => rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith
