import OMAStatements.S_mo_217404

open scoped BigOperators ENNReal

namespace CircleThird

/-!
The first three distributions have disjoint supports on twelve equal cells.
The fourth has constant density on each of sixty equal cells. The entries
below are unnormalized masses, so all checks on the cut positions use rationals.
-/

private def color : Fin 12 → Fin 3 := ![2, 1, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0]
private def weight : Fin 12 → ℕ := ![29, 21, 1, 13, 27, 5, 10, 8, 2, 9, 25, 29]
private def mass3 (i : Fin 3) (k : Fin 12) : ℕ := if color k = i then weight k else 0

private def mass4 : Fin 60 → ℕ :=
  ![0, 0, 1233, 0, 0, 651, 0, 0, 955, 0, 0, 142, 0, 0, 0,
    0, 0, 0, 387, 0, 780, 0, 0, 780, 0, 0, 277, 0, 0, 0,
    0, 0, 0, 285, 0, 0, 319, 319, 0, 0, 0, 0, 0, 233, 0,
    0, 0, 359, 359, 0, 0, 0, 467, 830, 0, 0, 412, 412, 412, 387]

private def prefixMass {n : ℕ} (mass : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), mass j

private def total {n : ℕ} (mass : Fin n → ℕ) : ℕ := prefixMass mass n

-- Check the prefix tables once so the box enumeration can use direct lookups.
private def coarsePrefix : Fin 3 → Fin 12 → ℕ :=
  ![![0, 0, 0, 0, 0, 27, 27, 37, 37, 39, 39, 39],
    ![0, 0, 21, 21, 34, 34, 39, 39, 39, 39, 39, 64],
    ![0, 29, 29, 30, 30, 30, 30, 30, 38, 38, 47, 47]]

private def coarseTotal : Fin 3 → ℕ := ![68, 64, 47]

private theorem coarsePrefix_eq (i : Fin 3) (k : Fin 12) :
    coarsePrefix i k = prefixMass (mass3 i) k.val :=
  (by decide +kernel : ∀ i k, coarsePrefix i k = prefixMass (mass3 i) k.val) i k

private theorem coarseTotal_eq (i : Fin 3) : coarseTotal i = total (mass3 i) :=
  (by decide +kernel : ∀ i, coarseTotal i = total (mass3 i)) i

private def finePrefix : Fin 60 → ℕ :=
  ![0, 0, 0, 1233, 1233, 1233, 1884, 1884, 1884, 2839, 2839, 2839,
    2981, 2981, 2981, 2981, 2981, 2981, 2981, 3368, 3368, 4148, 4148, 4148,
    4928, 4928, 4928, 5205, 5205, 5205, 5205, 5205, 5205, 5205, 5490, 5490,
    5490, 5809, 6128, 6128, 6128, 6128, 6128, 6128, 6361, 6361, 6361, 6361,
    6720, 7079, 7079, 7079, 7079, 7546, 8376, 8376, 8376, 8788, 9200, 9612]

private def fineTotal : ℕ := 9999

private theorem finePrefix_eq (j : Fin 60) : finePrefix j = prefixMass mass4 j.val :=
  (by decide +kernel : ∀ j, finePrefix j = prefixMass mass4 j.val) j

private theorem fineTotal_eq : fineTotal = total mass4 := by decide +kernel

private def clampUnit {K : Type} [Min K] [Max K] [Zero K] [One K] (t : K) : K :=
  min 1 (max 0 t)

private def gridScore {K : Type} [Field K] [LinearOrder K] {n : ℕ}
    (mass : Fin n → ℕ) (t : K) : K :=
  ∑ j : Fin n, (mass j : K) * clampUnit (t - (j.val : K))

private def sign (j : Fin 4) : ℤ := if j = 0 ∨ j = 2 then -1 else 1

private def twins (c : Fin 4 → Fin 3) (p q : Fin 4) : Prop :=
  p < q ∧
    (∀ j : Fin 4, c j = c p ↔ j = p ∨ j = q) ∧
    ∀ j k : Fin 4, j ≠ p → j ≠ q → c j = c k → j = k

private instance twinsDecidable (c : Fin 4 → Fin 3) (p q : Fin 4) : Decidable (twins c p q) := by
  unfold twins
  infer_instance

private theorem exists_twins (c : Fin 4 → Fin 3) (h : ∀ i, ∃ j, c j = i) :
    ∃ p q, twins c p q := by
  have aux : ∀ a b c d : Fin 3, (∀ i, ∃ j : Fin 4, (![a, b, c, d] : Fin 4 → Fin 3) j = i) →
      ∃ p q, twins ![a, b, c, d] p q := by decide +kernel
  have hvec : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin 3) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [hvec] using aux (c 0) (c 1) (c 2) (c 3) (by simpa only [hvec])

private def coefficient (k : Fin 4 → Fin 12) (j : Fin 4) : ℚ := sign j * (weight (k j) : ℚ)

private def remaining (k : Fin 4 → Fin 12) (r : ℕ) (i : Fin 3) : ℚ :=
  (r : ℚ) * (coarseTotal i : ℚ) / 3 -
    ∑ j : Fin 4, (sign j : ℚ) * (coarsePrefix i (k j) : ℚ)

private def knownCut (k : Fin 4 → Fin 12) (r : ℕ) (j : Fin 4) : ℚ :=
  remaining k r (color (k j)) / coefficient k j

private def slope (k : Fin 4 → Fin 12) (p q : Fin 4) : ℚ := -coefficient k p / coefficient k q
private def intercept (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : ℚ :=
  remaining k r (color (k p)) / coefficient k q

private def micro (k : Fin 12) (j : Fin 5) : Fin 60 := ⟨5 * k.val + j.val, by omega⟩
private def leftEndpoint (j : Fin 5) : ℚ := (j.val : ℚ) / 5
private def rightEndpoint (j : Fin 5) : ℚ := ((j.val : ℚ) + 1) / 5

private def lower (m b : ℚ) (u v : Fin 5) : ℚ :=
  max (leftEndpoint u) (((if 0 < m then leftEndpoint v else rightEndpoint v) - b) / m)

private def upper (m b : ℚ) (u v : Fin 5) : ℚ :=
  min (rightEndpoint u) (((if 0 < m then rightEndpoint v else leftEndpoint v) - b) / m)

private def floorCell {K : Type} [Semiring K] [LinearOrder K] [FloorSemiring K]
    {n : ℕ} (hn : 0 < n) (x : K) : Fin n :=
  ⟨min ⌊x⌋₊ (n - 1), by omega⟩

private def cellMass (k : Fin 12) (u : Fin 5) (x : ℚ) : ℚ :=
  (finePrefix (micro k u) : ℚ) + (mass4 (micro k u) : ℚ) * (5 * x - (u.val : ℚ))

private def knownFine (k : Fin 12) (t : ℚ) : ℚ :=
  cellMass k (floorCell (n := 5) (by decide) (5 * t)) t

private def fixedMass (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : ℚ :=
  ∑ j : Fin 4, if j = p ∨ j = q then 0 else (sign j : ℚ) * knownFine (k j) (knownCut k r j)

private def affineMass (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed x : ℚ) : ℚ :=
  fixed + (sign p : ℚ) * cellMass (k p) u x +
    (sign q : ℚ) * cellMass (k q) v (m * x + b)

private def strictSide (r : ℕ) (x : ℚ) : Prop :=
  if r = 1 then (fineTotal : ℚ) < 3 * x else 3 * x < 2 * (fineTotal : ℚ)

private instance strictSideDecidable (r : ℕ) (x : ℚ) : Decidable (strictSide r x) := by
  unfold strictSide
  infer_instance

private def checkedBox (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) (u v : Fin 5) : Prop :=
  let m := slope k p q
  let b := intercept k r p q
  let l := lower m b u v
  let h := upper m b u v
  let fixed := fixedMass k r p q
  l ≤ h → strictSide r (affineMass k p q u v m b fixed l) ∧
    strictSide r (affineMass k p q u v m b fixed h)

private instance checkedBoxDecidable (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) (u v : Fin 5) :
    Decidable (checkedBox k r p q u v) := by
  unfold checkedBox
  infer_instance

private def goodKnown (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : Prop :=
  ∀ j : Fin 4, j ≠ p → j ≠ q → 0 ≤ knownCut k r j ∧ knownCut k r j ≤ 1

private instance goodKnownDecidable (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) :
    Decidable (goodKnown k r p q) := by
  unfold goodKnown
  infer_instance

private def orderedTwin (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : Prop :=
  k p ≠ k q ∨ slope k p q ≠ 1 ∨ 0 ≤ intercept k r p q

private instance orderedTwinDecidable (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) :
    Decidable (orderedTwin k r p q) := by
  unfold orderedTwin
  infer_instance

private def checkFrom (a : Fin 12) : Prop :=
  ∀ b : Fin 12, a ≤ b → ∀ c : Fin 12, b ≤ c → ∀ d : Fin 12, c ≤ d → ∀ e : Fin 2,
    let k : Fin 4 → Fin 12 := ![a, b, c, d]
    let r := e.val + 1
    ∀ p q : Fin 4, twins (color ∘ k) p q → goodKnown k r p q → orderedTwin k r p q →
      ∀ u v : Fin 5, checkedBox k r p q u v

private instance checkFromDecidable (a : Fin 12) : Decidable (checkFrom a) := by
  unfold checkFrom
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 25000000 in
private theorem checked_all (a : Fin 12) : checkFrom a := by
  fin_cases a <;> decide +kernel

private theorem clip_of_bounds (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : clampUnit t = t := by
  simp [clampUnit, max_eq_right h0, min_eq_right h1]

private theorem score_at_cell {n : ℕ} (w : Fin n → ℕ) (k : Fin n) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    gridScore w ((k.val : ℝ) + t) = (prefixMass w k.val : ℝ) + (w k : ℝ) * t := by
  have perIndex (j : Fin n) :
      (w j : ℝ) * clampUnit ((k.val : ℝ) + t - (j.val : ℝ)) =
        (if j.val < k.val then (w j : ℝ) else 0) + (if j = k then (w k : ℝ) * t else 0) := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have hjk : j.val < k.val := hlt
      have hreach : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjk)
      have hu : 1 ≤ (k.val : ℝ) + t - (j.val : ℝ) := by linarith
      simp [clampUnit, max_eq_right (show 0 ≤ (k.val : ℝ) + t - (j.val : ℝ) by linarith),
        min_eq_left hu, hjk, ne_of_lt hlt]
    · simp [clip_of_bounds t h0 h1]
    · have hkj : k.val < j.val := hgt
      have hreach : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkj)
      have hu : (k.val : ℝ) + t - (j.val : ℝ) ≤ 0 := by linarith
      simp [clampUnit, max_eq_left hu, Nat.not_lt_of_ge (Nat.le_of_lt hkj), ne_of_gt hgt]
  unfold gridScore prefixMass
  push_cast
  simp_rw [perIndex, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp

private theorem floorCell_mono {n : ℕ} (hn : 0 < n) : Monotone (floorCell hn : ℝ → Fin n) := by
  intro x y h
  exact min_le_min_right _ (Nat.floor_mono h)

private theorem floorCell_bounds {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {n : ℕ} (hn : 0 < n) {x : K} (hx : 0 ≤ x)
    (hy : x ≤ n) : 0 ≤ x - ((floorCell hn x).val : K) ∧ x - ((floorCell hn x).val : K) ≤ 1 := by
  have hl₀ : ((min ⌊x⌋₊ (n - 1) : ℕ) : K) ≤ (⌊x⌋₊ : K) := by
    exact_mod_cast min_le_left ⌊x⌋₊ (n - 1)
  have hl := hl₀.trans (Nat.floor_le hx)
  have hu : x ≤ ((min ⌊x⌋₊ (n - 1) : ℕ) : K) + 1 := by
    by_cases h : ⌊x⌋₊ ≤ n - 1
    · simpa [min_eq_left h] using (Nat.lt_floor_add_one x).le
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      convert hy using 1
      exact_mod_cast (show n - 1 + 1 = n by omega)
  change 0 ≤ x - ((min ⌊x⌋₊ (n - 1) : ℕ) : K) ∧
    x - ((min ⌊x⌋₊ (n - 1) : ℕ) : K) ≤ 1
  exact ⟨sub_nonneg.mpr hl, by linarith [hu]⟩

private theorem coefficient_ne_zero (k : Fin 4 → Fin 12) (j : Fin 4) : coefficient k j ≠ 0 := by
  have hs : ∀ j, sign j ≠ 0 := by decide +kernel
  have hw : ∀ k, weight k ≠ 0 := by decide +kernel
  exact mul_ne_zero (Int.cast_ne_zero.mpr (hs j)) (Nat.cast_ne_zero.mpr (hw (k j)))

private theorem findMicro {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ u : Fin 5, (leftEndpoint u : ℝ) ≤ x ∧ x ≤ (rightEndpoint u : ℝ) := by
  let u := floorCell (n := 5) (by decide) (5 * x)
  have hb := floorCell_bounds (n := 5) (by decide) (x := 5 * x) (by linarith)
    (by norm_num; linarith)
  refine ⟨u, ?_, ?_⟩ <;> dsimp [leftEndpoint, rightEndpoint] <;> push_cast <;>
    change 0 ≤ 5 * x - (u.val : ℝ) ∧ 5 * x - (u.val : ℝ) ≤ 1 at hb <;>
    linarith [hb.1, hb.2]

private theorem realCellMass (k : Fin 12) (u : Fin 5) (x : ℝ)
    (hl : (leftEndpoint u : ℝ) ≤ x) (hu : x ≤ (rightEndpoint u : ℝ)) :
    gridScore mass4 (5 * ((k.val : ℝ) + x)) =
      (prefixMass mass4 (micro k u).val : ℝ) + (mass4 (micro k u) : ℝ) * (5 * x - (u.val : ℝ)) := by
  have h0 : 0 ≤ 5 * x - (u.val : ℝ) := by
    unfold leftEndpoint at hl
    push_cast at hl
    linarith
  have h1 : 5 * x - (u.val : ℝ) ≤ 1 := by
    unfold rightEndpoint at hu
    push_cast at hu
    linarith
  convert score_at_cell mass4 (micro k u) (5 * x - (u.val : ℝ)) h0 h1 using 2
  simp [micro]
  ring

private theorem knownFine_sound (k : Fin 12) (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (knownFine k x : ℝ) = gridScore mass4 (5 * ((k.val : ℝ) + (x : ℝ))) := by
  let u := floorCell (n := 5) (by decide) (5 * x)
  have hb := floorCell_bounds (n := 5) (by decide) (x := 5 * x) (by linarith)
    (by norm_num; linarith)
  have hb₀ : 0 ≤ 5 * (x : ℝ) - (u.val : ℝ) := by exact_mod_cast hb.1
  have hb₁ : 5 * (x : ℝ) - (u.val : ℝ) ≤ 1 := by exact_mod_cast hb.2
  have hu₀ : (leftEndpoint u : ℝ) ≤ (x : ℝ) := by
    unfold leftEndpoint
    push_cast
    linarith
  have hu₁ : (x : ℝ) ≤ (rightEndpoint u : ℝ) := by
    unfold rightEndpoint
    push_cast
    linarith
  rw [realCellMass k u (x : ℝ) hu₀ hu₁]
  change (cellMass k u x : ℝ) = _
  unfold cellMass
  simp only [finePrefix_eq]
  push_cast
  rfl

private theorem real_bounds (m b : ℚ) (hm : m ≠ 0) (u v : Fin 5) (x y : ℝ)
    (hu₀ : (leftEndpoint u : ℝ) ≤ x) (hu₁ : x ≤ (rightEndpoint u : ℝ))
    (hv₀ : (leftEndpoint v : ℝ) ≤ y) (hv₁ : y ≤ (rightEndpoint v : ℝ))
    (heq : y = (m : ℝ) * x + (b : ℝ)) :
    (lower m b u v : ℝ) ≤ x ∧ x ≤ (upper m b u v : ℝ) := by
  rw [heq] at hv₀ hv₁
  by_cases hpositive : 0 < m
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hpositive
    unfold lower upper
    simp only [if_pos hpositive, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_sub,
      max_le_iff, le_min_iff]
    exact ⟨⟨hu₀, (div_le_iff₀ hm').mpr (by linarith)⟩,
      ⟨hu₁, (le_div_iff₀ hm').mpr (by linarith)⟩⟩
  · have hm' : (m : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (le_of_not_gt hpositive) hm)
    unfold lower upper
    simp only [if_neg hpositive, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_sub,
      max_le_iff, le_min_iff]
    exact ⟨⟨hu₀, (div_le_iff_of_neg hm').mpr (by linarith)⟩,
      ⟨hu₁, (le_div_iff_of_neg hm').mpr (by linarith)⟩⟩

private noncomputable def realAffine (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed : ℚ) (x : ℝ) : ℝ :=
  (fixed : ℝ) + (sign p : ℝ) *
    ((prefixMass mass4 (micro (k p) u).val : ℝ) +
      (mass4 (micro (k p) u) : ℝ) * (5 * x - (u.val : ℝ))) + (sign q : ℝ) *
    ((prefixMass mass4 (micro (k q) v).val : ℝ) +
      (mass4 (micro (k q) v) : ℝ) * (5 * ((m : ℝ) * x + (b : ℝ)) - (v.val : ℝ)))

private theorem realAffine_rat (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed x : ℚ) : realAffine k p q u v m b fixed (x : ℝ) = affineMass k p q u v m b fixed x := by
  unfold realAffine affineMass cellMass
  simp only [finePrefix_eq]
  push_cast
  rfl

private theorem affine_excludes (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed l h : ℚ) (x : ℝ) (hlo : (l : ℝ) ≤ x) (hhi : x ≤ (h : ℝ))
    (e : Fin 2) (hc₀ : strictSide (e.val + 1) (affineMass k p q u v m b fixed l))
    (hc₁ : strictSide (e.val + 1) (affineMass k p q u v m b fixed h)) :
    realAffine k p q u v m b fixed x ≠ ((e.val + 1 : ℕ) : ℝ) * (total mass4 : ℝ) / 3 := by
  have hlinear (t : ℝ) : realAffine k p q u v m b fixed t =
      realAffine k p q u v m b fixed 0 +
        (realAffine k p q u v m b fixed 1 - realAffine k p q u v m b fixed 0) * t := by
    unfold realAffine
    ring
  let slopeR := realAffine k p q u v m b fixed 1 - realAffine k p q u v m b fixed 0
  have hmono : 0 ≤ slopeR → Monotone (realAffine k p q u v m b fixed) := by
    intro hs a b hab
    rw [hlinear a, hlinear b]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hs) _
  have hanti : slopeR ≤ 0 → Antitone (realAffine k p q u v m b fixed) := by
    intro hs a b hab
    rw [hlinear a, hlinear b]
    exact add_le_add_right (mul_le_mul_of_nonpos_left hab hs) _
  have hr : e.val + 1 = 1 ∨ e.val + 1 = 2 := by omega
  rcases hr with hr | hr
  all_goals rw [hr] at hc₀ hc₁ ⊢
  · simp only [strictSide, if_pos rfl, fineTotal_eq] at hc₀ hc₁
    have ha : (total mass4 : ℝ) < 3 * realAffine k p q u v m b fixed (l : ℝ) := by
      rw [realAffine_rat]
      have hc : ((total mass4 : ℚ) : ℝ) < ((3 * affineMass k p q u v m b fixed l : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₀
      push_cast at hc
      exact hc
    have hb : (total mass4 : ℝ) < 3 * realAffine k p q u v m b fixed (h : ℝ) := by
      rw [realAffine_rat]
      have hc : ((total mass4 : ℚ) : ℝ) < ((3 * affineMass k p q u v m b fixed h : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₁
      push_cast at hc
      exact hc
    intro heq
    rw [Nat.cast_one] at heq
    rcases le_total 0 slopeR with hs | hs
    · linarith [hmono hs hlo]
    · linarith [hanti hs hhi]
  · have hne : (2 : ℕ) ≠ 1 := by decide
    simp only [strictSide, hne, if_false, fineTotal_eq] at hc₀ hc₁
    have ha : 3 * realAffine k p q u v m b fixed (l : ℝ) < 2 * (total mass4 : ℝ) := by
      rw [realAffine_rat]
      have hc : ((3 * affineMass k p q u v m b fixed l : ℚ) : ℝ) < ((2 * (total mass4 : ℚ) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₀
      push_cast at hc
      exact hc
    have hb : 3 * realAffine k p q u v m b fixed (h : ℝ) < 2 * (total mass4 : ℝ) := by
      rw [realAffine_rat]
      have hc : ((3 * affineMass k p q u v m b fixed h : ℚ) : ℝ) < ((2 * (total mass4 : ℚ) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₁
      push_cast at hc
      exact hc
    intro heq
    change realAffine k p q u v m b fixed x = (2 : ℝ) * (total mass4 : ℝ) / 3 at heq
    rcases le_total 0 slopeR with hs | hs
    · linarith [hmono hs hhi]
    · linarith [hanti hs hlo]


private theorem sum_twins (p q : Fin 4) (h : p ≠ q) (f : Fin 4 → ℝ) :
    (∑ j, if j = p ∨ j = q then f j else 0) = f p + f q := by
  rw [← Finset.sum_filter]
  have heq : (Finset.univ.filter (fun j : Fin 4 => j = p ∨ j = q)) = {p, q} := by
    ext j
    simp
  simp [heq, h]

private theorem sum_split (p q : Fin 4) (h : p ≠ q) (f : Fin 4 → ℝ) :
    (∑ j, f j) = (∑ j, if j = p ∨ j = q then 0 else f j) + f p + f q := by
  have hdecomp (j : Fin 4) :
      f j = (if j = p ∨ j = q then 0 else f j) + (if j = p ∨ j = q then f j else 0) := by
    split <;> simp
  calc
    ∑ j, f j = ∑ j, ((if j = p ∨ j = q then 0 else f j) +
        (if j = p ∨ j = q then f j else 0)) := Finset.sum_congr rfl fun j _ => hdecomp j
    _ = _ := by rw [Finset.sum_add_distrib, sum_twins p q h]; ring

/-- The three disjoint distributions force one cut in each color. The repeated
color leaves one free endpoint, and the fourth mass can be checked at the ends
of every interval on which it is affine. -/
private theorem no_ordered_cuts (t : Fin 4 → ℝ) (ht : Monotone t)
    (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ 12) (e : Fin 2)
    (h3 : ∀ i, (∑ j, (sign j : ℝ) * gridScore (mass3 i) (t j)) =
      ((e.val + 1 : ℕ) : ℝ) * (total (mass3 i) : ℝ) / 3)
    (h4 : (∑ j, (sign j : ℝ) * gridScore mass4 (5 * t j)) =
      ((e.val + 1 : ℕ) : ℝ) * (total mass4 : ℝ) / 3) : False := by
  let k (j : Fin 4) : Fin 12 := floorCell (by decide) (t j)
  let x (j : Fin 4) := t j - (k j).val
  let r := e.val + 1
  have hk : Monotone k := (floorCell_mono (by decide)).comp ht
  have hx (j : Fin 4) : 0 ≤ x j ∧ x j ≤ 1 :=
    floorCell_bounds (by decide) (h0 j) (h1 j)
  have tEq (j : Fin 4) : t j = (k j).val + x j := by dsimp [x]; ring
  have expanded (i : Fin 3) : (∑ j, if color (k j) = i then (coefficient k j : ℝ) * x j else 0) =
      (remaining k r i : ℝ) := by
    have hterm (j : Fin 4) : (sign j : ℝ) * gridScore (mass3 i) (t j) =
        (sign j : ℝ) * (prefixMass (mass3 i) (k j).val : ℝ) +
          (if color (k j) = i then (coefficient k j : ℝ) * x j else 0) := by
      rw [tEq j, score_at_cell (mass3 i) (k j) (x j) (hx j).1 (hx j).2]
      by_cases hj : color (k j) = i <;> simp [coefficient, mass3, hj] <;> ring
    have H := h3 i
    simp_rw [hterm, Finset.sum_add_distrib] at H
    simp only [remaining, coarsePrefix_eq, coarseTotal_eq]
    push_cast
    change _ = (r : ℝ) * (total (mass3 i) : ℝ) / 3 at H
    linarith
  have cover (i : Fin 3) : ∃ j, (color ∘ k) j = i := by
    by_contra! h
    have H := expanded i
    simp only [Function.comp_apply] at h
    simp only [h, if_false, Finset.sum_const_zero, remaining, coarsePrefix_eq, coarseTotal_eq] at H
    push_cast at H
    have hdiv : (3 : ℤ) ∣ (r : ℤ) * (total (mass3 i) : ℤ) := by
      refine ⟨∑ j : Fin 4, sign j * (prefixMass (mass3 i) (k j).val : ℤ), ?_⟩
      have heq : (r : ℝ) * (total (mass3 i) : ℝ) =
          3 * (∑ j : Fin 4, (sign j : ℝ) * (prefixMass (mass3 i) (k j).val : ℝ)) := by linarith
      exact_mod_cast heq
    have hnondiv : ∀ e : Fin 2, ∀ i : Fin 3,
        ¬ (3 : ℤ) ∣ ((e.val + 1 : ℕ) : ℤ) * (total (mass3 i) : ℤ) := by decide +kernel
    exact hnondiv e i hdiv
  obtain ⟨p, q, htwins⟩ := exists_twins (color ∘ k) cover
  have hpq := ne_of_lt htwins.1
  have hcoef (j : Fin 4) : (coefficient k j : ℝ) ≠ 0 := by exact_mod_cast coefficient_ne_zero k j
  have knownEq (j : Fin 4) (hp : j ≠ p) (hq : j ≠ q) : x j = (knownCut k r j : ℝ) := by
    have H := expanded (color (k j))
    rw [Finset.sum_eq_single j] at H
    · simp only [if_pos rfl] at H
      unfold knownCut
      push_cast
      exact (eq_div_iff (hcoef j)).mpr ((mul_comm _ _).trans H)
    · intro l _ hlj
      have hcolor : color (k l) ≠ color (k j) := fun heq =>
        hlj ((htwins.2.2 j l hp hq heq.symm).symm)
      simp [hcolor]
    · simp
  have twinEq : x q = (slope k p q : ℝ) * x p + (intercept k r p q : ℝ) := by
    have H := expanded (color (k p))
    have heq (j : Fin 4) : color (k j) = color (k p) ↔ j = p ∨ j = q := htwins.2.1 j
    simp_rw [heq] at H
    rw [sum_twins p q hpq] at H
    unfold slope intercept
    push_cast
    field_simp [hcoef q]
    linarith
  have hknown : goodKnown k r p q := by
    intro j hp hq
    have H := hx j
    rw [knownEq j hp hq] at H
    exact_mod_cast H
  have hord : orderedTwin k r p q := by
    unfold orderedTwin
    by_contra! H
    have htwin := ht htwins.1.le
    rw [tEq p, tEq q, H.1] at htwin
    have hb : (intercept k r p q : ℝ) < 0 := by exact_mod_cast H.2.2
    have he := twinEq
    rw [H.2.1, Rat.cast_one, one_mul] at he
    linarith
  obtain ⟨u, hu₀, hu₁⟩ := findMicro (hx p).1 (hx p).2
  obtain ⟨v, hv₀, hv₁⟩ := findMicro (hx q).1 (hx q).2
  have hm : slope k p q ≠ 0 := div_ne_zero (neg_ne_zero.mpr (coefficient_ne_zero k p))
    (coefficient_ne_zero k q)
  have ⟨hlo, hhi⟩ := real_bounds _ _ hm u v (x p) (x q) hu₀ hu₁ hv₀ hv₁ twinEq
  have hvec : (![k 0, k 1, k 2, k 3] : Fin 4 → Fin 12) = k := by
    funext j
    fin_cases j <;> rfl
  have hall := checked_all (k 0)
  unfold checkFrom at hall
  have hcert := hall (k 1) (hk (by decide : (0 : Fin 4) ≤ 1))
    (k 2) (hk (by decide : (1 : Fin 4) ≤ 2)) (k 3) (hk (by decide : (2 : Fin 4) ≤ 3)) e
  dsimp only at hcert
  rw [hvec] at hcert
  have hbox := hcert p q htwins hknown hord u v
  unfold checkedBox at hbox
  have ⟨hl, hh⟩ := hbox (by exact_mod_cast hlo.trans hhi)
  apply affine_excludes k p q u v _ _ _ _ _ (x p) hlo hhi e hl hh
  rw [← h4]
  have hfixed : (∑ j, if j = p ∨ j = q then 0 else (sign j : ℝ) * gridScore mass4 (5 * t j)) =
      (fixedMass k r p q : ℝ) := by
    unfold fixedMass
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases hp : j = p
    · simp [hp]
    by_cases hq : j = q
    · simp [hq]
    simp only [hp, hq, or_self, if_false, Rat.cast_mul, Rat.cast_intCast]
    rw [tEq j, knownEq j hp hq]
    rw [knownFine_sound (k j) (knownCut k r j) (hknown j hp hq).1 (hknown j hp hq).2]
  rw [sum_split p q hpq, hfixed, tEq p, tEq q, realCellMass _ u _ hu₀ hu₁,
    realCellMass _ v _ hv₀ hv₁, twinEq]
  rfl

open Set MeasureTheory



private abbrev circleArc := OMA.S_mo_217404.circleArc

def halfArc (a b : ℝ) : Set ℝ :=
  if a ≤ b then Ioc a b else Ioc a 1 ∪ Ioc 0 b

private lemma halfArc_ae {μ : Measure ℝ} [NullSingletonClass μ] (a b : ℝ) :
    halfArc a b =ᵐ[μ] circleArc a b := by
  by_cases h : a ≤ b
  · simpa [halfArc, circleArc, OMA.S_mo_217404.circleArc, h] using
      (Ioc_ae_eq_Icc : Ioc a b =ᵐ[μ] Icc a b)
  · simpa [halfArc, circleArc, OMA.S_mo_217404.circleArc, h] using
      (Ioc_ae_eq_Icc : Ioc a 1 =ᵐ[μ] Icc a 1).union
        (Ioc_ae_eq_Icc : Ioc 0 b =ᵐ[μ] Icc 0 b)

private lemma wrap_complement {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    Ioc (0 : ℝ) 1 \ (Ioc a 1 ∪ Ioc 0 b) = Ioc b a := by
  have ⟨ha₀, ha₁⟩ := ha
  have ⟨hb₀, hb₁⟩ := hb
  ext x
  simp only [mem_sdiff, mem_union, mem_Ioc]
  grind

private lemma halfArc_subset {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    halfArc a b ⊆ Ioc 0 1 := by
  have ⟨ha₀, ha₁⟩ := ha
  have ⟨hb₀, hb₁⟩ := hb
  intro x hx
  by_cases h : a ≤ b
  · simp only [halfArc, if_pos h, mem_Ioc] at hx ⊢
    grind
  · simp only [halfArc, if_neg h, mem_union, mem_Ioc] at hx ⊢
    grind

private lemma circle_two_interval_cases (a b c d : ℝ)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
      (halfArc a b ∪ halfArc c d = Ioc p q ∪ Ioc r s ∨
        Ioc 0 1 \ (halfArc a b ∪ halfArc c d) = Ioc p q ∪ Ioc r s) := by
  have ⟨ha₀, ha₁⟩ := ha
  have ⟨hb₀, hb₁⟩ := hb
  have ⟨hc₀, hc₁⟩ := hc
  have ⟨hd₀, hd₁⟩ := hd
  have plain (a b c d : ℝ) (ha₀ : 0 ≤ a) (hb₁ : b ≤ 1) (hd₁ : d ≤ 1)
      (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) :
      ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
        Ioc a b ∪ Ioc c d = Ioc p q ∪ Ioc r s := by
    by_cases hbc : b ≤ c
    · exact ⟨a, b, c, d, ha₀, hab, hbc, hcd, hd₁, rfl⟩
    · have h : Ioc a b ∪ Ioc c d = Ioc a (max b d) := by
        ext x
        simp only [mem_union, mem_Ioc, le_max_iff]
        grind
      exact ⟨a, max b d, max b d, max b d, ha₀, hab.trans (le_max_left _ _), le_rfl,
        le_rfl, max_le hb₁ hd₁, by simpa using h⟩
  have mixed (a b c d : ℝ) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1)
      (h : a ≤ b) (g : d < c) :
      ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
        Ioc 0 1 \ (Ioc a b ∪ (Ioc c 1 ∪ Ioc 0 d)) = Ioc p q ∪ Ioc r s := by
    exact ⟨d, min c (max d a), min c (max d b), c, hd.1,
      le_min (le_of_lt g) (le_max_left _ _), min_le_min_left _ (max_le_max_left _ h),
      min_le_left _ _, hc.2, by
        rw [union_comm (Ioc a b), ← sdiff_sdiff, wrap_complement hc hd]
        ext x
        simp only [mem_sdiff, mem_union, mem_Ioc, le_min_iff, le_max_iff, min_lt_iff, max_lt_iff]
        grind⟩
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
  · rcases le_total a c with hac | hca
    · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := plain a b c d ha₀ hb₁ hd₁ hab hcd hac
      exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, Or.inl (by simpa [halfArc, hab, hcd] using h)⟩
    · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := plain c d a b hc₀ hd₁ hb₁ hcd hab hca
      exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs,
        Or.inl (by simpa [halfArc, hab, hcd, union_comm (Ioc a b)] using h)⟩
  · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := mixed a b c d hc hd hab (lt_of_not_ge hcd)
    exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, Or.inr (by simpa [halfArc, hab, hcd] using h)⟩
  · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := mixed c d a b ha hb hcd (lt_of_not_ge hab)
    exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs,
      Or.inr (by simpa [halfArc, hab, hcd, union_comm (Ioc a 1 ∪ Ioc 0 b)] using h)⟩
  · let p := max b d
    let q := max p (min a c)
    refine ⟨p, q, q, q, le_trans hb₀ (le_max_left _ _), le_max_left _ _, le_rfl, le_rfl,
      max_le (max_le hb₁ hd₁) ((min_le_left _ _).trans ha₁), Or.inr ?_⟩
    simp only [halfArc, if_neg hab, if_neg hcd, Ioc_self, union_empty]
    ext x
    simp only [mem_sdiff, mem_union, mem_Ioc, p, q, le_max_iff,
      le_min_iff, max_lt_iff]
    grind

theorem ordered_cut_masses (μ : Fin 4 → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) (hatom : ∀ i, NullSingletonClass (μ i))
    (hs : ∀ i, μ i (Icc 0 1) = 1)
    (a b c d : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1)
    (h : ∀ i, μ i (circleArc a b ∪ circleArc c d) = (1 : ℝ≥0∞) / 3) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
      ((∀ i, μ i (Ioc p q) + μ i (Ioc r s) = (1 : ℝ≥0∞) / 3) ∨
        (∀ i, μ i (Ioc p q) + μ i (Ioc r s) = (2 : ℝ≥0∞) / 3)) := by
  obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs', hcases⟩ := circle_two_interval_cases a b c d ha hb hc hd
  let _ (i : Fin 4) : IsProbabilityMeasure (μ i) := hprob i
  let _ (i : Fin 4) : NullSingletonClass (μ i) := hatom i
  have hm (i : Fin 4) : μ i (halfArc a b ∪ halfArc c d) = (1 : ℝ≥0∞) / 3 :=
    (measure_congr ((halfArc_ae a b).union (halfArc_ae c d))).trans (h i)
  have hsep : Disjoint (Ioc p q) (Ioc r s) := Set.disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (hx.2.trans hqr)) hy.1
  have hsum (i : Fin 4) := measure_union (μ := μ i) hsep measurableSet_Ioc
  refine ⟨p, q, r, s, hp, hpq, hqr, hrs, hs', ?_⟩
  rcases hcases with hcases | hcases
  · exact Or.inl fun i => (hsum i).symm.trans ((congrArg (μ i) hcases).symm.trans (hm i))
  · refine Or.inr fun i => ?_
    have hsub := union_subset (halfArc_subset ha hb) (halfArc_subset hc hd)
    have hmeas : MeasurableSet (halfArc a b ∪ halfArc c d) := by
      unfold halfArc
      split <;> split <;> measurability
    have hfull : μ i (Ioc 0 1) = 1 := (measure_congr Ioc_ae_eq_Icc).trans (hs i)
    rw [← hsum i, ← hcases, measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _),
      hfull, hm]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by simp)]
    norm_num [ENNReal.toReal_div]


open Filter

private theorem realScore_mono {n : ℕ} (w : Fin n → ℕ) : Monotone (gridScore w : ℝ → ℝ) := by
  intro a b hab
  unfold gridScore clampUnit
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right hab _))) (Nat.cast_nonneg _)

private theorem cdf_continuous {n : ℕ} (w : Fin n → ℕ) :
    Continuous (fun x : ℝ => gridScore w (n * x) / (total w : ℝ)) := by
  unfold gridScore clampUnit
  fun_prop

private noncomputable def cdf {n : ℕ} (w : Fin n → ℕ) : StieltjesFunction ℝ where
  toFun x := gridScore w (n * x) / (total w : ℝ)
  mono' _ _ hab := div_le_div_of_nonneg_right
    (realScore_mono w (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))) (Nat.cast_nonneg _)
  right_continuous' _ := (cdf_continuous w).continuousAt.continuousWithinAt

private theorem cdf_zero {n : ℕ} (w : Fin n → ℕ) {x : ℝ} (hx : x ≤ 0) : cdf w x = 0 := by
  have hnx : (n : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  change gridScore w _ / _ = _
  have hj (j : Fin n) : (n : ℝ) * x - (j.val : ℝ) ≤ 0 :=
    sub_nonpos.mpr (hnx.trans (Nat.cast_nonneg _))
  simp [gridScore, clampUnit, hj]

private theorem cdf_one {n : ℕ} (w : Fin n → ℕ) (hw : 0 < total w)
    {x : ℝ} (hx : 1 ≤ x) : cdf w x = 1 := by
  have hnx : (n : ℝ) ≤ n * x := by
    simpa using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hj (j : Fin n) : 1 ≤ (n : ℝ) * x - (j.val : ℝ) := by
    have hstep : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith
  have hs : gridScore w ((n : ℝ) * x) = (total w : ℝ) := by
    unfold gridScore clampUnit total prefixMass
    simp only [max_eq_right (zero_le_one.trans (hj _)), min_eq_left (hj _), mul_one]
    simp [Finset.filter_true_of_mem, Nat.cast_sum]
  change gridScore w _ / _ = _
  rw [hs, div_self]
  exact Nat.cast_ne_zero.mpr hw.ne'

private theorem witness_probability {n : ℕ} (w : Fin n → ℕ) (hw : 0 < total w) :
    IsProbabilityMeasure (cdf w).measure := by
  have hbot : Tendsto (cdf w) atBot (nhds 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun _ hx => (cdf_zero w hx).symm)
  have htop : Tendsto (cdf w) atTop (nhds 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx => (cdf_one w hw hx).symm)
  exact ⟨by rw [StieltjesFunction.measure_univ _ hbot htop]; simp⟩

private theorem witness_atomless {n : ℕ} (w : Fin n → ℕ) : NullSingletonClass (cdf w).measure := by
  refine ⟨fun a => ?_⟩
  have hc : Continuous (cdf w : ℝ → ℝ) := cdf_continuous w
  rw [StieltjesFunction.measure_singleton, hc.continuousAt.continuousWithinAt.leftLim_eq]
  simp

private theorem witness_supported {n : ℕ} (w : Fin n → ℕ) (hw : 0 < total w) :
    (cdf w).measure (Icc 0 1) = 1 := by
  let := witness_atomless w
  rw [← measure_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)), StieltjesFunction.measure_Ioc,
    cdf_zero w le_rfl, cdf_one w hw le_rfl]
  simp

private theorem score_from_interval_mass {n : ℕ} (w : Fin n → ℕ) (hw : 0 < total w)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (e : Fin 2)
    (h : (cdf w).measure (Ioc a b) + (cdf w).measure (Ioc c d) =
      ((e.val + 1 : ℕ) : ℝ≥0∞) / 3) :
    gridScore w ((n : ℝ) * b) - gridScore w (n * a) +
      (gridScore w (n * d) - gridScore w (n * c)) =
        ((e.val + 1 : ℕ) : ℝ) * (total w : ℝ) / 3 := by
  have hp := congrArg ENNReal.toReal h
  rw [StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf w).mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf w).mono hcd)), ENNReal.toReal_div] at hp
  simp only [ENNReal.toReal_natCast] at hp
  have hthree : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  rw [hthree] at hp
  change gridScore w ((n : ℝ) * b) / (total w : ℝ) -
    gridScore w (n * a) / (total w : ℝ) +
    (gridScore w (n * d) / (total w : ℝ) - gridScore w (n * c) / (total w : ℝ)) = _ at hp
  have hn : (total w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  field_simp [hn] at hp ⊢
  linarith

private theorem total_three_pos (i : Fin 3) : 0 < total (mass3 i) := by
  fin_cases i <;> decide +kernel

private theorem total_four_pos : 0 < total mass4 := by decide +kernel

private noncomputable def exampleMeasures : Fin 4 → Measure ℝ :=
  Fin.lastCases (cdf mass4).measure (fun i : Fin 3 => (cdf (mass3 i)).measure)

private theorem alternating_sum (f : Fin 4 → ℝ) :
    (∑ j, (sign j : ℝ) * f j) = f 1 - f 0 + (f 3 - f 2) := by
  have h0 : sign 0 = -1 := by decide
  have h1 : sign 1 = 1 := by decide
  have h2 : sign 2 = -1 := by decide
  have h3 : sign 3 = 1 := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem no_third : ¬ (∀ μ : Fin 4 → Measure ℝ,
    (∀ i, IsProbabilityMeasure (μ i)) →
    (∀ i, NullSingletonClass (μ i)) →
    (∀ i, μ i (Icc 0 1) = 1) →
    ∃ a b c d : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ c ∈ Icc 0 1 ∧ d ∈ Icc 0 1 ∧
      ∀ i, μ i (circleArc a b ∪ circleArc c d) = (1 : ℝ≥0∞) / 3) := by
  intro h
  have hprob (i : Fin 4) : IsProbabilityMeasure (exampleMeasures i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change IsProbabilityMeasure (exampleMeasures (Fin.last 3))
      simpa only [exampleMeasures, Fin.lastCases_last] using witness_probability mass4 total_four_pos
    · simpa only [exampleMeasures, Fin.lastCases_castSucc] using witness_probability (mass3 j) (total_three_pos j)
  have hatom (i : Fin 4) : NullSingletonClass (exampleMeasures i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change NullSingletonClass (exampleMeasures (Fin.last 3))
      simpa only [exampleMeasures, Fin.lastCases_last] using witness_atomless mass4
    · simpa only [exampleMeasures, Fin.lastCases_castSucc] using witness_atomless (mass3 j)
  have hs (i : Fin 4) : exampleMeasures i (Icc 0 1) = 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change exampleMeasures (Fin.last 3) (Icc 0 1) = 1
      simpa only [exampleMeasures, Fin.lastCases_last] using witness_supported mass4 total_four_pos
    · simpa only [exampleMeasures, Fin.lastCases_castSucc] using witness_supported (mass3 j) (total_three_pos j)
  obtain ⟨a, b, c, d, ha, hb, hc, hd, harc⟩ := h exampleMeasures hprob hatom hs
  obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs', htwo⟩ :=
    ordered_cut_masses exampleMeasures hprob hatom hs a b c d ha hb hc hd harc
  obtain ⟨e, he⟩ : ∃ e : Fin 2, ∀ i, exampleMeasures i (Ioc p q) +
      exampleMeasures i (Ioc r s) = ((e.val + 1 : ℕ) : ℝ≥0∞) / 3 := by
    rcases htwo with htwo | htwo
    · exact ⟨0, by simpa using htwo⟩
    · exact ⟨1, by simpa using htwo⟩
  let t : Fin 4 → ℝ := ![12 * p, 12 * q, 12 * r, 12 * s]
  have ht : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t] <;> linarith
  have h0 (j : Fin 4) : 0 ≤ t j := by fin_cases j <;> simp [t] <;> linarith
  have h1 (j : Fin 4) : t j ≤ 12 := by fin_cases j <;> simp [t] <;> linarith
  refine no_ordered_cuts t ht h0 h1 e (fun i => ?_) ?_
  · have hmass := he i.castSucc
    simp only [exampleMeasures, Fin.lastCases_castSucc] at hmass
    have hscore := score_from_interval_mass (mass3 i) (total_three_pos i) p q r s hpq hrs e hmass
    rw [alternating_sum]
    change gridScore (mass3 i) (12 * q) - gridScore (mass3 i) (12 * p) +
      (gridScore (mass3 i) (12 * s) - gridScore (mass3 i) (12 * r)) = _
    simpa only [Nat.cast_ofNat] using hscore
  · have hmass := he (Fin.last 3)
    simp only [exampleMeasures, Fin.lastCases_last] at hmass
    have hscore := score_from_interval_mass mass4 total_four_pos p q r s hpq hrs e hmass
    have hscale (x : ℝ) : 5 * (12 * x) = (60 : ℝ) * x := by ring
    rw [alternating_sum]
    change gridScore mass4 (5 * (12 * q)) - gridScore mass4 (5 * (12 * p)) +
      (gridScore mass4 (5 * (12 * s)) - gridScore mass4 (5 * (12 * r))) = _
    simpa only [hscale, Nat.cast_ofNat] using hscore

end CircleThird

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217404.main) := CircleThird.no_third
