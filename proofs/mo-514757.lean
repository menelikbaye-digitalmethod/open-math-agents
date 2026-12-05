import OMAStatements.S_mo_514757
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
open OMA.S_mo_514757

namespace ThresholdCell

private theorem shrink_bounds {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    0 < shrink ε x ∧ shrink ε x ≤ 1 / 2 := by
  have hs (p : Fin n × Fin n) : 0 ≤ slackReciprocal ε |x p.1 - x p.2| := by
    unfold slackReciprocal
    split
    · exact inv_nonneg.mpr (sub_nonneg.mpr ‹ε < |x p.1 - x p.2|›.le)
    · exact le_rfl
  have hS : 0 ≤ ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2| :=
    Finset.sum_nonneg fun p _ => hs p
  unfold shrink
  constructor
  · positivity
  · apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith

private theorem shrink_le_slack {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (h : ε < |x i - x j|) :
    shrink ε x ≤ (|x i - x j| - ε) / 2 := by
  let S := ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2|
  let d := |x i - x j| - ε
  have hd : 0 < d := sub_pos.mpr h
  have hs (p : Fin n × Fin n) : 0 ≤ slackReciprocal ε |x p.1 - x p.2| := by
    unfold slackReciprocal
    split <;> positivity
  have hsingle := Finset.single_le_sum (s := Finset.univ) (f := fun p : Fin n × Fin n =>
    slackReciprocal ε |x p.1 - x p.2|) (fun p _ => hs p) (Finset.mem_univ (i, j))
  have hS : d⁻¹ ≤ S := by
    simpa only [slackReciprocal, if_pos h, d, S] using hsingle
  have hp := mul_le_mul_of_nonneg_left hS hd.le
  rw [mul_inv_cancel₀ hd.ne'] at hp
  have hSn : 0 ≤ S := (inv_pos.mpr hd).le.trans hS
  change 1 / (2 * (1 + S)) ≤ d / 2
  apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + S))).mpr
  nlinarith only [hp, hd.le]

private theorem shrink_pos_keeps {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n)
    {d : ℝ} (hd : |x i - x j| = d) (hmax : d ≤ 1) (he : ε < d) :
    ε < (1 - shrink ε x) * d := by
  have hδ := (shrink_bounds ε x).1
  have h := shrink_le_slack ε x i j (show ε < |x i - x j| by rwa [hd])
  rw [hd] at h
  nlinarith only [h, he, mul_nonneg hδ.le (sub_nonneg.mpr hmax)]

private theorem coordinate_inner {n : ℕ} (ε : ℝ) {x : Fin n → ℝ} (hx : inCube x) (i : Fin n) :
    shrink ε x / 2 ≤ interiorStart ε x i ∧ interiorStart ε x i ≤ 1 - shrink ε x / 2 := by
  obtain ⟨hd0, hd1⟩ := shrink_bounds ε x
  have hcoef : 0 ≤ 1 - shrink ε x := by linarith
  unfold interiorStart
  have h0 := mul_nonneg hcoef (hx i).1
  have h1 := mul_le_mul_of_nonneg_left (hx i).2 hcoef
  constructor <;> linarith

private theorem inner_difference {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    interiorStart ε x i - interiorStart ε x j = (1 - shrink ε x) * (x i - x j) := by
  unfold interiorStart
  ring

private theorem cell_signs {n : ℕ} (ε : ℝ) (hε : 0 < ε) {x : Fin n → ℝ} (hx : inCube x)
    (i j : Fin n) :
    let d := x i - x j
    let e := interiorStart ε x i - interiorStart ε x j
    (d < -ε ∧ e < -ε) ∨ (ε < d ∧ ε < e) ∨ (|d| ≤ ε ∧ |e| < ε) := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := shrink_bounds ε x
  rw [inner_difference]
  by_cases h : x i - x j < -ε
  · have hn : x i - x j < 0 := by linarith
    have habs : |x i - x j| = -(x i - x j) := abs_of_neg hn
    have hbound : -(x i - x j) ≤ 1 := by linarith [(hx i).1, (hx j).2]
    have h' := shrink_pos_keeps ε x i j habs hbound (by linarith)
    exact Or.inl ⟨h, by linarith⟩
  by_cases hp : ε < x i - x j
  · have habs : |x i - x j| = x i - x j := abs_of_pos (hε.trans hp)
    have hmax : x i - x j ≤ 1 := by linarith [(hx i).2, (hx j).1]
    exact Or.inr (Or.inl ⟨hp, shrink_pos_keeps ε x i j habs hmax hp⟩)
  have hd : |x i - x j| ≤ ε := abs_le.mpr ⟨le_of_not_gt h, le_of_not_gt hp⟩
  have hcoeff : 0 ≤ 1 - shrink ε x := by linarith
  have hlt : 1 - shrink ε x < 1 := by linarith
  refine Or.inr (Or.inr ⟨hd, ?_⟩)
  rw [abs_mul, abs_of_nonneg hcoeff]
  exact (mul_le_mul_of_nonneg_left hd hcoeff).trans_lt
    (by simpa using (mul_lt_mul_of_pos_right hlt hε))

private theorem equality_from_strict {ε d : ℝ} (hε : 0 < ε) {e : ℝ}
    (h : (d < -ε ∧ e < -ε) ∨ (ε < d ∧ ε < e) ∨ (|d| ≤ ε ∧ |e| < ε)) :
    comparison ε e = comparison ε d := by
  rcases h with ⟨hd, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩
  · simp [comparison, hd, he]
  · simp [comparison, hd, he, show ¬ d < -ε by linarith, show ¬ e < -ε by linarith]
  · obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    obtain ⟨he₁, he₂⟩ := abs_lt.mp he
    simp [comparison, hd₁.not_gt, hd₂.not_gt, he₁.le.not_gt, he₂.le.not_gt]

private theorem nearby_cell {n : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    {x : Fin n → ℝ} (hx : inCube x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - interiorStart ε x i| < r) →
      sameCell ε x y := by
  let z := interiorStart ε x
  let margin := fun p : Fin n × Fin n => |(|z p.1 - z p.2|) - ε|
  have hmp (p : Fin n × Fin n) : 0 < margin p := by
    obtain ⟨i, j⟩ := p
    rcases cell_signs ε hε hx i j with hn | hp | hz
    · have hh : z i - z j < -ε := hn.2
      dsimp [margin]
      rw [abs_of_neg (show z i - z j < 0 by linarith)]
      exact abs_pos.mpr (by linarith)
    · have hh : ε < z i - z j := hp.2
      dsimp [margin]
      rw [abs_of_pos (hε.trans hh)]
      exact abs_pos.mpr (by linarith)
    · have hh : |z i - z j| < ε := hz.2
      exact abs_pos.mpr (by linarith)
  let k : Fin n := ⟨0, hn⟩
  obtain ⟨p, _, hmin⟩ := Finset.exists_min_image Finset.univ margin
    (⟨(k, k), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n × Fin n)).Nonempty)
  let r := min (shrink ε x / 4) (margin p / 4)
  have hr : 0 < r := lt_min (by have := (shrink_bounds ε x).1; positivity) (by have := hmp p; positivity)
  refine ⟨r, hr, fun y hy => ⟨?_, ?_⟩⟩
  · intro i
    have hh := abs_lt.mp (hy i)
    have hcoord := coordinate_inner ε hx i
    have hb : r ≤ shrink ε x / 4 := min_le_left _ _
    have hd := (shrink_bounds ε x).1
    exact ⟨by linarith [hh.1, hcoord.1], by linarith [hh.2, hcoord.2]⟩
  · intro i j
    have hB : 2 * r < margin (i, j) := by
      have hp : r ≤ margin p / 4 := min_le_right _ _
      have hpm := hmin (i, j) (Finset.mem_univ _)
      linarith
    have hD : |(y i - y j) - (z i - z j)| < margin (i, j) := by
      have htri : |(y i - y j) - (z i - z j)| ≤ |y i - z i| + |y j - z j| := by
        rw [show (y i - y j) - (z i - z j) = (y i - z i) + -(y j - z j) by ring]
        simpa only [abs_neg] using abs_add_le (y i - z i) (-(y j - z j))
      have hpair := add_lt_add (hy i) (hy j)
      linarith
    have htwo := abs_lt.mp hD
    rcases cell_signs ε hε hx i j with hn | hp | hz
    · have he : z i - z j < -ε := hn.2
      have hmargin : margin (i, j) = -(z i - z j) - ε := by
        simp only [margin, abs_of_neg (show z i - z j < 0 by linarith),
          abs_of_pos (show 0 < -(z i - z j) - ε by linarith)]
      rw [hmargin] at htwo
      apply equality_from_strict hε
      exact Or.inl ⟨hn.1, by linarith [htwo.2]⟩
    · have he : ε < z i - z j := hp.2
      have hmargin : margin (i, j) = z i - z j - ε := by
        simp only [margin, abs_of_pos (hε.trans he), abs_of_pos (sub_pos.mpr he)]
      rw [hmargin] at htwo
      apply equality_from_strict hε
      exact Or.inr (Or.inl ⟨hp.1, by linarith [htwo.1]⟩)
    · have he : |z i - z j| < ε := hz.2
      have hmargin : margin (i, j) = ε - |z i - z j| := by
        simp only [margin, abs_of_neg (sub_neg.mpr he), neg_sub]
      rw [hmargin] at hD
      have htri : |y i - y j| ≤ |(y i - y j) - (z i - z j)| + |z i - z j| := by
        simpa only [sub_add_cancel] using abs_add_le ((y i - y j) - (z i - z j)) (z i - z j)
      apply equality_from_strict hε
      exact Or.inr (Or.inr ⟨hz.1, by linarith⟩)

private theorem interior_result {n : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (x : Fin n → ℝ) (hx : inCube x) :
    0 < shrink ε x ∧ shrink ε x < 1 ∧
    sameCell ε x (interiorStart ε x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - interiorStart ε x i| < r) →
      sameCell ε x y := by
  obtain ⟨hδ, hδ'⟩ := shrink_bounds ε x
  refine ⟨hδ, by linarith, ⟨?_, ?_⟩, nearby_cell hn ε hε hx⟩
  · intro i
    obtain ⟨h0, h1⟩ := coordinate_inner ε hx i
    constructor <;> linarith
  · intro i j
    exact equality_from_strict hε (cell_signs ε hε hx i j)

private theorem positive_direction {n : ℕ} (ε : ℝ) (hε : 0 < ε) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) :
    ∃ t : ℝ, 0 < t ∧ sameCell ε (0 : Fin n → ℝ) (fun i => t * v i) := by
  let M := 1 + ∑ i, |v i|
  have hM : 0 < M := by
    dsimp [M]
    have h := Finset.sum_nonneg (fun i _ => abs_nonneg (v i)) (s := Finset.univ)
    linarith
  let t := min 1 ε / M
  have ht : 0 < t := div_pos (lt_min zero_lt_one hε) hM
  have hv' (i : Fin n) : v i ≤ M := by
    have h := Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    rw [abs_of_pos (hv i)] at h
    dsimp [M]
    linarith
  have hmul (i : Fin n) : t * v i ≤ min 1 ε := by
    calc
      _ ≤ t * M := mul_le_mul_of_nonneg_left (hv' i) ht.le
      _ = _ := by dsimp [t]; field_simp [hM.ne']
  refine ⟨t, ht, ⟨?_, ?_⟩⟩
  · exact fun i => ⟨mul_nonneg ht.le (hv i).le, (hmul i).trans (min_le_left _ _)⟩
  · intro i j
    have h₁ := (hmul i).trans (min_le_right _ _)
    have h₂ := (hmul j).trans (min_le_right _ _)
    have h₃ := mul_nonneg ht.le (hv i).le
    have h₄ := mul_nonneg ht.le (hv j).le
    have hlo : ¬ t * v i - t * v j < -ε := by linarith
    have hhi : ¬ ε < t * v i - t * v j := by linarith
    simp [comparison, hlo, hhi, hε.le.not_gt]

private theorem chord_signs {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ)
    (hv : ∀ i, v i ≠ 0) :
    nontrivialChord ε v ↔ (∀ i, 0 < v i) ∨ (∀ i, v i < 0) := by
  constructor
  · rintro ⟨t, hnt, h⟩
    rcases lt_or_gt_of_ne hnt with ht | ht
    · right
      intro i
      rcases lt_or_gt_of_ne (hv i) with hlt | hgt
      · exact hlt
      · exact False.elim ((mul_neg_of_neg_of_pos ht hgt).not_ge (h.1 i).1)
    · left
      intro i
      rcases lt_or_gt_of_ne (hv i) with hlt | hgt
      · exact False.elim ((mul_neg_of_pos_of_neg ht hlt).not_ge (h.1 i).1)
      · exact hgt
  · rintro (hp | hn)
    · obtain ⟨t, ht, hh⟩ := positive_direction ε hε hp
      exact ⟨t, ht.ne', hh⟩
    · obtain ⟨t, ht, hh⟩ := positive_direction ε hε (v := fun i => -v i)
        (fun i => neg_pos.mpr (hn i))
      exact ⟨-t, (neg_lt_zero.mpr ht).ne, by simpa only [neg_mul, mul_neg] using hh⟩

private theorem chord_uniform_signs {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ)
    (hv : ∀ i, v i ≠ 0) :
    nontrivialChord ε v ↔ uniformSigns (directionSigns v) := by
  rw [chord_signs ε hε v hv]
  simp only [uniformSigns, directionSigns, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun i => (h i).not_gt)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun i => lt_of_le_of_ne (le_of_not_gt (h i)) (hv i))

private theorem sign_probability (n : ℕ) (hn : 0 < n) :
    successProbability n = 2 / (2 : ℝ) ^ n := by
  classical
  let t : Fin n → Bool := fun _ => true
  let f : Fin n → Bool := fun _ => false
  have h (s : Fin n → Bool) : uniformSigns s ↔ s = t ∨ s = f := by
    unfold uniformSigns
    constructor
    · rintro (ht | hf)
      · exact Or.inl (funext ht)
      · exact Or.inr (funext hf)
    · rintro (rfl | rfl) <;> simp [t, f]
  have hs : (Finset.univ.filter (fun s : Fin n → Bool => uniformSigns s)) = {t, f} := by
    ext s
    simp [h]
  have hne : t ≠ f := by
    intro e
    have hf := congrFun e ⟨0, hn⟩
    simp [t, f] at hf
  simp [successProbability, hs, hne]

private theorem attempts (n : ℕ) (hn : 0 < n) :
    expectedAttempts n = (2 : ℝ) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : successProbability (k + 1) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [sign_probability _ (Nat.succ_pos _), pow_succ]
    have hh : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hh]
  rw [expectedAttempts, hp]
  have hpow : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hinv : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  rw [tsum_geometric_of_lt_one]
  · simp
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hpow)
  · linarith

end ThresholdCell

theorem OMA.solution : type_of% @OMA.S_mo_514757.main := by
  intro n hn ε hε
  exact ⟨ThresholdCell.interior_result hn ε hε, ThresholdCell.chord_uniform_signs ε hε,
    ThresholdCell.sign_probability n hn, ThresholdCell.attempts n hn⟩
