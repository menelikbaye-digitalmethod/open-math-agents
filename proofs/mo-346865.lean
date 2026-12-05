import OMAStatements.S_mo_346865
import Mathlib

/-!
Proof of mo-346865 (answer: yes).

Fix `f : ℝ → ℝ`.

* If at some point `x` there are a constant `L` and points `y ≠ x` arbitrarily close to `x` with
  `|f y - f x| ≤ L * |y - x|`, pick such points `y 0, y 1, …` with `|y (k+1) - x| < |y k - x| / 2`.
  For `k < m` one gets `|y k - y m| ≥ |y k - x| / 2` and `|f (y k) - f (y m)| ≤ (3/2) L |y k - x|`,
  so `f` is `3L`-Lipschitz on `D = {y k} ∪ {x}`, an infinite set containing its accumulation
  point `x` (lemma `thin`).
* Otherwise `|f y - f x| / |y - x| → ∞` as `y → x` at every `x`.  Then ℝ is a countable union of sets
  `B` on which `|y - x| ≤ |f y - f x|`.  On such a `B` the function `f` is injective and its inverse
  `g : f '' B → B` has derivative `0` (within `f '' B`) at every point, so by the Sard-type lemma
  `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` the set `B = g '' (f '' B)` is
  Lebesgue-null (lemma `null_piece`).  Hence ℝ would be null, which is absurd.
-/

namespace OMA.P_mo_346865

open MeasureTheory Set Filter Topology

theorem thin (f : ℝ → ℝ) (x L : ℝ)
    (H : ∀ δ : ℝ, 0 < δ → ∃ y, 0 < |y - x| ∧ |y - x| < δ ∧ |f y - f x| ≤ L * |y - x|) :
    ∃ D : Set ℝ, D.Infinite ∧ (∃ a ∈ D, AccPt a (Filter.principal D)) ∧
      ∃ K : NNReal, LipschitzOnWith K f D := by
  choose! g hg using H
  let y : ℕ → ℝ := fun k => Nat.rec (g 1) (fun _ p => g (|p - x| / 2)) k
  have y0 : y 0 = g 1 := rfl
  have ys : ∀ k, y (k + 1) = g (|y k - x| / 2) := fun k => rfl
  have hpos : ∀ k, 0 < |y k - x| := by
    intro k
    induction k with
    | zero => rw [y0]; exact (hg 1 one_pos).1
    | succ k ih => rw [ys]; exact (hg _ (half_pos ih)).1
  have hstep : ∀ k, |y (k + 1) - x| < |y k - x| / 2 := by
    intro k
    rw [ys]
    exact (hg _ (half_pos (hpos k))).2.1
  have hf : ∀ k, |f (y k) - f x| ≤ L * |y k - x| := by
    intro k
    cases k with
    | zero => rw [y0]; exact (hg 1 one_pos).2.2
    | succ k => rw [ys]; exact (hg _ (half_pos (hpos k))).2.2
  have hL : 0 ≤ L := by
    have h1 := hf 0
    have h2 := hpos 0
    by_contra hneg
    have h3 : L * |y 0 - x| < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith [abs_nonneg (f (y 0) - f x)]
  have hmono : ∀ k m, k < m → |y m - x| ≤ |y k - x| / 2 := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact (hstep k).le
    | succ m hm ih =>
      have h1 := hstep m
      have h2 := hpos m
      linarith
  have hbound : ∀ k, |y k - x| ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [y0, pow_zero]
      exact (hg 1 one_pos).2.1.le
    | succ k ih =>
      have h1 := hstep k
      rw [pow_succ]
      linarith
  have hpair : ∀ k m, k < m → |f (y k) - f (y m)| ≤ 3 * L * |y k - y m| := by
    intro k m hkm
    have h1 := hmono k m hkm
    have h2 := hf k
    have h3 := hf m
    have h4 := hpos k
    have h6 : |y k - x| / 2 ≤ |y k - y m| := by
      have h7 : |y k - x| ≤ |y k - y m| + |y m - x| := abs_sub_le (y k) (y m) x
      linarith
    have h8 : |f (y k) - f (y m)| ≤ |f (y k) - f x| + |f (y m) - f x| := by
      have h9 := abs_sub_le (f (y k)) (f x) (f (y m))
      rw [abs_sub_comm (f x) (f (y m))] at h9
      exact h9
    have h10 : L * |y m - x| ≤ L * (|y k - x| / 2) := mul_le_mul_of_nonneg_left h1 hL
    have h11 : 3 * L * (|y k - x| / 2) ≤ 3 * L * |y k - y m| :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    nlinarith
  have hinj : Function.Injective y := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hmono a b h
      have h2 := hpos a
      rw [hab] at h1 h2
      linarith
    · have h1 := hmono b a h
      have h2 := hpos b
      rw [hab] at h1
      linarith
  have h3L : (0 : ℝ) ≤ 3 * L := by linarith
  have hx : ∀ k, |f (y k) - f x| ≤ 3 * L * |y k - x| := by
    intro k
    have h1 := hf k
    have h2 : L * |y k - x| ≤ 3 * L * |y k - x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  refine ⟨insert x (range y),
    (infinite_range_of_injective hinj).mono (subset_insert x (range y)),
    ⟨x, mem_insert x (range y), ?_⟩, (3 * L).toNNReal, ?_⟩
  · rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one εpos (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨y k, ⟨hε ?_, mem_insert_of_mem x (mem_range_self k)⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt (hbound k) hk
    · exact sub_ne_zero.1 (abs_pos.1 (hpos k))
  · apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h3L]
    rcases ha with ha | ⟨k, rfl⟩
    · rcases hb with hb | ⟨m, rfl⟩
      · rw [ha, hb]
        simp
      · rw [ha, abs_sub_comm (f x), abs_sub_comm x]
        exact hx m
    · rcases hb with hb | ⟨m, rfl⟩
      · rw [hb]
        exact hx k
      · rcases lt_trichotomy k m with h | h | h
        · exact hpair k m h
        · subst h
          simp
        · have h1 := hpair m k h
          rw [abs_sub_comm (f (y k)), abs_sub_comm (y k)]
          exact h1

theorem null_piece (f : ℝ → ℝ)
    (H : ∀ x L : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y, 0 < |y - x| → |y - x| < δ → L * |y - x| < |f y - f x|)
    (B : Set ℝ) (hB : ∀ x ∈ B, ∀ y ∈ B, |y - x| ≤ |f y - f x|) : volume B = 0 := by
  have hinj : InjOn f B := by
    intro a ha b hb hab
    have h1 := hB a ha b hb
    rw [hab, sub_self, abs_zero] at h1
    have h0 : |b - a| = 0 := le_antisymm h1 (abs_nonneg _)
    have h2 := abs_eq_zero.1 h0
    linarith
  have hleft : LeftInvOn (Function.invFunOn f B) f B := hinj.leftInvOn_invFunOn
  have himg : Function.invFunOn f B '' (f '' B) = B := hleft.image_image
  rw [← himg]
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
  · rintro u ⟨x0, hx0, rfl⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, δpos, hδ⟩ := H x0 (1 / c)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, δpos, ?_⟩
    rintro u' hu' ⟨x1, hx1, rfl⟩
    rw [hleft hx1, hleft hx0]
    simp only [zero_apply, sub_zero, Real.norm_eq_abs]
    rw [Real.dist_eq] at hu'
    have h1 := hB x0 hx0 x1 hx1
    by_cases hne : x1 = x0
    · subst hne
      simp
    · have hp : 0 < |x1 - x0| := abs_pos.2 (sub_ne_zero.2 hne)
      have h2 := hδ x1 hp (lt_of_le_of_lt h1 hu')
      rw [one_div, inv_mul_lt_iff₀ hc] at h2
      exact h2.le
  · intro u _
    simp [ContinuousLinearMap.det]

end OMA.P_mo_346865

open MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_346865.main := by
  intro f
  by_cases h : ∃ x L : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ y, 0 < |y - x| ∧ |y - x| < δ ∧ |f y - f x| ≤ L * |y - x|
  · obtain ⟨x, L, H⟩ := h
    exact OMA.P_mo_346865.thin f x L H
  · exfalso
    push Not at h
    let E : ℕ → Set ℝ := fun n =>
      {x | ∀ y, |y - x| < 1 / ((n : ℝ) + 1) → |y - x| ≤ |f y - f x|}
    let B : ℕ → ℚ → Set ℝ := fun n q => E n ∩ Metric.ball (q : ℝ) (1 / (2 * ((n : ℝ) + 1)))
    have hcover : (⋃ n, ⋃ q, B n q) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨δ, δpos, hδ⟩ := h x 1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt δpos
      have hxE : x ∈ E n := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simp
        · have hp : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hyx)
          have h1 := hδ y hp (lt_trans hy hn)
          linarith
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn (show x < x + 1 / (2 * ((n : ℝ) + 1)) by linarith)
      simp only [mem_iUnion]
      refine ⟨n, q, hxE, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hnull : ∀ n q, volume (B n q) = 0 := by
      intro n q
      apply OMA.P_mo_346865.null_piece f h
      intro x hx y hy
      apply hx.1
      have h1 := hx.2
      have h2 := hy.2
      rw [Metric.mem_ball, Real.dist_eq] at h1 h2
      have h3 : |y - x| ≤ |y - q| + |x - q| := by
        have h4 := abs_sub_le y (q : ℝ) x
        rwa [abs_sub_comm (q : ℝ) x] at h4
      have e : 1 / ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    have hzero : volume (univ : Set ℝ) = 0 := by
      rw [← hcover]
      exact measure_iUnion_null (fun n => measure_iUnion_null (fun q => hnull n q))
    simp at hzero
