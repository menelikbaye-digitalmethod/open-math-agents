import OMAStatements.S_oeis_a048820

-- Reduction oeis-a048820.R1 of A048820: Binary expansion of the Minkowski-Bower constant.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a048820_R1

open Set OMA.S_oeis_a048820

/-- Continuity and the opposite signs at 5/12 and 3/7 give an interior fixed point.
See Gayfulin and Shulga, Acta Arith. 195 (2020), 367–382, arXiv:1811.10139,
for existence of a fixed point strictly between zero and one half. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
    ∃ x ∈ Ioo (5 / 12 : ℝ) (3 / 7), f x = x

/-- Every fixed point below one half, apart from zero, lies in the crossing interval.
This follows from monotonicity and rational bounds derived from the functional equations. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
    ∀ x ∈ Ioo (0 : ℝ) (1 / 2), f x = x → x ∈ Ioo (5 / 12 : ℝ) (3 / 7)

/-- On the unit interval, the question-mark function meets a specific fractional
linear curve at most once. This curve comes from rescaling the Stern–Brocot
interval with endpoints 5/12 and 3/7. -/
def H3 : Prop :=
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
    ∀ s ∈ Ioo (0 : ℝ) 1, f s = (4 + s) / (12 - 5 * s) →
      ∀ t ∈ Ioo (0 : ℝ) 1, f t = (4 + t) / (12 - 5 * t) → s = t

section SternBrocot

private lemma reflect_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩

private lemma left_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t / (1 + t) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity [ht.1], (div_le_one (by linarith [ht.1])).mpr (by linarith)⟩

private lemma right_branch {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / (2 - t) ∈ Icc (0 : ℝ) 1 ∧ f (1 / (2 - t)) = (1 + f t) / 2 := by
  have hr : 1 - (1 - t) / (1 + (1 - t)) = 1 / (2 - t) := by
    have hden : 2 - t ≠ 0 := by linarith [ht.2]
    rw [show 1 + (1 - t) = 2 - t by ring]
    apply (eq_div_iff hden).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
    ring
  have ht' := reflect_mem ht
  have hm := left_mem ht'
  rw [← hr]
  refine ⟨reflect_mem hm, ?_⟩
  rw [hf.2.2.2.1 _ hm, hf.2.2.2.2 _ ht', hf.2.2.2.1 _ ht]
  ring

private lemma left_div (a b : ℝ) (hb : b ≠ 0) :
    (a / b) / (1 + a / b) = a / (b + a) := by
  rw [show 1 + a / b = (b + a) / b by rw [add_div, div_self hb],
    div_div_div_cancel_right₀ hb]

private lemma right_div (a b : ℝ) (hb : b ≠ 0) :
    1 / (2 - a / b) = b / (2 * b - a) := by
  rw [show 2 - a / b = (2 * b - a) / b by rw [sub_div, mul_div_cancel_right₀ _ hb],
    one_div_div]

/-- Apply the left and right Stern–Brocot branches, in the order right, left,
right, right, left. The corresponding binary prefix is 01101. -/
private lemma branch_value {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((5 - 2 * t) / (12 - 5 * t)) = (13 + f t) / 32 := by
  have ht₂ : 0 < 2 - t := by linarith [ht.2]
  have ht₃ : 0 < 3 - t := by linarith [ht.2]
  have ht₅ : 0 < 5 - 2 * t := by linarith [ht.2]
  have ht₇ : 0 < 7 - 3 * t := by linarith [ht.2]
  obtain ⟨ha, fa⟩ := right_branch hf ht
  have hb := left_mem ha
  have fb := hf.2.2.2.2 _ ha
  have e₁ : (1 / (2 - t)) / (1 + 1 / (2 - t)) = 1 / (3 - t) := by
    rw [left_div _ _ ht₂.ne', show 2 - t + 1 = 3 - t by ring]
  rw [e₁] at hb fb
  obtain ⟨hc, fc⟩ := right_branch hf hb
  have e₂ : 1 / (2 - 1 / (3 - t)) = (3 - t) / (5 - 2 * t) := by
    rw [right_div _ _ ht₃.ne', show 2 * (3 - t) - 1 = 5 - 2 * t by ring]
  rw [e₂] at hc fc
  obtain ⟨hd, fd⟩ := right_branch hf hc
  have e₃ : 1 / (2 - (3 - t) / (5 - 2 * t)) = (5 - 2 * t) / (7 - 3 * t) := by
    rw [right_div _ _ ht₅.ne', show 2 * (5 - 2 * t) - (3 - t) = 7 - 3 * t by ring]
  rw [e₃] at hd fd
  have fe := hf.2.2.2.2 _ hd
  have e₄ : ((5 - 2 * t) / (7 - 3 * t)) / (1 + (5 - 2 * t) / (7 - 3 * t)) =
      (5 - 2 * t) / (12 - 5 * t) := by
    rw [left_div _ _ ht₇.ne', show 7 - 3 * t + (5 - 2 * t) = 12 - 5 * t by ring]
  rw [e₄] at fe
  rw [fe, fd, fc, fb, fa]
  ring

private lemma crossing_preimage {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} (hx : x ∈ Ioo (5 / 12 : ℝ) (3 / 7)) (hfx : f x = x) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      x = (5 - 2 * t) / (12 - 5 * t) ∧ f t = (4 + t) / (12 - 5 * t) := by
  let t := (12 * x - 5) / (5 * x - 2)
  have hxden : 0 < 5 * x - 2 := by linarith [hx.1]
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hx.1]) hxden, (div_lt_one hxden).mpr (by linarith [hx.2])⟩
  have htd : 0 < 12 - 5 * t := by linarith [ht.2]
  have htx : x = (5 - 2 * t) / (12 - 5 * t) := by
    apply (eq_div_iff htd.ne').mpr
    have hrel : t * (5 * x - 2) = 12 * x - 5 := div_mul_cancel₀ _ hxden.ne'
    linarith only [hrel]
  have hv := branch_value hf (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)
  rw [← htx, hfx] at hv
  have hft : f t = 32 * x - 13 := by linarith
  refine ⟨t, ht, htx, (eq_div_iff htd.ne').mpr ?_⟩
  rw [hft, sub_mul, mul_assoc, htx, div_mul_cancel₀ _ htd.ne']
  ring

end SternBrocot

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a048820.main := by
  classical
  intro existsCross locate uniqueCross f hf
  obtain ⟨x, hx, hfx⟩ := existsCross f hf
  have uniqueLeft {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (1 / 2)) (hfy : f y = y) : y = x := by
    obtain ⟨s, hs, hxs, hfs⟩ := crossing_preimage hf hx hfx
    obtain ⟨t, ht, hyt, hft⟩ := crossing_preimage hf (locate f hf y hy hfy) hfy
    rw [hxs, hyt, uniqueCross f hf s hs hfs t ht hft]
  obtain ⟨_, h0, h1, hS, _⟩ := hf
  have hhalf : f (1 / 2) = 1 / 2 := by
    have h := hS (1 / 2) (by norm_num)
    norm_num at h
    linarith
  have hxr : f (1 - x) = 1 - x := by
    rw [hS x ⟨by linarith [hx.1], by linarith [hx.2]⟩, hfx]
  let points : Finset ℝ := {0, x, 1 / 2, 1 - x, 1}
  have hcard : points.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' constructor
    all_goals linarith [hx.1, hx.2]
  have heq : {y ∈ Icc (0 : ℝ) 1 | f y = y} = (points : Set ℝ) := by
    ext y
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, points]
    constructor
    · rintro ⟨hy, hfy⟩
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      by_cases hy1 : y = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr hy1)))
      rcases lt_trichotomy y (1 / 2) with hlt | heqhalf | hgt
      · exact Or.inr (Or.inl (uniqueLeft ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hlt⟩ hfy))
      · exact Or.inr (Or.inr (Or.inl heqhalf))
      · have hreflect : f (1 - y) = 1 - y := by rw [hS y hy, hfy]
        have hy' : y < 1 := lt_of_le_of_ne hy.2 hy1
        have h := uniqueLeft ⟨by linarith, by linarith⟩ hreflect
        exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      all_goals exact ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, by linarith⟩
  rw [heq]
  exact ⟨points.finite_toSet, by rw [Set.ncard_coe_finset, hcard]⟩

end OMA.R_oeis_a048820_R1
