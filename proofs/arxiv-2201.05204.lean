import OMAStatements.S_arxiv_2201_05204
import Mathlib

-- Lemma 2.2 of arXiv:2201.05204. The disagreement set inside [-lam, lam] lies between the open and
-- the closed interval with endpoints max(-lam, min(-a,-b)) and min(lam, max(-a,-b)), so its
-- Lebesgue measure is the positive part of the difference of these; the rest is a case check.

namespace OMA.Proof_arxiv_2201_05204

open MeasureTheory OMA.S_arxiv_2201_05204

theorem sgn_ne_iff (a b t : ℝ) :
    sgn (a + t) ≠ sgn (b + t) ↔ (-a ≤ t ∧ t < -b) ∨ (-b ≤ t ∧ t < -a) := by
  unfold sgn
  constructor
  · intro h
    split_ifs at h with h1 h2 h2
    · exact absurd rfl h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · exact absurd rfl h
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
    · rw [if_neg (by linarith), if_pos (by linarith)]; norm_num

theorem vol_eq (lam a b : ℝ) :
    volume (Set.Icc (-lam) lam ∩ {t : ℝ | sgn (a + t) ≠ sgn (b + t)}) =
      ENNReal.ofReal (min lam (max (-a) (-b)) - max (-lam) (min (-a) (-b))) := by
  apply le_antisymm
  · rw [← Real.volume_Icc]
    apply measure_mono
    rintro t ⟨⟨h1, h2⟩, h3⟩
    replace h3 := (sgn_ne_iff a b t).mp h3
    refine ⟨max_le h1 ?_, le_min h2 ?_⟩
    · rcases h3 with h | h
      · exact (min_le_left _ _).trans h.1
      · exact (min_le_right _ _).trans h.1
    · rcases h3 with h | h
      · exact h.2.le.trans (le_max_right _ _)
      · exact h.2.le.trans (le_max_left _ _)
  · rw [← Real.volume_Ioo]
    apply measure_mono
    rintro t ⟨h1, h2⟩
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    refine ⟨⟨h1.1.le, h2.1.le⟩, ?_⟩
    apply (sgn_ne_iff a b t).mpr
    rcases le_total (-a) (-b) with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      exact Or.inl ⟨h1.2.le, h2.2⟩
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      exact Or.inr ⟨h1.2.le, h2.2⟩

end OMA.Proof_arxiv_2201_05204

open MeasureTheory OMA.S_arxiv_2201_05204 OMA.Proof_arxiv_2201_05204 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05204.main := by
  intro lam hlam a b
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, vol_eq, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal']
  have h2 : lam - -lam = 2 * lam := by ring
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  have key : ∀ p q : ℝ, p ≤ q →
      abs (max (min lam q - max (-lam) p) 0 - (q - p)) ≤
        (if lam ≤ |p| then |p| - lam else 0) + (if lam ≤ |q| then |q| - lam else 0) := by
    intro p q hpq
    rw [abs_le]
    rcases abs_cases p with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases q with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rw [e1, e2] <;>
      rcases min_cases lam q with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
      rcases max_cases (-lam) p with ⟨e4, _⟩ | ⟨e4, _⟩ <;> rw [e3, e4] <;>
      rcases max_cases (min lam q - max (-lam) p) 0 with ⟨e5, h5⟩ | ⟨e5, h5⟩ <;>
      rw [e3, e4] at e5 h5 <;> rw [e5] <;>
      split_ifs <;> constructor <;> linarith
  unfold phi
  rcases le_total (-a) (-b) with h | h
  · have := key (-a) (-b) h
    rw [min_eq_left h, max_eq_right h]
    rw [abs_neg, abs_neg] at this
    rw [show |a - b| = -b - -a by rw [abs_of_nonneg (by linarith)]; ring]
    linarith
  · have := key (-b) (-a) h
    rw [min_eq_right h, max_eq_left h]
    rw [abs_neg, abs_neg] at this
    rw [show |a - b| = -a - -b by rw [abs_of_nonpos (by linarith)]; ring]
    linarith
