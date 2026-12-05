import OMAStatements.S_arxiv_2502_07134
import Mathlib

-- Corollary 4.3 of arXiv:2502.07134. Rotate coordinates to p = x + y and q = x - y, in which the
-- l1 distance is max(|dp|, |dq|). A set of diameter at most k has p-range and q-range at most k,
-- and the point whose rotated coordinates are the midpoints of the two ranges is within k / 2 of
-- every point. Conversely the triangle inequality gives distance < k + 1 between integer points.

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07134.main := by
  intro k S
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨(0, 0), by simp⟩
    obtain ⟨a, ha, hA⟩ := S.exists_max_image (fun v : ℤ × ℤ => v.1 + v.2) hne
    obtain ⟨b, hb, hB⟩ := S.exists_min_image (fun v : ℤ × ℤ => v.1 + v.2) hne
    obtain ⟨c, hc, hC⟩ := S.exists_max_image (fun v : ℤ × ℤ => v.1 - v.2) hne
    obtain ⟨d, hd, hD⟩ := S.exists_min_image (fun v : ℤ × ℤ => v.1 - v.2) hne
    have hab := h a ha b hb
    have hcd := h c hc d hd
    have hab' : (a.1 + a.2) - (b.1 + b.2) ≤ (k : ℤ) := by
      have h1 := le_abs_self (a.1 - b.1)
      have h2 := le_abs_self (a.2 - b.2)
      linarith
    have hcd' : (c.1 - c.2) - (d.1 - d.2) ≤ (k : ℤ) := by
      have h1 := le_abs_self (c.1 - d.1)
      have h2 := neg_abs_le (c.2 - d.2)
      linarith
    refine ⟨((((a.1 + a.2 + (b.1 + b.2) : ℤ) : ℝ) / 2 + ((c.1 - c.2 + (d.1 - d.2) : ℤ) : ℝ) / 2) / 2,
      (((a.1 + a.2 + (b.1 + b.2) : ℤ) : ℝ) / 2 - ((c.1 - c.2 + (d.1 - d.2) : ℤ) : ℝ) / 2) / 2), ?_⟩
    intro v hv
    have e1 : ((v.1 + v.2 : ℤ) : ℝ) ≤ ((a.1 + a.2 : ℤ) : ℝ) := by exact_mod_cast hA v hv
    have e2 : ((b.1 + b.2 : ℤ) : ℝ) ≤ ((v.1 + v.2 : ℤ) : ℝ) := by exact_mod_cast hB v hv
    have e3 : ((v.1 - v.2 : ℤ) : ℝ) ≤ ((c.1 - c.2 : ℤ) : ℝ) := by exact_mod_cast hC v hv
    have e4 : ((d.1 - d.2 : ℤ) : ℝ) ≤ ((v.1 - v.2 : ℤ) : ℝ) := by exact_mod_cast hD v hv
    have e5 : (((a.1 + a.2) - (b.1 + b.2) : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hab'
    have e6 : (((c.1 - c.2) - (d.1 - d.2) : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcd'
    push_cast at e1 e2 e3 e4 e5 e6 ⊢
    rcases abs_cases ((v.1 : ℝ) - (((a.1 : ℝ) + a.2 + (b.1 + b.2)) / 2 +
        ((c.1 : ℝ) - c.2 + (d.1 - d.2)) / 2) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases ((v.2 : ℝ) - (((a.1 : ℝ) + a.2 + (b.1 + b.2)) / 2 -
        ((c.1 : ℝ) - c.2 + (d.1 - d.2)) / 2) / 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> linarith
  · rintro ⟨c, hc⟩ v hv w hw
    have h1 := hc v hv
    have h2 := hc w hw
    have h3 : |(v.1 : ℝ) - w.1| ≤ |(v.1 : ℝ) - c.1| + |(w.1 : ℝ) - c.1| := by
      have := abs_sub_le (v.1 : ℝ) c.1 w.1
      rwa [abs_sub_comm c.1 (w.1 : ℝ)] at this
    have h4 : |(v.2 : ℝ) - w.2| ≤ |(v.2 : ℝ) - c.2| + |(w.2 : ℝ) - c.2| := by
      have := abs_sub_le (v.2 : ℝ) c.2 w.2
      rwa [abs_sub_comm c.2 (w.2 : ℝ)] at this
    have h5 : ((|v.1 - w.1| + |v.2 - w.2| : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h6 : |v.1 - w.1| + |v.2 - w.2| < (k : ℤ) + 1 := by exact_mod_cast h5
    linarith
