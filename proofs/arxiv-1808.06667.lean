import OMAStatements.S_arxiv_1808_06667
import Mathlib

theorem OMA.lip (s : Bool) (x y : ℝ) :
    |(if s then Real.sin else Real.cos) x - (if s then Real.sin else Real.cos) y| ≤ |x - y| := by
  cases s
  · simpa using Real.abs_cos_sub_cos_le x y
  · simpa using Real.abs_sin_sub_sin_le x y

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06667.main := by
  intro J k useSine u m n b₁ b₂ r hr _ hmargin a₁ a₂ h1 h2 j
  have key : OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) b₁ b₂
      - OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) a₁ a₂
      ≤ r * OMA.S_arxiv_1808_06667.gradientBound (u j) (m j) (n j) := by
    unfold OMA.S_arxiv_1808_06667.trigSum OMA.S_arxiv_1808_06667.gradientBound
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_))
    rw [← mul_sub, abs_mul]
    have hl := OMA.lip (useSine j) (m j i * b₁ + n j i * b₂) (m j i * a₁ + n j i * a₂)
    have hd : |m j i * b₁ + n j i * b₂ - (m j i * a₁ + n j i * a₂)| ≤ (|m j i| + |n j i|) * r := by
      have e : m j i * b₁ + n j i * b₂ - (m j i * a₁ + n j i * a₂)
          = m j i * (b₁ - a₁) + n j i * (b₂ - a₂) := by ring
      rw [e]
      have h1' : |b₁ - a₁| ≤ r := by rw [abs_sub_comm]; exact h1
      have h2' : |b₂ - a₂| ≤ r := by rw [abs_sub_comm]; exact h2
      calc |m j i * (b₁ - a₁) + n j i * (b₂ - a₂)|
          ≤ |m j i * (b₁ - a₁)| + |n j i * (b₂ - a₂)| := abs_add_le _ _
        _ = |m j i| * |b₁ - a₁| + |n j i| * |b₂ - a₂| := by rw [abs_mul, abs_mul]
        _ ≤ |m j i| * r + |n j i| * r := by
            gcongr
        _ = (|m j i| + |n j i|) * r := by ring
    have hu := abs_nonneg (u j i)
    calc |u j i| * |(if useSine j then Real.sin else Real.cos) (m j i * b₁ + n j i * b₂) -
          (if useSine j then Real.sin else Real.cos) (m j i * a₁ + n j i * a₂)|
        ≤ |u j i| * ((|m j i| + |n j i|) * r) :=
          mul_le_mul_of_nonneg_left (hl.trans hd) hu
      _ = r * (|u j i| * (|m j i| + |n j i|)) := by ring
  have := hmargin j
  linarith
