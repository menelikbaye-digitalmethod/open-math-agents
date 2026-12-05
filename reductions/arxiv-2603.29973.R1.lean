import OMAStatements.S_arxiv_2603_29973

namespace OMA.R_arxiv_2603_29973_R1

open OMA.S_arxiv_2603_29973

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (HasSum (term 24 5 1 (-12) 8 (-3) ((76 : ℝ) ^ 2))
      (Real.sqrt (38 * (120 + 73 * Real.sqrt 3)) / (6 * Real.pi)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (HasSum (term 585 136 8 (-9) 7 (-9) (-((85 : ℝ) ^ 2)))
      (85 * Real.sqrt 255 / (6 * Real.pi)))

/-- Component 3 of the original conjunction. -/
def H3 : Prop :=
  (HasSum (term 16 3 19 (-20) 9 (-5) (-((202 : ℝ) ^ 2)))
      (43 * Real.sqrt 101 / (75 * Real.pi)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2603_29973.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_arxiv_2603_29973_R1
