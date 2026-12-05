import OMAStatements.S_arxiv_2404_15200

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_15200.main := by
  intro x y t
  let u := x + 3 * t + 2
  let v := 2 * y
  have h :
      OMA.S_arxiv_2404_15200.tau x y t =
        (u ^ 3 - 3 * u * v ^ 2 - 3 * t - 11 / 4) ^ 2 +
        (3 * u ^ 2 * v - v ^ 3) ^ 2 +
        (9 / 4) * ((u + 1 / 2) ^ 2 + v ^ 2 + 1 / 4) *
          ((u - 1 / 2) ^ 2 + v ^ 2 + 1 / 4) := by
    unfold OMA.S_arxiv_2404_15200.tau u v
    ring
  rw [h]
  positivity
