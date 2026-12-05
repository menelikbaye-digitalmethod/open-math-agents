import OMAStatements.S_arxiv_2205_09212

-- Credit: @justusklocke-cloud
-- Counterexample: addition with columns 5, 6, 2 and output z = 2.

open OMA.S_arxiv_2205_09212 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09212.main) := fun h => by
  obtain ⟨x, y, ⟨hx, h5 : x % 9 = 5 % 9⟩, ⟨hy, -⟩, e : x + y = 2⟩ :=
    h .add 5 6 2 2 (by simp [label]) (by simp [label]) (by simp [label]) rfl ⟨1, 1, 2, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
  have := Int.sign_eq_one_iff_pos.1 hx
  have := Int.sign_eq_one_iff_pos.1 hy
  omega
