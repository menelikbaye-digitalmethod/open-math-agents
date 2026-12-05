import OMAStatements.S_arxiv_2311_03011

open OMA.S_arxiv_2311_03011

/- Figure 5 of Ališauskas, Alkauskas and Dičiūnas (arXiv:2311.03011)
gives an 11 by 11 polygon of weight 3378. In grid coordinates starting at
zero, replace the subpath (7,0),(8,1),(8,0),(9,0),(10,0) by
(7,0),(8,0),(9,0),(8,1),(10,0). The weight increases by four. -/
private def tour : List Point :=
  ([[(0,0), (6,7), (1,1), (7,8), (2,2), (8,9), (3,3), (4,4), (5,5), (6,6)],
    [(1,0), (7,7), (2,1), (8,8), (3,2), (9,9), (4,3), (5,4), (6,5), (7,6)],
    [(2,0), (8,7), (3,1), (9,8), (4,2), (5,3), (6,4), (7,5), (3,0), (8,6)],
    [(4,1), (9,7), (5,2), (6,3), (7,4), (4,0), (8,5), (5,1), (9,6), (6,2)],
    [(7,3), (8,4), (5,0), (9,5), (6,1), (7,2), (8,3), (6,0), (9,4), (7,1)],
    [(8,2), (7,0), (8,0), (9,0), (8,1), (10,0), (10,1), (10,2), (10,3), (10,4)],
    [(10,5), (10,6), (10,7), (9,1), (10,8), (9,2), (10,9), (9,3), (10,10), (2,9)],
    [(9,10), (1,9), (8,10), (7,10), (6,10), (5,10), (4,10), (3,10), (2,10), (1,10)],
    [(0,10), (0,9), (0,8), (0,7), (1,8), (0,6), (1,7), (2,8), (0,5), (3,9)],
    [(1,6), (2,7), (3,8), (0,4), (4,9), (1,5), (2,6), (3,7), (0,3), (4,8)],
    [(1,4), (5,9), (2,5), (3,6), (4,7), (0,2), (5,8), (1,3), (6,9), (2,4)],
    [(3,5), (4,6), (5,7), (0,1), (6,8), (1,2), (7,9), (2,3), (3,4), (4,5)],
    [(5,6)]] : List (List Point)).flatten

private theorem validTour : fullPolygon 11 tour := by
  unfold fullPolygon
  decide +kernel

private theorem tourWeight : weight tour = 3382 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_03011.main) := by
  intro h
  have hu := (h 11 (by decide)).2 (show 729 * weight tour ∈
    {s : ℤ | ∃ p : List Point, fullPolygon 11 p ∧ s = 729 * weight p} from
    ⟨tour, validTour, rfl⟩)
  rw [tourWeight] at hu
  norm_num [scaledAlpha] at hu
