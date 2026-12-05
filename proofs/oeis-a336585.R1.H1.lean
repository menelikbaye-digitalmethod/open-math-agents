import OMAReductions.R_oeis_a336585_R1

private def cover : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 59, 61, 71, 73, 83, 101, 103, 109,
   113, 127, 137, 139, 157, 173, 179, 223, 239, 251, 257, 271, 311, 317, 337, 353, 367,
   421, 431, 467, 571, 601, 641, 701, 739, 811, 919, 941, 1039, 1049]

private theorem primeCoprime {p : ℕ} (hp : p.Prime) (hl : 1049 < p) : p.Coprime cover.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro q hq
  have bounds : ∀ q ∈ cover, 0 < q ∧ q ≤ 1049 := by decide
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd (bounds q hq).1 hd
  have := (bounds q hq).2
  omega

set_option maxRecDepth 10000 in
private theorem checked : ∀ d : Fin 1722,
    ¬ Nat.Coprime ((1353559 - d.val) * (1353559 + d.val)) cover.prod := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a336585_R1.H1 := by
  refine ⟨1722, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
  rintro d ⟨hm, hp⟩
  by_contra hl
  exact checked ⟨d, by omega⟩ ((primeCoprime hm (by omega)).mul_left (primeCoprime hp (by omega)))
