import OMAStatements.S_mo_203357

open OMA.S_mo_203357

theorem OMA.solution : type_of% @OMA.S_mo_203357.main := by
  classical
  intro K _ _ n
  constructor
  · rintro ⟨H, hH⟩
    have htop (j : Fin n) : H 0 j ≠ 0 := by
      let c : Fin 1 ↪ Fin n := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩
      have h := hH 1 (by decide) c
      rw [Matrix.det_fin_one] at h
      exact h
    let slope (j : Fin n) := H 1 j / H 0 j
    have hinj : Function.Injective slope := by
      intro i j hij
      by_contra hne
      let c : Fin 2 ↪ Fin n := ⟨![i, j], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
      have hminor := hH 2 (by decide) c
      have hz := (div_eq_div_iff (htop i) (htop j)).mp hij
      apply hminor
      rw [Matrix.det_fin_two]
      change H 0 i * H 1 j - H 0 j * H 1 i = 0
      linear_combination -hz
    simpa using Fintype.card_le_of_injective slope hinj
  · intro hn
    let x : Fin n ↪ K := (Fin.castLEEmb hn).trans (Fintype.equivFin K).symm.toEmbedding
    refine ⟨Matrix.of (fun i j => (x j) ^ i.val), ?_⟩
    intro d hd c
    change (Matrix.vandermonde (fun i => x (c i))).transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (x.injective.comp c.injective)
