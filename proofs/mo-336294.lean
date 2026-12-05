import OMAStatements.S_mo_336294

open OMA.S_mo_336294

private theorem increment {n : ℕ} (v : Fin n) (h : History n) (z : Fin n × Fin n) :
    intersections v (z :: h) = intersections v h + additionalHits v h z := by
  simp only [intersections, additionalHits, visits, List.cons_append, List.map_cons,
    List.sum_cons, List.sum_map_add]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_336294.main := by
  intro n G v
  refine ⟨fun h => intersections v h - compensator G v h, ?_⟩
  intro h _
  refine ⟨by ring, ?_⟩
  let S := successors G v h
  have hm (x : Fin n) : (moves G x).Nonempty := by
    classical
    unfold moves
    dsimp only
    split
    · assumption
    · exact Finset.singleton_nonempty _
  have hS : S.Nonempty := Finset.Nonempty.product (hm _) (hm _)
  have hc : (S.card : ℚ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  change (∑ z ∈ S, (intersections v (z :: h) - compensator G v (z :: h))) /
    (S.card : ℚ) = intersections v h - compensator G v h
  simp_rw [increment, compensator]
  change (∑ z ∈ S, ((intersections v h + additionalHits v h z) -
    (compensator G v h + (∑ w ∈ S, additionalHits v h w) / (S.card : ℚ)))) /
      (S.card : ℚ) = intersections v h - compensator G v h
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp
  <;> ring
