import FormalConjectures.ErdosProblems.«332»

/-! Positive upper density implies `D_A A` has bounded gaps (Prikry, Stewart, Tijdeman). -/

def OMA.answer : Set ℕ → Prop := fun A => 0 < A.upperDensity

open Filter Finset in
theorem OMA.solution : Erdos332.erdos_332.answer = OMA.answer → type_of% @Erdos332.erdos_332 := by
  classical
  intro hans A hA
  rw [hans] at hA
  by_contra hns
  rw [Erdos332.HasBoundedGaps] at hns
  push Not at hns
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / A.upperDensity)
  have ⟨f, C, hC, hfD⟩ : ∃ (f : ℕ → ℤ) (C : ℕ),
      (∀ i < m, (f i).natAbs ≤ C) ∧ ∀ i < m, ∀ j < i, f i - f j ∉ Erdos332.D_A A := by
    clear hm
    induction m with
    | zero => exact ⟨0, 0, by omega, by omega⟩
    | succ n ih =>
      obtain ⟨f, C, hC, hf⟩ := ih
      obtain ⟨z, hz⟩ := hns (2 * C + 1) (by omega)
      refine ⟨fun i => if i = n then z + C else f i, C + z.natAbs, fun i hi => ?_, fun i hi j hj => ?_⟩
      · dsimp; split_ifs; omega; have := hC i (by omega); omega
      · dsimp; split_ifs <;> try omega
        · intro hm; have := hC j (by omega); have := hz _ hm (by omega); omega
        · exact hf i (by omega) j hj
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hA).trans hm
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop fun _ => by positivity) ((div_lt_comm₀ hA hm0).1 hm)
  obtain ⟨⟨B, _⟩, hB⟩ := (Set.finite_iUnion fun p : {p : Fin m × Fin m // p.2 < p.1} =>
    Set.not_infinite.1 (hfD _ p.1.1.2 _ p.2)).bddAbove
  obtain ⟨N, hNbig, hN⟩ := frequently_atTop.1 hf (m * (B + 1) + 2 * C + 1)
  have hN : 2 * N < (A ∩ Set.Iio N).ncard * m := by
    simp [Set.partialDensity, div_lt_div_iff₀ hm0 (Nat.cast_pos.2 (show 0 < N by omega))] at hN
    exact_mod_cast hN
  let A' := (Ioo B N).filter (· ∈ A)
  have h1 : m * A'.card ≤ N + 2 * C := by
    have hc := card_le_card_of_injOn (s := univ ×ˢ A') (t := Ico (-(C : ℤ)) (N + C))
      (fun p : Fin m × ℕ => (p.2 : ℤ) + f p.1)
      (fun p hp => by simp [A'] at hp ⊢; have := hC p.1 p.1.2; omega)
      (fun ⟨i, a⟩ ha ⟨j, b⟩ hb heq => by
        simp [A'] at ha hb heq
        rcases lt_trichotomy i j with h | rfl | h
        · have := (@hB (a, b) (Set.mem_iUnion.2 ⟨⟨(j, i), h⟩, ha.2, hb.2, by dsimp; omega⟩)).1; omega
        · simp; omega
        · have := (@hB (b, a) (Set.mem_iUnion.2 ⟨⟨(i, j), h⟩, hb.2, ha.2, by dsimp; omega⟩)).1; omega)
    simp at hc; omega
  have h2 : (A ∩ Set.Iio N).ncard ≤ B + 1 + A'.card := by
    have hss : A ∩ Set.Iio N ⊆ ↑(range (B + 1) ∪ A') := fun a ⟨ha, h⟩ => by
      simp [A', ha] at h ⊢; omega
    grw [Set.ncard_le_ncard hss, Set.ncard_coe_finset, card_union_le, card_range]
  nlinarith
