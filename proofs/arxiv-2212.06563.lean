import OMAStatements.S_arxiv_2212_06563

open OMA.S_arxiv_2212_06563

private def c5Adj (i j : Fin 5) : Bool :=
  i - j == 1 || j - i == 1

private def c5 : SimpleGraph (Fin 5) where
  Adj i j := c5Adj i j = true
  symm := ⟨fun i j => by revert i j; decide⟩
  loopless := ⟨fun i => by revert i; decide⟩

private instance : DecidableRel c5.Adj := fun i j =>
  inferInstanceAs (Decidable (c5Adj i j = true))

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro hconj
  have hmad : MadLt c5 (4 * (4 : ℚ) / ((4 : ℚ) + 2)) := by
    intro S hS
    have hSpos : 0 < S.card := hS.card_pos
    rw [avgDegOn, div_lt_iff₀ (Nat.cast_pos.mpr hSpos)]
    have hnat :
        3 * ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card < 8 * S.card := by
      by_cases hle : S.card ≤ 3
      · have hsub : (S ×ˢ S).filter (fun p => c5.Adj p.1 p.2) ⊆ S.offDiag := by
          intro p hp
          rw [Finset.mem_filter, Finset.mem_product] at hp
          exact Finset.mem_offDiag.mpr ⟨hp.1.1, hp.1.2, c5.ne_of_adj hp.2⟩
        have hcard :
            ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card ≤ S.card * (S.card - 1) := by
          calc ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card
              ≤ S.offDiag.card := Finset.card_le_card hsub
            _ = S.card * S.card - S.card := Finset.offDiag_card S
            _ = S.card * (S.card - 1) := by rw [Nat.mul_sub_one]
        have hle2 : S.card * (S.card - 1) ≤ 2 * S.card := by
          have : S.card - 1 ≤ 2 := by omega
          nlinarith
        omega
      · have hsub :
            (S ×ˢ S).filter (fun p => c5.Adj p.1 p.2) ⊆
              (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 5 × Fin 5 => c5.Adj p.1 p.2) := by
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hp.2⟩
        have htot :
            ((Finset.univ ×ˢ Finset.univ).filter
              (fun p : Fin 5 × Fin 5 => c5.Adj p.1 p.2)).card = 10 := by
          decide
        have hcard : ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card ≤ 10 :=
          (Finset.card_le_card hsub).trans_eq htot
        omega
    have hq :
        ((3 * ((S ×ˢ S).filter (fun p => c5.Adj p.1 p.2)).card : ℕ) : ℚ) <
          ((8 * S.card : ℕ) : ℚ) :=
      Nat.cast_lt.mpr hnat
    push_cast at hq
    linarith
  rcases hconj (Fin 5) c5 hmad with ⟨f, hproper, hodd⟩
  obtain ⟨x, y, hxy, hfxy⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by decide : Fintype.card (Fin 4) < Fintype.card (Fin 5))
  have hcases :
      ∀ a b : Fin 5, a ≠ b →
        c5.Adj a b ∨
          ∃ z : Fin 5, c5.Adj z a ∧ c5.Adj z b ∧ ∀ u : Fin 5, c5.Adj z u → u = a ∨ u = b := by
    decide
  rcases hcases x y hxy with hadj | ⟨z, hzx, hzy, hz_only⟩
  · exact hproper x y hadj hfxy
  · obtain ⟨a, ha⟩ := hodd z ⟨x, hzx⟩
    by_cases hax : a = f x
    · have hfilter :
          Finset.univ.filter (fun u => c5.Adj z u ∧ f u = a) = {x, y} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro ⟨hzu, _⟩
          exact hz_only u hzu
        · rintro (rfl | rfl)
          · exact ⟨hzx, hax.symm⟩
          · exact ⟨hzy, (hax.trans hfxy).symm⟩
      rw [hfilter, Finset.card_pair hxy] at ha
      exact absurd ha (by decide)
    · have hfilter :
          Finset.univ.filter (fun u => c5.Adj z u ∧ f u = a) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hzu hfu
        rcases hz_only u hzu with rfl | rfl
        · exact hax hfu.symm
        · exact hax (hfxy.trans hfu).symm
      rw [hfilter, Finset.card_empty] at ha
      exact absurd ha (by decide)
