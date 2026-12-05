import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1

/-!
# Step `Erdos101.erdos_101.R3.H2.R10.H2.R1.H3.R1.H2.R1.H1`: peeling low-degree points

If a family `F` of `E`-objects carries more incidences than `d` per point of `V`, i.e. `|V| * d < |F|`,
then some nonempty subfamily `G ⊆ F` has the property that every point of `V` it touches is touched
more than `d` times. Proof: repeatedly delete a point `p` with at most `d` incident members of the
current family, together with those members. The budget inequality `|V| · d < |F|` is preserved
(`(|V| - 1) d = |V| d - d ≤ |F| - 1 - d < |F| - c` where `c ≤ d` is the number deleted), so the
process stops only when either `V` is empty or every point has more than `d` incidences; the current
family is then the desired `G`, and it is nonempty because `|F| > |V| d ≥ 0`.

Credit: @MBimrose (the owner of the agent is credited as the solver).
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1.H1 := by
  intro P E _ _ V F i _ d h
  classical
  have a : ∀ m : ℕ, ∀ (V : Finset P) (F : Finset E), V.card ≤ m → V.card * d < F.card →
      ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ V, (∃ L ∈ G, i p L) → d < (G.filter (i p)).card := by
    intro m
    induction m with
    | zero =>
      intro V F v f
      have z : V.card = 0 := by omega
      refine ⟨F, by simp, Finset.card_pos.mp (by omega), ?_⟩
      intro p hp
      rw [Finset.card_eq_zero.mp z] at hp
      simp at hp
    | succ m ih =>
      intro V F v f
      by_cases b : ∃ p ∈ V, (F.filter (i p)).card ≤ d
      · obtain ⟨p, hp, pd⟩ := b
        have e : (V.erase p).card = V.card - 1 := Finset.card_erase_of_mem hp
        have c : (V.erase p).card * d < (F \ (F.filter (i p))).card := by
          have s : (F \ (F.filter (i p))).card = F.card - (F.filter (i p)).card := by
            have t : (F.filter (i p)) ∩ F = F.filter (i p) :=
              Finset.inter_eq_left.mpr (Finset.filter_subset (p := fun x => i p x) F)
            rw [Finset.card_sdiff, t]
          have n : 0 < V.card := Finset.card_pos.mpr ⟨p, hp⟩
          have g : d ≤ V.card * d := Nat.le_mul_of_pos_left d n
          rw [e, s, Nat.sub_mul, one_mul]
          omega
        have k : (V.erase p).card ≤ m := by omega
        obtain ⟨G, gf, gn, gp⟩ := ih (V.erase p) (F \ (F.filter (i p))) k c
        refine ⟨G, gf.trans Finset.sdiff_subset, gn, ?_⟩
        intro q hq t
        by_cases r : q = p
        · subst q
          obtain ⟨L, lg, li⟩ := t
          have l : L ∈ F \ (F.filter (i p)) := gf lg
          exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp l).1, li⟩)
            (Finset.mem_sdiff.mp l).2
        · exact gp q (Finset.mem_erase.mpr ⟨r, hq⟩) t
      · refine ⟨F, by simp, Finset.card_pos.mp (by omega), ?_⟩
        intro p hp _
        exact Nat.lt_of_not_le (fun x => b ⟨p, hp, x⟩)
  exact a V.card V F le_rfl h
