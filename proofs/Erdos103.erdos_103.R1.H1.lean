import OMAReductions.R_Erdos103_erdos_103_R1

-- Credit: @Oceanswave
/-! Congruence reflexivity, `ℕ∞`-supremum, and `OrderTopology` bridge (`Erdos103.erdos_103.R1.H1`). -/

open Filter EuclideanGeometry
open scoped Topology Classical

private lemma congruent_refl (A : Finset ℝ²) : Erdos103.Congruent A A :=
  ⟨IsometryEquiv.refl ℝ², Set.image_id _⟩

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R1.H1 := by
  intro h2
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha.ne
  obtain ⟨N, hN⟩ := h2 (m + 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨A, hmin, hinc⟩ := hN n hn
  have hA_inj : Function.Injective A := by
    intro i j hij
    by_contra hne
    exact hinc i j hne (hij ▸ congruent_refl (A i))
  let S : Finset (Finset ℝ²) := Finset.univ.image A
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin]
  have hS_prop : (∀ X ∈ S, Erdos103.IsMinimiser n X) ∧
      ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → ¬ Erdos103.Congruent X Y := by
    refine ⟨?_, ?_⟩
    · intro X hX
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
      exact hmin i
    · intro X hX Y hY hXY
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
      have hij : i ≠ j := fun h => hXY (congrArg A h)
      exact hinc i j hij
  have hle : (S.card : ℕ∞) ≤ Erdos103.h n := by
    unfold Erdos103.h
    exact le_iSup₂ (f := fun (T : Finset (Finset ℝ²))
      (_ : (∀ X ∈ T, Erdos103.IsMinimiser n X) ∧
           ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → ¬ Erdos103.Congruent X Y) => (T.card : ℕ∞)) S hS_prop
  rw [hS_card] at hle
  have hlt : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
  exact hlt.trans_le hle
