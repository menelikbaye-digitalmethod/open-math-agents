import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2
-- Credit: @Oceanswave

/-!
Iteratively delete any vertex `v ∈ Q' i` incident to fewer than `(η / 8) * |P|` surviving lines,
and remove those incident lines from `D'`. Each deletion reduces `k = ∑ i, |Q' i| ≤ 4 |P|` by `1`
while removing fewer than `(η / 8) * |P|` lines, maintaining `(η / 2) * |P|² + k * (η / 8) * |P| ≤ |D'|`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2.H1 := by
  classical
  intro η hη P Q D hQP _hord hD hinc
  have hηP : (0 : ℝ) ≤ (η / 8) * (P.card : ℝ) := by positivity
  have hrec : ∀ k : ℕ, ∀ (Q' : Fin 4 → Finset (ℝ × ℝ)) (D' : Finset (ℝ × ℝ)),
      (∀ i, Q' i ⊆ Q i) → D' ⊆ D →
      (∀ l ∈ D', ∀ i : Fin 4, ∃ v ∈ Q' i, v.2 = l.1 * v.1 + l.2) →
      ∑ i : Fin 4, (Q' i).card = k →
      (η / 2) * (P.card : ℝ) ^ 2 + (k : ℝ) * ((η / 8) * (P.card : ℝ)) ≤ (D'.card : ℝ) →
      ∃ (Q'' : Fin 4 → Finset (ℝ × ℝ)) (D'' : Finset (ℝ × ℝ)),
        (∀ i, Q'' i ⊆ Q i) ∧ D'' ⊆ D ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (D''.card : ℝ) ∧
        (∀ l ∈ D'', ∀ i : Fin 4, ∃ v ∈ Q'' i, v.2 = l.1 * v.1 + l.2) ∧
        (∀ i : Fin 4, ∀ v ∈ Q'' i,
          (η / 8) * (P.card : ℝ) ≤ ((D''.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)) := by
    intro k
    refine Nat.strong_induction_on k fun k ih => ?_
    intro Q' D' hQ' hD' hinc' hk hinv
    by_cases hgood : ∀ i : Fin 4, ∀ v ∈ Q' i,
        (η / 8) * (P.card : ℝ) ≤ ((D'.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact ⟨Q', D', hQ', hD', by nlinarith, hinc', hgood⟩
    · have hbad : ∃ i : Fin 4, ∃ v ∈ Q' i,
          ((D'.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ) < (η / 8) * (P.card : ℝ) := by
        by_contra hnone
        apply hgood
        intro i v hv
        exact le_of_not_gt fun hlt => hnone ⟨i, v, hv, hlt⟩
      obtain ⟨i₀, v₀, hv₀, hlt⟩ := hbad
      let Q'' : Fin 4 → Finset (ℝ × ℝ) := fun i => if i = i₀ then (Q' i).erase v₀ else Q' i
      let D'' : Finset (ℝ × ℝ) := D'.filter (fun l => ¬ v₀.2 = l.1 * v₀.1 + l.2)
      have hQ'' : ∀ i, Q'' i ⊆ Q i := fun i => by
        dsimp only [Q'']
        split_ifs
        · exact (Finset.erase_subset v₀ (Q' i)).trans (hQ' i)
        · exact hQ' i
      have hinc'' : ∀ l ∈ D'', ∀ i : Fin 4, ∃ v ∈ Q'' i, v.2 = l.1 * v.1 + l.2 := by
        intro l hl i
        obtain ⟨hlD, hnot⟩ := Finset.mem_filter.mp hl
        obtain ⟨v, hv, hveq⟩ := hinc' l hlD i
        dsimp only [Q'']
        split_ifs
        · refine ⟨v, Finset.mem_erase.mpr ⟨?_, hv⟩, hveq⟩
          intro heq
          rw [heq] at hveq
          exact hnot hveq
        · exact ⟨v, hv, hveq⟩
      have hsum'' :
          (Q'' i₀).card + ∑ i ∈ Finset.univ.erase i₀, (Q'' i).card = ∑ i : Fin 4, (Q'' i).card :=
        Finset.add_sum_erase Finset.univ (fun i => (Q'' i).card) (Finset.mem_univ i₀)
      have hsum' :
          (Q' i₀).card + ∑ i ∈ Finset.univ.erase i₀, (Q' i).card = ∑ i : Fin 4, (Q' i).card :=
        Finset.add_sum_erase Finset.univ (fun i => (Q' i).card) (Finset.mem_univ i₀)
      have herase_eq :
          ∑ i ∈ Finset.univ.erase i₀, (Q'' i).card = ∑ i ∈ Finset.univ.erase i₀, (Q' i).card :=
        Finset.sum_congr rfl fun i hi => by
          dsimp only [Q'']
          rw [if_neg (Finset.mem_erase.mp hi).1]
      have hi0_card : (Q'' i₀).card + 1 = (Q' i₀).card := by
        have hpos : 1 ≤ (Q' i₀).card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
        have hq : (Q'' i₀).card = (Q' i₀).card - 1 := by
          dsimp only [Q'']
          rw [if_pos rfl, Finset.card_erase_of_mem hv₀]
        omega
      have hk' : (∑ i : Fin 4, (Q'' i).card) + 1 = k := by omega
      have hcard : (D'.filter (fun l => v₀.2 = l.1 * v₀.1 + l.2)).card + D''.card = D'.card :=
        Finset.card_filter_add_card_filter_not (s := D') (fun l => v₀.2 = l.1 * v₀.1 + l.2)
      have hcardR :
          ((D'.filter (fun l => v₀.2 = l.1 * v₀.1 + l.2)).card : ℝ) + (D''.card : ℝ) =
            (D'.card : ℝ) := by
        exact_mod_cast hcard
      have hk'R : ((∑ i : Fin 4, (Q'' i).card : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk'
      exact ih (∑ i : Fin 4, (Q'' i).card) (by omega) Q'' D'' hQ''
        ((Finset.filter_subset _ D').trans hD') hinc'' rfl (by nlinarith)
  have hk0 : ∑ i : Fin 4, (Q i).card ≤ 4 * P.card := by
    calc ∑ i : Fin 4, (Q i).card
        ≤ ∑ _i : Fin 4, P.card := Finset.sum_le_sum fun i _ => Finset.card_le_card (hQP i)
      _ = 4 * P.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hk0R : ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) ≤ 4 * (P.card : ℝ) := by exact_mod_cast hk0
  exact hrec _ Q D (fun i => Finset.Subset.refl (Q i)) (Finset.Subset.refl D) hinc rfl
    (by nlinarith)
