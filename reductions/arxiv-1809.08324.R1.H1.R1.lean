import OMAReductions.R_arxiv_1809_08324_R1

/- The alpha >= 1/3 region projects to Caccetta-Haggkvist at girth three.
   A vertex in A reaches the full out-neighborhood of any of its B-neighbors
   in two steps. The lower-alpha region retains the asymmetric bipartite
   degree information. -/
namespace OMA.R_arxiv_1809_08324_R1_H1_R1

open Finset

private theorem short_walk (V : Type)
    (R : V → V → Prop) [DecidableRel R]
    (triangle : (∀ a b, R a b → ¬ R b a) → ∃ a b c : V, R a b ∧ R b c ∧ R c a) :
    ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ ∃ a : ℕ → V, a j = a 0 ∧ ∀ i < j, R (a i) (a (i + 1)) := by
  by_cases hloop : ∃ a, R a a
  · obtain ⟨a, ha⟩ := hloop
    exact ⟨1, by decide, by decide, fun _ => a, rfl, fun _ _ => ha⟩
  by_cases hd : ∃ a b, R a b ∧ R b a
  · obtain ⟨a, b, hab, hba⟩ := hd
    let walk := fun i : ℕ => if i = 1 then b else a
    refine ⟨2, by decide, by decide, walk, rfl, ?_⟩
    intro i hi
    interval_cases i <;> simpa [walk]
  have horiented (a b : V) (hab : R a b) (hba : R b a) : False :=
    hd ⟨a, b, hab, hba⟩
  obtain ⟨a, b, c, hab, hbc, hca⟩ := triangle horiented
  let walk := fun i : ℕ => if i = 1 then b else if i = 2 then c else a
  refine ⟨3, by decide, by decide, walk, rfl, ?_⟩
  intro i hi
  interval_cases i <;> simpa [walk]

/-- The directed triangle case of Caccetta-Haggkvist for oriented graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (R : V → V → Prop) [DecidableRel R],
    (∀ a b, R a b → ¬ R b a) →
    (∀ a, (Fintype.card V : ℝ) / 3 ≤ (univ.filter (R a)).card) →
    ∃ a b c : V, R a b ∧ R b c ∧ R c a

/-- The low-alpha segment of the bipartite conjecture. -/
def H2 : Prop :=
  ∀ α β : ℝ, 0 < α → α < 1 / 3 → 0 < β → 1 < 3 * α + β → 2 * α + β ≤ 1 →
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (r : A → B → Prop) (s : B → A → Prop) [∀ a, DecidablePred (r a)]
      [∀ b, DecidablePred (s b)],
      (∀ a, β * Fintype.card B ≤ (univ.filter (r a)).card) →
      (∀ b, α * Fintype.card A ≤ (univ.filter (s b)).card) →
      ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1))

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R1.H1 := by
  intro hCH hLow α β hα hβ h3 h2 A B _ _ _ _ r s _ _ hr hs
  by_cases h : α < 1 / 3
  · exact hLow α β hα h hβ h3 h2 A B r s hr hs
  · classical
    have hHigh : (1 : ℝ) / 3 ≤ α := le_of_not_gt h
    let R (a a' : A) : Prop := ∃ b, r a b ∧ s b a'
    have hb : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
    have deg (a : A) : (Fintype.card A : ℝ) / 3 ≤ (univ.filter (R a)).card := by
      have hn : (0 : ℝ) < (univ.filter (r a)).card := (mul_pos hβ hb).trans_le (hr a)
      have hn' : 0 < (univ.filter (r a)).card := by exact_mod_cast hn
      obtain ⟨b, hb⟩ := card_pos.mp hn'
      have hrab := (mem_filter.mp hb).2
      have hsub : univ.filter (s b) ⊆ univ.filter (R a) := by
        intro a' ha'
        exact mem_filter.mpr ⟨mem_univ _, b, hrab, (mem_filter.mp ha').2⟩
      calc
        _ = (1 / 3 : ℝ) * Fintype.card A := by ring
        _ ≤ α * Fintype.card A := mul_le_mul_of_nonneg_right hHigh (by positivity)
        _ ≤ (univ.filter (s b)).card := hs b
        _ ≤ _ := by exact_mod_cast card_le_card hsub
    obtain ⟨j, hj1, hj3, a, ha, steps⟩ := short_walk A R (fun horiented => hCH A R horiented deg)
    let b (i : ℕ) : B := if hi : i < j then (steps i hi).choose else Classical.choice inferInstance
    refine ⟨j, hj1, hj3, a, b, ha, ?_⟩
    intro i hi
    simpa only [b, dif_pos hi] using (steps i hi).choose_spec

end OMA.R_arxiv_1809_08324_R1_H1_R1
