import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3
-- Credit: @futurum-dev

/-! Keep the majority sign class (at least half of T0), then peel: while some triple has a first or a
third coordinate of degree below theta = (rho / 8) |S|, delete all triples with that coordinate. Each
deletion loses fewer than theta triples and kills one of the 2 |S| (side, vertex) pairs for good, so
at most (rho / 4) |S|^2 triples are lost. -/

theorem peel_two_sides_aux {α β : Type} [Fintype β] [DecidableEq β] (h : α → Bool → β) (θ : ℝ)
    (hθ : 0 ≤ θ) : ∀ n : ℕ, ∀ T : Finset α,
    ((Finset.univ : Finset (Bool × β)).filter
      (fun v => 0 < (T.filter (fun e => h e v.1 = v.2)).card)).card ≤ n →
    ∃ T' ⊆ T, (T.card : ℝ) - θ * n ≤ T'.card ∧
      ∀ e ∈ T', ∀ b : Bool, θ ≤ ((T'.filter (fun e' => h e' b = h e b)).card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT
    refine ⟨T, subset_rfl, by simp, fun e he b => ?_⟩
    have hmem : (b, h e b) ∈ (Finset.univ : Finset (Bool × β)).filter
        (fun v => 0 < (T.filter (fun e => h e v.1 = v.2)).card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hT)] at hmem
    simp at hmem
  | succ n ih =>
    intro T hT
    by_cases hgood : ∀ e ∈ T, ∀ b : Bool,
        θ ≤ ((T.filter (fun e' => h e' b = h e b)).card : ℝ)
    · refine ⟨T, subset_rfl, ?_, hgood⟩
      have : 0 ≤ θ * ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    · push_neg at hgood
      obtain ⟨e, he, b, hlt⟩ := hgood
      have hvmem : (b, h e b) ∈ (Finset.univ : Finset (Bool × β)).filter
          (fun v => 0 < (T.filter (fun e' => h e' v.1 = v.2)).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩
      have hss : (Finset.univ : Finset (Bool × β)).filter
            (fun v => 0 < ((T.filter (fun e' => ¬ h e' b = h e b)).filter
              (fun e' => h e' v.1 = v.2)).card)
          ⊆ ((Finset.univ : Finset (Bool × β)).filter
            (fun v => 0 < (T.filter (fun e' => h e' v.1 = v.2)).card)).erase (b, h e b) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hv.2
        rw [Finset.mem_filter, Finset.mem_filter] at he'
        refine Finset.mem_erase.mpr ⟨fun hv' => he'.1.2 ?_, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he'.1.1, he'.2⟩⟩⟩⟩
        subst hv'
        exact he'.2
      have hcnt : ((Finset.univ : Finset (Bool × β)).filter
          (fun v => 0 < ((T.filter (fun e' => ¬ h e' b = h e b)).filter
            (fun e' => h e' v.1 = v.2)).card)).card ≤ n := by
        have h1 := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem hvmem] at h1
        omega
      obtain ⟨T', hT', hcard, hg⟩ := ih _ hcnt
      refine ⟨T', hT'.trans (Finset.filter_subset _ _), ?_, hg⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun e' => h e' b = h e b)
      have hsplitR : ((T.filter (fun e' => h e' b = h e b)).card : ℝ)
          + ((T.filter (fun e' => ¬ h e' b = h e b)).card : ℝ) = T.card := by
        exact_mod_cast hsplit
      push_cast
      linarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3.H1 := by
  classical
  intro S T₀ a ρ₀ hρ hT
  have hsplit := Finset.card_filter_add_card_filter_not (s := T₀) (fun e => 0 < (a e : ℝ))
  have hsplitR : ((T₀.filter (fun e => 0 < (a e : ℝ))).card : ℝ)
      + ((T₀.filter (fun e => ¬ 0 < (a e : ℝ))).card : ℝ) = T₀.card := by
    exact_mod_cast hsplit
  have hθ : 0 ≤ ρ₀ / 8 * (S.card : ℝ) := by positivity
  have hloss : ρ₀ / 8 * (S.card : ℝ) * ((2 * S.card : ℕ) : ℝ) = ρ₀ / 4 * (S.card : ℝ) ^ 2 := by
    push_cast
    ring
  have huniv : ∀ T : Finset (S × S × S), ((Finset.univ : Finset (Bool × S)).filter
      (fun v => 0 < (T.filter (fun e => (bif v.1 then e.1 else e.2.2) = v.2)).card)).card
        ≤ 2 * S.card := by
    intro T
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  by_cases hmaj : ρ₀ / 2 * (S.card : ℝ) ^ 2 ≤ ((T₀.filter (fun e => 0 < (a e : ℝ))).card : ℝ)
  · obtain ⟨T', hT', hcard, hg⟩ := peel_two_sides_aux
      (fun (e : S × S × S) (b : Bool) => bif b then e.1 else e.2.2) _ hθ _ _
      (huniv (T₀.filter (fun e => 0 < (a e : ℝ))))
    refine ⟨T', hT'.trans (Finset.filter_subset _ _), by rw [hloss] at hcard; linarith,
      Or.inl (fun e he => (Finset.mem_filter.mp (hT' he)).2), fun e he => ⟨?_, ?_⟩⟩
    · exact hg e he true
    · exact hg e he false
  · obtain ⟨T', hT', hcard, hg⟩ := peel_two_sides_aux
      (fun (e : S × S × S) (b : Bool) => bif b then e.1 else e.2.2) _ hθ _ _
      (huniv (T₀.filter (fun e => ¬ 0 < (a e : ℝ))))
    refine ⟨T', hT'.trans (Finset.filter_subset _ _), by rw [hloss] at hcard; linarith,
      Or.inr (fun e he => lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp (hT' he)).2)
        (Units.ne_zero _)), fun e he => ⟨?_, ?_⟩⟩
    · exact hg e he true
    · exact hg e he false
