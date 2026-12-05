import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2
-- Credit: @cristian-frunze
-- H2 := ∀ ρ : ℝ, 0 < ρ → ∀ n : ℕ, ∀ S : Finset ℝ², S.card ≤ n →     ∀ T : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T.card : ℝ) →       ∃ T2 ⊆ T, (ρ / 2) * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) ∧         (∀ t ∈ T2,           (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.1 = t.1)).card : ℝ) ∧           (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧           (ρ / 6) * (n : ℝ) ≤ ((T2.filter (fun u => u.2.2 = t.2.2)).card : ℝ))

-- Potential-function proof: take the subfamily U of T maximizing
-- |U| - (ρ n / 6) (|π₁ U| + |π₂ U| + |π₃ U|). Its potential is at least that of T, which is at least
-- ρ n² / 2, and dropping any fiber with fewer than ρ n / 6 members would raise it.

namespace D3R15

open Finset

/-- In a subfamily `U` that maximizes `|V| - c * (|f V| + |g V| + |h V|)` over its subfamilies,
every fiber of `f` has at least `c` members: dropping a smaller fiber would raise the potential. -/
lemma fiber_ge {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (U : Finset α) (f : α → β) (g : α → γ) (h : α → δ) (c : ℝ) (hc : 0 ≤ c)
    (hmax : ∀ V ⊆ U, (V.card : ℝ) - c * ((V.image f).card + (V.image g).card + (V.image h).card) ≤
      (U.card : ℝ) - c * ((U.image f).card + (U.image g).card + (U.image h).card))
    (t : α) (ht : t ∈ U) : c ≤ ((U.filter (fun u => f u = f t)).card : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hVU : U.filter (fun u => ¬ f u = f t) ⊆ U := filter_subset _ _
  have hsplit := card_filter_add_card_filter_not (s := U) (fun u => f u = f t)
  have hf : ((U.filter (fun u => ¬ f u = f t)).image f).card < (U.image f).card := by
    apply card_lt_card
    rw [ssubset_iff_of_subset (image_subset_image hVU)]
    refine ⟨f t, mem_image_of_mem f ht, ?_⟩
    simp only [mem_image, mem_filter, not_exists, not_and]
    intro x hx hfx
    exact hx.2 hfx
  have hg := card_le_card (image_subset_image (f := g) hVU)
  have hh := card_le_card (image_subset_image (f := h) hVU)
  have key := hmax _ hVU
  have hsplit' : ((U.filter (fun u => f u = f t)).card : ℝ) +
      ((U.filter (fun u => ¬ f u = f t)).card : ℝ) = U.card := by exact_mod_cast hsplit
  have hf' : (((U.filter (fun u => ¬ f u = f t)).image f).card : ℝ) + 1 ≤ (U.image f).card := by
    exact_mod_cast hf
  have hg' : (((U.filter (fun u => ¬ f u = f t)).image g).card : ℝ) ≤ (U.image g).card := by
    exact_mod_cast hg
  have hh' : (((U.filter (fun u => ¬ f u = f t)).image h).card : ℝ) ≤ (U.image h).card := by
    exact_mod_cast hh
  have hmul : c * ((((U.filter (fun u => ¬ f u = f t)).image f).card : ℝ) +
      ((U.filter (fun u => ¬ f u = f t)).image g).card +
      ((U.filter (fun u => ¬ f u = f t)).image h).card) ≤
      c * (((U.image f).card : ℝ) - 1 + (U.image g).card + (U.image h).card) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  nlinarith

theorem peel : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro ρ hρ n S hS T hT
  have hc : 0 ≤ ρ / 6 * (n : ℝ) := by positivity
  let Φ : Finset (S × S × S) → ℝ := fun U => (U.card : ℝ) - ρ / 6 * (n : ℝ) *
    (((U.image (fun u => u.1)).card : ℝ) + (U.image (fun u => u.2.1)).card +
      (U.image (fun u => u.2.2)).card)
  obtain ⟨U, hUT, hUmax⟩ := T.powerset.exists_max_image Φ ⟨∅, empty_mem_powerset T⟩
  rw [mem_powerset] at hUT
  have hsub : ∀ V ⊆ U, Φ V ≤ Φ U := fun V hV => hUmax V (mem_powerset.mpr (hV.trans hUT))
  have himg : ∀ (V : Finset (S × S × S)) (q : (S × S × S) → S), ((V.image q).card : ℝ) ≤ n := by
    intro V q
    have h1 : (V.image q).card ≤ Fintype.card S := card_le_univ _
    rw [Fintype.card_coe] at h1
    exact_mod_cast h1.trans hS
  have hΦT : ρ / 2 * (n : ℝ) ^ 2 ≤ Φ T := by
    have h1 := himg T (fun u => u.1)
    have h2 := himg T (fun u => u.2.1)
    have h3 := himg T (fun u => u.2.2)
    have hm : ρ / 6 * (n : ℝ) * (((T.image (fun u => u.1)).card : ℝ) + (T.image (fun u => u.2.1)).card +
        (T.image (fun u => u.2.2)).card) ≤ ρ / 6 * (n : ℝ) * (3 * n) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    show ρ / 2 * (n : ℝ) ^ 2 ≤ (T.card : ℝ) - _
    nlinarith
  have hΦU : Φ U ≤ U.card := by
    have : 0 ≤ ρ / 6 * (n : ℝ) * (((U.image (fun u => u.1)).card : ℝ) + (U.image (fun u => u.2.1)).card +
        (U.image (fun u => u.2.2)).card) := by positivity
    show (U.card : ℝ) - _ ≤ _
    linarith
  refine ⟨U, hUT, by linarith [hUmax T (mem_powerset_self T)], fun t ht => ⟨?_, ?_, ?_⟩⟩
  · have := fiber_ge U (fun u => u.1) (fun u => u.2.1) (fun u => u.2.2) _ hc hsub t ht
    convert this using 3
  · have := fiber_ge U (fun u => u.2.1) (fun u => u.1) (fun u => u.2.2) _ hc
      (fun V hV => by have := hsub V hV; simp only [Φ] at this; linarith) t ht
    convert this using 3
  · have := fiber_ge U (fun u => u.2.2) (fun u => u.1) (fun u => u.2.1) _ hc
      (fun V hV => by have := hsub V hV; simp only [Φ] at this; linarith) t ht
    convert this using 3

end D3R15

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2.H2 := D3R15.peel
