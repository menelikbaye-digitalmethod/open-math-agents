import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R11.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R11.H2.R3

/-! Two-sided pruning by degree. A point `p` meets an edge `e` when `p ∈ V e`; an anchor `a` meets `e` when
`a ∈ W p` for some `p ∈ V e`. With `K = 4 s (C + 1)`, delete the edges through a point that meets fewer than
`n / K` remaining edges, or through an anchor that meets fewer than `n |B| / K` remaining edges (and at least
one). Each point and each anchor is used at most once, so fewer than
`|P| n / K + |B| n |B| / K ≤ n ^ 2 / (4 s)` edges are deleted, and `|E| ≥ n ^ 2 / (2 s)`. `Q` and `A` are the
points and anchors still on an edge. -/

namespace OMA.W9E101CoreW

/-- Pruning with a threshold `d p` for each point: the edges through a point of low degree are deleted, each
point once, so fewer than `∑ p ∈ S, d p` edges are deleted. -/
theorem pruneW {α β : Type} (inc : α → β → Prop) (d : α → ℝ) (hd : ∀ p, 0 ≤ d p) :
    ∀ (n : ℕ) (S : Finset α), S.card ≤ n → ∀ A : Finset β,
      ∃ C ⊆ A, (A.card : ℝ) - ∑ p ∈ S, d p ≤ (C.card : ℝ) ∧
        ∀ p ∈ S, ∀ F : Finset β, (∀ L, L ∈ F ↔ L ∈ C ∧ inc p L) → 0 < F.card →
          d p ≤ (F.card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS A
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
    · rw [hS0]
      simp
    · intro p hp
      rw [hS0] at hp
      simp at hp
  | succ n ih =>
    intro S hS A
    by_cases hbad : ∃ p ∈ S, 0 < (A.filter (fun L => inc p L)).card ∧
        ((A.filter (fun L => inc p L)).card : ℝ) < d p
    · obtain ⟨p, hpS, _, hlt⟩ := hbad
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      have hcardS : (S.erase p).card ≤ n := by
        rw [Finset.card_erase_of_mem hpS]
        omega
      obtain ⟨C, hCA, hCcard, hCdeg⟩ :=
        ih (S.erase p) hcardS (A.filter (fun L => ¬ inc p L))
      refine ⟨C, hCA.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · have hsplit : (A.filter (fun L => inc p L)).card
            + (A.filter (fun L => ¬ inc p L)).card = A.card := by
          first
            | exact Finset.card_filter_add_card_filter_not _
            | exact Finset.filter_card_add_filter_neg_card_eq_card _
        have hsplitR : ((A.filter (fun L => inc p L)).card : ℝ)
            + ((A.filter (fun L => ¬ inc p L)).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hsum : d p + ∑ x ∈ S.erase p, d x = ∑ x ∈ S, d x := Finset.add_sum_erase S d hpS
        linarith
      · intro q hqS F hF hq
        by_cases hqp : q = p
        · exfalso
          obtain ⟨L, hL⟩ := Finset.card_pos.mp hq
          have hL' := (hF L).mp hL
          rw [hqp] at hL'
          exact (Finset.mem_filter.mp (hCA hL'.1)).2 hL'.2
        · exact hCdeg q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) F hF hq
    · refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
      · have h0 : 0 ≤ ∑ p ∈ S, d p := Finset.sum_nonneg (fun p _ => hd p)
        linarith
      · intro p hp F hF hpos
        have hFe : F = A.filter (fun L => inc p L) := by
          ext L
          rw [hF L, Finset.mem_filter]
        rw [hFe] at hpos ⊢
        by_contra hlt
        exact hbad ⟨p, hp, hpos, not_le.mp hlt⟩

end OMA.W9E101CoreW

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3.H1 := by
  intro α β γ _ _ _ P B E V W n s C hPn hB hV hW hE
  classical
  rcases Nat.eq_zero_or_pos s with hs | hs
  · -- `s = 0` forces `n = 0`
    have hn : n = 0 := by
      by_contra h
      have h2 : 0 < n ^ 2 := pow_pos (Nat.pos_of_ne_zero h) 2
      rw [hs] at hE
      have h3 : 2 * 0 * E.card = 0 := by simp
      rw [h3] at hE
      exact absurd hE (Nat.not_le.mpr h2)
    subst hn
    exact ⟨P, B, E, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, hV, hW,
      by simp, fun _ _ => Nat.zero_le _, fun _ _ => by simp⟩
  · have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hK : (0 : ℝ) < 4 * (s : ℝ) * ((C : ℝ) + 1) := by positivity
    obtain ⟨S, hS⟩ : ∃ S : Finset (α ⊕ β), S = P.image Sum.inl ∪ B.image Sum.inr := ⟨_, rfl⟩
    obtain ⟨F, hFE, hFcard, hFdeg⟩ := OMA.W9E101CoreW.pruneW
      (fun (x : α ⊕ β) (e : γ) =>
        Sum.elim (fun p => p ∈ V e) (fun a => ∃ p ∈ V e, a ∈ W p) x)
      (Sum.elim (fun _ => (n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)))
        (fun _ => (n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))))
      (by
        intro x
        cases x with
        | inl p => exact div_nonneg (Nat.cast_nonneg _) hK.le
        | inr a => exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hK.le)
      S.card S le_rfl E
    -- the deleted mass
    have hdisj : Disjoint (P.image (Sum.inl : α → α ⊕ β)) (B.image (Sum.inr : β → α ⊕ β)) := by
      apply Finset.disjoint_left.mpr
      intro x h1 h2
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a, _, h⟩ := Finset.mem_image.mp h2
      exact Sum.inr_ne_inl h
    have hsum : ∑ x ∈ S, Sum.elim (fun _ : α => (n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)))
        (fun _ : β => (n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))) x
        = (P.card : ℝ) * ((n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)))
          + (B.card : ℝ) * ((n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))) := by
      rw [hS, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h => Sum.inl_injective h),
        Finset.sum_image (fun x _ y _ h => Sum.inr_injective h)]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum] at hFcard
    have hPnR : (P.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hPn
    have hBR : (B.card : ℝ) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hB
    have hER : (n : ℝ) ^ 2 ≤ 2 * (s : ℝ) * (E.card : ℝ) := by exact_mod_cast hE
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
    have hmass : ((P.card : ℝ) * ((n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)))
          + (B.card : ℝ) * ((n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))))
          * (4 * (s : ℝ) * ((C : ℝ) + 1))
        = (P.card : ℝ) * (n : ℝ) + (n : ℝ) * (B.card : ℝ) ^ 2 := by
      field_simp
    have hFbig : (n : ℝ) ^ 2 ≤ 4 * (s : ℝ) * (F.card : ℝ) := by
      have h1 : (P.card : ℝ) * (n : ℝ) + (n : ℝ) * (B.card : ℝ) ^ 2
          ≤ (n : ℝ) ^ 2 * ((C : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hPnR hn0, mul_le_mul_of_nonneg_left hBR hn0]
      have h2 : ((E.card : ℝ) - (F.card : ℝ)) * (4 * (s : ℝ) * ((C : ℝ) + 1))
          ≤ (n : ℝ) ^ 2 * ((C : ℝ) + 1) := by
        have h3 : (E.card : ℝ) - (F.card : ℝ)
            ≤ (P.card : ℝ) * ((n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)))
              + (B.card : ℝ) * ((n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))) := by
          linarith
        calc ((E.card : ℝ) - (F.card : ℝ)) * (4 * (s : ℝ) * ((C : ℝ) + 1))
            ≤ ((P.card : ℝ) * ((n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)))
              + (B.card : ℝ) * ((n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))))
              * (4 * (s : ℝ) * ((C : ℝ) + 1)) := mul_le_mul_of_nonneg_right h3 hK.le
          _ = (P.card : ℝ) * (n : ℝ) + (n : ℝ) * (B.card : ℝ) ^ 2 := hmass
          _ ≤ (n : ℝ) ^ 2 * ((C : ℝ) + 1) := h1
      have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
      have h4 : (n : ℝ) ^ 2 * ((C : ℝ) + 1) ≤ 4 * (s : ℝ) * (F.card : ℝ) * ((C : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_right hER hC1.le]
      exact le_of_mul_le_mul_right h4 hC1
    have hmemP : ∀ p ∈ P, (Sum.inl p : α ⊕ β) ∈ S := by
      intro p hp
      rw [hS]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
    have hmemB : ∀ a ∈ B, (Sum.inr a : α ⊕ β) ∈ S := by
      intro a ha
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    refine ⟨P.filter (fun p => ∃ e ∈ F, p ∈ V e),
      B.filter (fun a => ∃ e ∈ F, ∃ p ∈ V e, a ∈ W p), F,
      Finset.filter_subset _ _, Finset.filter_subset _ _, hFE, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he p hp
      exact Finset.mem_filter.mpr ⟨hV e (hFE he) hp, e, he, hp⟩
    · intro p hp a ha
      obtain ⟨hpP, e, he, hpe⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hW p hpP ha, e, he, p, hpe, ha⟩
    · have h5 : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * s * F.card : ℕ) : ℝ) := by
        push_cast
        exact hFbig
      exact_mod_cast h5
    · intro p hp
      obtain ⟨hpP, e, he, hpe⟩ := Finset.mem_filter.mp hp
      have hpos : 0 < (F.filter (fun e => p ∈ V e)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hpe⟩⟩
      have h6 := hFdeg (Sum.inl p) (hmemP p hpP) (F.filter (fun e => p ∈ V e))
        (fun L => Finset.mem_filter) hpos
      have h7 : (n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)) * (4 * (s : ℝ) * ((C : ℝ) + 1))
          ≤ ((F.filter (fun e => p ∈ V e)).card : ℝ) * (4 * (s : ℝ) * ((C : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right h6 hK.le
      have h8 : (n : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1)) * (4 * (s : ℝ) * ((C : ℝ) + 1))
          = (n : ℝ) := by
        field_simp
      rw [h8] at h7
      have h9 : (n : ℝ) ≤ ((4 * s * (C + 1) * (F.filter (fun e => p ∈ V e)).card : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h9
    · intro a ha
      obtain ⟨haB, e, he, p, hpe, hap⟩ := Finset.mem_filter.mp ha
      have hpos : 0 < (F.filter (fun e => ∃ p ∈ V e, a ∈ W p)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, p, hpe, hap⟩⟩
      have h6 := hFdeg (Sum.inr a) (hmemB a haB)
        (F.filter (fun e => ∃ p ∈ V e, a ∈ W p)) (fun L => Finset.mem_filter) hpos
      have h7 : (n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))
            * (4 * (s : ℝ) * ((C : ℝ) + 1))
          ≤ ((F.filter (fun e => ∃ p ∈ V e, a ∈ W p)).card : ℝ)
            * (4 * (s : ℝ) * ((C : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right h6 hK.le
      have h8 : (n : ℝ) * (B.card : ℝ) / (4 * (s : ℝ) * ((C : ℝ) + 1))
            * (4 * (s : ℝ) * ((C : ℝ) + 1)) = (n : ℝ) * (B.card : ℝ) := by
        field_simp
      rw [h8] at h7
      have h9 : ((n * B.card : ℕ) : ℝ)
          ≤ ((4 * s * (C + 1) * (F.filter (fun e => ∃ p ∈ V e, a ∈ W p)).card : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h9
