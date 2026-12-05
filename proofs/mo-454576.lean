import OMAStatements.S_mo_454576
import Mathlib

open OMA.S_mo_454576 Finset

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · refine ⟨(2 * t + 1) * t, ?_⟩
      have : 2 * t + 1 - 1 = 2 * t := by omega
      rw [this]
      ring
  exact Nat.mul_div_cancel' heven

private lemma pair_sum_eq_iff (m k₁ k₂ : ℕ) (h₁ : k₁ ≤ m) (h₂ : k₂ ≤ m)
    (heq : k₁.choose 2 + (m - k₁).choose 2 = k₂.choose 2 + (m - k₂).choose 2) :
    k₁ = k₂ ∨ k₁ + k₂ = m := by
  have h2 : 2 * (k₁.choose 2 + (m - k₁).choose 2) = 2 * (k₂.choose 2 + (m - k₂).choose 2) :=
    congrArg (2 * ·) heq
  rw [mul_add, mul_add, two_mul_choose_two, two_mul_choose_two,
    two_mul_choose_two, two_mul_choose_two] at h2
  zify [h₁, h₂] at h2
  have hfact : ((k₁ : ℤ) - k₂) * ((k₁ : ℤ) + k₂ - m) = 0 := by
    have h1z : ∀ a : ℕ, ((a - 1 : ℕ) : ℤ) * (a : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
      intro a
      cases a with
      | zero => simp
      | succ a => push_cast; ring
    have ha := h1z k₁
    have hb := h1z (m - k₁)
    have hc := h1z k₂
    have hd := h1z (m - k₂)
    push_cast [h₁, h₂] at hb hd
    nlinarith
  rcases mul_eq_zero.mp hfact with h | h <;> omega

private lemma fiber_card_le (m N c : ℕ) :
    (univ.filter (fun s : Finset (Fin m) =>
      c + s.card.choose 2 + (m - s.card).choose 2 = N)).card ≤ 2 * m.choose (m / 2) := by
  set S := univ.filter (fun s : Finset (Fin m) =>
    c + s.card.choose 2 + (m - s.card).choose 2 = N)
  by_cases hne : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    set k₀ := s₀.card
    have hk₀ : k₀ ≤ m := by
      simpa using Finset.card_le_univ s₀
    have hsub : S ⊆ (univ : Finset (Fin m)).powersetCard k₀ ∪
        (univ : Finset (Fin m)).powersetCard (m - k₀) := by
      intro s hs
      have hsm : s.card ≤ m := by simpa using Finset.card_le_univ s
      have heq₀ : c + k₀.choose 2 + (m - k₀).choose 2 = N := (mem_filter.mp hs₀).2
      have heqs : c + s.card.choose 2 + (m - s.card).choose 2 = N := (mem_filter.mp hs).2
      have hchoose : s.card.choose 2 + (m - s.card).choose 2 =
          k₀.choose 2 + (m - k₀).choose 2 := by omega
      rcases pair_sum_eq_iff m s.card k₀ hsm hk₀ hchoose with h | h
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ s, h⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨subset_univ s, by omega⟩)
    calc S.card
        ≤ ((univ : Finset (Fin m)).powersetCard k₀ ∪
            (univ : Finset (Fin m)).powersetCard (m - k₀)).card := card_le_card hsub
      _ ≤ ((univ : Finset (Fin m)).powersetCard k₀).card +
            ((univ : Finset (Fin m)).powersetCard (m - k₀)).card := card_union_le _ _
      _ = m.choose k₀ + m.choose (m - k₀) := by
            simp [card_powersetCard, Fintype.card_fin]
      _ ≤ m.choose (m / 2) + m.choose (m / 2) :=
            Nat.add_le_add (Nat.choose_le_middle k₀ m) (Nat.choose_le_middle (m - k₀) m)
      _ = 2 * m.choose (m / 2) := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

theorem OMA.solution : type_of% @OMA.S_mo_454576.main := by
  intro n L N
  unfold assignmentCount
  refine Finset.sum_le_sum fun m _ => ?_
  refine Nat.mul_le_mul_left (n.choose m) ?_
  calc ∑ w : Fin (n - m) → Fin L,
        (univ.filter (fun s : Finset (Fin m) =>
          otherPairs w + s.card.choose 2 + (m - s.card).choose 2 = N)).card
      ≤ ∑ _w : Fin (n - m) → Fin L, (2 * m.choose (m / 2)) :=
        Finset.sum_le_sum fun w _ => fiber_card_le m N (otherPairs w)
    _ = L ^ (n - m) * (2 * m.choose (m / 2)) := by
        simp [Fintype.card_fin]
