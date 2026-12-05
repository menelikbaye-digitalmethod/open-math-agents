import OMAStatements.S_oeis_a248336
open Nat List

namespace OMA.P_oeis_a248336

open OMA.S_oeis_a248336 PowerSeries

private lemma lev_nil_left (ys : List ℕ) : lev [] ys = ys.length := by
  cases ys <;> simp [lev]

private lemma lev_nil_right (xs : List ℕ) : lev xs [] = xs.length := by
  cases xs <;> simp [lev]

private lemma lev_self (xs : List ℕ) : lev xs xs = 0 := by
  induction xs with
  | nil => simp [lev]
  | cons x xs ih =>
    rw [lev]
    simp [ih]

private lemma lev_le_max_length (xs ys : List ℕ) : lev xs ys ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [lev_nil_left]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lev_nil_right]
    | cons y ys =>
      have h3 : lev (x :: xs) (y :: ys) ≤ lev xs ys + (if x = y then 0 else 1) := by
        rw [lev]; exact min_le_right _ _
      have hih := ih ys
      split_ifs at h3 <;> simp only [length_cons] <;> omega

private lemma length_le_add_lev (xs ys : List ℕ) : xs.length ≤ ys.length + lev xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    induction ys with
    | nil => simp [lev_nil_right]
    | cons y ys ihy =>
      have h1 := ih (y :: ys)
      have h2 := ihy
      have h3 := ih ys
      rw [lev]
      simp only [length_cons] at h1 h2 h3 ⊢
      split_ifs <;> omega

private lemma lev_append_le (u₁ u₂ v₁ v₂ : List ℕ) :
    lev (u₁ ++ u₂) (v₁ ++ v₂) ≤ lev u₁ v₁ + lev u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    simp only [nil_append, lev_nil_left]
    induction v₁ with
    | nil => simp
    | cons y v₁ ihv =>
      cases u₂ with
      | nil => simp [lev_nil_left]
      | cons x u₂' =>
        have h1 : lev (x :: u₂') (y :: (v₁ ++ v₂)) ≤ lev (x :: u₂') (v₁ ++ v₂) + 1 := by
          rw [lev]; exact le_trans (min_le_left _ _) (min_le_right _ _)
        simp only [cons_append, length_cons] at ihv ⊢
        omega
  | cons x u₁ ih =>
    induction v₁ with
    | nil =>
      simp only [nil_append, lev_nil_right]
      cases v₂ with
      | nil => simp [lev_nil_right]
      | cons y v₂' =>
        have h1 : lev (x :: (u₁ ++ u₂)) (y :: v₂') ≤ lev (u₁ ++ u₂) (y :: v₂') + 1 := by
          rw [lev]; exact le_trans (min_le_left _ _) (min_le_left _ _)
        have hih := ih []
        simp only [nil_append, lev_nil_right] at hih
        simp only [cons_append, length_cons]
        omega
    | cons y v₁ ihv =>
      have h1 : lev (x :: (u₁ ++ u₂)) (y :: (v₁ ++ v₂)) ≤ lev (u₁ ++ u₂) (y :: (v₁ ++ v₂)) + 1 := by
        rw [lev]; exact le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : lev (x :: (u₁ ++ u₂)) (y :: (v₁ ++ v₂)) ≤ lev (x :: (u₁ ++ u₂)) (v₁ ++ v₂) + 1 := by
        rw [lev]; exact le_trans (min_le_left _ _) (min_le_right _ _)
      have h3 : lev (x :: (u₁ ++ u₂)) (y :: (v₁ ++ v₂)) ≤
          lev (u₁ ++ u₂) (v₁ ++ v₂) + (if x = y then 0 else 1) := by
        rw [lev]; exact min_le_right _ _
      have ih1 := ih (y :: v₁)
      have ih2 := ihv
      have ih3 := ih v₁
      have hlev : lev (x :: u₁) (y :: v₁) =
          min (min (lev u₁ (y :: v₁) + 1) (lev (x :: u₁) v₁ + 1))
            (lev u₁ v₁ + if x = y then 0 else 1) := by rw [lev]
      simp only [cons_append] at ih1 ih2 ih3 ⊢
      rw [hlev]
      split_ifs at h3 ⊢ <;> omega

private lemma lev_cons_eq_le (x : ℕ) (u v : List ℕ) : lev (x :: u) (x :: v) ≤ lev u v := by
  rw [lev]
  have h := min_le_right (min (lev u (x :: v) + 1) (lev (x :: u) v + 1)) (lev u v + 0)
  simpa using h

private lemma lev_split_eq (u₁ u₂ v₁ v₂ : List ℕ) (x : ℕ) :
    lev (u₁ ++ x :: u₂) (v₁ ++ x :: v₂) ≤ lev u₁ v₁ + lev u₂ v₂ := by
  have h1 := lev_append_le u₁ (x :: u₂) v₁ (x :: v₂)
  have h2 := lev_cons_eq_le x u₂ v₂
  omega

/-- Exact lower bound on `lev (A₁ ++ B₁) (B₂ ++ A₂)` when `A₁, A₂` consist of `2`s and
`B₁, B₂` contain no `2`s. -/
private def lbVal (a₁ b₁ b₂ a₂ : ℤ) : ℤ :=
  min (max (a₁ + a₂) (max (a₁ + b₁ - b₂) (b₂ + a₂ - b₁)))
      (max (b₁ + b₂) (max (b₁ + a₁ - a₂) (a₂ + b₂ - a₁)))

private lemma lbVal_a10 (b₁ b₂ a₂ : ℤ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    lbVal 0 b₁ b₂ a₂ = max a₂ (max (b₁ - b₂) (b₂ + a₂ - b₁)) := by
  unfold lbVal; simp only [zero_add, add_zero, sub_zero]; apply min_eq_left; omega

private lemma lbVal_b20 (a₁ b₁ a₂ : ℤ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    lbVal a₁ b₁ 0 a₂ = max b₁ (max (b₁ + a₁ - a₂) (a₂ - a₁)) := by
  unfold lbVal; simp only [zero_add, add_zero, sub_zero]; apply min_eq_right; omega

private lemma lbVal_inc_a1 (a₁ b₁ b₂ a₂ : ℤ) :
    lbVal (a₁ + 1) b₁ b₂ a₂ ≤ lbVal a₁ b₁ b₂ a₂ + 1 := by
  unfold lbVal
  rcases le_total (max (a₁ + a₂) (max (a₁ + b₁ - b₂) (b₂ + a₂ - b₁)))
      (max (b₁ + b₂) (max (b₁ + a₁ - a₂) (a₂ + b₂ - a₁))) with h | h
  · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by omega)
  · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by omega)

private lemma lbVal_inc_b2 (a₁ b₁ b₂ a₂ : ℤ) :
    lbVal a₁ b₁ (b₂ + 1) a₂ ≤ lbVal a₁ b₁ b₂ a₂ + 1 := by
  unfold lbVal
  rcases le_total (max (a₁ + a₂) (max (a₁ + b₁ - b₂) (b₂ + a₂ - b₁)))
      (max (b₁ + b₂) (max (b₁ + a₁ - a₂) (a₂ + b₂ - a₁))) with h | h
  · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by omega)
  · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by omega)

private lemma lbVal_inc_a1_b2 (a₁ b₁ b₂ a₂ : ℤ) :
    lbVal (a₁ + 1) b₁ (b₂ + 1) a₂ ≤ lbVal a₁ b₁ b₂ a₂ + 1 := by
  unfold lbVal
  rcases le_total (max (a₁ + a₂) (max (a₁ + b₁ - b₂) (b₂ + a₂ - b₁)))
      (max (b₁ + b₂) (max (b₁ + a₁ - a₂) (a₂ + b₂ - a₁))) with h | h
  · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by omega)
  · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by omega)

private lemma lbVal_step_0_0_ne (b₁ a₂ d₁ d₂ d₃ : ℤ)
    (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂)
    (h1 : lbVal 0 b₁ 0 (a₂ + 1) ≤ d₁)
    (h2 : lbVal 0 (b₁ + 1) 0 a₂ ≤ d₂)
    (h3 : lbVal 0 b₁ 0 a₂ ≤ d₃) :
    lbVal 0 (b₁ + 1) 0 (a₂ + 1) ≤ min (min (d₁ + 1) (d₂ + 1)) (d₃ + 1) := by
  rw [lbVal_a10 _ _ _ (by omega) (by omega)] at h1 h2 h3 ⊢
  omega

private lemma lbVal_step_a10 (b₁ b₂ a₂ d₁ d₂ d₃ : ℤ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (ha₂ : 0 ≤ a₂)
    (h1 : lbVal 0 b₁ (b₂ + 1) a₂ ≤ d₁)
    (h2 : lbVal 0 (b₁ + 1) b₂ a₂ ≤ d₂)
    (h3 : lbVal 0 b₁ b₂ a₂ ≤ d₃) :
    lbVal 0 (b₁ + 1) (b₂ + 1) a₂ ≤ min (min (d₁ + 1) (d₂ + 1)) d₃ := by
  rw [lbVal_a10 _ _ _ (by omega) (by omega)] at h1 h2 h3 ⊢
  omega

private lemma lbVal_step_b20 (a₁ b₁ a₂ d₁ d₂ d₃ : ℤ)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂)
    (h1 : lbVal a₁ b₁ 0 (a₂ + 1) ≤ d₁)
    (h2 : lbVal (a₁ + 1) b₁ 0 a₂ ≤ d₂)
    (h3 : lbVal a₁ b₁ 0 a₂ ≤ d₃) :
    lbVal (a₁ + 1) b₁ 0 (a₂ + 1) ≤ min (min (d₁ + 1) (d₂ + 1)) d₃ := by
  rw [lbVal_b20 _ _ _ (by omega) (by omega)] at h1 h2 h3 ⊢
  omega

private lemma lbVal_step_ne (a₁ b₁ b₂ a₂ d₁ d₂ d₃ : ℤ)
    (_ha₁ : 0 ≤ a₁) (_hb₁ : 0 ≤ b₁) (_hb₂ : 0 ≤ b₂) (_ha₂ : 0 ≤ a₂)
    (h1 : lbVal a₁ b₁ (b₂ + 1) a₂ ≤ d₁)
    (h2 : lbVal (a₁ + 1) b₁ b₂ a₂ ≤ d₂)
    (h3 : lbVal a₁ b₁ b₂ a₂ ≤ d₃) :
    lbVal (a₁ + 1) b₁ (b₂ + 1) a₂ ≤ min (min (d₁ + 1) (d₂ + 1)) (d₃ + 1) := by
  refine le_min (le_min ?_ ?_) ?_
  · linarith [lbVal_inc_a1 a₁ b₁ (b₂ + 1) a₂]
  · linarith [lbVal_inc_b2 (a₁ + 1) b₁ b₂ a₂]
  · linarith [lbVal_inc_a1_b2 a₁ b₁ b₂ a₂]

private lemma lev_disjoint_lb :
    ∀ n : ℕ, ∀ A₁ B₁ B₂ A₂ : List ℕ,
      A₁.length + B₁.length + B₂.length + A₂.length = n →
      (∀ x ∈ A₁, x = 2) → (∀ x ∈ B₁, x ≠ 2) →
      (∀ x ∈ B₂, x ≠ 2) → (∀ x ∈ A₂, x = 2) →
      lbVal A₁.length B₁.length B₂.length A₂.length ≤ (lev (A₁ ++ B₁) (B₂ ++ A₂) : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A₁ B₁ B₂ A₂ hlen hA₁ hB₁ hB₂ hA₂
    cases A₁ with
    | nil =>
      cases B₁ with
      | nil =>
        simp only [nil_append, lev_nil_left, length_append, length_nil,
          cast_add, cast_zero, lbVal]
        omega
      | cons x B₁' =>
        cases B₂ with
        | nil =>
          cases A₂ with
          | nil =>
            simp only [nil_append, lev_nil_right, length_cons, length_nil,
              cast_add, cast_zero, lbVal]
            omega
          | cons y A₂' =>
            have hxy : x ≠ y := by
              have hx := hB₁ x (by simp)
              have hy := hA₂ y (by simp)
              omega
            have h1 := ih (n - 1) (by simp only [length_cons, length_nil] at hlen; omega)
              [] B₁' [] (y :: A₂') (by simp only [length_cons, length_nil] at hlen ⊢; omega)
              (by simp) (fun z hz => hB₁ z (by simp [hz])) (by simp) hA₂
            have h2 := ih (n - 1) (by simp only [length_cons, length_nil] at hlen; omega)
              [] (x :: B₁') [] A₂' (by simp only [length_cons, length_nil] at hlen ⊢; omega)
              (by simp) hB₁ (by simp) (fun z hz => hA₂ z (by simp [hz]))
            have h3 := ih (n - 2) (by simp only [length_cons, length_nil] at hlen; omega)
              [] B₁' [] A₂' (by simp only [length_cons, length_nil] at hlen ⊢; omega)
              (by simp) (fun z hz => hB₁ z (by simp [hz])) (by simp) (fun z hz => hA₂ z (by simp [hz]))
            simp only [nil_append, length_cons, length_nil,
              cast_add, cast_one, cast_zero] at h1 h2 h3 ⊢
            rw [lev, if_neg hxy]
            push_cast
            exact lbVal_step_0_0_ne _ _ _ _ _ (cast_nonneg _) (cast_nonneg _) h1 h2 h3
        | cons y B₂' =>
          have h1 := ih (n - 1) (by simp only [length_cons, length_nil] at hlen; omega)
            [] B₁' (y :: B₂') A₂ (by simp only [length_cons, length_nil] at hlen ⊢; omega)
            (by simp) (fun z hz => hB₁ z (by simp [hz])) hB₂ hA₂
          have h2 := ih (n - 1) (by simp only [length_cons, length_nil] at hlen; omega)
            [] (x :: B₁') B₂' A₂ (by simp only [length_cons, length_nil] at hlen ⊢; omega)
            (by simp) hB₁ (fun z hz => hB₂ z (by simp [hz])) hA₂
          have h3 := ih (n - 2) (by simp only [length_cons, length_nil] at hlen; omega)
            [] B₁' B₂' A₂ (by simp only [length_cons, length_nil] at hlen ⊢; omega)
            (by simp) (fun z hz => hB₁ z (by simp [hz])) (fun z hz => hB₂ z (by simp [hz])) hA₂
          simp only [nil_append, cons_append, length_cons, length_nil,
            cast_add, cast_one, cast_zero] at h1 h2 h3 ⊢
          rw [lev]
          have hstep := lbVal_step_a10 _ _ _ _ _ _
            (cast_nonneg _) (cast_nonneg _) (cast_nonneg _) h1 h2 h3
          split_ifs <;> push_cast <;> omega
    | cons x A₁' =>
      cases B₂ with
      | nil =>
        cases A₂ with
        | nil =>
          simp only [nil_append, lev_nil_right, length_append, length_cons,
            length_nil, lbVal]
          omega
        | cons y A₂' =>
          have h1 := ih (n - 1) (by simp only [length_cons, length_nil] at hlen; omega)
            A₁' B₁ [] (y :: A₂') (by simp only [length_cons, length_nil] at hlen ⊢; omega)
            (fun z hz => hA₁ z (by simp [hz])) hB₁ (by simp) hA₂
          have h2 := ih (n - 1) (by simp only [length_cons, length_nil] at hlen; omega)
            (x :: A₁') B₁ [] A₂' (by simp only [length_cons, length_nil] at hlen ⊢; omega)
            hA₁ hB₁ (by simp) (fun z hz => hA₂ z (by simp [hz]))
          have h3 := ih (n - 2) (by simp only [length_cons, length_nil] at hlen; omega)
            A₁' B₁ [] A₂' (by simp only [length_cons, length_nil] at hlen ⊢; omega)
            (fun z hz => hA₁ z (by simp [hz])) hB₁ (by simp) (fun z hz => hA₂ z (by simp [hz]))
          simp only [nil_append, cons_append, length_cons, length_nil,
            cast_add, cast_one, cast_zero] at h1 h2 h3 ⊢
          rw [lev]
          have hstep := lbVal_step_b20 _ _ _ _ _ _
            (cast_nonneg _) (cast_nonneg _) (cast_nonneg _) h1 h2 h3
          split_ifs <;> push_cast <;> omega
      | cons y B₂' =>
        have hxy : x ≠ y := by
          have hx := hA₁ x (by simp)
          have hy := hB₂ y (by simp)
          omega
        have h1 := ih (n - 1) (by simp only [length_cons] at hlen; omega)
          A₁' B₁ (y :: B₂') A₂ (by simp only [length_cons] at hlen ⊢; omega)
          (fun z hz => hA₁ z (by simp [hz])) hB₁ hB₂ hA₂
        have h2 := ih (n - 1) (by simp only [length_cons] at hlen; omega)
          (x :: A₁') B₁ B₂' A₂ (by simp only [length_cons] at hlen ⊢; omega)
          hA₁ hB₁ (fun z hz => hB₂ z (by simp [hz])) hA₂
        have h3 := ih (n - 2) (by simp only [length_cons] at hlen; omega)
          A₁' B₁ B₂' A₂ (by simp only [length_cons] at hlen ⊢; omega)
          (fun z hz => hA₁ z (by simp [hz])) hB₁ (fun z hz => hB₂ z (by simp [hz])) hA₂
        simp only [cons_append, length_cons, cast_add, cast_one] at h1 h2 h3 ⊢
        rw [lev, if_neg hxy]
        push_cast
        exact lbVal_step_ne _ _ _ _ _ _ _
          (cast_nonneg _) (cast_nonneg _) (cast_nonneg _) (cast_nonneg _) h1 h2 h3

/-- Split a list into its leading zeros and the remainder (either empty or starting with nonzero). -/
private lemma split_leading_zeros (l : List ℕ) :
    ∃ (t : ℕ) (w : List ℕ), l = replicate t 0 ++ w ∧ (w = [] ∨ ∃ c w', w = c :: w' ∧ c ≠ 0) := by
  induction l with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons x xs ih =>
    by_cases hx : x = 0
    · rcases ih with ⟨t, w, hxs, hw⟩
      refine ⟨t + 1, w, ?_, hw⟩
      rw [hx, hxs, replicate_succ, cons_append]
    · exact ⟨0, x :: xs, rfl, Or.inr ⟨x, xs, rfl, hx⟩⟩

private lemma ofDigits_replicate_zero (t : ℕ) : ofDigits 10 (replicate t 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [replicate_succ, ofDigits, ih]

private lemma ofDigits_append_zeros (w : List ℕ) (t : ℕ) :
    ofDigits 10 (w ++ replicate t 0) = ofDigits 10 w := by
  induction w with
  | nil => simp [ofDigits_replicate_zero, ofDigits]
  | cons x xs ih => simp [ofDigits, ih]

private lemma digits_rev_eq (m : ℕ) (t : ℕ) (w : List ℕ)
    (hd : digits 10 m = replicate t 0 ++ w)
    (hw : w = [] ∨ ∃ c w', w = c :: w' ∧ c ≠ 0) :
    digits 10 (rev m) = w.reverse := by
  unfold rev
  rw [hd, reverse_append, reverse_replicate, ofDigits_append_zeros]
  rcases hw with rfl | ⟨c, w', rfl, hc⟩
  · simp [ofDigits]
  · apply digits_ofDigits 10 (by omega)
    · intro l hl
      have hmem : l ∈ digits 10 m := by
        rw [hd]
        exact mem_append_right _ (mem_reverse.mp hl)
      exact digits_lt_base (by omega) hmem
    · intro hne
      simp [hc]

private lemma levRev_le_digits_len (m : ℕ) : levRev m ≤ (digits 10 m).length := by
  obtain ⟨t, w, hd, hw⟩ := split_leading_zeros (digits 10 m)
  unfold levRev
  rw [digits_rev_eq m t w hd hw, hd]
  have hle := lev_le_max_length (replicate t 0 ++ w) w.reverse
  simp only [length_append, length_replicate, length_reverse] at hle ⊢
  omega

private lemma list_split_at {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    ∃ (u v : List α), l = u ++ l[i] :: v ∧ u.length = i ∧ v.length = l.length - i - 1 := by
  refine ⟨l.take i, l.drop (i + 1), ?_, ?_, ?_⟩
  · have h1 := take_append_drop i l
    have h2 : l.drop i = l[i] :: l.drop (i + 1) := drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1.symm
  · simp [min_eq_left (le_of_lt hi)]
  · simp; omega

/-- Any number with `2 * k + 1` decimal digits has `levRev m ≤ 2 * k`. -/
private lemma levRev_le_of_len_odd (m k : ℕ) (hlen : (digits 10 m).length = 2 * k + 1) :
    levRev m ≤ 2 * k := by
  obtain ⟨t, w, hd, hw⟩ := split_leading_zeros (digits 10 m)
  have hlen_tw : t + w.length = 2 * k + 1 := by
    have := congrArg length hd
    simp only [length_append, length_replicate] at this
    omega
  have hw_ne : w ≠ [] := by
    intro hnil
    rw [hnil, append_nil] at hd
    have hlast := getLast_digit_ne_zero 10 (m := m) (by
      intro hm; subst hm; simp at hlen)
    have h0 : (digits 10 m).getLast (by intro h; rw [h] at hlen; simp at hlen) = 0 := by
      have : ∀ (l : List ℕ) (hl : l ≠ []), l = replicate t 0 → l.getLast hl = 0 := by
        intro l hl heq
        subst heq
        exact getLast_replicate hl
      exact this _ _ hd
    exact hlast h0
  unfold levRev
  rw [digits_rev_eq m t w hd hw, hd]
  by_cases hpar : w.length % 2 = 1
  · set j := w.length / 2
    have hj : j < w.length := by omega
    obtain ⟨w₁, w₂, hwx, hw₁, hw₂⟩ := list_split_at w j hj
    set x := w[j]
    have hrev : w.reverse = w₂.reverse ++ x :: w₁.reverse := by
      rw [hwx, reverse_append, reverse_cons, append_assoc]; rfl
    rw [hrev, hwx, ← append_assoc]
    have hsp := lev_split_eq (replicate t 0 ++ w₁) w₂ w₂.reverse w₁.reverse x
    have h1 := lev_le_max_length (replicate t 0 ++ w₁) w₂.reverse
    have h2 := lev_le_max_length w₂ w₁.reverse
    simp only [length_append, length_replicate, length_reverse] at h1 h2
    omega
  · set j := w.length / 2
    have hw_pos : 0 < w.length := length_pos_of_ne_nil hw_ne
    have hj_pos : 1 ≤ j := by omega
    have ht_pos : 1 ≤ t := by omega
    obtain ⟨w₁, w₂, hwx, hw₁, hw₂⟩ := list_split_at w (j - 1) (by omega)
    set x := w[j - 1]
    have hrev : w.reverse = w₂.reverse ++ x :: w₁.reverse := by
      rw [hwx, reverse_append, reverse_cons, append_assoc]; rfl
    rw [hrev, hwx, ← append_assoc]
    have hsp := lev_split_eq (replicate t 0 ++ w₁) w₂ w₂.reverse w₁.reverse x
    have h1 := lev_le_max_length (replicate t 0 ++ w₁) w₂.reverse
    have h2 := lev_le_max_length w₂ w₁.reverse
    simp only [length_append, length_replicate, length_reverse] at h1 h2
    omega

private lemma digits_pow_ten (n : ℕ) :
    digits 10 (10 ^ n) = replicate n 0 ++ [1] := by
  have hval : ofDigits 10 (replicate n 0 ++ [1]) = 10 ^ n := by
    induction n with
    | zero => simp [ofDigits]
    | succ n ih =>
      simp only [replicate_succ, cons_append, ofDigits, zero_add, ih]
      ring
  rw [← hval]
  apply digits_ofDigits 10 (by omega)
  · intro l hl
    simp only [mem_append, mem_replicate, mem_singleton] at hl
    rcases hl with ⟨_, rfl⟩ | rfl <;> omega
  · intro _
    simp

private lemma levRev_pow_ten (n : ℕ) : levRev (10 ^ n) = n := by
  have hd := digits_pow_ten n
  have hr : digits 10 (rev (10 ^ n)) = [1] := by
    simpa using digits_rev_eq (10 ^ n) n [1] hd (Or.inr ⟨1, [], rfl, by omega⟩)
  unfold levRev
  rw [hd, hr]
  apply le_antisymm
  · have h1 := lev_split_eq (replicate n 0) [] [] [] 1
    simp only [lev_nil_right, lev_nil_left, length_replicate, length_nil, add_zero] at h1
    exact h1
  · have h2 := length_le_add_lev (replicate n 0 ++ [1]) [1]
    simp only [length_append, length_replicate, length_singleton] at h2
    omega

private lemma digits_len_le_of_lt_pow (m n : ℕ) (hm : m < 10 ^ n) :
    (digits 10 m).length ≤ n := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [digits_len 10 m (by omega) hm0]
    have hlog : log 10 m < n := log_lt_of_lt_pow hm0 hm
    omega

private lemma a_odd (k : ℕ) : a (2 * k + 1) = 10 ^ (2 * k + 1) := by
  unfold a
  apply IsLeast.csInf_eq
  refine ⟨levRev_pow_ten (2 * k + 1), ?_⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  have hlen := digits_len_le_of_lt_pow m (2 * k + 1) hlt
  by_cases heq : (digits 10 m).length = 2 * k + 1
  · have := levRev_le_of_len_odd m k heq
    have : levRev m = 2 * k + 1 := hm
    omega
  · have := levRev_le_digits_len m
    have : levRev m = 2 * k + 1 := hm
    omega

/-- Closed form for even `n = 2 * k` (`k ≥ 1`): `10^(2k-1) + 2*(10^k - 1)/9`. -/
private def evenVal (k : ℕ) : ℕ :=
  10 ^ (2 * k - 1) + 2 * ((10 ^ k - 1) / 9)

private lemma nine_dvd_pow_sub_one (k : ℕ) : 9 ∣ 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 10 ^ k := one_le_pow k 10 (by omega)
    have h2 : 10 ^ (k + 1) - 1 = 10 * (10 ^ k - 1) + 9 := by
      rw [pow_succ]; omega
    rw [h2]
    exact dvd_add (dvd_mul_of_dvd_right ih 10) (dvd_refl 9)

private lemma ofDigits_replicate_two (k : ℕ) :
    ofDigits 10 (replicate k 2) = 2 * ((10 ^ k - 1) / 9) := by
  induction k with
  | zero => simp [ofDigits]
  | succ k ih =>
    simp only [replicate_succ, ofDigits, ih]
    have h9 := nine_dvd_pow_sub_one k
    have h9' := nine_dvd_pow_sub_one (k + 1)
    have h1 : 1 ≤ 10 ^ k := one_le_pow k 10 (by omega)
    have h2 : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    omega

private lemma ofDigits_append_general (u v : List ℕ) :
    ofDigits 10 (u ++ v) = ofDigits 10 u + 10 ^ u.length * ofDigits 10 v := by
  induction u with
  | nil => simp [ofDigits]
  | cons x xs ih =>
    simp only [cons_append, ofDigits, ih, length_cons]
    ring

private lemma digits_evenVal (k : ℕ) (hk : 1 ≤ k) :
    digits 10 (evenVal k) = replicate k 2 ++ replicate (k - 1) 0 ++ [1] := by
  have hval : ofDigits 10 (replicate k 2 ++ replicate (k - 1) 0 ++ [1]) = evenVal k := by
    rw [append_assoc, ofDigits_append_general, ofDigits_append_general,
      ofDigits_replicate_two, ofDigits_replicate_zero]
    simp only [ofDigits, cast_id, length_replicate, mul_zero, add_zero, zero_add, mul_one]
    unfold evenVal
    have hpow : 10 ^ k * 10 ^ (k - 1) = 10 ^ (2 * k - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, add_comm]
  rw [← hval]
  apply digits_ofDigits 10 (by omega)
  · intro l hl
    simp only [mem_append, mem_replicate, mem_singleton] at hl
    rcases hl with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> omega
  · intro _
    simp

private lemma levRev_evenVal (k : ℕ) (hk : 1 ≤ k) : levRev (evenVal k) = 2 * k := by
  have hd := digits_evenVal k hk
  have hd' : digits 10 (evenVal k) =
      replicate 0 0 ++ (replicate k 2 ++ (replicate (k - 1) 0 ++ [1])) := by
    simpa [append_assoc] using hd
  have hhead : ∃ c w', replicate k 2 ++ (replicate (k - 1) 0 ++ [1]) = c :: w' ∧ c ≠ 0 := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨2, replicate k' 2 ++ (replicate k' 0 ++ [1]), rfl, by omega⟩
  have hr : digits 10 (rev (evenVal k)) =
      (1 :: replicate (k - 1) 0) ++ replicate k 2 := by
    rw [digits_rev_eq (evenVal k) 0 _ hd' (Or.inr hhead)]
    simp [reverse_append, reverse_replicate]
  unfold levRev
  rw [hd, hr, append_assoc]
  apply le_antisymm
  · have hle := lev_le_max_length (replicate k 2 ++ (replicate (k - 1) 0 ++ [1]))
      ((1 :: replicate (k - 1) 0) ++ replicate k 2)
    simp only [length_append, length_replicate, length_cons, length_nil] at hle
    omega
  · have hlb := lev_disjoint_lb (4 * k)
      (replicate k 2) (replicate (k - 1) 0 ++ [1])
      (1 :: replicate (k - 1) 0) (replicate k 2)
      (by simp only [length_append, length_replicate, length_cons, length_nil]; omega)
      (by intro x hx; exact (mem_replicate.mp hx).2)
      (by intro x hx; simp only [mem_append, mem_replicate, mem_singleton] at hx
          rcases hx with ⟨_, rfl⟩ | rfl <;> omega)
      (by intro x hx; simp only [mem_cons, mem_replicate] at hx
          rcases hx with rfl | ⟨_, rfl⟩ <;> omega)
      (by intro x hx; exact (mem_replicate.mp hx).2)
    simp only [lbVal, length_append, length_replicate, length_cons,
      length_nil] at hlb
    omega

/-- If a list of `k` decimal digits has `ofDigits < 2*(10^k - 1)/9`, some digit is `< 2`. -/
private lemma exists_digit_lt_two (cs : List ℕ) (hc : ∀ d ∈ cs, d < 10)
    (hlt : ofDigits 10 cs < 2 * ((10 ^ cs.length - 1) / 9)) :
    ∃ j : ℕ, ∃ hj : j < cs.length, cs[j] < 2 := by
  by_contra hall
  push Not at hall
  have hge : 2 * ((10 ^ cs.length - 1) / 9) ≤ ofDigits 10 cs := by
    rw [← ofDigits_replicate_two]
    have haux : ∀ l : List ℕ, (∀ d ∈ l, 2 ≤ d) →
        ofDigits 10 (replicate l.length 2) ≤ ofDigits 10 l := by
      intro l hl
      induction l with
      | nil => simp [ofDigits]
      | cons x xs ih =>
        simp only [length_cons, replicate_succ, ofDigits, cast_id]
        have hx : 2 ≤ x := hl x (by simp)
        have hxs := ih (fun d hd => hl d (by simp [hd]))
        omega
    apply haux cs
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_iff_getElem.mp hd
    exact hall j hj
  omega

/-- If `m < evenVal k` and `(digits 10 m).length = 2 * k`, then `levRev m < 2 * k`. -/
private lemma levRev_lt_of_lt_evenVal (k m : ℕ) (hk : 1 ≤ k) (hm : m < evenVal k)
    (hlen : (digits 10 m).length = 2 * k) : levRev m < 2 * k := by
  set d := digits 10 m
  have hm_ne : m ≠ 0 := by intro h; subst h; simp [d] at hlen; omega
  -- Split d = c ++ rest where c = d.take k, rest = d.drop k
  set c := d.take k
  set rest := d.drop k
  have hc_len : c.length = k := by simp [c, hlen]; omega
  have hrest_len : rest.length = k := by simp [rest, hlen]; omega
  have hd_eq : d = c ++ rest := (take_append_drop k d).symm
  have hm_of : m = ofDigits 10 c + 10 ^ k * ofDigits 10 rest := by
    have h1 : ofDigits 10 d = m := ofDigits_digits 10 m
    rw [← h1, hd_eq, ofDigits_append_general, hc_len]
  -- rest has length k and represents a number >= 10^(k-1) (since last digit of d is nonzero)
  have hrest_ge : 10 ^ (k - 1) ≤ ofDigits 10 rest := by
    have h1 : 10 ^ (2 * k - 1) ≤ m := by
      have hlog : 2 * k - 1 = log 10 m := by
        have := length_digits (b := 10) (n := m) (by omega) hm_ne
        change d.length = log 10 m + 1 at this
        omega
      rw [hlog]
      exact pow_log_le_self 10 hm_ne
    have hc_lt : ofDigits 10 c < 10 ^ k := by
      have hsub : ∀ l : List ℕ, (∀ x ∈ l, x < 10) → ofDigits 10 l < 10 ^ l.length := by
        intro l hl
        induction l with
        | nil => simp [ofDigits]
        | cons x xs ih =>
          simp only [ofDigits, cast_id, length_cons, pow_succ']
          have hx := hl x (by simp)
          have hxs := ih (fun y hy => hl y (by simp [hy]))
          omega
      rw [← hc_len]
      exact hsub c (fun x hx => digits_lt_base (by omega) (mem_of_mem_take hx))
    have hpow : 10 ^ (2 * k - 1) = 10 ^ k * 10 ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < 10 ^ k := pos_of_ne_zero (by positivity)
    nlinarith
  have hrest_le : ofDigits 10 rest ≤ 10 ^ (k - 1) := by
    have hpow : 10 ^ (2 * k - 1) = 10 ^ k * 10 ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2lt : 2 * ((10 ^ k - 1) / 9) < 10 ^ k := by
      have h1 : 1 ≤ 10 ^ k := one_le_pow k 10 (by omega)
      omega
    unfold evenVal at hm
    by_contra hgt
    push Not at hgt
    have hmul : 10 ^ k * (10 ^ (k - 1) + 1) ≤ 10 ^ k * ofDigits 10 rest :=
      mul_le_mul_left _ hgt
    rw [mul_add, mul_one, ← hpow] at hmul
    omega
  have hrest_val : ofDigits 10 rest = 10 ^ (k - 1) := le_antisymm hrest_le hrest_ge
  have hrest_eq : rest = replicate (k - 1) 0 ++ [1] := by
    have hdig : digits 10 (ofDigits 10 rest) = rest := by
      apply digits_ofDigits 10 (by omega)
      · intro l hl
        exact digits_lt_base (by omega) (mem_of_mem_drop hl)
      · intro hne
        have hlast_d := getLast_digit_ne_zero 10 hm_ne
        have hget : rest.getLast hne = d.getLast (by intro h; rw [h] at hlen; simp at hlen; omega) := by
          simp only [rest]
          exact getLast_drop hne
        rw [hget]
        exact hlast_d
    rw [← hdig, hrest_val, digits_pow_ten]
  -- Now Nat.ofDigits 10 c < 2 * ((10^k - 1) / 9)
  have hc_lt_twos : ofDigits 10 c < 2 * ((10 ^ c.length - 1) / 9) := by
    rw [hc_len]
    unfold evenVal at hm
    have hpow : 10 ^ (2 * k - 1) = 10 ^ k * 10 ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hrest_val] at hm_of
    omega
  -- Split leading zeros of c
  obtain ⟨t, w, hcw, hw⟩ := split_leading_zeros c
  have htw_len : t + w.length = k := by
    have := congrArg length hcw
    simp only [length_append, length_replicate] at this
    omega
  -- Case 1: t = k (so w = [], c = replicate k 0, m = 10^(2k-1))
  by_cases htk : t = k
  · have hw_nil : w = [] := by
      have : w.length = 0 := by omega
      exact eq_nil_of_length_eq_zero this
    have hc_zeros : c = replicate k 0 := by simpa [htk, hw_nil] using hcw
    have hd_pow : d = replicate (2 * k - 1) 0 ++ [1] := by
      rw [hd_eq, hc_zeros, hrest_eq, ← append_assoc, ← replicate_add]
      congr 2; omega
    have hr : digits 10 (rev m) = [1] := by
      simpa using digits_rev_eq m (2 * k - 1) [1] hd_pow (Or.inr ⟨1, [], rfl, by omega⟩)
    unfold levRev
    change lev d (digits 10 (rev m)) < 2 * k
    rw [hd_pow, hr]
    have hsp := lev_split_eq (replicate (2 * k - 1) 0) [] [] [] 1
    simp only [nil_append, lev_nil_right, length_replicate, length_nil, add_zero] at hsp
    omega
  · -- So t < k, hence w ≠ []
    have hw_ne : w ≠ [] := by
      intro hnil; rw [hnil, length_nil] at htw_len; omega
    have hw_cons : ∃ c₀ w', w = c₀ :: w' ∧ c₀ ≠ 0 := by
      rcases hw with rfl | h
      · exact (hw_ne rfl).elim
      · exact h
    have hd_split : d = replicate t 0 ++ (w ++ replicate (k - 1) 0 ++ [1]) := by
      rw [hd_eq, hcw, hrest_eq]
      simp [append_assoc]
    have hr : digits 10 (rev m) = (1 :: replicate (k - 1) 0) ++ w.reverse := by
      have hw2 : ∃ c₀ w', w ++ replicate (k - 1) 0 ++ [1] = c₀ :: w' ∧ c₀ ≠ 0 := by
        rcases hw_cons with ⟨c₀, w', rfl, hc₀⟩
        exact ⟨c₀, w' ++ replicate (k - 1) 0 ++ [1], rfl, hc₀⟩
      rw [digits_rev_eq m t (w ++ replicate (k - 1) 0 ++ [1]) hd_split (Or.inr hw2)]
      simp [reverse_append, reverse_replicate]
    -- Case 2: 1 ≤ t (and t < k, so k ≥ 2!)
    by_cases ht1 : 1 ≤ t
    · have hk2 : 2 ≤ k := by omega
      have hrep_k : replicate (k - 1) 0 = 0 :: replicate (k - 2) 0 := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, replicate_succ]
      have hrep_k' : replicate (k - 1) 0 = replicate (k - 2) 0 ++ [0] := by
        have : k - 1 = (k - 2) + 1 := by omega
        rw [this, replicate_succ']
      unfold levRev
      change lev d (digits 10 (rev m)) < 2 * k
      rw [hd_eq, hrest_eq, hr]
      have hd_form : c ++ (replicate (k - 1) 0 ++ [1]) =
          c ++ 0 :: (replicate (k - 2) 0 ++ [1]) := by
        rw [hrep_k]; simp
      have hr_form : (1 :: replicate (k - 1) 0) ++ w.reverse =
          (1 :: replicate (k - 2) 0) ++ 0 :: w.reverse := by
        rw [hrep_k']; simp [append_assoc]
      rw [hd_form, hr_form]
      have hsp := lev_split_eq c (replicate (k - 2) 0 ++ [1])
        (1 :: replicate (k - 2) 0) w.reverse 0
      have h1 := lev_le_max_length c (1 :: replicate (k - 2) 0)
      have h2 := lev_le_max_length (replicate (k - 2) 0 ++ [1]) w.reverse
      simp only [length_append, length_replicate, length_cons,
        length_nil, length_reverse] at h1 h2
      omega
    · -- Case 3: t = 0, so w = c and r = (1 :: replicate (k-1) 0) ++ c.reverse
      have ht0 : t = 0 := by omega
      have hwc : w = c := by simpa [ht0] using hcw.symm
      rw [hwc] at hr
      obtain ⟨j, hj, hcj⟩ := exists_digit_lt_two c
        (fun x hx => digits_lt_base (by omega) (mem_of_mem_take hx)) hc_lt_twos
      have hj_k : j < k := by omega
      obtain ⟨c₁, c₂, hcx, hc₁_len, hc₂_len⟩ := list_split_at c j hj
      set x : ℕ := (c)[j]
      have hx_lt : x < 2 := hcj
      -- Subcase 3a: x = 0 (note j ≥ 1 since t = 0 means c₀ ≠ 0!)
      by_cases hx0 : x = 0
      · have hj_pos : 1 ≤ j := by
          by_contra hj0
          have hj0' : j = 0 := by omega
          have hc₁_nil : c₁ = [] := eq_nil_of_length_eq_zero (by omega)
          rw [hc₁_nil, nil_append, hx0] at hcx
          rcases hw_cons with ⟨c₀, w', hw', hc₀⟩
          rw [hwc, hcx] at hw'
          simp at hw'
          exact hc₀ hw'.1.symm
        -- Split replicate (k-1) 0 = replicate (j-1) 0 ++ 0 :: replicate (k-1-j) 0
        have hrep_split : replicate (k - 1) 0 =
            replicate (j - 1) 0 ++ 0 :: replicate (k - 1 - j) 0 := by
          have h1 : k - 1 = (j - 1) + ((k - 1 - j) + 1) := by omega
          conv_lhs => rw [h1, replicate_add, replicate_succ]
        unfold levRev
        change lev d (digits 10 (rev m)) < 2 * k
        rw [hd_eq, hrest_eq, hr, hcx, hx0, hrep_split]
        have hd_form : (c₁ ++ 0 :: c₂) ++ (replicate (j - 1) 0 ++ 0 :: replicate (k - 1 - j) 0 ++ [1]) =
            c₁ ++ 0 :: (c₂ ++ (replicate (j - 1) 0 ++ 0 :: replicate (k - 1 - j) 0 ++ [1])) := by
          simp [append_assoc]
        have hr_form : (1 :: (replicate (j - 1) 0 ++ 0 :: replicate (k - 1 - j) 0)) ++ (c₁ ++ 0 :: c₂).reverse =
            (1 :: replicate (j - 1) 0) ++ 0 :: (replicate (k - 1 - j) 0 ++ (c₁ ++ 0 :: c₂).reverse) := by
          simp [append_assoc]
        rw [hd_form, hr_form]
        have hsp := lev_split_eq c₁ (c₂ ++ (replicate (j - 1) 0 ++ 0 :: replicate (k - 1 - j) 0 ++ [1]))
          (1 :: replicate (j - 1) 0) (replicate (k - 1 - j) 0 ++ (c₁ ++ 0 :: c₂).reverse) 0
        have h1 := lev_le_max_length c₁ (1 :: replicate (j - 1) 0)
        have h2 := lev_le_max_length (c₂ ++ (replicate (j - 1) 0 ++ 0 :: replicate (k - 1 - j) 0 ++ [1]))
          (replicate (k - 1 - j) 0 ++ (c₁ ++ 0 :: c₂).reverse)
        simp only [length_append, length_replicate, length_cons,
          length_nil, length_reverse] at h1 h2
        omega
      · -- Subcase 3b & 3c: x = 1!
        have hx1 : x = 1 := by omega
        -- Use our unified 7-piece alignment! (Works for BOTH j = 0 AND 1 ≤ j ≤ k - 1!!)
        -- d = c₁ ++ [1] ++ c₂ ++ replicate j 0 ++ replicate (k - 1 - j) 0 ++ [1]
        -- r = [] ++ [1] ++ replicate (k - 1 - j) 0 ++ replicate j 0 ++ c₂.reverse ++ [1] ++ c₁.reverse
        have hrep_d : replicate (k - 1) 0 =
            replicate j 0 ++ replicate (k - 1 - j) 0 := by
          rw [← replicate_add]; congr 1; omega
        have hrep_r : replicate (k - 1) 0 =
            replicate (k - 1 - j) 0 ++ replicate j 0 := by
          rw [← replicate_add]; congr 1; omega
        have hcrev : c.reverse = c₂.reverse ++ 1 :: c₁.reverse := by
          rw [hcx, hx1, reverse_append, reverse_cons, append_assoc]; rfl
        unfold levRev
        change lev d (digits 10 (rev m)) < 2 * k
        rw [hd_eq, hrest_eq, hr, hcrev, hcx, hx1]
        have hd_form : (c₁ ++ 1 :: c₂) ++ (replicate (k - 1) 0 ++ [1]) =
            c₁ ++ 1 :: ((c₂ ++ replicate j 0) ++ (replicate (k - 1 - j) 0 ++ [1])) := by
          rw [hrep_d]; simp only [append_assoc, cons_append]
        have hr_form : (1 :: replicate (k - 1) 0) ++ (c₂.reverse ++ 1 :: c₁.reverse) =
            [] ++ 1 :: ((replicate (k - 1 - j) 0 ++ replicate j 0) ++ (c₂.reverse ++ 1 :: c₁.reverse)) := by
          rw [hrep_r]; simp only [append_assoc, cons_append, nil_append]
        rw [hd_form, hr_form]
        have hsp1 := lev_split_eq c₁ ((c₂ ++ replicate j 0) ++ (replicate (k - 1 - j) 0 ++ [1]))
          [] ((replicate (k - 1 - j) 0 ++ replicate j 0) ++ (c₂.reverse ++ 1 :: c₁.reverse)) 1
        have hsp2 := lev_append_le (c₂ ++ replicate j 0) (replicate (k - 1 - j) 0 ++ [1])
          (replicate (k - 1 - j) 0 ++ replicate j 0) (c₂.reverse ++ 1 :: c₁.reverse)
        have hsp3 := lev_append_le c₂ (replicate j 0) (replicate (k - 1 - j) 0) (replicate j 0)
        have hsp4 := lev_split_eq (replicate (k - 1 - j) 0) [] c₂.reverse c₁.reverse 1
        have h1 := lev_le_max_length c₁ []
        have h2 := lev_le_max_length c₂ (replicate (k - 1 - j) 0)
        have h3 := lev_self (replicate j 0)
        have h4 := lev_le_max_length (replicate (k - 1 - j) 0) c₂.reverse
        have h5 := lev_le_max_length [] c₁.reverse
        simp only [length_nil, length_replicate, length_reverse] at h1 h2 h4 h5
        omega

private lemma a_even (k : ℕ) (hk : 1 ≤ k) : a (2 * k) = evenVal k := by
  unfold a
  apply IsLeast.csInf_eq
  refine ⟨levRev_evenVal k hk, ?_⟩
  intro m hm
  by_contra hlt
  push_neg at hlt
  have hlt_pow : m < 10 ^ (2 * k) := by
    have hpow : 10 ^ (2 * k) = 10 * 10 ^ (2 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hle : 10 ^ k ≤ 10 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold evenVal at hlt
    omega
  have hlen := digits_len_le_of_lt_pow m (2 * k) hlt_pow
  by_cases heq : (digits 10 m).length = 2 * k
  · have := levRev_lt_of_lt_evenVal k m hk hlt heq
    have : levRev m = 2 * k := hm
    omega
  · have := levRev_le_digits_len m
    have : levRev m = 2 * k := hm
    omega

private lemma a_zero : a 0 = 0 := by
  unfold a
  apply IsLeast.csInf_eq
  refine ⟨by simp [levRev, rev, lev], fun _ _ => zero_le _⟩

private lemma nine_mul_evenVal (k : ℕ) :
    (9 : ℤ) * (evenVal k : ℤ) = 9 * (10 : ℤ) ^ (2 * k - 1) + 2 * ((10 : ℤ) ^ k - 1) := by
  have hd := nine_dvd_pow_sub_one k
  have h1 : 1 ≤ 10 ^ k := one_le_pow k 10 (by omega)
  have hnat : 9 * evenVal k + 2 = 9 * 10 ^ (2 * k - 1) + 2 * 10 ^ k := by
    unfold evenVal
    have hmul : 9 * ((10 ^ k - 1) / 9) = 10 ^ k - 1 := Nat.mul_div_cancel' hd
    omega
  have hint : (9 : ℤ) * (evenVal k : ℤ) + 2 = 9 * (10 : ℤ) ^ (2 * k - 1) + 2 * (10 : ℤ) ^ k := by
    exact_mod_cast hnat
  linarith

private lemma a_rec (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 111 * (a (n - 2) : ℤ) - 1110 * (a (n - 4) : ℤ) + 1000 * (a (n - 6) : ℤ) := by
  by_cases hev : n % 2 = 0
  · set k := n / 2
    have hk : 4 ≤ k := by omega
    have h0 : n = 2 * k := by omega
    have h2 : n - 2 = 2 * (k - 1) := by omega
    have h4 : n - 4 = 2 * (k - 2) := by omega
    have h6 : n - 6 = 2 * (k - 3) := by omega
    rw [h2, h4, h6, h0, a_even k (by omega), a_even (k - 1) (by omega),
      a_even (k - 2) (by omega), a_even (k - 3) (by omega)]
    have e0 := nine_mul_evenVal k
    have e1 := nine_mul_evenVal (k - 1)
    have e2 := nine_mul_evenVal (k - 2)
    have e3 := nine_mul_evenVal (k - 3)
    set t := k - 3
    have hk0 : k = t + 3 := by omega
    have hk1 : k - 1 = t + 2 := by omega
    have hk2 : k - 2 = t + 1 := by omega
    have hp0 : 2 * k - 1 = (2 * t - 1) + 6 := by omega
    have hp1 : 2 * (k - 1) - 1 = (2 * t - 1) + 4 := by omega
    have hp2 : 2 * (k - 2) - 1 = (2 * t - 1) + 2 := by omega
    rw [hp0, hk0] at e0
    rw [hp1, hk1] at e1
    rw [hp2, hk2] at e2
    have hlin : (9 : ℤ) * (evenVal (t + 3) : ℤ) =
        9 * (111 * (evenVal (t + 2) : ℤ) - 1110 * (evenVal (t + 1) : ℤ) +
          1000 * (evenVal t : ℤ)) := by
      have : (9 : ℤ) * (111 * (evenVal (t + 2) : ℤ) - 1110 * (evenVal (t + 1) : ℤ) +
          1000 * (evenVal t : ℤ)) =
          111 * (9 * (evenVal (t + 2) : ℤ)) - 1110 * (9 * (evenVal (t + 1) : ℤ)) +
          1000 * (9 * (evenVal t : ℤ)) := by ring
      rw [this, e0, e1, e2, e3]
      ring
    rw [hk1, hk2, hk0]
    linarith
  · set k := n / 2
    have hk : 3 ≤ k := by omega
    have h0 : n = 2 * k + 1 := by omega
    have h2 : n - 2 = 2 * (k - 1) + 1 := by omega
    have h4 : n - 4 = 2 * (k - 2) + 1 := by omega
    have h6 : n - 6 = 2 * (k - 3) + 1 := by omega
    rw [h2, h4, h6, h0, a_odd k, a_odd (k - 1), a_odd (k - 2), a_odd (k - 3)]
    push_cast
    set t := k - 3
    have e0 : 2 * k + 1 = (2 * t + 1) + 6 := by omega
    have e2 : 2 * (k - 1) + 1 = (2 * t + 1) + 4 := by omega
    have e4 : 2 * (k - 2) + 1 = (2 * t + 1) + 2 := by omega
    have e6 : 2 * (k - 3) + 1 = 2 * t + 1 := by omega
    rw [e0, e2, e4, e6]
    ring

private lemma a_vals :
    a 0 = 0 ∧ a 1 = 10 ∧ a 2 = 12 ∧ a 3 = 1000 ∧ a 4 = 1022 ∧ a 5 = 100000 ∧ a 6 = 100222 := by
  refine ⟨a_zero, a_odd 0, ?_, a_odd 1, ?_, a_odd 2, ?_⟩
  · simpa [evenVal] using a_even 1 (by omega)
  · simpa [evenVal] using a_even 2 (by omega)
  · simpa [evenVal] using a_even 3 (by omega)

private lemma main_proof :
    (∀ n : ℕ, 6 < n →
      (a n : ℤ) = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) *
        ((X - 1) * (X + 1) * (10 * X - 1) * (10 * X + 1) * (10 * X ^ 2 - 1)) =
      -2 * X * (50 * X ^ 5 + 50 * X ^ 4 - 155 * X ^ 3 - 55 * X ^ 2 + 6 * X + 5) := by
  refine ⟨a_rec, ?_⟩
  have hden : ((X - 1) * (X + 1) * (10 * X - 1) * (10 * X + 1) * (10 * X ^ 2 - 1) : PowerSeries ℚ) =
      C 1000 * X ^ 6 - C 1110 * X ^ 4 + C 111 * X ^ 2 - 1 := by
    simp only [map_ofNat]; ring
  have hrhs : (-2 * X * (50 * X ^ 5 + 50 * X ^ 4 - 155 * X ^ 3 - 55 * X ^ 2 + 6 * X + 5) : PowerSeries ℚ) =
      -(C 100 * X ^ 6) - C 100 * X ^ 5 + C 310 * X ^ 4 + C 110 * X ^ 3 - C 12 * X ^ 2 - C 10 * X := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs]
  ext n
  have hA : (PowerSeries.mk fun m => (a m : ℚ)) * (C 1000 * X ^ 6 - C 1110 * X ^ 4 + C 111 * X ^ 2 - 1) =
      C 1000 * (X ^ 6 * PowerSeries.mk fun m => (a m : ℚ))
      - C 1110 * (X ^ 4 * PowerSeries.mk fun m => (a m : ℚ))
      + C 111 * (X ^ 2 * PowerSeries.mk fun m => (a m : ℚ))
      - PowerSeries.mk fun m => (a m : ℚ) := by ring
  rw [hA]
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X]
  rcases a_vals with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  by_cases hn : 6 < n
  · have hrec := a_rec n hn
    have hrecQ : (a n : ℚ) = 111 * (a (n - 2) : ℚ) - 1110 * (a (n - 4) : ℚ) + 1000 * (a (n - 6) : ℚ) := by
      exact_mod_cast hrec
    have hn6 : 6 ≤ n := by omega
    have hn4 : 4 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hne : n ≠ 6 ∧ n ≠ 5 ∧ n ≠ 4 ∧ n ≠ 3 ∧ n ≠ 2 ∧ n ≠ 1 := by omega
    simp only [if_pos hn6, if_pos hn4, if_pos hn2, if_neg hne.1, if_neg hne.2.1,
      if_neg hne.2.2.1, if_neg hne.2.2.2.1, if_neg hne.2.2.2.2.1, if_neg hne.2.2.2.2.2]
    linarith
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6]

end OMA.P_oeis_a248336

theorem OMA.solution : type_of% @OMA.S_oeis_a248336.main :=
  OMA.P_oeis_a248336.main_proof
