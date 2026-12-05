import OMAStatements.S_oeis_a288468
import Mathlib

/-!
# A288468: the bound `-1 < m - a(n)/n` fails at `n = 27` for every `m < 1.77`

The 27th letter 1 of the word stands at position 75, so `a 27 = 75` and `a 27 / 27 > 2.777`.
For `m < 1.77` this gives `m - a 27 / 27 < -1`, against the second part of the statement.

To evaluate `a 27` the word has to be known up to position 75. One pass of the replacement
respects prefixes, so each iterate of odd index is a prefix of the next one (the first of them
by evaluation, the others by applying two passes). Hence the first 324 letters of the word are
those of iterate 7, and the kernel counts the letters 1 among the first 74 of them.
-/

open OMA.S_oeis_a288468

theorem OMA.A288468_step00 (l : List ℕ) : step (0 :: 0 :: l) = 0 :: 1 :: 0 :: 1 :: step l := by
  rw [step]

theorem OMA.A288468_step1 (l : List ℕ) : step (1 :: l) = 0 :: 1 :: 0 :: step l := by
  rw [step]

theorem OMA.A288468_step0s (y : ℕ) (l : List ℕ) :
    step (0 :: (y + 1) :: l) = 0 :: step ((y + 1) :: l) := by
  rw [step] <;> simp

theorem OMA.A288468_step0 : step [0] = [0] := by
  decide

theorem OMA.A288468_step2 (x : ℕ) (l : List ℕ) : step ((x + 2) :: l) = (x + 2) :: step l := by
  rw [step] <;> simp

theorem OMA.A288468_stepnil : step [] = [] := by
  rw [step]

/-- One pass of the replacement respects prefixes. -/
theorem OMA.A288468_prefix : ∀ (n : ℕ) (u v : List ℕ), u.length ≤ n → u <+: v →
    step u <+: step v := by
  intro n
  induction n with
  | zero =>
    intro u v hu h
    have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [OMA.A288468_stepnil]
    exact List.nil_prefix
  | succ n ih =>
    intro u v hu h
    obtain ⟨t, rfl⟩ := h
    match u, hu with
    | [], _ =>
      rw [OMA.A288468_stepnil]
      exact List.nil_prefix
    | [0], _ =>
      match t with
      | [] => simp
      | 0 :: t' => simp [OMA.A288468_step00, OMA.A288468_step0]
      | (y + 1) :: t' => simp [OMA.A288468_step0s, OMA.A288468_step0]
    | 0 :: 0 :: l, hu =>
      have h1 := ih l (l ++ t) (by simp at hu; omega) (List.prefix_append l t)
      simpa [OMA.A288468_step00] using h1
    | 0 :: (y + 1) :: l, hu =>
      have h1 := ih ((y + 1) :: l) (((y + 1) :: l) ++ t) (by simp at hu ⊢; omega)
        (List.prefix_append _ t)
      simpa [OMA.A288468_step0s] using h1
    | 1 :: l, hu =>
      have h1 := ih l (l ++ t) (by simp at hu; omega) (List.prefix_append l t)
      simpa [OMA.A288468_step1] using h1
    | (x + 2) :: l, hu =>
      have h1 := ih l (l ++ t) (by simp at hu; omega) (List.prefix_append l t)
      simpa [OMA.A288468_step2] using h1

theorem OMA.A288468_mono (u v : List ℕ) (h : u <+: v) : step u <+: step v :=
  OMA.A288468_prefix u.length u v le_rfl h

/-- Each iterate of odd index is a prefix of the next iterate of odd index. -/
theorem OMA.A288468_chain : ∀ k : ℕ, iter (2 * k + 1) <+: iter (2 * k + 3) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have e1 : iter (2 * (k + 1) + 1) = step (step (iter (2 * k + 1))) := rfl
    have e2 : iter (2 * (k + 1) + 3) = step (step (iter (2 * k + 3))) := rfl
    rw [e1, e2]
    exact OMA.A288468_mono _ _ (OMA.A288468_mono _ _ ih)

theorem OMA.A288468_from7 : ∀ k : ℕ, 3 ≤ k → iter 7 <+: iter (2 * k + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k hk ih => exact ih.trans (OMA.A288468_chain k)

theorem OMA.A288468_len : (iter 7).length = 324 := by
  decide +kernel

theorem OMA.A288468_stable (i : ℕ) (hi : i < 324) (k : ℕ) (hk : 3 ≤ k) :
    (iter (2 * k + 1)).getD i 0 = (iter 7).getD i 0 := by
  obtain ⟨t, ht⟩ := OMA.A288468_from7 k hk
  rw [← ht]
  exact List.getD_append _ _ _ _ (by rw [OMA.A288468_len]; exact hi)

/-- The first 324 letters of the word are those of iterate 7. -/
theorem OMA.A288468_W (i : ℕ) (hi : i < 324) : W i = (iter 7).getD i 0 := by
  have hex : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter (2 * k + 1)).getD i 0 = v :=
    ⟨(iter 7).getD i 0, 3, fun k hk => OMA.A288468_stable i hi k hk⟩
  unfold W
  rw [dif_pos hex]
  obtain ⟨K, hK⟩ := Classical.choose_spec hex
  have h1 := hK (max K 3) (le_max_left _ _)
  have h2 := OMA.A288468_stable i hi (max K 3) (le_max_right _ _)
  rw [← h1, h2]

theorem OMA.A288468_a27 : a 27 = 75 := by
  classical
  have p74 : W 74 = 1 := by
    rw [OMA.A288468_W 74 (by norm_num)]
    decide +kernel
  have hc : Nat.count (fun i => W i = 1) 74 = 26 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun i => W i = 1) (Finset.range 74) =
        Finset.filter (fun i => (iter 7).getD i 0 = 1) (Finset.range 74) := by
      apply Finset.filter_congr
      intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [OMA.A288468_W x (by omega)]
    rw [hf]
    decide +kernel
  have hn := Nat.nth_count (p := fun i => W i = 1) p74
  rw [hc] at hn
  unfold a
  rw [show 27 - 1 = 26 by norm_num, hn]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288468.main) := by
  rintro ⟨m, ⟨_, hm⟩, _, h⟩
  have h27 := (h 27 (by norm_num)).1
  rw [OMA.A288468_a27] at h27
  norm_num at h27 hm
  linarith
