import OMAReductions.R_CernyConjecture_cerny_conjecture_R1

/-! A rank drop in one letter followed by at most `n - 2` pair merges.
The proof uses the argument from linche89's PR 25711 for xsgxlz's R1. -/

open Finset

private lemma collapse {α σ : Type} [DecidableEq σ] (M : DFA α σ) {cost : ℕ}
    (pairs : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ cost)
    (k : ℕ) (S : Finset σ) (hc : S.card ≤ k + 1) :
    ∃ w : List α, (S.image (M.evalFrom · w)).card ≤ 1 ∧ w.length ≤ k * cost := by
  induction k generalizing S with
  | zero => exact ⟨[], by simpa using hc, by simp⟩
  | succ k ih =>
    by_cases small : S.card ≤ 1
    · exact ⟨[], by simpa using small, by simp⟩
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (lt_of_not_ge small)
    obtain ⟨u, same, hu⟩ := pairs x y
    have drop : (S.image (M.evalFrom · u)).card < S.card :=
      lt_of_le_of_ne card_image_le fun h => hne (card_image_iff.mp h hx hy same)
    obtain ⟨v, one, hv⟩ := ih (S.image (M.evalFrom · u)) (by omega)
    exact ⟨u ++ v, by simpa [image_image, DFA.evalFrom_of_append, Function.comp_def] using one,
      by rw [List.length_append, Nat.succ_mul]; omega⟩

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1.H2 := by
  classical
  intro α σ _ M pairs
  set n := Fintype.card σ
  by_cases small : n ≤ 1
  · exact ⟨[], ⟨M.start, fun q => Fintype.card_le_one_iff.mp small q M.start⟩, by simp⟩
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge small) |>.exists_pair_ne
  obtain ⟨w, hw, _⟩ := pairs x y
  have rank : ∃ a, (univ.image (M.step · a)).card < n := by
    by_contra! full
    have injective (a : α) : Function.Injective (M.step · a) :=
      fun _ _ h => card_image_iff.mp ((full a).antisymm' (card_image_le.trans_eq card_univ))
        (mem_univ _) (mem_univ _) h
    have word (t : List α) : Function.Injective (M.evalFrom · t) := by
      induction t with
      | nil => exact fun _ _ h => h
      | cons a t ih => exact ih.comp (injective a)
    exact hxy (word w hw)
  obtain ⟨a, ha⟩ := rank
  obtain ⟨t, one, ht⟩ := collapse M pairs (n-2) _ (by omega : (univ.image (M.step · a)).card ≤ n-2+1)
  have mem (q : σ) : M.evalFrom q (a :: t) ∈ (univ.image (M.step · a)).image (M.evalFrom · t) :=
    mem_image_of_mem _ (mem_image_of_mem _ (mem_univ q))
  refine ⟨a :: t, ⟨_, fun q => card_le_one.mp one _ (mem q) _ (mem M.start)⟩, ?_⟩
  change t.length + 1 ≤ (n - 1)^2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  change t.length ≤ (n - 2) * n at ht
  rw [hm] at ht ⊢
  simp only [show 2 + m - 2 = m by omega, show 2 + m - 1 = m + 1 by omega] at ht ⊢
  nlinarith
