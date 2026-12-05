import OMAStatements.S_oeis_a282166

namespace Proof_S_oeis_a282166

open OMA.S_oeis_a282166 (pairs prediction sums threshold valid)

-- All positive words of the given length whose sum fits the budget.
private def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, s =>
    (List.range (s - k)).flatMap fun i =>
      (words k (s - (i + 1))).map (List.cons (i + 1))

private theorem length_le_sum (w : List ℕ) (hp : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hw := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_words (w : List ℕ) (s : ℕ) (hs : w.sum ≤ s)
    (hp : ∀ a ∈ w, 0 < a) : w ∈ words w.length s := by
  induction w generalizing s with
  | nil => simp [words]
  | cons a w ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hw : ∀ b ∈ w, 0 < b := fun b hb => hp b (List.mem_cons_of_mem _ hb)
    have hl := length_le_sum w hw
    have ha' : a - 1 + 1 = a := by omega
    simp only [List.sum_cons] at hs
    simp only [List.length_cons, words, List.mem_flatMap, List.mem_range]
    refine ⟨a - 1, by omega, ?_⟩
    rw [ha']
    exact List.mem_map.mpr ⟨w, ih _ (by omega) hw, rfl⟩

set_option maxRecDepth 4096 in
private theorem no_valid_edges :
    ∀ w ∈ words 7 12, ¬ ((∀ p ∈ pairs w, p.1 ≠ p.2) ∧ (pairs w).Nodup) := by
  decide

theorem minimum_at_seven : IsLeast (sums 7) 13 := by
  constructor
  · refine ⟨[1, 2, 1, 3, 1, 4, 1], rfl, ?_, by decide⟩
    unfold valid
    decide
  · rintro s ⟨w, hn, hv, rfl⟩
    suffices 13 ≤ w.sum by exact_mod_cast this
    by_contra! h
    have hm := mem_words w 12 (by omega) hv.1
    rw [hn] at hm
    exact no_valid_edges w hm hv.2

theorem greatest_at_seven : IsGreatest {t : ℕ | threshold t ≤ (7 : ℚ)} 2 := by
  constructor
  · change threshold 2 ≤ 7
    norm_num [threshold]
  · intro t ht
    change threshold t ≤ 7 at ht
    by_contra! h
    have ht' : (3 : ℚ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
    have hp : -1 ≤ (-1 : ℚ) ^ t := by
      simpa [abs_pow] using (neg_abs_le ((-1 : ℚ) ^ t))
    unfold threshold at ht
    nlinarith [sq_nonneg ((t : ℚ) - 3)]

theorem prediction_at_seven : prediction 7 2 = 12 := by
  norm_num [prediction]

end Proof_S_oeis_a282166

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282166.main) := by
  intro h
  have predicted := h 7 (by decide) 2 Proof_S_oeis_a282166.greatest_at_seven
  rw [Proof_S_oeis_a282166.prediction_at_seven] at predicted
  have hle : (13 : ℚ) ≤ 12 := Proof_S_oeis_a282166.minimum_at_seven.2 predicted.1
  norm_num at hle
