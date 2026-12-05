import OMAReductions.R_oeis_a014701_R1

namespace OMA.W2A014701b
open OMA.S_oeis_a014701

lemma chandah_succ_le : ∀ m : ℕ, 1 ≤ m → chandah (m + 1) ≤ chandah m + 1
  | m, hm => by
    rcases Nat.even_or_odd m with ⟨a, ha⟩ | ⟨a, ha⟩
    · -- m = 2a, a ≥ 1
      have h1 : chandah (m + 1) = chandah a + 2 := by
        rw [chandah, if_neg (by omega), if_neg (by omega)]
        congr 2; omega
      have h2 : chandah m = chandah a + 1 := by
        rw [chandah, if_neg (by omega), if_pos (by omega)]
        congr 2; omega
      omega
    · -- m = 2a + 1
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · subst ha
        have c1 : chandah 1 = 0 := by rw [chandah]; simp
        have c2 : chandah 2 = 1 := by rw [chandah]; simp [c1]
        show chandah 2 ≤ chandah 1 + 1
        omega
      · have ih := chandah_succ_le a hapos
        have h1 : chandah (m + 1) = chandah (a + 1) + 1 := by
          rw [chandah, if_neg (by omega), if_pos (by omega)]
          congr 2; omega
        have h2 : chandah m = chandah a + 2 := by
          rw [chandah, if_neg (by omega), if_neg (by omega)]
          congr 2; omega
        omega
  termination_by m => m
  decreasing_by omega

lemma chain_double : ∀ (r : List ℕ) (u : ℕ), stepChain (2 * u :: r) →
    ∃ r' : List ℕ, r = r'.map (2 * ·) ∧ stepChain (u :: r')
  | [], u, _ => ⟨[], rfl, trivial⟩
  | v :: r2, u, h => by
    obtain ⟨hv, hc⟩ := h
    obtain ⟨w, hw, hw'⟩ : ∃ w, v = 2 * w ∧ (w = u ∨ w = 2 * u) := by
      rcases hv with hv | hv
      · exact ⟨u, hv, Or.inl rfl⟩
      · exact ⟨2 * u, hv, Or.inr rfl⟩
    subst hw
    obtain ⟨r', hr', hc'⟩ := chain_double r2 w hc
    exact ⟨w :: r', by simp [hr'], hw', hc'⟩

lemma sum_map (s : List ℕ) : (s.map (2 * ·)).sum = 2 * s.sum := by
  induction s with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem key : ∀ n : ℕ, ∀ s : List ℕ, validSteps s → s.sum = n → chandah (n + 1) ≤ s.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hsum
    match s, hs, hsum with
    | [], _, hsum =>
      simp at hsum; subst hsum
      rw [chandah]; simp
    | [x], hs, hsum =>
      obtain ⟨hx, _⟩ := hs
      subst hx
      simp at hsum; subst hsum
      rw [chandah, if_neg (by omega), if_pos (by omega)]
      simp [chandah]
    | x :: v :: r, hs, hsum =>
      obtain ⟨hx, hv, hc⟩ := hs
      subst hx
      rcases hv with hv | hv
      · subst hv
        have hsum' : (1 :: r).sum = n - 1 := by
          simp only [List.sum_cons] at hsum ⊢; omega
        have := ih (n - 1) (by simp only [List.sum_cons] at hsum; omega) (1 :: r) ⟨rfl, hc⟩ hsum'
        have hm := chandah_succ_le n (by simp only [List.sum_cons] at hsum; omega)
        have e : n - 1 + 1 = n := by simp only [List.sum_cons] at hsum; omega
        rw [e] at this
        simp only [List.length_cons] at this ⊢
        omega
      · obtain ⟨r', hr', hc'⟩ := chain_double r 1 (by rw [← hv]; exact hc)
        subst hr'
        subst hv
        have hs2 : n = 1 + 2 * (1 + r'.sum) := by
          simp only [List.sum_cons, sum_map] at hsum; omega
        have := ih (1 + r'.sum) (by omega) (1 :: r') ⟨rfl, hc'⟩ (by simp [List.sum_cons])
        have h1 : chandah (n + 1) = chandah (1 + r'.sum + 1) + 1 := by
          rw [chandah, if_neg (by omega), if_pos (by omega)]
          congr 2; omega
        simp only [List.length_cons, List.length_map] at this ⊢
        omega

end OMA.W2A014701b

theorem OMA.solution : OMA.R_oeis_a014701_R1.H2 := by
  unfold OMA.R_oeis_a014701_R1.H2
  rintro n k ⟨s, hs, hsum, rfl⟩
  exact OMA.W2A014701b.key n s hs hsum
