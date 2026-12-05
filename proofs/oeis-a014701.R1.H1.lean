import OMAReductions.R_oeis_a014701_R1

namespace OMA.W2A014701
open OMA.S_oeis_a014701

lemma chain_map : ∀ s : List ℕ, stepChain s → stepChain (s.map (2 * ·))
  | [], _ => trivial
  | [_], _ => trivial
  | u :: v :: r, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := chain_map (v :: r) h2
    refine ⟨?_, ih⟩
    rcases h1 with h1 | h1
    · left; show 2 * v = 2 * u; omega
    · right; show 2 * v = 2 * (2 * u); omega

lemma sum_map (s : List ℕ) : (s.map (2 * ·)).sum = 2 * s.sum := by
  induction s with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma valid_one (s : List ℕ) (h : validSteps s) : validSteps (1 :: s.map (2 * ·)) := by
  match s, h with
  | [], _ => exact ⟨rfl, trivial⟩
  | x :: xs, h =>
    obtain ⟨hx, hc⟩ := h
    subst hx
    refine ⟨rfl, Or.inr rfl, ?_⟩
    exact chain_map (1 :: xs) hc

lemma valid_two (s : List ℕ) (h : validSteps s) : validSteps (1 :: 1 :: s.map (2 * ·)) := by
  have := valid_one s h
  exact ⟨rfl, Or.inl rfl, this.2⟩

end OMA.W2A014701

open OMA.S_oeis_a014701 in
theorem OMA.solution : OMA.R_oeis_a014701_R1.H1 := by
  unfold OMA.R_oeis_a014701_R1.H1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨[], trivial, rfl, by rw [chandah]; simp⟩
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · -- n = 2k, k ≥ 1, n + 1 odd
        obtain ⟨s, hs, hsum, hlen⟩ := ih (k - 1) (by omega)
        refine ⟨1 :: 1 :: s.map (2 * ·), OMA.W2A014701.valid_two s hs, ?_, ?_⟩
        · simp only [List.sum_cons, OMA.W2A014701.sum_map, hsum]; omega
        · have e : (n + 1) / 2 = k - 1 + 1 := by omega
          rw [chandah, if_neg (by omega), if_neg (by omega), e]
          simp [hlen]
      · -- n = 2k + 1, n + 1 even
        obtain ⟨s, hs, hsum, hlen⟩ := ih k (by omega)
        refine ⟨1 :: s.map (2 * ·), OMA.W2A014701.valid_one s hs, ?_, ?_⟩
        · simp only [List.sum_cons, OMA.W2A014701.sum_map, hsum]; omega
        · have e : (n + 1) / 2 = k + 1 := by omega
          rw [chandah, if_neg (by omega), if_pos (by omega), e]
          simp [hlen]
