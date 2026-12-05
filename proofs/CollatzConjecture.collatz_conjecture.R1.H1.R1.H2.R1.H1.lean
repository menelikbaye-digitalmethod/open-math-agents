import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1

/-! # Mod-1024 affine descent for Collatz R1.H1.R1.H2.R1.H1 -/

open CollatzConjecture

private abbrev L13 : List ℕ := [27, 31, 39, 47, 63, 71, 79, 91, 95, 103, 111, 123, 127]
private abbrev L64 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
  223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511,
  539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831,
  839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private def chk (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a < 1024 ∧ b < r)
  | k + 1, a, b =>
    if a < 1024 ∧ b < r then true
    else if a % 2 = 0 then
      if b % 2 = 0 then chk r k (a / 2) (b / 2) else chk r k (3 * a) (3 * b + 1)
    else false

private lemma chk_sound (r q : ℕ) : ∀ k a b s : ℕ,
    collatzStep^[s] (1024 * q + r) = a * q + b → chk r k a b = true →
    ∃ t ≤ s + k, collatzStep^[t] (1024 * q + r) < 1024 * q + r
  | 0, a, b, s, hv, h => by
    rw [chk, decide_eq_true_eq] at h
    exact ⟨s, by omega, by rw [hv]; nlinarith⟩
  | k + 1, a, b, s, hv, h => by
    unfold chk at h
    split_ifs at h with hok ha hb
    · exact ⟨s, by omega, by rw [hv]; nlinarith⟩
    · have hn : collatzStep^[s + 1] (1024 * q + r) = a / 2 * q + b / 2 := by
        rw [Function.iterate_succ_apply', hv, collatzStep]
        have hev : Even (a * q + b) := Nat.even_iff.2 (by rw [Nat.add_mod, Nat.mul_mod, ha]; simp [hb])
        have ha2 : a = 2 * (a / 2) := by omega
        have hb2 : b = 2 * (b / 2) := by omega
        rw [if_pos hev, show a * q + b = 2 * (a / 2 * q + b / 2) by (conv_lhs => rw [ha2, hb2]); ring,
          Nat.mul_div_cancel_left _ (by decide)]
      obtain ⟨t, ht, hlt⟩ := chk_sound r q k (a / 2) (b / 2) (s + 1) hn h
      exact ⟨t, by omega, hlt⟩
    · have hn : collatzStep^[s + 1] (1024 * q + r) = 3 * a * q + (3 * b + 1) := by
        rw [Function.iterate_succ_apply', hv, collatzStep]
        have hod : ¬ Even (a * q + b) := by
          rw [Nat.even_iff, Nat.add_mod, Nat.mul_mod, ha]; omega
        rw [if_neg hod]; ring
      obtain ⟨t, ht, hlt⟩ := chk_sound r q k (3 * a) (3 * b + 1) (s + 1) hn h
      exact ⟨t, by omega, hlt⟩

private def okRes (r : ℕ) : Bool :=
  if r % 128 ∈ L13 ∧ r ∉ L64 then chk r 16 1024 r else true

private lemma all_ok : ∀ r < 1024, okRes r = true := by decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro n _ h128 hnot
  have hok := all_ok (n % 1024) (Nat.mod_lt n (by decide))
  rw [okRes, if_pos ⟨by simpa [show (n % 1024) % 128 = n % 128 by omega] using h128, hnot⟩] at hok
  obtain ⟨s, hs, hlt⟩ := chk_sound (n % 1024) (n / 1024) 16 1024 (n % 1024) 0 (by simp) hok
  rw [Nat.div_add_mod] at hlt; exact ⟨s, by omega, hlt⟩
