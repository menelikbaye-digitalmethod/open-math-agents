import OMAReductions.R_oeis_a335214_R1

-- Credit: @DTitovAI

/-!
The sequence beginning with 12, 13, 15 and continuing by consecutive sums
has remainder sequence 1, 2, 13, 15, … . Splitting 12 at its digit
boundary therefore aligns the two decimal strings.
-/

open OMA.S_oeis_a335214

private def consecutive : ℕ → ℕ × ℕ
  | 0 => (13, 15)
  | n + 1 => ((consecutive n).2, (consecutive n).2 + (consecutive n).1)

private def terms : ℕ → ℕ
  | 0 => 12
  | n + 1 => (consecutive n).1

private theorem consecutive_order (n : ℕ) :
    0 < (consecutive n).1 ∧ (consecutive n).1 < (consecutive n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [consecutive]
      omega

private theorem terms_strictMono : StrictMono terms := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => decide
  | succ n => exact (consecutive_order n).2

private theorem rem_eq_term (n : ℕ) : rem terms (n + 2) = terms (n + 1) := by
  have hs : terms (n + 2) < terms (n + 3) := terms_strictMono (by omega)
  have hprev : terms (n + 1) < terms (n + 2) := terms_strictMono (by omega)
  have hsum : terms (n + 3) = terms (n + 2) + terms (n + 1) := rfl
  change max (terms (n + 2)) (terms (n + 3)) %
    min (terms (n + 2)) (terms (n + 3)) = terms (n + 1)
  rw [max_eq_right hs.le, min_eq_left hs.le, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hprev]

private theorem digitStr_succ (f : ℕ → ℕ) (n : ℕ) :
    digitStr f (n + 1) = digitStr f n ++ dig (f n) := by
  simp only [digitStr, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private theorem digitStr_prefix (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) :
    digitStr f n <+: digitStr f m := by
  induction m with
  | zero =>
      have heq : n = 0 := Nat.eq_zero_of_le_zero h
      subst n
      exact ⟨[], List.append_nil _⟩
  | succ m ih =>
      by_cases heq : n = m + 1
      · subst n
        exact ⟨[], List.append_nil _⟩
      · rw [digitStr_succ]
        exact List.prefix_append_of_prefix (ih (by omega))

private theorem aligned (n : ℕ) : digitStr terms (n + 1) = digitStr (rem terms) (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
      change digitStr terms ((n + 1) + 1) = digitStr (rem terms) ((n + 2) + 1)
      rw [digitStr_succ terms (n + 1), digitStr_succ (rem terms) (n + 2), ih, rem_eq_term]

theorem OMA.solution : OMA.R_oeis_a335214_R1.H1 := by
  refine ⟨terms, ?_, terms_strictMono.injective, ?_⟩
  · intro i
    exact lt_of_lt_of_le (by decide : 0 < terms 0) (terms_strictMono.monotone (Nat.zero_le i))
  · intro N M
    refine List.prefix_or_prefix_of_prefix
      (digitStr_prefix terms (m := N + M + 1) (by omega)) ?_
    rw [aligned (N + M)]
    exact digitStr_prefix (rem terms) (by omega)
