import OMAStatements.S_oeis_a335901

open OMA.S_oeis_a335901

abbrev D := A117261

def C : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 ^ (i + 2) * (C i + 1)

lemma R (j) : D (j + 1) = 2 ^ j * D j + 1 := by
  unfold D A117261
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, Nat.triangle_succ, ← pow_add]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k * (k - 1) / 2 ≤ j * (j - 1) / 2 := by simp at hk; gcongr
  congr 1; omega

lemma M : StrictMono D :=
  strictMono_nat_of_lt_succ fun j => by rw [R]; nlinarith [Nat.two_pow_pos j]

lemma N : StrictMono C :=
  strictMono_nat_of_lt_succ fun i => by simp only [C]; nlinarith [Nat.two_pow_pos (i + 2)]

lemma G (j) : 2 ^ j ≤ D j := by
  induction j with
  | zero => decide
  | succ j ih => rw [R, pow_succ]; nlinarith [Nat.two_pow_pos j]

lemma P (s) : C s < 2 ^ s * D (s + 1) := by
  induction s with
  | zero => decide
  | succ s ih => rw [C, R (s + 1)]; simp only [pow_succ] at *; nlinarith [Nat.two_pow_pos s]

lemma L {s t : ℕ} (h : s < t) : C s < 2 ^ s * D t :=
  (P s).trans_le (Nat.mul_le_mul_left _ (M.monotone h))

lemma Q (s) : 2 ^ (s + 3) * (C s + 1) + 3 ≤ D (s + 3) := by
  induction s with
  | zero => decide
  | succ s ih => rw [C, R (s + 3)]; simp only [pow_succ] at *; nlinarith [Nat.two_pow_pos s]

lemma A : ∀ {m}, 1 ≤ m → a (m + 1) = 2 * a (m / a m)
  | _ + 1, _ => by rw [a]

theorem I (n : ℕ) : 1 ≤ n → ∃ s, a n = 2 ^ s ∧ D s ≤ n ∧ n ≤ C s :=
  n.strong_induction_on fun n ih hn => by
  obtain _ | _ | m := n
  · omega
  · exact ⟨0, by simp [a], by decide, le_rfl⟩
  obtain ⟨s, hs, h1, h2⟩ := ih (m + 1) (by omega) (by omega)
  have := G s
  obtain ⟨t, ht, h3, h4⟩ := ih ((m + 1) / 2 ^ s) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
    (Nat.div_pos (by omega) (by positivity))
  have hq := Nat.div_mul_le_self (m + 1) (2 ^ s)
  have hq' := Nat.lt_mul_div_succ (m + 1) (Nat.two_pow_pos s)
  have hts : t ≤ s := by
    by_contra h
    nlinarith [L (not_le.1 h)]
  have hst : s ≤ t + 2 := by
    by_contra h
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
    nlinarith [Q u, N.monotone (show t ≤ u by omega)]
  refine ⟨t + 1, by rw [A (by omega), hs, ht, pow_succ, mul_comm], ?_, ?_⟩
  · rw [R]; nlinarith [Nat.pow_le_pow_right two_pos hts]
  · show _ ≤ 2 ^ (t + 2) * (C t + 1); nlinarith [Nat.pow_le_pow_right two_pos hst]

lemma T (j) : a (D j) = 2 ^ j := by
  induction j with
  | zero => simp [a, A117261]
  | succ j ih =>
    have hp : 1 ≤ 2 ^ j * D j := by nlinarith [G j, Nat.two_pow_pos j]
    obtain ⟨s, hs, h1, h2⟩ := I _ hp
    have e : s = j := le_antisymm (Nat.lt_succ_iff.1 (M.lt_iff_lt.1 (by rw [R]; omega)))
      (not_lt.1 fun h => by nlinarith [L h, Nat.mul_le_mul_right (D j) (Nat.pow_le_pow_right two_pos h.le)])
    rw [R, A hp, hs, e, Nat.mul_div_cancel_left _ (by positivity), ih, pow_succ, mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a335901.main := fun n =>
  ⟨⟨Nat.one_le_two_pow.trans (G n), T n⟩, fun k ⟨hk, e⟩ => by
    obtain ⟨s, hs, h1, -⟩ := I k hk
    rwa [Nat.pow_right_injective le_rfl (hs.symm.trans e)] at h1⟩
