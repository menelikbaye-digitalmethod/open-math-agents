import OMAStatements.S_oeis_a003313

-- Credit: @gblacher2

namespace OMA.R_oeis_a003313_R1

open OMA.S_oeis_a003313

/-- The lower bound for inputs between 1 and 31. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 31 → ∀ (r : ℕ) (c : ℕ → ℕ), IsAdditionChain n r c →
    Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

/-- Above 31, only inputs with at least three nonzero binary digits remain. -/
def H2 : Prop :=
  ∀ n : ℕ, 31 < n → 2 < binaryWeight n → ∀ (r : ℕ) (c : ℕ → ℕ),
    IsAdditionChain n r c → Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r

lemma chain_le_pow {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    (i : ℕ) (hi : i ≤ r) : c i ≤ 2 ^ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.1]
    | succ i =>
      obtain ⟨j, hj, k, hk, he⟩ := h.2.2 (i + 1) (by omega) hi
      have hjp : (2 : ℕ) ^ j ≤ 2 ^ i := by
        gcongr <;> omega
      have hkp : (2 : ℕ) ^ k ≤ 2 ^ i := by
        gcongr <;> omega
      have hjc := (ih j hj (by omega)).trans hjp
      have hkc := (ih k hk (by omega)).trans hkp
      rw [he, pow_succ]
      omega

lemma weight_pow (r : ℕ) : binaryWeight (2 ^ r) = 1 := by
  have hd := Nat.digits_base_pow_mul (b := 2) (k := r) (m := 1) (by decide) (by decide)
  simp only [mul_one] at hd
  rw [binaryWeight, hd, List.sum_append]
  have hz : (List.replicate r (0 : ℕ)).sum = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]
  rw [hz]
  decide

lemma small_weight {n r : ℕ} {c : ℕ → ℕ} (hn : 1 ≤ n) (hw : binaryWeight n ≤ 2)
    (h : IsAdditionChain n r c) : Nat.log 2 n + Nat.clog 2 (binaryWeight n) ≤ r := by
  have hsize : n ≤ 2 ^ r := h.2.1 ▸ chain_le_pow h r le_rfl
  by_cases he : n = 2 ^ r
  · subst n
    rw [weight_pow, Nat.clog_one_right, Nat.add_zero, Nat.log_pow (by decide : 1 < (2 : ℕ))]
  · have hl : Nat.log 2 n < r := Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_ne hsize he)
    have hc : Nat.clog 2 (binaryWeight n) ≤ 1 := Nat.clog_le_of_le_pow (by simpa using hw)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003313.main := by
  intro h1 h2 n hn r c h
  by_cases hf : n ≤ 31
  · exact h1 n hn hf r c h
  · by_cases hw : binaryWeight n ≤ 2
    · exact small_weight hn hw h
    · exact h2 n (by omega) (by omega) r c h

end OMA.R_oeis_a003313_R1
