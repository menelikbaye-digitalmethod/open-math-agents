import OMAStatements.S_oeis_a344734

-- Original Lean proof by @caa1982.

open OMA.S_oeis_a344734

private abbrev P : ℕ → Prop := (Nat.Coprime · 10)

private lemma block_count (q d : ℕ) :
    Nat.count P (10 * q + d) = 4 * q + Nat.count P d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 10 * (q + 1) + d = 10 + (10 * q + d) by omega, Nat.count_add]
    simp only [P, Nat.coprime_self_add_left, ih, show Nat.count P 10 = 4 by decide]
    omega

private def digit : Fin 4 → ℕ := ![1, 3, 7, 9]
private def inverse : Fin 4 → ℕ := ![1, 7, 3, 9]
private def offset : Fin 4 → ℕ := ![0, 2, 2, 8]

private lemma table : ∀ r : Fin 4,
    P (digit r) ∧ Nat.count P (digit r) = r.val ∧
    digit r * inverse r = 10 * offset r + 1 ∧
    1 ≤ inverse r ∧ inverse r < 10 ∧ r.val ≤ offset r := by decide

private lemma affine (q : ℕ) (r : Fin 4) (hn : 0 < 4 * q + r.val) :
    a (4 * q + r.val + 1) = inverse r * q + offset r := by
  obtain ⟨hc, hr, hd, hk, hk10, hb⟩ := table r
  have hcop : P (10 * q + digit r) := by
    change (10 * q + digit r).Coprime 10
    rwa [add_comm, Nat.coprime_add_mul_left_left]
  have hcval := Nat.nth_count hcop
  rw [block_count, hr] at hcval
  unfold a c
  rw [Nat.add_sub_cancel, hcval]
  have hq := Nat.mul_le_mul_right q hk
  have he : 10 * (inverse r * q + offset r) + 1 = (10 * q + digit r) * inverse r := by
    nlinarith
  refine IsLeast.csInf_eq ⟨⟨by omega, ⟨inverse r, he⟩⟩, ?_⟩
  rintro x ⟨_, j, hj⟩
  have hm : (10 * q + digit r) * inverse r ≡ (10 * q + digit r) * j [MOD 10] := by
    rw [← he, ← hj]
    simp [Nat.ModEq, Nat.add_mod]
  have hmod := Nat.ModEq.cancel_left_of_coprime hcop.symm hm
  change inverse r % 10 = j % 10 at hmod
  rw [Nat.mod_eq_of_lt hk10] at hmod
  have := Nat.mul_le_mul_left (10 * q + digit r) (hmod.trans_le (Nat.mod_le j 10))
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a344734.main := by
  intro n hn
  obtain ⟨q, r, rfl⟩ : ∃ q : ℕ, ∃ r : Fin 4, n = 4 * (q + 2) + r.val + 1 :=
    ⟨(n - 9) / 4, ⟨(n - 9) % 4, by omega⟩, by
      change n = 4 * ((n - 9) / 4 + 2) + (n - 9) % 4 + 1
      omega⟩
  rw [show 4 * (q + 2) + r.val + 1 - 4 = 4 * (q + 1) + r.val + 1 by omega,
    show 4 * (q + 2) + r.val + 1 - 8 = 4 * q + r.val + 1 by omega,
    affine _ _ (by omega), affine _ _ (by omega), affine _ _ (by omega)]
  push_cast
  ring
