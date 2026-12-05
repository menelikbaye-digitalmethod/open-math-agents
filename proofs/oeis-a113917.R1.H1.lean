import OMAReductions.R_oeis_a113917_R1

/-! In a power-of-two base, squaring a power of two leaves one nonzero digit. -/

open OMA.S_oeis_a113917

namespace OMA.ZeroSplitPowers

private theorem unique_nonzero_block {b x y d q : ℕ} (hd : d ≠ 0)
    (digits : Nat.digits b (x ^ 2) = List.replicate q 0 ++ [d])
    (step : ZeroSplit b x y) : y = d := by
  obtain ⟨left, block, right, hdigits, hblock, hnz, _, _, hy⟩ := step
  let keep : ℕ → Bool := fun n => n != 0
  have hkeep : block.filter keep = block := List.filter_eq_self.mpr fun n hn => by
    simpa [keep] using hnz n hn
  have hzeros : (List.replicate q (0 : ℕ)).filter keep = [] := by
    simp [keep]
  have heq : [d] = left.filter keep ++ block ++ right.filter keep := by
    have h := congrArg (List.filter keep) (digits.symm.trans hdigits)
    simpa [List.filter_append, hzeros, hkeep, keep, hd] using h
  have hlen := congrArg List.length heq
  simp only [List.length_cons, List.length_nil, List.length_append, Nat.zero_add] at hlen
  have hblockpos : 0 < block.length := List.length_pos_iff.mpr hblock
  have hl : left.filter keep = [] := List.length_eq_zero_iff.mp (by omega)
  have hr : right.filter keep = [] := List.length_eq_zero_iff.mp (by omega)
  simp [hl, hr] at heq
  simp [hy, ← heq]

private theorem power_step {k e y : ℕ} (hk : 0 < k)
    (step : ZeroSplit (2 ^ k) (2 ^ e) y) : y = 2 ^ ((e * 2) % k) := by
  let q := e * 2 / k
  let r := (e * 2) % k
  have hr : r < k := Nat.mod_lt _ hk
  have hb : 1 < 2 ^ k := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hk.ne'
  have hd : 2 ^ r < 2 ^ k := Nat.pow_lt_pow_right (by decide) hr
  have he : k * q + r = e * 2 := by
    dsimp [q, r]
    simpa [add_comm] using Nat.mod_add_div (e * 2) k
  have hf : (2 ^ e : ℕ) ^ 2 = (2 ^ k) ^ q * 2 ^ r := by
    rw [← pow_mul, ← pow_mul, ← pow_add, he]
  refine unique_nonzero_block (q := q) (by positivity : (2 : ℕ) ^ r ≠ 0) ?_ step
  rw [hf, Nat.digits_base_pow_mul hb (by positivity), Nat.digits_of_lt _ _ (by positivity) hd]

end OMA.ZeroSplitPowers

open OMA.ZeroSplitPowers in
theorem OMA.solution : OMA.R_oeis_a113917_R1.H1 := by
  intro k hk
  have bounded : BddAbove {y | Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y} := by
    refine ⟨2 ^ k, ?_⟩
    intro y hy
    have hp : ∃ e ≤ k, y = 2 ^ e := by
      induction hy with
      | refl => exact ⟨1, hk, by norm_num⟩
      | tail _ step ih =>
        obtain ⟨e, _, rfl⟩ := ih
        exact ⟨(e * 2) % k, (Nat.mod_lt _ hk).le, power_step hk step⟩
    obtain ⟨e, he, rfl⟩ := hp
    exact Nat.pow_le_pow_right (by decide) he
  exact bounded.exists_isGreatest_of_nonempty ⟨2, Relation.ReflTransGen.refl⟩
