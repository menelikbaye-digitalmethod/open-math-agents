import OMAReductions.R_mse_2730611_R1

/-!
# The prime direction of the Fibonacci polynomial congruence

For a prime `p` we show `∑_{k < p} F_p(k) ≡ -1 (mod p)`.

* By induction, `F_{n+1}` has degree at most `n` and coefficient `1` in degree `n`
  (that is, `F_{n+1}` is monic of degree `n`).
* Writing `F_p(x) = ∑_{i ≤ p - 1} c_i x ^ i` and swapping the sums, the sum becomes
  `∑_i c_i ∑_{k < p} k ^ i`. Modulo `p` the inner sum is the power sum over the field `ZMod p`,
  which vanishes for `i < p - 1` and equals `p - 1 = -1` for `i = p - 1`
  (Fermat's little theorem on the nonzero residues).
* Hence the total is `c_{p-1} * (-1) = -1` modulo `p`.
-/

namespace OMAProof.FibPolySum

open Polynomial OMA.S_mse_2730611

theorem fib_deg (n : ℕ) :
    (fibPoly (n + 1)).natDegree ≤ n ∧ (fibPoly (n + 1)).coeff n = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [fibPoly]
    | 1, _ => simp [fibPoly]
    | m + 2, ih =>
      obtain ⟨h1, c1⟩ := ih (m + 1) (by omega)
      obtain ⟨h0, _⟩ := ih m (by omega)
      have e : fibPoly (m + 2 + 1) = X * fibPoly (m + 2) + fibPoly (m + 1) := by
        rw [fibPoly]
      rw [e]
      constructor
      · apply natDegree_add_le_of_degree_le
        · calc (X * fibPoly (m + 2)).natDegree
              ≤ (X : ℤ[X]).natDegree + (fibPoly (m + 2)).natDegree := natDegree_mul_le
            _ ≤ 1 + (m + 1) := add_le_add natDegree_X_le h1
            _ = m + 2 := by omega
        · omega
      · rw [coeff_add, coeff_X_mul, c1, coeff_eq_zero_of_natDegree_lt (by omega)]
        simp

theorem range_sum_eq (n : ℕ) (g : ZMod (n + 1) → ZMod (n + 1)) :
    ∑ k ∈ Finset.range (n + 1), g (k : ZMod (n + 1)) = ∑ x : ZMod (n + 1), g x := by
  refine Finset.sum_bij' (fun k _ => (k : ZMod (n + 1))) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

theorem main_sum (p : ℕ) (hp : p.Prime) :
    (((∑ k ∈ Finset.range p, (fibPoly p).eval (k : ℤ) : ℤ)) : ZMod p) = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have := Fact.mk hp
  have hn : n ≠ 0 := by have := hp.two_le; omega
  obtain ⟨hd, hc⟩ := fib_deg n
  have hev : ∀ x : ℤ, (fibPoly (n + 1)).eval x
      = ∑ i ∈ Finset.range (n + 1), (fibPoly (n + 1)).coeff i * x ^ i :=
    fun x => eval_eq_sum_range' (by omega) x
  have hS0 : ∀ i < n, ∑ x : ZMod (n + 1), x ^ i = 0 := fun i hi =>
    FiniteField.sum_pow_lt_card_sub_one (K := ZMod (n + 1)) i (by rw [ZMod.card]; omega)
  have hSn : ∑ x : ZMod (n + 1), x ^ n = -1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (n + 1))), zero_pow hn]
    have h1 : ∀ x ∈ (Finset.univ : Finset (ZMod (n + 1))).erase 0, x ^ n = 1 := by
      intro x hx
      have := ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)
      simpa using this
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, zero_add, nsmul_eq_mul, mul_one, eq_neg_iff_add_eq_zero]
    have : ((n + 1 - 1 : ℕ) : ZMod (n + 1)) + 1 = ((n + 1 : ℕ) : ZMod (n + 1)) := by
      rw [Nat.add_sub_cancel]; push_cast; ring
    rw [this, ZMod.natCast_self]
  simp only [hev]
  push_cast
  rw [Finset.sum_comm]
  have hin : ∀ i ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1), (((fibPoly (n + 1)).coeff i : ℤ) : ZMod (n + 1)) *
        (k : ZMod (n + 1)) ^ i
      = (((fibPoly (n + 1)).coeff i : ℤ) : ZMod (n + 1)) * ∑ x : ZMod (n + 1), x ^ i := by
    intro i _
    rw [← Finset.mul_sum, range_sum_eq n (fun x => x ^ i)]
  rw [Finset.sum_congr rfl hin, Finset.sum_range_succ, hSn, hc,
    Finset.sum_eq_zero (fun i hi => by rw [hS0 i (Finset.mem_range.1 hi), mul_zero])]
  simp

end OMAProof.FibPolySum

theorem OMA.solution : OMA.R_mse_2730611_R1.H1 := by
  intro p hp
  have h := OMAProof.FibPolySum.main_sum p hp
  have h' : (((∑ k ∈ Finset.range p, (OMA.S_mse_2730611.fibPoly p).eval (k : ℤ) : ℤ)) : ZMod p)
      = ((-1 : ℤ) : ZMod p) := by rw [h]; push_cast; rfl
  exact (ZMod.intCast_eq_intCast_iff _ _ _).1 h'
