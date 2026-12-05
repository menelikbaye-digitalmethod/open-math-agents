import OMAStatements.S_mo_109563

open OMA.S_mo_109563 Matrix Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_109563.main := by
  classical
  intro n Q v hQ _ hv htotal hlim
  have hpow (m : ℕ) (i j : Fin n) : 0 ≤ (Q^m) i j := by
    induction m generalizing i j with
    | zero => by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun t _ => mul_nonneg (ih i t) (hQ t j)
  have hm (m : ℕ) (i : Fin n) : 0 ≤ mass Q v m i := by
    rw [mass, Matrix.vecMul_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (hpow m j i)
  have splitTail (l s : ℕ) : hittingTail Q v (l+s+1) =
      ∑ i, mass Q v l i * ∑ j, (Q^s) i j := by
    change (∑ j, (v ᵥ* Q^(l+s)) j) = ∑ i, (v ᵥ* Q^l) i * ∑ j, (Q^s) i j
    rw [pow_add, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul_apply_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hstates : ∀ᶠ s : ℕ in atTop, ∀ i, (∃ l, 0 < mass Q v l i) →
      ∑ j, (Q^s) i j ≤ 1/2 := by
    apply eventually_all.2
    intro i
    by_cases hreach : ∃ l, 0 < mass Q v l i
    · obtain ⟨l, hl⟩ := hreach
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const (half_pos hl))
      filter_upwards [eventually_ge_atTop N] with s hs _
      have hterm : mass Q v l i * (∑ j, (Q^s) i j) ≤ hittingTail Q v (l+s+1) := by
        rw [splitTail]
        exact Finset.single_le_sum (f := fun i => mass Q v l i * ∑ j, (Q^s) i j)
          (fun j _ => mul_nonneg (hm _ _) (Finset.sum_nonneg fun k _ => hpow _ _ _)) (Finset.mem_univ i)
      have hsmall : hittingTail Q v (l+s+1) < mass Q v l i / 2 :=
        hN (l+s) (hs.trans (Nat.le_add_left s l))
      have hlt : mass Q v l i * (∑ j, (Q^s) i j) < mass Q v l i * (1/2) := by
        simpa [div_eq_mul_inv] using hterm.trans_lt hsmall
      exact (lt_of_mul_lt_mul_left hlt hl.le).le
    · exact Eventually.of_forall fun _ h => (hreach h).elim
  obtain ⟨s, hs⟩ : ∃ s, halfBlock Q v s := ((eventually_gt_atTop 0).and hstates).exists
  let m := Nat.find (show ∃ s, halfBlock Q v s from ⟨s,hs⟩)
  have hbest : IsLeast {l | halfBlock Q v l} m :=
    ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩
  have bound (k : ℕ) : hittingTail Q v (m*k+1) ≤ (1/2 : ℝ)^k := by
    induction k with
    | zero => simpa [hittingTail, mass] using htotal
    | succ k ih =>
      rw [Nat.mul_succ, splitTail, pow_succ]
      calc
        _ ≤ ∑ i, mass Q v (m*k) i * (1/2) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : 0 < mass Q v (m*k) i
          · exact mul_le_mul_of_nonneg_left (hbest.1.2 i ⟨_,hi⟩) hi.le
          · have hz := le_antisymm (le_of_not_gt hi) (hm _ _)
            simp [hz]
        _ = hittingTail Q v (m*k+1) * (1/2) := by rw [hittingTail, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)
  refine ⟨m,hbest,bound,?_⟩
  intro ε hε
  let k := ⌈ε⁻¹⌉₊
  have hceil : ε⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
  have htwo : (k : ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast (show k < 2^k from Nat.lt_two_pow_self).le
  apply (bound k).trans
  rw [one_div, inv_pow]
  simpa using (inv_anti₀ (inv_pos.mpr hε) (hceil.trans htwo))
