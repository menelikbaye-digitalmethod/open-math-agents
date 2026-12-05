import OMAStatements.S_mo_389566

/-!
# Validity of the Pochet–Wolsey startup cut
Credit: @hristovassilev

Track the accumulated charge after each period. Until it covers total demand
together with opening stock, it covers all production so far. At the end of
every ready period it also covers the number of elapsed early periods, together
with opening stock. A startup buys exactly the missing part of that second
bound. Once a late period is ready, the full inequality is already secured.
-/

open OMA.S_mo_389566

private theorem prefix_mono (f : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) :
    periodSum f k ≤ periodSum f n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [periodSum]; omega

theorem OMA.solution : type_of% @OMA.S_mo_389566.main := by
  intro n d x s y z _hn _hlast hd hbal hprod hstart
  let p := periodSum d n
  let cost := charge d y z p
  have balance (k : ℕ) (hk : k ≤ n) :
      periodSum d k + s k = s 0 + periodSum x k := by
    induction k with
    | zero => simp [periodSum]
    | succ k ih =>
      have ha := ih (by omega)
      have hb := hbal k (by omega)
      simp only [periodSum]
      omega
  have budget (k : ℕ) (hk : k ≤ n) :
      (p ≤ s 0 + periodSum cost k ∨ periodSum x k ≤ periodSum cost k) ∧
      (∀ j, k = j + 1 → y j = true → min k p ≤ s 0 + periodSum cost k) := by
    induction k with
    | zero => simp [periodSum]
    | succ k ih =>
      obtain ⟨hold, hready⟩ := ih (by omega)
      have hx := hprod k (by omega)
      have hb := balance k (by omega)
      have hdp : periodSum d k ≤ p := prefix_mono d (by omega : k ≤ n)
      have hpaid : periodSum d k ≤ s 0 + periodSum cost k := by
        rcases hold with h | h <;> omega
      by_cases hy : y k = true
      · let extra := if z k = true then min k p - periodSum d k else 0
        have hbase : min k p ≤ s 0 + periodSum cost k + extra := by
          cases k with
          | zero => simp
          | succ j =>
            by_cases hj : y j = true
            · have hr := hready j rfl hj
              omega
            · have hjf : y j = false := by simpa using hj
              have hz : z (j + 1) = true := by
                rw [hstart j (by omega), hy, hjf]
                rfl
              simp [extra, hz]
              omega
        have hx1 : x k ≤ 1 := by simpa [hy] using hx
        by_cases he : k < p
        · have hcost : cost k = 1 + extra := by
            simp [cost, charge, extra, he, hy]
          have hm : min k p = k := Nat.min_eq_left (by omega)
          have hnext : min (k + 1) p = k + 1 := Nat.min_eq_left (by omega)
          simp only [periodSum, hcost, hnext]
          constructor
          · rcases hold with h | h <;> omega
          · intro j hj _
            omega
        · have hcost : cost k = extra := by
            simp [cost, charge, extra, he]
          have hm : min k p = p := Nat.min_eq_right (by omega)
          have hnext : min (k + 1) p = p := Nat.min_eq_right (by omega)
          simp only [periodSum, hcost, hnext]
          constructor
          · left
            omega
          · intro j hj _
            omega
      · have hx0 : x k = 0 := by simpa [hy] using hx
        simp only [periodSum, hx0, Nat.add_zero]
        constructor
        · rcases hold with h | h <;> omega
        · intro j hj hjy
          have hjk : j = k := by omega
          exact (hy (hjk ▸ hjy)).elim
  obtain ⟨h | h, _⟩ := budget n le_rfl
  · exact h
  · have hb := balance n le_rfl
    change periodSum d n ≤ s 0 + periodSum cost n
    omega
