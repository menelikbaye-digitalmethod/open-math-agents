import OMAStatements.S_mo_404886

open Function

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404886.main) := fun h =>
  Nat.Primes.not_summable_one_div (h _ (fun _ => Nat.Prime.pos) fun s hs hm => by
    choose k _ m hs a _ c hc hJ using hs
    have hk i : k i ≤ 4 := by
      by_contra
      have h q t (_ : t < 6) := Nat.Prime.eq_one_or_self_of_dvd (hJ i (m i + t) (by simp [hs]; omega)) q
      obtain _ | _ := Nat.Prime.eq_two_or_odd (hc i) <;> [have := h 3; have := h 2] <;>
      simp only [Nat.forall_lt_succ_right, mul_add] at this <;> omega
    use argmin (4 - k ·)
    intro n hn
    have := hm hn
    have := argmin_le (4 - k ·) n
    have := hk n
    rw [hs, hs, Set.Icc_subset_Icc_iff (by omega)] at *
    congr 1 <;> omega)
