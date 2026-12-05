import FormalConjectures.Wikipedia.MaximalPrimeGap

/-! A factorial interval supplies a gap larger than every gap up to a given index.
The first gap clearing that bound sets a new record. -/

open MaximalPrimeGap Nat

theorem OMA.solution : type_of% @MaximalPrimeGap.infinite_maximalPrimeGapIndex := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  let M := (Finset.range (N + 1)).sup primeGap
  have existsGap : ∃ n, M < primeGap n := by
    let x := (M + 1)!
    let c := count Nat.Prime (x + 2)
    let p := nth Nat.Prime c
    have hx : 0 < x := factorial_pos _
    have hc : 0 < c := (by decide : 0 < count Nat.Prime 3).trans_le (count_monotone _ (by omega))
    have hlo : nth Nat.Prime (c - 1) < x + 2 := nth_lt_of_lt_count (by omega)
    have hhi : x + 2 ≤ p := le_nth_count infinite_setOfPred_prime _
    have hgap : x + M + 1 < p := by
      by_contra! h
      let d := p - x
      have hd : d ∣ p := by
        rw [show p = x + d by omega]
        exact (dvd_factorial (by omega) (by omega)).add dvd_rfl
      rcases (prime_nth_prime c).eq_one_or_self_of_dvd d hd with e | e <;> omega
    use c - 1
    rw [primeGap, show c - 1 + 1 = c by omega]
    omega
  have gap := Nat.find_spec existsGap
  refine ⟨_, fun m hm => (not_lt.mp (Nat.find_min existsGap hm)).trans_lt gap, ?_⟩
  by_contra! h
  exact gap.not_ge (Finset.le_sup (Finset.mem_range.mpr (by omega)))
