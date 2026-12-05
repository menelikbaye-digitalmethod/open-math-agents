import OMAStatements.S_oeis_a299068

/-!
Robert Israel's seven divisor pairs for OEIS A299068.
First Lean proof in PR #25450. Six pairs are common to
both parities. Divisibility by six of three consecutive integers
supplies the two small multiples throughout.
-/

open OMA.S_oeis_a299068

theorem OMA.solution : type_of% @OMA.S_oeis_a299068.main := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let T := m * n * (n + 1)
  let N := n * T
  have hN : N = n ^ 2 * (n ^ 2 - 1) := by
    rw [show n ^ 2 - 1 = m * (n + 1) by rw [hm]; exact Nat.sub_eq_of_eq_add (by ring)]
    dsimp [N, T]
    ring
  have pos : N ≠ 0 := by
    have hmpos : 0 < m := by omega
    have hnpos : 0 < n := by omega
    dsimp [N, T]
    positivity
  have six : 6 ∣ T := by
    simpa [T, hm, Nat.ascFactorial_succ, Nat.factorial_succ, mul_comm, mul_left_comm,
      mul_assoc] using Nat.factorial_dvd_ascFactorial m 3
  have scale {d : ℕ} (h : d ∣ T) : d*n ∣ N := by
    simpa [N, mul_comm] using Nat.mul_dvd_mul_left n h
  have d1 : n ∣ N := dvd_mul_right n T
  have d2 : 2*n ∣ N := scale ((by decide : 2 ∣ 6).trans six)
  have d3 : 3*n ∣ N := scale ((by decide : 3 ∣ 6).trans six)
  have lo : m*n ∣ N := ⟨n*(n+1), by dsimp [N,T]; ring⟩
  have mid : n*n ∣ N := ⟨m*(n+1), by dsimp [N,T]; ring⟩
  have hi : n*(n+1) ∣ N := ⟨m*n, by dsimp [N,T]; ring⟩
  obtain ⟨b, hb⟩ : 2 ∣ m*n := hm ▸ m.two_dvd_mul_add_one
  have hu : n*(n+1) = 2*(b+n) := by nlinarith [congrArg (· * n) hm]
  have bg : 3*n < b := by nlinarith [Nat.mul_le_mul_right n (show 7 ≤ m by omega)]
  obtain ⟨x, hx, dx, ex⟩ : ∃ x, (1 < x ∧ x < n ∨ 2*n < x ∧ x < b) ∧ x ∣ N ∧ x+n ∣ N := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl ⟨by omega, by omega⟩, (show k ∣ n from ⟨2, by omega⟩).trans d1,
        (show k+n ∣ 3*n from ⟨2, by omega⟩).trans d3⟩
    · have four : 4 ∣ T := ⟨k*n*(k+1), by dsimp [T]; rw [show m = 2*k by omega, hk]; ring⟩
      exact ⟨3*n, Or.inr ⟨by omega, bg⟩, d3, by convert scale four using 1 <;> omega⟩
  let L := [1, n, 2*n, b, m*n, n*n, x]
  have nodup : L.Nodup := by
    have : m*n < n*n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    simp [L, List.nodup_cons] <;> omega
  have sub : L.toFinset ⊆ N.divisors.filter (fun d => d+n ∣ N) := by
    intro d hd
    simp [L] at hd
    apply Finset.mem_filter.mpr
    rw [Nat.mem_divisors]
    rcases hd with h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨⟨one_dvd _, pos⟩, by simpa [add_comm] using (dvd_mul_left (n+1) n).trans hi⟩
    · exact ⟨⟨d1, pos⟩, by simpa [two_mul] using d2⟩
    · exact ⟨⟨d2, pos⟩, by convert d3 using 1 <;> omega⟩
    · exact ⟨⟨(show b ∣ m*n from ⟨2, by omega⟩).trans lo, pos⟩,
        (show b+n ∣ n*(n+1) from ⟨2, by omega⟩).trans hi⟩
    · exact ⟨⟨lo, pos⟩, by rwa [← Nat.succ_mul, show m.succ = n by omega]⟩
    · exact ⟨⟨mid, pos⟩, by simpa only [Nat.mul_succ] using hi⟩
    · exact ⟨⟨dx, pos⟩, ex⟩
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nodup, show L.length = 7 by rfl] at count
  simpa only [a, ← hN] using count
