import OMAReductions.R_oeis_a005278_R1

private def candidates : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,97,103,127,139,157,173]

private def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt - 1)).all fun d => n % d != 0

private theorem prime_of_check (n : ℕ) (h : primeCheck n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne] at h
  refine ⟨h.1, fun d hd hs hdiv => ?_⟩
  exact h.2 d (List.mem_range'_1.mpr (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

private def ok (j : ℕ) : Bool :=
  candidates.any fun p => decide (p < 2 * j - p) &&
    primeCheck p && primeCheck (2 * j - p)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem checked (q : Fin 51) :
    (List.range' (q.val * 100) 100).all (fun j => decide (j < 4 ∨ 5000 < j) || ok j) = true := by
  fin_cases q <;> decide +kernel

private theorem goldbach (j : ℕ) (hlo : 4 ≤ j) (hhi : j ≤ 5000) :
    ∃ p ∈ candidates, p < 2 * j - p ∧ p.Prime ∧ (2 * j - p).Prime := by
  have h := List.all_eq_true.mp (checked ⟨j / 100, by omega⟩) j
    (List.mem_range'_1.mpr (by dsimp; omega))
  have hb : ¬ (j < 4 ∨ 5000 < j) := by omega
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp (show ok j = true by simpa [hb] using h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨p, hp, hc.1.1, prime_of_check _ hc.1.2, prime_of_check _ hc.2⟩

theorem OMA.solution : OMA.R_oeis_a005278_R1.H1 := by
  intro k hodd h1 hnp hle
  have hk : 7 ≤ k := by
    by_contra! h
    obtain ⟨r, hr⟩ := hodd
    rcases (show k = 3 ∨ k = 5 by omega) with rfl | rfl <;> exact hnp (by decide)
  obtain ⟨j, hj⟩ : ∃ j, k + 1 = 2 * j := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r + 1, by omega⟩
  obtain ⟨p, _, hpq, hp, hq⟩ := goldbach j (by omega) (by omega)
  exact ⟨p, 2 * j - p, hp, hq, hpq, by omega⟩
