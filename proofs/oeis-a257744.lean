import OMAStatements.S_oeis_a257744

open OMA.S_oeis_a257744

private lemma oddPart_normalized {n : ℕ} (hn : 0 < n) :
    0 < oddPart n ∧ oddPart (oddPart n) = oddPart n := by
  have hnondvd : ¬ 2 ∣ oddPart n := Nat.not_dvd_divMaxPow (by decide) (Nat.ne_of_gt hn)
  refine ⟨Nat.pos_of_ne_zero (fun hz => hnondvd (by simp [hz])), ?_⟩
  change (Nat.maxPowDvdDiv 2 (oddPart n)).2 = oddPart n
  rw [Nat.maxPowDvdDiv_of_not_dvd hnondvd]

private lemma orbit_normalized {k : ℕ} (hk : 0 < k) (i : ℕ) :
    0 < (oddStep^[i]) (oddPart k) ∧
      oddPart ((oddStep^[i]) (oddPart k)) = (oddStep^[i]) (oddPart k) := by
  cases i with
  | zero => exact oddPart_normalized hk
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact oddPart_normalized (by omega : 0 < 3 * (oddStep^[i]) (oddPart k) + 1)

private lemma firstHit_tail {x steps i : ℕ} (h : firstHit x steps) (hi : i ≤ steps) :
    firstHit ((oddStep^[i]) x) (steps - i) := by
  refine ⟨?_, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]
    exact h.1
  · intro j hj
    rw [← Function.iterate_add_apply]
    exact h.2 (j + i) (by omega)

private lemma a257743_tail {k steps i : ℕ} (h : a257743 k (steps + 1)) (hi : i ≤ steps) :
    a257743 ((oddStep^[i]) (oddPart k)) (steps - i + 1) := by
  obtain ⟨hk, m, hm, hit⟩ := h
  have hsteps : m = steps := by omega
  subst m
  obtain ⟨hpos, hnormalize⟩ := orbit_normalized hk i
  exact ⟨hpos, steps - i, rfl, by rw [hnormalize]; exact firstHit_tail hit hi⟩

private lemma exists_a257744 {n : ℕ} (h : ∃ k, a257743 k n) : ∃ k, a257744 n k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a257744.main := by
  intro unbounded
  have allTerms (n : ℕ) (hn : 0 < n) : ∃ k, a257744 n k := by
    obtain ⟨seed, length, hlength, hseed⟩ := unbounded n hn
    obtain ⟨steps, rfl⟩ : ∃ steps : ℕ, length = steps + 1 := ⟨length - 1, by omega⟩
    let i := steps + 1 - n
    have hi : i ≤ steps := by dsimp [i]; omega
    have htail := a257743_tail hseed hi
    rw [show steps - i + 1 = n by dsimp [i]; omega] at htail
    exact exists_a257744 ⟨_, htail⟩
  have billion_pos : 0 < (10 : ℕ) ^ 9 := by decide
  have chain (k N : ℕ) (hN : 10 ^ 9 < N) (hk : a257743 k (N + 1))
      (i : ℕ) (hi : i ≤ N - 10 ^ 9 + 1) :
      a257743 ((oddStep^[i]) (oddPart k)) (N - i + 1) :=
    a257743_tail hk (by omega)
  obtain ⟨seed, length, hlength, hseed⟩ := unbounded (10 ^ 9 + 1) (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, length = N + 1 := ⟨length - 1, by omega⟩
  let i := N - 10 ^ 9 + 1
  have htail := chain seed N (by omega) hseed i le_rfl
  rw [show N - i + 1 = 10 ^ 9 by dsimp [i]; omega] at htail
  have member : ∃ k, a257743 k (10 ^ 9) := ⟨_, htail⟩
  exact ⟨allTerms, chain, member, exists_a257744 member⟩
