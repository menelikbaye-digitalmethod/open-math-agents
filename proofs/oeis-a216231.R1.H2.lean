import OMAReductions.R_oeis_a216231_R1

namespace OMA.A216231

open OMA.S_oeis_a216231

open OMA.R_oeis_a216231_R1 (H1)

private lemma length_seq (n : ℕ) : (seqList n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seqList, ih]

private lemma stable {m n i : ℕ} (h : m ≤ n) (hi : i < m + 2) :
    (seqList n).getD i 0 = (seqList m).getD i 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [seqList, List.getD_append, ih]
    rw [length_seq]
    omega

private lemma in_prefix {n i : ℕ} (hi : i < n + 2) :
    (seqList n).getD i 0 = a i := by
  unfold a
  rcases le_total i n with h | h
  · exact stable h (by omega)
  · exact (stable h hi).symm

private lemma next_eq (n : ℕ) : a (n + 2) = step (seqList n) := by
  unfold a
  rw [stable (m := n + 1) (by omega) (by omega), seqList, List.getD_append_right]
  · rw [length_seq, Nat.sub_self]
    rfl
  · rw [length_seq]

/-- Every update adds a previous term. If no prime was reached, it adds the
immediate older predecessor as in the Fibonacci recurrence. -/
theorem updates (n : ℕ) :
    ∃ k ≤ n, (0 < n → 0 < k) ∧ a (n + 2) = a (n + 1) + a k ∧
      (¬(a (n + 2)).Prime → k = n) := by
  rw [next_eq]
  unfold step
  simp only [length_seq, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
  rw [in_prefix (i := n + 1) (by omega)]
  split
  · rename_i k hk
    have hm : k ∈ ((List.range (n + 1)).filter
        (fun j => 0 < j ∧ (a (n + 1) + (seqList n).getD j 0).Prime)) :=
      List.mem_of_getLast? hk
    have h := List.mem_filter.mp hm
    have hl := List.mem_range.mp h.1
    have hh : 0 < k ∧ (a (n + 1) + (seqList n).getD k 0).Prime := by simpa using h.2
    refine ⟨k, by omega, fun _ => hh.1, congrArg (a (n + 1) + ·) (in_prefix (n := n) (i := k) (by omega)), ?_⟩
    exact fun hn => (hn hh.2).elim
  · refine ⟨n, le_rfl, id, ?_, fun _ => rfl⟩
    rw [in_prefix (i := n) (by omega)]

theorem monotone_a : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨k, _, _, he, _⟩ := updates n
    rw [he]
    omega

theorem fallback (n : ℕ) (h : ¬(a (n + 2)).Prime) :
    a (n + 2) = a n + a (n + 1) := by
  obtain ⟨k, _, _, he, hk⟩ := updates n
  rw [he, hk h, Nat.add_comm]

theorem strict_after_two {n : ℕ} (hn : 2 ≤ n) : a n < a (n + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n-1, by omega⟩
  obtain ⟨k, _, hk, he, _⟩ := updates j
  have ha : 1 ≤ a k := monotone_a (hk (by omega))
  rw [he]
  omega

private lemma prime_run_step (n : ℕ) (hn : 4 ≤ n) (m : ℕ)
    (hp : ∀ i ≤ m + 1, (a (n + i)).Prime) :
    a (n + (m + 1)) ≤ a (n + m) + a n := by
  have hthree (i : ℕ) : 3 ≤ a (n + i) := by
    have hh := monotone_a (show 4 ≤ n + i by omega)
    simpa only [show a 4 = 3 by decide] using hh
  obtain ⟨j, hj⟩ : ∃ j, n + m = j + 1 := ⟨n + m - 1, by omega⟩
  obtain ⟨k, hk, _, he, _⟩ := updates j
  have he' : a (n + (m + 1)) = a (n + m) + a k := by
    rw [← Nat.add_assoc, hj]
    exact he
  have odd₀ := (hp m (by omega)).odd_of_ne_two (by have := hthree m; omega)
  have odd₁ := (hp (m + 1) le_rfl).odd_of_ne_two (by have := hthree (m+1); omega)
  have odd_k : ¬ Odd (a k) := by
    intro ho
    have h := odd₀.add_odd ho
    rw [← he'] at h
    exact (Nat.not_even_iff_odd.mpr odd₁) h
  have hkprev : k < n := by
    by_contra! h
    have heq : n + (k - n) = k := by omega
    have hk3 := hthree (k - n)
    have hpk := hp (k - n) (by omega)
    rw [heq] at hpk hk3
    exact odd_k (hpk.odd_of_ne_two (by omega))
  exact he'.le.trans (Nat.add_le_add_left (monotone_a hkprev.le) _)

/-- Consecutive prime outputs above two add only earlier even terms,
so a prime run grows at most linearly in its length. -/
theorem prime_run_linear (n : ℕ) (hn : 4 ≤ n) (m : ℕ)
    (hp : ∀ i ≤ m, (a (n + i)).Prime) :
    a (n + m) ≤ (m + 1) * a n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun i hi => hp i (by omega))
    have hstep := prime_run_step n hn m hp
    rw [Nat.add_mul, one_mul]
    omega

private lemma at_least_index {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => have := strict_after_two hn; omega

/-- Every sufficiently late tail of the sequence has a composite value.
A prime-only tail would have bounded steps and could not cross a factorial
gap in the ordinary primes. -/
theorem unbounded_composite_indices (N : ℕ) :
    ∃ n > N, 1 < a n ∧ ¬ (a n).Prime := by
  by_contra! h
  let n := N + 4
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hpos (i : ℕ) : 1 < a (n + i) := by
    have hh := at_least_index (n := n + i) (by omega)
    omega
  have hprime (i : ℕ) : (a (n + i)).Prime :=
    h (n + i) (by dsimp [n]; omega) (hpos i)
  let C := (a n + 2).factorial
  have hC : a n + 2 ≤ C := Nat.self_le_factorial _
  have hx : ∃ i : ℕ, C + 2 ≤ a (n + i) :=
    ⟨C + 4, by have hh := at_least_index (n := n + (C + 4)) (by omega); omega⟩
  have ha : C + 2 ≤ a (n + Nat.find hx) := Nat.find_spec hx
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hx = m + 1 := by
    have hne : Nat.find hx ≠ 0 := by
      intro he
      have hh : C + 2 ≤ a n := by simpa only [he, Nat.add_zero] using ha
      omega
    exact ⟨Nat.find hx - 1, by omega⟩
  rw [hm] at ha
  have hb := Nat.find_min hx (m := m) (by omega : m < Nat.find hx)
  have hstep := prime_run_step n hn m (fun i _ => hprime i)
  let d := a (n + (m + 1)) - C
  have hd : 2 ≤ d ∧ d ≤ a n + 2 := by dsimp [d]; omega
  have hde : C + d = a (n + (m + 1)) := by dsimp [d]; omega
  have hdvd : d ∣ C := Nat.dvd_factorial (by omega) hd.2
  rcases (Nat.dvd_prime (hprime (m + 1))).mp (hde ▸ dvd_add hdvd (dvd_refl d)) with hc | hc
  · omega
  · omega

/-- The original prime-run conjecture also implies the slow-growth condition. -/
theorem converse : (type_of% @OMA.S_oeis_a216231.main) → H1 := by
  intro runs L
  by_contra! fast
  let r := 2 * L + 3
  have hpowers (s : ℕ) : s ^ 2 ≤ 2 ^ (2 * s) := by
    have hs : s ≤ 2 ^ s := s.lt_two_pow_self.le
    simpa [pow_mul, Nat.mul_comm 2 s] using Nat.pow_le_pow_left hs 2
  have hr : r * L + 1 < 2 ^ r := by
    have hh := hpowers (L + 1)
    have he : r = 2 * (L + 1) + 1 := by dsimp [r]; omega
    rw [he, pow_succ]
    dsimp [r] at *
    nlinarith
  obtain ⟨i, hi⟩ := runs (r * L + 5)
  let n := i + 4
  have hrun (j : ℕ) (hj : j ≤ r * L) : (a (n + j)).Prime := by
    rw [show n + j = i + (4 + j) by dsimp [n]; omega]
    exact hi (4 + j) (by omega)
  have hupper := prime_run_linear n (by dsimp [n]; omega) (r * L) hrun
  have hlower (s : ℕ) : 2 ^ s * a n ≤ a (n + s * L) := by
    induction s with
    | zero => simp
    | succ s hs =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ, mul_comm (2 ^ s), mul_assoc]
      exact (Nat.mul_le_mul_left 2 hs).trans (fast (n + s * L))
  have hpos : 0 < a n := (by simpa using (hrun 0 (by omega)).pos)
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hr hpos))
    ((hlower r).trans hupper)

theorem local_dynamics : OMA.R_oeis_a216231_R1.H2 := ⟨monotone_a, fallback⟩

theorem prime_runs_iff_slow_windows : (type_of% @OMA.S_oeis_a216231.main) ↔ H1 :=
  ⟨converse, fun h => OMA.R_oeis_a216231_R1.main h local_dynamics⟩

end OMA.A216231

theorem OMA.solution : OMA.R_oeis_a216231_R1.H2 := OMA.A216231.local_dynamics
