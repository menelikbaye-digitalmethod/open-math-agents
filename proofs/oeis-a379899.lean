import OMAStatements.S_oeis_a379899

namespace OMA.S_oeis_a379899

/-- For every prime other than 2, the next p candidates include a multiple of p. -/
private theorem exists_scan_multiple (previous : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ k : ℕ, 0 < k ∧ k ≤ p ∧ p ∣ previous + 4 * k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have four_ne : (4 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa only [Nat.cast_ofNat] using h)
    have hd2 : p ∣ 2 := by
      simpa only [or_self] using hp.dvd_mul.mp (show p ∣ 2 * 2 from hd)
    exact hp2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hd2)
  let r : ZMod p := -((previous : ZMod p) + 4) / 4
  refine ⟨r.val + 1, Nat.succ_pos _, r.val_lt, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hr : r * 4 = -((previous : ZMod p) + 4) := div_mul_cancel₀ _ four_ne
  linear_combination hr

private theorem two_mem_state (n : ℕ) : 2 ∈ (state n).2 := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state]
    exact Finset.mem_insert_of_mem ih

/-- Both minima in the recurrence are taken over nonempty sets at each step. -/
private theorem next_eligible (n : ℕ) :
    (state (n + 1)).1 ∈ eligible (state n).2
      ((state n).1 + 4 * scanIndex (state n).1 (state n).2) := by
  let seen := (state n).2
  obtain ⟨p, hp_large, hp⟩ := Nat.exists_infinite_primes (seen.sup id + 1)
  have hp_not_mem : p ∉ seen := by
    intro h
    have hp_le : p ≤ seen.sup id := Finset.le_sup (f := id) h
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp_not_mem (two_mem_state n)
  obtain ⟨k, hk_pos, _, hd⟩ := exists_scan_multiple (state n).1 hp hp2
  have hscan : ( {k : ℕ | 0 < k ∧
      (eligible seen ((state n).1 + 4 * k)).Nonempty} : Set ℕ).Nonempty :=
    ⟨k, hk_pos, p, hp, hd, hp_not_mem⟩
  have hchosen := Nat.sInf_mem hscan
  exact Nat.sInf_mem hchosen.2

private theorem state_prime (n : ℕ) : (state n).1.Prime := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (next_eligible n).1

private theorem state_seen_eq_image (n : ℕ) :
    (state n).2 = (Finset.range (n + 1)).image (fun i => (state i).1) := by
  induction n with
  | zero => simp [Finset.range_one, state]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    rfl

private theorem mem_state_seen {i n : ℕ} (h : i ≤ n) : (state i).1 ∈ (state n).2 := by
  rw [state_seen_eq_image]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩

private theorem state_injective : Function.Injective (fun i => (state i).1) := by
  have ne_of_lt : ∀ {i j : ℕ}, i < j → (state i).1 ≠ (state j).1 := by
    intro i j hij heq
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (next_eligible n).2.2 (heq ▸ mem_state_seen (Nat.le_of_lt_succ hij))
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (ne_of_lt h heq).elim
  · exact h
  · exact (ne_of_lt h heq.symm).elim

/-- A missing prime bounds every upward jump by 4p. -/
private theorem step_le_of_missing {p : ℕ} (hp : p.Prime)
    (hmissing : ∀ n, (state n).1 ≠ p) (n : ℕ) :
    (state (n + 1)).1 ≤ (state n).1 + 4 * p := by
  have hp2 : p ≠ 2 := Ne.symm (hmissing 0)
  have hp_not_mem : p ∉ (state n).2 := by
    rw [state_seen_eq_image]
    intro h
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h
    exact hmissing i heq
  obtain ⟨k, hk_pos, hk_le, hd⟩ := exists_scan_multiple (state n).1 hp hp2
  have hscan : scanIndex (state n).1 (state n).2 ≤ k := by
    apply Nat.sInf_le
    exact ⟨hk_pos, p, hp, hd, hp_not_mem⟩
  have hdiv := (next_eligible n).2.1
  calc
    (state (n + 1)).1 ≤ (state n).1 + 4 * scanIndex (state n).1 (state n).2 :=
      Nat.le_of_dvd (by have := (state_prime n).two_le; omega) hdiv
    _ ≤ (state n).1 + 4 * p := by omega

private theorem prime_in_state (p : ℕ) (hp : p.Prime) : ∃ n, (state n).1 = p := by
  by_contra! hmissing
  let c : ℕ := 4 * p + 2
  have hc : 0 < c := by dsimp [c]; omega
  have hbound (n : ℕ) : (state n).1 ≤ 2 + 4 * p * n := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      calc
        (state (n + 1)).1 ≤ (state n).1 + 4 * p := step_le_of_missing hp hmissing n
        _ ≤ 2 + 4 * p * (n + 1) := by rw [Nat.mul_succ]; omega
  have hcount (n : ℕ) : n + 1 ≤ Nat.primeCounting (c * (n + 1)) := by
    let f : ℕ → ℕ := fun i => (state i).1
    have hsub : (Finset.range (n + 1)).image f ⊆ Nat.primesLE (c * (n + 1)) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      apply Nat.mem_primesLE.mpr
      refine ⟨?_, state_prime i⟩
      change (state i).1 ≤ c * (n + 1)
      calc
        (state i).1 ≤ 2 + 4 * p * i := hbound i
        _ ≤ 2 + 4 * p * n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hi') _
        _ ≤ c * (n + 1) := by dsimp [c]; nlinarith
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ state_injective, Finset.card_range,
      Nat.primesLE_card_eq_primeCounting] at hcard
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_gt_atTop ((Real.log 4 + 1) * (c : ℝ))
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp hcheb
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp hlog
  obtain ⟨n, hn⟩ := exists_nat_gt (max C D)
  let x : ℕ := c * (n + 1)
  have hnx : n ≤ x := by
    calc
      n ≤ n + 1 := Nat.le_succ _
      _ ≤ x := by
        dsimp [x]
        simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) (show 1 ≤ c from hc)
  have htop : max C D ≤ (x : ℝ) := hn.le.trans (by exact_mod_cast hnx)
  have hu := hC (x : ℝ) ((le_max_left _ _).trans htop)
  have hl := hD (x : ℝ) ((le_max_right _ _).trans htop)
  rw [Nat.floor_natCast] at hu
  have hlower : (n : ℝ) + 1 ≤ Nat.primeCounting x := by exact_mod_cast hcount n
  have hlog_pos : 0 < Real.log (x : ℝ) :=
    lt_trans (by positivity [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]) hl
  have hpositive : 0 < (n : ℝ) + 1 := by positivity
  have hstrict := mul_lt_mul_of_pos_left hl hpositive
  have hx : (x : ℝ) = (c : ℝ) * ((n : ℝ) + 1) := by dsimp [x]; push_cast; rfl
  have hupper : ((n : ℝ) + 1) * Real.log (x : ℝ) ≤
      ((n : ℝ) + 1) * ((Real.log 4 + 1) * (c : ℝ)) := by
    calc
      _ ≤ (Real.log 4 + 1) * (x : ℝ) :=
        (le_div_iff₀ hlog_pos).mp (hlower.trans hu)
      _ = _ := by rw [hx]; ring
  exact (not_lt_of_ge hupper) hstrict

end OMA.S_oeis_a379899

theorem OMA.solution : type_of% @OMA.S_oeis_a379899.main := by
  open OMA.S_oeis_a379899 in
  constructor
  · intro n _
    exact state_prime (n - 1)
  constructor
  · intro i hi j hj heq
    have hn : i - 1 = j - 1 := state_injective heq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    omega
  · intro p hp
    obtain ⟨n, hn⟩ := prime_in_state p hp
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    simpa only [a, Nat.add_sub_cancel] using hn
