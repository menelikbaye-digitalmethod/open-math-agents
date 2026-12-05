import OMAStatements.S_oeis_a251637

namespace OMA.S_oeis_a251637

private theorem nextTerm_eligible {prev : List ℕ} (h : ∃ m, eligible prev m) :
    eligible prev (nextTerm prev) := by
  classical
  rw [nextTerm, dif_pos h]
  exact Nat.find_spec h

-- A sufficiently large power of the term two places back is an unused candidate.
private theorem exists_eligible {prev : List ℕ} (h : 1 < prev[1]?.getD 1)
    (hc : Nat.Coprime (prev[1]?.getD 1) (prev[0]?.getD 1)) :
    ∃ m, eligible prev m := by
  let b := prev[1]?.getD 1
  let k := prev.sum + 1
  have hb : 2 ≤ b := h
  have hlarge : prev.sum < b ^ k :=
    calc
      prev.sum < k := Nat.lt_succ_self _
      _ < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ b ^ k := Nat.pow_le_pow_left hb k
  refine ⟨b ^ k, lt_of_le_of_lt (Nat.zero_le _) hlarge, ?_, ?_, hc.pow_left k⟩
  · exact fun hm => hlarge.not_ge (List.le_sum_of_mem hm)
  · rw [show Nat.gcd (b ^ k) b = b from Nat.gcd_eq_right (dvd_pow_self b (Nat.succ_ne_zero _))]
    exact h

private theorem recent_invariant (k : ℕ) :
    let prev := yellowstonePrefix (k + 3)
    Nat.Coprime (prev[1]?.getD 1) (prev[0]?.getD 1) ∧
      1 < prev[0]?.getD 1 ∧ 1 < prev[1]?.getD 1 := by
  induction k with
  | zero =>
    change Nat.Coprime 2 3 ∧ 1 < (3 : ℕ) ∧ 1 < (2 : ℕ)
    decide
  | succ k ih =>
    let prev := yellowstonePrefix (k + 3)
    change Nat.Coprime (prev[1]?.getD 1) (prev[0]?.getD 1) ∧
      1 < prev[0]?.getD 1 ∧ 1 < prev[1]?.getD 1 at ih
    have h := nextTerm_eligible (exists_eligible ih.2.2 ih.1)
    have hnext : 1 < nextTerm prev :=
      h.2.2.1.trans_le (Nat.gcd_le_left _ h.1)
    rw [show k + 1 + 3 = k + 3 + 1 by omega]
    simpa [yellowstonePrefix, prev, show ¬ k + 3 + 1 ≤ 3 by omega] using
      And.intro h.2.2.2.symm (And.intro hnext ih.2.1)

private theorem term_eligible (k : ℕ) (hk : 3 ≤ k) :
    eligible (yellowstonePrefix k) (a098550 (k + 1)) := by
  have h := recent_invariant (k - 3)
  dsimp only at h
  rw [show k - 3 + 3 = k by omega] at h
  simpa [a098550, yellowstonePrefix, show ¬ k + 1 ≤ 3 by omega] using
    nextTerm_eligible (exists_eligible h.2.2 h.1)

private theorem seed {i : ℕ} (hi : i ≤ 3) : a098550 i = i := by
  interval_cases i <;> rfl

private theorem positive {i : ℕ} (hi : 0 < i) : 0 < a098550 i := by
  by_cases hs : i ≤ 3
  · simpa only [seed hs] using hi
  · have h := (term_eligible (i - 1) (by omega)).1
    rwa [show i - 1 + 1 = i by omega] at h

private theorem prefix_succ (k : ℕ) :
    yellowstonePrefix (k + 1) = a098550 (k + 1) :: yellowstonePrefix k := by
  simp [a098550, yellowstonePrefix]

private theorem earlier_mem {i k : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    a098550 i ∈ yellowstonePrefix k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prefix_succ, List.mem_cons]
    rcases eq_or_lt_of_le hik with heq | hlt
    · exact Or.inl (congrArg a098550 heq)
    · exact Or.inr (ih (Nat.le_of_lt_succ hlt))

private theorem earlier_ne {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    a098550 i ≠ a098550 j := by
  by_cases hj : j ≤ 3
  · rw [seed (by omega : i ≤ 3), seed hj]
    exact hij.ne
  · have h := (term_eligible (j - 1) (by omega)).2.1
    rw [show j - 1 + 1 = j by omega] at h
    intro heq
    exact h (heq ▸ earlier_mem hi (by omega : i ≤ j - 1))

private theorem injective_pos : Set.InjOn a098550 (Set.Ioi 0) := by
  intro i hi j hj heq
  exact le_antisymm (le_of_not_gt fun h => earlier_ne hj h heq.symm)
    (le_of_not_gt fun h => earlier_ne hi h heq)

private theorem prime_is_prime (r : ℕ) : (prime r).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem prime_injOn : Set.InjOn prime {r | 1 ≤ r} := by
  intro r hr s hs heq
  have h := Nat.nth_injective Nat.infinite_setOfPred_prime heq
  change r - 1 = s - 1 at h
  change 1 ≤ r at hr
  change 1 ≤ s at hs
  omega

private theorem row_mem_iff {r n : ℕ} :
    n ∈ rowValues r ↔ prime r ∣ n ∧ ∃ i : ℕ, 0 < i ∧ a098550 i = n := by
  constructor
  · rintro ⟨i, ⟨hi, hdvd⟩, heq⟩
    exact ⟨heq ▸ hdvd, i, hi, heq⟩
  · rintro ⟨hdvd, i, hi, rfl⟩
    exact ⟨i, ⟨hi, hdvd⟩, rfl⟩

-- For an occurring value, mapping a containing row to its indexing prime
-- gives a bijection with the distinct prime divisors of that value.
private theorem row_prime_image {n : ℕ} (hn : n ≠ 0)
    (hocc : ∃ i : ℕ, 0 < i ∧ a098550 i = n) :
    prime '' rowsContaining n = (n.primeFactors : Set ℕ) := by
  ext p
  constructor
  · rintro ⟨r, ⟨_, hrow⟩, rfl⟩
    exact Nat.mem_primeFactors.mpr ⟨prime_is_prime r, (row_mem_iff.mp hrow).1, hn⟩
  · intro hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨Nat.count Nat.Prime p + 1, ⟨by omega, ?_⟩, ?_⟩
    · apply row_mem_iff.mpr
      exact ⟨by simpa [prime, Nat.nth_count hpp] using hpd, hocc⟩
    · simp [prime, Nat.nth_count hpp]

private theorem row_count_of_occurs {n : ℕ} (hn : n ≠ 0)
    (hocc : ∃ i : ℕ, 0 < i ∧ a098550 i = n) :
    ↑(ArithmeticFunction.cardDistinctFactors n) = (rowsContaining n).encard := by
  have hinj : Set.InjOn prime (rowsContaining n) :=
    prime_injOn.mono fun _ hr => hr.1
  rw [← hinj.encard_image, row_prime_image hn hocc, Set.encard_coe_eq_coe_finsetCard]
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

end OMA.S_oeis_a251637

theorem OMA.solution : type_of% @OMA.S_oeis_a251637.main := by
  open OMA.S_oeis_a251637 in
  constructor
  · intro h n hn
    exact row_count_of_occurs (by omega) (h.2.2 (show n ∈ Set.Ioi 0 from hn))
  · intro h
    refine ⟨fun _ hi => positive hi, injective_pos, ?_⟩
    intro n hn
    change 0 < n at hn
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with rfl | hn'
    · exact ⟨1, Nat.one_pos, seed (by decide)⟩
    · have hcount := h n hn
      have hpos := ArithmeticFunction.cardDistinctFactors_pos.mpr hn'
      have hnonempty : (rowsContaining n).Nonempty := by
        rw [← Set.encard_pos, ← hcount]
        exact_mod_cast hpos
      obtain ⟨r, _, hrow⟩ := hnonempty
      exact (row_mem_iff.mp hrow).2
