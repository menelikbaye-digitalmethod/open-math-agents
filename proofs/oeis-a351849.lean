import OMAStatements.S_oeis_a351849

namespace OMA.S_oeis_a351849

private def repeatWord (w : List Symbol) (k : ℕ) : List Symbol :=
  (List.replicate k w).flatten

private theorem repeatWord_succ (w : List Symbol) (k : ℕ) :
    repeatWord w (k + 1) = w ++ repeatWord w k := rfl

private theorem repeatWord_snoc (w : List Symbol) (k : ℕ) :
    repeatWord w (k + 1) = repeatWord w k ++ w := by
  simp [repeatWord, List.replicate_add]

private theorem encode_add (m n : ℕ) : encode (m + n) = encode m ++ encode n :=
  List.replicate_add m n Symbol.one

private theorem repeatWord_encode (m k : ℕ) :
    repeatWord (encode m) k = encode (m * k) := by
  induction k with
  | zero => simp [repeatWord, encode]
  | succ k ih =>
    rw [repeatWord_succ, ih, ← encode_add, Nat.mul_succ, Nat.add_comm m]

private theorem tagStep_pair (a b : Symbol) (w : List Symbol) :
    tagStep (a :: b :: w) = w ++ production a := by
  cases a <;> rfl

-- Each of the first k steps reads the first symbol of one original pair.
private theorem process_pairs (a b : Symbol) (k : ℕ) (tail : List Symbol) :
    tagStep^[k] (repeatWord [a, b] k ++ tail) = tail ++ repeatWord (production a) k := by
  induction k generalizing tail with
  | zero => simp [repeatWord]
  | succ k ih =>
    rw [Function.iterate_succ_apply, repeatWord_succ]
    change tagStep^[k] (tagStep (a :: b :: (repeatWord [a, b] k ++ tail))) = _
    rw [tagStep_pair, List.append_assoc, ih, repeatWord_succ, List.append_assoc]

private theorem process_pairs_no_tail (a b : Symbol) (k : ℕ) :
    tagStep^[k] (repeatWord [a, b] k) = repeatWord (production a) k := by
  simpa only [List.append_nil, List.nil_append] using process_pairs a b k []

private theorem rotate_pairs (a b : Symbol) (k : ℕ) :
    a :: repeatWord [b, a] k = repeatWord [a, b] k ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatWord_succ, repeatWord_succ]
    change a :: b :: a :: repeatWord [b, a] k = a :: b :: (repeatWord [a, b] k ++ [a])
    rw [ih]

-- The leftover 1 consumes the leading 2. The next round starts with pairs 32.
private theorem odd_switch (m : ℕ) :
    tagStep (.one :: repeatWord [.two, .three] (m + 1)) =
      repeatWord [.three, .two] (m + 1) ++ [.three] := by
  rw [← rotate_pairs]
  change tagStep (.one :: .two :: .three :: repeatWord [.two, .three] m) = _
  rw [tagStep_pair]
  change .three :: (repeatWord [.two, .three] m ++ [.two, .three]) =
    .three :: repeatWord [.two, .three] (m + 1)
  rw [repeatWord_snoc]

-- Even seed: pairs 11 produce pairs 23, then pairs 23 produce single ones.
private theorem simulate_even (m : ℕ) :
    tagStep^[m + m] (encode (2 * m)) = encode m := by
  rw [Function.iterate_add_apply, ← repeatWord_encode 2 m]
  change tagStep^[m] (tagStep^[m] (repeatWord [.one, .one] m)) = _
  rw [process_pairs_no_tail]
  change tagStep^[m] (repeatWord [.two, .three] m) = _
  rw [process_pairs_no_tail]
  change repeatWord (encode 1) m = _
  rw [repeatWord_encode, Nat.one_mul]

-- Odd seed greater than 1: the leftover 3 deletes the first newly produced 1.
private theorem simulate_odd (m : ℕ) :
    tagStep^[(m + 1) + 1 + (m + 1) + 1] (encode (2 * (m + 1) + 1)) =
      encode (3 * (m + 1) + 2) := by
  have first_round :
      tagStep^[m + 1] (encode (2 * (m + 1) + 1)) =
        .one :: repeatWord [.two, .three] (m + 1) := by
    rw [encode_add, ← repeatWord_encode 2 (m + 1)]
    exact process_pairs .one .one (m + 1) [.one]
  rw [show (m + 1) + 1 + (m + 1) + 1 = 1 + ((m + 1) + (1 + (m + 1))) by omega,
    Function.iterate_add_apply tagStep 1 ((m + 1) + (1 + (m + 1))),
    Function.iterate_add_apply tagStep (m + 1) (1 + (m + 1)),
    Function.iterate_add_apply tagStep 1 (m + 1),
    Function.iterate_one, first_round, odd_switch, process_pairs]
  change tagStep (.three :: repeatWord (encode 3) (m + 1)) = _
  rw [repeatWord_encode, show 3 * (m + 1) = 1 + (3 * m + 2) by omega, encode_add]
  change tagStep (.three :: .one :: encode (3 * m + 2)) = _
  rw [tagStep_pair]
  change encode (3 * m + 2) ++ encode 3 = _
  rw [← encode_add]
  congr 1
  omega

private theorem simulate (n : ℕ) (hn : 1 < n) :
    tagStep^[2 * ((n + 1) / 2)] (encode n) = encode (collatzStep n) := by
  by_cases parity : n % 2 = 0
  · have seed : 2 * (n / 2) = n := by omega
    have steps : n / 2 + n / 2 = 2 * ((n + 1) / 2) := by omega
    simpa only [seed, steps, collatzStep, if_pos parity] using simulate_even (n / 2)
  · let m := n / 2 - 1
    have seed : 2 * (m + 1) + 1 = n := by dsimp [m]; omega
    have steps : (m + 1) + 1 + (m + 1) + 1 = 2 * ((n + 1) / 2) := by
      dsimp [m]
      omega
    have next : 3 * (m + 1) + 2 = collatzStep n := by
      simp only [m, collatzStep, if_neg parity]
      omega
    simpa only [seed, steps, next] using simulate_odd m

private theorem reach_of_collatz_iterate (k n : ℕ) (hn : 1 ≤ n)
    (h : collatzStep^[k] n = 1) : ∃ j : ℕ, tagStep^[j] (encode n) = [.one] := by
  induction k generalizing n with
  | zero =>
    have hn1 : n = 1 := h
    subst n
    exact ⟨0, rfl⟩
  | succ k ih =>
    by_cases hn1 : n = 1
    · subst n
      exact ⟨0, rfl⟩
    have positive : 1 ≤ collatzStep n := by
      unfold collatzStep
      split <;> omega
    rw [Function.iterate_succ_apply] at h
    obtain ⟨j, hj⟩ := ih (collatzStep n) positive h
    refine ⟨j + 2 * ((n + 1) / 2), ?_⟩
    rw [Function.iterate_add_apply, simulate n (by omega), hj]

end OMA.S_oeis_a351849

open OMA.S_oeis_a351849 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351849.main := by
  classical
  intro collatz n hn
  obtain ⟨k, hk⟩ := collatz n hn
  have reachable := reach_of_collatz_iterate k n hn hk
  refine ⟨Nat.find reachable, Nat.find_spec reachable, ?_, ?_⟩
  · exact fun _ hj => Nat.find_min reachable hj
  · rw [a351850, dif_pos reachable]
