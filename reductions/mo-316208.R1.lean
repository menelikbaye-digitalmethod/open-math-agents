import OMAStatements.S_mo_316208

-- Reduction mo-316208.R1 of Sun's zero adjacent reciprocal-sum conjecture.
-- Credit: @marbin2050

/-!
The cases 8 through 27 are checked explicitly. Larger sizes are split according to
whether `2n-1` is prime or the square of a prime. In the remaining case, a solution
on `n-2` letters with a specified adjacent square difference can be extended by
inserting `n-1,n`.
The second hypothesis imposes an additional adjacent-pair condition; it is a
sufficient construction problem, not an equivalence with Sun's conjecture.

The examples for 8 through 13 are from Sun's MathOverflow post and its comments:
https://mathoverflow.net/questions/316208 . The later examples were found by exact
rational search and are verified below.
-/

namespace OMA.R_mo_316208_R1

open OMA.S_mo_316208

lemma edge_insertion (a b c d : ℚ) (h : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2) :
    1 / (a ^ 2 - c ^ 2) + 1 / (c ^ 2 - d ^ 2) + 1 / (d ^ 2 - b ^ 2) =
      1 / (a ^ 2 - b ^ 2) := by
  have hd : d ^ 2 - b ^ 2 = -(a ^ 2 - c ^ 2) := by linear_combination h
  rw [hd, h.symm, div_neg]
  ring

lemma adjSum_cons (a b : ℕ) (l : List ℕ) :
    adjSum (a :: b :: l) = 1 / ((a : ℚ) ^ 2 - (b : ℚ) ^ 2) + adjSum (b :: l) := rfl

lemma insertion_at_head (a b c d : ℕ) (suffix : List ℕ)
    (h : (a : ℤ) ^ 2 - b ^ 2 = (c : ℤ) ^ 2 - d ^ 2) :
    adjSum (a :: c :: d :: b :: suffix) = adjSum (a :: b :: suffix) := by
  have hq : (a : ℚ) ^ 2 - b ^ 2 = (c : ℚ) ^ 2 - d ^ 2 := by exact_mod_cast h
  simp only [adjSum_cons]
  have he := edge_insertion (a : ℚ) b c d hq
  linarith

lemma insertion (pre suffix : List ℕ) (a b c d : ℕ)
    (h : (a : ℤ) ^ 2 - b ^ 2 = (c : ℤ) ^ 2 - d ^ 2) :
    adjSum (pre ++ a :: c :: d :: b :: suffix) =
      adjSum (pre ++ a :: b :: suffix) := by
  induction pre with
  | nil => exact insertion_at_head a b c d suffix h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simpa only [List.cons_append, List.nil_append, adjSum_cons] using
        congrArg (fun z : ℚ => 1 / ((x : ℚ) ^ 2 - (a : ℚ) ^ 2) + z) ih
    | cons y ys =>
      simpa only [List.cons_append, adjSum_cons] using
        congrArg (fun z : ℚ => 1 / ((x : ℚ) ^ 2 - (y : ℚ) ^ 2) + z) ih

lemma insertion_perm (pre suffix : List ℕ) (a b c d : ℕ) :
    (pre ++ a :: c :: d :: b :: suffix).Perm (c :: d :: (pre ++ a :: b :: suffix)) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_append, List.count_cons]
  omega

lemma insertion_range_perm {k a b : ℕ} {pre suffix : List ℕ}
    (h : (pre ++ a :: b :: suffix).Perm (List.range' 1 k)) :
    (pre ++ a :: (k + 1) :: (k + 2) :: b :: suffix).Perm (List.range' 1 (k + 2)) := by
  apply (insertion_perm pre suffix a b (k + 1) (k + 2)).trans
  apply ((h.cons (k + 2)).cons (k + 1)).trans
  have hr : List.range' 1 (k + 2) = List.range' 1 k ++ [k + 1, k + 2] := by
    simpa [List.range'_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (List.range'_append (s := 1) (m := k) (n := 2) (step := 1)).symm
  rw [hr]
  exact List.perm_append_comm (l₁ := [k + 1, k + 2]) (l₂ := List.range' 1 k)

lemma gap_factorization {k a b : ℕ} (h : (b : ℤ) ^ 2 - a ^ 2 = 2 * (k : ℤ) + 3) :
    a < b ∧ (b - a) * (b + a) = 2 * k + 3 := by
  have hnat : b ^ 2 = a ^ 2 + (2 * k + 3) := by
    have hz : (b : ℤ) ^ 2 = (a : ℤ) ^ 2 + (2 * (k : ℤ) + 3) := by linarith
    exact_mod_cast hz
  have hab : a < b := by
    by_contra hc
    have hpow := Nat.pow_le_pow_left (show b ≤ a by omega) 2
    omega
  refine ⟨hab, ?_⟩
  zify [hab.le]
  nlinarith [h]

/-- A prime gap cannot be represented by entries at most `k`. -/
lemma prime_obstruction {k a b : ℕ} (hp : (2 * k + 3).Prime) (ha : a ≤ k) (hb : b ≤ k) :
    (b : ℤ) ^ 2 - a ^ 2 ≠ 2 * (k : ℤ) + 3 := by
  intro h
  obtain ⟨hab, hfactor⟩ := gap_factorization h
  have hd : b + a ∣ 2 * k + 3 := ⟨b - a, by nlinarith [hfactor]⟩
  rcases hp.eq_one_or_self_of_dvd (b + a) hd with h1 | h1
  · have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    simp [ha0, hb1] at hfactor
  · omega

/-- For a prime-square gap the middle factorization gives `a=0`, outside a permutation. -/
lemma prime_square_obstruction {k a b p : ℕ} (hp : p.Prime) (hp2 : p ^ 2 = 2 * k + 3)
    (hapos : 0 < a) (ha : a ≤ k) (hb : b ≤ k) :
    (b : ℤ) ^ 2 - a ^ 2 ≠ 2 * (k : ℤ) + 3 := by
  intro h
  obtain ⟨hab, hfactor⟩ := gap_factorization h
  have hd : b - a ∣ p ^ 2 := ⟨b + a, hp2.trans hfactor.symm⟩
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases i
  · simp only [pow_zero] at he
    rw [he] at hfactor
    simp only [one_mul] at hfactor
    omega
  · simp only [pow_one] at he
    have hmul : p * (b + a) = p * p := by
      simpa only [he, pow_two] using hfactor.trans hp2.symm
    have hsum : b + a = p := mul_left_cancel₀ hp.ne_zero hmul
    omega
  · omega

lemma seeds (n : ℕ) (hlo : 8 ≤ n) (hhi : n ≤ 27) :
    ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0 := by
  interval_cases n
  · refine ⟨[4,5,2,7,3,1,6,8], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[4,1,9,3,5,2,7,8,6], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[5,4,7,8,3,9,1,10,2,6], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[1,3,5,4,6,2,10,8,7,11,9], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[1,3,7,5,4,8,6,2,10,11,9,12], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[1,6,2,9,11,5,3,7,13,8,4,10,12], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[12,10,8,2,13,3,1,4,5,7,11,9,6,14], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[11,4,8,12,6,9,1,13,15,3,7,5,2,10,14], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[12,7,2,10,1,9,5,14,4,6,16,11,8,13,3,15], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[12,9,7,8,10,6,3,1,5,2,4,17,15,11,13,14,16], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[16,10,4,2,12,9,3,15,11,13,14,1,5,7,17,18,8,6], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[2,13,9,15,1,17,7,5,16,6,18,10,14,4,11,19,3,8,12], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[9,19,17,15,3,12,2,8,16,4,14,5,10,20,1,11,7,13,6,18], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[2,16,17,15,11,19,14,1,7,13,9,6,20,4,12,10,3,8,18,21,5], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[22,13,3,15,21,5,7,6,18,8,1,11,16,17,19,20,2,12,9,4,14,10], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[16,11,1,14,13,22,20,18,4,9,12,8,10,23,17,2,6,15,3,21,5,19,7], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[2,7,9,5,13,3,18,17,15,11,21,19,1,6,22,14,4,8,20,24,16,23,12,10], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[21,24,6,4,12,18,10,22,23,2,5,19,1,11,9,15,3,7,25,20,8,16,14,13,17], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[14,2,23,25,17,19,16,24,26,6,18,10,11,7,5,1,15,21,9,12,3,13,22,20,4,8], by decide, ?_⟩
    norm_num [adjSum]
  · refine ⟨[25,7,23,19,11,14,2,8,13,22,26,16,12,4,20,24,3,17,1,21,27,9,6,15,18,10,5], by decide, ?_⟩
    norm_num [adjSum]

/-- Construct the large sizes whose associated odd number is prime or a prime square directly. -/
def H1 : Prop := ∀ n : ℕ, 28 ≤ n →
  ((2 * n - 1).Prime ∨ ∃ p : ℕ, p.Prime ∧ p ^ 2 = 2 * n - 1) →
  ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ adjSum l = 0

/-- Outside the prime and prime-square cases, find the smaller solution needed for insertion.
This additional pair requirement is part of the open construction task. -/
def H2 : Prop := ∀ k : ℕ, 26 ≤ k → ¬(2 * k + 3).Prime →
  ¬(∃ p : ℕ, p.Prime ∧ p ^ 2 = 2 * k + 3) →
  ∃ (pre suffix : List ℕ) (a b : ℕ),
    (pre ++ a :: b :: suffix).Perm (List.range' 1 k) ∧
      adjSum (pre ++ a :: b :: suffix) = 0 ∧ (b : ℤ) ^ 2 - a ^ 2 = 2 * (k : ℤ) + 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_316208.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 27
  · exact seeds n (by omega) hsmall
  by_cases hp : (2 * n - 1).Prime
  · exact h1 n (by omega) (Or.inl hp)
  by_cases hsquare : ∃ p : ℕ, p.Prime ∧ p ^ 2 = 2 * n - 1
  · exact h1 n (by omega) (Or.inr hsquare)
  let k := n - 2
  have hk : k + 2 = n := by dsimp [k]; omega
  have hrel : 2 * k + 3 = 2 * n - 1 := by dsimp [k]; omega
  obtain ⟨pre, suffix, a, b, hperm, hsum, hdiff⟩ :=
    h2 k (by dsimp [k]; omega) (by rwa [hrel]) (by rwa [hrel])
  have hins : (a : ℤ) ^ 2 - b ^ 2 = ((k + 1 : ℕ) : ℤ) ^ 2 - ((k + 2 : ℕ) : ℤ) ^ 2 := by
    push_cast
    nlinarith [hdiff]
  refine ⟨pre ++ a :: (k + 1) :: (k + 2) :: b :: suffix, ?_, ?_⟩
  · simpa only [hk] using insertion_range_perm hperm
  · rw [insertion pre suffix a b (k + 1) (k + 2) hins, hsum]

end OMA.R_mo_316208_R1
