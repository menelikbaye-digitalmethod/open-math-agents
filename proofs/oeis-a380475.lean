import OMAStatements.S_oeis_a380475

/-!
The five-prime witness is from @coracle-us in open-math-agents PR #33328.
We certify the primorial digits with a finite radix table and the largest prime
with two Lucas certificates for complete factorizations of their predecessors.
-/

namespace OeisA380475

open Finset BigOperators

open OMA.S_oeis_a380475

/-- A certified prefix suffices as soon as its primorial exceeds the witness. -/
private def radix (j : ℕ) : ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] : List ℕ)[j]?.getD 0

set_option maxRecDepth 10000 in
private lemma radix_correct {j : ℕ} (hj : j < 30) : Nat.nth Nat.Prime j = radix j := by
  have cert : ∀ i : Fin 30, Nat.Prime (radix i) ∧ Nat.count Nat.Prime (radix i) = i := by
    decide
  obtain ⟨hp, hi⟩ := cert ⟨j, hj⟩
  exact (congrArg (Nat.nth Nat.Prime) hi.symm).trans (Nat.nth_count hp)

private def finitePlace (j : ℕ) := ∏ i ∈ range j, radix i

private lemma finitePlace_correct {j : ℕ} (hj : j ≤ 30) : place j = finitePlace j := by
  apply Finset.prod_congr rfl
  intro i hi
  exact radix_correct (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)

private lemma place_succ (j : ℕ) :
    OMA.S_oeis_a380475.place (j + 1) = OMA.S_oeis_a380475.place j * Nat.nth Nat.Prime j := by
  unfold OMA.S_oeis_a380475.place
  exact Finset.prod_range_succ (Nat.nth Nat.Prime) j

private lemma place_mono {a b : ℕ} (hab : a ≤ b) :
    OMA.S_oeis_a380475.place a ≤ OMA.S_oeis_a380475.place b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [place_succ]
    have hq : 1 ≤ Nat.nth Nat.Prime m :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime m).one_le
    exact le_trans ih (Nat.le_mul_of_pos_right _ (by omega))

private def p1 : ℕ := 2
private def p2 : ℕ := 3
private def p3 : ℕ := 600601
private def p4 : ℕ := 8348341
private def p5 : ℕ := 522158383333960400380558296881791

private def witness : Finset ℕ := {p1, p2, p3, p4, p5}

private def nVal : ℕ := 15708681581691956599944511148034831482650783986

private lemma prime_p1 : Nat.Prime p1 := by unfold p1; norm_num
private lemma prime_p2 : Nat.Prime p2 := by unfold p2; norm_num
private lemma prime_p3 : Nat.Prime p3 := by unfold p3; norm_num
private lemma prime_p4 : Nat.Prime p4 := by unfold p4; norm_num

/-- Lucas's criterion, with the prime factors of p - 1 supplied as a list. -/
private lemma lucas_of_list (p : ℕ) (a : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (hprime : ∀ q ∈ factors, Nat.Prime q)
    (hfull : a ^ (p - 1) = 1) (hproper : ∀ q ∈ factors, a ^ ((p - 1) / q) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p a hfull
  intro q hq hd
  rw [← hprod] at hd
  exact hproper q (mem_list_primes_of_dvd_prod hq.prime (fun r hr ↦ (hprime r hr).prime) hd)

private lemma prime_cofactor : Nat.Prime 26354223883619 := by
  apply lucas_of_list _ 2 [2, 43, 167, 479, 3830891] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma prime_p5 : Nat.Prime p5 := by
  unfold p5
  apply lucas_of_list _ 12 [2, 3, 3, 5, 7, 7, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 443, 26354223883619] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    repeat' rcases hq with rfl | hq
    all_goals first | exact prime_cofactor | norm_num
  · reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    repeat' rcases hq with rfl | hq
    all_goals (reduce_mod_char; decide)

private lemma witness_prime : ∀ p ∈ witness, Nat.Prime p := by
  intro p hp
  simp only [witness, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact prime_p1
  · exact prime_p2
  · exact prime_p3
  · exact prime_p4
  · exact prime_p5

private lemma witness_card : witness.card = 5 := by
  decide

private lemma witness_prod : ∏ p ∈ witness, p = nVal := by
  decide

private lemma witness_noCarries : noCarries (∏ p ∈ witness, p) witness := by
  intro j
  rw [witness_prod]
  by_cases hj : j < 30
  · have digits : ∀ i : Fin 30,
        (∑ p ∈ witness, ((nVal / p) / finitePlace i) % radix i) < radix i := by decide
    simpa only [digit, finitePlace_correct (Nat.le_of_lt hj), radix_correct hj] using
      (show (∑ p ∈ witness, ((nVal / p) / finitePlace j) % radix j) < radix j from digits ⟨j, hj⟩)
  · have cutoff : nVal < finitePlace 30 := by decide
    rw [← finitePlace_correct (le_refl 30)] at cutoff
    have large := lt_of_lt_of_le cutoff (place_mono (Nat.le_of_not_gt hj))
    have zero_digit (p : ℕ) : digit (nVal / p) j = 0 := by
      unfold digit
      rw [Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) large), Nat.zero_mod]
    simpa only [zero_digit, Finset.sum_const_zero] using
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).pos

theorem disproof_proof : ¬ (∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
    OMA.S_oeis_a380475.noCarries (∏ p ∈ s, p) s → s.card ≤ 4) := by
  intro h
  have hcard := h witness witness_prime witness_noCarries
  rw [witness_card] at hcard
  omega

end OeisA380475

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380475.main) :=
  OeisA380475.disproof_proof
