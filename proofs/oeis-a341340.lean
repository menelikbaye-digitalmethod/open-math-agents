import OMAStatements.S_oeis_a341340

open Finset
open OMA.S_oeis_a341340

namespace A341340Proof

private theorem prime_mono {i j : ℕ} (h : i ≤ j) : prime i ≤ prime j :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le_sub_right h 1)

-- Any prime greater than prime i bounds the very next prime from above.
private theorem next_le_of_prime {i q : ℕ} (hi : 1 ≤ i)
    (hq : q.Prime) (h : prime i < q) : prime (i + 1) ≤ q := by
  by_contra! h'
  unfold prime at h h'
  have he : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [he] at h'
  exact (not_le_of_gt h) (Nat.le_nth_of_lt_nth_succ h' hq)

private theorem bertrand_step (i : ℕ) (hi : 1 ≤ i) :
    prime (i + 1) ≤ 2 * prime i := by
  have hp : (prime i).Prime := Nat.prime_nth_prime (i - 1)
  obtain ⟨q, hq, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (prime i) hp.ne_zero
  exact (next_le_of_prime hi hq hl).trans hu

private theorem bertrand_steps (i d : ℕ) (hi : 1 ≤ i) :
    prime (i + d) ≤ 2 ^ d * prime i := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      prime (i + (d + 1)) ≤ 2 * prime (i + d) := bertrand_step (i + d) (by omega)
      _ ≤ 2 * (2 ^ d * prime i) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) * prime i := by rw [pow_succ', mul_assoc]

-- Pair the high primes with the last n low primes, leaving prime i unpaired.
private theorem products_lt_of_bound {n i c : ℕ} (hp : c ^ n < prime i)
    (h : ∀ j < n, prime (i + (n + 1) + j) ≤ c * prime (i + (j + 1))) :
    pHigh n i < pLow n i := by
  have hpos : 0 < ∏ j ∈ range n, prime (i + (j + 1)) := by
    apply Finset.prod_pos
    intro j _
    exact (Nat.prime_nth_prime (i + (j + 1) - 1)).pos
  calc
    pHigh n i ≤ ∏ j ∈ range n, c * prime (i + (j + 1)) := by
      unfold pHigh
      exact Finset.prod_le_prod' fun j hj => h j (Finset.mem_range.mp hj)
    _ = c ^ n * ∏ j ∈ range n, prime (i + (j + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ < prime i * ∏ j ∈ range n, prime (i + (j + 1)) :=
      Nat.mul_lt_mul_of_pos_right hp hpos
    _ = pLow n i := by rw [pLow, Finset.prod_range_succ']; simp [mul_comm]

private theorem large_start {n i : ℕ} (hi : 1 ≤ i) (hp : (2 ^ n) ^ n < prime i) :
    pHigh n i < pLow n i := by
  refine products_lt_of_bound hp fun j _ => ?_
  have he : i + (n + 1) + j = (i + (j + 1)) + n := by omega
  rw [he]
  exact bertrand_steps (i + (j + 1)) n (by omega)

-- In row b, L is 2^(b+6). Each row gives four increasing primes in (2L, 3L].
private def windowPrimes (b : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ([(131, 137, 139, 149), (257, 263, 269, 271), (521, 523, 541, 547),
    (1031, 1033, 1039, 1049), (2053, 2063, 2069, 2081), (4099, 4111, 4127, 4129),
    (8209, 8219, 8221, 8231), (16411, 16417, 16421, 16427),
    (32771, 32779, 32783, 32789), (65537, 65539, 65543, 65551),
    (131101, 131111, 131113, 131129), (262147, 262151, 262153, 262187)] :
    List (ℕ × ℕ × ℕ × ℕ))[b]?.getD (0, 0, 0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window_certificate : ∀ b : Fin 12,
    let L := 2 ^ (b.val + 6)
    let (q₁, q₂, q₃, q₄) := windowPrimes b.val
    q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      2 * L < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧ q₄ ≤ 3 * L := by
  intro b
  fin_cases b <;> norm_num [windowPrimes]

private theorem four_steps {i : ℕ} (hi : 1 ≤ i)
    (hl : 64 ≤ prime i) (hu : prime i < 262144) : prime (i + 4) ≤ 3 * prime i := by
  let x := prime i
  let e := Nat.log 2 x
  have he₁ : 6 ≤ e := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have he₂ : e < 18 := Nat.log_lt_of_lt_pow (show x ≠ 0 by change prime i ≠ 0; omega) hu
  let b : Fin 12 := ⟨e - 6, by omega⟩
  let L := 2 ^ (b.val + 6)
  have he : b.val + 6 = e := by change e - 6 + 6 = e; omega
  have hL : L ≤ x := by
    dsimp only [L]
    rw [he]
    exact Nat.pow_log_le_self 2 (show x ≠ 0 by change prime i ≠ 0; omega)
  have hx : x < 2 * L := by
    dsimp only [L]
    rw [he, ← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  cases hrow : windowPrimes b.val with
  | mk q₁ rest =>
    obtain ⟨q₂, q₃, q₄⟩ := rest
    have hcert := window_certificate b
    dsimp only at hcert
    rw [hrow] at hcert
    obtain ⟨hp₁, hp₂, hp₃, hp₄, h₁, h₂, h₃, h₄, hlast⟩ := hcert
    have hs₁ : prime (i + 1) ≤ q₁ := next_le_of_prime hi hp₁ (hx.trans h₁)
    have hs₂ := next_le_of_prime (i := i + 1) (by omega) hp₂ (hs₁.trans_lt h₂)
    have hs₃ := next_le_of_prime (i := i + 1 + 1) (by omega) hp₃ (hs₂.trans_lt h₃)
    have hs₄ := next_le_of_prime (i := i + 1 + 1 + 1) (by omega) hp₄ (hs₃.trans_lt h₄)
    exact hs₄.trans (hlast.trans (Nat.mul_le_mul_left 3 hL))

private theorem medium_start {i : ℕ} (hi : 1 ≤ i)
    (hl : 81 < prime i) (hu : prime i ≤ 65536) : pHigh 4 i < pLow 4 i := by
  have hend : prime (i + 4) ≤ 3 * prime i := four_steps hi (by omega) (by omega)
  refine products_lt_of_bound (c := 3) (by norm_num; exact hl) fun j hj => ?_
  have hjl : 64 ≤ prime (i + (j + 1)) := (by omega : 64 ≤ prime i).trans
    (prime_mono (by omega : i ≤ i + (j + 1)))
  have hju : prime (i + (j + 1)) < 262144 :=
    (prime_mono (by omega : i + (j + 1) ≤ i + 4)).trans_lt (by omega)
  have he : i + (4 + 1) + j = i + (j + 1) + 4 := by omega
  rw [he]
  exact four_steps (by omega) hjl hju

-- Entry zero is a sentinel. The next thirty entries are the one-based primes.
private def smallPrime (k : ℕ) : ℕ :=
  ([0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] : List ℕ)[k]?.getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small_prime_certificate : ∀ k : Fin 31, 1 ≤ k.val →
    (smallPrime k.val).Prime ∧ Nat.count Nat.Prime (smallPrime k.val) = k.val - 1 := by
  decide

private theorem prime_eq_small {k : ℕ} (hl : 1 ≤ k) (hu : k < 31) :
    prime k = smallPrime k := by
  obtain ⟨hp, hc⟩ := small_prime_certificate ⟨k, hu⟩ hl
  simpa only [prime, hc] using Nat.nth_count hp

private def smallLow (n i : ℕ) : ℕ :=
  ∏ j ∈ range (n + 1), smallPrime (i + j)

private def smallHigh (n i : ℕ) : ℕ :=
  ∏ j ∈ range n, smallPrime (i + (n + 1) + j)

private theorem low_eq_small {n i : ℕ} (hi : 1 ≤ i) (hu : i + n < 31) :
    pLow n i = smallLow n i := by
  unfold pLow smallLow
  refine Finset.prod_congr rfl fun j hj => prime_eq_small (by omega) ?_
  have := Finset.mem_range.mp hj
  omega

private theorem high_eq_small {n i : ℕ} (hi : 1 ≤ i) (hu : i + 2 * n < 31) :
    pHigh n i = smallHigh n i := by
  unfold pHigh smallHigh
  refine Finset.prod_congr rfl fun j hj => prime_eq_small (by omega) ?_
  have := Finset.mem_range.mp hj
  omega

private theorem small_products {n i : ℕ} (hi : 1 ≤ i) (hu : i + 2 * n < 31) :
    pLow n i = smallLow n i ∧ pHigh n i = smallHigh n i :=
  ⟨low_eq_small hi (by omega), high_eq_small hi hu⟩

private theorem small_tail_two : ∀ i : Fin 7, 3 ≤ i.val → smallHigh 2 i < smallLow 2 i := by
  decide

private theorem small_tail_four : ∀ i : Fin 23, 6 ≤ i.val → smallHigh 4 i < smallLow 4 i := by
  decide

private theorem tail_two (i : ℕ) (hi : 3 ≤ i) : pHigh 2 i < pLow 2 i := by
  by_cases hp : 16 < prime i
  · exact large_start (n := 2) (by omega) hp
  · have h7 : prime 7 = 17 := (prime_eq_small (by decide) (by decide)).trans (by decide)
    have hidx : i < 7 := by
      by_contra! h
      have := prime_mono h
      omega
    obtain ⟨hl, hh⟩ := small_products (n := 2) (i := i) (by omega) (by omega)
    rw [hl, hh]
    exact small_tail_two ⟨i, hidx⟩ hi

private theorem tail_four (i : ℕ) (hi : 6 ≤ i) : pHigh 4 i < pLow 4 i := by
  by_cases hp : 65536 < prime i
  · exact large_start (n := 4) (by omega) hp
  · by_cases hm : 81 < prime i
    · exact medium_start (by omega) hm (by omega)
    · have h23 : prime 23 = 83 := (prime_eq_small (by decide) (by decide)).trans (by decide)
      have hidx : i < 23 := by
        by_contra! h
        have := prime_mono h
        omega
      obtain ⟨hl, hh⟩ := small_products (n := 4) (i := i) (by omega) (by omega)
      rw [hl, hh]
      exact small_tail_four ⟨i, hidx⟩ hi

private theorem least_crossing {n k : ℕ} (hk : 1 ≤ k) (hc : pHigh n k ≤ pLow n k)
    (hbefore : ∀ i, 1 ≤ i → i < k → pLow n i < pHigh n i) : a n = k := by
  have hm : k ∈ {i : ℕ | 1 ≤ i ∧ pHigh n i ≤ pLow n i} := ⟨hk, hc⟩
  unfold a
  apply le_antisymm (csInf_le' hm)
  apply le_csInf ⟨k, hm⟩
  intro i hi
  change 1 ≤ i ∧ pHigh n i ≤ pLow n i at hi
  exact le_of_not_gt fun h => (not_le_of_gt (hbefore i hi.1 h)) hi.2

private theorem before_two : ∀ i : Fin 3, 1 ≤ i.val → smallLow 2 i < smallHigh 2 i := by
  decide

private theorem before_four : ∀ i : Fin 6, 1 ≤ i.val → smallLow 4 i < smallHigh 4 i := by
  decide

private theorem a_two : a 2 = 3 := by
  refine least_crossing (by decide) (tail_two 3 le_rfl).le fun i hi hik => ?_
  obtain ⟨hl, hh⟩ := small_products (n := 2) hi (by omega)
  rw [hl, hh]
  exact before_two ⟨i, hik⟩ hi

private theorem a_four : a 4 = 6 := by
  refine least_crossing (by decide) (tail_four 6 le_rfl).le fun i hi hik => ?_
  obtain ⟨hl, hh⟩ := small_products (n := 4) hi (by omega)
  rw [hl, hh]
  exact before_four ⟨i, hik⟩ hi

private theorem low_two_two : pLow 2 2 = 105 :=
  (low_eq_small (by decide) (by decide)).trans (by decide)

private theorem high_two_two : pHigh 2 2 = 143 :=
  (high_eq_small (by decide) (by decide)).trans (by decide)

private theorem low_two_three : pLow 2 3 = 385 :=
  (low_eq_small (by decide) (by decide)).trans (by decide)

private theorem high_two_three : pHigh 2 3 = 221 :=
  (high_eq_small (by decide) (by decide)).trans (by decide)

private theorem low_four_five : pLow 4 5 = 1062347 :=
  (low_eq_small (by decide) (by decide)).trans (by decide)

private theorem high_four_five : pHigh 4 5 = 1363783 :=
  (high_eq_small (by decide) (by decide)).trans (by decide)

private theorem low_four_six : pLow 4 6 = 2800733 :=
  (low_eq_small (by decide) (by decide)).trans (by decide)

private theorem high_four_six : pHigh 4 6 = 2022161 :=
  (high_eq_small (by decide) (by decide)).trans (by decide)

end A341340Proof

open A341340Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a341340.main := by
  refine ⟨low_two_two, high_two_two, ?_, low_two_three, high_two_three, tail_two 3 le_rfl,
    tail_two, a_two, low_four_five, high_four_five, ?_, low_four_six, high_four_six,
    tail_four 6 le_rfl, tail_four, a_four⟩
  · rw [low_two_two, high_two_two]; decide
  · rw [low_four_five, high_four_five]; decide
