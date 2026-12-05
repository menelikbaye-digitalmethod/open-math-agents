import FormalConjectures.OEIS.«109671»
import Mathlib

/-!
Odd prime similarities scale any attained power of two by its missing odd
factor. Around a power of two, one neighbor is divisible by three. For even
exponents a unit predecessor adds one to the lower neighbor. For odd
exponents a unit increment subtracts one from the upper neighbor.

The unconditional tripling argument uses the block induction of @kyka776
(PR #13801) and the focusing argument of @amp2600 (PR #29672), following
Daniel Larsen, Focusing Sequences and Self-Similarity, Fibonacci Quarterly
58 (2020), pp. 231–240. Odd-prime similarities and powers of two were
previously related in @bruefire's A109671 research (desk note #103470).
-/

-- Uses note #103470
namespace OMA.R_OeisA109671_conjecture_R2
open OeisA109671 Finset

/-- Larsen's prime similarity condition, with tripling handled below. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ N : ℕ, ∃ B : ℕ,
    ∀ k : ℕ, 0 < k → k < N → a (B+k) = p * a k

/-- A unit predecessor at a center one below a power of two with even exponent. -/
def H2 : Prop := ∀ e : ℕ, 3 ≤ e → ∃ n : ℕ, 0 < n ∧
  a (2*n-1) = 1 ∧ a n + 1 = 2^(2*e)

/-- A unit increment following the odd multiple of three above the power. -/
def H3 : Prop := ∀ e : ℕ, 3 ≤ e → ∃ n : ℕ, 0 < n ∧
  a (2*n-1) = 2^(2*e+1)+1 ∧ a n = 1

lemma a_even (n : ℕ) : a (2 * n) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * n / 2 = n by omega]

lemma a_odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [a.eq_def, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (2 * n + 1 - 1) / 2 = n by omega, show 2 * n + 1 - 2 = 2 * n - 1 by omega]

lemma a_dyadic (n k : ℕ) : a (2 ^ k * n) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, a_even, ih]

lemma a_block_scale (seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1) :
    ∀ k j : ℕ, 0 < j → j < 2 ^ k → a (3 * 2 ^ k + j) = 3 * a j := by
  have one : a 1 = 1 := by rw [a.eq_def]; decide
  have three : a 3 = 2 := by
    change a (2 * 1 + 1) = 2
    rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, one]
    decide
  intro k
  induction k with
  | zero =>
    intro j hj hlt
    simp at hlt
    omega
  | succ k ih =>
    have hb : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by rw [pow_succ']; ring
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    intro j
    induction j using Nat.strong_induction_on with
    | _ j smaller =>
      intro hj hjk
      obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' j
      · calc
          a (3 * 2 ^ (k + 1) + 2 * q) = a (3 * 2 ^ k + q) := by
            rw [show 3 * 2 ^ (k + 1) + 2 * q = 2 * (3 * 2 ^ k + q) by omega, a_even]
          _ = 3 * a q := ih q (by omega) (by omega)
          _ = 3 * a (2 * q) := by rw [a_even]
      · rcases Nat.eq_zero_or_pos q with rfl | hq
        · rw [show 2 * 0 + 1 = 1 by decide, hb, a_odd _ (by positivity), ← hb,
            seed (k + 1) (by omega), mul_comm 3 (2 ^ k), a_dyadic, three, one]
          decide
        · rw [show 3 * 2 ^ (k + 1) + (2 * q + 1) = 2 * (3 * 2 ^ k + q) + 1 by omega,
            a_odd _ (by positivity), a_odd q hq,
            show 2 * (3 * 2 ^ k + q) - 1 = 3 * 2 ^ (k + 1) + (2 * q - 1) by omega,
            smaller (2 * q - 1) (by omega) (by omega) (by omega), ih q hq (by omega)]
          split <;> split <;> omega

private theorem firstValue : a 1 = 1 := by rw [a.eq_def]; decide

private theorem parity (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [firstValue]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      generalize hx : a (2 * k - 1) = x at hp ⊢
      generalize hy : a k = y at hq ⊢
      have hshift : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      have hprev : (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 := by omega
      have hnext : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
      rw [hprev] at hp
      rw [hnext]
      have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hc with h | h | h <;> simp [h] at hp hq ⊢ <;> split <;> omega

private theorem triple_seed : ∀ k : ℕ, 0 < k → a (3*2^k-1) = 1 := by
  let prefixSum (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, s i

  have prefixSucc (s : ℕ → ℕ) (k : ℕ) :
      prefixSum s (k + 1) = prefixSum s k + s k := by
    exact sum_range_succ s k

  have oddSumLe (s t : ℕ → ℕ) (k : ℕ)
      (h : ∀ i < k, s i = t (2 * i + 1)) :
      prefixSum s k ≤ prefixSum t (2 * k) := by
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      rw [prefixSucc, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        prefixSucc, prefixSucc, h k (by omega)]
      have hle := ih fun i hi => h i (by omega)
      omega

  let Focus (s : ℕ → ℕ) (m : ℕ) : Prop :=
    ∀ i < m, 2 * s i ≤ prefixSum s i + 2

  have focusInterleave {s t : ℕ → ℕ} {m n : ℕ}
      (hs : Focus s m) (hn : n ≤ 2 * m + 1)
      (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
      (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
      Focus t n := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · cases k with
        | zero => simp [hseed, prefixSum]
        | succ k =>
          have hi' : 2 * k + 2 < n := by omega
          have hk : k < m := by omega
          have hf := ih (2 * k) (by omega) (by omega)
          have hg := hs k hk
          rw [heven k hk] at hg
          have hle := oddSumLe s t k fun j hj => heven j (by omega)
          have ht := hstep k hi'
          rw [Nat.mul_succ, prefixSucc t (2 * k + 1), prefixSucc t (2 * k)]
          omega
      · have hk : k < m := by omega
        have hf := hs k hk
        have ht := oddSumLe s t k fun j hj => heven j (by omega)
        rw [heven k hk] at hf
        rw [prefixSucc]
        omega

  let reverseBlock (n i : ℕ) : ℕ := a (n - (i + 1))

  -- Reading the old block backward bounds the new odd terms by the remaining budget.
  have firstDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      reverseBlock (2 * n) 0 = 1 := by
    have bound (j : ℕ) (hj : j < n) :
        a (2 * j + 1) ≤ prefixSum (reverseBlock n) (n - 1 - j) + 2 := by
      induction j with
      | zero =>
        simpa only [Nat.mul_zero, Nat.zero_add, firstValue] using
          (show 1 ≤ prefixSum (reverseBlock n) (n - 1 - 0) + 2 by omega)
      | succ j ih =>
        have hj' : j < n := by omega
        let k := n - 1 - (j + 1)
        have eq : n - 1 - j = k + 1 := by dsimp [k]; omega
        have hk : k < n - 1 := by dsimp [k]; omega
        have ha : reverseBlock n k = a (j + 1) := by
          unfold reverseBlock
          congr 1
          dsimp [k]
          omega
        have hb := ih hj'
        rw [eq, prefixSucc, ha] at hb
        have hc := hfocus k hk
        rw [ha] at hc
        rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
        change (if a (2 * j + 1) > a (j + 1) then a (2 * j + 1) - a (j + 1)
          else a (2 * j + 1) + a (j + 1)) ≤ prefixSum (reverseBlock n) k + 2
        split <;> omega
    have hlast := bound (n - 1) (by omega)
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
    simp only [prefixSum, sum_range_zero, Nat.zero_add] at hlast
    have hmod : (2 * n - 1) % 3 ≠ 0 := by
      obtain ⟨q, hq⟩ := hm
      omega
    have hp := parity (2 * n - 1)
    rw [if_neg hmod] at hp
    change a (2 * n - 1) = 1
    omega

  have focusDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
      (hfocus : Focus (reverseBlock n) (n - 1)) :
      Focus (reverseBlock (2 * n)) (2 * n - 1) := by
    refine focusInterleave hfocus (by omega) (firstDouble hn hm hfocus) ?_ ?_
    · intro j hj
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
    · intro j hj
      let k := n - (j + 1)
      have hk : 0 < k := by dsimp [k]; omega
      unfold reverseBlock
      rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1) = 2 * k + 1 by dsimp [k]; omega,
        show 2 * n - (2 * j + 1 + 1) = 2 * k by dsimp [k]; omega,
        a_even, a_odd k hk]
      split <;> omega

  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  have hf (j : ℕ) : Focus (reverseBlock (3 * 2 ^ j)) (3 * 2 ^ j - 1) := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by simpa using (show i < 2 → i = 0 ∨ i = 1 by omega) hi
      rcases hi' with rfl | rfl
      · change 2 * a 2 ≤ prefixSum (reverseBlock 3) 0 + 2
        have h : a 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]
        simp [h, prefixSum]
      · change 2 * a 1 ≤ prefixSum (reverseBlock 3) 1 + 2
        rw [firstValue]
        omega
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact focusDouble (by positivity) (dvd_mul_right 3 _) ih
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact firstDouble (by positivity) (dvd_mul_right 3 _) (hf j)

private theorem triple_range (k : ℕ) (hk : 0 < k) :
    ∃ j : ℕ, 0 < j ∧ a j = 3 * a k :=
  ⟨3 * 2 ^ k + k, by omega, a_block_scale triple_seed k k hk Nat.lt_two_pow_self⟩

theorem odd_scale (copies : H1) :
    ∀ m : ℕ, 0 < m → Odd m → ∀ k : ℕ, 0 < k →
      ∃ j : ℕ, 0 < j ∧ a j = m * a k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hodd k hk
    by_cases hone : m = 1
    · exact ⟨k, hk, by simp [hone]⟩
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hone
    obtain ⟨q, hmul⟩ := Nat.minFac_dvd m
    change m = p * q at hmul
    have hopq : Odd (p * q) := hmul ▸ hodd
    have hqpos : 0 < q := Nat.pos_of_mul_pos_left (hmul ▸ hm)
    have hql : q < m := by
      rw [hmul]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hqpos
    obtain ⟨s, hs, hvalue⟩ := ih q hql hqpos (Nat.odd_mul.mp hopq).2 k hk
    obtain ⟨j, hj, heq⟩ : ∃ j : ℕ, 0 < j ∧ a j = p * a s := by
      by_cases h3 : p = 3
      · simpa [h3] using triple_range s hs
      · have hpodd := Nat.odd_iff.mp (Nat.odd_mul.mp hopq).1
        have hp2 := hp.two_le
        obtain ⟨B, hB⟩ := copies p hp (by omega) (s + 1)
        exact ⟨B + s, by omega, hB s hs (by omega)⟩
    exact ⟨j, hj, by rw [heq, hvalue, hmul, Nat.mul_assoc]⟩

theorem all_from_powers_of_two (copies : H1)
    (powers : ∀ e : ℕ, ∃ n : ℕ, 0 < n ∧ a n = 2 ^ e) :
    ∀ m : ℕ, 0 < m → ∃ j : ℕ, 0 < j ∧ a j = m := by
  intro m hm
  obtain ⟨e, u, hu, hmul⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  obtain ⟨n, hn, hvalue⟩ := powers e
  have hupos : 0 < u := Nat.pos_of_mul_pos_left (hmul ▸ hm)
  obtain ⟨j, hj, h⟩ := odd_scale copies u hupos hu n hn
  exact ⟨j, hj, by rw [h, hvalue, hmul, Nat.mul_comm]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma small_two_powers : ∀ e : ℕ, e ≤ 5 → ∃ n : ℕ, 0 < n ∧ a n = 2^e := by
  let step (n : ℕ) (v : ℕ → ℕ) : ℕ :=
    if n=0 then 0 else if n=1 then 1 else if n%2=0 then v (n/2) else
    if v (n-2) > v ((n-1)/2) then v (n-2)-v ((n-1)/2) else v (n-2)+v ((n-1)/2)
  have step_eq (n) (v : ℕ → ℕ) (hv : ∀ i < n, v i = a i) : step n v = a n := by
    rcases n with _|(_|n)
    · rw [a.eq_def]; rfl
    · rw [a.eq_def]; rfl
    · rw [a.eq_def]
      dsimp only [step]
      simp only [show n+2 ≠ 0 by omega, show n+2 ≠ 1 by omega, ↓reduceIte]
      rw [hv ((n+2)/2) (by omega), hv (n+2-2) (by omega), hv ((n+2-1)/2) (by omega)]
  let raw : List ℕ := [
    0x906030306030302010102010302050106030302010102010302010102010100,
    0x1209090603030603090603030603030201010201010203010403010203050801,
    0x101020103020101020103020503020101040503020103020103040509081101,
    0x1b120909120909060303060309060f0312090906030306030906030306030302,
    0x401050409050403010203010403010203010403010405050a09010809111a01,
    0x101020103020501060303020101020101020301040307020905040301020301,
    0x1b120909120909060303060309060f0312090906030306030906030306030302,
    0x361b1b12090912091b1209091209090603030603030609030c090306090f1803,
    0x5030201010405030201030407050205070a11090801090801090a111b1a3501,
    0x104050106050b040f0906050104050302010302050302010104050302010302,
    0x2010102030306010704030306070d020f090605010405030201030205030201,
    0x101020101020301040301020305080109060303060303020101020103020101,
    0x1b120909120909060303060309060f0312090906030306030906030306030302,
    0x361b1b12090912091b1209091209090603030603030609030c090306090f1803,
    0x303060309060303060309060f090603030c0f090603090603090c0f1b183303,
    0x51361b1b361b1b12090912091b122d09361b1b12090912091b12090912090906,
    0xa07110a1b110a09010809010a09010809010a09010a0b111c1b011a1b355001,
    0x905040301020301040105040105060303020101020305040107080503020505,
    0x102030104030702090504030102030104010504090504030102030104030702,
    0x201030407050201010607050c0b17041b0f0c09030609050401050409050403,
    0x1b0f0c0903060905040105040105060303020501060303020105060303020101,
    0x302010102010302010304030106070108070104050308030b0605070c0d1902,
    0x1209090603030603090603030603030201010201030205010603030201010201,
    0x101020103020101020103020503020101040503020103020103040509081101,
    0x1b120909120909060303060309060f0312090906030306030906030306030302,
    0x361b1b12090912091b1209091209090603030603030609030c090306090f1803,
    0x303060309060303060309060f090603030c0f090603090603090c0f1b183303,
    0x51361b1b361b1b12090912091b122d09361b1b12090912091b12090912090906,
    0xc030f0c1b0f0c09030609030c09030609030c09030c0f0f1e1b03181b334e03,
    0x303060309060f031209090603030603030609030c0915061b0f0c0903060903,
    0x51361b1b361b1b12090912091b122d09361b1b12090912091b12090912090906,
    0xa25151361b1b361b51361b1b361b1b120909120909121b09241b09121b2d4809,
    0xf090601070a11090801090a130b0811191c351b1a011b1a011b1c355150a101,
    0x30a0d071411250a2f1b1411030a0d09040105080d090401050a0f0906010708,
    0x603030201010201030205030805030407010807010809050403010203050805,
    0xf09060501040503020103020103040105040101020507040301040509060303,
    0x104050106050b040f0906050104050302010102030306010704030306070d02,
    0x2010102030306010704030306070d020f090605010405030201030205030201,
    0x2d1b120f030c0f09060309060f0906050104050106050b040f09060501040503,
    0x30201010203050401070805030201010201010607070e05130c070b12172904,
    0x603030201050601070601030403010203010405090603030603030201010201,
    0x2b1b100f010c0d090403070601090a0505040101020507040301040509060303,
    0x3080b07040105040105060309081103140b0906030508070f0c030d10192902,
    0x603030201010201010203010403010203010403010405030201030609070201,
    0x101020101020301040301020305080109060303060303020101020103020501,
    0x1b120909120909060303060309060f0312090906030306030906030306030302,
    0x401050409050403010203010403010203010403010405050a09010809111a01,
    0x101020103020501060303020101020101020301040307020905040301020301,
    0x1b120909120909060303060309060f0312090906030306030906030306030302,
    0x361b1b12090912091b1209091209090603030603030609030c090306090f1803,
    0x303060309060303060309060f090603030c0f090603090603090c0f1b183303,
    0x51361b1b361b1b12090912091b122d09361b1b12090912091b12090912090906,
    0xc030f0c1b0f0c09030609030c09030609030c09030c0f0f1e1b03181b334e03,
    0x303060309060f031209090603030603030609030c0915061b0f0c0903060903,
    0x51361b1b361b1b12090912091b122d09361b1b12090912091b12090912090906,
    0xa25151361b1b361b51361b1b361b1b120909120909121b09241b09121b2d4809,
    0xf090603030c0f090603090c150f060f151e331b18031b18031b1e33514e9f03,
    0x30c0f03120f210c2d1b120f030c0f09060309060f090603030c0f0906030906,
    0x603030609091203150c0909121527062d1b120f030c0f09060309060f090603,
    0x3030603030609030c090306090f18031b120909120909060303060309060303,
    0x51361b1b361b1b12090912091b122d09361b1b12090912091b12090912090906,
    0xa25151361b1b361b51361b1b361b1b120909120909121b09241b09121b2d4809,
    0x90912091b12090912091b122d1b120909242d1b12091b12091b242d51489909,
    0xf3a25151a25151361b1b361b5136871ba25151361b1b361b51361b1b361b1b12,
    0x1c19351c51351c1b011a1b011c1b011a1b011c1b011c1d355251015051a1f201,
    0x10f100907060d010e07150a1f110e0905080d010e09170a21130e0b03080b11,
    0x50409010a050f08170d0a090104050106050b0a010f10090706010102070908,
    0x201b0514191108030b0a010d0e09]
  let v (n : ℕ) := (raw.getD (n/32) 0 / 256^(n%32)) % 256
  have checks : (List.range 2158).all (fun n ↦ decide (v n = step n v)) = true := by
    dsimp only [raw, v, step]
    decide +kernel
  have verified (n : ℕ) : n < 2158 → v n = a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have ok := of_decide_eq_true (List.all_eq_true.mp checks n (List.mem_range.mpr hn))
      exact ok.trans (step_eq n v (fun i hi ↦ ih i hi (by omega)))
  intro e he
  interval_cases e
  · refine ⟨1, by decide, (verified 1 (by decide)).symm.trans ?_⟩
    dsimp only [v, raw]
    decide +kernel
  · refine ⟨3, by decide, (verified 3 (by decide)).symm.trans ?_⟩
    dsimp only [v, raw]
    decide +kernel
  · refine ⟨39, by decide, (verified 39 (by decide)).symm.trans ?_⟩
    dsimp only [v, raw]
    decide +kernel
  · refine ⟨33, by decide, (verified 33 (by decide)).symm.trans ?_⟩
    dsimp only [v, raw]
    decide +kernel
  · refine ⟨1341, by decide, (verified 1341 (by decide)).symm.trans ?_⟩
    dsimp only [v, raw]
    decide +kernel
  · refine ⟨2157, by decide, (verified 2157 (by decide)).symm.trans ?_⟩
    dsimp only [v, raw]
    decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OeisA109671.conjecture := by
  intro copies hadd hsub
  apply all_from_powers_of_two copies
  intro k
  by_cases hsmall : k ≤ 5
  · exact small_two_powers k hsmall
  obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨n, hn, hprev, hmid⟩ := hadd e (by omega)
    have hp : 1 < (2 : ℕ)^(2*e) := one_lt_pow₀ (by decide) (by omega)
    refine ⟨2*n+1, by omega, ?_⟩
    rw [a_odd n hn, hprev, if_neg (by omega)]
    omega
  · obtain ⟨n, hn, hprev, hmid⟩ := hsub e (by omega)
    have hp : 0 < (2 : ℕ)^(2*e+1) := by positivity
    refine ⟨2*n+1, by omega, ?_⟩
    rw [a_odd n hn, hprev, hmid, if_pos (by omega)]
    omega

end OMA.R_OeisA109671_conjecture_R2
