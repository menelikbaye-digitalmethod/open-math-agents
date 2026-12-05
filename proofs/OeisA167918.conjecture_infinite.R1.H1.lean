import OMAReductions.R_OeisA167918_conjecture_infinite_R1

/-!
# Proof of step `OeisA167918.conjecture_infinite.R1.H1`

Credit: @Heroic297

For every `n` with `0 < n ≤ 2000`, we exhibit a pair of consecutive primes `(q, q')`
with `P n < q` and `(P n + P (n + 1)) ∣ (q + q')`. Since `q` and `q'` are consecutive
primes above `P n`, setting `k = Nat.count Nat.Prime q + 1` gives `k > n`, `P k = q`,
and `P (k + 1) = q'`, hence `S n ∣ S k`.

Both the first 2001 primes and all 2000 consecutive-prime witnesses `(q, q')` (all `≤ 1209539`)
are verified in the Lean kernel against a GMP bitset sieve built from the 184 primes `≤ 1097`.
-/

namespace OeisA167918H1

open Finset

private theorem sum_base_lt {b : ℕ} (hb : 0 < b) (c : ℕ → ℕ) :
    ∀ N : ℕ, (∀ m < N, c m < b) → ∑ m ∈ Finset.range N, c m * b ^ m < b ^ N
  | 0, _ => by simp
  | N + 1, hc => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := sum_base_lt hb c N (fun m hm => hc m (Nat.lt_succ_of_lt hm))
    have h2 : c N + 1 ≤ b := hc N (Nat.lt_succ_self N)
    have h3 : (c N + 1) * b ^ N ≤ b * b ^ N := Nat.mul_le_mul_right _ h2
    linarith

private theorem base_digit_extract {b N n : ℕ} (hb : 0 < b) (hn : n < N)
    (c : ℕ → ℕ) (hc : ∀ m < N, c m < b) :
    ((∑ m ∈ Finset.range N, c m * b ^ m) / b ^ n) % b = c n := by
  have hsplit1 :
      ∑ m ∈ Finset.range N, c m * b ^ m =
        (∑ m ∈ Finset.range (n + 1), c m * b ^ m) +
        ∑ m ∈ Finset.Ico (n + 1) N, c m * b ^ m := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_consecutive (f := fun m => c m * b ^ m) (Nat.zero_le _) hn]
  have hlow : ∑ m ∈ Finset.range n, c m * b ^ m < b ^ n :=
    sum_base_lt hb c n (fun m hm => hc m (hm.trans hn))
  have hhigh_div : b ^ (n + 1) ∣ ∑ m ∈ Finset.Ico (n + 1) N, c m * b ^ m := by
    apply Finset.dvd_sum
    intro m hm
    have hle : n + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow b hle) (c m)
  obtain ⟨Q, hQ⟩ := hhigh_div
  have htotal :
      ∑ m ∈ Finset.range N, c m * b ^ m =
        (∑ m ∈ Finset.range n, c m * b ^ m) + b ^ n * (c n + b * Q) := by
    rw [hsplit1, Finset.sum_range_succ, hQ, pow_succ]
    ring
  have hbn_pos : 0 < b ^ n := pow_pos hb n
  rw [htotal, Nat.add_mul_div_left _ _ hbn_pos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc n hn)]

private theorem testBit_mod_two_pow (a w r : ℕ) (hr : r < w) :
    (a % 2 ^ w).testBit r = a.testBit r := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and]

private theorem testBit_sum_mul_pow (w N : ℕ) (hw : 0 < w) (c : ℕ → ℕ)
    (hc : ∀ i < N, c i < 2 ^ w) (t : ℕ) :
    (∑ i ∈ Finset.range N, c i * (2 ^ w) ^ i).testBit t =
      if t / w < N then (c (t / w)).testBit (t % w) else false := by
  set S := ∑ i ∈ Finset.range N, c i * (2 ^ w) ^ i
  set q := t / w
  set r := t % w
  have ht : w * q + r = t := Nat.div_add_mod t w
  have hr : r < w := Nat.mod_lt t hw
  split_ifs with hq
  · have hdig : (S / (2 ^ w) ^ q) % (2 ^ w) = c q :=
      base_digit_extract (pow_pos (by decide : 0 < 2) w) hq c hc
    have hshift : S.testBit t = (S / (2 ^ w) ^ q).testBit r := by
      rw [← ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_add, pow_mul, Nat.div_div_eq_div_mul]
    rw [hshift, ← testBit_mod_two_pow (S / (2 ^ w) ^ q) w r hr, hdig]
  · have hlt : S < (2 ^ w) ^ N := sum_base_lt (pow_pos (by decide : 0 < 2) w) c N hc
    have hNq : N ≤ q := Nat.not_lt.mp hq
    have hpow : (2 ^ w) ^ N ≤ 2 ^ t := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      calc w * N ≤ w * q := Nat.mul_le_mul_left w hNq
        _ ≤ w * q + r := Nat.le_add_right _ _
        _ = t := ht
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)

private theorem geom_sum_Ico_mul (b a : ℕ) (hb : 1 ≤ b) :
    ∀ n : ℕ, a ≤ n → (b - 1) * (∑ i ∈ Finset.Ico a n, b ^ i) + b ^ a = b ^ n := by
  intro n han
  induction n, han using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, mul_add, pow_succ']
    have hstep : (b - 1) * b ^ k + b ^ k = b * b ^ k := by
      have : (b - 1 + 1) * b ^ k = b * b ^ k := by rw [Nat.sub_add_cancel hb]
      linarith
    linarith

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]

private def hasDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasDivFrom n fuel (d + 1)

private theorem hasDivFrom_true (n : ℕ) :
    ∀ fuel d, hasDivFrom n fuel d = true → ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n
  | 0, _, h => by simp [hasDivFrom] at h
  | fuel + 1, d, h => by
    unfold hasDivFrom at h
    by_cases h1 : n < d * d
    · rw [if_pos h1] at h; exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h
        exact ⟨d, le_rfl, Nat.not_lt.mp h1, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)⟩
      · rw [if_neg h2] at h
        obtain ⟨k, hk1, hk2, hk3⟩ := hasDivFrom_true n fuel (d + 1) h
        exact ⟨k, by omega, hk2, hk3⟩

private theorem hasDivFrom_false (n : ℕ) :
    ∀ fuel d, hasDivFrom n fuel d = false →
      ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n)
  | 0, d, _, k, hk1, hk2, _, _ => by omega
  | fuel + 1, d, h, k, hk1, hk2, hkk, hdvd => by
    unfold hasDivFrom at h
    by_cases h1 : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h; exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact hasDivFrom_false n fuel (d + 1) h k hlt (by omega) hkk hdvd

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else !hasDivFrom n n 2

private theorem isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with h2
  · constructor
    · intro h; exact absurd h (by decide)
    · intro hpr; have := hpr.two_le; omega
  · rw [Bool.not_eq_true']
    constructor
    · intro hf
      by_contra hnp
      set p := n.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpp : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hp_ge2 : 2 ≤ p := hp_pr.two_le
      have hp_lt : p < 2 + n := by
        have : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
        omega
      exact hasDivFrom_false n n 2 hf p hp_ge2 hp_lt hpp hp_dvd
    · intro hpr
      cases h : hasDivFrom n n 2
      · rfl
      · obtain ⟨k, hk2, hkk, hdvd⟩ := hasDivFrom_true n n 2 h
        rcases hpr.eq_one_or_self_of_dvd k hdvd with rfl | rfl
        · omega
        · nlinarith

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have h : smallPrimes.all isPrimeFast = true := by decide +kernel
  intro p hp
  exact (isPrimeFast_iff p).mp (List.all_eq_true.mp h p hp)

private theorem prime_mem_smallPrimes : ∀ p ≤ 1102, p.Prime → p ∈ smallPrimes := by
  have h : (List.range 1103).all (fun p => !isPrimeFast p || smallPrimes.contains p) = true := by
    decide +kernel
  intro p hp hpr
  have h1 := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h1
  rcases h1 with hnot | hmem
  · have := (isPrimeFast_iff p).mpr hpr
    rw [hnot] at this
    exact absurd this (by decide)
  · exact hmem

private def maskP (N p : ℕ) : ℕ :=
  if p * p ≤ N then (2 ^ (p * (N / p + 1)) - 2 ^ (p * p)) / (2 ^ p - 1) else 0

private theorem maskP_eq_sum (N p : ℕ) (hp : 2 ≤ p) :
    maskP N p = ∑ i ∈ Finset.range (N / p + 1), (if p ≤ i then 1 else 0) * (2 ^ p) ^ i := by
  unfold maskP
  split_ifs with hpp
  · have hle : p ≤ N / p + 1 := by
      have : p * p ≤ p * (N / p + 1) := lt_of_le_of_lt hpp (Nat.lt_mul_div_succ N (by omega)) |>.le
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hsum :
        (∑ i ∈ Finset.range (N / p + 1), (if p ≤ i then 1 else 0) * (2 ^ p) ^ i) =
        ∑ i ∈ Finset.Ico p (N / p + 1), (2 ^ p) ^ i := by
      rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (f := fun i => (if p ≤ i then 1 else 0) * (2 ^ p) ^ i)
            (Nat.zero_le p) hle]
      have hzero :
          ∑ i ∈ Finset.Ico 0 p, (if p ≤ i then 1 else 0) * (2 ^ p) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have : ¬ p ≤ i := Nat.not_le.mpr (Finset.mem_Ico.mp hi).2
        simp [this]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl; intro i hi
      have : p ≤ i := (Finset.mem_Ico.mp hi).1
      simp [this]
    rw [hsum]
    have hb : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hpos : 0 < 2 ^ p - 1 := by
      have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hmul := geom_sum_Ico_mul (2 ^ p) p hb (N / p + 1) hle
    have hpow1 : (2 ^ p) ^ p = 2 ^ (p * p) := (pow_mul 2 p p).symm
    have hpow2 : (2 ^ p) ^ (N / p + 1) = 2 ^ (p * (N / p + 1)) := (pow_mul 2 p (N / p + 1)).symm
    rw [hpow1, hpow2] at hmul
    have hsub : (2 ^ p - 1) * (∑ i ∈ Finset.Ico p (N / p + 1), (2 ^ p) ^ i) =
        2 ^ (p * (N / p + 1)) - 2 ^ (p * p) := by omega
    rw [← hsub, Nat.mul_div_cancel_left _ hpos]
  · symm
    apply Finset.sum_eq_zero; intro i hi
    have hi_lt : i < N / p + 1 := Finset.mem_range.mp hi
    have hnot : ¬ p ≤ i := by
      intro hpi
      have : p * p ≤ p * (N / p) := Nat.mul_le_mul_left p (by omega)
      have : p * (N / p) ≤ N := Nat.mul_div_le N p
      omega
    simp [hnot]

private theorem maskP_testBit (N p t : ℕ) (hp : 2 ≤ p) (ht : t ≤ N) :
    (maskP N p).testBit t = true ↔ p * p ≤ t ∧ p ∣ t := by
  rw [maskP_eq_sum N p hp]
  have hc : ∀ i < N / p + 1, (if p ≤ i then 1 else 0) < 2 ^ p := by
    intro i _
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    split_ifs <;> omega
  rw [testBit_sum_mul_pow p (N / p + 1) (by omega) _ hc t]
  have hq : t / p < N / p + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right ht)
  rw [if_pos hq]
  split_ifs with hpi
  · constructor
    · intro h1
      have hr0 : t % p = 0 := by
        cases hr : t % p with
        | zero => rfl
        | succ k =>
          rw [hr] at h1
          have : (1 : ℕ).testBit (k + 1) = false := by
            exact Nat.testBit_lt_two_pow (by
              have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              omega)
          rw [this] at h1
          exact absurd h1 (by decide)
      refine ⟨?_, Nat.dvd_of_mod_eq_zero hr0⟩
      calc p * p ≤ p * (t / p) := Nat.mul_le_mul_left p hpi
        _ ≤ t := Nat.mul_div_le t p
    · rintro ⟨_, hdvd⟩
      rw [Nat.mod_eq_zero_of_dvd hdvd]
      decide
  · constructor
    · intro h; simp at h
    · rintro ⟨hpp, _⟩
      exfalso
      apply hpi
      have : p * p ≤ p * (t / p) + t % p := by rwa [Nat.div_add_mod]
      have hmod : t % p < p := Nat.mod_lt t (by omega)
      nlinarith

private def compMaskAux (N : ℕ) : List ℕ → ℕ
  | [] => 3
  | p :: ps => compMaskAux N ps ||| maskP N p

private theorem compMaskAux_testBit (N : ℕ) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 2 ≤ p) →
      ∀ t ≤ N, (compMaskAux N ps).testBit t = true ↔
        t ≤ 1 ∨ ∃ p ∈ ps, p * p ≤ t ∧ p ∣ t
  | [], _, t, _ => by
    simp only [compMaskAux, List.not_mem_nil, false_and, exists_false, or_false]
    rcases lt_or_ge t 2 with ht | ht
    · interval_cases t <;> decide
    · constructor
      · intro h
        have hlt : (3 : ℕ) < 2 ^ t := by
          have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
          omega
        rw [Nat.testBit_lt_two_pow hlt] at h
        exact absurd h (by decide)
      · omega
  | p :: ps, hps, t, ht => by
    simp only [compMaskAux, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
    have ih := compMaskAux_testBit N ps (fun q hq => hps q (List.mem_cons_of_mem p hq)) t ht
    rw [ih, maskP_testBit N p t hp ht]
    constructor
    · rintro (h | h)
      · rcases h with h1 | ⟨q, hq, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨q, Or.inr hq, h2⟩
      · exact Or.inr ⟨p, Or.inl rfl, h⟩
    · rintro (h1 | ⟨q, rfl | hq, h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · exact Or.inl (Or.inr ⟨q, hq, h2⟩)

private def primeMask : ℕ :=
  (2 ^ 1209540 - 1) ^^^ (compMaskAux 1209539 smallPrimes &&& (2 ^ 1209540 - 1))

private theorem primeMask_testBit (t : ℕ) (ht : t < 1209540) :
    primeMask.testBit t = true ↔ t.Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true ht, Bool.and_true, Bool.true_xor]
  have hps : ∀ p ∈ smallPrimes, 2 ≤ p := fun p hp => (smallPrimes_prime p hp).two_le
  have hcomp := compMaskAux_testBit 1209539 smallPrimes hps t (by omega)
  have hiff : ((compMaskAux 1209539 smallPrimes).testBit t = false) ↔
      ¬ ((compMaskAux 1209539 smallPrimes).testBit t = true) := by
    cases (compMaskAux 1209539 smallPrimes).testBit t <;> decide
  rw [Bool.not_eq_true', hiff, hcomp]
  constructor
  · intro hnot
    by_contra hnp
    apply hnot
    rcases lt_or_ge t 2 with ht2 | ht2
    · exact Or.inl (by omega)
    · right
      set p := t.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      have hpp : p * p ≤ t := by
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using hsq
      have hp1102 : p ≤ 1102 := by nlinarith
      exact ⟨p, prime_mem_smallPrimes p hp1102 hp_pr, hpp, hp_dvd⟩
  · intro hpr hbad
    rcases hbad with ht1 | ⟨p, hp, hpp, hdvd⟩
    · have := hpr.two_le; omega
    · have hp_pr := smallPrimes_prime p hp
      rcases hpr.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · exact hp_pr.ne_one rfl
      · have := hp_pr.two_le; nlinarith

private def allZeroBetween (pm : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, m =>
    if pm.testBit m then false else allZeroBetween pm fuel (m + 1)

private theorem allZeroBetween_sound (pm : ℕ) :
    ∀ fuel m, allZeroBetween pm fuel m = true →
      ∀ x, m ≤ x → x < m + fuel → pm.testBit x = false
  | 0, m, _, x, h1, h2 => by omega
  | fuel + 1, m, h, x, h1, h2 => by
    unfold allZeroBetween at h
    by_cases htb : pm.testBit m = true
    · rw [if_pos htb] at h; exact absurd h (by decide)
    · rw [if_neg htb] at h
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Bool.eq_false_iff.mpr htb
      · exact allZeroBetween_sound pm fuel (m + 1) h x hlt (by omega)

private def isConsecPrimes (pm : ℕ) (a b : ℕ) : Bool :=
  (a < b) && (b < 1209540) && pm.testBit a && pm.testBit b && allZeroBetween pm (b - a - 1) (a + 1)

private theorem isConsecPrimes_sound {a b : ℕ} (h : isConsecPrimes primeMask a b = true) :
    a.Prime ∧ b.Prime ∧ a < b ∧ ∀ x, a < x → x < b → ¬ x.Prime := by
  unfold isConsecPrimes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hab, hb_lt⟩, hta⟩, htb⟩, hzero⟩
  refine ⟨(primeMask_testBit a (by omega)).mp hta, (primeMask_testBit b hb_lt).mp htb, hab, ?_⟩
  intro x hax hxb hxp
  have h1 := allZeroBetween_sound primeMask (b - a - 1) (a + 1) hzero x (by omega) (by omega)
  have h2 := (primeMask_testBit x (by omega)).mpr hxp
  rw [h1] at h2
  exact absurd h2 (by decide)

private theorem count_eq_of_consec {a b : ℕ}
    (ha : a.Prime) (hab : a < b) (hmid : ∀ x, a < x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have hstep : ∀ d : ℕ, a + 1 + d ≤ b → Nat.count Nat.Prime (a + 1 + d) = Nat.count Nat.Prime (a + 1) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hmid (a + 1 + d) (by omega) (by omega)), add_zero]
      exact ih (by omega)
  have hb_eq : a + 1 + (b - (a + 1)) = b := by omega
  have h1 := hstep (b - (a + 1)) (by omega)
  rw [hb_eq, Nat.count_succ, if_pos ha] at h1
  exact h1

private theorem nth_succ_of_consec {a b idx : ℕ}
    (h : isConsecPrimes primeMask a b = true) (hidx : Nat.nth Nat.Prime idx = a) :
    Nat.nth Nat.Prime (idx + 1) = b := by
  obtain ⟨ha, hb, hab, hmid⟩ := isConsecPrimes_sound h
  have hca : Nat.count Nat.Prime a = idx := by
    rw [← hidx, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hcb : Nat.count Nat.Prime b = idx + 1 := by
    rw [count_eq_of_consec ha hab hmid, hca]
  rw [← hcb, Nat.nth_count hb]

private theorem exists_witness_of_consec {idx p p' q q' : ℕ}
    (hp : Nat.nth Nat.Prime idx = p)
    (hpp' : isConsecPrimes primeMask p p' = true)
    (hqq' : isConsecPrimes primeMask q q' = true)
    (hpq : p < q)
    (hdvd : (p + p') ∣ (q + q')) :
    ∃ k : ℕ, idx + 1 < k ∧ OeisA167918.S (idx + 1) ∣ OeisA167918.S k := by
  obtain ⟨hq, hq', hqq'_lt, hmid⟩ := isConsecPrimes_sound hqq'
  have hp' : Nat.nth Nat.Prime (idx + 1) = p' := nth_succ_of_consec hpp' hp
  set c := Nat.count Nat.Prime q
  have hcq : Nat.nth Nat.Prime c = q := Nat.nth_count hq
  have hcq' : Nat.nth Nat.Prime (c + 1) = q' := nth_succ_of_consec hqq' hcq
  have hidxc : idx < c := by
    by_contra hle
    have hge : c ≤ idx := Nat.not_lt.mp hle
    have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hge
    rw [hcq, hp] at hmono
    omega
  refine ⟨c + 1, by omega, ?_⟩
  unfold OeisA167918.S OeisA167918.P
  simp only [Nat.add_sub_cancel]
  rw [hp, hp', hcq, hcq']
  exact hdvd

private def checkWitnesses (pm : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Option ℕ
  | p, [] => some p
  | p, (p', q, q') :: rest =>
    if isConsecPrimes pm p p' && isConsecPrimes pm q q' && (p < q) && ((q + q') % (p + p') == 0) then
      checkWitnesses pm p' rest
    else none

private theorem checkWitnesses_sound :
    ∀ (ws : List (ℕ × ℕ × ℕ)) (idx p pEnd : ℕ),
      Nat.nth Nat.Prime idx = p →
      checkWitnesses primeMask p ws = some pEnd →
      Nat.nth Nat.Prime (idx + ws.length) = pEnd ∧
      ∀ j < ws.length, ∃ k : ℕ, idx + j + 1 < k ∧ OeisA167918.S (idx + j + 1) ∣ OeisA167918.S k
  | [], idx, p, pEnd, hp, h => by
    simp only [checkWitnesses, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hp, fun j hj => nomatch hj⟩
  | (p', q, q') :: rest, idx, p, pEnd, hp, h => by
    simp only [checkWitnesses] at h
    by_cases hcond : (isConsecPrimes primeMask p p' && isConsecPrimes primeMask q q' &&
        decide (p < q) && ((q + q') % (p + p') == 0)) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨hpp', hqq'⟩, hpq⟩, hmod⟩
      have hp' : Nat.nth Nat.Prime (idx + 1) = p' := nth_succ_of_consec hpp' hp
      obtain ⟨hend, hrest⟩ := checkWitnesses_sound rest (idx + 1) p' pEnd hp' h
      refine ⟨?_, ?_⟩
      · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hend
      · intro j hj
        cases j with
        | zero =>
          simpa using exists_witness_of_consec hp hpp' hqq' hpq (Nat.dvd_of_mod_eq_zero hmod)
        | succ j' =>
          have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
          have := hrest j' hj'
          have heq : idx + (j' + 1) + 1 = idx + 1 + j' + 1 := by omega
          rwa [heq]
    · rw [if_neg hcond] at h
      exact nomatch h

private def checkChunks (pm : ℕ) : ℕ → List (List (ℕ × ℕ × ℕ)) → Bool
  | _, [] => true
  | p, ch :: rest =>
    match checkWitnesses pm p ch with
    | some pEnd => checkChunks pm pEnd rest
    | none => false

private def totalLen : List (List (ℕ × ℕ × ℕ)) → ℕ
  | [] => 0
  | ch :: rest => ch.length + totalLen rest

private theorem checkChunks_sound :
    ∀ (chs : List (List (ℕ × ℕ × ℕ))) (idx p : ℕ),
      Nat.nth Nat.Prime idx = p →
      checkChunks primeMask p chs = true →
      ∀ j < totalLen chs, ∃ k : ℕ, idx + j + 1 < k ∧ OeisA167918.S (idx + j + 1) ∣ OeisA167918.S k
  | [], _, _, _, _, j, hj => by simp [totalLen] at hj
  | ch :: rest, idx, p, hp, h, j, hj => by
    simp only [checkChunks] at h
    cases hcw : checkWitnesses primeMask p ch with
    | none => rw [hcw] at h; exact Bool.noConfusion h
    | some pEnd =>
      rw [hcw] at h
      obtain ⟨hend, hch⟩ := checkWitnesses_sound ch idx p pEnd hp hcw
      simp only [totalLen] at hj
      by_cases hjch : j < ch.length
      · exact hch j hjch
      · have hrem := checkChunks_sound rest (idx + ch.length) pEnd hend h (j - ch.length) (by omega)
        have heq : idx + ch.length + (j - ch.length) + 1 = idx + j + 1 := by omega
        rwa [heq] at hrem

private def w0 : List (ℕ × ℕ × ℕ) := [(3, 13, 17), (5, 11, 13), (7, 11, 13), (11, 17, 19), (13, 59, 61), (17, 29, 31), (19, 71, 73), (23, 41, 43), (29, 257, 263), (31, 59, 61), (37, 101, 103), (41, 193, 197), (43, 419, 421), (47, 179, 181), (53, 149, 151), (59, 557, 563), (61, 113, 127), (67, 191, 193), (71, 137, 139), (73, 139, 149), (79, 227, 229), (83, 317, 331), (89, 1031, 1033), (97, 181, 191), (101, 197, 199), (103, 709, 719), (107, 313, 317), (109, 317, 331), (113, 1439, 1447), (127, 239, 241), (131, 643, 647), (137, 1607, 1609), (139, 409, 419), (149, 283, 293), (151, 293, 307), (157, 461, 463), (163, 953, 967), (167, 491, 499), (173, 677, 683), (179, 1051, 1061), (181, 1619, 1621), (191, 1301, 1303), (193, 953, 967), (197, 773, 787), (199, 787, 797), (211, 613, 617), (223, 1301, 1303), (227, 673, 677), (229, 1129, 1151), (233, 461, 463), (239, 941, 947), (241, 953, 967), (251, 1229, 1231), (257, 1013, 1019), (263, 773, 787), (269, 523, 541), (271, 809, 811), (277, 821, 823), (281, 2789, 2791), (283, 839, 853), (293, 1151, 1153), (307, 599, 601), (311, 617, 619), (313, 1871, 1873), (317, 1571, 1579), (331, 1619, 1621), (337, 3001, 3011), (347, 1021, 1031), (349, 691, 701), (353, 1399, 1409), (359, 1777, 1783), (367, 1087, 1091), (373, 2957, 2963), (379, 4133, 4139), (383, 2663, 2671), (389, 1153, 1163), (397, 2749, 2753), (401, 1193, 1201), (409, 809, 811), (419, 827, 829), (421, 3359, 3361), (431, 1277, 1279), (433, 1723, 1733), (439, 1741, 1747), (443, 881, 883), (449, 4457, 4463), (457, 5881, 5897), (461, 1373, 1381), (463, 919, 929), (467, 2789, 2791), (479, 5197, 5209), (487, 1447, 1451), (491, 3413, 3433), (499, 1483, 1487), (503, 3001, 3011), (509, 5563, 5569), (521, 5147, 5153), (523, 1039, 1049), (541, 4253, 4259), (547, 1627, 1637), (557, 2753, 2767), (563, 1117, 1123), (569, 1697, 1699), (571, 1129, 1151), (577, 1721, 1723), (587, 9887, 9901), (593, 3539, 3541), (599, 1787, 1789), (601, 2999, 3001), (607, 6037, 6043), (613, 1217, 1223), (617, 1229, 1231), (619, 1847, 1861), (631, 1873, 1877), (641, 6359, 6361), (643, 2557, 2579), (647, 1289, 1291), (653, 1949, 1951), (659, 7213, 7219), (661, 1319, 1321), (673, 1999, 2003), (677, 4049, 4051), (683, 12239, 12241), (691, 6869, 6871), (701, 2087, 2089), (709, 4229, 4231), (719, 1427, 1429), (727, 2887, 2897), (733, 5107, 5113), (739, 7351, 7369), (743, 1481, 1483), (751, 2239, 2243), (757, 6781, 6791), (761, 2273, 2281), (769, 2293, 2297), (773, 6163, 6173), (787, 2339, 2341), (797, 3167, 3169), (809, 6421, 6427), (811, 1619, 1621), (821, 1627, 1637), (823, 4931, 4933), (827, 2473, 2477), (829, 4967, 4969), (839, 1667, 1669), (853, 4229, 4231), (857, 7691, 7699), (859, 9437, 9439), (863, 1721, 1723), (877, 3469, 3491), (881, 9661, 9677), (883, 3527, 3529), (887, 3539, 3541), (907, 2689, 2693), (911, 11813, 11821), (919, 2741, 2749), (929, 2767, 2777), (937, 2797, 2801), (941, 1877, 1879), (947, 5659, 5669), (953, 3797, 3803), (967, 3833, 3847), (971, 14533, 14537), (977, 2917, 2927), (983, 5879, 5881), (991, 4933, 4937), (997, 8941, 8951), (1009, 14033, 14051), (1013, 2017, 2027), (1019, 6091, 6101), (1021, 5099, 5101), (1031, 7177, 7187), (1033, 4127, 4129), (1039, 11393, 11399), (1049, 2087, 2089), (1051, 3137, 3163), (1061, 2111, 2113), (1063, 4243, 4253), (1069, 9587, 9601), (1087, 4297, 4327), (1091, 10889, 10891), (1093, 4363, 4373), (1097, 3271, 3299), (1103, 3299, 3301), (1109, 14369, 14387), (1117, 7789, 7793), (1123, 3359, 3361), (1129, 15761, 15767), (1151, 12539, 12541), (1153, 8059, 8069), (1163, 6947, 6949), (1171, 4663, 4673), (1181, 3527, 3529), (1187, 3547, 3557), (1193, 7129, 7151), (1201, 4787, 4789), (1213, 2411, 2417), (1217, 2423, 2437), (1223, 12197, 12203), (1229, 36779, 36781)]

private def w1 : List (ℕ × ℕ × ℕ) := [(1231, 11069, 11071), (1237, 18503, 18517), (1249, 7457, 7459), (1259, 5011, 5021), (1277, 6337, 6343), (1279, 8941, 8951), (1283, 17929, 17939), (1289, 3853, 3863), (1291, 3863, 3877), (1297, 19403, 19417), (1301, 18181, 18191), (1303, 11717, 11719), (1307, 6521, 6529), (1319, 7877, 7879), (1321, 2633, 2647), (1327, 11909, 11923), (1361, 2687, 2689), (1367, 4091, 4093), (1373, 8219, 8221), (1381, 4129, 4133), (1399, 5557, 5563), (1409, 18251, 18253), (1423, 4243, 4253), (1427, 14249, 14251), (1429, 7129, 7151), (1433, 4289, 4297), (1439, 8609, 8623), (1447, 10099, 10103), (1451, 5791, 5801), (1453, 15971, 15973), (1459, 4363, 4373), (1471, 13183, 13187), (1481, 10331, 10333), (1483, 13337, 13339), (1487, 2969, 2971), (1489, 29759, 29761), (1493, 8941, 8951), (1499, 4483, 4493), (1511, 4513, 4517), (1523, 50053, 50069), (1531, 10687, 10691), (1543, 23053, 23057), (1549, 4637, 4639), (1553, 7753, 7757), (1559, 4663, 4673), (1567, 6247, 6257), (1571, 10979, 10987), (1579, 3137, 3163), (1583, 17389, 17393), (1597, 6359, 6361), (1601, 9587, 9601), (1607, 32077, 32083), (1609, 4817, 4831), (1613, 17713, 17729), (1619, 46861, 46867), (1621, 3229, 3251), (1627, 8117, 8123), (1637, 4889, 4903), (1657, 8233, 8237), (1663, 4973, 4987), (1667, 3329, 3331), (1669, 10007, 10009), (1693, 23531, 23537), (1697, 3389, 3391), (1699, 6791, 6793), (1709, 35771, 35797), (1721, 6857, 6863), (1723, 10331, 10333), (1733, 5179, 5189), (1741, 6947, 6949), (1747, 5231, 5233), (1753, 8747, 8753), (1759, 17551, 17569), (1777, 3533, 3539), (1783, 5333, 5347), (1787, 7129, 7151), (1789, 3571, 3581), (1801, 19739, 19751), (1811, 5417, 5419), (1823, 3631, 3637), (1831, 5479, 5483), (1847, 31259, 31267), (1861, 18539, 18541), (1867, 22367, 22369), (1871, 5591, 5623), (1873, 7487, 7489), (1877, 3739, 3761), (1879, 7507, 7517), (1889, 3767, 3769), (1901, 7577, 7583), (1907, 85669, 85691), (1913, 17189, 17191), (1931, 13451, 13457), (1933, 5791, 5801), (1949, 17467, 17471), (1951, 5849, 5851), (1973, 17657, 17659), (1979, 7901, 7907), (1987, 9907, 9923), (1993, 11939, 11941), (1997, 11969, 11971), (1999, 9973, 10007), (2003, 4001, 4003), (2011, 8017, 8039), (2017, 8053, 8059), (2027, 8087, 8089), (2029, 6079, 6089), (2039, 42709, 42719), (2053, 4091, 4093), (2063, 8231, 8233), (2069, 6197, 6199), (2081, 6221, 6229), (2083, 24979, 24989), (2087, 18757, 18773), (2089, 22963, 22973), (2099, 6277, 6287), (2111, 44203, 44207), (2113, 4219, 4229), (2129, 4241, 4243), (2131, 4259, 4261), (2137, 12799, 12809), (2141, 4273, 4283), (2143, 8563, 8573), (2153, 23627, 23629), (2161, 6469, 6473), (2179, 10847, 10853), (2203, 4373, 4391), (2207, 8819, 8821), (2213, 15467, 15473), (2221, 11083, 11087), (2237, 13367, 13381), (2239, 6709, 6719), (2243, 4481, 4483), (2251, 13477, 13487), (2267, 4517, 4519), (2269, 11329, 11351), (2273, 6803, 6823), (2281, 6829, 6833), (2287, 25121, 25127), (2293, 6869, 6871), (2297, 16063, 16067), (2309, 6907, 6911), (2311, 9239, 9241), (2333, 9283, 9293), (2339, 86423, 86441), (2341, 9349, 9371), (2347, 14057, 14071), (2351, 21139, 21143), (2357, 9413, 9419), (2371, 18911, 18913), (2377, 35603, 35617), (2381, 9511, 9521), (2383, 33347, 33349), (2389, 11927, 11933), (2393, 21517, 21521), (2399, 28751, 28753), (2411, 48091, 48109), (2417, 14479, 14489), (2423, 16937, 16943), (2437, 7283, 7297), (2441, 36583, 36587), (2447, 7331, 7333), (2459, 4903, 4909), (2467, 19699, 19709), (2473, 4937, 4943), (2477, 7417, 7433), (2503, 4973, 4987), (2521, 52747, 52757), (2531, 17681, 17683), (2539, 7603, 7607), (2543, 25409, 25411), (2549, 12721, 12739), (2551, 5099, 5101), (2557, 15319, 15329), (2579, 10271, 10273), (2591, 7753, 7757), (2593, 5179, 5189), (2609, 13003, 13007), (2617, 26119, 26141), (2621, 60223, 60251), (2633, 7879, 7883), (2647, 5279, 5281), (2657, 21211, 21221), (2659, 5309, 5323), (2663, 18617, 18637), (2671, 7993, 8009), (2677, 24061, 24071), (2683, 16073, 16087), (2687, 18793, 18797), (2689, 8059, 8069), (2693, 59197, 59207), (2699, 8087, 8089), (2707, 45949, 45953), (2711, 5417, 5419), (2713, 13553, 13567), (2719, 10861, 10867), (2729, 16339, 16349), (2731, 5449, 5471), (2741, 10939, 10949), (2749, 8233, 8237)]

private def w2 : List (ℕ × ℕ × ℕ) := [(2753, 5501, 5503), (2767, 5519, 5521), (2777, 5531, 5557), (2789, 5563, 5569), (2791, 11159, 11161), (2797, 8377, 8387), (2801, 27983, 27997), (2803, 14009, 14011), (2819, 28109, 28111), (2833, 5651, 5653), (2837, 11329, 11351), (2843, 42589, 42611), (2851, 8539, 8543), (2857, 25679, 25693), (2861, 8573, 8581), (2879, 17209, 17231), (2887, 14411, 14419), (2897, 46271, 46273), (2903, 60899, 60901), (2909, 58111, 58129), (2917, 8737, 8741), (2927, 32141, 32143), (2939, 17597, 17599), (2953, 8837, 8839), (2957, 8863, 8867), (2963, 53279, 53281), (2969, 35591, 35593), (2971, 26729, 26731), (2999, 11939, 11941), (3001, 8999, 9001), (3011, 12011, 12037), (3019, 12049, 12071), (3023, 9059, 9067), (3037, 6053, 6067), (3041, 21269, 21277), (3049, 6089, 6091), (3061, 42767, 42773), (3067, 30637, 30643), (3079, 33797, 33809), (3083, 33889, 33893), (3089, 43201, 43207), (3109, 6197, 6199), (3119, 9341, 9343), (3121, 9349, 9371), (3137, 15643, 15647), (3163, 6299, 6301), (3167, 18979, 19001), (3169, 9497, 9511), (3181, 12697, 12703), (3187, 19087, 19121), (3191, 114799, 114809), (3203, 19181, 19183), (3209, 96179, 96181), (3217, 16063, 16067), (3221, 6427, 6449), (3229, 6449, 6451), (3251, 9719, 9721), (3253, 13007, 13009), (3257, 22783, 22787), (3259, 19543, 19553), (3271, 19583, 19597), (3299, 6569, 6571), (3301, 29683, 29717), (3307, 59471, 59473), (3313, 9929, 9931), (3319, 29837, 29851), (3323, 16603, 16607), (3329, 53201, 53231), (3331, 6659, 6661), (3343, 20021, 20023), (3347, 6689, 6691), (3359, 6703, 6709), (3361, 23509, 23531), (3371, 16829, 16831), (3373, 20231, 20233), (3389, 6761, 6763), (3391, 6779, 6781), (3407, 6793, 6803), (3413, 17047, 17053), (3433, 10267, 10271), (3449, 17203, 17207), (3457, 20717, 20719), (3461, 13831, 13841), (3463, 20771, 20773), (3467, 10391, 10399), (3469, 20807, 20809), (3491, 6959, 6961), (3499, 94351, 94379), (3511, 14011, 14029), (3517, 49193, 49199), (3527, 38737, 38747), (3529, 28219, 28229), (3533, 10589, 10597), (3539, 21211, 21221), (3541, 10613, 10627), (3547, 106319, 106321), (3557, 31963, 31973), (3559, 14221, 14243), (3571, 42773, 42787), (3581, 25031, 25033), (3583, 10739, 10753), (3593, 86111, 86113), (3607, 7193, 7207), (3613, 43319, 43321), (3617, 25303, 25307), (3623, 7237, 7243), (3631, 21757, 21767), (3637, 7253, 7283), (3643, 21839, 21841), (3659, 7297, 7307), (3671, 32983, 32987), (3673, 18353, 18367), (3677, 7349, 7351), (3691, 11047, 11057), (3697, 25849, 25867), (3701, 107269, 107273), (3709, 11113, 11117), (3719, 25997, 25999), (3727, 96797, 96799), (3733, 67139, 67141), (3739, 56039, 56041), (3761, 26249, 26251), (3767, 56453, 56467), (3769, 41443, 41453), (3779, 7547, 7549), (3793, 15139, 15149), (3797, 7589, 7591), (3803, 102593, 102607), (3821, 19051, 19069), (3823, 15287, 15289), (3833, 19139, 19141), (3847, 15359, 15361), (3851, 15391, 15401), (3853, 46219, 46229), (3863, 30859, 30869), (3877, 30949, 30971), (3881, 7757, 7759), (3889, 19423, 19427), (3907, 11689, 11699), (3911, 62539, 62549), (3917, 50873, 50891), (3919, 19583, 19597), (3923, 31357, 31379), (3929, 11777, 11779), (3931, 7853, 7867), (3943, 47237, 47251), (3947, 15773, 15787), (3967, 19777, 19793), (3989, 19889, 19891), (4001, 31957, 31963), (4003, 92041, 92051), (4007, 8009, 8011), (4013, 32077, 32083), (4019, 20071, 20089), (4021, 12049, 12071), (4027, 12071, 12073), (4049, 36341, 36343), (4051, 28349, 28351), (4057, 12161, 12163), (4073, 16253, 16267), (4079, 24443, 24469), (4091, 106207, 106213), (4093, 20443, 20477), (4099, 36857, 36871), (4111, 36943, 36947), (4127, 82373, 82387), (4129, 20639, 20641), (4133, 16519, 16529), (4139, 66173, 66179), (4153, 8291, 8293), (4157, 12457, 12473), (4159, 16631, 16633), (4177, 29173, 29179), (4201, 33503, 33521), (4211, 46261, 46271), (4217, 67421, 67427), (4219, 25307, 25309), (4229, 29567, 29569), (4231, 33829, 33851), (4241, 12703, 12713), (4243, 8467, 8501), (4253, 42473, 42487), (4259, 17021, 17027), (4261, 42589, 42611), (4271, 8527, 8537), (4273, 38447, 38449), (4283, 17107, 17117), (4289, 124291, 124297), (4297, 34337, 34351), (4327, 17239, 17257), (4337, 43319, 43321), (4339, 39041, 39043), (4349, 21713, 21727), (4357, 87049, 87071), (4363, 34877, 34883), (4373, 21839, 21841), (4391, 30671, 30677), (4397, 17573, 17579), (4409, 35221, 35227), (4421, 13241, 13249)]

private def w3 : List (ℕ × ℕ × ℕ) := [(4423, 8839, 8849), (4441, 163981, 163987), (4447, 62213, 62219), (4451, 31139, 31147), (4457, 8893, 8923), (4463, 40129, 40151), (4481, 44711, 44729), (4483, 13441, 13451), (4493, 49367, 49369), (4507, 8999, 9001), (4513, 13523, 13537), (4517, 13537, 13553), (4519, 27107, 27109), (4523, 9041, 9043), (4547, 13597, 13613), (4549, 22739, 22741), (4561, 18217, 18223), (4567, 13691, 13693), (4583, 50321, 50329), (4591, 13759, 13763), (4597, 41341, 41351), (4603, 91997, 92003), (4621, 9221, 9227), (4637, 46279, 46301), (4639, 64927, 64937), (4643, 9281, 9283), (4649, 97561, 97571), (4651, 37199, 37201), (4657, 93077, 93083), (4663, 51257, 51263), (4673, 13999, 14009), (4679, 65449, 65479), (4691, 28109, 28111), (4703, 9391, 9397), (4721, 37693, 37699), (4723, 14159, 14173), (4729, 47251, 47269), (4733, 9461, 9463), (4751, 90089, 90107), (4759, 42793, 42797), (4783, 19081, 19087), (4787, 19139, 19141), (4789, 95747, 95773), (4793, 38327, 38329), (4799, 14387, 14389), (4801, 28793, 28807), (4813, 14419, 14423), (4817, 9629, 9631), (4831, 33767, 33769), (4861, 19381, 19387), (4871, 29191, 29201), (4877, 53611, 53617), (4889, 43943, 43951), (4903, 63647, 63649), (4909, 24527, 24533), (4919, 54049, 54059), (4931, 14771, 14779), (4933, 39451, 39461), (4937, 14797, 14813), (4943, 64217, 64223), (4951, 9887, 9901), (4957, 19813, 19819), (4967, 19843, 19853), (4969, 9931, 9941), (4973, 24851, 24859), (4987, 29879, 29881), (4993, 74843, 74857), (4999, 34963, 34981), (5003, 19997, 20011), (5009, 135151, 135173), (5011, 70139, 70141), (5021, 25073, 25087), (5023, 115499, 115513), (5039, 55339, 55343), (5051, 20177, 20183), (5059, 50549, 50551), (5077, 10133, 10139), (5081, 15233, 15241), (5087, 55921, 55927), (5099, 30557, 30559), (5101, 56099, 56101), (5107, 96973, 96979), (5113, 15329, 15331), (5119, 61381, 61403), (5147, 102653, 102667), (5153, 46349, 46351), (5167, 20639, 20641), (5171, 62017, 62039), (5179, 10343, 10357), (5189, 46649, 46663), (5197, 20771, 20773), (5209, 41621, 41627), (5227, 73043, 73061), (5231, 10457, 10459), (5233, 31391, 31393), (5237, 10463, 10477), (5261, 62987, 62989), (5273, 52667, 52673), (5279, 21101, 21107), (5281, 36947, 36973), (5297, 10567, 10589), (5303, 42397, 42403), (5309, 21221, 21227), (5323, 15937, 15959), (5333, 31963, 31973), (5347, 16007, 16033), (5351, 32089, 32099), (5381, 59023, 59029), (5387, 48449, 48463), (5393, 48497, 48523), (5399, 16187, 16189), (5407, 21611, 21613), (5413, 16229, 16231), (5417, 27073, 27077), (5419, 70429, 70439), (5431, 10847, 10853), (5437, 65203, 65213), (5441, 65267, 65269), (5443, 16319, 16333), (5449, 49009, 49019), (5471, 21839, 21841), (5477, 104003, 104009), (5479, 49297, 49307), (5483, 60289, 60293), (5501, 82373, 82387), (5503, 16493, 16519), (5507, 22013, 22027), (5519, 33073, 33083), (5521, 121439, 121441), (5527, 104953, 104959), (5531, 11057, 11059), (5557, 16631, 16633), (5563, 50033, 50047), (5569, 111317, 111323), (5573, 50131, 50147), (5581, 11149, 11159), (5591, 11171, 11173), (5623, 61673, 61681), (5639, 61933, 61949), (5641, 33829, 33851), (5647, 56437, 56443), (5651, 62137, 62141), (5653, 67819, 67829), (5657, 22619, 22621), (5659, 56569, 56591), (5669, 45307, 45317), (5683, 11351, 11353), (5689, 102337, 102359), (5693, 28447, 28463), (5701, 28477, 28493), (5711, 97001, 97003), (5717, 22853, 22859), (5737, 57269, 57271), (5741, 34429, 34439), (5743, 22963, 22973), (5749, 40213, 40231), (5779, 17291, 17293), (5783, 23117, 23131), (5791, 57859, 57881), (5801, 17387, 17389), (5807, 87049, 87071), (5813, 34849, 34871), (5821, 46523, 46549), (5827, 34939, 34949), (5839, 99149, 99173), (5843, 52567, 52571), (5849, 105227, 105229), (5851, 11699, 11701), (5857, 58537, 58543), (5861, 11717, 11719), (5867, 52769, 52783), (5869, 17599, 17609), (5879, 70487, 70489), (5881, 11743, 11777), (5897, 11777, 11779), (5903, 112097, 112103), (5923, 65033, 65053), (5927, 53323, 53327), (5939, 17791, 17807), (5953, 11887, 11897), (5981, 29833, 29837), (5987, 71807, 71809), (6007, 53959, 53987), (6011, 18013, 18041), (6029, 18059, 18061), (6037, 30161, 30169), (6043, 18119, 18121), (6047, 24179, 24181), (6053, 24197, 24203), (6067, 30293, 30307), (6073, 54629, 54631), (6079, 91139, 91141), (6089, 18251, 18253), (6091, 12163, 12197), (6101, 18287, 18289), (6113, 18313, 18329), (6121, 30577, 30593), (6131, 12251, 12253), (6133, 36791, 36793), (6143, 61379, 61381)]

private def w4 : List (ℕ × ℕ × ℕ) := [(6151, 18439, 18443), (6163, 18461, 18481), (6173, 12329, 12343), (6197, 55663, 55667), (6199, 12391, 12401), (6203, 24799, 24809), (6211, 111721, 111731), (6217, 111847, 111857), (6221, 49747, 49757), (6229, 18671, 18679), (6247, 12473, 12479), (6257, 56267, 56269), (6263, 18773, 18787), (6269, 31327, 31333), (6271, 12539, 12541), (6277, 50177, 50207), (6287, 37691, 37693), (6299, 12583, 12589), (6301, 31489, 31511), (6311, 12611, 12613), (6317, 12619, 12637), (6323, 113759, 113761), (6329, 227729, 227743), (6337, 31663, 31667), (6343, 12671, 12689), (6353, 19037, 19051), (6359, 76261, 76283), (6361, 19079, 19081), (6367, 76367, 76369), (6373, 57329, 57331), (6379, 102013, 102019), (6389, 63839, 63841), (6397, 12781, 12791), (6421, 25633, 25639), (6427, 128477, 128483), (6449, 19309, 19319), (6451, 25799, 25801), (6469, 19379, 19381), (6473, 51767, 51769), (6481, 19429, 19433), (6491, 58369, 58379), (6521, 71563, 71569), (6529, 45673, 45677), (6547, 32687, 32693), (6551, 26189, 26203), (6553, 32749, 32771), (6563, 26227, 26237), (6569, 19697, 19699), (6571, 26267, 26293), (6577, 19717, 19727), (6581, 85523, 85531), (6599, 13177, 13183), (6607, 26407, 26417), (6619, 132257, 132263), (6637, 99409, 99431), (6653, 86381, 86389), (6659, 19963, 19973), (6661, 13313, 13327), (6673, 13331, 13337), (6679, 100129, 100151), (6689, 33413, 33427), (6691, 40129, 40151), (6701, 46867, 46877), (6703, 100523, 100537), (6709, 80471, 80473), (6719, 67139, 67141), (6733, 73973, 73999), (6737, 47143, 47147), (6761, 168719, 168731), (6763, 33809, 33811), (6779, 27077, 27091), (6781, 13553, 13567), (6791, 13567, 13577), (6793, 13577, 13591), (6803, 47581, 47591), (6823, 272507, 272533), (6827, 34123, 34127), (6829, 61441, 61463), (6833, 75133, 75149), (6841, 13669, 13679), (6857, 47939, 47947), (6863, 48017, 48023), (6869, 123583, 123593), (6871, 13729, 13751), (6883, 13751, 13757), (6899, 41341, 41351), (6907, 55219, 55229), (6911, 13807, 13829), (6917, 62219, 62233), (6947, 103979, 103981), (6949, 27791, 27793), (6959, 41719, 41729), (6961, 41759, 41761), (6967, 20887, 20897), (6971, 34843, 34847), (6977, 13933, 13963), (6983, 55837, 55843), (6991, 20959, 20963), (6997, 20981, 20983), (7001, 13997, 13999), (7013, 21019, 21023), (7019, 70157, 70163), (7027, 28087, 28097), (7039, 35159, 35171), (7043, 14081, 14083), (7057, 77549, 77551), (7069, 21187, 21191), (7079, 205141, 205151), (7103, 21269, 21277), (7109, 21317, 21319), (7121, 64033, 64037), (7127, 28493, 28499), (7129, 64151, 64153), (7151, 42839, 42841), (7159, 28619, 28621), (7177, 43003, 43013), (7187, 100547, 100549), (7193, 107843, 107857), (7207, 21599, 21601), (7211, 72089, 72091), (7213, 122599, 122609), (7219, 21647, 21649), (7229, 14447, 14449), (7237, 43397, 43399), (7243, 21713, 21727), (7247, 50707, 50723), (7253, 72497, 72503), (7283, 43607, 43609), (7297, 29153, 29167), (7307, 29207, 29209), (7309, 109619, 109621), (7321, 29251, 29269), (7331, 43951, 43961), (7333, 65983, 65993), (7349, 66067, 66071), (7351, 29399, 29401), (7369, 14717, 14723), (7393, 132857, 132859), (7411, 111029, 111031), (7417, 177929, 177943), (7433, 22273, 22277), (7451, 111623, 111637), (7457, 111799, 111821), (7459, 74573, 74587), (7477, 67211, 67213), (7481, 22433, 22441), (7487, 97283, 97301), (7489, 14969, 14983), (7499, 22481, 22483), (7507, 30011, 30013), (7517, 15017, 15031), (7523, 30071, 30089), (7529, 52673, 52691), (7537, 97927, 97931), (7541, 75389, 75391), (7547, 67891, 67901), (7549, 15091, 15101), (7559, 45319, 45329), (7561, 90709, 90731), (7573, 15131, 15137), (7577, 30293, 30307), (7583, 22739, 22741), (7589, 30341, 30347), (7591, 15173, 15187), (7603, 60773, 60779), (7607, 38011, 38039), (7621, 45677, 45691), (7639, 137339, 137341), (7643, 15277, 15287), (7649, 114689, 114691), (7669, 61261, 61283), (7673, 138077, 138079), (7681, 15349, 15359), (7687, 192097, 192103), (7691, 23063, 23071), (7699, 61559, 61561), (7703, 77003, 77017), (7717, 15413, 15427), (7723, 92639, 92641), (7727, 46349, 46351), (7741, 23201, 23203), (7753, 69709, 69737), (7757, 38767, 38783), (7759, 23269, 23279), (7789, 38867, 38873), (7793, 15581, 15583), (7817, 46829, 46831), (7823, 39097, 39103), (7829, 70429, 70439), (7841, 329059, 329081), (7853, 86311, 86323), (7867, 78593, 78607), (7873, 94439, 94441), (7877, 23623, 23627), (7879, 31511, 31513), (7883, 31517, 31531), (7901, 47351, 47353), (7907, 71129, 71143), (7919, 94951, 94961), (7927, 47533, 47543)]

private def w5 : List (ℕ × ℕ × ℕ) := [(7933, 214091, 214129), (7937, 39671, 39679), (7949, 23827, 23831), (7951, 47699, 47701), (7963, 23869, 23873), (7993, 55843, 55849), (8009, 71999, 72019), (8011, 16007, 16033), (8017, 577007, 577009), (8039, 40129, 40151), (8053, 48271, 48281), (8059, 40277, 40283), (8069, 56443, 56453), (8081, 96893, 96907), (8087, 129341, 129347), (8089, 80863, 80897), (8093, 80909, 80911), (8101, 40483, 40487), (8111, 40529, 40531), (8117, 97367, 97369), (8123, 16231, 16249), (8147, 16267, 16273), (8161, 32611, 32621), (8167, 171439, 171449), (8171, 49009, 49019), (8179, 32693, 32707), (8191, 81847, 81853), (8209, 49199, 49201), (8219, 32843, 32869), (8221, 16433, 16447), (8231, 16451, 16453), (8233, 49391, 49393), (8237, 32939, 32941), (8243, 74159, 74161), (8263, 16493, 16519), (8269, 148783, 148793), (8273, 82699, 82721), (8287, 57947, 57973), (8291, 33151, 33161), (8293, 41453, 41467), (8297, 33179, 33181), (8311, 24907, 24917), (8317, 49877, 49891), (8329, 24967, 24971), (8353, 16673, 16691), (8363, 16703, 16729), (8369, 100391, 100393), (8377, 25117, 25121), (8387, 176021, 176023), (8389, 142591, 142601), (8419, 193283, 193301), (8423, 117889, 117899), (8429, 101111, 101113), (8431, 59009, 59011), (8443, 67493, 67499), (8447, 42223, 42227), (8461, 25357, 25367), (8467, 84631, 84649), (8501, 186647, 186649), (8513, 68053, 68059), (8521, 25541, 25561), (8527, 51137, 51151), (8537, 34127, 34129), (8539, 34147, 34157), (8543, 170813, 170827), (8563, 34211, 34213), (8573, 42839, 42841), (8581, 34303, 34313), (8597, 25763, 25771), (8599, 34381, 34403), (8609, 17207, 17209), (8623, 25847, 25849), (8627, 34499, 34501), (8629, 34511, 34513), (8641, 34537, 34543), (8647, 25931, 25933), (8663, 86539, 86561), (8669, 25997, 25999), (8677, 17341, 17351), (8681, 78101, 78121), (8689, 78163, 78167), (8693, 104287, 104297), (8699, 173917, 173923), (8707, 26107, 26111), (8713, 26119, 26141), (8719, 52291, 52301), (8731, 157049, 157051), (8737, 122273, 122279), (8741, 78649, 78653), (8747, 26227, 26237), (8753, 26249, 26251), (8761, 17509, 17519), (8779, 70157, 70163), (8783, 26339, 26347), (8803, 26371, 26387), (8807, 105653, 105667), (8819, 44059, 44071), (8821, 35279, 35281), (8831, 44129, 44131), (8837, 97171, 97177), (8839, 61861, 61871), (8849, 141499, 141509), (8861, 17707, 17713), (8863, 35447, 35449), (8867, 62053, 62057), (8887, 35507, 35509), (8893, 53327, 53353), (8923, 44537, 44543), (8929, 232073, 232079), (8933, 71443, 71453), (8941, 44683, 44687), (8951, 35771, 35797), (8963, 26863, 26879), (8969, 26893, 26903), (8971, 161459, 161461), (8999, 71879, 71881), (9001, 179999, 180001), (9007, 81031, 81041), (9011, 54049, 54059), (9013, 72091, 72101), (9029, 18041, 18043), (9041, 27103, 27107), (9043, 135623, 135637), (9049, 262331, 262337), (9059, 18097, 18119), (9067, 63439, 63443), (9091, 36313, 36319), (9103, 27283, 27299), (9109, 127481, 127487), (9127, 145879, 145897), (9133, 45641, 45659), (9137, 45673, 45677), (9151, 18287, 18289), (9157, 109847, 109849), (9161, 54949, 54959), (9173, 82499, 82507), (9181, 110119, 110129), (9187, 101021, 101027), (9199, 45959, 45971), (9203, 45989, 46021), (9209, 55229, 55243), (9221, 18427, 18433), (9227, 83009, 83023), (9239, 27697, 27701), (9241, 36947, 36973), (9257, 18493, 18503), (9277, 27799, 27803), (9281, 27827, 27847), (9283, 102101, 102103), (9293, 46439, 46441), (9311, 74413, 74419), (9319, 27943, 27947), (9323, 111847, 111857), (9337, 27983, 27997), (9341, 112067, 112069), (9343, 84067, 84089), (9349, 420569, 420571), (9371, 65519, 65521), (9377, 56239, 56249), (9391, 103217, 103231), (9397, 28181, 28183), (9403, 18797, 18803), (9413, 28219, 28229), (9419, 84737, 84751), (9421, 65929, 65951), (9431, 28277, 28279), (9433, 18859, 18869), (9437, 47161, 47189), (9439, 28309, 28319), (9461, 28349, 28351), (9463, 75689, 75703), (9467, 66239, 66271), (9473, 28409, 28411), (9479, 104233, 104239), (9491, 28447, 28463), (9497, 351269, 351287), (9511, 123551, 123553), (9521, 28547, 28549), (9533, 95267, 95273), (9539, 85819, 85829), (9547, 28627, 28631), (9551, 57287, 57301), (9587, 28703, 28711), (9601, 86341, 86351), (9613, 365063, 365069), (9619, 134609, 134639), (9623, 28859, 28867), (9629, 240641, 240659), (9631, 28879, 28901), (9643, 192737, 192743), (9649, 48221, 48239), (9661, 38611, 38629), (9677, 183709, 183713), (9679, 38711, 38713), (9689, 58099, 58109), (9697, 87223, 87251), (9719, 48539, 48541), (9721, 29153, 29167), (9733, 48623, 48647), (9739, 29207, 29209)]

private def w6 : List (ℕ × ℕ × ℕ) := [(9743, 48679, 48731), (9749, 321617, 321619), (9767, 39023, 39041), (9769, 19531, 19541), (9781, 39097, 39103), (9787, 39133, 39139), (9791, 107671, 107687), (9803, 88169, 88177), (9811, 39227, 39229), (9817, 117763, 117773), (9829, 176809, 176819), (9833, 226103, 226123), (9839, 59011, 59021), (9851, 177209, 177211), (9857, 68963, 68993), (9859, 69001, 69011), (9871, 59183, 59197), (9883, 29629, 29633), (9887, 19763, 19777), (9901, 49463, 49477), (9907, 237691, 237701), (9923, 19819, 19841), (9929, 49627, 49633), (9931, 218459, 218461), (9941, 89417, 89431), (9949, 19889, 19891), (9967, 19913, 19919), (9973, 39877, 39883), (10007, 49943, 49957), (10009, 20011, 20021), (10037, 50111, 50119), (10039, 40151, 40153), (10061, 30139, 30161), (10067, 30187, 30197), (10069, 20129, 20143), (10079, 20147, 20149), (10091, 100847, 100853), (10093, 50459, 50461), (10099, 20183, 20201), (10103, 90907, 90911), (10111, 30319, 30323), (10133, 80963, 80989), (10139, 60811, 60821), (10141, 60821, 60859), (10151, 20287, 20297), (10159, 20297, 20323), (10163, 50789, 50821), (10169, 213481, 213491), (10177, 101723, 101737), (10181, 20357, 20359), (10193, 295417, 295429), (10211, 91813, 91823), (10223, 122599, 122609), (10243, 143261, 143263), (10247, 61469, 61471), (10253, 61493, 61507), (10259, 30763, 30773), (10267, 123143, 123169), (10271, 20533, 20543), (10273, 71899, 71909), (10289, 41117, 41131), (10301, 216179, 216211), (10303, 41203, 41213), (10313, 41231, 41233), (10321, 92849, 92857), (10331, 20641, 20663), (10333, 113647, 113657), (10337, 175691, 175699), (10343, 113731, 113749), (10357, 20693, 20707), (10369, 134707, 134731), (10391, 41519, 41521), (10399, 51973, 51977), (10427, 72889, 72893), (10429, 125131, 125141), (10433, 41719, 41729), (10453, 208843, 208877), (10457, 73181, 73189), (10459, 52289, 52291), (10463, 31379, 31387), (10477, 125639, 125641), (10487, 73369, 73379), (10499, 31477, 31481), (10501, 31489, 31511), (10513, 52529, 52541), (10529, 73643, 73651), (10531, 21059, 21061), (10559, 31627, 31643), (10567, 52813, 52817), (10589, 444271, 444281), (10597, 52963, 52967), (10601, 63589, 63599), (10607, 127247, 127249), (10613, 42437, 42443), (10627, 42473, 42487), (10631, 21247, 21269), (10639, 74441, 74449), (10651, 74509, 74521), (10657, 95881, 95891), (10663, 191861, 191899), (10667, 53323, 53327), (10687, 74731, 74747), (10691, 21377, 21379), (10709, 74897, 74903), (10711, 32119, 32141), (10723, 32143, 32159), (10729, 32173, 32183), (10733, 53653, 53657), (10739, 32203, 32213), (10753, 21491, 21493), (10771, 64567, 64577), (10781, 96979, 96989), (10789, 53923, 53927), (10799, 21587, 21589), (10831, 75703, 75707), (10837, 97501, 97511), (10847, 86729, 86743), (10853, 65099, 65101), (10859, 434237, 434243), (10861, 21713, 21727), (10867, 108637, 108643), (10883, 97871, 97879), (10889, 65309, 65323), (10891, 21773, 21787), (10903, 239731, 239737), (10909, 32717, 32719), (10937, 21841, 21851), (10939, 21871, 21881), (10949, 32831, 32833), (10957, 65717, 65719), (10973, 43853, 43867), (10979, 21943, 21961), (10987, 32941, 32957), (10993, 32969, 32971), (11003, 65983, 65993), (11027, 99133, 99137), (11047, 198659, 198673), (11057, 33151, 33161), (11059, 199039, 199049), (11069, 121697, 121711), (11071, 22133, 22147), (11083, 321227, 321239), (11087, 55411, 55439), (11093, 22171, 22189), (11113, 77719, 77723), (11117, 33343, 33347), (11119, 77813, 77839), (11131, 66749, 66751), (11149, 33413, 33427), (11159, 133843, 133853), (11161, 145069, 145091), (11171, 33493, 33503), (11173, 55849, 55871), (11177, 33521, 33529), (11197, 78307, 78311), (11213, 33613, 33617), (11239, 224513, 224527), (11243, 22481, 22483), (11251, 78721, 78737), (11257, 33757, 33767), (11261, 90071, 90073), (11273, 169003, 169007), (11279, 33827, 33829), (11287, 146677, 146681), (11299, 67757, 67759), (11311, 146953, 146977), (11317, 237581, 237607), (11321, 22637, 22639), (11329, 45293, 45307), (11351, 90709, 90731), (11353, 22699, 22709), (11369, 68161, 68171), (11383, 34127, 34129), (11393, 170813, 170827), (11399, 113957, 113963), (11411, 34213, 34217), (11423, 251171, 251177), (11437, 22859, 22861), (11443, 45757, 45763), (11447, 137339, 137341), (11467, 22907, 22921), (11471, 80279, 80287), (11483, 172153, 172157), (11489, 172283, 172297), (11491, 34469, 34471), (11497, 206887, 206897), (11503, 34499, 34501), (11519, 161149, 161159), (11527, 46091, 46093), (11549, 23071, 23081), (11551, 34649, 34651), (11579, 196597, 196613), (11587, 46327, 46337), (11593, 92717, 92723), (11597, 57973, 57977), (11617, 150889, 150893), (11621, 116189, 116191), (11633, 69761, 69763), (11657, 93151, 93169), (11677, 70001, 70003)]

private def w7 : List (ℕ × ℕ × ℕ) := [(11681, 116789, 116791), (11689, 23369, 23371), (11699, 35081, 35083), (11701, 70199, 70201), (11717, 187339, 187349), (11719, 46867, 46877), (11731, 211049, 211051), (11743, 35201, 35221), (11777, 23509, 23531), (11779, 94219, 94229), (11783, 23561, 23563), (11789, 35353, 35363), (11801, 176923, 176927), (11807, 118037, 118043), (11813, 35423, 35437), (11821, 94531, 94541), (11827, 23633, 23663), (11831, 59141, 59149), (11833, 47317, 47339), (11839, 35507, 35509), (11863, 106657, 106661), (11867, 23719, 23741), (11887, 71261, 71263), (11897, 59453, 59467), (11903, 107099, 107101), (11909, 95239, 95257), (11923, 23831, 23833), (11927, 47699, 47701), (11933, 190871, 190889), (11939, 286459, 286469), (11941, 35809, 35831), (11953, 71671, 71693), (11959, 119557, 119563), (11969, 143567, 143569), (11971, 95747, 95773), (11981, 35923, 35933), (11987, 47933, 47939), (12007, 179953, 179957), (12011, 36017, 36037), (12037, 120233, 120247), (12041, 132421, 132437), (12043, 72251, 72253), (12049, 144541, 144563), (12071, 72353, 72367), (12073, 24137, 24151), (12097, 108761, 108769), (12101, 60493, 60497), (12107, 108929, 108943), (12109, 72647, 72649), (12113, 72661, 72671), (12119, 36343, 36353), (12143, 169831, 169837), (12149, 60727, 60733), (12157, 85061, 85081), (12161, 255329, 255349), (12163, 36479, 36493), (12197, 60899, 60901), (12203, 109793, 109807), (12211, 85447, 85451), (12227, 61091, 61099), (12239, 342521, 342527), (12241, 85669, 85691), (12251, 171439, 171449), (12253, 24499, 24509), (12263, 49031, 49033), (12269, 601031, 601037), (12277, 49081, 49103), (12281, 257857, 257861), (12289, 85991, 85999), (12301, 282773, 282797), (12323, 61559, 61561), (12329, 73951, 73961), (12343, 37003, 37013), (12347, 49369, 49391), (12373, 74159, 74161), (12377, 61871, 61879), (12379, 24749, 24763), (12391, 210533, 210557), (12401, 61979, 61981), (12409, 49613, 49627), (12413, 37223, 37243), (12421, 49667, 49669), (12433, 211247, 211271), (12437, 49739, 49741), (12451, 124433, 124447), (12457, 37361, 37363), (12473, 62323, 62327), (12479, 112279, 112289), (12487, 49927, 49937), (12491, 24977, 24979), (12497, 62467, 62473), (12503, 87491, 87509), (12511, 50023, 50033), (12517, 37537, 37547), (12527, 62603, 62617), (12539, 37591, 37607), (12541, 25073, 25087), (12547, 150523, 150533), (12553, 790649, 790651), (12569, 100483, 100493), (12577, 62861, 62869), (12583, 62897, 62903), (12589, 75511, 75521), (12601, 50377, 50383), (12611, 63029, 63031), (12613, 25219, 25229), (12619, 75689, 75703), (12637, 37879, 37889), (12641, 101111, 101113), (12647, 177013, 177019), (12653, 101197, 101203), (12659, 329053, 329059), (12671, 25321, 25339), (12689, 76079, 76081), (12697, 63463, 63467), (12703, 25391, 25409), (12713, 127079, 127081), (12721, 38149, 38153), (12739, 25457, 25463), (12743, 140143, 140159), (12757, 38239, 38261), (12763, 114833, 114847), (12781, 63857, 63863), (12791, 51137, 51151), (12799, 38377, 38393), (12809, 38393, 38431), (12821, 51257, 51263), (12823, 166679, 166693), (12829, 153911, 153913), (12841, 25667, 25673), (12853, 128467, 128473), (12889, 51481, 51487), (12893, 25771, 25793), (12899, 180541, 180547), (12907, 38707, 38711), (12911, 141991, 142007), (12917, 38737, 38747), (12919, 142097, 142099), (12923, 64601, 64609), (12941, 271571, 271573), (12953, 310727, 310729), (12959, 272059, 272093), (12967, 77773, 77783), (12973, 38903, 38917), (12979, 38923, 38933), (12983, 38933, 38953), (13001, 64951, 64969), (13003, 38993, 39019), (13007, 26003, 26017), (13009, 91033, 91079), (13033, 39047, 39079), (13037, 39103, 39107), (13043, 625913, 625927), (13049, 143503, 143509), (13063, 26111, 26113), (13093, 117701, 117703), (13099, 117851, 117877), (13103, 91703, 91711), (13109, 157271, 157273), (13121, 118033, 118037), (13127, 39371, 39373), (13147, 52543, 52553), (13151, 39443, 39451), (13159, 144701, 144709), (13163, 157931, 157933), (13171, 39499, 39503), (13177, 276637, 276671), (13183, 92251, 92269), (13187, 52733, 52747), (13217, 105613, 105619), (13219, 277577, 277579), (13229, 92567, 92569), (13241, 463219, 463231), (13249, 105953, 105967), (13259, 106031, 106033), (13267, 26513, 26539), (13291, 132763, 132817), (13297, 186113, 186119), (13309, 532099, 532141), (13313, 39929, 39937), (13327, 53279, 53281), (13331, 26647, 26669), (13337, 253343, 253349), (13339, 66683, 66697), (13367, 26701, 26711), (13381, 26737, 26759), (13397, 66943, 66947), (13399, 53591, 53593), (13411, 53617, 53623), (13417, 147551, 147557), (13421, 187861, 187871), (13441, 26861, 26863), (13451, 26891, 26893), (13457, 53813, 53819), (13463, 53831, 53849), (13469, 80789, 80803), (13477, 107777, 107791), (13487, 40433, 40459), (13499, 67453, 67477), (13513, 81031, 81041)]

private def w8 : List (ℕ × ℕ × ℕ) := [(13523, 189251, 189253), (13537, 27059, 27061), (13553, 94811, 94819), (13567, 94907, 94933), (13577, 67853, 67867), (13591, 95087, 95089), (13597, 163127, 163129), (13613, 54419, 54421), (13619, 40847, 40849), (13627, 136223, 136237), (13633, 40883, 40897), (13649, 27281, 27283), (13669, 300497, 300499), (13679, 177761, 177763), (13681, 95747, 95773), (13687, 123143, 123169), (13691, 41057, 41077), (13693, 136897, 136943), (13697, 68473, 68477), (13709, 82217, 82219), (13711, 233069, 233071), (13721, 123439, 123449), (13723, 192103, 192113), (13729, 41177, 41179), (13751, 27479, 27481), (13757, 165047, 165049), (13759, 137573, 137587), (13763, 137597, 137623), (13781, 41299, 41333), (13789, 82699, 82721), (13799, 206909, 206911), (13807, 69011, 69019), (13829, 82903, 82913), (13831, 69149, 69151), (13841, 83009, 83023), (13859, 290839, 290861), (13873, 277309, 277331), (13877, 27749, 27751), (13879, 41627, 41641), (13883, 83273, 83299), (13901, 69457, 69463), (13903, 83407, 83417), (13907, 55619, 55621), (13913, 27817, 27823), (13921, 375757, 375761), (13931, 55697, 55711), (13933, 167177, 167191), (13963, 334751, 334753), (13967, 27919, 27941), (13997, 27961, 27967), (13999, 55987, 55997), (14009, 182047, 182057), (14011, 56039, 56041), (14029, 560797, 560803), (14033, 84181, 84191), (14051, 28081, 28087), (14057, 210809, 210811), (14071, 56249, 56263), (14081, 70379, 70381), (14083, 140813, 140827), (14087, 154933, 154937), (14107, 56383, 56393), (14143, 211873, 211877), (14149, 169751, 169753), (14153, 28297, 28307), (14159, 297263, 297289), (14173, 113327, 113329), (14177, 28349, 28351), (14197, 198613, 198623), (14207, 56807, 56809), (14221, 42641, 42643), (14243, 412717, 412739), (14249, 427379, 427381), (14251, 85487, 85513), (14281, 114113, 114143), (14293, 42859, 42863), (14303, 57191, 57193), (14321, 28621, 28627), (14323, 85931, 85933), (14327, 100271, 100279), (14341, 100333, 100343), (14347, 473351, 473353), (14369, 100501, 100511), (14387, 28753, 28759), (14389, 143879, 143881), (14401, 86369, 86371), (14407, 129631, 129641), (14411, 72043, 72047), (14419, 57653, 57667), (14423, 57679, 57689), (14431, 245257, 245261), (14437, 43291, 43313), (14447, 43321, 43331), (14449, 57791, 57793), (14461, 187909, 187921), (14479, 101287, 101293), (14489, 130349, 130363), (14503, 57977, 57991), (14519, 29021, 29023), (14533, 43577, 43579), (14537, 29063, 29077), (14543, 43613, 43627), (14549, 72727, 72733), (14551, 43649, 43651), (14557, 261971, 261973), (14561, 218381, 218389), (14563, 101929, 101939), (14591, 116593, 116639), (14593, 58367, 58369), (14621, 87641, 87643), (14627, 58481, 58511), (14629, 204791, 204793), (14633, 58511, 58537), (14639, 175631, 175633), (14653, 29287, 29297), (14657, 117239, 117241), (14669, 43987, 43991), (14683, 44027, 44029), (14699, 220361, 220369), (14713, 102931, 102953), (14717, 44131, 44159), (14723, 29437, 29443), (14731, 58907, 58909), (14737, 44201, 44203), (14741, 29473, 29483), (14747, 206413, 206419), (14753, 132749, 132751), (14759, 44267, 44269), (14767, 59051, 59053), (14771, 310129, 310169), (14779, 59093, 59107), (14783, 118247, 118249), (14797, 118297, 118343), (14813, 59219, 59221), (14821, 44449, 44453), (14827, 88937, 88951), (14831, 44483, 44491), (14843, 222553, 222557), (14851, 148469, 148471), (14867, 74293, 74297), (14869, 59471, 59473), (14879, 44621, 44623), (14887, 44647, 44651), (14891, 74441, 74449), (14897, 208513, 208519), (14923, 59629, 59651), (14929, 403001, 403003), (14939, 59729, 59743), (14947, 44819, 44839), (14951, 44843, 44851), (14957, 269167, 269177), (14969, 164587, 164599), (14983, 59887, 59921), (15013, 299951, 299969), (15017, 180179, 180181), (15031, 60091, 60101), (15053, 60167, 60169), (15061, 105397, 105401), (15073, 90401, 90403), (15077, 30139, 30161), (15083, 45233, 45247), (15091, 45259, 45263), (15101, 30187, 30197), (15107, 45307, 45317), (15121, 45341, 45343), (15131, 272267, 272269), (15137, 181607, 181609), (15139, 90823, 90833), (15149, 166571, 166597), (15161, 30307, 30313), (15173, 151667, 151673), (15187, 91079, 91081), (15193, 91139, 91141), (15199, 45587, 45589), (15217, 182489, 182503), (15227, 60887, 60889), (15233, 182747, 182773), (15241, 60943, 60953), (15259, 259229, 259271), (15263, 213649, 213659), (15269, 45779, 45817), (15271, 106877, 106903), (15277, 45821, 45823), (15287, 152819, 152821), (15289, 61151, 61153), (15299, 91757, 91771), (15307, 76511, 76519), (15313, 275579, 275581), (15319, 275677, 275699), (15329, 214531, 214541), (15331, 76649, 76651), (15349, 61357, 61363), (15359, 138181, 138191), (15361, 30713, 30727), (15373, 46099, 46103), (15377, 61493, 61507), (15383, 30757, 30763), (15391, 200029, 200033), (15401, 30781, 30803), (15413, 77029, 77041)]

private def w9 : List (ℕ × ℕ × ℕ) := [(15427, 30839, 30841), (15439, 324089, 324097), (15443, 169843, 169859), (15451, 92681, 92683), (15461, 108191, 108193), (15467, 77317, 77323), (15473, 232049, 232051), (15493, 46447, 46451), (15497, 61979, 61981), (15511, 93001, 93047), (15527, 62071, 62081), (15541, 77659, 77681), (15551, 139907, 139921), (15559, 108883, 108887), (15569, 108947, 108949), (15581, 46723, 46727), (15583, 93491, 93493), (15601, 77951, 77969), (15607, 218453, 218459), (15619, 234193, 234197), (15629, 31247, 31249), (15641, 93809, 93811), (15643, 46919, 46933), (15647, 140797, 140813), (15649, 93887, 93889), (15661, 93923, 93937), (15667, 62653, 62659), (15671, 46997, 47017), (15679, 172423, 172427), (15683, 486103, 486119), (15727, 47111, 47119), (15731, 393209, 393241), (15733, 62927, 62929), (15737, 94399, 94421), (15739, 47207, 47221), (15749, 62971, 62981), (15761, 94529, 94531), (15767, 283741, 283763), (15773, 157679, 157721), (15787, 63113, 63127), (15791, 31573, 31583), (15797, 379039, 379073), (15803, 110597, 110603), (15809, 47417, 47419), (15817, 253003, 253013), (15823, 94907, 94933), (15859, 63361, 63367), (15877, 47599, 47609), (15881, 79393, 79397), (15887, 142949, 142963), (15889, 254207, 254209), (15901, 127157, 127163), (15907, 31799, 31817), (15913, 588667, 588673), (15919, 31817, 31847), (15923, 79601, 79609), (15937, 270799, 270821), (15959, 143527, 143537), (15971, 63857, 63863), (15973, 207629, 207643), (15991, 207763, 207769), (16001, 239933, 239947), (16007, 64013, 64019), (16033, 32029, 32051), (16057, 112303, 112327), (16061, 32117, 32119), (16063, 160619, 160621), (16067, 32119, 32141), (16069, 241013, 241027), (16073, 32141, 32143), (16087, 482399, 482401), (16091, 32173, 32183), (16097, 386249, 386263), (16103, 241489, 241511), (16111, 112741, 112757), (16127, 193423, 193433), (16139, 96797, 96799), (16141, 64553, 64567), (16183, 242419, 242441), (16187, 32369, 32371), (16189, 129499, 129509), (16193, 129527, 129529), (16217, 48611, 48619), (16223, 129757, 129763), (16229, 48677, 48679), (16231, 64919, 64921), (16249, 64951, 64969), (16253, 97501, 97511), (16267, 48779, 48781), (16273, 65071, 65089), (16301, 162859, 162881), (16319, 97859, 97861), (16333, 179581, 179591), (16339, 294043, 294053), (16349, 49031, 49033), (16361, 32707, 32713), (16363, 65447, 65449), (16369, 65449, 65479), (16381, 196499, 196501), (16411, 65581, 65587), (16417, 82067, 82073), (16421, 49253, 49261), (16427, 295601, 295663), (16433, 197159, 197161), (16447, 82193, 82207), (16451, 32887, 32909), (16453, 98711, 98713), (16477, 98779, 98801), (16481, 230693, 230719), (16487, 98899, 98909), (16493, 49463, 49477), (16519, 82529, 82531), (16529, 66089, 66103), (16547, 99223, 99233), (16553, 248243, 248257), (16561, 298021, 298031), (16567, 99377, 99391), (16573, 99409, 99431), (16603, 99527, 99529), (16607, 182653, 182657), (16619, 598057, 598079), (16631, 149623, 149627), (16633, 249463, 249497), (16649, 83203, 83207), (16651, 49943, 49957), (16657, 316423, 316429), (16661, 66629, 66643), (16673, 66653, 66683), (16691, 367001, 367007), (16693, 33377, 33391), (16699, 100169, 100183), (16703, 116903, 116911), (16729, 133723, 133733), (16741, 234287, 234293), (16747, 100459, 100469), (16759, 67003, 67021), (16763, 134087, 134089), (16787, 50321, 50329), (16811, 1209517, 1209539), (16823, 588571, 588619), (16829, 1093681, 1093699), (16831, 117809, 117811), (16843, 437753, 437771), (16871, 67427, 67429), (16879, 33749, 33751), (16883, 33757, 33767), (16889, 202627, 202637), (16901, 101363, 101377), (16903, 135211, 135221), (16921, 101467, 101477), (16927, 253853, 253867), (16931, 67709, 67723), (16937, 203207, 203209), (16943, 33871, 33889), (16963, 118669, 118673), (16979, 237581, 237607), (16981, 50929, 50951), (16987, 67933, 67939), (16993, 50969, 50971), (17011, 67993, 68023), (17021, 34031, 34033), (17027, 34039, 34057), (17029, 68111, 68113), (17033, 102181, 102191), (17041, 170369, 170371), (17047, 51131, 51133), (17053, 102299, 102301), (17077, 51193, 51197), (17093, 68329, 68351), (17099, 478679, 478697), (17107, 85513, 85517), (17117, 34217, 34231), (17123, 68477, 68483), (17137, 34259, 34261), (17159, 51439, 51449), (17167, 257443, 257447), (17183, 223273, 223277), (17189, 498391, 498397), (17191, 51563, 51577), (17203, 412717, 412739), (17207, 68819, 68821), (17209, 154871, 154873), (17231, 68879, 68881), (17239, 34469, 34471), (17257, 362203, 362213), (17291, 51817, 51827), (17293, 242083, 242093), (17299, 259429, 259451), (17317, 259619, 259621), (17321, 173189, 173191), (17327, 51971, 51973), (17333, 103979, 103981), (17341, 277373, 277411), (17351, 156109, 156119), (17359, 190901, 190909), (17377, 86837, 86843), (17383, 156419, 156421), (17387, 86923, 86927), (17389, 121711, 121721), (17393, 86951, 86959)]

private def allChunks : List (List (ℕ × ℕ × ℕ)) := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]

private theorem allChunks_len : totalLen allChunks = 2000 := by decide +kernel

private theorem allChunks_valid : checkChunks primeMask 2 allChunks = true := by
  decide +kernel

end OeisA167918H1

theorem OMA.solution : OMA.R_OeisA167918_conjecture_infinite_R1.H1 := by
  intro n hn0 hn2000
  have h := OeisA167918H1.checkChunks_sound OeisA167918H1.allChunks 0 2
    Nat.nth_prime_zero_eq_two OeisA167918H1.allChunks_valid (n - 1)
    (by rw [OeisA167918H1.allChunks_len]; omega)
  have heq : 0 + (n - 1) + 1 = n := by omega
  rwa [heq] at h
