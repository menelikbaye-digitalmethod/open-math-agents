import OMAStatements.S_oeis_a089705

open OMA.S_oeis_a089705

namespace A089705Index21

/-- Binary exponentiation with the bound on its recursion depth supplied separately.
The helper uses the calculation approach of the index-19 certificate in PR #155593. -/
private def binaryPow {M : Type} [Monoid M] (a : M) (e : ℕ) : ℕ → M
  | 0 => 1
  | k+1 =>
    let b := binaryPow a (e / 2) k
    if e % 2 = 0 then b*b else b*b*a

private theorem binaryPow_eq {M : Type} [Monoid M] (a : M) (e k : ℕ)
    (h : e < 2^k) : binaryPow a e k = a ^ e := by
  induction k generalizing e with
  | zero =>
    have h0 : e = 0 := by simpa using h
    simp [h0, binaryPow]
  | succ k ih =>
    rw [pow_succ] at h
    rw [binaryPow, ih _ (by omega), ← pow_add]
    split
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prime_68963 : Nat.Prime 68963 := by
  apply lucas_primality 68963 (2 : ZMod 68963)
  · rw [← binaryPow_eq _ _ 72 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 68962 at hd
    rw [show (68962 : ℕ) = 2 * (29^2 * (41)) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h2 | h29 | h41
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 29 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) h29
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h41
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1549322759 : Nat.Prime 1549322759 := by
  apply lucas_primality 1549322759 (23 : ZMod 1549322759)
  · rw [← binaryPow_eq _ _ 72 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 1549322758 at hd
    rw [show (1549322758 : ℕ) = 2 * (47 * (239 * (68963))) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h2 | h47 | h239 | h68963
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h47
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 239 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h239
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 68963 := (Nat.prime_dvd_prime_iff_eq hq prime_68963).mp h68963
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prime_18743 : Nat.Prime 18743 := by
  apply lucas_primality 18743 (5 : ZMod 18743)
  · rw [← binaryPow_eq _ _ 72 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 18742 at hd
    rw [show (18742 : ℕ) = 2 * (9371) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h2 | h9371
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 9371 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h9371
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prime_9483959 : Nat.Prime 9483959 := by
  apply lucas_primality 9483959 (7 : ZMod 9483959)
  · rw [← binaryPow_eq _ _ 72 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 9483958 at hd
    rw [show (9483958 : ℕ) = 2 * (11 * (23 * (18743))) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h2 | h11 | h23 | h18743
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h23
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 18743 := (Nat.prime_dvd_prime_iff_eq hq prime_18743).mp h18743
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prime_88162281144737287 : Nat.Prime 88162281144737287 := by
  apply lucas_primality 88162281144737287 (3 : ZMod 88162281144737287)
  · rw [← binaryPow_eq _ _ 72 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 88162281144737286 at hd
    rw [show (88162281144737286 : ℕ) = 2 * (3 * (9483959 * (1549322759))) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h2 | h3 | h9483959 | h1549322759
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 9483959 := (Nat.prime_dvd_prime_iff_eq hq prime_9483959).mp h9483959
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 1549322759 := (Nat.prime_dvd_prime_iff_eq hq prime_1549322759).mp h1549322759
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem prime_402020002020002028721 : Nat.Prime 402020002020002028721 := by
  apply lucas_primality 402020002020002028721 (13 : ZMod 402020002020002028721)
  · rw [← binaryPow_eq _ _ 72 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 402020002020002028720 at hd
    rw [show (402020002020002028720 : ℕ) = 2^4 * (3 * (5 * (19 * (88162281144737287)))) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h2 | h3 | h5 | h19 | h88162281144737287
    · have he : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) h2
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel
    · have he : q = 88162281144737287 := (Nat.prime_dvd_prime_iff_eq hq prime_88162281144737287).mp h88162281144737287
      subst q
      rw [← binaryPow_eq _ _ 72 (by decide)]
      decide +kernel

private def w : ℕ := 402020002020002028721
private def lowerPrefix : ℕ := 40202000202000202

private theorem witness : admissible 21 w := by
  refine ⟨by decide, by decide, prime_402020002020002028721, by decide +kernel, ?_⟩
  intro k hk hk'
  interval_cases k <;> decide +kernel

private def leastDigit (k : ℕ) : ℕ := if k = 21 then 4 else if k.Prime then 2 else 0

private def leadingDigits : ℕ → ℕ
  | 0 => 0
  | t + 1 => 10 * leadingDigits t + leastDigit (21 - t)

private theorem lower_digit {m : ℕ} (hm : admissible 21 m) (k : ℕ)
    (hk : 5 ≤ k) (hk' : k ≤ 21) : leastDigit k ≤ digit m k := by
  have hd := hm.2.2.2.2 k (by omega) hk'
  by_cases he : k = 21
  · subst k
    have ht : digit m 21 ≠ 0 := by
      have hL := hm.1
      have hU := hm.2.1
      norm_num [digit] at hL hU ⊢
      omega
    norm_num [leastDigit]
    norm_num at hd
    omega
  simp only [leastDigit, if_neg he]
  by_cases hp : k.Prime
  · simp only [if_pos hp, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    omega
  simp [hp]

private theorem lower_prefix {m : ℕ} (hm : admissible 21 m) :
    ∀ t : ℕ, t ≤ 17 → leadingDigits t ≤ m / 10^(21-t) := by
  intro t
  induction t with
  | zero => simp [leadingDigits]
  | succ t ih =>
    intro ht
    have hp := ih (by omega)
    have hd := lower_digit hm (21-t) (by omega) (by omega)
    have he : 21-t = (21-(t+1))+1 := by omega
    rw [digit, show 21-t-1 = 21-(t+1) by omega] at hd
    have heq : m / 10^(21-(t+1)) / 10 = m / 10^(21-t) := by
      rw [Nat.div_div_eq_div_mul, he, pow_succ]
    have decomp := Nat.mod_add_div (m / 10^(21-(t+1))) 10
    rw [heq] at decomp
    unfold leadingDigits
    omega

private def primeDigit (i : Fin 4) : ℕ := (![2,3,5,7] : Fin 4 → ℕ) i
private def compositeSmall (i : Fin 4) : ℕ := (![0,4,6,8] : Fin 4 → ℕ) i
private def decCandidate (d b a : Fin 4) : ℕ :=
  lowerPrefix*10000 + 1000*compositeSmall d + 100*primeDigit b + 10*primeDigit a + 1

private def factorTable : Array ℕ := #[3, 43, 3, 31, 17, 971, 67, 3, 3, 19, 3, 7, 11, 3, 359767, 191, 83, 17, 9937433839, 3, 13, 3, 7, 67, 19, 43, 73, 3, 3, 3257, 3, 7, 3, 19, 3, 13, 77839, 11, 5628471767, 3, 3, 13, 3, 1069, 1223, 3, 103, 11, 13, 3, 23, 7, 3, 31, 3, 83, 953381707, 3, 7, 72977, 0, 0, 0, 0]

set_option maxRecDepth 5000 in
private theorem checked_table :
    ∀ d b a : Fin 4, decCandidate d b a < w →
    let f := factorTable[16*d.val+4*b.val+a.val]!
    1 < f ∧ f < decCandidate d b a ∧ f ∣ decCandidate d b a := by
  decide +kernel

private theorem primeDigit_ex {x : ℕ} (hx : x ∈ ({2,3,5,7} : Finset ℕ)) :
    ∃ a : Fin 4, x = primeDigit a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private theorem compositeDigit_ex {x : ℕ} (hx : x ∈ ({0,4,6,8,9} : Finset ℕ)) (h9 : x < 9) :
    ∃ a : Fin 4, x = compositeSmall a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · omega

private theorem min21 : IsLeast {m | admissible 21 m} w := by
  refine ⟨witness, ?_⟩
  intro m hm
  change admissible 21 m at hm
  by_contra hn
  push Not at hn
  have hpre := lower_prefix hm 17 (by decide)
  have hpref : m / 10000 = lowerPrefix := by
    change w > m at hn
    norm_num [w, leadingDigits, lowerPrefix, leastDigit] at hn hpre ⊢
    omega
  have h1 := hm.2.2.2.1
  have h2 := hm.2.2.2.2 2 (by decide) (by decide)
  have h3 := hm.2.2.2.2 3 (by decide) (by decide)
  have h4 := hm.2.2.2.2 4 (by decide) (by decide)
  simp only [if_pos Nat.prime_two] at h2
  simp only [if_pos Nat.prime_three] at h3
  simp only [if_neg (by decide : ¬ Nat.Prime 4)] at h4
  have h4b : digit m 4 < 9 := by
    norm_num [digit, lowerPrefix, w] at hpref hn ⊢
    omega
  obtain ⟨a, ha⟩ := primeDigit_ex h2
  obtain ⟨b, hb⟩ := primeDigit_ex h3
  obtain ⟨d, hd⟩ := compositeDigit_ex h4 h4b
  have he : m = decCandidate d b a := by
    norm_num [digit] at h1 ha hb hd
    unfold decCandidate
    omega
  have ht := checked_table d b a (he ▸ hn)
  have hprime := hm.2.2.1
  rw [he] at hprime
  exact Nat.not_prime_of_dvd_of_lt ht.2.2 ht.1 ht.2.1 hprime

theorem counterexample21 : ∃ m, IsLeast {m | admissible 21 m} m ∧ digit m 4 = 8 :=
  ⟨w, min21, by decide⟩

end A089705Index21

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089705.main) := by
  intro h
  obtain ⟨m, hm, hd⟩ := A089705Index21.counterexample21
  have hz := h 21 m (by decide) hm 4 (by decide) (by decide) (by decide)
  omega
