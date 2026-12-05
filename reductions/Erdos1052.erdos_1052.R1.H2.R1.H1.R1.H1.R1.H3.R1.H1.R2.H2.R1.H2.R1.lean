import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1

-- uses note #256900
/-!
In the squarefree part, a prime q has an edge from p when q divides p + 1.
Every prime above 3 descends from a prime of one of the two source factors.
The two subgoals bound their respective contributions to the exponent of 2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one exists_quot_mod)

def H1 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 0 < a → 500 < e → e % 4 = 1 →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (¬ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r 7) →
    (∀ d ∈ ({3, 11, 17, 19, 31, 47, 59, 71, 101, 107} : Finset ℕ), ¬ d ∣ e) →
    ∀ T ⊆ P, (∀ q ∈ T, ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q) →
    ∑ q ∈ T, (q + 1).factorization 2 ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 0 < a → 500 < e → e % 4 = 1 →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (¬ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r 7) →
    (∀ d ∈ ({3, 11, 17, 19, 31, 47, 59, 71, 101, 107} : Finset ℕ), ¬ d ∣ e) →
    ∀ T ⊆ P, (∀ q ∈ T, ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q) →
    ∑ q ∈ T, (q + 1).factorization 2 ≤ B

-- An odd multiple of d inherits every prime divisor of 1 + 3^d.
theorem excludes_divisor {e d r : ℕ} (he : e % 4 = 1)
    (miss : ¬ ∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) s 7)
    (root : r.Prime ∧ 3 < r ∧ r ∣ 1 + 3 ^ d) (path : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r 7) : ¬ d ∣ e := by
  rintro ⟨k, rfl⟩
  have hk : Odd k := (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega) : Odd (d * k))).2
  have lift := hk.nat_add_dvd_pow_add_pow (3 ^ d) 1
  rw [one_pow, ← pow_mul] at lift
  have hdiv : 1 + 3 ^ d ∣ 1 + 3 ^ (d * k) := by simpa only [add_comm] using lift
  exact miss ⟨r, root.1, root.2.1, root.2.2.trans hdiv, path⟩

theorem exponent_sieve {e : ℕ} (he : e % 4 = 1)
    (miss : ¬ ∃ s : ℕ, s.Prime ∧ 3 < s ∧ s ∣ 1 + 3 ^ e ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) s 7) :
    ∀ d ∈ ({3, 11, 17, 19, 31, 47, 59, 71, 101, 107} : Finset ℕ), ¬ d ∣ e := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply excludes_divisor (r := 7) he miss (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 661) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 331) (by norm_num)
    apply Relation.ReflTransGen.head (b := 83) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 103) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 13) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 101917) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 389) (by norm_num)
    apply Relation.ReflTransGen.head (b := 13) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 6883) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 1721) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 256057) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 103) (by norm_num)
    apply Relation.ReflTransGen.head (b := 13) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 3187) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 797) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 853) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 379963) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 13) (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl
  · apply excludes_divisor (r := 643) he miss (by norm_num)
    apply Relation.ReflTransGen.head (b := 7) (by norm_num)
    exact .refl

-- A missing source would give a larger predecessor in the same finite support.
theorem source_cover {A B C : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : A * B * ∏ p ∈ P, (p + 1) = C * ∏ p ∈ P, p) (q : ℕ) (hq : q ∈ P) :
    ∃ r : ℕ, r.Prime ∧ 3 < r ∧ (r ∣ A ∨ r ∣ B) ∧ Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q := by
  classical
  let reached (p : ℕ) := ∃ r : ℕ, r.Prime ∧ 3 < r ∧ (r ∣ A ∨ r ∣ B) ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r p
  by_contra absent
  let missing := P.filter (fun p => ¬ reached p)
  have hq' : q ∈ missing := Finset.mem_filter.mpr ⟨hq, absent⟩
  let s := missing.max' ⟨q, hq'⟩
  have hs := Finset.mem_filter.mp (missing.max'_mem ⟨q, hq'⟩)
  obtain ⟨prime, large⟩ := hP s hs.1
  have hd : s ∣ A * B * ∏ p ∈ P, (p + 1) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hs.1) _
  rcases prime.dvd_mul.mp hd with h | h
  · exact hs.2 ⟨s, prime, large, prime.dvd_mul.mp h, .refl⟩
  · obtain ⟨p, hp, edge⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp h
    obtain ⟨pprime, plarge⟩ := hP p hp
    have le := Nat.le_of_dvd (Nat.succ_pos p) edge
    have distinct : s ≠ p := by
      intro eq
      have hpdiv : p ∣ p + 1 := eq ▸ edge
      exact pprime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hpdiv)
    have hsp : s < p := by
      have := prime.eq_two_or_odd
      have := pprime.eq_two_or_odd
      omega
    have prev : reached p := by
      by_contra miss
      have mem : p ∈ missing := Finset.mem_filter.mpr ⟨hp, miss⟩
      exact (not_lt_of_ge (missing.le_max' p mem)) hsp
    obtain ⟨r, hr, gr, root, path⟩ := prev
    exact hs.2 ⟨r, hr, gr, root, path.tail ⟨prime, large, edge⟩⟩

-- The two source factors themselves contribute zero and two powers of 2.
theorem valuation_eq {a e : ℕ} {P : Finset ℕ} (ha : 0 < a) (he : e % 4 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p) :
    a = 1 + ∑ p ∈ P, (p + 1).factorization 2 := by
  have first : ¬ 2 ∣ 2 ^ a + 1 := by
    have := dvd_pow_self 2 ha.ne'
    omega
  obtain ⟨k, hk, hmod⟩ := exists_quot_mod (z := 3) (Nat.odd_iff.mpr (by omega) : Odd e)
  have kmod : k % 4 = 1 := by simpa only [Nat.reduceAdd, he] using hmod
  have second : (1 + 3 ^ e).factorization 2 = 2 := by
    rw [hk, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ k), add_zero]
    exact Nat.factorization_pow_self (n := 2) Nat.prime_two
  have nonzero : ∏ p ∈ P, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have pnz : ∏ p ∈ P, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have oddPart : ¬ 2 ∣ 3 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime id).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd
      have := (hP p hp).2
      omega
  have val : a + 1 = 2 + ∑ p ∈ P, (p + 1).factorization 2 := calc
    a + 1 = (2 ^ (a + 1) * (3 ^ e * ∏ p ∈ P, p)).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) (mul_ne_zero (by positivity) pnz),
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd oddPart, add_zero]
    _ = ((2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)).factorization 2 := by
      rw [balance, Nat.mul_assoc]
    _ = 2 + ∑ p ∈ P, (p + 1).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd first, second,
        Nat.factorization_prod_apply (g := fun p => p + 1) (fun p _ => Nat.succ_ne_zero p)]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨1 + B + C, ?_⟩
  intro n perfect repeated high sieveE sieveA parity miss
  let a := padicValNat 2 n
  let e := n.factorization 3
  by_cases ha : a = 0
  · change a ≤ _
    omega
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  have hn : n ≠ 0 := perfect.2.ne'
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have simple (p) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      h3 ((repeated p).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect three (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p at balance
  have hP (p) (hp : p ∈ P) : p.Prime ∧ 3 < p := by
    obtain ⟨prime, neq⟩ := primes p hp
    have h3 : p ≠ 3 := by simpa using (Finset.mem_filter.mp hp).2
    exact ⟨prime, by have := prime.two_le; omega⟩
  let fromRoot (z q : ℕ) := ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ z ∧
    Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) r q
  let left := fromRoot (2 ^ a + 1)
  have sieve := exponent_sieve parity miss
  have first := hB a e P ha' high parity hP balance sieveE sieveA miss sieve
    (P.filter left) (Finset.filter_subset _ _) (fun q hq => (Finset.mem_filter.mp hq).2)
  have other (q) (hq : q ∈ P.filter (fun p => ¬ left p)) : fromRoot (1 + 3 ^ e) q := by
    obtain ⟨qmem, noLeft⟩ := Finset.mem_filter.mp hq
    obtain ⟨r, pr, gr, hr | hr, path⟩ := source_cover hP balance q qmem
    · exact (noLeft ⟨r, pr, gr, hr, path⟩).elim
    · exact ⟨r, pr, gr, hr, path⟩
  have rest := hC a e P ha' high parity hP balance sieveE sieveA miss sieve
    (P.filter (fun p => ¬ left p)) (Finset.filter_subset _ _) other
  have partition := Finset.sum_filter_add_sum_filter_not P left (fun p => (p + 1).factorization 2)
  change a ≤ _
  rw [valuation_eq ha' parity hP balance, ← partition]
  simpa only [Nat.add_assoc] using Nat.add_le_add_left (Nat.add_le_add first rest) 1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1
