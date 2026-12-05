import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H1
-- Credit: @proxical

-- uses note #275468
-- uses note #276878
-- uses note #288214

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R2

open scoped BigOperators Classical

private lemma cast_quotient (x p r : ℕ) (hp : Odd p) :
    (((x ^ p + 1) / (x + 1) : ℕ) : ZMod r) =
      ∑ i ∈ Finset.range p, (-(x : ZMod r)) ^ i := by
  have hd : x + 1 ∣ x ^ p + 1 := by
    simpa using hp.nat_add_dvd_pow_add_pow x 1
  have hq : (x + 1) * ((x ^ p + 1) / (x + 1)) = x ^ p + 1 :=
    Nat.mul_div_cancel' hd
  have hq' : ((x : ℤ) + 1) * (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) =
      (x : ℤ) ^ p + 1 := by exact_mod_cast hq
  have hs := geom_sum_mul (-(x : ℤ)) p
  rw [hp.neg_pow] at hs
  have he : (((x ^ p + 1) / (x + 1) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i := by
    apply mul_left_cancel₀ (show (x : ℤ) + 1 ≠ 0 by positivity)
    linear_combination hq' + hs
  have he' := congrArg (Int.castRingHom (ZMod r)) he
  rw [map_sum] at he'
  change ((↑((x ^ p + 1) / (x + 1) : ℕ) : ℤ) : ZMod r) =
    ∑ i ∈ Finset.range p, (((-(x : ℤ)) ^ i : ℤ) : ZMod r) at he'
  simpa only [Int.cast_natCast, Int.cast_pow, Int.cast_neg] using he'

private lemma recur_power (x : ZMod r) (p j K : ℕ) (hp : p.Prime)
    (hc : p.Coprime (orderOf (x ^ (p ^ j)))) :
    ∃ k ≥ K, x ^ (p ^ k) = x ^ (p ^ j) := by
  let y := x ^ (p ^ j)
  let m := orderOf y
  have hm : 0 < m := by
    by_contra! h
    have z : m = 0 := by omega
    change p.Coprime m at hc
    rw [z, Nat.coprime_zero_right] at hc
    exact hp.ne_one hc
  let d := Nat.totient m
  have hd : 0 < d := Nat.totient_pos.mpr hm
  let a := d * (K + 1)
  have ha : K ≤ a := by
    dsimp [a]
    nlinarith
  refine ⟨j + a, by omega, ?_⟩
  have hperiod : p ^ a ≡ 1 [MOD m] := by
    have h := Nat.ModEq.pow_totient hc
    simpa [a, d, pow_mul] using h.pow (K + 1)
  rw [pow_add, pow_mul]
  change y ^ (p ^ a) = y
  calc
    y ^ (p ^ a) = y ^ (p ^ a % m) := (pow_mod_orderOf y (p ^ a)).symm
    _ = y ^ (1 % m) := by rw [show p ^ a % m = 1 % m from hperiod]
    _ = y := by simp [m, pow_mod_orderOf]

private lemma recur_successor (x p j K r : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hc : p.Coprime (orderOf ((x : ZMod r) ^ (p ^ j))))
    (hr : r ∣ (x ^ (p ^ (j + 1)) + 1) / (x ^ (p ^ j) + 1) + 1) :
    ∃ k ≥ K, r ∣ (x ^ (p ^ (k + 1)) + 1) / (x ^ (p ^ k) + 1) + 1 := by
  obtain ⟨k, hk, he⟩ := recur_power (x : ZMod r) p j K hp hc
  refine ⟨k, hk, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, pow_succ p j, pow_mul,
    cast_quotient _ _ _ hodd, Nat.cast_pow] at hr
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, pow_succ p k, pow_mul,
    cast_quotient _ _ _ hodd, Nat.cast_pow, he]
  exact hr

private lemma prime_successor_mem {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr3 : 3 < r) (hd : r ∣ q + 1)
    (C : Finset ℕ)
    (root : ∀ s ∈ q.primeFactors, 3 < s → s ∈ C)
    (edge : ∀ s ∈ C, ∀ u ∈ (s + 1).primeFactors, 3 < u → u ∈ C) : r ∈ C := by
  have hq3 : 3 < q := by
    have h := Nat.le_of_dvd (Nat.succ_pos q) hd
    have h4 : r ≠ 4 := by
      intro hh
      subst r
      norm_num at hr
    omega
  exact edge q (root q (Nat.mem_primeFactors.mpr ⟨hq, dvd_rfl, hq.ne_zero⟩) hq3)
    r (Nat.mem_primeFactors.mpr ⟨hr, hd, Nat.succ_ne_zero q⟩) hr3

private lemma eventual_order (x p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (C : ℕ → Finset ℕ)
    (root : ∀ q > 0, ∀ s ∈ q.primeFactors, 3 < s → s ∈ C q)
    (edge : ∀ q > 0, ∀ s ∈ C q, ∀ u ∈ (s + 1).primeFactors, 3 < u → u ∈ C q) :
    let Q := fun j : ℕ => (x ^ (p ^ (j + 1)) + 1) / (x ^ (p ^ j) + 1)
    (∀ M, ∃ N, ∀ j ≥ N, ∀ r ∈ C (Q j), M < r) →
    ∀ K, (∀ j ≥ K, (Q j).Prime) →
    ∀ j ≥ K, ∀ r : ℕ, r.Prime → 3 < r → r ∣ Q j + 1 →
      p ∣ orderOf ((x : ZMod r) ^ (p ^ j)) := by
  intro Q escape K prime j _ r hr hr3 hdiv
  by_contra h
  obtain ⟨N, hN⟩ := escape r
  obtain ⟨k, hk, hhit⟩ := recur_successor x p j (max K N) r hp hodd
    ((hp.coprime_iff_not_dvd).mpr h) hdiv
  have hq := prime k ((le_max_left K N).trans hk)
  have hmem := prime_successor_mem hq hr hr3 hhit (C (Q k))
    (root _ hq.pos) (edge _ hq.pos)
  exact (lt_irrefl r) (hN k ((le_max_right K N).trans hk) r hmem)

private lemma coprime_of_no_stationary (t p K : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hodd : Odd p)
    (noPeriod : ∀ j ≥ K, ∀ r : ℕ, r.Prime → 3 < r →
      r ∣ (2 ^ (8 * 2 ^ t * p ^ (j + 1)) + 1) / (2 ^ (8 * 2 ^ t * p ^ j) + 1) + 1 →
      p ∣ orderOf ((2 : ZMod r) ^ (8 * 2 ^ t * p ^ j))) :
    (2 ^ (8 * 2 ^ t) + 1).Coprime (p + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h
  have hx := Nat.dvd_trans hd (Nat.gcd_dvd_left (2 ^ (8 * 2 ^ t) + 1) (p + 1))
  have hpr := Nat.dvd_trans hd (Nat.gcd_dvd_right (2 ^ (8 * 2 ^ t) + 1) (p + 1))
  have hr2 : r ≠ 2 := by
    intro eq
    subst r
    have e : 0 < 8 * 2 ^ t := by positivity
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    rw [hk, pow_succ] at hx
    omega
  have hrThree : r ≠ 3 := by
    intro eq
    subst r
    have hz : ((2 : ZMod 3) ^ (8 * 2 ^ t)) = 1 := by
      rw [show (8 : ℕ) = 2 * 4 by decide, mul_assoc, pow_mul,
        show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hx
    push_cast at hzero
    rw [hz, one_add_one_eq_two] at hzero
    exact (by decide : (2 : ZMod 3) ≠ 0) hzero
  have hr3 : 3 < r := by have := hr.two_le; omega
  have hxz := (ZMod.natCast_eq_zero_iff _ _).mpr hx
  push_cast at hxz
  have hy : (2 : ZMod r) ^ (8 * 2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hxz
  have hseed : (2 : ZMod r) ^ (8 * 2 ^ t * p ^ K) = -1 := by
    rw [pow_mul, hy, (show Odd (p ^ K) from hodd.pow).neg_pow, one_pow]
  have hdiv : r ∣ (2 ^ (8 * 2 ^ t * p ^ (K + 1)) + 1) /
      (2 ^ (8 * 2 ^ t * p ^ K) + 1) + 1 := by
    rw [pow_succ p K, ← mul_assoc, pow_mul,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      cast_quotient _ _ _ hodd, Nat.cast_pow, Nat.cast_two, hseed]
    simpa using (ZMod.natCast_eq_zero_iff (p + 1) r).mpr hpr
  have horder := noPeriod K le_rfl r hr hr3 hdiv
  rw [hseed] at horder
  have hTwo : orderOf (-1 : ZMod r) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by ring : (-1 : ZMod r) ^ 2 = 1)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (dvd_trans horder hTwo))

/-- The seed is 257. Every late successor prime has order divisible by p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ ({5, 23} : Finset ℕ) → ¬ p ∣ 2 ^ 8 + 1 →
  p ∉ ({3, 7, 11, 13, 17, 19, 29, 31, 37, 43, 47, 59, 67, 71, 73, 79, 89, 97, 101, 103, 107, 131,
    137, 163, 173, 179, 193, 197, 199, 211, 223, 227, 233, 239, 257, 263, 277, 307, 317, 331,
    353, 383, 389, 397, 409, 419, 443, 449, 463, 479, 487, 503, 523, 547, 571, 613, 641, 673,
    701, 751, 757, 769, 821, 827, 857, 881, 907, 941, 953, 1013, 1091, 1151, 1193, 1223, 1229,
    1237, 1283, 1289, 1303, 1319, 1427, 1471, 1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583,
    1621, 1627, 1657, 1667, 1693, 1721, 1733, 1777, 1789, 1831, 1873, 1879, 1907, 1913, 1933,
    1951, 1993, 2003, 2063, 2089, 2099, 2137, 2207, 2243, 2281, 2293, 2297, 2309, 2311, 2339,
    2347, 2371, 2381, 2393, 2411, 2417, 2459, 2467, 2473}:Finset ℕ) →
  (2 ^ 8 + 1).Coprime (p + 1) →
  let D := fun j : ℕ => 2 ^ (8 * p ^ j) + 1
  let Q := fun j : ℕ => D (j + 1) / D j
  let B : ℕ := 3 ^ 764 + 1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S ∈ U.powerset, d.primeFactors.filter (3 < ·) ⊆ S →
      (∀ q ∈ S, (q + 1).primeFactors.filter (3 < ·) ⊆ S) → r ∈ S)
  let L := fun d : ℕ => d * ∏ q ∈ C d, (q + 1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0 < (L (Q j)).factorization 3)).card ≤ 763) →
  (∀ M : ℕ, ∃ N, ∀ j ≥ N, (∀ r ∈ C (Q j), M < r ∧ r % 3 = 1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ, e.Prime ∧ (C (Q j)).min' h + 1 = 2 ^ e) →
  (∃ K, (∀ j ≥ K, (Q j).Prime) ∧
    ∀ j ≥ K, ∀ r : ℕ, r.Prime → 3 < r → r ∣ Q j + 1 →
      p ∣ orderOf ((2 : ZMod r) ^ (8 * p ^ j))) →
  ∃ j : ℕ, 0 < j ∧ ¬ (Disjoint (C (D j)) (C B) ∧
    (L (D j)).factorization 3 + (L B).factorization 3 ≤ 764 ∧
    (∀ r ∈ C (D j), (L (D j)).factorization r ≤ 1) ∧
    (∀ r ∈ C B, (L B).factorization r ≤ 1))

/-- The seed has positive height and is coprime to p + 1. -/
def H2 : Prop :=
  ∀ t p : ℕ, 0 < t → p.Prime → p ≠ 2 → ¬ p ∣ 2 ^ (8 * 2 ^ t) + 1 →
  t + 3 ∉ ({4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 29, 30, 32, 36, 38, 39, 42, 52, 55, 58}:Finset ℕ) → (t = 11 → p ≠ 3) →
  (2 ^ (8 * 2 ^ t) + 1).Coprime (p + 1) →
  let D := fun j : ℕ => 2 ^ (8 * 2 ^ t * p ^ j) + 1
  let Q := fun j : ℕ => D (j + 1) / D j
  let B : ℕ := 3 ^ 764 + 1
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S ∈ U.powerset, d.primeFactors.filter (3 < ·) ⊆ S →
      (∀ q ∈ S, (q + 1).primeFactors.filter (3 < ·) ⊆ S) → r ∈ S)
  let L := fun d : ℕ => d * ∏ q ∈ C d, (q + 1)
  (∀ i j : ℕ, i < j → Disjoint (C (Q i)) (C (Q j))) →
  (∀ n : ℕ, ((Finset.range n).filter (fun j => 0 < (L (Q j)).factorization 3)).card ≤ 763) →
  (∀ M : ℕ, ∃ N, ∀ j ≥ N, (∀ r ∈ C (Q j), M < r ∧ r % 3 = 1) ∧
    ∃ h : (C (Q j)).Nonempty, ∃ e : ℕ, e.Prime ∧ (C (Q j)).min' h + 1 = 2 ^ e) →
  (∃ K, (∀ j ≥ K, (Q j).Prime) ∧
    ∀ j ≥ K, ∀ r : ℕ, r.Prime → 3 < r → r ∣ Q j + 1 →
      p ∣ orderOf ((2 : ZMod r) ^ (8 * 2 ^ t * p ^ j))) →
  ∃ j : ℕ, 0 < j ∧ ¬ (Disjoint (C (D j)) (C B) ∧
    (L (D j)).factorization 3 + (L B).factorization 3 ≤ 764 ∧
    (∀ r ∈ C (D j), (L (D j)).factorization r ≤ 1) ∧
    (∀ r ∈ C B, (L B).factorization r ≤ 1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  classical
  intro fixed varying t p hp hp2 hguard hram hrow hsmall hspec
  refine fun separated budget escape prime => ?_
  let x : ℕ := 2 ^ (8 * 2 ^ t)
  let Q := fun j : ℕ => (x ^ (p ^ (j + 1)) + 1) / (x ^ (p ^ j) + 1)
  let C := fun d : ℕ =>
    let U := (Finset.Icc 4 d).filter Nat.Prime
    U.filter (fun r => ∀ S ∈ U.powerset, d.primeFactors.filter (3 < ·) ⊆ S →
      (∀ q ∈ S, (q + 1).primeFactors.filter (3 < ·) ⊆ S) → r ∈ S)
  obtain ⟨K, hK⟩ := prime
  have hPrime : ∀ j ≥ K, (Q j).Prime := by
    simpa only [Q, x, ← pow_mul] using hK
  have hEsc : ∀ M, ∃ N, ∀ j ≥ N, ∀ r ∈ C (Q j), M < r := by
    intro M
    obtain ⟨N, hN⟩ := escape M
    refine ⟨N, fun j hj r hr => ?_⟩
    apply ((hN j hj).1 r ?_).1
    simpa only [Q, x, ← pow_mul] using hr
  have hRoot (d : ℕ) (hd : 0 < d) := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.canonical_support d hd).2.1
  have hEdge (d : ℕ) (hd : 0 < d) := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.canonical_support d hd).2.2.1
  have hOdd := hp.odd_of_ne_two hp2
  have hOrder := eventual_order x p hp hOdd C hRoot hEdge hEsc K hPrime
  have hNoPeriod : ∀ j ≥ K, ∀ r : ℕ, r.Prime → 3 < r →
      r ∣ (2 ^ (8 * 2 ^ t * p ^ (j + 1)) + 1) /
        (2 ^ (8 * 2 ^ t * p ^ j) + 1) + 1 →
      p ∣ orderOf ((2 : ZMod r) ^ (8 * 2 ^ t * p ^ j)) := by
    simpa only [x, Q, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using hOrder
  have hCoprime := coprime_of_no_stationary t p K hp hp2 hOdd hNoPeriod
  by_cases ht : t = 0
  · subst t
    exact fixed p hp hp2 (hguard.resolve_left (fun h => h rfl)) hram
      (hsmall rfl) hCoprime separated budget escape ⟨K, hK, hNoPeriod⟩
  · exact varying t p (Nat.pos_of_ne_zero ht) hp hp2 hram hrow hspec hCoprime
      separated budget escape ⟨K, hK, hNoPeriod⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R2
