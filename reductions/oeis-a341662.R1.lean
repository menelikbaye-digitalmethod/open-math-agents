import OMAStatements.S_oeis_a341662

-- Credit: @perturbedmuffin
-- Use the progression p = 120t + 67. The linear factors are prime after sifting;
-- a separate count discards the remaining tuples with a composite quadratic factor.

namespace OMA.R_oeis_a341662_R1

/-- A lower count for tuples whose prime divisors all exceed 12(t+1). The squared
threshold lies between the expected prime-tuple count and the expected error count. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N ^ 2 ≤ (((Finset.Ico N (2 * N)).filter fun t =>
      12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac).card) ^ 2 * (N.log2 + 1) ^ 9

/-- An upper count for sifted tuples with a composite quadratic factor. Sifting at
this scale leaves at most two prime factors in the quadratic for large t. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (((Finset.Ico N (2 * N)).filter fun t =>
      12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac ∧
      ¬(1440 * t ^ 2 + 1608 * t + 449).Prime).card) ^ 2 * (N.log2 + 1) ^ 9 < N ^ 2

section

private lemma prime_of_minFac_product {n M D : ℕ} (hn : 1 < n)
    (hnd : n ∣ D) (hD : M < D.minFac) (hnM : n ≤ M ^ 2) : n.Prime := by
  by_contra hnprime
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    ((Nat.minFac_dvd n).trans hnd)
  have hsq : M ^ 2 < n.minFac ^ 2 :=
    Nat.pow_lt_pow_left (by omega : M < n.minFac) (by decide : (2 : ℕ) ≠ 0)
  exact (not_lt_of_ge ((Nat.minFac_sq_le_self (by omega) hnprime).trans hnM)) hsq

private lemma prime_divisor_count {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors]
  simp [hp.ne_one.symm]

private lemma divisor_count (t : ℕ) (ht : 240 ≤ t)
    (hq : (20 * t + 11).Prime) (hr : (30 * t + 17).Prime)
    (hs : (1440 * t ^ 2 + 1608 * t + 449).Prime) :
    ((120 * t + 67) ^ 4 - 1).divisors.card = 160 := by
  let q := 20 * t + 11
  let r := 30 * t + 17
  let s := 1440 * t ^ 2 + 1608 * t + 449
  have hq240 : 240 < q := by dsimp [q]; omega
  have hr240 : 240 < r := by dsimp [r]; omega
  have hs240 : 240 < s := by dsimp [s]; nlinarith
  have hqr : q < r := by dsimp [q, r]; omega
  have hrs : r < s := by dsimp [r, s]; nlinarith
  have hk : ((120 * t + 67) ^ 4 - 1) = 240 * q * r * s := by
    have hid : (120 * t + 67) ^ 4 = 240 * q * r * s + 1 := by dsimp [q, r, s]; ring
    omega
  have hqbase : q.Coprime 240 := Nat.coprime_of_lt_prime (by decide) hq240 hq
  have hrbase : r.Coprime 240 := Nat.coprime_of_lt_prime (by decide) hr240 hr
  have hsbase : s.Coprime 240 := Nat.coprime_of_lt_prime (by decide) hs240 hs
  have hrq : r.Coprime q := (Nat.coprime_primes hr hq).mpr hqr.ne'
  have hsq : s.Coprime q := (Nat.coprime_primes hs hq).mpr (hqr.trans hrs).ne'
  have hsr : s.Coprime r := (Nat.coprime_primes hs hr).mpr hrs.ne'
  have hbase : (240 : ℕ).divisors.card = 20 := by decide
  rw [hk, ((hsbase.mul_right hsq).mul_right hsr).symm.card_divisors_mul,
    (hrbase.mul_right hrq).symm.card_divisors_mul, hqbase.symm.card_divisors_mul,
    prime_divisor_count hq, prime_divisor_count hr, prime_divisor_count hs, hbase]

private lemma exists_prime_tuple (hlower : H1) (hupper : H2) (C : ℕ) :
    ∃ t : ℕ, C ≤ t ∧ (120 * t + 67).Prime ∧ (20 * t + 11).Prime ∧
      (30 * t + 17).Prime ∧ (1440 * t ^ 2 + 1608 * t + 449).Prime := by
  obtain ⟨B, hB⟩ := hupper
  obtain ⟨N, hN, hR⟩ := hlower (max B C)
  let rough := (Finset.Ico N (2 * N)).filter fun t =>
    12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac
  let composite := (Finset.Ico N (2 * N)).filter fun t =>
    12 * (t + 1) < ((120 * t + 67) * (20 * t + 11) * (30 * t + 17) *
        (1440 * t ^ 2 + 1608 * t + 449)).minFac ∧
      ¬(1440 * t ^ 2 + 1608 * t + 449).Prime
  have hU : composite.card ^ 2 * (N.log2 + 1) ^ 9 < N ^ 2 := hB N (by omega)
  have hcard : composite.card < rough.card := by
    by_contra h
    have hpow := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 2
    exact (not_lt_of_ge (hR.trans (Nat.mul_le_mul_right _ hpow))) hU
  obtain ⟨t, ht, ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hI, hrough⟩ := Finset.mem_filter.mp ht
  have hQ : (1440 * t ^ 2 + 1608 * t + 449).Prime :=
    not_not.mp (fun h => ht' (Finset.mem_filter.mpr ⟨hI, hrough, h⟩))
  refine ⟨t, (le_max_right B C).trans (hN.trans (Finset.mem_Ico.mp hI).1),
    ?_, ?_, ?_, hQ⟩
  · exact prime_of_minFac_product (by omega)
      (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _) |>.trans (dvd_mul_right _ _))
      hrough (by nlinarith)
  · exact prime_of_minFac_product (by omega)
      (dvd_mul_left _ _ |>.trans (dvd_mul_right _ _) |>.trans (dvd_mul_right _ _))
      hrough (by nlinarith)
  · exact prime_of_minFac_product (by omega)
      (dvd_mul_left _ _ |>.trans (dvd_mul_right _ _)) hrough (by nlinarith)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341662.main := by
  intro hlower hupper
  apply Set.infinite_of_not_bddAbove
  rintro ⟨K, hK⟩
  obtain ⟨t, ht, hp, hq, hr, hs⟩ := exists_prime_tuple hlower hupper (max 240 K)
  have hset : 120 * t + 67 ∈ OMA.S_oeis_a341662.a341662Set :=
    ⟨hp, divisor_count t (by omega) hq hr hs⟩
  have hbound : 120 * t + 67 ≤ K := hK hset
  omega

end

end OMA.R_oeis_a341662_R1
