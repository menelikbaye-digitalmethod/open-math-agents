import OMAStatements.S_oeis_a345053

/-!
A counterexample is 2^6 * 257^3. Since 128 divides 257 - 1, each divisor
with an odd prime factor has its first triangular multiple at one less
than its odd part. This gives a short divisor table for Dirichlet inversion.
-/

namespace A345053Counterexample

open OMA.S_oeis_a345053

private def witness : ℕ := 2 ^ 6 * 257 ^ 3

private def factors : Finset ℕ :=
  ((Finset.range 7 ×ˢ Finset.range 4).image fun ij => 2 ^ ij.1 * 257 ^ ij.2)

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem factors_eq : factors = witness.divisors := by
  apply Finset.eq_of_subset_of_card_le
  · have h : ∀ d ∈ factors, d ∣ witness := by decide
    intro d hd
    exact Nat.mem_divisors.mpr ⟨h d hd, by decide⟩
  · change (2 ^ 6 * 257 ^ 3 : ℕ).divisors.card ≤ factors.card
    rw [Nat.Coprime.card_divisors_mul (by decide : (2 ^ 6 : ℕ).Coprime (257 ^ 3)),
      Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow prime257]
    simp only [Finset.card_map, Finset.card_range]
    decide

/-- A prime power dividing twice the modulus must divide one of the two
consecutive factors. This certifies the minimum from one successful trial. -/
private theorem triangular_min {n q : ℕ} (hq : IsPrimePow q) (hpos : 1 < q)
    (hd : q ∣ 2 * n) (hit : n ∣ (q - 1) * q / 2) : a n = q - 1 := by
  unfold a
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ q)] using hit⟩
  · intro m hm
    obtain ⟨hm, hdiv⟩ := hm
    have he : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
    have twice : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' he
    have hprod := (Nat.mul_dvd_mul_left 2 hdiv)
    rw [twice] at hprod
    rcases ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)).isPrimePow_dvd_mul hq).mp
        (hd.trans hprod) with h | h
    · have := Nat.le_of_dvd hm h
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos m) h
      omega

private def block (d : ℕ) : ℕ × ℕ :=
  if 257 ^ 3 ∣ d then (257, 3)
  else if 257 ^ 2 ∣ d then (257, 2)
  else if 257 ∣ d then (257, 1)
  else (2, d.log2 + 1)

private def boundary (d : ℕ) : ℕ := (block d).1 ^ (block d).2

set_option maxRecDepth 4096 in
private theorem a_on_factors {d : ℕ} (hd : d ∈ factors) : a d = boundary d - 1 := by
  have cert : ∀ n ∈ factors, (block n).1.Prime ∧ 0 < (block n).2 ∧
      1 < boundary n ∧ boundary n ∣ 2 * n ∧
        n ∣ (boundary n - 1) * boundary n / 2 := by decide +kernel
  obtain ⟨hp, he, hpos, hdiv, hit⟩ := cert d hd
  exact triangular_min (hp.prime.isPrimePow.pow he.ne') hpos hdiv hit

/-- The nonzero entries of the inverse on the divisors, grouped by odd part. -/
private def value (n : ℕ) : ℤ :=
  (([(1, 1), (2, -3), (4, 2),
     (257, -256), (514, 1280), (1028, -2048), (2056, 1024),
     (66049, -512), (132098, -128512), (264196, 651264),
     (528392, -1046528), (1056784, 524288),
     (16974593, 64768), (33949186, -848128), (67898372, -63969280),
     (135796744, 331090944), (271593488, -534773760),
     (543186976, 268435456)] : List (ℕ × ℤ)).lookup n).getD 0

private def smaller (n : ℕ) := factors.filter fun d => d ∣ n ∧ d < n

private theorem table_recurrence : ∀ n ∈ factors,
    value n = if n ≤ 1 then 1 else
      -∑ d ∈ smaller n, value d * ((boundary (n / d) - 1 : ℕ) : ℤ) := by
  decide +kernel

private theorem value_correct (n : ℕ) : n ∈ factors → b n = value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hn' := Nat.dvd_of_mem_divisors (factors_eq ▸ hn : n ∈ witness.divisors)
    have heq : n.properDivisors = smaller n := by
      ext d
      simp only [smaller, Finset.mem_filter, Nat.mem_properDivisors]
      constructor
      · intro hd
        exact ⟨factors_eq.symm ▸ Nat.mem_divisors.mpr ⟨hd.1.trans hn', by decide⟩, hd⟩
      · exact fun h => h.2
    rw [b, table_recurrence n hn]
    by_cases hsmall : n ≤ 1
    · simp [hsmall]
    · simp only [dif_neg hsmall, if_neg hsmall]
      rw [Finset.sum_attach (f := fun d => b d * (a (n / d) : ℤ)), heq]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hd, hdvd, hlt⟩ := Finset.mem_filter.mp hd
      have hquot : n / d ∈ factors := by
        rw [factors_eq, Nat.mem_divisors]
        exact ⟨(Nat.div_dvd_of_dvd hdvd).trans hn', by decide⟩
      rw [ih d hlt hd, a_on_factors hquot]

private theorem zero_at_witness : b witness = 0 := by
  rw [value_correct _ (by decide : witness ∈ factors)]
  decide

private theorem pow_two_val (i : ℕ) : (2 ^ i : ℕ).factorization 257 = 0 := by
  rw [Nat.prime_two.factorization_pow]
  simp

private theorem prime_val_le_one {p : ℕ} (hp : p.Prime) : p.factorization 257 ≤ 1 := by
  rw [hp.factorization, Finsupp.single_apply]
  split <;> simp

private theorem three_factors : witness.factorization 257 = 3 := by
  unfold witness
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, pow_two_val,
    prime257.factorization_pow]
  simp

end A345053Counterexample

open A345053Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a345053.main) := by
  intro h
  rcases h witness (by decide) zero_at_witness with ⟨i, hi⟩ | ⟨i, p, hp, hi⟩ |
      ⟨i, p, q, hp, hq, hi⟩ | ⟨p, _, hi⟩
  · have hv := three_factors
    rw [hi, pow_two_val] at hv
    contradiction
  · have hv := three_factors
    rw [hi, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply, pow_two_val] at hv
    have := prime_val_le_one hp
    omega
  · have hv := three_factors
    rw [hi, Nat.factorization_mul (mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero,
      Finsupp.add_apply, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
      pow_two_val] at hv
    have := prime_val_le_one hp
    have := prime_val_le_one hq
    omega
  · have hd : 49 ∣ witness := ⟨p, hi⟩
    exact (by decide : ¬ 49 ∣ witness) hd

