import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

/-!
# Order-parity elimination, LTE, permanent cofactor closure, Graham weight ceiling,
  and Egyptian-product cardinality equivalence for `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2`

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2` by proving unconditionally:
1. Order-parity kill (`not_dvd_two_pow_add_one_of_odd_orderOf`): whenever
   `Odd (orderOf (2 : ZMod q))`, no `a` satisfies `q ∣ 2 ^ a + 1`, closing the witness set
   immediately (eliminating all primes `q ≡ 7 (mod 8)` and all Mersenne primes `q ≥ 7`).
2. Exact exponent lattice and Lifting The Exponent (`dvd_two_pow_add_one_iff_exists_odd_mul`,
   `lte_two_pow_mul`): when `orderOf (2 : ZMod q) = 2 * d` (`d ≥ 1`),
   `q ∣ 2 ^ a + 1 ↔ ∃ m, Odd m ∧ a = d * m` and
   `(2 ^ (d * m) + 1).factorization q = v₀ + m.factorization q`, where
   `v₀ = (2 ^ d + 1).factorization q ≥ 1`. This immediately closes `j < v₀` and enforces
   `m.factorization q ≤ j - v₀`.
3. Permanent cofactor and closure compatibility (`ordCompl_dvd_of_odd_mul`,
   `squarefree_D0_mul_shifts`): `D₀ := ordCompl[q] (2 ^ d + 1)` divides
   `ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p`, closing non-squarefree `D₀` and every triple
   `(q, k₀, j)` lacking a collision-free downward-closed finset `T₀` containing `D₀.primeFactors`.
4. Universal Graham weight ceiling (`graham_weight_ceiling`, `finite_of_weight_lt`): reusing
   `Graham1052.path_bound`, `tail_bound`, `B_step`, `mersenne_small`, and `two_mul_le`, we prove
   `∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ W(q, j - v₀)`, closing all `(q, k₀, j)` with
   `W(q, j - v₀) < q ^ j / 2 ^ (k₀ - 1)` unconditionally — in particular closing `(q = 3, j = 1)`.
5. Egyptian-product cardinality equivalence (`one_add_inv_pow_le`, `finite_of_prod_one_add_inv_eq`,
   `finite_of_uniform_card_bound`): finiteness of `{a}` reduces to a single uniform cardinality
   bound `∃ M, ∀ ..., S'.card ≤ M`.

The surviving narrow core splits cleanly into two uniform cardinality-bound hypotheses:
- `H1`: `q = 3`, `2 ≤ j`, tight no-3 weight window `W_base = 8388608 / 5803245`.
- `H2`: `5 ≤ q`, even `orderOf (2 : ZMod q)`, `v₀ ≤ j`, squarefree `D₀` with compatible
  downward-closed finset `T₀`, and narrow Graham weight window `W_base = 16777216 / 5803245`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

/-- Uniform support-cardinality bound for the surviving q = 3 narrow Graham window (j >= 2,
odd exponent a with v_3(a) <= j - 1; the case j = 1 is closed unconditionally by the
no-3 Mersenne weight ceiling 8388608 / 5803245 < 3 / 2). -/
def H1 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

/-- Uniform support-cardinality bound for the surviving q >= 5 narrow Graham window:
even orderOf (2 : ZMod q) = 2 * d, v_0 = v_q(2^d + 1) <= j, squarefree permanent cofactor
D_0 = ordCompl[q] (2^d + 1) with a collision-free downward-closed finset T_0, and
q^j / 2^(k_0 - 1) <= W(q, j - v_0), indexed by odd multiples a = d * m with v_q(m) <= j - v_0. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    v₀ ≤ j → Squarefree D₀ →
    (∃ T₀ : Finset ℕ, D₀.primeFactors ⊆ T₀ ∧
      (∀ p ∈ T₀, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (∀ p ∈ T₀, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + p → r ∈ T₀) ∧
      Squarefree (D₀ * ∏ p ∈ T₀, ordCompl[q] (ordCompl[2] (1 + p))) ∧
      v₀ + ∑ p ∈ T₀, (1 + p).factorization q ≤ j ∧
      ∏ p ∈ T₀, (1 + 1 / (p : ℚ)) < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((16777216 : ℚ) / 5803245) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ m : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ d * m → Odd m → m.factorization q ≤ j - v₀ →
      Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
      1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      D₀ ∣ ∏ p ∈ S', p →
      ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
      (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
        2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052
  (path_bound tail_bound B_step B_anti one_add_le_B mersenne_small two_mul_le)

/-! ### Section 1: Order-parity elimination and exact exponent lattice -/

lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)

lemma two_le_orderOf_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    2 ≤ orderOf (2 : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  have hpow : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hfin : IsOfFinOrder (2 : ZMod q) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, hq1, hpow⟩
  have hpos : 0 < orderOf (2 : ZMod q) := hfin.orderOf_pos
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h2eq1 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
    have h1eq0 : ((1 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h2eq1
    exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp h1eq0)
  omega

lemma dvd_two_pow_add_one_iff_zmod {q a : ℕ} :
    q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩

lemma orderOf_dvd_two_mul_and_not_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod q) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod q) ∣ a := by
  have hza : (2 : ZMod q) ^ a = -1 := dvd_two_pow_add_one_iff_zmod.mp hd
  refine ⟨?_, ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hza]
    norm_num
  · intro hdvd
    have h1 : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have h1eq : (1 : ZMod q) = -1 := h1.symm.trans hza
    have h20 : (2 : ZMod q) = 0 := by
      calc
        (2 : ZMod q) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by nth_rw 2 [h1eq]
        _ = 0 := add_neg_cancel 1
    exact two_ne_zero_zmod hq hq2 h20

lemma not_dvd_two_pow_add_one_of_odd_orderOf {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hodd : Odd (orderOf (2 : ZMod q))) : ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  obtain ⟨h2a, hna⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hd
  have hcop : Nat.Coprime (orderOf (2 : ZMod q)) 2 := Nat.coprime_two_right.mpr hodd
  exact hna (hcop.dvd_of_dvd_mul_left h2a)

lemma dvd_two_pow_half_orderOf_add_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  set d := orderOf (2 : ZMod q) / 2
  have ho2 : 2 ≤ orderOf (2 : ZMod q) := two_le_orderOf_two hq hq2
  have hd2 : 2 * d = orderOf (2 : ZMod q) := by
    obtain ⟨r, hr⟩ := heven
    omega
  have hsq : ((2 : ZMod q) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hd2]
    exact pow_orderOf_eq_one (2 : ZMod q)
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · have hdvd : orderOf (2 : ZMod q) ∣ d := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf (2 : ZMod q) ≤ d := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact dvd_two_pow_add_one_iff_zmod.mpr hneg

lemma dvd_two_pow_add_one_iff_exists_odd_mul {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    q ∣ 2 ^ a + 1 ↔ ∃ m : ℕ, Odd m ∧ a = (orderOf (2 : ZMod q) / 2) * m := by
  set d := orderOf (2 : ZMod q) / 2
  have hd2 : 2 * d = orderOf (2 : ZMod q) := by
    obtain ⟨r, hr⟩ := heven
    omega
  constructor
  · intro hdvd
    obtain ⟨h2a, hna⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hdvd
    rw [← hd2] at h2a hna
    have hda : d ∣ a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2a
    obtain ⟨m, rfl⟩ := hda
    refine ⟨m, ?_, rfl⟩
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hodd
    · exfalso
      apply hna
      exact ⟨t, by rw [ht]; ring⟩
    · exact hodd
  · rintro ⟨m, hm, rfl⟩
    have hzd : (2 : ZMod q) ^ d = -1 :=
      dvd_two_pow_add_one_iff_zmod.mp (dvd_two_pow_half_orderOf_add_one hq hq2 heven)
    apply dvd_two_pow_add_one_iff_zmod.mpr
    rw [pow_mul, hzd, hm.neg_one_pow]

lemma orderOf_two_zmod_three : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  decide

/-! ### Section 2: Lifting The Exponent (LTE) for odd powers `x ^ m + 1` -/

lemma odd_pow_add_one_factor {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 ∧ (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
  let QZ : ℤ := ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i
  have hgeom : QZ * (-(x : ℤ) - 1) = (-(x : ℤ)) ^ n - 1 := geom_sum_mul (-(x : ℤ)) n
  rw [hn.neg_pow] at hgeom
  have hmulZ : ((x : ℤ) + 1) * QZ = (x : ℤ) ^ n + 1 := by linarith
  have hQZ_nonneg : 0 ≤ QZ := by
    have hx1 : (0 : ℤ) < (x : ℤ) + 1 := by positivity
    have hxn : (0 : ℤ) < (x : ℤ) ^ n + 1 := by positivity
    nlinarith
  refine ⟨QZ.toNat, ?_, Int.toNat_of_nonneg hQZ_nonneg⟩
  have hcast : (QZ.toNat : ℤ) = QZ := Int.toNat_of_nonneg hQZ_nonneg
  have heqZ : (((x + 1) * QZ.toNat : ℕ) : ℤ) = ((x ^ n + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact hmulZ
  exact Int.ofNat.inj heqZ

lemma lte_coprime {q x n : ℕ} (hx : q ∣ x + 1) (hn : Odd n) (hnd : ¬ q ∣ n) :
    (x ^ n + 1).factorization q = (x + 1).factorization q := by
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hn
  have hQpos : 0 < Q := by
    by_contra! h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at hQmul
    omega
  have hxz : (x : ZMod q) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (x + 1) q).mpr hx
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hQmod : (Q : ZMod q) = (n : ZMod q) := by
    have h1 : ((Q : ℤ) : ZMod q) = ((∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i : ℤ) : ZMod q) :=
      congrArg (Int.cast : ℤ → ZMod q) hQZ
    rw [Int.cast_natCast] at h1
    rw [h1, Int.cast_sum]
    have hterm : ∀ i ∈ Finset.range n, (((-(x : ℤ)) ^ i : ℤ) : ZMod q) = 1 := by
      intro i _
      push_cast
      rw [hxz, neg_neg, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hnotqQ : ¬ q ∣ Q := by
    intro hqQ
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    rw [hQmod] at hQ0
    exact hnd ((ZMod.natCast_eq_zero_iff n q).mp hQ0)
  rw [← hQmul, Nat.factorization_mul (by omega) hQpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnotqQ, add_zero]

lemma lte_prime_step {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) :
    (x ^ q + 1).factorization q = (x + 1).factorization q + 1 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hqodd
  have hQpos : 0 < Q := by
    by_contra! h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at hQmul
    omega
  set w : ℕ := x + 1
  have hqw : (q : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr hx
  have hqw2 : (q : ℤ) ^ 2 ∣ (w : ℤ) ^ 2 := pow_dvd_pow_of_dvd hqw 2
  have hnegx : -(x : ℤ) = 1 - (w : ℤ) := by
    dsimp only [w]
    push_cast
    ring
  have hterm : ∀ i : ℕ, (q : ℤ) ^ 2 ∣ ((1 - (w : ℤ)) ^ i - (1 - (i : ℤ) * (w : ℤ))) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hid : (1 - (w : ℤ)) ^ (i + 1) - (1 - ((i + 1 : ℕ) : ℤ) * (w : ℤ)) =
          ((1 - (w : ℤ)) ^ i - (1 - (i : ℤ) * (w : ℤ))) * (1 - (w : ℤ)) +
            (i : ℤ) * (w : ℤ) ^ 2 := by
        push_cast
        ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hqw2 _)
  have hsum_dvd : (q : ℤ) ^ 2 ∣ (Q : ℤ) - ∑ i ∈ Finset.range q, (1 - (i : ℤ) * (w : ℤ)) := by
    rw [hQZ, hnegx, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hterm i
  have hsum_id : ∑ i ∈ Finset.range q, (1 - (i : ℤ) * (w : ℤ)) =
      (q : ℤ) - ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, Nat.cast_sum]
  have htri_dvd : (q : ℤ) ^ 2 ∣ ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by
    obtain ⟨r, hr⟩ := hqodd
    have htri : ∑ i ∈ Finset.range q, i = q * r := by
      have h2 := Finset.sum_range_id_mul_two q
      have hqsub : q - 1 = 2 * r := by omega
      rw [hqsub] at h2
      have hmul2 : (∑ i ∈ Finset.range q, i) * 2 = (q * r) * 2 := by
        rw [h2]
        ring
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul2
    have hqd : (q : ℤ) ∣ ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) := by
      rw [htri]
      exact ⟨(r : ℤ), by push_cast; ring⟩
    have hmul := mul_dvd_mul hqd hqw
    simpa [sq] using hmul
  have hQq : (q : ℤ) ^ 2 ∣ (Q : ℤ) - (q : ℤ) := by
    rw [hsum_id] at hsum_dvd
    have hid : (Q : ℤ) - (q : ℤ) =
        ((Q : ℤ) - ((q : ℤ) - ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ))) -
          ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by ring
    rw [hid]
    exact dvd_sub hsum_dvd htri_dvd
  have hqQ : q ∣ Q := by
    have h1 : (q : ℤ) ∣ (Q : ℤ) - (q : ℤ) :=
      (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hQq
    have h2 : (q : ℤ) ∣ (Q : ℤ) := by
      have := dvd_add h1 (dvd_refl (q : ℤ))
      simpa using this
    exact Int.natCast_dvd_natCast.mp h2
  have hnotq2Q : ¬ q ^ 2 ∣ Q := by
    intro hq2Q
    have h1 : (q : ℤ) ^ 2 ∣ (Q : ℤ) := by
      have := Int.natCast_dvd_natCast.mpr hq2Q
      simpa using this
    have h2 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have := dvd_sub h1 hQq
      simpa using this
    have h3 : q ^ 2 ∣ q := Int.natCast_dvd_natCast.mp (by simpa using h2)
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos h3
    have := hq.two_le
    nlinarith
  have hQfac : Q.factorization q = 1 := by
    have hge1 : 1 ≤ Q.factorization q := (hq.dvd_iff_one_le_factorization hQpos.ne').mp hqQ
    have hlt2 : Q.factorization q < 2 := by
      by_contra! hge2
      exact hnotq2Q ((hq.pow_dvd_iff_le_factorization hQpos.ne').mpr hge2)
    omega
  rw [← hQmul, Nat.factorization_mul (by omega) hQpos.ne', Finsupp.add_apply, hQfac]

lemma lte_prime_pow {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) :
    ∀ e : ℕ, q ∣ x ^ (q ^ e) + 1 ∧ (x ^ (q ^ e) + 1).factorization q = (x + 1).factorization q + e := by
  intro e
  induction e with
  | zero => simp [hx]
  | succ e ih =>
    have hpow : x ^ (q ^ (e + 1)) + 1 = (x ^ (q ^ e)) ^ q + 1 := by rw [pow_succ, pow_mul]
    rw [hpow]
    have hstep := lte_prime_step hq hq2 ih.1
    have hqd : q ∣ (x ^ (q ^ e)) ^ q + 1 := by
      obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := x ^ (q ^ e)) (hq.odd_of_ne_two hq2)
      exact ih.1.trans ⟨Q, hQmul.symm⟩
    exact ⟨hqd, by omega⟩

lemma lte_odd_mul {q x m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) (hm : Odd m) :
    (x ^ m + 1).factorization q = (x + 1).factorization q + m.factorization q := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  set e := m.factorization q
  set r := ordCompl[q] m
  have hsplit : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hr_odd : Odd r := hm.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hr_nd : ¬ q ∣ r := Nat.not_dvd_ordCompl hq hm0
  have hpe := lte_prime_pow hq hq2 hx e
  have hpow : x ^ m + 1 = (x ^ (q ^ e)) ^ r + 1 := by rw [← pow_mul, hsplit]
  rw [hpow, lte_coprime hpe.1 hr_odd hr_nd, hpe.2]

lemma lte_two_pow_mul {q d m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ d + 1) (hm : Odd m) :
    (2 ^ (d * m) + 1).factorization q = (2 ^ d + 1).factorization q + m.factorization q := by
  rw [pow_mul]
  exact lte_odd_mul hq hq2 hd hm

/-! ### Section 3: Permanent cofactor, closure compatibility, and balance invariants -/

lemma ordCompl_dvd_of_odd_mul {q d m : ℕ} (hq : q.Prime) (hm : Odd m) :
    ordCompl[q] (2 ^ d + 1) ∣ ordCompl[q] (2 ^ (d * m) + 1) := by
  obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := 2 ^ d) hm
  have hdvd : 2 ^ d + 1 ∣ 2 ^ (d * m) + 1 := ⟨Q, by rw [pow_mul, hQmul]⟩
  have h1 : ordCompl[q] (2 ^ d + 1) ∣
      q ^ (2 ^ (d * m) + 1).factorization q * ordCompl[q] (2 ^ (d * m) + 1) := by
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact (Nat.ordCompl_dvd (2 ^ d + 1) q).trans hdvd
  have hcop : Nat.Coprime (ordCompl[q] (2 ^ d + 1)) (q ^ (2 ^ (d * m) + 1).factorization q) :=
    ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left h1

lemma mem_S'_of_dvd {q k₀ j a c : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hd : c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p)) : c ∈ S' := by
  rw [hbal] at hd
  rcases hc.dvd_mul.mp hd with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hS' p hpS).1).mp hcp]

lemma not_sq_dvd_lhs {q k₀ j a c : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q) :
    ¬ c * c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by
  intro hd
  have hcS : c ∈ S' := mem_S'_of_dvd hq hS' hbal hc hc2 hcq ((dvd_mul_right c c).trans hd)
  rw [hbal, ← Finset.mul_prod_erase S' (fun p => p) hcS, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S'.erase c, p :=
    Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h1 with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hS' p (Finset.mem_of_mem_erase hpS)).1).mp hcp
    exact (Finset.ne_of_mem_erase hpS) heq.symm

lemma shift_dvd_inj {q k₀ j a c p p' : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ x ∈ S', x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (∏ x ∈ S', (1 + x)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ x ∈ S', x)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hp : p ∈ S') (hp' : p' ∈ S') (hd : c ∣ 1 + p) (hd' : c ∣ 1 + p') : p = p' := by
  by_contra hne
  apply not_sq_dvd_lhs hq hS' hbal hc hc2 hcq
  have hsub : ({p, p'} : Finset ℕ) ⊆ S' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have h1 : (1 + p) * (1 + p') ∣ ∏ x ∈ S', (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  exact dvd_mul_of_dvd_right ((mul_dvd_mul hd hd').trans h1) _

lemma factorization_q_balance {q k₀ j a : ℕ} {S' : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (2 ^ a + 1).factorization q + ∑ p ∈ S', (1 + p).factorization q = j := by
  have h1p_ne : ∀ p ∈ S', 1 + p ≠ 0 := fun _ _ => by omega
  have hp_ne : ∀ p ∈ S', p ≠ 0 := fun p hp => (hS' p hp).1.ne_zero
  have hprod1_ne : ∏ p ∈ S', (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1p_ne
  have hprod_ne : ∏ p ∈ S', p ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have hfac := congrArg (fun n : ℕ => n.factorization q) hbal
  try dsimp only at hfac
  rw [Nat.factorization_mul (by positivity) hprod1_ne, Finsupp.add_apply,
    Nat.factorization_prod h1p_ne, Finsupp.finsetSum_apply] at hfac
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
    Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.factorization_prod_primes
      (fun p hp => (hS' p hp).1) q] at hfac
  have hqnS : q ∉ S' := fun h => (hS' q h).2.2 rfl
  simpa [hqnS] using hfac

lemma rat_balance_eq {q k₀ j a : ℕ} {S' : Finset ℕ} (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) = (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
  have hpos : ∀ p ∈ S', (0 : ℚ) < (p : ℚ) := fun p hp => by exact_mod_cast (hS' p hp).1.pos
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S', (p : ℚ) := Finset.prod_pos hpos
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) := by positivity
  have h2split : (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1 - k₀) * (2 : ℚ) ^ (k₀ - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hcast : ((2 : ℚ) ^ a + 1) * ∏ p ∈ S', (1 + (p : ℚ)) =
      (2 : ℚ) ^ (a + 1 - k₀) * (q : ℚ) ^ j * ∏ p ∈ S', (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  have hprod_eq : ∏ p ∈ S', (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S', (1 + (p : ℚ))) / ∏ p ∈ S', (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := (hpos p hp).ne'
    field_simp
    ring
  rw [hprod_eq]
  have h1 : (1 + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by
    field_simp
  rw [h1, div_mul_div_comm, div_eq_div_iff (mul_pos h2a_pos hprod_pos).ne' h2k_pos.ne']
  calc
    ((2 : ℚ) ^ a + 1) * (∏ p ∈ S', (1 + (p : ℚ))) * (2 : ℚ) ^ (k₀ - 1)
        = (2 : ℚ) ^ (a + 1 - k₀) * (q : ℚ) ^ j * (∏ p ∈ S', (p : ℚ)) * (2 : ℚ) ^ (k₀ - 1) := by
          rw [hcast]
    _ = (q : ℚ) ^ j * (((2 : ℚ) ^ (a + 1 - k₀) * (2 : ℚ) ^ (k₀ - 1)) * ∏ p ∈ S', (p : ℚ)) := by
          ring
    _ = (q : ℚ) ^ j * ((2 : ℚ) ^ a * ∏ p ∈ S', (p : ℚ)) := by rw [← h2split]

lemma squarefree_D0_mul_shifts {q k₀ j d m : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hd1 : 1 ≤ d) (hm : Odd m)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    Squarefree (ordCompl[q] (2 ^ d + 1) * ∏ p ∈ S', ordCompl[q] (ordCompl[2] (1 + p))) := by
  set D₀ := ordCompl[q] (2 ^ d + 1)
  set P := ∏ p ∈ S', ordCompl[q] (ordCompl[2] (1 + p))
  have hD0_dvd : D₀ ∣ 2 ^ (d * m) + 1 :=
    (ordCompl_dvd_of_odd_mul hq hm).trans (Nat.ordCompl_dvd _ q)
  have hP_dvd : P ∣ ∏ p ∈ S', (1 + p) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun p _ => (Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2)
  have hDP_dvd_rhs : D₀ * P ∣ 2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
    rw [← hbal]
    exact mul_dvd_mul hD0_dvd hP_dvd
  have hD0_odd : Odd D₀ :=
    ((even_two.pow_of_ne_zero (by omega)).add_odd odd_one).of_dvd_nat (Nat.ordCompl_dvd _ q)
  have hP_odd : Odd P := by
    refine Finset.prod_induction _ (fun x => Odd x) (fun _ _ hx hy => hx.mul hy) odd_one fun p _ => ?_
    refine Nat.not_even_iff_odd.mp fun he => ?_
    have h2dvd : 2 ∣ ordCompl[2] (1 + p) := (even_iff_two_dvd.mp he).trans (Nat.ordCompl_dvd _ q)
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) h2dvd
  have hcop2 : Nat.Coprime (D₀ * P) (2 ^ (d * m + 1 - k₀)) :=
    (Nat.coprime_two_right.mpr (hD0_odd.mul hP_odd)).pow_right _
  have hcopqD0 : Nat.Coprime q D₀ :=
    hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))
  have hcopqP : Nat.Coprime q P :=
    Nat.coprime_prod_right_iff.mpr fun p _ =>
      hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (by omega)).ne')
  have hcopq : Nat.Coprime (D₀ * P) (q ^ j) := (hcopqD0.mul_right hcopqP).symm.pow_right j
  have hDP_dvd_S' : D₀ * P ∣ ∏ p ∈ S', p := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hDP_dvd_rhs
  exact (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.squarefree_prod_primes
    fun p hp => (hS' p hp).1).squarefree_of_dvd hDP_dvd_S'

/-! ### Section 4: Universal Graham weight ceiling -/

lemma B_ge_one {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma prod_mersenne_leaves_le {q : ℕ} {L₀ : Finset ℕ}
    (hL₀ : ∀ l ∈ L₀, l.Prime ∧ l ≠ q ∧ ∃ e, l + 1 = 2 ^ e) :
    ∏ l ∈ L₀, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      if q = 3 then (8388608 : ℚ) / 5803245 else 16777216 / 5803245 := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hB0 : ∀ l ∈ L₀, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hL₀ l hl).1.two_le]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L₀ (fun l => l < 8191) B
  have htail : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l ≤ 2048 / 2047 := by
    have htb := tail_bound _ (L₀.filter (fun l => ¬ l < 8191)) 8191 rfl (by norm_num)
      (fun l hl => by have := (Finset.mem_filter.mp hl).2; omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨e, he⟩ := (hL₀ l (Finset.mem_filter.mp hl).1).2.2
        obtain ⟨e', he'⟩ := (hL₀ l' (Finset.mem_filter.mp hl').1).2.2
        have hee : e < e' := by
          by_contra hcon
          have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine htb.trans ?_
    norm_num
  have htail0 : 0 ≤ ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l :=
    Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1
  rw [← hsplit]
  split_ifs with hq3
  · have hsub : L₀.filter (fun l => l < 8191) ⊆ ({7, 31, 127} : Finset ℕ) := by
      intro l hl
      obtain ⟨hl0, hlt⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlp, hlq, e, he⟩ := hL₀ l hl0
      have hms := mersenne_small hlp he hlt
      have hl3 : l ≠ 3 := hq3 ▸ hlq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hms with rfl | rfl | rfl | rfl
      · exact absurd rfl hl3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hsmall : ∏ l ∈ L₀.filter (fun l => l < 8191), B l ≤ B 7 * B 31 * B 127 := by
      have h := Finset.prod_le_prod_of_subset_of_one_le (f := B) hsub
        (fun i hi => hB0 i (Finset.mem_filter.mp hi).1)
        (fun i hi _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> exact B_ge_one (by decide))
      have heval : ∏ l ∈ ({7, 31, 127} : Finset ℕ), B l = B 7 * B 31 * B 127 := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        ring
      rwa [heval] at h
    calc
      (∏ l ∈ L₀.filter (fun l => l < 8191), B l) *
          (∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l)
          ≤ (B 7 * B 31 * B 127) * (2048 / 2047) :=
            mul_le_mul hsmall htail htail0 (by dsimp only [B]; norm_num)
      _ = 8388608 / 5803245 := by dsimp only [B]; norm_num
  · have hsub : L₀.filter (fun l => l < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro l hl
      obtain ⟨hl0, hlt⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlp, _, e, he⟩ := hL₀ l hl0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact mersenne_small hlp he hlt
    have hsmall : ∏ l ∈ L₀.filter (fun l => l < 8191), B l ≤ B 3 * B 7 * B 31 * B 127 := by
      have h := Finset.prod_le_prod_of_subset_of_one_le (f := B) hsub
        (fun i hi => hB0 i (Finset.mem_filter.mp hi).1)
        (fun i hi _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> exact B_ge_one (by decide))
      have heval : ∏ l ∈ ({3, 7, 31, 127} : Finset ℕ), B l = B 3 * B 7 * B 31 * B 127 := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_singleton]
        ring
      rwa [heval] at h
    calc
      (∏ l ∈ L₀.filter (fun l => l < 8191), B l) *
          (∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l)
          ≤ (B 3 * B 7 * B 31 * B 127) * (2048 / 2047) :=
            mul_le_mul hsmall htail htail0 (by dsimp only [B]; norm_num)
      _ = 16777216 / 5803245 := by dsimp only [B]; norm_num

lemma prod_q_leaves_le {q jrem : ℕ} {Lq : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hLq : ∀ l ∈ Lq, l.Prime ∧ l ≠ 2 ∧ q ∣ l + 1 ∧
      ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q))
    (hsum : ∑ l ∈ Lq, (l + 1).factorization q ≤ jrem) :
    ∏ l ∈ Lq, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ jrem)
        (∏ t ∈ Finset.Icc 1 jrem, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hB0 : ∀ l ∈ Lq, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hLq l hl).1.two_le]
  refine le_min ?_ ?_
  · have hbound : ∀ l ∈ Lq, B l ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      intro l hl
      have h2q : 2 * q ≤ l + 1 :=
        two_mul_le hq hq2 (hLq l hl).1 (hLq l hl).2.1 (hLq l hl).2.2.1
      have hba : B l ≤ B (2 * q - 1) := B_anti (by omega) (by omega)
      have heq : B (2 * q - 1) = (q : ℚ) / ((q : ℚ) - 1) := by
        dsimp only [B]
        have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
        ring
      exact heq ▸ hba
    have hcard_le : Lq.card ≤ jrem := by
      have h1 : Lq.card = ∑ _l ∈ Lq, (1 : ℕ) := by simp
      have h2 : ∑ _l ∈ Lq, (1 : ℕ) ≤ ∑ l ∈ Lq, (l + 1).factorization q :=
        Finset.sum_le_sum fun l hl =>
          (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.1
      omega
    have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc
      ∏ l ∈ Lq, B l ≤ ∏ _l ∈ Lq, ((q : ℚ) / ((q : ℚ) - 1)) := Finset.prod_le_prod hB0 hbound
      _ = ((q : ℚ) / ((q : ℚ) - 1)) ^ Lq.card := Finset.prod_const _
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ jrem := pow_le_pow_right₀ hbase_ge1 hcard_le
  · have hmaps : ∀ l ∈ Lq, (l + 1).factorization q ∈ Finset.Icc 1 jrem := by
      intro l hl
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.1
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans hsum
    rw [← Finset.prod_fiberwise_of_maps_to hmaps B]
    refine Finset.prod_le_prod
      (fun t _ => Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1)
      fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hqt3 : 3 ≤ q ^ t := calc
      3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have htb := tail_bound _ (Lq.filter (fun l => (l + 1).factorization q = t))
      (2 * q ^ t - 1) rfl (by omega)
      (fun l hl => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2
        rw [hteq] at he
        have he1 : 1 ≤ e := by
          by_contra! he0
          have h0 : e = 0 := by omega
          rw [h0, pow_zero, one_mul] at he
          have hodd_qt : Odd (q ^ t) := (hq.odd_of_ne_two hq2).pow
          have hev_l1 : Even (l + 1) := ((hLq l hlL).1.odd_of_ne_two (hLq l hlL).2.1).add_one
          rw [he] at hev_l1
          obtain ⟨u, hu⟩ := hodd_qt
          obtain ⟨v, hv⟩ := hev_l1
          omega
        have h2e : 2 ≤ 2 ^ e := calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
        have hmul : 2 * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) h2e
        omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨hlL', hteq'⟩ := Finset.mem_filter.mp hl'
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2
        obtain ⟨e', he'⟩ := (hLq l' hlL').2.2.2
        rw [hteq] at he
        rw [hteq'] at he'
        have hee : e < e' := by
          by_contra hcon
          have hpow : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : 2 ^ e' * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
          omega
        have hpow : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 ^ (e + 1) * q ^ t ≤ 2 ^ e' * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
        have hmul2 : 2 * (2 ^ e * q ^ t) ≤ 2 ^ e' * q ^ t :=
          le_trans (le_of_eq (by ring)) hmul
        omega)
    have heq : (((2 * q ^ t - 1 : ℕ) : ℚ) + 1) / (((2 * q ^ t - 1 : ℕ) : ℚ) - 3) =
        (q : ℚ) ^ t / ((q : ℚ) ^ t - 2) := by
      have hcast : ((2 * q ^ t - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ t - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hqt' : (3 : ℚ) ≤ (q : ℚ) ^ t := by exact_mod_cast hqt3
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact heq ▸ htb

lemma graham_weight_ceiling {q k₀ j a v₀ : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hv₀ : v₀ ≤ (2 ^ a + 1).factorization q)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤
      (if q = 3 then (8388608 : ℚ) / 5803245 else 16777216 / 5803245) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[q] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * q ^ ((p + 1).factorization q) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[q] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : q ^ m.factorization q * ordCompl[q] m = m :=
      Nat.ordProj_mul_ordCompl_eq_self m q
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization q = (p + 1).factorization q := by
      have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : q ^ (p + 1).factorization q = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]
    exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q := by
    intro p hne
    have ho1 : ordCompl[q] (ordCompl[2] (p + 1)) ≠ 1 :=
      fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [h2] at h3
      have hd : 2 ∣ ordCompl[2] (p + 1) := h3.trans (Nat.ordCompl_dvd _ q)
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hd
    · intro hqeq
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_mem_of_ne_one : ∀ p ∈ S', g p ≠ 1 → g p ∈ S' := by
    intro p hp hne
    obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p hne
    have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
    exact mem_S'_of_dvd hq hS' hbal hgp hg2 hgq
      (dvd_mul_of_dvd_right (hd1.trans (Finset.dvd_prod_of_mem _ hp)) _)
  have hg_ne_one_of_mem : ∀ p ∈ S', g p ∈ S' → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hS' (g p) hmem).1
    rw [h1] at hprime
    exact Nat.not_prime_one hprime
  have hpath : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ S'.filter (fun l => g l ∉ S'), B l := by
    refine path_bound g B S'.card S' rfl
      (fun p hp => (hS' p hp).1.pos)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have h2m := two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)
        have := hgp.two_le
        omega)
      (fun p hp p' hp' hgmem heq => by
        obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
        have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
        exact shift_dvd_inj hq hS' hbal hgp hg2 hgq hp hp' hd1 hd2)
      (fun p hp => one_add_le_B (hS' p hp).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        exact B_step hgp.two_le (two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)))
  set L := S'.filter (fun l => g l ∉ S')
  have hleaf_form : ∀ l ∈ L, ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q) := by
    intro l hl
    obtain ⟨hlS, hgl⟩ := Finset.mem_filter.mp hl
    by_cases h1 : g l = 1
    · exact hg_eq_one l h1
    · exact absurd (hg_mem_of_ne_one l hlS h1) hgl
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun l => q ∣ l + 1) B
  set Lq := L.filter (fun l => q ∣ l + 1)
  set L₀ := L.filter (fun l => ¬ q ∣ l + 1)
  have hL0_le : ∏ l ∈ L₀, B l ≤
      if q = 3 then (8388608 : ℚ) / 5803245 else 16777216 / 5803245 := by
    refine prod_mersenne_leaves_le fun l hl => ?_
    obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
    have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
    obtain ⟨e, he⟩ := hleaf_form l hlL
    rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
    exact ⟨(hS' l hlS).1, (hS' l hlS).2.2, e, he⟩
  have hLq_sum : ∑ l ∈ Lq, (l + 1).factorization q ≤ j - v₀ := by
    have hsub : Lq ⊆ S' := fun l hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hsum1 : ∑ l ∈ Lq, (l + 1).factorization q ≤ ∑ p ∈ S', (1 + p).factorization q := by
      have hcongr : ∑ l ∈ Lq, (l + 1).factorization q = ∑ l ∈ Lq, (1 + l).factorization q :=
        Finset.sum_congr rfl fun l _ => by rw [add_comm]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hbalq := factorization_q_balance hq hq2 hS' hbal
    omega
  have hLq_le : ∏ l ∈ Lq, B l ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
    refine prod_q_leaves_le hq hq2 (fun l hl => ?_) hLq_sum
    obtain ⟨hlL, hqd⟩ := Finset.mem_filter.mp hl
    have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
    exact ⟨(hS' l hlS).1, (hS' l hlS).2.1, hqd, hleaf_form l hlL⟩
  have hLq0 : 0 ≤ ∏ l ∈ Lq, B l := Finset.prod_nonneg fun l hl => by
    have hlS : l ∈ S' := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    linarith [B_ge_one (hS' l hlS).1.two_le]
  have hWbase0 : (0 : ℚ) ≤ if q = 3 then (8388608 : ℚ) / 5803245 else 16777216 / 5803245 := by
    split_ifs <;> norm_num
  calc
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ L, B l := hpath
    _ = (∏ l ∈ L₀, B l) * (∏ l ∈ Lq, B l) := by rw [← hsplit, mul_comm]
    _ ≤ (if q = 3 then (8388608 : ℚ) / 5803245 else 16777216 / 5803245) *
          min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
            (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) :=
        mul_le_mul hL0_le hLq_le hLq0 hWbase0

lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

lemma finite_of_weight_lt {q k₀ j : ℕ} {A : Set ℕ} {W : ℚ}
    (hk₀ : 2 ≤ k₀) (hW_lt : W < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1))
    (hA : ∀ a ∈ A, k₀ ≤ a ∧ ∃ S' : Finset ℕ,
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
      ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ W) :
    A.Finite := by
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  set N : ℕ := Nat.ceil (W / (R - W)) + 1
  refine (Finset.range N).finite_toSet.subset ?_
  intro a ha
  obtain ⟨hka, S', hS', hbal, hprod_le⟩ := hA a ha
  have hrat : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) = R :=
    rat_balance_eq hka hk₀ hS' hbal
  have hR_le : R ≤ (1 + 1 / (2 : ℚ) ^ a) * W := by
    rw [← hrat]
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hRW_pos : (0 : ℚ) < R - W := by linarith
  have h2a_le : (2 : ℚ) ^ a ≤ W / (R - W) := by
    have h1 : R - W ≤ W / (2 : ℚ) ^ a := by
      linarith [show (1 + 1 / (2 : ℚ) ^ a) * W = W + W / (2 : ℚ) ^ a by ring]
    have h2 : (R - W) * (2 : ℚ) ^ a ≤ W := (le_div_iff₀ h2a_pos).mp h1
    rw [le_div_iff₀ hRW_pos]
    linarith
  have ha_lt : (a : ℚ) < (2 : ℚ) ^ a := by exact_mod_cast nat_lt_two_pow a
  have hceil : W / (R - W) ≤ (Nat.ceil (W / (R - W)) : ℚ) := Nat.le_ceil _
  have ha_lt_N : (a : ℚ) < (N : ℚ) := by
    dsimp only [N]
    push_cast
    linarith
  have haN : a < N := by exact_mod_cast ha_lt_N
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr haN)

/-! ### Section 5: Egyptian-product cardinality equivalence -/

lemma one_add_inv_pow_le (m n : ℕ) (hm : 1 ≤ m) :
    (1 + 1 / (m : ℚ)) ^ n ≤ 1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm' : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
    have h1m : (0 : ℚ) ≤ 1 + 1 / (m : ℚ) := by positivity
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hcast : ((2 ^ (n + 1) - 1 : ℕ) : ℚ) = 2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1 := by
      have h2n1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
      rw [Nat.cast_sub h2n1, Nat.cast_sub h2n]
      push_cast
      rw [pow_succ]
      ring
    have hc0 : (0 : ℚ) ≤ ((2 ^ n - 1 : ℕ) : ℚ) := by positivity
    have hstep : (1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) ≤
        1 + (2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1) / (m : ℚ) := by
      have hsq : ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ)) ≤
          ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := by
        have hdiv1 : 1 / (m : ℚ) ≤ 1 := by
          rw [div_le_one hm_pos]
          exact hm'
        calc
          ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ))
              ≤ ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * 1 :=
                mul_le_mul_of_nonneg_left hdiv1 (div_nonneg hc0 hm_pos.le)
          _ = ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) := mul_one _
      linarith [
        show (1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ)) * (1 + 1 / (m : ℚ)) =
          1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) + 1 / (m : ℚ) +
            ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring,
        show 1 + (2 * ((2 ^ n - 1 : ℕ) : ℚ) + 1) / (m : ℚ) =
          1 + ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) + 1 / (m : ℚ) +
            ((2 ^ n - 1 : ℕ) : ℚ) / (m : ℚ) by ring]
    rw [pow_succ, hcast]
    exact (mul_le_mul_of_nonneg_right ih h1m).trans hstep

lemma finite_of_prod_one_add_inv_eq :
    ∀ M : ℕ, ∀ R : ℚ, 1 < R →
      {T : Finset ℕ | T.card ≤ M ∧ (∀ x ∈ T, 0 < x) ∧
        ∏ x ∈ T, (1 + 1 / (x : ℚ)) = R}.Finite := by
  intro M
  induction M with
  | zero =>
    intro R hR
    have hempty : {T : Finset ℕ | T.card ≤ 0 ∧ (∀ x ∈ T, 0 < x) ∧
        ∏ x ∈ T, (1 + 1 / (x : ℚ)) = R} = ∅ := by
      ext T
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hcard, _, hprod⟩
      have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hT0, Finset.prod_empty] at hprod
      linarith
    rw [hempty]
    exact Set.finite_empty
  | succ M ih =>
    intro R hR
    set B : ℕ := Nat.ceil (((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (R - 1))
    have hfin : (⋃ m ∈ (Finset.Icc 1 B : Set ℕ),
        if 1 < R / (1 + 1 / (m : ℚ)) then
          (insert m) '' {T' : Finset ℕ | T'.card ≤ M ∧ (∀ x ∈ T', 0 < x) ∧
            ∏ x ∈ T', (1 + 1 / (x : ℚ)) = R / (1 + 1 / (m : ℚ))}
        else {({m} : Finset ℕ)}).Finite := by
      refine (Finset.Icc 1 B).finite_toSet.biUnion fun m _ => ?_
      split_ifs with h
      · exact (ih (R / (1 + 1 / (m : ℚ))) h).image (insert m)
      · exact Set.finite_singleton _
    refine hfin.subset ?_
    rintro T ⟨hcard, hpos, hprod⟩
    have hTne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.prod_empty] at hprod
      linarith
    set m := T.min' hTne
    have hmT : m ∈ T := Finset.min'_mem T hTne
    have hm1 : 1 ≤ m := hpos m hmT
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm1
    have hR_le : R ≤ 1 + ((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := by
      calc
        R = ∏ x ∈ T, (1 + 1 / (x : ℚ)) := hprod.symm
        _ ≤ ∏ _x ∈ T, (1 + 1 / (m : ℚ)) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun x hx => ?_
            have hmx : (m : ℚ) ≤ (x : ℚ) := by exact_mod_cast Finset.min'_le T x hx
            linarith [one_div_le_one_div_of_le hm_pos hmx]
        _ = (1 + 1 / (m : ℚ)) ^ T.card := Finset.prod_const _
        _ ≤ (1 + 1 / (m : ℚ)) ^ (M + 1) := by
            have h0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
            exact pow_le_pow_right₀ (by linarith) hcard
        _ ≤ 1 + ((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (m : ℚ) := one_add_inv_pow_le m (M + 1) hm1
    have hmB : m ≤ B := by
      have hR1 : (0 : ℚ) < R - 1 := by linarith
      have h1 : (R - 1) * (m : ℚ) ≤ ((2 ^ (M + 1) - 1 : ℕ) : ℚ) :=
        (le_div_iff₀ hm_pos).mp (by linarith)
      have h2 : (m : ℚ) ≤ ((2 ^ (M + 1) - 1 : ℕ) : ℚ) / (R - 1) := by
        rw [le_div_iff₀ hR1]
        linarith
      have h3 : (m : ℚ) ≤ (B : ℚ) := h2.trans (Nat.le_ceil _)
      exact_mod_cast h3
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm1, hmB⟩)) ?_
    set T' := T.erase m
    have hT'_card : T'.card ≤ M := by
      have h : T'.card = T.card - 1 := Finset.card_erase_of_mem hmT
      omega
    have hT'_pos : ∀ x ∈ T', 0 < x := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
    have h1m_pos : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
    have hT'_prod : ∏ x ∈ T', (1 + 1 / (x : ℚ)) = R / (1 + 1 / (m : ℚ)) := by
      have hmul := Finset.mul_prod_erase T (fun x : ℕ => 1 + 1 / (x : ℚ)) hmT
      rw [hprod] at hmul
      rw [eq_div_iff h1m_pos.ne']
      linarith
    split_ifs with hRm
    · exact ⟨T', ⟨hT'_card, hT'_pos, hT'_prod⟩, Finset.insert_erase hmT⟩
    · have hT'_empty : T' = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hT'_pos x hx
        have hx_gt1 : (1 : ℚ) < 1 + 1 / (x : ℚ) := by
          have : (0 : ℚ) < 1 / (x : ℚ) := by positivity
          linarith
        have hrest_ge1 : (1 : ℚ) ≤ ∏ y ∈ T'.erase x, (1 + 1 / (y : ℚ)) :=
          Finset.one_le_prod fun y _ => by
            have : (0 : ℚ) ≤ 1 / (y : ℚ) := by positivity
            linarith
        have hprod_gt1 : (1 : ℚ) < ∏ y ∈ T', (1 + 1 / (y : ℚ)) := by
          rw [← Finset.mul_prod_erase T' (fun y : ℕ => 1 + 1 / (y : ℚ)) hx]
          nlinarith
        rw [hT'_prod] at hprod_gt1
        exact hRm hprod_gt1
      have hTeq : T = {m} := by
        have h := Finset.insert_erase hmT
        have h0 : T.erase m = ∅ := hT'_empty
        rw [h0] at h
        simpa using h.symm
      exact Set.mem_singleton_iff.mpr hTeq

lemma finite_of_uniform_card_bound {q k₀ j M : ℕ} {A : Set ℕ}
    (hk₀ : 2 ≤ k₀) (hlt : 2 ^ (k₀ - 1) < q ^ j)
    (hA : ∀ a ∈ A, k₀ ≤ a ∧ ∃ S' : Finset ℕ, S'.card ≤ M ∧
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    A.Finite := by
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  have hR : 1 < R := by
    have h2k : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) := by positivity
    rw [one_lt_div h2k]
    exact_mod_cast hlt
  have hF := finite_of_prod_one_add_inv_eq (M + 1) R hR
  have hU : (⋃ T ∈ {T : Finset ℕ | T.card ≤ M + 1 ∧ (∀ x ∈ T, 0 < x) ∧
      ∏ x ∈ T, (1 + 1 / (x : ℚ)) = R}, (T : Set ℕ)).Finite :=
    hF.biUnion fun T _ => T.finite_toSet
  have hinj : Function.Injective (fun a : ℕ => 2 ^ a) := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hxy (ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
    · exact absurd hxy (ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
  refine (hU.preimage hinj.injOn).subset ?_
  intro a ha
  obtain ⟨hka, S', hScard, hS', hbal⟩ := hA a ha
  have h2a_notin : 2 ^ a ∉ S' := by
    intro hmem
    have hodd : Odd (2 ^ a) := (hS' (2 ^ a) hmem).1.odd_of_ne_two (hS' (2 ^ a) hmem).2.1
    have hev : Even (2 ^ a) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨u, hu⟩ := hodd
    obtain ⟨v, hv⟩ := hev
    omega
  refine Set.mem_preimage.mpr (Set.mem_biUnion (x := insert (2 ^ a) S') ?_ ?_)
  · refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h2a_notin]
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · positivity
      · exact (hS' x hxS).1.pos
    · rw [Finset.prod_insert h2a_notin]
      push_cast
      exact rat_balance_eq hka hk₀ hS' hbal
  · exact Finset.mem_coe.mpr (Finset.mem_insert_self (2 ^ a) S')

/-! ### Section 6: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 q k₀ j hq hq2 hk₀ hj hlt
  classical
  set A : Set ℕ :=
    {a : ℕ | k₀ ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
  -- Empty witness set is trivially finite.
  by_cases hAemp : A = ∅
  · rw [hAemp]
    exact Set.finite_empty
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hAemp
  -- 1. Order-parity elimination: Odd (orderOf (2 : ZMod q)) rules out q ∣ 2^a + 1.
  rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with heven | hodd
  swap
  · exfalso
    exact not_dvd_two_pow_add_one_of_odd_orderOf hq hq2 hodd ha₀.2.1
  -- 2. Exact exponent lattice + LTE + permanent cofactor D₀.
  set d := orderOf (2 : ZMod q) / 2
  have ho2 : 2 ≤ orderOf (2 : ZMod q) := two_le_orderOf_two hq hq2
  have hd1 : 1 ≤ d := by omega
  have hqd : q ∣ 2 ^ d + 1 := dvd_two_pow_half_orderOf_add_one hq hq2 heven
  set v₀ := (2 ^ d + 1).factorization q
  set D₀ := ordCompl[q] (2 ^ d + 1)
  have h_extract : ∀ a ∈ A, ∃ m : ℕ, Odd m ∧ a = d * m ∧
      (2 ^ a + 1).factorization q = v₀ + m.factorization q ∧
      D₀ ∣ ordCompl[q] (2 ^ a + 1) := by
    intro a ha
    obtain ⟨m, hm_odd, rfl⟩ := (dvd_two_pow_add_one_iff_exists_odd_mul hq hq2 heven).mp ha.2.1
    exact ⟨m, hm_odd, rfl, lte_two_pow_mul hq hq2 hqd hm_odd, ordCompl_dvd_of_odd_mul hq hm_odd⟩
  obtain ⟨m₀, hm₀_odd, ha₀_eq, hlte₀, hD0_dvd₀⟩ := h_extract a₀ ha₀
  have hv0_le : v₀ ≤ j := by
    have := ha₀.2.2.1
    omega
  have hsqD0 : Squarefree D₀ := ha₀.2.2.2.1.squarefree_of_dvd hD0_dvd₀
  -- 3. Universal Graham weight ceiling: close all triples with W(q, j - v₀) < q^j / 2^(k₀ - 1).
  set W_base : ℚ := if q = 3 then (8388608 : ℚ) / 5803245 else 16777216 / 5803245
  set W_q : ℚ := min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
    (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
  set W : ℚ := W_base * W_q
  by_cases hW_lt : W < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  · refine finite_of_weight_lt hk₀ hW_lt fun a ha => ?_
    obtain ⟨m, _, _, hlte, _⟩ := h_extract a ha
    obtain ⟨hka, _, _, _, S', _, _, hS', _, hbal⟩ := ha
    exact ⟨hka, S', hS', hbal, graham_weight_ceiling hq hq2 (by omega) hS' hbal⟩
  have hW_le : (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ W := not_lt.mp hW_lt
  -- 4. Split surviving narrow core: q = 3 (closes j = 1 unconditionally, dispatches j ≥ 2 to H1)
  --    vs 5 ≤ q (builds closure witness T₀ from (a₀, S₀), dispatches to H2).
  by_cases hq3 : q = 3
  · subst hq3
    have hd_eq : d = 1 := by
      dsimp only [d]
      rw [orderOf_two_zmod_three]
    have hv0_eq : v₀ = 1 := by
      dsimp only [v₀]
      rw [hd_eq, show 2 ^ 1 + 1 = 3 by decide, Nat.prime_three.factorization, Finsupp.single_eq_same]
    have hW_le3 : (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
        ((8388608 : ℚ) / 5803245) *
          min (((3 : ℚ) / 2) ^ (j - 1))
            (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) := by
      have h32 : (3 : ℚ) / ((3 : ℚ) - 1) = (3 : ℚ) / 2 := by norm_num
      simpa [W, W_base, W_q, hv0_eq, h32] using hW_le
    by_cases hj2 : 2 ≤ j
    · obtain ⟨M, hM⟩ := h1 k₀ j hk₀ hj2 hlt hW_le3
      refine finite_of_uniform_card_bound (M := M) hk₀ hlt fun a ha => ?_
      obtain ⟨m, hm_odd, ha_eq, hlte, _⟩ := h_extract a ha
      obtain ⟨hka, _, hvle, hsq, S', hScard1, hScard2, hS', hord_dvd, hbal⟩ := ha
      have ha_m : a = m := by rw [ha_eq, hd_eq, one_mul]
      have ha_odd : Odd a := ha_m ▸ hm_odd
      have ha_fac : a.factorization 3 ≤ j - 1 := by rw [ha_m]; omega
      exact ⟨hka, S', hM a S' hka ha_odd ha_fac hsq hScard1 hScard2 hS' hord_dvd hbal, hS', hbal⟩
    · -- Unconditional closure of (q = 3, j = 1): 8388608 / 5803245 < 3 / 2.
      exfalso
      have hj1 : j = 1 := by omega
      rw [hj1] at hlt hW_le3
      have hk0_2 : k₀ = 2 := by
        by_contra hne2
        have h3le : 2 ^ 2 ≤ 2 ^ (k₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hlt h3le
        omega
      rw [hk0_2, show Finset.Icc 1 (1 - 1) = ∅ by decide, Finset.prod_empty,
        Nat.sub_self, pow_zero, min_self] at hW_le3
      norm_num at hW_le3
  · have hq4 : q ≠ 4 := by
      intro h4
      rw [h4] at hq
      norm_num at hq
    have hq5 : 5 ≤ q := by have := hq.two_le; omega
    have hW_le5 : (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
        ((16777216 : ℚ) / 5803245) *
          min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
            (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
      simpa [W, W_base, W_q, hq3] using hW_le
    obtain ⟨hka₀, _, _, _, S₀, _, _, hS₀, hord₀_dvd, hbal₀⟩ := ha₀
    have hT0 : ∃ T₀ : Finset ℕ, D₀.primeFactors ⊆ T₀ ∧
        (∀ p ∈ T₀, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∀ p ∈ T₀, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + p → r ∈ T₀) ∧
        Squarefree (D₀ * ∏ p ∈ T₀, ordCompl[q] (ordCompl[2] (1 + p))) ∧
        v₀ + ∑ p ∈ T₀, (1 + p).factorization q ≤ j ∧
        ∏ p ∈ T₀, (1 + 1 / (p : ℚ)) < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
      refine ⟨S₀, ?_, hS₀, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hrd : r ∣ ∏ p ∈ S₀, p :=
          (Nat.dvd_of_mem_primeFactors hr).trans (hD0_dvd₀.trans hord₀_dvd)
        obtain ⟨p, hpS, hrp'⟩ := (hrp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hrd
        rwa [(Nat.prime_dvd_prime_iff_eq hrp (hS₀ p hpS).1).mp hrp']
      · intro p hp r hr hr2 hrq hrd
        exact mem_S'_of_dvd hq hS₀ hbal₀ hr hr2 hrq
          (dvd_mul_of_dvd_right (hrd.trans (Finset.dvd_prod_of_mem _ hp)) _)
      · rw [ha₀_eq] at hbal₀
        exact squarefree_D0_mul_shifts hq hd1 hm₀_odd hS₀ hbal₀
      · have hbalq := factorization_q_balance hq hq2 hS₀ hbal₀
        omega
      · have hrat₀ := rat_balance_eq hka₀ hk₀ hS₀ hbal₀
        have hprod0 : (0 : ℚ) < ∏ p ∈ S₀, (1 + 1 / (p : ℚ)) :=
          Finset.prod_pos fun p _ => by positivity
        have h1lt : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a₀ := by
          have : (0 : ℚ) < 1 / (2 : ℚ) ^ a₀ := by positivity
          linarith
        nlinarith
    obtain ⟨M, hM⟩ := h2 q k₀ j hq hq5 hk₀ hj hlt heven hv0_le hsqD0 hT0 hW_le5
    refine finite_of_uniform_card_bound (M := M) hk₀ hlt fun a ha => ?_
    obtain ⟨m, hm_odd, ha_eq, hlte, hD0_dvd⟩ := h_extract a ha
    obtain ⟨hka, _, hvle, hsq, S', hScard1, hScard2, hS', hord_dvd, hbal⟩ := ha
    have hm_fac : m.factorization q ≤ j - v₀ := by omega
    have hD0_S' : D₀ ∣ ∏ p ∈ S', p := hD0_dvd.trans hord_dvd
    rw [ha_eq] at hka hsq hScard2 hord_dvd hbal
    exact ⟨by rw [ha_eq]; exact hka, S',
      hM m S' hka hm_odd hm_fac hsq hScard1 hScard2 hS' hD0_S' hord_dvd hbal,
      hS', by rw [ha_eq]; exact hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
