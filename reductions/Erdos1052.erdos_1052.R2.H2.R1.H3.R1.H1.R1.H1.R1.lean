import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1

/-!
Rank-size and unique-parent leaf reduction for `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1`.

Unconditionally proved below:
1. `index_rank_spec`: Setting `rank p = (T.filter (· < p)).card` satisfies `rank p ≤ T.card` and
   `rank q < rank p` along every edge `q ∣ p + 1` in `T` (so bounding `T.card` suffices for `H1`).
2. `prime_pow_of_card_one`: Rewrites `d` as `q ^ j` (`q` odd prime, `j ≥ 1`) with `2 ^ k * q ≠ q ^ j * (q + 1)`.
3. `q_sink_card_le`: At most `j` primes `p ∈ T` satisfy `q ∣ 1 + p`.
4. `sink_mersenne_or_q`: Any sink `p ∈ T` (with no divisor `r ∈ T` of `1 + p`) is either Mersenne
   (`ordCompl[2] (1 + p) = 1`) or satisfies `q ∣ 1 + p`.
5. `unique_parent`: Every `r ∈ T` divides `1 + p` for at most one `p ∈ T`.

This reduces the target cleanly to:
- `H1`: Bounding the Mersenne sinks in `T`, and
- `H2`: Bounding the non-sink vertices in `T` under unique parentage and `≤ j` `q`-sinks.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1

private lemma lt_of_odd_prime_dvd_succ {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ p + 1) : q < p := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hdvd
  have hle : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q
  have hq2' : 2 ≤ q := hq.two_le
  omega

private lemma index_rank_spec {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) :
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ T.card) ∧
      ∀ p ∈ T, ∀ q ∈ T, q ∣ p + 1 → rank q < rank p := by
  refine ⟨fun p => (T.filter (· < p)).card, ?_, ?_⟩
  · intro p _
    exact Finset.card_filter_le T (· < p)
  · intro p hp q hq hdvd
    have hqp : q < p := lt_of_odd_prime_dvd_succ (hT p hp).1 (hT p hp).2
      (hT q hq).1 (hT q hq).2 hdvd
    have hsub : insert q (T.filter (· < q)) ⊆ T.filter (· < p) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hq, hqp⟩
      · obtain ⟨hxT, hxq⟩ := Finset.mem_filter.mp hx'
        exact Finset.mem_filter.mpr ⟨hxT, lt_trans hxq hqp⟩
    have hnotin : q ∉ T.filter (· < q) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotin] at hcard
    dsimp only
    omega

private lemma prime_pow_of_card_one {d : ℕ} (hodd : Odd d) (_hgt : 1 < d)
    (hcard : d.primeFactors.card = 1) :
    ∃ q j : ℕ, q.Prime ∧ q ≠ 2 ∧ 1 ≤ j ∧ d = q ^ j := by
  have hd0 : d ≠ 0 := hodd.pos.ne'
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hcard
  have hq_mem : q ∈ d.primeFactors := by rw [hq_pf]; exact Finset.mem_singleton_self q
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq2 : q ≠ 2 := by
    intro h2
    have hd2 : 2 ∣ d := h2 ▸ Nat.dvd_of_mem_primeFactors hq_mem
    obtain ⟨m, hm⟩ := hodd
    omega
  set j : ℕ := d.factorization q
  have hj1 : 1 ≤ j := hq.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hq_mem)
  have hd_eq : d = q ^ j := by
    have hprod := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, Nat.support_factorization, hq_pf, Finset.prod_singleton] at hprod
    exact hprod.symm
  exact ⟨q, j, hq, hq2, hj1, hd_eq⟩

private lemma factorization_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  classical
  have hne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ T, p.factorization r = ∑ p ∈ T, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hT p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq T r (fun _ => (1 : ℕ))]

private lemma q_sink_card_le {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (_hj : 1 ≤ j)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    (T.filter (fun p => q ∣ 1 + p)).card ≤ j := by
  let Sq := T.filter (fun p => q ∣ 1 + p)
  have hqdvd_sq : q ^ Sq.card ∣ ∏ p ∈ Sq, (1 + p) := by
    have : ∏ _p ∈ Sq, q ∣ ∏ p ∈ Sq, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (Finset.mem_filter.mp hp).2
    simpa using this
  have hsq_dvd_T : ∏ p ∈ Sq, (1 + p) ∣ ∏ p ∈ T, (1 + p) :=
    Finset.prod_dvd_prod_of_subset Sq T (fun p => 1 + p) (Finset.filter_subset _ _)
  have hT_dvd_rhs : ∏ p ∈ T, (1 + p) ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p := by
    rw [← heq]
    exact dvd_mul_left _ _
  have hqdvd : q ^ Sq.card ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p :=
    (hqdvd_sq.trans hsq_dvd_T).trans hT_dvd_rhs
  have hprod_ne : ∏ p ∈ T, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hrhs_ne : 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero Sq.card hq.ne_zero) hrhs_ne).mpr hqdvd q
  have hqnT : q ∉ T := fun h => (hT q h).2.2 rfl
  have hrhs_q : (2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p).factorization q = j := by
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
      Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, hq.factorization_pow,
      Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
      factorization_prod_primes (fun p hp => (hT p hp).1) q]
    simp [hqnT]
  rw [hq.factorization_pow, Finsupp.single_eq_same, hrhs_q] at hle
  exact hle

private lemma sink_mersenne_or_q {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    {p : ℕ} (hp : p ∈ T) (hsink : ∀ r ∈ T, ¬ r ∣ 1 + p) :
    ordCompl[2] (1 + p) = 1 ∨ q ∣ 1 + p := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hne1, hnq⟩ := hneither
  obtain ⟨r, hrp, hrdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hr2 : r ≠ 2 := fun h2 =>
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h2 ▸ hrdvd)
  have hr_1p : r ∣ 1 + p := hrdvd.trans (Nat.ordCompl_dvd (1 + p) 2)
  have hrq : r ≠ q := fun h => hnq (h ▸ hr_1p)
  have hr_rhs : r ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x := by
    rw [← heq]
    exact dvd_mul_of_dvd_right (hr_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _
  have hcop2 : Nat.Coprime r (2 ^ (a + 1 - k)) :=
    (hrp.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
  have hcopq : Nat.Coprime r (q ^ j) :=
    (hrp.coprime_iff_not_dvd.mpr fun h => hrq ((hq.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
  have hr_prod : r ∣ ∏ x ∈ T, x := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hr_rhs
  obtain ⟨x, hxT, hrx⟩ := (hrp.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp hr_prod
  have hreq : r = x := ((hT x hxT).1.dvd_iff_eq hrp.ne_one).mp hrx |>.symm
  exact hsink x hxT (hreq ▸ hr_1p)

private lemma unique_parent {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    {r p₁ p₂ : ℕ} (hr : r ∈ T) (hp₁ : p₁ ∈ T) (hp₂ : p₂ ∈ T)
    (hd₁ : r ∣ 1 + p₁) (hd₂ : r ∣ 1 + p₂) : p₁ = p₂ := by
  by_contra hne
  have hrp : r.Prime := (hT r hr).1
  have hr2 : r ≠ 2 := (hT r hr).2.1
  have hrq : r ≠ q := (hT r hr).2.2
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp₁
    · rw [Finset.mem_singleton.mp hx']
      exact hp₂
  have hprod_dvd : (1 + p₁) * (1 + p₂) ∣ ∏ x ∈ T, (1 + x) := by
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) T (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at h
  have hr2_dvd : r ^ 2 ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x := by
    rw [← heq]
    exact dvd_mul_of_dvd_right ((pow_two r ▸ mul_dvd_mul hd₁ hd₂).trans hprod_dvd) _
  have hprod_ne : ∏ x ∈ T, x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx => (hT x hx).1.ne_zero
  have hrhs_ne : 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hrp.ne_zero) hrhs_ne).mpr hr2_dvd r
  have hrhs_r : (2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x).factorization r = 1 := by
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
      Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, hq.factorization_pow,
      Finsupp.single_eq_of_ne hr2, Finsupp.single_eq_of_ne hrq,
      factorization_prod_primes (fun x hx => (hT x hx).1) r]
    simp [hr]
  rw [hrp.factorization_pow, Finsupp.single_eq_same, hrhs_r] at hle
  omega

/-- Uniform bound on Mersenne primes in `T` (primes `p ∈ T` with `ordCompl[2] (1 + p) = 1`). -/
def H1 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M

/-- Uniform bound on non-sink primes in `T` (primes dividing some other `1 + p`),
given `≤ M` Mersenne sinks, `≤ j` `q`-sinks, and unique parentage in `T`. -/
def H2 : Prop :=
  ∀ q j k M : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    ∃ C : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M →
      (T.filter (fun p => q ∣ 1 + p)).card ≤ j →
      (∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      (T.filter (fun p => ∃ r ∈ T, r ∣ 1 + p)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro hMers hChain d k ⟨hodd, hgt, hlo, hhi, hcard, hgraham⟩
  obtain ⟨q, j, hq, hq2, hj, hd_eq⟩ := prime_pow_of_card_one hodd hgt hcard
  have hq_mem : q ∈ d.primeFactors := by
    rw [hd_eq]
    exact Nat.mem_primeFactors.mpr ⟨hq, dvd_pow_self q (by omega), pow_ne_zero j hq.ne_zero⟩
  have hne : 2 ^ k * q ≠ q ^ j * (q + 1) := by
    intro heq
    apply hgraham
    refine ⟨{q}, Finset.singleton_subset_iff.mpr hq_mem, ?_⟩
    simpa [hd_eq] using heq
  rw [hd_eq] at hlo hhi
  obtain ⟨M, hM⟩ := hMers q j k hq hq2 hj hlo hhi hne
  obtain ⟨C, hC⟩ := hChain q j k M hq hq2 hj hlo hhi hne
  refine ⟨M + j + C, ?_⟩
  intro a T ⟨ha, hT_raw, heq_raw⟩
  have hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
    intro p hp
    obtain ⟨hp1, hp2, hpnd⟩ := hT_raw p hp
    exact ⟨hp1, hp2, fun h => hpnd (by rw [hd_eq, h]; exact dvd_pow_self q (by omega))⟩
  have heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p := by
    simpa [hd_eq] using heq_raw
  have hm_le := hM a T ha hT heq
  have hq_le := q_sink_card_le hq hq2 hj hT heq
  have huniq : ∀ r ∈ T, ∀ p₁ ∈ T, ∀ p₂ ∈ T, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂ :=
    fun r hr p₁ hp₁ p₂ hp₂ hd₁ hd₂ => unique_parent hq hT heq hr hp₁ hp₂ hd₁ hd₂
  have hc_le := hC a T ha hT heq hm_le hq_le huniq
  have hcov : T ⊆ (T.filter (fun p => ordCompl[2] (1 + p) = 1) ∪
      T.filter (fun p => q ∣ 1 + p)) ∪ T.filter (fun p => ∃ r ∈ T, r ∣ 1 + p) := by
    intro p hp
    by_cases hnon : ∃ r ∈ T, r ∣ 1 + p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hnon⟩)
    · push Not at hnon
      rcases sink_mersenne_or_q hq hT heq hp hnon with hm | hqd
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hm⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hqd⟩))
  have hcard1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hcard2 := Finset.card_union_le
    (T.filter (fun p => ordCompl[2] (1 + p) = 1)) (T.filter (fun p => q ∣ 1 + p))
  have hT_le : T.card ≤ M + j + C := by omega
  obtain ⟨rank, hr1, hr2⟩ := index_rank_spec fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩
  exact ⟨rank, fun p hp => (hr1 p hp).trans hT_le, hr2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1
