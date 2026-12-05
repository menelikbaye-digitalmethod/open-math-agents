import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

/-!
# Maximum-prime absorption, `a ≥ 5` lower bound, and seed-saturation split

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2` by proving unconditionally that for every
witness `(a, S')`:
1. The maximum prime `M = max(S')` cannot divide `1 + p` for any `p ∈ S'` (since `p ≤ M` and
   both are odd primes), so `M` must divide `ordCompl[q] (2 ^ a + 1)`. In particular
   `1 < ordCompl[q] (2 ^ a + 1)`.
2. Consequently `5 ≤ a` unconditionally (for `a ∈ {2, 3, 4}`, `2 ^ a + 1 ∈ {5, 9, 17}` is a
   prime power, forcing `ordCompl[q] (2 ^ a + 1) = 1`, contradiction).

We then split the witness set cleanly by whether `q ^ j` is saturated by the seed `2 ^ a + 1`:
- `H1` (`(2 ^ a + 1).factorization q = j`): `q ^ j` cancels from both sides of the stripped
  equation, yielding the `q`-free balance
  `ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p`
  and forcing `∀ p ∈ S', ¬ q ∣ 1 + p`.
- `H2` (`(2 ^ a + 1).factorization q < j`): forces `2 ≤ j` and `∃ p ∈ S', q ∣ 1 + p`
  (at least one shift in `S'` must supply a factor of `q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1

/-- The largest prime in `S'` divides `ordCompl[q] (2 ^ a + 1)`. -/
lemma max_dvd_ordCompl {q k₀ j a : ℕ} (hq : q.Prime)
    {S' : Finset ℕ} (hne : S'.Nonempty)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    S'.max' hne ∣ ordCompl[q] (2 ^ a + 1) := by
  set M := S'.max' hne
  have hMS : M ∈ S' := Finset.max'_mem S' hne
  have hMp : M.Prime := (hS' M hMS).1
  have hM2 : M ≠ 2 := (hS' M hMS).2.1
  have hMq : M ≠ q := (hS' M hMS).2.2
  have hMdvd_rhs : M ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hMS) _
  have hMdvd_lhs : M ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := hbal ▸ hMdvd_rhs
  rcases hMp.dvd_mul.mp hMdvd_lhs with hMseed | hMprod
  · have hcop : Nat.Coprime M (q ^ (2 ^ a + 1).factorization q) :=
      ((Nat.coprime_primes hMp hq).mpr hMq).pow_right _
    have hsplit : q ^ (2 ^ a + 1).factorization q * ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q
    rw [← hsplit] at hMseed
    exact hcop.dvd_of_dvd_mul_left hMseed
  · obtain ⟨p, hpS, hMp_dvd⟩ := (hMp.prime.dvd_finsetProd_iff _).mp hMprod
    have hp_le : p ≤ M := Finset.le_max' S' p hpS
    have hM_le : M ≤ 1 + p := Nat.le_of_dvd (by omega) hMp_dvd
    have hModd : Odd M := hMp.odd_of_ne_two hM2
    have hpodd : Odd p := (hS' p hpS).1.odd_of_ne_two (hS' p hpS).2.1
    have hMtwo : 2 ≤ M := hMp.two_le
    rcases hMp_dvd with ⟨t, ht⟩
    have ht1 : t = 1 := by
      by_contra hne1
      rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
      · have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at ht
        omega
      · have h2M : M * 2 ≤ M * t := Nat.mul_le_mul_left M (show 2 ≤ t by omega)
        omega
    subst ht1
    obtain ⟨u, hu⟩ := hModd
    obtain ⟨v, hv⟩ := hpodd
    omega

/-- No witness can have `a ∈ {2, 3, 4}` because `2 ^ a + 1 ∈ {5, 9, 17}` is a prime power. -/
lemma five_le_of_one_lt_ordCompl {q a : ℕ} (hq : q.Prime) (ha2 : 2 ≤ a)
    (hqdvd : q ∣ 2 ^ a + 1) (hgt : 1 < ordCompl[q] (2 ^ a + 1)) : 5 ≤ a := by
  by_contra hlt
  have hcases : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hqdvd
    subst hq5
    have hval : ordCompl[5] (2 ^ 2 + 1) = 1 := by
      rw [show 2 ^ 2 + 1 = 5 ^ 1 * 1 by decide,
        Nat.ordCompl_self_pow_mul 1 1 (by decide : Nat.Prime 5)]
      simp
    omega
  · have hq3 : q ∣ 3 := hq.dvd_of_dvd_pow (show q ∣ 3 ^ 2 from by simpa using hqdvd)
    have hq3eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp hq3
    subst hq3eq
    have hval : ordCompl[3] (2 ^ 3 + 1) = 1 := by
      rw [show 2 ^ 3 + 1 = 3 ^ 2 * 1 by decide,
        Nat.ordCompl_self_pow_mul 1 2 (by decide : Nat.Prime 3)]
      simp
    omega
  · have hq17 : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp hqdvd
    subst hq17
    have hval : ordCompl[17] (2 ^ 4 + 1) = 1 := by
      rw [show 2 ^ 4 + 1 = 17 ^ 1 * 1 by decide,
        Nat.ordCompl_self_pow_mul 1 1 (by decide : Nat.Prime 17)]
      simp
    omega

/-- Branch 1: exact seed saturation `(2 ^ a + 1).factorization q = j`, where `q ^ j` cancels
completely from the balance equation and no shift `1 + p` (`p ∈ S'`) is divisible by `q`. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

/-- Branch 2: strict seed undersaturation `(2 ^ a + 1).factorization q < j`, which forces `2 ≤ j`
and at least one shift donor `p ∈ S'` with `q ∣ 1 + p`. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q < j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p ∈ S', q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 q k₀ j hq hq2 hk0 hj hlt
  let A1 : Set ℕ :=
    {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}
  let A2 : Set ℕ :=
    {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q < j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p ∈ S', q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
  have hA1 : A1.Finite := h1 q k₀ j hq hq2 hk0 hj hlt
  have hA2 : A2.Finite := by
    by_cases hj2 : 2 ≤ j
    · exact h2 q k₀ j hq hq2 hk0 hj2 hlt
    · have hj1 : j = 1 := by omega
      have hempty : A2 = ∅ := by
        ext a
        simp only [A2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hqdvd, hvlt, _⟩
        have hv1 : 1 ≤ (2 ^ a + 1).factorization q :=
          (hq.dvd_iff_one_le_factorization (by positivity)).mp hqdvd
        omega
      rw [hempty]
      exact Set.finite_empty
  refine (hA1.union hA2).subset ?_
  rintro a ⟨hka, hqdvd, hvle, hsq, S', hScard1, hScard2, hS', hord_dvd, hbal⟩
  have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hMdvd : S'.max' hne ∣ ordCompl[q] (2 ^ a + 1) :=
    max_dvd_ordCompl hq hne hS' hbal
  have hMgt1 : 1 < S'.max' hne := (hS' _ (Finset.max'_mem S' hne)).1.one_lt
  have hord_pos : 0 < ordCompl[q] (2 ^ a + 1) := Nat.ordCompl_pos q (by positivity)
  have hord_gt1 : 1 < ordCompl[q] (2 ^ a + 1) :=
    lt_of_lt_of_le hMgt1 (Nat.le_of_dvd hord_pos hMdvd)
  have ha5 : 5 ≤ a := five_le_of_one_lt_ordCompl hq (by omega) hqdvd hord_gt1
  have hsplit : q ^ (2 ^ a + 1).factorization q * ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q
  rcases Nat.eq_or_lt_of_le hvle with hveq | hvlt
  · left
    have hqj_pos : 0 < q ^ j := pow_pos hq.pos j
    have hbal_cancel : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
        2 ^ (a + 1 - k₀) * ∏ p ∈ S', p := by
      apply Nat.eq_of_mul_eq_mul_left hqj_pos
      calc
        q ^ j * (ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p))
            = (q ^ (2 ^ a + 1).factorization q * ordCompl[q] (2 ^ a + 1)) * ∏ p ∈ S', (1 + p) := by
              rw [hveq]; ring
        _ = (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by rw [hsplit]
        _ = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := hbal
        _ = q ^ j * (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) := by ring
    have hnoq : ∀ p ∈ S', ¬ q ∣ 1 + p := by
      intro p hpS hqp
      have hqdvd_lhs : q ∣ ordCompl[q] (2 ^ a + 1) * ∏ r ∈ S', (1 + r) :=
        dvd_mul_of_dvd_right (hqp.trans (Finset.dvd_prod_of_mem _ hpS)) _
      rw [hbal_cancel] at hqdvd_lhs
      rcases hq.dvd_mul.mp hqdvd_lhs with hq2pow | hqprod
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2pow))
      · obtain ⟨r, hrS, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqprod
        exact (hS' r hrS).2.2 ((Nat.prime_dvd_prime_iff_eq hq (hS' r hrS).1).mp hqr).symm
    exact ⟨hka, ha5, hqdvd, hveq, hord_gt1, hsq, S', hScard1, hScard2,
      fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2, hnoq p hp⟩,
      hord_dvd, hbal_cancel⟩
  · right
    have hq_donor : ∃ p ∈ S', q ∣ 1 + p := by
      set v := (2 ^ a + 1).factorization q
      have hqv_pos : 0 < q ^ v := pow_pos hq.pos v
      have hbal_v : ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p) =
          2 ^ (a + 1 - k₀) * q ^ (j - v) * ∏ p ∈ S', p := by
        apply Nat.eq_of_mul_eq_mul_left hqv_pos
        have hpow : q ^ v * q ^ (j - v) = q ^ j := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hvlt)]
        calc
          q ^ v * (ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p))
              = (q ^ v * ordCompl[q] (2 ^ a + 1)) * ∏ p ∈ S', (1 + p) := by ring
          _ = (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by rw [hsplit]
          _ = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := hbal
          _ = 2 ^ (a + 1 - k₀) * (q ^ v * q ^ (j - v)) * ∏ p ∈ S', p := by rw [hpow]
          _ = q ^ v * (2 ^ (a + 1 - k₀) * q ^ (j - v) * ∏ p ∈ S', p) := by ring
      have hqdvd_rhs : q ∣ 2 ^ (a + 1 - k₀) * q ^ (j - v) * ∏ p ∈ S', p := by
        have hqpow : q ∣ q ^ (j - v) := dvd_pow_self q (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqpow _) _
      rw [← hbal_v] at hqdvd_rhs
      rcases hq.dvd_mul.mp hqdvd_rhs with hqord | hqprod
      · exact (Nat.not_dvd_ordCompl hq (by positivity) hqord).elim
      · exact (hq.prime.dvd_finsetProd_iff _).mp hqprod
    exact ⟨hka, ha5, hqdvd, hvlt, hord_gt1, hsq, S', hScard1, hScard2, hS',
      hq_donor, hord_dvd, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1
