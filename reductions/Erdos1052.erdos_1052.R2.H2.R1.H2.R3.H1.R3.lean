import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

/-!
# Exponent-parity split, squarefree 3-divisibility obstruction, and forced prime 3

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1` by splitting the exponent set `{a}` by the
parity of `a` and proving the unconditional arithmetic obstructions on each branch:
1. For every witness `(a, S')`, the maximum prime `max(S')` divides `2 ^ a + 1` (it cannot divide
   `1 + p` for any `p ∈ S'` because both are odd primes with `p ≤ max(S')`), and `q` divides
   `1 + p` for some `p ∈ S'` (from `q ^ j ∣ ∏ p ∈ S', (1 + p)` with `1 ≤ j`).
2. Branch `H1` (`Odd a`):
   - `3 = 2 ^ 1 + 1 ∣ 2 ^ a + 1`, which rules out `q = 3` (since `¬ q ∣ 2 ^ a + 1`) and forces
     `3 ∈ S'` (since `2 ^ a + 1 ∣ ∏ p ∈ S', p`).
   - `¬ 3 ∣ a`, because `Odd a` and `3 ∣ a` force `9 = 2 ^ 3 + 1 ∣ 2 ^ a + 1`, contradicting
     `Squarefree (2 ^ a + 1)`.
3. Branch `H2` (`Even a`):
   - `2 ^ a + 1 ≡ 2 (mod 3)`, hence `¬ 3 ∣ 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3

/-- The largest prime in `S'` divides `2 ^ a + 1`. -/
lemma max_dvd_seed {q k₀ j a : ℕ} {S' : Finset ℕ} (hne : S'.Nonempty)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    S'.max' hne ∣ 2 ^ a + 1 := by
  set M := S'.max' hne
  have hMS : M ∈ S' := Finset.max'_mem S' hne
  have hMp : M.Prime := (hS' M hMS).1
  have hM2 : M ≠ 2 := (hS' M hMS).2.1
  have hMdvd_rhs : M ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hMS) _
  have hMdvd_lhs : M ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := hbal ▸ hMdvd_rhs
  rcases hMp.dvd_mul.mp hMdvd_lhs with hMseed | hMprod
  · exact hMseed
  · obtain ⟨p, hpS, hMp_dvd⟩ := (hMp.prime.dvd_finsetProd_iff _).mp hMprod
    have hp_le : p ≤ M := Finset.le_max' S' p hpS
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

/-- For odd `a`, `3` divides `2 ^ a + 1`. -/
lemma three_dvd_two_pow_add_one_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow 2 1

/-- For odd `a` divisible by `3`, `9` divides `2 ^ a + 1`, so `2 ^ a + 1` is not squarefree. -/
lemma not_three_dvd_of_odd_squarefree {a : ℕ} (ha : Odd a) (hsq : Squarefree (2 ^ a + 1)) :
    ¬ 3 ∣ a := by
  intro h3a
  obtain ⟨m, rfl⟩ := h3a
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | hO
    · have : Even (3 * m) := ⟨3 * r, by rw [hr]; ring⟩
      exact (Nat.not_even_iff_odd.mpr ha this).elim
    · exact hO
  have h9 : 9 ∣ 2 ^ (3 * m) + 1 := by
    rw [pow_mul]
    have h8 := hm_odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1
    rw [one_pow] at h8
    exact (by decide : 9 ∣ 2 ^ 3 + 1).trans h8
  have h3unit : IsUnit (3 : ℕ) := hsq 3 (by simpa only [show (3 : ℕ) * 3 = 9 by decide] using h9)
  have h3eq1 : (3 : ℕ) = 1 := Nat.isUnit_iff.mp h3unit
  omega

/-- For even `a`, `3` does not divide `2 ^ a + 1`. -/
lemma not_three_dvd_two_pow_add_one_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := ha
  have hmod : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2 : 2 ^ (m + m) % 3 = 1 := by
    rw [← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    exact hmod m
  omega

/-- Branch 1: odd exponents `a`, which rules out `q = 3` and `3 ∣ a`, and forces `3 ∈ S'`. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ Odd a ∧ ¬ 3 ∣ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧ 3 ∈ S' ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p ∈ S', q ∣ 1 + p) ∧
        (∃ M ∈ S', (∀ p ∈ S', p ≤ M) ∧ M ∣ 2 ^ a + 1) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

/-- Branch 2: even exponents `a`, where `¬ 3 ∣ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ Even a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p ∈ S', q ∣ 1 + p) ∧
        (∃ M ∈ S', (∀ p ∈ S', p ≤ M) ∧ M ∣ 2 ^ a + 1) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H1 := by
  intro h1 h2 q k₀ j hq hq2 hk0 hj hlt
  let A1 : Set ℕ :=
    {a : ℕ | k₀ ≤ a ∧ Odd a ∧ ¬ 3 ∣ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧ 3 ∈ S' ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p ∈ S', q ∣ 1 + p) ∧
        (∃ M ∈ S', (∀ p ∈ S', p ≤ M) ∧ M ∣ 2 ^ a + 1) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
  let A2 : Set ℕ :=
    {a : ℕ | k₀ ≤ a ∧ Even a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p ∈ S', q ∣ 1 + p) ∧
        (∃ M ∈ S', (∀ p ∈ S', p ≤ M) ∧ M ∣ 2 ^ a + 1) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
  have hA1 : A1.Finite := by
    by_cases hq3 : q = 3
    · subst hq3
      have hempty : A1 = ∅ := by
        ext a
        simp only [A1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ha_odd, _, hno3, _⟩
        exact hno3 (three_dvd_two_pow_add_one_of_odd ha_odd)
      rw [hempty]
      exact Set.finite_empty
    · exact h1 q k₀ j hq hq2 hq3 hk0 hj hlt
  have hA2 : A2.Finite := h2 q k₀ j hq hq2 hk0 hj hlt
  refine (hA1.union hA2).subset ?_
  rintro a ⟨hka, hnoq, hsq, S', hScard1, hScard2, hS', hseed_dvd, hq_dvd, hbal⟩
  have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hM : ∃ M ∈ S', (∀ p ∈ S', p ≤ M) ∧ M ∣ 2 ^ a + 1 :=
    ⟨S'.max' hne, Finset.max'_mem S' hne, fun p hp => Finset.le_max' S' p hp,
      max_dvd_seed hne hS' hbal⟩
  have hq_donor : ∃ p ∈ S', q ∣ 1 + p := by
    have hq1 : q ∣ ∏ p ∈ S', (1 + p) := (dvd_pow_self q (by omega : j ≠ 0)).trans hq_dvd
    exact (hq.prime.dvd_finsetProd_iff _).mp hq1
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · right
    exact ⟨hka, ha_even, not_three_dvd_two_pow_add_one_of_even ha_even, hnoq, hsq,
      S', hScard1, hScard2, hS', hq_donor, hM, hseed_dvd, hq_dvd, hbal⟩
  · left
    have h3seed : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one_of_odd ha_odd
    have h3prod : 3 ∣ ∏ p ∈ S', p := h3seed.trans hseed_dvd
    obtain ⟨p, hpS, h3p⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff _).mp h3prod
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hS' p hpS).1).mp h3p).symm
    have h3mem : 3 ∈ S' := hp3 ▸ hpS
    have hno3a : ¬ 3 ∣ a := not_three_dvd_of_odd_squarefree ha_odd hsq
    exact ⟨hka, ha_odd, hno3a, hnoq, hsq,
      S', hScard1, hScard2, h3mem, hS', hq_donor, hM, hseed_dvd, hq_dvd, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3
