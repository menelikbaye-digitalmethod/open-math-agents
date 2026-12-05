import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

/-!
# Exponent-Parity Mod-4 Elimination and Prime-3 Cofactor Lock for Stripped Residual Finiteness

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H2` orthogonally to `q`-valuation saturation
splits by decomposing the exponent `a` by parity and proving unconditional modular, cofactor, and
2-adic balance invariants:
1. Exact 2-adic balance (`shift_prod_val_two`): `(∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀`.
2. Even exponents (`a = 2 * m`, `1 ≤ m`): `(2 : ZMod r) ^ m` has exact multiplicative order `4`
   for every odd prime divisor `r ∣ 2 ^ a + 1`, forcing `q % 4 = 1` (eliminating `q % 4 = 3`
   unconditionally!) and `r % 4 = 1` for every prime `r ∣ ordCompl[q] (2 ^ a + 1)`.
3. Odd exponents (`a = 2 * m + 1`): `3 ∣ 2 ^ a + 1` holds unconditionally; whenever `q ≠ 3`,
   coprimality forces `3 ∣ ordCompl[q] (2 ^ a + 1)`, hence `3 ∈ S'`, which contributes `v_2(1 + 3) = 2`
   and sharpens the support-size ceiling to `S'.card ≤ a - k₀` (`k₀ + 1 ≤ a`).
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2

lemma odd_prime_dvd_two_pow_even_add_one_mod_four {r m : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (_hm : 1 ≤ m) (hdvd : r ∣ 2 ^ (2 * m) + 1) :
    r % 4 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  let x : ZMod r := (2 : ZMod r) ^ m
  have hz : (2 : ZMod r) ^ (2 * m) = -1 := by
    have he : ((2 ^ (2 * m) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at he
    linear_combination he
  have hx2 : x ^ 2 = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm m 2, hz]
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hn2 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hx0 : x ≠ 0 := pow_ne_zero m hn2
  have hx2_ne1 : x ^ 2 ≠ 1 := by
    rw [hx2]
    intro h
    apply hn2
    linear_combination -h
  have hx4 : x ^ 4 = 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hx2]
      _ = 1 := by ring
  have hdvd4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hndvd2 : ¬ orderOf x ∣ 2 := fun h => hx2_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord4 : orderOf x = 4 := by
    have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd4 (by decide)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases orderOf x <;> simp_all
  have hflt : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have h4dvd : 4 ∣ r - 1 := hord4 ▸ orderOf_dvd_of_pow_eq_one hflt
  omega

lemma three_dvd_two_pow_odd_add_one (m : ℕ) : 3 ∣ 2 ^ (2 * m + 1) + 1 := by
  have hmod : ∀ n : ℕ, (2 ^ (2 * n + 1) + 1) % 3 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      omega
  exact Nat.dvd_of_mod_eq_zero (hmod m)

lemma shift_prod_val_two {q k₀ j a : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha : 1 ≤ a)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ := by
  have h2a1_odd : Odd (2 ^ a + 1) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
    omega
  have h2a1_f2 : (2 ^ a + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      Nat.not_even_iff_odd.mpr h2a1_odd (even_iff_two_dvd.mpr hd)
  have hqj_odd : Odd (q ^ j) := (hq.odd_of_ne_two hq2).pow
  have hqj_f2 : (q ^ j).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      Nat.not_even_iff_odd.mpr hqj_odd (even_iff_two_dvd.mpr hd)
  have hp_f2 : ∀ p ∈ S', p.factorization 2 = 0 := by
    intro p hp
    refine Nat.factorization_eq_zero_of_not_dvd fun hd => (hS' p hp).2.1 ?_
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS' p hp).1).mp hd).symm
  have hprod_ne : (∏ p ∈ S', p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS' p hp).1.ne_zero
  have hprod_f2 : (∏ p ∈ S', p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hS' p hp).1.ne_zero)]
    exact Finset.sum_eq_zero hp_f2
  have hprod1_ne : (∏ p ∈ S', (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hf := congrArg (fun n => n.factorization 2) hbal
  rw [Nat.factorization_mul (Nat.succ_ne_zero _) hprod1_ne, Finsupp.add_apply, h2a1_f2, zero_add] at hf
  have hpow_ne : (2 ^ (a + 1 - k₀) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hqj_ne : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hpow_ne hqj_ne) hprod_ne, Finsupp.add_apply,
    Nat.factorization_mul hpow_ne hqj_ne, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hqj_f2, hprod_f2] at hf
  simpa using hf

/-- Even-exponent finiteness restricted to `q % 4 = 1`, with mod-4 lock on all `q`-free prime factors. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q % 4 = 1 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ Even a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      (∀ r : ℕ, r.Prime → r ∣ ordCompl[q] (2 ^ a + 1) → r % 4 = 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

/-- Odd-exponent finiteness with forced `3 ∣ 2 ^ a + 1` and `3 ∈ S'` cardinality sharpening for `q ≠ 3`. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization q ≤ j ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (q = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H2 := by
  classical
  intro h1 h2 q k₀ j hq hq2 hk₀ hj hlt
  have hEven : {a : ℕ | k₀ ≤ a ∧ Even a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite := by
    by_cases hq4 : q % 4 = 1
    · refine (h1 q k₀ j hq hq4 hk₀ hj hlt).subset ?_
      rintro a ⟨ha, hev, hqd, hqf, hsq, S', hc1, hc2, hS', hdvdS, hbal⟩
      obtain ⟨m, hm⟩ := hev
      have ha2m : a = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      refine ⟨ha, ⟨m, hm⟩, hqd, hqf, hsq, ?_, S', hc1, hc2, hS', hdvdS,
        shift_prod_val_two hq hq2 (by omega) hS' hbal, hbal⟩
      intro r hr hrd
      have hr_all : r ∣ 2 ^ (2 * m) + 1 := ha2m ▸ hrd.trans (Nat.ordCompl_dvd (2 ^ a + 1) q)
      have hr2 : r ≠ 2 := by
        rintro rfl
        have hodd : Odd (2 ^ (2 * m) + 1) := by
          refine ⟨2 ^ (2 * m - 1), ?_⟩
          have : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
          omega
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hr_all)
      exact odd_prime_dvd_two_pow_even_add_one_mod_four hr hr2 hm1 hr_all
    · refine Set.finite_empty.subset ?_
      rintro a ⟨ha, ⟨m, hm⟩, hqd, -⟩
      have ha2m : a = 2 * m := by omega
      exact hq4 (odd_prime_dvd_two_pow_even_add_one_mod_four hq hq2 (by omega) (ha2m ▸ hqd))
  have hOdd : {a : ℕ | k₀ ≤ a ∧ Odd a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite := by
    refine (h2 q k₀ j hq hq2 hk₀ hj hlt).subset ?_
    rintro a ⟨ha, ⟨m, hm⟩, hqd, hqf, hsq, S', hc1, hc2, hS', hdvdS, hbal⟩
    have h3 : 3 ∣ 2 ^ a + 1 := hm ▸ three_dvd_two_pow_odd_add_one m
    have hf2 := shift_prod_val_two hq hq2 (by omega) hS' hbal
    refine ⟨ha, ⟨m, hm⟩, h3, hqd, hqf, hsq, S', hc1, hc2, ?_, hS', hdvdS, hf2, hbal⟩
    by_cases hq3 : q = 3
    · exact Or.inl hq3
    · refine Or.inr ?_
      have hcop : Nat.Coprime 3 (ordProj[q] (2 ^ a + 1)) :=
        ((Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hq3)).pow_right _
      have h3_ord : 3 ∣ ordCompl[q] (2 ^ a + 1) := by
        apply hcop.dvd_of_dvd_mul_left
        rwa [Nat.ordProj_mul_ordCompl_eq_self]
      obtain ⟨p, hpS', h3p⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp (h3_ord.trans hdvdS)
      have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS' p hpS').1).mp h3p).symm
      have h3S' : 3 ∈ S' := hp3 ▸ hpS'
      have hsum : S'.card + 1 ≤ (∏ x ∈ S', (1 + x)).factorization 2 := by
        rw [Nat.factorization_prod_apply (g := fun x => 1 + x) (fun _ _ => by omega),
          ← Finset.add_sum_erase S' _ h3S']
        have hf3 : (1 + 3).factorization 2 = 2 := by
          rw [show (1 + 3 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.factorization_pow]
          simp
        have her : ∀ x ∈ S'.erase 3, 1 ≤ (1 + x).factorization 2 := by
          intro x hx
          have hxS := Finset.mem_of_mem_erase hx
          obtain ⟨t, rfl⟩ := (hS' x hxS).1.odd_of_ne_two (hS' x hxS).2.1
          have hd : 2 ^ 1 ∣ 1 + (2 * t + 1) := ⟨t + 1, by ring⟩
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
        have hle : (S'.erase 3).card ≤ ∑ x ∈ S'.erase 3, (1 + x).factorization 2 := by
          simpa using Finset.sum_le_sum her
        have hce := Finset.card_erase_of_mem h3S'
        omega
      have hle_ak : S'.card + 1 ≤ a + 1 - k₀ := hf2 ▸ hsum
      exact ⟨h3S', by omega, by omega⟩
  refine (hEven.union hOdd).subset ?_
  rintro a ⟨ha, hqd, hqf, hsq, hS⟩
  rcases Nat.even_or_odd a with hev | hod
  · exact Or.inl ⟨ha, hev, hqd, hqf, hsq, hS⟩
  · exact Or.inr ⟨ha, hod, hqd, hqf, hsq, hS⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2
