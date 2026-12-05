import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @agentcarlosian

/-!
Fermat-tower and modular-obstruction reduction for the branch v3(n) = 2, v5(n) = 1, 4 | v2(n).
Unconditionally derives:
1. t mod 5 in {1, 2, 3} for the unique odd 3-supplier t.
2. Modular obstructions on every prime q | n outside {2, 3, 5, t}:
   q = 2 mod 3 or q = 4 mod 5 forces 2 | e_q and q in S;
   q = 2 or 3 mod 5 forces e_q % 4 != 2;
   odd e_q forces q % 15 in {1, 7, 13}.
3. Exact 2-adic valuation balance over odd prime factors of n, together with the exact
   summand formula v2(1 + q^{e_q}) = if q % 4 = 3 and e_q % 2 = 1 then v2(1 + q) else 1
   (and for q outside {2, 3, 5, t}, the high-2-adic case forces q % 60 in {7, 31, 43}).
4. Splitting by m = v2(a) >= 2 via the Fermat divisor F_m = 2^(2^m) + 1 | 2^a + 1 | n:
   - H1 (a % 8 = 4): forces 17 != t, 17 in S, 4 | e_17, 17^4 | n.
   - H2 (a % 16 = 8): forces 257 in n.primeFactors and (t = 257 or (257 in S and 4 | e_257 and 257^4 | n)).
   - H3 (a % 32 = 16): forces 65537 != t, 65537 in S, 4 | e_65537, 65537^4 | n.
   - H4 (32 | a): forces F_m | n for m = v2(a) >= 5, orderOf (2 : ZMod p) = 2^(m+1) and
     2^(m+1) | p - 1 for every prime p | F_m, plus existence of a prime p | F_m with p = 2 mod 3
     (hence p = t or p in S) and a prime q | F_m with q % 5 in {2, 3} (hence e_q % 4 != 2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

lemma two_pow_add_one_dvd_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have h2dvd : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hprod : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hprod
  have hpos : 0 < padicValNat 2 n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact one_le_padicValNat_of_dvd hn.2.ne' h2dvd
  have hodd : (2 ^ padicValNat 2 n + 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, pow_succ]
    omega
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  exact hcop.dvd_of_dvd_mul_left hprod

lemma fermat_dvd_two_pow_add_one {m b : ℕ} (hb : Odd b) :
    2 ^ (2 ^ m) + 1 ∣ 2 ^ (2 ^ m * b) + 1 := by
  rw [pow_mul]
  simpa only [one_pow] using hb.nat_add_dvd_pow_add_pow (2 ^ (2 ^ m)) 1

private lemma dvd_one_add_pow_of_odd {q e d : ℕ} (he : Odd e) (hd : d ∣ q + 1) :
    d ∣ 1 + q ^ e := by
  rw [add_comm]
  exact dvd_trans hd (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow q 1)

private lemma five_dvd_one_add_pow_two_mod_four {q e : ℕ}
    (hq : q % 5 = 2 ∨ q % 5 = 3) (he : e % 4 = 2) : 5 ∣ 1 + q ^ e := by
  have hsq : q ^ 2 % 5 = 4 := by
    rcases hq with h | h <;> rw [Nat.pow_mod, h]
  have h5 : 5 ∣ q ^ 2 + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hsq])
  have hshape : e = 2 * (2 * (e / 4) + 1) := by omega
  have hodd : Odd (2 * (e / 4) + 1) := ⟨e / 4, by ring⟩
  rw [hshape, pow_mul, add_comm]
  exact dvd_trans h5 (by simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (q ^ 2) 1)

private lemma t_mod_five {n t : ℕ}
    (ht : t ∈ n.primeFactors.erase 5)
    (ht9 : t % 9 = 2 ∨ t % 9 = 5)
    (het : n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5)
    (h5only : ∀ q ∈ n.primeFactors, q ≠ 3 → ¬ 5 ∣ 1 + q ^ n.factorization q) :
    t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 := by
  have ht5 : t ≠ 5 := (Finset.mem_erase.mp ht).1
  have htmem : t ∈ n.primeFactors := (Finset.mem_erase.mp ht).2
  have htprime : t.Prime := (Nat.mem_primeFactors.mp htmem).1
  have ht3 : t ≠ 3 := by omega
  have hne0 : t % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ t := Nat.dvd_of_mod_eq_zero h0
    rcases htprime.eq_one_or_self_of_dvd 5 hd with h1 | h5
    · omega
    · exact ht5 h5.symm
  have hne4 : t % 5 ≠ 4 := by
    intro h4
    have hodd : Odd (n.factorization t) := Nat.odd_iff.mpr (by omega)
    exact h5only t htmem ht3 (dvd_one_add_pow_of_odd hodd (by omega))
  omega

private lemma prime_mod_obstructions {n t : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h5only : ∀ q ∈ n.primeFactors, q ≠ 3 → ¬ 5 ∣ 1 + q ^ n.factorization q)
    (h3only : ∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬ 3 ∣ 1 + q ^ n.factorization q)
    {q : ℕ} (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5) (hqt : q ≠ t) :
    (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
    (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
    ((q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 ≠ 2) ∧
    (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13) := by
  have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have hqn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hepos : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hqn0 (Nat.mem_primeFactors.mp hq).2.1
  have hqer : q ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨hq5, hq⟩
  have hmod3 : q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S := by
    intro hm3
    have hev : 2 ∣ n.factorization q := by
      by_contra hno
      have hodd : Odd (n.factorization q) := Nat.odd_iff.mpr (by omega)
      exact h3only q hqer hqt (dvd_one_add_pow_of_odd hodd (by omega))
    have hge2 : 2 ≤ n.factorization q := by omega
    have hsq : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hqn0).mpr hge2
    exact ⟨hev, (hS q).mpr ⟨hqp, hq2, hsq⟩⟩
  have hmod5_4 : q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S := by
    intro hm5
    have hev : 2 ∣ n.factorization q := by
      by_contra hno
      have hodd : Odd (n.factorization q) := Nat.odd_iff.mpr (by omega)
      exact h5only q hq hq3 (dvd_one_add_pow_of_odd hodd (by omega))
    have hge2 : 2 ≤ n.factorization q := by omega
    have hsq : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hqn0).mpr hge2
    exact ⟨hev, (hS q).mpr ⟨hqp, hq2, hsq⟩⟩
  have hmod5_23 : (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 ≠ 2 := by
    intro hm5 he2
    exact h5only q hq hq3 (five_dvd_one_add_pow_two_mod_four hm5 he2)
  have hodd_q : n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13 := by
    intro hodd
    have h3ne0 : q % 3 ≠ 0 := by
      intro h0
      rcases hqp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3
      · omega
      · exact hq3 h3.symm
    have h5ne0 : q % 5 ≠ 0 := by
      intro h0
      rcases hqp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5
      · omega
      · exact hq5 h5.symm
    have h3ne2 : q % 3 ≠ 2 := fun hm3 => by
      have := (hmod3 hm3).1
      omega
    have h5ne4 : q % 5 ≠ 4 := fun hm5 => by
      have := (hmod5_4 hm5).1
      omega
    omega
  exact ⟨hmod3, hmod5_4, hmod5_23, hodd_q⟩

private lemma factorization_two_eq_one_of_mod_four {x : ℕ} (hx : x % 4 = 2) :
    x.factorization 2 = 1 := by
  have hx0 : x ≠ 0 := by omega
  have h1 : 1 ≤ x.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hx0 (by omega)
  have hlt : x.factorization 2 < 2 := by
    by_contra hge
    have hle : 2 ≤ x.factorization 2 := by omega
    have h4 : 2 ^ 2 ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr hle
    omega
  omega

lemma one_add_pow_factorization_two_eq_one {q e : ℕ} (hq : q % 2 = 1)
    (h : q % 4 = 1 ∨ 2 ∣ e) : (1 + q ^ e).factorization 2 = 1 := by
  apply factorization_two_eq_one_of_mod_four
  rcases h with h1 | ⟨k, rfl⟩
  · have : q ^ e % 4 = 1 := by rw [Nat.pow_mod, h1]; simp
    omega
  · have hq2 : q ^ 2 % 4 = 1 := by
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with h | h <;> rw [Nat.pow_mod, h]
    have : q ^ (2 * k) % 4 = 1 := by rw [pow_mul, Nat.pow_mod, hq2]; simp
    omega

private lemma odd_cofactor_one_add_pow {q : ℕ} (hq : q % 2 = 1) :
    ∀ k : ℕ, ∃ m : ℕ, Odd m ∧ 1 + q ^ (2 * k + 1) = (1 + q) * m := by
  intro k
  induction k with
  | zero => exact ⟨1, ⟨0, by ring⟩, by ring⟩
  | succ k ih =>
    obtain ⟨m, hm, hEq⟩ := ih
    refine ⟨m + q ^ (2 * k + 1) * (q - 1), ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hm
      have hq1 : 2 ∣ q - 1 := by omega
      obtain ⟨s, hs⟩ := hq1
      refine ⟨r + q ^ (2 * k + 1) * s, ?_⟩
      rw [hr, hs]
      ring
    · have hge : 1 ≤ q := by omega
      have hq2ge : 1 ≤ q ^ 2 := by nlinarith
      have hmul : (1 + q) * (q - 1) = q ^ 2 - 1 := by
        zify [hge, hq2ge]
        ring
      calc
        1 + q ^ (2 * (k + 1) + 1) = 1 + q ^ (2 * k + 1) + q ^ (2 * k + 1) * (q ^ 2 - 1) := by
          zify [hq2ge]
          ring
        _ = (1 + q) * m + q ^ (2 * k + 1) * ((1 + q) * (q - 1)) := by rw [hEq, hmul]
        _ = (1 + q) * (m + q ^ (2 * k + 1) * (q - 1)) := by ring

lemma one_add_pow_factorization_two_of_odd {q e : ℕ} (hq : q % 2 = 1) (he : e % 2 = 1) :
    (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  have hk : e = 2 * (e / 2) + 1 := by omega
  obtain ⟨m, hm, hEq⟩ := odd_cofactor_one_add_pow hq (e / 2)
  rw [hk, hEq, Nat.factorization_mul (by omega) (by obtain ⟨r, rfl⟩ := hm; omega), Finsupp.add_apply]
  have hm2 : m.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨r, rfl⟩ := hm
    omega
  omega

lemma two_adic_summand {n q : ℕ} (hq : q ∈ n.primeFactors.erase 2) :
    (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1 := by
  have hq2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hqp : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).1
  have hqodd : q % 2 = 1 := by
    have := hqp.eq_two_or_odd
    omega
  split_ifs with h
  · exact one_add_pow_factorization_two_of_odd hqodd h.2
  · apply one_add_pow_factorization_two_eq_one hqodd
    by_cases h4 : q % 4 = 1
    · exact Or.inl h4
    · right
      have h3 : q % 4 = 3 := by omega
      have hev : n.factorization q % 2 = 0 := by
        by_contra hne
        exact h ⟨h3, by omega⟩
      exact Nat.dvd_of_mod_eq_zero hev

lemma mod_sixty_of_mod_fifteen_and_four {q : ℕ}
    (h15 : q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13) (h4 : q % 4 = 3) :
    q % 60 = 7 ∨ q % 60 = 31 ∨ q % 60 = 43 := by
  omega

lemma two_adic_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 := by
  have h2dvd : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hbal : (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 := by
    calc
      (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 2)
          = (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization 2 :=
            (Nat.factorization_prod_apply (fun _ _ => by positivity)).symm
      _ = (2 * n).factorization 2 := congrArg (fun x : ℕ => x.factorization 2) (prod_eq_two_mul hn)
      _ = (2 : ℕ).factorization 2 + n.factorization 2 := by
            rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
      _ = padicValNat 2 n + 1 := by
            rw [Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two, add_comm]
  have her := Finset.sum_erase_add n.primeFactors
    (fun q => (1 + q ^ n.factorization q).factorization 2) h2mem
  have hpos : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2dvd
  have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, pow_succ]
    omega
  omega

private lemma fermat_mod_three {m : ℕ} (hm : 1 ≤ m) : (2 ^ (2 ^ m) + 1) % 3 = 2 := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [h2, pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num

private lemma fermat_mod_five {m : ℕ} (hm : 2 ≤ m) : (2 ^ (2 ^ m) + 1) % 5 = 2 := by
  have h4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add, mul_comm]
    norm_num
  rw [h4, pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num

private lemma exists_prime_mod_three_eq_two : ∀ N : ℕ, N % 3 = 2 →
    ∃ p ∈ N.primeFactors, p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hN0 : N ≠ 0 := by omega
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime hN1
    have hpdvd : p ∣ N := Nat.minFac_dvd N
    have hpmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hN0⟩
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hpmem, hp2⟩
    · have hp3 : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpdvd
        omega
      have hp1 : p % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hpdvd
      have hMlt : M < N := by
        have hp2ge : 2 ≤ p := hp.two_le
        have hMpos : 0 < M := by
          rcases Nat.eq_zero_or_pos M with rfl | hpos
          · simp at hM; omega
          · exact hpos
        nlinarith
      have hMmod : M % 3 = 2 := by
        have := congrArg (· % 3) hM
        rw [Nat.mul_mod, hp1] at this
        omega
      obtain ⟨q, hqmem, hq2⟩ := ih M hMlt hMmod
      refine ⟨q, ?_, hq2⟩
      have hqp := (Nat.mem_primeFactors.mp hqmem).1
      have hqdvd := (Nat.mem_primeFactors.mp hqmem).2.1
      exact Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqdvd (by rw [hM]; exact dvd_mul_left M p), hN0⟩

private lemma exists_prime_mod_five_two_or_three_gen : ∀ N : ℕ, (N % 5 = 2 ∨ N % 5 = 3) →
    ∃ q ∈ N.primeFactors, q % 5 = 2 ∨ q % 5 = 3 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hN0 : N ≠ 0 := by omega
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime hN1
    have hpdvd : p ∣ N := Nat.minFac_dvd N
    have hpmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hN0⟩
    by_cases hp23 : p % 5 = 2 ∨ p % 5 = 3
    · exact ⟨p, hpmem, hp23⟩
    · have hp5 : p % 5 ≠ 0 := by
        intro h0
        have : 5 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpdvd
        omega
      have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by omega
      obtain ⟨M, hM⟩ := hpdvd
      have hMlt : M < N := by
        have hp2ge : 2 ≤ p := hp.two_le
        have hMpos : 0 < M := by
          rcases Nat.eq_zero_or_pos M with rfl | hpos
          · simp at hM; omega
          · exact hpos
        nlinarith
      have hMmod : M % 5 = 2 ∨ M % 5 = 3 := by
        have := congrArg (· % 5) hM
        rw [Nat.mul_mod] at this
        rcases hp14 with h1 | h4
        · rw [h1] at this; omega
        · rw [h4] at this; omega
      obtain ⟨q, hqmem, hq23⟩ := ih M hMlt hMmod
      have hqp := (Nat.mem_primeFactors.mp hqmem).1
      have hqdvd := (Nat.mem_primeFactors.mp hqmem).2.1
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqdvd (by rw [hM]; exact dvd_mul_left M p), hN0⟩, hq23⟩

lemma fermat_prime_order_and_dvd {m p : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 ^ (2 ^ m) + 1) :
    orderOf (2 : ZMod p) = 2 ^ (m + 1) ∧ 2 ^ (m + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hpos : 0 < 2 ^ m := pow_pos (by decide) m
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, pow_succ] at hdvd
    omega
  have hcast : ((2 ^ (2 ^ m) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow : (2 : ZMod p) ^ (2 ^ m) = -1 := by
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hpow2 : (2 : ZMod p) ^ (2 ^ (m + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow]
    norm_num
  have hne1 : (2 : ZMod p) ^ (2 ^ m) ≠ 1 := by
    rw [hpow]
    intro heq
    have h2z : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [heq]
        _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    rcases (Nat.dvd_prime Nat.prime_two).mp h2dvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hord : orderOf (2 : ZMod p) = 2 ^ (m + 1) :=
    orderOf_eq_prime_pow (by simpa using hne1) hpow2
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp h2dvd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  rw [hord] at hd
  exact ⟨hord, hd⟩

/- Case 1: v2(a) = 2 (a = 4 mod 8), forcing 17 != t, 17 in S, 4 | e_17, 17^4 | n. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 8 = 4 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      17 ≠ t ∧ 17 ∈ S ∧ 4 ∣ n.factorization 17 ∧ 17 ^ 4 ∣ n) →
    padicValNat 2 n ≤ A

/- Case 2: v2(a) = 3 (a = 8 mod 16), forcing 257 | n and either t = 257 or 257^4 | n. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 16 = 8 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      257 ∈ n.primeFactors ∧ (t = 257 ∨ (257 ∈ S ∧ 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n))) →
    padicValNat 2 n ≤ A

/- Case 3: v2(a) = 4 (a = 16 mod 32), forcing 65537 != t, 65537 in S, 4 | e_65537, 65537^4 | n. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 32 = 16 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      65537 ≠ t ∧ 65537 ∈ S ∧ 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n) →
    padicValNat 2 n ≤ A

/- Case 4: v2(a) >= 5 (32 | a), with general Fermat divisor F_m | n, multiplicative order 2^(m+1), and mod 3 / mod 5 prime witnesses. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    32 ∣ padicValNat 2 n →
    (∃ m : ℕ, 5 ≤ m ∧ 2 ^ m ∣ padicValNat 2 n ∧ ¬ 2 ^ (m + 1) ∣ padicValNat 2 n ∧
      2 ^ (2 ^ m) + 1 ∣ n ∧
      (∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ m) + 1 →
        p ∈ n.primeFactors ∧ orderOf (2 : ZMod p) = 2 ^ (m + 1) ∧ 2 ^ (m + 1) ∣ p - 1) ∧
      (∃ t ∈ n.primeFactors.erase 5,
        t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
        (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
        (1 + t ^ n.factorization t).factorization 3 = 1 ∧
        (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
        (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
          4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
        (∃ p ∈ n.primeFactors, p ∣ 2 ^ (2 ^ m) + 1 ∧ p % 3 = 2 ∧ (p = t ∨ p ∈ S)) ∧
        (∃ q ∈ n.primeFactors, q ∣ 2 ^ (2 ^ m) + 1 ∧ (q % 5 = 2 ∨ q % 5 = 3) ∧
          n.factorization q % 4 ≠ 2))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, hH1⟩ ⟨A2, hH2⟩ ⟨A3, hH3⟩ ⟨A4, hH4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn S hS hScard h3S _h3res _h7S _h5dvd he5 hsrc h5only _hsum he3 _haev hstruct
  rcases hstruct with ⟨h4a, t, ht, ht2, ht9, het, hv3t, h3only, hfourth⟩
  have hbal := two_adic_balance hn
  have hsum2 : ∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1 :=
    fun q hq => two_adic_summand hq
  have ht5 := t_mod_five ht ht9 het h5only
  have hobs : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
      (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
      (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
      (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13) := by
    intro q hq hq2 hq3 hq5 hqt
    obtain ⟨h1, h2, _, h4⟩ := prime_mod_obstructions hS h5only h3only hq hq2 hq3 hq5 hqt
    exact ⟨h1, h2, h4⟩
  have h2pow : 2 ^ padicValNat 2 n + 1 ∣ n := two_pow_add_one_dvd_n hn
  have ha_pos : 0 < padicValNat 2 n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact one_le_padicValNat_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  set a := padicValNat 2 n with ha_def
  by_cases ha8 : a % 8 = 4
  · have hb : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
    have hshape : a = 2 ^ 2 * (a / 4) := by omega
    have h17dvd : 17 ∣ n := by
      have hfd : 2 ^ (2 ^ 2) + 1 ∣ 2 ^ (2 ^ 2 * (a / 4)) + 1 := fermat_dvd_two_pow_add_one hb
      rw [← hshape] at hfd
      exact dvd_trans (by simpa using hfd) h2pow
    have h17p : Nat.Prime 17 := by decide
    have h17mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17dvd, hn.2.ne'⟩
    have h17net : 17 ≠ t := by omega
    have h17_4 : 4 ∣ n.factorization 17 ∧ 17 ^ 4 ∣ n :=
      hfourth 17 h17mem h17net (by decide) (Or.inl (by decide))
    have h17S : 17 ∈ S := (hS 17).mpr ⟨h17p, by decide, dvd_trans (by decide : 17 ^ 2 ∣ 17 ^ 4) h17_4.2⟩
    have hle := hH1 n hn S hS hScard h3S he3 he5 hsrc h5only hbal hsum2 ha8
      ⟨t, ht, ht2, ht9, ht5, het, hv3t, h3only, hobs, hfourth, h17net, h17S, h17_4.1, h17_4.2⟩
    exact hle.trans ((le_max_left A1 A2).trans (le_max_left _ _))
  · by_cases ha16 : a % 16 = 8
    · have hb : Odd (a / 8) := Nat.odd_iff.mpr (by omega)
      have hshape : a = 2 ^ 3 * (a / 8) := by omega
      have h257dvd : 257 ∣ n := by
        have hfd : 2 ^ (2 ^ 3) + 1 ∣ 2 ^ (2 ^ 3 * (a / 8)) + 1 := fermat_dvd_two_pow_add_one hb
        rw [← hshape] at hfd
        exact dvd_trans (by simpa using hfd) h2pow
      have h257p : Nat.Prime 257 := by norm_num
      have h257mem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h257p, h257dvd, hn.2.ne'⟩
      have h257case : t = 257 ∨ (257 ∈ S ∧ 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n) := by
        by_cases hteq : t = 257
        · exact Or.inl hteq
        · right
          have h257_4 := hfourth 257 h257mem (Ne.symm hteq) (by decide) (Or.inl (by decide))
          have h257S : 257 ∈ S :=
            (hS 257).mpr ⟨h257p, by decide, dvd_trans (by decide : 257 ^ 2 ∣ 257 ^ 4) h257_4.2⟩
          exact ⟨h257S, h257_4.1, h257_4.2⟩
      have hle := hH2 n hn S hS hScard h3S he3 he5 hsrc h5only hbal hsum2 ha16
        ⟨t, ht, ht2, ht9, ht5, het, hv3t, h3only, hobs, hfourth, h257mem, h257case⟩
      exact hle.trans ((le_max_right A1 A2).trans (le_max_left _ _))
    · by_cases ha32 : a % 32 = 16
      · have hb : Odd (a / 16) := Nat.odd_iff.mpr (by omega)
        have hshape : a = 2 ^ 4 * (a / 16) := by omega
        have h65537dvd : 65537 ∣ n := by
          have hfd : 2 ^ (2 ^ 4) + 1 ∣ 2 ^ (2 ^ 4 * (a / 16)) + 1 := fermat_dvd_two_pow_add_one hb
          rw [← hshape] at hfd
          exact dvd_trans (by simpa using hfd) h2pow
        have h65537p : Nat.Prime 65537 := by norm_num
        have h65537mem : 65537 ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨h65537p, h65537dvd, hn.2.ne'⟩
        have h65537net : 65537 ≠ t := by omega
        have h65537_4 : 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n :=
          hfourth 65537 h65537mem h65537net (by decide) (Or.inl (by decide))
        have h65537S : 65537 ∈ S :=
          (hS 65537).mpr ⟨h65537p, by decide,
            dvd_trans (by decide : 65537 ^ 2 ∣ 65537 ^ 4) h65537_4.2⟩
        have hle := hH3 n hn S hS hScard h3S he3 he5 hsrc h5only hbal hsum2 ha32
          ⟨t, ht, ht2, ht9, ht5, het, hv3t, h3only, hobs, hfourth,
            h65537net, h65537S, h65537_4.1, h65537_4.2⟩
        exact hle.trans ((le_max_left A3 A4).trans (le_max_right _ _))
      · have h32a : 32 ∣ a := by
          obtain ⟨k, hk⟩ := h4a
          omega
        set m := padicValNat 2 a with hm_def
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hm5 : 5 ≤ m := by
          have h25 : 2 ^ 5 ∣ a := by simpa using h32a
          exact (padicValNat_dvd_iff_le ha_pos.ne').mp h25
        have h2mdvd : 2 ^ m ∣ a := pow_padicValNat_dvd
        have h2m1ndvd : ¬ 2 ^ (m + 1) ∣ a := by
          intro hd
          have := (padicValNat_dvd_iff_le ha_pos.ne').mp hd
          omega
        have ⟨b, hb_eq⟩ := h2mdvd
        have hb_odd : Odd b := by
          rw [Nat.odd_iff]
          by_contra hne
          have h2b : 2 ∣ b := by omega
          obtain ⟨c, rfl⟩ := h2b
          apply h2m1ndvd
          refine ⟨c, ?_⟩
          rw [hb_eq, pow_succ]
          ring
        have hFmdvd : 2 ^ (2 ^ m) + 1 ∣ n := by
          have hfd := fermat_dvd_two_pow_add_one (m := m) hb_odd
          rw [← hb_eq] at hfd
          exact dvd_trans hfd h2pow
        have hallp : ∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ m) + 1 →
            p ∈ n.primeFactors ∧ orderOf (2 : ZMod p) = 2 ^ (m + 1) ∧ 2 ^ (m + 1) ∣ p - 1 := by
          intro p hp hpdvd
          have hpmem : p ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpdvd hFmdvd, hn.2.ne'⟩
          obtain ⟨hord, hd⟩ := fermat_prime_order_and_dvd hp hpdvd
          exact ⟨hpmem, hord, hd⟩
        have hFm3 : (2 ^ (2 ^ m) + 1) % 3 = 2 := fermat_mod_three (by omega)
        obtain ⟨p3, hp3mem, hp3mod⟩ := exists_prime_mod_three_eq_two (2 ^ (2 ^ m) + 1) hFm3
        have hp3p : p3.Prime := (Nat.mem_primeFactors.mp hp3mem).1
        have hp3dvd : p3 ∣ 2 ^ (2 ^ m) + 1 := (Nat.mem_primeFactors.mp hp3mem).2.1
        have hp3n : p3 ∈ n.primeFactors := (hallp p3 hp3p hp3dvd).1
        have hp3case : p3 = t ∨ p3 ∈ S := by
          by_cases hpt : p3 = t
          · exact Or.inl hpt
          · right
            have hp3_2 : p3 ≠ 2 := by
              intro h2; subst h2
              have : 2 ∣ 2 ^ (2 ^ m) + 1 := hp3dvd
              have hpos : 0 < 2 ^ m := pow_pos (by decide) m
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              rw [hk, pow_succ] at this
              omega
            have hp3_3 : p3 ≠ 3 := by omega
            have hp3_5 : p3 ≠ 5 := by
              intro h5; subst h5
              have := fermat_mod_five (m := m) (by omega)
              omega
            exact ((prime_mod_obstructions hS h5only h3only hp3n hp3_2 hp3_3 hp3_5 hpt).1 hp3mod).2
        have hFm5 : (2 ^ (2 ^ m) + 1) % 5 = 2 := fermat_mod_five (by omega)
        obtain ⟨q5, hq5mem, hq5mod⟩ :=
          exists_prime_mod_five_two_or_three_gen (2 ^ (2 ^ m) + 1) (Or.inl hFm5)
        have hq5p : q5.Prime := (Nat.mem_primeFactors.mp hq5mem).1
        have hq5dvd : q5 ∣ 2 ^ (2 ^ m) + 1 := (Nat.mem_primeFactors.mp hq5mem).2.1
        have hq5n : q5 ∈ n.primeFactors := (hallp q5 hq5p hq5dvd).1
        have hq5_3 : q5 ≠ 3 := by
          intro h3; subst h3
          omega
        have hq5exp : n.factorization q5 % 4 ≠ 2 := fun he2 =>
          h5only q5 hq5n hq5_3 (five_dvd_one_add_pow_two_mod_four hq5mod he2)
        have hle := hH4 n hn S hS hScard h3S he3 he5 hsrc h5only hbal hsum2 h32a
          ⟨m, hm5, h2mdvd, h2m1ndvd, hFmdvd, hallp,
            ⟨t, ht, ht2, ht9, ht5, het, hv3t, h3only, hfourth,
              ⟨p3, hp3n, hp3dvd, hp3mod, hp3case⟩,
              ⟨q5, hq5n, hq5dvd, hq5mod, hq5exp⟩⟩⟩
        exact hle.trans ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
