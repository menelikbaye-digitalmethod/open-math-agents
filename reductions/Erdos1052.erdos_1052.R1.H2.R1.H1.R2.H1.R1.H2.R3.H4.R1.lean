import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

/-!
# Wieferich, ramified binary-seed, and odd-component square decomposition (`Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H4.R1`)

Every odd prime `p` whose square divides some unitary-divisor component `1 + q ^ v_q(n)` divides
`2 * n` to at least the second power, hence `p ^ 2 ∣ n` and `p ∈ S`. Splitting by source `q`:
- If `q = 2` and `¬ p ∣ v_2(n)`, then `(2 : ZMod (p ^ 2)) ^ (2 * v_2(n)) = 1` with `p ∤ 2 * v_2(n)`,
  so `orderOf (2 : (ZMod (p ^ 2))ˣ)` divides `Nat.gcd (2 * v_2(n)) (p * (p - 1)) ∣ p - 1`, forcing
  `p` to be a base-2 Wieferich prime (`p ^ 2 ∣ 2 ^ (p - 1) - 1`, hypothesis `H1`).
- If `q = 2` and `p ∣ v_2(n)`, `p` is a ramified binary-seed square (hypothesis `H2`).
- If `q ≠ 2`, coprimality of `1 + q ^ v_q(n)` and `q ^ v_q(n)` forces `q ≠ p`, placing `p` in the
  odd-component square set (hypothesis `H3`).

Together with the single prime `p = 2`, this yields `A.card ≤ 1 + K₁ + K₂ + K₃`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H4
-- Credit: @ACabrejas

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3_H4_R1

private lemma wieferich_of_sq_dvd_two_pow_add_one {p a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ^ 2 ∣ 1 + 2 ^ a) (hnd : ¬ p ∣ a) :
    p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have hcop2 : Nat.Coprime 2 (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right 2
  let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu_val : (u : ZMod (p ^ 2)) = (2 : ZMod (p ^ 2)) := ZMod.coe_unitOfCoprime 2 hcop2
  have h2a_neg : (2 : ZMod (p ^ 2)) ^ a = -1 := by
    have h0 : ((1 + 2 ^ a : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  have h2_2a : (2 : ZMod (p ^ 2)) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h2a_neg]
    norm_num
  have hu_2a : u ^ (2 * a) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu_val, Units.val_one]
    exact h2_2a
  have hord_2a : orderOf u ∣ 2 * a := orderOf_dvd_of_pow_eq_one hu_2a
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hord_card : orderOf u ∣ p * (p - 1) := by
    have hc := orderOf_dvd_card (x := u)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide : 0 < 2)] at hc
    simpa [pow_one] using hc
  have hcop_p_2a : Nat.Coprime p (2 * a) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with h2 | ha
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact hnd ha
  have hcop_ord_p : Nat.Coprime (orderOf u) p :=
    (hcop_p_2a.symm.coprime_dvd_left hord_2a)
  have hord_pm1 : orderOf u ∣ p - 1 :=
    hcop_ord_p.dvd_of_dvd_mul_left hord_card
  have hu_pm1 : u ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_pm1
  have h2_pm1 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have hval := congr_arg Units.val hu_pm1
    rw [Units.val_pow_eq_pow_val, hu_val, Units.val_one] at hval
    exact hval
  have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2_pm1, sub_self]

/-- Bound the base-2 Wieferich binary-seed square primes in `S`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => p ^ 2 ∣ 1 + 2 ^ n.factorization 2 ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1)).card ≤ K

/-- Bound the ramified binary-seed square primes in `S` (`p ∣ n.factorization 2`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => p ^ 2 ∣ 1 + 2 ^ n.factorization 2 ∧ p ∣ n.factorization 2)).card ≤ K

/-- Bound the odd-component square primes in `S` (`q ≠ 2`, `q ≠ p`, `p ^ 2 ∣ 1 + q ^ v_q(n)`). -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ^ 2 ∣ 1 + q ^ n.factorization q)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H4 := by
  classical
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ ⟨K₃, hK₃⟩ _ hcop_inv _
  refine ⟨1 + K₁ + K₂ + K₃, ?_⟩
  intro n hn hnsq S hS hSbad
  dsimp only
  set f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  set A := n.primeFactors.biUnion (fun q => (f q).primeFactors.filter (fun p => p ^ 2 ∣ f q))
  set Aw := S.filter (fun p => p ^ 2 ∣ 1 + 2 ^ n.factorization 2 ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1)
  set Ar := S.filter (fun p => p ^ 2 ∣ 1 + 2 ^ n.factorization 2 ∧ p ∣ n.factorization 2)
  set Ao := S.filter (fun p => ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ^ 2 ∣ 1 + q ^ n.factorization q)
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsub : A ⊆ (({2} ∪ Aw) ∪ Ar) ∪ Ao := by
    intro p hpA
    obtain ⟨q, hq_pf, hp_flt⟩ := Finset.mem_biUnion.mp hpA
    obtain ⟨hp_pf, hp_sq⟩ := Finset.mem_filter.mp hp_flt
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases hp2 : p = 2
    · left; left; left
      exact Finset.mem_singleton.mpr hp2
    · have hfq_dvd : f q ∣ 2 * n := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem f hq_pf
      have hp2_2n : p ^ 2 ∣ 2 * n := hp_sq.trans hfq_dvd
      have hcop_p2_2 : Nat.Coprime (p ^ 2) 2 :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
      have hp2_n : p ^ 2 ∣ n := hcop_p2_2.dvd_of_dvd_mul_left hp2_2n
      have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, hp2_n⟩
      by_cases hq2 : q = 2
      · subst hq2
        by_cases hpa : p ∣ n.factorization 2
        · left; right
          exact Finset.mem_filter.mpr ⟨hpS, hp_sq, hpa⟩
        · left; left; right
          exact Finset.mem_filter.mpr
            ⟨hpS, hp_sq, wieferich_of_sq_dvd_two_pow_add_one hp hp2 hp_sq hpa⟩
      · right
        have hq_erase : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hq_pf⟩
        have hqp : q ≠ p := by
          rintro rfl
          have hpos : 0 < n.factorization q :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
          have hq_dvd_fq : q ∣ f q := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hp_sq
          have hq_dvd_pow : q ∣ q ^ n.factorization q := dvd_pow_self q hpos.ne'
          have hq_dvd_1 : q ∣ 1 := by
            have := (hcop_inv q (n.factorization q)).gcd_eq_one
            exact this ▸ Nat.dvd_gcd hq_dvd_fq hq_dvd_pow
          exact hp.not_dvd_one hq_dvd_1
        exact Finset.mem_filter.mpr ⟨hpS, q, hq_erase, hqp, hp_sq⟩
  have h1 : Aw.card ≤ K₁ := by convert hK₁ n hn hnsq S hS hSbad
  have h2 : Ar.card ≤ K₂ := by convert hK₂ n hn hnsq S hS hSbad
  have h3 : Ao.card ≤ K₃ := by convert hK₃ n hn hnsq S hS hSbad
  have hcard : A.card ≤ 1 + Aw.card + Ar.card + Ao.card := by
    calc
      A.card ≤ ((({2} ∪ Aw) ∪ Ar) ∪ Ao).card := Finset.card_le_card hsub
      _ ≤ (({2} ∪ Aw) ∪ Ar).card + Ao.card := Finset.card_union_le _ _
      _ ≤ (({2} ∪ Aw).card + Ar.card) + Ao.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((({2} : Finset ℕ).card + Aw.card) + Ar.card) + Ao.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ = 1 + Aw.card + Ar.card + Ao.card := by simp [add_assoc]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3_H4_R1
