import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3
import Mathlib

namespace OMA.MattW22a

open scoped BigOperators

private lemma prod_le_prod_nat {s : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a t))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma pow_sum_eq_prod_pow (q : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    q ^ (∑ x ∈ s, f x) = ∏ x ∈ s, q ^ f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat, pow_add, ih]

private lemma upn_eqs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  ⟨hn.2,
   (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
     (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2,
   OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.2.ne'⟩

private lemma sr_union_erase (n : ℕ) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    Disjoint S R ∧ S ∪ R = n.primeFactors.erase 2 := by
  dsimp only
  refine ⟨Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2, ?_⟩
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    by_cases he : n.factorization p = 1
    · exact Or.inl ⟨h1, h2, he⟩
    · exact Or.inr ⟨h1, h2, he⟩

private lemma sr_card_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
    n.factorization 2 + 1 := by
  obtain ⟨hpos, hprod, _⟩ := upn_eqs hn
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    have hpow : Odd (p ^ n.factorization p) :=
      Odd.pow ((Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2)
    obtain ⟨m, hm⟩ := hpow
    omega
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
  have h2n0 : 2 * n ≠ 0 := by omega
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization h2n0).mp hdvd
  rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hle
  obtain ⟨hdisj, hunion⟩ := sr_union_erase n
  have hcard : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card =
      (n.primeFactors.erase 2).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

private lemma prod_T_dvd_and_bound {n : ℕ} {T S : Finset ℕ}
    (hT_pr : ∀ q ∈ T, q.Prime ∧ 5 ≤ q ∧ 2 ≤ n.factorization q)
    (hq_dvd : ∀ q ∈ T, q ^ n.factorization q ∣ ∏ p ∈ S, (p + 1)) :
    (∏ q ∈ T, q ^ n.factorization q) ∣ (∏ p ∈ S, (p + 1)) ∧
    25 ^ T.card ≤ ∏ p ∈ S, (p + 1) := by
  have hdvd_sub : ∀ U : Finset ℕ, U ⊆ T → (∏ q ∈ U, q ^ n.factorization q) ∣ ∏ p ∈ S, (p + 1) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | @insert q s hqs ih =>
      intro hsub
      rw [Finset.prod_insert hqs]
      have hqT : q ∈ T := hsub (Finset.mem_insert_self q s)
      have hsT : s ⊆ T := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hcop : Nat.Coprime (q ^ n.factorization q) (∏ r ∈ s, r ^ n.factorization r) := by
        refine Nat.Coprime.prod_right fun r hrs => ?_
        have hne : q ≠ r := fun e => hqs (e ▸ hrs)
        exact ((Nat.coprime_primes (hT_pr q hqT).1 (hT_pr r (hsT hrs)).1).mpr hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (hq_dvd q hqT) (ih hsT)
  have hdvd := hdvd_sub T Finset.Subset.rfl
  refine ⟨hdvd, ?_⟩
  have h25 : 25 ^ T.card ≤ ∏ q ∈ T, q ^ n.factorization q := by
    rw [← Finset.prod_const]
    refine prod_le_prod_nat fun q hq => ?_
    obtain ⟨_, hq5, hqe2⟩ := hT_pr q hq
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq5 2
      _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hqe2
  exact h25.trans (Nat.le_of_dvd (Finset.prod_pos fun _ _ => by positivity) hdvd)

private lemma prod_S_lt_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (∏ p ∈ S, (p + 1)) < 2 * ∏ p ∈ S, p := by
  dsimp only
  obtain ⟨hpos, hprod, hself⟩ := upn_eqs hn
  have hn0 : n ≠ 0 := hpos.ne'
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set U := n.primeFactors \ S
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hdisj : Disjoint U S := Finset.sdiff_disjoint
  have hunion : U ∪ S = n.primeFactors := Finset.sdiff_union_of_subset hS_sub
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha1, hn0⟩
  have h2notS : 2 ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have h2U : 2 ∈ U := Finset.mem_sdiff.mpr ⟨h2mem, h2notS⟩
  have hS_lhs : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  have hS_rhs : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hU_erase_le : (∏ q ∈ U.erase 2, q ^ n.factorization q) ≤
      ∏ q ∈ U.erase 2, (1 + q ^ n.factorization q) :=
    prod_le_prod_nat fun _ _ => by omega
  have hU_erase_pos : 0 < ∏ q ∈ U.erase 2, (1 + q ^ n.factorization q) :=
    Finset.prod_pos fun _ _ => by positivity
  have h2notUe : 2 ∉ U.erase 2 := by simp
  have hlt_U : (∏ q ∈ U, q ^ n.factorization q) < ∏ q ∈ U, (1 + q ^ n.factorization q) := by
    rw [← Finset.insert_erase h2U, Finset.prod_insert h2notUe, Finset.prod_insert h2notUe]
    have hm := Nat.mul_le_mul_left (2 ^ n.factorization 2) hU_erase_le
    have hr : (1 + 2 ^ n.factorization 2) * ∏ q ∈ U.erase 2, (1 + q ^ n.factorization q) =
        (∏ q ∈ U.erase 2, (1 + q ^ n.factorization q)) +
        2 ^ n.factorization 2 * ∏ q ∈ U.erase 2, (1 + q ^ n.factorization q) := by ring
    omega
  have hS1_pos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun _ _ => by positivity
  have hmul_lt : (∏ q ∈ U, q ^ n.factorization q) * (∏ p ∈ S, (p + 1)) <
      (∏ q ∈ U, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (p + 1)) :=
    Nat.mul_lt_mul_of_pos_right hlt_U hS1_pos
  have hlhs_eq : (∏ q ∈ U, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (p + 1)) = 2 * n := by
    rw [← hS_lhs, ← Finset.prod_union hdisj, hunion, hprod]
  have hrhs_eq : 2 * n = (∏ q ∈ U, q ^ n.factorization q) * (2 * ∏ p ∈ S, p) := by
    calc 2 * n = 2 * ∏ q ∈ n.primeFactors, q ^ n.factorization q := by rw [hself]
      _ = 2 * ((∏ q ∈ U, q ^ n.factorization q) * ∏ p ∈ S, p ^ n.factorization p) := by
          rw [← hunion, Finset.prod_union hdisj]
      _ = (∏ q ∈ U, q ^ n.factorization q) * (2 * ∏ p ∈ S, p) := by rw [hS_rhs]; ring
  rw [hlhs_eq, hrhs_eq] at hmul_lt
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

end OMA.MattW22a

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3.H1 := by
  intro n hn
  dsimp only
  intro hS4
  have hcard := OMA.MattW22a.sr_card_le hn
  have hv3 : 3 ≤ n.factorization 2 := by omega
  have hlt := OMA.MattW22a.prod_S_lt_two hn (by omega)
  obtain ⟨hdvd, h25⟩ := OMA.MattW22a.prod_T_dvd_and_bound
    (T := (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).filter
      (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
        2 ≤ ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => q ∣ p + 1)).card ∧
        ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
        n.factorization q = ∑ p ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
        ∃ p₁ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
          ∃ p₂ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
            p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1))
    (S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (fun q hqT => by
      obtain ⟨hqR, hq5, hqe2, _⟩ := Finset.mem_filter.mp hqT
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1, hq5, hqe2⟩)
    (fun q hqT => by
      obtain ⟨_, _, _, _, _, hsum_eq, _⟩ := Finset.mem_filter.mp hqT
      rw [hsum_eq, OMA.MattW22a.pow_sum_eq_prod_pow]
      exact (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordProj_dvd (p + 1) q).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)))
  exact ⟨⟨hcard, hv3⟩, hlt, hdvd, h25⟩
