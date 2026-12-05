import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2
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

end OMA.MattW22a

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2.H1 := by
  intro n hn
  dsimp only
  intro hS4
  have hcard := OMA.MattW22a.sr_card_le hn
  have hv3 : 3 ≤ n.factorization 2 := by omega
  refine ⟨⟨hcard, hv3⟩, OMA.MattW22a.prod_T_dvd_and_bound ?_ ?_⟩
  · intro q hqT
    obtain ⟨hqR, hq5, hqe2, _⟩ := Finset.mem_filter.mp hqT
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1, hq5, hqe2⟩
  · intro q hqT
    obtain ⟨_, _, _, _, p, hpS, hd2, _⟩ := Finset.mem_filter.mp hqT
    exact ((dvd_mul_left (q ^ n.factorization q) 2).trans hd2).trans
      (Finset.dvd_prod_of_mem (fun r => r + 1) hpS)
