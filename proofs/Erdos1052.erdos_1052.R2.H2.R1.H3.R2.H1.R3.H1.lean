import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3
import Mathlib
-- Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R3.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Reusable balance-equation and seed-modulus lemmas for Erdos1052 Wave 5A (18 slots)
-/

namespace Scratch1052W5A

open scoped BigOperators

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma distinct_sum_ge_two_bound :
    ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
  intro n
  induction n with
  | zero => intro E hE _; simp [Finset.card_eq_zero.mp hE]
  | succ n ih =>
    intro E hE hge
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hmE : m ∈ E := Finset.max'_mem E hne
    let E' := E.erase m
    have hcard' : E'.card = n := by
      change (E.erase m).card = n
      rw [Finset.card_erase_of_mem hmE, hE]
      omega
    have hge' : ∀ x ∈ E', 2 ≤ x := fun x hx => hge x (Finset.mem_of_mem_erase hx)
    have hsub : E' ⊆ Finset.Ico 2 m := by
      intro x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hle : x ≤ m := Finset.le_max' E x hxE
      exact Finset.mem_Ico.mpr ⟨hge x hxE, lt_of_le_of_ne hle hxm⟩
    have hm_ge : n + 2 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard', Nat.card_Ico] at h1
      have hm2 : 2 ≤ m := hge m hmE
      omega
    have hih := ih E' hcard' hge'
    have hsum : ∑ x ∈ E, x = (∑ x ∈ E', x) + m := by
      rw [add_comm]
      exact (Finset.add_sum_erase E id hmE).symm
    rw [hsum]
    nlinarith

theorem bal_two_adic :
    ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1 := by
  intro c hc a S b u _ hsub hS hbal
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hQodd : Odd (∏ q ∈ S, q) := prod_odd_of_forall_odd fun q hq =>
    (hS q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
  have hodd_rhs : Odd (c * ∏ q ∈ S, q) := hc.mul hQodd
  have hnot2 : ¬ 2 ∣ c * ∏ q ∈ S, q := fun h => by
    rcases hodd_rhs with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
  have hrhs_eq : (2 * (2 ^ a * c)) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  have hfac_eq : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (2 ^ (a + 1) * (c * ∏ q ∈ S, q)).factorization 2 := by
    rw [hbal, hrhs_eq]
  rw [Nat.factorization_mul hu0 hP0, Finsupp.add_apply] at hfac_eq
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hQ0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero] at hfac_eq
  have hprod_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
    rw [Nat.factorization_prod (g := fun q => 1 + q) (fun q _ => by omega), Finsupp.finsetSum_apply]
  have hsum_le : (∑ q ∈ S, (1 + q).factorization 2) ≤ a + 1 := by
    rw [← hprod_fac]; omega
  have hcard_le : S.card ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    have h1 : ∀ q ∈ S, 1 ≤ (1 + q).factorization 2 := fun q hq => by
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
      have hqo : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
      have h2q : 2 ∣ 1 + q := by rcases hqo with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2q
    calc S.card = ∑ _q ∈ S, 1 := by simp
      _ ≤ ∑ q ∈ S, (1 + q).factorization 2 := Finset.sum_le_sum h1
  exact ⟨hsum_le, le_trans hcard_le hsum_le⟩

theorem bal_mersenne_tri :
    ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      M.card * (M.card + 3) ≤ 2 * (a + 1) := by
  intro c hc a S b u ha hsub hS hbal M
  have hsum := (bal_two_adic c hc a S ha hsub hS hbal).1
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) (M : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨_, hxoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_, hyoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    have hxEq : 1 + x = 2 ^ (1 + x).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + x) 2
      rw [hxoc, mul_one] at h; exact h.symm
    have hyEq : 1 + y = 2 ^ (1 + y).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + y) 2
      rw [hyoc, mul_one] at h; exact h.symm
    dsimp only at hxy
    rw [hxy] at hxEq
    omega
  let E := M.image (fun t => (1 + t).factorization 2)
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEge : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htS, htoc⟩ := Finset.mem_filter.mp htM
    have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub htS)).1
    have hEq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [htoc, mul_one] at h; exact h.symm
    by_contra hlt
    push Not at hlt
    have : (1 + t).factorization 2 ≤ 1 := by omega
    have hpow : 2 ^ (1 + t).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
    omega
  have htri := distinct_sum_ge_two_bound M.card E hEcard hEge
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, (1 + t).factorization 2 :=
    Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy
  have hMle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ S, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  omega

end Scratch1052W5A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R3.H1 := Scratch1052W5A.bal_mersenne_tri
