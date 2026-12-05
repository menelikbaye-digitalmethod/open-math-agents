/-
Copyright 2026. Licensed under Apache-2.0.
This proof uses the public lemmas NineSmallCapacities.spent,
NineFixedLedger.balance, and NineLPCost.original from the imported reduction,
merged into lefttosolve2/open-math-agents main.
-/

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2_H2_R1

open Finset

private theorem valuation_one {p : ℕ} (hp : p % 4 = 1) :
    (1 + p).factorization 2 = 1 := by
  have hn : 1 + p ≠ 0 := by omega
  have hd : 2 ^ 1 ∣ 1 + p := by
    norm_num only [pow_one]
    omega
  have lo := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hd
  have hi : ¬2 ≤ (1 + p).factorization 2 := by
    intro h
    have dd := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h
    norm_num only [Nat.reducePow] at dd
    omega
  omega

private theorem even_power_five {q e : ℕ} (hq : q % 5 ≠ 0) (he : Even e)
    (hs : ¬5 ∣ 1 + q ^ e) : (q : ZMod 5) ^ e = 1 := by
  obtain ⟨k, hk⟩ := he
  have qn : (q : ZMod 5) ≠ 0 := by
    intro hz
    exact hq (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff q 5).mp hz))
  have sn : 1 + (q : ZMod 5) ^ e ≠ 0 := by
    intro hz
    apply hs
    apply (ZMod.natCast_eq_zero_iff (1 + q ^ e) 5).mp
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using hz
  have test : ∀ x : ZMod 5, x ≠ 0 → 1 + x ^ 2 ≠ 0 → x ^ 2 = 1 := by decide
  have p2 : (q : ZMod 5) ^ e = ((q : ZMod 5) ^ k) ^ 2 := by
    rw [hk, pow_add, pow_two]
  rw [p2] at sn ⊢
  have mul_nz : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
  have pow_nz (j : ℕ) : (q : ZMod 5) ^ j ≠ 0 := by
    induction j with
    | zero => simpa only [pow_zero] using (by decide : (1 : ZMod 5) ≠ 0)
    | succ j ih => simpa only [pow_succ] using mul_nz _ _ ih qn
  exact test _ (pow_nz k) sn

private theorem one_odd_contradiction {a p : ℕ} {R : Finset ℕ} {e : ℕ → ℕ}
    (hp : p ∈ R) (ha : 4 ∣ a) (hc : R.card + 23 = a)
    (rest : ∀ q ∈ R.erase p, (q : ZMod 5) ^ e q = 1)
    (balance : (2 ^ a + 1) * 22884800775847936 * (∏ q ∈ R, (1 + q ^ e q)) =
      (2 * 2 ^ a) * 11452652063214791 * (∏ q ∈ R, q ^ e q)) : False := by
  have ce : 4 ∣ (R.erase p).card := by
    rw [card_erase_of_mem hp]
    have pos := card_pos.mpr ⟨p, hp⟩
    omega
  have pow4 {j : ℕ} (hj : 4 ∣ j) : (2 : ZMod 5) ^ j = 1 := by
    obtain ⟨k, hk⟩ := hj
    rw [hk, pow_mul, (by decide : (2 : ZMod 5) ^ 4 = 1), one_pow]
  have shift : (∏ q ∈ R, (1 + (q : ZMod 5) ^ e q)) = 1 + (p : ZMod 5) ^ e p := by
    rw [← mul_prod_erase R (fun q => 1 + (q : ZMod 5) ^ e q) hp]
    have h : (∏ q ∈ R.erase p, (1 + (q : ZMod 5) ^ e q)) = 1 := by
      calc
        _ = ∏ _q ∈ R.erase p, (2 : ZMod 5) := prod_congr rfl (fun q hq => by rw [rest q hq]; norm_num)
        _ = 1 := by rw [prod_const, pow4 ce]
    rw [h, mul_one]
  have powers : (∏ q ∈ R, (q : ZMod 5) ^ e q) = (p : ZMod 5) ^ e p := by
    rw [← mul_prod_erase R (fun q => (q : ZMod 5) ^ e q) hp]
    rw [prod_eq_one rest, mul_one]
  have eq := congrArg (fun z : ℕ => (z : ZMod 5)) balance
  push_cast at eq
  rw [pow4 ha, shift, powers,
    (by decide : (22884800775847936 : ZMod 5) = 1),
    (by decide : (11452652063214791 : ZMod 5) = 1)] at eq
  have impossible : (2 : ZMod 5) = 0 := by linear_combination eq
  exact (by decide : (2 : ZMod 5) ≠ 0) impossible


set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R2_H2_R1.H1 := by
  classical
  intro T
  refine ⟨0, ?_⟩
  intro n
  dsimp only
  intro hn ha h3 hseed hfour simple h29 h421 h41 h59 h61 h1741 h1861 hT hTc hbranch
  intro p hp hep hpodd honly hshape
  exfalso
  let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,29,31,37,59,61} : Finset ℕ)
  have hp4 : p % 4 = 1 := by
    have hm := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 120)
    rcases hshape with h | h
    · rw [h.1] at hm
      norm_num at hm
      exact hm.symm
    · rw [h.1] at hm
      norm_num at hm
      exact hm.symm
  have weight := OMA.NineLPCost.original (n := n) hn ha h3 simple h29 h59 h61
  change (∑ q ∈ R, if Odd (n.factorization q) then (1 + q).factorization 2 else 1) =
    padicValNat 2 n - 23 at weight
  have weight_one : (∑ q ∈ R, if Odd (n.factorization q) then (1 + q).factorization 2 else 1) = R.card := by
    calc
      _ = ∑ _q ∈ R, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        split
        · rename_i hodd
          have hqp := honly q hq hodd
          subst q
          exact valuation_one hp4
        · rfl
      _ = R.card := by simp
  have hcard : R.card + 23 = padicValNat 2 n := by
    calc
      R.card + 23 = (padicValNat 2 n - 23) + 23 :=
        congrArg (fun t : ℕ => t + 23) (weight_one.symm.trans weight)
      _ = padicValNat 2 n :=
        Nat.sub_add_cancel (Nat.le_trans (by decide : 23 ≤ 24) ha)
  have rest (q : ℕ) (hq : q ∈ R.erase p) : (q : ZMod 5) ^ n.factorization q = 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have ev : Even (n.factorization q) := Nat.not_odd_iff_even.mp
      (fun hodd => hne (honly q hmem hodd))
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hmem).1
    have hne5 : q ≠ 5 := by
      intro h
      subst q
      exact (Finset.mem_sdiff.mp hmem).2 (by decide)
    have hmod5 : q % 5 ≠ 0 := by
      intro hz
      have dvd : 5 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hz
      exact hne5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp dvd).symm
    exact even_power_five hmod5 ev (OMA.NineSmallCapacities.spent (n := n) hn h3 simple q hmem).2.1
  exact one_odd_contradiction hp hfour hcard rest
    (OMA.NineFixedLedger.balance (n := n) hn ha h3 simple h29 h59 h61)
