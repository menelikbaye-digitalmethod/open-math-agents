import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Proof of H1 for the cutoff prefix of Erdos 1052 with at most one factor of 3.
Using leaf charging with potential `1 / (r + 1) + 1 / (r - 1)` and a short
case split on membership of `{11, 31, 43, 47, 127}`, every valid forest has
product either strictly below `1000000 / 1125001` or at least `625 / 703`.
-/

namespace OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1_H1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1

private def pot (r : ℕ) : ℚ :=
  1 / ((r : ℚ) + 1) + 1 / ((r : ℚ) - 1)

private lemma pot_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ pot r := by
  have hrQ : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  unfold pot
  have h1 : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have h2 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  positivity

private lemma pot_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : pot b ≤ pot a := by
  have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  unfold pot
  have h1 : (1 : ℚ) / ((b : ℚ) + 1) ≤ 1 / ((a : ℚ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h2 : (1 : ℚ) / ((b : ℚ) - 1) ≤ 1 / ((a : ℚ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

private lemma cost_le_pot {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℚ) / ((r : ℚ) + 1) ≤ pot r := by
  have hrQ : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  unfold pot
  have h2 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hpos : (0 : ℚ) ≤ 1 / ((r : ℚ) - 1) := by positivity
  linarith

private lemma edge_pot {r i : ℕ} (hrp : r.Prime) (hip : i.Prime)
    (hr : 3 < r) (hi : 3 < i) (hd : r ∣ i + 1) :
    (1 : ℚ) / ((r : ℚ) + 1) + pot i ≤ pot r := by
  have hgrow := FermatLeaf.edgeGrowth hrp hip hr hi hd
  have hrQ : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 4 ≤ r by omega)
  have hiQ : (4 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (show 4 ≤ i by omega)
  unfold pot
  have hi1 : (1 : ℚ) / ((i : ℚ) + 1) ≤ 1 / ((i : ℚ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hi2 : (2 : ℚ) / ((i : ℚ) - 1) ≤ 2 / (2 * ((r : ℚ) - 1)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hgrow
  have hcancel : (2 : ℚ) / (2 * ((r : ℚ) - 1)) = 1 / ((r : ℚ) - 1) := by
    have hne : (r : ℚ) - 1 ≠ 0 := by linarith
    field_simp
  have htwo : (2 : ℚ) / ((i : ℚ) - 1) = 1 / ((i : ℚ) - 1) + 1 / ((i : ℚ) - 1) := by ring
  linarith

private lemma oneOcc {p r : ℕ} (hp : p.Prime) (hd : p ∣ r + 1) :
    1 ≤ (r + 1).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
  simpa using hd

private lemma forest_closed {W : Finset ℕ}
    (hsup : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0) :
    ∀ i ∈ W, ∀ p : ℕ, p.Prime → 3 < p → p ∣ i + 1 → p ∈ W := by
  intro i hi p hp hp3 hd
  by_contra h
  have bound := hsup p hp hp3
  simp only [if_neg h] at bound
  have h1 := oneOcc hp hd
  have hle : (i + 1).factorization p ≤ ∑ j ∈ W, (j + 1).factorization p :=
    Finset.single_le_sum (f := fun j => (j + 1).factorization p) (fun _ _ => Nat.zero_le _) hi
  omega

private lemma forest_uniq {W : Finset ℕ}
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r)
    (hsup : ∀ p : ℕ, p.Prime → 3 < p → (∑ r ∈ W, (r + 1).factorization p) ≤ if p ∈ W then 1 else 0) :
    ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, r ∣ i + 1 → r ∣ j + 1 → i = j := by
  classical
  intro r hr i hi j hj hri hrj
  by_contra hne
  have upper := hsup r (hW r hr).1 (by have := (hW r hr).2; omega)
  simp only [if_pos hr] at upper
  have hsub : ({i, j} : Finset ℕ) ⊆ W := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x => (x + 1).factorization r) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hle
  have oi := oneOcc (hW r hr).1 hri
  have oj := oneOcc (hW r hr).1 hrj
  omega

private lemma prod_le_subset {W S : Finset ℕ} (hSW : S ⊆ W) :
    (∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1)) ≤ ∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1) := by
  classical
  have hsplit : (∏ r ∈ W \ S, (r : ℚ) / ((r : ℚ) + 1)) *
      (∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)) = ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_sdiff hSW
  have hrest : (∏ r ∈ W \ S, (r : ℚ) / ((r : ℚ) + 1)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => by positivity)
      (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
  have hSnn : (0 : ℚ) ≤ ∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  rw [← hsplit]
  nlinarith

private lemma prod_ge_of_sdiff_sum {W S : Finset ℕ} {B : ℚ} (hSW : S ⊆ W)
    (hsum : ∑ r ∈ W \ S, (1 : ℚ) / ((r : ℚ) + 1) ≤ B) :
    (∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)) * (1 - B) ≤
      ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) := by
  classical
  have hsplit : (∏ r ∈ W \ S, (r : ℚ) / ((r : ℚ) + 1)) *
      (∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)) = ∏ r ∈ W, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_sdiff hSW
  have hloss := FermatBalance.lossSum (W \ S)
  have hrest : 1 - B ≤ ∏ r ∈ W \ S, (r : ℚ) / ((r : ℚ) + 1) := by linarith
  have hSnn : (0 : ℚ) ≤ ∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  rw [← hsplit, mul_comm (∏ r ∈ W \ S, _)]
  exact mul_le_mul_of_nonneg_left hrest hSnn

private lemma charge_sdiff {W S E : Finset ℕ}
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r)
    (huniq : ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, r ∣ i + 1 → r ∣ j + 1 → i = j)
    (hE : E ⊆ W \ S)
    (hchild : ∀ i ∈ (W \ S) \ E, ∃ r ∈ W \ S, r ∣ i + 1) :
    ∑ r ∈ W \ S, (1 : ℚ) / ((r : ℚ) + 1) ≤ ∑ r ∈ E, pot r := by
  apply FermatTail.chargeToLeaves hE (fun r => (1 : ℚ) / ((r : ℚ) + 1)) pot
  · intro r hr
    have hr7 := (hW r (Finset.mem_sdiff.mp hr).1).2
    exact cost_le_pot (by omega)
  · exact hchild
  · intro r hr i hi j hj hri hrj
    exact huniq r (Finset.mem_sdiff.mp hr).1 i (Finset.mem_sdiff.mp hi).1
      j (Finset.mem_sdiff.mp hj).1 hri hrj
  · intro r hr i hi hd
    have hrW := hW r (Finset.mem_sdiff.mp hr).1
    have hiW := hW i (Finset.mem_sdiff.mp hi).1
    exact edge_pot hrW.1 hiW.1 (by omega) (by omega) hd

private lemma notPrimeOfDvd {n d : ℕ} (hd : d ∣ n) (h1 : d ≠ 1) (hn : d ≠ n) : ¬ n.Prime := by
  intro hp
  exact ((Nat.dvd_prime hp).mp hd).elim h1 hn

private lemma smallMersenne {r : ℕ} (hp : r.Prime) (h7 : 7 < r) (hbig : r ≤ 100000)
    (hpow : ∃ u : ℕ, r + 1 = 2 ^ u) :
    r ∈ ({31, 127, 8191} : Finset ℕ) := by
  obtain ⟨u, hu⟩ := hpow
  have hu17 : u < 17 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 17 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h2
    omega
  have hrEq : r = 2 ^ u - 1 := by omega
  rw [hrEq] at hp h7 ⊢
  interval_cases u
  · norm_num at h7
  · norm_num at h7
  · norm_num at h7
  · norm_num at h7
  · exact (notPrimeOfDvd (n := 15) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (notPrimeOfDvd (n := 63) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (notPrimeOfDvd (n := 255) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDvd (n := 511) (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDvd (n := 1023) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDvd (n := 2047) (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDvd (n := 4095) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (notPrimeOfDvd (n := 16383) (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDvd (n := 32767) (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (notPrimeOfDvd (n := 65535) (d := 3) (by decide) (by decide) (by decide) hp).elim

private lemma leaf_pow2 {W : Finset ℕ}
    (hclosed : ∀ i ∈ W, ∀ p : ℕ, p.Prime → 3 < p → p ∣ i + 1 → p ∈ W)
    {r : ℕ} (hr : r ∈ W) (hleaf : ∀ q ∈ W, ¬ q ∣ r + 1) (h3 : ¬ 3 ∣ r + 1) :
    ∃ u : ℕ, r + 1 = 2 ^ u := by
  refine ⟨(r + 1).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) ?_⟩
  intro q hq hd
  by_contra h2
  have hq3 : 3 < q := by
    have := hq.two_le
    have hnot3 : q ≠ 3 := fun h => h3 (h ▸ hd)
    omega
  exact hleaf q (hclosed r hr q hq hq3 hd) hd

private lemma leaf_3_pow2 {W : Finset ℕ}
    (hclosed : ∀ i ∈ W, ∀ p : ℕ, p.Prime → 3 < p → p ∣ i + 1 → p ∈ W)
    (hv3 : ∑ x ∈ W, (x + 1).factorization 3 ≤ 1)
    {r : ℕ} (hr : r ∈ W) (hleaf : ∀ q ∈ W, ¬ q ∣ r + 1) (h3 : 3 ∣ r + 1) :
    ∃ u : ℕ, r + 1 = 3 * 2 ^ u := by
  obtain ⟨m, hm⟩ := h3
  have hm0 : m ≠ 0 := by omega
  have hfac1 : (r + 1).factorization 3 ≤ 1 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le _) hr).trans hv3
  have hnot9 : ¬ 3 ∣ m := by
    intro h3m
    have h9 : 3 ^ 2 ∣ r + 1 := by
      obtain ⟨k, rfl⟩ := h3m
      exact ⟨k, by rw [hm]; ring⟩
    have hge2 : 2 ≤ (r + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp h9
    omega
  refine ⟨m.primeFactorsList.length, ?_⟩
  rw [hm]
  congr 1
  refine Nat.eq_prime_pow_of_unique_prime_dvd hm0 ?_
  intro q hq hqm
  by_contra h2
  have hq3 : 3 < q := by
    have := hq.two_le
    have hnot3 : q ≠ 3 := fun h => hnot9 (h ▸ hqm)
    omega
  have hqr : q ∣ r + 1 := by
    rw [hm]
    exact dvd_mul_of_dvd_right hqm 3
  exact hleaf q (hclosed r hr q hq hq3 hqr) hqr

private lemma no_other_dvd3 {W : Finset ℕ}
    (hv3 : ∑ x ∈ W, (x + 1).factorization 3 ≤ 1)
    {a b : ℕ} (ha : a ∈ W) (hb : b ∈ W) (hne : b ≠ a) (ha3 : 3 ∣ a + 1) :
    ¬ 3 ∣ b + 1 := by
  intro hb3
  have hsub : ({a, b} : Finset ℕ) ⊆ W := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x => (x + 1).factorization 3) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa [eq_comm] using hne), Finset.sum_singleton] at hle
  have oa := oneOcc Nat.prime_three ha3
  have ob := oneOcc Nat.prime_three hb3
  omega

private lemma leaf_v3_ge_47 {r : ℕ} (_hp : r.Prime) (h7 : 7 < r)
    (h11 : r ≠ 11) (h23 : r ≠ 23) (hform : ∃ u : ℕ, r + 1 = 3 * 2 ^ u) :
    47 ≤ r := by
  obtain ⟨u, hu⟩ := hform
  by_contra hlt
  have hu4 : u < 4 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 4 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h2
    omega
  interval_cases u <;> omega

private lemma leaf_v3_ge_191 {r : ℕ} (hp : r.Prime) (h7 : 7 < r)
    (h11 : r ≠ 11) (h23 : r ≠ 23) (h47 : r ≠ 47) (hform : ∃ u : ℕ, r + 1 = 3 * 2 ^ u) :
    191 ≤ r := by
  obtain ⟨u, hu⟩ := hform
  by_contra hlt
  have hu6 : u < 6 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 6 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h2
    omega
  interval_cases u
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hr95 : r = 95 := by omega
    rw [hr95] at hp
    exact notPrimeOfDvd (n := 95) (d := 5) (by decide) (by decide) (by decide) hp

private lemma child_factor_props {W : Finset ℕ}
    (hW : ∀ r ∈ W, r.Prime ∧ 7 < r)
    (hclosed : ∀ i ∈ W, ∀ p : ℕ, p.Prime → 3 < p → p ∣ i + 1 → p ∈ W)
    {s c : ℕ} (hs : s ∈ W) (hc : c ∈ W) (hd : s ∣ c + 1) (hc3 : ¬ 3 ∣ c + 1) :
    ∃ t : ℕ, c + 1 = s * t ∧ 2 ∣ t ∧ ¬ 3 ∣ t ∧ ¬ 5 ∣ t ∧ ¬ 7 ∣ t := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
  · have hodd_s := (hW s hs).1.odd_of_ne_two (by have := (hW s hs).2; omega)
    have hodd_c := (hW c hc).1.odd_of_ne_two (by have := (hW c hc).2; omega)
    obtain ⟨a, ha⟩ := hodd_s
    obtain ⟨b, hb⟩ := hodd_c
    have h2st : 2 ∣ s * t := by omega
    have hnot2s : ¬ 2 ∣ s := by omega
    exact (Nat.prime_two.dvd_mul.mp h2st).resolve_left hnot2s
  · intro h3t
    exact hc3 (by rw [ht]; exact dvd_mul_of_dvd_right h3t s)
  · intro h5t
    have h5c : 5 ∣ c + 1 := by rw [ht]; exact dvd_mul_of_dvd_right h5t s
    have h5W := hclosed c hc 5 (by decide) (by decide) h5c
    have := (hW 5 h5W).2
    omega
  · intro h7t
    have h7c : 7 ∣ c + 1 := by rw [ht]; exact dvd_mul_of_dvd_right h7t s
    have h7W := hclosed c hc 7 (by decide) (by decide) h7c
    have := (hW 7 h7W).2
    omega

private lemma sum_pot_le_of_card_one {A : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hcard : A.card ≤ 1) (hge : ∀ r ∈ A, m ≤ r) :
    ∑ r ∈ A, pot r ≤ pot m := by
  by_cases hne : A.Nonempty
  · have h1 : A.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hne)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton]
    exact pot_anti hm (hge a (Finset.mem_singleton_self a))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact pot_nonneg hm

private lemma card_filter_dvd_le_one {W A : Finset ℕ} {s : ℕ}
    (huniq : ∀ r ∈ W, ∀ i ∈ W, ∀ j ∈ W, r ∣ i + 1 → r ∣ j + 1 → i = j)
    (hs : s ∈ W) (hAW : A ⊆ W) :
    (A.filter (fun i => s ∣ i + 1)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  exact huniq s hs i (hAW (Finset.mem_filter.mp hi).1) j (hAW (Finset.mem_filter.mp hj).1)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private lemma sum_pot_union_le {A B : Finset ℕ} (hA : ∀ r ∈ A, 2 ≤ r) (_hB : ∀ r ∈ B, 2 ≤ r) :
    ∑ r ∈ A ∪ B, pot r ≤ (∑ r ∈ A, pot r) + ∑ r ∈ B, pot r := by
  classical
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := pot)
  have hnn : 0 ≤ ∑ r ∈ A ∩ B, pot r :=
    Finset.sum_nonneg (fun r hr => pot_nonneg (hA r (Finset.mem_inter.mp hr).1))
  linarith

private lemma sum_pot_subset_le {A B : Finset ℕ} (hAB : A ⊆ B) (hB : ∀ r ∈ B, 2 ≤ r) :
    ∑ r ∈ A, pot r ≤ ∑ r ∈ B, pot r :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun r hr _ => pot_nonneg (hB r hr))

end OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1_H1

open OMA.P_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1_H1
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1_H3_R1.H1 := by
  classical
  intro W hWfull hsup hv3 hlow
  have hW : ∀ r ∈ W, r.Prime ∧ 7 < r := fun r hr => ⟨(hWfull r hr).1, (hWfull r hr).2.1⟩
  have hclosed := forest_closed hsup
  have huniq := forest_uniq hW hsup
  let EW := W.filter (fun i => ∀ r ∈ W, ¬ r ∣ i + 1)
  have hEW_sub : EW ⊆ W := Finset.filter_subset _ _
  have hEW_pure : ∀ r ∈ EW, ¬ 3 ∣ r + 1 → r ∈ ({31, 127, 8191} : Finset ℕ) := by
    intro r hr h3
    have hrW := hEW_sub hr
    have hfull := hWfull r hrW
    exact smallMersenne hfull.1 hfull.2.1 hfull.2.2.1
      (leaf_pow2 hclosed hrW (Finset.mem_filter.mp hr).2 h3)
  by_cases h11 : 11 ∈ W
  · -- Case 1: 11 ∈ W
    have h31_not : 31 ∉ W := by
      intro h31
      have hsub : ({11, 31} : Finset ℕ) ⊆ W := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcap := prod_le_subset hsub
      rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hcap
      have hnum : ((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) + 1) * (((31 : ℕ) : ℚ) / (((31 : ℕ) : ℚ) + 1)) <
          (1000000 : ℚ) / 1125001 := by norm_num
      linarith
    have hno3 : ∀ r ∈ W, r ≠ 11 → ¬ 3 ∣ r + 1 :=
      fun r hr hne => no_other_dvd3 hv3 h11 hr hne (by decide)
    by_cases h43 : 43 ∈ W
    · -- Subcase 1a: 11 ∈ W, 43 ∈ W
      have h127_not : 127 ∉ W := by
        intro h127
        have hsub : ({11, 43, 127} : Finset ℕ) ⊆ W := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcap := prod_le_subset hsub
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_singleton] at hcap
        have hnum : ((11 : ℕ) : ℚ) / (((11 : ℕ) : ℚ) + 1) *
            (((43 : ℕ) : ℚ) / (((43 : ℕ) : ℚ) + 1) *
              (((127 : ℕ) : ℚ) / (((127 : ℕ) : ℚ) + 1))) <
            (1000000 : ℚ) / 1125001 := by norm_num
        linarith
      let S : Finset ℕ := {11, 43}
      have hSW : S ⊆ W := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      let E' := (W \ S).filter (fun i => ∀ r ∈ W \ S, ¬ r ∣ i + 1)
      let C43 := (W \ S).filter (fun i => 43 ∣ i + 1)
      have hE'_sub : E' ⊆ ({8191} : Finset ℕ) ∪ C43 := by
        intro i hi
        have hiWS := (Finset.mem_filter.mp hi).1
        have hiW := (Finset.mem_sdiff.mp hiWS).1
        have hiNotS := (Finset.mem_sdiff.mp hiWS).2
        have hnoWS := (Finset.mem_filter.mp hi).2
        by_cases h43i : 43 ∣ i + 1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiWS, h43i⟩)
        · have h11i : ¬ 11 ∣ i + 1 := by
            intro hd
            have heq := huniq 11 h11 i hiW 43 h43 hd (by decide)
            exact hiNotS (by simp [S, heq])
          have hleaf : i ∈ EW := by
            refine Finset.mem_filter.mpr ⟨hiW, fun r hr hd => ?_⟩
            by_cases hrS : r ∈ S
            · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
              rcases hrS with rfl | rfl
              · exact h11i hd
              · exact h43i hd
            · exact hnoWS r (Finset.mem_sdiff.mpr ⟨hr, hrS⟩) hd
          have hne11 : i ≠ 11 := fun h => hiNotS (by simp [S, h])
          have hmem := hEW_pure i hleaf (hno3 i hiW hne11)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (h31_not hiW).elim
          · exact (h127_not hiW).elim
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self 8191)
      have hC43_ge : ∀ c ∈ C43, 343 ≤ c := by
        intro c hc
        have hcWS := (Finset.mem_filter.mp hc).1
        have hcW := (Finset.mem_sdiff.mp hcWS).1
        have hcne11 : c ≠ 11 := fun h => (Finset.mem_sdiff.mp hcWS).2 (by simp [S, h])
        obtain ⟨t, ht, h2t, h3t, _, _⟩ :=
          child_factor_props hW hclosed h43 hcW (Finset.mem_filter.mp hc).2 (hno3 c hcW hcne11)
        by_contra hlt
        have ht8 : t < 8 := by omega
        have hcp := (hW c hcW).1
        interval_cases t
        · omega
        · omega
        · have hc85 : c = 85 := by omega
          rw [hc85] at hcp
          exact notPrimeOfDvd (n := 85) (d := 5) (by decide) (by decide) (by decide) hcp
        · omega
        · have hc171 : c = 171 := by omega
          rw [hc171] at hcp
          exact notPrimeOfDvd (n := 171) (d := 3) (by decide) (by decide) (by decide) hcp
        · omega
        · omega
        · omega
      have hsumE' : ∑ r ∈ E', pot r ≤ pot 8191 + pot 343 := by
        have h1 := sum_pot_subset_le hE'_sub (by
          intro r hr
          rcases Finset.mem_union.mp hr with h | h
          · simp only [Finset.mem_singleton] at h; omega
          · have := hC43_ge r h; omega)
        have h2 := sum_pot_union_le
          (A := ({8191} : Finset ℕ)) (B := C43)
          (fun r hr => by simp only [Finset.mem_singleton] at hr; omega)
          (fun r hr => by have := hC43_ge r hr; omega)
        have h3 : ∑ r ∈ C43, pot r ≤ pot 343 :=
          sum_pot_le_of_card_one (by decide)
            (card_filter_dvd_le_one huniq h43 Finset.sdiff_subset) hC43_ge
        rw [Finset.sum_singleton] at h2
        linarith
      have hcharge : ∑ r ∈ W \ S, (1 : ℚ) / ((r : ℚ) + 1) ≤ pot 8191 + pot 343 := by
        refine (charge_sdiff hW huniq (Finset.filter_subset _ _) ?_).trans hsumE'
        intro i hi
        refine Classical.byContradiction fun h => (Finset.mem_sdiff.mp hi).2 ?_
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, fun r hr hd => h ⟨r, hr, hd⟩⟩
      have hprod := prod_ge_of_sdiff_sum hSW hcharge
      have hSval : (∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)) = (11 : ℚ) / 12 * (43 / 44) := by
        simp [S]; norm_num
      rw [hSval] at hprod
      have hnum : (625 : ℚ) / 703 ≤
          (11 : ℚ) / 12 * (43 / 44) * (1 - (pot 8191 + pot 343)) := by
        unfold pot; norm_num
      linarith
    · -- Subcase 1b: 11 ∈ W, 43 ∉ W
      let S : Finset ℕ := {11}
      have hSW : S ⊆ W := Finset.singleton_subset_iff.mpr h11
      let E' := (W \ S).filter (fun i => ∀ r ∈ W \ S, ¬ r ∣ i + 1)
      let C11 := (W \ S).filter (fun i => 11 ∣ i + 1)
      have hE'_sub : E' ⊆ ({127, 8191} : Finset ℕ) ∪ C11 := by
        intro i hi
        have hiWS := (Finset.mem_filter.mp hi).1
        have hiW := (Finset.mem_sdiff.mp hiWS).1
        have hiNotS := (Finset.mem_sdiff.mp hiWS).2
        have hnoWS := (Finset.mem_filter.mp hi).2
        by_cases h11i : 11 ∣ i + 1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiWS, h11i⟩)
        · have hleaf : i ∈ EW := by
            refine Finset.mem_filter.mpr ⟨hiW, fun r hr hd => ?_⟩
            by_cases hrS : r ∈ S
            · simp only [S, Finset.mem_singleton] at hrS
              rw [hrS] at hd
              exact h11i hd
            · exact hnoWS r (Finset.mem_sdiff.mpr ⟨hr, hrS⟩) hd
          have hne11 : i ≠ 11 := fun h => hiNotS (by simp [S, h])
          have hmem := hEW_pure i hleaf (hno3 i hiW hne11)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (h31_not hiW).elim
          · exact Finset.mem_union_left _ (by decide)
          · exact Finset.mem_union_left _ (by decide)
      have hC11_ge : ∀ c ∈ C11, 175 ≤ c := by
        intro c hc
        have hcWS := (Finset.mem_filter.mp hc).1
        have hcW := (Finset.mem_sdiff.mp hcWS).1
        have hcne11 : c ≠ 11 := fun h => (Finset.mem_sdiff.mp hcWS).2 (by simp [S, h])
        obtain ⟨t, ht, h2t, h3t, h5t, h7t⟩ :=
          child_factor_props hW hclosed h11 hcW (Finset.mem_filter.mp hc).2 (hno3 c hcW hcne11)
        by_contra hlt
        have ht16 : t < 16 := by omega
        have hcp := (hW c hcW).1
        interval_cases t
        · omega
        · omega
        · have hc21 : c = 21 := by omega
          rw [hc21] at hcp
          exact notPrimeOfDvd (n := 21) (d := 3) (by decide) (by decide) (by decide) hcp
        · omega
        · have hc43 : c = 43 := by omega
          exact h43 (hc43 ▸ hcW)
        · omega
        · omega
        · omega
        · have hc87 : c = 87 := by omega
          rw [hc87] at hcp
          exact notPrimeOfDvd (n := 87) (d := 3) (by decide) (by decide) (by decide) hcp
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      have hsumE' : ∑ r ∈ E', pot r ≤ pot 127 + pot 8191 + pot 175 := by
        have h1 := sum_pot_subset_le hE'_sub (by
          intro r hr
          rcases Finset.mem_union.mp hr with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
          · have := hC11_ge r h; omega)
        have h2 := sum_pot_union_le
          (A := ({127, 8191} : Finset ℕ)) (B := C11)
          (fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega)
          (fun r hr => by have := hC11_ge r hr; omega)
        have h3 : ∑ r ∈ C11, pot r ≤ pot 175 :=
          sum_pot_le_of_card_one (by decide)
            (card_filter_dvd_le_one huniq h11 Finset.sdiff_subset) hC11_ge
        rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h2
        linarith
      have hcharge : ∑ r ∈ W \ S, (1 : ℚ) / ((r : ℚ) + 1) ≤ pot 127 + pot 8191 + pot 175 := by
        refine (charge_sdiff hW huniq (Finset.filter_subset _ _) ?_).trans hsumE'
        intro i hi
        refine Classical.byContradiction fun h => (Finset.mem_sdiff.mp hi).2 ?_
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, fun r hr hd => h ⟨r, hr, hd⟩⟩
      have hprod := prod_ge_of_sdiff_sum hSW hcharge
      have hSval : (∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)) = (11 : ℚ) / 12 := by
        simp [S]; norm_num
      rw [hSval] at hprod
      have hnum : (625 : ℚ) / 703 ≤
          (11 : ℚ) / 12 * (1 - (pot 127 + pot 8191 + pot 175)) := by
        unfold pot; norm_num
      linarith
  · -- Case 2: 11 ∉ W
    let E3 := EW.filter (fun r => 3 ∣ r + 1)
    have hE3_card : E3.card ≤ 1 := calc
      E3.card = ∑ _r ∈ E3, (1 : ℕ) := by simp
      _ ≤ ∑ r ∈ E3, (r + 1).factorization 3 := by
        apply Finset.sum_le_sum
        intro r hr
        exact oneOcc Nat.prime_three (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ W, (r + 1).factorization 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hEW_sub)
          (fun _ _ _ => Nat.zero_le _)
      _ ≤ 1 := hv3
    by_cases h31 : 31 ∈ W
    · by_cases h47 : 47 ∈ W
      · -- Subcase 2a: 11 ∉ W, 31 ∈ W, 47 ∈ W
        have hno3 : ∀ r ∈ W, r ≠ 47 → ¬ 3 ∣ r + 1 :=
          fun r hr hne => no_other_dvd3 hv3 h47 hr hne (by decide)
        let S : Finset ℕ := {31, 47}
        have hSW : S ⊆ W := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        let E' := (W \ S).filter (fun i => ∀ r ∈ W \ S, ¬ r ∣ i + 1)
        let C31 := (W \ S).filter (fun i => 31 ∣ i + 1)
        let C47 := (W \ S).filter (fun i => 47 ∣ i + 1)
        have hE'_sub : E' ⊆ ({127, 8191} : Finset ℕ) ∪ (C31 ∪ C47) := by
          intro i hi
          have hiWS := (Finset.mem_filter.mp hi).1
          have hiW := (Finset.mem_sdiff.mp hiWS).1
          have hiNotS := (Finset.mem_sdiff.mp hiWS).2
          have hnoWS := (Finset.mem_filter.mp hi).2
          by_cases h31i : 31 ∣ i + 1
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiWS, h31i⟩))
          · by_cases h47i : 47 ∣ i + 1
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiWS, h47i⟩))
            · have hleaf : i ∈ EW := by
                refine Finset.mem_filter.mpr ⟨hiW, fun r hr hd => ?_⟩
                by_cases hrS : r ∈ S
                · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
                  rcases hrS with rfl | rfl
                  · exact h31i hd
                  · exact h47i hd
                · exact hnoWS r (Finset.mem_sdiff.mpr ⟨hr, hrS⟩) hd
              have hne47 : i ≠ 47 := fun h => hiNotS (by simp [S, h])
              have hmem := hEW_pure i hleaf (hno3 i hiW hne47)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl
              · exact (hiNotS (by simp [S])).elim
              · exact Finset.mem_union_left _ (by decide)
              · exact Finset.mem_union_left _ (by decide)
        have hC31_ge : ∀ c ∈ C31, 61 ≤ c := by
          intro c hc
          have hcW := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
          have hgrow := FermatLeaf.edgeGrowth (hW 31 h31).1 (hW c hcW).1 (by decide)
            (by have := (hW c hcW).2; omega) (Finset.mem_filter.mp hc).2
          have hcast : (61 : ℚ) ≤ (c : ℚ) := by norm_num at hgrow; linarith
          exact_mod_cast hcast
        have hC47_ge : ∀ c ∈ C47, 375 ≤ c := by
          intro c hc
          have hcWS := (Finset.mem_filter.mp hc).1
          have hcW := (Finset.mem_sdiff.mp hcWS).1
          have hcne47 : c ≠ 47 := fun h => (Finset.mem_sdiff.mp hcWS).2 (by simp [S, h])
          obtain ⟨t, ht, h2t, h3t, _, _⟩ :=
            child_factor_props hW hclosed h47 hcW (Finset.mem_filter.mp hc).2 (hno3 c hcW hcne47)
          by_contra hlt
          have ht8 : t < 8 := by omega
          have hcp := (hW c hcW).1
          interval_cases t
          · omega
          · omega
          · have hc93 : c = 93 := by omega
            rw [hc93] at hcp
            exact notPrimeOfDvd (n := 93) (d := 3) (by decide) (by decide) (by decide) hcp
          · omega
          · have hc187 : c = 187 := by omega
            rw [hc187] at hcp
            exact notPrimeOfDvd (n := 187) (d := 11) (by decide) (by decide) (by decide) hcp
          · omega
          · omega
          · omega
        have hsumE' : ∑ r ∈ E', pot r ≤ pot 127 + pot 8191 + pot 61 + pot 375 := by
          have h1 := sum_pot_subset_le hE'_sub (by
            intro r hr
            rcases Finset.mem_union.mp hr with h | h
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
            · rcases Finset.mem_union.mp h with h | h
              · have := hC31_ge r h; omega
              · have := hC47_ge r h; omega)
          have h2 := sum_pot_union_le
            (A := ({127, 8191} : Finset ℕ)) (B := C31 ∪ C47)
            (fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega)
            (fun r hr => by
              rcases Finset.mem_union.mp hr with h | h
              · have := hC31_ge r h; omega
              · have := hC47_ge r h; omega)
          have h2' := sum_pot_union_le (A := C31) (B := C47)
            (fun r hr => by have := hC31_ge r hr; omega)
            (fun r hr => by have := hC47_ge r hr; omega)
          have h3 : ∑ r ∈ C31, pot r ≤ pot 61 :=
            sum_pot_le_of_card_one (by decide)
              (card_filter_dvd_le_one huniq h31 Finset.sdiff_subset) hC31_ge
          have h4 : ∑ r ∈ C47, pot r ≤ pot 375 :=
            sum_pot_le_of_card_one (by decide)
              (card_filter_dvd_le_one huniq h47 Finset.sdiff_subset) hC47_ge
          rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h2
          linarith
        have hcharge : ∑ r ∈ W \ S, (1 : ℚ) / ((r : ℚ) + 1) ≤
            pot 127 + pot 8191 + pot 61 + pot 375 := by
          refine (charge_sdiff hW huniq (Finset.filter_subset _ _) ?_).trans hsumE'
          intro i hi
          refine Classical.byContradiction fun h => (Finset.mem_sdiff.mp hi).2 ?_
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, fun r hr hd => h ⟨r, hr, hd⟩⟩
        have hprod := prod_ge_of_sdiff_sum hSW hcharge
        have hSval : (∏ r ∈ S, (r : ℚ) / ((r : ℚ) + 1)) = (31 : ℚ) / 32 * (47 / 48) := by
          simp [S]; norm_num
        rw [hSval] at hprod
        have hnum : (625 : ℚ) / 703 ≤
            (31 : ℚ) / 32 * (47 / 48) * (1 - (pot 127 + pot 8191 + pot 61 + pot 375)) := by
          unfold pot; norm_num
        linarith
      · -- Subcase 2b: 11 ∉ W, 31 ∈ W, 47 ∉ W
        have hEW_cover : EW ⊆ ({31, 127, 8191} : Finset ℕ) ∪ E3 := by
          intro r hr
          by_cases h3 : 3 ∣ r + 1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h3⟩)
          · exact Finset.mem_union_left _ (hEW_pure r hr h3)
        have hE3_ge : ∀ r ∈ E3, 191 ≤ r := by
          intro r hr
          have hrEW := (Finset.mem_filter.mp hr).1
          have hrW := hEW_sub hrEW
          have hfull := hWfull r hrW
          have hne11 : r ≠ 11 := fun h => h11 (h ▸ hrW)
          have hne23 : r ≠ 23 := fun h => hfull.2.2.2 (by simp [h])
          have hne47 : r ≠ 47 := fun h => h47 (h ▸ hrW)
          exact leaf_v3_ge_191 hfull.1 hfull.2.1 hne11 hne23 hne47
            (leaf_3_pow2 hclosed hv3 hrW (Finset.mem_filter.mp hrEW).2 (Finset.mem_filter.mp hr).2)
        have hsumEW : ∑ r ∈ EW, pot r ≤ pot 31 + pot 127 + pot 8191 + pot 191 := by
          have h1 := sum_pot_subset_le hEW_cover (by
            intro r hr
            rcases Finset.mem_union.mp hr with h | h
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
            · have := hE3_ge r h; omega)
          have h2 := sum_pot_union_le (A := ({31, 127, 8191} : Finset ℕ)) (B := E3)
            (fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega)
            (fun r hr => by have := hE3_ge r hr; omega)
          have h3 : ∑ r ∈ E3, pot r ≤ pot 191 :=
            sum_pot_le_of_card_one (by decide) hE3_card hE3_ge
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton] at h2
          linarith
        have hcharge : ∑ r ∈ W, (1 : ℚ) / ((r : ℚ) + 1) ≤
            pot 31 + pot 127 + pot 8191 + pot 191 := by
          have h0 : ∑ r ∈ W \ (∅ : Finset ℕ), (1 : ℚ) / ((r : ℚ) + 1) ≤ ∑ r ∈ EW, pot r := by
            refine charge_sdiff hW huniq (by simpa using hEW_sub) ?_
            intro i hi
            have hi' : i ∈ W \ EW := by simpa using hi
            refine Classical.byContradiction fun h => (Finset.mem_sdiff.mp hi').2 ?_
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi').1,
              fun r hr hd => h ⟨r, by simpa using hr, hd⟩⟩
          simpa using h0.trans hsumEW
        have hloss := FermatBalance.lossSum W
        have hnum : (625 : ℚ) / 703 ≤ 1 - (pot 31 + pot 127 + pot 8191 + pot 191) := by
          unfold pot; norm_num
        linarith
    · -- Subcase 2c: 11 ∉ W, 31 ∉ W
      have hEW_cover : EW ⊆ ({127, 8191} : Finset ℕ) ∪ E3 := by
        intro r hr
        by_cases h3 : 3 ∣ r + 1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h3⟩)
        · have hmem := hEW_pure r hr h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact (h31 (hEW_sub hr)).elim
          · exact Finset.mem_union_left _ (by decide)
          · exact Finset.mem_union_left _ (by decide)
      have hE3_ge : ∀ r ∈ E3, 47 ≤ r := by
        intro r hr
        have hrEW := (Finset.mem_filter.mp hr).1
        have hrW := hEW_sub hrEW
        have hfull := hWfull r hrW
        have hne11 : r ≠ 11 := fun h => h11 (h ▸ hrW)
        have hne23 : r ≠ 23 := fun h => hfull.2.2.2 (by simp [h])
        exact leaf_v3_ge_47 hfull.1 hfull.2.1 hne11 hne23
          (leaf_3_pow2 hclosed hv3 hrW (Finset.mem_filter.mp hrEW).2 (Finset.mem_filter.mp hr).2)
      have hsumEW : ∑ r ∈ EW, pot r ≤ pot 127 + pot 8191 + pot 47 := by
        have h1 := sum_pot_subset_le hEW_cover (by
          intro r hr
          rcases Finset.mem_union.mp hr with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
          · have := hE3_ge r h; omega)
        have h2 := sum_pot_union_le (A := ({127, 8191} : Finset ℕ)) (B := E3)
          (fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega)
          (fun r hr => by have := hE3_ge r hr; omega)
        have h3 : ∑ r ∈ E3, pot r ≤ pot 47 :=
          sum_pot_le_of_card_one (by decide) hE3_card hE3_ge
        rw [Finset.sum_insert (by decide), Finset.sum_singleton] at h2
        linarith
      have hcharge : ∑ r ∈ W, (1 : ℚ) / ((r : ℚ) + 1) ≤
          pot 127 + pot 8191 + pot 47 := by
        have h0 : ∑ r ∈ W \ (∅ : Finset ℕ), (1 : ℚ) / ((r : ℚ) + 1) ≤ ∑ r ∈ EW, pot r := by
          refine charge_sdiff hW huniq (by simpa using hEW_sub) ?_
          intro i hi
          have hi' : i ∈ W \ EW := by simpa using hi
          refine Classical.byContradiction fun h => (Finset.mem_sdiff.mp hi').2 ?_
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi').1,
            fun r hr hd => h ⟨r, by simpa using hr, hd⟩⟩
        simpa using h0.trans hsumEW
      have hloss := FermatBalance.lossSum W
      have hnum : (625 : ℚ) / 703 ≤ 1 - (pot 127 + pot 8191 + pot 47) := by
        unfold pot; norm_num
      linarith
