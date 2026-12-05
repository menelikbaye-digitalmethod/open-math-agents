import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1

/-!
The sixth cyclotomic factor of the repeated 19-supplier either contains a
third repeated prime or gives a squarefree unitary divisor supported only by
this supplier. The balance and abundancy lemmas come from @cbastean's parent
reduction (#48057), drawing on @adammcarter and @Dugongue. The six-prime
abundancy estimate also appears in @adammcarter's 223-family reduction (#6451).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 (prod_eq_two_mul_up)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.RepeatedSourceCore
  (adm_ge_2100 core_setup abund_gap)

/-- The cube and its sixth cyclotomic factor occur in the supplier's contribution. -/
private theorem cube_factor {z e : ℕ} (he : Odd e) (he3 : 3 ∣ e) :
    z * (z - 1) + 1 ∣ 1 + z ^ e := by
  obtain ⟨k, hk⟩ := he3
  have hkodd : Odd k := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp he; omega)
  have hcube : z ^ 3 + 1 ∣ 1 + z ^ e := by
    rw [hk, pow_mul, add_comm 1]
    simpa only [one_pow] using hkodd.nat_add_dvd_pow_add_pow (z ^ 3) 1
  apply dvd_trans _ hcube
  refine ⟨z + 1, ?_⟩
  cases z with
  | zero => decide
  | succ y => simp only [Nat.succ_sub_one]; ring

private theorem nineteen_factor {z : ℕ} (hz : z % 19 = 8 ∨ z % 19 = 12) :
    19 ∣ z * (z - 1) + 1 := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, Nat.mul_mod]
  rcases hz with h | h
  · have h' : (z - 1) % 19 = 7 := by omega
    rw [h, h']
  · have h' : (z - 1) % 19 = 11 := by omega
    rw [h, h']

/-- Each prime of the sixth cyclotomic factor has exact order six for the base. -/
private theorem sixth_order {p z : ℕ} (hp : p.Prime) (hz3 : z % 3 = 1)
    (hdiv : p ∣ z * (z - 1) + 1) :
    orderOf (z : ZMod p) = 6 ∧ p % 6 = 1 ∧ p ≠ z := by
  have hzpos : 1 ≤ z := by omega
  have h2 : ¬ 2 ∣ z * (z - 1) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · simp [h]
    · have h' : (z - 1) % 2 = 0 := by omega
      simp [h']
  have h3 : ¬ 3 ∣ z * (z - 1) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h' : (z - 1) % 3 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, h']; simp
  have hp2 : p ≠ 2 := fun h => h2 (h ▸ hdiv)
  have hp3 : p ≠ 3 := fun h => h3 (h ▸ hdiv)
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have three : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  have eqn := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast [Nat.cast_sub hzpos] at eqn
  have hpoly : (z : ZMod p) ^ 2 - z + 1 = 0 := by linear_combination eqn
  have hcube : (z : ZMod p) ^ 3 = -1 := by linear_combination (z + 1) * hpoly
  have hneq : (z : ZMod p) ≠ 0 := by intro h; simp [h] at hpoly
  have hsix : (z : ZMod p) ^ 6 = 1 := by calc
    _ = ((z : ZMod p) ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hcube]; ring
  have hx : orderOf (z : ZMod p) = 6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) hsix
    intro d hd hd6
    rcases hd.dvd_mul.mp (show d ∣ 2 * 3 from hd6) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h
      subst d
      change (z : ZMod p) ^ 3 ≠ 1
      intro eq
      exact two (by linear_combination hcube - eq)
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp h
      subst d
      change (z : ZMod p) ^ 2 ≠ 1
      intro eq
      have heq : (z : ZMod p) = 2 := by linear_combination eq - hpoly
      rw [heq] at eq
      exact three (by linear_combination eq)
  have horder := ZMod.orderOf_dvd_card_sub_one hneq
  rw [hx] at horder
  have hp1 := hp.one_lt
  refine ⟨hx, by omega, ?_⟩
  rintro rfl
  exact hneq (ZMod.natCast_self p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The six known simple factors leave an abundancy gap for every further simple prime. -/
private theorem simple_gap {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hl : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (hqS : q ∉ S) (hq6 : q % 6 = 1) (hq7 : q ≠ 7) (hq19 : q ≠ 19)
    (hq31 : q ≠ 31) (hq223 : q ≠ 223) : 487 ≤ q := by
  obtain ⟨hNS, hbig, K, K', P, hP, hK, hKK, E, hmem⟩ := core_setup hn hS hl hprod h2
  let A : Finset ℕ := {3, 5, 7, 19, 31, 223}
  have hA : A ⊆ P := by
    intro p hp
    have hpn : p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p < 2100 := by
      simp only [A, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by decide, by assumption, by norm_num⟩
    exact (hmem p).mpr ⟨hpn.1, hpn.2.1, hpn.2.2.1, fun h => (hbig p h).not_gt hpn.2.2.2⟩
  have qne3 : q ≠ 3 := by rintro rfl; norm_num at hq6
  have qne5 : q ≠ 5 := by rintro rfl; norm_num at hq6
  have hqA : q ∉ A := by simp [A, qne3, qne5, hq7, hq19, hq31, hq223]
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq6
  have hqP := (hmem q).mpr ⟨hq, hq2, hqn, hqS⟩
  have h := abund_gap hP hNS hK hKK E hA hqP hqA
  have hp1 : ∏ p ∈ A, (p + 1) = 27525120 := by decide +kernel
  have hp0 : ∏ p ∈ A, p = 13791435 := by decide +kernel
  rw [hp1, hp0] at h
  have e : q ≠ 481 := by rintro rfl; exact (by norm_num : ¬ Nat.Prime 481) hq
  clear * - h e hq6
  omega

/-- For a factor whose primes occur once in `n`, both the complementary part of `n`
and the entire product of the other unitary-sum factors are coprime to it. -/
private theorem isolated_factor {n z C : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hz : z ∈ n.primeFactors)
    (hC : C ∣ 1 + z ^ n.factorization z) (hodd : C.Coprime 2)
    (hSfar : ∀ p ∈ S, ¬ p ∣ C) :
    C ∣ n ∧ Squarefree C ∧ C.Coprime (n / C) ∧
      C.Coprime (∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p)) := by
  have eq := (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hz).trans
    (prod_eq_two_mul_up hn)
  have hnC := hodd.dvd_of_dvd_mul_left (hC.trans ((dvd_mul_right _ _).trans eq.dvd))
  have hsimple (p : ℕ) (hp : p.Prime) (hd : p ∣ C) : ¬ p ^ 2 ∣ n := by
    intro h2
    have hco := hodd.coprime_dvd_left hd
    have hp2 : p ≠ 2 := fun h => (hp.coprime_iff_not_dvd.mp hco) (h ▸ dvd_rfl)
    exact hSfar p ((hS p).mpr ⟨hp, hp2, h2⟩) hd
  refine ⟨hnC, Nat.squarefree_iff_prime_squarefree.mpr ?_, Nat.coprime_of_dvd ?_,
    Nat.coprime_of_dvd ?_⟩
  · intro p hp hsq
    exact hsimple p hp ((dvd_mul_right p p).trans hsq) (by simpa [pow_two] using hsq.trans hnC)
  · intro p hp hc hr
    apply hsimple p hp hc
    rw [pow_two, ← Nat.mul_div_cancel' hnC]
    exact mul_dvd_mul hc hr
  · intro p hp hc hr
    apply hsimple p hp hc
    have hco := hodd.coprime_dvd_left hc
    apply (hco.pow_left 2).dvd_of_dvd_mul_left
    rw [← eq, pow_two]
    exact mul_dvd_mul (hc.trans hC) hr

/-- A third repeated prime divides the sixth cyclotomic cofactor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1 + u ^ n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1 + z ^ n.factorization z → ¬ 19 ^ 2 ∣ 1 + z ^ n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (z % 19 = 8 ∨ z % 19 = 12) → 3 ∣ n.factorization z →
    ∀ q ∈ S, q ≠ z → q ∣ (z * (z - 1) + 1) / 19 → orderOf (z : ZMod q) = 6 →
    q % 6 = 1 → 3 ≤ S.card → padicValNat 2 n ≤ A

/-- The sixth cyclotomic factor is squarefree and isolated from every other supplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1 + u ^ n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1 + z ^ n.factorization z → ¬ 19 ^ 2 ∣ 1 + z ^ n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (z % 19 = 8 ∨ z % 19 = 12) → 3 ∣ n.factorization z →
    ∀ m : ℕ, 19 * m = z * (z - 1) + 1 → ¬ 19 ∣ m → 19 * m ∣ n →
    Squarefree (19 * m) → (19 * m).Coprime (n / (19 * m)) →
    (19 * m).Coprime (∏ p ∈ n.primeFactors.erase z, (1 + p ^ n.factorization p)) →
    (∀ q ∈ m.primeFactors, orderOf (z : ZMod q) = 6 ∧ q % 6 = 1) →
    (∃ q ∈ m.primeFactors, 487 ≤ q) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest h31 h223 n433 n607 no7
    z hz hs19 hs361 hz3 he he19 hseed hz19 he3
  obtain ⟨m, hm⟩ := nineteen_factor hz19
  have hd : 19 * m ∣ 1 + z ^ n.factorization z := hm ▸ cube_factor he he3
  have h19m : ¬ 19 ∣ m := by
    intro h
    exact hs361 ((show 19 ^ 2 ∣ 19 * m by simpa [pow_two] using Nat.mul_dvd_mul_left 19 h).trans hd)
  have orders (p : ℕ) (hp : p.Prime) (h : p ∣ 19 * m) := sixth_order hp hz3 (hm.symm ▸ h)
  have hodd : (19 * m).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    have := (orders 2 Nat.prime_two h).2.1
    omega)).symm
  have hzdata := (hS z).mp hz
  have hzn := (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzdata.2.2
  have hzmem := Nat.mem_primeFactors.mpr ⟨hzdata.1, hzn, hn.2.ne'⟩
  have hbig := adm_ge_2100 (fun p hp => ⟨((hS p).mp hp).1, hl p hp⟩) hprod
  by_cases hrep : ∃ q ∈ S, q ∣ 19 * m
  · obtain ⟨q, hq, hqd⟩ := hrep
    have hqp := ((hS q).mp hq).1
    obtain ⟨ho, hq6, hqz⟩ := orders q hqp hqd
    have hqm : q ∣ m := (hqp.dvd_mul.mp hqd).resolve_left (fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 19)).mp h
      have := hbig q hq
      omega)
    have hcard : 3 ≤ S.card := by
      obtain ⟨r, hr, hrz, hr3, _, _⟩ := hseed
      have hqr : q ≠ r := by omega
      have sub : ({q, r, z} : Finset ℕ) ⊆ S := by
        simpa [insert_subset_iff, singleton_subset_iff] using And.intro hq ⟨hr, hz⟩
      simpa [hqr, hqz, hrz] using Finset.card_le_card sub
    have hcofactor : q ∣ (z * (z - 1) + 1) / 19 := by simpa [hm] using hqm
    exact (hA n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest h31 h223 n433 n607 no7
      z hz hs19 hs361 hz3 he he19 hseed hz19 he3 q hq hqz hcofactor ho hq6 hcard).trans (le_max_left A B)
  · have hfar : ∀ p ∈ S, ¬ p ∣ 19 * m := fun p hp h => hrep ⟨p, hp, h⟩
    obtain ⟨hdn, hsq, hcop, hrestcop⟩ := isolated_factor hn hS hzmem hd hodd hfar
    have hmC : m ∣ 19 * m := dvd_mul_left _ _
    have hsqm := hsq.squarefree_of_dvd hmC
    have horders (q : ℕ) (hq : q ∈ m.primeFactors) : orderOf (z : ZMod q) = 6 ∧ q % 6 = 1 := by
      obtain ⟨ho, hr, _⟩ := orders q (Nat.prime_of_mem_primeFactors hq) ((Nat.dvd_of_mem_primeFactors hq).trans hmC)
      exact ⟨ho, hr⟩
    have hlarge : ∃ q ∈ m.primeFactors, 487 ≤ q := by
      by_contra! hsmall
      have hsub : m.primeFactors ⊆ ({31, 223} : Finset ℕ) := by
        intro p hp
        by_contra hex
        simp only [mem_insert, mem_singleton, not_or] at hex
        have hpm := Nat.dvd_of_mem_primeFactors hp
        have hpC := hpm.trans hmC
        have hp7 : p ≠ 7 := fun h => no7 z hz (h ▸ hpC.trans hd)
        have hp19 : p ≠ 19 := fun h => h19m (h ▸ hpm)
        exact (hsmall p hp).not_ge (simple_gap hn hS hl hprod
          (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) h3 h5 h7 h19 h31 h223
          (Nat.prime_of_mem_primeFactors hp) (hpC.trans hdn) (fun hs => hfar p hs hpC)
          (horders p hp).2 hp7 hp19 hex.1 hex.2)
      have hmd : m ∣ 31 * 223 := by
        have h := Finset.prod_dvd_prod_of_subset m.primeFactors ({31, 223} : Finset ℕ) (fun p => p) hsub
        simpa [Nat.prod_primeFactors_of_squarefree hsqm] using h
      have hmle := Nat.le_of_dvd (by decide : 0 < 31 * 223) hmd
      have hzbig := hbig z hz
      have hlow := Nat.mul_le_mul hzbig (by omega : 2099 ≤ z - 1)
      omega
    exact (hB n hn hns S hS hl hprod ha h16 h3 h5 h7 h19 n13 hrest h31 h223 n433 n607 no7
      z hz hs19 hs361 hz3 he he19 hseed hz19 he3 m hm.symm h19m hdn hsq hcop hrestcop horders hlarge).trans
        (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
