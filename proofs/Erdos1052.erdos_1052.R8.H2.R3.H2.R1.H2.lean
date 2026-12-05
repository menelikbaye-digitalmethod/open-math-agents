import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R3_H2_R1
import Mathlib

/-! Full-power routing, path telescoping, and a finite exponent census for disjoint shifts. -/


namespace HarvestUnitaryProduct

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

end HarvestUnitaryProduct

namespace Erdos1052DisjointShifts


-- Routing, path partition, local certificates, and the small census reuse the A6 Lean work.


/-- Each odd prime has one supplier and its entire valuation there. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    2 ∈ n.primeFactors ∧
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) ∧
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r)

open HarvestUnitaryProduct

theorem solution_H1 : H1 := by
  intro n hn
  dsimp only
  intro huniq
  let P := n.primeFactors
  let V := fun p : ℕ => p ^ n.factorization p
  let F := fun p => 1 + V p
  have hn0 := hn.2.ne'
  have hbal : ∏ p ∈ P, F p = 2 * n :=
    (sum_udiv_eq_prod hn0).symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hself : ∏ p ∈ P, V p = n := prod_primeFactors_pow_self hn0
  have htwo : 2 ∈ P := by
    by_contra habs
    have hnd : ¬ 2 ∣ n := fun h => habs (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn0⟩)
    have hpow : 2 ^ P.card ∣ ∏ p ∈ P, F p := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (fun he => habs (he ▸ hp))
      change 2 ∣ 1 + V p
      rw [← even_iff_two_dvd, add_comm]
      exact (hodd.pow : Odd (V p)).add_one
    rw [hbal] at hpow
    have hcard := (Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn0)).mp hpow
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd] at hcard
    by_cases hempty : P = ∅
    · rw [hempty, Finset.prod_empty] at hbal
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp
        (show P.card = 1 by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty); omega)
      rw [hp, Finset.prod_singleton] at hbal hself
      change 1 + V p = 2 * n at hbal
      have h1 : n = 1 := by omega
      have hpMem : p ∈ P := by simp [hp]
      change p ∈ n.primeFactors at hpMem
      simp [h1] at hpMem
  have hval : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ F q →
      n.factorization r = (F q).factorization r := by
    intro q hq r hr hr2 hrd
    have hdn : r ∣ n := by
      have htot := hrd.trans (Finset.dvd_prod_of_mem F hq)
      rw [hbal] at htot
      exact ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left htot
    have hrMem : r ∈ P.erase 2 := Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hdn, hn0⟩⟩
    have hrest : ¬ r ∣ ∏ t ∈ P.erase q, F t := by
      intro hd
      obtain ⟨t, ht, htr⟩ := (hr.prime.dvd_finsetProd_iff F).mp hd
      obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
      exact hne (huniq r hrMem t ht q hq htr hrd)
    have heq := (Finset.mul_prod_erase P F hq).trans hbal
    have hout : (F q * ∏ t ∈ P.erase q, F t).factorization r = (2 * n).factorization r :=
      congrArg (fun m : ℕ => m.factorization r) heq
    have hf : F q ≠ 0 := by dsimp [F]; omega
    have hg : (∏ t ∈ P.erase q, F t) ≠ 0 := ne_of_gt (Finset.prod_pos fun t _ => by dsimp [F]; omega)
    have htwozero : (2 : ℕ).factorization r = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    rw [Nat.factorization_mul hf hg, Nat.factorization_mul (by decide) hn0,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrest, htwozero,
      add_zero, zero_add] at hout
    exact hout.symm
  refine ⟨htwo, ?_, hval⟩
  intro r hr
  obtain ⟨hr2, hrMem⟩ := Finset.mem_erase.mp hr
  have hpr := Nat.prime_of_mem_primeFactors hrMem
  have hd : r ∣ ∏ p ∈ P, F p := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrMem) 2
  obtain ⟨q, hq, hrd⟩ := (hpr.prime.dvd_finsetProd_iff F).mp hd
  refine ⟨q, hq, (hpr.pow_dvd_iff_le_factorization (by dsimp [F]; omega)).mpr ?_⟩
  exact (hval q hq r hpr hr2 hrd).le

/-- Allocate each component to its least descendant leaf. Each block is a path
and every subset of a block above a given threshold obeys the telescoping cap. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, n ≠ 0 → 2 ∈ n.primeFactors →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) →
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    let C := (n.primeFactors.erase 2).image V
    let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
    ∃ leaf : ℕ → ℕ,
      let block := fun y => C.filter (fun x => leaf x = y)
      (∀ x ∈ C, leaf x ∈ L ∧ leaf x ≤ x) ∧
      (∀ y ∈ L, leaf y = y ∧ ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1) ∧
      (∀ x ∈ C, ∀ z ∈ C, z ∣ 1 + x → leaf x ≤ leaf z) ∧
      (∀ y ∈ L, ∀ x ∈ block y, x ≠ y → ∃! z, z ∈ block y ∧ z ∣ 1 + x) ∧
      (∀ y ∈ L, ∀ S ⊆ block y, ∀ A : ℕ, 1 < A → (∀ x ∈ S, A ≤ x) →
        (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1))

open Relation

private theorem odd_edge_growth {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hx1 : 1 < x) (hd : x ∣ 1 + y) : 2 * x - 1 ≤ y := by
  obtain ⟨k, hk⟩ := hd
  have hxmod := Nat.odd_iff.mp hx
  have hymod := Nat.odd_iff.mp hy
  have hkmod : k % 2 = 0 := by
    have h := congrArg (· % 2) hk
    rw [Nat.add_mod, Nat.mul_mod, hxmod, hymod] at h
    simpa using h.symm
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk2 : 2 ≤ k := by omega
  have hlarge := Nat.mul_le_mul_left x hk2
  omega

private theorem leaf_is_mersenne {p e k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (heq : p ^ e + 1 = 2 ^ k) : ∃ j : ℕ, j.Prime ∧ p ^ e = 2 ^ j - 1 := by
  have hpodd := hp.odd_of_ne_two hp2
  have hle : p ≤ p ^ e := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  have hk : 2 ≤ k := by
    by_contra! hk'
    interval_cases k <;> norm_num at heq <;> have := hp.two_le <;> omega
  have heodd : Odd e := by
    by_contra hn
    have heven : Even e := Nat.not_odd_iff_even.mp hn
    obtain ⟨t, ht⟩ := heven
    have hsq : 1 ≡ p ^ 2 [MOD 8] := (Nat.modEq_iff_dvd' (by have : 0 < p ^ 2 := pow_pos hp.pos _; omega)).mpr
      (Nat.eight_dvd_sq_sub_one_of_odd hpodd)
    have hmod := (hsq.pow t).add_right 1
    rw [one_pow, ← pow_mul, two_mul, ← ht] at hmod
    have hmod4 := hmod.of_dvd (by decide : 4 ∣ 8)
    rw [heq] at hmod4
    have hdiv : 4 ∣ 2 ^ k := by
      change (2 : ℕ) ^ 2 ∣ 2 ^ k
      exact pow_dvd_pow 2 hk
    have hzero := Nat.modEq_zero_iff_dvd.mpr hdiv
    have hbad := hmod4.trans hzero
    exact (show ¬ ((2 : ℕ) ≡ 0 [MOD 4]) by decide) hbad
  have he1 : e = 1 := by
    by_contra hn
    have hegt : 1 < e := by omega
    have hlt : p < p ^ e := by
      simpa using Nat.pow_lt_pow_right hp.one_lt hegt
    have hd : p + 1 ∣ 2 ^ k := by
      rw [← heq]
      simpa using (heodd.nat_add_dvd_pow_add_pow (x := p) (y := 1))
    obtain ⟨j, hj, hjpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hjlt : j < k := by
      have hm : 2 ^ j < 2 ^ k := by omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hm
    have hsq : 1 ≡ p ^ 2 [MOD 2 * (p + 1)] := by
      apply (Nat.modEq_iff_dvd' (by have : 0 < p ^ 2 := pow_pos hp.pos _; omega)).mpr
      obtain ⟨u, hu⟩ := hpodd
      refine ⟨u, Nat.sub_eq_of_eq_add ?_⟩
      rw [hu]
      ring
    obtain ⟨t, ht⟩ := heodd
    have hmod := ((hsq.pow t).mul_right p).add_right 1
    rw [one_pow, one_mul, ← pow_mul, ← pow_succ, ← ht, heq] at hmod
    have hmodulus : 2 * (p + 1) = 2 ^ (j + 1) := by rw [hjpow, pow_succ, mul_comm]
    have hzero : 2 ^ k ≡ 0 [MOD 2 * (p + 1)] :=
      Nat.modEq_zero_iff_dvd.mpr (hmodulus.symm ▸ pow_dvd_pow 2 (by omega : j + 1 ≤ k))
    have hd' := Nat.modEq_zero_iff_dvd.mp (hmod.trans hzero)
    rw [hmodulus, hjpow, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))] at hd'
    omega
  have hform : p ^ e = 2 ^ k - 1 := by omega
  have hpM : (mersenne k).Prime := by
    rw [mersenne, ← hform, he1, pow_one]
    exact hp
  exact ⟨k, hpM.of_mersenne, hform⟩

private theorem telescoping_cap (S : Finset ℕ) (A : ℕ) (hA : 1 < A)
    (hmin : ∀ x ∈ S, A ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x - 1 ≤ y) :
    (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1) := by
  induction S using Finset.induction_on_min generalizing A with
  | empty =>
    simp only [Finset.prod_empty]
    have ha : (1 : ℚ) < A := by exact_mod_cast hA
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    linarith
  | insert x S hlt ih =>
    have hxS : x ∉ S := fun hx => (lt_irrefl x) (hlt x hx)
    have hx : A ≤ x := hmin x (Finset.mem_insert_self _ _)
    have hx1 : 1 < x := hA.trans_le hx
    have ht := ih (2 * x - 1) (by omega)
      (fun y hy => hsep x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) (hlt y hy))
      (fun u hu v hv => hsep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
    have haQ : (1 : ℚ) < A := by exact_mod_cast hA
    have hxQ : (1 : ℚ) < x := by exact_mod_cast hx1
    have haxQ : (A : ℚ) ≤ x := by exact_mod_cast hx
    have hxQ0 : (0 : ℚ) < x := by linarith
    have hxden : (0 : ℚ) < (x : ℚ) - 1 := by linarith
    have hsub : (((2 * x - 1 : ℕ) : ℚ)) = 2 * (x : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [Finset.prod_insert hxS]
    calc
      _ ≤ (((x : ℚ) + 1) / x) * (((((2 * x - 1 : ℕ) : ℚ)) + 1) /
          ((((2 * x - 1 : ℕ) : ℚ)) - 1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
        rw [hsub]
        have hd : (2 * (x : ℚ) - 1 - 1) ≠ 0 := by linarith
        field_simp [ne_of_gt hxQ0, ne_of_gt hxden, hd,
          show (x : ℚ) * 2 - 1 - 1 ≠ 0 by linarith]; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hxden (sub_pos.mpr haQ)).mpr
        nlinarith

theorem solution_H2 : H2 := by
  classical
  intro n hn htwo
  dsimp only
  intro hsupply hvaluation huniq
  let V := fun p : ℕ => p ^ n.factorization p
  let C := (n.primeFactors.erase 2).image V
  let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
  let edge := fun x y => x ∈ C ∧ y ∈ C ∧ x ∣ 1 + y
  have component : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hp2, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    exact ⟨hprime, hp2, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hmem)⟩
  have codd : ∀ x ∈ C, Odd x ∧ 1 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hprime, hp2, he⟩ := component p hp
    have hd : p ∣ V p := dvd_pow_self _ he.ne'
    have hle : p ≤ V p := Nat.le_of_dvd (pow_pos hprime.pos _) hd
    exact ⟨(hprime.odd_of_ne_two hp2).pow, hprime.one_lt.trans_le hle⟩
  have grow : ∀ {x y}, edge x y → 2 * x - 1 ≤ y := fun h =>
    odd_edge_growth (codd _ h.1).1 (codd _ h.2.1).1 (codd _ h.1).2 h.2.2
  have strict : ∀ {x y}, edge x y → x < y := by
    intro x y h
    have hs := grow h
    have hx := (codd x h.1).2
    omega
  have unique : Relator.RightUnique edge := by
    intro x y z hxy hxz
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hxy.1
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hxy.2.1
    obtain ⟨t, ht, htv⟩ := Finset.mem_image.mp hxz.2.1
    have hd : p ∣ x := he ▸ dvd_pow_self p (component p hp).2.2.ne'
    have hq' : p ∣ 1 + V q := by rw [hqv]; exact hd.trans hxy.2.2
    have ht' : p ∣ 1 + V t := by rw [htv]; exact hd.trans hxz.2.2
    have hqt := huniq p hp q (Finset.mem_of_mem_erase hq) t (Finset.mem_of_mem_erase ht) hq' ht'
    exact hqv.symm.trans (hqt ▸ htv)
  have reach_le : ∀ {y x}, ReflTransGen edge y x → y ≤ x := by
    intro y x h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (strict hstep).le
  have desc : ∀ x ∈ C, ∃ y ∈ L, ReflTransGen edge y x := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases hb : ∃ z ∈ C, z ∣ 1 + x
      · obtain ⟨z, hz, hd⟩ := hb
        have hzx : edge z x := ⟨hz, hx, hd⟩
        obtain ⟨y, hy, hr⟩ := ih z (strict hzx) hz
        exact ⟨y, hy, hr.tail hzx⟩
      · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hb⟩, ReflTransGen.refl⟩
  let leaf := fun x => if hx : x ∈ C then Nat.find (desc x hx) else 0
  have leaf_spec : ∀ x ∈ C, leaf x ∈ L ∧ ReflTransGen edge (leaf x) x := by
    intro x hx
    have h := Nat.find_spec (desc x hx)
    simpa only [leaf, dif_pos hx] using h
  have leaf_min : ∀ x ∈ C, ∀ y ∈ L, ReflTransGen edge y x → leaf x ≤ y := by
    intro x hx y hy hreach
    simpa only [leaf, dif_pos hx] using (Nat.find_min' (desc x hx) ⟨hy, hreach⟩)
  have leaf_self : ∀ y ∈ L, leaf y = y := by
    intro y hy
    obtain ⟨hyC, hy0⟩ := Finset.mem_filter.mp hy
    rcases (leaf_spec y hyC).2.cases_tail with he | ⟨z, _, hzy⟩
    · exact he.symm
    · exact (hy0 ⟨z, hzy.1, hzy.2.2⟩).elim
  have minimal : ∀ x ∈ C, ∀ z ∈ C, z ∣ 1 + x → leaf x ≤ leaf z := fun x hx z hz hd =>
    leaf_min x hx _ (leaf_spec z hz).1 ((leaf_spec z hz).2.tail ⟨hz, hx, hd⟩)
  have mersenne_leaf : ∀ y ∈ L, ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1 := by
    intro y hy
    obtain ⟨hyC, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp hyC
    rcases (1 + y).eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, hk⟩ | ⟨r, hprime, hd, hodd⟩
    · rw [← hpy, add_comm] at hk
      obtain ⟨hpp, hp2, he⟩ := component p hp
      rw [← hpy]
      exact leaf_is_mersenne hpp hp2 he hk
    · have hr2 : r ≠ 2 := fun he => by rw [he] at hodd; norm_num at hodd
      have hd' : r ∣ 1 + V p := by rwa [hpy]
      have hv := hvaluation p (Finset.mem_of_mem_erase hp) r hprime hr2 hd'
      change n.factorization r = (1 + V p).factorization r at hv
      have hrval := hprime.factorization_pos_of_dvd (by omega : 1 + V p ≠ 0) hd'
      have hrpos : 0 < n.factorization r := hv.symm ▸ hrval
      have hdvd := (hprime.pow_dvd_iff_le_factorization hn).mpr (le_refl (n.factorization r))
      have hrdvd := (dvd_pow_self r hrpos.ne').trans hdvd
      have hrmem : r ∈ n.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hr2, hprime.mem_primeFactors hrdvd hn⟩
      have hrfull : V r ∣ 1 + V p :=
        (hprime.pow_dvd_iff_le_factorization (by omega : 1 + V p ≠ 0)).mpr hv.le
      rw [hpy] at hrfull
      exact (hy0 ⟨V r, Finset.mem_image.mpr ⟨r, hrmem, rfl⟩, hrfull⟩).elim
  refine ⟨leaf, fun x hx => ⟨(leaf_spec x hx).1, reach_le (leaf_spec x hx).2⟩,
    fun y hy => ⟨leaf_self y hy, mersenne_leaf y hy⟩, minimal, ?_, ?_⟩
  · intro y hy x hx hxy
    obtain ⟨hxC, hxleaf⟩ := Finset.mem_filter.mp hx
    rcases (leaf_spec x hxC).2.cases_tail with he | ⟨z, hreach, hzx⟩
    · exact (hxy (he.trans hxleaf)).elim
    · have h1 : y ≤ leaf z := hxleaf ▸ minimal x hxC z hzx.1 hzx.2.2
      have h2 : leaf z ≤ y := leaf_min z hzx.1 y hy (hxleaf ▸ hreach)
      refine ⟨z, ⟨Finset.mem_filter.mpr ⟨hzx.1, h2.antisymm h1⟩, hzx.2.2⟩, ?_⟩
      rintro w ⟨hw, hd⟩
      obtain ⟨hwC, hwleaf⟩ := Finset.mem_filter.mp hw
      have hwx : edge w x := ⟨hwC, hxC, hd⟩
      have hzreach : ReflTransGen edge y z := hxleaf ▸ hreach
      have hwreach : ReflTransGen edge y w := hwleaf ▸ (leaf_spec w hwC).2
      have immediate {u v : ℕ} (hux : edge u x) (hvx : edge v x)
          (hr : ReflTransGen edge u v) : u = v := by
        rcases hr.cases_head with he | ⟨b, hub, hbv⟩
        · exact he
        · have hbx : b = x := unique hub hux
          have hxv : x ≤ v := hbx ▸ reach_le hbv
          exact ((strict hvx).not_ge hxv).elim
      rcases ReflTransGen.total_of_right_unique unique hwreach hzreach with h | h
      · exact immediate hwx hzx h
      · exact (immediate hzx hwx h).symm
  · intro y hy S hS A hA hmin
    apply telescoping_cap S A hA hmin
    intro x hx z hz hxz
    obtain ⟨hxC, hxleaf⟩ := Finset.mem_filter.mp (hS hx)
    obtain ⟨hzC, hzleaf⟩ := Finset.mem_filter.mp (hS hz)
    have hxr : ReflTransGen edge y x := hxleaf ▸ (leaf_spec x hxC).2
    have hzr : ReflTransGen edge y z := hzleaf ▸ (leaf_spec z hzC).2
    rcases ReflTransGen.total_of_right_unique unique hxr hzr with h | h
    · rcases h.cases_head with he | ⟨v, hxv, hvz⟩
      · exact (hxz.ne he).elim
      · exact (grow hxv).trans (reach_le hvz)
    · exact (Nat.not_le_of_lt hxz (reach_le h)).elim

/-- Given the priced leaf paths, the sharp remote-tail cap and four first-parent
cuts force the binary exponent below ten for a balanced product. -/
def H3 : Prop := by
  classical
  exact ∀ n : ℕ, n ≠ 0 → 2 ∈ n.primeFactors →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) →
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    let C := (n.primeFactors.erase 2).image V
    let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
    ∀ leaf : ℕ → ℕ,
      let block := fun y => C.filter (fun x => leaf x = y)
      (∀ x ∈ C, leaf x ∈ L ∧ leaf x ≤ x) →
      (∀ y ∈ L, leaf y = y ∧ ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1) →
      (∀ x ∈ C, ∀ z ∈ C, z ∣ 1 + x → leaf x ≤ leaf z) →
      (∀ y ∈ L, ∀ x ∈ block y, x ≠ y → ∃! z, z ∈ block y ∧ z ∣ 1 + x) →
      (∀ y ∈ L, ∀ S ⊆ block y, ∀ A : ℕ, 1 < A → (∀ x ∈ S, A ≤ x) →
        (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1)) →
      (∏ p ∈ n.primeFactors, (1 + V p)) = 2 * n →
      n.factorization 2 < 10

private theorem exponent_below_pow {b k bound : ℕ} (hb : 1 < b)
    (h : b ^ k < b ^ bound) : k < bound :=
  (Nat.pow_lt_pow_iff_right hb).mp h

private theorem not_prime_pow_of_two {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) : ¬ IsPrimePow m := by
  intro hm
  obtain ⟨r, k, hr, hk, hpow⟩ := (isPrimePow_nat_iff m).mp hm
  have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (hpow.symm ▸ hpm))
  have hqr := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow (hpow.symm ▸ hqm))
  exact hne (hpr.trans hqr.symm)

theorem pure_parent_seven {k : ℕ} (hk : 0 < k) (h : 7 * 2 ^ k - 1 < 223)
    (hp : IsPrimePow (7 * 2 ^ k - 1)) :
    7 * 2 ^ k - 1 = 13 ∨ 7 * 2 ^ k - 1 = 27 := by
  have hb : k < 5 := exponent_below_pow (by decide : 1 < (2 : ℕ)) (by norm_num; omega)
  interval_cases k
  · norm_num
  · norm_num
  · exact (not_prime_pow_of_two (p := 5) (q := 11) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 3) (q := 37) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim

theorem pure_parent_thirteen {k : ℕ} (hk : 0 < k) (h : 13 * 2 ^ k - 1 < 1663)
    (hp : IsPrimePow (13 * 2 ^ k - 1)) :
    13 * 2 ^ k - 1 = 25 ∨ 13 * 2 ^ k - 1 = 103 := by
  have hb : k < 7 := exponent_below_pow (by decide : 1 < (2 : ℕ)) (by norm_num; omega)
  interval_cases k
  · norm_num
  · exact (not_prime_pow_of_two (p := 3) (q := 17) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · norm_num
  · exact (not_prime_pow_of_two (p := 3) (q := 23) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 5) (q := 83) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 3) (q := 277) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim

theorem pure_parent_one_hundred_three {k : ℕ} (hk : 0 < k) (h : 103 * 2 ^ k - 1 < 823)
    (hp : IsPrimePow (103 * 2 ^ k - 1)) : False := by
  have hb : k < 3 := exponent_below_pow (by decide : 1 < (2 : ℕ)) (by norm_num; omega)
  interval_cases k
  · exact (not_prime_pow_of_two (p := 5) (q := 41) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 3) (q := 137) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim

theorem pure_parent_one_hundred_twenty_seven {k : ℕ} (hk : 0 < k)
    (h : 127 * 2 ^ k - 1 < 32511) (hp : IsPrimePow (127 * 2 ^ k - 1)) : False := by
  have hb : k < 8 := exponent_below_pow (by decide : 1 < (2 : ℕ)) (by norm_num; omega)
  interval_cases k
  · exact (not_prime_pow_of_two (p := 11) (q := 23) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 3) (q := 13) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 5) (q := 7) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 3) (q := 677) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 17) (q := 239) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 3) (q := 7) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_pow_of_two (p := 5) (q := 3251) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hp).elim

theorem small_mersenne {y k : ℕ} (hk : k.Prime) (hy : y = mersenne k)
    (hpow : IsPrimePow y) (hsmall : y < 8191) :
    y = 3 ∨ y = 7 ∨ y = 31 ∨ y = 127 := by
  have hkl : k < 13 := mersenne_lt_mersenne.mp (hy ▸ hsmall)
  have hkg := hk.two_le
  interval_cases k <;> subst y <;> norm_num [mersenne] at *
  exact (not_prime_pow_of_two (p := 23) (q := 89) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) hpow).elim

private theorem sum_loss (I : Finset ℕ) :
    (∑ i ∈ I, (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i) ≤ 1 / 3072 := by
  let N := I.sup id + 1
  have hI : I ⊆ Finset.range N := by
    intro i hi
    have h := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have hle : (∑ i ∈ I, (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i) ≤
      ∑ i ∈ Finset.range N, (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)
  refine hle.trans ?_
  rw [← Finset.mul_sum]
  have hg := geom_sum_mul_neg (1 / 4 : ℚ) N
  have hz : 0 ≤ (1 / 4 : ℚ) ^ N := by positivity
  linarith

private theorem prod_one_sub_ge {I : Finset ℕ} {z : ℕ → ℚ}
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1) :
    1 - (∑ i ∈ I, z i) ≤ ∏ i ∈ I, (1 - z i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hzi := hz i (Finset.mem_insert_self _ _)
    have hrest : ∀ j ∈ I, 0 ≤ z j ∧ z j ≤ 1 :=
      fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ I, z j := Finset.sum_nonneg (fun j hj => (hrest j hj).1)
    have hm := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hzi.2)
    nlinarith [mul_nonneg hzi.1 hs]

theorem geometric_path_tail (I : Finset ℕ) :
    (∏ i ∈ I, (1 - (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i)⁻¹) ≤ 3072 / 3071 := by
  let z := fun i => (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i
  have hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1 := by
    intro i hi
    have h := pow_le_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℚ) ≤ 1) (n := i)
    exact ⟨by dsimp [z]; positivity, by dsimp [z]; linarith⟩
  have h := (sub_le_sub_left (sum_loss I) 1).trans (prod_one_sub_ge hz)
  change ∏ i ∈ I, (1 - z i)⁻¹ ≤ _
  rw [Finset.prod_inv_distrib]
  have hr : (3071 / 3072 : ℚ) ≤ ∏ i ∈ I, (1 - z i) := by
    calc _ = 1 - 1 / 3072 := by norm_num
         _ ≤ _ := h
  simpa only [inv_div] using (inv_anti₀ (by norm_num : (0 : ℚ) < 3071 / 3072) hr)

/-- The price of every remote Mersenne leaf, with each exponent counted once. -/
theorem remote_mersenne_price (L : Finset ℕ)
    (hL : ∀ y ∈ L, 8191 ≤ y ∧ ∃ k : ℕ, k.Prime ∧ y = mersenne k) :
    (∏ y ∈ L, ((y : ℚ) + 1) / ((y : ℚ) - 1)) ≤ 3072 / 3071 := by
  let idx := fun y => (Nat.log 2 (y + 1) - 13) / 2
  let encode := fun i => mersenne (13 + 2 * i)
  have left_inv : ∀ y ∈ L, encode (idx y) = y := by
    intro y hy
    obtain ⟨hybound, k, hprime, rfl⟩ := hL y hy
    have hk : 13 ≤ k := mersenne_le_mersenne.mp hybound
    have ho := hprime.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := ho
    dsimp [idx, encode]
    rw [succ_mersenne, Nat.log_pow (by decide)]
    congr 1
    omega
  have hinj : Set.InjOn idx L := by
    intro y hy z hz he
    exact (left_inv y hy).symm.trans ((congrArg encode he).trans (left_inv z hz))
  let weight := fun y : ℕ => ((y : ℚ) + 1) / ((y : ℚ) - 1)
  have weight_at (i : ℕ) : weight (encode i) = (1 - (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i)⁻¹ := by
    let k := 13 + 2 * i
    have hp : 0 < (2 : ℚ) ^ k := by positivity
    have hcast : (mersenne k : ℚ) = (2 : ℚ) ^ k - 1 := by
      unfold mersenne
      have hle : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (pow_pos (by decide) _)
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    have hz : (1 / 4096 : ℚ) * (1 / 4 : ℚ) ^ i = 2 / (2 : ℚ) ^ k := by
      dsimp [k]
      rw [pow_add, pow_mul, div_pow]
      norm_num
      have hp4 : (4 : ℚ) ^ i ≠ 0 := by positivity
      field_simp
      norm_num
    change ((mersenne k : ℚ) + 1) / ((mersenne k : ℚ) - 1) = _
    rw [hcast, hz, show 1 - 2 / (2 : ℚ) ^ k = ((2 : ℚ) ^ k - 2) / (2 : ℚ) ^ k by
      field_simp, inv_div]
    ring_nf
  calc
    _ = ∏ y ∈ L, weight (encode (idx y)) := by
      apply Finset.prod_congr rfl
      intro y hy
      rw [left_inv y hy]
    _ = ∏ i ∈ L.image idx, weight (encode i) := by
      rw [Finset.prod_image hinj]
    _ ≤ 3072 / 3071 := by
      simp_rw [weight_at]
      exact geometric_path_tail _

/-- The minimum vertex beyond a prescribed prefix is a parent of the prefix's
last vertex. Every other child must belong to a later leaf. -/
theorem first_parent_is_last {C B K : Finset ℕ} {leaf : ℕ → ℕ} {y last x : ℕ}
    (hx : x ∈ B \ K) (hmin : ∀ w ∈ B \ K, x ≤ w)
    (hy : y ∈ K) (hK : K ⊆ B) (hBC : B ⊆ C)
    (hblock : ∀ z ∈ C, z ∈ B ↔ leaf z = y)
    (hchildren : ∀ w ∈ B, w ≠ y → ∃! z, z ∈ B ∧ z ∣ 1 + w)
    (hgrowth : ∀ w ∈ C, ∀ z ∈ C, z ∣ 1 + w → z < w)
    (hminimal : ∀ w ∈ C, ∀ z ∈ C, z ∣ 1 + w → leaf w ≤ leaf z)
    (hparent : ∀ z ∈ C, ∀ u ∈ C, ∀ v ∈ C, z ∣ 1 + u → z ∣ 1 + v → u = v)
    (hprefix : ∀ z ∈ K, z ≠ last → ∃ w ∈ K, z ∣ 1 + w) :
    last ∈ K ∧ last ∣ 1 + x ∧
      ∀ z ∈ C, z ∣ 1 + x → z ≠ last → y < leaf z := by
  obtain ⟨hxB, hxout⟩ := Finset.mem_sdiff.mp hx
  have hxC := hBC hxB
  have hxy : x ≠ y := fun he => hxout (he.symm ▸ hy)
  obtain ⟨z, ⟨hzB, hzdiv⟩, hzunique⟩ := hchildren x hxB hxy
  have hzC := hBC hzB
  have hzlt := hgrowth x hxC z hzC hzdiv
  have hzK : z ∈ K := by
    by_contra hn
    exact hzlt.not_ge (hmin z (Finset.mem_sdiff.mpr ⟨hzB, hn⟩))
  have hzlast : z = last := by
    by_contra hn
    obtain ⟨w, hw, hd⟩ := hprefix z hzK hn
    have hwC := hBC (hK hw)
    exact hxout ((hparent z hzC x hxC w hwC hzdiv hd).symm ▸ hw)
  refine ⟨hzlast ▸ hzK, hzlast ▸ hzdiv, ?_⟩
  intro w hw hd hne
  have hxleaf := (hblock x hxC).mp hxB
  have hle : y ≤ leaf w := hxleaf ▸ hminimal x hxC w hw hd
  refine lt_of_le_of_ne hle ?_
  intro he
  have hwB := (hblock w hw).mpr he.symm
  exact hne ((hzunique w ⟨hwB, hd⟩).trans hzlast)

/-- A second child contributes its full odd component and forces a factor of
two in the parent shift. -/
theorem two_children_bound {x u v : ℕ} (hx : Odd x) (hu : Odd u) (hv : Odd v)
    (hc : u.Coprime v) (hdu : u ∣ 1 + x) (hdv : v ∣ 1 + x) :
    2 * u * v - 1 ≤ x := by
  have hd2 : 2 ∣ 1 + x := by simpa [add_comm, ← even_iff_two_dvd] using hx.add_one
  have hd : 2 * (u * v) ∣ 1 + x :=
    (hu.mul hv).coprime_two_left.mul_dvd_of_dvd_of_dvd hd2 (hc.mul_dvd_of_dvd_of_dvd hdu hdv)
  rw [← mul_assoc] at hd
  have h := Nat.le_of_dvd (by omega) hd
  omega

/-- One base contributes only one full power, excluding the two exceptional
small parents in the branches containing the earlier vertices three and five. -/
theorem earlier_components_exclude_powers {C : Finset ℕ}
    (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → u.Coprime v) (h3 : 3 ∈ C) (h5 : 5 ∈ C) :
    27 ∉ C ∧ 25 ∉ C := by
  exact ⟨fun h27 => (show ¬ Nat.Coprime 3 27 by decide) (hc 3 h3 27 h27 (by decide)),
    fun h25 => (show ¬ Nat.Coprime 5 25 by decide) (hc 5 h5 25 h25 (by decide))⟩

/-- The four parent cuts after the possible later-leaf sizes have been
incorporated. The pure cases use the explicit two-prime certificates. -/
theorem certified_parent_cuts {x : ℕ} (hp : IsPrimePow x) :
    (x ≠ 13 → x ≠ 27 → ((∃ k : ℕ, 0 < k ∧ x + 1 = 7 * 2 ^ k) ∨
      2 * 7 * 31 - 1 ≤ x) → 223 ≤ x) ∧
    (x ≠ 25 → x ≠ 103 → ((∃ k : ℕ, 0 < k ∧ x + 1 = 13 * 2 ^ k) ∨
      2 * 13 * 127 - 1 ≤ x) → 1663 ≤ x) ∧
    (((∃ k : ℕ, 0 < k ∧ x + 1 = 103 * 2 ^ k) ∨ 2 * 103 * 8191 - 1 ≤ x) → 823 ≤ x) ∧
    (((∃ k : ℕ, 0 < k ∧ x + 1 = 127 * 2 ^ k) ∨ 2 * 127 * 8191 - 1 ≤ x) → 32511 ≤ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro h13 h27 (⟨k, hk, he⟩ | hlarge)
    · by_contra! hs
      have hx : x = 7 * 2 ^ k - 1 := by omega
      rw [hx] at hp hs h13 h27
      exact (pure_parent_seven hk hs hp).elim h13 h27
    · omega
  · rintro h25 h103 (⟨k, hk, he⟩ | hlarge)
    · by_contra! hs
      have hx : x = 13 * 2 ^ k - 1 := by omega
      rw [hx] at hp hs h25 h103
      exact (pure_parent_thirteen hk hs hp).elim h25 h103
    · omega
  · rintro (⟨k, hk, he⟩ | hlarge)
    · by_contra! hs
      have hx : x = 103 * 2 ^ k - 1 := by omega
      rw [hx] at hp hs
      exact pure_parent_one_hundred_three hk hs hp
    · omega
  · rintro (⟨k, hk, he⟩ | hlarge)
    · by_contra! hs
      have hx : x = 127 * 2 ^ k - 1 := by omega
      rw [hx] at hp hs
      exact pure_parent_one_hundred_twenty_seven hk hs hp
    · omega

/-- Reconstruct each shift as its binary part times its full odd children.
The same row formula applies to the binary supplier. -/
theorem reconstruct_shift {n : ℕ} (hn : n ≠ 0) :
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    let C := (n.primeFactors.erase 2).image V
    ∀ q ∈ n.primeFactors,
      1 + V q = 2 ^ (1 + V q).factorization 2 * ∏ x ∈ C.filter (fun x => x ∣ 1 + V q), x := by
  dsimp only
  intro valuation q hq
  let V := fun p : ℕ => p ^ n.factorization p
  let m := 1 + V q
  let U := m.primeFactors.erase 2
  let C := (n.primeFactors.erase 2).image V
  change m = 2 ^ m.factorization 2 * ∏ x ∈ C.filter (· ∣ m), x
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hval : ∀ r ∈ U, n.factorization r = m.factorization r := by
    intro r hr
    obtain ⟨hr2, hrm⟩ := Finset.mem_erase.mp hr
    exact valuation q hq r (Nat.prime_of_mem_primeFactors hrm) hr2 (Nat.dvd_of_mem_primeFactors hrm)
  have hUn : U ⊆ n.primeFactors.erase 2 := by
    intro r hr
    obtain ⟨hr2, hrm⟩ := Finset.mem_erase.mp hr
    have hpr := Nat.prime_of_mem_primeFactors hrm
    have he := hpr.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hrm)
    have hen : 0 < n.factorization r := (hval r hr).symm ▸ he
    have hd : r ∣ n := (dvd_pow_self r hen.ne').trans
      ((hpr.pow_dvd_iff_le_factorization hn).mpr le_rfl)
    exact Finset.mem_erase.mpr ⟨hr2, hpr.mem_primeFactors hd hn⟩
  have himage : U.image V = C.filter (· ∣ m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      have hrm := Finset.mem_of_mem_erase hr
      have hpr := Nat.prime_of_mem_primeFactors hrm
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hUn hr, rfl⟩,
        (hpr.pow_dvd_iff_le_factorization hm).mpr (hval r hr).le⟩
    · intro hx
      obtain ⟨hxC, hxd⟩ := Finset.mem_filter.mp hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxC
      obtain ⟨hr2, hrn⟩ := Finset.mem_erase.mp hr
      have hpr := Nat.prime_of_mem_primeFactors hrn
      have he := hpr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrn)
      have hrm := hpr.mem_primeFactors ((dvd_pow_self r he.ne').trans hxd) hm
      exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hr2, hrm⟩, rfl⟩
  have hinj : Set.InjOn V U := by
    intro p hp r hr he
    have hpn := Finset.mem_of_mem_erase (hUn hp)
    have hrn := Finset.mem_of_mem_erase (hUn hr)
    have hpP := Nat.prime_of_mem_primeFactors hpn
    have hrP := Nat.prime_of_mem_primeFactors hrn
    have heP := hpP.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
    have heR := hrP.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrn)
    have hfP : (V p).primeFactors = {p} := Nat.primeFactors_prime_pow heP.ne' hpP
    have hfR : (V r).primeFactors = {r} := Nat.primeFactors_prime_pow heR.ne' hrP
    rw [he, hfR] at hfP
    exact (Finset.singleton_inj.mp hfP).symm
  rw [← himage, Finset.prod_image hinj]
  have hprod : (∏ r ∈ U, V r) = ∏ r ∈ U, r ^ m.factorization r := by
    apply Finset.prod_congr rfl
    intro r hr
    change r ^ n.factorization r = _
    rw [hval r hr]
  rw [hprod]
  have hself := HarvestUnitaryProduct.prod_primeFactors_pow_self hm
  by_cases htwo : 2 ∈ m.primeFactors
  · exact hself.symm.trans (Finset.mul_prod_erase m.primeFactors (fun r => r ^ m.factorization r) htwo).symm
  · have he : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hd => htwo (Nat.prime_two.mem_primeFactors hd hm))
    simpa [U, he, Finset.erase_eq_of_notMem htwo] using hself.symm

/-- When the binary exponent is even, some root supplies the component three. -/
theorem even_binary_ternary_root {C : Finset ℕ} {a : ℕ} (ha : Even a)
    (hroots : (∏ x ∈ C.filter (fun x => x ∣ 1 + 2 ^ a), x) = 1 + 2 ^ a) :
    ∃ x ∈ C, x ∣ 1 + 2 ^ a ∧ 3 ∣ 1 + x := by
  let R := C.filter (fun x => x ∣ 1 + 2 ^ a)
  obtain ⟨k, hk⟩ := ha
  have hm : (2 : ℕ) ^ a ≡ 1 [MOD 3] := by
    rw [hk, ← two_mul, pow_mul]
    simpa using (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow k
  have hm1 : (2 : ℕ) ^ a % 3 = 1 := hm
  have hb : (1 + 2 ^ a) % 3 = 2 := by omega
  have hb3 : ¬ 3 ∣ 1 + 2 ^ a := by omega
  by_contra! h
  have hone : ∀ x ∈ R, (x : ZMod 3) = 1 := by
    intro x hx
    obtain ⟨hxC, hd⟩ := Finset.mem_filter.mp hx
    have hx0 : ¬ 3 ∣ x := fun hxd => hb3 (hxd.trans hd)
    have hx2 : ¬ 3 ∣ 1 + x := h x hxC hd
    apply (ZMod.natCast_eq_natCast_iff' x 1 3).mpr
    omega
  have hprod : ((∏ x ∈ R, x : ℕ) : ZMod 3) = 1 := by
    rw [Nat.cast_prod]
    calc
      _ = ∏ _ ∈ R, (1 : ZMod 3) := Finset.prod_congr rfl hone
      _ = 1 := Finset.prod_const_one
  change ((∏ x ∈ C.filter (fun x => x ∣ 1 + 2 ^ a), x : ℕ) : ZMod 3) = 1 at hprod
  rw [hroots] at hprod
  have h3 := (ZMod.natCast_eq_natCast_iff' (1 + 2 ^ a) 1 3).mp hprod
  omega

/-- The small odd candidates that can supply three and divide an even-exponent
binary shift reduce to five and seventeen. -/
theorem small_even_binary_ternary_root {x a : ℕ} (ha : Even a) (hx : Odd x)
    (hx1 : 1 < x) (hx29 : x < 29) (hd : x ∣ 1 + 2 ^ a)
    (hd3 : 3 ∣ 1 + x) : x = 5 ∨ x = 17 := by
  have hodd := Nat.odd_iff.mp hx
  have hxcase : x = 5 ∨ x = 11 ∨ x = 17 ∨ x = 23 := by omega
  have no_square {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) (hpd : p ∣ 1 + 2 ^ a) : False := by
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := ha
    have hcast := (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) p).mpr hpd
    push_cast at hcast
    rw [hk, ← two_mul, mul_comm 2 k, pow_mul] at hcast
    have hsq : ((2 : ZMod p) ^ k) ^ 2 = -1 := by linear_combination hcast
    exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(2 : ZMod p) ^ k, by simpa [pow_two] using hsq.symm⟩) hp4
  rcases hxcase with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (no_square (by norm_num : Nat.Prime 11) (by decide) hd).elim
  · exact Or.inr rfl
  · exact (no_square (by norm_num : Nat.Prime 23) (by decide) hd).elim

/-- Seventeen supplies a full power of three of exponent at least two,
which conflicts with the full component three. -/
theorem seventeen_conflicts_with_three {n : ℕ} (hn : n ≠ 0) :
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    let C := (n.primeFactors.erase 2).image V
    3 ∈ C → 17 ∉ C := by
  dsimp only
  intro hval h3 h17
  obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp h3
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp h17
  have hpn := Finset.mem_of_mem_erase hp
  have hpp := Nat.prime_of_mem_primeFactors hpn
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
  have hpd : p ∣ 3 := hpv ▸ dvd_pow_self p he.ne'
  have hp3 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hpd
  subst p
  have hdiv : 3 ∣ 1 + q ^ n.factorization q := by rw [hqv]; decide
  have hv := hval q (Finset.mem_of_mem_erase hq) 3 Nat.prime_three (by decide) hdiv
  rw [hqv] at hv
  have h2 : 2 ≤ (1 + 17 : ℕ).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have h9 : 3 ^ 2 ∣ 3 ^ n.factorization 3 := pow_dvd_pow 3 (hv.symm ▸ h2)
  rw [hpv] at h9
  exact (show ¬ (3 : ℕ) ^ 2 ∣ 3 by decide) h9

/-- Exhaust the bounded binary exponents by closing the shifts under their odd
prime powers. An overlap invalidates a closure. -/
def H4 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ∈ n.primeFactors →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) →
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    n.factorization 2 < 10 → n = 6 ∨ n = 60 ∨ n = 87360

private theorem primeFactors_of_row (T : Finset ℕ) (e : ℕ → ℕ) {m : ℕ}
    (hm : (∏ p ∈ T, p ^ e p) = m)
    (hT : ∀ p ∈ T, p.Prime ∧ e p ≠ 0) : m.primeFactors = T := by
  have h0 : ∀ p ∈ T, 0 < p ^ e p := fun p hp => pow_pos (hT p hp).1.pos _
  have hm0 : m ≠ 0 := hm ▸ (Finset.prod_pos h0).ne'
  ext r
  rw [Nat.mem_primeFactors_of_ne_zero hm0]
  constructor
  · rintro ⟨hr, hd⟩
    rw [← hm] at hd
    obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p => p ^ e p)).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hT p hp).1).mp (hr.dvd_of_dvd_pow hdiv)
    exact heq ▸ hp
  · intro hr
    exact ⟨(hT r hr).1, (dvd_pow_self r (hT r hr).2).trans
      (hm ▸ Finset.dvd_prod_of_mem (fun p => p ^ e p) hr)⟩

private theorem recover_from_closed_support {n : ℕ} (hn : n ≠ 0) (T : Finset ℕ)
    (htwo : 2 ∈ T) (hT : T ⊆ n.primeFactors)
    (hsupply : ∀ r ∈ n.primeFactors.erase 2,
      ∃ q ∈ n.primeFactors, r ^ n.factorization r ∣ 1 + q ^ n.factorization q)
    (hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T) :
    (∏ q ∈ T, q ^ n.factorization q) = n := by
  let V := fun p : ℕ => p ^ n.factorization p
  have hsub : n.primeFactors ⊆ T := by
    intro p hp
    by_contra hout
    let S := n.primeFactors \ T
    have hs : S.Nonempty := ⟨p, Finset.mem_sdiff.mpr ⟨hp, hout⟩⟩
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image S V hs
    obtain ⟨hrMem, hrOut⟩ := Finset.mem_sdiff.mp hr
    have hr2 : r ≠ 2 := fun he => hrOut (he ▸ htwo)
    have hrPrime := Nat.prime_of_mem_primeFactors hrMem
    have hrPos := hrPrime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrMem)
    have hrDvd : r ∣ V r := dvd_pow_self r hrPos.ne'
    obtain ⟨q, hq, hfull⟩ := hsupply r (Finset.mem_erase.mpr ⟨hr2, hrMem⟩)
    have hrshift : r ∈ (1 + V q).primeFactors :=
      hrPrime.mem_primeFactors (hrDvd.trans hfull) (by omega)
    have hqOut : q ∉ T := fun ht => hrOut (hclosed q ht hrshift)
    have hq2 : q ≠ 2 := fun he => hqOut (he ▸ htwo)
    have hqOdd : Odd (V q) := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
    have hrOdd : Odd (V r) := (hrPrime.odd_of_ne_two hr2).pow
    have hle := hmax q (Finset.mem_sdiff.mpr ⟨hq, hqOut⟩)
    obtain ⟨k, hk⟩ := hfull
    change 1 + V q = V r * k at hk
    have hrmod : V r % 2 = 1 := Nat.odd_iff.mp hrOdd
    have hqmod : V q % 2 = 1 := Nat.odd_iff.mp hqOdd
    have heven : k % 2 = 0 := by
      have h := congrArg (· % 2) hk
      rw [Nat.add_mod, Nat.mul_mod, hrmod, hqmod] at h
      simpa using h.symm
    have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk
      omega
    have hlarge := Nat.mul_le_mul_left (V r) hk2
    have hrle : r ≤ V r := Nat.le_of_dvd (pow_pos hrPrime.pos _) hrDvd
    have := hrPrime.two_le
    omega
  rw [Finset.Subset.antisymm hT hsub]
  exact HarvestUnitaryProduct.prod_primeFactors_pow_self hn

theorem solution_H4 : H4 := by
  intro n hn htwo
  dsimp only
  intro hsupply hvaluation huniq ha
  let V := fun p : ℕ => p ^ n.factorization p
  have hn0 := hn.2.ne'
  have ha0 := Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors htwo)
  have send {q r x k : ℕ} (hq : q ∈ n.primeFactors) (hx : V q = x)
      (hr : r.Prime) (hr2 : r ≠ 2) (hk : 0 < k)
      (hd : r ^ k ∣ 1 + x) (hu : ¬ r ^ (k + 1) ∣ 1 + x) :
      r ∈ n.primeFactors ∧ V r = r ^ k := by
    have hx0 : 1 + x ≠ 0 := by omega
    have hdk := (hr.pow_dvd_iff_le_factorization hx0).mp hd
    have huk : ¬ k + 1 ≤ (1 + x).factorization r :=
      fun h => hu ((hr.pow_dvd_iff_le_factorization hx0).mpr h)
    have hv : (1 + x).factorization r = k := by omega
    have hrd : r ∣ 1 + V q := by rw [hx]; exact (dvd_pow_self r hk.ne').trans hd
    have he := hvaluation q hq r hr hr2 hrd
    change n.factorization r = (1 + V q).factorization r at he
    rw [hx, hv] at he
    have hrn : r ∣ n := (dvd_pow_self r hk.ne').trans
      ((hr.pow_dvd_iff_le_factorization hn0).mpr he.ge : r ^ k ∣ n)
    exact ⟨hr.mem_primeFactors hrn hn0, by simp [V, he]⟩
  have overlap {q t r x y : ℕ} (hq : q ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
      (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hne : q ≠ t)
      (hx : V q = x) (hy : V t = y) (hdx : r ∣ 1 + x) (hdy : r ∣ 1 + y) : False := by
    apply hne (huniq r (Finset.mem_erase.mpr ⟨hr2, hr⟩) q hq t ht ?_ ?_)
    · change r ∣ 1 + V q
      simpa only [hx] using hdx
    · change r ∣ 1 + V t
      simpa only [hy] using hdy
  interval_cases haeq : n.factorization 2
  · have hv2 : V 2 = 2 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {2, 3}
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl
      all_goals first | exact htwo | exact hp3
    have hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl
      · change (1 + V 2).primeFactors ⊆ T
        rw [hv2, primeFactors_of_row ({3} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 3).primeFactors ⊆ T
        rw [hv3, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 2) (by decide) (by decide)]
        decide
    have he := recover_from_closed_support hn0 T (by decide) hT hsupply hclosed
    change (∏ q ∈ T, V q) = n at he
    norm_num [T, Finset.prod_insert, hv2, hv3] at he
    exact Or.inl he.symm
  · have hv2 : V 2 = 4 := by norm_num [V, haeq]
    obtain ⟨hp5, hv5⟩ := send htwo hv2 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp5 hv5 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {2, 3, 5}
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl
      all_goals first | exact htwo | exact hp3 | exact hp5
    have hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl
      · change (1 + V 2).primeFactors ⊆ T
        rw [hv2, primeFactors_of_row ({5} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 3).primeFactors ⊆ T
        rw [hv3, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 2) (by decide) (by decide)]
        decide
      · change (1 + V 5).primeFactors ⊆ T
        rw [hv5, primeFactors_of_row ({2, 3} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
    have he := recover_from_closed_support hn0 T (by decide) hT hsupply hclosed
    change (∏ q ∈ T, V q) = n at he
    norm_num [T, Finset.prod_insert, hv2, hv3, hv5] at he
    exact Or.inr (Or.inl he.symm)
  · have hv2 : V 2 = 8 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 2)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp5, hv5⟩ := send hp3 hv3 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp5 hp3 (by decide) (by decide) hv2 hv5
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 16 := by norm_num [V, haeq]
    obtain ⟨hp17, hv17⟩ := send htwo hv2 (r := 17) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp17 hv17 (r := 3) (k := 2)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp5, hv5⟩ := send hp3 hv3 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap hp17 hp5 hp3 (by decide) (by decide) hv17 hv5
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 32 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp11, hv11⟩ := send htwo hv2 (r := 11) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp11 hp3 (by decide) (by decide) hv2 hv11
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 64 := by norm_num [V, haeq]
    obtain ⟨hp5, hv5⟩ := send htwo hv2 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp13, hv13⟩ := send htwo hv2 (r := 13) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp5 hv5 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp7, hv7⟩ := send hp13 hv13 (r := 7) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    let T : Finset ℕ := {2, 3, 5, 7, 13}
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact htwo | exact hp3 | exact hp5 | exact hp7 | exact hp13
    have hclosed : ∀ q ∈ T, (1 + q ^ n.factorization q).primeFactors ⊆ T := by
      intro q hq
      simp [T] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · change (1 + V 2).primeFactors ⊆ T
        rw [hv2, primeFactors_of_row ({5, 13} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 3).primeFactors ⊆ T
        rw [hv3, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 2) (by decide) (by decide)]
        decide
      · change (1 + V 5).primeFactors ⊆ T
        rw [hv5, primeFactors_of_row ({2, 3} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
      · change (1 + V 7).primeFactors ⊆ T
        rw [hv7, primeFactors_of_row ({2} : Finset ℕ) (fun _ => 3) (by decide) (by decide)]
        decide
      · change (1 + V 13).primeFactors ⊆ T
        rw [hv13, primeFactors_of_row ({2, 7} : Finset ℕ) (fun _ => 1) (by decide) (by decide)]
        decide
    have he := recover_from_closed_support hn0 T (by decide) hT hsupply hclosed
    change (∏ q ∈ T, V q) = n at he
    norm_num [T, Finset.prod_insert, hv2, hv3, hv5, hv7, hv13] at he
    exact Or.inr (Or.inr he.symm)
  · have hv2 : V 2 = 128 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp43, hv43⟩ := send htwo hv2 (r := 43) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp11, hv11⟩ := send hp43 hv43 (r := 11) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp11 hp3 (by decide) (by decide) hv2 hv11
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 256 := by norm_num [V, haeq]
    obtain ⟨hp257, hv257⟩ := send htwo hv2 (r := 257) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp3, hv3⟩ := send hp257 hv257 (r := 3) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp43, hv43⟩ := send hp257 hv257 (r := 43) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp11, hv11⟩ := send hp43 hv43 (r := 11) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap hp257 hp11 hp3 (by decide) (by decide) hv257 hv11
      (by decide) (by decide)).elim
  · have hv2 : V 2 = 512 := by norm_num [V, haeq]
    obtain ⟨hp3, hv3⟩ := send htwo hv2 (r := 3) (k := 3)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp19, hv19⟩ := send htwo hv2 (r := 19) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨hp5, hv5⟩ := send hp19 hv19 (r := 5) (k := 1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
    exact (overlap htwo hp5 hp3 (by decide) (by decide) hv2 hv5
      (by decide) (by decide)).elim

open scoped BigOperators

private def ratio (x : ℕ) : ℚ := ((x : ℚ) + 1) / x
private def pathBound (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)

private lemma ratio_nonneg (x : ℕ) : 0 ≤ ratio x := by unfold ratio; positivity

private lemma ratio_one_le {x : ℕ} (hx : 0 < x) : 1 ≤ ratio x := by
  have hc : (0 : ℚ) < x := by exact_mod_cast hx
  exact (le_div_iff₀ hc).mpr (by linarith)

private lemma ratio_antitone {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  have hxc : (0 : ℚ) < x := by exact_mod_cast hx
  have hyc : (0 : ℚ) < y := by exact_mod_cast hx.trans_le hxy
  have hc : (x : ℚ) ≤ y := by exact_mod_cast hxy
  simpa only [ratio, add_div, div_self hxc.ne', div_self hyc.ne'] using
    add_le_add_right (div_le_div_of_nonneg_left (show (0 : ℚ) ≤ 1 by norm_num) hxc hc) 1

private lemma leaf_small {y : ℕ} (hy : ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1)
    (hp : IsPrimePow y) :
    y = 3 ∨ y = 7 ∨ y = 31 ∨ y = 127 ∨ 8191 ≤ y := by
  obtain ⟨k, hk, hform⟩ := hy
  by_cases hlt : y < 8191
  · have h := small_mersenne hk hform hp hlt
    rcases h with h | h | h | h <;> simp [h]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (not_lt.mp hlt))))

private lemma low_and_remote_bound {L K : Finset ℕ} {b w : ℕ → ℚ}
    (hL : ∀ y ∈ L, ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1)
    (hb : ∀ y ∈ L, 0 ≤ b y)
    (hK : ∀ y ∈ L, y < 8191 → y ∈ K)
    (hw : ∀ y ∈ K, 1 ≤ w y)
    (hsmall : ∀ y ∈ L, y < 8191 → b y ≤ w y)
    (hlarge : ∀ y ∈ L, 8191 ≤ y → b y ≤ pathBound y) :
    (∏ y ∈ L, b y) ≤ (∏ y ∈ K, w y) * (3072 / 3071) := by
  let small := L.filter (fun y => y < 8191)
  let large := L.filter (fun y => ¬ y < 8191)
  have hsK : small ⊆ K := fun y hy => hK y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have hbsmall : (∏ y ∈ small, b y) ≤ ∏ y ∈ K, w y := by
    calc
      _ ≤ ∏ y ∈ small, w y := Finset.prod_le_prod
        (fun y hy => hb y (Finset.mem_filter.mp hy).1)
        (fun y hy => hsmall y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsK
        (fun y hy => zero_le_one.trans (hw y (hsK hy))) (fun y hy _ => hw y hy)
  have hremote : (∏ y ∈ large, b y) ≤ 3072 / 3071 := by
    calc
      _ ≤ ∏ y ∈ large, pathBound y := Finset.prod_le_prod
        (fun y hy => hb y (Finset.mem_filter.mp hy).1)
        (fun y hy => hlarge y (Finset.mem_filter.mp hy).1 (not_lt.mp (Finset.mem_filter.mp hy).2))
      _ ≤ _ := remote_mersenne_price large (fun y hy => by
        obtain ⟨hyL, hy8191⟩ := Finset.mem_filter.mp hy
        exact ⟨not_lt.mp hy8191, by simpa [mersenne] using hL y hyL⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun y => y < 8191) b]
  exact mul_le_mul hbsmall hremote (Finset.prod_nonneg fun y hy => hb y (Finset.mem_filter.mp hy).1)
    (Finset.prod_nonneg fun y hy => zero_le_one.trans (hw y hy))

private lemma prefix_bound {B K : Finset ℕ} {A : ℕ}
    (hK : K ⊆ B)
    (hcap : ∀ S ⊆ B, ∀ a : ℕ, 1 < a → (∀ x ∈ S, a ≤ x) →
      (∏ x ∈ S, ratio x) ≤ pathBound a)
    (hA : 1 < A) (hmin : ∀ x ∈ B \ K, A ≤ x) :
    (∏ x ∈ B, ratio x) ≤ (∏ x ∈ K, ratio x) * pathBound A := by
  have htail := hcap (B \ K) Finset.sdiff_subset A hA hmin
  rw [← Finset.prod_sdiff hK, mul_comm]
  exact mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun x _ => ratio_nonneg x)

private lemma sparse_parent {C : Finset ℕ} {leaf : ℕ → ℕ} {x u level : ℕ}
    (hx : x ∈ C) (hu : u ∈ C) (hd : u ∣ 1 + x)
    (hodd : ∀ y ∈ C, Odd y)
    (hcop : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → y.Coprime z)
    (hleaf : ∀ y ∈ C, leaf y ≤ y)
    (hrow : 1 + x = 2 ^ (1 + x).factorization 2 * ∏ z ∈ C.filter (fun z => z ∣ 1 + x), z)
    (hlater : ∀ z ∈ C, z ∣ 1 + x → z ≠ u → level ≤ leaf z) :
    (∃ k : ℕ, 0 < k ∧ x + 1 = u * 2 ^ k) ∨ 2 * u * level - 1 ≤ x := by
  by_cases hother : ∃ z ∈ C, z ∣ 1 + x ∧ z ≠ u
  · obtain ⟨z, hzC, hz, hzNe⟩ := hother
    have hb := two_children_bound (hodd x hx) (hodd u hu) (hodd z hzC)
      (hcop u hu z hzC hzNe.symm) hd hz
    have hle := (hlater z hzC hz hzNe).trans (hleaf z hzC)
    exact Or.inr ((Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hle) 1).trans hb)
  · left
    have hs : C.filter (fun z => z ∣ 1 + x) = {u} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => by by_contra hne; exact hother ⟨z, h.1, h.2, hne⟩,
        fun h => h.symm ▸ ⟨hu, hd⟩⟩
    rw [hs, Finset.prod_singleton] at hrow
    refine ⟨(1 + x).factorization 2, ?_, ?_⟩
    · have hv : 2 ∣ 1 + x := by simpa [Nat.add_comm, ← even_iff_two_dvd] using (hodd x hx).add_one
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) hv
    · simpa only [Nat.add_comm, Nat.mul_comm] using hrow

set_option maxHeartbeats 3000000 in
private theorem cutoff : H3 := by
  classical
  intro n hn htwo
  dsimp only
  intro hsupply hval huniq leaf hleaf hmers hmin hchild hcap hbalance
  let V := fun p : ℕ => p ^ n.factorization p
  let a := n.factorization 2
  let C := (n.primeFactors.erase 2).image V
  let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
  let B := fun y => C.filter (fun x => leaf x = y)
  let mass := fun y => ∏ x ∈ B y, ratio x
  by_contra! ha
  have hmem (p : ℕ) (hp : p ∈ n.primeFactors) : p.Prime ∧ 0 < n.factorization p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact ⟨hp', hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
  have hnat (x : ℕ) (hx : x ∈ C) : Odd x ∧ 1 < x ∧ IsPrimePow x := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp2, hpN⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hep⟩ := hmem p hpN
    have hd := dvd_pow_self p hep.ne'
    exact ⟨(hpp.odd_of_ne_two hp2).pow, hpp.one_lt.trans_le (Nat.le_of_dvd (pow_pos hpp.pos _) hd),
      p, n.factorization p, hpp.prime, hep, rfl⟩
  have hcop (x : ℕ) (hx : x ∈ C) (y : ℕ) (hy : y ∈ C) (hne : x ≠ y) : x.Coprime y := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hne (congrArg V h)
    exact (((Nat.coprime_primes (hmem p (Finset.mem_of_mem_erase hp)).1
      (hmem q (Finset.mem_of_mem_erase hq)).1).mpr hpq).pow_left _).pow_right _
  have hgrow (x : ℕ) (hx : x ∈ C) (y : ℕ) (hy : y ∈ C) (hd : y ∣ 1 + x) : y < x := by
    have h := odd_edge_growth (hnat y hy).1 (hnat x hx).1 (hnat y hy).2.1 hd
    have hy1 := (hnat y hy).2.1
    omega
  have hparents (y : ℕ) (hy : y ∈ C) (p q : ℕ) (hp : p ∈ n.primeFactors)
      (hq : q ∈ n.primeFactors) (hdp : y ∣ 1 + V p) (hdq : y ∣ 1 + V q) : p = q := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hd : r ∣ V r := dvd_pow_self r (hmem r (Finset.mem_of_mem_erase hr)).2.ne'
    exact huniq r hr p hp q hq (hd.trans hdp) (hd.trans hdq)
  have hparent (z : ℕ) (hz : z ∈ C) (x : ℕ) (hx : x ∈ C)
      (y : ℕ) (hy : y ∈ C) (hdx : z ∣ 1 + x) (hdy : z ∣ 1 + y) : x = y := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg V (hparents z hz p q (Finset.mem_of_mem_erase hp)
      (Finset.mem_of_mem_erase hq) hdx hdy)
  have hroot_top (z : ℕ) (hz : z ∈ C) (hd : z ∣ 1 + 2 ^ a) :
      ∀ x ∈ C, ¬ z ∣ 1 + x := by
    intro x hx hdx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.ne_of_mem_erase hq)
      (hparents z hz q 2 (Finset.mem_of_mem_erase hq) htwo hdx hd)
  have hrow (x : ℕ) (hx : x ∈ C) :
      1 + x = 2 ^ (1 + x).factorization 2 * ∏ z ∈ C.filter (fun z => z ∣ 1 + x), z := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact reconstruct_shift hn hval p (Finset.mem_of_mem_erase hp)
  have hL (y : ℕ) (hy : y ∈ L) : y = 3 ∨ y = 7 ∨ y = 31 ∨ y = 127 ∨ 8191 ≤ y :=
    leaf_small (hmers y hy).2 (hnat y (Finset.mem_of_mem_filter y hy)).2.2
  have hLge (y : ℕ) (hy : y ∈ L) : 3 ≤ y := by
    rcases hL y hy with h | h | h | h | h <;> omega
  have hB (y x : ℕ) (hx : x ∈ C) : x ∈ B y ↔ leaf x = y := by simp [B, hx]
  have hBS (y : ℕ) : B y ⊆ C := Finset.filter_subset _ _
  have hyB (y : ℕ) (hy : y ∈ L) : y ∈ B y :=
    (hB y y (Finset.mem_of_mem_filter y hy)).mpr (hmers y hy).1
  have hbaseCap (y : ℕ) (hy : y ∈ L) : mass y ≤ pathBound y := by
    exact hcap y hy (B y) Finset.Subset.rfl y (by have := hLge y hy; omega) (fun x hx =>
      ((Finset.mem_filter.mp hx).2 : leaf x = y) ▸ (hleaf x (hBS y hx)).2)
  have hmNonneg (y : ℕ) (_ : y ∈ L) : 0 ≤ mass y :=
    Finset.prod_nonneg (fun x _ => ratio_nonneg x)
  have hPbound (y : ℕ) (hy : y ∈ L) (K : Finset ℕ) (hK : K ⊆ B y)
      (A : ℕ) (hA : 1 < A) (hlow : ∀ x ∈ B y \ K, A ≤ x) :
      mass y ≤ (∏ x ∈ K, ratio x) * pathBound A :=
    prefix_bound hK (hcap y hy) hA hlow
  have hFirst (y : ℕ) (hy : y ∈ L) (K : Finset ℕ) (hK : K ⊆ B y) (last : ℕ)
      (hK0 : y ∈ K) (hKchain : ∀ z ∈ K, z ≠ last → ∃ w ∈ K, z ∣ 1 + w)
      (x : ℕ) (hx : x ∈ B y \ K) (hxmin : ∀ w ∈ B y \ K, x ≤ w) :
      last ∈ K ∧ last ∣ 1 + x ∧ ∀ z ∈ C, z ∣ 1 + x → z ≠ last → y < leaf z :=
    first_parent_is_last hx hxmin hK0 hK (hBS y) (fun z hz => hB y z hz)
      (hchild y hy) hgrow hmin hparent hKchain
  have hPrefixClosed (y : ℕ) (hy : y ∈ L) (K : Finset ℕ) (hK : K ⊆ B y) (last : ℕ)
      (hK0 : y ∈ K) (hKchain : ∀ z ∈ K, z ≠ last → ∃ w ∈ K, z ∣ 1 + w)
      (htop : ∀ x ∈ C, ¬ last ∣ 1 + x) : B y = K := by
    by_contra hne
    have ht : (B y \ K).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm h hK))
    let x := (B y \ K).min' ht
    have hx := Finset.min'_mem (B y \ K) ht
    have hmin' := fun w hw => Finset.min'_le (B y \ K) w hw
    have h := hFirst y hy K hK last hK0 hKchain x hx hmin'
    exact htop x (hBS y (Finset.mem_sdiff.mp hx).1) h.2.1
  have hAfter (y : ℕ) (hy : y ∈ L) (K : Finset ℕ) (hK : K ⊆ B y) (last : ℕ)
      (hK0 : y ∈ K) (hKchain : ∀ z ∈ K, z ≠ last → ∃ w ∈ K, z ∣ 1 + w)
      (A level : ℕ) (hlater : ∀ t ∈ L, y < t → level ≤ t)
      (hcases : ∀ x ∈ C, ((∃ k : ℕ, 0 < k ∧ x + 1 = last * 2 ^ k) ∨ 2 * last * level - 1 ≤ x) →
        A ≤ x) : ∀ x ∈ B y \ K, A ≤ x := by
    intro v hv
    have ht : (B y \ K).Nonempty := ⟨v, hv⟩
    let x := (B y \ K).min' ht
    have hx := Finset.min'_mem (B y \ K) ht
    have hxmin := fun w hw => Finset.min'_le (B y \ K) w hw
    obtain ⟨hl, hd, hlate⟩ := hFirst y hy K hK last hK0 hKchain x hx hxmin
    have hxC := hBS y (Finset.mem_sdiff.mp hx).1
    have hlC := hBS y (hK hl)
    have hcases' := sparse_parent hxC hlC hd (fun z hz => (hnat z hz).1) hcop
      (fun z hz => (hleaf z hz).2) (hrow x hxC)
      (fun z hz hd' hne => hlater (leaf z) (hleaf z hz).1 (hlate z hz hd' hne))
    exact (hcases x hxC hcases').trans (hxmin v hv)
  have hinj : Set.InjOn V (n.primeFactors.erase 2) := by
    intro p hp q hq he
    have hpf : (V p).primeFactors = {p} :=
      Nat.primeFactors_prime_pow (hmem p (Finset.mem_of_mem_erase hp)).2.ne'
        (hmem p (Finset.mem_of_mem_erase hp)).1
    have hqf : (V q).primeFactors = {q} :=
      Nat.primeFactors_prime_pow (hmem q (Finset.mem_of_mem_erase hq)).2.ne'
        (hmem q (Finset.mem_of_mem_erase hq)).1
    rw [he, hqf] at hpf
    exact (Finset.singleton_inj.mp hpf).symm
  have hfull : ratio (2 ^ a) * (∏ x ∈ C, ratio x) = 2 := by
    rw [Finset.prod_image hinj]
    change ratio (V 2) * (∏ p ∈ n.primeFactors.erase 2, ratio (V p)) = 2
    rw [Finset.mul_prod_erase n.primeFactors (fun p => ratio (V p)) htwo]
    unfold ratio
    rw [Finset.prod_div_distrib]
    have hnum : (∏ p ∈ n.primeFactors, (((V p : ℕ) : ℚ) + 1)) = ((2 * n : ℕ) : ℚ) := by
      exact_mod_cast (show (∏ p ∈ n.primeFactors, (V p + 1)) = 2 * n by
        simpa only [Nat.add_comm] using hbalance)
    have hden : (∏ p ∈ n.primeFactors, (V p : ℚ)) = n := by
      exact_mod_cast HarvestUnitaryProduct.prod_primeFactors_pow_self hn
    rw [hnum, hden]
    push_cast
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hfactored : (∏ y ∈ L, mass y) = ∏ x ∈ C, ratio x :=
    Finset.prod_fiberwise_of_maps_to (fun x hx => (hleaf x hx).1) ratio
  have hfull' : ratio (2 ^ a) * (∏ y ∈ L, mass y) = 2 := by rw [hfactored, hfull]
  have hbin : ratio (2 ^ a) ≤ ratio 1024 :=
    ratio_antitone (by decide) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha)
  have hproduct (K : Finset ℕ) (w : ℕ → ℚ)
      (hK : ∀ y ∈ L, y < 8191 → y ∈ K)
      (hw : ∀ y ∈ K, 1 ≤ w y)
      (hwS : ∀ y ∈ L, y < 8191 → mass y ≤ w y) :
      (2 : ℚ) ≤ ratio 1024 * ((∏ y ∈ K, w y) * (3072 / 3071)) :=
    hfull'.symm.le.trans (mul_le_mul hbin
      (low_and_remote_bound (fun y hy => (hmers y hy).2) hmNonneg hK hw hwS (fun y hy _ => hbaseCap y hy))
      (Finset.prod_nonneg hmNonneg) (ratio_nonneg _))
  have hpartial (K : Finset ℕ) (hK : K ⊆ C) : (∏ x ∈ K, ratio x) ≤ 2 := by
    have hle := Finset.prod_le_prod_of_subset_of_one_le hK (fun x _ => ratio_nonneg x)
      (fun x hx _ => ratio_one_le (by have := (hnat x hx).2.1; omega))
    have hfin : 0 ≤ (∏ x ∈ C, ratio x) := Finset.prod_nonneg fun x _ => ratio_nonneg x
    have hf := ratio_one_le (show 0 < 2 ^ a by positivity)
    exact hle.trans ((le_mul_of_one_le_left hfin hf).trans_eq hfull)
  have h3L : 3 ∈ L := by
    by_contra h3
    have hc := hproduct ({7, 31, 127} : Finset ℕ) pathBound
      (fun y hy hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hL y hy with rfl | rfl | rfl | rfl | h
        · exact (h3 hy).elim
        · simp
        · simp
        · simp
        · omega)
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> norm_num [pathBound])
      (fun y hy _ => hbaseCap y hy)
    norm_num [ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc
  have h3C := Finset.mem_of_mem_filter 3 h3L
  have hsmallSet : ∀ y ∈ L, y < 8191 → y ∈ ({3, 7, 31, 127} : Finset ℕ) := by
    intro y hy hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (hL y hy).imp_right (Or.imp_right (Or.imp_right (fun h => h.resolve_right (not_le.mpr hs))))
  have haEven : Even a := by
    by_contra he
    have haOdd := Nat.not_even_iff_odd.mp he
    have hd : 3 ∣ 1 + 2 ^ a := by
      simpa [Nat.add_comm] using haOdd.nat_add_dvd_pow_add_pow 2 1
    have hB3 := hPrefixClosed 3 h3L {3} (Finset.singleton_subset_iff.mpr (hyB 3 h3L)) 3
      (by simp) (by simp) (hroot_top 3 h3C hd)
    let w := fun y => if y = 3 then ratio 3 else pathBound y
    have hc := hproduct {3, 7, 31, 127} w hsmallSet
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> norm_num [w, ratio, pathBound])
      (by intro y hy _; by_cases h : y = 3
          · subst y; simp [w, mass, hB3]
          · simpa [w, h] using hbaseCap y hy)
    norm_num [w, ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc
  have hroots : (∏ x ∈ C.filter (fun x => x ∣ 1 + 2 ^ a), x) = 1 + 2 ^ a := by
    have hrow2 := reconstruct_shift hn hval 2 htwo
    change 1 + 2 ^ a = 2 ^ (1 + 2 ^ a).factorization 2 *
      ∏ x ∈ C.filter (fun x => x ∣ 1 + 2 ^ a), x at hrow2
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have hf : (1 + 2 ^ a).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    simpa [hf] using hrow2.symm
  obtain ⟨x, hxC, hxroot, hx3⟩ := even_binary_ternary_root haEven hroots
  have hx3ne : x ≠ 3 := by rintro rfl; norm_num at hx3
  have hxB : x ∈ B 3 := by
    have hle := hmin x hxC 3 h3C hx3
    have hlow := hLge (leaf x) (hleaf x hxC).1
    have hself := (hmers 3 h3L).1
    exact (hB 3 x hxC).mpr (by omega)
  have hBx : B 3 = {3, x} := by
    refine hPrefixClosed 3 h3L {3, x} ?_ x (by simp) ?_ (hroot_top x hxC hxroot)
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hyB 3 h3L
      · exact hxB
    · intro z hz hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨x, by simp, hx3⟩
      · exact (hne rfl).elim
  have hxLt : x < 29 := by
    by_contra! h29
    let w := fun y => if y = 3 then ratio 3 * ratio 29 else pathBound y
    have hc := hproduct {3, 7, 31, 127} w hsmallSet
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> norm_num [w, ratio, pathBound])
      (by intro y hy _; by_cases h : y = 3
          · subst y
            simp only [w, if_pos rfl, mass, hBx, Finset.prod_pair (Ne.symm hx3ne)]
            exact mul_le_mul_of_nonneg_left (ratio_antitone (by decide) h29) (ratio_nonneg _)
          · simpa [w, h] using hbaseCap y hy)
    norm_num [w, ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc
  have hx5 : x = 5 := by
    rcases small_even_binary_ternary_root haEven (hnat x hxC).1 (hnat x hxC).2.1 hxLt hxroot hx3 with h | h
    · exact h
    · exact (seventeen_conflicts_with_three hn hval h3C (h ▸ hxC)).elim
  have h5C : 5 ∈ C := hx5 ▸ hxC
  have hB3 : B 3 = {3, 5} := hx5 ▸ hBx
  have no25and27 := earlier_components_exclude_powers hcop h3C h5C
  have hM3 : mass 3 = ratio 3 * ratio 5 := by
    simp [mass, hB3, Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]

  have hM127 (h127 : 127 ∈ L) : mass 127 ≤ ratio 127 * pathBound 32511 := by
    have hK := Finset.singleton_subset_iff.mpr (hyB 127 h127)
    have htail := hAfter 127 h127 {127} hK 127 (by simp) (by simp) 32511 8191
      (fun t ht hgt => by rcases hL t ht with h | h | h | h | h <;> omega)
      (fun z hz h => (certified_parent_cuts (hnat z hz).2.2).2.2.2 h)
    simpa only [Finset.prod_singleton] using hPbound 127 h127 {127} hK 32511 (by decide) htail
  by_cases h7 : 7 ∈ L
  swap
  · let w := fun y => if y = 3 then ratio 3 * ratio 5 else pathBound y
    have hc := hproduct {3, 31, 127} w
      (by intro y hy hs
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hL y hy with rfl | rfl | rfl | rfl | h
          · simp
          · exact (h7 hy).elim
          · simp
          · simp
          · omega)
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> norm_num [w, ratio, pathBound])
      (by intro y hy _; by_cases h : y = 3
          · subst y; simp [w, hM3]
          · simpa [w, h] using hbaseCap y hy)
    norm_num [w, ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc
  have h7C := Finset.mem_of_mem_filter 7 h7
  by_cases h13 : 13 ∈ C
  swap
  · have hK := Finset.singleton_subset_iff.mpr (hyB 7 h7)
    have htail := hAfter 7 h7 {7} hK 7 (by simp) (by simp) 223 31
      (fun t ht hgt => by rcases hL t ht with h | h | h | h | h <;> omega)
      (fun z hz h => (certified_parent_cuts (hnat z hz).2.2).1
        (fun hz13 => h13 (hz13 ▸ hz)) (fun hz27 => no25and27.1 (hz27 ▸ hz)) h)
    have hm7 : mass 7 ≤ ratio 7 * pathBound 223 := by
      simpa only [Finset.prod_singleton] using hPbound 7 h7 {7} hK 223 (by decide) htail
    let w := fun y => if y = 3 then ratio 3 * ratio 5 else if y = 7 then ratio 7 * pathBound 223
      else if y = 127 then ratio 127 * pathBound 32511 else pathBound y
    have hc := hproduct {3, 7, 31, 127} w hsmallSet
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> norm_num [w, ratio, pathBound])
      (by intro y hy _; by_cases h3 : y = 3
          · subst y; simp [w, hM3]
          by_cases h7' : y = 7
          · subst y; simpa [w] using hm7
          by_cases h127 : y = 127
          · subst y; simpa [w] using hM127 hy
          simpa [w, h3, h7', h127] using hbaseCap y hy)
    norm_num [w, ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc
  have hblock7 (z : ℕ) (hz : z ∈ C) (hlo : leaf z ≤ 7) (hz3 : z ≠ 3) (hz5 : z ≠ 5) :
      z ∈ B 7 := by
    apply (hB 7 z hz).mpr
    have hLz := hL (leaf z) (hleaf z hz).1
    have hne3 : leaf z ≠ 3 := by
      intro he
      have hmem := (hB 3 z hz).mpr he
      rw [hB3] at hmem
      simp [hz3, hz5] at hmem
    rcases hLz with h | h | h | h | h <;> omega
  have h13B : 13 ∈ B 7 := by
    have hle := hmin 13 h13 7 h7C (by decide)
    rw [(hmers 7 h7).1] at hle
    exact hblock7 13 h13 hle (by decide) (by decide)
  have hK713 : ({7, 13} : Finset ℕ) ⊆ B 7 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hyB 7 h7
    · exact h13B
  have hn31 : 31 ∉ L := by
    intro h31
    have h31C := Finset.mem_of_mem_filter 31 h31
    have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ C := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := hpartial _ hsub
    norm_num [ratio, Finset.prod_insert, Finset.prod_singleton] at h
  by_cases h103 : 103 ∈ C
  swap
  · have htail := hAfter 7 h7 {7, 13} hK713 13 (by simp)
      (by intro z hz hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨13, by simp, by decide⟩
          · exact (hne rfl).elim)
      1663 127 (fun t ht hgt => by
        rcases hL t ht with h | h | h | h | h
        · omega
        · omega
        · exact (hn31 (h ▸ ht)).elim
        · omega
        · omega)
      (fun z hz h => (certified_parent_cuts (hnat z hz).2.2).2.1
        (fun hz25 => no25and27.2 (hz25 ▸ hz)) (fun hz103 => h103 (hz103 ▸ hz)) h)
    have hm7 : mass 7 ≤ ratio 7 * ratio 13 * pathBound 1663 := by
      simpa only [Finset.prod_pair (by decide : (7 : ℕ) ≠ 13)] using
        hPbound 7 h7 {7, 13} hK713 1663 (by decide) htail
    let w := fun y => if y = 3 then ratio 3 * ratio 5 else if y = 7 then ratio 7 * ratio 13 * pathBound 1663
      else ratio 127 * pathBound 32511
    have hc := hproduct {3, 7, 127} w
      (by intro y hy hs; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hL y hy with rfl | rfl | rfl | rfl | h
          · simp
          · simp
          · exact (hn31 hy).elim
          · simp
          · omega)
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> norm_num [w, ratio, pathBound])
      (by intro y hy hlt
          rcases hL y hy with rfl | rfl | rfl | rfl | h
          · simp [w, hM3]
          · simpa [w] using hm7
          · exact (hn31 hy).elim
          · simpa [w] using hM127 hy
          · omega)
    norm_num [w, ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc
  have h103B : 103 ∈ B 7 := by
    have hle := hmin 103 h103 13 h13 (by decide)
    rw [(hB 7 13 h13).mp h13B] at hle
    exact hblock7 103 h103 hle (by decide) (by decide)
  have hn127 : 127 ∉ L := by
    intro h127
    have h127C := Finset.mem_of_mem_filter 127 h127
    have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ C := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have h := hpartial _ hsub
    norm_num [ratio, Finset.prod_insert, Finset.prod_singleton] at h
  have hK : ({7, 13, 103} : Finset ℕ) ⊆ B 7 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hyB 7 h7
    · exact h13B
    · exact h103B
  have htail := hAfter 7 h7 {7, 13, 103} hK 103 (by simp)
    (by intro z hz hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨13, by simp, by decide⟩
        · exact ⟨103, by simp, by decide⟩
        · exact (hne rfl).elim)
    823 8191 (fun t ht hgt => by
      rcases hL t ht with rfl | rfl | rfl | rfl | h
      · omega
      · omega
      · exact (hn31 ht).elim
      · exact (hn127 ht).elim
      · exact h)
    (fun z hz h => (certified_parent_cuts (hnat z hz).2.2).2.2.1 h)
  have hm7 : mass 7 ≤ ratio 7 * ratio 13 * ratio 103 * pathBound 823 := by
    have h := hPbound 7 h7 {7, 13, 103} hK 823 (by decide) htail
    rwa [Finset.prod_insert (by decide : 7 ∉ ({13, 103} : Finset ℕ)),
      Finset.prod_pair (by decide : (13 : ℕ) ≠ 103), ← mul_assoc] at h
  let w := fun y => if y = 3 then ratio 3 * ratio 5 else ratio 7 * ratio 13 * ratio 103 * pathBound 823
  have hc := hproduct {3, 7} w
    (by intro y hy hs; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hL y hy with rfl | rfl | rfl | rfl | h
        · simp
        · simp
        · exact (hn31 hy).elim
        · exact (hn127 hy).elim
        · omega)
    (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> norm_num [w, ratio, pathBound])
    (by intro y hy hs
        rcases hL y hy with rfl | rfl | rfl | rfl | h
        · simp [w, hM3]
        · simpa [w] using hm7
        · exact (hn31 hy).elim
        · exact (hn127 hy).elim
        · omega)
  norm_num [w, ratio, pathBound, Finset.prod_insert, Finset.prod_singleton] at hc

theorem disjoint_classification : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + q ^ n.factorization q → r ∣ 1 + t ^ n.factorization t → q = t) →
    n = 6 ∨ n = 60 ∨ n = 87360 := by
  intro n hn huniq
  obtain ⟨htwo, hsupply, hvaluation⟩ := solution_H1 n hn huniq
  obtain ⟨leaf, hblock, hmersenne, hminimal, hchild, hcap⟩ :=
    solution_H2 n hn.2.ne' htwo hsupply hvaluation huniq
  have hbalance := (HarvestUnitaryProduct.sum_udiv_eq_prod hn.2.ne').symm.trans
    (HarvestUnitaryProduct.sum_udiv_of_isUnitaryPerfect hn).2
  exact solution_H4 n hn htwo hsupply hvaluation huniq
    (cutoff n hn.2.ne' htwo hsupply hvaluation huniq
      leaf hblock hmersenne hminimal hchild hcap hbalance)

private theorem only_one_supplier {n r q t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr₂ : r ≠ 2)
    (hr₁ : n.factorization r = 1) (hq : q ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
    (hqr : r ∣ 1 + q ^ n.factorization q) (htr : r ∣ 1 + t ^ n.factorization t) : q = t := by
  by_contra hne
  let shift := fun p => 1 + p ^ n.factorization p
  have hpair : ({q, t} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hq
    · exact ht
  have hd := Finset.prod_dvd_prod_of_subset _ _ shift hpair
  rw [Finset.prod_pair hne, ← sum_udiv_eq_prod hn.2.ne',
    (sum_udiv_of_isUnitaryPerfect hn).2] at hd
  have hs : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hqr htr).trans hd
  have hc := ((Nat.coprime_primes hr Nat.prime_two).mpr hr₂).pow_left 2
  have hval := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp (hc.dvd_of_dvd_mul_left hs)
  omega

end Erdos1052DisjointShifts

private theorem squarefree_power_bound (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r ≤ 1) : padicValNat 2 n ≤ 6 := by
  have hclass : n = 6 ∨ n = 60 ∨ n = 87360 := by
    apply Erdos1052DisjointShifts.disjoint_classification n hn
    intro r hr q hq t ht hqr htr
    obtain ⟨hr2, hrmem⟩ := Finset.mem_erase.mp hr
    have hp := Nat.prime_of_mem_primeFactors hrmem
    have hlo := (hp.dvd_iff_one_le_factorization hn.2.ne').mp
      (Nat.dvd_of_mem_primeFactors hrmem)
    exact Erdos1052DisjointShifts.only_one_supplier hn hp hr2
      (le_antisymm (hsq r hrmem hr2) hlo) hq ht hqr htr
  rw [← Nat.factorization_def n Nat.prime_two]
  have hnd : ¬ 2 ^ 7 ∣ n := by
    rcases hclass with rfl | rfl | rfl <;> norm_num
  have hle : ¬ 7 ≤ n.factorization 2 := fun h =>
    hnd ((Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  omega

private theorem odd_exponent_at_most_one {n : ℕ} (hn : n ≠ 0)
    (hsq : Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r ≤ 1 := by
  intro r hr hr2
  have hp := Nat.prime_of_mem_primeFactors hr
  rw [← Nat.factorization_def n Nat.prime_two] at hsq
  have htwo : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have hpos := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) htwo
  have hnz : n / 2 ^ n.factorization 2 ≠ 0 := (Nat.div_pos hpos (by positivity)).ne'
  have hf : (n / 2 ^ n.factorization 2).factorization r = n.factorization r := by
    rw [Nat.factorization_div htwo, Finsupp.tsub_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_of_ne hr2, tsub_zero]
  by_contra! h
  have hd : r ^ 2 ∣ n / 2 ^ n.factorization 2 :=
    (hp.pow_dvd_iff_le_factorization hnz).mpr (by rw [hf]; omega)
  exact hp.not_dvd_one (by
    simpa using hsq r (by simpa only [pow_two] using hd))

private theorem unitary_of_product {n : ℕ} (hp : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    Erdos1052.IsUnitaryPerfect n := by
  rw [← HarvestUnitaryProduct.sum_udiv_eq_prod hp.ne',
    HarvestUnitaryProduct.sum_udiv_eq_sum_proper_add hp.ne'] at h
  exact ⟨by omega, hp⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R3_H2_R1.H2 := by
  refine ⟨6, ?_⟩
  intro n h hlarge _ _ _ hsq
  have bound := squarefree_power_bound n (unitary_of_product h.1 h.2) (odd_exponent_at_most_one h.1.ne' hsq)
  exact (hlarge.not_ge bound).elim
