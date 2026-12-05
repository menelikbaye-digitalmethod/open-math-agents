import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R4.H1: an unshared odd prime power V p divides 2 n = prod (1 + V s) and is prime to every factor
-- but one, so it divides a single 1 + V y; then V y - 1 is at least 2 (V p - 1). Strong induction on n - V p.

namespace A8Asc

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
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



end A8Asc

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4.H1 := by
  intro n hn V shared edge
  obtain ⟨hpos, hsum⟩ := A8Asc.sum_udiv_of_isUnitaryPerfect hn
  rw [A8Asc.sum_udiv_eq_prod hpos.ne'] at hsum
  have hprod : ∏ s ∈ n.primeFactors, (1 + V s) = 2 * n := hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hVdvd : ∀ s, V s ∣ n := fun s => Nat.ordProj_dvd n s
  have hVle : ∀ s, V s ≤ n := fun s => Nat.le_of_dvd hpos (hVdvd s)
  have hVodd : ∀ s ∈ n.primeFactors.erase 2, Odd (V s) ∧ 3 ≤ V s := by
    intro s hs
    have hs2 := Finset.ne_of_mem_erase hs
    obtain ⟨hsp, hsd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hs)
    have he := hsp.factorization_pos_of_dvd hn0 hsd
    refine ⟨(hsp.odd_of_ne_two hs2).pow, ?_⟩
    have h1 : s ≤ V s := Nat.le_self_pow (by omega) s
    have h2 : 3 ≤ s := by
      have := hsp.two_le
      rcases hsp.eq_two_or_odd' with h | ⟨k, hk⟩
      · exact absurd h hs2
      · omega
    omega
  have step : ∀ p ∈ n.primeFactors.erase 2, ¬ shared p →
      ∃ y ∈ n.primeFactors, y ≠ p ∧ V p ∣ 1 + V y := by
    intro p hp hsh
    have hpf := Finset.mem_of_mem_erase hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpf
    have he := hpp.factorization_pos_of_dvd hn0 hpd
    have h2n : p ∣ ∏ s ∈ n.primeFactors, (1 + V s) := by
      rw [hprod]; exact hpd.mul_left 2
    obtain ⟨y, hy, hpy⟩ := (hpp.prime.dvd_finsetProd_iff _).mp h2n
    have hyp : y ≠ p := by
      intro hyeq
      rw [hyeq] at hpy
      have h1 : p ∣ V p := dvd_pow_self p (by omega)
      have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa [add_comm] using hpy)
      exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)
    refine ⟨y, hy, hyp, ?_⟩
    have hnd : ¬ p ∣ ∏ s ∈ n.primeFactors.erase y, (1 + V s) := by
      intro h
      obtain ⟨s, hs, hps⟩ := (hpp.prime.dvd_finsetProd_iff _).mp h
      exact hsh ⟨y, hy, s, Finset.mem_of_mem_erase hs, (Finset.ne_of_mem_erase hs).symm, hpy, hps⟩
    have hcop : Nat.Coprime (V p) (∏ s ∈ n.primeFactors.erase y, (1 + V s)) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd)
    have hdv : V p ∣ (1 + V y) * ∏ s ∈ n.primeFactors.erase y, (1 + V s) := by
      have hme : (1 + V y) * ∏ s ∈ n.primeFactors.erase y, (1 + V s) =
          ∏ s ∈ n.primeFactors, (1 + V s) :=
        Finset.mul_prod_erase (s := n.primeFactors) (f := fun s => 1 + V s) hy
      rw [hme, hprod]
      exact (hVdvd p).mul_left 2
    exact hcop.dvd_of_dvd_mul_right hdv
  have main : ∀ m, ∀ p ∈ n.primeFactors.erase 2, n - V p = m → ∀ j : ℕ, ∃ k r : ℕ,
      r ∈ n.primeFactors.erase 2 ∧ Relation.ReflTransGen edge (p, j) (r, j + k) ∧
      2 ^ k * (V p - 1) ≤ V r - 1 ∧ ((¬ shared r ∧ V r ∣ 1 + V 2) ∨ shared r) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p hp hm j
      by_cases hsh : shared p
      · exact ⟨0, p, hp, Relation.ReflTransGen.refl, by simp, Or.inr hsh⟩
      obtain ⟨y, hy, hyp, hdvd⟩ := step p hp hsh
      by_cases hy2 : y = 2
      · rw [hy2] at hdvd
        exact ⟨0, p, hp, Relation.ReflTransGen.refl, by simp, Or.inl ⟨hsh, hdvd⟩⟩
      have hyo : y ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hy2, hy⟩
      obtain ⟨⟨a, ha⟩, hp3⟩ := hVodd p hp
      obtain ⟨⟨b, hb⟩, hy3⟩ := hVodd y hyo
      obtain ⟨c, hc⟩ := hdvd
      have hc2 : 2 ≤ c := by
        by_contra hlt
        interval_cases c
        · simp at hc
        · simp at hc; omega
      have hmul : V p * 2 ≤ V p * c := Nat.mul_le_mul_left _ hc2
      have hineq : 2 * (V p - 1) ≤ V y - 1 := by omega
      have hedge : edge (p, j) (y, j + 1) := ⟨rfl, hyo, hsh, ⟨c, hc⟩, hineq⟩
      have hyn := hVle y
      obtain ⟨k', r, hr, hrt, hin, hterm⟩ := ih (n - V y) (by omega) y hyo rfl (j + 1)
      refine ⟨k' + 1, r, hr, ?_, ?_, hterm⟩
      · have hjk : j + 1 + k' = j + (k' + 1) := by omega
        rw [← hjk]
        exact Relation.ReflTransGen.head hedge hrt
      · calc 2 ^ (k' + 1) * (V p - 1) = 2 ^ k' * (2 * (V p - 1)) := by ring
          _ ≤ 2 ^ k' * (V y - 1) := Nat.mul_le_mul_left _ hineq
          _ ≤ V r - 1 := hin
  intro p hp
  obtain ⟨k, r, hr, hrt, hin, hterm⟩ := main _ p hp rfl 0
  refine ⟨k, r, hr, ?_, hin, hterm⟩
  simpa using hrt
