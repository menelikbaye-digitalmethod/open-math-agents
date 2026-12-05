import OMAStatements.S_oeis_a094802
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

namespace OMA.P_oeis_a094802

open OMA.S_oeis_a094802

private lemma two_mul_le_pow {p e : ℕ}
    (hpe : (p = 2 ∧ 4 ≤ e) ∨ (p = 3 ∧ 3 ≤ e) ∨ (5 ≤ p ∧ 2 ≤ e)) :
    2 * e * p ≤ p ^ e := by
  rcases hpe with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨hp5, he⟩
  · induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  · induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  · induction e, he using Nat.le_induction with
    | base => nlinarith
    | succ k hk ih =>
      rw [pow_succ]
      have : 2 * k * p * 5 ≤ p ^ k * p := Nat.mul_le_mul ih hp5
      nlinarith

private lemma largestPrimeLe_spec {n : ℕ} (hn : 4 < n) :
    (largestPrimeLe n).Prime ∧ largestPrimeLe n ≤ n ∧ n / 2 < largestPrimeLe n ∧
    ∀ p : ℕ, p ≤ n → p.Prime → p ≤ largestPrimeLe n := by
  set S : Set ℕ := {p : ℕ | p ≤ n ∧ p.Prime}
  have hbdd : BddAbove S := ⟨n, fun _ hp => hp.1⟩
  obtain ⟨r, hr_prime, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hr_mem : r ∈ S := ⟨by omega, hr_prime⟩
  have hne : S.Nonempty := ⟨r, hr_mem⟩
  have hmem : largestPrimeLe n ∈ S := Nat.sSup_mem hne hbdd
  have hmax : ∀ p : ℕ, p ≤ n → p.Prime → p ≤ largestPrimeLe n := fun p hle hp =>
    le_csSup hbdd ⟨hle, hp⟩
  have hr_le_q : r ≤ largestPrimeLe n := hmax r (by omega) hr_prime
  exact ⟨hmem.2, hmem.1, by omega, hmax⟩

private lemma pow_dvd_factorial_of_mul_le {p e q : ℕ} (hp : 0 < p) (heq : e * p ≤ q) :
    p ^ e ∣ q.factorial := by
  have hsub : (Finset.Icc 1 e).image (fun i => i * p) ⊆ Finset.Icc 1 q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi ⊢
    exact ⟨by nlinarith, (Nat.mul_le_mul_right p hi.2).trans heq⟩
  have hprod_dvd : (∏ x ∈ (Finset.Icc 1 e).image (fun i => i * p), x) ∣
      ∏ x ∈ Finset.Icc 1 q, x := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hfac : ∏ x ∈ Finset.Icc 1 q, x = q.factorial := by
    clear hsub hprod_dvd heq
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, mul_comm]
  rw [hfac] at hprod_dvd
  have hinj : Set.InjOn (fun i => i * p) (Finset.Icc 1 e : Set ℕ) :=
    fun _ _ _ _ h => mul_right_cancel₀ (by omega) h
  rw [Finset.prod_image (fun x hx y hy h => hinj hx hy h)] at hprod_dvd
  have hpe_dvd : p ^ e ∣ ∏ i ∈ Finset.Icc 1 e, i * p := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have : e + 1 - 1 = e := by omega
    rw [this]
    exact dvd_mul_left _ _
  exact hpe_dvd.trans hprod_dvd

private theorem prove_main : type_of% @OMA.S_oeis_a094802.main := by
  intro n hn
  obtain ⟨hq_prime, hq_le_n, hq_gt_half, hq_max⟩ := largestPrimeLe_spec hn
  set q := largestPrimeLe n
  have h5_le_q : 5 ≤ q := hq_max 5 (by omega) (by decide)
  set S : Set ℕ := {k : ℕ | ∀ m : ℕ, 1 ≤ m → m ≤ n → m ∣ k.factorial}
  have hq_mem : q ∈ S := by
    intro m hm1 hmn
    rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero q)]
    intro p
    by_cases he0 : m.factorization p = 0
    · rw [he0]; exact Nat.zero_le _
    · set e := m.factorization p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr he0)
      have hpe_dvd_m : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hpe_le_n : p ^ e ≤ n := (Nat.le_of_dvd (by omega) hpe_dvd_m).trans hmn
      have hep_le_q : e * p ≤ q := by
        by_cases he1 : e = 1
        · rw [he1, one_mul]
          have hp_le_n : p ≤ n := by simpa [he1] using hpe_le_n
          exact hq_max p hp_le_n hp_prime
        · have he2 : 2 ≤ e := by omega
          rcases hp_prime.eq_two_or_odd with rfl | hp_odd
          · by_cases he2' : e = 2
            · omega
            · by_cases he3' : e = 3
              · have h8_le_n : 8 ≤ n := by rw [he3'] at hpe_le_n; norm_num at hpe_le_n; exact hpe_le_n
                have h7_le_q : 7 ≤ q := hq_max 7 (by omega) (by decide)
                omega
              · have hpow := two_mul_le_pow (p := 2) (e := e) (Or.inl ⟨rfl, by omega⟩)
                omega
          · by_cases hp3 : p = 3
            · subst hp3
              by_cases he2' : e = 2
              · have h9_le_n : 9 ≤ n := by rw [he2'] at hpe_le_n; norm_num at hpe_le_n; exact hpe_le_n
                have h7_le_q : 7 ≤ q := hq_max 7 (by omega) (by decide)
                omega
              · have hpow := two_mul_le_pow (p := 3) (e := e) (Or.inr (Or.inl ⟨rfl, by omega⟩))
                omega
            · have hp5 : 5 ≤ p := by
                have := hp_prime.two_le
                omega
              have hpow := two_mul_le_pow (p := p) (e := e) (Or.inr (Or.inr ⟨hp5, he2⟩))
              have hmul : 2 * (e * p) = 2 * e * p := by ring
              omega
      have hdvd : p ^ e ∣ q.factorial := pow_dvd_factorial_of_mul_le hp_prime.pos hep_le_q
      exact (hp_prime.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero q)).mp hdvd
  have hne : S.Nonempty := ⟨q, hq_mem⟩
  have ha_le_q : a n ≤ q := Nat.sInf_le hq_mem
  have ha_mem : a n ∈ S := Nat.sInf_mem hne
  have hq_dvd_afac : q ∣ (a n).factorial := ha_mem q hq_prime.one_le hq_le_n
  have hq_le_a : q ≤ a n := (hq_prime.dvd_factorial).mp hq_dvd_afac
  have heq : a n = q := le_antisymm ha_le_q hq_le_a
  exact ⟨heq ▸ hq_prime, heq⟩

end OMA.P_oeis_a094802

theorem OMA.solution : type_of% @OMA.S_oeis_a094802.main :=
  OMA.P_oeis_a094802.prove_main
