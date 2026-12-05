import OMAReductions.R_Erdos727_erdos_727_R1
import Mathlib

namespace OMA.R_Erdos727_erdos_727_R1_H4_R2

open Finset

private theorem window_sum_bound {n k p : ℕ} (hp : p.Prime)
    (hpow : p^(k+1) ∣ n+k+1) :
    (∏ i ∈ Icc 1 k, (n+i)).factorization p ≤ k*k := by
  have hpos (i : ℕ) (hi : i ∈ Icc 1 k) : n+i ≠ 0 := by
    have := (mem_Icc.mp hi).1
    omega
  rw [Nat.factorization_prod_apply hpos]
  calc
    _ ≤ ∑ _i ∈ Icc 1 k, k := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      by_contra! h
      have hd := (hp.pow_dvd_iff_le_factorization (hpos i hi)).mpr h
      have diff : p^(k+1) ∣ (n+k+1)-(n+i) := Nat.dvd_sub hpow hd
      have hl := Nat.le_of_dvd (by omega : 0 < (n+k+1)-(n+i)) diff
      have hg : k+1 < p^(k+1) := Nat.lt_pow_self hp.one_lt
      omega
    _ = k*k := by simp

private theorem enough_small_carries {n k p : ℕ} (hp : p.Prime)
    (hperiod : p^(2*k+2+2*(k*k)) ∣ n+k+1) :
    2*(∏ i ∈ Icc 1 k, (n+i)).factorization p ≤
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun j => p^j ≤ 2*(n % p^j))).card := by
  have hvers (j : ℕ) (hj : j ≤ 2*k+2+2*(k*k)) : p^j ∣ n+k+1 :=
    (pow_dvd_pow p hj).trans hperiod
  have hv := window_sum_bound hp (hvers (k+1) (by omega))
  let I := Ico (2*k+2) (2*k+2+2*(k*k))
  have hcard : I.card = 2*(k*k) := by simp [I]
  have hsub : I ⊆ (Ico 1 (Nat.log p (2*n)+1)).filter (fun j => p^j ≤ 2*(n % p^j)) := by
    intro j hj
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hj
    have hq := hvers j hhi.le
    have hd : p^j ∣ n % p^j + (k+1) := by
      have hzero : n+(k+1) ≡ 0 [MOD p^j] :=
        Nat.modEq_zero_iff_dvd.mpr (by simpa only [Nat.add_assoc] using hq)
      exact Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq n (p^j)).add_right (k+1)).trans hzero)
    have lb := Nat.le_of_dvd (Nat.succ_pos (n % p^j+k)) hd
    have hg : j < p^j := Nat.lt_pow_self hp.one_lt
    have hcarry : p^j ≤ 2*(n % p^j) := by omega
    have hlim := Nat.le_log_of_pow_le hp.one_lt
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hcarry⟩
  exact (Nat.mul_le_mul_left 2 hv).trans (hcard ▸ card_le_card hsub)

private theorem unique_factor {n k p i : ℕ} (hpk : k < p) (hi : i ∈ Icc 1 k)
    (hd : p ∣ n+i) : (∏ j ∈ Icc 1 k, (n+j)).factorization p = (n+i).factorization p := by
  rw [Nat.factorization_prod_apply (fun j hj => by
    have := (mem_Icc.mp hj).1
    omega)]
  apply sum_eq_single i
  · intro j hj hji
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have heq : n+j ≡ n+i [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
    exact hji ((Nat.ModEq.add_left_cancel' n heq).eq_of_lt_of_lt
      ((mem_Icc.mp hj).2.trans_lt hpk) ((mem_Icc.mp hi).2.trans_lt hpk))
  · exact fun h => False.elim (h hi)

/-- Arbitrarily long runs in the set of positive integers dividing their
own central binomial coefficient. Only one run is requested per length. -/
def H1 : Prop := ∀ L : ℕ, ∃ r : ℕ,
  ∀ m ∈ Icc (r+1) (r+L), m ∣ m.centralBinom

/-- Change of valuation under a shift shorter than half the prime.
The central binomial recurrence gives this by counting the unique
multiple of p in the denominator and none among the odd numerators. -/
def H2 : Prop := ∀ n i p : ℕ, p.Prime → 0 < i → 2*i < p → p ∣ n+i →
  n.centralBinom.factorization p =
    (n+i).factorization p + (n+i).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos727_erdos_727_R1.H4 := by
  classical
  intro runs shift k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  let E := 2*k+2+2*(k*k)
  let D := (2*k).factorial^E
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  obtain ⟨r,hr⟩ := runs (B+2*k+D+4)
  let a := r+B+k+2
  let z := D*(a/D)+D
  let n := z-(k+1)
  have hmod := Nat.mod_lt a hD
  have hz : a < z ∧ z ≤ a+D := by
    have := Nat.mod_add_div a D
    dsimp only [z]
    omega
  have hz' : n+k+1=z := by dsimp only [n,a] at *; omega
  have hn : B < n ∧ r < n ∧ n+k ≤ r+(B+2*k+D+4) := by
    dsimp only [a] at hz
    omega
  refine ⟨n, ?_, hn.1⟩
  apply OMA.R_Erdos727_erdos_727_R1.dvd_of_carries
  intro p hpW
  have hp := Nat.prime_of_mem_primeFactors hpW
  by_cases hs : p ≤ 2*k
  · apply enough_small_carries hp
    have hd : p^E ∣ D := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hs) E
    rw [hz']
    exact hd.trans (dvd_add (Nat.dvd_mul_right _ _) (dvd_refl _))
  · obtain ⟨i,hi,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp
        (Nat.dvd_of_mem_primeFactors hpW)
    have hu := unique_factor (by omega : k < p) hi hdiv
    have hself := hr (n+i) (mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega,
      by have := (mem_Icc.mp hi).2; omega⟩)
    have hpos : n+i ≠ 0 := by have := (mem_Icc.mp hi).1; omega
    have hcb : (n+i).centralBinom ≠ 0 := (Nat.centralBinom_pos _).ne'
    have hv := (Nat.factorization_le_iff_dvd hpos hcb).mpr hself p
    have hh := shift n i p hp (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hdiv
    rw [← OMA.R_Erdos727_erdos_727_R1.kummer n p hp, ← Nat.centralBinom_eq_two_mul_choose, hu]
    omega

end OMA.R_Erdos727_erdos_727_R1_H4_R2
