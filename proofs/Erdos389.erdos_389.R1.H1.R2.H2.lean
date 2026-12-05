import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2
import Mathlib

/-!
# Step H2 of Erdos389.erdos_389.R1.H1.R2

If n(n+1)...(n+k-1) divides (n+k)...(n+2k-1), the small-prime valuation inequalities follow at
once from the divisibility. For the smoothness condition, suppose a prime p > B divides k + s
with (n-1)/2 < s <= n-1. Every factor is below p^2, so each valuation counts the multiples of p
in a block of k consecutive integers. Writing k + s = p (t+1), the left block contains t+1
multiples of p and the right block only t, contradicting the divisibility.

The counting lemmas e389_count, e389_val and e389_prod are taken from the merged proof
proofs/Erdos389.erdos_389.R1.H2.lean in open-math-agents by @Salofe.
-/

namespace OMA.Helpers389

theorem e389_count (a k p : ℕ) (ha : 1 ≤ a) :
    ((Finset.range k).filter (fun i => p ∣ a + i)).card = (a - 1 + k) / p - (a - 1) / p := by
  have h := Nat.card_multiples (a - 1 + k) p
  have h0 := Nat.card_multiples (a - 1) p
  rw [Finset.card_filter] at h h0
  rw [Finset.sum_range_add] at h
  rw [Finset.card_filter]
  have e : ∀ i, a - 1 + i + 1 = a + i := fun i => by omega
  simp only [e] at h
  omega

theorem e389_val (p x N : ℕ) (hp : p.Prime) (hx : x ≠ 0) (hxN : x ≤ N) (hN : N < p * p) :
    x.factorization p = if p ∣ x then 1 else 0 := by
  split_ifs with h
  · have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx).mp h
    have h2 : x.factorization p < 2 := by
      by_contra h2
      push Not at h2
      have h3 : p ^ 2 ∣ x := (hp.pow_dvd_iff_le_factorization hx).mpr h2
      have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h3
      rw [sq] at h4
      omega
    omega
  · exact Nat.factorization_eq_zero_of_not_dvd h

theorem e389_prod (a k p N : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hN : a + k - 1 ≤ N)
    (hNp : N < p * p) :
    (∏ i ∈ Finset.range k, (a + i)).factorization p =
      ((Finset.range k).filter (fun i => p ∣ a + i)).card := by
  rw [Nat.factorization_prod (fun i _ => by omega), Finsupp.finsetSum_apply, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact e389_val p (a + i) N hp (by omega) (by omega) hNp

theorem step : OMA.R_Erdos389_erdos_389_R1_H1_R2.H2 := by
  intro n k hn hk hdiv
  have hL : ∏ i ∈ Finset.range k, (n + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have hR : ∏ i ∈ Finset.range k, (n + k + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by omega)
  have hfac := (Nat.factorization_prime_le_iff_dvd hL hR).mpr hdiv
  refine ⟨?_, ?_⟩
  · intro s hs1 hs2 p hp hpk
    by_contra hB
    push Not at hB
    have hpn : n - 1 < p := lt_of_le_of_lt (le_max_left _ _) hB
    have hps : Nat.sqrt (n + 2 * k - 1) < p := lt_of_le_of_lt (le_max_right _ _) hB
    have hpp : n + 2 * k - 1 < p * p := Nat.sqrt_lt.mp hps
    have h := hfac p hp
    rw [e389_prod n k p (n + 2 * k - 1) hp hn (by omega) hpp,
      e389_prod (n + k) k p (n + 2 * k - 1) hp (by omega) (by omega) hpp,
      e389_count n k p hn, e389_count (n + k) k p (by omega)] at h
    have hp0 : 0 < p := hp.pos
    have h0 : (n - 1) / p = 0 := Nat.div_eq_of_lt hpn
    obtain ⟨t, ht⟩ := hpk
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at ht; omega
      · omega⟩
    have e0 : p * (t' + 1) = p * t' + p := by ring
    have e1 : (t' + 1) * p = p * t' + p := by ring
    have e2 : (t' + 1 + 1) * p = p * t' + p + p := by ring
    have e3 : (2 * t' + 1) * p = 2 * (p * t') + p := by ring
    have e4 : (2 * t' + 1 + 1) * p = 2 * (p * t') + p + p := by ring
    rw [e0] at ht
    have d1 : (n - 1 + k) / p = t' + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have d2 : (n + k - 1) / p = t' + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have d3 : (n + k - 1 + k) / p = 2 * t' + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h0, d1, d2, d3] at h
    omega
  · intro p hp _
    have h := hfac p hp
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at h
    exact h

end OMA.Helpers389

theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2.H2 :=
  OMA.Helpers389.step
