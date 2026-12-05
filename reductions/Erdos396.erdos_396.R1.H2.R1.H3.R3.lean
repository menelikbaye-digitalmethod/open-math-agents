import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

/-!
A density criterion for the propagation step of Erdős 396.

Credit: @Rexarrior. The large-prime transport argument adapts
@PianothShaveck, open-math-agents PR 40765.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3

open scoped Classical

private theorem hit {a L p : ℕ} (hp : p.Prime)
    (h : p ∣ (a+L).descFactorial L) : ∃ i < L, p ∣ a+i+1 := by
  induction L with
  | zero => simp [hp.not_dvd_one] at h
  | succ L ih =>
    change p ∣ (a+L+1).descFactorial (L+1) at h
    rw [Nat.succ_descFactorial_succ] at h
    obtain h | h := hp.dvd_mul.mp h
    · exact ⟨L, by omega, h⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, by omega, hd⟩

private theorem transport {a L p : ℕ} (hp : p.Prime) (hL : L < p)
    (h : ∀ i < L, a+i+1 ∣ (a+i+1).centralBinom) :
    ((a+L).descFactorial L).factorization p ≤ (a+L).centralBinom.factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    change ((a+L+1).descFactorial (L+1)).factorization p ≤ (a+L+1).centralBinom.factorization p
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', Finsupp.add_apply]
    by_cases hd : p ∣ a+L+1
    · have hh : ¬ p ∣ (a+L).descFactorial L := by
        intro hv
        obtain ⟨i, hi, hd'⟩ := hit hp hv
        have := Nat.le_of_dvd (show 0 < (a+L+1)-(a+i+1) by omega) (Nat.dvd_sub hd hd')
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hh, Nat.add_zero]
      exact (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_ne_zero _)).mpr
        (h L (by omega)) p
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.zero_add]
      apply le_trans (ih (by omega) (fun i hi => h i (by omega)))
      have hc : (a+L).centralBinom ∣ (a+L+1) * (a+L+1).centralBinom := by
        rw [Nat.succ_mul_centralBinom_succ]
        exact dvd_mul_left _ _
      have ht := (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero _)
        (mul_ne_zero (show a+L+1 ≠ 0 by omega) (Nat.centralBinom_ne_zero _))).mpr hc p
      simpa [Nat.factorization_mul (show a+L+1 ≠ 0 by omega) (Nat.centralBinom_ne_zero _),
        Nat.factorization_eq_zero_of_not_dvd hd] using ht

/-- Positive upper density of length-L strings in the set of self-dividing indices. -/
def H1 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k+2),
        a+i+1 ∣ (a+i+1).centralBinom).card

/-- For each fixed length the obstruction at primes up to the window length
has asymptotic density zero, with no restriction on the starting index. -/
def H2 : Prop := ∀ L d : ℕ, 0 < d → ∃ M : ℕ, ∀ N ≥ M,
    d * ((Finset.range N).filter fun a => ∃ p ∈ Finset.range (L+1), p.Prime ∧
      (a+L).centralBinom.factorization p < ((a+L).descFactorial L).factorization p).card < N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1.H3 := by
  intro h1 h2 k hk hw
  obtain ⟨d, hd, hf⟩ := h1 k hk hw
  obtain ⟨M, hm⟩ := h2 (k+2) d hd
  obtain ⟨N, hN, hcount⟩ := hf M
  obtain ⟨a, ha, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (hm N hN) hcount))
  simp only [Finset.mem_filter] at ha hb
  obtain ⟨haN, hs⟩ := ha
  let L := k+2
  refine ⟨a+L, (Nat.factorization_prime_le_iff_dvd
    (Nat.descFactorial_pos.mpr (show L ≤ a+L by omega)).ne' (Nat.centralBinom_ne_zero _)).mp ?_⟩
  intro p hp
  by_cases hl : L < p
  · exact transport hp hl (fun i hi => hs i (Finset.mem_range.mpr hi))
  · apply le_of_not_gt
    intro hbad
    exact hb ⟨haN, p, Finset.mem_range.mpr (by change p < L+1; omega),
      hp, hbad⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
