import OMAReductions.R_arxiv_2512_22413_R1
import Mathlib

namespace OMA.P_arxiv_2512_22413_R1_H1

/-- Trial division: `noDivFrom p fuel d` checks that no `m` with `d ≤ m`, `m * m ≤ p`
(and `m < d + fuel`) divides `p`. -/
def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && noDivFrom p fuel (d + 1))

/-- A Boolean primality test by trial division up to the square root. -/
def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && noDivFrom p p 2

theorem noDivFrom_sound (p : ℕ) :
    ∀ fuel d, noDivFrom p fuel d = true →
      ∀ m, d ≤ m → m < d + fuel → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ m h1 h2; omega
  | succ k ih =>
    intro d h m hdm hmk hmp hdiv
    simp only [noDivFrom] at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with heq | hlt'
      · subst heq
        exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt' (by omega) hmp hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmf := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 := hmf.two_le
  have hlt : p.minFac < p := (Nat.not_prime_iff_minFac_lt h2).mp hnp
  exact noDivFrom_sound p p 2 hnd p.minFac hm2 (by omega) (by nlinarith [hsq]) (Nat.minFac_dvd p)

/-- The whole finite range as one Boolean computation. -/
def checkAll : Bool :=
  (List.range 61).all fun n => decide (n < 2) ||
    (List.range (n + 1)).all fun i => decide (i < 1) ||
      (List.range (n + 1)).any fun j => decide (1 ≤ j) && isPrimeB (n * (n - i) + j)

theorem checkAll_true : checkAll = true := by decide +kernel

end OMA.P_arxiv_2512_22413_R1_H1

open OMA.P_arxiv_2512_22413_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2512_22413_R1.H1 := by
  intro n hn2 hn60 i hi1 hin
  have h := checkAll_true
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at h
  rcases h n (by omega) with h | h
  · omega
  rcases h i (by omega) with h | h
  · omega
  obtain ⟨j, hj, hj1, hp⟩ := h
  exact ⟨j, hj1, by omega, isPrimeB_sound _ hp⟩
