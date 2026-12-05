import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1

import Mathlib

/-!
# Shift-divisible small bases in the relative carry problem

The parent reduction eliminated primes up to 4^d using only digit compression,
without using the divisibility condition p ∣ M(t+1)-1-i. Using shift
divisibility fixes the bottom base-p digit to i and saves a factor of p at each
base. Grouping bases into dyadic blocks bounds the exceptional indices for all
primes satisfying p^(2d) ≤ 4^m, pushing the remaining prime cutoff from 4^d up
to (4^m)^(1/(2d)) ≥ 4^(4d).

The first hypothesis states the elementary counting bound for shift-divisible
indices whose first s base-p digits are below half. The second hypothesis asks
for the relative carry estimate only for primes above the cutoff 4^m < p^(2d).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1_H1_R1

private theorem four_mul_le_four_pow {d : ℕ} (hd : 1 ≤ d) : 4 * d ≤ 4 ^ d := by
  induction d with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · decide
    · have h1 := ih (by omega)
      have h2 : 4 ≤ 4 ^ (n + 1) := by
        calc
          4 = 4 ^ 1 := by decide
          _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ]
      omega

private theorem succ_cube_le_two_pow {d : ℕ} (hd : 12 ≤ d) : (d + 1) ^ 3 ≤ 2 ^ d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction n with
  | zero => decide
  | succ k ih =>
    have hpoly : (k + 1 + 12 + 1) ^ 3 ≤ 2 * (k + 12 + 1) ^ 3 := by
      have hid : 2 * (k + 12 + 1) ^ 3 =
          (k + 1 + 12 + 1) ^ 3 + (k ^ 3 + 36 * k ^ 2 + 426 * k + 1650) := by ring
      omega
    calc
      (k + 1 + 12 + 1) ^ 3 ≤ 2 * (k + 12 + 1) ^ 3 := hpoly
      _ ≤ 2 * 2 ^ (k + 12) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 12) := by rw [← pow_succ']

private theorem prime_lt_two_pow_two_mul {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (h : p ^ (2 * d) ≤ 4 ^ m) : p < 2 ^ (2 * m) := by
  have h4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hsq : p < p ^ 2 := by nlinarith
  have hpow : p ^ 2 ≤ p ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem scale_le_two_pow {C m d : ℕ} (hd_eq : d = (m / 8).sqrt)
    (hD : max 12 (8 * C) ≤ d) : C * m ≤ 2 ^ d := by
  have hlt : m / 8 < (d + 1) ^ 2 := by
    rw [hd_eq, sq]
    exact Nat.lt_succ_sqrt (m / 8)
  have hm : m ≤ 8 * (d + 1) ^ 2 := by omega
  have hC : 8 * C ≤ d + 1 := by omega
  have hcube : (d + 1) ^ 3 ≤ 2 ^ d := succ_cube_le_two_pow (by omega)
  calc
    C * m ≤ C * (8 * (d + 1) ^ 2) := Nat.mul_le_mul_left C hm
    _ = (8 * C) * (d + 1) ^ 2 := by ring
    _ ≤ (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul_right _ hC
    _ = (d + 1) ^ 3 := by ring
    _ ≤ 2 ^ d := hcube

private theorem dilution_shift {M k m L d a e : ℕ} (hd : 1 ≤ d)
    (hscale : 32 * (k + 1) * M * L * m ≤ 2 ^ d)
    (hdense : 4 ^ m ≤ 2 ^ d * (L * a))
    (herr : 2 ^ (2 * d - 1) * e ≤ 4 * (k + 1) * (2 * m) * M * 4 ^ m) :
    2 * e ≤ a := by
  have hpow : 2 * 2 ^ (2 * d - 1) = 2 ^ d * 2 ^ d := by
    rw [← pow_succ', show 2 * d - 1 + 1 = d + d by omega, pow_add]
  have h1 : 2 ^ d * (2 ^ d * e) ≤ 2 ^ d * (16 * (k + 1) * M * L * m * a) := by
    calc
      2 ^ d * (2 ^ d * e) = 2 * (2 ^ (2 * d - 1) * e) := by
        rw [← mul_assoc, ← hpow, mul_assoc]
      _ ≤ 2 * (4 * (k + 1) * (2 * m) * M * 4 ^ m) := Nat.mul_le_mul_left 2 herr
      _ = 16 * (k + 1) * M * m * 4 ^ m := by ring
      _ ≤ 16 * (k + 1) * M * m * (2 ^ d * (L * a)) := Nat.mul_le_mul_left _ hdense
      _ = 2 ^ d * (16 * (k + 1) * M * L * m * a) := by ring
  have h2 : 2 ^ d * e ≤ 16 * (k + 1) * M * L * m * a :=
    Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : 2 ^ d * (2 * e) ≤ 2 ^ d * a := by
    calc
      2 ^ d * (2 * e) = 2 * (2 ^ d * e) := by ring
      _ ≤ 2 * (16 * (k + 1) * M * L * m * a) := Nat.mul_le_mul_left 2 h2
      _ = (32 * (k + 1) * M * L * m) * a := by ring
      _ ≤ 2 ^ d * a := Nat.mul_le_mul_right a hscale
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Counting progression indices with a shift divisor whose first s base-p digits are below half. -/
def H1 : Prop := ∀ (k M m s K : ℕ), k + 1 < M → 1 ≤ s → 1 ≤ K →
    ∀ T : Finset ℕ, T ⊆ Finset.range (4 ^ m) →
    (∀ t ∈ T, ∃ p i : ℕ, i ≤ k ∧ k < p ∧ 2 * (s - 1) ≤ p ∧ p < 2 ^ K ∧ p ^ s ≤ M * 4 ^ m ∧
      p ∣ M * (t + 1) - 1 - i ∧ ∀ j < s, 2 * ((M * (t + 1) - 1) / p ^ j % p) < p) →
    2 ^ (s - 1) * T.card ≤ 4 * (k + 1) * K * M * 4 ^ m

/-- Relative carry estimate restricted to primes above the shift-divisibility cutoff 4^m < p^(2d). -/
def H2 : Prop := ∀ k : ℕ, ∃ L B₀ : ℕ, 0 < L ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ H : ℕ, ∀ m ≥ H,
      let N := fun t : ℕ => M * (t + 1) - 1
      let smooth := fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ N t - i → p ^ 2 ≤ 2 * N t
      let d := (m / 8).sqrt
      (∃ A : Finset ℕ, A ⊆ Finset.range (4 ^ m) ∧ (∀ t ∈ A, smooth t) ∧ 4 ^ m < 2 ^ d * A.card) →
      ∃ J : Finset ℕ, J ⊆ Finset.range (4 ^ m) ∧ (∀ t ∈ J, smooth t) ∧
        (∀ t ∈ J, ∀ p : ℕ, p.Prime → B < p → 4 ^ m < p ^ (2 * d) → p ^ 3 ≤ N t → ∀ i ≤ k,
          p ∣ N t - i → ∃ r : ℕ, p ≤ 2 * ((N t / p ^ r) % p)) ∧
        ∀ A : Finset ℕ, A ⊆ Finset.range (4 ^ m) → (∀ t ∈ A, smooth t) → A.card ≤ L * J.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1.H1 := by
  classical
  intro hshift hhigh k
  obtain ⟨L, B₀, hL, hband⟩ := hhigh k
  refine ⟨2 * L, B₀, by omega, ?_⟩
  intro B hB hB2 hkB M hM hMprime
  obtain ⟨H₀, hstep⟩ := hband B hB hB2 hkB M hM hMprime
  let D := max 12 (8 * (32 * (k + 1) * M * L))
  refine ⟨max H₀ (8 * D ^ 2), ?_⟩
  intro m hm
  dsimp only
  intro hdense
  obtain ⟨A, hAsub, hAsmooth, hAcard⟩ := hdense
  have hstepm := hstep m (le_trans (le_max_left _ _) hm)
  dsimp only at hstepm
  obtain ⟨J, hJsub, hJsmooth, hJhigh, hJcount⟩ := hstepm ⟨A, hAsub, hAsmooth, hAcard⟩
  let N := fun t : ℕ => M * (t + 1) - 1
  let d := (m / 8).sqrt
  let good := fun t : ℕ => ∀ p : ℕ, p.Prime → B < p → 4 ^ d < p → p ^ 3 ≤ N t → ∀ i ≤ k,
    p ∣ N t - i → ∃ r : ℕ, p ≤ 2 * ((N t / p ^ r) % p)
  let E := J.filter (fun t => ¬ good t)
  have hEJ : E ⊆ J := Finset.filter_subset _ _
  have hDle : D ≤ d := by
    apply Nat.le_sqrt.mpr
    have h8D : 8 * D ^ 2 ≤ m := le_trans (le_max_right _ _) hm
    rw [sq] at h8D
    omega
  have hd12 : 12 ≤ d := le_trans (le_max_left _ _) hDle
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 ≤ m := by
    have : 8 * 12 ^ 2 ≤ m := by
      calc
        8 * 12 ^ 2 ≤ 8 * D ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_max_left _ _) 2)
        _ ≤ m := le_trans (le_max_right _ _) hm
    omega
  have hbad : ∀ t ∈ E, ∃ p i : ℕ, i ≤ k ∧ k < p ∧ 2 * (2 * d - 1) ≤ p ∧ p < 2 ^ (2 * m) ∧
      p ^ (2 * d) ≤ M * 4 ^ m ∧ p ∣ M * (t + 1) - 1 - i ∧
      ∀ j < 2 * d, 2 * ((M * (t + 1) - 1) / p ^ j % p) < p := by
    intro t ht
    obtain ⟨htJ, hng⟩ := Finset.mem_filter.mp ht
    dsimp only [good] at hng
    push Not at hng
    obtain ⟨p, hp, hBp, h4d, hcube, i, hik, hdvd, hnodig⟩ := hng
    have hple : p ^ (2 * d) ≤ 4 ^ m := by
      by_contra hbig
      push Not at hbig
      obtain ⟨r, hr⟩ := hJhigh t htJ p hp hBp hbig hcube i hik hdvd
      exact (hnodig r).not_ge hr
    have h4mul : 4 * d ≤ 4 ^ d := four_mul_le_four_pow hd1
    have hlt2m : p < 2 ^ (2 * m) := prime_lt_two_pow_two_mul hp.two_le hd1 hple
    have hfit : p ^ (2 * d) ≤ M * 4 ^ m := hple.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨p, i, hik, by omega, by omega, hlt2m, hfit, hdvd, fun j _ => hnodig j⟩
  have herr := hshift k M m (2 * d) (2 * m) hM (by omega) (by omega) E (hEJ.trans hJsub) hbad
  have hscale : 32 * (k + 1) * M * L * m ≤ 2 ^ d := scale_le_two_pow rfl hDle
  have hmany : 4 ^ m ≤ 2 ^ d * (L * J.card) :=
    hAcard.le.trans (Nat.mul_le_mul_left _ (hJcount A hAsub hAsmooth))
  have hhalf : 2 * E.card ≤ J.card := dilution_shift hd1 hscale hmany herr
  refine ⟨J \ E, Finset.sdiff_subset.trans hJsub,
    fun t ht => hJsmooth t (Finset.mem_sdiff.mp ht).1, ?_, ?_⟩
  · intro t ht
    obtain ⟨htJ, htE⟩ := Finset.mem_sdiff.mp ht
    by_contra hng
    exact htE (Finset.mem_filter.mpr ⟨htJ, hng⟩)
  · intro V hVsub hVsmooth
    have hVcount := hJcount V hVsub hVsmooth
    have hret : J.card ≤ 2 * (J \ E).card := by
      rw [Finset.card_sdiff_of_subset hEJ]
      omega
    calc
      V.card ≤ L * J.card := hVcount
      _ ≤ L * (2 * (J \ E).card) := Nat.mul_le_mul_left L hret
      _ = (2 * L) * (J \ E).card := by ring

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R1_H1_R1
