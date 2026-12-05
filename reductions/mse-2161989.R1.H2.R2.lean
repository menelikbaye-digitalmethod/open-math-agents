import OMAReductions.R_mse_2161989_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Pell

/-!
# Prime competitors for the fundamental Pell denominator

The first step bounds how many primes can have a denominator at most B.
Writing a = kp ± 1 in a² − p b² = 1 gives b² = k(kp ± 2).
Each positive b, divisor k of b², and sign determine at most one prime.

The second step concerns the composites left after this count and Bertrand's
postulate. Both tests use primes below the actual radicand, so they also work
when its squarefree part is composite.
-/

namespace OMA.R_mse_2161989_R1_H2_R2

open OMA.S_mse_2161989

def H1 : Prop := ∀ s B : ℕ,
    ((Finset.range s).filter (fun p => p.Prime ∧ f p ≤ B)).card ≤
      2 * ∑ b ∈ Finset.Icc 1 B, (b ^ 2).divisors.card

def H2 : Prop := ∀ s : ℕ, 46 < s → ¬ s.Prime → ¬ IsSquare s →
    (∀ p t : ℕ, p.Prime → 1 < t → s = p * t ^ 2 →
      ¬ (t ∣ f p ∨ ∃ a : ℕ, p * (f p) ^ 2 + 1 = a * a ∧ 2 * a < t ∧ t ∣ 2 * a * f p)) →
    s ≤ 2 * (f s ^ 2 + 2) →
    ((Finset.range s).filter Nat.Prime).card ≤
      2 * ∑ b ∈ Finset.Icc 1 (f s), (b ^ 2).divisors.card →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p


lemma prime_le_sq_add_two {p a b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (h : p * b ^ 2 + 1 = a ^ 2) : p ≤ b ^ 2 + 2 := by
  have hpos := Nat.mul_pos hp.pos (pow_pos hb 2)
  cases a with
  | zero => simp at h
  | succ c =>
    have hc : 0 < c := by
      by_contra! hzero
      have : c = 0 := by omega
      have h' : p * b ^ 2 + 1 = 1 := by rw [this] at h; exact h
      omega
    have hfac : c * (c + 2) = p * b ^ 2 := by nlinarith
    have hdvd : p ∣ c * (c + 2) := hfac ▸ dvd_mul_right _ _
    have hpa : p ≤ c + 2 := by
      rcases hp.dvd_mul.mp hdvd with hd | hd
      · have := Nat.le_of_dvd hc hd
        omega
      · exact Nat.le_of_dvd (by omega) hd
    have hpm : p - 1 ≤ c + 1 := by omega
    have hsq := Nat.pow_le_pow_left hpm 2
    have heq : p - 1 + 1 = p := by have := hp.pos; omega
    have hmul : p * p ≤ p * (b ^ 2 + 2) := by
      nlinarith [congrArg (fun t : ℕ => t ^ 2) heq]
    exact Nat.le_of_mul_le_mul_left hmul hp.pos

lemma f_prime_spec {p : ℕ} (hp : p.Prime) :
    0 < f p ∧ IsSquare (p * f p ^ 2 + 1) := by
  apply Nat.sInf_mem (s := {b : ℕ | 0 < b ∧ IsSquare (p * b ^ 2 + 1)})
  have hns : ¬IsSquare (p : ℤ) := fun h =>
    (Nat.prime_iff_prime_int.mp hp).not_isSquare h
  obtain ⟨v, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < p by exact_mod_cast hp.pos) hns
  refine ⟨v.y.toNat, (by omega : 0 < v.y.toNat), v.x.toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ v.y), Int.toNat_of_nonneg (by omega : 0 ≤ v.x)]
  nlinarith [v.prop_x]

lemma prime_le_f_sq_add_two {p : ℕ} (hp : p.Prime) : p ≤ f p ^ 2 + 2 := by
  obtain ⟨hb, a, ha⟩ := f_prime_spec hp
  exact prime_le_sq_add_two hp hb (by simpa [pow_two] using ha)

lemma exists_prime_competitor {s : ℕ} (h : 2 * (f s ^ 2 + 2) < s) :
    ∃ p < s, p.Prime ∧ f s < f p := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (f s ^ 2 + 2) (by omega)
  refine ⟨p, by omega, hp, ?_⟩
  by_contra! hle
  have := Nat.pow_le_pow_left hle 2
  have := prime_le_f_sq_add_two hp
  omega

theorem main : H1 → H2 → OMA.R_mse_2161989_R1.H2 := by
  intro count residual s hs hcomp hns hdesc
  by_cases hsmall : 2 * (f s ^ 2 + 2) < s
  · obtain ⟨p, hlt, hp, hbest⟩ := exists_prime_competitor hsmall
    exact ⟨p, hp, hlt, hbest⟩
  by_contra! hnone
  have hall (p : ℕ) (hp : p.Prime) (hlt : p < s) : f p ≤ f s := hnone p hp hlt
  have heq : (Finset.range s).filter Nat.Prime =
      (Finset.range s).filter (fun p => p.Prime ∧ f p ≤ f s) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.1, h.2, hall p h.2 h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨p, hp, hlt, hbest⟩ := residual s hs hcomp hns hdesc (by omega)
    (by rw [heq]; exact count s (f s))
  exact (hall p hp hlt).not_gt hbest

end OMA.R_mse_2161989_R1_H2_R2
