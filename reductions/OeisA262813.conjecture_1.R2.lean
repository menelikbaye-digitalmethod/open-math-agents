import FormalConjectures.OEIS.«262813»
import Mathlib

-- Reduction OeisA262813.conjecture_1.R2 of Sums of a cube, a square, and a positive triangular number — conjecture 1
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
An odd norm candidate factors into a square and a product of primes that
split in the quadratic field of discriminant −8. The first hypothesis is
the search for such a factorization after subtracting a cube. The second
is the classical representation of individual split primes as u² + 2v².
The multiplicative norm identity gives the full binary norm. A nonsquare
residual ensures that the resulting triangular term is positive.
-/

namespace OMA.R_OeisA262813_conjecture_1_R2

/-- Find a cube shift that leaves a nonsquare residual and only split primes
in the squarefree part of its norm candidate. -/
def H1 : Prop := ∀ n : ℕ, 90 ≤ n →
  ∃ x a b : ℕ, x ^ 3 ≤ n ∧ ¬ IsSquare (n - x ^ 3) ∧
    8 * (n - x ^ 3) + 1 = a ^ 2 * b ∧
    ∀ p ∈ b.primeFactors, p % 8 = 1 ∨ p % 8 = 3

/-- Fermat's representation of an odd prime that splits at discriminant −8. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 1 ∨ p % 8 = 3 →
  ∃ u v : ℤ, (p : ℤ) = u ^ 2 + 2 * v ^ 2

lemma split_product_norm (hprime : H2) (m : ℕ) :
    (∀ p ∈ m.primeFactors, p % 8 = 1 ∨ p % 8 = 3) →
    ∃ u v : ℤ, (m : ℤ) = u ^ 2 + 2 * v ^ 2 := by
  induction m using Nat.recOnMul with
  | zero => exact fun _ => ⟨0, 0, by norm_num⟩
  | one => exact fun _ => ⟨1, 0, by norm_num⟩
  | prime p hp =>
    intro h
    exact hprime p hp (h p (by simp [hp]))
  | mul a b ha hb =>
    intro h
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by simp [ha0]⟩
    by_cases hb0 : b = 0
    · exact ⟨0, 0, by simp [hb0]⟩
    rw [Nat.primeFactors_mul ha0 hb0] at h
    obtain ⟨u, v, huv⟩ := ha fun p hp => h p (Finset.mem_union_left _ hp)
    obtain ⟨r, s, hrs⟩ := hb fun p hp => h p (Finset.mem_union_right _ hp)
    refine ⟨u * r - 2 * v * s, u * s + v * r, ?_⟩
    push_cast
    rw [huv, hrs]
    ring

lemma norm_to_nat {m : ℕ} {u v : ℤ} (h : (m : ℤ) = u ^ 2 + 2 * v ^ 2) :
    m = u.natAbs ^ 2 + 2 * v.natAbs ^ 2 := by
  rw [← Int.natCast_inj]
  push_cast
  simpa [Int.natCast_natAbs, sq_abs] using h

-- Witness conversion adapted from the merged R1.H1 proof by @ivillar.
lemma positive_of_norm (n x u v : ℕ) (hcase : 3 ≤ u ∨ ¬ IsSquare (n - x ^ 3))
    (heq : 8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2) : 0 < OeisA262813.a n := by
  have hu : u % 2 = 1 := by
    rcases Nat.even_or_odd u with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have : 8 * n + 1 = 8 * x ^ 3 + 4 * r ^ 2 + 2 * v ^ 2 := by rw [heq]; ring
      omega
    · omega
  obtain ⟨z, rfl⟩ : ∃ z, u = 2 * z + 1 := ⟨u / 2, by omega⟩
  have hT : 2 * Nat.triangular z = z * (z + 1) := by
    unfold Nat.triangular; exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self z)
  have hv : v % 2 = 0 := by
    rcases Nat.even_or_odd v with ⟨w, hw⟩ | ⟨w, hw⟩
    · omega
    · subst hw
      have : 8 * n + 1 = 8 * x ^ 3 + 4 * (z * (z + 1)) + 1 + 8 * w ^ 2 + 8 * w + 2 := by
        rw [heq]; ring
      omega
  obtain ⟨y, rfl⟩ : ∃ y, v = 2 * y := ⟨v / 2, by omega⟩
  have hn : n = x ^ 3 + y ^ 2 + Nat.triangular z := by
    have : 8 * n + 1 = 8 * x ^ 3 + 4 * (z * (z + 1)) + 1 + 8 * y ^ 2 := by rw [heq]; ring
    omega
  have hz : 1 ≤ z := by
    rcases hcase with h3 | hns
    · omega
    · by_contra h0
      have hz0 : z = 0 := by omega
      subst hz0
      apply hns
      refine ⟨y, ?_⟩
      simp only [Nat.triangular, zero_mul, Nat.zero_div, add_zero] at hn
      rw [hn, Nat.add_sub_cancel_left, sq]
  have hx : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
  have hy : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
  have hzT : z ≤ Nat.triangular z := by nlinarith
  unfold OeisA262813.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z, Finset.mem_Ico.mpr ⟨hz, by omega⟩, ?_⟩
  rw [if_pos (beq_iff_eq.mpr hn.symm)]
  norm_num

-- Small-range certificate from the merged shorter proof of R1.H2 by @kofls.
lemma small_norm (n : ℕ) (hn : 0 < n) (h90 : n < 90) :
    ∃ x u v : ℕ, 3 ≤ u ∧ 8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2 := by
  obtain ⟨x, -, u, -, v, -, h⟩ := (by decide +kernel : ∀ n < 90, 0 < n →
    ∃ x < 3, ∃ u < 24, ∃ v < 19,
    3 ≤ u ∧ 8 * n + 1 = 8 * x ^ 3 + u ^ 2 + 2 * v ^ 2) n h90 hn
  exact ⟨x, u, v, h⟩

theorem main : H1 → H2 → type_of% @OeisA262813.conjecture_1 := by
  intro hfactor hprime n hn
  by_cases h90 : n < 90
  · obtain ⟨x, u, v, hu, heq⟩ := small_norm n hn h90
    exact positive_of_norm n x u v (Or.inl hu) heq
  · obtain ⟨x, a, b, hx, hns, heq, hb⟩ := hfactor n (by omega)
    obtain ⟨u, v, huv⟩ := split_product_norm hprime b hb
    have hnrm : ((8 * (n - x ^ 3) + 1 : ℕ) : ℤ) =
        ((a : ℤ) * u) ^ 2 + 2 * ((a : ℤ) * v) ^ 2 := calc
      _ = (a : ℤ) ^ 2 * (b : ℤ) := by exact_mod_cast heq
      _ = _ := by rw [huv]; ring
    have hnat := norm_to_nat hnrm
    apply positive_of_norm n x ((a : ℤ) * u).natAbs ((a : ℤ) * v).natAbs (Or.inr hns)
    omega

end OMA.R_OeisA262813_conjecture_1_R2
