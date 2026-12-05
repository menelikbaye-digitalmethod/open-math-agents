import OMAStatements.S_arxiv_2306_09842
import Mathlib

-- Identity (4) of arXiv:2306.09842. The divisor sum is a Dirichlet convolution of two
-- multiplicative functions, so it is multiplicative. Writing n = p^a m with p not dividing m
-- reduces the claim to the prime power case, a telescoping identity for
-- S_a = sum_{j <= a} A^(a-j) B^j with A = psi(p), B = phi(p) p^(k-1).

namespace OMA.Proof_arxiv_2306_09842

open Finset ArithmeticFunction

variable {R : Type*} [CommRing R]

/-- A monoid hom on the naturals as an arithmetic function. -/
noncomputable def toAF (f : ℕ →* R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

theorem toAF_apply (f : ℕ →* R) {n : ℕ} (hn : n ≠ 0) : toAF f n = f n := by
  simp [toAF, hn]

theorem toAF_mult (f : ℕ →* R) : (toAF f).IsMultiplicative := by
  refine ⟨by simp [toAF], ?_⟩
  intro m n _
  by_cases hm : m = 0
  · simp [toAF, hm]
  by_cases hn : n = 0
  · simp [toAF, hn]
  simp [toAF, hm, hn]

/-- The plain convolution sum. -/
noncomputable def s (ψ g : ℕ →* R) (n : ℕ) : R := ∑ d ∈ n.divisors, ψ (n / d) * g d

theorem s_eq (ψ g : ℕ →* R) (n : ℕ) : s ψ g n = (toAF ψ * toAF g) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => toAF ψ a * toAF g b)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.mem_divisors.1 hd
  have h1 : d ≠ 0 := fun h => hd'.2 (by simpa [h] using hd'.1)
  have h2 : n / d ≠ 0 := by
    intro h
    exact hd'.2 (by rw [← Nat.div_mul_cancel hd'.1, h, zero_mul])
  rw [toAF_apply ψ h2, toAF_apply g h1]

theorem s_mul (ψ g : ℕ →* R) {a b : ℕ} (h : a.Coprime b) :
    s ψ g (a * b) = s ψ g a * s ψ g b := by
  simp only [s_eq]
  exact ((toAF_mult ψ).mul (toAF_mult g)).map_mul_of_coprime h

theorem s_pow (ψ g : ℕ →* R) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    s ψ g (p ^ a) = ∑ j ∈ range (a + 1), ψ p ^ (a - j) * g p ^ j := by
  rw [s, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Nat.pow_div hj' hp.pos, map_pow, map_pow]

theorem geom (A B : R) (a : ℕ) :
    (∑ j ∈ range (a + 2), A ^ (a + 1 - j) * B ^ j) =
      A * (∑ j ∈ range (a + 1), A ^ (a - j) * B ^ j) + B ^ (a + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show a + 1 - j = (a - j) + 1 by omega]
    ring
  · simp

theorem key (ψ g : ℕ →* R) (n p : ℕ) (hp : p.Prime) (hn : 0 < n) :
    s ψ g (n * p) + ψ p * g p * (if p ∣ n then s ψ g (n / p) else 0) =
      (ψ p + g p) * s ψ g n := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hc : ∀ e, (p ^ e).Coprime m := fun e =>
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [show p ^ a * m * p = p ^ (a + 1) * m by ring, s_mul ψ g (hc _), s_mul ψ g (hc _)]
  cases a with
  | zero =>
    have h1 : ¬ p ∣ p ^ 0 * m := by simpa using hm
    rw [if_neg h1, s_pow ψ g hp, s_pow ψ g hp]
    simp [Finset.sum_range_succ]
  | succ b =>
    have h1 : p ∣ p ^ (b + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
    have h2 : p ^ (b + 1) * m / p = p ^ b * m := by
      rw [pow_succ, mul_assoc, mul_comm p m, ← mul_assoc]
      exact Nat.mul_div_cancel _ hp.pos
    rw [if_pos h1, h2, s_mul ψ g (hc _), s_pow ψ g hp, s_pow ψ g hp, s_pow ψ g hp]
    have e1 := geom (ψ p) (g p) (b + 1)
    have e2 := geom (ψ p) (g p) b
    linear_combination s ψ g m * e1 - g p * s ψ g m * e2

theorem main_proof (ψ φ : ℕ →* R) (k n p : ℕ) (hp : p.Prime) (hn : 0 < n) :
    OMA.S_arxiv_2306_09842.sigma ψ φ k (n * p) +
        ψ p * φ p * (p : R) ^ (k - 1) *
          (if p ∣ n then OMA.S_arxiv_2306_09842.sigma ψ φ k (n / p) else 0) =
      (ψ p + φ p * (p : R) ^ (k - 1)) * OMA.S_arxiv_2306_09842.sigma ψ φ k n := by
  let g : ℕ →* R := φ * ((Nat.castRingHom R : ℕ →* R) ^ (k - 1))
  have hg : ∀ d, g d = φ d * (d : R) ^ (k - 1) := fun d => by simp [g]
  have hs : ∀ m, OMA.S_arxiv_2306_09842.sigma ψ φ k m = s ψ g m := fun m => by
    simp only [OMA.S_arxiv_2306_09842.sigma, s, hg, mul_assoc]
  have := key ψ g n p hp hn
  simp only [hs]
  rw [hg] at this
  linear_combination this

end OMA.Proof_arxiv_2306_09842

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09842.main := by
  intro R _ ψ φ k n p hp hn
  exact OMA.Proof_arxiv_2306_09842.main_proof ψ φ k n p hp hn
