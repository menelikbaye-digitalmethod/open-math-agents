import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3

/-!
# Reduction to integer arrays of effective height

The first hypothesis transfers any finite lower bound for the count to an
nonneutral integer array with only Morse equilibria and height at most a
double exponential in the site count.
The second gives a polynomial count in the site count and the double
logarithm of the height.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2
open Arxiv.«2607.27197»
open scoped BigOperators

/-- Dominate any finite equilibrium count using integer data of bounded height. -/
def H1 : Prop :=
  ∃ B e : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    Function.Injective b → (∀ j, p j ≠ 0) →
    ∀ k : ℕ, (k : ℕ∞) ≤ (nondegenerateEquilibria (fun j => (p j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (b j i : ℝ)))).encard →
    ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
      Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
      (∀ x ∈ equilibria (fun j => (q j : ℝ))
        (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))),
        HasNondegenerateHessianAt (potential (fun j => (q j : ℝ))
          (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))) x) ∧
      (∀ j, (q j).natAbs ≤ 2 ^ (2 ^ (B * n ^ e))) ∧
      (∀ j i, (a j i).natAbs ≤ 2 ^ (2 ^ (B * n ^ e))) ∧
      (k : ℕ∞) ≤ (nondegenerateEquilibria (fun j => (q j : ℝ))
        (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))).encard

/-- Count equilibria polynomially in the site count and the height exponent. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (s : ℕ) (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ))),
      HasNondegenerateHessianAt (potential (fun j => (q j : ℝ))
        (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))) x) →
    (∀ j, (q j).natAbs ≤ 2 ^ (2 ^ s)) → (∀ j i, (a j i).natAbs ≤ 2 ^ (2 ^ s)) →
    (nondegenerateEquilibria (fun j => (q j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (a j i : ℝ)))).encard ≤ (C * (n + s + 1)^d : ℕ)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3.H2 := by
  intro htransfer hbound
  obtain ⟨B, e, htransfer⟩ := htransfer
  obtain ⟨C, d, hbound⟩ := hbound
  refine ⟨C * (B + 2)^d, (e + 1) * d, ?_⟩
  intro n hn p b hb hp
  by_contra! hlarge
  let N := C * (B + 2)^d * n^((e + 1) * d)
  have hN : ((N + 1 : ℕ) : ℕ∞) ≤ (nondegenerateEquilibria (fun j => (p j : ℝ))
      (fun j => WithLp.toLp 2 (fun i => (b j i : ℝ)))).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨q, a, ha, hq, hnet, hmorse, hqh, hah, hdom⟩ := htransfer n hn p b hb hp (N + 1) hN
  have hpow : 1 ≤ n^e := Nat.one_le_pow e n hn
  have hne : n^e ≤ n^(e + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right' hn
  have hnn : n ≤ n^(e + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left' hpow
  have hone : 1 ≤ n^(e + 1) := (Nat.succ_le_of_lt hn).trans hnn
  have hs : n + B * n^e + 1 ≤ (B + 2) * n^(e + 1) := by
    calc
      _ ≤ n^(e + 1) + B * n^(e + 1) + n^(e + 1) :=
        Nat.add_le_add (Nat.add_le_add hnn (Nat.mul_le_mul_left B hne)) hone
      _ = _ := by ring
  have hscale : C * (n + B * n^e + 1)^d ≤ N := by
    calc
      _ ≤ C * ((B + 2) * n^(e + 1))^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = N := by simp only [N, mul_pow, pow_mul, Nat.mul_assoc]
  have h := hdom.trans (hbound n hn (B * n^e) q a ha hq hnet hmorse hqh hah)
  exact (Nat.not_succ_le_self N) ((by exact_mod_cast h : N + 1 ≤ _) |>.trans hscale)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R3_H2_R2
