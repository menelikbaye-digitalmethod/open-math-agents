import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2
import Mathlib.MeasureTheory.Constructions.Pi

/-! Reduce full-span Maxwell counting to lower bounds on the volume of site arrays. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R2

open Arxiv.«2607.27197» MeasureTheory Set
open scoped ENNReal

/-- Realize any finite lower count on a set of independently sampled cube sites
whose logarithmic inverse volume, together with the number of sites, has polynomial cost. -/
def H1 : Prop :=
  ∃ B e : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective b → (∀ i, p i ≠ 0) →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    affineSpan ℝ (Set.range b) = ⊤ →
    ∀ k : ℕ, (k : ℕ∞) ≤ (equilibria p b).encard →
    ∃ (m s : ℕ) (q : Fin m → ℝ), 0 < m ∧ (∀ i, q i ≠ 0) ∧
      m + s + 1 ≤ B * (n + 1)^e ∧
      let μ := Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 3 =>
        (volume : Measure ℝ).restrict (Icc 0 1)))
      (1/2 : ℝ≥0∞)^s ≤ μ {v : Fin m → Fin 3 → ℝ |
        (k : ℕ∞) ≤ (nondegenerateEquilibria q (fun i => WithLp.toLp 2 (v i))).encard}

/-- Bound any lower equilibrium count realized on a set of cube sites of the stated volume. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (m s : ℕ), 0 < m → ∀ (q : Fin m → ℝ), (∀ i, q i ≠ 0) →
    ∀ k : ℕ, (let μ := Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 3 =>
        (volume : Measure ℝ).restrict (Icc 0 1)))
      (1/2 : ℝ≥0∞)^s ≤ μ {v : Fin m → Fin 3 → ℝ |
        (k : ℕ∞) ≤ (nondegenerateEquilibria q (fun i => WithLp.toLp 2 (v i))).encard}) →
      k ≤ C * (m + s + 1)^5

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2.H2 := by
  rintro ⟨B,e,transfer⟩ ⟨C,count⟩
  refine ⟨C * B^5 * 2^(e*5), e*5, ?_⟩
  intro n hn p b hb hp hmorse hspan
  let M := C * B^5 * 2^(e*5) * n^(e*5)
  by_contra! hlarge
  have hsample : ((M + 1 : ℕ) : ℕ∞) ≤ (equilibria p b).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨m,s,q,hm,hq,hcost,hvol⟩ := transfer n hn p b hb hp hmorse hspan (M+1) hsample
  have hn2 : n + 1 ≤ 2*n := by omega
  have hbound : C * (m+s+1)^5 ≤ M := by
    calc
      _ ≤ C * (B * (n+1)^e)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcost _)
      _ = C * B^5 * (n+1)^(e*5) := by simp [mul_pow,pow_mul,Nat.mul_assoc]
      _ ≤ C * B^5 * (2*n)^(e*5) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 _)
      _ = M := by simp [M,mul_pow,Nat.mul_assoc]
  exact Nat.not_succ_le_self M ((count m s hm q hq (M+1) hvol).trans hbound)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R2
