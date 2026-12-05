import Mathlib

/-!
# Sieving fixed tuples up to the largest affordable primorial

Source: https://mathoverflow.net/questions/338247
Credit: @romechenko

The fixed-tuple rough count has the usual singular-series asymptotic.
The proposed comparison of the rough count with the prime count is
equivalent to the Hardy–Littlewood asymptotic for that tuple.
For the ordered Goldbach rough count in the question, the length of
the summation interval is the primorial, which enters the main term.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_338247

def primesThrough (z : ℕ) : Finset ℕ :=
  (Finset.range (z + 1)).filter Nat.Prime

def primorial (z : ℕ) : ℕ :=
  ∏ p ∈ primesThrough z, p

def cutoff (x : ℕ) : ℕ :=
  ((primesThrough x).filter fun p => primorial p ≤ x).sup id

def residueCount {k : ℕ} (h : Fin k → ℕ) (p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).image fun i => h i % p).card

def Admissible {k : ℕ} (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → residueCount h p < p

noncomputable def singularSeries {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime then
    (1 - (residueCount h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k else 1

def roughCount {k : ℕ} (h : Fin k → ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun b =>
    ∀ i, Nat.Coprime (b + h i) (primorial (cutoff x))).card

def primeCount {k : ℕ} (h : Fin k → ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun b =>
    ∀ i, (b + h i).Prime ∧ b + h i ≤ x).card

def goldbachRough (n : ℕ) : ℕ :=
  let M := primorial (cutoff n)
  ((Finset.Icc 1 M).filter fun a =>
    a < n ∧ Nat.Coprime a M ∧ Nat.Coprime (n - a) M).card

noncomputable def goldbachProduct (n : ℕ) : ℝ :=
  ∏ p ∈ primesThrough (cutoff n),
    (1 - (if p ∣ n then 1 else 2 : ℝ) / (p : ℝ))

theorem main :
    (∀ (k : ℕ) (hk : 0 < k) (h : Fin k → ℕ),
      h ⟨0, hk⟩ = 0 → StrictMono h → Admissible h →
      let gamma := Real.eulerMascheroniConstant
      let roughMain := fun x : ℕ =>
        singularSeries h * Real.exp (-(k : ℝ) * gamma) * x / (Real.log (Real.log x)) ^ k
      let primeMain := fun x : ℕ => singularSeries h * x / (Real.log x) ^ k
      let factor := fun x : ℕ => ((primesThrough (cutoff x)).card * Real.exp (-gamma)) ^ k
      Tendsto (fun x : ℕ => (roughCount h x : ℝ) / roughMain x) atTop (𝓝 1) ∧
      (Tendsto (fun x : ℕ => (primeCount h x : ℝ) / ((roughCount h x : ℝ) / factor x))
          atTop (𝓝 1) ↔
        Tendsto (fun x : ℕ => (primeCount h x : ℝ) / primeMain x) atTop (𝓝 1))) ∧
    (∀ n : ℕ, 2 ≤ n →
      (goldbachRough n : ℝ) = (primorial (cutoff n) : ℝ) * goldbachProduct n) ∧
    ¬ Tendsto (fun x : ℕ =>
      (goldbachRough (2 * x) : ℝ) / (((2 * x : ℕ) : ℝ) * goldbachProduct (2 * x))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_338247
