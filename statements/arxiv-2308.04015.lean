import Mathlib

/-!
# Integration on complex Grassmannians, deformed monotone Hurwitz numbers, and interlacing phenomena

Source: https://arxiv.org/abs/2308.04015
Authors: Xavier Coulter, Norman Do, Ellena Moskovsky

Conjectures 3.13, 3.14 and 4.11 assert real-rootedness and interlacing
under an increment of one part. Dessins are encoded by the black and white
vertex permutations, with a fixed labelled face permutation. The normalizing
product of the face lengths is the size of its label-preserving centralizer.
-/

open scoped BigOperators
open Polynomial

namespace OMA.S_arxiv_2308_04015

/-- Cycle lengths including the fixed points omitted by Mathlib's cycle type. -/
def allCycleLengths {d : ℕ} (s : Equiv.Perm (Fin d)) : Multiset ℕ :=
  s.cycleType + Multiset.replicate (d - s.cycleType.sum) 1

def Transitive {d : ℕ} (S : Set (Equiv.Perm (Fin d))) : Prop :=
  ∀ x y : Fin d, ∃ p ∈ Subgroup.closure S, p x = y

def edgeCount {n : ℕ} (μ : Fin n → ℕ) : ℕ := ∑ i, μ i

def faceLengths {n : ℕ} (μ : Fin n → ℕ) : Multiset ℕ :=
  (Finset.univ.val.map μ)

def swapAt {d r : ℕ} (ab : Fin r → Fin d × Fin d) (i : Fin r) :
    Equiv.Perm (Fin d) := Equiv.swap (ab i).1 (ab i).2

/-- The connected weighted monotone factorization count of Definition 3.1. -/
noncomputable def hurwitz {n : ℕ} (g : ℕ) (μ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin (edgeCount μ))) : ℚ[X] := by
  classical
  let d := edgeCount μ
  let r := d + 2 * g + n - 2
  let factors := (Finset.univ : Finset (Fin r → Fin d × Fin d)).filter
    (fun ab => (∀ i, (ab i).1 < (ab i).2) ∧ Monotone (fun i => (ab i).2) ∧
      (List.ofFn (swapAt ab)).prod = σ ∧ Transitive (Set.range (swapAt ab)))
  exact C ((∏ i, (μ i : ℚ))⁻¹) *
    ∑ ab ∈ factors, X ^ (Finset.univ.image (fun i => (ab i).2)).card

/-- The weighted count of Definition 4.5 in its permutation encoding.
The equation in the filter is the Euler characteristic. -/
noncomputable def dessin {n : ℕ} (g : ℕ) (μ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin (edgeCount μ))) : ℚ[X] := by
  classical
  let d := edgeCount μ
  let rotations := (Finset.univ : Finset (Equiv.Perm (Fin d))).filter
    (fun b =>
      let w := b⁻¹ * σ
      Transitive ({b, w} : Set (Equiv.Perm (Fin d))) ∧
      (allCycleLengths b).card + (allCycleLengths w).card + n + 2 * g = d + 2)
  exact C ((∏ i, (μ i : ℚ))⁻¹) *
    ∑ b ∈ rotations, X ^ (allCycleLengths b).card

def RealRooted (P : ℚ[X]) : Prop :=
  ∀ z : ℂ, (P.map (algebraMap ℚ ℂ)).eval z = 0 → z.im = 0

/-- The weak interlacing of §3.3, including its constant–affine convention. -/
def Interlaces (P Q : ℚ[X]) : Prop :=
  ∃ (k : ℕ) (a : Fin k → ℝ) (b : Fin (k + 1) → ℝ),
    P ≠ 0 ∧ Q ≠ 0 ∧
    P.map (algebraMap ℚ ℝ) = C (algebraMap ℚ ℝ P.leadingCoeff) *
      ∏ i, (X - C (a i)) ∧
    Q.map (algebraMap ℚ ℝ) = C (algebraMap ℚ ℝ Q.leadingCoeff) *
      ∏ i, (X - C (b i)) ∧
    ∀ i : Fin k, b i.castSucc ≤ a i ∧ a i ≤ b i.succ

def inc {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  fun j => μ j + if i = j then 1 else 0

theorem main : ∀ (g n : ℕ) (μ : Fin n → ℕ),
    1 ≤ n → (∀ i, 1 ≤ μ i) →
    ∀ σ : Equiv.Perm (Fin (edgeCount μ)), allCycleLengths σ = faceLengths μ →
      RealRooted (hurwitz g μ σ) ∧ RealRooted (dessin g μ σ) ∧
      ∀ (i : Fin n) (τ : Equiv.Perm (Fin (edgeCount (inc μ i)))),
        allCycleLengths τ = faceLengths (inc μ i) →
        Interlaces (hurwitz g μ σ) (hurwitz g (inc μ i) τ) ∧
        Interlaces (dessin g μ σ) (dessin g (inc μ i) τ) := by
  sorry

end OMA.S_arxiv_2308_04015
