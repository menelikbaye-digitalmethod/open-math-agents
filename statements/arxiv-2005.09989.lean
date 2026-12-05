import Mathlib

/-! The uniqueness question in Section 5 of arXiv:2005.09989,
for the terminal-constrained impulse-control equation (4.16). -/

open Set
open scoped NNReal

namespace OMA.S_arxiv_2005_09989

structure Data (E : Type*) where
  T : ℝ
  D : Set E
  K : Set E
  f : ℝ × E → E
  g : ℝ × E → ℝ
  h : E → ℝ
  cost : ℝ → E → E → ℝ

def Data.timeSpace {E : Type*} (P : Data E) : Set (ℝ × E) :=
  Icc 0 P.T ×ˢ univ

def Data.interiorTime {E : Type*} (P : Data E) : Set (ℝ × E) :=
  Ico 0 P.T ×ˢ univ

def IsCone {E : Type*} [SMul ℝ E] (s : Set E) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x ∈ s, r • x ∈ s

def Admissible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Data E) : Prop :=
  0 < P.T ∧ IsOpen P.D ∧ Convex ℝ P.D ∧ P.D.Nonempty ∧ P.D ≠ univ ∧
  IsClosed P.K ∧ Convex ℝ P.K ∧ 0 ∈ P.K ∧ IsCone P.K ∧
  ((Bornology.IsBounded P.D ∧ P.K = univ) ∨ IsCone P.D) ∧
  (∀ x, ∃ ξ ∈ P.K, x + ξ ∈ P.D) ∧
  ContinuousOn P.f P.timeSpace ∧ ContinuousOn P.g P.timeSpace ∧ Continuous P.h ∧
  ContinuousOn (fun a : ℝ × E × E => P.cost a.1 a.2.1 a.2.2)
    (Icc 0 P.T ×ˢ univ ×ˢ P.K) ∧
  (∀ x ∉ P.D, ∃ ξ ∈ P.K, x + ξ ∈ P.D ∧ P.h (x + ξ) + P.cost P.T x ξ < P.h x) ∧
  ∃ L μ δ β ℓ₀ δ₀ : ℝ, 0 < L ∧ 0 < μ ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
    0 < ℓ₀ ∧ 0 < δ₀ ∧
    ∃ α₀ α : ℝ → ℝ, ContinuousOn α₀ (Icc 0 P.T) ∧ ContinuousOn α (Icc 0 P.T) ∧
      AntitoneOn α₀ (Icc 0 P.T) ∧ AntitoneOn α (Icc 0 P.T) ∧
      (∀ t ∈ Icc 0 P.T, 0 < α₀ t ∧ 0 < α t) ∧
      (∀ t ∈ Icc 0 P.T, ‖P.f (t, 0)‖ ≤ L) ∧
      (∀ t ∈ Icc 0 P.T, ∀ x y, ‖P.f (t, x) - P.f (t, y)‖ ≤ L * ‖x - y‖) ∧
      (∀ t ∈ Icc 0 P.T, ∀ x, 0 ≤ P.g (t, x) ∧ P.g (t, x) ≤ L * (1 + ‖x‖ ^ (μ + δ)) ∧
        0 ≤ P.h x ∧ P.h x ≤ L * (1 + ‖x‖ ^ (μ + δ))) ∧
      (∀ t ∈ Icc 0 P.T, ∀ x y,
        |P.g (t, x) - P.g (t, y)| ≤ L * (1 + max (‖x‖ ^ μ) (‖y‖ ^ μ)) * ‖x - y‖ ^ δ ∧
        |P.h x - P.h y| ≤ L * (1 + max (‖x‖ ^ μ) (‖y‖ ^ μ)) * ‖x - y‖ ^ δ) ∧
      (∀ t ∈ Icc 0 P.T, ∀ x ξ, ξ ∈ P.K →
        ℓ₀ + α₀ t * ‖ξ‖ ^ β ≤ P.cost t x ξ ∧ P.cost t x ξ ≤ L + α t * ‖ξ‖ ^ β) ∧
      (∀ t ∈ Icc 0 P.T, ∀ x y ξ, ξ ∈ P.K →
        |P.cost t x ξ - P.cost t y ξ| ≤ L * (1 + max (‖x‖ ^ μ) (‖y‖ ^ μ)) * ‖x - y‖ ^ δ) ∧
      (∀ t ∈ Icc 0 P.T, ∀ x ξ η, ξ ∈ P.K → η ∈ P.K →
        δ₀ ≤ min (P.cost t x ξ + P.cost t (x + ξ) η)
          (P.cost t x η + P.cost t (x + η) ξ) - P.cost t x (ξ + η)) ∧
      (∀ t ∈ Icc 0 P.T, ∀ t' ∈ Icc 0 P.T, t ≤ t' → ∀ x ξ, ξ ∈ P.K →
        P.cost t x ξ - L * |t - t'| ≤ P.cost t' x ξ ∧ P.cost t' x ξ ≤ P.cost t x ξ)

def impulseCosts {E : Type*} [Add E] (P : Data E) (V : ℝ × E → ℝ) (a : ℝ × E) :
    Set ℝ := (fun ξ => V (a.1, a.2 + ξ) + P.cost a.1 a.2 ξ) '' P.K

def terminalCosts {E : Type*} [TopologicalSpace E] [Add E] (P : Data E) (x : E) :
    Set ℝ :=
  ((fun ξ => P.h (x + ξ) + P.cost P.T x ξ) '' {ξ ∈ P.K | x + ξ ∈ closure P.D}) ∪
    {r | x ∈ closure P.D ∧ r = P.h x}

noncomputable def testValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Data E) (V φ : ℝ × E → ℝ) (a : ℝ × E) : ℝ :=
  min (fderiv ℝ φ a (1, P.f a) + P.g a) (sInf (impulseCosts P V a) - V a)

def IsSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Data E) (V : ℝ × E → ℝ) : Prop :=
  ContinuousOn V P.timeSpace ∧
  LocallyLipschitzOn P.timeSpace V ∧
  (∀ x, IsLeast (terminalCosts P x) (V (P.T, x))) ∧
  (∀ a ∈ P.interiorTime, (∃ m, IsLeast (impulseCosts P V a) m) ∧
    ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ →
      (IsLocalMaxOn (V - φ) P.interiorTime a → 0 ≤ testValue P V φ a) ∧
      (IsLocalMinOn (V - φ) P.interiorTime a → testValue P V φ a ≤ 0))

def Uniqueness : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Data E), Admissible P →
      ∀ V U, IsSolution P V → IsSolution P U → EqOn V U P.timeSpace

theorem main : Uniqueness := by sorry

end OMA.S_arxiv_2005_09989
