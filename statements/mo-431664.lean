import Mathlib

namespace OMA.S_mo_431664

open scoped ContDiff Manifold Topology

abbrev Model (n : ℕ) := Fin n → ℂ
abbrev Form (n : ℕ) (M : Type*) (k : ℕ) :=
  M → Model n → Model n [⋀^Fin k]→L[ℝ] ℂ

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

def SmoothForm {k : ℕ} (a : Form n M k) : Prop :=
  (∀ x : M, ContDiffOn ℝ ∞ (a x) (chartAt (Model n) x).target) ∧
  ∀ (x y t : M), t ∈ (chartAt (Model n) x).source → t ∈ (chartAt (Model n) y).source →
    ∀ v : Fin k → Model n,
      a x ((chartAt (Model n) x) t) v =
        a y ((chartAt (Model n) y) t) (fun i =>
          fderiv ℝ ((chartAt (Model n) y) ∘ (chartAt (Model n) x).symm)
            ((chartAt (Model n) x) t) (v i))

def PureType {k : ℕ} (p q : ℕ) (a : Form n M k) : Prop :=
  ∀ (x : M) (t : Model n), t ∈ (chartAt (Model n) x).target →
    ∀ (z : ℂ) (v : Fin k → Model n),
      a x t (fun i => z • v i) = z ^ p * star z ^ q * a x t v

noncomputable def exterior {k : ℕ} (a : Form n M k) : Form n M (k+1) :=
  fun x => extDeriv (a x)

def Agree {k : ℕ} (a b : Form n M k) : Prop :=
  ∀ (x : M), Set.EqOn (a x) (b x) (chartAt (Model n) x).target

def DDbar (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] : Prop :=
  (∀ (k : ℕ) (a : Form n M k), SmoothForm a →
    (PureType 0 (k+1) (exterior a) ∨ PureType (k+1) 0 (exterior a)) → Agree (exterior a) 0) ∧
  ∀ (m p q : ℕ), p + q = m → ∀ a : Form n M (m+1), SmoothForm a →
    PureType (p+1) (q+1) (exterior a) →
    ∃ (b : Form n M m) (u v : Form n M (m+1)),
      SmoothForm b ∧ PureType p q b ∧ SmoothForm u ∧ PureType (p+1) q u ∧
      SmoothForm v ∧ PureType p (q+1) v ∧ Agree (exterior b) (u+v) ∧
      Agree (exterior u) (-exterior a)

theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℂ, Model n) ∞ M],
    DDbar n M → ∀ a : Form n M 2, SmoothForm a → PureType 0 2 a →
      PureType 1 2 (exterior a) →
        ∃ b c : Form n M 2, SmoothForm b ∧ PureType 1 1 b ∧
          SmoothForm c ∧ PureType 2 0 c ∧ Agree (exterior (a+b+c)) 0 := by sorry

end OMA.S_mo_431664
