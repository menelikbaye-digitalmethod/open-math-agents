import Mathlib

/-! # Whitney C∞ topology for Riemannian metrics
Source: https://mathoverflow.net/questions/358182

For any bundle projection `π : T → M`, one can restrict the compact-open topology
to any class `P` of sections. For metrics take `T` to be the symmetric two-tensor
bundle and `P` to require smoothness and positive definiteness. The value-only
sets in the paper give the compact-open subbasis, not a Whitney C∞ basis.
-/
namespace OMA.S_mo_358182
open scoped ContDiff

abbrev Sections {M T : Type*} [TopologicalSpace M] [TopologicalSpace T]
    (π : T → M) (P : C(M,T) → Prop) :=
  {s : C(M,T) // Function.RightInverse s π ∧ P s}

def W {M T G : Type*} (sectionMap : G → M → T) (K : Set M) (U : Set T) : Set G :=
  {g | ∀ x ∈ K, sectionMap g x ∈ U}

def lineSection (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (x, f x)

/-- Compact-open interpretation on sections, and failure to control even one
first derivative for smooth positive metrics `f(x) dx²` on the line. -/
theorem main :
    (∀ (M T : Type*) [TopologicalSpace M] [TopologicalSpace T] (π : T → M) (P : C(M,T) → Prop),
      TopologicalSpace.induced (Subtype.val : Sections π P → C(M,T)) ContinuousMap.compactOpen =
        TopologicalSpace.generateFrom (Set.image2 (W (fun g : Sections π P => ⇑g.val))
          {K | IsCompact K} {U | IsOpen U})) ∧
    (∀ q : List (Set ℝ × Set (ℝ × ℝ)),
    (∀ p ∈ q, IsCompact p.1 ∧ IsOpen p.2 ∧ (fun _ : ℝ => (1 : ℝ)) ∈ W lineSection p.1 p.2) →
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      (∀ p ∈ q, f ∈ W lineSection p.1 p.2) ∧ 1 < |deriv f 0|) := by
  sorry
end OMA.S_mo_358182
