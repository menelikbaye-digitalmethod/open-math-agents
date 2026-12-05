import Mathlib

/-! # Extension of a sequence of complete embeddings
https://mathoverflow.net/questions/405000

Counterexample in the atomic Boolean-completion presentation. Each factor consists of the nonempty subsets of Bool (two atoms and a top). In any product the total bit assignments give dense atoms, so its completion is the powerset of assignments. Q consists of the singletons in the powerset of the eventually-false sequences. Restriction to a finite prefix induces a complete Boolean embedding by inverse image. Over a finite-stage generic atom the quotient is the relative algebra below its image (the powerset of the fiber); we exhibit its closed dense singleton forcing. -/
namespace OMA.S_mo_405000
open Set
abbrev P := {s : Set Bool // s.Nonempty}
abbrev EZ := {x : ℕ → Bool // ∃ N : ℕ, ∀ n ≥ N, x n = false}
def pref (n : ℕ) (x : EZ) : Fin n → Bool := fun i => x.1 i
abbrev stage (n : ℕ) := CompleteLatticeHom.setPreimage (pref n)
def trunc {m n : ℕ} (h : m ≤ n) (x : Fin n → Bool) : Fin m → Bool := fun i => x (i.castLE h)
abbrev Atoms {X : Type} (s : Set X) := {t : Set X // ∃ x ∈ s, t = {x}}
def ClosedInf (X : Type) [PartialOrder X] := ∀ f : ℕ → X, Antitone f → ∃ p, IsGLB (range f) p

theorem main : ClosedInf P ∧ ClosedInf (Atoms (univ : Set EZ)) ∧
  (∀ (I : Type) (p : I → P), ∃ x : I → Bool, ∀ i, x i ∈ (p i).1) ∧
  (∀ n, Function.Injective (stage n)) ∧
  (∀ {m n} (h : m ≤ n) (s : Set (Fin m → Bool)), stage n (trunc h ⁻¹' s) = stage m s) ∧
  (∀ n (a : Fin n → Bool), let c := stage n {a}; ClosedInf (Atoms c) ∧
    ∀ t : Set EZ, t.Nonempty → t ⊆ c → ∃ p : Atoms c, p.1 ⊆ t) ∧
  ¬ ∃ F : CompleteLatticeHom (Set (ℕ → Bool)) (Set EZ), Function.Injective F ∧
    ∀ n (s : Set (Fin n → Bool)), F ((fun (x : ℕ → Bool) (i : Fin n) => x i) ⁻¹' s) = stage n s := by sorry
end OMA.S_mo_405000
