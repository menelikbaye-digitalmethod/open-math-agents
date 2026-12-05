import Mathlib

namespace OMA.S_mo_91417

/-- Question about ω-regular languages. Source: https://mathoverflow.net/questions/91417 -/
abbrev Word (A : Type) := ℕ → A

def prepend {A : Type} (u : List A) (x : Word A) : Word A :=
  fun n => if h : n < u.length then u[n] else x (n - u.length)

def Prefixes {A : Type} (L : Set (Word A)) : Language A :=
  {p | ∃ x : Word A, prepend p x ∈ L}

def FinPrefixes {A : Type} (U : Language A) : Language A :=
  {p | ∃ s : List A, p ++ s ∈ U}

def dot {A : Type} (U : Language A) (L : Set (Word A)) : Set (Word A) :=
  {x | ∃ u ∈ U, ∃ y ∈ L, x = prepend u y}

def positive {A : Type} (V : Language A) : Language A := {v | v ∈ V ∧ v ≠ []}

def omega {A : Type} (V : Language A) : Set (Word A) :=
  {x | ∃ b : ℕ → List A, ∃ t : ℕ → Word A,
    t 0 = x ∧ ∀ n, b n ∈ positive V ∧ t n = prepend (b n) (t (n+1))}

/-- An ω-regular expression is a finite union of terms `U V^ω`, with ordinary
regular expressions `U` and `V` represented by their languages. The finite
prefixes are exactly the prefixes of `U (V \ {ε})*`; a term whose period has
no nonempty word contributes no prefixes. -/
theorem main : ∀ {A : Type} {I : Type} [Fintype I] (U V : I → Language A),
    Prefixes (⋃ i, dot (U i) (omega (V i))) =
      {p | ∃ i, (positive (V i)).Nonempty ∧ p ∈ FinPrefixes (U i * KStar.kstar (positive (V i)))} := by
  sorry
end OMA.S_mo_91417
