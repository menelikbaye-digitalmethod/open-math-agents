import Mathlib

namespace OMA.S_arxiv_2409_11131

def Col {P : Type} (lines : Set (Set P)) (x y : P) : Prop :=
  x = y ∨ ∃ l ∈ lines, x ∈ l ∧ y ∈ l

def Polar {P : Type} (lines : Set (Set P)) : Prop :=
  (∀ l ∈ lines, ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  (∀ l ∈ lines, ∀ m ∈ lines, ∀ a ∈ l, a ∈ m →
    ∀ b ∈ l, b ∈ m → a ≠ b → l = m) ∧
  (∀ x, ∃ y, ¬ Col lines x y) ∧
  (∀ x l, l ∈ lines → x ∉ l →
    (∃! y, y ∈ l ∧ Col lines x y) ∨ (∀ y ∈ l, Col lines x y))

abbrev V (K : Type) (d : ℕ) := Fin d → K

def FromForm (K : Type) [Field K] (d : ℕ)
    (singular : Submodule K (V K d) → Prop) : Prop :=
  (∃ Q : QuadraticForm K (V K d),
    (∀ x, Q x = 0 → (∀ y, Q (x + y) - Q x - Q y = 0) → x = 0) ∧
    ∀ S, singular S ↔ ∀ x ∈ S, Q x = 0) ∨
  (∃ (σ : K ≃+* K) (B : V K d → V K d → K),
    (∀ x y z, B (x + y) z = B x z + B y z) ∧
    (∀ x y z, B x (y + z) = B x y + B x z) ∧
    (∀ a x y, B (a • x) y = σ a * B x y) ∧
    (∀ a x y, B x (a • y) = a * B x y) ∧
    (∀ x y, B x y = 0 ↔ B y x = 0) ∧
    (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    ∀ S, singular S ↔ ∀ x ∈ S, ∀ y ∈ S, B x y = 0)

def linePoint {K : Type} [Field K] {d : ℕ} (u v : V K d) :
    Option K → Submodule K (V K d)
  | none => Submodule.span K {v}
  | some t => Submodule.span K {u + t • v}

def ClassicalPolar {P : Type} (lines : Set (Set P)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (d : ℕ)
    (singular : Submodule K (V K d) → Prop),
    FromForm K d singular ∧
    ∃ pts : P ≃ {S : Submodule K (V K d) // Module.finrank K S = 1 ∧ singular S},
    ∀ l, l ∈ lines ↔ ∃ (u v : V K d), LinearIndependent K ![u, v] ∧
      singular (Submodule.span K {u, v}) ∧
      ∃ chart : Option K ↪ P, (∀ t, (pts (chart t)).val = linePoint u v t) ∧
        l = Set.range chart

theorem main : ∀ (P : Type) [Fintype P] [Nonempty P] (lines : Set (Set P)),
    Polar lines → ClassicalPolar lines := by sorry

end OMA.S_arxiv_2409_11131
