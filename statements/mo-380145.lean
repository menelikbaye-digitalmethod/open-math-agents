import Mathlib

/-!
# The obstruction to adjoining inverse normal forms in the automatic structure on ℤ²

Source: https://mathoverflow.net/questions/380145

The proposed construction retains the shortlex normal forms and adjoins their inverses.
Allow the identity letters added at both ends by the construction. On the free abelian
group of rank two, any such word language prevents the equality multiplier from
being recognized by a finite automaton reading the two words synchronously.
-/

namespace OMA.S_mo_380145

inductive Letter
  | a | aInv | b | bInv | one
  deriving DecidableEq

def Letter.inv : Letter → Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b
  | .one => .one

def Letter.value : Letter → ℤ × ℤ
  | .a => (1, 0)
  | .aInv => (-1, 0)
  | .b => (0, 1)
  | .bInv => (0, -1)
  | .one => (0, 0)

def wordValue (w : List Letter) : ℤ × ℤ := (w.map Letter.value).sum

def power (pos neg : Letter) (k : ℤ) : List Letter :=
  List.replicate k.natAbs (if 0 ≤ k then pos else neg)

def normalForm (m n : ℤ) : List Letter :=
  [.one] ++ power .a .aInv m ++ power .b .bInv n ++ [.one]

def inverseWord (w : List Letter) : List Letter := w.reverse.map Letter.inv

def convolution (u v : List Letter) : List (Option Letter × Option Letter) :=
  List.zipWithAll Prod.mk u v

theorem main : ∃ L : Language Letter, L.IsRegular ∧
    (∀ m n : ℤ, normalForm m n ∈ L) ∧
    (∀ w ∈ L, inverseWord w ∈ L) ∧
    (∀ generator : Letter, ∃ σ : Type, ∃ _ : Fintype σ,
      ∃ M : DFA (Option Letter × Option Letter) σ,
        ∀ u v, convolution u v ∈ M.accepts ↔
          u ∈ L ∧ v ∈ L ∧ wordValue u + generator.value = wordValue v) := by
  sorry

end OMA.S_mo_380145
