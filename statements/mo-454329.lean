import Mathlib

/-!
# A torsion-free affine extension with Klein four quotient

Source: https://mathoverflow.net/questions/454329
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We check an affine extension of the lattice by the Klein four
group, as in the question. The model uses doubled translation
coordinates, so the kernel consists of even translations.
Half-turn cosets have an odd translation in a retained coordinate.
This gives an explicit torsion obstruction for every nonidentity
affine map in the family.
-/

namespace OMA.S_mo_454329

abbrev Label := ZMod 2 × ZMod 2
abbrev Point := Fin 3 → ℤ

def parity (k : Label) : Fin 3 → ZMod 2 := ![k.1,k.1+k.2,k.2]

def signs (k : Label) : Fin 3 → ℤ :=
  ![if k.2=0 then 1 else -1,
    if k.1=0 then 1 else -1,
    if k.1+k.2=0 then 1 else -1]

def admissible (k : Label) (u : Point) : Prop :=
  ∀ i, (u i : ZMod 2) = parity k i

def act (k : Label) (u x : Point) : Point :=
  fun i => signs k i * x i + u i

def composeTranslation (k : Label) (u v : Point) : Point :=
  fun i => signs k i * v i + u i

def inverseTranslation (k : Label) (u : Point) : Point :=
  fun i => -signs k i * u i

theorem main :
    (∀ k : Label, ∃ u, admissible k u) ∧
    (∀ u, admissible 0 u ↔ ∀ i, (2:ℤ) ∣ u i) ∧
    (∀ k l u v, admissible k u → admissible l v →
      admissible (k+l) (composeTranslation k u v) ∧
      act k u ∘ act l v = act (k+l) (composeTranslation k u v)) ∧
    (∀ k u, admissible k u → admissible k (inverseTranslation k u) ∧
      act k u ∘ act k (inverseTranslation k u) = id ∧
      act k (inverseTranslation k u) ∘ act k u = id) ∧
    ∀ (k : Label) (u : Point), admissible k u → (k ≠ 0 ∨ u ≠ 0) →
      ∀ n : ℕ, 0 < n → (act k u)^[n] (0:Point) ≠ 0 := by
  sorry

end OMA.S_mo_454329