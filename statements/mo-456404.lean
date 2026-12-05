import Mathlib

/-!
# A norm-two reflection of the Lorentzian lattice

The question notes that reflections in norm-two vectors are automorphisms
of the displayed lattice. This verifies an explicit family: reflection in
v = (1,1,0), for any number of Euclidean coordinates. It is involutive,
preserves the stated bilinear form, and has the usual reflection formula.

Source: https://mathoverflow.net/questions/456404
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_456404

def pairing {k : ℕ} (x y : ℤ × ℤ × (Fin k → ℤ)) : ℤ :=
  x.1*y.2.1 + x.2.1*y.1 + 2 * ∑ i, x.2.2 i * y.2.2 i

def reflect {k : ℕ} (x : ℤ × ℤ × (Fin k → ℤ)) : ℤ × ℤ × (Fin k → ℤ) :=
  (-x.2.1, -x.1, x.2.2)

theorem main : ∀ (k : ℕ) (x y : ℤ × ℤ × (Fin k → ℤ)),
    pairing (reflect x) (reflect y) = pairing x y ∧ reflect (reflect x) = x ∧
    let v : ℤ × ℤ × (Fin k → ℤ) := (1,1,fun _ => 0)
    pairing v v = 2 ∧ (reflect x).1 = x.1 - pairing x v ∧
      (reflect x).2.1 = x.2.1 - pairing x v := by sorry

end OMA.S_mo_456404