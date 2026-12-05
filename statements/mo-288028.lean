import Mathlib

/-! # Spin structures and bitangents
Source: https://mathoverflow.net/questions/288028

Divisor-theoretic formulation for a smooth complex plane quartic in its
canonical model. `restriction` gives the intersection divisor of a line,
including multiplicities (so a hyperflex counts as a bitangent).
The hypotheses encode the canonical line series, section dimensions,
nonhyperellipticity, and the spin/theta parity theorem.
-/
namespace OMA.S_mo_288028

def degree {P : Type*} (D : P →₀ ℕ) : ℕ := D.sum (fun _ n => n)

theorem main : ∀ {P L G S : Type*} [AddCommGroup G]
    (cl : (P →₀ ℕ) →+ G) (k : G) (restriction : L → (P →₀ ℕ))
    (h0 : G → ℕ) (arf : S → ZMod 2)
    (spinTheta : S ≃ {a : G // a + a = k})
    (parity : ∀ s, arf s = (h0 (spinTheta s).val : ZMod 2))
    (lineSeries : Function.Injective restriction ∧
      ∀ E, cl E = k ↔ E ∈ Set.range restriction)
    (lineDegree : ∀ l, degree (restriction l) = 4)
    (sections : ∀ a, 0 < h0 a ↔ ∃ D, cl D = a)
    (uniqueSections : ∀ D E, h0 (cl D) = 1 → cl D = cl E → D = E)
    (noPencil : ∀ D, degree D = 2 → h0 (cl D) ≤ 1),
    ∃ e : {l : L // ∃ D, restriction l = D + D} ≃ {s : S // arf s = 1},
      ∀ l D, restriction l.val = D + D → (spinTheta (e l).val).val = cl D := by sorry

end OMA.S_mo_288028
