import Mathlib

/-!
# Fourier eigenvectors of the displayed periodic Laurent matrix

Source: https://mathoverflow.net/questions/431810
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the displayed five-site unperturbed matrix, a fifth root of
unity z gives the vector (1,z,z²,z³,z⁴) and the eigenvalue obtained
by evaluating the Laurent symbol at z.
-/

namespace OMA.S_mo_431810

noncomputable def periodic (a b c : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![b,c,0,0,a; a,b,c,0,0; 0,a,b,c,0; 0,0,a,b,c; c,0,0,a,b]

theorem main : ∀ (a b c z : ℂ) (hz : z^5 = 1),
    ∃ v : Fin 5 → ℂ, v 0 = 1 ∧
      (periodic a b c).mulVec v = fun j => (a/z+b+c*z)*v j := by
  sorry

end OMA.S_mo_431810
