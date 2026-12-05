import Mathlib

/-!
# Can we find a holomorphic representative in an equivalence class?

Source: https://mathoverflow.net/questions/406553
Credit: @pankajarm

What is stated: the answer to the question is no, already for U = C^2. There are maps
g, g1, g2 from C^2 to SL(2, C) such that g1 and g2 are equivalent to g (that is, g_i(p) g(p)^(-1)
is special unitary for every p), g1(z, w) is holomorphic in the first coordinate z for every
fixed w, g2(z, w) is holomorphic in the second coordinate w for every fixed z, and yet no
holomorphic map h from C^2 to SL(2, C) is equivalent to g.
Reading choices: the question is posed for PSL(2, C) modulo PSU(2); the statement is written for
the matrix groups SL(2, C) and SU(2). Since -1 lies in SU(2), two SL(2, C)-valued maps are
equivalent in the sense used here exactly when their images in PSL(2, C) are equivalent in the
sense of the question, and because C^2 is simply connected a holomorphic map from C^2 to
PSL(2, C) lifts to a holomorphic map to SL(2, C); so the projections of g, g1, g2 answer the
question as posed. Holomorphic for a matrix valued map means that every matrix entry is complex
differentiable (jointly on C^2 for h, in the one named variable for g1 and g2). The open set U
is taken to be all of C^2.
Asks left out: the asker's side computation for the additive analogue (C modulo R) is not stated.
How it is settled: refuted by the explicit example g = g1 = diag(e^(z conj(w)/2),
e^(-z conj(w)/2)), g2 = diag(e^(conj(z) w/2), e^(-conj(z) w/2)); a holomorphic h equivalent to g
would have first column of squared norm e^(Re(z conj(w))), which on the line w = -z contradicts
the maximum modulus principle. Proved in the proof file.
-/

namespace OMA.S_mo_406553

theorem main : ∃ g g₁ g₂ : ℂ × ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ,
    (∀ p, ((g₁ p * (g p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ p, ((g₂ p * (g p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ (w : ℂ) (i j : Fin 2), Differentiable ℂ
        (fun z : ℂ => (g₁ (z, w) : Matrix (Fin 2) (Fin 2) ℂ) i j)) ∧
    (∀ (z : ℂ) (i j : Fin 2), Differentiable ℂ
        (fun w : ℂ => (g₂ (z, w) : Matrix (Fin 2) (Fin 2) ℂ) i j)) ∧
    ¬ ∃ h : ℂ × ℂ → Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (∀ i j : Fin 2, Differentiable ℂ
        (fun p : ℂ × ℂ => (h p : Matrix (Fin 2) (Fin 2) ℂ) i j)) ∧
      ∀ p, ((h p * (g p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by sorry

end OMA.S_mo_406553
