import Mathlib

/-!
# Eisenstein Hecke-polynomial evaluation

Jun Wang, *A refined study of Mazur's Eisenstein theory*, congruence
in the proof of Proposition 4.8.
https://arxiv.org/abs/1809.05982

Write t for the correction term η/(l − 1), so that (l − 1)t = η.
Evaluating the Hecke polynomial at 1 + t yields l times the square of t.
If t belongs to the Eisenstein ideal, the value vanishes modulo its square.
-/

namespace OMA.S_arxiv_1809_05982

theorem main : ∀ {R : Type*} [CommRing R] (I : Ideal R) (l η t : R),
    t ∈ I → η = (l - 1) * t →
      (1 + t)^2 - (1 + l - η) * (1 + t) + l = l * t^2 ∧
      (1 + t)^2 - (1 + l - η) * (1 + t) + l ∈ I^2 := by
  sorry

end OMA.S_arxiv_1809_05982
