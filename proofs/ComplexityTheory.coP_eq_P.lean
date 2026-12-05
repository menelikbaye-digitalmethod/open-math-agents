import FormalConjectures.Millennium.PvsNP
-- Shortens the accepted proof and @KSchonberg's PR #123640.
-- First-solve credit remains with the original solver.

open ComplexityTheory
theorem OMA.solution : type_of% @ComplexityTheory.coP_eq_P := by
  have c {L} : L ∈ P → Lᶜ ∈ P := fun ⟨M⟩ =>
    ⟨{ M with
      outputAlphabet := M.outputAlphabet.trans .boolNot
      outputsFun a := by
        simpa [BitstringEncoding.toEncoding] using M.outputsFun a }⟩
  ext L
  exact ⟨by simpa using @c Lᶜ, c⟩
