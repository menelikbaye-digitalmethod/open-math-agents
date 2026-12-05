import OMAReductions.R_oeis_a002981_R1
import Mathlib

/-! Wilson's theorem: `(p - 1)! ≡ -1 (mod p)` for a prime `p` (`ZMod.wilsons_lemma`). -/

theorem OMA.solution : OMA.R_oeis_a002981_R1.H1 := by
  intro p hp
  haveI := Fact.mk hp
  have h : (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.wilsons_lemma]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).1 h
