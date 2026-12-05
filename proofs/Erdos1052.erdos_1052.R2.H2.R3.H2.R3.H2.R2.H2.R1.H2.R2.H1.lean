import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The first prime in a nonempty chain is seven modulo eight,
so two is a square and minus one is a nonsquare in its residue field. -/

private theorem binary_exclusion (p a : ℕ) (hp : p.Prime) (h : 32 ∣ 1+p) :
    ¬ p ∣ 2^a+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have two : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr (by omega))
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  push_cast at hz
  have he : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have sq : IsSquare (-1 : ZMod p) := he ▸ two.pow a
  have bad := ZMod.exists_sq_eq_neg_one_iff.mp sq
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro c _ _
  refine ⟨1, ?_⟩
  intro a S b u _ _ _ prime _ f mem chain _ _ _ E T _ _ _ _ _ hd
  exact binary_exclusion (f 0) a (prime _ (mem 0 (by decide))).1
    (chain 0 (by decide)).1 (by simpa [Nat.add_comm] using hd)
