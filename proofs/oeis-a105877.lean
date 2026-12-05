import OMAStatements.S_oeis_a105877
import Mathlib

-- Credit: @erood

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a105877.main := by
  intro p hp h2 t hprim
  have := Fact.mk hp
  have hnz := hprim.ne_zero (by omega : p - 1 ≠ 0)
  have hns : ¬ IsSquare (-5 : ZMod p) := fun hs => hprim.pow_ne_one_of_pos_of_lt (l := p / 2)
    (by omega) (by omega) ((ZMod.euler_criterion p hnz).1 (hs.mul (IsSquare.sq t)))
  have hsym : legendreSym p (-5) = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using hns)
  have hrec : legendreSym p 5 = legendreSym 5 p :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) (by omega)
  rw [legendreSym.at_neg (p := p) (by omega), hrec, ZMod.χ₄_nat_mod_four, legendreSym.mod 5] at hsym
  obtain ⟨r, hr, e⟩ : ∃ r < 20, p % 20 = r := ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  rw [show p % 4 = r % 4 by omega, show (p : ℤ) % (5 : ℕ) = (r % 5 : ℕ) by omega] at hsym
  rw [Nat.odd_iff]
  interval_cases r <;> first | omega | norm_num [ZMod.χ₄_nat_eq_if_mod_four] at hsym
