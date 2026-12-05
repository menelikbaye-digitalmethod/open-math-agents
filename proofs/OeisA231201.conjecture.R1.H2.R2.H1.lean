import OMAReductions.R_OeisA231201_conjecture_R1_H2_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

-- Credit: @csjune

/-- Take the exponent to be the residue plus the odd part of the modulus.
The resulting prime residue is coprime to both parts of the modulus. -/
theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1_H2_R2.H1 := by
  intro a q hq
  obtain ⟨j, d, hd, hq'⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  let x := a + d
  let c := 2 ^ x - d
  have hx : x = a + d := rfl
  have hc : c = 2 ^ x - d := rfl
  have hdpos : 0 < d := by obtain ⟨i, hi⟩ := hd; omega
  have hxpos : 0 < x := by omega
  have hpow := Nat.lt_two_pow_self (n := x)
  have hle : d ≤ 2 ^ x := by omega
  have hcd : c.Coprime d := (Nat.coprime_sub_self_left hle).mpr
    (Nat.Coprime.pow_left x hd.coprime_two_left)
  have heven : Even (2 ^ x) := (even_two (α := ℕ)).pow_of_ne_zero hxpos.ne'
  have hodd : Odd c := Nat.Even.sub_odd hle heven hd
  have hcq : c.Coprime q := by
    rw [hq', Nat.coprime_mul_iff_right]
    exact ⟨Nat.Coprime.pow_right j hodd.coprime_two_right, hcd⟩
  refine ⟨x, hxpos, ?_⟩
  intro lower
  obtain ⟨p, hlarge, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (lower + 2 ^ x) hq.ne' hcq
  let y := p - 2 ^ x
  have hy : y = p - 2 ^ x := rfl
  have hsum : 2 ^ x + y = p := by omega
  refine ⟨y, by omega, by omega, ?_, hsum ▸ hp⟩
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (by omega : a ≤ x + y)).mpr
  rw [show x + y - a = p - c by omega]
  exact hmod.symm.dvd'

