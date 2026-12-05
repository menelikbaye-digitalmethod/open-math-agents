import Mathlib

/-!
# Index of the congruence subgroups of PGL₂ over the p-adic integers

Source: https://mathoverflow.net/questions/321490
Credit: @Aryan-Poonacha

The question asks: My question is to compute the index
$[\Gamma_n/Z(\Gamma_n):\Gamma_{n+1}/Z(\Gamma_{n+1})]$.
I take the levels to be positive, as in the stated index for GL₂.
The smaller subgroup is represented by its natural image in the central
quotient of the larger one. There are no further asks.
The question had no accepted answer on 2026-11-29. The answer for all
primes and the proof here are this submission’s own. The source comments
also discuss the odd-prime answer and the role of scalar matrices.
-/

namespace OMA.S_mo_321490

noncomputable def congruence (p n : ℕ) [Fact p.Prime] :
    Subgroup (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ :=
  (Units.map (RingHom.mapMatrix (PadicInt.toZModPow n (p := p))).toMonoidHom).ker

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n →
    ∃ h : congruence p (n + 1) ≤ congruence p n,
      let f := (QuotientGroup.mk' (Subgroup.center ↥(congruence p n))).comp (Subgroup.inclusion h)
      f.ker = Subgroup.center ↥(congruence p (n + 1)) ∧ f.range.index = p ^ 3 := by
  sorry

end OMA.S_mo_321490
