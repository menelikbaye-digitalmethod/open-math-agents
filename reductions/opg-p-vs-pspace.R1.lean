import OMAStatements.S_opg_p_vs_pspace

-- Reduction opg-p-vs-pspace.R1 of opg-p-vs-pspace
-- Credit: @Oceanswave

/-!
# Monomial-Horizon Alternating Game Reduction of P vs. PSPACE

Eliminates `∃ L`, `InPSPACE`, and arbitrary `Polynomial ℕ` game horizons from `opg-p-vs-pspace`:
reduces `P ≠ PSPACE` to exhibiting a single monomial degree `d : ℕ` and polynomial-time referee
`V : ℕ → Bool` (`InP V`) whose alternating bit-game language of horizon
`2 * ((encodeNat x).length ^ d + d)` does not lie in `InP`.
-/

namespace OMA.R_opg_p_vs_pspace_R1

open OMA.S_opg_p_vs_pspace Computability

def H1 : Prop :=
  (∃ (d : ℕ) (V : ℕ → Bool), InP V ∧
    ¬ InP (fun x : ℕ =>
      gameVal (fun r => V (Nat.pair x r)) (2 * ((encodeNat x).length ^ d + d)) [])) →
  (∃ L : ℕ → Bool, InPSPACE L ∧ ¬ InP L)

def H2 : Prop :=
  ∃ (d : ℕ) (V : ℕ → Bool), InP V ∧
    ¬ InP (fun x : ℕ =>
      gameVal (fun r => V (Nat.pair x r)) (2 * ((encodeNat x).length ^ d + d)) [])

theorem main : H1 → H2 → type_of% @OMA.S_opg_p_vs_pspace.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_p_vs_pspace_R1
