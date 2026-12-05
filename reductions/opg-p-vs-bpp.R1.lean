import OMAStatements.S_opg_p_vs_bpp

-- Reduction opg-p-vs-bpp.R1 of step opg-p-vs-bpp
-- Credit: @Oceanswave

/-!
# Acceptance-Gap Promise and Majority-Vote Reduction of P vs. BPP

Eliminates the universal quantifier over languages `L : ℕ → Bool` from `opg-p-vs-bpp`: because the
two-thirds acceptance threshold uniquely identifies `L x` with the strict majority vote of the
randomized verifier `V (Nat.pair x r)` over `r < 2 ^ p.eval (encodeNat x).length`, reduces
`BPP ⊆ P` to derandomizing every polynomial-time verifier `V` satisfying the 1/3–2/3 acceptance-gap
promise `3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c`.
-/

namespace OMA.R_opg_p_vs_bpp_R1

open Computability

def H1 : Prop :=
  (∀ (p : Polynomial ℕ) (V : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) →
    (∀ x : ℕ,
      let m := p.eval (encodeNat x).length
      let c := ((Finset.range (2 ^ m)).filter fun r => V (Nat.pair x r) = true).card
      3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode
      (fun x : ℕ =>
        decide (2 ^ p.eval (encodeNat x).length <
          2 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x r) = true).card)))) →
  (∀ L : ℕ → Bool,
    (∃ (p : Polynomial ℕ) (V : ℕ → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) ∧
      ∀ x : ℕ,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
                fun r => V (Nat.pair x r) = L x).card) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode L))

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode V) →
    (∀ x : ℕ,
      let m := p.eval (encodeNat x).length
      let c := ((Finset.range (2 ^ m)).filter fun r => V (Nat.pair x r) = true).card
      3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c) →
    Nonempty (Turing.TM2ComputableInPolyTime encodingNatBool.encode encodingBoolBool.encode
      (fun x : ℕ =>
        decide (2 ^ p.eval (encodeNat x).length <
          2 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x r) = true).card)))

theorem main : H1 → H2 → type_of% @OMA.S_opg_p_vs_bpp.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_p_vs_bpp_R1
