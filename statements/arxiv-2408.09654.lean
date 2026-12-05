import Mathlib

/-!
# Nonnegativity of microlocal multiplicity of a loopless matroid

Source: Yiyu Wang, https://arxiv.org/abs/2408.09654v2
Credit: @romechenko

The conjecture in §5 includes the characterization of vanishing. Here
localization at a flat is restriction to it, as in Wang's §2.1. A Boolean
summand is taken to have nonempty ground set, equivalently there is a coloop.

The Kazhdan–Lusztig polynomial uses the high-degree coefficient recursion
from the proof of Theorem 2.2 of Elias–Proudfoot–Wakefield
(https://arxiv.org/abs/1412.7408).
-/

namespace OMA.S_arxiv_2408_09654

open scoped BigOperators

variable {α : Type} [Fintype α]

noncomputable def rank (M : Matroid α) : ℕ := M.eRank.toNat

noncomputable def ground (M : Matroid α) : Finset α := M.E.toFinite.toFinset

noncomputable def flats (M : Matroid α) : Finset (Finset α) := by
  classical
  exact (ground M).powerset.filter (fun F => M.IsFlat (F : Set α))

/-- The subset expansion of the characteristic polynomial. -/
noncomputable def characteristic (M : Matroid α) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (ground M).powerset,
    Polynomial.monomial (rank M - (M.eRk (S : Set α)).toNat) ((-1 : ℤ) ^ S.card)

/-- Start with fuel equal to the rank. Each nonempty flat of a loopless
matroid has positive rank, so contraction by such a flat lowers the rank. -/
noncomputable def kazhdanLusztigAux : ℕ → Matroid α → Polynomial ℤ
  | 0, _ => 1
  | fuel + 1, M => by
    classical
    let d := rank M
    exact if d = 0 then 1 else
      let R := ∑ F ∈ (flats M).filter Finset.Nonempty,
        characteristic (M.restrict (F : Set α)) *
          kazhdanLusztigAux fuel (M.contract (F : Set α))
      ∑ i ∈ Finset.range ((d + 1) / 2), Polynomial.monomial i (R.coeff (d - i))

noncomputable def kazhdanLusztig (M : Matroid α) : Polynomial ℤ :=
  kazhdanLusztigAux (rank M) M

noncomputable def microlocalMultiplicity (M : Matroid α) : ℚ :=
  (-1 : ℚ) ^ rank M *
    ∑ F ∈ flats M,
      2 ^ (M.eRk (F : Set α)).toNat *
        (characteristic (M.restrict (F : Set α))).eval₂ (Int.castRingHom ℚ) (1 / 2) *
        (kazhdanLusztig (M.contract (F : Set α))).eval₂ (Int.castRingHom ℚ) 1

theorem main :
    ∀ (n : ℕ) (M : Matroid (Fin n)), M.Loopless →
      0 ≤ microlocalMultiplicity M ∧
        (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e) := by
  sorry

end OMA.S_arxiv_2408_09654
