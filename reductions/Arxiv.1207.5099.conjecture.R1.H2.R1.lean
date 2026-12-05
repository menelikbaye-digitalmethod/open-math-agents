import OMAReductions.R_Arxiv_1207_5099_conjecture_R1

-- Reduction Arxiv.1207.5099.conjecture.R1.H2.R1

/-!
# Discharging `p = 2` and splitting odd primes mod 4

For the odd-first-term prime-ending hypothesis `H2`, the case `p = 2` forces `a = 1`,
whose trajectory reaches `(48, 13)` at steps `36` and `54`, contradicting injectivity.
The remaining odd primes satisfy `3 ≤ p` and split into `p % 4 = 1` (`H1`) and
`p % 4 = 3` (`H2`).
-/

namespace OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1

open Arxiv.«1207.5099»

private theorem orbit_1_2_step9 : (step^[9]) (1, 2) = (11, 17) := by
  norm_num [Function.iterate_succ_apply, step, subprimePart]

private theorem orbit_11_17_step9 : (step^[9]) (11, 17) = (41, 61) := by
  norm_num [Function.iterate_succ_apply, step, subprimePart]

private theorem orbit_41_61_step9 : (step^[9]) (41, 61) = (97, 239) := by
  norm_num [Function.iterate_succ_apply, step, subprimePart]

private theorem orbit_97_239_step9 : (step^[9]) (97, 239) = (48, 13) := by
  norm_num [Function.iterate_succ_apply, step, subprimePart]

private theorem orbit_48_13_step9 : (step^[9]) (48, 13) = (67, 56) := by
  norm_num [Function.iterate_succ_apply, step, subprimePart]

private theorem orbit_67_56_step9 : (step^[9]) (67, 56) = (48, 13) := by
  norm_num [Function.iterate_succ_apply, step, subprimePart]

private theorem orbit_1_2_36_eq_54 : (step^[36]) (1, 2) = (step^[54]) (1, 2) := by
  have h36 : (step^[36]) (1, 2) = (48, 13) := by
    calc (step^[36]) (1, 2)
      _ = (step^[9]) ((step^[9]) ((step^[9]) ((step^[9]) (1, 2)))) := by
          simp only [← Function.iterate_add_apply]
      _ = (48, 13) := by
          rw [orbit_1_2_step9, orbit_11_17_step9, orbit_41_61_step9, orbit_97_239_step9]
  have h54 : (step^[54]) (1, 2) = (48, 13) := by
    calc (step^[54]) (1, 2)
      _ = (step^[9]) ((step^[9]) ((step^[36]) (1, 2))) := by
          simp only [← Function.iterate_add_apply]
      _ = (48, 13) := by
          rw [h36, orbit_48_13_step9, orbit_67_56_step9]
  rw [h36, h54]

/-- Frequency balance from an odd-first-term prime-ending seed with `p ≡ 1 [MOD 4]`. -/
def H1 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 → 3 ≤ p → p % 4 = 1 →
    let state := fun i : ℕ => (step^[i]) (a, p)
    Function.Injective state → ∀ N : ℕ, ∃ k ≥ N,
      4 * ((Finset.range k).filter
        (fun i => ((state i).1 + (state i).2).Prime)).card ≤
      ((Finset.range k).filter (fun i =>
        ¬ ((state i).1 + (state i).2).Prime ∧ ((state i).1 + (state i).2) % 2 = 1)).card

/-- Frequency balance from an odd-first-term prime-ending seed with `p ≡ 3 [MOD 4]`. -/
def H2 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 → 3 ≤ p → p % 4 = 3 →
    let state := fun i : ℕ => (step^[i]) (a, p)
    Function.Injective state → ∀ N : ℕ, ∃ k ≥ N,
      4 * ((Finset.range k).filter
        (fun i => ((state i).1 + (state i).2).Prime)).card ≤
      ((Finset.range k).filter (fun i =>
        ¬ ((state i).1 + (state i).2).Prime ∧ ((state i).1 + (state i).2) % 2 = 1)).card

theorem main : H1 → H2 → OMA.R_Arxiv_1207_5099_conjecture_R1.H2 := by
  intro h1 h2 a p ha hap hp ha2 state hinj
  by_cases hp2 : p = 2
  · subst hp2
    have ha1 : a = 1 := by omega
    subst ha1
    have h36 : state 36 = state 54 := orbit_1_2_36_eq_54
    exact absurd (hinj h36) (by decide)
  · have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with hmod1 | hmod3
    · exact h1 a p ha hap hp ha2 hp3 hmod1 hinj
    · exact h2 a p ha hap hp ha2 hp3 hmod3 hinj

end OMA.R_Arxiv_1207_5099_conjecture_R1_H2_R1
