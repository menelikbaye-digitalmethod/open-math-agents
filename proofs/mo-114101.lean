import OMAStatements.S_mo_114101
import Mathlib

open Finset OMA.S_mo_114101

private def xr (i j : Fin 256) : Fin 256 := ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow (n := 8) i.2 j.2⟩
private def sgn (i : Fin 256) (l : Fin 8) : ℚ := if i.1.testBit l.1 then -1 else 1
private def par (i : Fin 256) : ℚ := ∏ l : Fin 8, sgn i l
private def row (j : Fin 256) : ℚ := (∑ T ∈ (univ : Finset (Fin 8)).powersetCard 2, ∏ l ∈ T, (1 - sgn j l / 4))⁻¹

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private lemma sneg : (∑ j : Fin 256, row j * par j) < 0 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_114101.main := by
  let X (i : Fin 256) (l : Fin 8) : ℝ := (sgn i l : ℝ) / 2
  let v (i : Fin 256) : ℝ := par i
  have hs (i j : Fin 256) (l : Fin 8) : sgn i l * sgn j l = sgn (xr i j) l := by
    simp only [sgn, xr, Nat.testBit_xor]
    cases i.1.testBit l.1 <;> cases j.1.testBit l.1 <;> norm_num [Bool.xor]
  have hp (i j : Fin 256) : par i * par j = par (xr i j) := by simp [par, ← prod_mul_distrib, hs]
  have hc (i j : Fin 256) : cauchy 2 X i j = row (xr i j) := by
    unfold cauchy elementary row; push_cast
    refine congrArg Inv.inv (sum_congr rfl fun T _ => prod_congr rfl fun l _ => ?_)
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hs i j l); push_cast at h; dsimp [X]; linear_combination -h / 4
  refine ⟨256, 8, 2, X, by decide, by decide, by decide, fun i l => by dsimp [X, sgn]; split_ifs <;> norm_num, fun h => ?_⟩
  have hq := h.dotProduct_mulVec_nonneg v
  have hr (i : Fin 256) : v i * ∑ j, cauchy 2 X i j * v j = ∑ j, (row j : ℝ) * v j := by
    have inv : Function.Involutive (xr i) := fun j => Fin.ext (by simp [xr])
    rw [mul_sum, ← (Equiv.ofBijective _ inv.bijective).sum_comp (fun j => (row j : ℝ) * v j)]
    refine sum_congr rfl fun j _ => ?_
    have hw := congrArg (fun q : ℚ => (q : ℝ)) (hp i j); push_cast at hw
    dsimp [Equiv.ofBijective, v]; rw [hc, ← hw]; ring
  simp only [dotProduct, Matrix.mulVec, star_trivial, hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hq
  have hn : ∑ j : Fin 256, (row j : ℝ) * v j < 0 := by simpa [v] using (by exact_mod_cast sneg : ((∑ j, row j * par j : ℚ) : ℝ) < 0)
  norm_num at hq; linarith
