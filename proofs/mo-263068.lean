import OMAStatements.S_mo_263068
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

open scoped BigOperators Topology Matrix.Norms.Frobenius
open Filter OMA.S_mo_263068

namespace MO263068

abbrev Ix := Fin 14
abbrev ZMat := Matrix Ix Ix ℤ

-- Each pair of basis vectors produces two coefficients in a single block.
-- The seven blocks are the nonzero degrees of the octonion basis in (Z/2)^3.
-- Block zero denotes zero. Block one and the first vector in each other
-- block lie in the stabilizer of an imaginary unit.
private def bracketTable : Array (Array (ℕ × ℤ × ℤ)) := #[
  #[(0,0,0), (0,0,0), (3,1,0), (3,0,-1), (2,-1,0), (2,0,1), (5,-1,0), (5,0,1), (4,1,0), (4,0,-1), (7,2,0), (0,0,0), (6,-2,0), (0,0,0)],
  #[(0,0,0), (0,0,0), (3,-3,0), (3,0,-1), (2,3,0), (2,0,1), (5,-3,0), (5,0,-1), (4,3,0), (4,0,1), (0,0,0), (7,0,-2), (0,0,0), (6,0,2)],
  #[(3,-1,0), (3,3,0), (0,0,0), (0,0,0), (1,1,-1), (0,0,0), (6,-1,0), (6,0,-1), (7,1,0), (7,0,1), (4,1,0), (4,0,1), (5,-1,0), (5,0,-1)],
  #[(3,0,1), (3,0,1), (0,0,0), (0,0,0), (0,0,0), (1,-3,-1), (6,0,-1), (6,-3,2), (7,0,-1), (7,-3,2), (4,0,1), (4,3,-2), (5,0,1), (5,3,-2)],
  #[(2,1,0), (2,-3,0), (1,-1,1), (0,0,0), (0,0,0), (0,0,0), (7,-1,0), (7,0,-1), (6,-1,0), (6,0,-1), (5,1,0), (5,0,1), (4,1,0), (4,0,1)],
  #[(2,0,-1), (2,0,-1), (0,0,0), (1,3,1), (0,0,0), (0,0,0), (7,0,1), (7,3,2), (6,0,-1), (6,-3,-2), (5,0,1), (5,3,2), (4,0,-1), (4,-3,-2)],
  #[(5,1,0), (5,3,0), (6,1,0), (6,0,1), (7,1,0), (7,0,-1), (0,0,0), (0,0,0), (1,-1,-1), (0,0,0), (2,-1,0), (2,0,-1), (3,-1,0), (3,0,1)],
  #[(5,0,-1), (5,0,1), (6,0,1), (6,3,-2), (7,0,1), (7,-3,-2), (0,0,0), (0,0,0), (0,0,0), (1,3,-1), (2,0,-1), (2,-3,2), (3,0,1), (3,-3,2)],
  #[(4,-1,0), (4,-3,0), (7,-1,0), (7,0,1), (6,1,0), (6,0,1), (1,1,1), (0,0,0), (0,0,0), (0,0,0), (3,-1,0), (3,0,-1), (2,1,0), (2,0,-1)],
  #[(4,0,1), (4,0,-1), (7,0,-1), (7,3,-2), (6,0,1), (6,3,2), (0,0,0), (1,-3,1), (0,0,0), (0,0,0), (3,0,-1), (3,-3,-2), (2,0,-1), (2,3,2)],
  #[(7,-2,0), (0,0,0), (4,-1,0), (4,0,-1), (5,-1,0), (5,0,-1), (2,1,0), (2,0,1), (3,1,0), (3,0,1), (0,0,0), (0,0,0), (1,2,0), (0,0,0)],
  #[(0,0,0), (7,0,2), (4,0,-1), (4,-3,2), (5,0,-1), (5,-3,-2), (2,0,1), (2,3,-2), (3,0,1), (3,3,2), (0,0,0), (0,0,0), (0,0,0), (1,0,-2)],
  #[(6,2,0), (0,0,0), (5,1,0), (5,0,-1), (4,-1,0), (4,0,1), (3,1,0), (3,0,-1), (2,-1,0), (2,0,1), (1,-2,0), (0,0,0), (0,0,0), (0,0,0)],
  #[(0,0,0), (6,0,-2), (5,0,1), (5,-3,2), (4,0,-1), (4,3,2), (3,0,-1), (3,3,-2), (2,0,1), (2,-3,-2), (0,0,0), (1,0,2), (0,0,0), (0,0,0)]
]

private def entry (i j : Ix) : ℕ × ℤ × ℤ :=
  (bracketTable[i.val]!)[j.val]!

private def col0 (i j : Ix) : Ix := Fin.ofNat 14 (2 * ((entry i j).1 - 1))
private def col1 (i j : Ix) : Ix := Fin.ofNat 14 (2 * ((entry i j).1 - 1) + 1)

private def cZ (i j k : Ix) : ℤ :=
  (if k = col0 i j then (entry i j).2.1 else 0) +
    (if k = col1 i j then (entry i j).2.2 else 0)

private def bracketSum (i j : Ix) (f : Ix → ℤ) : ℤ :=
  (entry i j).2.1 * f (col0 i j) + (entry i j).2.2 * f (col1 i j)

private theorem sum_bracket (i j : Ix) (f : Ix → ℤ) :
    ∑ b, cZ i j b * f b = bracketSum i j f := by
  simp [cZ, bracketSum, add_mul, ite_mul, Finset.sum_add_distrib]

private def c : StructureConstants 14 := fun i j k => cZ i j k

private def adZ (i : Ix) : ZMat := fun a b => cZ i b a

private def dZ (i : Ix) : ℤ := if i.val % 2 = 0 then 16 else 48
private def rZ (i : Ix) : ℤ := if i = 1 ∨ i.val % 2 = 0 then 3 else 1
private def R0 : Endomorphism 14 := Matrix.diagonal fun i => (rZ i : ℝ)

private def allIndices (p : Ix → Bool) : Bool := (List.finRange 14).all p

private theorem allIndices_spec (p : Ix → Bool) (h : allIndices p = true) (i : Ix) :
    p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private theorem skewCheck (i : Ix) :
    (allIndices fun j => allIndices fun k => cZ i j k == -cZ j i k) = true := by
  fin_cases i <;> decide +kernel

private theorem skewZ (i j k : Ix) : cZ i j k = -cZ j i k :=
  beq_iff_eq.mp (allIndices_spec _ (allIndices_spec _ (skewCheck i) j) k)

private def jacobiExpr (i j k a : Ix) : ℤ :=
  ∑ b, (cZ j k b * cZ i b a + cZ k i b * cZ j b a + cZ i j b * cZ k b a)

private def jacobiSparseExpr (i j k a : Ix) : ℤ :=
  bracketSum j k (fun b => cZ i b a) +
    bracketSum k i (fun b => cZ j b a) +
    bracketSum i j (fun b => cZ k b a)

private def jacobiCheck (i j : Ix) : Bool :=
  allIndices fun k => allIndices fun a => jacobiSparseExpr i j k a == 0

-- Check each leading index in its own declaration to bound kernel reduction.
private theorem jacobiCheck0 : allIndices (jacobiCheck 0) = true := by
  decide +kernel

private theorem jacobiCheck1 : allIndices (jacobiCheck 1) = true := by
  decide +kernel

private theorem jacobiCheck2 : allIndices (jacobiCheck 2) = true := by
  decide +kernel

private theorem jacobiCheck3 : allIndices (jacobiCheck 3) = true := by
  decide +kernel

private theorem jacobiCheck4 : allIndices (jacobiCheck 4) = true := by
  decide +kernel

private theorem jacobiCheck5 : allIndices (jacobiCheck 5) = true := by
  decide +kernel

private theorem jacobiCheck6 : allIndices (jacobiCheck 6) = true := by
  decide +kernel

private theorem jacobiCheck7 : allIndices (jacobiCheck 7) = true := by
  decide +kernel

private theorem jacobiCheck8 : allIndices (jacobiCheck 8) = true := by
  decide +kernel

private theorem jacobiCheck9 : allIndices (jacobiCheck 9) = true := by
  decide +kernel

private theorem jacobiCheck10 : allIndices (jacobiCheck 10) = true := by
  decide +kernel

private theorem jacobiCheck11 : allIndices (jacobiCheck 11) = true := by
  decide +kernel

private theorem jacobiCheck12 : allIndices (jacobiCheck 12) = true := by
  decide +kernel

private theorem jacobiCheck13 : allIndices (jacobiCheck 13) = true := by
  decide +kernel

private theorem jacobiCheck_valid (i : Ix) : allIndices (jacobiCheck i) = true := by
  fin_cases i
  · exact jacobiCheck0
  · exact jacobiCheck1
  · exact jacobiCheck2
  · exact jacobiCheck3
  · exact jacobiCheck4
  · exact jacobiCheck5
  · exact jacobiCheck6
  · exact jacobiCheck7
  · exact jacobiCheck8
  · exact jacobiCheck9
  · exact jacobiCheck10
  · exact jacobiCheck11
  · exact jacobiCheck12
  · exact jacobiCheck13

private theorem jacobiSparse (i j k a : Ix) : jacobiSparseExpr i j k a = 0 :=
  beq_iff_eq.mp (allIndices_spec _ (allIndices_spec _ (allIndices_spec _ (jacobiCheck_valid i) j) k) a)

private theorem jacobiZ (i j k a : Ix) : jacobiExpr i j k a = 0 := by
  simp only [jacobiExpr, Finset.sum_add_distrib, sum_bracket]
  exact jacobiSparse i j k a

private theorem ad_mul_apply (i j a b : Ix) :
    (adZ i * adZ j) a b = bracketSum j b (fun k => cZ i k a) := by
  simp only [Matrix.mul_apply, adZ, ← sum_bracket]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem killingZ (i : Ix) : ∀ j : Ix,
    (adZ i * adZ j).trace = -(Matrix.diagonal dZ : ZMat) i j := by
  simp only [Matrix.trace, Matrix.diag_apply, ad_mul_apply]
  fin_cases i <;> decide +kernel

private theorem killing_c (i j : Ix) : killing c i j = -(Matrix.diagonal dZ : ZMat) i j := by
  unfold killing
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, adjoint, c]
  exact_mod_cast killingZ i j

private theorem weight_c (i : Ix) : weight c i = dZ i := by
  simp [weight, killing_c]

private theorem d_pos (i : Ix) : (0 : ℝ) < dZ i := by
  unfold dZ
  split <;> norm_num

private theorem r_pos (i : Ix) : (0 : ℝ) < rZ i := by
  unfold rZ
  split <;> norm_num

private def a0 (i : Ix) : ℤ := ![0,0,-1,-1,-1,-1,-1,-1,-1,-1,-4,0,-4,0] i
private def a10 (i : Ix) : ℤ := ![-4,0,-1,-1,-1,-1,-1,-1,-1,-1,0,0,-4,0] i

private theorem sq0Z (a : Ix) : ∀ b : Ix,
    (adZ 0 * adZ 0) a b = (Matrix.diagonal a0 : ZMat) a b := by
  simp only [ad_mul_apply]
  fin_cases a <;> decide +kernel

private theorem sq10Z (a : Ix) : ∀ b : Ix,
    (adZ 10 * adZ 10) a b = (Matrix.diagonal a10 : ZMat) a b := by
  simp only [ad_mul_apply]
  fin_cases a <;> decide +kernel

private theorem sq0 : adjoint c 0 * adjoint c 0 = Matrix.diagonal (fun i => (a0 i : ℝ)) := by
  ext a b
  simp only [Matrix.mul_apply, adjoint, c, Matrix.diagonal_apply]
  exact_mod_cast sq0Z a b

private theorem sq10 : adjoint c 10 * adjoint c 10 = Matrix.diagonal (fun i => (a10 i : ℝ)) := by
  ext a b
  simp only [Matrix.mul_apply, adjoint, c, Matrix.diagonal_apply]
  exact_mod_cast sq10Z a b

private def e (i : Ix) : Coords 14 := Pi.single i 1

private def parent (i : Ix) : Ix := if i = 1 then 13 else if i = 11 ∨ i = 13 then 4 else 0
private def generator (i : Ix) : Ix := ![0,11,4,5,2,3,8,9,6,7,12,9,10,7] i

private theorem linksZ : ∀ k : Ix, k ≠ 0 →
    cZ (generator k) (parent k) k ≠ 0 ∧ cZ (generator k) k (parent k) ≠ 0 ∧
    ∀ a : Ix, a ≠ k →
      cZ (generator k) (parent k) a = 0 ∧ cZ (generator k) a (parent k) = 0 := by
  decide +kernel

private theorem propagate (P : Ix → Prop) (h0 : P 0)
    (step : ∀ i, i ≠ 0 → P (parent i) → P i) (i : Ix) : P i := by
  have h (j : Ix) : P (parent j) → P j := by
    by_cases hj : j = 0
    · simpa [hj] using fun _ : P (parent j) => h0
    · exact step j hj
  have hp : ∀ j, parent (parent (parent j)) = 0 := by decide +kernel
  exact h i (h (parent i) (h (parent (parent i)) ((hp i).symm ▸ h0)))

private theorem ideals (I : Submodule ℝ (Coords 14))
    (hI : ∀ i x, x ∈ I → (adjoint c i).mulVec x ∈ I) : I = ⊥ ∨ I = ⊤ := by
  have hsq (i : Ix) (x : Coords 14) (hx : x ∈ I) :
      (adjoint c i * adjoint c i).mulVec x ∈ I := by
    rw [← Matrix.mulVec_mulVec]
    exact hI i _ (hI i _ hx)
  have hdiag0 (x : Coords 14) (hx : x ∈ I) :
      (fun i => (a0 i : ℝ) * x i) ∈ I := by
    have h : (adjoint c 0 * adjoint c 0).mulVec x = fun i => (a0 i : ℝ) * x i := by
      rw [sq0]
      funext i
      exact Matrix.mulVec_diagonal _ _ _
    exact h ▸ hsq 0 x hx
  have hdiag10 (x : Coords 14) (hx : x ∈ I) :
      (fun i => (a10 i : ℝ) * x i) ∈ I := by
    have h : (adjoint c 10 * adjoint c 10).mulVec x = fun i => (a10 i : ℝ) * x i := by
      rw [sq10]
      funext i
      exact Matrix.mulVec_diagonal _ _ _
    exact h ▸ hsq 10 x hx
  have project (x : Coords 14) (hx : x ∈ I) : (-16 * x 0) • e 0 ∈ I := by
    have h (s : ℝ) (y : Coords 14) (hy : y ∈ I) :
        (fun i => ((a0 i : ℝ) + s) * y i) ∈ I := by
      simp only [add_mul]
      exact I.add_mem (hdiag0 y hy) (I.smul_mem s hy)
    have hm := hdiag10 _ (h 1 _ (h 4 x hx))
    have he :
        (fun i : Ix => (a10 i : ℝ) * (((a0 i : ℝ) + 1) * (((a0 i : ℝ) + 4) * x i))) =
          (-16 * x 0) • e 0 := by
      funext i
      fin_cases i <;> norm_num [a0, a10, e, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact he ▸ hm
  by_cases h0 : e 0 ∈ I
  · right
    have allE : ∀ k, e k ∈ I := by
      refine propagate (fun k => e k ∈ I) h0 ?_
      intro k hk hj
      obtain ⟨h1, _, h3⟩ := linksZ k hk
      let a : ℝ := cZ (generator k) (parent k) k
      have ha : a ≠ 0 := by
        dsimp [a]
        exact_mod_cast h1
      have hcol : (adjoint c (generator k)).mulVec (e (parent k)) = a • e k := by
        ext l
        by_cases hl : l = k
        · subst l
          simp [e, a, adjoint, c]
        · have hz : (cZ (generator k) (parent k) l : ℝ) = 0 := by
            exact_mod_cast (h3 l hl).1
          simp [e, hl, adjoint, c, hz]
      have hm := I.smul_mem a⁻¹ (hcol ▸ hI (generator k) _ hj)
      simpa [smul_smul, ha] using hm
    rw [Submodule.eq_top_iff']
    intro x
    have he : (∑ k, x k • e k) = x := by
      ext l
      simp [e, Pi.single_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact he ▸ I.sum_mem (fun k _ => I.smul_mem (x k) (allE k))
  · left
    have vanish0 (x : Coords 14) (hx : x ∈ I) : x 0 = 0 := by
      by_contra hn
      have ha : -16 * x 0 ≠ 0 := mul_ne_zero (by norm_num) hn
      have he := I.smul_mem (-16 * x 0)⁻¹ (project x hx)
      exact h0 (by simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using he)
    have vanish : ∀ k, ∀ x : Coords 14, x ∈ I → x k = 0 := by
      refine propagate (fun k => ∀ x : Coords 14, x ∈ I → x k = 0) vanish0 ?_
      intro k hk hj x hx
      obtain ⟨_, h2, h3⟩ := linksZ k hk
      have hrow := hj _ (hI (generator k) x hx)
      simp only [Matrix.mulVec, dotProduct, adjoint, c] at hrow
      rw [Finset.sum_eq_single k] at hrow
      · exact (mul_eq_zero.mp hrow).resolve_left (by exact_mod_cast h2)
      · intro l _ hl
        have hz : (cZ (generator k) l (parent k) : ℝ) = 0 := by
          exact_mod_cast (h3 l hl).2
        rw [hz, zero_mul]
      · simp
    rw [Submodule.eq_bot_iff]
    intro x hx
    funext k
    exact vanish k x hx

private theorem simple_c : CompactSimple c := by
  refine ⟨?_, ?_, ?_, ?_, ideals⟩
  · intro i j k
    unfold c
    exact_mod_cast skewZ i j k
  · intro i j k a
    have h := congrArg (fun z : ℤ => (z : ℝ)) (jacobiZ i j k a)
    simpa only [jacobiExpr, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_zero, c] using h
  · intro i j hij
    rw [killing_c, Matrix.diagonal_apply_ne _ hij]
    simp
  · intro i
    rw [weight_c]
    exact d_pos i

private def qZ (i : Ix) : ℤ := if i.val % 2 = 0 then 3 else 1

private theorem q_inv (i : Ix) : (qZ i : ℝ) / 48 = (dZ i : ℝ)⁻¹ := by
  unfold qZ dZ
  split <;> norm_num

private def sharpNumerator (a b : Ix) : ℤ :=
  ∑ i, ∑ j, rZ i * rZ j * cZ i j a * cZ i j b * dZ b * qZ i * qZ j

private theorem component_block {i j a : Ix} (ha : cZ i j a ≠ 0) :
    a.val / 2 = (col0 i j).val / 2 := by
  by_cases h0 : a = col0 i j
  · rw [h0]
  by_cases h1 : a = col1 i j
  · simp only [h1, col0, col1, Fin.val_ofNat]
    omega
  exact (ha (by simp [cZ, h0, h1])).elim

-- Distinct blocks never occur together in a bracket, so only the two
-- coordinates in the same block require numerical verification.
private theorem sharpNumerator_block_ne (a b : Ix) (h : a.val / 2 ≠ b.val / 2) :
    sharpNumerator a b = 0 := by
  unfold sharpNumerator
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases ha : cZ i j a = 0
  · simp [ha]
  have hb : cZ i j b = 0 := by
    by_contra hn
    exact h ((component_block ha).trans (component_block hn).symm)
  simp [hb]

private def sharpCheck (a b : Ix) : Bool :=
  if a.val / 2 = b.val / 2 then
    3 * sharpNumerator a b == (7 * 48 ^ 2) * (Matrix.diagonal rZ : ZMat) a b
  else true

private theorem sharpCheck_valid (a : Ix) : allIndices (sharpCheck a) = true := by
  fin_cases a <;> decide +kernel

private theorem sharpZ (a b : Ix) :
    3 * sharpNumerator a b = (7 * 48 ^ 2) * (Matrix.diagonal rZ : ZMat) a b := by
  by_cases h : a.val / 2 = b.val / 2
  · have hc := allIndices_spec _ (sharpCheck_valid a) b
    exact beq_iff_eq.mp (by simpa only [sharpCheck, if_pos h] using hc)
  · have hab : a ≠ b := fun he => h (congrArg (fun i : Ix => i.val / 2) he)
    simp [sharpNumerator_block_ne a b h, Matrix.diagonal_apply_ne _ hab]

private theorem bracket_columns_diag (s : ℝ) (i j a : Ix) :
    bracketColumns c (s • R0) i j a = (s * rZ i) * (s * rZ j) * c i j a := by
  simp [bracketColumns, R0, Matrix.smul_apply, Matrix.diagonal_apply, mul_ite, ite_mul]

private theorem sharp_scaled (s : ℝ) :
    sharp c (s • R0) = ((7 / 3 : ℝ) * s ^ 2) • R0 := by
  ext a b
  have hnum :
      3 * (∑ i, ∑ j, (rZ i : ℝ) * rZ j * c i j a * c i j b * dZ b * qZ i * qZ j) =
        (7 * 48 ^ 2) * R0 a b := by
    have he := congrArg (fun z : ℤ => (z : ℝ)) (sharpZ a b)
    simpa only [sharpNumerator, Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_ofNat, c, R0,
      Matrix.diagonal_apply, apply_ite, Int.cast_zero] using he
  have hterm (i j : Ix) :
      (bracketColumns c (s • R0) i j a * c i j b +
          bracketColumns c (s • R0) i j b * c i j a) *
          weight c b / (2 * weight c i * weight c j) =
        (s ^ 2 / (48 ^ 2 : ℝ)) *
          ((rZ i : ℝ) * rZ j * c i j a * c i j b * dZ b * qZ i * qZ j) := by
    rw [bracket_columns_diag, bracket_columns_diag]
    simp only [weight_c]
    rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← q_inv i, ← q_inv j]
    ring
  simp only [sharp, hterm, ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (s ^ 2 / (48 ^ 2 : ℝ)) *
        ((7 * 48 ^ 2) * R0 a b / 3) := by
      congr 1
      linarith
    _ = _ := by ring

private theorem R0_pos : positive c R0 := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i : Ix, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  simp only [weight_c, R0, Matrix.mulVec_diagonal]
  apply Finset.sum_pos'
  · intro a _
    rw [show (dZ a : ℝ) * ((rZ a : ℝ) * x a) * x a =
      dZ a * rZ a * x a ^ 2 by ring]
    exact mul_nonneg (mul_nonneg (d_pos a).le (r_pos a).le) (sq_nonneg _)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [show (dZ i : ℝ) * ((rZ i : ℝ) * x i) * x i =
      dZ i * rZ i * x i ^ 2 by ring]
    exact mul_pos (mul_pos (d_pos i) (r_pos i)) (sq_pos_of_ne_zero hi)

private noncomputable def T : ℝ := 3 / 7
private noncomputable def scale (t : ℝ) : ℝ := T * (T - t)⁻¹
private noncomputable def flow (t : ℝ) : Endomorphism 14 := scale t • R0

private theorem T_pos : 0 < T := by norm_num [T]

private theorem scale_pos {t : ℝ} (ht : t < T) : 0 < scale t :=
  mul_pos T_pos (inv_pos.mpr (sub_pos.mpr ht))

private theorem flow_selfAdjoint (t : ℝ) : selfAdjoint c (flow t) := by
  intro a b
  by_cases hab : a = b
  · subst b
    rfl
  · simp [flow, R0, Matrix.smul_apply, Matrix.diagonal_apply_ne, hab, Ne.symm hab]

private theorem flow_deriv (t : ℝ) (ht : t < T) (a b : Ix) :
    HasDerivAt (fun x => flow x a b) (sharp c (flow t) a b) t := by
  have hn := (sub_pos.mpr ht).ne'
  have hd : HasDerivAt (fun x : ℝ => T - x) (-1) t := by
    have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
    exact HasDerivAt.const_sub T hid
  have h : HasDerivAt scale (T * (-(-1 : ℝ) / (T - t) ^ 2)) t :=
    HasDerivAt.const_mul T (hd.inv hn)
  have he : T * (-(-1 : ℝ) / (T - t) ^ 2) = (7 / 3 : ℝ) * scale t ^ 2 := by
    simp only [scale]
    field_simp [hn]
    norm_num [T]
  have hs := he ▸ h
  simpa only [flow, sharp_scaled, Matrix.smul_apply, smul_eq_mul] using
    HasDerivAt.mul_const hs (R0 a b)

private theorem R0_ne : R0 ≠ 0 := by
  intro h
  have he := congrFun (congrFun h (0 : Ix)) (0 : Ix)
  norm_num [R0, rZ] at he

private theorem flow_norm_limit : Tendsto (fun t => ‖flow t‖) (𝓝[<] T) atTop := by
  have hden : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hd : ContinuousAt (fun t : ℝ => T - t) T :=
        continuousAt_const.sub continuousAt_id
      simpa using hd.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp ht))
  have hs : Tendsto scale (𝓝[<] T) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop T_pos
  apply (hs.atTop_mul_const (norm_pos_iff.mpr R0_ne)).congr'
  exact eventually_nhdsWithin_of_forall fun t ht => by
    simp [flow, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos ht)]

private theorem flow_direction (a b : Ix) :
    Tendsto (fun t => flow t a b / ‖flow t‖) (𝓝[<] T) (𝓝 (R0 a b / ‖R0‖)) := by
  apply tendsto_const_nhds.congr'
  exact eventually_nhdsWithin_of_forall fun t ht => by
    have hs := scale_pos ht
    simp only [flow, norm_smul, Real.norm_eq_abs, abs_of_pos hs, Matrix.smul_apply, smul_eq_mul]
    exact (mul_div_mul_left _ _ hs.ne').symm

theorem refute : ¬ (type_of% @OMA.S_mo_263068.main) := by
  intro h
  have h0 : positive c (flow 0) := by
    simpa [flow, scale, T] using R0_pos
  have hp := h 14 (by decide) c simple_c T T_pos flow
    (fun t _ => flow_selfAdjoint t) h0 (fun t ht => flow_deriv t ht.2) flow_norm_limit
  have ha := tendsto_nhds_unique (flow_direction 0 0) (hp 0 0)
  have hb := tendsto_nhds_unique (flow_direction 3 3) (hp 3 3)
  have he := ha.trans hb.symm
  have hn : ‖R0‖ ≠ 0 := (norm_pos_iff.mpr R0_ne).ne'
  have hab := (div_left_inj' hn).mp he
  have hne : (3 : ℝ) ≠ 1 := by norm_num
  have h00 : R0 0 0 = (3 : ℝ) := by norm_num [R0, rZ]
  have h33 : R0 3 3 = (1 : ℝ) := by
    change (rZ (3 : Ix) : ℝ) = 1
    unfold rZ
    rw [if_neg (by decide)]
    norm_num
  exact hne (h00.symm.trans (hab.trans h33))

end MO263068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263068.main) :=
  MO263068.refute
