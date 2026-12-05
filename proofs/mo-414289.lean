import OMAStatements.S_mo_414289
import Mathlib

namespace OMA.P_mo_414289

open OMA.S_mo_414289

abbrev G := Multiplicative (ZMod 3)
abbrev B := MonoidAlgebra ℚ G

private lemma rat_cube_eq_one {r : ℚ} (h : r ^ 3 = 1) : r = 1 := by
  have hfac : (r - 1) * (r ^ 2 + r + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · exfalso
    have hpos : (r + 1 / 2) ^ 2 + 3 / 4 > 0 := by positivity
    linarith

private lemma mul_zmod3_cube (a : G) : a ^ 3 = 1 := by
  have h : (3 : ℕ) • Multiplicative.toAdd a = 0 := by
    generalize Multiplicative.toAdd a = x
    fin_cases x <;> decide
  exact h

private lemma pts_B_eq (f g : Pts B) : f = g := by
  let f' : B →ₐ[ℚ] ℚ := f
  let g' : B →ₐ[ℚ] ℚ := g
  show f' = g'
  refine AlgHom.ext fun x => ?_
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    have ha3 : a ^ 3 = 1 := mul_zmod3_cube a
    have hf : (f' (MonoidAlgebra.of ℚ G a)) ^ 3 = 1 := by
      rw [← map_pow, ← map_pow, ha3, map_one, map_one]
    have hg : (g' (MonoidAlgebra.of ℚ G a)) ^ 3 = 1 := by
      rw [← map_pow, ← map_pow, ha3, map_one, map_one]
    rw [rat_cube_eq_one hf, rat_cube_eq_one hg]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
  | smul r x hx =>
    rw [map_smul, map_smul, hx]

private lemma pts_rat_eq (f g : Pts ℚ) : f = g := by
  let f' : ℚ →ₐ[ℚ] ℚ := f
  let g' : ℚ →ₐ[ℚ] ℚ := g
  show f' = g'
  refine AlgHom.ext fun x => ?_
  have hf := AlgHom.commutes f' x
  have hg := AlgHom.commutes g' x
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hf hg
  rw [hf, hg]

private noncomputable def ptsEquiv : Pts ℚ ≃* Pts B where
  toFun _ := MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)
  invFun _ := AlgHom.id ℚ ℚ
  left_inv f := pts_rat_eq _ f
  right_inv g := pts_B_eq _ g
  map_mul' _ _ := pts_B_eq _ _

private lemma finiteType_B : Algebra.FiniteType ℚ B := by
  set g1 : G := Multiplicative.ofAdd (1 : ZMod 3)
  refine ⟨⟨{MonoidAlgebra.of ℚ G g1}, ?_⟩⟩
  have hmem_all : ∀ x : B, x ∈
      Algebra.adjoin ℚ (↑({MonoidAlgebra.of ℚ G g1} : Finset B) : Set B) := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      have hmem : MonoidAlgebra.of ℚ G g1 ∈
          Algebra.adjoin ℚ (↑({MonoidAlgebra.of ℚ G g1} : Finset B) : Set B) :=
        Algebra.subset_adjoin (by simp)
      have ha : a = 1 ∨ a = g1 ∨ a = g1 ^ 2 := by
        have ht : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 ∨
            Multiplicative.toAdd a = 2 := by
          generalize Multiplicative.toAdd a = y
          fin_cases y
          · left; rfl
          · right; left; rfl
          · right; right; rfl
        rcases ht with h0 | h1 | h2
        · left; exact h0
        · right; left; exact h1
        · right; right; exact h2
      rcases ha with rfl | rfl | rfl
      · rw [map_one]; exact one_mem _
      · exact hmem
      · rw [map_pow]; exact pow_mem hmem 2
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact eq_top_iff.mpr fun x _ => hmem_all x

private lemma one_ne_of_g1_smul (q : ℚ) :
    MonoidAlgebra.of ℚ G (Multiplicative.ofAdd (1 : ZMod 3)) ≠ q • (1 : B) := by
  intro heq
  set g1 : G := Multiplicative.ofAdd (1 : ZMod 3)
  have h0 := congrArg (fun b : B => b.coeff g1) heq
  have hne : (1 : G) ≠ g1 := by
    intro h
    have : (0 : ZMod 3) = 1 := h
    exact absurd this (by decide)
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hne] at h0

end OMA.P_mo_414289

/-- Complete disproof of MathOverflow 414289: the trivial `ℚ`-group (`A = ℚ`) and `μ₃`
(`B = ℚ[ℤ/3ℤ]`) both have trivial group of `ℚ`-points (`Pts ℚ ≃* Pts B`), yet their Hopf
algebras are not isomorphic (`ℚ` is 1-dimensional while `ℚ[ℤ/3ℤ]` has `of g₁ ∉ ℚ·1`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  have : Algebra.FiniteType ℚ OMA.P_mo_414289.B := OMA.P_mo_414289.finiteType_B
  have hiso := h ℚ OMA.P_mo_414289.B ⟨OMA.P_mo_414289.ptsEquiv⟩
  rcases hiso with ⟨e⟩
  set x : OMA.P_mo_414289.B :=
    MonoidAlgebra.of ℚ OMA.P_mo_414289.G (Multiplicative.ofAdd (1 : ZMod 3))
  set q : ℚ := e.symm x
  have hxq : x = q • (1 : OMA.P_mo_414289.B) := by
    have h1 : e q = x := e.apply_symm_apply x
    have h2 : e q = q • (1 : OMA.P_mo_414289.B) := by
      have := map_smul e q (1 : ℚ)
      simpa using this
    exact h1.symm.trans h2
  exact OMA.P_mo_414289.one_ne_of_g1_smul q hxq
