import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Curve-fiber determinant sampling for dense dual 4-point line systems

From `Q` with `(U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4` for every `q ∈ Q`, pair
counting gives `|Q| ≤ |U|^2`. Restricting to `T0 = {a ∈ T | eval a F = 0}` and taking the union
`Q0` of the fibers `f q = a` (`a ∈ T0`) gives `(c * ε) * |Q| ≤ |Q0|`. Since `F ≠ 0` has total degree
at most `d`, every monomial in `F.support` lies in the `(d + 1) × (d + 1)` grid `I`, giving a
nonzero vector `v j = F.coeff (gridMon j)` annihilated by the evaluation matrix on every
sample `t : I → Q0`. Thus at least `|Q0|^(s * s) ≥ (c * ε)^(s * s) * |Q|^(s * s)` samples yield
singular evaluation matrices.
-/

namespace CurveDeterminantSampling

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

lemma dual_lines_card_le_sq {U Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    Q.card ≤ U.card ^ 2 := by
  let P : ℝ² → Finset (ℝ² × ℝ²) :=
    fun q => (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).offDiag
  have hdisj : (Q : Set ℝ²).PairwiseDisjoint P := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun ab h1 h2 => ?_
    obtain ⟨ha1, hb1, hab⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨ha2, hb2, _⟩ := Finset.mem_offDiag.mp h2
    have e1a : q1 1 = ab.1 0 * q1 0 - ab.1 1 := (Finset.mem_filter.mp ha1).2
    have e1b : q1 1 = ab.2 0 * q1 0 - ab.2 1 := (Finset.mem_filter.mp hb1).2
    have e2a : q2 1 = ab.1 0 * q2 0 - ab.1 1 := (Finset.mem_filter.mp ha2).2
    have e2b : q2 1 = ab.2 0 * q2 0 - ab.2 1 := (Finset.mem_filter.mp hb2).2
    have hfst : ab.1 0 ≠ ab.2 0 := by
      intro h0
      have h1_coord : ab.1 1 = ab.2 1 := by
        rw [h0] at e1a
        linarith
      apply hab
      ext i
      fin_cases i
      · exact h0
      · exact h1_coord
    have hmul : (ab.1 0 - ab.2 0) * (q1 0 - q2 0) = 0 := by linarith
    have hq0 : q1 0 = q2 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd (sub_eq_zero.mp h) hfst
      · exact sub_eq_zero.mp h
    have hq1_coord : q1 1 = q2 1 := by
      rw [hq0] at e1a
      linarith
    apply hne
    ext i
    fin_cases i
    · exact hq0
    · exact hq1_coord
  have hsub : Q.biUnion P ⊆ U.offDiag := by
    intro ab hab
    obtain ⟨q, _, hmem⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hne⟩
  have hcardP : ∀ q ∈ Q, (P q).card = 12 := by
    intro q hq
    simp only [P, Finset.offDiag_card, hQ4 q hq]
  have hoff : U.offDiag.card ≤ U.card ^ 2 := by
    rw [Finset.offDiag_card, pow_two]
    exact Nat.sub_le _ _
  have hpack : 12 * Q.card ≤ U.card ^ 2 := by
    calc
      12 * Q.card = ∑ _q ∈ Q, 12 := by simp [mul_comm]
      _ = ∑ q ∈ Q, (P q).card := Finset.sum_congr rfl fun q hq => (hcardP q hq).symm
      _ = (Q.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.offDiag.card := Finset.card_le_card hsub
      _ ≤ U.card ^ 2 := hoff
  omega

noncomputable def gridMon {s : ℕ} (j : Fin s × Fin s) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) j.1.val + Finsupp.single (1 : Fin 2) j.2.val

lemma gridMon_apply_zero {s : ℕ} (j : Fin s × Fin s) : gridMon j 0 = j.1.val := by
  simp [gridMon]

lemma gridMon_apply_one {s : ℕ} (j : Fin s × Fin s) : gridMon j 1 = j.2.val := by
  simp [gridMon]

lemma gridMon_injective {s : ℕ} : Function.Injective (gridMon (s := s)) := by
  intro j1 j2 h
  have h0 : j1.1.val = j2.1.val := by
    simpa [gridMon_apply_zero] using congrFun (congrArg DFunLike.coe h) 0
  have h1 : j1.2.val = j2.2.val := by
    simpa [gridMon_apply_one] using congrFun (congrArg DFunLike.coe h) 1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

lemma support_subset_image_gridMon {d : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hdeg : F.totalDegree ≤ d) :
    F.support ⊆ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).image gridMon := by
  intro m hm
  have hm_le : m.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hdeg
  have hm_sum : m.sum (fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hm0 : m 0 < d + 1 := by omega
  have hm1 : m 1 < d + 1 := by omega
  refine Finset.mem_image.mpr ⟨(⟨m 0, hm0⟩, ⟨m 1, hm1⟩), Finset.mem_univ _, ?_⟩
  ext i
  fin_cases i
  · simp [gridMon_apply_zero]
  · simp [gridMon_apply_one]

lemma eval_eq_grid_sum {d : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hdeg : F.totalDegree ≤ d) (x : ℝ²) :
    eval (fun i => x i) F =
      ∑ j : Fin (d + 1) × Fin (d + 1), (x 0) ^ j.1.val * (x 1) ^ j.2.val * F.coeff (gridMon j) := by
  rw [MvPolynomial.eval_eq']
  have hsub := support_subset_image_gridMon F hdeg
  have hext : ∑ m ∈ F.support, F.coeff m * ∏ i : Fin 2, (x i) ^ m i =
      ∑ m ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).image gridMon,
        F.coeff m * ∏ i : Fin 2, (x i) ^ m i := by
    refine Finset.sum_subset hsub fun m _ hm => ?_
    have hcoeff : F.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [hcoeff]
  rw [hext, Finset.sum_image (fun j1 _ j2 _ h => gridMon_injective h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two, gridMon_apply_zero, gridMon_apply_one]
  ring

lemma det_eq_zero_of_mulVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (hv : ∃ j, v j ≠ 0) (hMv : M.mulVec v = 0) :
    M.det = 0 := by
  obtain ⟨j0, hj0⟩ := hv
  have h1 : M.adjugate.mulVec (M.mulVec v) = 0 := by
    rw [hMv, Matrix.mulVec_zero]
  have h2 : M.adjugate.mulVec (M.mulVec v) = M.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 : M.det * v j0 = 0 := by
    have := congrFun (h2.symm.trans h1) j0
    simpa [Pi.smul_apply, smul_eq_mul] using this
  exact (mul_eq_zero.mp h3).resolve_right hj0

end CurveDeterminantSampling

open EuclideanGeometry MvPolynomial Finset CurveDeterminantSampling
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R1.H3 := by
  intro d ε c hε hc
  let s := d + 1
  let I := Fin s × Fin s
  refine ⟨(c * ε) ^ (s * s), pow_pos (mul_pos hc hε) _, ?_⟩
  intro U Q T f F hQ4 hfib hFne hFdeg hT0_card
  let T0 : Finset ℝ² := T.filter (fun a => eval (fun i => a i) F = 0)
  let Q0 : Finset ℝ² := T0.biUnion (fun a => Q.filter (fun q => f q = a))
  have hQ0_sub : Q0 ⊆ Q := by
    intro q hq
    obtain ⟨_, _, hqF⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqF).1
  have hQ0_zero : ∀ q ∈ Q0, eval (fun i => f q i) F = 0 := by
    intro q hq
    obtain ⟨a, haT0, hqa⟩ := Finset.mem_biUnion.mp hq
    have hfq : f q = a := (Finset.mem_filter.mp hqa).2
    rw [hfq]
    exact (Finset.mem_filter.mp haT0).2
  have hdisj : (T0 : Set ℝ²).PairwiseDisjoint (fun a => Q.filter (fun q => f q = a)) := by
    intro a1 _ a2 _ hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
  have hQ0_lb : c * ε * (U.card : ℝ) ^ 2 ≤ (Q0.card : ℝ) := by
    have hcard_eq : Q0.card = ∑ a ∈ T0, (Q.filter (fun q => f q = a)).card :=
      Finset.card_biUnion hdisj
    have hsumR : ((Q0.card : ℕ) : ℝ) = ∑ a ∈ T0, ((Q.filter (fun q => f q = a)).card : ℝ) := by
      rw [hcard_eq, Nat.cast_sum]
    have hterm : ∑ _a ∈ T0, (ε * (U.card : ℝ)) ≤
        ∑ a ∈ T0, ((Q.filter (fun q => f q = a)).card : ℝ) :=
      Finset.sum_le_sum fun a ha => hfib a (Finset.mem_filter.mp ha).1
    simp only [Finset.sum_const, nsmul_eq_mul] at hterm
    have hmul : (c * (U.card : ℝ)) * (ε * (U.card : ℝ)) ≤ (T0.card : ℝ) * (ε * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hT0_card (mul_nonneg hε.le (Nat.cast_nonneg _))
    linarith
  have hQ_ub : (Q.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    exact_mod_cast dual_lines_card_le_sq hQ4
  have hQ0_ge_Q : c * ε * (Q.card : ℝ) ≤ (Q0.card : ℝ) := by
    have hmul : c * ε * (Q.card : ℝ) ≤ c * ε * (U.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hQ_ub (mul_nonneg hc.le hε.le)
    exact hmul.trans hQ0_lb
  let v : I → ℝ := fun j => F.coeff (gridMon j)
  have hv_ne : ∃ j : I, v j ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hFne
    have hm_img := support_subset_image_gridMon F hFdeg hm
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm_img
    exact ⟨j, MvPolynomial.mem_support_iff.mp hm⟩
  let g : (I → {q // q ∈ Q0}) → (I → {q // q ∈ Q}) :=
    fun t i => ⟨(t i).val, hQ0_sub (t i).property⟩
  have hg_inj : Function.Injective g := by
    intro t1 t2 ht
    funext i
    exact Subtype.ext (congrArg (fun x : {q // q ∈ Q} => x.val) (congrFun ht i))
  let target : Finset (I → {q // q ∈ Q}) :=
    Finset.univ.filter (fun t : I → {q // q ∈ Q} =>
      (Matrix.of (fun i j : I =>
        (f (t i).val 0) ^ j.1.val * (f (t i).val 1) ^ j.2.val)).det = 0)
  have hg_mem : ∀ t : I → {q // q ∈ Q0}, g t ∈ target := by
    intro t
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine det_eq_zero_of_mulVec_zero _ v hv_ne ?_
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hev := (eval_eq_grid_sum F hFdeg (f (t i).val)).symm
    have hzero : eval (fun k => f (t i).val k) F = 0 := hQ0_zero (t i).val (t i).property
    exact hev.trans hzero
  have hcard_le : (Finset.univ : Finset (I → {q // q ∈ Q0})).card ≤ target.card :=
    Finset.card_le_card_of_injOn g (fun t _ => hg_mem t) (fun t1 _ t2 _ h => hg_inj h)
  have hdom_card : (Finset.univ : Finset (I → {q // q ∈ Q0})).card = Q0.card ^ (s * s) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    have hI : Fintype.card I = s * s := by
      dsimp only [I]
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [hI]
  rw [hdom_card] at hcard_le
  have hpow : (c * ε * (Q.card : ℝ)) ^ (s * s) ≤ (Q0.card : ℝ) ^ (s * s) := by
    refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc.le hε.le) (Nat.cast_nonneg _)) hQ0_ge_Q _
  have hcast : ((Q0.card ^ (s * s) : ℕ) : ℝ) ≤ (target.card : ℝ) := by
    exact_mod_cast hcard_le
  push_cast at hcast
  rw [mul_pow] at hpow
  exact hpow.trans hcast
