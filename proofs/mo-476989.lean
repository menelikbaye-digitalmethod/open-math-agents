import OMAStatements.S_mo_476989
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Matrix
open scoped Topology

namespace OMA.S_mo_476989

private lemma dense_strong {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} (hD : Dense D) {P : ℕ → E →L[ℂ] E} {A : E →L[ℂ] E}
    (hP : ∀ n, ‖P n‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    (hEventually : ∀ x ∈ D, ∀ᶠ n in atTop, P n x = A x) : StrongLimit P A := by
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hD x) (ε/3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hEventually y hy)
  refine ⟨N, fun n hn => ?_⟩
  have contraction (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1) : dist (T x) (T y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc
      ‖T (x - y)‖ ≤ ‖T‖ * ‖x - y‖ := T.le_opNorm _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = _ := one_mul _
  calc
    dist (P n x) (A x) ≤ dist (P n x) (P n y) + dist (P n y) (A x) :=
      dist_triangle _ _ _
    _ ≤ dist x y + dist x y := by
      have hsecond : dist (P n y) (A x) ≤ dist x y := by
        rw [hN n hn, dist_comm (A y) (A x)]
        exact contraction _ hA
      exact add_le_add (contraction _ (hP n)) hsecond
    _ < ε := by linarith

private lemma interleave_strong {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : ℕ → E →L[ℂ] E} {A : E →L[ℂ] E} (h : StrongLimit P A) :
    StrongLimit (interleave P A) A := by
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h x)) ε hε
  refine ⟨2*N, fun n hn => ?_⟩
  by_cases he : n%2=0
  · simpa [interleave, he] using hN (n/2) (by omega)
  · simp [interleave, he, hε]

private lemma no_weak_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : ℕ → E →L[ℂ] E} (hQ : StrongLimit Q 0)
    (x : E) (ℓ : E →L[ℂ] ℂ) (hx : ℓ x ≠ 0) (z : ℂ) :
    ¬ Tendsto (fun n => ℓ (interleave Q (ContinuousLinearMap.id ℂ E) n x)) atTop (𝓝 z) := by
  intro h
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    exact ⟨n, fun m hm => by omega⟩
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    exact ⟨n, fun m hm => by omega⟩
  have heq (n : ℕ) : interleave Q (ContinuousLinearMap.id ℂ E) (2*n) = Q n := by
    have hmod : 2*n%2=0 := by omega
    have hdiv : 2*n/2=n := by omega
    simp [interleave, hmod, hdiv]
  have hoq (n : ℕ) : interleave Q (ContinuousLinearMap.id ℂ E) (2*n+1) =
      ContinuousLinearMap.id ℂ E := by
    simp [interleave]
  have he' : Tendsto (fun n => ℓ (Q n x)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, heq] using h.comp he
  have ho' : Tendsto (fun _ : ℕ => ℓ x) atTop (𝓝 z) := by
    simpa only [Function.comp_def, hoq, ContinuousLinearMap.id_apply] using h.comp ho
  have hz0 : z = 0 := tendsto_nhds_unique he' <| by
    simpa [Function.comp_def] using (ℓ.continuous.tendsto (0:E)).comp (hQ x)
  have hz1 : z = ℓ x := tendsto_nhds_unique ho' tendsto_const_nhds
  exact hx (hz1.symm.trans hz0)

end OMA.S_mo_476989

open OMA.S_mo_476989 in
theorem OMA.solution : type_of% @OMA.S_mo_476989.main := by
  constructor
  · repeat' apply And.intro
    all_goals first
    | ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [bellPlus, bellMinus, leftZ, rightZ, Matrix.vecMul, dotProduct,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]
    | funext i
      fin_cases i <;>
        norm_num [bellPlus, bellMinus, bellVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro E _ _ D P Q hD hnorm htail
    have hP : StrongLimit P (ContinuousLinearMap.id ℂ E) :=
      dense_strong hD (fun n => (hnorm n).1) (ContinuousLinearMap.norm_id_le) <| by
        intro x hx
        filter_upwards [htail x hx] with n hn
        exact hn.1
    have hQ : StrongLimit Q 0 :=
      dense_strong hD (fun n => (hnorm n).2) (by simp) <| by
        intro x hx
        filter_upwards [htail x hx] with n hn
        exact hn.2
    refine ⟨hP, hQ, interleave_strong hP, ?_, no_weak_limit hQ⟩
    intro U hU
    ext x
    have ha : Tendsto (fun n => U (P n x)) atTop (𝓝 (U x)) :=
      (U.continuous.tendsto x).comp (hP x)
    have hb : Tendsto (fun n => U (P n x)) atTop (𝓝 (0 : E)) := by
      simpa only [hU, _root_.zero_apply] using hQ (U x)
    exact tendsto_nhds_unique ha hb
