import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1

/-! A determining list of planar conic evaluations has six distinct anchors.
The reduction's four-point noncollinearity lemma is due to @mattdorman. -/

open MvPolynomial Finset EuclideanGeometry
open scoped Classical
namespace ConicAnchor
private theorem deg_finsupp (v : Fin 2 →₀ ℕ) :
    v.sum (fun _ e => e) = v 0 + v 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private theorem dimension : Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ 2) = 6 := by
  classical
  let I := {v : Fin 2 →₀ ℕ // v.sum (fun _ e => e) ≤ 2}
  let J := {v : Fin 3 × Fin 3 // v.1.val + v.2.val ≤ 2}
  have h (v : I) := (deg_finsupp v.1) ▸ v.2
  let e : I ≃ J := {
    toFun := fun v => ⟨(⟨v.1 0, by have := h v; omega⟩, ⟨v.1 1, by have := h v; omega⟩), h v⟩
    invFun := fun v => ⟨(Finsupp.equivFunOnFinite.symm ![v.1.1.val, v.1.2.val]),
      by rw [deg_finsupp]; exact v.2⟩
    left_inv := by
      intro v
      apply Subtype.ext
      ext i
      fin_cases i <;> rfl
    right_inv := by
      intro v
      apply Subtype.ext
      ext <;> rfl }
  let : Fintype I := Fintype.ofEquiv J e.symm
  have bas : Module.Basis I ℝ (restrictTotalDegree (Fin 2) ℝ 2) := basisRestrictSupport ℝ _
  exact (Module.finrank_eq_card_basis bas).trans ((Fintype.card_congr e).trans (by decide))

private theorem support_card (as : List ℝ²)
    (det : ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
      (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0)
    (hlen : as.length = 6) : as.toFinset.card = 6 := by
  classical
  let E := restrictTotalDegree (Fin 2) ℝ 2
  let ev : E →ₗ[ℝ] (as.toFinset → ℝ) := LinearMap.pi fun p =>
    (aeval (fun i => (p.val : ℝ²) i)).toLinearMap.comp E.subtype
  have inj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f h
    apply Subtype.ext
    apply det f.val ((mem_restrictTotalDegree _ _ _).mp f.property)
    intro p hp
    exact congrFun h ⟨p, List.mem_toFinset.mpr hp⟩
  have lower := LinearMap.finrank_le_finrank_of_injective inj
  rw [show Module.finrank ℝ E = 6 from dimension, Module.finrank_pi, Fintype.card_coe] at lower
  exact le_antisymm (as.toFinset_card_le.trans hlen.le) lower

end ConicAnchor

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1.H1 := by
  classical
  intro k hk
  let M := (2*k)*(4*k)^6
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨(M:ℝ)⁻¹, by positivity, ?_⟩
  intro S T _ as hlen hT det W _ hbound common
  rw [ConicAnchor.dimension] at hlen
  have hcard := ConicAnchor.support_card as det hlen
  have hdet : ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
      (∀ a ∈ as.toFinset, eval (fun i => a i) F = 0) → F = 0 := by simpa using det
  refine ⟨as.toFinset, fun a ha => hT a (List.mem_toFinset.mp ha), hcard,
    Finset.disjoint_left.mpr (fun {a} ha hw => (common a (List.mem_toFinset.mp ha) a hw).1 rfl),
    OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1.unisolvent_deg2_nonCollinearFor_four hcard hdet, hdet, ?_,
    fun a ha w hw => common a (List.mem_toFinset.mp ha) w hw⟩
  rw [hlen] at hbound
  rw [inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hM : (0:ℝ) < M), mul_comm]
  exact_mod_cast hbound
