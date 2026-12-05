import OMAStatements.S_mo_289486
import Mathlib

namespace OMA.Mo289486Proof

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev W (v u : V) := {w : V // w ≠ v ∧ w ≠ u}

theorem sum_split {v u : V} (hvu : v ≠ u) (F : V → ℝ) :
    ∑ w, F w = F v + F u + ∑ w : W v u, F w.1 := by
  have h1 : ∑ w, F w = ∑ w ∈ Finset.univ.filter (fun w => w ≠ v ∧ w ≠ u), F w +
      ∑ w ∈ Finset.univ.filter (fun w => ¬ (w ≠ v ∧ w ≠ u)), F w :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h2 : Finset.univ.filter (fun w => ¬ (w ≠ v ∧ w ≠ u)) = {v, u} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have h3 : ∑ w ∈ Finset.univ.filter (fun w => w ≠ v ∧ w ≠ u), F w =
      ∑ w : W v u, F w.1 :=
    Finset.sum_subtype _ (by intro w; simp) F
  rw [h1, h2, h3, Finset.sum_pair hvu]
  ring

theorem kerA {M : Matrix V V ℝ} (x : V → ℝ) :
    x ∈ LinearMap.ker (Matrix.toLin' M) ↔ M *ᵥ x = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]

theorem key (v u : V) (hN : G.neighborFinset v = {u}) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.adjMatrix ℝ))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        ((G.adjMatrix ℝ).submatrix (fun w : W v u => w.1) (fun w : W v u => w.1)))) := by
  have hadj : ∀ w, G.Adj v w ↔ w = u := by
    intro w
    rw [← SimpleGraph.mem_neighborFinset, hN, Finset.mem_singleton]
  have hvu : v ≠ u := fun h => by
    have := (hadj u).mpr rfl
    rw [h] at this
    exact G.irrefl this
  have hAv : ∀ w, G.adjMatrix ℝ v w = if w = u then 1 else 0 := by
    intro w
    rw [SimpleGraph.adjMatrix_apply]
    by_cases h : w = u <;> simp [h, hadj]
  have hAv' : ∀ w, G.adjMatrix ℝ w v = if w = u then 1 else 0 := by
    intro w
    rw [show G.adjMatrix ℝ w v = G.adjMatrix ℝ v w by
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm]]
    exact hAv w
  set A := G.adjMatrix ℝ with hA
  set A' := A.submatrix (fun w : W v u => w.1) (fun w : W v u => w.1)
  have hAuu : A u u = 0 := by simp [hA]
  -- forward map: restriction
  have fwd : ∀ x : V → ℝ, A *ᵥ x = 0 → x u = 0 ∧ A' *ᵥ (fun w : W v u => x w.1) = 0 := by
    intro x hx
    have hxu : x u = 0 := by
      have := congrFun hx v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [sum_split hvu] at this
      simp only [hAv, if_neg hvu, if_pos rfl] at this
      have hz : ∑ w : W v u, (if w.1 = u then (1 : ℝ) else 0) * x w.1 = 0 :=
        Finset.sum_eq_zero fun w _ => by simp [w.2.2]
      rw [hz] at this
      norm_num at this
      linarith
    refine ⟨hxu, ?_⟩
    funext w
    have := congrFun hx w.1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
    rw [sum_split hvu, hAv' w.1, if_neg w.2.2, hxu] at this
    simpa [A'] using this
  -- backward map: extension
  let ext : (W v u → ℝ) → (V → ℝ) := fun y w =>
    if h : w ≠ v ∧ w ≠ u then y ⟨w, h⟩
    else if w = u then 0 else -∑ w' : W v u, A u w'.1 * y w'
  have ext_val : ∀ y (w : W v u), ext y w.1 = y w := by
    intro y w
    simp [ext, w.2.1, w.2.2]
  have ext_u : ∀ y, ext y u = 0 := by
    intro y; simp [ext]
  have ext_v : ∀ y, ext y v = -∑ w' : W v u, A u w'.1 * y w' := by
    intro y; simp [ext, hvu]
  have bwd : ∀ y : W v u → ℝ, A' *ᵥ y = 0 → A *ᵥ ext y = 0 := by
    intro y hy
    funext w
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [sum_split hvu, ext_u, ext_v]
    simp only [ext_val]
    by_cases hw : w ≠ v ∧ w ≠ u
    · have := congrFun hy ⟨w, hw⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [hAv' w, if_neg hw.2]
      simpa [A'] using this
    · by_cases hwu : w = u
      · subst hwu
        rw [hAv' w, if_pos rfl, hAuu]
        ring
      · have hwv : w = v := by tauto
        subst hwv
        rw [hAv, hAv, if_neg hvu, if_pos rfl]
        have hz : ∑ w' : W w u, A w w'.1 * y w' = 0 :=
          Finset.sum_eq_zero fun w' _ => by rw [hAv, if_neg w'.2.2, zero_mul]
        rw [hz]
        simp
  apply le_antisymm
  · let f : LinearMap.ker (Matrix.toLin' A) →ₗ[ℝ] LinearMap.ker (Matrix.toLin' A') :=
      { toFun := fun x => ⟨fun w => x.1 w.1, (kerA _).mpr (fwd x.1 ((kerA _).mp x.2)).2⟩
        map_add' := by intro a b; rfl
        map_smul' := by intro c a; rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro a b hab
    have hab' : ∀ w : W v u, a.1 w.1 = b.1 w.1 := fun w => congrFun (congrArg Subtype.val hab) w
    apply Subtype.ext
    have ha := (kerA _).mp a.2
    have hb := (kerA _).mp b.2
    have hau := (fwd _ ha).1
    have hbu := (fwd _ hb).1
    have hav : a.1 v = b.1 v := by
      have e1 := congrFun ha u
      have e2 := congrFun hb u
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e1 e2
      rw [sum_split hvu, hAuu, hau] at e1
      rw [sum_split hvu, hAuu, hbu] at e2
      have hs : ∑ w : W v u, A u w.1 * a.1 w.1 = ∑ w : W v u, A u w.1 * b.1 w.1 :=
        Finset.sum_congr rfl fun w _ => by rw [hab' w]
      have hAuv : A u v = 1 := by rw [hAv', if_pos rfl]
      rw [hAuv] at e1 e2
      linarith
    funext w
    by_cases hw : w ≠ v ∧ w ≠ u
    · exact hab' ⟨w, hw⟩
    · by_cases hwu : w = u
      · rw [hwu, hau, hbu]
      · have : w = v := by tauto
        rw [this, hav]
  · let g : LinearMap.ker (Matrix.toLin' A') →ₗ[ℝ] LinearMap.ker (Matrix.toLin' A) :=
      { toFun := fun y => ⟨ext y.1, (kerA _).mpr (bwd y.1 ((kerA _).mp y.2))⟩
        map_add' := by
          intro a b
          apply Subtype.ext
          funext w
          simp only [ext, Submodule.coe_add, Pi.add_apply]
          split_ifs <;> simp [Finset.sum_add_distrib, mul_add] <;> ring
        map_smul' := by
          intro c a
          apply Subtype.ext
          funext w
          simp only [ext, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp [Finset.mul_sum]
          all_goals exact Finset.sum_congr rfl (fun _ _ => by ring) }
    apply LinearMap.finrank_le_finrank_of_injective (f := g)
    intro a b hab
    apply Subtype.ext
    funext w
    have := congrFun (congrArg Subtype.val hab) w.1
    simpa [g, ext_val] using this

end OMA.Mo289486Proof

theorem OMA.solution : type_of% @OMA.S_mo_289486.main := by
  intro V _ _ G _ v u hN
  exact OMA.Mo289486Proof.key G v u hN
