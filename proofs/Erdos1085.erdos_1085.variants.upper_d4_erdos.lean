import FormalConjectures.ErdosProblems.«1085»

/-!
Let `p + 1 = d / 2` and let `H` be the complete equipartite graph with `p + 2` parts of size `3`.

Reused from the incumbent (which credits no author names): the choice of `H`; the unit-distance graph on `S` and
the comparison of `unitDistNum` with its edge set through `Sym2.map` and `e.out`, giving `f d n ≤ ex(n, H)`; the
step that the three points of a part are cospherical, hence affinely independent; the expansion of `‖x - y‖²` and
the argument that the parts of a vanishing combination are orthogonal, so each part vanishes; the minimum-degree
Erdős-Stone theorem, and the vertex-deletion induction turning it into a quadratic bound for `ex(n, H)`;
`unitDistNum_le_choose_two` for small `n`.

New here: `H`-freeness comes from one linear independence statement, for the `3 (p + 2)` vectors `(eᵢ, v (i, k))` in
`ℝ^(p + 2) × ℝ^d`, so `3 (p + 2) ≤ (p + 2) + d`, with no difference vectors or separate block step. The asymptotics
are read off the Turán density `π` of `H`: the induction and the bound `π (n choose 2) ≤ ex(n, H)` give
`π ≤ p / (p + 1)`, and the error term is `(ex(n, H) / (n choose 2) - π) / 2`, which tends to `0` by Mathlib's
`tendsto_turanDensity`.
-/

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos1085.erdos_1085.variants.upper_d4_erdos := by
  classical
  intro d _
  obtain ⟨p, h⟩ : ∃ p, d / 2 = p + 1 := ⟨d / 2 - 1, by omega⟩
  simp only [h, add_tsub_cancel_right]
  let H := completeEquipartiteGraph (p + 2) 3
  have F n : Erdos1085.f d n ≤ extremalNumber n H := ciSup_le' fun S => ciSup_le' (by
    rintro rfl
    let G : SimpleGraph S := ⟨fun u v => dist u.1 v.1 = 1, ⟨fun _ _ => (dist_comm _ _).trans⟩, ⟨by simp⟩⟩
    rw [← Fintype.card_coe]
    refine (card_le_card_of_surjOn (Sym2.map Subtype.val) fun e h => ?_).trans (card_edgeFinset_le_extremalNumber (G := G) ?_)
    · have ⟨h, k⟩ := mem_filter.1 h
      have h := mem_sym2_iff.1 h
      exact ⟨s(⟨_, h _ e.out_fst_mem⟩, ⟨_, h _ e.out_snd_mem⟩), by simpa using k, Quot.out_eq e⟩
    rintro ⟨φ⟩
    let v k := (φ k).1
    have C {i j} (h : i ≠ j) k l : dist (v (i, k)) (v (j, l)) = 1 := φ.toHom.map_adj h
    have I {i j} (h : i ≠ j) k l : inner ℝ (v (i, k)) (v (j, l)) = (‖v (i, k)‖ ^ 2 + ‖v (j, l)‖ ^ 2 - 1) / 2 := by
      have := norm_sub_sq_real (v (i, k)) (v (j, l))
      rw [← dist_eq_norm, C h] at this
      linarith
    have : LinearIndependent ℝ fun k => (Pi.single (M := fun _ => ℝ) k.1 1, v k) := Fintype.linearIndependent_iff.2 fun g h ⟨i, k⟩ => by
      simp [Prod.ext_iff, funext_iff, Prod.fst_sum, Prod.snd_sum, Fintype.sum_prod_type, Fin.sum_univ_three, sum_add_distrib, Pi.single_apply] at h
      let z i := ∑ k, g (i, k) • v (i, k)
      have T : inner ℝ (z i) (∑ i, z i) = 0 := by simp [z, Fin.sum_univ_three, sum_add_distrib, h]
      rw [inner_sum, sum_eq_single i (fun j _ h => by
        simp [z, Fin.sum_univ_three, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, I h.symm]
        grind) (by simp), inner_self_eq_zero] at T
      have ⟨j, J⟩ := exists_ne i
      exact affineIndependent_iff.1 (EuclideanGeometry.Cospherical.affineIndependent ⟨v (j, 0), 1, by simp [C J.symm]⟩ subset_rfl fun a b h => by simpa using φ.injective (Subtype.ext h)) univ _ (by simp [Fin.sum_univ_three, h]) T k (mem_univ k)
    have := this.fintype_card_le_finrank
    simp at this
    omega)
  have T : turanDensity H ≤ p / (p + 1) := by
    by_contra! h
    have ⟨q, h, Q⟩ := exists_between h
    have ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_completeEquipartiteGraph_isContained_of_minDegree (sub_pos.2 h) (p + 1) 3)
    have : 0 ≤ q := le_trans (by positivity) h.le
    let K : ℝ := extremalNumber N H
    have J : ∀ n ≥ N, extremalNumber n H ≤ q * n * (n + 1) / 2 + K := Nat.le_induction (le_add_of_nonneg_left (by positivity)) fun n _ _ => by
      rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff_of_nonneg _ (by positivity)]
      intro G _ hG
      have ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have D := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hG v
      have E := mt (hN (n + 1) (by omega)) hG
      rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, tsub_le_iff_right, ← hv, ← Nat.cast_le (α := ℝ)] at D
      rw [show 1 - 1 / ((p + 1 : ℕ) : ℝ) + (q - p / (p + 1)) = q by push_cast; field_simp; ring] at E
      push_cast [Fintype.card_fin] at D E ⊢
      linarith
    have ⟨m, M⟩ := Archimedean.arch (turanDensity H + q + 2 * K) (sub_pos.2 Q)
    have A := (isGLB_turanDensity H).1 ⟨m + N + 2, by simp, rfl⟩
    rw [le_div_iff₀ (mod_cast Nat.choose_pos (by omega)), Nat.cast_choose_two] at A
    have B := A.trans (J _ (by omega))
    push_cast [nsmul_eq_mul] at M B
    have : 0 ≤ K * (m + N + 1) := by positivity
    have : 0 < (N + 2 : ℝ) * (m + N + 2) := by positivity
    nlinarith
  refine ⟨fun n => (extremalNumber n H / n.choose 2 - turanDensity H) / 2, by simpa using ((tendsto_turanDensity H).sub_const (turanDensity H)).div_const 2, fun n => ?_⟩
  have L : Erdos1085.f d n ≤ (extremalNumber n H / n.choose 2 : ℝ) * (n * (n - 1) / 2) := by
    rw [← Nat.cast_choose_two]
    have h : Erdos1085.f d n ≤ n.choose 2 := ciSup_le' fun S => ciSup_le' fun h => h ▸ unitDistNum_le_choose_two S
    by_cases k : n.choose 2 = 0
    · simpa [k] using h
    exact (Nat.cast_le.2 (F n)).trans_eq (by field_simp)
  have : (0 : ℝ) ≤ extremalNumber n H / n.choose 2 * n := by positivity
  push_cast [div_mul_eq_div_div_swap]
  nlinarith
