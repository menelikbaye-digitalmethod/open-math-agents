import OMAStatements.S_mo_403555
import Mathlib

/-
Idea of the proof.  Write `L` for the Laplacian of a graph on `n ≥ 2` vertices and
`e 0 ≥ e 1 ≥ ... ≥ e (n-1)` for its eigenvalues (`eigenvalues₀`).  `L` is positive semidefinite
and singular, so all `e i ≥ 0` and `e (n-1) = 0`; the trace gives `∑ e i = ∑ deg v`.

* Spread `≥ 0`: the eigenvalues are listed in decreasing order.
* Complete graph: `L x = n x - (∑ x) 1`, so an eigenvalue of an eigenvector `b` satisfies
  `e * ∑ b = 0`, and then `e = 0` or `e = n`.  If `e (n-2)` were `0`, two eigenvalues would vanish
  and the trace `n (n-1)` could not be reached; hence `e (n-2) = n = e 0`.
* Converse: if `e 0 = e (n-2) = c` then every eigenvalue is `c` or `0`, so `L * L = c L` by the
  spectral theorem.  The diagonal entry at `v` reads `deg v ^ 2 + deg v = c deg v`, and
  `deg v ≥ 1` in a connected graph, so `deg v = c - 1` for all `v`.  The trace gives
  `n (c - 1) = (n - 1) c`, i.e. `c = n`, so every vertex has degree `n - 1` and the graph is
  complete.
-/

open Matrix Finset

namespace OMA.Aux403555

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- every sorted eigenvalue is one of the `V`-indexed eigenvalues -/
theorem ev0_eq (i : Fin (Fintype.card V)) :
    ∃ v : V, (G.isHermitian_lapMatrix ℝ).eigenvalues v
      = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) i, ?_⟩
  simp [Matrix.IsHermitian.eigenvalues]

theorem ev0_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
  obtain ⟨v, hv⟩ := ev0_eq G i
  rw [← hv]
  exact (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg v

theorem ev0_sum :
    ∑ i, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i = ∑ v, (G.degree v : ℝ) := by
  have h1 := (G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues
  have h2 : (G.lapMatrix ℝ).trace = ∑ v, (G.degree v : ℝ) := by
    simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  rw [← h2, h1]
  simp only [Matrix.IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id, id]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _).symm

theorem ev0_last (h : 2 ≤ Fintype.card V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩ = 0 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdet := G.det_lapMatrix_eq_zero
  rw [(G.isHermitian_lapMatrix ℝ).det_eq_prod_eigenvalues] at hdet
  obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.mp hdet
  have hv' : (G.isHermitian_lapMatrix ℝ).eigenvalues v = 0 := by simpa using hv
  simp only [Matrix.IsHermitian.eigenvalues] at hv'
  have hle := (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone
    (show (Fintype.equivOfCardEq (Fintype.card_fin _)).symm v ≤ ⟨Fintype.card V - 1, by omega⟩ from by
      rw [Fin.le_def]; have := ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm v).isLt; simp; omega)
  rw [hv'] at hle
  exact le_antisymm hle (ev0_nonneg G _)

theorem lap_apply (u v : V) :
    G.lapMatrix ℝ u v = if u = v then (G.degree u : ℝ) else if G.Adj u v then -1 else 0 := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  split_ifs with h1 h2 <;> simp_all

theorem lap_sq_diag (v : V) :
    (G.lapMatrix ℝ * G.lapMatrix ℝ) v v = (G.degree v : ℝ) ^ 2 + G.degree v := by
  have h1 : (G.lapMatrix ℝ * G.lapMatrix ℝ) v v
      = (G.lapMatrix ℝ *ᵥ (fun u => G.lapMatrix ℝ u v)) v := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h1, SimpleGraph.lapMatrix_mulVec_apply]
  have h2 : ∑ u ∈ G.neighborFinset v, G.lapMatrix ℝ u v = ∑ u ∈ G.neighborFinset v, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hadj : G.Adj v u := by simpa using hu
    rw [lap_apply, if_neg hadj.ne', if_pos hadj.symm]
  rw [h2, lap_apply, if_pos rfl]
  simp
  ring

/-- if all eigenvalues satisfy `x * x = c * x` then `L * L = c • L` -/
theorem lap_sq_of_ev (c : ℝ)
    (hc : ∀ v, (G.isHermitian_lapMatrix ℝ).eigenvalues v * (G.isHermitian_lapMatrix ℝ).eigenvalues v
      = c * (G.isHermitian_lapMatrix ℝ).eigenvalues v) :
    G.lapMatrix ℝ * G.lapMatrix ℝ = c • G.lapMatrix ℝ := by
  have hsp := (G.isHermitian_lapMatrix ℝ).spectral_theorem
  have hDD : (diagonal (RCLike.ofReal ∘ (G.isHermitian_lapMatrix ℝ).eigenvalues) : Matrix V V ℝ)
      * diagonal (RCLike.ofReal ∘ (G.isHermitian_lapMatrix ℝ).eigenvalues)
      = c • diagonal (RCLike.ofReal ∘ (G.isHermitian_lapMatrix ℝ).eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simpa using hc i
    · simp [hij]
  calc G.lapMatrix ℝ * G.lapMatrix ℝ
      = Unitary.conjStarAlgAut ℝ _ (G.isHermitian_lapMatrix ℝ).eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ (G.isHermitian_lapMatrix ℝ).eigenvalues))
          * Unitary.conjStarAlgAut ℝ _ (G.isHermitian_lapMatrix ℝ).eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ (G.isHermitian_lapMatrix ℝ).eigenvalues)) := by
        rw [← hsp]
    _ = Unitary.conjStarAlgAut ℝ _ (G.isHermitian_lapMatrix ℝ).eigenvectorUnitary
          (c • diagonal (RCLike.ofReal ∘ (G.isHermitian_lapMatrix ℝ).eigenvalues)) := by
        rw [← map_mul, hDD]
    _ = c • G.lapMatrix ℝ := by
        rw [map_smul, ← hsp]

end helpers

section mainproof

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- a connected graph with zero Laplacian spread is complete -/
theorem eq_top_of_spread_zero (h : 2 ≤ Fintype.card V) (hconn : G.Connected)
    (hs : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩
        = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩) :
    G = ⊤ := by
  have hanti := (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone
  have hlast := ev0_last G h
  have hsum := ev0_sum G
  generalize hc : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ = c at hs
  have hmid : ∀ i : Fin (Fintype.card V), i ≠ ⟨Fintype.card V - 1, by omega⟩ →
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i = c := by
    intro i hi
    have hi' : i.val ≤ Fintype.card V - 2 := by
      have h1 := i.isLt
      have h2 : i.val ≠ Fintype.card V - 1 := fun hh => hi (Fin.ext hh)
      omega
    apply le_antisymm
    · rw [← hc]; exact hanti (Fin.mk_le_of_le_val (Nat.zero_le _))
    · rw [hs]; exact hanti (Fin.le_def.mpr hi')
  have hquad : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i
      * (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i
      = c * (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
    intro i
    by_cases hi : i = ⟨Fintype.card V - 1, by omega⟩
    · rw [hi, hlast]; ring
    · rw [hmid i hi]
  have hLL : G.lapMatrix ℝ * G.lapMatrix ℝ = c • G.lapMatrix ℝ := by
    apply lap_sq_of_ev
    intro v
    simp only [Matrix.IsHermitian.eigenvalues]
    exact hquad _
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ v, (G.degree v : ℝ) + 1 = c := by
    intro v
    have h1 := congrFun (congrFun hLL v) v
    rw [lap_sq_diag, Matrix.smul_apply, lap_apply, if_pos rfl, smul_eq_mul] at h1
    have hpos : (0 : ℝ) < G.degree v := by
      exact_mod_cast hconn.preconnected.degree_pos_of_nontrivial v
    have h2 : (G.degree v : ℝ) * ((G.degree v : ℝ) + 1 - c) = 0 := by linarith [h1]
    rcases mul_eq_zero.mp h2 with h0 | h0
    · linarith
    · linarith
  have hsum2 : ∑ i, (c - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) = c := by
    rw [Finset.sum_eq_single (⟨Fintype.card V - 1, by omega⟩ : Fin (Fintype.card V))]
    · rw [hlast]; ring
    · intro i _ hi; rw [hmid i hi]; ring
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hsum] at hsum2
  have hsum3 : ∑ v, (G.degree v : ℝ) = Fintype.card V * (c - 1) := by
    rw [Finset.sum_congr rfl (fun v _ => (eq_sub_of_add_eq (hdeg v)))]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcn : c = Fintype.card V := by rw [hsum3] at hsum2; linarith
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro a b hab
  have hda : G.degree a = Fintype.card V - 1 := by
    have h1 := hdeg a
    rw [hcn] at h1
    have h2 : G.degree a + 1 = Fintype.card V := by exact_mod_cast h1
    omega
  exact (G.degree_eq_card_sub_one a).mp hda hab

/-- eigenvalues of the Laplacian of the complete graph are `0` or `n` -/
theorem top_ev (hG : G = ⊤) (v : V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues v = 0 ∨
      (G.isHermitian_lapMatrix ℝ).eigenvalues v = Fintype.card V := by
  have huniv : ∀ u, G.IsUniversal u := by
    intro u w huw; rw [hG]; exact huw
  have hmv : ∀ (x : V → ℝ) (u : V),
      (G.lapMatrix ℝ *ᵥ x) u = Fintype.card V * x u - ∑ w, x w := by
    intro x u
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [SimpleGraph.lapMatrix_mulVec_apply, (G.neighborFinset_eq_erase_univ u).mpr (huniv u),
      Finset.sum_erase_eq_sub (Finset.mem_univ u), (G.degree_eq_card_sub_one u).mpr (huniv u),
      Nat.cast_sub hcard]
    push_cast
    ring
  set b : V → ℝ := ⇑((G.isHermitian_lapMatrix ℝ).eigenvectorBasis v) with hb
  set e := (G.isHermitian_lapMatrix ℝ).eigenvalues v with he
  have heig : G.lapMatrix ℝ *ᵥ b = e • b := (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis v
  have hbne : b ≠ 0 := by
    intro h0
    have := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.orthonormal.ne_zero v
    apply this
    ext u
    exact congrFun h0 u
  have hpt : ∀ u, (Fintype.card V : ℝ) * b u - ∑ w, b w = e * b u := by
    intro u
    have := congrFun heig u
    rw [hmv] at this
    simpa using this
  have hS : e * ∑ w, b w = 0 := by
    have h1 : ∑ u, ((Fintype.card V : ℝ) * b u - ∑ w, b w) = ∑ u, e * b u :=
      Finset.sum_congr rfl fun u _ => hpt u
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h1
    linarith
  rcases mul_eq_zero.mp hS with h0 | h0
  · left; exact h0
  · right
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hbne
    have h1 := hpt u
    rw [h0, sub_zero] at h1
    have hu' : b u ≠ 0 := hu
    exact (mul_right_cancel₀ hu' h1).symm

theorem top_spread (h : 2 ≤ Fintype.card V) (hG : G = ⊤) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩
      = (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ := by
  have hanti := (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone
  have hlast := ev0_last G h
  have hsum := ev0_sum G
  have hval : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i = 0 ∨
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i = Fintype.card V := by
    intro i
    obtain ⟨v, hv⟩ := ev0_eq G i
    rw [← hv]
    exact top_ev G hG v
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h
  have hdegsum : ∑ v, (G.degree v : ℝ) = Fintype.card V * (Fintype.card V - 1) := by
    have : ∀ v, (G.degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
      intro v
      have huniv : G.IsUniversal v := by intro w hvw; rw [hG]; exact hvw
      rw [(G.degree_eq_card_sub_one v).mpr huniv, Nat.cast_sub (by omega)]
      simp
    rw [Finset.sum_congr rfl (fun v _ => this v)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbig : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
      = Fintype.card V := by
    rcases hval ⟨Fintype.card V - 2, by omega⟩ with h0 | h0
    · exfalso
      have hle : ∀ i, 0 ≤ (Fintype.card V : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i := by
        intro i
        rcases hval i with h1 | h1 <;> rw [h1] <;> linarith
      have hne : (⟨Fintype.card V - 2, by omega⟩ : Fin (Fintype.card V))
          ≠ ⟨Fintype.card V - 1, by omega⟩ := by
        intro hh
        have := congrArg Fin.val hh
        simp at this
        omega
      have h2 : ∑ i ∈ ({⟨Fintype.card V - 2, by omega⟩, ⟨Fintype.card V - 1, by omega⟩} :
            Finset (Fin (Fintype.card V))),
            ((Fintype.card V : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i)
          ≤ ∑ i, ((Fintype.card V : ℝ) - (G.isHermitian_lapMatrix ℝ).eigenvalues₀ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hle i)
      rw [Finset.sum_pair hne, h0, hlast, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum, hdegsum] at h2
      nlinarith
    · exact h0
  rcases hval ⟨0, by omega⟩ with h0 | h0
  · exfalso
    have := hanti (show (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ ⟨Fintype.card V - 2, by omega⟩ from
      Fin.mk_le_of_le_val (Nat.zero_le _))
    rw [hbig, h0] at this
    linarith
  · rw [h0, hbig]

end mainproof

end OMA.Aux403555

theorem OMA.solution : type_of% @OMA.S_mo_403555.main := by
  intro V _ _ h
  refine ⟨?_, fun G hG => ⟨?_, ?_⟩⟩
  · unfold OMA.S_mo_403555.lapSpread
    exact sub_eq_zero.mpr (@OMA.Aux403555.top_spread V _ _ ⊤ (Classical.decRel _) h rfl)
  · unfold OMA.S_mo_403555.lapSpread
    exact sub_nonneg.mpr ((@SimpleGraph.isHermitian_lapMatrix V ℝ _ G (Classical.decRel _) _ _ _).eigenvalues₀_antitone
      (Fin.mk_le_of_le_val (Nat.zero_le _)))
  · intro hs
    unfold OMA.S_mo_403555.lapSpread at hs
    exact @OMA.Aux403555.eq_top_of_spread_zero V _ _ G (Classical.decRel _) h hG (sub_eq_zero.mp hs)

