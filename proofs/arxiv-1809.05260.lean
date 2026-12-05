import OMAStatements.S_arxiv_1809_05260

namespace OMA.P_arxiv_1809_05260

open SimpleGraph OMA.S_arxiv_1809_05260 Fin.NatCast

/-! Example 2.1 of the source with `a = 4`, `b = 12`, `t = 9`: two copies of `K₉`
(vertices `1..9` and `11..19`), the edge `y z` with `y = 0`, `z = 10`, and the edges
`y-1`, `y-12`, `y-19`, `z-2`, `z-9`, `z-11`. -/

/-- The cross edges, listed once each. -/
def crossB (i j : Fin 20) : Bool :=
  (i.val = 0 && j.val = 10) || (i.val = 0 && j.val = 1) || (i.val = 0 && j.val = 12) ||
  (i.val = 0 && j.val = 19) || (i.val = 10 && j.val = 2) || (i.val = 10 && j.val = 9) ||
  (i.val = 10 && j.val = 11)

def inH1 (i : Fin 20) : Bool := 1 ≤ i.val && i.val ≤ 9

def inH2 (i : Fin 20) : Bool := 11 ≤ i.val && i.val ≤ 19

def relB (i j : Fin 20) : Bool :=
  (inH1 i && inH1 j) || (inH2 i && inH2 j) || crossB i j

def Gx : SimpleGraph (Fin 20) := SimpleGraph.fromRel (fun i j => relB i j = true)

instance : DecidableRel Gx.Adj := fun i j => by
  unfold Gx; infer_instance

lemma Gx_adj (i j : Fin 20) : Gx.Adj i j ↔ (i ≠ j ∧ (relB i j = true ∨ relB j i = true)) := by
  simp [Gx]

/-- The Hamiltonian cycle `0, 1, ..., 19, 0`. -/
lemma Gx_cycle : ∀ i : Fin 20, Gx.Adj i (i + 1) := by
  decide

lemma succ_ne : ∀ k : Fin 20, ∀ j : Fin 19, k + 1 + (Nat.cast j.val : Fin 20) ≠ k := by
  decide

lemma add_two_ne : ∀ k : Fin 20, k + 1 + 1 ≠ k := by
  decide

lemma cycle_preconnected (H : SimpleGraph (Fin 20)) (k : Fin 20)
    (h : ∀ i, i ≠ k → H.Adj i (i + 1)) : H.Preconnected := by
  have hr : ∀ j : ℕ, j < 20 → H.Reachable (k + 1) (k + 1 + (Nat.cast j : Fin 20)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have hne : k + 1 + (Nat.cast j : Fin 20) ≠ k := succ_ne k ⟨j, by omega⟩
      have hadj := h _ hne
      rw [Nat.cast_succ, ← add_assoc]
      exact hadj.reachable
  have hall : ∀ v : Fin 20, H.Reachable (k + 1) v := by
    intro v
    have := hr (v - (k + 1)).val (v - (k + 1)).isLt
    rw [Fin.cast_val_eq_self] at this
    simpa using this
  intro u v
  exact (hall u).symm.trans (hall v)

lemma Gx_edgeConnected : Gx.IsEdgeConnected 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isEdgeConnected_add_one one_ne_zero]
  intro e
  rw [isEdgeConnected_one]
  by_cases hk : ∃ k : Fin 20, e = s(k, k + 1)
  · obtain ⟨k, rfl⟩ := hk
    apply cycle_preconnected _ k
    intro i hik
    rw [deleteEdges_adj]
    refine ⟨Gx_cycle i, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
    · exact hik h1
    · have : k + 1 + 1 = k := by rw [← h1]; exact h2
      exact add_two_ne k this
  · push Not at hk
    apply cycle_preconnected _ 0
    intro i _
    rw [deleteEdges_adj]
    refine ⟨Gx_cycle i, ?_⟩
    simp only [Set.mem_singleton_iff]
    exact fun h => hk i h.symm

lemma Gx_degree : ∀ v : Fin 20, 4 ≤ (Finset.univ.filter (Gx.Adj v)).card := by
  decide

lemma Gx_sigma : ∀ u v : Fin 20, u ≠ v → ¬ Gx.Adj u v →
    10 ≤ (Finset.univ.filter (Gx.Adj u)).card + (Finset.univ.filter (Gx.Adj v)).card := by
  decide

lemma Gx_nbr0 : ∀ w : Fin 20, Gx.Adj 0 w ↔ w ∈ ({1, 10, 12, 19} : Finset (Fin 20)) := by
  decide

lemma Gx_nbr10 : ∀ w : Fin 20, Gx.Adj 10 w ↔ w ∈ ({0, 2, 9, 11} : Finset (Fin 20)) := by
  decide

/-- Edges of `Gx` leaving `H1 = {1..9}`. -/
lemma Gx_cross : ∀ v w : Fin 20, inH1 v = true → inH1 w = false → Gx.Adj v w →
    (v = 1 ∧ w = 0) ∨ (v = 2 ∧ w = 10) ∨ (v = 9 ∧ w = 10) := by
  decide

lemma cross_count :
    (∑ v ∈ Finset.univ.filter (fun v : Fin 20 => inH1 v = true),
      ∑ w ∈ Finset.univ.filter (fun w : Fin 20 => ¬ inH1 w = true),
        if ((v = 1 ∧ w = 0) ∨ (v = 2 ∧ w = 10) ∨ (v = 9 ∧ w = 10)) then 1 else 0) = 3 := by
  decide

/-- The number of ordered adjacent pairs inside a set is even. -/
lemma even_inner {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset V) :
    Even (∑ v ∈ S, ∑ w ∈ S, if H.Adj v w then 1 else 0) := by
  have hsplit : ∀ v w : V, (if H.Adj v w then 1 else 0) =
      (if v < w ∧ H.Adj v w then 1 else 0) + (if w < v ∧ H.Adj w v then 1 else 0) := by
    intro v w
    rcases lt_trichotomy v w with h | rfl | h
    · have : ¬ w < v := not_lt.mpr h.le
      simp [h, this]
    · simp
    · have : ¬ v < w := not_lt.mpr h.le
      by_cases hvw : H.Adj v w
      · simp [h, this, hvw, hvw.symm]
      · have : ¬ H.Adj w v := fun h' => hvw h'.symm
        simp [*]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v w => if w < v ∧ H.Adj w v then 1 else 0)]
  exact ⟨_, rfl⟩

lemma degree_eq_sum {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (v : Fin n) :
    F.degree v = ∑ w, if F.Adj v w then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]

lemma no_factor (F : SimpleGraph (Fin 20)) [DecidableRel F.Adj] (hle : F ≤ Gx)
    (hdeg : ∀ v, Even (F.degree v) ∧ 4 ≤ F.degree v) : False := by
  -- the neighbours of `0` and `10` in `F` are all their neighbours in `Gx`
  have full : ∀ y : Fin 20, (Finset.univ.filter (Gx.Adj y)).card ≤ 4 →
      ∀ w, Gx.Adj y w → F.Adj y w := by
    intro y hc w hw
    have hsub : Finset.univ.filter (F.Adj y) ⊆ Finset.univ.filter (Gx.Adj y) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hle hx
    have hcard : (Finset.univ.filter (Gx.Adj y)).card ≤ (Finset.univ.filter (F.Adj y)).card := by
      have h4 : 4 ≤ (Finset.univ.filter (F.Adj y)).card := by
        have := (hdeg y).2
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter] at this
        convert this using 2
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have : w ∈ Finset.univ.filter (Gx.Adj y) := by simp [hw]
    rw [← heq] at this
    simpa using this
  have f0 := full 0 (by decide)
  have f10 := full 10 (by decide)
  set S := Finset.univ.filter (fun v : Fin 20 => inH1 v = true) with hS
  have hcross : ∀ v ∈ S, ∀ w ∈ Finset.univ.filter (fun w : Fin 20 => ¬ inH1 w = true),
      (if F.Adj v w then 1 else 0) =
        (if ((v = 1 ∧ w = 0) ∨ (v = 2 ∧ w = 10) ∨ (v = 9 ∧ w = 10)) then 1 else 0) := by
    intro v hv w hw
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    by_cases hF : F.Adj v w
    · rw [if_pos hF, if_pos]
      exact Gx_cross v w hv (by simpa using hw) (hle hF)
    · rw [if_neg hF, if_neg]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hF (f0 1 (by decide)).symm
      · exact hF (f10 2 (by decide)).symm
      · exact hF (f10 9 (by decide)).symm
  have htot : ∑ v ∈ S, F.degree v =
      (∑ v ∈ S, ∑ w ∈ S, if F.Adj v w then 1 else 0) + 3 := by
    rw [← cross_count]
    simp_rw [degree_eq_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_congr rfl (hcross v hv),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin 20 => inH1 w = true)]
  have heven : Even (∑ v ∈ S, F.degree v) :=
    Finset.even_sum _ fun v _ => (hdeg v).1
  rw [htot] at heven
  obtain ⟨r, hr⟩ := even_inner F S
  obtain ⟨s, hs⟩ := heven
  omega

theorem main_proof : ¬ MatsudaConjecture := by
  intro h
  classical
  obtain ⟨F, hle, hF⟩ := h 4 12 (by decide) (by decide) (by norm_num) (by norm_num) 20 Gx
    Gx_edgeConnected (by norm_num)
    (by
      intro v
      have := Gx_degree v
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      convert this)
    (by
      intro u v huv hadj
      have := Gx_sigma u v huv hadj
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
        ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      have h' : (10 : ℚ) ≤ ((Finset.univ.filter (Gx.Adj u)).card : ℚ) +
          ((Finset.univ.filter (Gx.Adj v)).card : ℚ) := by exact_mod_cast this
      convert h' using 3 <;> norm_num <;> (congr 1; ext w; simp))
  exact no_factor F hle fun v => ⟨(hF v).1, (hF v).2.1⟩

end OMA.P_arxiv_1809_05260

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05260.main :=
  OMA.P_arxiv_1809_05260.main_proof
