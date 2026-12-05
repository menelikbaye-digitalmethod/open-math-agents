import OMAStatements.S_mo_77804
import Mathlib

-- Problem mo-77804: a DAG on N vertices with out-degrees at most k (k <= N) has at most
-- k (N - k) + k (k - 1) / 2 edges, and this is attained.
-- Upstream: statements/mo-77804.lean (declaration OMA.S_mo_77804.main)
--
-- Upper bound: let d(v) be the number of vertices reachable from v. The out-degree of v is at
-- most min(k, d(v)) = #{t < k : t < d(v)}. For each t, at most N - (t + 1) vertices have
-- d(v) > t: among them take m with d(m) minimal; no vertex reachable from m is among them
-- (it would reach strictly fewer vertices, since it does not reach itself), so they avoid the
-- d(m) > t vertices reachable from m. Summing over t < k gives the bound
-- sum_{t < k} (N - 1 - t) = k (N - k) + k (k - 1) / 2.
-- Lower bound: connect each i to every j below both i and k. The outgoing edges at i
-- form the Cartesian product of the singleton {i} and the first min(i, k) vertices.

namespace OMA.P_mo_77804

open OMA.S_mo_77804 Finset Classical

variable {N : ℕ}

/-- Reachability by a nonempty path. -/
def R (E : Finset (Fin N × Fin N)) : Fin N → Fin N → Prop :=
  Relation.TransGen (fun a b => (a, b) ∈ E)

/-- The vertices reachable from `v`. -/
noncomputable def desc (E : Finset (Fin N × Fin N)) (v : Fin N) : Finset (Fin N) :=
  univ.filter (fun w => R E v w)

theorem outdeg_le_desc (E : Finset (Fin N × Fin N)) (v : Fin N) :
    (E.filter (fun e => e.1 = v)).card ≤ (desc E v).card := by
  apply Finset.card_le_card_of_injOn (fun e => e.2)
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he
    simp only [desc, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have : (v, e.2) ∈ E := by rw [← he.2]; exact he.1
    exact Relation.TransGen.single this
  · intro e he e' he' h
    simp only [coe_filter, Set.mem_ofPred_eq] at he he'
    exact Prod.ext (he.2.trans he'.2.symm) h

theorem key (E : Finset (Fin N × Fin N)) (hac : IsAcyclic N E) (t : ℕ) (ht : t + 1 ≤ N) :
    (univ.filter (fun v => t < (desc E v).card)).card + (t + 1) ≤ N := by
  set S := univ.filter (fun v => t < (desc E v).card) with hSdef
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, card_empty]; omega
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun v => (desc E v).card) hS
  have hmt : t < (desc E m).card := (mem_filter.mp hmS).2
  have hdis : Disjoint S (desc E m) := by
    rw [Finset.disjoint_left]
    intro w hwS hwd
    have hmw : R E m w := (mem_filter.mp hwd).2
    have hsub : desc E w ⊆ desc E m := by
      intro x hx
      simp only [desc, mem_filter, mem_univ, true_and] at hx ⊢
      exact Relation.TransGen.trans hmw hx
    have hnot : w ∉ desc E w := by
      simp only [desc, mem_filter, mem_univ, true_and]
      exact hac w
    have hss : desc E w ⊂ desc E m := Finset.ssubset_iff_of_subset hsub |>.mpr ⟨w, hwd, hnot⟩
    have := Finset.card_lt_card hss
    have := hmin w hwS
    omega
  have h1 := Finset.card_union_of_disjoint hdis
  have h2 : (S ∪ desc E m).card ≤ N := by
    calc (S ∪ desc E m).card ≤ (univ : Finset (Fin N)).card := card_le_univ _
      _ = N := by simp
  omega

theorem min_eq (k d : ℕ) : min k d = ((range k).filter (fun t => t < d)).card := by
  have : (range k).filter (fun t => t < d) = range (min k d) := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

theorem sum_formula (N k : ℕ) (hk : k ≤ N) :
    ∑ t ∈ range k, (N - (t + 1)) = k * (N - k) + k * (k - 1) / 2 := by
  have h : ∀ t ∈ range k, N - (t + 1) = (N - k) + (k - 1 - t) := by
    intro t ht; simp only [mem_range] at ht; omega
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    sum_range_reflect (fun t => t) k, sum_range_id]

theorem upper (k : ℕ) (hk : k ≤ N) (E : Finset (Fin N × Fin N)) (hac : IsAcyclic N E)
    (hdeg : OutDegLe N k E) : E.card ≤ k * (N - k) + k * (k - 1) / 2 := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  calc ∑ v, (E.filter (fun e => e.1 = v)).card
      ≤ ∑ v, min k (desc E v).card := by
        apply sum_le_sum; intro v _
        exact le_min (hdeg v) (outdeg_le_desc E v)
    _ = ∑ v, ∑ t ∈ range k, (if t < (desc E v).card then 1 else 0) := by
        apply sum_congr rfl; intro v _
        rw [min_eq, card_filter]
    _ = ∑ t ∈ range k, ∑ v, (if t < (desc E v).card then 1 else 0) := sum_comm
    _ = ∑ t ∈ range k, (univ.filter (fun v => t < (desc E v).card)).card := by
        apply sum_congr rfl; intro t _
        rw [card_filter]
    _ ≤ ∑ t ∈ range k, (N - (t + 1)) := by
        apply sum_le_sum; intro t ht
        simp only [mem_range] at ht
        have := key E hac t (by omega)
        omega
    _ = k * (N - k) + k * (k - 1) / 2 := sum_formula N k hk

/-- The extremal graph connects each vertex to its predecessors among the first k vertices. -/
def E0 (N k : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter (fun e => e.2 < e.1 ∧ e.2.val < k)

theorem E0_lt {N k : ℕ} {a b : Fin N} (h : Relation.TransGen (fun a b => (a, b) ∈ E0 N k) a b) :
    b.val < a.val := by
  induction h with
  | single hab => exact (mem_filter.mp hab).2.1
  | tail _ hbc ih =>
    exact lt_trans (mem_filter.mp hbc).2.1 ih

theorem E0_acyclic (N k : ℕ) : IsAcyclic N (E0 N k) := fun _ h => lt_irrefl _ (E0_lt h)

theorem E0_fibre (N k : ℕ) (v : Fin N) :
    ((E0 N k).filter (fun e => e.1 = v)).card = min v.val k := by
  let w : Fin N := ⟨min v.val k, lt_of_le_of_lt (min_le_left _ _) v.isLt⟩
  have h : (E0 N k).filter (fun e => e.1 = v) = {v} ×ˢ Iio w := by
    ext ⟨a,b⟩
    simp only [E0, mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_Iio,
      w, Fin.lt_def, lt_min_iff]
    aesop
  rw [h]
  simp [w, Fin.card_Iio]

theorem E0_deg (N k : ℕ) : OutDegLe N k (E0 N k) := by
  intro v; rw [E0_fibre]; exact min_le_right _ _

theorem E0_card (N k : ℕ) (hk : k ≤ N) : (E0 N k).card = k * (N - k) + k * (k - 1) / 2 := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  simp only [E0_fibre]
  rw [Fin.sum_univ_eq_sum_range (fun i => min i k) N, ← sum_range_add_sum_Ico _ hk]
  have h1 : ∑ i ∈ range k, min i k = ∑ i ∈ range k, i := by
    apply sum_congr rfl; intro i hi; simp only [mem_range] at hi; omega
  have h2 : ∑ i ∈ Ico k N, min i k = ∑ i ∈ Ico k N, k := by
    apply sum_congr rfl; intro i hi; simp only [mem_Ico] at hi; omega
  rw [h1, h2, sum_range_id, sum_const, Nat.card_Ico, smul_eq_mul]
  ring

end OMA.P_mo_77804

theorem OMA.solution : type_of% @OMA.S_mo_77804.main := by
  intro N k hk
  refine ⟨⟨OMA.P_mo_77804.E0 N k, OMA.P_mo_77804.E0_acyclic N k, OMA.P_mo_77804.E0_deg N k,
    OMA.P_mo_77804.E0_card N k hk⟩, ?_⟩
  rintro m ⟨E, hac, hdeg, rfl⟩
  exact OMA.P_mo_77804.upper k hk E hac hdeg
