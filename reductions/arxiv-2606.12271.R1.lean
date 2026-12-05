import OMAStatements.S_arxiv_2606_12271
import Mathlib

namespace CriticalEdgeLocal

open OMA.S_arxiv_2606_12271

theorem criticalEdge_degree {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e : Fin m, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (e : Fin m) :
    maxDegree ends + Set.ncard {f : Fin m |
      ((ends f).1 = (ends e).1 ∧ (ends f).2 = (ends e).2) ∨
      ((ends f).1 = (ends e).2 ∧ (ends f).2 = (ends e).1)} + 1 ≤
      Set.ncard {f : Fin m | Incident ends f (ends e).1} +
        Set.ncard {f : Fin m | Incident ends f (ends e).2} := by
  classical
  let u := (ends e).1
  let v := (ends e).2
  let incidentEdges (w : Fin n) : Finset (Fin m) :=
    Finset.univ.filter fun f => Incident ends f w
  have mem_incidentEdges {w : Fin n} {f : Fin m} :
      f ∈ incidentEdges w ↔ Incident ends f w := by
    simp [incidentEdges]
  let parallelEdges : Finset (Fin m) := Finset.univ.filter fun f =>
    ((ends f).1 = u ∧ (ends f).2 = v) ∨ ((ends f).1 = v ∧ (ends f).2 = u)
  let s : Finset (Fin m) := Finset.univ.erase e
  let N : Finset (Fin m) := (incidentEdges u ∪ incidentEdges v).erase e
  have hs : s ≠ Finset.univ := by
    intro h
    have hmem : e ∈ s := h ▸ Finset.mem_univ e
    exact (Finset.notMem_erase e _) hmem
  obtain ⟨_, hnot, hdelete⟩ := hcrit
  obtain ⟨c, hc⟩ := hdelete Finset.univ s (by simp) (Or.inr hs)
  have hNsub : N ⊆ s := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1, Finset.mem_univ f⟩
  let cN : {f : Fin m // f ∈ N} → Fin (maxDegree ends) :=
    fun f => c ⟨f.val, hNsub f.property⟩
  have hNofIncident (f : Fin m) (hf : f ≠ e) (w : Fin n)
      (hew : Incident ends e w) (hfw : Incident ends f w) : f ∈ N := by
    apply Finset.mem_erase.mpr
    refine ⟨hf, Finset.mem_union.mpr ?_⟩
    rcases hew with h | h
    · exact Or.inl (mem_incidentEdges.mpr (by simpa only [u,h] using hfw))
    · exact Or.inr (mem_incidentEdges.mpr (by simpa only [v,h] using hfw))
  have hsurj : Function.Surjective cN := by
    intro i
    by_contra hi
    apply hnot
    let d : {f : Fin m // f ∈ (Finset.univ : Finset (Fin m))} → Fin (maxDegree ends) :=
      fun f => if h : f.val = e then i else c ⟨f.val, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
    refine ⟨d, ?_⟩
    intro f g w hfg hfw hgw
    have hne : f.val ≠ g.val := fun h => hfg (Subtype.ext h)
    by_cases hf : f.val = e <;> by_cases hg : g.val = e
    · exact (hne (hf.trans hg.symm)).elim
    · change d f ≠ d g
      simp only [d, dif_pos hf, dif_neg hg]
      intro heq
      have hgN := hNofIncident g.val hg w (hf ▸ hfw) hgw
      exact hi ⟨⟨g.val, hgN⟩, heq.symm⟩
    · change d f ≠ d g
      simp only [d, dif_pos hg, dif_neg hf]
      intro heq
      have hfN := hNofIncident f.val hf w (hg ▸ hgw) hfw
      exact hi ⟨⟨f.val, hfN⟩, heq⟩
    · change d f ≠ d g
      simp only [d, dif_neg hg, dif_neg hf]
      exact hc _ _ w (fun h => hne (congrArg (fun a : {f : Fin m // f ∈ s} => a.val) h)) hfw hgw
  have hcount : maxDegree ends ≤ N.card := by
    simpa using Fintype.card_le_of_surjective cN hsurj
  have hparallel : incidentEdges u ∩ incidentEdges v = parallelEdges := by
    unfold parallelEdges
    ext f
    simp only [Finset.mem_inter, mem_incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have huv : u ≠ v := hloop e
    unfold Incident
    grind
  have heN : e ∈ incidentEdges u ∪ incidentEdges v :=
    Finset.mem_union_left _ (mem_incidentEdges.mpr (Or.inl rfl))
  have htotal := Finset.card_union_add_card_inter (incidentEdges u) (incidentEdges v)
  rw [hparallel] at htotal
  have hmem : N.card + 1 = (incidentEdges u ∪ incidentEdges v).card := by
    exact Finset.card_erase_add_one heN
  have hdeg (w : Fin n) :
      Set.ncard {f : Fin m | Incident ends f w} = (incidentEdges w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    exact mem_incidentEdges.symm
  have hmult : Set.ncard {f : Fin m |
      ((ends f).1 = u ∧ (ends f).2 = v) ∨ ((ends f).1 = v ∧ (ends f).2 = u)}
        = parallelEdges.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [parallelEdges]
  change maxDegree ends + Set.ncard {f : Fin m |
    ((ends f).1 = u ∧ (ends f).2 = v) ∨ ((ends f).1 = v ∧ (ends f).2 = u)} + 1 ≤
      Set.ncard {f : Fin m | Incident ends f u} + Set.ncard {f : Fin m | Incident ends f v}
  rw [hmult, hdeg, hdeg]
  omega

end CriticalEdgeLocal

namespace CriticalMinDegree

open OMA.S_arxiv_2606_12271

theorem vertex_min_degree {n m : ℕ} {ends : Ends n m}
    (hcrit : EdgeCritical ends)
    (hlocal : ∀ e : Fin m,
      maxDegree ends + Set.ncard {f : Fin m |
        ((ends f).1 = (ends e).1 ∧ (ends f).2 = (ends e).2) ∨
        ((ends f).1 = (ends e).2 ∧ (ends f).2 = (ends e).1)} + 1 ≤
        Set.ncard {f : Fin m | Incident ends f (ends e).1} +
          Set.ncard {f : Fin m | Incident ends f (ends e).2})
    (v : Fin n) : 2 ≤ Set.ncard {f : Fin m | Incident ends f v} := by
  classical
  have hmax (w : Fin n) : Set.ncard {f : Fin m | Incident ends f w} ≤ maxDegree ends := by
    have heq : Set.ncard {f : Fin m | Incident ends f w} =
        (Finset.univ.filter fun f => Incident ends f w).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext f
      simp
    rw [heq]
    unfold maxDegree
    exact Finset.le_sup (s := Finset.univ) (f := fun x =>
      (Finset.univ.filter fun f => Incident ends f x).card) (Finset.mem_univ w)
  have hinc : ∃ e, Incident ends e v := by
    by_contra hn
    obtain ⟨_, hnot, hdelete⟩ := hcrit
    apply hnot
    refine hdelete (Finset.univ.erase v) Finset.univ ?_ (Or.inl ?_)
    · intro e _
      have he := not_exists.mp hn e
      exact ⟨Finset.mem_erase.mpr ⟨fun h => he (Or.inl h), Finset.mem_univ _⟩,
        Finset.mem_erase.mpr ⟨fun h => he (Or.inr h), Finset.mem_univ _⟩⟩
    · intro he
      have hmem : v ∈ (Finset.univ.erase v : Finset (Fin n)) := by rw [he]; simp
      exact Finset.notMem_erase v Finset.univ hmem
  obtain ⟨e, hleft | hright⟩ := hinc
  all_goals
    have he := hlocal e
    have hmulti : 1 ≤ Set.ncard {f : Fin m |
        ((ends f).1 = (ends e).1 ∧ (ends f).2 = (ends e).2) ∨
        ((ends f).1 = (ends e).2 ∧ (ends f).2 = (ends e).1)} := by
      exact (Set.ncard_pos).mpr ⟨e, Or.inl ⟨rfl,rfl⟩⟩
  · have hm := hmax (ends e).2
    rw [hleft] at he hmulti
    omega
  · have hm := hmax (ends e).1
    rw [hright] at he hmulti
    omega

theorem degree_sum {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e : Fin m, (ends e).1 ≠ (ends e).2) :
    (∑ v : Fin n, Set.ncard {f : Fin m | Incident ends f v}) = 2 * m := by
  classical
  have heq (w : Fin n) : Set.ncard {f : Fin m | Incident ends f w} =
      (Finset.univ.filter fun f => Incident ends f w).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp
  simp_rw [heq, Finset.card_filter]
  rw [Finset.sum_comm]
  have htwo (e : Fin m) :
      (∑ v : Fin n, if Incident ends e v then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun v => Incident ends e v) =
        {(ends e).1, (ends e).2} := by
      ext w
      simp [Incident, eq_comm]
    rw [hset, Finset.card_pair (hloop e)]
  simp_rw [htwo]
  simp [Nat.mul_comm]

theorem critical_average_two {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e : Fin m, (ends e).1 ≠ (ends e).2)
    (hcrit : EdgeCritical ends)
    (hlocal : ∀ e : Fin m,
      maxDegree ends + Set.ncard {f : Fin m |
        ((ends f).1 = (ends e).1 ∧ (ends f).2 = (ends e).2) ∨
        ((ends f).1 = (ends e).2 ∧ (ends f).2 = (ends e).1)} + 1 ≤
        Set.ncard {f : Fin m | Incident ends f (ends e).1} +
          Set.ncard {f : Fin m | Incident ends f (ends e).2})
    (hdelta : maxDegree ends = 2) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  have hlower : (∑ _v : Fin n, (2 : ℕ)) ≤
      ∑ v : Fin n, Set.ncard {f : Fin m | Incident ends f v} :=
    Finset.sum_le_sum (fun v _ => vertex_min_degree hcrit hlocal v)
  rw [degree_sum hloop] at hlower
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlower
  change n * 2 ≤ 2 * m at hlower
  rw [hdelta]
  omega

end CriticalMinDegree

namespace CriticalDensity
open OMA.S_arxiv_2606_12271

/-- In a color class each edge uses two different vertices and no vertex is repeated. -/
private theorem matching_capacity {n m d : ℕ} {ends : Ends n m}
    (loopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (V : Finset (Fin n)) (E : Finset (Fin m))
    (contained : ∀ e ∈ E, (ends e).1 ∈ V ∧ (ends e).2 ∈ V)
    (colorable : Colorable ends E d) : E.card ≤ d * (V.card / 2) := by
  classical
  obtain ⟨c, proper⟩ := colorable
  have perClass (j : Fin d) : Fintype.card {e : E // c e = j} ≤ V.card / 2 := by
    let endpoint (v : {e : E // c e = j} × Bool) : V :=
      if v.2 then ⟨(ends v.1.1.1).1, (contained _ v.1.1.2).1⟩
      else ⟨(ends v.1.1.1).2, (contained _ v.1.1.2).2⟩
    have inc (e : {e : E // c e = j}) (b : Bool) :
        Incident ends e.1.1 (endpoint (e,b)).1 := by
      cases b <;> simp [endpoint, Incident]
    have inj : Function.Injective endpoint := by
      rintro ⟨e,b⟩ ⟨f,a⟩ h
      have he : e = f := by
        by_contra hne
        have H := proper e.1 f.1 (endpoint (e,b)).1
          (fun eq => hne (Subtype.ext eq)) (inc e b) (by rw [h]; exact inc f a)
        exact H (e.2.trans f.2.symm)
      subst f
      have h' := congrArg Subtype.val h
      cases b <;> cases a <;> simp_all [endpoint, Ne.symm (loopless _)]
    have h := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h
    omega
  calc
    E.card = ∑ j : Fin d, Fintype.card {e : E // c e = j} := by
      simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv c)).symm
    _ ≤ ∑ _ : Fin d, V.card / 2 := Finset.sum_le_sum fun j _ => perClass j
    _ = _ := by simp

/-- Any overfull odd vertex set in a critical graph must occupy the entire graph. -/
theorem bound_of_overfull {n m : ℕ} {ends : Ends n m}
    (loopless : ∀ e, (ends e).1 ≠ (ends e).2) (hd : 2 ≤ maxDegree ends)
    (crit : EdgeCritical ends) (V : Finset (Fin n)) (E : Finset (Fin m))
    (contained : ∀ e ∈ E, (ends e).1 ∈ V ∧ (ends e).2 ∈ V)
    (odd : Odd V.card) (overfull : maxDegree ends * (V.card/2) < E.card) :
    (2 * maxDegree ends + 2) * n ≤ 6*m := by
  classical
  have full : ¬ (V ≠ Finset.univ ∨ E ≠ Finset.univ) := by
    intro hp
    exact (not_lt_of_ge (matching_capacity loopless V E contained
      (crit.2.2 V E contained hp))) overfull
  push Not at full
  obtain ⟨rfl,rfl⟩ := full
  simp only [Finset.card_univ, Fintype.card_fin] at odd overfull
  obtain ⟨t,ht⟩ := odd
  have hm : 0 < m := by omega
  have htwo : 2 ≤ n := by
    let e : Fin m := ⟨0,hm⟩
    have hne := loopless e
    have hval := Fin.val_ne_of_ne hne
    have h1 := (ends e).1.isLt
    have h2 := (ends e).2.isLt
    omega
  have ht1 : 1 ≤ t := by omega
  rw [show n / 2 = t by omega] at overfull
  generalize hdEq : maxDegree ends = d at hd overfull ⊢
  rw [ht]
  have h' : 2*(t-1) ≤ d * (t-1) := Nat.mul_le_mul_right _ hd
  have ht' : t = (t-1)+1 := by omega
  generalize t-1 = u at h' ht'
  rw [ht'] at overfull ⊢
  nlinarith

end CriticalDensity

namespace OMA.R_arxiv_2606_12271_R1
open OMA.S_arxiv_2606_12271

/-- The low-degree range proved on paper by Chen, Ma, Su and Wang.
Degree two and all graphs with an overfull odd subgraph are discharged below. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (ends : Ends n m), (∀ e, (ends e).1 ≠ (ends e).2) →
    3 ≤ maxDegree ends → maxDegree ends ≤ 8 → EdgeCritical ends →
    (∀ (V : Finset (Fin n)) (E : Finset (Fin m)),
      (∀ e ∈ E, (ends e).1 ∈ V ∧ (ends e).2 ∈ V) → Odd V.card →
        E.card ≤ maxDegree ends * (V.card / 2)) →
    (2 * maxDegree ends + 2) * n ≤ 6 * m

/-- Beyond the published low-degree range, only non-overfull critical graphs
with minimum degree two and the edge multiplicity constraints remain. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (ends : Ends n m), (∀ e, (ends e).1 ≠ (ends e).2) →
    9 ≤ maxDegree ends → EdgeCritical ends →
    (∀ (V : Finset (Fin n)) (E : Finset (Fin m)),
      (∀ e ∈ E, (ends e).1 ∈ V ∧ (ends e).2 ∈ V) → Odd V.card →
        E.card ≤ maxDegree ends * (V.card / 2)) →
    (∀ v : Fin n, 2 ≤ Set.ncard {f : Fin m | Incident ends f v}) →
    (∀ e : Fin m,
      maxDegree ends + Set.ncard {f : Fin m |
        ((ends f).1 = (ends e).1 ∧ (ends f).2 = (ends e).2) ∨
        ((ends f).1 = (ends e).2 ∧ (ends f).2 = (ends e).1)} + 1 ≤
        Set.ncard {f : Fin m | Incident ends f (ends e).1} +
        Set.ncard {f : Fin m | Incident ends f (ends e).2}) →
    (2 * maxDegree ends + 2) * n ≤ 6 * m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_12271.main := by
  classical
  intro low high n m ends loopless hd crit
  have edgeBound := CriticalEdgeLocal.criticalEdge_degree loopless crit
  by_cases htwo : maxDegree ends = 2
  · exact CriticalMinDegree.critical_average_two loopless crit edgeBound htwo
  by_cases hcap : (∀ (V : Finset (Fin n)) (E : Finset (Fin m)),
      (∀ e ∈ E, (ends e).1 ∈ V ∧ (ends e).2 ∈ V) → Odd V.card →
        E.card ≤ maxDegree ends * (V.card / 2))
  · by_cases small : maxDegree ends ≤ 8
    · exact low n m ends loopless (by omega) small crit hcap
    · exact high n m ends loopless (by omega) crit hcap
        (CriticalMinDegree.vertex_min_degree crit edgeBound) edgeBound
  · push Not at hcap
    obtain ⟨V,E,hVE,hodd,hcount⟩ := hcap
    exact CriticalDensity.bound_of_overfull loopless hd crit V E hVE hodd hcount

theorem residual_conditions (all : type_of% @OMA.S_arxiv_2606_12271.main) : H1 ∧ H2 := by
  constructor
  · intro n m ends loopless hd _ critical _
    exact all n m ends loopless (by omega) critical
  · intro n m ends loopless hd critical _ _ _
    exact all n m ends loopless (by omega) critical

end OMA.R_arxiv_2606_12271_R1
