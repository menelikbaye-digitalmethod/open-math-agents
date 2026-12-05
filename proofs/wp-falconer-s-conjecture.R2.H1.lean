-- Port: binary cylinder content, its strong subadditivity and the cylinder-probability construction (with digit labels) from proofs/Erdos1154.erdos_1154.variants.analytic_ring.lean; the interleaving map to Euclidean space, content positivity and ball bounds are new.
import OMAReductions.R_wp_falconer_s_conjecture_R2
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology Pointwise ENNReal NNReal

namespace FrostmanDyadic

abbrev Binary := ℕ → Fin 2

abbrev Word := Σ n : ℕ, Fin n → Fin 2

def cylinder (p : Word) : Set Binary := {x | ∀ i : Fin p.1, x i.val = p.2 i}

def head (x : Binary) (n : ℕ) : Word := ⟨n, fun i => x i.val⟩

theorem mem_head (x : Binary) (n : ℕ) : x ∈ cylinder (head x n) := fun _ => rfl

theorem head_eq {x : Binary} {p : Word} (hx : x ∈ cylinder p) : head x p.1 = p := by
  cases p with
  | mk n p =>
    change (⟨n, fun i => x i.val⟩ : Word) = ⟨n,p⟩
    congr
    exact funext hx

theorem cylinder_nonempty (p : Word) : (cylinder p).Nonempty := by
  classical
  exact ⟨fun i => if h : i < p.1 then p.2 ⟨i,h⟩ else 0,
    fun i => by simp [i.isLt]⟩

theorem isClopen_cylinder (p : Word) : IsClopen (cylinder p) := by
  have he : cylinder p = ⋂ i : Fin p.1, (fun x : Binary => x i.val) ⁻¹' {p.2 i} := by
    ext x
    simp [cylinder]
  rw [he]
  exact ⟨isClosed_iInter (fun i => isClosed_singleton.preimage (continuous_apply _)),
    isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply _))⟩

theorem isCompact_cylinder (p : Word) : IsCompact (cylinder p) :=
  (isClopen_cylinder p).isClosed.isCompact

theorem cylinder_subset_of_overlap {p q : Word} {x : Binary}
    (h : p.1 ≤ q.1) (hp : x ∈ cylinder p) (hq : x ∈ cylinder q) :
    cylinder q ⊆ cylinder p := by
  intro y hy i
  let j : Fin q.1 := ⟨i.val,i.isLt.trans_le h⟩
  exact (hy j).trans ((hq j).symm.trans (hp i))

theorem eq_of_overlap_of_length_eq {p q : Word} {x : Binary}
    (hp : x ∈ cylinder p) (hq : x ∈ cylinder q) (h : p.1 = q.1) : p = q :=
  (head_eq hp).symm.trans (h ▸ head_eq hq)

def weight (s : ℝ) (p : Word) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^(s * (p.1:ℝ))

def Covered (A : Set Binary) (C : Set Word) : Prop := A ⊆ ⋃ p : C, cylinder p.val

def cost (s : ℝ) (C : Set Word) : ℝ≥0∞ := ∑' p : C, weight s p.val

def content (s : ℝ) (A : Set Binary) : ℝ≥0∞ := ⨅ C : Set Word, ⨅ _ : Covered A C, cost s C

theorem content_mono (s : ℝ) : Monotone (content s) := by
  intro A B hAB
  exact le_iInf (fun C => le_iInf (fun hC => iInf_le_of_le C (iInf_le_of_le (hAB.trans hC) le_rfl)))

theorem content_le_cost (s : ℝ) {A : Set Binary} {C : Set Word} (hC : Covered A C) :
    content s A ≤ cost s C := iInf_le_of_le C (iInf_le _ hC)

theorem exists_cover_of_content_lt (s : ℝ) {A : Set Binary} {r : ℝ≥0∞}
    (h : content s A < r) : ∃ C : Set Word, Covered A C ∧ cost s C < r := by
  obtain ⟨C,hC,hlt⟩ := (by simpa only [content,iInf_lt_iff] using h : ∃ C, ∃ (_ : Covered A C), cost s C < r)
  exact ⟨C,hC,hlt⟩

theorem content_empty (s : ℝ) : content s ∅ = 0 :=
  le_antisymm ((content_le_cost s (C := ∅) (empty_subset _)).trans_eq (by simp [cost])) zero_le

theorem content_le_one (s : ℝ) (A : Set Binary) : content s A ≤ 1 := by
  let p : Word := ⟨0, fun i => i.elim0⟩
  refine (content_le_cost s (C := {p}) (fun x _ => mem_iUnion.mpr ⟨⟨p,rfl⟩,?_⟩)).trans_eq ?_
  · intro i
    exact i.elim0
  · simp [cost,weight,p]

private def coveredUnion (C : Set Word) : Set Binary := ⋃ p : C, cylinder p.val

private def prune (C : Set Word) : Set Word :=
  {p | p ∈ C ∧ ¬ ∃ q ∈ C, q.1 < p.1 ∧ cylinder p ⊆ cylinder q}

private theorem coveredUnion_prune (C : Set Word) : coveredUnion (prune C) = coveredUnion C := by
  classical
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨p.val,p.2.1⟩,hp⟩
  · intro x hx
    let S := {n : ℕ | ∃ p ∈ C, p.1=n ∧ x∈cylinder p}
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    have hex : ∃ n, n∈S := ⟨p.val.1,p.val,p.2,rfl,hp⟩
    obtain ⟨q,hq,hqn,hxq⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨q,hq,?_⟩,hxq⟩
    rintro ⟨w,hw,hlt,hsub⟩
    exact Nat.find_min hex (hqn ▸ hlt) ⟨w,hw,rfl,hsub hxq⟩

private def interCuts (C D : Set Word) : Set Word :=
  {p | (p ∈ C ∧ ∃ q ∈ D, q.1 ≤ p.1 ∧ cylinder p ⊆ cylinder q) ∨
       (p ∈ D ∧ ∃ q ∈ C, q.1 ≤ p.1 ∧ cylinder p ⊆ cylinder q)}

private theorem coveredUnion_interCuts (C D : Set Word) :
    coveredUnion C ∩ coveredUnion D ⊆ coveredUnion (interCuts C D) := by
  rintro x ⟨hC,hD⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hC
  obtain ⟨q,hq⟩ := mem_iUnion.mp hD
  rcases le_total p.val.1 q.val.1 with h | h
  · exact mem_iUnion.mpr ⟨⟨q.val,Or.inr ⟨q.2,p.val,p.2,h,cylinder_subset_of_overlap h hp hq⟩⟩,hq⟩
  · exact mem_iUnion.mpr ⟨⟨p.val,Or.inl ⟨p.2,q.val,q.2,h,cylinder_subset_of_overlap h hq hp⟩⟩,hp⟩

private theorem cost_pair (s : ℝ) (C D : Set Word) :
    cost s (prune (C∪D)) + cost s (interCuts C D) ≤ cost s C + cost s D := by
  classical
  have cost_eq (B : Set Word) : cost s B = ∑' p : Word, B.indicator (weight s) p :=
    tsum_subtype B (weight s)
  simp only [cost_eq, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum (fun p => ?_)
  have hC (h : p ∈ prune (C∪D)) : p∈C ∨ p∈D := h.1
  have hD (h : p ∈ interCuts C D) : p∈C ∨ p∈D := h.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  have hI (h₁ : p ∈ prune (C∪D)) (h₂ : p ∈ interCuts C D) : p ∈ C ∧ p∈D := by
    have he (q : Word) (hq : q ∈ C∪D) (hlen : q.1 ≤ p.1)
        (hsub : cylinder p ⊆ cylinder q) : p = q := by
      obtain ⟨x,hx⟩ := cylinder_nonempty p
      have heq : p.1 = q.1 := le_antisymm
        (le_of_not_gt (fun h => h₁.2 ⟨q,hq,h,hsub⟩)) hlen
      exact eq_of_overlap_of_length_eq hx (hsub hx) heq
    rcases h₂ with ⟨hp,q,hq,hl,hs⟩ | ⟨hp,q,hq,hl,hs⟩
    · exact ⟨hp,(he q (Or.inr hq) hl hs).symm ▸ hq⟩
    · exact ⟨(he q (Or.inl hq) hl hs).symm ▸ hq,hp⟩
  by_cases hc : p∈C <;> by_cases hd : p∈D <;> by_cases hp : p∈prune (C∪D) <;>
    by_cases hq : p∈interCuts C D <;> simp_all [Set.indicator]

/-- Dyadic content is strongly subadditive because intersecting cylinders are nested. -/
theorem content_union_inter_le (s : ℝ) (A B : Set Binary) :
    content s (A∪B) + content s (A∩B) ≤ content s A + content s B := by
  unfold content
  apply ENNReal.le_iInf₂_add_iInf₂
  intro C hC D hD
  have hCD : coveredUnion (C∪D) = coveredUnion C ∪ coveredUnion D := by
    ext x
    simp only [coveredUnion,mem_iUnion,Subtype.exists,exists_prop,mem_union]
    aesop
  have hU : Covered (A∪B) (prune (C∪D)) := by
    change A∪B ⊆ coveredUnion (prune (C∪D))
    rw [coveredUnion_prune,hCD]
    exact union_subset_union hC hD
  have hI : Covered (A∩B) (interCuts C D) :=
    (inter_subset_inter hC hD).trans (coveredUnion_interCuts C D)
  exact (add_le_add (content_le_cost s hU) (content_le_cost s hI)).trans (cost_pair s C D)


private theorem content_ne_top (s : ℝ) (A : Set Binary) : content s A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (content_le_one s A)


private abbrev Layer (n : ℕ) := Fin n → Fin 2

private def cell (n : ℕ) (u : Layer n) : Set Binary := cylinder ⟨n,u⟩

private theorem cell_zero (u : Layer 0) : cell 0 u = univ := by
  ext x
  simp only [cell,cylinder,mem_ofPred_eq,mem_univ,iff_true]
  intro i
  exact i.elim0

private theorem cell_snoc_subset {n : ℕ} (u : Layer n) (b : Fin 2) :
    cell (n+1) (Fin.snoc u b) ⊆ cell n u := by
  intro x hx i
  simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hx i.castSucc

private theorem cell_split {n : ℕ} (u : Layer n) :
    cell n u = cell (n+1) (Fin.snoc u 0) ∪ cell (n+1) (Fin.snoc u 1) := by
  apply Subset.antisymm ?_ (union_subset (cell_snoc_subset u 0) (cell_snoc_subset u 1))
  intro x hx
  have hb : x n = 0 ∨ x n = 1 := by rcases x n with ⟨d,hd⟩; interval_cases d <;> simp
  have aux (b : Fin 2) (h : x n = b) : x∈cell (n+1) (Fin.snoc u b) := by
    change ∀ i : Fin (n+1), _
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,Fin.snoc_last] using h
    · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hx j
  exact hb.elim (fun h => Or.inl (aux 0 h)) (fun h => Or.inr (aux 1 h))

private def cellContent (s : ℝ) (K : Set Binary) (n : ℕ) (u : Layer n) : ℝ≥0∞ :=
  content s (K ∩ cell n u)

private theorem cellContent_split (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    cellContent s K n u ≤
      cellContent s K (n+1) (Fin.snoc u 0) + cellContent s K (n+1) (Fin.snoc u 1) := by
  unfold cellContent
  rw [cell_split u, inter_union_distrib_left]
  exact (le_add_of_nonneg_right zero_le).trans (content_union_inter_le s _ _)

private def flow (s : ℝ) (K : Set Binary) : (n : ℕ) → Layer n → ℝ≥0∞
  | 0, _ => content s K
  | n+1, u =>
    let p := Fin.init u
    let left := min (flow s K n p) (cellContent s K (n+1) (Fin.snoc p 0))
    if u (Fin.last n) = 0 then left else flow s K n p - left

private theorem flow_snoc_zero (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    flow s K (n+1) (Fin.snoc u 0) = min (flow s K n u) (cellContent s K (n+1) (Fin.snoc u 0)) := by
  simp only [flow,Fin.init_snoc,Fin.snoc_last,ite_true]

private theorem flow_snoc_one (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    flow s K (n+1) (Fin.snoc u 1) = flow s K n u - min (flow s K n u) (cellContent s K (n+1) (Fin.snoc u 0)) := by
  rw [flow,Fin.init_snoc,Fin.snoc_last,if_neg (by decide : (1 : Fin 2) ≠ 0)]

private theorem flow_split (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    flow s K (n+1) (Fin.snoc u 0) + flow s K (n+1) (Fin.snoc u 1) = flow s K n u := by
  rw [flow_snoc_zero,flow_snoc_one]
  exact add_tsub_cancel_of_le (min_le_left _ _)

private theorem flow_le_cellContent (s : ℝ) (K : Set Binary) (n : ℕ) (u : Layer n) :
    flow s K n u ≤ cellContent s K n u := by
  induction n with
  | zero => simp [flow,cellContent,cell_zero]
  | succ n ih =>
    let p := Fin.init u
    have he : u = Fin.snoc p (u (Fin.last n)) := (Fin.snoc_init_self u).symm
    have hb : u (Fin.last n) = 0 ∨ u (Fin.last n) = 1 := by
      rcases u (Fin.last n) with ⟨d,hd⟩
      interval_cases d <;> simp
    rcases hb with h | h
    · rw [show u = Fin.snoc p 0 from he.trans (by rw [h]), flow_snoc_zero]
      exact min_le_right _ _
    · rw [show u = Fin.snoc p 1 from he.trans (by rw [h]), flow_snoc_one]
      rcases le_total (flow s K n p) (cellContent s K (n+1) (Fin.snoc p 0)) with H | H
      · rw [min_eq_left H,tsub_self]
        exact zero_le
      · rw [min_eq_right H]
        exact tsub_le_iff_right.mpr ((ih p).trans ((cellContent_split s K p).trans_eq (add_comm _ _)))

private theorem cellContent_le_weight (s : ℝ) (K : Set Binary) (n : ℕ) (u : Layer n) :
    cellContent s K n u ≤ weight s ⟨n,u⟩ := by
  have h : Covered (K ∩ cell n u) {⟨n,u⟩} := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨⟨n,u⟩,rfl⟩,hx.2⟩
  exact (content_le_cost s h).trans_eq (by simp [cost])

private theorem sum_snoc {n : ℕ} (f : Layer (n+1) → ℝ≥0∞) :
    ∑ u, f u = ∑ p, (f (Fin.snoc p 0) + f (Fin.snoc p 1)) := by
  let e : (Layer n × Fin 2) ≃ Layer (n+1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Fin 2))
  calc
    ∑ u, f u = ∑ p : Layer n × Fin 2, f (Fin.snoc p.1 p.2) :=
      (Fintype.sum_equiv e (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_prod_type,Fin.sum_univ_two]

private theorem sum_flow (s : ℝ) (K : Set Binary) (n : ℕ) :
    ∑ u, flow s K n u = content s K := by
  induction n with
  | zero =>
    let : Unique (Layer 0) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    simp [flow]
  | succ n ih => simpa only [sum_snoc,flow_split] using ih

private theorem child_subset_iff {n : ℕ} {p : Word} (hn : p.1 ≤ n) (u : Layer n) (b : Fin 2) :
    cell (n+1) (Fin.snoc u b) ⊆ cylinder p ↔ cell n u ⊆ cylinder p := by
  refine ⟨fun h => ?_, fun h => (cell_snoc_subset u b).trans h⟩
  obtain ⟨x,hx⟩ := cylinder_nonempty ⟨n+1,Fin.snoc u b⟩
  exact cylinder_subset_of_overlap hn (h hx) (cell_snoc_subset u b hx)

open Classical in
private theorem sum_flow_prefix (s : ℝ) (K : Set Binary) (p : Word) (n : ℕ) (hn : p.1 ≤ n) :
    (∑ u : Layer n, if cell n u ⊆ cylinder p then flow s K n u else 0) = flow s K p.1 p.2 := by
  classical
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have he (u : Layer p.1) : cell p.1 u ⊆ cylinder p ↔ u = p.2 := by
      constructor
      · intro h
        obtain ⟨x,hx⟩ := cylinder_nonempty ⟨p.1,u⟩
        have he := eq_of_overlap_of_length_eq hx (h hx) rfl
        cases p
        cases he
        rfl
      · rintro rfl
        exact Subset.rfl
    simp [he]
  | succ d ih =>
    rw [Nat.add_succ, sum_snoc]
    have hw : p.1 ≤ p.1+d := Nat.le_add_right _ _
    simp only [child_subset_iff hw]
    calc
      _ = ∑ u : Layer (p.1+d), if cell (p.1+d) u ⊆ cylinder p then flow s K (p.1+d) u else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        split <;> simp_all [flow_split]
      _ = _ := ih hw

private theorem nonempty_of_content_pos (s : ℝ) (K : Set Binary) (hK : 0 < content s K) :
    K.Nonempty := by
  by_contra! h
  rw [h, content_empty] at hK
  exact (lt_irrefl _ hK)

private theorem exists_depth_prob (s : ℝ) (K : Set Binary) (hK : 0 < content s K) (n : ℕ) :
    ∃ μ : ProbabilityMeasure K, ∀ p : Word, p.1 ≤ n →
      (μ : Measure K) (Subtype.val ⁻¹' cylinder p) ≤ weight s p / content s K := by
  classical
  obtain ⟨x0,hx0⟩ := nonempty_of_content_pos s K hK
  let x (u : Layer n) : K :=
    if h : (K ∩ cell n u).Nonempty then ⟨h.choose,h.choose_spec.1⟩ else ⟨x0,hx0⟩
  have hx (u : Layer n) (hu : (K ∩ cell n u).Nonempty) : (x u).val ∈ cell n u := by
    simpa only [x,dif_pos hu] using hu.choose_spec.2
  have hz (u : Layer n) (hu : ¬ (K ∩ cell n u).Nonempty) : flow s K n u = 0 := by
    refine le_antisymm ((flow_le_cellContent s K n u).trans_eq ?_) zero_le
    simp only [cellContent,Set.not_nonempty_iff_eq_empty.mp hu,content_empty]
  let w (u : Layer n) := flow s K n u / content s K
  have hw : ∑ u, w u = 1 := by
    simp only [w,div_eq_mul_inv]
    rw [← Finset.sum_mul,sum_flow,← div_eq_mul_inv,ENNReal.div_self hK.ne' (content_ne_top s K)]
  let P := (PMF.ofFintype w hw).toMeasure
  have hxm : Measurable x := measurable_of_countable x
  let μ : ProbabilityMeasure K :=
    ⟨P.map x, Measure.isProbabilityMeasure_map hxm.aemeasurable⟩
  refine ⟨μ,fun p hp => ?_⟩
  change (P.map x) (Subtype.val ⁻¹' cylinder p) ≤ _
  rw [Measure.map_apply hxm ((isClopen_cylinder p).isClosed.measurableSet.preimage measurable_subtype_coe)]
  change (PMF.ofFintype w hw).toMeasure _ ≤ _
  rw [PMF.toMeasure_apply_eq_tsum,tsum_fintype]
  calc
    _ ≤ ∑ u : Layer n, if cell n u ⊆ cylinder p then w u else 0 := by
      apply Finset.sum_le_sum
      intro u _
      rw [Set.indicator_apply,PMF.ofFintype_apply]
      by_cases he : (x u).val ∈ cylinder p
      · by_cases hnon : (K ∩ cell n u).Nonempty
        · have h : cell n u ⊆ cylinder p := cylinder_subset_of_overlap hp he (hx u hnon)
          simp [he,h]
        · simp [he,w,hz u hnon]
      · simp [he]
    _ = flow s K p.1 p.2 / content s K := by
      rw [show (∑ u : Layer n, if cell n u ⊆ cylinder p then w u else 0) =
          (∑ u : Layer n, if cell n u ⊆ cylinder p then flow s K n u else 0) *
            (content s K)⁻¹ from ?_,sum_flow_prefix s K p n hp, div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp [w,div_eq_mul_inv, *]
    _ ≤ weight s p / content s K := ENNReal.div_le_div_right
      ((flow_le_cellContent s K p.1 p.2).trans (cellContent_le_weight s K p.1 p.2)) _

/-- Construct a probability measure with cylinder mass bounded by normalized cylinder content. -/
theorem exists_cylinder_probability (s : ℝ) {K : Set Binary} (hK : IsCompact K)
    (hpos : 0 < content s K) : ∃ μ : Measure Binary, IsProbabilityMeasure μ ∧ μ K = 1 ∧
      ∀ p : Word, μ (cylinder p) ≤ weight s p / content s K := by
  classical
  let : MetricSpace Binary := PiNat.metricSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T (p : Word) : Set (ProbabilityMeasure K) :=
    {μ | (μ : Measure K) (Subtype.val ⁻¹' cylinder p) ≤ weight s p / content s K}
  have hclosed (p : Word) : IsClosed (T p) := by
    have hcont : Continuous fun μ : ProbabilityMeasure K => μ (Subtype.val ⁻¹' cylinder p) := by
      rw [continuous_iff_continuousAt]
      intro μ
      exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
        ((isClopen_cylinder p).preimage continuous_subtype_val)
    have hcont' := ENNReal.continuous_coe.comp hcont
    exact isClosed_le (by simpa only [Function.comp_def,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hcont') continuous_const
  have hfin (F : Finset Word) : ((univ : Set (ProbabilityMeasure K)) ∩ ⋂ p∈F, T p).Nonempty := by
    obtain ⟨μ,hμ⟩ := exists_depth_prob s K hpos (F.sup Sigma.fst)
    exact ⟨μ,mem_univ _,mem_iInter.mpr (fun p => mem_iInter.mpr (fun hp => hμ p (Finset.le_sup hp)))⟩
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty T hclosed hfin
  let ν := (μ : Measure K).map Subtype.val
  refine ⟨ν,Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable,?_,?_⟩
  · rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
    have he : Subtype.val ⁻¹' K = (univ : Set K) := Set.eq_univ_iff_forall.mpr (fun y => y.2)
    rw [he,measure_univ]
  · intro p
    rw [Measure.map_apply measurable_subtype_coe (isClopen_cylinder p).isClosed.measurableSet]
    exact mem_iInter.mp hμ p
private def label : (n : ℕ) → Layer n → ℕ
  | 0, _ => 0
  | n+1, u => 2*label n (Fin.init u) + (u (Fin.last n)).val

private theorem label_injective (n : ℕ) : Function.Injective (label n) := by
  induction n with
  | zero =>
    intro u v _
    exact funext fun i => i.elim0
  | succ n ih =>
    intro u v h
    have hu := (u (Fin.last n)).isLt
    have hv := (v (Fin.last n)).isLt
    have h' : 2*label n (Fin.init u)+(u (Fin.last n)).val =
        2*label n (Fin.init v)+(v (Fin.last n)).val := h
    have he : Fin.init u = Fin.init v := ih (by omega)
    have hb : u (Fin.last n) = v (Fin.last n) := Fin.ext (by omega)
    calc
      u = Fin.snoc (Fin.init u) (u (Fin.last n)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (Fin.init v) (v (Fin.last n)) := by rw [he,hb]
      _ = v := Fin.snoc_init_self _

private theorem label_head (x : Binary) (n : ℕ) :
    (label n (head x n).2 : ℝ) =
      (2:ℝ)^n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm x i := by
  induction n with
  | zero => simp [label]
  | succ n ih =>
    change ((2*label n (head x n).2+(x n).val : ℕ) : ℝ) = _
    rw [Nat.cast_add,Nat.cast_mul,ih,Finset.sum_range_succ]
    simp only [Real.ofDigitsTerm,Nat.cast_ofNat]
    have h : (2:ℝ)^(n+1) ≠ 0 := by positivity
    field_simp
    rw [pow_succ]
    ring

private theorem label_interval (n : ℕ) (u : Layer n) {x : Binary} (hx : x ∈ cell n u) :
    (label n u : ℝ) ≤ (2:ℝ)^n * Real.ofDigits x ∧
    (2:ℝ)^n * Real.ofDigits x ≤ (label n u : ℝ)+1 := by
  have hh : (head x n).2 = u := by
    funext i
    exact hx i
  have he := label_head x n
  rw [hh] at he
  rw [Real.ofDigits_eq_sum_add_ofDigits x n, mul_add, ← he]
  have hpow : (2:ℝ)^n ≠ 0 := by positivity
  simp only [Nat.cast_ofNat]
  rw [← mul_assoc,mul_inv_cancel₀ hpow,one_mul]
  exact ⟨le_add_of_nonneg_right (Real.ofDigits_nonneg _),add_le_add_right (Real.ofDigits_le_one _) _⟩

end FrostmanDyadic

namespace FrostmanEuclid

open FrostmanDyadic

/-- The digits of coordinate `j` in the interleaved binary expansion. -/
def coord (d j : ℕ) (x : Binary) : Binary := fun k => x (d * k + j)

theorem continuous_coord (d j : ℕ) : Continuous (coord d j) :=
  continuous_pi fun k => continuous_apply _

/-- Interleaved binary digits give a point of the box `∏ [c j, c j + R]`. -/
def Phi (d : ℕ) (c : Fin d → ℝ) (R : ℝ) (x : Binary) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => c j + R * Real.ofDigits (coord d j x))

theorem Phi_apply (d : ℕ) (c : Fin d → ℝ) (R : ℝ) (x : Binary) (j : Fin d) :
    Phi d c R x j = c j + R * Real.ofDigits (coord d j x) := rfl

theorem continuous_Phi (d : ℕ) (c : Fin d → ℝ) (R : ℝ) : Continuous (Phi d c R) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_const.add
    (continuous_const.mul (Real.continuous_ofDigits.comp (continuous_coord d j))))

theorem coord_eq_of_mem_cylinder {d : ℕ} {p : Word} {x y : Binary} (hx : x ∈ cylinder p)
    (hy : y ∈ cylinder p) (j : Fin d) (k : ℕ) (hk : k < p.1 / d) :
    coord d j x k = coord d j y k := by
  have h1 : d * (k + 1) ≤ d * (p.1 / d) := Nat.mul_le_mul_left _ hk
  have h2 : d * (p.1 / d) ≤ p.1 := Nat.mul_div_le p.1 d
  have hj := j.isLt
  have h : d * k + j.val < p.1 := by rw [mul_add] at h1; omega
  exact (hx ⟨_, h⟩).trans (hy ⟨_, h⟩).symm

theorem dist_Phi_le {d : ℕ} (c : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) {p : Word} {x y : Binary}
    (hx : x ∈ cylinder p) (hy : y ∈ cylinder p) :
    dist (Phi d c R x) (Phi d c R y) ≤ d * (R * ((2:ℝ) ^ (p.1 / d))⁻¹) := by
  rw [EuclideanSpace.dist_eq]
  set δ := R * ((2:ℝ) ^ (p.1 / d))⁻¹ with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hj : ∀ j : Fin d, dist (Phi d c R x j) (Phi d c R y j) ≤ δ := by
    intro j
    have he : Phi d c R x j - Phi d c R y j =
        R * (Real.ofDigits (coord d j x) - Real.ofDigits (coord d j y)) := by
      simp only [Phi_apply]; ring
    rw [Real.dist_eq, he, abs_mul, abs_of_nonneg hR]
    apply mul_le_mul_of_nonneg_left _ hR
    have := Real.abs_ofDigits_sub_ofDigits_le (b := 2) (x := coord d j x) (y := coord d j y)
      (n := p.1 / d) (fun k hk => coord_eq_of_mem_cylinder hx hy j k hk)
    simpa using this
  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith
  calc Real.sqrt (∑ j, dist (Phi d c R x j) (Phi d c R y j) ^ 2)
      ≤ Real.sqrt ((d * δ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc ∑ j, dist (Phi d c R x j) (Phi d c R y j) ^ 2 ≤ ∑ _j : Fin d, δ ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (hj j) 2
          _ = d * δ ^ 2 := by simp
          _ ≤ (d * δ) ^ 2 := by nlinarith [sq_nonneg δ]
    _ = d * δ := Real.sqrt_sq (by positivity)


open Metric

theorem ediam_Phi_cylinder_le {d : ℕ} (c : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R) (p : Word) :
    ediam (Phi d c R '' cylinder p) ≤ ENNReal.ofReal (d * (R * ((2:ℝ) ^ (p.1 / d))⁻¹)) := by
  apply ediam_le_iff.mpr
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_Phi_le c hR hx hy)

theorem ediam_rpow_le {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) {R : ℝ} (hR : 0 < R) {s : ℝ}
    (hs : 0 < s) (p : Word) :
    ediam (Phi d c R '' cylinder p) ^ s ≤ ENNReal.ofReal ((2 * d * R) ^ s) * weight (s / d) p := by
  have hreal : (d * (R * ((2:ℝ) ^ (p.1 / d))⁻¹)) ^ s ≤
      (2 * d * R) ^ s * (1/2 : ℝ) ^ ((s / d) * p.1) := by
    set n := p.1 / d with hn
    have hdR : (0:ℝ) < d := by exact_mod_cast hd
    have he : (d:ℝ) * (R * ((2:ℝ) ^ n)⁻¹) = (2 * d * R) * (1/2:ℝ) ^ (n+1) := by
      rw [one_div_pow, pow_succ]; field_simp
    rw [he, Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    have hL : (p.1 : ℝ) ≤ d * (n + 1) := by exact_mod_cast (Nat.lt_mul_div_succ p.1 hd).le
    rw [div_mul_eq_mul_div, div_le_iff₀ hdR]
    push_cast
    nlinarith
  calc ediam (Phi d c R '' cylinder p) ^ s
      ≤ (ENNReal.ofReal (d * (R * ((2:ℝ) ^ (p.1 / d))⁻¹))) ^ s :=
        ENNReal.rpow_le_rpow (ediam_Phi_cylinder_le c hR.le p) hs.le
    _ = ENNReal.ofReal ((d * (R * ((2:ℝ) ^ (p.1 / d))⁻¹)) ^ s) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le
    _ ≤ ENNReal.ofReal ((2 * d * R) ^ s * (1/2 : ℝ) ^ ((s / d) * p.1)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        have hw : weight (s / d) p = ENNReal.ofReal ((1/2:ℝ) ^ ((s / d) * p.1)) := by
          rw [weight, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)]
          congr 1
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        rw [ENNReal.ofReal_mul (by positivity), hw]

theorem content_pos {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) {R : ℝ} (hR : 0 < R) {s : ℝ}
    (hs : 0 < s) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ range (Phi d c R))
    (hdim : ENNReal.ofReal s < dimH E) :
    0 < content (s / d) (Phi d c R ⁻¹' E) := by
  by_contra! hz
  have hz' : content (s / d) (Phi d c R ⁻¹' E) = 0 := le_antisymm hz zero_le
  set M := ENNReal.ofReal ((2 * d * R) ^ s) with hM
  have hMtop : M ≠ ⊤ := ENNReal.ofReal_ne_top
  let η : ℕ → ℝ≥0∞ := fun k => (2:ℝ≥0∞)⁻¹ ^ k
  have hη (k : ℕ) : content (s / d) (Phi d c R ⁻¹' E) < η k := by
    rw [hz']
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
  choose C hC HC using fun k => exists_cover_of_content_lt (s / d) (hη k)
  let U (k : ℕ) (p : C k) := Phi d c R '' cylinder p.val
  let r : ℕ → ℝ≥0∞ := fun k => (M * η k) ^ s⁻¹
  have hηlim : Tendsto η atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hMη : Tendsto (fun k => M * η k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hηlim (Or.inr hMtop)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := s⁻¹)).tendsto 0).comp hMη
    simpa [r, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hs)] using this
  have hsum (k : ℕ) : ∑' p : C k, ediam (U k p) ^ s ≤ M * η k := by
    calc ∑' p : C k, ediam (U k p) ^ s ≤ ∑' p : C k, M * weight (s / d) p.val :=
          ENNReal.tsum_le_tsum fun p => ediam_rpow_le hd c hR hs p.val
      _ = M * cost (s / d) (C k) := ENNReal.tsum_mul_left
      _ ≤ M * η k := by gcongr; exact (HC k).le
  have hdiam (k : ℕ) (p : C k) : ediam (U k p) ≤ r k := by
    have h1 : ediam (U k p) ^ s ≤ M * η k :=
      (ENNReal.le_tsum (f := fun p : C k => ediam (U k p) ^ s) p).trans (hsum k)
    calc ediam (U k p) = (ediam (U k p) ^ s) ^ s⁻¹ := (ENNReal.rpow_rpow_inv hs.ne' _).symm
      _ ≤ r k := ENNReal.rpow_le_rpow h1 (inv_nonneg.mpr hs.le)
  have hcover (k : ℕ) : E ⊆ ⋃ p, U k p := by
    intro y hy
    obtain ⟨x, rfl⟩ := hE hy
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hC k hy)
    exact mem_iUnion.mpr ⟨p, x, hp, rfl⟩
  have hm := Measure.hausdorffMeasure_le_liminf_tsum s E r hrlim U
    (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
  have hzero : μH[s] E = 0 := le_antisymm
    (hm.trans ((liminf_le_liminf (Eventually.of_forall hsum)).trans_eq hMη.liminf_eq)) zero_le
  have hs' : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < dimH E := hdim
  have htop := hausdorffMeasure_of_lt_dimH hs'
  rw [Real.coe_toNNReal _ hs.le] at htop
  exact ENNReal.top_ne_zero (htop.symm.trans hzero)


theorem coord_interleave {d : ℕ} (hd : 0 < d) (z : Fin d → Binary) (j : Fin d) :
    coord d j (fun m => z ⟨m % d, Nat.mod_lt _ hd⟩ (m / d)) = z j := by
  funext k
  have h1 : (d * k + j.val) % d = j.val := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt j.isLt
  have h2 : (d * k + j.val) / d = k := by
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
  exact congrArg₂ (fun (a : Fin d) (b : ℕ) => z a b) (Fin.ext h1) h2

theorem box_subset_range {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin d)) (hy : ∀ j, c j ≤ y j ∧ y j ≤ c j + R) :
    y ∈ range (Phi d c R) := by
  have h : ∀ j : Fin d, ∃ z : Binary, Real.ofDigits z = (y j - c j) / R := by
    intro j
    have hmem : (y j - c j) / R ∈ Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [(hy j).1]) hR.le
      · rw [div_le_one hR]; linarith [(hy j).2]
    obtain ⟨z, _, hz⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hmem
    exact ⟨z, hz⟩
  choose z hz using h
  refine ⟨fun m => z ⟨m % d, Nat.mod_lt _ hd⟩ (m / d), ?_⟩
  ext j
  rw [Phi_apply, coord_interleave hd z j, hz j]
  have : R * ((y j - c j) / R) = y j - c j := by field_simp
  linarith

/-- Points whose first `n` digits in every coordinate have prescribed labels. -/
def T (d n : ℕ) (m : Fin d → ℕ) : Set Binary :=
  {x | ∀ j : Fin d, label n (head (coord d j x) n).2 = m j}

theorem T_subset_cylinder {d n : ℕ} (hd : 0 < d) {m : Fin d → ℕ} {x0 : Binary}
    (h0 : x0 ∈ T d n m) : T d n m ⊆ cylinder (head x0 (d * n)) := by
  intro x hx i
  have hj : i.val % d < d := Nat.mod_lt _ hd
  have hk : i.val / d < n := by
    have h := i.isLt
    change i.val < d * n at h
    exact (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_lt_of_eq h (Nat.mul_comm d n))
  have hlab : label n (head (coord d (i.val % d) x) n).2 =
      label n (head (coord d (i.val % d) x0) n).2 :=
    (hx ⟨_, hj⟩).trans (h0 ⟨_, hj⟩).symm
  have heq := congrFun (label_injective n hlab) ⟨i.val / d, hk⟩
  have hi : d * (i.val / d) + i.val % d = i.val := Nat.div_add_mod _ _
  change x i.val = x0 i.val
  have : x (d * (i.val / d) + i.val % d) = x0 (d * (i.val / d) + i.val % d) := heq
  rwa [hi] at this

/-- Lower end of the window of labels met by a ball. -/
def bnd {d : ℕ} (n : ℕ) (c : Fin d → ℝ) (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℕ :=
  ⌈(2:ℝ) ^ n * (y j - c j) / R - 2⌉₊

theorem preimage_ball_subset {d : ℕ} (c : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (n : ℕ) (hn : (2:ℝ) ^ n * t ≤ R) :
    Phi d c R ⁻¹' Metric.ball y t ⊆
      ⋃ m ∈ Fintype.piFinset (fun j : Fin d => Finset.Icc (bnd n c R y j) (bnd n c R y j + 3)),
        T d n m := by
  intro x hx
  refine mem_iUnion₂.mpr ⟨fun j => label n (head (coord d j x) n).2, ?_, fun j => rfl⟩
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have hdist : |Phi d c R x j - y j| < t := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le (Phi d c R x) y j).trans_lt hx
  have hl := label_interval n (head (coord d j x) n).2 (mem_head (coord d j x) n)
  set o := Real.ofDigits (coord d j x)
  set P : ℝ := (2:ℝ) ^ n with hP
  have hPpos : 0 < P := by positivity
  set a := P * (y j - c j) / R with ha
  have key : P * o - a = P * (Phi d c R x j - y j) / R := by
    rw [Phi_apply, ha]; field_simp; ring
  have hlt : |P * o - a| < 1 := by
    rw [key, abs_div, abs_mul, abs_of_pos hPpos, abs_of_pos hR, div_lt_one hR]
    calc P * |Phi d c R x j - y j| < P * t := mul_lt_mul_of_pos_left hdist hPpos
      _ ≤ R := hn
  rw [abs_lt] at hlt
  set L := label n (head (coord d j x) n).2
  constructor
  · exact Nat.ceil_le.mpr (by linarith [hl.1, hl.2])
  · have hc := Nat.le_ceil (a - 2)
    show L ≤ ⌈a - 2⌉₊ + 3
    have : (L : ℝ) ≤ (⌈a - 2⌉₊ : ℝ) + 3 := by linarith [hl.1, hl.2]
    exact_mod_cast this


theorem real_bound {s R t κr : ℝ} (hs : 0 < s) (hR : 0 < R) (ht : 0 < t) (hκ : 0 < κr) (d n : ℕ)
    (hn : R < 2 ^ (n+1) * t) :
    4 ^ d * ((1/2 : ℝ) ^ (s * n) / κr) ≤ (4 ^ d * 2 ^ s / (R ^ s * κr) + 1 / R ^ s) * t ^ s := by
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  have h1 : (1/2 : ℝ) ^ n ≤ 2 * t / R := by
    rw [le_div_iff₀ hR, one_div_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ h2n]
    rw [pow_succ] at hn
    linarith
  have h2 : (1/2 : ℝ) ^ (s * n) ≤ (2 * t / R) ^ s := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) h1 hs.le
  have h3 : (2 * t / R) ^ s = 2 ^ s * t ^ s / R ^ s := by
    rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) ht.le]
  have hRs : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have hts : 0 < t ^ s := Real.rpow_pos_of_pos ht s
  calc 4 ^ d * ((1/2 : ℝ) ^ (s * n) / κr) ≤ 4 ^ d * (2 ^ s * t ^ s / R ^ s / κr) := by
        gcongr
        exact h3 ▸ h2
    _ = 4 ^ d * 2 ^ s / (R ^ s * κr) * t ^ s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hts.le

theorem frostman {d : ℕ} (hd : 0 < d) (E : Set (EuclideanSpace ℝ (Fin d))) (hE : IsCompact E)
    (s : ℝ) (hs : 0 < s) (hdim : ENNReal.ofReal s < dimH E) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧ μ.support ⊆ E ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ, 0 < t →
        μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s) := by
  obtain ⟨r, hr⟩ := hE.isBounded.subset_closedBall 0
  set ρ := max r 1 with hρ
  have hρpos : 0 < ρ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let c : Fin d → ℝ := fun _ => -ρ
  set R := 2 * ρ with hRdef
  have hR : 0 < R := by positivity
  have hrange : E ⊆ range (Phi d c R) := by
    intro y hy
    apply box_subset_range hd c hR y
    intro j
    have h1 := PiLp.dist_apply_le y 0 j
    have h2 : dist y 0 ≤ r := Metric.mem_closedBall.mp (hr hy)
    have h0 : dist (y j) ((0 : EuclideanSpace ℝ (Fin d)) j) = |y j| := by simp [Real.dist_eq]
    have h3 : |y j| ≤ ρ := by linarith [le_max_left r 1]
    rw [abs_le] at h3
    constructor <;> simp only [c, hRdef] <;> linarith [h3.1, h3.2]
  have hcont := continuous_Phi d c R
  have hmeas : Measurable (Phi d c R) := hcont.measurable
  set K := Phi d c R ⁻¹' E with hKdef
  have hKc : IsClosed K := hE.isClosed.preimage hcont
  have hK : IsCompact K := hKc.isCompact
  have hpos := content_pos hd c hR hs hrange hdim
  obtain ⟨μ0, hP, hμK, hμc⟩ := exists_cylinder_probability (s / d) hK hpos
  set κ := content (s / d) K with hκ
  have hκtop : κ ≠ ⊤ := content_ne_top _ _
  have hκr : 0 < κ.toReal := ENNReal.toReal_pos hpos.ne' hκtop
  refine ⟨μ0.map (Phi d c R), Measure.isProbabilityMeasure_map hmeas.aemeasurable, ?_, ?_⟩
  · apply Measure.support_subset_of_isClosed hE.isClosed
    rw [mem_ae_iff, Measure.map_apply hmeas hE.isClosed.measurableSet.compl, preimage_compl]
    exact (prob_compl_eq_zero_iff hKc.measurableSet).mpr hμK
  · refine ⟨4 ^ d * 2 ^ s / (R ^ s * κ.toReal) + 1 / R ^ s, by positivity, ?_⟩
    intro y t ht
    rw [Measure.map_apply hmeas Metric.isOpen_ball.measurableSet]
    by_cases htR : R ≤ t
    · calc μ0 (Phi d c R ⁻¹' Metric.ball y t) ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 1 ≤ (t / R) ^ s := Real.one_le_rpow ((one_le_div hR).mpr htR) hs.le
          rw [Real.div_rpow ht.le hR.le] at h1
          have hRs : 0 < R ^ s := Real.rpow_pos_of_pos hR s
          have hts : 0 < t ^ s := Real.rpow_pos_of_pos ht s
          have : 0 ≤ 4 ^ d * 2 ^ s / (R ^ s * κ.toReal) * t ^ s := by positivity
          calc (1:ℝ) ≤ t ^ s / R ^ s := h1
            _ = 1 / R ^ s * t ^ s := by ring
            _ ≤ _ := by rw [add_mul]; linarith
    · push_neg at htR
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := R / t)
        (by rw [le_div_iff₀ ht]; linarith) (by norm_num : (1:ℝ) < 2)
      have hnt : (2:ℝ) ^ n * t ≤ R := by rwa [le_div_iff₀ ht] at hn1
      have hnR : R < 2 ^ (n+1) * t := by rwa [div_lt_iff₀ ht] at hn2
      set F := Fintype.piFinset (fun j : Fin d => Finset.Icc (bnd n c R y j) (bnd n c R y j + 3))
      set W : ℝ≥0∞ := weight (s / d) ⟨d * n, fun _ => 0⟩ / κ with hW
      have hT (m : Fin d → ℕ) : μ0 (T d n m) ≤ W := by
        by_cases hne : (T d n m).Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          exact (measure_mono (T_subset_cylinder hd hx0)).trans (hμc _)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le
      have hcard4 (j : Fin d) : (Finset.Icc (bnd n c R y j) (bnd n c R y j + 3)).card = 4 := by
        rw [Nat.card_Icc]; omega
      have hcard : (F.card : ℝ≥0∞) = 4 ^ d := by
        rw [Fintype.card_piFinset]
        simp only [hcard4, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        norm_num
      have hWeq : W = ENNReal.ofReal ((1/2 : ℝ) ^ (s * n) / κ.toReal) := by
        rw [hW, ENNReal.ofReal_div_of_pos hκr, ENNReal.ofReal_toReal hκtop, weight]
        congr 1
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ) < 1/2), one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        have : s / d * ((⟨d * n, fun _ => 0⟩ : Word).1 : ℝ) = s * n := by
          change s / d * ((d * n : ℕ) : ℝ) = s * n
          push_cast; field_simp
        rw [this]; norm_num
      calc μ0 (Phi d c R ⁻¹' Metric.ball y t) ≤ μ0 (⋃ m ∈ F, T d n m) :=
            measure_mono (preimage_ball_subset c hR y n hnt)
        _ ≤ ∑ m ∈ F, μ0 (T d n m) := measure_biUnion_finset_le F _
        _ ≤ ∑ _m ∈ F, W := Finset.sum_le_sum fun m _ => hT m
        _ = F.card * W := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (4 ^ d * ((1/2 : ℝ) ^ (s * n) / κ.toReal)) := by
            rw [hcard, hWeq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
            norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal (real_bound hs hR ht hκr d n hnR)

end FrostmanEuclid

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R2.H1 := by
  intro d E hE s hs hdim
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    have hsub : E.Subsingleton := fun x _ y _ => by ext i; exact i.elim0
    rw [dimH_subsingleton hsub] at hdim
    exact (not_lt_of_ge zero_le) hdim
  · exact FrostmanEuclid.frostman hd E hE s hs hdim
