import OMAStatements.S_arxiv_2401_12397

/-!
Proof of Kozma-Nitzan Conjecture 1 (post-FKG inequality for percolation on finite graphs)

Follows Jean-Baptiste Gouere's elementary exposition (2026) of the proof via:
1. Pure finite-sum Bernoulli product weights and a single edge-disjoint factorization lemma.
2. Vertex-cluster exploration locality and cluster-off conditioning without measure theory.
3. The two-step BHK resampling operator `G_r`, whose oscillation contracts geometrically by
   Doeblin minorization at the empty configuration.
4. Downward induction on `r` in the positive cone spanned by the columns of the lower
   unitriangular matrix `H_{i,j} = P_{D_j}(x_i <-> x_j)`.
5. Extension from `0 < p e < 1` to `0 <= p e <= 1` by continuity along `p_eps`.
-/

namespace Arxiv240112397

open Classical
open scoped BigOperators

section PercolationBasics

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Product Bernoulli weight of configuration `S` on edge set `E`. -/
noncomputable def wtOn (E : Finset (Sym2 V)) (p : Sym2 V → ℝ) (S : Finset (Sym2 V)) : ℝ :=
  (∏ e ∈ S, p e) * (∏ e ∈ E \ S, (1 - p e))

/-- Product Bernoulli weight on `G.edgeFinset`. -/
noncomputable def wt (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) : ℝ :=
  wtOn G.edgeFinset p S

/-- Expectation under independent edge percolation on `G`. -/
noncomputable def Eexp (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (f : Finset (Sym2 V) → ℝ) : ℝ :=
  ∑ S ∈ G.edgeFinset.powerset, wt G p S * f S

/-- Probability of an event `E` on `G`. -/
noncomputable def prob (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (E : Finset (Sym2 V) → Prop) : ℝ :=
  Eexp G p (fun S => if E S then 1 else 0)

lemma oma_prob_eq (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (E : Finset (Sym2 V) → Prop) :
    OMA.S_arxiv_2401_12397.prob G p E = prob G p E := by
  unfold OMA.S_arxiv_2401_12397.prob prob Eexp wt wtOn
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1

omit [Fintype V] in
lemma sum_wtOn_powerset (E : Finset (Sym2 V)) (p : Sym2 V → ℝ) :
    ∑ S ∈ E.powerset, wtOn E p S = 1 := by
  induction E using Finset.induction_on with
  | empty => simp [wtOn]
  | @insert a E ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ E.powerset, wtOn (insert a E) p S =
          (1 - p a) * ∑ S ∈ E.powerset, wtOn E p S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        have hsd : insert a E \ S = insert a (E \ S) := by
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | heE, heS⟩
            · left; rfl
            · right; exact ⟨heE, heS⟩
          · rintro (rfl | ⟨heE, heS⟩)
            · exact ⟨Or.inl rfl, haS⟩
            · exact ⟨Or.inr heE, heS⟩
        have haEs : a ∉ E \ S := fun h => ha (Finset.mem_sdiff.mp h).1
        unfold wtOn
        rw [hsd, Finset.prod_insert haEs]
        ring
      have h2 : ∑ S ∈ E.powerset.image (insert a), wtOn (insert a E) p S =
          p a * ∑ S ∈ E.powerset, wtOn E p S := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          have hsd : insert a E \ insert a S = E \ S := by
            ext e
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨rfl | heE, hne, heS⟩
              · exact (hne rfl).elim
              · exact ⟨heE, heS⟩
            · rintro ⟨heE, heS⟩
              refine ⟨Or.inr heE, ?_, heS⟩
              rintro rfl
              exact ha heE
          unfold wtOn
          rw [hsd, Finset.prod_insert haS]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hSim
      rcases Finset.mem_image.mp hSim with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

omit [Fintype V] in
lemma wtOn_pos (E : Finset (Sym2 V)) (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (S : Finset (Sym2 V)) :
    0 < wtOn E p S := by
  unfold wtOn
  apply mul_pos
  · exact Finset.prod_pos fun e _ => (hp e).1
  · exact Finset.prod_pos fun e _ => sub_pos.mpr (hp e).2

omit [Fintype V] in
lemma wtOn_nonneg (E : Finset (Sym2 V)) (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (S : Finset (Sym2 V)) :
    0 ≤ wtOn E p S := by
  unfold wtOn
  apply mul_nonneg
  · exact Finset.prod_nonneg fun e _ => (hp e).1
  · exact Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2

lemma wt_pos (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (S : Finset (Sym2 V)) :
    0 < wt G p S :=
  wtOn_pos G.edgeFinset p hp S

lemma wt_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (S : Finset (Sym2 V)) :
    0 ≤ wt G p S :=
  wtOn_nonneg G.edgeFinset p hp S

omit [Fintype V] in
lemma wtOn_union {A B S₁ S₂ : Finset (Sym2 V)} (p : Sym2 V → ℝ)
    (hAB : Disjoint A B) (hS₁ : S₁ ⊆ A) (hS₂ : S₂ ⊆ B) :
    wtOn (A ∪ B) p (S₁ ∪ S₂) = wtOn A p S₁ * wtOn B p S₂ := by
  have hS : Disjoint S₁ S₂ := hAB.mono hS₁ hS₂
  have hsd : (A ∪ B) \ (S₁ ∪ S₂) = (A \ S₁) ∪ (B \ S₂) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨heA | heB, he1, he2⟩
      · exact Or.inl ⟨heA, he1⟩
      · exact Or.inr ⟨heB, he2⟩
    · rintro (⟨heA, he1⟩ | ⟨heB, he2⟩)
      · exact ⟨Or.inl heA, he1, fun h => Finset.disjoint_left.mp hAB heA (hS₂ h)⟩
      · exact ⟨Or.inr heB, fun h => Finset.disjoint_left.mp hAB (hS₁ h) heB, he2⟩
  have hsdDisj : Disjoint (A \ S₁) (B \ S₂) :=
    hAB.mono Finset.sdiff_subset Finset.sdiff_subset
  unfold wtOn
  rw [Finset.prod_union hS, hsd, Finset.prod_union hsdDisj]
  ring

omit [Fintype V] in
lemma sum_powerset_union {A B : Finset (Sym2 V)} (hAB : Disjoint A B)
    (f : Finset (Sym2 V) → ℝ) :
    ∑ S ∈ (A ∪ B).powerset, f S =
      ∑ S₁ ∈ A.powerset, ∑ S₂ ∈ B.powerset, f (S₁ ∪ S₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  · intro x hx y hy hxy
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
    have hx1' := Finset.mem_powerset.mp hx1
    have hx2' := Finset.mem_powerset.mp hx2
    have hy1' := Finset.mem_powerset.mp hy1
    have hy2' := Finset.mem_powerset.mp hy2
    have h1 : x.1 = y.1 := by
      have hL : (x.1 ∪ x.2) ∩ A = x.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1',
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hx2'), Finset.union_empty]
      have hR : (y.1 ∪ y.2) ∩ A = y.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hy1',
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hy2'), Finset.union_empty]
      rw [← hL, ← hR, hxy]
    have h2 : x.2 = y.2 := by
      have hL : (x.1 ∪ x.2) ∩ B = x.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2',
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hx1'), Finset.empty_union]
      have hR : (y.1 ∪ y.2) ∩ B = y.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hy2',
          Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hy1'), Finset.empty_union]
      rw [← hL, ← hR, hxy]
    exact Prod.ext h1 h2
  · intro S hS
    refine ⟨(S ∩ A, S ∩ B), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]

lemma Eexp_const (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ) (c : ℝ) :
    Eexp G p (fun _ => c) = c := by
  unfold Eexp wt
  rw [← Finset.sum_mul, sum_wtOn_powerset, one_mul]

lemma Eexp_add (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (f g : Finset (Sym2 V) → ℝ) :
    Eexp G p (fun S => f S + g S) = Eexp G p f + Eexp G p g := by
  unfold Eexp
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma Eexp_sub (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (f g : Finset (Sym2 V) → ℝ) :
    Eexp G p (fun S => f S - g S) = Eexp G p f - Eexp G p g := by
  unfold Eexp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma Eexp_const_mul (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (c : ℝ) (f : Finset (Sym2 V) → ℝ) :
    Eexp G p (fun S => c * f S) = c * Eexp G p f := by
  unfold Eexp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma Eexp_mul_const (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (f : Finset (Sym2 V) → ℝ) (c : ℝ) :
    Eexp G p (fun S => f S * c) = Eexp G p f * c := by
  unfold Eexp
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma Eexp_congr (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {f g : Finset (Sym2 V) → ℝ} (h : ∀ S ∈ G.edgeFinset.powerset, f S = g S) :
    Eexp G p f = Eexp G p g :=
  Finset.sum_congr rfl fun S hS => by rw [h S hS]

lemma Eexp_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) {f : Finset (Sym2 V) → ℝ}
    (hf : ∀ S ∈ G.edgeFinset.powerset, 0 ≤ f S) :
    0 ≤ Eexp G p f :=
  Finset.sum_nonneg fun S hS => mul_nonneg (wt_nonneg G p hp S) (hf S hS)

lemma Eexp_mono (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) {f g : Finset (Sym2 V) → ℝ}
    (hfg : ∀ S ∈ G.edgeFinset.powerset, f S ≤ g S) :
    Eexp G p f ≤ Eexp G p g :=
  Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hfg S hS) (wt_nonneg G p hp S)

lemma Eexp_sum {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (s : Finset ι) (f : ι → Finset (Sym2 V) → ℝ) :
    Eexp G p (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, Eexp G p (f i) := by
  unfold Eexp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma Eexp_partition_by (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (Z : Finset (Sym2 V) → Finset V) (f : Finset (Sym2 V) → ℝ) :
    Eexp G p f = ∑ K : Finset V, Eexp G p (fun S => (if Z S = K then 1 else 0) * f S) := by
  rw [← Eexp_sum]
  refine Eexp_congr G p fun S _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma Eexp_factor (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset)
    {f g : Finset (Sym2 V) → ℝ}
    (hf : ∀ S ⊆ G.edgeFinset, f S = f (S ∩ A))
    (hg : ∀ S ⊆ G.edgeFinset, g S = g (S ∩ (G.edgeFinset \ A))) :
    Eexp G p (fun S => f S * g S) = Eexp G p f * Eexp G p g := by
  set B : Finset (Sym2 V) := G.edgeFinset \ A
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = G.edgeFinset := Finset.union_sdiff_of_subset hA
  have hprod : ∀ (f' g' : Finset (Sym2 V) → ℝ),
      (∀ S ⊆ G.edgeFinset, f' S = f' (S ∩ A)) →
      (∀ S ⊆ G.edgeFinset, g' S = g' (S ∩ B)) →
      Eexp G p (fun S => f' S * g' S) =
        (∑ S₁ ∈ A.powerset, wtOn A p S₁ * f' S₁) *
        (∑ S₂ ∈ B.powerset, wtOn B p S₂ * g' S₂) := by
    intro f' g' hf' hg'
    unfold Eexp wt
    rw [← hunion, sum_powerset_union hAB, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
    have hS₁' : S₁ ⊆ A := Finset.mem_powerset.mp hS₁
    have hS₂' : S₂ ⊆ B := Finset.mem_powerset.mp hS₂
    have hsub : S₁ ∪ S₂ ⊆ G.edgeFinset := by
      rw [← hunion]
      exact Finset.union_subset_union hS₁' hS₂'
    have hinterA : (S₁ ∪ S₂) ∩ A = S₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₁',
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left hS₂'), Finset.union_empty]
    have hinterB : (S₁ ∪ S₂) ∩ B = S₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS₂',
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left hS₁'), Finset.empty_union]
    dsimp only
    rw [wtOn_union p hAB hS₁' hS₂', hf' _ hsub, hinterA, hg' _ hsub, hinterB]
    ring
  have hfg := hprod f g hf hg
  have hf1 := hprod f (fun _ => 1) hf (fun _ _ => rfl)
  have h1g := hprod (fun _ => 1) g (fun _ _ => rfl) hg
  simp only [mul_one, one_mul, sum_wtOn_powerset] at hf1 h1g
  rw [hfg, hf1, h1g]

end PercolationBasics

section ClustersAndLocality

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Conn (S : Finset (Sym2 V)) (u v : V) : Prop :=
  OMA.S_arxiv_2401_12397.Conn S u v

omit [Fintype V] [DecidableEq V] in
lemma Conn_refl (S : Finset (Sym2 V)) (u : V) : Conn S u u :=
  SimpleGraph.Reachable.refl u

omit [Fintype V] [DecidableEq V] in
lemma Conn_symm {S : Finset (Sym2 V)} {u v : V} (h : Conn S u v) : Conn S v u :=
  h.symm

omit [Fintype V] [DecidableEq V] in
lemma Conn_trans {S : Finset (Sym2 V)} {u v w : V} (h1 : Conn S u v) (h2 : Conn S v w) :
    Conn S u w :=
  h1.trans h2

omit [Fintype V] [DecidableEq V] in
lemma Conn_mono {S₁ S₂ : Finset (Sym2 V)} (hS : S₁ ⊆ S₂) {u v : V} (h : Conn S₁ u v) :
    Conn S₂ u v :=
  h.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hS))

omit [Fintype V] [DecidableEq V] in
lemma Conn_empty_iff (u v : V) : Conn (∅ : Finset (Sym2 V)) u v ↔ u = v := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | @cons a b c hab _ =>
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      simp at hab
  · rintro rfl
    exact Conn_refl ∅ u

/-- Vertex cluster of a vertex set `U` under open edges `S`. -/
noncomputable def clust (S : Finset (Sym2 V)) (U : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∃ u ∈ U, Conn S u v)

omit [DecidableEq V] in
lemma mem_clust {S : Finset (Sym2 V)} {U : Finset V} {v : V} :
    v ∈ clust S U ↔ ∃ u ∈ U, Conn S u v := by
  simp [clust]

omit [DecidableEq V] in
lemma mem_clust_singleton {S : Finset (Sym2 V)} {u v : V} :
    v ∈ clust S {u} ↔ Conn S u v := by
  simp [clust]

omit [DecidableEq V] in
lemma subset_clust (S : Finset (Sym2 V)) (U : Finset V) : U ⊆ clust S U := by
  intro u hu
  exact mem_clust.mpr ⟨u, hu, Conn_refl S u⟩

omit [DecidableEq V] in
lemma self_mem_clust_singleton (S : Finset (Sym2 V)) (u : V) : u ∈ clust S {u} :=
  mem_clust_singleton.mpr (Conn_refl S u)

omit [DecidableEq V] in
lemma clust_mono {S₁ S₂ : Finset (Sym2 V)} {U₁ U₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hU : U₁ ⊆ U₂) : clust S₁ U₁ ⊆ clust S₂ U₂ := by
  intro v hv
  rcases mem_clust.mp hv with ⟨u, hu, hconn⟩
  exact mem_clust.mpr ⟨u, hU hu, Conn_mono hS hconn⟩

omit [DecidableEq V] in
lemma clust_empty (U : Finset V) : clust (∅ : Finset (Sym2 V)) U = U := by
  ext v
  simp [mem_clust, Conn_empty_iff]

omit [DecidableEq V] in
lemma clust_singleton_eq_of_conn {S : Finset (Sym2 V)} {u v : V} (h : Conn S u v) :
    clust S {u} = clust S {v} := by
  ext w
  simp only [mem_clust_singleton]
  exact ⟨fun huw => Conn_trans (Conn_symm h) huw, fun hvw => Conn_trans h hvw⟩

omit [DecidableEq V] in
lemma disjoint_clust_iff {S : Finset (Sym2 V)} {U₁ U₂ : Finset V} :
    Disjoint (clust S U₁) U₂ ↔ ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, ¬ Conn S u₁ u₂ := by
  rw [Finset.disjoint_left]
  constructor
  · intro h u₁ hu₁ u₂ hu₂ hc
    exact h (mem_clust.mpr ⟨u₁, hu₁, hc⟩) hu₂
  · intro h v hv1 hv2
    rcases mem_clust.mp hv1 with ⟨u₁, hu₁, hc⟩
    exact h u₁ hu₁ v hv2 hc

omit [DecidableEq V] in
lemma disjoint_clust_symm {S : Finset (Sym2 V)} {U₁ U₂ : Finset V} :
    Disjoint (clust S U₁) U₂ ↔ Disjoint (clust S U₂) U₁ := by
  simp only [disjoint_clust_iff]
  constructor
  · intro h u₂ hu₂ u₁ hu₁ hc
    exact h u₁ hu₁ u₂ hu₂ (Conn_symm hc)
  · intro h u₁ hu₁ u₂ hu₂ hc
    exact h u₂ hu₂ u₁ hu₁ (Conn_symm hc)

/-- Edge `e` touches vertex set `C`. -/
def touches (C : Finset V) (e : Sym2 V) : Prop :=
  ∃ v ∈ C, v ∈ e

/-- Edges of `G` not incident to any vertex of `C`. -/
noncomputable def offEdges (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ¬ touches C e)

/-- Open edges of `S` not incident to any vertex of `C`. -/
noncomputable def offCfg (C : Finset V) (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  S.filter (fun e => ¬ touches C e)

omit [Fintype V] [DecidableEq V] in
lemma offCfg_subset (C : Finset V) (S : Finset (Sym2 V)) : offCfg C S ⊆ S :=
  Finset.filter_subset _ S

omit [Fintype V] [DecidableEq V] in
lemma offCfg_anti {C₁ C₂ : Finset V} (hC : C₁ ⊆ C₂) (S : Finset (Sym2 V)) :
    offCfg C₂ S ⊆ offCfg C₁ S := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heS, hnt⟩
  refine Finset.mem_filter.mpr ⟨heS, fun ⟨v, hv1, hve⟩ => hnt ⟨v, hC hv1, hve⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma offCfg_mono_S (C : Finset V) {S₁ S₂ : Finset (Sym2 V)} (hS : S₁ ⊆ S₂) :
    offCfg C S₁ ⊆ offCfg C S₂ :=
  Finset.filter_subset_filter _ hS

omit [Fintype V] [DecidableEq V] in
lemma offCfg_empty (C : Finset V) : offCfg C ∅ = ∅ := by
  simp [offCfg]

lemma offCfg_eq_inter_offEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    offCfg C S = S ∩ offEdges G C := by
  ext e
  simp only [offCfg, offEdges, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨heS, hnt⟩
    exact ⟨heS, hS heS, hnt⟩
  · rintro ⟨heS, _, hnt⟩
    exact ⟨heS, hnt⟩

omit [DecidableEq V] in
/-- Key locality lemma: whether `clust S U = K` depends only on edges touching `K`. -/
lemma clust_eq_of_eq_on_touching {S₁ S₂ : Finset (Sym2 V)} {U K : Finset V}
    (hagree : ∀ e, touches K e → (e ∈ S₁ ↔ e ∈ S₂))
    (hK : clust S₁ U = K) : clust S₂ U = K := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases mem_clust.mp hv with ⟨u, huU, ⟨p⟩⟩
    have huK : u ∈ K := hK ▸ subset_clust S₁ U huU
    have walk_in_K : ∀ {a b : V},
        (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 V))).Walk a b → a ∈ K → b ∈ K := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c hab q ih =>
        intro haK
        have hab' : s(a, b) ∈ (S₂ : Set (Sym2 V)) ∧ a ≠ b := by
          simpa [SimpleGraph.fromEdgeSet_adj] using hab
        have htouch : touches K s(a, b) := ⟨a, haK, Sym2.mem_mk_left a b⟩
        have he1 : s(a, b) ∈ S₁ := (hagree s(a, b) htouch).mpr (Finset.mem_coe.mp hab'.1)
        have hadj1 : (SimpleGraph.fromEdgeSet (S₁ : Set (Sym2 V))).Adj a b := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨Finset.mem_coe.mpr he1, hab'.2⟩
        have ha1 : a ∈ clust S₁ U := hK.symm ▸ haK
        rcases mem_clust.mp ha1 with ⟨u₀, hu₀U, hcu₀a⟩
        have hbK : b ∈ K := hK ▸ mem_clust.mpr ⟨u₀, hu₀U, Conn_trans hcu₀a hadj1.reachable⟩
        exact ih hbK
    exact walk_in_K p huK
  · intro v hvK
    have hv1 : v ∈ clust S₁ U := hK.symm ▸ hvK
    rcases mem_clust.mp hv1 with ⟨u, huU, ⟨p⟩⟩
    have hu1 : u ∈ clust S₁ U := subset_clust S₁ U huU
    have walk_to_S2 : ∀ {a b : V},
        (SimpleGraph.fromEdgeSet (S₁ : Set (Sym2 V))).Walk a b →
        a ∈ clust S₁ U → Conn S₂ a b := by
      intro a b p
      induction p with
      | nil => intro _; exact Conn_refl S₂ _
      | @cons a b c hab q ih =>
        intro ha1
        have hab' : s(a, b) ∈ (S₁ : Set (Sym2 V)) ∧ a ≠ b := by
          simpa [SimpleGraph.fromEdgeSet_adj] using hab
        have haK : a ∈ K := hK ▸ ha1
        have htouch : touches K s(a, b) := ⟨a, haK, Sym2.mem_mk_left a b⟩
        have he2 : s(a, b) ∈ S₂ := (hagree s(a, b) htouch).mp (Finset.mem_coe.mp hab'.1)
        have hadj2 : (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 V))).Adj a b := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨Finset.mem_coe.mpr he2, hab'.2⟩
        rcases mem_clust.mp ha1 with ⟨u₀, hu₀U, hcu₀a⟩
        have hb1 : b ∈ clust S₁ U := mem_clust.mpr ⟨u₀, hu₀U, Conn_trans hcu₀a hab.reachable⟩
        exact Conn_trans hadj2.reachable (ih hb1)
    exact mem_clust.mpr ⟨u, huU, walk_to_S2 p hu1⟩

omit [DecidableEq V] in
lemma clust_eq_iff_of_eq_on_touching {S₁ S₂ : Finset (Sym2 V)} {U K : Finset V}
    (hagree : ∀ e, touches K e → (e ∈ S₁ ↔ e ∈ S₂)) :
    clust S₁ U = K ↔ clust S₂ U = K :=
  ⟨clust_eq_of_eq_on_touching hagree,
   clust_eq_of_eq_on_touching (fun e he => (hagree e he).symm)⟩

omit [DecidableEq V] in
/-- Deleting edges incident to `C` does not change `clust S U` when `clust S U` is disjoint from `C`. -/
lemma clust_offCfg_eq {S : Finset (Sym2 V)} {U C : Finset V}
    (hdisj : Disjoint (clust S U) C) :
    clust (offCfg C S) U = clust S U := by
  apply Finset.Subset.antisymm
  · exact clust_mono (offCfg_subset C S) (Finset.Subset.refl U)
  · intro v hv
    rcases mem_clust.mp hv with ⟨u, huU, ⟨p⟩⟩
    have hu1 : u ∈ clust S U := subset_clust S U huU
    have walk_off : ∀ {a b : V},
        (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk a b →
        a ∈ clust S U → Conn (offCfg C S) a b := by
      intro a b p
      induction p with
      | nil => intro _; exact Conn_refl (offCfg C S) _
      | @cons a b c hab q ih =>
        intro ha1
        have hab' : s(a, b) ∈ (S : Set (Sym2 V)) ∧ a ≠ b := by
          simpa [SimpleGraph.fromEdgeSet_adj] using hab
        rcases mem_clust.mp ha1 with ⟨u₀, hu₀U, hcu₀a⟩
        have hb1 : b ∈ clust S U := mem_clust.mpr ⟨u₀, hu₀U, Conn_trans hcu₀a hab.reachable⟩
        have haC : a ∉ C := Finset.disjoint_left.mp hdisj ha1
        have hbC : b ∉ C := Finset.disjoint_left.mp hdisj hb1
        have hnt : ¬ touches C s(a, b) := by
          rintro ⟨w, hwC, hwm⟩
          rcases Sym2.mem_iff.mp hwm with rfl | rfl
          · exact haC hwC
          · exact hbC hwC
        have heOff : s(a, b) ∈ offCfg C S :=
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hab'.1, hnt⟩
        have hadjOff : (SimpleGraph.fromEdgeSet ((offCfg C S : Finset (Sym2 V)) : Set (Sym2 V))).Adj a b := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨Finset.mem_coe.mpr heOff, hab'.2⟩
        exact Conn_trans hadjOff.reachable (ih hb1)
    exact mem_clust.mpr ⟨u, huU, walk_off p hu1⟩

omit [DecidableEq V] in
/-- If `U` is disjoint from `C`, its cluster in `offCfg C S` stays disjoint from `C`. -/
lemma clust_offCfg_disjoint {S : Finset (Sym2 V)} {U C : Finset V}
    (hdisj : Disjoint U C) :
    Disjoint (clust (offCfg C S) U) C := by
  rw [Finset.disjoint_left]
  intro v hv hvC
  rcases mem_clust.mp hv with ⟨u, huU, ⟨p⟩⟩
  have huC : u ∉ C := Finset.disjoint_left.mp hdisj huU
  have walk_not_C : ∀ {a b : V},
      (SimpleGraph.fromEdgeSet ((offCfg C S : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b →
      a ∉ C → b ∉ C := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro _
      have hab' : s(a, b) ∈ ((offCfg C S : Finset (Sym2 V)) : Set (Sym2 V)) ∧ a ≠ b := by
        simpa [SimpleGraph.fromEdgeSet_adj] using hab
      have hnt := (Finset.mem_filter.mp (Finset.mem_coe.mp hab'.1)).2
      have hbC : b ∉ C := fun hbC => hnt ⟨b, hbC, Sym2.mem_mk_right a b⟩
      exact ih hbC
  exact walk_not_C p huC hvC

/-- Off-expectation: all edges touching `C` are forced closed. -/
noncomputable def Eoff (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (C : Finset V) (f : Finset (Sym2 V) → ℝ) : ℝ :=
  Eexp G p (fun S => f (offCfg C S))

/-- Master cluster-off factorization: the event `clust S U = K` is independent of `offCfg K S`. -/
lemma Eexp_clust_eq_mul_off (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (U K : Finset V) (g : Finset (Sym2 V) → ℝ) :
    Eexp G p (fun S => (if clust S U = K then (1 : ℝ) else 0) * g (offCfg K S)) =
      prob G p (fun S => clust S U = K) * Eoff G p K g := by
  unfold prob Eoff
  dsimp only
  set A : Finset (Sym2 V) := G.edgeFinset \ offEdges G K
  have hA : A ⊆ G.edgeFinset := Finset.sdiff_subset
  have hB : G.edgeFinset \ A = offEdges G K := by
    ext e
    simp only [A, offEdges, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hfactor :
      Eexp G p (fun S => (if clust S U = K then (1 : ℝ) else 0) * g (offCfg K S)) =
        Eexp G p (fun S => if clust S U = K then (1 : ℝ) else 0) *
        Eexp G p (fun S => g (offCfg K S)) := by
    refine Eexp_factor G p hA
      (f := fun S => if clust S U = K then (1 : ℝ) else 0)
      (g := fun S => g (offCfg K S)) ?_ ?_
    · intro S hS
      have hagree : ∀ e, touches K e → (e ∈ S ↔ e ∈ S ∩ A) := by
        intro e hte
        simp only [A, offEdges, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · intro heS
          exact ⟨heS, hS heS, fun ⟨_, hnt⟩ => hnt hte⟩
        · exact And.left
      simp only [clust_eq_iff_of_eq_on_touching hagree]
    · intro S hS
      rw [hB, offCfg_eq_inter_offEdges G K hS,
        offCfg_eq_inter_offEdges G K (Finset.inter_subset_left.trans hS),
        Finset.inter_assoc, Finset.inter_self]
  rw [hfactor]
  congr 1
  refine Eexp_congr G p fun S _ => by split_ifs <;> rfl

/-- Restricted cluster-off factorization inside `offCfg C`: `clust (offCfg C S) U = L` is
    independent of `offCfg L S`. -/
lemma Eexp_clust_off_eq_mul_off (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (C U L : Finset V) (g : Finset (Sym2 V) → ℝ) :
    Eexp G p (fun S => (if clust (offCfg C S) U = L then (1 : ℝ) else 0) * g (offCfg L S)) =
      prob G p (fun S => clust (offCfg C S) U = L) * Eoff G p L g := by
  unfold prob Eoff
  dsimp only
  set A : Finset (Sym2 V) := G.edgeFinset \ offEdges G L
  have hA : A ⊆ G.edgeFinset := Finset.sdiff_subset
  have hB : G.edgeFinset \ A = offEdges G L := by
    ext e
    simp only [A, offEdges, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hfactor :
      Eexp G p (fun S => (if clust (offCfg C S) U = L then (1 : ℝ) else 0) * g (offCfg L S)) =
        Eexp G p (fun S => if clust (offCfg C S) U = L then (1 : ℝ) else 0) *
        Eexp G p (fun S => g (offCfg L S)) := by
    refine Eexp_factor G p hA
      (f := fun S => if clust (offCfg C S) U = L then (1 : ℝ) else 0)
      (g := fun S => g (offCfg L S)) ?_ ?_
    · intro S hS
      have hagree : ∀ e, touches L e → (e ∈ offCfg C S ↔ e ∈ offCfg C (S ∩ A)) := by
        intro e hte
        simp only [offCfg, A, offEdges, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨heS, hntC⟩
          exact ⟨⟨heS, hS heS, fun ⟨_, hntL⟩ => hntL hte⟩, hntC⟩
        · rintro ⟨⟨heS, _⟩, hntC⟩
          exact ⟨heS, hntC⟩
      simp only [clust_eq_iff_of_eq_on_touching hagree]
    · intro S hS
      rw [hB, offCfg_eq_inter_offEdges G L hS,
        offCfg_eq_inter_offEdges G L (Finset.inter_subset_left.trans hS),
        Finset.inter_assoc, Finset.inter_self]
  rw [hfactor]
  congr 1
  refine Eexp_congr G p fun S _ => by split_ifs <;> rfl

end ClustersAndLocality

section LowerTriangularAlgebra

/-- Matrix-vector product for `n x n` real matrices. -/
def matVec {n : ℕ} (M : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, M i j * v j

/-- Forward substitution for a lower unitriangular matrix `H`. -/
def solveAux {n : ℕ} (H : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : (k : ℕ) → k < n → ℝ
  | k, hk =>
    v ⟨k, hk⟩ - ∑ j : Fin n,
      if h : j.val < k then H ⟨k, hk⟩ j * solveAux H v j.val (lt_trans h hk) else 0
termination_by k => k

def solveLower {n : ℕ} (H : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => solveAux H v i.val i.isLt

lemma solveLower_eq {n : ℕ} (H : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    solveLower H v i =
      v i - ∑ j : Fin n, if j < i then H i j * solveLower H v j else 0 := by
  unfold solveLower
  conv_lhs => rw [solveAux]
  congr 1

lemma matVec_solveLower {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1)
    (v : Fin n → ℝ) :
    matVec H (solveLower H v) = v := by
  ext i
  unfold matVec
  have hsplit : ∑ j : Fin n, H i j * solveLower H v j =
      H i i * solveLower H v i +
        ∑ j : Fin n, if j < i then H i j * solveLower H v j else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
    · intro j hj hnot
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hnotlt : ¬ j < i := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hilt : i < j := lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
      rw [hUpper i j hilt, zero_mul]
  rw [hsplit, hDiag i, one_mul, solveLower_eq]
  ring

lemma solveLower_matVec {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1)
    (α : Fin n → ℝ) :
    solveLower H (matVec H α) = α := by
  have hstrong : ∀ (k : ℕ) (hk : k < n), solveLower H (matVec H α) ⟨k, hk⟩ = α ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      set i : Fin n := ⟨k, hk⟩
      rw [solveLower_eq]
      have hmv : matVec H α i =
          α i + ∑ j : Fin n, if j < i then H i j * α j else 0 := by
        unfold matVec
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hDiag i, one_mul]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro j hj
          exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
        · intro j hj hnot
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hnotlt : ¬ j < i := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hilt : i < j := lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm
          rw [hUpper i j hilt, zero_mul]
      have hsum : (∑ j : Fin n, if j < i then H i j * solveLower H (matVec H α) j else 0) =
          ∑ j : Fin n, if j < i then H i j * α j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hji
        · rw [ih j.val hji j.isLt]
        · rfl
      rw [hmv, hsum]
      ring
  ext i
  exact hstrong i.val i.isLt

lemma matVec_add {n : ℕ} (M : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    matVec M (fun i => u i + v i) = fun i => matVec M u i + matVec M v i := by
  ext i
  unfold matVec
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma matVec_sub {n : ℕ} (M : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    matVec M (fun i => u i - v i) = fun i => matVec M u i - matVec M v i := by
  ext i
  unfold matVec
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma matVec_smul {n : ℕ} (M : Fin n → Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) :
    matVec M (fun i => c * v i) = fun i => c * matVec M v i := by
  ext i
  unfold matVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma solveLower_add {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) (u v : Fin n → ℝ) :
    solveLower H (fun i => u i + v i) = fun i => solveLower H u i + solveLower H v i := by
  have h := congrArg (solveLower H) (matVec_add H (solveLower H u) (solveLower H v))
  rw [matVec_solveLower hUpper hDiag u, matVec_solveLower hUpper hDiag v,
    solveLower_matVec hUpper hDiag] at h
  exact h.symm

lemma solveLower_sub {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) (u v : Fin n → ℝ) :
    solveLower H (fun i => u i - v i) = fun i => solveLower H u i - solveLower H v i := by
  have h := congrArg (solveLower H) (matVec_sub H (solveLower H u) (solveLower H v))
  rw [matVec_solveLower hUpper hDiag u, matVec_solveLower hUpper hDiag v,
    solveLower_matVec hUpper hDiag] at h
  exact h.symm

lemma solveLower_smul {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) (c : ℝ) (v : Fin n → ℝ) :
    solveLower H (fun i => c * v i) = fun i => c * solveLower H v i := by
  have h := congrArg (solveLower H) (matVec_smul H c (solveLower H v))
  rw [matVec_solveLower hUpper hDiag v, solveLower_matVec hUpper hDiag] at h
  exact h.symm

lemma solveLower_zero {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) :
    solveLower H (fun _ => 0) = fun _ => 0 := by
  have h := solveLower_smul hUpper hDiag 0 (fun _ => 0)
  simpa using h

lemma solveLower_sum {n : ℕ} {ι : Type*} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1)
    (s : Finset ι) (f : ι → Fin n → ℝ) :
    solveLower H (fun i => ∑ a ∈ s, f a i) = fun i => ∑ a ∈ s, solveLower H (f a) i := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using solveLower_zero hUpper hDiag
  | @insert a s ha ih =>
    have hfun : (fun i => ∑ b ∈ insert a s, f b i) =
        fun i => f a i + ∑ b ∈ s, f b i := by
      ext i; exact Finset.sum_insert ha
    rw [hfun, solveLower_add hUpper hDiag, ih]
    ext i
    rw [Finset.sum_insert ha]

lemma solveLower_col {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) (r : Fin n) :
    solveLower H (fun i => H i r) = fun i => if i = r then 1 else 0 := by
  have hmv : matVec H (fun i => if i = r then 1 else 0) = fun i => H i r := by
    ext i
    unfold matVec
    simp [mul_ite]
  rw [← hmv, solveLower_matVec hUpper hDiag]

/-- Explicit inverse matrix `Hinv` of a lower unitriangular matrix `H`. -/
def HinvMat {n : ℕ} (H : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => solveLower H (fun k => if k = j then 1 else 0) i

/-- `Gamma = I - H⁻¹`. -/
def GammaMat {n : ℕ} (H : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (if i = j then 1 else 0) - HinvMat H i j

lemma solveLower_eq_matVec_Hinv {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) (v : Fin n → ℝ) :
    solveLower H v = matVec (HinvMat H) v := by
  have hv : v = fun i => ∑ j : Fin n, v j * (if i = j then (1 : ℝ) else 0) := by
    ext i
    simp [mul_ite]
  conv_lhs => rw [hv]
  rw [solveLower_sum hUpper hDiag]
  ext i
  unfold matVec HinvMat
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsm := congrFun (solveLower_smul hUpper hDiag (v j) (fun k => if k = j then 1 else 0)) i
  rw [hsm]
  ring

lemma solveLower_zero_below {n : ℕ} (H : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (r : Fin n) (hv : ∀ k < r, v k = 0) :
    ∀ k < r, solveLower H v k = 0 := by
  have hstrong : ∀ (m : ℕ) (hm : m < n), (⟨m, hm⟩ : Fin n) < r →
      solveLower H v ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hmr
      rw [solveLower_eq, hv ⟨m, hm⟩ hmr, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hjm
      · rw [ih j.val hjm j.isLt (lt_trans hjm hmr), mul_zero]
      · rfl
  intro k hk
  exact hstrong k.val k.isLt hk

lemma HinvMat_eq_zero_of_lt {n : ℕ} (H : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    HinvMat H i j = 0 := by
  refine solveLower_zero_below H (fun k => if k = j then 1 else 0) j ?_ i hij
  intro k hkj
  simp [ne_of_lt hkj]

lemma HinvMat_diag {n : ℕ} (H : Fin n → Fin n → ℝ) (i : Fin n) :
    HinvMat H i i = 1 := by
  unfold HinvMat
  rw [solveLower_eq]
  simp only [↓reduceIte]
  have hsum : (∑ j : Fin n, if j < i then H i j * solveLower H (fun k => if k = i then 1 else 0) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hji
    · have := HinvMat_eq_zero_of_lt H hji
      unfold HinvMat at this
      rw [this, mul_zero]
    · rfl
  rw [hsum, sub_zero]

lemma GammaMat_eq_zero_of_le {n : ℕ} (H : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    GammaMat H i j = 0 := by
  unfold GammaMat
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [HinvMat_diag]
  · simp [ne_of_lt hlt, HinvMat_eq_zero_of_lt H hlt]

lemma solveLower_eq_sub_Gamma {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1) (v : Fin n → ℝ) (i : Fin n) :
    solveLower H v i = v i - ∑ j ∈ Finset.univ.filter (· < i), GammaMat H i j * v j := by
  rw [solveLower_eq_matVec_Hinv hUpper hDiag v]
  unfold matVec
  have hgam : ∑ j ∈ Finset.univ.filter (· < i), GammaMat H i j * v j =
      ∑ j : Fin n, GammaMat H i j * v j := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
    have hle : i ≤ j := le_of_not_gt (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    rw [GammaMat_eq_zero_of_le H hle, zero_mul]
  rw [hgam]
  have h1 : v i = ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j := by
    simp [ite_mul]
  conv_rhs => rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold GammaMat
  ring

lemma tendsto_solveLower {n : ℕ} {H : Fin n → Fin n → ℝ}
    (hUpper : ∀ i j : Fin n, i < j → H i j = 0)
    (hDiag : ∀ i : Fin n, H i i = 1)
    {u : ℕ → Fin n → ℝ} {v : Fin n → ℝ}
    (hu : ∀ j : Fin n, Filter.Tendsto (fun t => u t j) Filter.atTop (nhds (v j)))
    (i : Fin n) :
    Filter.Tendsto (fun t => solveLower H (u t) i) Filter.atTop (nhds (solveLower H v i)) := by
  simp_rw [solveLower_eq_matVec_Hinv hUpper hDiag, matVec]
  exact tendsto_finsetSum Finset.univ fun j _ => (hu j).const_mul (HinvMat H i j)

end LowerTriangularAlgebra

section CoreProof

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Vertices strictly preceding index `r`: `{x_k | k < r}`. -/
noncomputable def prevVerts {n : ℕ} (x : Fin n ↪ V) (r : Fin n) : Finset V :=
  (Finset.univ.filter (fun k : Fin n => k < r)).image x

omit [Fintype V] in
lemma mem_prevVerts {n : ℕ} (x : Fin n ↪ V) (r : Fin n) {v : V} :
    v ∈ prevVerts x r ↔ ∃ k : Fin n, k < r ∧ x k = v := by
  simp [prevVerts]

omit [Fintype V] in
lemma self_not_mem_prevVerts {n : ℕ} (x : Fin n ↪ V) (r : Fin n) :
    x r ∉ prevVerts x r := by
  rw [mem_prevVerts]
  rintro ⟨k, hkr, heq⟩
  exact ne_of_lt hkr (x.injective heq)

omit [Fintype V] in
lemma prevVerts_mono {n : ℕ} (x : Fin n ↪ V) {r j : Fin n} (hrj : r ≤ j) :
    prevVerts x r ⊆ prevVerts x j := by
  intro v hv
  rcases (mem_prevVerts x r).mp hv with ⟨k, hkr, rfl⟩
  exact (mem_prevVerts x j).mpr ⟨k, lt_of_lt_of_le hkr hrj, rfl⟩

omit [Fintype V] in
lemma mem_prevVerts_of_lt {n : ℕ} (x : Fin n ↪ V) {r j : Fin n} (hrj : r < j) :
    x r ∈ prevVerts x j :=
  (mem_prevVerts x j).mpr ⟨r, hrj, rfl⟩

/-- Disconnection event `D_r = {x_r not connected to X_{r-1}}`. -/
def Dr {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (S : Finset (Sym2 V)) : Prop :=
  x r ∉ clust S (prevVerts x r)

lemma Dr_iff_forall {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (S : Finset (Sym2 V)) :
    Dr x r S ↔ ∀ k : Fin n, k < r → ¬ Conn S (x r) (x k) := by
  unfold Dr
  rw [mem_clust]
  push Not
  constructor
  · intro h k hkr hc
    exact h (x k) (mem_prevVerts_of_lt x hkr) (Conn_symm hc)
  · intro h u hu hc
    rcases (mem_prevVerts x r).mp hu with ⟨k, hkr, rfl⟩
    exact h k hkr (Conn_symm hc)

lemma Dr_iff_disjoint {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (S : Finset (Sym2 V)) :
    Dr x r S ↔ Disjoint (clust S {x r}) (prevVerts x r) := by
  rw [disjoint_clust_iff, Dr_iff_forall]
  constructor
  · intro h u hu v hv hc
    rcases Finset.mem_singleton.mp hu with rfl
    rcases (mem_prevVerts x r).mp hv with ⟨k, hkr, rfl⟩
    exact h k hkr hc
  · intro h k hkr hc
    exact h (x r) (Finset.mem_singleton_self _) (x k) (mem_prevVerts_of_lt x hkr) hc

lemma Dr_empty {n : ℕ} (x : Fin n ↪ V) (r : Fin n) : Dr x r ∅ := by
  unfold Dr
  rw [clust_empty]
  exact self_not_mem_prevVerts x r

lemma prob_Dr_pos (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n) :
    0 < prob G p (Dr x r) := by
  unfold prob Eexp
  have hmem : (∅ : Finset (Sym2 V)) ∈ G.edgeFinset.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hle : wt G p ∅ * (if Dr x r ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ G.edgeFinset.powerset, wt G p S * (if Dr x r S then 1 else 0) :=
    Finset.single_le_sum
      (f := fun S => wt G p S * (if Dr x r S then 1 else 0))
      (fun S _ => mul_nonneg (le_of_lt (wt_pos G p hp S)) (by split_ifs <;> norm_num))
      hmem
  have hpos : 0 < wt G p ∅ * (if Dr x r ∅ then (1 : ℝ) else 0) := by
    rw [if_pos (Dr_empty x r), mul_one]
    exact wt_pos G p hp ∅
  exact lt_of_lt_of_le hpos hle

/-- Conditional expectation under `D_r`. -/
noncomputable def EDr (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (f : Finset (Sym2 V) → ℝ) : ℝ :=
  Eexp G p (fun S => if Dr x r S then f S else 0) / prob G p (Dr x r)

/-- Conditional covariance under `D_r`. -/
noncomputable def CovDr (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (f g : Finset (Sym2 V) → ℝ) : ℝ :=
  EDr G p x r (fun S => f S * g S) - EDr G p x r f * EDr G p x r g

lemma EDr_const (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (c : ℝ) :
    EDr G p x r (fun _ => c) = c := by
  unfold EDr
  have hpos : prob G p (Dr x r) ≠ 0 := ne_of_gt (prob_Dr_pos G p hp x r)
  have hnum : Eexp G p (fun S => if Dr x r S then c else 0) = prob G p (Dr x r) * c := by
    unfold prob
    rw [← Eexp_mul_const]
    refine Eexp_congr G p fun S _ => by split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ c hpos]

lemma EDr_add (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (f g : Finset (Sym2 V) → ℝ) :
    EDr G p x r (fun S => f S + g S) = EDr G p x r f + EDr G p x r g := by
  unfold EDr
  rw [← add_div, ← Eexp_add]
  congr 1
  refine Eexp_congr G p fun S _ => by split_ifs <;> ring

lemma EDr_sub (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (f g : Finset (Sym2 V) → ℝ) :
    EDr G p x r (fun S => f S - g S) = EDr G p x r f - EDr G p x r g := by
  unfold EDr
  rw [← sub_div, ← Eexp_sub]
  congr 1
  refine Eexp_congr G p fun S _ => by split_ifs <;> ring

lemma EDr_const_mul (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (c : ℝ) (f : Finset (Sym2 V) → ℝ) :
    EDr G p x r (fun S => c * f S) = c * EDr G p x r f := by
  unfold EDr
  rw [mul_div_assoc', ← Eexp_const_mul]
  congr 1
  refine Eexp_congr G p fun S _ => by split_ifs <;> ring

lemma EDr_congr (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) {f g : Finset (Sym2 V) → ℝ}
    (h : ∀ S ∈ G.edgeFinset.powerset, Dr x r S → f S = g S) :
    EDr G p x r f = EDr G p x r g := by
  unfold EDr
  congr 1
  refine Eexp_congr G p fun S hS => ?_
  split_ifs with hD
  · exact h S hS hD
  · rfl

lemma EDr_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    {f : Finset (Sym2 V) → ℝ} (hf : ∀ S ∈ G.edgeFinset.powerset, Dr x r S → 0 ≤ f S) :
    0 ≤ EDr G p x r f := by
  unfold EDr
  refine div_nonneg (Eexp_nonneg G p (fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩) ?_)
    (le_of_lt (prob_Dr_pos G p hp x r))
  intro S hS
  split_ifs with hD
  · exact hf S hS hD
  · exact le_refl 0

lemma EDr_mono (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    {f g : Finset (Sym2 V) → ℝ}
    (hfg : ∀ S ∈ G.edgeFinset.powerset, Dr x r S → f S ≤ g S) :
    EDr G p x r f ≤ EDr G p x r g := by
  unfold EDr
  refine div_le_div_of_nonneg_right
    (Eexp_mono G p (fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩) ?_)
    (le_of_lt (prob_Dr_pos G p hp x r))
  intro S hS
  split_ifs with hD
  · exact hfg S hS hD
  · exact le_refl 0

lemma EDr_sum {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (s : Finset ι) (f : ι → Finset (Sym2 V) → ℝ) :
    EDr G p x r (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, EDr G p x r (f i) := by
  unfold EDr
  rw [← Finset.sum_div, ← Eexp_sum]
  congr 1
  refine Eexp_congr G p fun S _ => by split_ifs <;> simp

/-- Conditional expectation of `φ(C_{x_r})` given `C_{X_{r-1}} = L`. -/
noncomputable def condXR (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (φ : Finset V → ℝ) (L : Finset V) : ℝ :=
  Eoff G p L (fun S => φ (clust S {x r}))

/-- Place A: Tower property conditioning on `C_{X_{r-1}}` under `D_r`. -/
lemma EDr_mul_clustXR (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (h φ : Finset V → ℝ) :
    EDr G p x r (fun S => h (clust S (prevVerts x r)) * φ (clust S {x r})) =
      EDr G p x r (fun S =>
        h (clust S (prevVerts x r)) * condXR G p x r φ (clust S (prevVerts x r))) := by
  unfold EDr
  congr 1
  rw [Eexp_partition_by G p (fun S => clust S (prevVerts x r)),
    Eexp_partition_by G p (fun S => clust S (prevVerts x r))]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hxr : x r ∈ L
  · have hzero : ∀ (g : Finset (Sym2 V) → ℝ),
        Eexp G p (fun S => (if clust S (prevVerts x r) = L then (1 : ℝ) else 0) *
          (if Dr x r S then g S else 0)) = 0 := by
      intro g
      conv_rhs => rw [← Eexp_const G p 0]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hL : clust S (prevVerts x r) = L
      · have hnotD : ¬ Dr x r S := by unfold Dr; rw [hL]; exact not_not.mpr hxr
        simp [hL, hnotD]
      · simp [hL]
    rw [hzero, hzero]
  · have hLHS : Eexp G p (fun S => (if clust S (prevVerts x r) = L then (1 : ℝ) else 0) *
        (if Dr x r S then h (clust S (prevVerts x r)) * φ (clust S {x r}) else 0)) =
        h L * Eexp G p (fun S => (if clust S (prevVerts x r) = L then (1 : ℝ) else 0) *
          φ (clust (offCfg L S) {x r})) := by
      rw [← Eexp_const_mul]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hL : clust S (prevVerts x r) = L
      · have hD : Dr x r S := by unfold Dr; rw [hL]; exact hxr
        have hdisj : Disjoint (clust S {x r}) L := by
          rw [Finset.disjoint_left]
          intro w hw1 hwL
          have hw2 : w ∈ clust S (prevVerts x r) := hL.symm ▸ hwL
          rcases mem_clust.mp hw2 with ⟨u, hu, hcuw⟩
          have hcxrw : Conn S (x r) w := mem_clust_singleton.mp hw1
          exact hD (mem_clust.mpr ⟨u, hu, Conn_trans hcuw (Conn_symm hcxrw)⟩)
        have hcl : clust (offCfg L S) {x r} = clust S {x r} := clust_offCfg_eq hdisj
        simp [hL, hD, hcl]
      · simp [hL]
    have hRHS : Eexp G p (fun S => (if clust S (prevVerts x r) = L then (1 : ℝ) else 0) *
        (if Dr x r S then h (clust S (prevVerts x r)) *
          condXR G p x r φ (clust S (prevVerts x r)) else 0)) =
        h L * (prob G p (fun S => clust S (prevVerts x r) = L) * condXR G p x r φ L) := by
      unfold prob
      rw [← Eexp_mul_const, ← Eexp_const_mul]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hL : clust S (prevVerts x r) = L
      · have hD : Dr x r S := by unfold Dr; rw [hL]; exact hxr
        simp [hL, hD]
      · simp [hL]
    rw [hLHS, hRHS, Eexp_clust_eq_mul_off G p (prevVerts x r) L (fun S' => φ (clust S' {x r}))]
    rfl

/-- Place B: Tower property conditioning on `C_{x_r}` under `D_r`. -/
lemma EDr_mul_clustXprev (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (φ h : Finset V → ℝ) :
    EDr G p x r (fun S => φ (clust S {x r}) * h (clust S (prevVerts x r))) =
      EDr G p x r (fun S =>
        φ (clust S {x r}) * Eoff G p (clust S {x r}) (fun S' => h (clust S' (prevVerts x r)))) := by
  unfold EDr
  congr 1
  rw [Eexp_partition_by G p (fun S => clust S {x r}),
    Eexp_partition_by G p (fun S => clust S {x r})]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hdisjK : Disjoint K (prevVerts x r)
  · have hLHS : Eexp G p (fun S => (if clust S {x r} = K then (1 : ℝ) else 0) *
        (if Dr x r S then φ (clust S {x r}) * h (clust S (prevVerts x r)) else 0)) =
        φ K * Eexp G p (fun S => (if clust S {x r} = K then (1 : ℝ) else 0) *
          h (clust (offCfg K S) (prevVerts x r))) := by
      rw [← Eexp_const_mul]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hK : clust S {x r} = K
      · have hD : Dr x r S := (Dr_iff_disjoint x r S).mpr (hK.symm ▸ hdisjK)
        have hdisj : Disjoint (clust S (prevVerts x r)) K := by
          rw [Finset.disjoint_left]
          intro w hw1 hwK
          rcases mem_clust.mp hw1 with ⟨u, hu, hcuw⟩
          have hcxrw : Conn S (x r) w := mem_clust_singleton.mp (hK.symm ▸ hwK)
          exact hD (mem_clust.mpr ⟨u, hu, Conn_trans hcuw (Conn_symm hcxrw)⟩)
        have hcl : clust (offCfg K S) (prevVerts x r) = clust S (prevVerts x r) :=
          clust_offCfg_eq hdisj
        simp [hK, hD, hcl]
      · simp [hK]
    have hRHS : Eexp G p (fun S => (if clust S {x r} = K then (1 : ℝ) else 0) *
        (if Dr x r S then φ (clust S {x r}) *
          Eoff G p (clust S {x r}) (fun S' => h (clust S' (prevVerts x r))) else 0)) =
        φ K * (prob G p (fun S => clust S {x r} = K) *
          Eoff G p K (fun S' => h (clust S' (prevVerts x r)))) := by
      unfold prob
      rw [← Eexp_mul_const, ← Eexp_const_mul]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hK : clust S {x r} = K
      · have hD : Dr x r S := (Dr_iff_disjoint x r S).mpr (hK.symm ▸ hdisjK)
        simp [hK, hD]
      · simp [hK]
    rw [hLHS, hRHS, Eexp_clust_eq_mul_off G p {x r} K (fun S' => h (clust S' (prevVerts x r)))]
  · have hzero : ∀ (g : Finset (Sym2 V) → ℝ),
        Eexp G p (fun S => (if clust S {x r} = K then (1 : ℝ) else 0) *
          (if Dr x r S then g S else 0)) = 0 := by
      intro g
      conv_rhs => rw [← Eexp_const G p 0]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hK : clust S {x r} = K
      · have hnotD : ¬ Dr x r S := by
          rw [Dr_iff_disjoint, hK]
          exact hdisjK
        simp [hK, hnotD]
      · simp [hK]
    rw [hzero, hzero]

/-- Two-step BHK resampling operator `G_r`. -/
noncomputable def opG (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F : Finset V → ℝ) (C : Finset V) : ℝ :=
  Eoff G p C (fun S => condXR G p x r F (clust S (prevVerts x r)))

lemma opG_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    {F : Finset V → ℝ} (hF : ∀ C, 0 ≤ F C) (C : Finset V) :
    0 ≤ opG G p x r F C := by
  have hp0 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩
  exact Eexp_nonneg G p hp0 fun S _ =>
    Eexp_nonneg G p hp0 fun S' _ => hF _

lemma opG_mono (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    {F : Finset V → ℝ} (hF : Monotone F) :
    Monotone (opG G p x r F) := by
  intro C₁ C₂ hC
  have hp0 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩
  refine Eexp_mono G p hp0 fun S _ => Eexp_mono G p hp0 fun S' _ => ?_
  have hL : clust (offCfg C₂ S) (prevVerts x r) ⊆ clust (offCfg C₁ S) (prevVerts x r) :=
    clust_mono (offCfg_anti hC S) (Finset.Subset.refl _)
  have hS' : offCfg (clust (offCfg C₁ S) (prevVerts x r)) S' ⊆
      offCfg (clust (offCfg C₂ S) (prevVerts x r)) S' :=
    offCfg_anti hL S'
  exact hF (clust_mono hS' (Finset.Subset.refl _))

lemma opG_iterate_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    {F : Finset V → ℝ} (hF : ∀ C, 0 ≤ F C) (t : ℕ) :
    ∀ C, 0 ≤ ((opG G p x r)^[t] F) C := by
  induction t with
  | zero => exact hF
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact opG_nonneg G p hp x r ih

lemma opG_iterate_mono (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    {F : Finset V → ℝ} (hF : Monotone F) (t : ℕ) :
    Monotone ((opG G p x r)^[t] F) := by
  induction t with
  | zero => exact hF
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact opG_mono G p hp x r ih

lemma EDr_mul_opG (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F H : Finset V → ℝ) :
    EDr G p x r (fun S => F (clust S {x r}) * opG G p x r H (clust S {x r})) =
      EDr G p x r (fun S =>
        condXR G p x r F (clust S (prevVerts x r)) *
        condXR G p x r H (clust S (prevVerts x r))) := by
  calc EDr G p x r (fun S => F (clust S {x r}) * opG G p x r H (clust S {x r}))
      = EDr G p x r (fun S => F (clust S {x r}) * condXR G p x r H (clust S (prevVerts x r))) := by
          symm
          exact EDr_mul_clustXprev G p x r F (condXR G p x r H)
    _ = EDr G p x r (fun S => condXR G p x r H (clust S (prevVerts x r)) * F (clust S {x r})) := by
          refine EDr_congr G p x r fun S _ _ => mul_comm _ _
    _ = EDr G p x r (fun S =>
          condXR G p x r H (clust S (prevVerts x r)) * condXR G p x r F (clust S (prevVerts x r))) :=
          EDr_mul_clustXR G p x r (condXR G p x r H) F
    _ = EDr G p x r (fun S =>
          condXR G p x r F (clust S (prevVerts x r)) * condXR G p x r H (clust S (prevVerts x r))) := by
          refine EDr_congr G p x r fun S _ _ => mul_comm _ _

lemma EDr_condXR (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F : Finset V → ℝ) :
    EDr G p x r (fun S => condXR G p x r F (clust S (prevVerts x r))) =
      EDr G p x r (fun S => F (clust S {x r})) := by
  have h := EDr_mul_clustXR G p x r (fun _ => 1) F
  simpa only [one_mul] using h.symm

lemma EDr_opG (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F : Finset V → ℝ) :
    EDr G p x r (fun S => opG G p x r F (clust S {x r})) =
      EDr G p x r (fun S => F (clust S {x r})) := by
  have h := EDr_mul_clustXprev G p x r (fun _ => 1) (condXR G p x r F)
  simp only [one_mul] at h
  unfold opG
  rw [← h]
  exact EDr_condXR G p x r F

lemma EDr_opG_iterate (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F : Finset V → ℝ) (t : ℕ) :
    EDr G p x r (fun S => ((opG G p x r)^[t] F) (clust S {x r})) =
      EDr G p x r (fun S => F (clust S {x r})) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', EDr_opG, ih]

lemma CovDr_opG (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F H : Finset V → ℝ) :
    CovDr G p x r
        (fun S => condXR G p x r F (clust S (prevVerts x r)))
        (fun S => condXR G p x r H (clust S (prevVerts x r))) =
      CovDr G p x r
        (fun S => F (clust S {x r}))
        (fun S => opG G p x r H (clust S {x r})) := by
  unfold CovDr
  rw [EDr_mul_opG, EDr_condXR, EDr_condXR, EDr_opG]

/-- `r`-admissible vertex sets: contain `x_r` and disjoint from `X_{r-1}`. -/
def IsAdm {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (C : Finset V) : Prop :=
  x r ∈ C ∧ Disjoint C (prevVerts x r)

omit [Fintype V] in
lemma isAdm_singleton {n : ℕ} (x : Fin n ↪ V) (r : Fin n) :
    IsAdm x r {x r} :=
  ⟨Finset.mem_singleton_self _, Finset.disjoint_singleton_left.mpr (self_not_mem_prevVerts x r)⟩

lemma isAdm_clust_of_Dr {n : ℕ} (x : Fin n ↪ V) (r : Fin n) {S : Finset (Sym2 V)}
    (hD : Dr x r S) : IsAdm x r (clust S {x r}) :=
  ⟨self_mem_clust_singleton S (x r), (Dr_iff_disjoint x r S).mp hD⟩

lemma isAdm_step {n : ℕ} (x : Fin n ↪ V) (r : Fin n) {C : Finset V} (hC : IsAdm x r C)
    (S S' : Finset (Sym2 V)) :
    IsAdm x r (clust (offCfg (clust (offCfg C S) (prevVerts x r)) S') {x r}) := by
  set L : Finset V := clust (offCfg C S) (prevVerts x r)
  have hprevL : prevVerts x r ⊆ L := subset_clust (offCfg C S) (prevVerts x r)
  have hdisjLC : Disjoint L C := clust_offCfg_disjoint hC.2.symm
  have hxrL : x r ∉ L := Finset.disjoint_right.mp hdisjLC hC.1
  have hdisj : Disjoint (clust (offCfg L S') {x r}) L :=
    clust_offCfg_disjoint (Finset.disjoint_singleton_left.mpr hxrL)
  exact ⟨self_mem_clust_singleton _ (x r), hdisj.mono_right hprevL⟩

/-- Doeblin contraction: `G_r^t F(C) -> E_{D_r}[F(C_{x_r})]` for every `r`-admissible `C`. -/
lemma tendsto_opG_iterate (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r : Fin n)
    (F : Finset V → ℝ) {C : Finset V} (hC : IsAdm x r C) :
    Filter.Tendsto (fun t => ((opG G p x r)^[t] F) C) Filter.atTop
      (nhds (EDr G p x r (fun S => F (clust S {x r})))) := by
  set Adm : Finset (Finset V) := Finset.univ.filter (IsAdm x r)
  have hAdmNe : Adm.Nonempty := ⟨{x r}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAdm_singleton x r⟩⟩
  set δ : ℝ := wt G p ∅
  have hδpos : 0 < δ := wt_pos G p hp ∅
  have hδle : δ ≤ 1 := by
    have hmem : (∅ : Finset (Sym2 V)) ∈ G.edgeFinset.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    calc δ = wt G p ∅ := rfl
      _ ≤ ∑ S ∈ G.edgeFinset.powerset, wt G p S :=
          Finset.single_le_sum (fun S _ => le_of_lt (wt_pos G p hp S)) hmem
      _ = 1 := sum_wtOn_powerset G.edgeFinset p
  have hosc_step : ∀ (H : Finset V → ℝ),
      Adm.sup' hAdmNe (opG G p x r H) - Adm.inf' hAdmNe (opG G p x r H) ≤
        (1 - δ) * (Adm.sup' hAdmNe H - Adm.inf' hAdmNe H) := by
    intro H
    set M : ℝ := Adm.sup' hAdmNe H
    set m : ℝ := Adm.inf' hAdmNe H
    have hmem0 : (∅ : Finset (Sym2 V)) ∈ G.edgeFinset.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hsumRest : ∑ S' ∈ G.edgeFinset.powerset.erase ∅, wt G p S' = 1 - δ := by
      have htot : ∑ S' ∈ G.edgeFinset.powerset, wt G p S' = 1 := sum_wtOn_powerset G.edgeFinset p
      rw [← Finset.add_sum_erase _ _ hmem0] at htot
      linarith
    have hbound : ∀ C' ∈ Adm,
        δ * H {x r} + (1 - δ) * m ≤ opG G p x r H C' ∧
        opG G p x r H C' ≤ δ * H {x r} + (1 - δ) * M := by
      intro C' hC'
      have hC'adm : IsAdm x r C' := (Finset.mem_filter.mp hC').2
      have hinner : ∀ S ∈ G.edgeFinset.powerset,
          δ * H {x r} + (1 - δ) * m ≤
            condXR G p x r H (clust (offCfg C' S) (prevVerts x r)) ∧
          condXR G p x r H (clust (offCfg C' S) (prevVerts x r)) ≤
            δ * H {x r} + (1 - δ) * M := by
        intro S _
        unfold condXR Eoff Eexp
        dsimp only
        rw [← Finset.add_sum_erase _ _ hmem0]
        have h0 : clust (offCfg (clust (offCfg C' S) (prevVerts x r)) ∅) {x r} = {x r} := by
          rw [offCfg_empty, clust_empty]
        rw [h0]
        constructor
        · have hlow : (1 - δ) * m ≤
              ∑ S' ∈ G.edgeFinset.powerset.erase ∅,
                wt G p S' * H (clust (offCfg (clust (offCfg C' S) (prevVerts x r)) S') {x r}) := by
            rw [← hsumRest, Finset.sum_mul]
            refine Finset.sum_le_sum fun S' _ =>
              mul_le_mul_of_nonneg_left
                (Finset.inf'_le H (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, isAdm_step x r hC'adm S S'⟩))
                (le_of_lt (wt_pos G p hp S'))
          linarith
        · have hhi : ∑ S' ∈ G.edgeFinset.powerset.erase ∅,
                wt G p S' * H (clust (offCfg (clust (offCfg C' S) (prevVerts x r)) S') {x r}) ≤
              (1 - δ) * M := by
            rw [← hsumRest, Finset.sum_mul]
            refine Finset.sum_le_sum fun S' _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup' H (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, isAdm_step x r hC'adm S S'⟩))
                (le_of_lt (wt_pos G p hp S'))
          linarith
      constructor
      · calc δ * H {x r} + (1 - δ) * m
            = Eexp G p (fun _ => δ * H {x r} + (1 - δ) * m) := (Eexp_const G p _).symm
          _ ≤ opG G p x r H C' :=
              Eexp_mono G p (fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩)
                fun S hS => (hinner S hS).1
      · calc opG G p x r H C'
            ≤ Eexp G p (fun _ => δ * H {x r} + (1 - δ) * M) :=
              Eexp_mono G p (fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩)
                fun S hS => (hinner S hS).2
          _ = δ * H {x r} + (1 - δ) * M := Eexp_const G p _
    have hsup : Adm.sup' hAdmNe (opG G p x r H) ≤ δ * H {x r} + (1 - δ) * M :=
      Finset.sup'_le hAdmNe _ fun C' hC' => (hbound C' hC').2
    have hinf : δ * H {x r} + (1 - δ) * m ≤ Adm.inf' hAdmNe (opG G p x r H) :=
      Finset.le_inf' hAdmNe _ fun C' hC' => (hbound C' hC').1
    linarith
  have hosc_iter : ∀ t : ℕ,
      Adm.sup' hAdmNe ((opG G p x r)^[t] F) - Adm.inf' hAdmNe ((opG G p x r)^[t] F) ≤
        (1 - δ) ^ t * (Adm.sup' hAdmNe F - Adm.inf' hAdmNe F) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact le_trans (hosc_step _) (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδle))
  have habs : ∀ t : ℕ,
      |((opG G p x r)^[t] F) C - EDr G p x r (fun S => F (clust S {x r}))| ≤
        (1 - δ) ^ t * (Adm.sup' hAdmNe F - Adm.inf' hAdmNe F) := by
    intro t
    set Ft := (opG G p x r)^[t] F
    have hCmem : C ∈ Adm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
    have hC_lo : Adm.inf' hAdmNe Ft ≤ Ft C := Finset.inf'_le Ft hCmem
    have hC_hi : Ft C ≤ Adm.sup' hAdmNe Ft := Finset.le_sup' Ft hCmem
    have hE_eq : EDr G p x r (fun S => F (clust S {x r})) =
        EDr G p x r (fun S => Ft (clust S {x r})) := (EDr_opG_iterate G p x r F t).symm
    have hE_lo : Adm.inf' hAdmNe Ft ≤ EDr G p x r (fun S => Ft (clust S {x r})) := by
      rw [← EDr_const G p hp x r (Adm.inf' hAdmNe Ft)]
      exact EDr_mono G p hp x r fun S _ hD =>
        Finset.inf'_le Ft (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAdm_clust_of_Dr x r hD⟩)
    have hE_hi : EDr G p x r (fun S => Ft (clust S {x r})) ≤ Adm.sup' hAdmNe Ft := by
      rw [← EDr_const G p hp x r (Adm.sup' hAdmNe Ft)]
      exact EDr_mono G p hp x r fun S _ hD =>
        Finset.le_sup' Ft (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAdm_clust_of_Dr x r hD⟩)
    rw [hE_eq, abs_le]
    have hosc := hosc_iter t
    constructor <;> linarith
  have hlim : Filter.Tendsto (fun t : ℕ => (1 - δ) ^ t * (Adm.sup' hAdmNe F - Adm.inf' hAdmNe F))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun t : ℕ => (1 - δ) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδle) (sub_lt_self 1 hδpos)
    simpa using hpow.mul_const (Adm.sup' hAdmNe F - Adm.inf' hAdmNe F)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim ε hε with ⟨N, hN⟩
  refine ⟨N, fun t ht => ?_⟩
  have hNt := hN t ht
  rw [Real.dist_eq, sub_zero] at hNt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (habs t) (lt_of_le_of_lt (le_abs_self _) hNt)

lemma tendsto_CovDr_opG_iterate (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r i : Fin n)
    (F : Finset V → ℝ) :
    Filter.Tendsto
      (fun t => CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0)
        (fun S => ((opG G p x r)^[t] F) (clust S {x r})))
      Filter.atTop (nhds 0) := by
  set c : ℝ := EDr G p x r (fun S => F (clust S {x r}))
  set a : ℝ := EDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0)
  have hterm : Filter.Tendsto
      (fun t => EDr G p x r (fun S =>
        (if Conn S (x i) (x r) then (1 : ℝ) else 0) * ((opG G p x r)^[t] F) (clust S {x r})))
      Filter.atTop (nhds (a * c)) := by
    have hlim_num : Filter.Tendsto
        (fun t => Eexp G p (fun S => if Dr x r S then
          (if Conn S (x i) (x r) then (1 : ℝ) else 0) * ((opG G p x r)^[t] F) (clust S {x r}) else 0))
        Filter.atTop
        (nhds (Eexp G p (fun S => if Dr x r S then
          (if Conn S (x i) (x r) then (1 : ℝ) else 0) * c else 0))) := by
      unfold Eexp
      refine tendsto_finsetSum G.edgeFinset.powerset fun S _ => ?_
      by_cases hD : Dr x r S
      · simp only [if_pos hD]
        have ht := tendsto_opG_iterate G p hp x r F (isAdm_clust_of_Dr x r hD)
        exact (ht.const_mul _).const_mul _
      · simp only [if_neg hD]
        exact tendsto_const_nhds
    have hdiv := hlim_num.div_const (prob G p (Dr x r))
    have hgoal_eq : Eexp G p (fun S => if Dr x r S then
        (if Conn S (x i) (x r) then (1 : ℝ) else 0) * c else 0) / prob G p (Dr x r) = a * c := by
      have h1 : EDr G p x r (fun S => (if Conn S (x i) (x r) then (1 : ℝ) else 0) * c) = a * c := by
        have h2 := EDr_const_mul G p x r c (fun S => if Conn S (x i) (x r) then 1 else 0)
        calc EDr G p x r (fun S => (if Conn S (x i) (x r) then (1 : ℝ) else 0) * c)
            = EDr G p x r (fun S => c * (if Conn S (x i) (x r) then 1 else 0)) :=
                EDr_congr G p x r fun S _ _ => mul_comm _ _
          _ = c * a := h2
          _ = a * c := mul_comm c a
      exact h1
    rw [hgoal_eq] at hdiv
    exact hdiv
  have hcov : (fun t => CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0)
      (fun S => ((opG G p x r)^[t] F) (clust S {x r}))) =
      fun t => EDr G p x r (fun S =>
        (if Conn S (x i) (x r) then (1 : ℝ) else 0) * ((opG G p x r)^[t] F) (clust S {x r})) - a * c := by
    ext t
    unfold CovDr
    rw [EDr_opG_iterate]
  rw [hcov]
  simpa only [sub_self] using hterm.sub_const (a * c)

/-- The transformed cluster function `F_j` from Lemma `l:esp_cov_cond`. -/
noncomputable def transF (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r j : Fin n) (F : Finset V → ℝ) (C : Finset V) : ℝ :=
  (prob G p (Dr x j) / prob G p (Dr x r)) *
    Eoff G p C (fun S => if Dr x r S then
      condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}) else 0)

/-- Coupling identity for `transF`: nested expectations share the same configuration `S`. -/
lemma transF_coupled (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r j : Fin n) (F : Finset V → ℝ) (C : Finset V) :
    transF G p x r j F C =
      (prob G p (Dr x j) / prob G p (Dr x r)) *
        Eexp G p (fun S => if x r ∉ clust (offCfg C S) (prevVerts x r) then
          F (clust (offCfg (clust (offCfg C S) (prevVerts x r)) S) {x r}) -
            F (clust (offCfg C S) {x r}) else 0) := by
  unfold transF Eoff
  congr 1
  have hsplit1 : Eexp G p (fun S => if Dr x r (offCfg C S) then
      condXR G p x r F (clust (offCfg C S) (prevVerts x r)) - F (clust (offCfg C S) {x r}) else 0) =
      Eexp G p (fun S => if x r ∉ clust (offCfg C S) (prevVerts x r) then
        condXR G p x r F (clust (offCfg C S) (prevVerts x r)) else 0) -
      Eexp G p (fun S => if x r ∉ clust (offCfg C S) (prevVerts x r) then
        F (clust (offCfg C S) {x r}) else 0) := by
    rw [← Eexp_sub]
    refine Eexp_congr G p fun S _ => ?_
    unfold Dr
    split_ifs <;> ring
  have hsplit2 : Eexp G p (fun S => if x r ∉ clust (offCfg C S) (prevVerts x r) then
      F (clust (offCfg (clust (offCfg C S) (prevVerts x r)) S) {x r}) -
        F (clust (offCfg C S) {x r}) else 0) =
      Eexp G p (fun S => if x r ∉ clust (offCfg C S) (prevVerts x r) then
        F (clust (offCfg (clust (offCfg C S) (prevVerts x r)) S) {x r}) else 0) -
      Eexp G p (fun S => if x r ∉ clust (offCfg C S) (prevVerts x r) then
        F (clust (offCfg C S) {x r}) else 0) := by
    rw [← Eexp_sub]
    refine Eexp_congr G p fun S _ => by split_ifs <;> ring
  rw [hsplit1, hsplit2]
  congr 1
  rw [Eexp_partition_by G p (fun S => clust (offCfg C S) (prevVerts x r)),
    Eexp_partition_by G p (fun S => clust (offCfg C S) (prevVerts x r))]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hxr : x r ∈ L
  · have hzero : ∀ (g : Finset (Sym2 V) → ℝ),
        Eexp G p (fun S => (if clust (offCfg C S) (prevVerts x r) = L then (1 : ℝ) else 0) *
          (if x r ∉ clust (offCfg C S) (prevVerts x r) then g S else 0)) = 0 := by
      intro g
      conv_rhs => rw [← Eexp_const G p 0]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hL : clust (offCfg C S) (prevVerts x r) = L
      · simp [hL, hxr]
      · simp [hL]
    rw [hzero, hzero]
  · have hLHS : Eexp G p (fun S => (if clust (offCfg C S) (prevVerts x r) = L then (1 : ℝ) else 0) *
        (if x r ∉ clust (offCfg C S) (prevVerts x r) then
          condXR G p x r F (clust (offCfg C S) (prevVerts x r)) else 0)) =
        prob G p (fun S => clust (offCfg C S) (prevVerts x r) = L) *
          Eoff G p L (fun S' => F (clust S' {x r})) := by
      unfold prob condXR
      rw [← Eexp_mul_const]
      refine Eexp_congr G p fun S _ => ?_
      by_cases hL : clust (offCfg C S) (prevVerts x r) = L
      · simp [hL, hxr]
      · simp [hL]
    have hRHS : Eexp G p (fun S => (if clust (offCfg C S) (prevVerts x r) = L then (1 : ℝ) else 0) *
        (if x r ∉ clust (offCfg C S) (prevVerts x r) then
          F (clust (offCfg (clust (offCfg C S) (prevVerts x r)) S) {x r}) else 0)) =
        Eexp G p (fun S => (if clust (offCfg C S) (prevVerts x r) = L then (1 : ℝ) else 0) *
          F (clust (offCfg L S) {x r})) := by
      refine Eexp_congr G p fun S _ => ?_
      by_cases hL : clust (offCfg C S) (prevVerts x r) = L
      · simp [hL, hxr]
      · simp [hL]
    rw [hLHS, hRHS,
      Eexp_clust_off_eq_mul_off G p C (prevVerts x r) L (fun S' => F (clust S' {x r}))]

lemma transF_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r j : Fin n)
    {F : Finset V → ℝ} (hF : Monotone F) (C : Finset V) :
    0 ≤ transF G p x r j F C := by
  rw [transF_coupled]
  refine mul_nonneg (div_nonneg (le_of_lt (prob_Dr_pos G p hp x j))
    (le_of_lt (prob_Dr_pos G p hp x r))) ?_
  refine Eexp_nonneg G p (fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩) fun S _ => ?_
  set L : Finset V := clust (offCfg C S) (prevVerts x r)
  by_cases hxr : x r ∉ L
  · rw [if_pos hxr]
    have hdisj : Disjoint (clust (offCfg C S) {x r}) L := by
      rw [Finset.disjoint_left]
      intro w hw1 hwL
      rcases mem_clust.mp hwL with ⟨u, hu, hcuw⟩
      have hcxrw : Conn (offCfg C S) (x r) w := mem_clust_singleton.mp hw1
      exact hxr (mem_clust.mpr ⟨u, hu, Conn_trans hcuw (Conn_symm hcxrw)⟩)
    have hsub : clust (offCfg C S) {x r} ⊆ clust (offCfg L S) {x r} := by
      rw [← clust_offCfg_eq hdisj]
      exact clust_mono (offCfg_mono_S L (offCfg_subset C S)) (Finset.Subset.refl _)
    exact sub_nonneg.mpr (hF hsub)
  · rw [if_neg hxr]

lemma transF_mono (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r j : Fin n)
    {F : Finset V → ℝ} (hF : Monotone F) :
    Monotone (transF G p x r j F) := by
  intro C₁ C₂ hC
  rw [transF_coupled, transF_coupled]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (le_of_lt (prob_Dr_pos G p hp x j)) (le_of_lt (prob_Dr_pos G p hp x r)))
  refine Eexp_mono G p (fun e => ⟨le_of_lt (hp e).1, le_of_lt (hp e).2⟩) fun S _ => ?_
  set L₁ : Finset V := clust (offCfg C₁ S) (prevVerts x r)
  set L₂ : Finset V := clust (offCfg C₂ S) (prevVerts x r)
  have hL : L₂ ⊆ L₁ := clust_mono (offCfg_anti hC S) (Finset.Subset.refl _)
  by_cases h1 : x r ∉ L₁
  · have h2 : x r ∉ L₂ := fun h => h1 (hL h)
    rw [if_pos h1, if_pos h2]
    have hfirst : F (clust (offCfg L₁ S) {x r}) ≤ F (clust (offCfg L₂ S) {x r}) :=
      hF (clust_mono (offCfg_anti hL S) (Finset.Subset.refl _))
    have hsecond : F (clust (offCfg C₂ S) {x r}) ≤ F (clust (offCfg C₁ S) {x r}) :=
      hF (clust_mono (offCfg_anti hC S) (Finset.Subset.refl _))
    linarith
  · rw [if_neg h1]
    by_cases h2 : x r ∉ L₂
    · rw [if_pos h2]
      have hdisj : Disjoint (clust (offCfg C₂ S) {x r}) L₂ := by
        rw [Finset.disjoint_left]
        intro w hw1 hwL
        rcases mem_clust.mp hwL with ⟨u, hu, hcuw⟩
        have hcxrw : Conn (offCfg C₂ S) (x r) w := mem_clust_singleton.mp hw1
        exact h2 (mem_clust.mpr ⟨u, hu, Conn_trans hcuw (Conn_symm hcxrw)⟩)
      have hsub : clust (offCfg C₂ S) {x r} ⊆ clust (offCfg L₂ S) {x r} := by
        rw [← clust_offCfg_eq hdisj]
        exact clust_mono (offCfg_mono_S L₂ (offCfg_subset C₂ S)) (Finset.Subset.refl _)
      exact sub_nonneg.mpr (hF hsub)
    · rw [if_neg h2]

/-- Unique least index in the cluster of `x_i`. -/
lemma sum_first_in_cluster {n : ℕ} (x : Fin n ↪ V) (S : Finset (Sym2 V)) (i : Fin n) :
    (∑ j : Fin n, if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) = 1 := by
  set T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => Conn S (x i) (x k))
  have hTne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Conn_refl S (x i)⟩⟩
  set k₀ : Fin n := T.min' hTne
  have hk₀_conn : Conn S (x i) (x k₀) := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
  have hk₀_min : ∀ k : Fin n, Conn S (x i) (x k) → k₀ ≤ k :=
    fun k hk => Finset.min'_le T k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have huniq : ∀ j : Fin n, (Conn S (x i) (x j) ∧ Dr x j S) ↔ j = k₀ := by
    intro j
    constructor
    · rintro ⟨hcij, hDj⟩
      have hle : k₀ ≤ j := hk₀_min j hcij
      by_contra hne
      have hlt : k₀ < j := lt_of_le_of_ne hle (Ne.symm hne)
      exact (Dr_iff_forall x j S).mp hDj k₀ hlt (Conn_trans (Conn_symm hcij) hk₀_conn)
    · rintro rfl
      refine ⟨hk₀_conn, (Dr_iff_forall x k₀ S).mpr fun k hkk₀ hck => ?_⟩
      have := hk₀_min k (Conn_trans hk₀_conn hck)
      exact not_lt_of_ge this hkk₀
  simp_rw [huniq]
  simp

/-- Unfolding identity under `D_r`: `1_{x_i <-> x_r} + sum_{j > r} 1_{A(i, j)} = 1_{x_i notin C_{X_{r-1}}}`. -/
lemma sum_indicator_ge_r {n : ℕ} (x : Fin n ↪ V) (r i : Fin n) {S : Finset (Sym2 V)}
    (hDr : Dr x r S) :
    (if Conn S (x i) (x r) then (1 : ℝ) else 0) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
        (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) =
      if x i ∉ clust S (prevVerts x r) then (1 : ℝ) else 0 := by
  by_cases hi : x i ∈ clust S (prevVerts x r)
  · rw [if_neg (not_not.mpr hi)]
    rcases mem_clust.mp hi with ⟨u, hu, hcui⟩
    rcases (mem_prevVerts x r).mp hu with ⟨k, hkr, rfl⟩
    have hnotr : ¬ Conn S (x i) (x r) := fun h =>
      (Dr_iff_forall x r S).mp hDr k hkr (Conn_trans (Conn_symm h) (Conn_symm hcui))
    rw [if_neg hnotr, zero_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hrj : r < j := (Finset.mem_filter.mp hj).2
    have hnotj : ¬ (Conn S (x i) (x j) ∧ Dr x j S) := by
      rintro ⟨hcij, hDj⟩
      exact (Dr_iff_forall x j S).mp hDj k (lt_trans hkr hrj)
        (Conn_trans (Conn_symm hcij) (Conn_symm hcui))
    rw [if_neg hnotj]
  · rw [if_pos hi]
    conv_rhs => rw [← sum_first_in_cluster x S i]
    have hlt_zero : ∀ j : Fin n, j < r → ¬ (Conn S (x i) (x j) ∧ Dr x j S) := by
      intro j hjr ⟨hcij, _⟩
      exact hi (mem_clust.mpr ⟨x j, mem_prevVerts_of_lt x hjr, Conn_symm hcij⟩)
    have hsub : ∑ j : Fin n, (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) =
        (if Conn S (x i) (x r) ∧ Dr x r S then (1 : ℝ) else 0) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
          (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      symm
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
      · intro j hj hnot
        have hne : j ≠ r := (Finset.mem_erase.mp hj).1
        have hnotgt : ¬ r < j := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hjr : j < r := lt_of_le_of_ne (le_of_not_gt hnotgt) hne
        rw [if_neg (hlt_zero j hjr)]
    rw [hsub]
    simp [hDr]

/-- Place C + Lemma `l:esp_cov_cond` combined with Lemma `l:cov_esp_cond`:
    the telescoping one-step covariance identity! -/
lemma cov_step_identity (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (r i : Fin n)
    (F : Finset V → ℝ) :
    CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0) (fun S => F (clust S {x r})) -
      CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0)
        (fun S => opG G p x r F (clust S {x r})) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
        EDr G p x j (fun S => (if Conn S (x i) (x j) then 1 else 0) *
          transF G p x r j F (clust S {x j})) := by
  set φi : Finset V → ℝ := fun C => if x i ∈ C then 1 else 0
  have hI_eq : (fun S => if Conn S (x i) (x r) then (1 : ℝ) else 0) =
      fun S => φi (clust S {x r}) := by
    ext S
    simp only [φi, mem_clust_singleton]
    exact if_congr ⟨Conn_symm, Conn_symm⟩ rfl rfl
  have hstep1 : CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0)
        (fun S => F (clust S {x r})) -
      CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0)
        (fun S => opG G p x r F (clust S {x r})) =
      EDr G p x r (fun S => (if Conn S (x i) (x r) then (1 : ℝ) else 0) *
        (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r)))) := by
    rw [hI_eq, ← CovDr_opG G p x r φi F]
    unfold CovDr
    rw [EDr_condXR G p x r φi, EDr_condXR G p x r F]
    have hmul : EDr G p x r (fun S =>
        condXR G p x r φi (clust S (prevVerts x r)) *
        condXR G p x r F (clust S (prevVerts x r))) =
      EDr G p x r (fun S =>
        φi (clust S {x r}) * condXR G p x r F (clust S (prevVerts x r))) := by
      calc EDr G p x r (fun S =>
            condXR G p x r φi (clust S (prevVerts x r)) *
            condXR G p x r F (clust S (prevVerts x r)))
          = EDr G p x r (fun S =>
              condXR G p x r F (clust S (prevVerts x r)) *
              condXR G p x r φi (clust S (prevVerts x r))) :=
              EDr_congr G p x r fun S _ _ => mul_comm _ _
        _ = EDr G p x r (fun S =>
              condXR G p x r F (clust S (prevVerts x r)) * φi (clust S {x r})) :=
              (EDr_mul_clustXR G p x r (condXR G p x r F) φi).symm
        _ = EDr G p x r (fun S =>
              φi (clust S {x r}) * condXR G p x r F (clust S (prevVerts x r))) :=
              EDr_congr G p x r fun S _ _ => mul_comm _ _
    rw [hmul]
    dsimp only
    have hcancel : ∀ a b c : ℝ, (a - c) - (b - c) = a - b := fun a b c => by ring
    rw [hcancel, ← EDr_sub]
    refine EDr_congr G p x r fun S _ _ => ?_
    rw [← congrFun hI_eq S]
    ring
  have hstep2 : EDr G p x r (fun S => (if Conn S (x i) (x r) then (1 : ℝ) else 0) *
        (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r)))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
        EDr G p x r (fun S => (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) *
          (condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}))) := by
    have hzero : EDr G p x r (fun S =>
        (if x i ∉ clust S (prevVerts x r) then (1 : ℝ) else 0) *
        (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r)))) = 0 := by
      have h1 := EDr_mul_clustXR G p x r (fun L => if x i ∉ L then (1 : ℝ) else 0) F
      have h2 : EDr G p x r (fun S =>
          (if x i ∉ clust S (prevVerts x r) then (1 : ℝ) else 0) *
          (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r)))) =
        EDr G p x r (fun S =>
          (if x i ∉ clust S (prevVerts x r) then (1 : ℝ) else 0) * F (clust S {x r})) -
        EDr G p x r (fun S =>
          (if x i ∉ clust S (prevVerts x r) then (1 : ℝ) else 0) *
            condXR G p x r F (clust S (prevVerts x r))) := by
        rw [← EDr_sub]
        refine EDr_congr G p x r fun S _ _ => by ring
      rw [h2, h1, sub_self]
    rw [← EDr_sum]
    have hdiff : EDr G p x r (fun S => (if Conn S (x i) (x r) then (1 : ℝ) else 0) *
          (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r)))) -
        EDr G p x r (fun S => ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
          (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) *
          (condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}))) = 0 := by
      rw [← EDr_sub]
      conv_rhs => rw [← hzero]
      refine EDr_congr G p x r fun S _ hDr => ?_
      have hsum_eq := sum_indicator_ge_r x r i hDr
      have hfactor : ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
          (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) *
          (condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r})) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
          (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0)) *
          (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r))) := by
        rw [← Finset.sum_mul]
        ring
      rw [hfactor]
      calc (if Conn S (x i) (x r) then (1 : ℝ) else 0) *
              (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r))) -
            -(∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
              (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0)) *
              (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r)))
          = ((if Conn S (x i) (x r) then (1 : ℝ) else 0) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
                (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0)) *
              (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r))) := by ring
        _ = (if x i ∉ clust S (prevVerts x r) then (1 : ℝ) else 0) *
              (F (clust S {x r}) - condXR G p x r F (clust S (prevVerts x r))) := by rw [hsum_eq]
    linarith
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hrj : r < j := (Finset.mem_filter.mp hj).2
  have hpr : prob G p (Dr x r) ≠ 0 := ne_of_gt (prob_Dr_pos G p hp x r)
  have hpj : prob G p (Dr x j) ≠ 0 := ne_of_gt (prob_Dr_pos G p hp x j)
  -- Place C: pass from D_r to D_j and condition on C_{x_j}
  set ρ : ℝ := prob G p (Dr x j) / prob G p (Dr x r)
  have hpass : EDr G p x r (fun S => (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) *
      (condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}))) =
      ρ * EDr G p x j (fun S => (if Conn S (x i) (x j) then (1 : ℝ) else 0) *
        (if Dr x r S then condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}) else 0)) := by
    unfold EDr
    have hnum : Eexp G p (fun S => if Dr x r S then
        (if Conn S (x i) (x j) ∧ Dr x j S then (1 : ℝ) else 0) *
        (condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r})) else 0) =
      Eexp G p (fun S => if Dr x j S then
        (if Conn S (x i) (x j) then (1 : ℝ) else 0) *
        (if Dr x r S then condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}) else 0) else 0) := by
      refine Eexp_congr G p fun S _ => ?_
      by_cases hDr : Dr x r S <;> by_cases hDj : Dr x j S <;> by_cases hcij : Conn S (x i) (x j) <;>
        simp [hDr, hDj, hcij]
    rw [hnum]
    dsimp only [ρ]
    field_simp [hpr, hpj]
  rw [hpass]
  have hcond_j : EDr G p x j (fun S => (if Conn S (x i) (x j) then (1 : ℝ) else 0) *
        (if Dr x r S then condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}) else 0)) =
      EDr G p x j (fun S => (if Conn S (x i) (x j) then (1 : ℝ) else 0) *
        Eoff G p (clust S {x j}) (fun S' =>
          if Dr x r S' then condXR G p x r F (clust S' (prevVerts x r)) - F (clust S' {x r}) else 0)) := by
    unfold EDr
    congr 1
    rw [Eexp_partition_by G p (fun S => clust S {x j}),
      Eexp_partition_by G p (fun S => clust S {x j})]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hdisjC : Disjoint C (prevVerts x j)
    · have hLHS : Eexp G p (fun S => (if clust S {x j} = C then (1 : ℝ) else 0) *
          (if Dr x j S then (if Conn S (x i) (x j) then (1 : ℝ) else 0) *
            (if Dr x r S then condXR G p x r F (clust S (prevVerts x r)) - F (clust S {x r}) else 0)
            else 0)) =
          (if x i ∈ C then (1 : ℝ) else 0) *
          Eexp G p (fun S => (if clust S {x j} = C then (1 : ℝ) else 0) *
            (if Dr x r (offCfg C S) then
              condXR G p x r F (clust (offCfg C S) (prevVerts x r)) - F (clust (offCfg C S) {x r})
              else 0)) := by
        rw [← Eexp_const_mul]
        refine Eexp_congr G p fun S _ => ?_
        by_cases hC : clust S {x j} = C
        · have hDj : Dr x j S := (Dr_iff_disjoint x j S).mpr (hC.symm ▸ hdisjC)
          have hconn_eq : Conn S (x i) (x j) ↔ x i ∈ C := by
            rw [← hC, mem_clust_singleton]
            exact ⟨Conn_symm, Conn_symm⟩
          have hdisj_xr : Disjoint (clust S {x r}) C := by
            rw [Finset.disjoint_left]
            intro w hw1 hwC
            have hcw : Conn S (x r) w := mem_clust_singleton.mp hw1
            have hcj : Conn S (x j) w := mem_clust_singleton.mp (hC.symm ▸ hwC)
            exact (Dr_iff_forall x j S).mp hDj r hrj (Conn_trans hcj (Conn_symm hcw))
          have hdisj_prev : Disjoint (clust S (prevVerts x r)) C := by
            rw [Finset.disjoint_left]
            intro w hw1 hwC
            rcases mem_clust.mp hw1 with ⟨u, hu, hcuw⟩
            rcases (mem_prevVerts x r).mp hu with ⟨k, hkr, rfl⟩
            have hcj : Conn S (x j) w := mem_clust_singleton.mp (hC.symm ▸ hwC)
            exact (Dr_iff_forall x j S).mp hDj k (lt_trans hkr hrj) (Conn_trans hcj (Conn_symm hcuw))
          have hcl_r : clust (offCfg C S) {x r} = clust S {x r} := clust_offCfg_eq hdisj_xr
          have hcl_p : clust (offCfg C S) (prevVerts x r) = clust S (prevVerts x r) :=
            clust_offCfg_eq hdisj_prev
          have hDr_eq : Dr x r (offCfg C S) ↔ Dr x r S := by
            unfold Dr; rw [hcl_p]
          simp [hC, hDj, hconn_eq, hcl_r, hcl_p, hDr_eq]
        · simp [hC]
      have hRHS : Eexp G p (fun S => (if clust S {x j} = C then (1 : ℝ) else 0) *
          (if Dr x j S then (if Conn S (x i) (x j) then (1 : ℝ) else 0) *
            Eoff G p (clust S {x j}) (fun S' =>
              if Dr x r S' then condXR G p x r F (clust S' (prevVerts x r)) - F (clust S' {x r}) else 0)
            else 0)) =
          (if x i ∈ C then (1 : ℝ) else 0) *
            (prob G p (fun S => clust S {x j} = C) *
              Eoff G p C (fun S' =>
                if Dr x r S' then condXR G p x r F (clust S' (prevVerts x r)) - F (clust S' {x r}) else 0)) := by
        unfold prob
        rw [← Eexp_mul_const, ← Eexp_const_mul]
        refine Eexp_congr G p fun S _ => ?_
        by_cases hC : clust S {x j} = C
        · have hDj : Dr x j S := (Dr_iff_disjoint x j S).mpr (hC.symm ▸ hdisjC)
          have hconn_eq : Conn S (x i) (x j) ↔ x i ∈ C := by
            rw [← hC, mem_clust_singleton]
            exact ⟨Conn_symm, Conn_symm⟩
          simp [hC, hDj, hconn_eq]
        · simp [hC]
      rw [hLHS, hRHS,
        Eexp_clust_eq_mul_off G p {x j} C (fun S' =>
          if Dr x r S' then condXR G p x r F (clust S' (prevVerts x r)) - F (clust S' {x r}) else 0)]
    · have hzero : ∀ (g : Finset (Sym2 V) → ℝ),
          Eexp G p (fun S => (if clust S {x j} = C then (1 : ℝ) else 0) *
            (if Dr x j S then g S else 0)) = 0 := by
        intro g
        conv_rhs => rw [← Eexp_const G p 0]
        refine Eexp_congr G p fun S _ => ?_
        by_cases hC : clust S {x j} = C
        · have hnotD : ¬ Dr x j S := by rw [Dr_iff_disjoint, hC]; exact hdisjC
          simp [hC, hnotD]
        · simp [hC]
      rw [hzero, hzero]
  rw [hcond_j, ← EDr_const_mul]
  refine EDr_congr G p x j fun S _ _ => ?_
  unfold transF
  dsimp only [ρ]
  ring

/-- The matrix `H_{i, j} = P_{D_j}(x_i <-> x_j)`. -/
noncomputable def Hmat (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) : Fin n → Fin n → ℝ :=
  fun i j => EDr G p x j (fun S => if Conn S (x i) (x j) then 1 else 0)

lemma Hmat_upper (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) {i j : Fin n} (hij : i < j) :
    Hmat G p x i j = 0 := by
  unfold Hmat
  have hzero : EDr G p x j (fun _ => (0 : ℝ)) = 0 := by
    unfold EDr
    simp [Eexp_const]
  conv_rhs => rw [← hzero]
  refine EDr_congr G p x j fun S _ hDj => ?_
  have hnot : ¬ Conn S (x i) (x j) := fun hc =>
    (Dr_iff_forall x j S).mp hDj i hij (Conn_symm hc)
  rw [if_neg hnot]

lemma Hmat_diag (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (i : Fin n) :
    Hmat G p x i i = 1 := by
  unfold Hmat
  conv_rhs => rw [← EDr_const G p hp x i 1]
  refine EDr_congr G p x i fun S _ _ => by simp [Conn_refl]

/-- The vector `h_r^F(i) = E_{D_r}[F(C_{x_r}) ; x_i <-> x_r]`. -/
noncomputable def hVec (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (r : Fin n) (F : Finset V → ℝ) : Fin n → ℝ :=
  fun i => EDr G p x r (fun S => (if Conn S (x i) (x r) then 1 else 0) * F (clust S {x r}))

/-- Positive cone of vectors whose coordinates in the basis `(h_1, ..., h_n)` are nonnegative. -/
def InCone (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    {n : ℕ} (x : Fin n ↪ V) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ solveLower (Hmat G p x) v i

/-- Proposition `p:cov_cone`: for any nonnegative nondecreasing `F` and any `r`, `h_r^F` lies in the cone. -/
theorem prop_cov_cone (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) :
    ∀ (r : Fin n) (F : Finset V → ℝ),
      (∀ C, 0 ≤ F C) → Monotone F → InCone G p x (hVec G p x r F) := by
  have hUp : ∀ i j : Fin n, i < j → Hmat G p x i j = 0 := fun _ _ h => Hmat_upper G p x h
  have hDg : ∀ i : Fin n, Hmat G p x i i = 1 := Hmat_diag G p hp x
  have hstrong : ∀ (d : ℕ) (r : Fin n), n - 1 - r.val = d →
      ∀ (F : Finset V → ℝ), (∀ C, 0 ≤ F C) → Monotone F → InCone G p x (hVec G p x r F) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hd F hFnn hFmono
      have hIH : ∀ j : Fin n, r < j → ∀ (H : Finset V → ℝ),
          (∀ C, 0 ≤ H C) → Monotone H → InCone G p x (hVec G p x j H) := by
        intro j hrj H hHnn hHmono
        have hdj : n - 1 - j.val < d := by
          rw [← hd]
          have h1 : j.val ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
          have h2 : r.val < j.val := hrj
          omega
        exact ih (n - 1 - j.val) hdj j rfl H hHnn hHmono
      set covV : (Finset V → ℝ) → (Fin n → ℝ) := fun H i =>
        CovDr G p x r (fun S => if Conn S (x i) (x r) then 1 else 0) (fun S => H (clust S {x r}))
      have hstep_cone : ∀ t : ℕ,
          InCone G p x (fun i => covV ((opG G p x r)^[t] F) i - covV ((opG G p x r)^[t + 1] F) i) := by
        intro t
        have heq : (fun i => covV ((opG G p x r)^[t] F) i - covV ((opG G p x r)^[t + 1] F) i) =
            fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => r < j),
              hVec G p x j (transF G p x r j ((opG G p x r)^[t] F)) i := by
          ext i
          dsimp only [covV]
          rw [Function.iterate_succ_apply']
          exact cov_step_identity G p hp x r i ((opG G p x r)^[t] F)
        rw [heq]
        intro k
        rw [congrFun (solveLower_sum hUp hDg _ _) k]
        refine Finset.sum_nonneg fun j hj => ?_
        have hrj : r < j := (Finset.mem_filter.mp hj).2
        have hFt_mono : Monotone ((opG G p x r)^[t] F) := opG_iterate_mono G p hp x r hFmono t
        exact hIH j hrj _ (transF_nonneg G p hp x r j hFt_mono)
          (transF_mono G p hp x r j hFt_mono) k
      have htele_cone : ∀ T : ℕ,
          InCone G p x (fun i => covV F i - covV ((opG G p x r)^[T] F) i) := by
        intro T
        have htele : (fun i => covV F i - covV ((opG G p x r)^[T] F) i) =
            fun i => ∑ t ∈ Finset.range T,
              (covV ((opG G p x r)^[t] F) i - covV ((opG G p x r)^[t + 1] F) i) := by
          ext i
          induction T with
          | zero => simp
          | succ T ihT =>
            rw [Finset.sum_range_succ, ← ihT]
            ring
        rw [htele]
        intro k
        rw [congrFun (solveLower_sum hUp hDg _ _) k]
        exact Finset.sum_nonneg fun t _ => hstep_cone t k
      have hcov_cone : InCone G p x (covV F) := by
        intro k
        have hlim : Filter.Tendsto
            (fun T => solveLower (Hmat G p x) (fun i => covV F i - covV ((opG G p x r)^[T] F) i) k)
            Filter.atTop (nhds (solveLower (Hmat G p x) (covV F) k)) := by
          refine tendsto_solveLower hUp hDg (fun i => ?_) k
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := covV F i)).sub (tendsto_CovDr_opG_iterate G p hp x r i F)
        exact ge_of_tendsto' hlim fun T => htele_cone T k
      have hmean_cone : InCone G p x
          (fun i => EDr G p x r (fun S => F (clust S {x r})) * Hmat G p x i r) := by
        intro k
        rw [congrFun (solveLower_smul hUp hDg _ _) k, congrFun (solveLower_col hUp hDg r) k]
        have hEnn : 0 ≤ EDr G p x r (fun S => F (clust S {x r})) :=
          EDr_nonneg G p hp x r fun S _ _ => hFnn _
        split_ifs
        · linarith
        · simp
      have hdecomp : hVec G p x r F =
          fun i => covV F i + EDr G p x r (fun S => F (clust S {x r})) * Hmat G p x i r := by
        ext i
        unfold hVec Hmat
        dsimp only [covV]
        unfold CovDr
        ring
      rw [hdecomp]
      intro k
      rw [congrFun (solveLower_add hUp hDg _ _) k]
      exact add_nonneg (hcov_cone k) (hmean_cone k)
  intro r F hFnn hFmono
  exact hstrong (n - 1 - r.val) r rfl F hFnn hFmono

/-- Lemma `l:inegalite_2`: `E[F(C_{x_i})] >= sum_{j < i} Gamma_{i,j} E[F(C_{x_j})]`. -/
lemma inegalite_2 (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V)
    {F : Finset V → ℝ} (hFnn : ∀ C, 0 ≤ F C) (hFmono : Monotone F) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < i),
      GammaMat (Hmat G p x) i j * Eexp G p (fun S => F (clust S {x j})) ≤
    Eexp G p (fun S => F (clust S {x i})) := by
  have hUp : ∀ a b : Fin n, a < b → Hmat G p x a b = 0 := fun _ _ h => Hmat_upper G p x h
  have hDg : ∀ a : Fin n, Hmat G p x a a = 1 := Hmat_diag G p hp x
  have hdecomp : ∀ k : Fin n,
      Eexp G p (fun S => F (clust S {x k})) =
        ∑ r : Fin n, prob G p (Dr x r) * hVec G p x r F k := by
    intro k
    have h1 : Eexp G p (fun S => F (clust S {x k})) =
        ∑ r : Fin n, Eexp G p (fun S =>
          (if Conn S (x k) (x r) ∧ Dr x r S then (1 : ℝ) else 0) * F (clust S {x k})) := by
      rw [← Eexp_sum]
      refine Eexp_congr G p fun S _ => ?_
      rw [← Finset.sum_mul, sum_first_in_cluster x S k, one_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold hVec EDr
    have hpr : prob G p (Dr x r) ≠ 0 := ne_of_gt (prob_Dr_pos G p hp x r)
    rw [mul_div_cancel₀ _ hpr]
    refine Eexp_congr G p fun S _ => ?_
    dsimp only
    by_cases hDr : Dr x r S <;> by_cases hckr : Conn S (x k) (x r)
    · rw [if_pos ⟨hckr, hDr⟩, if_pos hDr, if_pos hckr, clust_singleton_eq_of_conn hckr]
    · simp [hDr, hckr]
    · simp [hDr, hckr]
    · simp [hDr, hckr]
  have hinner : ∀ r : Fin n,
      ∑ j ∈ Finset.univ.filter (· < i), GammaMat (Hmat G p x) i j * hVec G p x r F j ≤
      hVec G p x r F i := by
    intro r
    have hcone := prop_cov_cone G p hp x r F hFnn hFmono i
    rw [solveLower_eq_sub_Gamma hUp hDg] at hcone
    linarith
  calc ∑ j ∈ Finset.univ.filter (· < i),
        GammaMat (Hmat G p x) i j * Eexp G p (fun S => F (clust S {x j}))
      = ∑ j ∈ Finset.univ.filter (· < i),
          GammaMat (Hmat G p x) i j * ∑ r : Fin n, prob G p (Dr x r) * hVec G p x r F j := by
        refine Finset.sum_congr rfl fun j _ => by rw [hdecomp j]
    _ = ∑ r : Fin n, prob G p (Dr x r) *
          ∑ j ∈ Finset.univ.filter (· < i), GammaMat (Hmat G p x) i j * hVec G p x r F j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ r : Fin n, prob G p (Dr x r) * hVec G p x r F i :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hinner r) (le_of_lt (prob_Dr_pos G p hp x r))
    _ = Eexp G p (fun S => F (clust S {x i})) := (hdecomp i).symm

/-- Lemma `l:gamma` part 1: row sums of `Gamma` equal `P(x_i <-> X_{i-1})`. -/
lemma gamma_row_sum (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < i), GammaMat (Hmat G p x) i j =
      prob G p (fun S => ∃ a ∈ prevVerts x i, Conn S (x i) a) := by
  have hUp : ∀ a b : Fin n, a < b → Hmat G p x a b = 0 := fun _ _ h => Hmat_upper G p x h
  have hDg : ∀ a : Fin n, Hmat G p x a a = 1 := Hmat_diag G p hp x
  have h1 : matVec (Hmat G p x) (fun r => prob G p (Dr x r)) = fun _ => 1 := by
    ext k
    unfold matVec Hmat EDr
    have hsum : ∑ j : Fin n,
        (Eexp G p (fun S => if Dr x j S then (if Conn S (x k) (x j) then (1 : ℝ) else 0) else 0) /
          prob G p (Dr x j)) * prob G p (Dr x j) =
        Eexp G p (fun S => ∑ j : Fin n, if Conn S (x k) (x j) ∧ Dr x j S then (1 : ℝ) else 0) := by
      rw [Eexp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_mul_cancel₀ _ (ne_of_gt (prob_Dr_pos G p hp x j))]
      refine Eexp_congr G p fun S _ => by
        by_cases h1 : Dr x j S <;> by_cases h2 : Conn S (x k) (x j) <;> simp [h1, h2]
    rw [hsum]
    calc Eexp G p (fun S => ∑ j : Fin n, if Conn S (x k) (x j) ∧ Dr x j S then (1 : ℝ) else 0)
        = Eexp G p (fun _ => 1) := Eexp_congr G p fun S _ => sum_first_in_cluster x S k
      _ = 1 := Eexp_const G p 1
  have hsolve : solveLower (Hmat G p x) (fun _ => 1) = fun r => prob G p (Dr x r) := by
    rw [← h1, solveLower_matVec hUp hDg]
  have hi := congrFun hsolve i
  rw [solveLower_eq_sub_Gamma hUp hDg] at hi
  simp only [mul_one] at hi
  have hcomp : 1 - prob G p (Dr x i) = prob G p (fun S => ∃ a ∈ prevVerts x i, Conn S (x i) a) := by
    unfold prob
    conv_lhs => arg 1; rw [← Eexp_const G p 1]
    rw [← Eexp_sub]
    refine Eexp_congr G p fun S _ => ?_
    have hiff : ¬ Dr x i S ↔ ∃ a ∈ prevVerts x i, Conn S (x i) a := by
      unfold Dr
      rw [mem_clust, not_not]
      constructor
      · rintro ⟨a, ha, hc⟩; exact ⟨a, ha, Conn_symm hc⟩
      · rintro ⟨a, ha, hc⟩; exact ⟨a, ha, Conn_symm hc⟩
    by_cases hD : Dr x i S
    · have hnot : ¬ ∃ a ∈ prevVerts x i, Conn S (x i) a := fun h => (hiff.mpr h) hD
      rw [if_pos hD, if_neg hnot, sub_self]
    · rw [if_neg hD, if_pos (hiff.mp hD), sub_zero]
  linarith

/-- Lemma `l:gamma` part 2: every entry of `Gamma` is nonnegative. -/
lemma gamma_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) {n : ℕ} (x : Fin n ↪ V) (i j : Fin n) :
    0 ≤ GammaMat (Hmat G p x) i j := by
  by_cases hij : i ≤ j
  · rw [GammaMat_eq_zero_of_le _ hij]
  · have hji : j < i := lt_of_not_ge hij
    have hUp : ∀ a b : Fin n, a < b → Hmat G p x a b = 0 := fun _ _ h => Hmat_upper G p x h
    have hDg : ∀ a : Fin n, Hmat G p x a a = 1 := Hmat_diag G p hp x
    set Fgt : Finset V → ℝ := fun C => if ∃ k : Fin n, j < k ∧ x k ∈ C then 1 else 0
    have hFnn : ∀ C, 0 ≤ Fgt C := fun C => by dsimp only [Fgt]; split_ifs <;> norm_num
    have hFmono : Monotone Fgt := by
      intro C₁ C₂ hC
      dsimp only [Fgt]
      split_ifs with h1 h2
      · exact le_refl 1
      · rcases h1 with ⟨k, hjk, hxk⟩
        exact (h2 ⟨k, hjk, hC hxk⟩).elim
      · norm_num
      · exact le_refl 0
    set q : ℝ := EDr G p x j (fun S => if ∀ k : Fin n, j < k → ¬ Conn S (x j) (x k) then 1 else 0)
    have hq_pos : 0 < q := by
      unfold q EDr
      refine div_pos ?_ (prob_Dr_pos G p hp x j)
      unfold Eexp
      have hmem : (∅ : Finset (Sym2 V)) ∈ G.edgeFinset.powerset :=
        Finset.mem_powerset.mpr (Finset.empty_subset _)
      have hle := Finset.single_le_sum
        (f := fun S => wt G p S * (if Dr x j S then
          (if ∀ k : Fin n, j < k → ¬ Conn S (x j) (x k) then (1 : ℝ) else 0) else 0))
        (fun S _ => mul_nonneg (le_of_lt (wt_pos G p hp S)) (by split_ifs <;> norm_num))
        hmem
      have hempty : ∀ k : Fin n, j < k → ¬ Conn (∅ : Finset (Sym2 V)) (x j) (x k) := by
        intro k hjk hc
        exact ne_of_lt hjk (x.injective ((Conn_empty_iff _ _).mp hc))
      have hpos : 0 < wt G p ∅ * (if Dr x j ∅ then
          (if ∀ k : Fin n, j < k → ¬ Conn (∅ : Finset (Sym2 V)) (x j) (x k) then (1 : ℝ) else 0)
          else 0) := by
        rw [if_pos (Dr_empty x j), if_pos hempty, mul_one]
        exact wt_pos G p hp ∅
      exact lt_of_lt_of_le hpos hle
    have hhF : hVec G p x j Fgt = fun k => Hmat G p x k j - q * (if k = j then 1 else 0) := by
      ext k
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · rw [if_neg (ne_of_lt hkj), mul_zero, sub_zero, Hmat_upper G p x hkj]
        unfold hVec
        have hzero : EDr G p x j (fun _ => (0 : ℝ)) = 0 := by unfold EDr; simp [Eexp_const]
        conv_rhs => rw [← hzero]
        refine EDr_congr G p x j fun S _ hDj => ?_
        have hnot : ¬ Conn S (x k) (x j) := fun hc =>
          (Dr_iff_forall x j S).mp hDj k hkj (Conn_symm hc)
        simp [hnot]
      · rw [if_pos rfl, mul_one, Hmat_diag G p hp x k]
        unfold hVec q
        conv_rhs => arg 1; rw [← EDr_const G p hp x k 1]
        rw [← EDr_sub]
        refine EDr_congr G p x k fun S _ _ => ?_
        simp only [Conn_refl, ↓reduceIte, one_mul, Fgt, mem_clust_singleton]
        by_cases hex : ∃ m : Fin n, k < m ∧ Conn S (x k) (x m)
        · have hnotall : ¬ ∀ m : Fin n, k < m → ¬ Conn S (x k) (x m) := by
            push Not; exact hex
          rw [if_pos hex, if_neg hnotall, sub_zero]
        · have hall : ∀ m : Fin n, k < m → ¬ Conn S (x k) (x m) := by
            intro m hkm hc; exact hex ⟨m, hkm, hc⟩
          rw [if_neg hex, if_pos hall, sub_self]
      · rw [if_neg (ne_of_gt hjk), mul_zero, sub_zero]
        unfold hVec Hmat
        refine EDr_congr G p x j fun S _ _ => ?_
        by_cases hc : Conn S (x k) (x j)
        · have hF1 : Fgt (clust S {x j}) = 1 := by
            dsimp only [Fgt]
            rw [if_pos ⟨k, hjk, mem_clust_singleton.mpr (Conn_symm hc)⟩]
          rw [if_pos hc, hF1, mul_one]
        · simp [hc]
    have hcone := prop_cov_cone G p hp x j Fgt hFnn hFmono i
    rw [hhF, congrFun (solveLower_sub hUp hDg _ _) i,
      congrFun (solveLower_col hUp hDg j) i,
      congrFun (solveLower_smul hUp hDg q _) i] at hcone
    rw [if_neg (ne_of_gt hji)] at hcone
    have hHinv : solveLower (Hmat G p x) (fun k => if k = j then 1 else 0) i =
        - GammaMat (Hmat G p x) i j := by
      unfold GammaMat HinvMat
      rw [if_neg (ne_of_gt hji)]
      ring
    rw [hHinv] at hcone
    have hprod : 0 ≤ q * GammaMat (Hmat G p x) i j := by linarith
    exact nonneg_of_mul_nonneg_right hprod hq_pos

/-- Kozma-Nitzan Conjecture 1 in the strict interior `0 < p e < 1`. -/
theorem main_strict (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (o b : V) (A : Finset V) (hA : A.Nonempty) :
    prob G p (fun S => ∃ a ∈ A, Conn S o a) *
      A.inf' hA (fun a => prob G p (fun S => Conn S a b)) ≤
      prob G p (fun S => Conn S o b) := by
  by_cases ho : o ∈ A
  · have hprob1 : prob G p (fun S => ∃ a ∈ A, Conn S o a) = 1 := by
      unfold prob
      conv_rhs => rw [← Eexp_const G p 1]
      refine Eexp_congr G p fun S _ => ?_
      rw [if_pos ⟨o, ho, Conn_refl S o⟩]
    rw [hprob1, one_mul]
    exact Finset.inf'_le (fun a => prob G p (fun S => Conn S a b)) ho
  · set m : ℕ := A.card
    set eA : Fin m ≃ {a : V // a ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let xFn : Fin (m + 1) → V := Fin.lastCases o (fun k => (eA k).val)
    have hxInj : Function.Injective xFn := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij
          dsimp only [xFn] at hij
          rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact (ho (hij ▸ (eA j').property)).elim
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij
          dsimp only [xFn] at hij
          rw [Fin.lastCases_castSucc, Fin.lastCases_last] at hij
          exact (ho (hij.symm ▸ (eA i').property)).elim
        · intro hij
          dsimp only [xFn] at hij
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (eA.injective (Subtype.ext hij))
    let x : Fin (m + 1) ↪ V := ⟨xFn, hxInj⟩
    have hxLast : x (Fin.last m) = o := by
      change Fin.lastCases o (fun k => (eA k).val) (Fin.last m) = o
      exact Fin.lastCases_last
    have hprevLast : prevVerts x (Fin.last m) = A := by
      ext v
      rw [mem_prevVerts]
      constructor
      · rintro ⟨k, hkm, rfl⟩
        rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hkm) with ⟨k', rfl⟩
        change Fin.lastCases o (fun k => (eA k).val) k'.castSucc ∈ A
        rw [Fin.lastCases_castSucc]
        exact (eA k').property
      · intro hv
        refine ⟨(eA.symm ⟨v, hv⟩).castSucc, Fin.castSucc_lt_last _, ?_⟩
        change Fin.lastCases o (fun k => (eA k).val) (eA.symm ⟨v, hv⟩).castSucc = v
        rw [Fin.lastCases_castSucc, Equiv.apply_symm_apply]
    set Fb : Finset V → ℝ := fun C => if b ∈ C then 1 else 0
    have hFbnn : ∀ C, 0 ≤ Fb C := fun C => by dsimp only [Fb]; split_ifs <;> norm_num
    have hFbmono : Monotone Fb := by
      intro C₁ C₂ hC
      dsimp only [Fb]
      split_ifs with h1 h2
      · exact le_refl 1
      · exact (h2 (hC h1)).elim
      · norm_num
      · exact le_refl 0
    have hEFb : ∀ u : V, Eexp G p (fun S => Fb (clust S {u})) = prob G p (fun S => Conn S u b) := by
      intro u
      unfold prob
      refine Eexp_congr G p fun S _ => by simp [Fb, mem_clust_singleton]
    have hineq := inegalite_2 G p hp x hFbnn hFbmono (Fin.last m)
    rw [hxLast, hEFb o] at hineq
    have hrow := gamma_row_sum G p hp x (Fin.last m)
    rw [hxLast, hprevLast] at hrow
    set minP : ℝ := A.inf' hA (fun a => prob G p (fun S => Conn S a b))
    have hlow : (∑ j ∈ Finset.univ.filter (· < Fin.last m),
        GammaMat (Hmat G p x) (Fin.last m) j) * minP ≤
      ∑ j ∈ Finset.univ.filter (· < Fin.last m),
        GammaMat (Hmat G p x) (Fin.last m) j * Eexp G p (fun S => Fb (clust S {x j})) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hlt : j < Fin.last m := (Finset.mem_filter.mp hj).2
      have hxjA : x j ∈ A := by
        rw [← hprevLast]
        exact mem_prevVerts_of_lt x hlt
      rw [hEFb (x j)]
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le (fun a => prob G p (fun S => Conn S a b)) hxjA)
        (gamma_nonneg G p hp x (Fin.last m) j)
    rw [hrow] at hlow
    exact le_trans hlow hineq

/-- Perturbed edge probabilities `p_t(e) = (1 - 2t) p(e) + t`. -/
def pEps (p : Sym2 V → ℝ) (t : ℝ) (e : Sym2 V) : ℝ :=
  (1 - 2 * t) * p e + t

lemma continuous_prob_pEps (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Sym2 V → ℝ) (E : Finset (Sym2 V) → Prop) :
    Continuous (fun t : ℝ => prob G (pEps p t) E) := by
  unfold prob Eexp wt wtOn pEps
  refine continuous_finsetSum G.edgeFinset.powerset fun S _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd S fun e _ => ?_
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
      continuous_id
  · refine continuous_finsetProd (G.edgeFinset \ S) fun e _ => ?_
    exact continuous_const.sub
      (((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).add
        continuous_id)

lemma continuous_finset_inf' {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t => s.inf' hs (fun a => f a t)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have hfun : (fun t => (Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun b => f b t)) =
        fun t => min (f a t) (s.inf' hs (fun b => f b t)) := by
      ext t
      exact Finset.inf'_cons (f := fun b => f b t) hs
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

/-- Kozma-Nitzan Conjecture 1 for all `0 <= p e <= 1` by continuity from `(0, 1)`. -/
theorem main_all (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (o b : V) (A : Finset V) (hA : A.Nonempty) :
    prob G p (fun S => ∃ a ∈ A, Conn S o a) *
      A.inf' hA (fun a => prob G p (fun S => Conn S a b)) ≤
      prob G p (fun S => Conn S o b) := by
  set lhs : ℝ → ℝ := fun t =>
    prob G (pEps p t) (fun S => ∃ a ∈ A, Conn S o a) *
      A.inf' hA (fun a => prob G (pEps p t) (fun S => Conn S a b))
  set rhs : ℝ → ℝ := fun t => prob G (pEps p t) (fun S => Conn S o b)
  have hlhs_cont : Continuous lhs :=
    (continuous_prob_pEps G p _).mul
      (continuous_finset_inf' A hA _ fun a _ => continuous_prob_pEps G p _)
  have hrhs_cont : Continuous rhs := continuous_prob_pEps G p _
  set seq : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 3)
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds (0 : ℝ)) := by
    have hnat : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (3 : ℝ) tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.div_atTop (tendsto_const_nhds (x := (1 : ℝ))) hnat
  have hle_seq : ∀ k : ℕ, lhs (seq k) ≤ rhs (seq k) := by
    intro k
    have ht0 : 0 < seq k := by dsimp only [seq]; positivity
    have ht1 : 1 - 2 * seq k > 0 := by
      dsimp only [seq]
      have hpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hk : (2 : ℝ) < (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : (1 : ℝ) / ((k : ℝ) + 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hpEps : ∀ e, 0 < pEps p (seq k) e ∧ pEps p (seq k) e < 1 := by
      intro e
      unfold pEps
      have h0 : 0 ≤ (1 - 2 * seq k) * p e := mul_nonneg (le_of_lt ht1) (hp e).1
      have h1 : 0 ≤ (1 - 2 * seq k) * (1 - p e) :=
        mul_nonneg (le_of_lt ht1) (sub_nonneg.mpr (hp e).2)
      constructor <;> linarith
    exact main_strict G (pEps p (seq k)) hpEps o b A hA
  have hp0 : pEps p 0 = p := by
    ext e; unfold pEps; ring
  have hlimL : Filter.Tendsto (fun k => lhs (seq k)) Filter.atTop (nhds (lhs 0)) :=
    (hlhs_cont.tendsto 0).comp hseq_lim
  have hlimR : Filter.Tendsto (fun k => rhs (seq k)) Filter.atTop (nhds (rhs 0)) :=
    (hrhs_cont.tendsto 0).comp hseq_lim
  have h0 : lhs 0 ≤ rhs 0 := le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall hle_seq)
  simpa only [lhs, rhs, hp0] using h0

end CoreProof

end Arxiv240112397

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_12397.main := by
  intro V _ _ G _ p hp o b A hA
  simp only [Arxiv240112397.oma_prob_eq]
  exact Arxiv240112397.main_all G p hp o b A hA
