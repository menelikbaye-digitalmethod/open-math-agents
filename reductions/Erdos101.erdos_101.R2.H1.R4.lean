import OMAReductions.R_Erdos101_erdos_101_R2

/-!
# Minimum-degree core pruning and three-gauge single-edge quantization

Given a five-free planar point set with quadratically many four-point lines, we
first prune to a minimum-degree core in which every point lies on linearly many
four-point lines and the core retains a positive fraction of the points. The
first hypothesis extracts a dense three-partite line-injective family of
collinear triples on four-point lines of such a core (provable unconditionally
by averaging over three-colorings). The second hypothesis asks for a dense
subfamily on which the two affine barycentric weights of every individual triple
are quantized into a bounded finite subset of the nonzero reals after rescaling
by three independent vertex gauges. On any three-line triangle formed from pairs
of such triples, all six gauge factors cancel identically, forcing every
triangle ratio into the fourth-power quotient set of the finite group-like
alphabet.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Every large five-free point set in which each point lies on linearly many
four-point lines admits three pairwise disjoint subsets and a dense
line-injective family of collinear triples with one point in each part lying on
four-point lines of the set. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    (∀ p ∈ V, τ * (V.card : ℝ) ≤
      {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard) →
    ∃ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V1 V2 ∧
      ∃ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card ∧
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        ∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]

/-- Every dense line-injective three-partite family of collinear triples on
four-point lines of a five-free set contains a dense subfamily admitting three
vertex gauges that map the two affine barycentric weights of every single triple
into a finite set of uniformly bounded size. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ U ⊆ T, η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∃ φ ψ χ : V → ℝˣ, ∃ G : Finset ℝˣ, G.card ≤ m ∧
            ∀ e ∈ U, ∀ t : ℝ, (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
              ∃ u1 ∈ G, ∃ u2 ∈ G,
                (u1 : ℝ) = (1 - t) * ((φ e.1 : ℝ) / (χ e.2.2 : ℝ)) ∧
                (u2 : ℝ) = t * ((ψ e.2.1 : ℝ) / (χ e.2.2 : ℝ))

lemma line_eq_of_mem_line {a b c d : ℝ²} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∈ line[ℝ, a, b]) (hd : d ∈ line[ℝ, a, b]) :
    line[ℝ, c, d] = line[ℝ, a, b] := by
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfincd : Module.finrank ℝ (line[ℝ, c, d]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hcd)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ c d) hc).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hc hd)
  · exact hfincd.trans hfinab.symm

lemma line_eq_of_mem_linesWithPointsFor {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  exact line_eq_of_mem_line hpq hab ha hb

lemma four_line_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  obtain ⟨⟨p, hpV, q, hqV, hpq, rfl⟩, hcardV⟩ := hL
  refine ⟨⟨p, hVS hpV, q, hVS hqV, hpq, rfl⟩, ?_⟩
  have hsub : ((line[ℝ, p, q] : Set ℝ²) ∩ (V : Set ℝ²)) ⊆
      ((line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²)) :=
    Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hVS)
  have hfinS : ((line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²)).Finite :=
    S.finite_toSet.subset Set.inter_subset_right
  have hge4 : 4 ≤ ((line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
    rw [← hcardV]
    exact Set.ncard_le_ncard hsub hfinS
  have hlt5 : ((line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²)).ncard < 5 := by
    by_contra! hge5
    let F : Finset ℝ² := S.filter (fun x => x ∈ line[ℝ, p, q])
    have hF_coe : (F : Set ℝ²) = (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [F, and_comm]
    have hF_card : 5 ≤ F.card := by
      rwa [← Set.ncard_coe_finset, hF_coe]
    obtain ⟨A, hAF, hAcard⟩ := Finset.exists_subset_card_eq hF_card
    have hAS : (A : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro x hx
      exact (Finset.mem_filter.mp (hAF hx)).1
    have hAcol : Collinear ℝ (A : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q -ᵥ p, ?_⟩
      intro x hx
      have hxL : x ∈ line[ℝ, p, q] := (Finset.mem_filter.mp (hAF hx)).2
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
      exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
    exact cap (A : Set ℝ²) hAS A.finite_toSet (by rw [Set.ncard_coe_finset, hAcard]) hAcol
  omega

lemma linesWithPointsFor_finite (V : Finset ℝ²) :
    (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
  refine ((V ×ˢ V).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).finite_toSet.subset ?_
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

lemma twelve_mul_linesWithPointsFor_le_sq (V : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard ≤ V.card ^ 2 := by
  have hfin := linesWithPointsFor_finite V
  let F : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hF_card : (linesWithPointsFor 4 (V : Set ℝ²)).ncard = F.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let f : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (V.filter (fun p => p ∈ L)).offDiag
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L1 hL1 L2 hL2 hne
    change Disjoint (f L1) (f L2)
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    have h1 := Finset.mem_offDiag.mp hpq1
    have h2 := Finset.mem_offDiag.mp hpq2
    have hL1' : L1 ∈ linesWithPointsFor 4 (V : Set ℝ²) := hfin.mem_toFinset.mp hL1
    have hL2' : L2 ∈ linesWithPointsFor 4 (V : Set ℝ²) := hfin.mem_toFinset.mp hL2
    have e1 := line_eq_of_mem_linesWithPointsFor hL1'
      (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2.1).2 h1.2.2
    have e2 := line_eq_of_mem_linesWithPointsFor hL2'
      (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2.1).2 h2.2.2
    exact hne (e1.symm.trans e2)
  have hf_card : ∀ L ∈ F, (f L).card = 12 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := hfin.mem_toFinset.mp hL
    have hset : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext p
      simp [and_comm]
    have h4 : (V.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact hL'.2
    simp [f, Finset.offDiag_card, h4]
  have hsub : F.biUnion f ⊆ V ×ˢ V := by
    intro pq hpq
    obtain ⟨L, _, hL⟩ := Finset.mem_biUnion.mp hpq
    have hm := Finset.mem_offDiag.mp hL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hm.1).1, (Finset.mem_filter.mp hm.2.1).1⟩
  have hle : (F.biUnion f).card ≤ (V ×ˢ V).card := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hf_card, Finset.sum_const, smul_eq_mul,
    Finset.card_product, ← sq] at hle
  rw [hF_card]
  linarith

lemma linesWithPointsFor_erase_add_deg (W : Finset ℝ²) {p : ℝ²} :
    (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²)).ncard +
      {L ∈ linesWithPointsFor 4 (W : Set ℝ²) | p ∈ L}.ncard := by
  have hsub : linesWithPointsFor 4 (W : Set ℝ²) ⊆
      linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) ∪
      {L ∈ linesWithPointsFor 4 (W : Set ℝ²) | p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Or.inr ⟨hL, hpL⟩
    · left
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
      have hap : a ≠ p := fun h => hpL (h ▸ left_mem_affineSpan_pair ℝ a b)
      have hbp : b ≠ p := fun h => hpL (h ▸ right_mem_affineSpan_pair ℝ a b)
      refine ⟨⟨a, Finset.mem_erase.mpr ⟨hap, ha⟩, b, Finset.mem_erase.mpr ⟨hbp, hb⟩, hab, rfl⟩, ?_⟩
      have heq : (line[ℝ, a, b] : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, a, b] : Set ℝ²) ∩ (W : Set ℝ²) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
        constructor
        · rintro ⟨hxL, _, hxW⟩; exact ⟨hxL, hxW⟩
        · rintro ⟨hxL, hxW⟩; exact ⟨hxL, fun hxp => hpL (hxp ▸ hxL), hxW⟩
      rw [heq]
      exact hcard
  have hfin1 := linesWithPointsFor_finite (W.erase p)
  have hfin2 : {L ∈ linesWithPointsFor 4 (W : Set ℝ²) | p ∈ L}.Finite :=
    (linesWithPointsFor_finite W).subset (fun _ h => h.1)
  exact (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)

lemma min_degree_core {S : Finset ℝ²} {δ : ℝ} (hδ : 0 < δ)
    (hdense : δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard) :
    ∃ V ⊆ S, 6 * δ * (S.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 ∧
      ∀ p ∈ V, (δ / 2) * (V.card : ℝ) ≤
        {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard := by
  let valid : Finset (Finset ℝ²) := S.powerset.filter fun W =>
    (δ / 2) * (S.card : ℝ) ^ 2 + (δ / 2) * (S.card : ℝ) * (W.card : ℝ) ≤
      ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ)
  have hS_valid : S ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, ?_⟩
    nlinarith
  obtain ⟨V, hV_valid, hV_min⟩ := valid.exists_min_image Finset.card ⟨S, hS_valid⟩
  obtain ⟨hV_pow, hV_inv⟩ := Finset.mem_filter.mp hV_valid
  have hVS : V ⊆ S := Finset.mem_powerset.mp hV_pow
  refine ⟨V, hVS, ?_, ?_⟩
  · have h12 : (12 : ℝ) * ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) ≤ (V.card : ℝ) ^ 2 := by
      exact_mod_cast twelve_mul_linesWithPointsFor_le_sq V
    have hnonneg : 0 ≤ (δ / 2) * (S.card : ℝ) * (V.card : ℝ) := by positivity
    linarith
  · intro p hpV
    have hdegS : (δ / 2) * (S.card : ℝ) ≤
        ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard : ℝ) := by
      by_contra! hlt
      let W := V.erase p
      have hW_card : W.card + 1 = V.card := Finset.card_erase_add_one hpV
      have hW_cardR : (W.card : ℝ) + 1 = (V.card : ℝ) := by exact_mod_cast hW_card
      have herase : ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) ≤
          ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) +
          ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard : ℝ) := by
        exact_mod_cast linesWithPointsFor_erase_add_deg V (p := p)
      have hW_valid : W ∈ valid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p V).trans hVS), ?_⟩
        nlinarith
      have hle : V.card ≤ W.card := hV_min W hW_valid
      omega
    have hVleS : (V.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hVS)
    nlinarith

lemma explicitDisjoint_of_injOn_line {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hcol : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint T := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z x' h1 h2
    obtain ⟨hxy, _, hyz, hz1⟩ := hcol (x, y, z) h1
    obtain ⟨hx'y, _, _, hz2⟩ := hcol (x', y, z) h2
    have he1 : line[ℝ, (y : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y : ℝ²)] :=
      line_eq_of_mem_line (fun h => hxy (Subtype.ext h)) (fun h => hyz (Subtype.ext h))
        (right_mem_affineSpan_pair ℝ _ _) hz1
    have he2 : line[ℝ, (y : ℝ²), (z : ℝ²)] = line[ℝ, (x' : ℝ²), (y : ℝ²)] :=
      line_eq_of_mem_line (fun h => hx'y (Subtype.ext h)) (fun h => hyz (Subtype.ext h))
        (right_mem_affineSpan_pair ℝ _ _) hz2
    have hEq := hinj h1 h2 (he1.symm.trans he2)
    exact congrArg Prod.fst hEq
  · intro x y z y' h1 h2
    obtain ⟨hxy, hxz, _, hz1⟩ := hcol (x, y, z) h1
    obtain ⟨hxy', _, _, hz2⟩ := hcol (x, y', z) h2
    have he1 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y : ℝ²)] :=
      line_eq_of_mem_line (fun h => hxy (Subtype.ext h)) (fun h => hxz (Subtype.ext h))
        (left_mem_affineSpan_pair ℝ _ _) hz1
    have he2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y' : ℝ²)] :=
      line_eq_of_mem_line (fun h => hxy' (Subtype.ext h)) (fun h => hxz (Subtype.ext h))
        (left_mem_affineSpan_pair ℝ _ _) hz2
    have hEq := hinj h1 h2 (he1.symm.trans he2)
    exact congrArg (fun p => p.2.1) hEq
  · intro x y z z' h1 h2
    have hEq := hinj h1 h2 rfl
    exact congrArg (fun p => p.2.2) hEq

lemma exists_affine_param {x y z : ℝ²} (hxz : x ≠ z) (hyz : y ≠ z)
    (hz : z ∈ line[ℝ, x, y]) :
    ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ z = (1 - t) • x + t • y := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have hzeq : z = (1 - t) • x + t • y := by
    rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  refine ⟨t, ?_, ?_, hzeq⟩
  · intro ht0
    apply hxz
    rw [hzeq, ht0]
    module
  · intro ht1
    apply hyz
    rw [hzeq, ht1]
    module

lemma affine_param_unique {x y z : ℝ²} (hxy : x ≠ y) {t₁ t₂ : ℝ}
    (h₁ : z = (1 - t₁) • x + t₁ • y) (h₂ : z = (1 - t₂) • x + t₂ • y) :
    t₁ = t₂ := by
  have hdiff : (t₁ - t₂) • (y - x) = 0 := by
    have hsub : ((1 - t₁) • x + t₁ • y) - ((1 - t₂) • x + t₂ • y) = 0 := by
      rw [← h₁, ← h₂, sub_self]
    calc
      (t₁ - t₂) • (y - x) = ((1 - t₁) • x + t₁ • y) - ((1 - t₂) • x + t₂ • y) := by module
      _ = 0 := hsub
  rcases smul_eq_zero.mp hdiff with ht | hvec
  · exact sub_eq_zero.mp ht
  · exact absurd (sub_eq_zero.mp hvec).symm hxy

lemma three_gauge_triangle_cancel {G : Finset ℝˣ} {φx ψy χz χw1 a_xz b_yz d_xy : ℝˣ}
    {t1 t2 t3 : ℝ} (ht1 : t1 ≠ 1) (ht3 : t3 ≠ 0)
    (ha : (a_xz : ℝ) = 1 - t2) (hb : (b_yz : ℝ) = t3) (hd : (d_xy : ℝ) = t1 / (1 - t1))
    {u1 v1 v2 w2g : ℝˣ} (hu1 : u1 ∈ G) (hv1 : v1 ∈ G) (hv2 : v2 ∈ G) (hw2g : w2g ∈ G)
    (hu1_eq : (u1 : ℝ) = (1 - t2) * ((φx : ℝ) / (χz : ℝ)))
    (hv1_eq : (v1 : ℝ) = (1 - t1) * ((φx : ℝ) / (χw1 : ℝ)))
    (hv2_eq : (v2 : ℝ) = t1 * ((ψy : ℝ) / (χw1 : ℝ)))
    (hw2g_eq : (w2g : ℝ) = t3 * ((ψy : ℝ) / (χz : ℝ))) :
    a_xz * d_xy / b_yz ∈
      (G ×ˢ G ×ˢ G ×ˢ G).image (fun q => q.1 * q.2.1 / (q.2.2.1 * q.2.2.2)) := by
  have hratio : a_xz * d_xy / b_yz = u1 * v2 / (v1 * w2g) := by
    apply Units.ext
    rw [Units.val_div_eq_div_val, Units.val_mul, Units.val_div_eq_div_val, Units.val_mul,
      Units.val_mul, ha, hb, hd, hu1_eq, hv1_eq, hv2_eq, hw2g_eq]
    have h1mt1 : (1 - t1 : ℝ) ≠ 0 := sub_ne_zero.mpr ht1.symm
    have hφ : (φx : ℝ) ≠ 0 := φx.ne_zero
    have hψ : (ψy : ℝ) ≠ 0 := ψy.ne_zero
    have hχz : (χz : ℝ) ≠ 0 := χz.ne_zero
    have hχw : (χw1 : ℝ) ≠ 0 := χw1.ne_zero
    field_simp
  rw [hratio]
  exact Finset.mem_image.mpr
    ⟨(u1, v2, v1, w2g),
      Finset.mem_product.mpr ⟨hu1, Finset.mem_product.mpr ⟨hv2, Finset.mem_product.mpr ⟨hv1, hw2g⟩⟩⟩,
      rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2.H1 := by
  intro extract quantize δ hδ
  have hτ : 0 < δ / 2 := half_pos hδ
  obtain ⟨ρ, hρ, N1, hN1⟩ := extract (δ / 2) hτ
  obtain ⟨m, ηV, hηV, N2, hN2⟩ := quantize ρ hρ
  let C : ℕ := Nat.ceil (1 / (6 * δ)) + 1
  have h6δ : 0 < 6 * δ := by positivity
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by
    simp only [C, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (1 / (6 * δ)))]
  have hCinv : 1 / (6 * δ) ≤ (C : ℝ) := by
    simp only [C, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (1 / (6 * δ))]
  have h6δC2 : (1 : ℝ) ≤ 6 * δ * (C : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 6 * δ * (C : ℝ) := by
      have := (div_le_iff₀ h6δ).mp hCinv
      linarith
    nlinarith
  let M : ℕ := max N1 N2
  refine ⟨m ^ 4, 6 * δ * ηV, by positivity, C * M, ?_⟩
  intro S hS cap dense
  obtain ⟨V, hVS, hV_sq, hV_deg⟩ := min_degree_core hδ dense
  have hV_cap : NonCollinearFor 5 (V : Set ℝ²) :=
    cap.subset (Finset.coe_subset.mpr hVS)
  have hV_card_ge : M ≤ V.card := by
    have hS_ge : (C : ℝ) * (M : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hS
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
    have hV_nn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg V.card
    have hsq : (M : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by
      have hS_sq : (C : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
        have h1 : ((C : ℝ) * (M : ℝ)) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC_nn hM_nn) hS_ge 2
        simpa [mul_pow] using h1
      have hmul : 6 * δ * ((C : ℝ) ^ 2 * (M : ℝ) ^ 2) ≤ 6 * δ * (S.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hS_sq h6δ.le
      nlinarith [sq_nonneg (M : ℝ)]
    have hleR : (M : ℝ) ≤ (V.card : ℝ) := by
      nlinarith
    exact_mod_cast hleR
  obtain ⟨V0, V1, V2, hV0, hV1, hV2, h01, h02, h12, T, hT_card, hT_inj, hT_mem⟩ :=
    hN1 V ((le_max_left N1 N2).trans hV_card_ge) hV_cap hV_deg
  obtain ⟨U, hUT, hU_card, φ, ψ, χ, G, hG_card, hU_quant⟩ :=
    hN2 V ((le_max_right N1 N2).trans hV_card_ge) hV_cap V0 V1 V2
      hV0 hV1 hV2 h01 h02 h12 T hT_card hT_inj hT_mem
  let liftV : V → S := fun p => ⟨p.1, hVS p.2⟩
  let liftTriple : V × V × V → S × S × S := fun e => (liftV e.1, liftV e.2.1, liftV e.2.2)
  have hlift_inj : Function.Injective liftTriple := by
    intro e1 e2 heq
    have h1 : e1.1 = e2.1 := Subtype.ext (congrArg (fun q : S × S × S => (q.1 : ℝ²)) heq)
    have h2 : e1.2.1 = e2.2.1 := Subtype.ext (congrArg (fun q : S × S × S => (q.2.1 : ℝ²)) heq)
    have h3 : e1.2.2 = e2.2.2 := Subtype.ext (congrArg (fun q : S × S × S => (q.2.2 : ℝ²)) heq)
    exact Prod.ext h1 (Prod.ext h2 h3)
  let T' : Finset (S × S × S) := U.image liftTriple
  have hT'_card : T'.card = U.card := Finset.card_image_of_injective U hlift_inj
  have hT'_dense : 6 * δ * ηV * (S.card : ℝ) ^ 2 ≤ (T'.card : ℝ) := by
    rw [hT'_card]
    have h1 : ηV * (6 * δ * (S.card : ℝ) ^ 2) ≤ ηV * (V.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hV_sq hηV.le
    linarith
  have hT'_inj : (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro e1' he1' e2' he2' hline
    obtain ⟨e1, he1U, rfl⟩ := Finset.mem_image.mp he1'
    obtain ⟨e2, he2U, rfl⟩ := Finset.mem_image.mp he2'
    have heq : e1 = e2 := hT_inj (hUT he1U) (hUT he2U) hline
    rw [heq]
  have hT'_col : ∀ e' ∈ T', e'.1 ≠ e'.2.1 ∧ e'.1 ≠ e'.2.2 ∧ e'.2.1 ≠ e'.2.2 ∧
      (e'.2.2 : ℝ²) ∈ line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] := by
    intro e' he'
    obtain ⟨e, heU, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hx0, hy1, hz2, _, hzL⟩ := hT_mem e (hUT heU)
    refine ⟨?_, ?_, ?_, hzL⟩
    · intro h
      exact Finset.disjoint_left.mp h01 hx0 ((congrArg Subtype.val h) ▸ hy1)
    · intro h
      exact Finset.disjoint_left.mp h02 hx0 ((congrArg Subtype.val h) ▸ hz2)
    · intro h
      exact Finset.disjoint_left.mp h12 hy1 ((congrArg Subtype.val h) ▸ hz2)
  have hT'_marks : ∀ e' ∈ T', e'.1 ≠ e'.2.1 ∧ e'.1 ≠ e'.2.2 ∧ e'.2.1 ≠ e'.2.2 ∧
      line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e' he'
    obtain ⟨h12', h13', h23', _⟩ := hT'_col e' he'
    obtain ⟨e, heU, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨_, _, _, hlineV, _⟩ := hT_mem e (hUT heU)
    exact ⟨h12', h13', h23', four_line_of_subset hVS cap hlineV⟩
  have hT'_disj : ExplicitDisjoint T' :=
    explicitDisjoint_of_injOn_line hT'_inj hT'_col
  have hT'_param : ∀ e' ∈ T',
      ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧ (e'.2.2 : ℝ²) = (1 - t) • (e'.1 : ℝ²) + t • (e'.2.1 : ℝ²) := by
    intro e' he'
    obtain ⟨_, h13', h23', hzL⟩ := hT'_col e' he'
    exact exists_affine_param (fun h => h13' (Subtype.ext h)) (fun h => h23' (Subtype.ext h)) hzL
  let a : S → S → ℝˣ := fun x z =>
    if h : ∃ y : S, (x, y, z) ∈ T' then
      let y := Classical.choose h
      let hy : (x, y, z) ∈ T' := Classical.choose_spec h
      let ht := hT'_param (x, y, z) hy
      Units.mk0 (1 - Classical.choose ht)
        (sub_ne_zero.mpr (Classical.choose_spec ht).2.1.symm)
    else 1
  let b : S → S → ℝˣ := fun y z =>
    if h : ∃ x : S, (x, y, z) ∈ T' then
      let x := Classical.choose h
      let hx : (x, y, z) ∈ T' := Classical.choose_spec h
      let ht := hT'_param (x, y, z) hx
      Units.mk0 (Classical.choose ht) (Classical.choose_spec ht).1
    else 1
  let d : S → S → ℝˣ := fun x y =>
    if h : ∃ z : S, (x, y, z) ∈ T' then
      let z := Classical.choose h
      let hz : (x, y, z) ∈ T' := Classical.choose_spec h
      let ht := hT'_param (x, y, z) hz
      Units.mk0 (Classical.choose ht / (1 - Classical.choose ht))
        (div_ne_zero (Classical.choose_spec ht).1
          (sub_ne_zero.mpr (Classical.choose_spec ht).2.1.symm))
    else 1
  have ha_val : ∀ {x y z : S} (hmem : (x, y, z) ∈ T') {t : ℝ},
      (z : ℝ²) = (1 - t) • (x : ℝ²) + t • (y : ℝ²) → (a x z : ℝ) = 1 - t := by
    intro x y z hmem t hzt
    have hex : ∃ y' : S, (x, y', z) ∈ T' := ⟨y, hmem⟩
    let t' : ℝ :=
      Classical.choose (hT'_param (x, Classical.choose hex, z) (Classical.choose_spec hex))
    have ha_def : (a x z : ℝ) = 1 - t' := by
      simp only [a, dif_pos hex, Units.val_mk0, t']
    rw [ha_def]
    have hy_eq : Classical.choose hex = y := hT'_disj.inj₁ (Classical.choose_spec hex) hmem
    have hspec : (z : ℝ²) = (1 - t') • (x : ℝ²) + t' • (Classical.choose hex).1 :=
      (Classical.choose_spec
        (hT'_param (x, Classical.choose hex, z) (Classical.choose_spec hex))).2.2
    rw [hy_eq] at hspec
    have hxy : (x : ℝ²) ≠ (y : ℝ²) := fun h => (hT'_marks (x, y, z) hmem).1 (Subtype.ext h)
    rw [affine_param_unique hxy hspec hzt]
  have hb_val : ∀ {x y z : S} (hmem : (x, y, z) ∈ T') {t : ℝ},
      (z : ℝ²) = (1 - t) • (x : ℝ²) + t • (y : ℝ²) → (b y z : ℝ) = t := by
    intro x y z hmem t hzt
    have hex : ∃ x' : S, (x', y, z) ∈ T' := ⟨x, hmem⟩
    let t' : ℝ :=
      Classical.choose (hT'_param (Classical.choose hex, y, z) (Classical.choose_spec hex))
    have hb_def : (b y z : ℝ) = t' := by
      simp only [b, dif_pos hex, Units.val_mk0, t']
    rw [hb_def]
    have hx_eq : Classical.choose hex = x := hT'_disj.inj₀ (Classical.choose_spec hex) hmem
    have hspec : (z : ℝ²) = (1 - t') • (Classical.choose hex).1 + t' • (y : ℝ²) :=
      (Classical.choose_spec
        (hT'_param (Classical.choose hex, y, z) (Classical.choose_spec hex))).2.2
    rw [hx_eq] at hspec
    have hxy : (x : ℝ²) ≠ (y : ℝ²) := fun h => (hT'_marks (x, y, z) hmem).1 (Subtype.ext h)
    rw [affine_param_unique hxy hspec hzt]
  have hd_val : ∀ {x y z : S} (hmem : (x, y, z) ∈ T') {t : ℝ},
      (z : ℝ²) = (1 - t) • (x : ℝ²) + t • (y : ℝ²) → (d x y : ℝ) = t / (1 - t) := by
    intro x y z hmem t hzt
    have hex : ∃ z' : S, (x, y, z') ∈ T' := ⟨z, hmem⟩
    let t' : ℝ :=
      Classical.choose (hT'_param (x, y, Classical.choose hex) (Classical.choose_spec hex))
    have hd_def : (d x y : ℝ) = t' / (1 - t') := by
      simp only [d, dif_pos hex, Units.val_mk0, t']
    rw [hd_def]
    have hz_eq : Classical.choose hex = z := hT'_disj.inj₂ (Classical.choose_spec hex) hmem
    have hspec : (Classical.choose hex).1 = (1 - t') • (x : ℝ²) + t' • (y : ℝ²) :=
      (Classical.choose_spec
        (hT'_param (x, y, Classical.choose hex) (Classical.choose_spec hex))).2.2
    rw [hz_eq] at hspec
    have hxy : (x : ℝ²) ≠ (y : ℝ²) := fun h => (hT'_marks (x, y, z) hmem).1 (Subtype.ext h)
    rw [affine_param_unique hxy hspec hzt]
  let K : Finset ℝˣ :=
    (G ×ˢ G ×ˢ G ×ˢ G).image (fun q => q.1 * q.2.1 / (q.2.2.1 * q.2.2.2))
  have hK_card : K.card ≤ m ^ 4 := by
    calc
      K.card ≤ (G ×ˢ G ×ˢ G ×ˢ G).card := Finset.card_image_le
      _ = G.card ^ 4 := by
        simp only [Finset.card_product]
        ring
      _ ≤ m ^ 4 := Nat.pow_le_pow_left hG_card 4
  refine ⟨T', hT'_disj, hT'_dense, hT'_inj, hT'_marks, a, b, d, ?_, K, hK_card, ?_⟩
  · rintro ⟨x, y, z⟩ he
    obtain ⟨t, _, _, hzt⟩ := hT'_param (x, y, z) he
    have ha' := ha_val he hzt
    have hb' := hb_val he hzt
    have hd' := hd_val he hzt
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [ha', hb']
      ring
    · dsimp only
      rw [ha', hb']
      exact hzt.symm
    · apply Units.ext
      dsimp only
      rw [Units.val_div_eq_div_val, ha', hb', hd']
  · intro x y z ⟨w1, h1⟩ ⟨w2, h2⟩ ⟨w3, h3⟩
    obtain ⟨e1, he1U, he1_eq⟩ := Finset.mem_image.mp h1
    obtain ⟨e2, he2U, he2_eq⟩ := Finset.mem_image.mp h2
    obtain ⟨e3, he3U, he3_eq⟩ := Finset.mem_image.mp h3
    obtain ⟨t1, _, ht1_ne1, ht1⟩ := hT'_param (x, y, w1) h1
    obtain ⟨t2, _, _, ht2⟩ := hT'_param (x, w2, z) h2
    obtain ⟨t3, ht3_ne0, _, ht3⟩ := hT'_param (w3, y, z) h3
    have hx_e1 : (e1.1 : ℝ²) = (x : ℝ²) :=
      congrArg (fun q : S × S × S => (q.1 : ℝ²)) he1_eq
    have hy_e1 : (e1.2.1 : ℝ²) = (y : ℝ²) :=
      congrArg (fun q : S × S × S => (q.2.1 : ℝ²)) he1_eq
    have hw1_e1 : (e1.2.2 : ℝ²) = (w1 : ℝ²) :=
      congrArg (fun q : S × S × S => (q.2.2 : ℝ²)) he1_eq
    have hx_e2 : (e2.1 : ℝ²) = (x : ℝ²) :=
      congrArg (fun q : S × S × S => (q.1 : ℝ²)) he2_eq
    have hw2_e2 : (e2.2.1 : ℝ²) = (w2 : ℝ²) :=
      congrArg (fun q : S × S × S => (q.2.1 : ℝ²)) he2_eq
    have hz_e2 : (e2.2.2 : ℝ²) = (z : ℝ²) :=
      congrArg (fun q : S × S × S => (q.2.2 : ℝ²)) he2_eq
    have hw3_e3 : (e3.1 : ℝ²) = (w3 : ℝ²) :=
      congrArg (fun q : S × S × S => (q.1 : ℝ²)) he3_eq
    have hy_e3 : (e3.2.1 : ℝ²) = (y : ℝ²) :=
      congrArg (fun q : S × S × S => (q.2.1 : ℝ²)) he3_eq
    have hz_e3 : (e3.2.2 : ℝ²) = (z : ℝ²) :=
      congrArg (fun q : S × S × S => (q.2.2 : ℝ²)) he3_eq
    have he12_x : e2.1 = e1.1 := Subtype.ext (hx_e2.trans hx_e1.symm)
    have he13_y : e3.2.1 = e1.2.1 := Subtype.ext (hy_e3.trans hy_e1.symm)
    have he23_z : e3.2.2 = e2.2.2 := Subtype.ext (hz_e3.trans hz_e2.symm)
    have ht1' : (e1.2.2 : ℝ²) = (1 - t1) • (e1.1 : ℝ²) + t1 • (e1.2.1 : ℝ²) := by
      rw [hx_e1, hy_e1, hw1_e1]; exact ht1
    have ht2' : (e2.2.2 : ℝ²) = (1 - t2) • (e2.1 : ℝ²) + t2 • (e2.2.1 : ℝ²) := by
      rw [hx_e2, hw2_e2, hz_e2]; exact ht2
    have ht3' : (e3.2.2 : ℝ²) = (1 - t3) • (e3.1 : ℝ²) + t3 • (e3.2.1 : ℝ²) := by
      rw [hw3_e3, hy_e3, hz_e3]; exact ht3
    obtain ⟨v1, hv1G, v2, hv2G, hv1_eq, hv2_eq⟩ := hU_quant e1 he1U t1 ht1'
    obtain ⟨u1, hu1G, _, _, hu1_eq, _⟩ := hU_quant e2 he2U t2 ht2'
    obtain ⟨_, _, w2g, hw2gG, _, hw2g_eq⟩ := hU_quant e3 he3U t3 ht3'
    rw [he12_x] at hu1_eq
    rw [he13_y, he23_z] at hw2g_eq
    exact three_gauge_triangle_cancel ht1_ne1 ht3_ne0
      (ha_val h2 ht2) (hb_val h3 ht3) (hd_val h1 ht1)
      hu1G hv1G hv2G hw2gG hu1_eq hv1_eq hv2_eq hw2g_eq

end OMA.R_Erdos101_erdos_101_R2_H1_R4
