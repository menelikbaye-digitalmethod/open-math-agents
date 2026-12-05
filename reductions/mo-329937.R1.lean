import OMAStatements.S_mo_329937

/-!
# Linear intersection structures requiring at least n colors

Pass to a minimal noncolorable subfamily T. If its lines all meet, the
de Bruijn–Erdős equality case gives pair coverage and uniformity in the whole
family. This case is discussed in Aaron Meyerowitz's MathOverflow answer
and in kenja-b's earlier desk note. The proof uses Mathlib's Configuration.

For a family containing a disjoint pair, let G be the graph of disjoint lines.
If every degree is less than the size of its line, the incidence Gram matrix
is the sum of the all-ones matrix, the Laplacian of G, and a nonnegative
diagonal. Each vector in the incidence kernel is constant on every component,
vanishes at isolated lines, and has coordinate sum zero. Thus the nullity is
strictly smaller than the number of components containing an edge. Coloring
one disjoint pair together per such component saves enough colors.

Consequently some line L in T has at least |L| disjoint lines. Minimality
supplies at least n - 1 other lines meeting L. Ordered-pair counting and the
lines through each point of a shortest line give the two restrictions on r
in H1 and H2. H1 asks for uniformity of T. H2 asks for the pair coverage
needed to prevent an additional line of a different size.

Source: https://mathoverflow.net/questions/329937
-/

-- Credit: @UlteriorAI

namespace OMA.R_mo_329937_R1

open OMA.S_mo_329937 Finset Matrix

section Incidence

variable {n : ℕ} {T : Finset (Finset (Fin n))}
variable (B : Matrix (Fin n) ↥T ℝ) (hB : ∀ p i, B p i = if p ∈ i.val then 1 else 0)
variable (G : SimpleGraph ↥T) [DecidableRel G.Adj]
variable (hG : ∀ i j : ↥T, G.Adj i j ↔ i ≠ j ∧ Disjoint i.val j.val)

include hB in
private theorem gram_entry (i j : ↥T) :
    (Bᵀ * B) i j = ((i.val ∩ j.val).card : ℝ) := by
  classical
  have h (p : Fin n) :
      B p i * B p j = if p ∈ i.val ∩ j.val then 1 else 0 := by
    by_cases hi : p ∈ i.val <;> by_cases hj : p ∈ j.val <;> simp [hB, hi, hj]
  simp only [Matrix.mul_apply, transpose_apply, h, Finset.sum_boole]
  congr 2
  ext p
  simp

include hB hG in
/-- Split the incidence Gram matrix into the all-ones matrix, the Laplacian of
the disjointness graph, and the diagonal of the residual line sizes. -/
private theorem gram_eq (hlin : IsLinear T) :
    Bᵀ * B =
      Matrix.of (fun _ _ => (1 : ℝ)) + G.lapMatrix ℝ +
      diagonal (fun i : ↥T => (i.val.card : ℝ) - 1 - G.degree i) := by
  classical
  ext i j
  rw [gram_entry B hB]
  by_cases hij : i = j
  · subst j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  · have hle := hlin i i.2 j j.2 (fun he => hij (Subtype.ext he))
    by_cases hd : Disjoint i.val j.val
    · have ha : G.Adj i j := (hG i j).mpr ⟨hij, hd⟩
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        hij, ha, disjoint_iff_inter_eq_empty.mp hd]
    · have ha : ¬ G.Adj i j := fun h => hd ((hG i j).mp h).2
      have hpos := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
      have hcard : (i.val ∩ j.val).card = 1 := by omega
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        hij, ha, hcard]

include hB hG in
private theorem dependence
    (hlin : IsLinear T) (hsize : ∀ i : ↥T, 2 < i.val.card)
    (hdeg : ∀ i : ↥T, G.degree i < i.val.card)
    {x : ↥T → ℝ} (hx : B *ᵥ x = 0) :
    (∑ i, x i) = 0 ∧
    (∀ i j, G.Reachable i j → x i = x j) ∧
    (∀ i, G.degree i = 0 → x i = 0) := by
  classical
  let d (i : ↥T) : ℝ := (i.val.card : ℝ) - 1 - G.degree i
  have hd i : 0 ≤ d i := by
    have h : G.degree i + 1 ≤ i.val.card := hdeg i
    dsimp [d]
    have h' : (G.degree i : ℝ) + 1 ≤ i.val.card := by exact_mod_cast h
    linarith
  have hgram : x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = 0 := by
    rw [← mulVec_mulVec, hx, mulVec_zero, dotProduct_zero]
  have hones : x ⬝ᵥ ((Matrix.of fun (_ _ : ↥T) => (1 : ℝ)) *ᵥ x) = (∑ i, x i)^2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  have hdiag : x ⬝ᵥ (diagonal d *ᵥ x) = ∑ i, d i * (x i)^2 := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  have hlap : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hterms i : 0 ≤ d i * (x i)^2 := mul_nonneg (hd i) (sq_nonneg _)
  have hsum := Finset.sum_nonneg (s := univ) (fun i _ => hterms i)
  rw [gram_eq B hB G hG hlin, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hones] at hgram
  change (∑ i, x i)^2 + x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + x ⬝ᵥ (diagonal d *ᵥ x) = 0 at hgram
  rw [hdiag] at hgram
  refine ⟨by nlinarith [sq_nonneg (∑ i, x i)], ?_, ?_⟩
  · apply (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable x).mp
    rw [toLinearMap₂'_apply']
    nlinarith [sq_nonneg (∑ i, x i)]
  · intro i hi
    have hz : ∑ j, d j * (x j)^2 = 0 := by nlinarith [sq_nonneg (∑ i, x i)]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterms j)).mp hz i (mem_univ i)
    have hdpos : 0 < d i := by
      change 0 < (i.val.card : ℝ) - 1 - (G.degree i : ℝ)
      change G.degree i = 0 at hi
      simp only [hi, Nat.cast_zero, sub_zero]
      have h : (2 : ℝ) < i.val.card := by exact_mod_cast hsize i
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hdpos.ne')

end Incidence

/-- Use each selected pair of disjoint lines as a single color class. -/
private theorem color_pairs {n k : ℕ} {T : Finset (Finset (Fin n))}
    {C : Type*} [Fintype C] (a b : C → ↥T) (ha : Function.Injective a)
    (hb : Function.Injective b) (hsep : ∀ c d, b c ≠ a d)
    (hpair : ∀ c, Disjoint (a c).val (b c).val)
    (hk : 0 < k) (hcard : T.card - Fintype.card C ≤ k) : IsColorable T k := by
  classical
  let U : Finset ↥T := (univ.image a)ᶜ
  have hub (c : C) : b c ∈ U := by
    simpa [U, eq_comm] using hsep c
  let f (i : ↥T) : ↥U :=
    if h : ∃ c, a c = i then ⟨b h.choose, hub _⟩
    else ⟨i, by simpa [U] using h⟩
  have hproper (i j : ↥T) (hne : i ≠ j) (hd : ¬ Disjoint i.val j.val) : f i ≠ f j := by
    intro heq
    have hv := congrArg Subtype.val heq
    by_cases hi : ∃ c, a c = i <;> by_cases hj : ∃ c, a c = j
    · simp only [f, dif_pos hi, dif_pos hj] at hv
      exact hne (hi.choose_spec.symm.trans ((congrArg a (hb hv)).trans hj.choose_spec))
    · simp only [f, dif_pos hi, dif_neg hj] at hv
      exact hd (hi.choose_spec ▸ hv ▸ hpair hi.choose)
    · simp only [f, dif_neg hi, dif_pos hj] at hv
      exact hd (hj.choose_spec ▸ hv.symm ▸ (hpair hj.choose).symm)
    · simp only [f, dif_neg hi, dif_neg hj] at hv
      exact hne hv
  have hU : Fintype.card ↥U ≤ k := by
    rw [Fintype.card_coe, show U = (univ.image a)ᶜ from rfl, Finset.card_compl,
      Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_coe]
    exact hcard
  let emb := (Fintype.equivFin ↥U).toEmbedding.trans (Fin.castLEEmb hU)
  refine ⟨fun L => if h : L ∈ T then emb (f ⟨L,h⟩) else ⟨0,hk⟩, ?_⟩
  intro L hL K hK hne hinter heq
  simp only [dif_pos hL, dif_pos hK, EmbeddingLike.apply_eq_iff_eq] at heq
  exact hproper ⟨L,hL⟩ ⟨K,hK⟩ (fun h => hne (congrArg Subtype.val h))
    (Finset.not_disjoint_iff_nonempty_inter.mpr hinter) heq

/-- If each line is disjoint from fewer lines than its size and a disjoint
pair exists, the family admits a coloring with at most n - 1 colors. -/
private theorem color_of_few_disjoint {n : ℕ} (hn : 1 < n) {T : Finset (Finset (Fin n))}
    (hlin : IsLinear T) (hsize : ∀ i : ↥T, 2 < i.val.card)
    (G : SimpleGraph ↥T) [DecidableRel G.Adj]
    (hG : ∀ i j : ↥T, G.Adj i j ↔ i ≠ j ∧ Disjoint i.val j.val)
    (hdeg : ∀ i : ↥T, G.degree i < i.val.card)
    (hedge : ∃ i j, G.Adj i j) : IsColorable T (n - 1) := by
  classical
  let B : Matrix (Fin n) ↥T ℝ := fun p i => if p ∈ i.val then 1 else 0
  have hB (p i) : B p i = if p ∈ i.val then 1 else 0 := rfl
  let active (c : G.ConnectedComponent) := ∃ i j, G.connectedComponentMk i = c ∧ G.Adj i j
  let C := {c : G.ConnectedComponent // active c}
  let _ : Fintype C := Fintype.ofFinite C
  choose a b ha hab using (fun c : C => c.property)
  have hb (c : C) : G.connectedComponentMk (b c) = c.val :=
    (SimpleGraph.ConnectedComponent.sound (hab c).reachable).symm.trans (ha c)
  have hainj : Function.Injective a := fun c d h => Subtype.ext
    ((ha c).symm.trans ((congrArg G.connectedComponentMk h).trans (ha d)))
  have hbinj : Function.Injective b := fun c d h => Subtype.ext
    ((hb c).symm.trans ((congrArg G.connectedComponentMk h).trans (hb d)))
  have hsep (c d : C) (he : b c = a d) : False := by
    have hcd : c = d := Subtype.ext ((hb c).symm.trans ((congrArg G.connectedComponentMk he).trans (ha d)))
    subst d
    exact (hab c).ne he.symm
  obtain ⟨i₀,j₀,h₀⟩ := hedge
  let c₀ : C := ⟨G.connectedComponentMk i₀, i₀, j₀, rfl, h₀⟩
  let M := B.mulVecLin
  let E : LinearMap.ker M →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun x c => x.val (a c)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have value (x : LinearMap.ker M) (i : ↥T) : x.val i = 0 ∨ ∃ c : C, x.val i = E x c := by
    have hdep := dependence B hB G hG hlin hsize hdeg (x := x.val) x.property
    by_cases hc : active (G.connectedComponentMk i)
    · let c : C := ⟨_, hc⟩
      exact Or.inr ⟨c, hdep.2.1 _ _ (SimpleGraph.ConnectedComponent.exact (ha c).symm)⟩
    · apply Or.inl
      apply hdep.2.2
      by_contra! hpos
      obtain ⟨j,hj⟩ := (G.degree_pos_iff_exists_adj i).mp (Nat.pos_of_ne_zero hpos)
      exact hc ⟨i, j, rfl, hj⟩
  have hE : Function.Injective E := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    funext i
    change x.val i = 0
    rcases value x i with h | ⟨c,h⟩
    · exact h
    · simpa only [hx, Pi.zero_apply] using h
  have hns : ¬ Function.Surjective E := by
    intro hs
    obtain ⟨x,hx⟩ := hs (fun _ => (1 : ℝ))
    have hnneg i : 0 ≤ x.val i := by
      rcases value x i with h | ⟨c,h⟩
      · rw [h]
      · rw [h, hx]; norm_num
    have hone : x.val (a c₀) = 1 := congrFun hx c₀
    have hpos : 0 < ∑ i, x.val i :=
      Finset.sum_pos' (fun i _ => hnneg i) ⟨a c₀, mem_univ _, by linarith⟩
    exact hpos.ne' (dependence B hB G hG hlin hsize hdeg (x := x.val) x.property).1
  have hdim : Module.finrank ℝ (LinearMap.ker M) < Module.finrank ℝ (C → ℝ) := by
    apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hE)
    intro he
    exact hns ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hE)
  have hnull := M.finrank_range_add_finrank_ker
  have hrank := Submodule.finrank_le (LinearMap.range M)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at hdim hrank hnull
  exact color_pairs a b hainj hbinj hsep (fun c => ((hG _ _).mp (hab c)).2) (by omega) (by omega)

private theorem color_of_card_le {n k : ℕ} (T : Finset (Finset (Fin n)))
    (hk : 0 < k) (h : T.card ≤ k) : IsColorable T k := by
  classical
  let e := (Fintype.equivFin ↥T).toEmbedding.trans (Fin.castLEEmb (by simpa using h : Fintype.card ↥T ≤ k))
  refine ⟨fun L => if hL : L ∈ T then e ⟨L,hL⟩ else ⟨0,hk⟩, ?_⟩
  intro L hL K hK hne _ he
  simp only [dif_pos hL, dif_pos hK, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at he
  exact hne he

/-- An intersecting subfamily of at least n lines covers every pair of points
and exhausts the ambient family. Its lines have a common size. -/
private theorem clique_rigidity {n : ℕ} (hn : 1 < n) {S T : Finset (Finset (Fin n))}
    (hTS : T ⊆ S) (hlin : IsLinear S) (hsize : ∀ L ∈ S, 2 < L.card)
    (hcount : n ≤ T.card)
    (hcl : ∀ i j : ↥T, i ≠ j → (i.val ∩ j.val).Nonempty) :
    ∀ L ∈ S, ∀ K ∈ S, L.card = K.card := by
  classical
  let _ : Membership (Fin n) ↥T := ⟨fun i p => p ∈ i.val⟩
  have uniquePt {L K : Finset (Fin n)} (hl : L ∈ S) (hk : K ∈ S)
      {p q : Fin n} (hp : p ∈ L) (hq : q ∈ L) (hp' : p ∈ K) (hq' : q ∈ K) :
      p = q ∨ L = K := by
    by_cases h : L = K
    · exact Or.inr h
    · exact Or.inl (Finset.card_le_one_iff.mp (hlin L hl K hk h)
        (mem_inter.mpr ⟨hp,hp'⟩) (mem_inter.mpr ⟨hq,hq'⟩))
  have hmin (i : ↥T) : 2 < i.val.card := hsize _ (hTS i.2)
  let _ : Configuration.HasPoints (Fin n) ↥T :=
    { exists_point := by
        intro i
        obtain ⟨L,hL,hne⟩ := T.exists_mem_ne (by omega) i.val
        have hsmall := hlin L (hTS hL) i.val (hTS i.2) hne
        obtain ⟨p,hp,hp'⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show (L ∩ i.val).card < L.card by have := hsize L (hTS hL); omega)
        exact ⟨p, fun h => hp' (mem_inter.mpr ⟨hp,h⟩)⟩
      exists_line := by
        intro p
        by_contra! hall
        choose f hf hfne using fun i : ↥T => i.val.exists_mem_ne (by have := hmin i; omega) p
        have hinj : Function.Injective f := by
          intro i j he
          apply Subtype.ext
          exact (uniquePt (hTS i.2) (hTS j.2) (hall i) (hf i) (hall j) (he ▸ hf j)).resolve_left
            (hfne i).symm
        have hlt := Fintype.card_lt_of_injective_of_notMem f hinj (b := p)
          (by rintro ⟨i,h⟩; exact hfne i h)
        simp only [Fintype.card_coe, Fintype.card_fin] at hlt
        omega
      eq_or_eq := by
        intro p q i j hp hq hp' hq'
        exact (uniquePt (hTS i.2) (hTS j.2) hp hq hp' hq').imp_right Subtype.ext
      mkPoint := fun {i j} h => (hcl i j h).choose
      mkPoint_ax := fun {i j} h => mem_inter.mp (hcl i j h).choose_spec }
  have hcard : Fintype.card (Fin n) = Fintype.card ↥T := by
    apply le_antisymm (by simpa using hcount)
    exact Configuration.HasPoints.card_le (Fin n) ↥T
  let _ : Configuration.HasLines (Fin n) ↥T := Configuration.HasPoints.hasLines hcard
  have all_in (L : Finset (Fin n)) (hL : L ∈ S) : L ∈ T := by
    obtain ⟨p,q,hp,hq,hne⟩ := Finset.one_lt_card_iff.mp (by have := hsize L hL; omega : 1 < L.card)
    let i : ↥T := Configuration.HasLines.mkLine (L := ↥T) hne
    have hi : p ∈ i.val ∧ q ∈ i.val := Configuration.HasLines.mkLine_ax (L := ↥T) hne
    have he := (uniquePt hL (hTS i.2) hp hq hi.1 hi.2).resolve_left hne
    exact he ▸ i.2
  intro L hL K hK
  let i : ↥T := ⟨L, all_in L hL⟩
  let j : ↥T := ⟨K, all_in K hK⟩
  have hthree : 2 < T.card := by
    have hbound : L.card ≤ n := by simpa using L.card_le_univ
    have := hsize L hL
    omega
  have hpaircard : ({L,K} : Finset _).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
  obtain ⟨D,hD,hDout⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hpaircard hthree)
  have hdL : D ≠ L := fun h => hDout (h ▸ by simp)
  have hdK : D ≠ K := fun h => hDout (h ▸ by simp)
  have hcover : (D ∩ (L ∪ K)).card ≤ 2 := by
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans
      (by have := hlin D (hTS hD) L hL hdL; have := hlin D (hTS hD) K hK hdK; omega)
  obtain ⟨p,hp,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (D ∩ (L ∪ K)).card < D.card by have := hsize D (hTS hD); omega)
  have hpL : p ∉ i := fun h => hout (mem_inter.mpr ⟨hp,mem_union_left _ h⟩)
  have hpK : p ∉ j := fun h => hout (mem_inter.mpr ⟨hp,mem_union_right _ h⟩)
  have he := (Configuration.HasPoints.lineCount_eq_pointCount hcard hpL).symm.trans
    (Configuration.HasPoints.lineCount_eq_pointCount hcard hpK)
  change Nat.card ↥L = Nat.card ↥K at he
  simpa using he

/-- In a minimal family requiring at least n colors, putting back a deleted
line must encounter every one of the n - 1 colors. -/
private theorem neighbors_of_critical {n : ℕ} {T : Finset (Finset (Fin n))}
    (hbad : ¬ IsColorable T (n - 1)) {L : Finset (Fin n)}
    (hdel : IsColorable (T.erase L) (n - 1)) :
    n - 1 ≤ ((T.erase L).filter fun K => (L ∩ K).Nonempty).card := by
  classical
  obtain ⟨c,hc⟩ := hdel
  let N := (T.erase L).filter fun K => (L ∩ K).Nonempty
  by_contra! hlt
  have hfew : (N.image c).card < (univ : Finset (Fin (n - 1))).card := by
    simpa using (lt_of_le_of_lt (Finset.card_image_le : (N.image c).card ≤ N.card) hlt)
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hfew
  have hfree {K} (hK : K ∈ T) (hk : K ≠ L) (hdis : (L ∩ K).Nonempty) : v ≠ c K := by
    intro he
    exact hv (he ▸ Finset.mem_image_of_mem c (mem_filter.mpr ⟨mem_erase.mpr ⟨hk,hK⟩,hdis⟩))
  apply hbad
  refine ⟨fun K => if K = L then v else c K, ?_⟩
  intro A hA K hK hne hit
  by_cases ha : A = L
  · subst A
    simpa [hne.symm] using hfree hK hne.symm hit
  by_cases hk : K = L
  · subst K
    simpa [ha] using (hfree hA ha (by simpa [inter_comm] using hit)).symm
  · simpa [ha,hk] using hc A (mem_erase.mpr ⟨ha,hA⟩) K (mem_erase.mpr ⟨hk,hK⟩) hne hit

private theorem large_core {n : ℕ} (hn : 1 < n) {T : Finset (Finset (Fin n))}
    (hlin : IsLinear T) (hsize : ∀ L ∈ T, 2 < L.card)
    (hbad : ¬ IsColorable T (n - 1))
    (hdel : ∀ L ∈ T, IsColorable (T.erase L) (n - 1))
    (hpair : ∃ i j : ↥T, i ≠ j ∧ Disjoint i.val j.val) :
    ∃ L ∈ T, L.card ≤ (T.filter (Disjoint L)).card ∧ n + L.card ≤ T.card := by
  classical
  let G := SimpleGraph.fromRel (fun i j : ↥T => Disjoint i.val j.val)
  have hG (i j : ↥T) : G.Adj i j ↔ i ≠ j ∧ Disjoint i.val j.val := by
    change (i ≠ j ∧ (Disjoint i.val j.val ∨ Disjoint j.val i.val)) ↔ _
    exact and_congr_right (fun _ => ⟨fun h => h.elim id (fun he => he.symm), Or.inl⟩)
  have hex : ∃ i : ↥T, i.val.card ≤ G.degree i := by
    by_contra! hfew
    obtain ⟨i,j,hij⟩ := hpair
    exact hbad (color_of_few_disjoint hn hlin (fun L => hsize _ L.2) G hG hfew
      ⟨i,j,(hG i j).mpr hij⟩)
  obtain ⟨i,hi⟩ := hex
  let L := i.val
  have hL : L ∈ T := i.2
  let D := T.filter (Disjoint L)
  let N := (T.erase L).filter fun K => (L ∩ K).Nonempty
  have hd : L.card ≤ D.card := by
    apply hi.trans
    rw [← G.card_neighborFinset_eq_degree]
    let f (j : ↥(G.neighborFinset i)) : ↥D :=
      ⟨j.val.val, mem_filter.mpr ⟨j.val.2, ((hG i j.val).mp ((G.mem_neighborFinset i j.val).mp j.2)).2⟩⟩
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥D => z.val) h)))
  have hN : n - 1 ≤ N.card := neighbors_of_critical hbad (hdel L hL)
  have hD : D ⊆ T.erase L := by
    intro K hK
    obtain ⟨hKT,hLK⟩ := mem_filter.mp hK
    refine mem_erase.mpr ⟨?_,hKT⟩
    rintro rfl
    have he : L = ∅ := disjoint_self.mp hLK
    have hlarge := hsize L hKT
    simp [he] at hlarge
  have hDN : Disjoint D N := by
    apply Finset.disjoint_left.mpr
    intro K hd' hN'
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp hN').2) (mem_filter.mp hd').2
  have htotal : D.card + N.card ≤ (T.erase L).card := by
    rw [← Finset.card_union_of_disjoint hDN]
    exact Finset.card_le_card (Finset.union_subset hD (Finset.filter_subset _ _))
  rw [Finset.card_erase_of_mem hL] at htotal
  exact ⟨L,hL,hd,by omega⟩

private theorem pair_budget {n : ℕ} {S : Finset (Finset (Fin n))} (hlin : IsLinear S) :
    (∑ L ∈ S, L.card * (L.card - 1)) ≤ n * (n - 1) := by
  classical
  have hdis : (S : Set (Finset (Fin n))).PairwiseDisjoint Finset.offDiag := by
    intro L hL K hK hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨hp,hq,hpq⟩ := mem_offDiag.mp hv
    obtain ⟨hp',hq',_⟩ := mem_offDiag.mp hw
    exact hpq (Finset.card_le_one_iff.mp (hlin L hL K hK hne)
      (mem_inter.mpr ⟨hp,hp'⟩) (mem_inter.mpr ⟨hq,hq'⟩))
  have hsub : S.biUnion Finset.offDiag ⊆ (univ : Finset (Fin n)).offDiag := by
    apply Finset.biUnion_subset.mpr
    intro L _
    exact Finset.offDiag_mono (Finset.subset_univ L)
  simpa only [Finset.card_biUnion hdis, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, Nat.mul_sub_one] using Finset.card_le_card hsub

/-- When the smallest line size r satisfies n ≤ r², a core with at least
n + r lines spends the entire ordered-pair budget. All its lines have size r,
and an ambient linear family with line sizes at least three cannot extend it. -/
private theorem packing_rigidity {n r : ℕ} (hn : 1 < n) (hr : 2 < r)
    {S T : Finset (Finset (Fin n))} (hTS : T ⊆ S) (hlin : IsLinear S)
    (hsize : ∀ L ∈ S, 2 < L.card) (hmin : ∀ L ∈ T, r ≤ L.card)
    (hsq : n ≤ r^2) (hcard : n + r ≤ T.card) : ∀ L ∈ S, L.card = r := by
  classical
  let w (L : Finset (Fin n)) := L.card * (L.card - 1)
  have hbound : n * (n - 1) ≤ (n + r) * (r * (r - 1)) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    simp only [Nat.succ_sub_one]
    nlinarith [Nat.mul_le_mul_right (a + b + 1) hsq]
  have hmono L (hL : L ∈ T) : r * (r - 1) ≤ w L :=
    Nat.mul_le_mul (hmin L hL) (Nat.sub_le_sub_right (hmin L hL) 1)
  have hsums : n * (n - 1) ≤ ∑ L ∈ T, w L := calc
    _ ≤ (n + r) * (r * (r - 1)) := hbound
    _ ≤ T.card * (r * (r - 1)) := Nat.mul_le_mul_right _ hcard
    _ = ∑ _L ∈ T, r * (r - 1) := by simp
    _ ≤ _ := Finset.sum_le_sum hmono
  have htotal : (∑ L ∈ S, w L) ≤ n * (n - 1) := pair_budget hlin
  have hST : S ⊆ T := by
    intro L hL
    by_contra h
    have hpos : 0 < w L := by
      have := hsize L hL
      exact Nat.mul_pos (by omega) (by omega)
    have hlt := Finset.sum_lt_sum_of_subset hTS hL h hpos (fun i _ _ => Nat.zero_le (w i))
    omega
  have heq : (∑ _L ∈ T, r * (r - 1)) = ∑ L ∈ T, w L := by
    apply le_antisymm (Finset.sum_le_sum hmono)
    calc
      ∑ L ∈ T, w L ≤ ∑ L ∈ S, w L := Finset.sum_le_sum_of_subset hTS
      _ ≤ n * (n - 1) := htotal
      _ ≤ (n + r) * (r * (r - 1)) := hbound
      _ ≤ T.card * (r * (r - 1)) := Nat.mul_le_mul_right _ hcard
      _ = _ := by simp
  intro L hL
  have hl := hST hL
  have hw := (Finset.sum_eq_sum_iff_of_le hmono).mp heq L hl
  by_contra hne
  have hlt : r < L.card := lt_of_le_of_ne (hmin L hl) (Ne.symm hne)
  have hstrict : r * (r - 1) < L.card * (L.card - 1) := calc
    _ < L.card * (r - 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hlt.le 1)
  exact hstrict.ne hw

/-- The lines meeting A at a fixed point use disjoint sets of at least r - 1
points outside A. Sum the resulting integer bound over the points of A. -/
private theorem pencil_bound {n r : ℕ} {T : Finset (Finset (Fin n))}
    (hr : 2 < r) (hlin : IsLinear T) (hmin : ∀ L ∈ T, r ≤ L.card)
    {A : Finset (Fin n)} (hA : A ∈ T)
    (hbad : ¬ IsColorable T (n - 1)) (hdel : IsColorable (T.erase A) (n - 1)) :
    n - 1 ≤ A.card * ((n - A.card) / (r - 1)) := by
  classical
  let P (p : Fin n) := (T.erase A).filter fun K => p ∈ K
  have common {K L : Finset (Fin n)} (hK : K ∈ T) (hL : L ∈ T) (hne : K ≠ L)
      {p q : Fin n} (hpK : p ∈ K) (hpL : p ∈ L) (hqK : q ∈ K) (hqL : q ∈ L) : p = q :=
    Finset.card_le_one_iff.mp (hlin K hK L hL hne)
      (mem_inter.mpr ⟨hpK,hpL⟩) (mem_inter.mpr ⟨hqK,hqL⟩)
  have hper (p : Fin n) (hp : p ∈ A) : (P p).card ≤ (n - A.card) / (r - 1) := by
    have spec {K} (h : K ∈ P p) : K ≠ A ∧ K ∈ T ∧ p ∈ K := by
      obtain ⟨hK,hpK⟩ := mem_filter.mp h
      exact ⟨(mem_erase.mp hK).1, (mem_erase.mp hK).2, hpK⟩
    have hdis : (P p : Set (Finset (Fin n))).PairwiseDisjoint (fun K => K.erase p) := by
      intro K hK L hL hne
      apply Finset.disjoint_left.mpr
      intro q hqK hqL
      exact (mem_erase.mp hqK).1 (common (spec hK).2.1 (spec hL).2.1 hne
        (mem_erase.mp hqK).2 (mem_erase.mp hqL).2 (spec hK).2.2 (spec hL).2.2)
    have hsub : (P p).biUnion (fun K => K.erase p) ⊆ Aᶜ := by
      intro q hq
      obtain ⟨K,hK,hqK⟩ := mem_biUnion.mp hq
      exact mem_compl.mpr (fun hqA => (mem_erase.mp hqK).1 (common (spec hK).2.1 hA (spec hK).1
        (mem_erase.mp hqK).2 hqA (spec hK).2.2 hp))
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      (P p).card * (r - 1) = ∑ _K ∈ P p, (r - 1) := by simp
      _ ≤ ∑ K ∈ P p, (K.erase p).card := by
        apply Finset.sum_le_sum
        intro K hK
        rw [Finset.card_erase_of_mem (spec hK).2.2]
        exact Nat.sub_le_sub_right (hmin K (spec hK).2.1) 1
      _ = ((P p).biUnion (fun K => K.erase p)).card := (Finset.card_biUnion hdis).symm
      _ ≤ Aᶜ.card := Finset.card_le_card hsub
      _ = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hcover : ((T.erase A).filter fun K => (A ∩ K).Nonempty) ⊆ A.biUnion P := by
    intro K hK
    obtain ⟨hKT,p,hp⟩ := mem_filter.mp hK
    exact mem_biUnion.mpr ⟨p,(mem_inter.mp hp).1,mem_filter.mpr ⟨hKT,(mem_inter.mp hp).2⟩⟩
  calc
    n - 1 ≤ _ := neighbors_of_critical hbad hdel
    _ ≤ (A.biUnion P).card := Finset.card_le_card hcover
    _ ≤ ∑ p ∈ A, (P p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ A, ((n - A.card) / (r - 1)) := Finset.sum_le_sum hper
    _ = _ := by simp

/-- Uniformity of a minimal noncolorable family in the remaining range. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (T : Finset (Finset (Fin n))), 1 < n → 2 < r →
    IsLinear T → (∃ A ∈ T, A.card = r) → (∀ K ∈ T, r ≤ K.card) →
    r^2 < n → n - 1 ≤ r * ((n - r) / (r - 1)) →
    (∃ L ∈ T, L.card ≤ (T.filter (Disjoint L)).card ∧ n + L.card ≤ T.card) →
    (∀ K ∈ T, IsColorable (T.erase K) (n - 1)) → ¬ IsColorable T (n - 1) →
    ∀ K ∈ T, K.card = r

/-- In a uniform minimal noncolorable family, every four points if r = 3,
or every three points if r > 3, contain a pair covered by a line. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (T : Finset (Finset (Fin n))), 1 < n → 2 < r →
    IsLinear T → (∀ K ∈ T, K.card = r) →
    r^2 < n → n - 1 ≤ r * ((n - r) / (r - 1)) →
    n + r ≤ T.card → (∃ L ∈ T, r ≤ (T.filter (Disjoint L)).card) →
    (∀ K ∈ T, IsColorable (T.erase K) (n - 1)) → ¬ IsColorable T (n - 1) →
    ∀ W : Finset (Fin n), W.card = (if r = 3 then 4 else 3) →
      ∃ K ∈ T, 2 ≤ (W ∩ K).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_329937.main := by
  classical
  intro h1 h2 n hn S hlin hbad hsize
  let candidates := S.powerset.filter fun T => ¬ IsColorable T (n - 1)
  have hex : candidates.Nonempty := ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (by rfl),hbad⟩⟩
  obtain ⟨T,hT,hsmall⟩ := candidates.exists_min_image Finset.card hex
  have hTS := mem_powerset.mp (mem_filter.mp hT).1
  have hTbad : ¬ IsColorable T (n - 1) := (mem_filter.mp hT).2
  have hTlin : IsLinear T := fun L hL K hK => hlin L (hTS hL) K (hTS hK)
  have hTsize L (hL : L ∈ T) := hsize L (hTS hL)
  have hdel (L) (hL : L ∈ T) : IsColorable (T.erase L) (n - 1) := by
    by_contra h
    have hmem : T.erase L ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr ((Finset.erase_subset L T).trans hTS), h⟩
    exact (T.card_erase_lt_of_mem hL).not_ge (hsmall _ hmem)
  have hcount : n ≤ T.card := by
    by_contra! h
    exact hTbad (color_of_card_le T (by omega) (by omega))
  by_cases hpair : ∃ i j : ↥T, i ≠ j ∧ Disjoint i.val j.val
  · obtain hw := large_core hn hTlin hTsize hTbad hdel hpair
    obtain ⟨L,hL,hd,hb⟩ := hw
    obtain ⟨A,hA,hmin⟩ := T.exists_min_image Finset.card (Finset.card_pos.mp (by omega))
    let r := A.card
    have hr : 2 < r := hTsize A hA
    have hmin' : ∀ K ∈ T, r ≤ K.card := hmin
    by_cases hs : r^2 < n
    · have hp := pencil_bound hr hTlin hmin' hA hTbad (hdel A hA)
      have hu := h1 n r T hn hr hTlin ⟨A,hA,rfl⟩ hmin' hs hp ⟨L,hL,hd,hb⟩ hdel hTbad
      have hcover := h2 n r T hn hr hTlin hu hs hp (hu L hL ▸ hb)
        ⟨L,hL,hu L hL ▸ hd⟩ hdel hTbad
      have all_sizes (B : Finset (Fin n)) (hB : B ∈ S) : B.card = r := by
        by_contra hne
        have hBT : B ∉ T := fun h => hne (hu B h)
        have hle : (if r = 3 then 4 else 3) ≤ B.card := by
          have := hsize B hB
          split <;> omega
        obtain ⟨W,hWB,hW⟩ := Finset.exists_subset_card_eq hle
        obtain ⟨K,hK,hlarge⟩ := hcover W hW
        have hlow := hlin B hB K (hTS hK) (fun he => hBT (he ▸ hK))
        have hmono : (W ∩ K).card ≤ (B ∩ K).card := Finset.card_le_card
          (Finset.inter_subset_inter hWB (by rfl))
        omega
      exact fun B hB C hC => (all_sizes B hB).trans (all_sizes C hC).symm
    · have sizes := packing_rigidity hn hr hTS hlin hsize hmin' (Nat.le_of_not_gt hs)
          (by have := hmin' L hL; omega)
      exact fun B hB C hC => (sizes B hB).trans (sizes C hC).symm
  · apply clique_rigidity hn hTS hlin hsize hcount
    intro i j hne
    exact Finset.not_disjoint_iff_nonempty_inter.mp (fun hd => hpair ⟨i,j,hne,hd⟩)

end OMA.R_mo_329937_R1
