import OMAStatements.S_mo_332985

/-!
# Matching number and pairwise intersections in a coloring obstruction

A failed restriction of Pálvölgyi's problem contains an inclusion-minimal
subfamily of large traces with no polychromatic three-coloring. H1 asks for a
uniform bound on its matching number above a minimum edge size. H2 asks for
a bound on the intersection of distinct edges at fixed matching number, again
above a minimum edge size.

Let d bound the size of a matching, let s bound the intersection size of distinct
edges, and put N = (s + 1)d. The unconditional coloring lemma below gives the
edge threshold Ns + 3 + ∑_{j=0}^4 binom(3N,j).

Choose s + 1 successive maximal matchings and reserve three private vertices in
each selected edge. Outside the selected family, any edge missing all the
unreserved vertices meets the reserve more than s times. Its trace there
identifies it uniquely. Add one point from each such edge to the unreserved
vertices to get a transversal that leaves at least three points in every edge.
The hereditary hypothesis supplies the two remaining colors.

The question is due to Dömötör Pálvölgyi at https://mathoverflow.net/questions/332985.
The bound of four on VC dimension is the case k = 2, d = 3 of his Lemma 5
at https://arxiv.org/abs/2309.04603. The trace count uses Mathlib's
formalization of Pajor's form of the Sauer–Shelah lemma.
-/

namespace OMA.R_mo_332985_R1

open OMA.S_mo_332985

/-- A uniform bound on the number of pairwise disjoint edges in edge-minimal
    obstructions above some minimum edge size. -/
def H1 : Prop :=
  ∃ d r : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    HasPolychromatic 2 3 F → (∀ f ∈ F, r ≤ f.card) →
    Minimal (fun G : Finset (Finset V) =>
      ¬ ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i) F →
    ∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d

/-- For each fixed matching bound, a uniform bound on the intersection of two
    distinct edges in edge-minimal obstructions above some minimum edge size. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ s r : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    HasPolychromatic 2 3 F → (∀ f ∈ F, r ≤ f.card) →
    Minimal (fun G : Finset (Finset V) =>
      ¬ ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i) F →
    (∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d) →
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s

variable {V : Type} [DecidableEq V]

private theorem maximal_matching (G : Finset (Finset V)) :
    ∃ M ⊆ G, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) ∧
      ∀ f ∈ G, f ∉ M → ∃ a ∈ M, (a ∩ f).Nonempty := by
  classical
  let candidates := G.powerset.filter (fun M =>
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)
  have hempty : (∅ : Finset (Finset V)) ∈ candidates := by simp [candidates]
  obtain ⟨M, hM, hmax⟩ := candidates.exists_max_image Finset.card ⟨_, hempty⟩
  obtain ⟨hsub, hpair⟩ := Finset.mem_filter.mp hM
  have hMG := Finset.mem_powerset.mp hsub
  refine ⟨M, hMG, hpair, ?_⟩
  intro f hf hfM
  by_contra! hnone
  have hd (a) (ha : a ∈ M) : Disjoint a f :=
    Finset.disjoint_iff_inter_eq_empty.mpr (hnone a ha)
  have hins : insert f M ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hf hMG), ?_⟩
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with haf | ham <;>
      rcases Finset.mem_insert.mp hb with hbf | hbm
    · exact (hne (haf.trans hbf.symm)).elim
    · exact haf ▸ (hd b hbm).symm
    · exact hbf ▸ hd a ham
    · exact hpair a ham b hbm hne
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem hfM] at hle
  omega

/-- Successive maximal matchings force every unselected edge to meet at least
    one new edge in each round. -/
private theorem matching_rounds {F : Finset (Finset V)} {d : ℕ}
    (hpack : ∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d)
    (k : ℕ) : ∃ A ⊆ F, A.card ≤ k * d ∧
      ∀ f ∈ F, f ∉ A → k ≤ (A.filter (fun a => (a ∩ f).Nonempty)).card := by
  classical
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨A, hAF, hsize, hround⟩ := ih
    obtain ⟨M, hM, hpair, hmax⟩ := maximal_matching (F \ A)
    have hMF : M ⊆ F := hM.trans Finset.sdiff_subset
    have hdis (a) (ha : a ∈ M) : a ∉ A := (Finset.mem_sdiff.mp (hM ha)).2
    refine ⟨A ∪ M, Finset.union_subset hAF hMF, ?_, ?_⟩
    · have hp := hpack M hMF hpair
      have hu := Finset.card_union_le A M
      rw [Nat.succ_mul]
      omega
    · intro f hf hfAM
      have hfA : f ∉ A := fun hfA => hfAM (Finset.mem_union_left _ hfA)
      have hfM : f ∉ M := fun hfM => hfAM (Finset.mem_union_right _ hfM)
      obtain ⟨a, ha, haf⟩ := hmax f (Finset.mem_sdiff.mpr ⟨hf, hfA⟩) hfM
      let old := A.filter (fun b => (b ∩ f).Nonempty)
      have hao : a ∉ old := fun hm => hdis a ha (Finset.mem_filter.mp hm).1
      have hin : insert a old ⊆ (A ∪ M).filter (fun b => (b ∩ f).Nonempty) := by
        apply Finset.insert_subset
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ha, haf⟩
        · exact Finset.filter_subset_filter _ Finset.subset_union_left
      have hle := Finset.card_le_card hin
      rw [Finset.card_insert_of_notMem hao] at hle
      have hprev : k ≤ old.card := hround f hf hfA
      omega

private theorem inter_union_bound {F A : Finset (Finset V)} {s : ℕ}
    (hAF : A ⊆ F) (hcap : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s)
    {f : Finset V} (hf : f ∈ F) (hfa : f ∉ A) :
    (f ∩ A.biUnion id).card ≤ A.card * s := by
  rw [Finset.inter_biUnion]
  apply Finset.card_biUnion_le_card_mul
  intro a ha
  exact hcap f hf a (hAF ha) (fun h => hfa (h ▸ ha))

/-- Keep three private vertices of each selected edge for the last two colors. -/
private theorem private_triples {F A : Finset (Finset V)} {s N : ℕ}
    (hAF : A ⊆ F) (hsize : A.card ≤ N)
    (hcap : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s)
    (hbig : ∀ f ∈ F, N * s + 3 ≤ f.card) :
    ∃ W : Finset V → Finset V, ∀ a ∈ A,
      W a ⊆ a ∧ (W a).card = 3 ∧ ∀ b ∈ A, a ≠ b → Disjoint (W a) b := by
  classical
  have triple (a) (ha : a ∈ A) :
      ∃ w : Finset V, w ⊆ a ∧ w.card = 3 ∧ ∀ b ∈ A, a ≠ b → Disjoint w b := by
    let U := (A.erase a).biUnion id
    have hov : (a ∩ U).card ≤ N * s :=
      (inter_union_bound ((Finset.erase_subset _ _).trans hAF)
        hcap (hAF ha) (Finset.notMem_erase _ _)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.erase_subset _ _)).trans hsize))
    have htotal := Finset.card_sdiff_add_card_inter a U
    have hlarge := hbig a (hAF ha)
    obtain ⟨w, hw, hcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (a \ U).card)
    refine ⟨w, hw.trans Finset.sdiff_subset, hcard, ?_⟩
    intro b hb hab
    apply Finset.disjoint_left.mpr
    intro v hvw hvb
    exact (Finset.mem_sdiff.mp (hw hvw)).2 (Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩, hvb⟩)
  let W (a : Finset V) := if ha : a ∈ A then (triple a ha).choose else ∅
  exact ⟨W, fun a ha => by simpa [W, ha] using (triple a ha).choose_spec⟩

/-- If an edge misses the unreserved parts of the selected edges, its contacts
    with distinct selected edges are distinct reserved vertices. -/
private theorem count_contacts {A : Finset (Finset V)} {W : Finset V → Finset V}
    (hw : ∀ a ∈ A, W a ⊆ a ∧ (W a).card = 3 ∧
      ∀ b ∈ A, a ≠ b → Disjoint (W a) b)
    {f : Finset V} (hmiss : Disjoint f (A.biUnion id \ A.biUnion W)) :
    (A.filter (fun a => (a ∩ f).Nonempty)).card ≤ (f ∩ A.biUnion W).card := by
  classical
  let C := A.filter (fun a => (a ∩ f).Nonempty)
  have pick (a) (ha : a ∈ C) : ∃ v, v ∈ W a ∧ v ∈ f := by
    obtain ⟨haA, v, hv⟩ := Finset.mem_filter.mp ha
    obtain ⟨hva, hvf⟩ := Finset.mem_inter.mp hv
    have hvU : v ∈ A.biUnion id := Finset.mem_biUnion.mpr ⟨a, haA, hva⟩
    have hvP : v ∈ A.biUnion W := by
      by_contra hn
      exact (Finset.disjoint_left.mp hmiss) hvf (Finset.mem_sdiff.mpr ⟨hvU, hn⟩)
    obtain ⟨b, hbA, hvb⟩ := Finset.mem_biUnion.mp hvP
    have hba : b = a := by
      by_contra hne
      exact Finset.disjoint_left.mp ((hw b hbA).2.2 a haA hne) hvb hva
    exact ⟨v, hba ▸ hvb, hvf⟩
  let p (a : ↥C) := (pick a.1 a.2).choose
  have hp (a : ↥C) := (pick a.1 a.2).choose_spec
  let visit (a : ↥C) : ↥(f ∩ A.biUnion W) :=
    ⟨p a, Finset.mem_inter.mpr ⟨(hp a).2, Finset.mem_biUnion.mpr
      ⟨a.1, (Finset.mem_filter.mp a.2).1, (hp a).1⟩⟩⟩
  apply Finset.card_le_card_of_injective (f := visit)
  intro a b hab
  apply Subtype.ext
  by_contra hn
  have hpab : p a = p b := congrArg Subtype.val hab
  have ha := (Finset.mem_filter.mp a.2).1
  have hb := (Finset.mem_filter.mp b.2).1
  have hin : p a ∈ (b : Finset V) := by rw [hpab]; exact (hw b hb).1 (hp b).1
  exact Finset.disjoint_left.mp ((hw a ha).2.2 b hb hn) (hp a).1 hin

/-- Pálvölgyi's VC-dimension bound for the hereditary threshold three. A shattered
    set realizes each of its two color classes as a trace. -/
private theorem shattered_card_le_four {F : Finset (Finset V)}
    (h : HasPolychromatic 2 3 F) {S : Finset V} (hs : F.Shatters S) : S.card ≤ 4 := by
  obtain ⟨c, hc⟩ := h S
  have small (Q : Finset V) (hQS : Q ⊆ S) (i : Fin 2)
      (hmiss : ∀ v ∈ Q, c v ≠ i) : Q.card ≤ 2 := by
    by_contra! hlarge
    obtain ⟨f, hf, heq⟩ := hs hQS
    have htrace : f ∩ S = Q := (Finset.inter_comm _ _).trans heq
    obtain ⟨v, hv, hcv⟩ := hc f hf (htrace ▸ hlarge) i
    exact hmiss v (htrace ▸ hv) hcv
  let A := S.filter (fun v => c v = 0)
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hA := small A hAS 1 (fun v hv => by rw [(Finset.mem_filter.mp hv).2]; decide)
  have hD := small (S \ A) Finset.sdiff_subset 0 (fun v hv hzero => by
    obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
    exact hvA (Finset.mem_filter.mpr ⟨hvS, hzero⟩))
  have htotal := Finset.card_sdiff_add_card_eq_card hAS
  omega

/-- Each exceptional edge is identified by its trace on P. The hereditary
    hypothesis bounds the number of these traces by a polynomial in the size of P. -/
private theorem exceptional_count {F G : Finset (Finset V)} {P : Finset V} {s : ℕ}
    (h : HasPolychromatic 2 3 F) (hGF : G ⊆ F) (hlarge : ∀ f ∈ G, s < (f ∩ P).card)
    (hcap : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s) :
    G.card ≤ ∑ j ∈ Finset.range 5, P.card.choose j := by
  classical
  let D := G.image (fun f => f ∩ P)
  have hinj : Set.InjOn (fun f => f ∩ P) (G : Set (Finset V)) := by
    intro a ha b hb heq
    by_contra hn
    change a ∩ P = b ∩ P at heq
    have hsub : a ∩ P ⊆ a ∩ b := Finset.subset_inter
      Finset.inter_subset_left (by rw [heq]; exact Finset.inter_subset_left)
    exact (hlarge a ha).not_ge ((Finset.card_le_card hsub).trans
      (hcap a (hGF ha) b (hGF hb) hn))
  have hD : HasPolychromatic 2 3 D := by
    intro S
    obtain ⟨c, hc⟩ := h (P ∩ S)
    refine ⟨c, ?_⟩
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    simpa only [Finset.inter_assoc] using hc g (hGF hg)
  have hsh : D.shatterer ⊆ (Finset.range 5).biUnion (fun j => P.powersetCard j) := by
    intro S hS
    have hs := Finset.mem_shatterer.mp hS
    have hfour := shattered_card_le_four hD hs
    obtain ⟨u, hu, hSu⟩ := hs.exists_superset
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hSu.trans Finset.inter_subset_right, rfl⟩⟩
  calc
    G.card = D.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.shatterer.card := D.card_le_card_shatterer
    _ ≤ _ := (Finset.card_le_card hsh).trans (by
      simpa only [Finset.card_powersetCard] using
        (Finset.card_biUnion_le (s := Finset.range 5) (t := fun j => P.powersetCard j)))

/-- One point outside U for each exceptional edge suffices. -/
private theorem choose_representatives (G : Finset (Finset V)) (U : Finset V)
    (hout : ∀ f ∈ G, (f \ U).Nonempty) :
    ∃ R : Finset V, R.card ≤ G.card ∧ Disjoint R U ∧ ∀ f ∈ G, (f ∩ R).Nonempty := by
  classical
  let p (f : ↥G) := (hout f.1 f.2).choose
  have hp (f : ↥G) : p f ∈ f.1 \ U := (hout f.1 f.2).choose_spec
  let R := Finset.univ.image p
  refine ⟨R, ?_, Finset.disjoint_left.mpr ?_, ?_⟩
  · simpa [R] using (Finset.card_image_le (s := (Finset.univ : Finset ↥G)) (f := p))
  · intro v hv
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_sdiff.mp (hp f)).2
  · intro f hf
    let g : ↥G := ⟨f, hf⟩
    exact ⟨p g, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hp g)).1,
      Finset.mem_image_of_mem p (Finset.mem_univ g)⟩⟩

private theorem color_from_transversal [Fintype V] {F : Finset (Finset V)}
    (h : HasPolychromatic 2 3 F) (T : Finset V)
    (hhit : ∀ f ∈ F, (f ∩ T).Nonempty) (hleft : ∀ f ∈ F, 3 ≤ (f \ T).card) :
    ∃ c : V → Fin 3, ∀ f ∈ F, ∀ i, ∃ v ∈ f, c v = i := by
  obtain ⟨c, hc⟩ := h (Finset.univ \ T)
  let d : V → Fin 3 := fun v => if v ∈ T then 2 else (c v).castSucc
  refine ⟨d, ?_⟩
  intro f hf i
  by_cases hi : i.val < 2
  · let j : Fin 2 := ⟨i.val, hi⟩
    have heq : f ∩ (Finset.univ \ T) = f \ T := by ext v; simp
    obtain ⟨v, hv, hcv⟩ := hc f hf (heq ▸ hleft f hf) j
    obtain ⟨hvf, hvt⟩ := Finset.mem_sdiff.mp (heq ▸ hv)
    exact ⟨v, hvf, by simp [d, hvt, hcv, j]⟩
  · obtain ⟨v, hv⟩ := hhit f hf
    obtain ⟨hvf, hvt⟩ := Finset.mem_inter.mp hv
    have hi' : i = 2 := Fin.ext (by have := i.isLt; change i.val = 2; omega)
    exact ⟨v, hvf, by simp [d, hvt, hi']⟩

/-- For matching number at most d and pairwise intersections at most s, large enough
    edges can be colored. The bound is uniform in the vertex count and the maximum edge size. -/
theorem color_of_bounded_matching_and_intersections [Fintype V]
    {F : Finset (Finset V)} {d s : ℕ} (h : HasPolychromatic 2 3 F)
    (hpack : ∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d)
    (hcap : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s)
    (hbig : let N := (s + 1) * d
      ∀ f ∈ F, N * s + (∑ j ∈ Finset.range 5, (N * 3).choose j) + 3 ≤ f.card) :
    ∃ c : V → Fin 3, ∀ f ∈ F, ∀ i, ∃ v ∈ f, c v = i := by
  classical
  let N := (s + 1) * d
  let Q := ∑ j ∈ Finset.range 5, (N * 3).choose j
  change ∀ f ∈ F, N * s + Q + 3 ≤ f.card at hbig
  obtain ⟨A, hAF, hsize, hround⟩ := matching_rounds hpack (s + 1)
  change A.card ≤ N at hsize
  obtain ⟨W, hw⟩ := private_triples hAF hsize hcap (fun f hf =>
    (Nat.add_le_add_right (Nat.le_add_right (N * s) Q) 3).trans (hbig f hf))
  let U := A.biUnion id
  let P := A.biUnion W
  have hP : P.card ≤ N * 3 := (A.card_biUnion_le_card_mul W 3
    (fun a ha => (hw a ha).2.1.le)).trans (Nat.mul_le_mul_right _ hsize)
  have hPQ : P.card ≤ Q := hP.trans (by
    calc N * 3 = (N * 3).choose 1 := (Nat.choose_one_right _).symm
         _ ≤ Q := Finset.single_le_sum (f := fun j => (N * 3).choose j)
           (fun _ _ => Nat.zero_le _) (by decide : 1 ∈ Finset.range 5))
  have hU (f) (hf : f ∈ F) (hn : f ∉ A) : (f ∩ U).card ≤ N * s :=
    (inter_union_bound hAF hcap hf hn).trans (Nat.mul_le_mul_right _ hsize)
  let G := (F \ A).filter (fun f => s < (f ∩ P).card)
  have hmem (f) (hf : f ∈ G) := Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1
  have hG : G.card ≤ Q :=
    (exceptional_count h (fun f hf => (hmem f hf).1)
      (fun _ hf => (Finset.mem_filter.mp hf).2) hcap).trans
        (Finset.sum_le_sum (fun j _ => Nat.choose_le_choose j hP))
  obtain ⟨R, hRcard, hRU, hRhit⟩ := choose_representatives G U (fun f hf => by
    have hu := hU f (hmem f hf).1 (hmem f hf).2
    have htotal := Finset.card_sdiff_add_card_inter f U
    have hlen := hbig f (hmem f hf).1
    apply Finset.card_pos.mp
    omega)
  let T := (U \ P) ∪ R
  apply color_from_transversal h T
  · intro f hf
    by_cases hh : (f ∩ (U \ P)).Nonempty
    · exact hh.mono (Finset.inter_subset_inter_left Finset.subset_union_left)
    have hdis := (Finset.disjoint_iff_inter_eq_empty).mpr (Finset.not_nonempty_iff_eq_empty.mp hh)
    have hn : f ∉ A := by
      intro ha
      have hsub : f ⊆ P := by
        intro v hv
        by_contra hvP
        exact Finset.disjoint_left.mp hdis hv (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨f, ha, hv⟩, hvP⟩)
      have hle := Finset.card_le_card hsub
      have hlen := hbig f hf
      omega
    have hmany := (hround f hf hn).trans (count_contacts hw hdis)
    have hg : f ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hf, hn⟩, hmany⟩
    exact (hRhit f hg).mono (Finset.inter_subset_inter_left Finset.subset_union_right)
  · intro f hf
    by_cases ha : f ∈ A
    · have hsub : W f ⊆ f \ T := by
        intro v hv
        have hvf := (hw f ha).1 hv
        have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨f, ha, hvf⟩
        have hvP : v ∈ P := Finset.mem_biUnion.mpr ⟨f, ha, hv⟩
        refine Finset.mem_sdiff.mpr ⟨hvf, ?_⟩
        intro hT
        rcases Finset.mem_union.mp hT with hup | hr
        · exact (Finset.mem_sdiff.mp hup).2 hvP
        · exact Finset.disjoint_left.mp hRU hr hvU
      exact (hw f ha).2.1 ▸ Finset.card_le_card hsub
    · have hsub : f ∩ T ⊆ (f ∩ U) ∪ R := by
        intro v hv
        obtain ⟨hvf, hvt⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_union.mp hvt with hup | hr
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvf, (Finset.mem_sdiff.mp hup).1⟩)
        · exact Finset.mem_union_right _ hr
      have hinter := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hu := hU f hf ha
      have hlen := hbig f hf
      have htotal := Finset.card_sdiff_add_card_inter f T
      omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_332985.main := by
  classical
  rintro ⟨d, r₁, h₁⟩ h₂
  obtain ⟨s, r₂, h₂⟩ := h₂ d
  let N := (s + 1) * d
  let C := max r₁ (max r₂ (N * s + (∑ j ∈ Finset.range 5, (N * 3).choose j) + 3))
  refine ⟨C, ?_⟩
  intro V _ _ E h X
  let L := (E.image (fun e => e ∩ X)).filter (fun f => C ≤ f.card)
  let colored (G : Finset (Finset V)) := ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i
  suffices hc : colored L by
    obtain ⟨c, hc⟩ := hc
    refine ⟨c, ?_⟩
    intro e he hcard
    exact hc (e ∩ X) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he, hcard⟩)
  by_contra hbad
  let candidates := L.powerset.filter (fun G => ¬ colored G)
  have hl : L ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hbad⟩
  obtain ⟨F, hF, hleast⟩ := candidates.exists_min_image Finset.card ⟨L, hl⟩
  obtain ⟨hFL, hbadF⟩ := Finset.mem_filter.mp hF
  have hsub := Finset.mem_powerset.mp hFL
  have hcrit : Minimal (fun G => ¬ colored G) F := by
    refine ⟨hbadF, ?_⟩
    intro G hg hGF
    have hle := hleast G (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hGF hsub), hg⟩)
    exact (Finset.eq_of_subset_of_card_le hGF hle).ge
  have hhered : HasPolychromatic 2 3 F := by
    intro Y
    obtain ⟨c, hc⟩ := h (X ∩ Y)
    refine ⟨c, ?_⟩
    intro f hf
    obtain ⟨him, _⟩ := Finset.mem_filter.mp (hsub hf)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp him
    simpa only [Finset.inter_assoc] using hc e he
  have hlen (f) (hf : f ∈ F) : C ≤ f.card := (Finset.mem_filter.mp (hsub hf)).2
  have hpack := h₁ V F hhered (fun f hf => (le_max_left _ _).trans (hlen f hf)) hcrit
  have hcap := h₂ V F hhered (fun f hf =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hlen f hf)) hcrit hpack
  exact hbadF (color_of_bounded_matching_and_intersections hhered hpack hcap (fun f hf =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hlen f hf)))

end OMA.R_mo_332985_R1
