import OMAStatements.S_mo_221066
import Mathlib.Data.Fin.Embedding
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_221066

open scoped Classical

private theorem edges_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    edges (relabel p G) = (edges G).map p.toEmbedding.sym2Map := by
  have toEdgeSet (H : Graph n) : (edges H : Set (Sym2 (Fin n))) = H.edgeSet := by
    simp only [edges, SimpleGraph.coe_edgeFinset]
  apply Finset.coe_injective
  calc
    (edges (relabel p G) : Set (Sym2 (Fin n))) = (relabel p G).edgeSet := toEdgeSet _
    _ = p.toEmbedding.sym2Map '' G.edgeSet := SimpleGraph.edgeSet_map p.toEmbedding G
    _ = _ := by rw [Finset.coe_map, toEdgeSet]

private theorem card_edges_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (G : Graph n) :
    (edges (relabel p G)).card = (edges G).card := by
  rw [edges_relabel, Finset.card_map]

private theorem overlap_le_best {n : ℕ} (G H : Graph n) (p q : Equiv.Perm (Fin n)) :
    overlap (relabel p G) (relabel q H) ≤ bestOverlap G H := by
  let scores := fun pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    overlap (relabel pair.1 G) (relabel pair.2 H)
  let permutations : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := Finset.univ
  have hm : (p, q) ∈ permutations := Finset.mem_univ _
  have hle : scores (p, q) ≤ permutations.sup scores :=
    Finset.le_sup (s := permutations) (f := scores) hm
  exact hle

private theorem edit_le {n : ℕ} (G H : Graph n) (p q : Equiv.Perm (Fin n)) :
    editDistance G H ≤ edgeDifference (relabel p G) (relabel q H) :=
  Finset.inf'_le _ (Finset.mem_univ (p, q))

private theorem edgeDifference_spec {n : ℕ} (G H : Graph n) :
    edgeDifference G H + 2 * overlap G H = (edges G).card + (edges H).card := by
  unfold edgeDifference overlap
  rw [Finset.card_union_of_disjoint]
  · have hG := Finset.card_sdiff_add_card_inter (edges G) (edges H)
    have hH := Finset.card_sdiff_add_card_inter (edges H) (edges G)
    rw [Finset.inter_comm (edges H) (edges G)] at hH
    omega
  · exact Finset.disjoint_left.mpr fun _ he hf =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1

private theorem editDistance_spec {n : ℕ} (G H : Graph n) :
    editDistance G H + 2 * bestOverlap G H = (edges G).card + (edges H).card := by
  let differences := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    edgeDifference (relabel p.1 G) (relabel p.2 H)
  let overlaps := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    overlap (relabel p.1 G) (relabel p.2 H)
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty differences
  obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty overlaps
  change editDistance G H = differences p at hp
  change bestOverlap G H = overlaps q at hq
  have h p : differences p + 2 * overlaps p = (edges G).card + (edges H).card := by
    rw [← card_edges_relabel p.1 G, ← card_edges_relabel p.2 H]
    exact edgeDifference_spec _ _
  have hmin : editDistance G H ≤ differences q := edit_le G H q.1 q.2
  have hmax : overlaps p ≤ bestOverlap G H := overlap_le_best G H p.1 p.2
  have hp' := h p
  have hq' := h q
  omega

private theorem matrix_ge_edit {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (G H : Graph n) : editDistance G H ≤ matrixDistance C G H := by
  obtain ⟨p, hp⟩ := hC.1 G
  obtain ⟨q, hq⟩ := hC.1 H
  simpa only [matrixDistance, hp, hq] using edit_le G H p q

private theorem gap_eq {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (G H : Graph n) :
    (matrixDistance C G H : ℝ) - (editDistance G H : ℝ) =
      2 * ((bestOverlap G H : ℝ) - (overlap (C G) (C H) : ℝ)) := by
  have h₁ := edgeDifference_spec (C G) (C H)
  have h₂ := editDistance_spec G H
  obtain ⟨p, hp⟩ := hC.1 G
  obtain ⟨q, hq⟩ := hC.1 H
  rw [show (edges (C G)).card = (edges G).card by rw [hp, card_edges_relabel],
      show (edges (C H)).card = (edges H).card by rw [hq, card_edges_relabel]] at h₁
  change matrixDistance C G H + _ = _ at h₁
  exact_mod_cast (show (matrixDistance C G H : ℤ) - (editDistance G H : ℤ) =
      2 * ((bestOverlap G H : ℤ) - (overlap (C G) (C H) : ℤ)) by omega)

private theorem canonical_subset_of_gap_zero {n : ℕ} {C : Graph n → Graph n}
    (hC : IsCanonical C) {G H : Graph n}
    (hzero : matrixDistance C G H = editDistance G H)
    (p q : Equiv.Perm (Fin n)) (hsub : edges (relabel p G) ⊆ edges (relabel q H)) :
    edges (C G) ⊆ edges (C H) := by
  have hbest := overlap_le_best G H p q
  unfold overlap at hbest
  rw [Finset.inter_eq_left.mpr hsub, card_edges_relabel] at hbest
  have heq : overlap (C G) (C H) = bestOverlap G H := by
    have hg := gap_eq hC G H
    rw [hzero, sub_self] at hg
    exact_mod_cast (show (overlap (C G) (C H) : ℝ) = bestOverlap G H by linarith)
  have hcard : (edges (C G)).card = (edges G).card := by
    obtain ⟨r, hr⟩ := hC.1 G
    rw [hr, card_edges_relabel]
  rw [← heq, ← hcard] at hbest
  have hi := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hbest
  exact Finset.inter_eq_left.mp hi

private def oneEdge : Finset (Sym2 (Fin 4)) := {s(0, 1)}
private def star : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3)}
private def triangle : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(1, 2)}
private def matching : Finset (Sym2 (Fin 4)) := {s(0, 3), s(1, 2)}
private def paw : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2)}

private def push {V W : Type*} [DecidableEq W]
    (f : V → W) (E : Finset (Sym2 V)) : Finset (Sym2 W) :=
  E.image (Sym2.map f)

private theorem push_comp {V W U : Type*} [DecidableEq W] [DecidableEq U]
    (g : W → U) (f : V → W) (E : Finset (Sym2 V)) :
    push g (push f E) = push (g ∘ f) E := by
  simp [push, Finset.image_image, Sym2.map_comp]

private theorem push_subset {V W : Type*} [DecidableEq W] (f : V → W)
    {E F : Finset (Sym2 V)} (h : E ⊆ F) : push f E ⊆ push f F :=
  Finset.image_subset_image h

private theorem push_of_leftInverse {V W : Type*} [DecidableEq V] [DecidableEq W]
    {g : W → V} {f : V → W} (hf : Function.LeftInverse g f) (E : Finset (Sym2 V)) :
    push g (push f E) = E := by
  rw [push_comp, show g ∘ f = id from funext hf]
  simp [push, Sym2.map_id]

private theorem pull_injective {n : ℕ} {i j : Fin 4 ↪ Fin n} {r : Fin n → Fin 4}
    (hr : Function.LeftInverse r i) {E : Finset (Sym2 (Fin 4))}
    (hcover : ∀ v : Fin 4, ∃ e ∈ E, v ∈ e)
    (hsub : push j E ⊆ push i paw) : Function.Injective (r ∘ j) := by
  have hj : ∀ v, i (r (j v)) = j v := by
    intro v
    obtain ⟨e, he, hv⟩ := hcover v
    have hmem : Sym2.map j e ∈ push j E := Finset.mem_image.mpr ⟨e, he, rfl⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hsub hmem)
    have hv' : j v ∈ Sym2.map i a := ha.symm ▸ Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hv'
    rw [← hw, hr w]
  intro v w h
  apply j.injective
  rw [← hj v, ← hj w]
  exact congrArg i h

-- In a paw the star, the triangle, and the two-edge matching each have a
-- unique edge set. Their three edge sets have empty intersection.
set_option maxRecDepth 4096 in
private theorem star_in_paw :
    ∀ f : Fin 4 → Fin 4, (∀ a b, f a = f b → a = b) →
      push f star ⊆ paw → push f star = star := by
  decide

set_option maxRecDepth 4096 in
private theorem triangle_in_paw :
    ∀ f : Fin 4 → Fin 4, push f triangle ⊆ paw → push f triangle = triangle := by
  decide

set_option maxRecDepth 4096 in
private theorem matching_in_paw :
    ∀ f : Fin 4 → Fin 4, (∀ a b, f a = f b → a = b) →
      push f matching ⊆ paw → push f matching = matching := by
  decide

private theorem no_common_edge_in_paw {n : ℕ} (i j k l : Fin 4 ↪ Fin n)
    (hs : push j star ⊆ push i paw) (ht : push k triangle ⊆ push i paw)
    (hm : push l matching ⊆ push i paw) :
    ¬ ∃ e, e ∈ push j star ∧ e ∈ push k triangle ∧ e ∈ push l matching := by
  obtain ⟨r, hr⟩ := Function.injective_iff_hasLeftInverse.mp i.injective
  have pull {E : Finset (Sym2 (Fin 4))} {a : Fin 4 ↪ Fin n}
      (h : push a E ⊆ push i paw) : push (r ∘ a) E ⊆ paw := by
    simpa only [push_comp, push_of_leftInverse hr] using push_subset r h
  have hs' := star_in_paw (r ∘ j) (pull_injective hr (by decide) hs) (pull hs)
  have ht' := triangle_in_paw (r ∘ k) (pull ht)
  have hm' := matching_in_paw (r ∘ l) (pull_injective hr (by decide) hm) (pull hm)
  rintro ⟨e, hes, het, hem⟩
  have project {E : Finset (Sym2 (Fin 4))} {a : Fin 4 ↪ Fin n}
      (he : e ∈ push a E) : Sym2.map r e ∈ push (r ∘ a) E := by
    rw [← push_comp]
    exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  have hnone : ∀ a, a ∈ star → a ∈ triangle → a ∉ matching := by decide
  exact hnone _ (hs' ▸ project hes) (ht' ▸ project het) (hm' ▸ project hem)

private def pattern {n : ℕ} (i : Fin 4 ↪ Fin n) (E : Finset (Sym2 (Fin 4))) : Graph n :=
  SimpleGraph.fromEdgeSet (↑(push i E))

private theorem edges_pattern {n : ℕ} (i : Fin 4 ↪ Fin n) (E : Finset (Sym2 (Fin 4)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : edges (pattern i E) = push i E := by
  apply Finset.coe_injective
  rw [edges, SimpleGraph.coe_edgeFinset, pattern, SimpleGraph.edgeSet_fromEdgeSet]
  apply sdiff_eq_left.mpr
  apply Set.disjoint_left.mpr
  intro e hmem hdiag
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
  exact hE a ha ((Sym2.isDiag_map i.injective).mp hdiag)

private theorem edges_relabel_pattern {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin 4 ↪ Fin n)
    (E : Finset (Sym2 (Fin 4))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    edges (relabel p (pattern i E)) = push (i.trans p.toEmbedding) E := by
  rw [edges_relabel, edges_pattern i E hE, Finset.map_eq_image]
  exact push_comp _ _ _

set_option maxHeartbeats 800000 in
private theorem positive_pair {n : ℕ} (hn : 4 ≤ n) {C : Graph n → Graph n}
    (hC : IsCanonical C) : ∃ G H, editDistance G H < matrixDistance C G H := by
  by_contra! h
  let i := Fin.castLEEmb hn
  let A := pattern i oneEdge
  let S := pattern i star
  let T := pattern i triangle
  let M := pattern i matching
  let P := pattern i paw
  have sub {G H : Graph n} (p q : Equiv.Perm (Fin n))
      (hle : edges (relabel p G) ⊆ edges (relabel q H)) : edges (C G) ⊆ edges (C H) :=
    canonical_subset_of_gap_zero hC ((h G H).antisymm (matrix_ge_edit hC G H)) p q hle
  have keep {E F : Finset (Sym2 (Fin 4))}
      (hE : ∀ e ∈ E, ¬ e.IsDiag) (hF : ∀ e ∈ F, ¬ e.IsDiag) (hef : E ⊆ F) :
      edges (C (pattern i E)) ⊆ edges (C (pattern i F)) := by
    apply sub (Equiv.refl _) (Equiv.refl _)
    rw [edges_relabel_pattern _ _ _ hE, edges_relabel_pattern _ _ _ hF]
    exact push_subset _ hef
  have has : edges (C A) ⊆ edges (C S) := keep (by decide) (by decide) (by decide)
  have hat : edges (C A) ⊆ edges (C T) := keep (by decide) (by decide) (by decide)
  have hsp : edges (C S) ⊆ edges (C P) := keep (by decide) (by decide) (by decide)
  have htp : edges (C T) ⊆ edges (C P) := keep (by decide) (by decide) (by decide)
  have hmp : edges (C M) ⊆ edges (C P) := keep (by decide) (by decide) (by decide)
  have ham : edges (C A) ⊆ edges (C M) := by
    let swap := Equiv.swap (i 1) (i 3)
    apply sub swap (Equiv.refl _)
    change edges (relabel swap (pattern i oneEdge)) ⊆ edges (relabel (Equiv.refl _) (pattern i matching))
    rw [edges_relabel_pattern _ _ _ (by decide), edges_relabel_pattern _ _ _ (by decide)]
    have h01 : i 0 ≠ i 1 := fun he => (by decide : (0 : Fin 4) ≠ 1) (i.injective he)
    have h03 : i 0 ≠ i 3 := fun he => (by decide : (0 : Fin 4) ≠ 3) (i.injective he)
    change push (swap ∘ i) oneEdge ⊆ push i matching
    simp only [push, oneEdge, Finset.image_singleton, Finset.singleton_subset_iff,
      Sym2.map_mk, Function.comp_apply]
    rw [show swap (i 0) = i 0 from Equiv.swap_apply_of_ne_of_ne h01 h03,
      show swap (i 1) = i 3 from Equiv.swap_apply_left _ _]
    exact Finset.mem_image.mpr ⟨s(0, 3), by simp [matching], rfl⟩
  obtain ⟨a, ha⟩ := hC.1 A
  obtain ⟨s, hs⟩ := hC.1 S
  obtain ⟨t, ht⟩ := hC.1 T
  obtain ⟨m, hm⟩ := hC.1 M
  obtain ⟨p, hp⟩ := hC.1 P
  have ha' : edges (C A) = push (i.trans a.toEmbedding) oneEdge := by
    rw [ha]
    exact edges_relabel_pattern a i oneEdge (by decide)
  have hs' : edges (C S) = push (i.trans s.toEmbedding) star := by
    rw [hs]
    exact edges_relabel_pattern s i star (by decide)
  have ht' : edges (C T) = push (i.trans t.toEmbedding) triangle := by
    rw [ht]
    exact edges_relabel_pattern t i triangle (by decide)
  have hm' : edges (C M) = push (i.trans m.toEmbedding) matching := by
    rw [hm]
    exact edges_relabel_pattern m i matching (by decide)
  have hp' : edges (C P) = push (i.trans p.toEmbedding) paw := by
    rw [hp]
    exact edges_relabel_pattern p i paw (by decide)
  rw [hs', hp'] at hsp
  rw [ht', hp'] at htp
  rw [hm', hp'] at hmp
  apply no_common_edge_in_paw _ _ _ _ hsp htp hmp
  have he : Sym2.map (i.trans a.toEmbedding) s(0, 1) ∈ edges (C A) := by
    rw [ha']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩
  exact ⟨_, hs' ▸ has he, ht' ▸ hat he, hm' ▸ ham he⟩

private theorem iidLaw_apply {n : ℕ} (law : PMF (Graph n)) (G H : Graph n) :
    iidLaw law (G, H) = law G * law H := by
  rw [iidLaw, PMF.bind_apply, tsum_eq_single G]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single H]
    · simp
    · intro J hJ
      simp [Ne.symm hJ]
  · intro J hJ
    simp [PMF.map_apply, Ne.symm hJ]

private theorem nonneg_term {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (law : PMF (Graph n × Graph n)) (pair : Graph n × Graph n) :
    0 ≤ (law pair).toReal *
      ((matrixDistance C pair.1 pair.2 : ℝ) - (editDistance pair.1 pair.2 : ℝ)) := by
  refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_)
  exact_mod_cast matrix_ge_edit hC pair.1 pair.2

private theorem expectedGap_pure {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    (G : Graph n) : expectedGap C (iidLaw (PMF.pure G)) = 0 := by
  have hmat : matrixDistance C G G = 0 := by simp [matrixDistance, edgeDifference]
  have hedit : editDistance G G = 0 := by
    have h := matrix_ge_edit hC G G
    omega
  unfold expectedGap
  apply Finset.sum_eq_zero
  rintro ⟨H, J⟩ _
  rw [iidLaw_apply]
  by_cases hH : H = G
  · subst H
    by_cases hJ : J = G
    · subst J
      simp [hmat, hedit]
    · simp [PMF.pure_apply_of_ne _ _ hJ]
  · simp [PMF.pure_apply_of_ne _ _ hH]

open scoped ENNReal in
private theorem expectedGap_positive {n : ℕ} {C : Graph n → Graph n} (hC : IsCanonical C)
    {G H : Graph n} (hgap : editDistance G H < matrixDistance C G H) :
    ∃ law : PMF (Graph n), 0 < expectedGap C (iidLaw law) := by
  let support : Finset (Graph n) := {G, H}
  have hg : G ∈ support := by simp [support]
  have hh : H ∈ support := by simp [support]
  have hsupport : support.Nonempty := ⟨G, hg⟩
  let law := PMF.uniformOfFinset support hsupport
  refine ⟨law, ?_⟩
  have hpos {J : Graph n} (hj : J ∈ support) : 0 < (law J).toReal := by
    apply ENNReal.toReal_pos (ha_top := law.apply_ne_top J)
    have hweight : law J = (support.card : ℝ≥0∞)⁻¹ :=
      PMF.uniformOfFinset_apply_of_mem hsupport hj
    rw [hweight]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  unfold expectedGap
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun pair _ => nonneg_term hC _ pair)
    (Finset.mem_univ (G, H)))
  rw [iidLaw_apply, ENNReal.toReal_mul]
  apply mul_pos (mul_pos (hpos hg) (hpos hh))
  exact sub_pos.mpr (by exact_mod_cast hgap)

end OMA.S_mo_221066

open OMA.S_mo_221066 in
theorem OMA.solution : type_of% @OMA.S_mo_221066.main := by
  intro n C hC
  constructor
  · intro law
    constructor
    · exact Finset.sum_nonneg fun pair _ => nonneg_term hC law pair
    · unfold expectedGap
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pair _
      rw [gap_eq hC]
      ring
  · intro hn
    obtain ⟨G, H, hgap⟩ := positive_pair hn hC
    obtain ⟨law, hlaw⟩ := expectedGap_positive hC hgap
    exact ⟨PMF.pure G, law, expectedGap_pure hC G, hlaw⟩
