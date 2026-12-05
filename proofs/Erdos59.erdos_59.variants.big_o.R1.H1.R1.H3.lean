import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1
import Mathlib

/-!
Balanced supersaturation, following Theorem 13 of Ferber, McKinley and Samotij.
Sample a fixed number of vertices, delete one edge from each surviving saturated set,
and apply the extremal bound to lower-bound the size of a maximal family with codegree caps.
-/

namespace Erdos59Balanced

open Finset SimpleGraph
open scoped BigOperators Topology
open Filter

private def vertices {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) : Finset V :=
  S.biUnion Sym2.toFinset

private lemma mem_vertices {V : Type*} [DecidableEq V] {S : Finset (Sym2 V)} {a : V} :
    a ∈ vertices S ↔ ∃ e ∈ S, a ∈ e := by
  simp [vertices]

private lemma vertices_mono {V : Type*} [DecidableEq V] {S T : Finset (Sym2 V)}
    (h : S ⊆ T) : vertices S ⊆ vertices T := by
  intro a ha
  obtain ⟨e, he, hae⟩ := mem_vertices.mp ha
  exact mem_vertices.mpr ⟨e, h he, hae⟩

private lemma vertices_singleton_card {V : Type*} [DecidableEq V] {e : Sym2 V}
    (h : ¬ e.IsDiag) : (vertices {e}).card = 2 := by
  simpa [vertices] using Sym2.card_toFinset_of_not_isDiag e h

private lemma vertices_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (S : Finset (Sym2 V)) :
    vertices (S.image (Sym2.map f)) = (vertices S).image f := by
  ext b
  simp only [mem_vertices, mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hb⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hb
    exact ⟨a, ⟨e, he, ha⟩, rfl⟩
  · rintro ⟨a, ⟨e, he, ha⟩, rfl⟩
    exact ⟨Sym2.map f e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨a, ha, rfl⟩⟩

private def IsCopy {k n : ℕ} (H : SimpleGraph (Fin k)) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ φ : Fin k → Fin n, Function.Injective φ ∧
    ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(φ a, φ b)

private lemma copy_subset_preimage {k n : ℕ} {H : SimpleGraph (Fin k)}
    {E S : Finset (Sym2 (Fin n))} (hE : IsCopy H E) (hS : S ⊆ E) :
    ∃ F : Finset (Sym2 (Fin k)), (↑F : Set (Sym2 (Fin k))) ⊆ H.edgeSet ∧
      F.card = S.card ∧ (vertices F).card = (vertices S).card := by
  classical
  obtain ⟨f, hf, he⟩ := hE
  let F := H.edgeFinset.filter (fun e => Sym2.map f e ∈ S)
  have himg : F.image (Sym2.map f) = S := by
    ext e
    constructor
    · rintro he'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he'
      exact (mem_filter.mp hd).2
    · intro hs
      obtain ⟨a, b, hab, rfl⟩ := (he e).mp (hS hs)
      exact mem_image.mpr ⟨s(a, b), mem_filter.mpr ⟨by simpa using hab, hs⟩, rfl⟩
  refine ⟨F, fun e he' => mem_edgeFinset.mp (mem_filter.mp he').1, ?_, ?_⟩
  · rw [← himg, card_image_of_injective _ (Sym2.map.injective hf)]
  · rw [← himg, vertices_image, card_image_of_injective _ hf]

private lemma edge_count_le {n : ℕ} (G : Finset (Sym2 (Fin n)))
    (hG : ∀ e ∈ G, ¬ e.IsDiag) : G.card ≤ n ^ 2 := by
  have hsub : G ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    rw [mem_edgeFinset, edgeSet_top]
    exact hG e he
  apply (card_le_card hsub).trans
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  exact OMA.R_Erdos59_erdos_59_variants_big_o_R1.choose_two_le_sq n

private lemma find_copy {k n : ℕ} {H : SimpleGraph (Fin k)} {α A : ℝ}
    (hex : ∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α)
    (U : Finset (Fin n)) (D : Finset (Sym2 (Fin n)))
    (hD : ∀ e ∈ D, ¬ e.IsDiag ∧ e.toFinset ⊆ U)
    (hdense : A * (U.card : ℝ) ^ α < D.card) :
    ∃ E ⊆ D, IsCopy H E := by
  classical
  let J := (fromEdgeSet (D : Set (Sym2 (Fin n)))).induce (U : Set (Fin n))
  let ι : (U : Set (Fin n)) ↪ Fin n := Function.Embedding.subtype _
  have hedge : (J.map ι).edgeFinset = D := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet, map_adj]
      constructor
      · rintro ⟨x, y, hxy, rfl, rfl⟩
        exact ((fromEdgeSet_adj _).mp hxy).1
      · intro he
        have ha : a ∈ U := (hD _ he).2 (Sym2.mem_toFinset.mpr (by simp))
        have hb : b ∈ U := (hD _ he).2 (Sym2.mem_toFinset.mpr (by simp))
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, rfl, rfl⟩
        exact (fromEdgeSet_adj _).mpr ⟨he, by simpa using (hD _ he).1⟩
  have hcard : J.edgeFinset.card = D.card := by
    rw [← card_edgeFinset_map ι J, hedge]
  have hcont : H ⊑ J := by
    by_contra hn
    have h := card_edgeFinset_le_extremalNumber (G := J) hn
    rw [Fintype.card_of_finset' U (fun _ => Iff.rfl), hcard] at h
    exact (not_le_of_gt hdense) ((show (D.card : ℝ) ≤ extremalNumber U.card H by exact_mod_cast h).trans (hex _))
  obtain ⟨f⟩ := hcont
  let E := H.edgeFinset.image (Sym2.map (fun x => ι (f x)))
  have he : ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(ι (f a), ι (f b)) := by
    intro e
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      induction d using Sym2.ind with
      | h a b => exact ⟨a, b, mem_edgeFinset.mp hd, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, rfl⟩
  refine ⟨E, ?_, ι ∘ f, ι.injective.comp f.injective, he⟩
  intro e h
  obtain ⟨a, b, hab, rfl⟩ := (he e).mp h
  rw [← hedge, mem_edgeFinset, mem_edgeSet, map_adj]
  exact ⟨f a, f b, f.toHom.map_adj hab, rfl, rfl⟩

/-- Double-count a relation between two finite sets. -/
private lemma sum_card_filter_swap {X Y : Type*} (F : Finset X) (G : Finset Y)
    (R : X → Y → Prop) [DecidableRel R] :
    (∑ x ∈ F, ((G.filter (R x)).card : ℝ)) =
      ∑ y ∈ G, ((F.filter (fun x => R x y)).card : ℝ) := by
  simp only [natCast_card_filter]
  exact sum_comm

private lemma choose_step {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    ((n - 1).choose (u - 1) : ℝ) * n = (n.choose u : ℝ) * u := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (u - 1)
  exact_mod_cast (show (n - 1).choose (u - 1) * n = n.choose u * u by
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hu, mul_comm n] at h)

private lemma choose_sub_le {p : ℝ} (hp : p ≤ 1) (d n u : ℕ)
    (hdu : d ≤ u) (hun : u ≤ n) (hu : (u : ℝ) ≤ p * n) :
    ((n - d).choose (u - d) : ℝ) ≤ (n.choose u : ℝ) * p ^ d := by
  induction d generalizing n u with
  | zero => simp
  | succ d ih =>
    have hn1 : 1 ≤ n := by omega
    have hu1 : 1 ≤ u := by omega
    have hp0 : 0 ≤ p := by
      by_contra! h
      exact (not_lt_of_ge ((Nat.cast_nonneg u).trans hu)) (mul_neg_of_neg_of_pos h (by exact_mod_cast hn1))
    have hu' : ((u - 1 : ℕ) : ℝ) ≤ p * ((n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hu1, Nat.cast_sub hn1]
      nlinarith
    have hstep : ((n - 1).choose (u - 1) : ℝ) ≤ (n.choose u : ℝ) * p := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by exact_mod_cast hn1)
      calc
        _ = (n.choose u : ℝ) * u := choose_step hn1 hu1
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    calc
      ((n - (d + 1)).choose (u - (d + 1)) : ℝ) =
          (((n - 1) - d).choose ((u - 1) - d) : ℝ) := by
            rw [show n - (d + 1) = n - 1 - d by omega,
              show u - (d + 1) = u - 1 - d by omega]
      _ ≤ ((n - 1).choose (u - 1) : ℝ) * p ^ d :=
        ih _ _ (by omega) (by omega) hu'
      _ ≤ (n.choose u : ℝ) * p ^ (d + 1) := by
        simpa [pow_succ, mul_assoc, mul_comm p] using
          mul_le_mul_of_nonneg_right hstep (pow_nonneg hp0 d)

/-- The fraction of vertex samples retaining an edge is at least `p ^ 2 / 8`
when the sample has at least (pn/2) vertices. -/
private lemma choose_edge_lower {n u : ℕ} {p : ℝ} (hu : 2 ≤ u) (hun : u ≤ n)
    (hp : 0 ≤ p) (hpu : p * n / 2 ≤ u) :
    p ^ 2 / 8 * (n.choose u : ℝ) ≤ (n - 2).choose (u - 2) := by
  have hn : 2 ≤ n := hu.trans hun
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hprod : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ hprod
  have hstep := choose_step (n := n) (u := u) (by omega) (by omega)
  have hstep' := choose_step (n := n - 1) (u := u - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show u - 1 - 1 = u - 2 by omega,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ u by omega),
    Nat.cast_one] at hstep'
  have heq : ((n - 2).choose (u - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
      (n.choose u : ℝ) * ((u : ℝ) * ((u : ℝ) - 1)) := by
    linear_combination (n : ℝ) * hstep' + ((u : ℝ) - 1) * hstep
  rw [heq]
  have hsq : (p * n / 2) ^ 2 ≤ (u : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpu _
  have hb : p ^ 2 / 8 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ (u : ℝ) * ((u : ℝ) - 1) := by
    nlinarith [mul_nonneg (sq_nonneg p) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (show (0 : ℝ) ≤ u by positivity) (show (0 : ℝ) ≤ u - 2 by linarith)]
  simpa only [mul_assoc, mul_left_comm] using
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (n.choose u))

private def samples (n u : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard u

private lemma count_samples {n u : ℕ} (V : Finset (Fin n)) (h : V.card ≤ u) :
    ((samples n u).filter (fun U => V ⊆ U)).card =
      (n - V.card).choose (u - V.card) := by
  simpa [samples] using card_filter_powersetCard_subset V univ u (subset_univ V) h

private lemma count_samples_le {n u : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : 2 ≤ u) (hun : u ≤ n) (hup : (u : ℝ) ≤ p * n)
    (V : Finset (Fin n)) (hV : 2 ≤ V.card) :
    (((samples n u).filter (fun U => V ⊆ U)).card : ℝ) ≤
      ((n - 2).choose (u - 2) : ℝ) * p ^ (V.card - 2) := by
  by_cases hv : V.card ≤ u
  · rw [count_samples V hv]
    have hsub : ((u - 2 : ℕ) : ℝ) ≤ p * ((n - 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hu, Nat.cast_sub (hu.trans hun)]
      nlinarith
    have h := choose_sub_le hp1 (V.card - 2) (n - 2) (u - 2) (by omega) (by omega) hsub
    rwa [show n - 2 - (V.card - 2) = n - V.card by omega,
      show u - 2 - (V.card - 2) = u - V.card by omega] at h
  · have he : (samples n u).filter (fun U => V ⊆ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨hU, hVU⟩ := mem_filter.mp hU
      exact hv ((card_le_card hVU).trans (mem_powersetCard.mp hU).2.le)
    rw [he, card_empty, Nat.cast_zero]
    positivity

/-- If every copy contains a blocked set, each vertex sample can be made free
by deleting at most one edge per blocked set in the sample. -/
private lemma edges_le_of_blocking {k n u : ℕ} {H : SimpleGraph (Fin k)} {α A : ℝ}
    (hex : ∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α)
    (G : Finset (Sym2 (Fin n))) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (B : Finset (Finset (Sym2 (Fin n)))) (hBn : ∀ S ∈ B, S.Nonempty)
    (hblock : ∀ E ⊆ G, IsCopy H E → ∃ S ∈ B, S ⊆ E)
    (U : Finset (Fin n)) (hU : U ∈ samples n u) :
    ((G.filter (fun e => e.toFinset ⊆ U)).card : ℝ) ≤
      A * (u : ℝ) ^ α + ((B.filter (fun S => vertices S ⊆ U)).card : ℝ) := by
  classical
  let G' := G.filter (fun e => e.toFinset ⊆ U)
  let B' := B.filter (fun S => vertices S ⊆ U)
  let hit (S : B') : Sym2 (Fin n) := (hBn S (mem_filter.mp S.property).1).choose
  have hhit (S : B') : hit S ∈ S.val := (hBn S (mem_filter.mp S.property).1).choose_spec
  let R := B'.attach.image hit
  let D := G' \ R
  have hD (e) (he : e ∈ D) : ¬ e.IsDiag ∧ e.toFinset ⊆ U := by
    have hg : e ∈ G' := (mem_sdiff.mp he).1
    obtain ⟨heG, heU⟩ := mem_filter.mp hg
    exact ⟨hG e heG, heU⟩
  have hext : (D.card : ℝ) ≤ A * (u : ℝ) ^ α := by
    refine le_of_not_gt fun h => ?_
    have hcard := (mem_powersetCard.mp hU).2
    obtain ⟨E, hED, hE⟩ := find_copy hex U D hD (by rwa [hcard])
    have hEG' : E ⊆ G' := hED.trans sdiff_subset
    obtain ⟨S, hSB, hSE⟩ := hblock E (hEG'.trans (filter_subset _ _)) hE
    have hSU : vertices S ⊆ U := by
      intro a ha
      obtain ⟨e, he, hae⟩ := mem_vertices.mp ha
      have heG' : e ∈ G' := hEG' (hSE he)
      have heU : e.toFinset ⊆ U := (mem_filter.mp heG').2
      exact heU (Sym2.mem_toFinset.mpr hae)
    let T : B' := ⟨S, mem_filter.mpr ⟨hSB, hSU⟩⟩
    have hiR : hit T ∈ R := mem_image.mpr ⟨T, mem_attach _ _, rfl⟩
    exact (mem_sdiff.mp (hED (hSE (hhit T)))).2 hiR
  have hR : R.card ≤ B'.card := card_image_le.trans card_attach.le
  have hsplit : G'.card ≤ D.card + B'.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hR _)
  exact (show (G'.card : ℝ) ≤ (D.card : ℝ) + B'.card by exact_mod_cast hsplit).trans
    (add_le_add hext le_rfl)

/-- Count the surviving edges and blocked sets over all fixed-size samples. -/
private lemma blocked_weight_lower {n u : ℕ} {L p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 2 ≤ u) (hun : u ≤ n)
    (hup : (u : ℝ) ≤ p * n) (hpu : p * n / 2 ≤ u)
    (G : Finset (Sym2 (Fin n))) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (B : Finset (Finset (Sym2 (Fin n)))) (hBv : ∀ S ∈ B, 2 ≤ (vertices S).card)
    (hL : L ≤ p ^ 2 / 8 * ((G.card : ℝ) / 2))
    (hcover : ∀ U ∈ samples n u, ((G.filter (fun e => e.toFinset ⊆ U)).card : ℝ) ≤
        L + ((B.filter (fun S => vertices S ⊆ U)).card : ℝ)) :
    (G.card : ℝ) / 2 ≤ ∑ S ∈ B, p ^ ((vertices S).card - 2) := by
  classical
  set W : ℝ := ((n - 2).choose (u - 2) : ℝ) with hW
  have hWpos : 0 < W := by
    rw [hW]
    exact_mod_cast (Nat.choose_pos (show u - 2 ≤ n - 2 by omega))
  have hg (e : Sym2 (Fin n)) (he : e ∈ G) :
      (((samples n u).filter (fun U => e.toFinset ⊆ U)).card : ℝ) = W := by
    have hc := Sym2.card_toFinset_of_not_isDiag e (hG e he)
    rw [count_samples _ (hc ▸ hu), hc]
  have hge : (∑ U ∈ samples n u, ((G.filter (fun e => e.toFinset ⊆ U)).card : ℝ)) =
      (G.card : ℝ) * W := by
    rw [sum_card_filter_swap (samples n u) G (fun U e => e.toFinset ⊆ U),
      sum_congr rfl hg, sum_const, nsmul_eq_mul]
  have hbe : (∑ U ∈ samples n u, ((B.filter (fun S => vertices S ⊆ U)).card : ℝ)) ≤
      W * ∑ S ∈ B, p ^ ((vertices S).card - 2) := by
    rw [sum_card_filter_swap (samples n u) B (fun U S => vertices S ⊆ U), mul_sum]
    exact sum_le_sum (fun S hS => count_samples_le hp0 hp1 hu hun hup _ (hBv S hS))
  have hle : ((samples n u).card : ℝ) * L ≤ W * ((G.card : ℝ) / 2) := by
    have hcards : (samples n u).card = n.choose u := by simp [samples, card_powersetCard]
    calc
      _ ≤ ((samples n u).card : ℝ) * (p ^ 2 / 8 * ((G.card : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ = (p ^ 2 / 8 * (n.choose u : ℝ)) * ((G.card : ℝ) / 2) := by rw [hcards]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (choose_edge_lower hu hun hp0 hpu) (by positivity)
  have hc := sum_le_sum hcover
  rw [hge, sum_add_distrib, sum_const, nsmul_eq_mul] at hc
  apply le_of_mul_le_mul_left _ hWpos
  linarith

private def codegree {X : Type*} [DecidableEq X] (C : Finset (Finset X)) (S : Finset X) : ℕ :=
  (C.filter (fun E => S ⊆ E)).card

private lemma codegree_insert {X : Type*} [DecidableEq X] {C : Finset (Finset X)}
    {E S : Finset X} (hE : E ∉ C) :
    codegree (insert E C) S = codegree C S + (if S ⊆ E then 1 else 0) := by
  unfold codegree
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h => hE (mem_filter.mp h).1)]
  · rw [add_zero]

/-- Maximize the number of copies subject to caps `q ^ (r - S.card)`.
If every retained edge set of a copy has sufficiently small sampling weight,
the saturated sets can block all copies only when the family is large. -/
private lemma capped_family {k n u : ℕ} (H : SimpleGraph (Fin k)) {α A p q : ℝ}
    (hex : ∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 2 ≤ u) (hun : u ≤ n)
    (hup : (u : ℝ) ≤ p * n) (hpu : p * n / 2 ≤ u) (hq : 1 ≤ q)
    (G : Finset (Sym2 (Fin n))) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (hL : A * (u : ℝ) ^ α ≤ p ^ 2 / 8 * ((G.card : ℝ) / 2))
    (hr : 1 ≤ H.edgeSet.ncard)
    (hw : ∀ E, IsCopy H E → E ⊆ G → ∀ S ⊆ E, 1 ≤ S.card → S.card ≤ H.edgeSet.ncard →
      q ^ (S.card - 1) * p ^ ((vertices S).card - 2) ≤ 1) :
    ∃ C : Finset (Finset (Sym2 (Fin n))), (∀ E ∈ C, E ⊆ G ∧ IsCopy H E) ∧
      (∀ S : Finset (Sym2 (Fin n)), 1 ≤ S.card → S.card ≤ H.edgeSet.ncard →
        (codegree C S : ℝ) ≤ q ^ (H.edgeSet.ncard - S.card)) ∧
      (G.card : ℝ) * q ^ (H.edgeSet.ncard - 1) ≤ (2 : ℝ) ^ (H.edgeSet.ncard + 2) * C.card := by
  classical
  let r := H.edgeSet.ncard
  let Copies := G.powerset.filter (IsCopy H)
  let valid (C : Finset (Finset (Sym2 (Fin n)))) :=
    ∀ S : Finset (Sym2 (Fin n)), 1 ≤ S.card → S.card ≤ r →
      (codegree C S : ℝ) ≤ q ^ (r - S.card)
  let admissible := Copies.powerset.filter valid
  have hn : admissible.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro S _ _
    simp only [codegree, filter_empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image admissible Finset.card hn
  have hsub : C ⊆ Copies := mem_powerset.mp (mem_filter.mp hC).1
  have hvalid : valid C := (mem_filter.mp hC).2
  have hcopies E (hE : E ∈ C) : E ⊆ G ∧ IsCopy H E := by
    have hc := mem_filter.mp (hsub hE)
    exact ⟨mem_powerset.mp hc.1, hc.2⟩
  let B := G.powerset.filter (fun S =>
    1 ≤ S.card ∧ S.card ≤ r ∧ q ^ (r - S.card) < (codegree C S : ℝ) + 1)
  have hB (S : Finset (Sym2 (Fin n))) :
      S ∈ B ↔ S ⊆ G ∧ 1 ≤ S.card ∧ S.card ≤ r ∧
        q ^ (r - S.card) < (codegree C S : ℝ) + 1 := by
    simp only [B, mem_filter, mem_powerset]
  have hblock (E : Finset (Sym2 (Fin n))) (hEG : E ⊆ G) (hE : IsCopy H E) :
      ∃ S ∈ B, S ⊆ E := by
    by_cases hEC : E ∈ C
    · obtain ⟨f, hf, he⟩ := hE
      have hEr : E.card = r :=
        OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.copy_card H E f hf he
      refine ⟨E, (hB E).mpr ⟨hEG, hEr.symm ▸ hr, hEr.le, ?_⟩, subset_rfl⟩
      have hd : 0 < (codegree C E : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨E, mem_filter.mpr ⟨hEC, subset_rfl⟩⟩
      simpa only [hEr, Nat.sub_self, pow_zero, lt_add_iff_pos_left] using hd
    · by_contra! hnone
      have hEin : E ∈ Copies := mem_filter.mpr ⟨mem_powerset.mpr hEG, hE⟩
      have hIns : insert E C ∈ admissible := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hEin hsub), ?_⟩
        intro S hS0 hSr
        rw [codegree_insert hEC, Nat.cast_add]
        by_cases hSE : S ⊆ E
        · have hb : S ∉ B := fun hSB => hnone S hSB hSE
          simp only [hB, hSE.trans hEG, hS0, hSr, true_and, not_lt] at hb
          simpa [hSE] using hb
        · simpa [hSE] using hvalid S hS0 hSr
      have hcard := hmax _ hIns
      rw [card_insert_of_notMem hEC] at hcard
      omega
  have hBn (S) (hS : S ∈ B) : S.Nonempty := card_pos.mp ((hB S).mp hS).2.1
  have hBv (S) (hS : S ∈ B) : 2 ≤ (vertices S).card := by
    obtain ⟨e, he⟩ := hBn S hS
    rw [← vertices_singleton_card (hG e (((hB S).mp hS).1 he))]
    exact card_le_card (vertices_mono (singleton_subset_iff.mpr he))
  have hlower : (G.card : ℝ) / 2 ≤ ∑ S ∈ B, p ^ ((vertices S).card - 2) :=
    blocked_weight_lower hp0 hp1 hu hun hup hpu G hG B hBv hL
      (edges_le_of_blocking hex G hG B hBn hblock)
  have hpoint (S) (hS : S ∈ B) :
      p ^ ((vertices S).card - 2) ≤ (codegree C S : ℝ) * (2 / q ^ (r - 1)) := by
    obtain ⟨_, hS0, hSr, hsat⟩ := (hB S).mp hS
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hcap : 1 ≤ q ^ (r - S.card) := one_le_pow₀ hq
    have hd : 0 < codegree C S := by
      by_contra! hd
      rw [Nat.eq_zero_of_le_zero hd, Nat.cast_zero, zero_add] at hsat
      exact (not_lt_of_ge hcap) hsat
    have hd1 : (1 : ℝ) ≤ codegree C S := by exact_mod_cast hd
    obtain ⟨E, hEC⟩ := card_pos.mp hd
    obtain ⟨hEC, hSE⟩ := mem_filter.mp hEC
    have hweight := hw E (hcopies E hEC).2 (hcopies E hEC).1 S hSE hS0 hSr
    have hpow : q ^ (r - 1) = q ^ (S.card - 1) * q ^ (r - S.card) := by
      rw [← pow_add, show S.card - 1 + (r - S.card) = r - 1 by omega]
    have hbound : p ^ ((vertices S).card - 2) * q ^ (r - 1) ≤ (codegree C S : ℝ) * 2 := by
      calc
        _ = (q ^ (S.card - 1) * p ^ ((vertices S).card - 2)) * q ^ (r - S.card) := by
          rw [hpow]
          ring
        _ ≤ 1 * q ^ (r - S.card) := mul_le_mul_of_nonneg_right hweight (by positivity)
        _ ≤ _ := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hq0 _)]
    exact hbound
  have hupper : (∑ S ∈ B, p ^ ((vertices S).card - 2)) ≤
      (C.card : ℝ) * ((2 : ℝ) ^ r * (2 / q ^ (r - 1))) := by
    calc
      _ ≤ ∑ S ∈ B, (codegree C S : ℝ) * (2 / q ^ (r - 1)) := sum_le_sum hpoint
      _ = ∑ E ∈ C, ((B.filter (fun S => S ⊆ E)).card : ℝ) * (2 / q ^ (r - 1)) := by
        simp only [← sum_mul, codegree]
        rw [sum_card_filter_swap B C (fun S E => S ⊆ E)]
      _ ≤ ∑ _E ∈ C, (2 : ℝ) ^ r * (2 / q ^ (r - 1)) := by
        apply sum_le_sum
        intro E hEC
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : (B.filter (fun S => S ⊆ E)).card ≤ E.powerset.card :=
          card_le_card (fun S hS => mem_powerset.mpr (mem_filter.mp hS).2)
        obtain ⟨f, hf, he⟩ := (hcopies E hEC).2
        rw [card_powerset, OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.copy_card H E f hf he]
          at hle
        exact_mod_cast hle
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine ⟨C, hcopies, hvalid, ?_⟩
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqpow := pow_pos hq0 (r - 1)
  have h := mul_le_mul_of_nonneg_right (hlower.trans hupper) hqpow.le
  change (G.card : ℝ) * q ^ (r - 1) ≤ (2 : ℝ) ^ (r + 2) * C.card
  rw [pow_add]
  field_simp [hqpow.ne'] at h
  linarith

private noncomputable def sampleRate (K γ d : ℝ) (t : ℕ) : ℝ :=
  (K / γ ^ t) ^ (1 / d)

private noncomputable def densityScale (γ : ℝ) (t : ℕ) : ℝ :=
  ((t : ℝ) + 1) ^ 3 * γ ^ (t + 1)

/-- The strict sparsity inequalities give exponential decay even after the
polynomial factor from the codegree caps. -/
private lemma weight_tendsto_zero {K γ d : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hd : 0 < d)
    (a b : ℕ) (hab : d * (a : ℝ) < b) :
    Tendsto (fun t => densityScale γ t ^ a * sampleRate K γ d t ^ b) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let z : ℝ := γ ^ ((a : ℝ) - (b : ℝ) / d)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hγ0 _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg hγ
    (sub_neg.mpr ((lt_div_iff₀ hd).mpr (by simpa [mul_comm] using hab)))
  have hp (t : ℕ) :
      sampleRate K γ d t ^ b = K ^ ((b : ℝ) / d) / (γ ^ ((b : ℝ) / d)) ^ t := by
    unfold sampleRate
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1 / d) * (b : ℝ) = (b : ℝ) / d by ring,
      Real.div_rpow hK.le (by positivity),
      ← Real.rpow_natCast_mul hγ0.le, mul_comm (t : ℝ), Real.rpow_mul_natCast hγ0.le]
  have hz : z = γ ^ a / γ ^ ((b : ℝ) / d) := by
    dsimp [z]
    rw [Real.rpow_sub hγ0, Real.rpow_natCast]
  have hform (t : ℕ) :
      densityScale γ t ^ a * sampleRate K γ d t ^ b =
        (γ ^ a * K ^ ((b : ℝ) / d)) * (((t : ℝ) + 1) ^ (3 * a) * z ^ t) := by
    have hpow : (γ ^ t) ^ a = (γ ^ a) ^ t := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm t a]
    rw [densityScale, mul_pow, ← pow_mul, pow_succ γ t, mul_pow, hpow, hp, hz, div_pow]
    ring
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one (3 * a) hz0.le hz1).comp
    (tendsto_add_atTop_nat 1)
  have hlim' := (tendsto_const_nhds (x := γ ^ a * K ^ ((b : ℝ) / d) / z)).mul hlim
  rw [mul_zero] at hlim'
  refine hlim'.congr fun t => ?_
  change (γ ^ a * K ^ ((b : ℝ) / d) / z) * (((t + 1 : ℕ) : ℝ) ^ (3 * a) * z ^ (t + 1)) =
    densityScale γ t ^ a * sampleRate K γ d t ^ b
  rw [hform, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hz0.ne']

private lemma weights_eventually_le {K γ d : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hd : 0 < d)
    (r k : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ a ∈ range r, ∀ b ∈ range (k + 1), d * (a : ℝ) < b →
      densityScale γ t ^ a * sampleRate K γ d t ^ b ≤ 1 := by
  apply eventually_atTop.mp
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  by_cases hab : d * (a : ℝ) < b
  · exact ((weight_tendsto_zero hK hγ hd a b hab).eventually_le_const zero_lt_one).mono
      (fun _ h _ => h)
  · exact Eventually.of_forall (fun _ h => (hab h).elim)

private lemma sample_size {n : ℕ} {p : ℝ} (hp : p ≤ 1) (hpn : 4 ≤ p * n) :
    ∃ u : ℕ, 2 ≤ u ∧ u ≤ n ∧ (u : ℝ) ≤ p * n ∧ p * n / 2 ≤ u := by
  let u := ⌊p * (n : ℝ)⌋₊
  have hle : (u : ℝ) ≤ p * n := Nat.floor_le (by linarith)
  have hlt : p * n < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨u, ?_, ?_, hle, by linarith⟩
  · exact_mod_cast (show (2 : ℝ) ≤ u by linarith)
  · exact_mod_cast hle.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hp)

private lemma sample_parameters {n t : ℕ} {A α γ K : ℝ} (hA : 0 < A) (hα : 0 ≤ α)
    (hα2 : α < 2) (hγ : 1 < γ) (hn : 1 ≤ n) {m : ℝ}
    (hm : m ≤ (n : ℝ) ^ 2) (hdense : γ ^ t * (A * (n : ℝ) ^ α) < m)
    (hK16 : 16 ≤ K) (hKA : (4 : ℝ) ^ (2 - α) / A ≤ K) (hKt : K ≤ γ ^ t) :
    let p := sampleRate K γ (2 - α) t
    0 < p ∧ p ≤ 1 ∧ ∃ u : ℕ, 2 ≤ u ∧ u ≤ n ∧ (u : ℝ) ≤ p * n ∧ p * n / 2 ≤ u ∧
      A * (u : ℝ) ^ α ≤ p ^ 2 / 8 * (m / 2) := by
  dsimp only
  set p := sampleRate K γ (2 - α) t with hp
  have hK : 0 < K := by linarith
  have hg : 0 < γ ^ t := pow_pos (zero_lt_one.trans hγ) _
  have hd : 0 < 2 - α := sub_pos.mpr hα2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnα : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := Real.rpow_pos_of_pos (div_pos hK hg) _
  have hp1 : p ≤ 1 :=
    Real.rpow_le_one (div_nonneg hK.le hg.le) ((div_le_one hg).mpr hKt) (by positivity)
  have hpd : p ^ (2 - α) = K / γ ^ t := by
    rw [hp, sampleRate, one_div, Real.rpow_inv_rpow (by positivity) hd.ne']
  have hn2 : (n : ℝ) ^ (2 - α) * (n : ℝ) ^ α = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_two]
  have hdense' : γ ^ t * A ≤ (n : ℝ) ^ (2 - α) := by
    apply le_of_mul_le_mul_right _ hnα
    rw [hn2, mul_assoc]
    exact hdense.le.trans hm
  have hpn4 : (4 : ℝ) ≤ p * n := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity) hd).mp
    rw [Real.mul_rpow hp0.le hn0.le, hpd]
    calc
      (4 : ℝ) ^ (2 - α) ≤ K * A := (div_le_iff₀ hA).mp hKA
      _ = (K / γ ^ t) * (γ ^ t * A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdense' (by positivity)
  obtain ⟨u, hu, hun, hup, hpu⟩ := sample_size hp1 hpn4
  refine ⟨hp0, hp1, u, hu, hun, hup, hpu, ?_⟩
  have hp2 : p ^ α * (K / γ ^ t) = p ^ 2 := by
    rw [← hpd, ← Real.rpow_add hp0, show α + (2 - α) = 2 by ring, Real.rpow_two]
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ γ ^ t * (A * (n : ℝ) ^ α)).trans hdense.le
  calc
    A * (u : ℝ) ^ α ≤ A * (p * n) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hup hα) hA.le
    _ = p ^ 2 * (γ ^ t * (A * (n : ℝ) ^ α)) / K := by
      rw [Real.mul_rpow hp0.le hn0.le, ← hp2]
      field_simp
    _ ≤ p ^ 2 * m / K := by gcongr
    _ ≤ p ^ 2 * m / 16 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hK16
    _ = _ := by ring

private theorem balanced : OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.H3 := by
  classical
  intro k H hcyc α A γ hα hA hγ hex hgap
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  by_cases hα2 : α < 2
  swap
  · have h2 : (2 : ℝ) ≤ α := le_of_not_gt hα2
    obtain ⟨t₀, ht₀⟩ := pow_unbounded_of_one_lt (1 / A) hγ
    refine ⟨t₀, 1, ?_⟩
    intro n t hn ht G hG hlo _
    have htA : (1 : ℝ) ≤ γ ^ t * A :=
      (div_le_iff₀ hA).mp (ht₀.le.trans (pow_le_pow_right₀ hγ.le ht))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hg : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast edge_count_le G hG
    have hbound : (G.card : ℝ) ≤ γ ^ t * (A * (n : ℝ) ^ α) := by
      calc
        _ ≤ (n : ℝ) ^ 2 := hg
        _ ≤ (n : ℝ) ^ α := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le hn' h2
        _ ≤ _ := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (by positivity) htA
    exact (not_le_of_gt hlo hbound).elim
  let r := H.edgeSet.ncard
  have hr : 2 ≤ r := OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.two_le_ncard_edgeSet hcyc
  let d := 2 - α
  have hd : 0 < d := sub_pos.mpr hα2
  let K : ℝ := max 16 ((4 : ℝ) ^ d / A)
  have hK16 : 16 ≤ K := le_max_left _ _
  have hKA : (4 : ℝ) ^ (2 - α) / A ≤ K := le_max_right _ _
  have hK : 0 < K := by linarith
  obtain ⟨t₁, ht₁⟩ := pow_unbounded_of_one_lt K hγ
  obtain ⟨t₂, ht₂⟩ := weights_eventually_le hK hγ hd r k
  refine ⟨max t₁ t₂, 1, ?_⟩
  intro n t hn ht G hG hlo hhi
  have hKt : K ≤ γ ^ t := ht₁.le.trans
    (pow_le_pow_right₀ hγ.le ((le_max_left t₁ t₂).trans ht))
  have hg : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast edge_count_le G hG
  set p := sampleRate K γ d t with hp
  obtain ⟨hp0, hp1, u, hu, hun, hup, hpu, hL⟩ :=
    sample_parameters hA hα.le hα2 hγ hn hg hlo hK16 hKA hKt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set M := A * (n : ℝ) ^ α with hM
  have hM0 : 0 < M := mul_pos hA (Real.rpow_pos_of_pos hn0 _)
  have hm : (0 : ℝ) < G.card := lt_trans (mul_pos (pow_pos hγ0 _) hM0) hlo
  set b := M / ((t : ℝ) + 1) ^ 3 with hb
  have hb0 : 0 < b := by positivity
  set q := (G.card : ℝ) / b with hq
  have hq1 : 1 ≤ q := by
    apply (one_le_div hb0).mpr
    calc
      b ≤ M := div_le_self hM0.le
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]))
      _ ≤ γ ^ t * M := le_mul_of_one_le_left hM0.le (one_le_pow₀ hγ.le)
      _ ≤ G.card := hlo.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqhi : q ≤ densityScale γ t := by
    rw [hq, hb, div_div_eq_mul_div]
    calc
      _ ≤ (γ ^ (t + 1) * M) * ((t : ℝ) + 1) ^ 3 / M := by gcongr
      _ = densityScale γ t := by
        unfold densityScale
        field_simp
  have hw (E : Finset (Sym2 (Fin n))) (hE : IsCopy H E) (hEG : E ⊆ G)
      (S : Finset (Sym2 (Fin n))) (hSE : S ⊆ E) (hS0 : 1 ≤ S.card) (hSr : S.card ≤ r) :
      q ^ (S.card - 1) * p ^ ((vertices S).card - 2) ≤ 1 := by
    by_cases hS1 : S.card = 1
    · simp only [hS1, Nat.sub_self, pow_zero, one_mul]
      exact pow_le_one₀ hp0.le hp1
    obtain ⟨F, hFH, hFS, hVS⟩ := copy_subset_preimage hE hSE
    have hF2 : 2 ≤ F.card := by omega
    have hV : (vertices S).card ≤ k := by
      rw [← hVS]
      simpa using card_le_univ (vertices F)
    have hV2 : 2 ≤ (vertices S).card := by
      obtain ⟨e, he⟩ := card_pos.mp hS0
      rw [← vertices_singleton_card (hG e (hEG (hSE he)))]
      exact card_le_card (vertices_mono (singleton_subset_iff.mpr he))
    have hverts : (vertices F : Set (Fin k)) = {v | ∃ e ∈ F, v ∈ e} := by
      ext v
      exact mem_vertices
    have hg := hgap F hFH hF2
    rw [← hverts, Set.ncard_coe_finset, hFS, hVS] at hg
    have hgap' : d * ((S.card - 1 : ℕ) : ℝ) < ((vertices S).card - 2 : ℕ) := by
      simpa only [d, Nat.cast_sub hS0, Nat.cast_sub hV2, Nat.cast_one, Nat.cast_ofNat] using hg
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0.le hqhi _) (by positivity)).trans
      (ht₂ t ((le_max_right t₁ t₂).trans ht) (S.card - 1) (mem_range.mpr (by omega))
        ((vertices S).card - 2) (mem_range.mpr (by omega)) hgap')
  obtain ⟨C, hC, hcodeg, hsize⟩ :=
    capped_family H hex hp0.le hp1 hu hun hup hpu hq1 G hG hL (by omega) hw
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hsize
    exact (not_le_of_gt (mul_pos hm (pow_pos hq0 _))) hsize
  refine ⟨C, hne, hC, ?_⟩
  intro S hS0 hSr
  have hconst : (2 : ℝ) ^ (r + 2) ≤ 2 ^ (2 * r + 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbound : q ^ (r - 1) ≤ (2 : ℝ) ^ (2 * r + 3) * C.card / G.card := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm _ (G.card : ℝ)]
    exact hsize.trans (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _))
  change (codegree C S : ℝ) ≤
    (2 : ℝ) ^ (2 * r + 3) * (b / G.card) ^ (S.card - 1) * C.card / G.card
  have htau : b / (G.card : ℝ) = q⁻¹ := by rw [hq, inv_div]
  have hcap : q ^ (r - S.card) = q⁻¹ ^ (S.card - 1) * q ^ (r - 1) := by
    have hsum : r - 1 = S.card - 1 + (r - S.card) := by omega
    rw [hsum, pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
  rw [htau]
  calc
    _ ≤ q ^ (r - S.card) := hcodeg S hS0 hSr
    _ = _ := hcap
    _ ≤ q⁻¹ ^ (S.card - 1) * ((2 : ℝ) ^ (2 * r + 3) * C.card / G.card) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

end Erdos59Balanced

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1.H3 :=
  Erdos59Balanced.balanced
