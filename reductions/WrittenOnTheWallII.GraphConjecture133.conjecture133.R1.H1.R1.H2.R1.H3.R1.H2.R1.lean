import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1

/-!
# Short cycles and induced paths in the radius-at-least-three case of Conjecture 133

Write p for the maximum number of vertices in an induced path, r for the
radius, and g for the girth. In the step isolated in PR #77555,
a counterexample would require average degree greater than p−r.

For g≥6 and p≥7 we prove that average degree is at most p−3. A longest induced
path in a minimal dense core yields a long induced cycle by taking first return
contacts. In the even case, removing that cycle would preserve strict density.
In the odd case two adjacent vertices of minimum possible degree cannot occur.
Rotating paths around the cycle and extending a high-degree endpoint forces
such a pair. This excludes radius three at girth six or greater.

For g≥w+4 with w≥3, a nonempty induced subgraph of minimum degree d≥3
forces p≥w(d−1)+4. Attachments to the path are separated by at least w.
Equality in the preliminary packing bound yields an induced cycle whose
rotations force a six-cycle. At w=4 the density and radius hypotheses
therefore exclude g≥8 entirely. At w=3 they restrict the girth-seven case.

For girth at least six we strengthen the average-degree estimate to p−4
whenever p≥8, which rules out radius four as well. In the difficult odd
case a hypothetical minimal dense core has an induced cycle of order p+1.
More than half the vertices in one parity class have high core degree.
Their common neighbors produce distinct connectors for each pair that
contains a high vertex. A third neighbor of a designated connector forbids
only a matching of pairs. A Hamilton order avoiding that matching lifts
to an induced path of order p+1, contradicting the definition of p.

At girth seven, Neon refined the cycle-return and degree arguments at the
two smallest remaining radii. The resulting strict path-spacing estimate and
the order-eleven degree bound force radius at least seven and path order at
least fourteen. The girth-seven lemmas below are adapted from that independent
work and were replayed against the pinned definitions.

The first-return method builds on Aravind, Cambie, Cames van Batenburg,
de Joannis de Verclos, Kang and Patel, Structure and Colour in Triangle-Free
Graphs, Lemma 13 (https://arxiv.org/abs/1912.13328).
-/

namespace Graph133RadiusThreeH3R1H2R1Support

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erasing a vertex removes one summand from each relevant degree. -/
lemma degree_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) (x : V) :
    (A.filter (G.Adj x)).card = ((A.erase v).filter (G.Adj x)).card +
      (if G.Adj x v then 1 else 0) := by
  simp only [Finset.card_filter]
  exact (A.sum_erase_add (fun z => if G.Adj x z then (1 : ℕ) else 0) hv).symm

/-- Erasing a vertex deletes exactly its incident edges twice from the degree sum. -/
lemma degree_sum_erase_add [DecidableEq V] (A : Finset V) {v : V} (hv : v ∈ A) :
    (∑ x ∈ A, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        2 * (A.filter (G.Adj v)).card := by
  have hsum : (∑ x ∈ A.erase v, (A.filter (G.Adj x)).card) =
      (∑ x ∈ A.erase v, ((A.erase v).filter (G.Adj x)).card) +
        ∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => degree_erase_add G A hv x)
  have hadj : (∑ x ∈ A.erase v, (if G.Adj x v then 1 else 0 : ℕ)) =
      (A.filter (G.Adj v)).card := by
    calc
      _ = ∑ x ∈ A.erase v, (if G.Adj v x then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : G.Adj x v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v x := fun hvx => h hvx.symm
          simp [h, h']
      _ = ∑ x ∈ A, (if G.Adj v x then 1 else 0 : ℕ) := by
        simpa [G.irrefl] using (A.sum_erase_add (fun x => if G.Adj v x then (1 : ℕ) else 0) hv)
      _ = (A.filter (G.Adj v)).card := (Finset.card_filter (G.Adj v) A).symm
  rw [← A.sum_erase_add (fun x => (A.filter (G.Adj x)).card) hv, hsum, hadj]
  omega

/-- Handshaking in the ambient graph identifies its total degree with twice its edge count. -/
lemma ambient_degree_sum_eq_twice_edges [Fintype V] :
    (∑ v : V, ((univ : Finset V).filter (G.Adj v)).card) =
      2 * Nat.card G.edgeSet := by
  classical
  have h : ∀ v : V, ((univ : Finset V).filter (G.Adj v)).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card]

end Graph133.RadiusThreeDensity

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A strict degree-sum excess has an inclusion-minimal nonempty inducing set. -/
lemma exists_minimal_excess (k : ℕ) (A : Finset V)
    (h : k*A.card < ∑ v ∈ A, (A.filter (G.Adj v)).card) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ A ∧
      k*U.card < (∑ v ∈ U, (U.filter (G.Adj v)).card) ∧
      ∀ W : Finset V, W ⊂ U → ¬ k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hn : A.Nonempty := by
      by_contra hne
      have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he] at h
    by_cases hm : ∃ W : Finset V, W ⊂ A ∧
        k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card
    · obtain ⟨W, hwA, hw⟩ := hm
      obtain ⟨U, hU, hsub, hexcess, hmin⟩ := ih W hwA hw
      exact ⟨U, hU, hsub.trans hwA.subset, hexcess, hmin⟩
    · exact ⟨A, hn, Subset.rfl, h, fun W hw hW => hm ⟨W, hw, hW⟩⟩

variable [DecidableEq V]

/-- Every vertex of a minimal strict degree-excess inducing set exceeds half the threshold. -/
lemma minimal_excess_min_degree (k : ℕ) (U : Finset V)
    (h : k*U.card < ∑ v ∈ U, (U.filter (G.Adj v)).card)
    (hmin : ∀ W : Finset V, W ⊂ U → ¬ k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card) :
    ∀ v ∈ U, k/2+1 ≤ (U.filter (G.Adj v)).card := by
  intro v hv
  by_contra hdeg
  have hd : 2*(U.filter (G.Adj v)).card ≤ k := by omega
  have hc : (U.erase v).card+1 = U.card := by
    rw [Finset.card_erase_of_mem hv]
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨v, hv⟩)
    omega
  have hmul : k*U.card = k*(U.erase v).card+k := by
    rw [← hc]
    ring
  have hm := degree_sum_erase_add G U hv
  have hs : k*(U.erase v).card <
      ∑ x ∈ U.erase v, ((U.erase v).filter (G.Adj x)).card := by omega
  exact hmin (U.erase v) (Finset.erase_ssubset hv) hs

/-- In the odd threshold `2δ-1`, deleting two adjacent degree-δ vertices costs
    exactly the budget for two vertices. Such a pair is forbidden in a minimal excess set. -/
lemma minimal_odd_excess_no_adjacent_lows (δ : ℕ) (hδ : 0 < δ) (U : Finset V)
    (h : (2*δ-1)*U.card < ∑ v ∈ U, (U.filter (G.Adj v)).card)
    (hmin : ∀ W : Finset V, W ⊂ U →
      ¬ (2*δ-1)*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card) :
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
      (U.filter (G.Adj x)).card = δ → (U.filter (G.Adj y)).card = δ → False := by
  intro x hx y hy hxy hdx hdy
  have hy' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm.ne, hy⟩
  have hdy' : ((U.erase x).filter (G.Adj y)).card+1 = δ := by
    have hd := degree_erase_add G U hx y
    rw [hdy, if_pos hxy.symm] at hd
    omega
  have hc1 : (U.erase x).card+1 = U.card := by
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨x, hx⟩)
    omega
  have hc2 : ((U.erase x).erase y).card+1 = (U.erase x).card := by
    rw [Finset.card_erase_of_mem hy']
    have := Finset.card_pos.mpr (show (U.erase x).Nonempty from ⟨y, hy'⟩)
    omega
  have hc : ((U.erase x).erase y).card+2 = U.card := by omega
  have hmul : (2*δ-1)*U.card = (2*δ-1)*((U.erase x).erase y).card + 2*(2*δ-1) := by
    rw [← hc]
    ring
  have hm1 := degree_sum_erase_add G U hx
  rw [hdx] at hm1
  have hm2 := degree_sum_erase_add G (U.erase x) hy'
  have hs : (2*δ-1)*((U.erase x).erase y).card <
      ∑ v ∈ (U.erase x).erase y, (((U.erase x).erase y).filter (G.Adj v)).card := by omega
  exact hmin _ ((Finset.erase_ssubset hy').trans (Finset.erase_ssubset hx)) hs

/-- A minimal strict average-degree core, with its precise threshold and minimality retained. -/
lemma exists_minimal_core [Fintype V] (k : ℕ)
    (hd : k*Fintype.card V < 2*Nat.card G.edgeSet) :
    ∃ U : Finset V, U.Nonempty ∧
      k*U.card < (∑ v ∈ U, (U.filter (G.Adj v)).card) ∧
      (∀ W : Finset V, W ⊂ U → ¬ k*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card) ∧
      ∀ v ∈ U, k/2+1 ≤ (U.filter (G.Adj v)).card := by
  have hin : k*(univ : Finset V).card < ∑ v ∈ (univ : Finset V), (univ.filter (G.Adj v)).card := by
    rw [card_univ, ambient_degree_sum_eq_twice_edges G]
    exact hd
  obtain ⟨U, hu, _, he, hm⟩ := exists_minimal_excess G k univ hin
  exact ⟨U, hu, he, hm, minimal_excess_min_degree G k U he hm⟩

end Graph133.RadiusThreeDensity

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Deleting a collection of vertices removes all of its incident edges. In the
    doubled-degree sum the internal edges must not be counted twice again. -/
lemma degree_sum_delete_set (U C : Finset V) (hC : C ⊆ U) :
    (∑ v ∈ U, (U.filter (G.Adj v)).card) + (∑ v ∈ C, (C.filter (G.Adj v)).card) =
      (∑ v ∈ U \ C, ((U \ C).filter (G.Adj v)).card) +
        2*(∑ v ∈ C, (U.filter (G.Adj v)).card) := by
  let D := U \ C
  have hU : D ∪ C = U := Finset.sdiff_union_of_subset hC
  have hdis : Disjoint D C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp hx).2 hxC
  have hadd : ∀ v : V, (U.filter (G.Adj v)).card =
      (D.filter (G.Adj v)).card + (C.filter (G.Adj v)).card := by
    intro v
    have heq : U.filter (G.Adj v) = (D.filter (G.Adj v)) ∪ (C.filter (G.Adj v)) := by
      rw [← Finset.filter_union, hU]
    have hdf : Disjoint (D.filter (G.Adj v)) (C.filter (G.Adj v)) :=
      hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [heq, Finset.card_union_of_disjoint hdf]
  have hcross : (∑ v ∈ D, (C.filter (G.Adj v)).card) =
      ∑ v ∈ C, (D.filter (G.Adj v)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hadj : G.Adj x y
    · simp [hadj, hadj.symm]
    · have hadj' : ¬G.Adj y x := fun hy => hadj hy.symm
      simp [hadj, hadj']
  have hsplit : (∑ v ∈ U, (U.filter (G.Adj v)).card) =
      (∑ v ∈ D, (U.filter (G.Adj v)).card) + ∑ v ∈ C, (U.filter (G.Adj v)).card := by
    rw [← Finset.sum_union hdis, hU]
  have hD : (∑ v ∈ D, (U.filter (G.Adj v)).card) =
      (∑ v ∈ D, (D.filter (G.Adj v)).card) + ∑ v ∈ D, (C.filter (G.Adj v)).card := by
    simp_rw [hadd]
    rw [Finset.sum_add_distrib]
  have hCs : (∑ v ∈ C, (U.filter (G.Adj v)).card) =
      (∑ v ∈ C, (D.filter (G.Adj v)).card) + ∑ v ∈ C, (C.filter (G.Adj v)).card := by
    simp_rw [hadd]
    rw [Finset.sum_add_distrib]
  change (∑ v ∈ U, (U.filter (G.Adj v)).card) + (∑ v ∈ C, (C.filter (G.Adj v)).card) =
      (∑ v ∈ D, (D.filter (G.Adj v)).card) + 2*(∑ v ∈ C, (U.filter (G.Adj v)).card)
  omega

/-- An inclusion-minimal strict even-threshold degree-excess set cannot contain a
    nonempty induced 2-regular subset all of whose vertices have core degree δ. -/
lemma minimal_even_excess_no_regular_cycle (δ : ℕ) (hδ : 0 < δ) (U C : Finset V)
    (hexcess : 2*(δ-1)*U.card < ∑ v ∈ U, (U.filter (G.Adj v)).card)
    (hminimal : ∀ W : Finset V, W ⊂ U →
      ¬ 2*(δ-1)*W.card < ∑ v ∈ W, (W.filter (G.Adj v)).card)
    (hC : C ⊆ U) (hne : C.Nonempty)
    (hdegU : ∀ v ∈ C, (U.filter (G.Adj v)).card = δ)
    (hdegC : ∀ v ∈ C, (C.filter (G.Adj v)).card = 2) : False := by
  let D := U \ C
  have hU : D ∪ C = U := Finset.sdiff_union_of_subset hC
  have hdis : Disjoint D C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp hx).2 hxC
  have hcard : D.card+C.card=U.card := by rw [← Finset.card_union_of_disjoint hdis, hU]
  have hproper : D ⊂ U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro heq
    have hpos : 0<C.card := Finset.card_pos.mpr hne
    rw [heq] at hcard
    omega
  have hsumU : (∑ v ∈ C, (U.filter (G.Adj v)).card) = δ*C.card := by
    calc
      _ = ∑ _v ∈ C, δ := Finset.sum_congr rfl hdegU
      _ = _ := by simp [Nat.mul_comm]
  have hsumC : (∑ v ∈ C, (C.filter (G.Adj v)).card) = 2*C.card := by
    calc
      _ = ∑ _v ∈ C, 2 := Finset.sum_congr rfl hdegC
      _ = _ := by simp [Nat.mul_comm]
  have hmass := degree_sum_delete_set G U C hC
  rw [hsumU, hsumC] at hmass
  change (∑ v ∈ U, (U.filter (G.Adj v)).card) + 2*C.card =
      (∑ v ∈ D, (D.filter (G.Adj v)).card) + 2*(δ*C.card) at hmass
  have hcharge : 2*(δ-1)*U.card = 2*(δ-1)*D.card + 2*(δ-1)*C.card := by
    rw [← hcard]
    ring
  have hdelta : δ=(δ-1)+1 := by omega
  have hchargeC : 2*(δ*C.card) = 2*(δ-1)*C.card + 2*C.card := by
    calc
      _ = 2*(((δ-1)+1)*C.card) := congrArg (fun d : ℕ => 2*(d*C.card)) hdelta
      _ = _ := by ring
  have hd : 2*(δ-1)*D.card < ∑ v ∈ D, (D.filter (G.Adj v)).card := by omega
  exact hminimal D hproper hd

end Graph133.RadiusThreeDensity

namespace Graph133.Girth

open Finset

/-- Pack mutually separated intervals of positive width into a finite interval. If all
    available cells are used, both extreme positions must be attained by starting points. -/
theorem packing {V : Type*} [DecidableEq V] (B : Finset V) (idx : V → ℕ) (w m : ℕ)
    (hw : 0 < w) (hm : w+2 < m)
    (lo : ∀ x ∈ B, w+2 ≤ idx x) (hi : ∀ x ∈ B, idx x < m)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → idx x ≤ idx y → idx x+w ≤ idx y) :
    B.card*w ≤ m-3 ∧ (m-3 ≤ B.card*w →
      (∃ x ∈ B, idx x = w+2) ∧ (∃ x ∈ B, idx x = m-1)) := by
  let P : Finset (V × ℕ) := B ×ˢ range w
  let f : V × ℕ → ℕ := fun z => idx z.1 + z.2
  let I : Finset ℕ := Ico (w+2) (m+w-1)
  have hf : Set.InjOn f (↑P : Set (V × ℕ)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy h
    change (x,a) ∈ P at hx
    change (y,b) ∈ P at hy
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hx
    obtain ⟨hyB, hb⟩ := Finset.mem_product.mp hy
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change idx x+a = idx y+b at h
    by_cases e : x = y
    · subst y
      have eab : a = b := by omega
      subst b
      rfl
    · rcases le_total (idx x) (idx y) with hxy | hyx
      · have := sep x hxB y hyB e hxy
        omega
      · have := sep y hyB x hxB (Ne.symm e) hyx
        omega
  have hs : P.image f ⊆ I := by
    intro q hq
    obtain ⟨⟨x,a⟩, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hz
    have ha' := Finset.mem_range.mp ha
    have hxl := lo x hxB
    have hxh := hi x hxB
    change idx x+a ∈ Ico (w+2) (m+w-1)
    rw [Finset.mem_Ico]
    omega
  have hP : P.card = B.card*w := by simp [P]
  have hI : I.card = m-3 := by
    change (Ico (w+2) (m+w-1)).card = m-3
    rw [Nat.card_Ico]
    omega
  have hC : (P.image f).card = B.card*w := (Finset.card_image_iff.mpr hf).trans hP
  constructor
  · have := Finset.card_le_card hs
    omega
  · intro hbig
    have heq : P.image f = I := Finset.eq_of_subset_of_card_le hs (by omega)
    have hfirst : w+2 ∈ I := by
      change w+2 ∈ Ico (w+2) (m+w-1)
      rw [Finset.mem_Ico]
      omega
    have hlast : m+w-2 ∈ I := by
      change m+w-2 ∈ Ico (w+2) (m+w-1)
      rw [Finset.mem_Ico]
      omega
    rw [← heq] at hfirst hlast
    obtain ⟨⟨x,a⟩, hx, hxa⟩ := Finset.mem_image.mp hfirst
    obtain ⟨⟨y,b⟩, hy, hyb⟩ := Finset.mem_image.mp hlast
    obtain ⟨hxB, _⟩ := Finset.mem_product.mp hx
    obtain ⟨hyB, hb⟩ := Finset.mem_product.mp hy
    have hxl := lo x hxB
    have hyh := hi y hyB
    have hb' := Finset.mem_range.mp hb
    change idx x+a = w+2 at hxa
    change idx y+b = m+w-2 at hyb
    exact ⟨⟨x, hxB, by omega⟩, ⟨y, hyB, by omega⟩⟩

end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- The listed vertices and closing edge give an ordinary simple cycle. -/
theorem egirth_le_cyclic_order (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) (f : ℕ → V)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))
    (close : G.Adj (f (n-1)) (f 0)) : G.egirth ≤ (n : ℕ∞) := by
  have edge (i j : Fin n) (h : (i-j).val = 1) : G.Adj (f i.val) (f j.val) := by
    by_cases hji : j ≤ i
    · rw [Fin.sub_val_of_le hji] at h
      have e : i.val = j.val+1 := by have : j.val ≤ i.val := hji; omega
      rw [e]
      exact (step j.val (e ▸ i.isLt)).symm
    · have hj := j.isLt
      have hi := i.isLt
      have hlt : i.val < j.val := lt_of_not_ge hji
      rw [Fin.val_sub, Nat.mod_eq_of_lt (show n-j.val+i.val < n by omega)] at h
      have hi0 : i.val = 0 := by omega
      have hjlast : j.val = n-1 := by omega
      rw [hi0,hjlast]
      exact close.symm
  let hom : cycleGraph n →g G := {
    toFun := fun i => f i.val
    map_rel' := by
      intro i j h
      rcases cycleGraph_adj'.mp h with h | h
      · exact edge i j h
      · exact (edge j i h).symm }
  have mono : Function.Injective hom := by
    intro i j h
    exact Fin.ext (inj i.val j.val i.isLt j.isLt h)
  obtain ⟨v,w,hw,hlen⟩ := (cycleGraph_isContained_iff (show 2 < n by omega)).mp ⟨hom.toCopy mono⟩
  simpa only [hlen] using egirth_le_length hw

theorem inj_prepend {m : ℕ} {f : ℕ → V} {x : V}
    (inj : ∀ i j, i < m → j < m → f i = f j → i=j)
    (fresh : ∀ i < m, x ≠ f i) :
    ∀ i j, i < m+1 → j < m+1 → Nat.casesOn (motive:=fun _ => V) i x f = Nat.casesOn (motive:=fun _ => V) j x f → i=j := by
  rintro (_|i) (_|j) hi hj h
  · rfl
  · exact False.elim (fresh j (by omega) h)
  · exact False.elim (fresh i (by omega) h.symm)
  · exact congrArg Nat.succ (inj i j (by omega) (by omega) h)

theorem step_prepend {m : ℕ} {f : ℕ → V} {x : V} (hx : G.Adj x (f 0))
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1))) :
    ∀ i, i+1 < m+1 → G.Adj (Nat.casesOn i x f) (Nat.casesOn (i+1) x f) := by
  rintro (_|i) hi
  · exact hx
  · exact step i (by omega)

theorem fresh_prepend {m : ℕ} {f : ℕ → V} {z x : V} (ne : z ≠ x)
    (fresh : ∀ i < m, z ≠ f i) : ∀ i < m+1, z ≠ Nat.casesOn i x f := by
  rintro (_|i) hi
  · exact ne
  · exact fresh i (by omega)

theorem attachment_depth {m j : ℕ} {f : ℕ → V} {x : V} (hj : 0 < j) (hjm : j < m)
    (inj : ∀ i l, i < m → l < m → f i = f l → i=l)
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1)))
    (fresh : ∀ i < m, x ≠ f i) (h0 : G.Adj x (f 0)) (hcontact : G.Adj x (f j)) :
    G.egirth ≤ ((j+2 : ℕ) : ℕ∞) := by
  apply egirth_le_cyclic_order G (by omega) (fun i => Nat.casesOn i x f)
  · exact inj_prepend (m:=j+1) (fun i l hi hl => inj i l (by omega) (by omega))
      (fun i hi => fresh i (by omega))
  · exact step_prepend h0 (fun i hi => step i (by omega))
  · simpa using hcontact.symm

/-- Two distinct neighbors returning to the path at j and l produce a cycle
of length l-j+4 using their common endpoint. -/
theorem attachment_separation {m j l : ℕ} {f : ℕ → V} {x y : V} (hj : 0 < j)
    (hjl : j ≤ l) (hlm : l < m) (hne : x ≠ y)
    (inj : ∀ i k, i < m → k < m → f i = f k → i=k)
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1)))
    (fx : ∀ i < m, x ≠ f i) (fy : ∀ i < m, y ≠ f i)
    (hx0 : G.Adj x (f 0)) (hy0 : G.Adj y (f 0))
    (hxj : G.Adj x (f j)) (hyl : G.Adj y (f l)) :
    G.egirth ≤ ((l-j+4 : ℕ) : ℕ∞) := by
  let k := l-j
  let s := fun i => f (j+i)
  have last : j+k=l := by dsimp [k]; omega
  have si : ∀ i a, i < k+1 → a < k+1 → s i = s a → i=a := by
    intro i a hi ha h
    have := inj (j+i) (j+a) (by omega) (by omega) h
    omega
  have ss : ∀ i, i+1 < k+1 → G.Adj (s i) (s (i+1)) := by
    intro i hi
    exact step (j+i) (by omega)
  have xf : ∀ i < k+1, x ≠ s i := fun i hi => fx _ (by omega)
  have yf : ∀ i < k+1, y ≠ s i := fun i hi => fy _ (by omega)
  have ofr : ∀ i < k+1, f 0 ≠ s i := by
    intro i hi h
    have := inj 0 (j+i) (by omega) (by omega) h
    omega
  let a : ℕ → V := fun i => Nat.casesOn i x s
  let b : ℕ → V := fun i => Nat.casesOn i (f 0) a
  let c : ℕ → V := fun i => Nat.casesOn i y b
  apply egirth_le_cyclic_order G (by omega) c
  · exact inj_prepend (inj_prepend (inj_prepend si xf) (fresh_prepend hx0.ne.symm ofr))
      (fresh_prepend hy0.ne (fresh_prepend hne.symm yf))
  · exact step_prepend hy0 (step_prepend hx0.symm (step_prepend (by simpa [s] using hxj) ss))
  · change G.Adj (s k) y
    rw [show s k=f l from congrArg f last]
    exact hyl.symm


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

theorem blocked_budget [DecidableEq V] (B : Finset V) (w m : ℕ) (hw : 0 < w)
    (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (f : ℕ → V)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (step : ∀ i, i+1 < m → G.Adj (f i) (f (i+1))) (hB : B.Nonempty)
    (fresh : ∀ x ∈ B, ∀ i < m, x ≠ f i) (neighbor : ∀ x ∈ B, G.Adj x (f 0))
    (blocked : ∀ x ∈ B, ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i)) :
    w+2 < m ∧ B.card*w ≤ m-3 ∧ (m-3 ≤ B.card*w →
      (∃ x ∈ B, G.Adj x (f (w+2))) ∧
      (∃ x ∈ B, ∀ i, 0 < i → i < m → (G.Adj x (f i) ↔ i = m-1))) := by
  classical
  have first (x : V) (hx : x ∈ B) (i : ℕ) (hp : 0 < i) (hi : i < m) (e : G.Adj x (f i)) :
      w+2 ≤ i := by
    have bound := hg.trans (attachment_depth hp hi inj step (fresh x hx) (neighbor x hx) e)
    have n : w+4 ≤ i+2 := by exact_mod_cast bound
    omega
  have apart {x y : V} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) {i j : ℕ} (hip : 0 < i)
      (hij : i ≤ j) (hjm : j < m) (ex : G.Adj x (f i)) (ey : G.Adj y (f j)) : i+w ≤ j := by
    have bound := hg.trans (attachment_separation hip hij hjm hne inj step
      (fresh x hx) (fresh y hy) (neighbor x hx) (neighbor y hy) ex ey)
    have n : w+4 ≤ j-i+4 := by exact_mod_cast bound
    omega
  obtain ⟨b,hb⟩ := hB
  obtain ⟨i,hip,him,ei⟩ := blocked b hb
  have hm : w+2 < m := lt_of_le_of_lt (first b hb i hip him ei) him
  have packed (a : V → ℕ) (spec : ∀ x ∈ B, 0 < a x ∧ a x < m ∧ G.Adj x (f (a x))) :=
    packing B a w m hw hm (fun x hx => first x hx _ (spec x hx).1 (spec x hx).2.1 (spec x hx).2.2)
      (fun x hx => (spec x hx).2.1)
      (fun x hx y hy ne le => apart hx hy ne (spec x hx).1 le (spec y hy).2.1
        (spec x hx).2.2 (spec y hy).2.2)
  let a := fun x => if hx : x ∈ B then (blocked x hx).choose else 0
  have spec (x : V) (hx : x ∈ B) : 0 < a x ∧ a x < m ∧ G.Adj x (f (a x)) := by
    simpa only [a,dif_pos hx] using (blocked x hx).choose_spec
  have cap := packed a spec
  refine ⟨hm,cap.1,?_⟩
  intro eq
  obtain ⟨⟨u,hu,hfirst⟩,⟨z,hz,hlast⟩⟩ := cap.2 eq
  have ez : G.Adj z (f (m-1)) := hlast ▸ (spec z hz).2.2
  refine ⟨⟨u,hu,hfirst ▸ (spec u hu).2.2⟩, z,hz,?_⟩
  intro j hj hjm
  refine ⟨?_,fun e => e ▸ ez⟩
  intro contact
  let a' := fun x => if x = z then j else a x
  have spec' (x : V) (hx : x ∈ B) : 0 < a' x ∧ a' x < m ∧ G.Adj x (f (a' x)) := by
    by_cases he : x = z
    · subst x
      simpa [a'] using And.intro hj (And.intro hjm contact)
    · simpa only [a',if_neg he] using spec x hx
  obtain ⟨y,hy,end'⟩ := ((packed a' spec').2 eq).2
  by_cases hyz : y = z
  · simpa [a',hyz] using end'
  · have eqy : a y = m-1 := by simpa [a',hyz] using end'
    have ey : G.Adj y (f (m-1)) := eqy ▸ (spec y hy).2.2
    have := apart hy hz hyz (i:=m-1) (j:=m-1) (by omega) (by omega) (by omega) ey ez
    omega

theorem endpoint_options [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) (w m d : ℕ)
    (hw : 0 < w) (hm : 2 ≤ m) (hd : 2 ≤ d) (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (f : ℕ → V)
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (degree : d ≤ (A.filter (G.Adj (f 0))).card) :
    (∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m, x ≠ f i) ∧
      ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) ∨
    (w*(d-1)+3 ≤ m ∧ (m ≤ w*(d-1)+3 →
      (∃ x ∈ A, (∀ i < m,x ≠ f i) ∧ G.Adj x (f 0) ∧ G.Adj x (f (w+2))) ∧
      (∃ x ∈ A, (∀ i < m,x ≠ f i) ∧ ∀ i < m, G.Adj x (f i) ↔ i = 0 ∨ i+1 = m))) := by
  classical
  let N := A.filter (G.Adj (f 0))
  let B := N.erase (f 1)
  have h01 : G.Adj (f 0) (f 1) := (adj 0 1 (by omega) (by omega)).mpr (by omega)
  have h1 : f 1 ∈ N := mem_filter.mpr ⟨mem 1 (by omega),h01⟩
  have nc : B.card+1 = N.card := card_erase_add_one h1
  have dN : d ≤ N.card := degree
  have dB : d-1 ≤ B.card := by omega
  have pos : B.Nonempty := card_pos.mp (by omega)
  have inA (x : V) (hx : x ∈ B) : x ∈ A := (mem_filter.mp (mem_erase.mp hx).2).1
  have near (x : V) (hx : x ∈ B) : G.Adj x (f 0) := (mem_filter.mp (mem_erase.mp hx).2).2.symm
  have fresh (x : V) (hx : x ∈ B) (i : ℕ) (hi : i < m) : x ≠ f i := by
    intro eq
    have e := (adj 0 i (by omega) hi).mp (eq ▸ (near x hx).symm)
    have hi1 : i = 1 := by omega
    exact (mem_erase.mp hx).1 (hi1 ▸ eq)
  have step (i : ℕ) (hi : i+1 < m) : G.Adj (f i) (f (i+1)) :=
    (adj i (i+1) (by omega) hi).mpr (by omega)
  by_cases hb : ∀ x ∈ B, ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i)
  · right
    obtain ⟨hm',cap,extreme⟩ := blocked_budget B w m hw hg f inj step pos fresh near hb
    have mul : w*(d-1) ≤ B.card*w := by simpa only [Nat.mul_comm w] using Nat.mul_le_mul_right w dB
    refine ⟨by omega,?_⟩
    intro tight
    obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := extreme (by omega)
    refine ⟨⟨x,inA x hx,fresh x hx,near x hx,ex⟩,y,inA y hy,fresh y hy,?_⟩
    intro i hi
    by_cases h0 : i = 0
    · subst i
      simp [near y hy]
    · rw [ey i (by omega) hi]
      omega
  · push Not at hb
    obtain ⟨x,hx,h⟩ := hb
    exact Or.inl ⟨x,inA x hx,near x hx,fresh x hx,h⟩


end Graph133.Girth

namespace Graph133.GirthEquality

open SimpleGraph Finset

/-- An induced p-vertex path and an outside vertex attached precisely to its
two endpoints determine an induced cycle on p+1 vertices in the same set. -/
theorem close_path_to_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (p : ℕ) (hp : 2 ≤ p) (f : ℕ → V) (w : V)
    (hmem : ∀ i < p, f i ∈ A)
    (hinj : ∀ i j, i < p → j < p → f i = f j → i = j)
    (hadj : ∀ i j, i < p → j < p →
      (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (hwA : w ∈ A) (hwfresh : ∀ i < p, w ≠ f i)
    (hw : ∀ i < p, G.Adj w (f i) ↔ i = 0 ∨ i+1 = p) :
    ∃ c : ℕ → V, (∀ i < p+1, c i ∈ A) ∧
      (∀ i j, i < p+1 → j < p+1 → c i = c j → i = j) ∧
      (∀ i j, i < p+1 → j < p+1 →
        (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
          (i = 0 ∧ j+1 = p+1) ∨ (j = 0 ∧ i+1 = p+1))) := by
  classical
  let c (i : ℕ) : V := if i < p then f i else w
  have hC (i : ℕ) (hi : i < p) : c i = f i := by simp [c,hi]
  have hcp : c p = w := by simp [c]
  refine ⟨c,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < p
    · rw [hC i h]
      exact hmem i h
    · have e : i = p := by omega
      rw [e,hcp]
      exact hwA
  · intro i j hi hj e
    by_cases hi' : i < p <;> by_cases hj' : j < p
    · rw [hC i hi',hC j hj'] at e
      exact hinj i j hi' hj' e
    · have hjp : j = p := by omega
      rw [hC i hi',hjp,hcp] at e
      exact (hwfresh i hi' e.symm).elim
    · have hip : i = p := by omega
      rw [hip,hcp,hC j hj'] at e
      exact (hwfresh j hj' e).elim
    · omega
  · intro i j hi hj
    by_cases hi' : i < p <;> by_cases hj' : j < p
    · rw [hC i hi',hC j hj',hadj i j hi' hj']
      omega
    · have hjp : j = p := by omega
      subst j
      rw [hC i hi',hcp,G.adj_comm,hw i hi']
      omega
    · have hip : i = p := by omega
      subst i
      rw [hcp,hC j hj',hw j hj']
      omega
    · have hip : i = p := by omega
      have hjp : j = p := by omega
      subst i
      subst j
      rw [hcp]
      simp
      omega

end Graph133.GirthEquality

namespace Graph133.GirthEquality

open SimpleGraph Finset

/-- In a large cyclic order, two outside attachments of the same span at adjacent
start vertices give a simple cycle of length six. The two witnesses are
distinct in a triangle-free graph. Only the neighboring cycle edges and its
injectivity are used here. -/
theorem shifted_attachments_six_at {V : Type*} (G : SimpleGraph V)
    (m offset : ℕ) (hOff : 3 ≤ offset) (hm : offset+4 ≤ m) (c : ℕ → V)
    (hinj : ∀ i j, i < m → j < m → c i = c j → i = j)
    (h01 : G.Adj (c 0) (c 1)) (h67 : G.Adj (c offset) (c (offset+1)))
    (htriangle : ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj d a → False)
    (w₀ w₁ : V)
    (ho₀ : ∀ i < m, w₀ ≠ c i) (ho₁ : ∀ i < m, w₁ ≠ c i)
    (ha₀ : G.Adj w₀ (c 0)) (hb₀ : G.Adj w₀ (c offset))
    (ha₁ : G.Adj w₁ (c 1)) (hb₁ : G.Adj w₁ (c (offset+1))) :
    ∃ f : ℕ → V, (∀ i j, i < 6 → j < 6 → f i = f j → i = j) ∧
      (∀ i, i+1 < 6 → G.Adj (f i) (f (i+1))) ∧ G.Adj (f 5) (f 0) := by
  classical
  have hne (i j : ℕ) (hi : i < m) (hj : j < m) (h : i ≠ j) : c i ≠ c j :=
    fun e => h (hinj i j hi hj e)
  have hne01 := hne 0 1 (by omega) (by omega) (by omega)
  have hne06 := hne 0 offset (by omega) (by omega) (by omega)
  have hne07 := hne 0 (offset+1) (by omega) (by omega) (by omega)
  have hne16 := hne 1 offset (by omega) (by omega) (by omega)
  have hne17 := hne 1 (offset+1) (by omega) (by omega) (by omega)
  have hne67 := hne offset (offset+1) (by omega) (by omega) (by omega)
  have hww : w₀ ≠ w₁ := by
    intro eq
    exact htriangle (c 0) (c 1) w₁ h01 ha₁.symm (eq ▸ ha₀)
  have h00 := ho₀ 0 (by omega)
  have h01w := ho₀ 1 (by omega)
  have h06 := ho₀ offset (by omega)
  have h07 := ho₀ (offset+1) (by omega)
  have h10 := ho₁ 0 (by omega)
  have h11 := ho₁ 1 (by omega)
  have h16 := ho₁ offset (by omega)
  have h17 := ho₁ (offset+1) (by omega)
  let f (i : ℕ) : V :=
    if i = 0 then c 0 else if i = 1 then c 1 else if i = 2 then w₁
    else if i = 3 then c (offset+1) else if i = 4 then c offset else w₀
  refine ⟨f,?_,?_,?_⟩
  · intro i j hi hj e
    interval_cases i <;> interval_cases j <;> simp [f] at e
    all_goals first
      | rfl
      | exact (hne01 e).elim
      | exact (hne01 e.symm).elim
      | exact (hne06 e).elim
      | exact (hne06 e.symm).elim
      | exact (hne07 e).elim
      | exact (hne07 e.symm).elim
      | exact (hne16 e).elim
      | exact (hne16 e.symm).elim
      | exact (hne17 e).elim
      | exact (hne17 e.symm).elim
      | exact (hne67 e).elim
      | exact (hne67 e.symm).elim
      | exact (hww e).elim
      | exact (hww e.symm).elim
      | exact (h00 e).elim
      | exact (h00 e.symm).elim
      | exact (h01w e).elim
      | exact (h01w e.symm).elim
      | exact (h06 e).elim
      | exact (h06 e.symm).elim
      | exact (h07 e).elim
      | exact (h07 e.symm).elim
      | exact (h10 e).elim
      | exact (h10 e.symm).elim
      | exact (h11 e).elim
      | exact (h11 e.symm).elim
      | exact (h16 e).elim
      | exact (h16 e.symm).elim
      | exact (h17 e).elim
      | exact (h17 e.symm).elim
  · intro i hi
    have hi' : i < 5 := by omega
    interval_cases i
    · simpa [f] using h01
    · simpa [f] using ha₁.symm
    · simpa [f] using hb₁
    · simpa [f] using h67.symm
    · simpa [f] using hb₀.symm
  · simpa [f] using ha₀

/-- A blocker at a specified offset on each longest path yields a six-cycle when
there is an induced cycle one vertex longer than those paths. Take the
two paths obtained by deleting respectively the predecessor of vertex
zero and the predecessor of vertex one. -/
theorem rotated_cycle_six_at {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (m offset : ℕ) (hOff : 3 ≤ offset) (hm : offset+4 ≤ m) (c : ℕ → V)
    (hmem : ∀ i < m, c i ∈ A)
    (hinj : ∀ i j, i < m → j < m → c i = c j → i = j)
    (hadj : ∀ i j, i < m → j < m →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = m) ∨ (j = 0 ∧ i+1 = m)))
    (htriangle : ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj d a → False)
    (hattach : ∀ f : ℕ → V, (∀ i < m-1, f i ∈ A) →
      (∀ i j, i < m-1 → j < m-1 → f i = f j → i = j) →
      (∀ i j, i < m-1 → j < m-1 →
        (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) →
      ∃ w ∈ A, (∀ i < m-1, w ≠ f i) ∧ G.Adj w (f 0) ∧ G.Adj w (f offset)) :
    ∃ f : ℕ → V, (∀ i j, i < 6 → j < 6 → f i = f j → i = j) ∧
      (∀ i, i+1 < 6 → G.Adj (f i) (f (i+1))) ∧ G.Adj (f 5) (f 0) := by
  have hm0 (i : ℕ) (hi : i < m-1) : c i ∈ A :=
    hmem i (by omega)
  have hi0 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) (e : c i = c j) : i = j :=
    hinj i j (by omega) (by omega) e
  have ha0 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) :
      G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i := by
    rw [hadj i j (by omega) (by omega)]
    omega
  let f₁ (i : ℕ) : V := c (i+1)
  have hm1 (i : ℕ) (hi : i < m-1) : f₁ i ∈ A :=
    hmem (i+1) (by omega)
  have hi1 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) (e : f₁ i = f₁ j) : i = j := by
    have h := hinj (i+1) (j+1) (by omega) (by omega) e
    omega
  have ha1 (i j : ℕ) (hi : i < m-1) (hj : j < m-1) :
      G.Adj (f₁ i) (f₁ j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (c (i+1)) (c (j+1)) ↔ _
    rw [hadj _ _ (by omega) (by omega)]
    omega
  obtain ⟨w₀,_,hf₀,hw₀0,hw₀6⟩ := hattach c hm0 hi0 ha0
  obtain ⟨w₁,_,hf₁,hw₁0,hw₁6⟩ := hattach f₁ hm1 hi1 ha1
  have hw₁1 : G.Adj w₁ (c 1) := hw₁0
  have hw₁7 : G.Adj w₁ (c (offset+1)) := hw₁6
  have hout₀ (i : ℕ) (hi : i < m) : w₀ ≠ c i := by
    by_cases h : i < m-1
    · exact hf₀ i h
    · intro eq
      have e : i = m-1 := by omega
      rw [eq,e] at hw₀6
      have bad := (hadj (m-1) offset (by omega) (by omega)).mp hw₀6
      omega
  have hout₁ (i : ℕ) (hi : i < m) : w₁ ≠ c i := by
    by_cases h : i = 0
    · intro eq
      rw [eq,h] at hw₁7
      have bad := (hadj 0 (offset+1) (by omega) (by omega)).mp hw₁7
      omega
    · have he : i-1+1 = i := by omega
      have hf : w₁ ≠ f₁ (i-1) := hf₁ (i-1) (by omega)
      change w₁ ≠ c (i-1+1) at hf
      simpa only [he] using hf
  have h01 : G.Adj (c 0) (c 1) := (hadj 0 1 (by omega) (by omega)).mpr (by omega)
  have h67 : G.Adj (c offset) (c (offset+1)) := (hadj offset (offset+1) (by omega) (by omega)).mpr (by omega)
  exact shifted_attachments_six_at G m offset hOff hm c hinj h01 h67 htriangle w₀ w₁
    hout₀ hout₁ hw₀0 hw₀6 hw₁1 hw₁7


end Graph133.GirthEquality

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem extend_order_with_tail {A : Finset V} {m : ℕ} {f : ℕ → V} {x : V}
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (hx : x ∈ A) (h0 : G.Adj x (f 0)) (fresh : ∀ i < m,x ≠ f i)
    (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
    ∃ q : ℕ → V, (∀ i < m+1,q i ∈ A) ∧ (∀ i j, i < m+1 → j < m+1 → q i = q j → i = j) ∧
      (∀ i j, i < m+1 → j < m+1 → (G.Adj (q i) (q j) ↔ i+1 = j ∨ j+1 = i)) ∧
      (∀ i, q (i+1) = f i) := by
  refine ⟨fun i => Nat.casesOn i x f,?_,inj_prepend inj fresh,?_,fun _ => rfl⟩
  · rintro (_|i) hi
    · exact hx
    · exact mem i (by omega)
  · rintro (_|i) (_|j) hi hj
    · simp
    · change G.Adj x (f j) ↔ _
      by_cases z : j = 0
      · simp [z,h0]
      · simp [z,clear j (by omega) (by omega)]
    · change G.Adj (f i) x ↔ _
      by_cases z : i = 0
      · simp [z,h0.symm]
      · have hn : ¬G.Adj (f i) x := fun h => clear i (by omega) (by omega) h.symm
        simp [z,hn]
    · change G.Adj (f i) (f j) ↔ _
      rw [adj i j (by omega) (by omega)]
      omega

theorem extend_order {A : Finset V} {m : ℕ} {f : ℕ → V} {x : V}
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (hx : x ∈ A) (h0 : G.Adj x (f 0)) (fresh : ∀ i < m,x ≠ f i)
    (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
    ∃ q : ℕ → V, (∀ i < m+1,q i ∈ A) ∧ (∀ i j, i < m+1 → j < m+1 → q i = q j → i = j) ∧
      (∀ i j, i < m+1 → j < m+1 → (G.Adj (q i) (q j) ↔ i+1 = j ∨ j+1 = i)) := by
  obtain ⟨q, qm, qi, qa, _⟩ := extend_order_with_tail mem inj adj hx h0 fresh clear
  exact ⟨q, qm, qi, qa⟩

theorem grow_to_bound [DecidableEq V] [DecidableRel G.Adj]
    (A : Finset V) (w d : ℕ) (hw : 0 < w) (hd : 2 ≤ d)
    (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (nonempty : A.Nonempty)
    (degree : ∀ v ∈ A, d ≤ (A.filter (G.Adj v)).card) :
    ∃ f : ℕ → V, (∀ i < w*(d-1)+3,f i ∈ A) ∧
      (∀ i j, i < w*(d-1)+3 → j < w*(d-1)+3 → f i = f j → i = j) ∧
      (∀ i j, i < w*(d-1)+3 → j < w*(d-1)+3 → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) := by
  classical
  have grow (n : ℕ) (hn : n+1 ≤ w*(d-1)+3) : ∃ f : ℕ → V, (∀ i < n+1,f i ∈ A) ∧
      (∀ i j, i < n+1 → j < n+1 → f i = f j → i = j) ∧
      (∀ i j, i < n+1 → j < n+1 → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) := by
    induction n with
    | zero =>
      obtain ⟨u,hu⟩ := nonempty
      refine ⟨fun _ => u,fun _ _ => hu, fun i j hi hj _ => by omega,?_⟩
      intro i j hi hj
      constructor
      · intro e; exact False.elim (G.irrefl e)
      · omega
    | succ n ih =>
      obtain ⟨f,mem,inj,adj⟩ := ih (by omega)
      have hd0 := degree _ (mem 0 (by omega))
      have free : ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < n+1,x ≠ f i) ∧
          ∀ i, 0 < i → i < n+1 → ¬G.Adj x (f i) := by
        by_cases z : n = 0
        · subst n
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter (G.Adj (f 0))).card by omega)
          obtain ⟨hA,he⟩ := mem_filter.mp hx
          refine ⟨x,hA,he.symm,?_,fun i hi him => by omega⟩
          intro i hi
          have h : i = 0 := by omega
          simpa [h] using he.ne.symm
        · rcases endpoint_options A w (n+1) d hw (by omega) hd hg f mem inj adj hd0 with hf | hs
          · exact hf
          · omega
      obtain ⟨x,hx,near,fr,cl⟩ := free
      exact extend_order mem inj adj hx near fr cl
  exact grow (w*(d-1)+2) (by omega)

end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem triangle_egirth_le_three {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : G.egirth ≤ (3 : ℕ∞) := by
  let q (i : ℕ) := if i = 0 then a else if i = 1 then b else c
  have ab := hab.ne
  have bc := hbc.ne
  have ca := hca.ne
  apply egirth_le_cyclic_order G (n:=3) (by decide) q
  · intro i j hi hj he
    interval_cases i <;> interval_cases j <;> simp_all [q]
  · intro i hi
    have : i ≤ 1 := by omega
    interval_cases i <;> simp_all [q]
  · simpa [q] using hca

/-- In girth at least w+4, w≥3, minimum degree d≥3 in an induced subgraph
forces an induced path on strictly more than the elementary packing bound. -/
theorem strict_min_degree [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
    (A : Finset V) (w d : ℕ) (hw : 3 ≤ w) (hd : 3 ≤ d)
    (hg : ((w+4 : ℕ) : ℕ∞) ≤ G.egirth) (hne : A.Nonempty)
    (degree : ∀ v ∈ A, d ≤ (A.filter (G.Adj v)).card) : w*(d-1)+4 ≤ G.path := by
  classical
  let p := G.path
  by_contra! bad
  obtain ⟨f,mem,inj,adj⟩ := grow_to_bound A w d (by omega) (by omega) hg hne degree
  have lower := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
    G f (w*(d-1)+3) inj adj
  have eq : w*(d-1)+3 = p := by dsimp [p]; omega
  rw [eq] at mem inj adj
  have size := Nat.mul_le_mul_left w (show 2 ≤ d-1 by omega)
  have h7 : 7 ≤ G.egirth := by
    refine le_trans ?_ hg
    exact_mod_cast (show 7 ≤ w+4 by omega)
  have extreme (t : ℕ → V) (tm : ∀ i < p, t i ∈ A)
      (ti : ∀ i j, i < p → j < p → t i = t j → i = j)
      (ta : ∀ i j, i < p → j < p → (G.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i)) :
      (∃ x ∈ A, (∀ i < p,x ≠ t i) ∧ G.Adj x (t 0) ∧ G.Adj x (t (w+2))) ∧
      (∃ x ∈ A, (∀ i < p,x ≠ t i) ∧ ∀ i < p, G.Adj x (t i) ↔ i = 0 ∨ i+1 = p) := by
    rcases endpoint_options A w p d (by omega) (by omega) (by omega) hg t tm ti ta
      (degree _ (tm 0 (by omega))) with free | sat
    · obtain ⟨x,hx,h0,fr,cl⟩ := free
      obtain ⟨q,_,qi,qa⟩ := extend_order tm ti ta hx h0 fr cl
      have lower' := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
        G q (p+1) qi qa
      change p+1 ≤ p at lower'
      omega
    · exact sat.2 (by omega)
  obtain ⟨x,hx,fr,ends⟩ := (extreme f mem inj adj).2
  obtain ⟨c,cm,ci,ca⟩ := Graph133.GirthEquality.close_path_to_cycle G A p (by omega) f x mem inj adj hx fr ends
  obtain ⟨q,qi,qs,qc⟩ := Graph133.GirthEquality.rotated_cycle_six_at G A (p+1) (w+2) (by omega)
    (by omega) c cm ci ca (fun _ _ _ h1 h2 h3 => by
      have imp := h7.trans (triangle_egirth_le_three h1 h2 h3)
      norm_num at imp)
    (fun t tm ti ta => (extreme t (by simpa using tm) (by simpa using ti) (by simpa using ta)).1)
  have small := egirth_le_cyclic_order G (n:=6) (by decide) q qi qs qc
  have imp := h7.trans small
  norm_num at imp

theorem girth_seven_density_bound [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
    (r : ℕ) (gap : r+4 ≤ G.path) (dense : (G.path-r)*Fintype.card V < 2*Nat.card G.edgeSet)
    (h7 : 7 ≤ G.egirth) : 3*((G.path-r)/2)+4 ≤ G.path := by
  obtain ⟨U,ne,_,_,degree⟩ := Graph133.RadiusThreeDensity.exists_minimal_core G (G.path-r) dense
  have h := strict_min_degree U 3 ((G.path-r)/2+1) (by decide) (by omega) (by simpa using h7) ne degree
  omega


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem longest_in_core [Fintype V] [DecidableEq V] [Nontrivial V]
    (A : Finset V) (n : ℕ) (seed : ∃ g : ℕ → V, (∀ i < n, g i ∈ A) ∧
      (∀ i j, i < n → j < n → g i = g j → i = j) ∧
      (∀ i j, i < n → j < n → (G.Adj (g i) (g j) ↔ i+1 = j ∨ j+1 = i))) :
    ∃ m, n ≤ m ∧ m ≤ G.path ∧ (∃ f : ℕ → V, (∀ i < m, f i ∈ A) ∧
      (∀ i j, i < m → j < m → f i = f j → i = j) ∧
      (∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))) ∧
      ∀ (s : ℕ) (f : ℕ → V), (∀ i < s, f i ∈ A) →
      (∀ i j, i < s → j < s → f i = f j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m := by
  classical
  let P := fun s => ∃ f : ℕ → V, (∀ i < s, f i ∈ A) ∧
    (∀ i j, i < s → j < s → f i = f j → i = j) ∧
    (∀ i j, i < s → j < s → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
  have le (s : ℕ) (hs : P s) : s ≤ G.path := by
    obtain ⟨f,_,fi,fa⟩ := hs
    exact OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun G f s fi fa
  let m := Nat.findGreatest P G.path
  have witness : P m := Nat.findGreatest_spec (P := P) (le n seed) seed
  refine ⟨m,Nat.le_findGreatest (P := P) (le n seed) seed,Nat.findGreatest_le _,witness,?_⟩
  intro s f fm fi fa
  have hs : P s := ⟨f,fm,fi,fa⟩
  exact Nat.le_findGreatest (le s hs) hs

theorem long_induced_cycle_six [DecidableEq V] [DecidableRel G.Adj]
    (A : Finset V) (m d : ℕ) (hd : 3 ≤ d) (hm : 2 ≤ m) (hg : 6 ≤ G.egirth)
    (f : ℕ → V) (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (degree : d ≤ (A.filter (G.Adj (f 0))).card)
    (maximal : ∀ (s : ℕ) (t : ℕ → V), (∀ i < s, t i ∈ A) →
      (∀ i j, i < s → j < s → t i = t j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m) :
    ∃ n, 2*d+2 ≤ n ∧ n ≤ m+1 ∧ ∃ c : ℕ → V, (∀ i < n, c i ∈ A) ∧
      (∀ i j, i < n → j < n → c i = c j → i = j) ∧
      (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) := by
  classical
  let N := A.filter (G.Adj (f 0))
  let B := N.erase (f 1)
  have h01 : G.Adj (f 0) (f 1) := (adj 0 1 (by omega) (by omega)).mpr (by omega)
  have cB : B.card+1 = N.card := card_erase_add_one (mem_filter.mpr ⟨mem 1 (by omega),h01⟩)
  have dN : d ≤ N.card := degree
  have source (x : V) (hx : x ∈ B) : x ∈ A ∧ G.Adj x (f 0) := by
    obtain ⟨i,e⟩ := mem_filter.mp (mem_erase.mp hx).2
    exact ⟨i,e.symm⟩
  have fresh (x : V) (hx : x ∈ B) (i : ℕ) (hi : i < m) : x ≠ f i := by
    intro eq
    have e := (adj 0 i (by omega) hi).mp (eq ▸ (source x hx).2.symm)
    have hi1 : i = 1 := by omega
    exact (mem_erase.mp hx).1 (hi1 ▸ eq)
  have step (i : ℕ) (hi : i+1 < m) : G.Adj (f i) (f (i+1)) :=
    (adj i (i+1) (by omega) hi).mpr (by omega)
  have returns (x : V) (hx : x ∈ B) : ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i) := by
    by_contra! none
    obtain ⟨t,tm,ti,ta⟩ := extend_order mem inj adj (source x hx).1 (source x hx).2 (fresh x hx) none
    have := maximal (m+1) t tm ti ta
    omega
  let a := fun x => if hx : x ∈ B then Nat.find (returns x hx) else 0
  have spec (x : V) (hx : x ∈ B) : 0 < a x ∧ a x < m ∧ G.Adj x (f (a x)) := by
    simpa only [a,dif_pos hx] using Nat.find_spec (returns x hx)
  have first (x : V) (hx : x ∈ B) : 4 ≤ a x := by
    have h := hg.trans (attachment_depth (spec x hx).1 (spec x hx).2.1 inj step
      (fresh x hx) (source x hx).2 (spec x hx).2.2)
    have hn : 6 ≤ a x+2 := by exact_mod_cast h
    omega
  have sep (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (ne : x ≠ y) (le : a x ≤ a y) :
      a x + 2 ≤ a y := by
    have h := hg.trans (attachment_separation (spec x hx).1 le (spec y hy).2.1 ne inj step
      (fresh x hx) (fresh y hy) (source x hx).2 (source y hy).2 (spec x hx).2.2 (spec y hy).2.2)
    have hn : 6 ≤ a y-a x+4 := by exact_mod_cast h
    omega
  have last : ∃ x ∈ B, 2*d ≤ a x := by
    by_contra! short
    have h := (packing B a 2 (2*d) (by decide) (by omega) first short sep).1
    omega
  obtain ⟨x,hx,last⟩ := last
  have hj := (spec x hx).2.1
  have ends (i : ℕ) (hi : i < a x+1) : G.Adj x (f i) ↔ i = 0 ∨ i+1 = a x+1 := by
    constructor
    · intro e
      by_cases zero : i = 0
      · exact Or.inl zero
      · have hmin : a x ≤ i := by
          simpa only [a,dif_pos hx] using Nat.find_min' (returns x hx) (show 0 < i ∧ i < m ∧ G.Adj x (f i) from ⟨by omega,by omega,e⟩)
        exact Or.inr (by omega)
    · rintro (rfl|he)
      · exact (source x hx).2
      · have h : i = a x := by omega
        exact h ▸ (spec x hx).2.2
  obtain ⟨c,cm,ci,ca⟩ := Graph133.GirthEquality.close_path_to_cycle G A (a x+1) (by omega) f x
    (fun i hi => mem i (by omega)) (fun i j hi hj' => inj i j (by omega) (by omega))
    (fun i j hi hj' => adj i j (by omega) (by omega)) (source x hx).1
    (fun i hi => fresh x hx i (by omega)) ends
  exact ⟨a x+2,by omega,by omega,c,cm,ci,ca⟩

/-- An endpoint with enough neighbors extends. If every extension already
exceeds the maximum, the endpoint has degree at most d. -/
theorem high_end_extends [DecidableEq V] [DecidableRel G.Adj] (A : Finset V) (m d : ℕ)
    (hd : 2 ≤ d) (hm : 2 ≤ m) (cap : m ≤ 2*d+2) (hg : 6 ≤ G.egirth) (f : ℕ → V)
    (mem : ∀ i < m, f i ∈ A) (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (high : d < (A.filter (G.Adj (f 0))).card) :
    ∃ x ∈ A, G.Adj x (f 0) ∧ (∀ i < m,x ≠ f i) ∧ ∀ i, 0 < i → i < m → ¬G.Adj x (f i) := by
  rcases endpoint_options A 2 m (d+1) (by decide) hm (by omega) (by simpa using hg)
    f mem inj adj (by omega) with free | bad
  · exact free
  · omega


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

theorem core_geometry [Fintype V] [Nontrivial V] (U : Finset V) (d : ℕ)
    (hd : 3 ≤ d) (hg : 6 ≤ G.egirth) (ne : U.Nonempty)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card) :
    ∃ m, 2*d+1 ≤ m ∧ m ≤ G.path ∧
      (∀ (s : ℕ) (f : ℕ → V), (∀ i < s, f i ∈ U) →
        (∀ i j, i < s → j < s → f i = f j → i = j) →
        (∀ i j, i < s → j < s → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m) ∧
      ∃ n, 2*d+2 ≤ n ∧ n ≤ m+1 ∧ ∃ c : ℕ → V, (∀ i < n, c i ∈ U) ∧
        (∀ i j, i < n → j < n → c i = c j → i = j) ∧
        (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
          (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) := by
  have seed := grow_to_bound U 2 d (by decide) (by omega) (by simpa using hg) ne degree
  have order : 2*(d-1)+3 = 2*d+1 := by omega
  rw [order] at seed
  obtain ⟨m,lower,upper,⟨f,mem,inj,adj⟩,maximal⟩ := longest_in_core U (2*d+1) seed
  exact ⟨m,lower,upper,maximal,long_induced_cycle_six U m d hd (by omega) hg f mem inj adj
    (degree _ (mem 0 (by omega))) maximal⟩

theorem max_start_low (U : Finset V) (m d : ℕ) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (cap : m ≤ 2*d+2) (hg : 6 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m)
    (f : ℕ → V) (mem : ∀ i < m, f i ∈ U)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) :
    (U.filter (G.Adj (f 0))).card = d := by
  have least := degree _ (mem 0 (by omega))
  by_contra ne
  obtain ⟨x,hx,h0,fr,cl⟩ := high_end_extends U m d hd hm cap hg f mem inj adj (by omega)
  obtain ⟨q,qm,qi,qa⟩ := extend_order mem inj adj hx h0 fr cl
  have := maximal (m+1) q qm qi qa
  omega

theorem near_max_tail_low (U : Finset V) (m d : ℕ) (hd : 2 ≤ d) (hm : 3 ≤ m)
    (cap : m ≤ 2*d+2) (hg : 6 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i+1 = j ∨ j+1 = i)) → s ≤ m)
    (f : ℕ → V) (mem : ∀ i < m-1, f i ∈ U)
    (inj : ∀ i j, i < m-1 → j < m-1 → f i = f j → i = j)
    (adj : ∀ i j, i < m-1 → j < m-1 → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i))
    (high : (U.filter (G.Adj (f 0))).card ≠ d) : (U.filter (G.Adj (f (m-2)))).card = d := by
  have least := degree _ (mem 0 (by omega))
  obtain ⟨x,hx,h0,fr,cl⟩ := high_end_extends U (m-1) d hd (by omega) (by omega) hg f mem inj adj (by omega)
  obtain ⟨q,qm,qi,qa,tail⟩ := extend_order_with_tail mem inj adj hx h0 fr cl
  have size : m-1+1 = m := by omega
  rw [size] at qm qi qa
  let t := fun i => q (m-1-i)
  have tm (i : ℕ) (hi : i < m) : t i ∈ U := qm _ (by omega)
  have ti (i j : ℕ) (hi : i < m) (hj : j < m) (eq : t i = t j) : i = j := by
    have h := qi (m-1-i) (m-1-j) (by omega) (by omega) eq
    omega
  have ta (i j : ℕ) (hi : i < m) (hj : j < m) : G.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (q _) (q _) ↔ _
    rw [qa _ _ (by omega) (by omega)]
    omega
  have low := max_start_low U m d hd (by omega) cap hg degree maximal t tm ti ta
  have first : t 0 = f (m-2) := by
    change q (m-1-0) = _
    rw [show m-1-0 = m-2+1 by omega,tail]
  rwa [first] at low


end Graph133.Girth

namespace Graph133.GirthSixCycle

open SimpleGraph Finset

/-- Every vertex of an induced cycle begins an induced path containing all
but its predecessor. The opposite endpoint is the vertex two places back. -/
theorem rotate_delete_predecessor {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (n : ℕ) (hn : 3 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ A)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (s : ℕ) (hs : s < n) :
    ∃ f : ℕ → V, (∀ i < n-1, f i ∈ A) ∧
      (∀ i j, i < n-1 → j < n-1 → f i = f j → i = j) ∧
      (∀ i j, i < n-1 → j < n-1 →
        (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) ∧
      f 0 = c s ∧ f (n-2) = c (if 2 ≤ s then s-2 else n+s-2) := by
  let idx (i : ℕ) : ℕ := if s+i < n then s+i else s+i-n
  let f (i : ℕ) : V := c (idx i)
  have hidx (i : ℕ) (hi : i < n-1) : idx i < n := by
    unfold idx
    split <;> omega
  have hindexInj (i j : ℕ) (hi : i < n-1) (hj : j < n-1)
      (e : idx i = idx j) : i = j := by
    by_cases hi' : s+i < n <;> by_cases hj' : s+j < n <;>
      simp [idx,hi',hj'] at e <;> omega
  have hindexAdj (i j : ℕ) (hi : i < n-1) (hj : j < n-1) :
      G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (c (idx i)) (c (idx j)) ↔ _
    rw [hadj _ _ (hidx i hi) (hidx j hj)]
    by_cases hi' : s+i < n <;> by_cases hj' : s+j < n <;>
      simp [idx,hi',hj'] <;> omega
  refine ⟨f,fun i hi => hmem _ (hidx i hi),?_,hindexAdj,?_,?_⟩
  · intro i j hi hj e
    exact hindexInj i j hi hj (hinj _ _ (hidx i hi) (hidx j hj) e)
  · simp [f,idx,hs]
  · by_cases hs2 : 2 ≤ s
    · have hle : ¬ s+(n-2) < n := by omega
      have he : s+(n-2)-n = s-2 := by omega
      simp [f,idx,hs2,hle,he]
    · have hlt : s+(n-2) < n := by omega
      have he : s+(n-2) = n+s-2 := by omega
      change c (if s+(n-2) < n then s+(n-2) else s+(n-2)-n) =
        c (if 2 ≤ s then s-2 else n+s-2)
      rw [if_pos hlt,if_neg hs2,he]

/-- If a high endpoint of an induced cycle-minus-one path forces its
opposite endpoint to be low, and adjacent low vertices are forbidden,
then a large induced cycle cannot exist. Here high means not low. -/
theorem no_high_to_low_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ A)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (low : V → Prop)
    (hNoLowAdjacent : ∀ x y : V, x ∈ A → y ∈ A → G.Adj x y →
      low x → low y → False)
    (hEndpoint : ∀ f : ℕ → V, (∀ i < n-1, f i ∈ A) →
      (∀ i j, i < n-1 → j < n-1 → f i = f j → i = j) →
      (∀ i j, i < n-1 → j < n-1 →
        (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) →
      ¬ low (f 0) → low (f (n-2))) : False := by
  classical
  have backward (s : ℕ) (hs : s < n) (hs2 : 2 ≤ s) :
      ¬ low (c s) → low (c (s-2)) := by
    intro h
    obtain ⟨f,hfmem,hfinj,hfadj,hstart,hend⟩ :=
      rotate_delete_predecessor G A n (by omega) c hmem hinj hadj s hs
    have hhigh : ¬ low (f 0) := by rw [hstart]; exact h
    have hl := hEndpoint f hfmem hfinj hfadj hhigh
    rw [hend,if_pos hs2] at hl
    exact hl
  have interior_high (i : ℕ) (hi0 : 0 < i) (hi : i+1 < n) : ¬ low (c i) := by
    intro hLow
    have hprev : G.Adj (c (i-1)) (c i) :=
      (hadj (i-1) i (by omega) (by omega)).mpr (Or.inl (by omega))
    have hnext : G.Adj (c i) (c (i+1)) :=
      (hadj i (i+1) (by omega) hi).mpr (Or.inl rfl)
    have hHighPrev : ¬ low (c (i-1)) := fun h =>
      hNoLowAdjacent _ _ (hmem _ (by omega)) (hmem _ (by omega)) hprev h hLow
    have hHighNext : ¬ low (c (i+1)) := fun h =>
      hNoLowAdjacent _ _ (hmem _ (by omega)) (hmem _ hi) hnext hLow h
    have backwards := backward (i+1) hi (by omega) hHighNext
    have hEq : i+1-2 = i-1 := by omega
    rw [hEq] at backwards
    exact hHighPrev backwards
  have hHighOne := interior_high 1 (by omega) (by omega)
  have hHighThree := interior_high 3 (by omega) (by omega)
  exact hHighOne (backward 3 (by omega) (by omega) hHighThree)


/-- The image of an induced cycle is nonempty, lies in its ambient set,
and each of its vertices has exactly two neighbors within the image. -/
theorem cycle_image_degree_two {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ A)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
        (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) :
    let C := (Finset.range n).image c
    C.Nonempty ∧ C ⊆ A ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2 := by
  classical
  let C := (range n).image c
  change C.Nonempty ∧ C ⊆ A ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2
  refine ⟨⟨c 0,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hmem i (mem_range.mp hi)
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hi' : i < n := mem_range.mp hi
    let prev := if i = 0 then n-1 else i-1
    let next := if i+1 < n then i+1 else 0
    have hp : prev < n := by
      unfold prev
      split <;> omega
    have hq : next < n := by
      unfold next
      split <;> omega
    have hpq : prev ≠ next := by
      unfold prev next
      split <;> split <;> omega
    have hpair : c prev ≠ c next := fun e => hpq (hinj _ _ hp hq e)
    have hneighbor (j : ℕ) (hj : j < n) :
        G.Adj (c i) (c j) ↔ j = prev ∨ j = next := by
      rw [hadj i j hi' hj]
      unfold prev next
      split <;> split <;> omega
    have heq : C.filter (G.Adj (c i)) = {c prev,c next} := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvC,hvAdj⟩ := mem_filter.mp hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hvC
        rcases (hneighbor j (mem_range.mp hj)).mp hvAdj with rfl | rfl <;> simp
      · intro hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_filter.mpr ⟨mem_image.mpr ⟨prev,mem_range.mpr hp,rfl⟩,
            (hneighbor prev hp).mpr (Or.inl rfl)⟩
        · exact mem_filter.mpr ⟨mem_image.mpr ⟨next,mem_range.mpr hq,rfl⟩,
            (hneighbor next hq).mpr (Or.inr rfl)⟩
    rw [heq]
    simp [hpair]

end Graph133.GirthSixCycle

namespace Graph133.Girth

open SimpleGraph Finset Graph133.RadiusThreeDensity Graph133.GirthSixCycle
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V}

/-- At girth at least six and path order at least seven, average degree
cannot exceed the path order minus three. -/
theorem girth_six_degree_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    [DecidableRel G.Adj] (gap : 7 ≤ G.path) (hg : 6 ≤ G.egirth) :
    2*Nat.card G.edgeSet ≤ (G.path-3)*Fintype.card V := by
  classical
  by_contra! dense
  let k := G.path-3
  let d := k/2+1
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hp : G.path = k+3 := by dsimp [k]; omega
  have parity : k = 2*(d-1) ∨ k = 2*d-1 := by
    dsimp [d]
    omega
  have hdense : k*Fintype.card V < 2*Nat.card G.edgeSet := dense
  obtain ⟨U,hU,hexcess,hminimal,hdegree⟩ := exists_minimal_core G k hdense
  have degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card := hdegree
  obtain ⟨m,hmLower,hmUpper,maximal,n,hnLower,hnUpper,c,cmem,cinj,cadj⟩ :=
    core_geometry U d (by omega) hg hU degree
  have cap : m ≤ 2*d+2 := by rcases parity with h | h <;> omega
  have hn8 : 8 ≤ n := by omega
  have allLow (hnm : n = m+1) (i : ℕ) (hi : i < n) :
      (U.filter (G.Adj (c i))).card = d := by
    obtain ⟨f,fmem,finj,fadj,hstart,_⟩ :=
      rotate_delete_predecessor G U n (by omega) c cmem cinj cadj i hi
    have he : n-1 = m := by omega
    rw [he] at fmem finj fadj
    have hl := max_start_low U m d (by omega) (by omega) cap hg
      degree maximal f fmem finj fadj
    rwa [hstart] at hl
  rcases parity with even | odd
  · have hnm : n = m+1 := by omega
    let C := (Finset.range n).image c
    have hCprops := cycle_image_degree_two G U n hn8 c cmem cinj cadj
    change C.Nonempty ∧ C ⊆ U ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2 at hCprops
    obtain ⟨hne,hsub,hdegC⟩ := hCprops
    have hdegU (v : V) (hv : v ∈ C) : (U.filter (G.Adj v)).card = d := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact allLow hnm i (Finset.mem_range.mp hi)
    rw [even] at hexcess hminimal
    exact minimal_even_excess_no_regular_cycle G d (by omega) U C hexcess
      hminimal hsub hne hdegU hdegC
  · rw [odd] at hexcess hminimal
    have noadj := minimal_odd_excess_no_adjacent_lows G d (by omega)
      U hexcess hminimal
    by_cases hnm : n = m+1
    · have h01 : G.Adj (c 0) (c 1) := (cadj 0 1 (by omega) (by omega)).mpr (by omega)
      exact noadj (c 0) (cmem 0 (by omega)) (c 1) (cmem 1 (by omega)) h01
        (allLow hnm 0 (by omega)) (allLow hnm 1 (by omega))
    · have hnEq : n = m := by omega
      apply no_high_to_low_cycle G U n hn8 c cmem cinj cadj
        (fun v => (U.filter (G.Adj v)).card = d)
      · intro x y hx hy hxy hdx hdy
        exact noadj x hx y hy hxy hdx hdy
      · intro f fmem finj fadj high
        rw [hnEq] at fmem finj fadj ⊢
        exact near_max_tail_low U m d (by omega) (by omega) cap hg
          degree maximal f fmem finj fadj high

end Graph133.Girth

end Graph133RadiusThreeH3R1H2R1Support

namespace Graph133RadiusThreeH3R1H2R1Support

namespace Graph133.RadiusThreeDensity

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Odd-gap specialization: the selected nonempty core has minimum degree at least δ,
    and no adjacent pair can both have degree δ inside it. -/
lemma exists_minimal_odd_core [Fintype V] (δ : ℕ) (hδ : 0 < δ)
    (hd : (2*δ-1)*Fintype.card V < 2*Nat.card G.edgeSet) :
    ∃ U : Finset V, U.Nonempty ∧
      (∀ v ∈ U, δ ≤ (U.filter (G.Adj v)).card) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
        (U.filter (G.Adj x)).card = δ → (U.filter (G.Adj y)).card = δ → False) := by
  obtain ⟨U, hu, he, hm, hdegree⟩ := exists_minimal_core G (2*δ-1) hd
  have hhalf : (2*δ-1)/2+1 = δ := by omega
  rw [hhalf] at hdegree
  exact ⟨U, hu, hdegree, minimal_odd_excess_no_adjacent_lows G δ hδ U he hm⟩

end Graph133.RadiusThreeDensity

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

theorem cycle_rotate (n : ℕ) (hn : 3 ≤ n) (c : ℕ → V) (s : ℕ) (hs : s < n)
    (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) :
    let rot := fun i => if s+i < n then s+i else s+i-n
    (rot 0 = s) ∧ (∀ i < n, rot i < n) ∧ (∀ i j, i < n → j < n → c (rot i) = c (rot j) → i = j) ∧
    (∀ i j, i < n → j < n → (G.Adj (c (rot i)) (c (rot j)) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) := by
  let rot := fun i => if s+i < n then s+i else s+i-n
  have bound (i : ℕ) (hi : i < n) : rot i < n := by
    dsimp [rot]
    split <;> omega
  refine ⟨by simp [hs],bound,?_,?_⟩
  · intro i j hi hj e
    have h := inj (rot i) (rot j) (bound i hi) (bound j hj) e
    by_cases a : s+i < n <;> by_cases b : s+j < n <;> simp [rot,a,b] at h <;> omega
  · intro i j hi hj
    change G.Adj (c (rot i)) (c (rot j)) ↔ _
    rw [adj _ _ (bound i hi) (bound j hj)]
    by_cases a : s+i < n <;> by_cases b : s+j < n <;> simp [rot,a,b] <;> omega

theorem cycle_reverse_steps (n : ℕ) (hn : 3 ≤ n) (c : ℕ → V)
    (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n))) :
    let r := fun i => if i = 0 then 0 else n-i
    (∀ i < n, r i < n) ∧ (∀ i j, i < n → j < n → c (r i) = c (r j) → i = j) ∧
    (∀ i, i+1 < n → G.Adj (c (r i)) (c (r (i+1)))) := by
  let r := fun i => if i = 0 then 0 else n-i
  have bound (i : ℕ) (hi : i < n) : r i < n := by
    dsimp [r]
    split <;> omega
  refine ⟨bound,?_,?_⟩
  · intro i j hi hj e
    have h := inj (r i) (r j) (bound i hi) (bound j hj) e
    by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp [r,a,b] at h <;> omega
  · intro i hi
    change G.Adj (c (r i)) (c (r (i+1)))
    apply (adj _ _ (bound i (by omega)) (bound _ hi)).mpr
    by_cases a : i = 0 <;> simp [r,a] <;> omega

theorem cycle_one_contact_bounds (n : ℕ) (hn : 3 ≤ n) (hg : 6 ≤ G.egirth)
    (c : ℕ → V) (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (x : V) (fresh : ∀ i < n, x ≠ c i) (start : G.Adj x (c 0))
    (i : ℕ) (pos : 0 < i) (hi : i < n) (hit : G.Adj x (c i)) : 4 ≤ i ∧ i+4 ≤ n := by
  have depth (f : ℕ → V) (fi : ∀ i j, i < n → j < n → f i = f j → i = j)
      (fs : ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) (fr : ∀ i < n, x ≠ f i)
      (at0 : G.Adj x (f 0)) (j : ℕ) (jp : 0 < j) (jn : j < n) (e : G.Adj x (f j)) : 4 ≤ j := by
    have h := hg.trans (attachment_depth jp jn fi fs fr at0 e)
    have bound : 6 ≤ j+2 := by exact_mod_cast h
    omega
  have step (j : ℕ) (hj : j+1 < n) := (adj j (j+1) (by omega) hj).mpr (Or.inl rfl)
  have lo := depth c inj step fresh start i pos hi hit
  let r := fun j => if j = 0 then 0 else n-j
  obtain ⟨rb,ri,rs⟩ := cycle_reverse_steps n hn c inj adj
  have rz : r 0 = 0 := by simp [r]
  have rt : r (n-i) = i := by dsimp [r]; split <;> omega
  have up := depth (fun j => c (r j)) ri rs (fun j hj => fresh _ (rb j hj))
    (rz ▸ start) (n-i) (by omega) (by omega) (by rw [rt]; exact hit)
  omega

theorem cycle_two_contact_bounds (n : ℕ) (hn : 3 ≤ n) (hg : 6 ≤ G.egirth)
    (c : ℕ → V) (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (x y : V) (xf : ∀ i < n, x ≠ c i) (yf : ∀ i < n, y ≠ c i)
    (start : G.Adj x (c 0)) (edge : G.Adj y x)
    (i : ℕ) (hi : i < n) (hit : G.Adj y (c i)) : 3 ≤ i ∧ i+3 ≤ n := by
  have depth (f : ℕ → V) (fi : ∀ i j, i < n → j < n → f i = f j → i = j)
      (fs : ∀ i, i+1 < n → G.Adj (f i) (f (i+1))) (fx : ∀ i < n, x ≠ f i)
      (fy : ∀ i < n, y ≠ f i) (at0 : G.Adj x (f 0)) (j : ℕ) (jn : j < n)
      (e : G.Adj y (f j)) : 3 ≤ j := by
    have h := hg.trans (attachment_depth (j := j+1) (by omega) (show j+1 < n+1 by omega)
      (inj_prepend fi fx) (step_prepend at0 fs) (fresh_prepend edge.ne fy) edge e)
    have bound : 6 ≤ j+1+2 := by exact_mod_cast h
    omega
  have step (j : ℕ) (hj : j+1 < n) := (adj j (j+1) (by omega) hj).mpr (Or.inl rfl)
  have lo := depth c inj step xf yf start i hi hit
  let r := fun j => if j = 0 then 0 else n-j
  obtain ⟨rb,ri,rs⟩ := cycle_reverse_steps n hn c inj adj
  have rz : r 0 = 0 := by simp [r]
  have rt : r (n-i) = i := by dsimp [r]; split <;> omega
  have up := depth (fun j => c (r j)) ri rs (fun j hj => xf _ (rb j hj)) (fun j hj => yf _ (rb j hj))
    (rz ▸ start) (n-i) (by omega) (by rw [rt]; exact hit)
  omega

theorem cycle_two_contacts_separated (n : ℕ) (hg : 6 ≤ G.egirth)
    (c : ℕ → V) (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (step : ∀ i, i+1 < n → G.Adj (c i) (c (i+1)))
    (x y z : V) (xf : ∀ i < n, x ≠ c i) (yf : ∀ i < n, y ≠ c i) (zf : ∀ i < n, z ≠ c i)
    (start : G.Adj x (c 0)) (ey : G.Adj y x) (ez : G.Adj z x) (ne : y ≠ z)
    (i j : ℕ) (ij : i ≤ j) (hj : j < n) (yi : G.Adj y (c i)) (zj : G.Adj z (c j)) : i+2 ≤ j := by
  have h := hg.trans (attachment_separation (j := i+1) (l := j+1) (by omega) (by omega)
    (show j+1 < n+1 by omega) ne (inj_prepend inj xf) (step_prepend start step)
    (fresh_prepend ey.ne yf) (fresh_prepend ez.ne zf) ey ez yi zj)
  have bound : 6 ≤ j+1-(i+1)+4 := by exact_mod_cast h
  omega


end Graph133.Girth

namespace Graph133.Girth

open Finset

/-- Equality in the girth-six contact packing leaves exactly the first two odd
    contact indices, each with its own vertex and no additional contacts. -/
theorem six_contacts {V : Type*} [DecidableEq V] (d : ℕ) (B : Finset V)
    (hit : V → ℕ → Prop) (hd : 3 ≤ d) (hcard : d-1 ≤ B.card)
    (hex : ∀ x ∈ B, ∃ i, hit x i)
    (hbound : ∀ x ∈ B, ∀ i, hit x i → 3 ≤ i ∧ i ≤ 2*d-1)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ i j, hit x i → hit y j → i ≤ j → i+2 ≤ j) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ (∀ i, hit x i ↔ i=3) ∧ (∀ i, hit y i ↔ i=5) := by
  classical
  let idx (x : V) := if hx : x ∈ B then Classical.choose (hex x hx) else 0
  have hidx (x : V) (hx : x ∈ B) : hit x (idx x) := by
    simpa only [idx, dif_pos hx] using Classical.choose_spec (hex x hx)
  let P : Finset (V × ℕ) := B ×ˢ range 2
  let f : V × ℕ → ℕ := fun z => idx z.1 + z.2
  let I : Finset ℕ := Ico 3 (2*d+1)
  have hf : Set.InjOn f (↑P : Set (V × ℕ)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy h
    change (x,a) ∈ P at hx
    change (y,b) ∈ P at hy
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hx
    obtain ⟨hyB, hb⟩ := Finset.mem_product.mp hy
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change idx x+a = idx y+b at h
    by_cases e : x = y
    · subst y
      have eab : a = b := by omega
      subst b
      rfl
    · rcases le_total (idx x) (idx y) with hxy | hyx
      · have := hsep x hxB y hyB e (idx x) (idx y) (hidx x hxB) (hidx y hyB) hxy
        omega
      · have := hsep y hyB x hxB (Ne.symm e) (idx y) (idx x) (hidx y hyB) (hidx x hxB) hyx
        omega
  have hs : P.image f ⊆ I := by
    intro q hq
    obtain ⟨⟨x,a⟩, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hz
    have ha' := Finset.mem_range.mp ha
    obtain ⟨hl, hh⟩ := hbound x hxB (idx x) (hidx x hxB)
    change idx x+a ∈ Ico 3 (2*d+1)
    rw [Finset.mem_Ico]
    omega
  have hP : P.card = B.card*2 := by simp [P]
  have hI : I.card = 2*d-2 := by
    change (Ico 3 (2*d+1)).card = 2*d-2
    rw [Nat.card_Ico]
    omega
  have hC : (P.image f).card = B.card*2 := (Finset.card_image_iff.mpr hf).trans hP
  have heq : P.image f = I := Finset.eq_of_subset_of_card_le hs (by omega)
  have cover (t : ℕ) (htl : 3 ≤ t) (hth : t ≤ 2*d) :
      ∃ x ∈ B, ∃ a < 2, idx x+a=t := by
    have ht : t ∈ I := by
      change t ∈ Ico 3 (2*d+1)
      rw [Finset.mem_Ico]
      omega
    rw [← heq] at ht
    obtain ⟨⟨x,a⟩, hz, hxa⟩ := Finset.mem_image.mp ht
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hz
    exact ⟨x, hxB, a, Finset.mem_range.mp ha, hxa⟩
  have hsingle : ∀ x ∈ B, ∀ i, hit x i ↔ i = idx x := by
    intro x hx i
    constructor
    · intro hi
      obtain ⟨hli,hui⟩ := hbound x hx i hi
      obtain ⟨u, hu, a, ha, hea⟩ := cover i hli (by omega)
      obtain ⟨v, hv, b, hb, heb⟩ := cover (i+1) (by omega) (by omega)
      have hue : u=x := by
        by_contra hne
        have hstep := hsep u hu x hx hne (idx u) i (hidx u hu) hi (by omega)
        omega
      have hve : v=x := by
        by_contra hne
        rcases le_total (idx v) i with hvi | hiv
        · have hstep := hsep v hv x hx hne (idx v) i (hidx v hv) hi hvi
          omega
        · have hstep := hsep x hx v hv (Ne.symm hne) i (idx v) hi (hidx v hv) hiv
          omega
      rw [hue] at hea
      rw [hve] at heb
      omega
    · rintro rfl
      exact hidx x hx
  obtain ⟨x, hx, a, ha, hxa⟩ := cover 3 (by omega) (by omega)
  have hx3 : idx x=3 := by
    have := (hbound x hx (idx x) (hidx x hx)).1
    omega
  obtain ⟨y, hy, b, hb, hyb⟩ := cover 5 (by omega) (by omega)
  have hne : x ≠ y := by
    intro e
    rw [← e] at hyb
    omega
  have hy5 : idx y=5 := by
    have := hsep x hx y hy hne (idx x) (idx y) (hidx x hx) (hidx y hy) (by omega)
    omega
  exact ⟨x, hx, y, hy, hne, by simpa only [hx3] using hsingle x hx,
    by simpa only [hy5] using hsingle y hy⟩

end Graph133.Girth

namespace Graph133.GirthSixDetours

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

/-- Prepend an explicitly specified new endpoint to an induced path. -/
theorem prepend_explicit {A : Finset V} {m : ℕ} {f : ℕ → V} {x : V}
    (mem : ∀ i < m, f i ∈ A)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m →
      (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i))
    (hx : x ∈ A) (h0 : G.Adj x (f 0))
    (fresh : ∀ i < m, x ≠ f i)
    (clear : ∀ i, 0 < i → i < m → ¬G.Adj x (f i)) :
    let q := fun i => Nat.casesOn i x f
    (∀ i < m+1, q i ∈ A) ∧
    (∀ i j, i < m+1 → j < m+1 → q i = q j → i = j) ∧
    (∀ i j, i < m+1 → j < m+1 →
      (G.Adj (q i) (q j) ↔ i+1=j ∨ j+1=i)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_|i) hi
    · exact hx
    · exact mem i (by omega)
  · rintro (_|i) (_|j) hi hj h
    · rfl
    · exact False.elim (fresh j (by omega) h)
    · exact False.elim (fresh i (by omega) h.symm)
    · exact congrArg Nat.succ (inj i j (by omega) (by omega) h)
  · rintro (_|i) (_|j) hi hj
    · simp
    · change G.Adj x (f j) ↔ _
      by_cases z : j = 0
      · simp [z,h0]
      · simp [z,clear j (by omega) (by omega)]
    · change G.Adj (f i) x ↔ _
      by_cases z : i = 0
      · simp [z,h0.symm]
      · have hn : ¬G.Adj (f i) x :=
          fun h => clear i (by omega) (by omega) h.symm
        simp [z,hn]
    · change G.Adj (f i) (f j) ↔ _
      rw [adj i j (by omega) (by omega)]
      omega

/-- Rotate the cycle while retaining index witnesses for every path vertex. -/
theorem rotate_inside {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (n : ℕ) (hn : 3 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ U)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨
        (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))
    (s : ℕ) (hs : s < n) :
    ∃ f : ℕ → V, (∀ i < n-1, f i ∈ U) ∧
      (∀ i j, i < n-1 → j < n-1 → f i = f j → i = j) ∧
      (∀ i j, i < n-1 → j < n-1 →
        (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) ∧
      f 0 = c s ∧ f (n-2) = c (if 2 ≤ s then s-2 else n+s-2) ∧
      (∀ i < n-1, ∃ j < n, f i = c j) := by
  let idx (i : ℕ) : ℕ := if s+i < n then s+i else s+i-n
  let f (i : ℕ) : V := c (idx i)
  have hidx (i : ℕ) (hi : i < n-1) : idx i < n := by
    unfold idx
    split <;> omega
  have hindexInj (i j : ℕ) (hi : i < n-1) (hj : j < n-1)
      (e : idx i = idx j) : i = j := by
    by_cases hi' : s+i < n <;> by_cases hj' : s+j < n <;>
      simp [idx,hi',hj'] at e <;> omega
  have hindexAdj (i j : ℕ) (hi : i < n-1) (hj : j < n-1) :
      G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i := by
    change G.Adj (c (idx i)) (c (idx j)) ↔ _
    rw [hadj _ _ (hidx i hi) (hidx j hj)]
    by_cases hi' : s+i < n <;> by_cases hj' : s+j < n <;>
      simp [idx,hi',hj'] <;> omega
  refine ⟨f,fun i hi => hmem _ (hidx i hi),?_,hindexAdj,?_,?_,?_⟩
  · intro i j hi hj e
    exact hindexInj i j hi hj (hinj _ _ (hidx i hi) (hidx j hj) e)
  · simp [f,idx,hs]
  · by_cases hs2 : 2 ≤ s
    · have hle : ¬ s+(n-2) < n := by omega
      have he : s+(n-2)-n = s-2 := by omega
      simp [f,idx,hs2,hle,he]
    · have hlt : s+(n-2) < n := by omega
      have he : s+(n-2) = n+s-2 := by omega
      change c (if s+(n-2) < n then s+(n-2) else s+(n-2)-n) =
        c (if 2 ≤ s then s-2 else n+s-2)
      rw [if_pos hlt,if_neg hs2,he]
  · intro i hi
    exact ⟨idx i,hidx i hi,rfl⟩

/-- Two nonadjacent private cycle neighbors at vertices two steps apart
cannot coexist when the cycle order is an upper bound for induced paths. -/
theorem two_away_private_detour [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ U)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨
        (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))
    (s : ℕ) (hs2 : 2 ≤ s) (hs : s < n)
    (maximal : ∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) →
      (∀ i j, i < k → j < k → f i = f j → i = j) →
      (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) →
      k ≤ n)
    (x y : V) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hxn : ∀ i < n, x ≠ c i) (hyn : ∀ i < n, y ≠ c i)
    (contactX : ∀ i < n, G.Adj x (c i) ↔ i = s)
    (contactY : ∀ i < n, G.Adj y (c i) ↔ i = s-2)
    (noxy : ¬G.Adj x y) : False := by
  obtain ⟨f,fm,fi,fa,fs,fe,fw⟩ :=
    rotate_inside G U n (by omega) c hmem hinj hadj s hs
  rw [if_pos hs2] at fe
  have x0 : G.Adj x (f 0) := by rw [fs]; exact (contactX s hs).mpr rfl
  have xf (i : ℕ) (hi : i < n-1) : x ≠ f i := by
    obtain ⟨j,hj,e⟩ := fw i hi
    rw [e]
    exact hxn j hj
  have xc (i : ℕ) (hi0 : 0 < i) (hi : i < n-1) : ¬G.Adj x (f i) := by
    obtain ⟨j,hj,e⟩ := fw i hi
    intro h
    rw [e] at h
    have js := (contactX j hj).mp h
    have eq : f i = f 0 := by rw [e,js,fs]
    have := fi i 0 hi (by omega) eq
    omega
  let q : ℕ → V := fun i => Nat.casesOn i x f
  obtain ⟨qm,qi,qa⟩ := prepend_explicit (G := G) fm fi fa hx x0 xf xc
  have size : n-1+1 = n := by omega
  rw [size] at qm qi qa
  let t : ℕ → V := fun i => q (n-1-i)
  have tm (i : ℕ) (hi : i<n) : t i ∈ U := qm _ (by omega)
  have ti (i j : ℕ) (hi : i<n) (hj : j<n) (eq : t i=t j) : i=j := by
    have := qi (n-1-i) (n-1-j) (by omega) (by omega) eq
    omega
  have ta (i j : ℕ) (hi : i<n) (hj : j<n) :
      G.Adj (t i) (t j) ↔ i+1=j ∨ j+1=i := by
    change G.Adj (q _) (q _) ↔ _
    rw [qa _ _ (by omega) (by omega)]
    omega
  have t0 : t 0 = c (s-2) := by
    change q (n-1-0) = _
    rw [show n-1-0 = n-2+1 by omega]
    exact fe
  have y0 : G.Adj y (t 0) := by rw [t0]; exact (contactY _ (by omega)).mpr rfl
  have tf (i : ℕ) (hi : i<n) :
      t i = x ∨ ∃ j < n, t i = c j := by
    change q (n-1-i) = x ∨ ∃ j < n, q (n-1-i) = c j
    cases h : n-1-i with
    | zero => exact Or.inl rfl
    | succ k =>
      obtain ⟨j,hj,e⟩ := fw k (by omega)
      exact Or.inr ⟨j,hj,e⟩
  have yf (i : ℕ) (hi : i<n) : y ≠ t i := by
    rcases tf i hi with e | ⟨j,hj,e⟩
    · rw [e]; exact hxy.symm
    · rw [e]; exact hyn j hj
  have yc (i : ℕ) (hi0 : 0 < i) (hi : i<n) : ¬G.Adj y (t i) := by
    intro h
    rcases tf i hi with e | ⟨j,hj,e⟩
    · rw [e] at h
      exact noxy h.symm
    · rw [e] at h
      have js := (contactY j hj).mp h
      have eq : t i = t 0 := by rw [e,js,t0]
      have := ti i 0 hi (by omega) eq
      omega
  obtain ⟨pm,pi,pa⟩ := prepend_explicit tm ti ta hy y0 yf yc
  have := maximal (n+1) (fun i => Nat.casesOn i y t) pm pi pa
  omega

/-- A private contact x cannot have an external neighbor y with no cycle
contacts when the cycle order is an upper bound for induced paths. -/
theorem private_tail_detour [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ U)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨
        (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))
    (s : ℕ) (hs : s < n)
    (maximal : ∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) →
      (∀ i j, i < k → j < k → f i = f j → i = j) →
      (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) →
      k ≤ n)
    (x y : V) (hx : x ∈ U) (hy : y ∈ U)
    (hxn : ∀ i < n, x ≠ c i) (hyn : ∀ i < n, y ≠ c i)
    (contactX : ∀ i < n, G.Adj x (c i) ↔ i = s)
    (contactY : ∀ i < n, ¬G.Adj y (c i))
    (hxy : G.Adj x y) : False := by
  obtain ⟨f,fm,fi,fa,fs,_,fw⟩ :=
    rotate_inside G U n (by omega) c hmem hinj hadj s hs
  have x0 : G.Adj x (f 0) := by rw [fs]; exact (contactX s hs).mpr rfl
  have xf (i : ℕ) (hi : i < n-1) : x ≠ f i := by
    obtain ⟨j,hj,e⟩ := fw i hi
    rw [e]
    exact hxn j hj
  have xc (i : ℕ) (hi0 : 0 < i) (hi : i < n-1) : ¬G.Adj x (f i) := by
    obtain ⟨j,hj,e⟩ := fw i hi
    intro h
    rw [e] at h
    have js := (contactX j hj).mp h
    have eq : f i = f 0 := by rw [e,js,fs]
    have := fi i 0 hi (by omega) eq
    omega
  let q : ℕ → V := fun i => Nat.casesOn i x f
  obtain ⟨qm,qi,qa⟩ := prepend_explicit (G := G) fm fi fa hx x0 xf xc
  have size : n-1+1=n := by omega
  rw [size] at qm qi qa
  have y0 : G.Adj y (q 0) := hxy.symm
  have yf (i : ℕ) (hi : i<n) : y ≠ q i := by
    cases i with
    | zero => exact (G.ne_of_adj hxy).symm
    | succ k =>
      obtain ⟨j,hj,e⟩ := fw k (by omega)
      change y ≠ f k
      rw [e]
      exact hyn j hj
  have yc (i : ℕ) (hi0 : 0 < i) (hi : i<n) : ¬G.Adj y (q i) := by
    cases i with
    | zero => omega
    | succ k =>
      obtain ⟨j,hj,e⟩ := fw k (by omega)
      change ¬G.Adj y (f k)
      rw [e]
      exact contactY j hj
  obtain ⟨pm,pi,pa⟩ := prepend_explicit qm qi qa hy y0 yf yc
  have := maximal (n+1) (fun i => Nat.casesOn i y q) pm pi pa
  omega

end Graph133.GirthSixDetours

namespace Graph133.Girth

open Finset

/-- Equality in the girth-six contact packing forces every even contact
    index in the interval, with one vertex per index and no additional contacts. -/
theorem six_even_contacts {V : Type*} [DecidableEq V] (d : ℕ) (B : Finset V)
    (hit : V → ℕ → Prop) (hd : 3 ≤ d) (hcard : d-1 ≤ B.card)
    (hex : ∀ x ∈ B, ∃ i, hit x i)
    (hbound : ∀ x ∈ B, ∀ i, hit x i → 4 ≤ i ∧ i ≤ 2*d)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ i j, hit x i → hit y j → i ≤ j → i+2 ≤ j) :
    B.card = d-1 ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ d → ∃ x ∈ B, ∀ i, hit x i ↔ i=2*j) ∧
      (∀ x ∈ B, ∃ j : ℕ, 2 ≤ j ∧ j ≤ d ∧ ∀ i, hit x i ↔ i=2*j) := by
  classical
  let idx (x : V) := if hx : x ∈ B then Classical.choose (hex x hx) else 0
  have hidx (x : V) (hx : x ∈ B) : hit x (idx x) := by
    simpa only [idx, dif_pos hx] using Classical.choose_spec (hex x hx)
  let P : Finset (V × ℕ) := B ×ˢ range 2
  let f : V × ℕ → ℕ := fun z => idx z.1 + z.2
  let I : Finset ℕ := Ico 4 (2*d+2)
  have hf : Set.InjOn f (↑P : Set (V × ℕ)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy h
    change (x,a) ∈ P at hx
    change (y,b) ∈ P at hy
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hx
    obtain ⟨hyB, hb⟩ := Finset.mem_product.mp hy
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change idx x+a = idx y+b at h
    by_cases e : x = y
    · subst y
      have eab : a = b := by omega
      subst b
      rfl
    · rcases le_total (idx x) (idx y) with hxy | hyx
      · have := hsep x hxB y hyB e (idx x) (idx y) (hidx x hxB) (hidx y hyB) hxy
        omega
      · have := hsep y hyB x hxB (Ne.symm e) (idx y) (idx x) (hidx y hyB) (hidx x hxB) hyx
        omega
  have hs : P.image f ⊆ I := by
    intro q hq
    obtain ⟨⟨x,a⟩, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hz
    have ha' := Finset.mem_range.mp ha
    obtain ⟨hl, hh⟩ := hbound x hxB (idx x) (hidx x hxB)
    change idx x+a ∈ Ico 4 (2*d+2)
    rw [Finset.mem_Ico]
    omega
  have hP : P.card = B.card*2 := by simp [P]
  have hI : I.card = 2*d-2 := by
    change (Ico 4 (2*d+2)).card = 2*d-2
    rw [Nat.card_Ico]
    omega
  have hC : (P.image f).card = B.card*2 := (Finset.card_image_iff.mpr hf).trans hP
  have heq : P.image f = I := Finset.eq_of_subset_of_card_le hs (by omega)
  have cover (t : ℕ) (htl : 4 ≤ t) (hth : t ≤ 2*d+1) :
      ∃ x ∈ B, ∃ a < 2, idx x+a=t := by
    have ht : t ∈ I := by
      change t ∈ Ico 4 (2*d+2)
      rw [Finset.mem_Ico]
      omega
    rw [← heq] at ht
    obtain ⟨⟨x,a⟩, hz, hxa⟩ := Finset.mem_image.mp ht
    obtain ⟨hxB, ha⟩ := Finset.mem_product.mp hz
    exact ⟨x, hxB, a, Finset.mem_range.mp ha, hxa⟩
  have hsingle : ∀ x ∈ B, ∀ i, hit x i ↔ i = idx x := by
    intro x hx i
    constructor
    · intro hi
      obtain ⟨hli,hui⟩ := hbound x hx i hi
      obtain ⟨u, hu, a, ha, hea⟩ := cover i hli (by omega)
      obtain ⟨v, hv, b, hb, heb⟩ := cover (i+1) (by omega) (by omega)
      have hue : u=x := by
        by_contra hne
        have hstep := hsep u hu x hx hne (idx u) i (hidx u hu) hi (by omega)
        omega
      have hve : v=x := by
        by_contra hne
        rcases le_total (idx v) i with hvi | hiv
        · have hstep := hsep v hv x hx hne (idx v) i (hidx v hv) hi hvi
          omega
        · have hstep := hsep x hx v hv (Ne.symm hne) i (idx v) hi (hidx v hv) hiv
          omega
      rw [hue] at hea
      rw [hve] at heb
      omega
    · rintro rfl
      exact hidx x hx
  have hcardEq : B.card = d-1 := by
    have hc := congrArg Finset.card heq
    omega
  have hEven : ∀ j : ℕ, 2 ≤ j → j ≤ d → ∃ x ∈ B, idx x = 2*j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨x,hx,a,ha,hxa⟩ := cover 4 (by omega) (by omega)
      have hlo := (hbound x hx (idx x) (hidx x hx)).1
      exact ⟨x,hx,by omega⟩
    | succ j hj ih =>
      intro hjd
      obtain ⟨x,hx,a,ha,hxa⟩ := cover (2*(j+1)) (by omega) (by omega)
      obtain ⟨y,hy,hyi⟩ := ih (by omega)
      have hne : y ≠ x := by
        intro e
        rw [e] at hyi
        omega
      have hstep := hsep y hy x hx hne (idx y) (idx x) (hidx y hy) (hidx x hx) (by omega)
      exact ⟨x,hx,by omega⟩
  refine ⟨hcardEq, ?_, ?_⟩
  · intro j hj hjd
    obtain ⟨x,hx,hxi⟩ := hEven j hj hjd
    exact ⟨x,hx,by simpa only [hxi] using hsingle x hx⟩
  · intro x hx
    obtain ⟨hlo,hhi⟩ := hbound x hx (idx x) (hidx x hx)
    let j := idx x / 2
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hjd : j ≤ d := by dsimp [j]; omega
    have hflo : 2*j ≤ idx x ∧ idx x < 2*j+2 := by dsimp [j]; omega
    obtain ⟨y,hy,hyi⟩ := hEven j hj hjd
    have hxi : idx x = 2*j := by
      by_contra hn
      have hne : y ≠ x := by
        intro e
        rw [e] at hyi
        exact hn hyi
      have hs := hsep y hy x hx hne (idx y) (idx x) (hidx y hy) (hidx x hx) (by omega)
      omega
    exact ⟨j,hj,hjd,by simpa only [hxi] using hsingle x hx⟩

end Graph133.Girth

namespace Graph133.GirthSixCleanTail

open SimpleGraph Finset

/-- Delete c 1 and place the three exterior vertices around the long arc.
The sole possible nonconsecutive edge in the resulting order is y-z. -/
theorem clean_tail_bridge {V : Type} (G : SimpleGraph V)
    (U : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (mem : ∀ i < n, c i ∈ U)
    (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨
        (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))
    (x y z : V) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (xf : ∀ i < n, x ≠ c i) (yf : ∀ i < n, y ≠ c i)
    (zf : ∀ i < n, z ≠ c i) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (exy : G.Adj x y) (nxz : ¬ G.Adj x z)
    (cx : ∀ i < n, G.Adj x (c i) ↔ i=0)
    (cy : ∀ i < n, ¬ G.Adj y (c i))
    (cz : ∀ i < n, G.Adj z (c i) ↔ i=2) :
    ∃ f : ℕ → V, (∀ i < n+2, f i ∈ U) ∧
      (∀ i j, i < n+2 → j < n+2 → f i = f j → i = j) ∧
      ((G.Adj y z ∧ (∀ i j, i < n+2 → j < n+2 →
        (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i ∨
          (i=0 ∧ j+1=n+2) ∨ (j=0 ∧ i+1=n+2)))) ∨
       (¬ G.Adj y z ∧ (∀ i j, i < n+2 → j < n+2 →
        (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)))) := by
  let idx (i : ℕ) := if i=2 then 0 else n+2-i
  let f (i : ℕ) : V :=
    if i=0 then y else if i=1 then x else if i=n+1 then z else c (idx i)
  have f0 : f 0 = y := by simp [f]
  have f1 : f 1 = x := by simp [f]
  have hnz : n ≠ 0 := by omega
  have fl : f (n+1) = z := by
    simp [f,hnz]
  have arc (i : ℕ) (hi : 2 ≤ i) (hu : i ≤ n) : f i = c (idx i) := by
    simp [f,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ n+1 by omega]
  have casesIndex (i : ℕ) (hi : i < n+2) :
      i=0 ∨ i=1 ∨ i=n+1 ∨ (2 ≤ i ∧ i ≤ n) := by omega
  have ib (i : ℕ) (hi : 2 ≤ i) (hu : i ≤ n) : idx i < n := by
    unfold idx
    split <;> omega
  have ii (i j : ℕ) (hi : 2 ≤ i) (hu : i ≤ n)
      (hj : 2 ≤ j) (hv : j ≤ n) (e : idx i = idx j) : i=j := by
    by_cases a : i=2 <;> by_cases b : j=2 <;> simp [idx,a,b] at e <;> omega
  have ia (i j : ℕ) (hi : 2 ≤ i) (hu : i ≤ n)
      (hj : 2 ≤ j) (hv : j ≤ n) :
      G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i := by
    rw [arc i hi hu,arc j hj hv,adj _ _ (ib i hi hu) (ib j hj hv)]
    by_cases a : i=2 <;> by_cases b : j=2 <;> simp [idx,a,b] <;> omega
  have yIndex (i : ℕ) (hi : i < n+2) (e : f i = y) : i=0 := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · rfl
    · exact False.elim (xy (f1 ▸ e))
    · exact False.elim (yz (fl ▸ e).symm)
    · rw [arc i ha hb] at e
      exact False.elim (yf _ (ib i ha hb) e.symm)
  have xIndex (i : ℕ) (hi : i < n+2) (e : f i = x) : i=1 := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · exact False.elim (xy (f0 ▸ e).symm)
    · rfl
    · exact False.elim (xz (fl ▸ e).symm)
    · rw [arc i ha hb] at e
      exact False.elim (xf _ (ib i ha hb) e.symm)
  have zIndex (i : ℕ) (hi : i < n+2) (e : f i = z) : i=n+1 := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · exact False.elim (yz (f0 ▸ e))
    · exact False.elim (xz (f1 ▸ e))
    · rfl
    · rw [arc i ha hb] at e
      exact False.elim (zf _ (ib i ha hb) e.symm)
  have fm (i : ℕ) (hi : i < n+2) : f i ∈ U := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · rw [f0]; exact hy
    · rw [f1]; exact hx
    · rw [fl]; exact hz
    · rw [arc i ha hb]; exact mem _ (ib i ha hb)
  have fi (i j : ℕ) (hi : i < n+2) (hj : j < n+2)
      (e : f i = f j) : i=j := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · exact (yIndex j hj (e.symm.trans f0)).symm
    · exact (xIndex j hj (e.symm.trans f1)).symm
    · exact (zIndex j hj (e.symm.trans fl)).symm
    · have ja : 2 ≤ j ∧ j ≤ n := by
        rcases casesIndex j hj with rfl | rfl | rfl | hj'
        · have := yIndex i hi (e.trans f0)
          omega
        · have := xIndex i hi (e.trans f1)
          omega
        · have := zIndex i hi (e.trans fl)
          omega
        · exact hj'
      rw [arc i ha hb,arc j ja.1 ja.2] at e
      exact ii i j ha hb ja.1 ja.2
        (inj _ _ (ib i ha hb) (ib j ja.1 ja.2) e)
  have yAdj (i : ℕ) (hi : i < n+2) :
      G.Adj y (f i) ↔ i=1 ∨ (G.Adj y z ∧ i=n+1) := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · simp [f0]
    · simp [f1,exy.symm]
    · simp [fl,hnz]
    · rw [arc i ha hb]
      simp [cy _ (ib i ha hb),show i ≠ 1 by omega,show i ≠ n+1 by omega]
  have xAdj (i : ℕ) (hi : i < n+2) :
      G.Adj x (f i) ↔ i=0 ∨ i=2 := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · simp [f0,exy]
    · simp [f1]
    · simp [fl,nxz,show n+1 ≠ 2 by omega]
    · rw [arc i ha hb,cx _ (ib i ha hb)]
      unfold idx
      split <;> omega
  have zAdj (i : ℕ) (hi : i < n+2) :
      G.Adj z (f i) ↔ i=n ∨ (G.Adj y z ∧ i=0) := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · rw [f0,G.adj_comm]
      simp [show 0 ≠ n by omega]
    · simp [f1,show ¬ G.Adj z x from fun h => nxz h.symm,show 1 ≠ n by omega]
    · simp [fl]
    · rw [arc i ha hb,cz _ (ib i ha hb)]
      unfold idx
      split <;> omega
  have geom (i j : ℕ) (hi : i < n+2) (hj : j < n+2) :
      G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i ∨
        (G.Adj y z ∧ ((i=0 ∧ j+1=n+2) ∨ (j=0 ∧ i+1=n+2))) := by
    rcases casesIndex i hi with rfl | rfl | rfl | ⟨ha,hb⟩
    · rw [f0,yAdj j hj]
      by_cases h : G.Adj y z
      · simp [h]; omega
      · simp [h]; omega
    · rw [f1,xAdj j hj]
      omega
    · rw [fl,zAdj j hj]
      by_cases h : G.Adj y z
      · simp [h]; omega
      · simp [h]; omega
    · rcases casesIndex j hj with rfl | rfl | rfl | ⟨ja,jb⟩
      · rw [f0,G.adj_comm,yAdj i hi]
        omega
      · rw [f1,G.adj_comm,xAdj i hi]
        omega
      · rw [fl,G.adj_comm,zAdj i hi]
        omega
      · rw [ia i j ha hb ja jb]
        omega
  refine ⟨f,fm,fi,?_⟩
  by_cases h : G.Adj y z
  · exact Or.inl ⟨h,fun i j hi hj => by simpa [h] using geom i j hi hj⟩
  · exact Or.inr ⟨h,fun i j hi hj => by simpa [h] using geom i j hi hj⟩

end Graph133.GirthSixCleanTail

namespace Graph133.GirthSixTwoAwayPath

open SimpleGraph Finset Graph133.GirthSixDetours

variable {V : Type}

/-- The two external private attachments become the endpoints of an
induced path of order n+1 after omitting the intervening cycle vertex. -/

theorem two_away_private_path [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (n : ℕ) (hn : 8 ≤ n) (c : ℕ → V)
    (hmem : ∀ i < n, c i ∈ U)
    (hinj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (hadj : ∀ i j, i < n → j < n →
      (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨
        (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))
    (s : ℕ) (hs2 : 2 ≤ s) (hs : s < n)
    (x y : V) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hxn : ∀ i < n, x ≠ c i) (hyn : ∀ i < n, y ≠ c i)
    (contactX : ∀ i < n, G.Adj x (c i) ↔ i = s)
    (contactY : ∀ i < n, G.Adj y (c i) ↔ i = s-2)
    (noxy : ¬G.Adj x y) :
    ∃ f : ℕ → V, (∀ i < n+1, f i ∈ U) ∧
      (∀ i j, i < n+1 → j < n+1 → f i = f j → i = j) ∧
      (∀ i j, i < n+1 → j < n+1 →
        (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) ∧
      f 0 = y ∧ f n = x := by
  obtain ⟨f,fm,fi,fa,fs,fe,fw⟩ :=
    rotate_inside G U n (by omega) c hmem hinj hadj s hs
  rw [if_pos hs2] at fe
  have x0 : G.Adj x (f 0) := by rw [fs]; exact (contactX s hs).mpr rfl
  have xf (i : ℕ) (hi : i < n-1) : x ≠ f i := by
    obtain ⟨j,hj,e⟩ := fw i hi
    rw [e]
    exact hxn j hj
  have xc (i : ℕ) (hi0 : 0 < i) (hi : i < n-1) : ¬G.Adj x (f i) := by
    obtain ⟨j,hj,e⟩ := fw i hi
    intro h
    rw [e] at h
    have js := (contactX j hj).mp h
    have eq : f i = f 0 := by rw [e,js,fs]
    have := fi i 0 hi (by omega) eq
    omega
  let q : ℕ → V := fun i => Nat.casesOn i x f
  obtain ⟨qm,qi,qa⟩ := prepend_explicit (G := G) fm fi fa hx x0 xf xc
  have size : n-1+1 = n := by omega
  rw [size] at qm qi qa
  let t : ℕ → V := fun i => q (n-1-i)
  have tm (i : ℕ) (hi : i<n) : t i ∈ U := qm _ (by omega)
  have ti (i j : ℕ) (hi : i<n) (hj : j<n) (eq : t i=t j) : i=j := by
    have := qi (n-1-i) (n-1-j) (by omega) (by omega) eq
    omega
  have ta (i j : ℕ) (hi : i<n) (hj : j<n) :
      G.Adj (t i) (t j) ↔ i+1=j ∨ j+1=i := by
    change G.Adj (q _) (q _) ↔ _
    rw [qa _ _ (by omega) (by omega)]
    omega
  have t0 : t 0 = c (s-2) := by
    change q (n-1-0) = _
    rw [show n-1-0 = n-2+1 by omega]
    exact fe
  have y0 : G.Adj y (t 0) := by rw [t0]; exact (contactY _ (by omega)).mpr rfl
  have tf (i : ℕ) (hi : i<n) :
      t i = x ∨ ∃ j < n, t i = c j := by
    change q (n-1-i) = x ∨ ∃ j < n, q (n-1-i) = c j
    cases h : n-1-i with
    | zero => exact Or.inl rfl
    | succ k =>
      obtain ⟨j,hj,e⟩ := fw k (by omega)
      exact Or.inr ⟨j,hj,e⟩
  have yf (i : ℕ) (hi : i<n) : y ≠ t i := by
    rcases tf i hi with e | ⟨j,hj,e⟩
    · rw [e]; exact hxy.symm
    · rw [e]; exact hyn j hj
  have yc (i : ℕ) (hi0 : 0 < i) (hi : i<n) : ¬G.Adj y (t i) := by
    intro h
    rcases tf i hi with e | ⟨j,hj,e⟩
    · rw [e] at h
      exact noxy h.symm
    · rw [e] at h
      have js := (contactY j hj).mp h
      have eq : t i = t 0 := by rw [e,js,t0]
      have := ti i 0 hi (by omega) eq
      omega
  obtain ⟨pm,pi,pa⟩ := prepend_explicit tm ti ta hy y0 yf yc
  refine ⟨fun i => Nat.casesOn i y t,pm,pi,pa,rfl,?_⟩
  have last : t (n-1) = x := by
    change q (n-1-(n-1)) = x
    rw [Nat.sub_self]
    rfl
  change Nat.casesOn n y t = x
  calc
    Nat.casesOn n y t = Nat.casesOn (n-1+1) y t :=
      congrArg (fun i : ℕ => Nat.casesOn (motive := fun _ => V) i y t) (show n = n-1+1 by omega)
    _ = x := last


end Graph133.GirthSixTwoAwayPath

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

theorem private_zero_impossible (U : Finset V) (n d : ℕ) (hd : 3 ≤ d) (hn : n = 2*d+2)
    (hg : 6 ≤ G.egirth) (c : ℕ → V) (mem : ∀ i < n, c i ∈ U)
    (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) →
      (∀ i j, i < k → j < k → f i = f j → i = j) →
      (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ n)
    (x : V) (hx : x ∈ U) (xf : ∀ i < n, x ≠ c i)
    (only : ∀ i < n, G.Adj x (c i) ↔ i = 0) : False := by
  classical
  let N := U.filter (G.Adj x)
  let B := N.erase (c 0)
  have start : G.Adj x (c 0) := (only 0 (by omega)).mpr rfl
  have card : B.card+1 = N.card := card_erase_add_one (mem_filter.mpr ⟨mem 0 (by omega),start⟩)
  have core : d ≤ N.card := degree x hx
  have props (y : V) (hy : y ∈ B) : y ∈ U ∧ G.Adj y x ∧ ∀ i < n, y ≠ c i := by
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    obtain ⟨uy,xy⟩ := mem_filter.mp hy'
    refine ⟨uy,xy.symm,?_⟩
    intro i hi eq
    have iz := (only i hi).mp (eq ▸ xy)
    exact ne (iz ▸ eq)
  let hit := fun y i => i < n ∧ G.Adj y (c i)
  have meets (y : V) (hy : y ∈ B) : ∃ i, hit y i := by
    by_contra h
    have clear : ∀ i < n, ¬G.Adj y (c i) := fun i hi e => h ⟨i,hi,e⟩
    exact Graph133.GirthSixDetours.private_tail_detour G U n (by omega) c mem inj adj 0
      (by omega) maximal x y hx (props y hy).1 xf (props y hy).2.2 only clear (props y hy).2.1.symm
  have bounds (y : V) (hy : y ∈ B) (i : ℕ) (e : hit y i) : 3 ≤ i ∧ i ≤ 2*d-1 := by
    have ⟨lo,hi⟩ := cycle_two_contact_bounds n (by omega) hg c inj adj x y xf (props y hy).2.2
      start (props y hy).2.1 i e.1 e.2
    omega
  have step (i : ℕ) (hi : i+1 < n) : G.Adj (c i) (c (i+1)) := (adj i _ (by omega) hi).mpr (Or.inl rfl)
  have sep (y : V) (hy : y ∈ B) (z : V) (hz : z ∈ B) (ne : y ≠ z)
      (i j : ℕ) (yi : hit y i) (zj : hit z j) (le : i ≤ j) : i+2 ≤ j :=
    cycle_two_contacts_separated n hg c inj step x y z xf (props y hy).2.2 (props z hz).2.2 start
      (props y hy).2.1 (props z hz).2.1 ne i j le zj.1 yi.2 zj.2
  obtain ⟨y,hy,z,hz,ne,cy,cz⟩ := six_contacts d B hit hd (by omega) meets bounds sep
  have c3 (i : ℕ) (hi : i < n) : G.Adj y (c i) ↔ i = 3 :=
    ⟨fun e => (cy i).mp ⟨hi,e⟩, fun e => ((cy i).mpr e).2⟩
  have c5 (i : ℕ) (hi : i < n) : G.Adj z (c i) ↔ i = 5 :=
    ⟨fun e => (cz i).mp ⟨hi,e⟩, fun e => ((cz i).mpr e).2⟩
  apply Graph133.GirthSixDetours.two_away_private_detour G U n (by omega) c mem inj adj 5
    (by decide) (by omega) maximal z y (props z hz).1 (props y hy).1 ne.symm
    (props z hz).2.2 (props y hy).2.2 c5 c3
  intro edge
  have h := hg.trans (triangle_egirth_le_three edge (props y hy).2.1 (props z hz).2.1.symm)
  norm_num at h

theorem cycle_start_low_one_slack (U : Finset V) (n d : ℕ) (hd : 3 ≤ d) (hn : n = 2*d+2)
    (hg : 6 ≤ G.egirth) (c : ℕ → V) (mem : ∀ i < n, c i ∈ U)
    (inj : ∀ i j, i < n → j < n → c i = c j → i = j)
    (adj : ∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨
      (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) →
      (∀ i j, i < k → j < k → f i = f j → i = j) →
      (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ n) :
    (U.filter (G.Adj (c 0))).card = d := by
  classical
  let N := U.filter (G.Adj (c 0))
  let A := N.erase (c 1)
  let B := A.erase (c (n-1))
  have a1 : G.Adj (c 0) (c 1) := (adj 0 1 (by omega) (by omega)).mpr (by omega)
  have al : G.Adj (c 0) (c (n-1)) := (adj 0 (n-1) (by omega) (by omega)).mpr (by omega)
  have ne : c (n-1) ≠ c 1 := fun eq => by have := inj (n-1) 1 (by omega) (by omega) eq; omega
  have cA : A.card+1 = N.card := card_erase_add_one (mem_filter.mpr ⟨mem 1 (by omega),a1⟩)
  have cB : B.card+1 = A.card := card_erase_add_one (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem _ (by omega),al⟩⟩)
  have props (x : V) (hx : x ∈ B) : x ∈ U ∧ G.Adj x (c 0) ∧ ∀ i < n, x ≠ c i := by
    obtain ⟨nl,ha⟩ := mem_erase.mp hx
    obtain ⟨nf,hn'⟩ := mem_erase.mp ha
    obtain ⟨hxU,e⟩ := mem_filter.mp hn'
    refine ⟨hxU,e.symm,?_⟩
    intro i hi eq
    have ind := (adj 0 i (by omega) hi).mp (eq ▸ e)
    have pick : i = 1 ∨ i = n-1 := by omega
    rcases pick with p|p
    · exact nf (p ▸ eq)
    · exact nl (p ▸ eq)
  have second (x : V) (hx : x ∈ B) : ∃ i, 0 < i ∧ i < n ∧ G.Adj x (c i) := by
    by_contra! none
    apply private_zero_impossible U n d hd hn hg c mem inj adj degree maximal x (props x hx).1 (props x hx).2.2
    intro i hi
    constructor
    · intro e
      by_contra he
      exact none i (by omega) hi e
    · rintro rfl
      exact (props x hx).2.1
  let a := fun x => if hx : x ∈ B then Nat.find (second x hx) else 0
  have spec (x : V) (hx : x ∈ B) : 0 < a x ∧ a x < n ∧ G.Adj x (c (a x)) := by
    simpa only [a,dif_pos hx] using Nat.find_spec (second x hx)
  have limits (x : V) (hx : x ∈ B) : 4 ≤ a x ∧ a x+4 ≤ n :=
    cycle_one_contact_bounds n (by omega) hg c inj adj x (props x hx).2.2 (props x hx).2.1
      (a x) (spec x hx).1 (spec x hx).2.1 (spec x hx).2.2
  have step (i : ℕ) (hi : i+1 < n) : G.Adj (c i) (c (i+1)) := (adj i _ (by omega) hi).mpr (Or.inl rfl)
  have sep (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (ne : x ≠ y) (le : a x ≤ a y) : a x+2 ≤ a y := by
    have bound := hg.trans (attachment_separation (spec x hx).1 le (spec y hy).2.1 ne inj step (props x hx).2.2
      (props y hy).2.2 (props x hx).2.1 (props y hy).2.1 (spec x hx).2.2 (spec y hy).2.2)
    have h : 6 ≤ a y-a x+4 := by exact_mod_cast bound
    omega
  have cap := (packing B a 2 (n-3) (by decide) (by omega) (fun x hx => (limits x hx).1)
    (fun x hx => by have := (limits x hx).2; omega) sep).1
  have least : d ≤ N.card := degree _ (mem 0 (by omega))
  change N.card = d
  omega

/-- At girth six, strictly excessive average degree p−4 cannot occur for
even induced-path order p≥8. -/
theorem girth_six_even_degree_bound [Fintype V] [Nontrivial V]
    (gap : 8 ≤ G.path) (even : G.path % 2 = 0) (hg : 6 ≤ G.egirth) :
    2*Nat.card G.edgeSet ≤ (G.path-4)*Fintype.card V := by
  classical
  by_contra! dense
  let k := G.path-4
  let d := k/2+1
  have hd : 3 ≤ d := by dsimp [d,k]; omega
  have coeff : k = 2*(d-1) := by dsimp [d,k]; omega
  have path : G.path = 2*d+2 := by dsimp [d,k]; omega
  obtain ⟨U,hu,hex,hmin,degree⟩ := Graph133.RadiusThreeDensity.exists_minimal_core G k dense
  obtain ⟨m,ml,mu,maximal,n,nl,nu,c,cm,ci,ca⟩ := core_geometry U d hd hg hu degree
  have low (s : ℕ) (hs : s < n) : (U.filter (G.Adj (c s))).card = d := by
    by_cases upper : n = m+1
    · obtain ⟨f,fm,fi,fa,fs,_⟩ := Graph133.GirthSixCycle.rotate_delete_predecessor G U n (by omega) c cm ci ca s hs
      rw [show n-1 = m by omega] at fm fi fa
      have h := max_start_low U m d (by omega) (by omega) (by omega) hg degree maximal f fm fi fa
      rwa [fs] at h
    · have mn : m = n := by omega
      have size : n = 2*d+2 := by omega
      rw [mn] at maximal
      let rot := fun i => if s+i < n then s+i else s+i-n
      obtain ⟨rz,rb,ri,ra⟩ := cycle_rotate n (by omega) c s hs ci ca
      have h := cycle_start_low_one_slack U n d hd size hg (fun i => c (rot i)) (fun i hi => cm _ (rb i hi))
        ri ra degree maximal
      change (U.filter (G.Adj (c (rot 0)))).card = d at h
      have zero : rot 0 = s := rz
      rwa [zero] at h
  let C := (range n).image c
  obtain ⟨hne,hsub,hdegC⟩ := Graph133.GirthSixCycle.cycle_image_degree_two G U n (by omega) c cm ci ca
  have reg (v : V) (hv : v ∈ C) : (U.filter (G.Adj v)).card = d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact low i (mem_range.mp hi)
  rw [coeff] at hex hmin
  exact Graph133.RadiusThreeDensity.minimal_even_excess_no_regular_cycle G d (by omega) U C hex hmin hsub hne reg hdegC


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {U : Finset V} {n d : ℕ}

variable [DecidableEq V] [DecidableRel G.Adj]

theorem CoreCycle.high_private_zero (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : 8 ≤ n) (hd : 2 ≤ d)
    (cap : n ≤ 2*d+3) (hg : 6 ≤ G.egirth) (high : d < (U.filter (G.Adj (C.1 0))).card) :
    ∃ x, (x ∈ U ∧ (∀ i < n, x ≠ C.1 i) ∧ ∀ i < n, G.Adj x (C.1 i) ↔ i = 0) := by
  have path (i j : ℕ) (hi : i < n-1) (hj : j < n-1) :
      G.Adj (C.1 i) (C.1 j) ↔ i+1 = j ∨ j+1 = i := by
    rw [C.2.2.2 _ _ (by omega) (by omega)]
    omega
  obtain ⟨x,hx,hit,fresh,clear⟩ := high_end_extends U (n-1) d hd (by omega) (by omega)
    hg C.1 (fun i hi => C.2.1 i (by omega)) (fun i j hi hj => C.2.2.1 i j (by omega) (by omega)) path high
  have last : G.Adj (C.1 (n-1)) (C.1 0) := (C.2.2.2 _ _ (by omega) (by omega)).mpr (by omega)
  have xlast : x ≠ C.1 (n-1) := by
    intro eq
    have e : G.Adj (C.1 (n-1)) (C.1 (n-2)) := (C.2.2.2 _ _ (by omega) (by omega)).mpr (by omega)
    exact clear (n-2) (by omega) (by omega) (eq ▸ e)
  have noLast : ¬G.Adj x (C.1 (n-1)) := by
    intro e
    have h := hg.trans (triangle_egirth_le_three e last hit.symm)
    norm_num at h
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    by_cases e : i = n-1
    · exact e ▸ xlast
    · exact fresh i (by omega)
  · intro i hi
    constructor
    · intro edge
      by_contra nonzero
      by_cases e : i = n-1
      · exact noLast (e ▸ edge)
      · exact clear i (by omega) (by omega) edge
    · rintro rfl
      exact hit

theorem CoreCycle.high_private (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : 8 ≤ n) (hd : 2 ≤ d)
    (cap : n ≤ 2*d+3) (hg : 6 ≤ G.egirth) (s : ℕ) (hs : s < n)
    (high : d < (U.filter (G.Adj (C.1 s))).card) : ∃ x, (x ∈ U ∧ (∀ i < n, x ≠ C.1 i) ∧ ∀ i < n, G.Adj x (C.1 i) ↔ i = s) := by
  let D : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))}) :=
    let rot := fun j => if s+j < n then s+j else s+j-n
    let spec := cycle_rotate n (by omega) C.1 s hs C.2.2.1 C.2.2.2
    ⟨fun j => C.1 (rot j), fun j hj => C.2.1 _ (spec.2.1 j hj), spec.2.2.1, spec.2.2.2⟩
  have ch (i : ℕ) : D.1 i = C.1 (if s+i < n then s+i else s+i-n) := rfl
  have zero : D.1 0 = C.1 s := by simp [ch,hs]
  obtain ⟨x,hx,fresh,only⟩ := CoreCycle.high_private_zero D hn hd cap hg (zero ▸ high)
  let back := fun i => if s ≤ i then i-s else n+i-s
  have bound (i : ℕ) (hi : i < n) : back i < n := by dsimp [back]; split <;> omega
  have recover (i : ℕ) (hi : i < n) : D.1 (back i) = C.1 i := by
    rw [ch]
    have eq : (if s+back i < n then s+back i else s+back i-n) = i := by
      by_cases le : s ≤ i
      · simp only [back,if_pos le]
        split <;> omega
      · simp only [back,if_neg le]
        split <;> omega
    rw [eq]
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    rw [← recover i hi]
    exact fresh (back i) (bound i hi)
  · intro i hi
    rw [← recover i hi,only _ (bound i hi)]
    dsimp [back]
    split <;> omega

theorem CoreCycle.no_high_zero_two (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : 8 ≤ n) (hd : 2 ≤ d)
    (cap : n ≤ 2*d+3) (hg : 6 ≤ G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ n))
    (h0 : d < (U.filter (G.Adj (C.1 0))).card) (h2 : d < (U.filter (G.Adj (C.1 2))).card) : False := by
  obtain ⟨x,hx,xf,xc⟩ := CoreCycle.high_private_zero C hn hd cap hg h0
  obtain ⟨y,hy,yf,yc⟩ := CoreCycle.high_private C hn hd cap hg 2 (by omega) h2
  have x0 := (xc 0 (by omega)).mpr rfl
  have y2 := (yc 2 (by omega)).mpr rfl
  have ne : y ≠ x := by
    rintro rfl
    have h := (xc 2 (by omega)).mp y2
    omega
  apply Graph133.GirthSixDetours.two_away_private_detour G U n hn C.1 C.2.1 C.2.2.1 C.2.2.2 2
    (by decide) (by omega) maximal y x hy hx ne yf xf yc xc
  intro e
  have h := cycle_two_contact_bounds n (by omega) hg C.1 C.2.2.1 C.2.2.2 x y xf yf x0 e 2 (by omega) y2
  omega

omit [DecidableEq V] in
theorem CoreCycle.some_high_pair (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : 8 ≤ n)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (noPair : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (U.filter (G.Adj x)).card = d →
      (U.filter (G.Adj y)).card = d → False) :
    ∃ D : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))}), d < (U.filter (G.Adj (D.1 0))).card ∧ d < (U.filter (G.Adj (D.1 2))).card := by
  let val := fun i => (U.filter (G.Adj (C.1 i))).card
  have lower (i : ℕ) (hi : i < n) : d ≤ val i := degree _ (C.2.1 i hi)
  have near (i : ℕ) (hi : i+1 < n) : val i = d → val (i+1) = d → False :=
    noPair _ (C.2.1 i (by omega)) _ (C.2.1 _ hi) ((C.2.2.2 i (i+1) (by omega) hi).mpr (Or.inl rfl))
  have up (i : ℕ) (hi : i < n) (h : val i ≠ d) : d < val i := by have := lower i hi; omega
  have pick : ∃ i, i+2<n ∧ d < val i ∧ d < val (i+2) := by
    by_cases u : val 1 = d
    · exact ⟨0,by omega,up 0 (by omega) (fun h => near 0 (by omega) h u),
        up 2 (by omega) (fun h => near 1 (by omega) u h)⟩
    by_cases v : val 3 = d
    · exact ⟨2,by omega,up 2 (by omega) (fun h => near 2 (by omega) h v),
        up 4 (by omega) (fun h => near 3 (by omega) v h)⟩
    exact ⟨1,by omega,up 1 (by omega) u,up 3 (by omega) v⟩
  obtain ⟨i,hi,a,b⟩ := pick
  let D : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))}) :=
    let rot := fun j => if i+j < n then i+j else i+j-n
    let spec := cycle_rotate n (by omega) C.1 i (by omega) C.2.2.1 C.2.2.2
    ⟨fun j => C.1 (rot j), fun j hj => C.2.1 _ (spec.2.1 j hj), spec.2.2.1, spec.2.2.2⟩
  have ch (j : ℕ) : D.1 j = C.1 (if i+j < n then i+j else i+j-n) := rfl
  have z : D.1 0 = C.1 i := by simp [ch,show i<n by omega]
  have t : D.1 2 = C.1 (i+2) := by rw [ch,if_pos hi]
  exact ⟨D,z ▸ a,t ▸ b⟩

/-- A bounded core with no adjacent low-degree vertices cannot have a cycle
whose order equals the maximum path order in the indicated range. -/
theorem CoreCycle.exclude_equal_order (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : 8 ≤ n) (hd : 2 ≤ d)
    (cap : n ≤ 2*d+3) (hg : 6 ≤ G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ n))
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (noPair : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (U.filter (G.Adj x)).card = d →
      (U.filter (G.Adj y)).card = d → False) : False := by
  obtain ⟨D,a,b⟩ := CoreCycle.some_high_pair C hn degree noPair
  exact CoreCycle.no_high_zero_two D hn hd cap hg maximal a b


end Graph133.Girth

/- A counterexample of odd path order must have an induced cycle one vertex
longer than its maximum induced path. All degrees below are in the same core. -/
namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {n d : ℕ}

theorem CoreCycle.long_cycle_from_short (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : n = 2*d+2) (hd : 3 ≤ d)
    (hg : 6 ≤ G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ (n+1)))
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (noPair : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (U.filter (G.Adj x)).card = d →
      (U.filter (G.Adj y)).card = d → False) : Nonempty (({c : ℕ → V // (∀ i < (n+2), c i ∈ U) ∧ (∀ i j, i < (n+2) → j < (n+2) → c i = c j → i = j) ∧ (∀ i j, i < (n+2) → j < (n+2) → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = (n+2)) ∨ (j = 0 ∧ i+1 = (n+2))))})) := by
  classical
  by_contra impossible
  have lowStart (f : ℕ → V) (fm : ∀ i < n+1, f i ∈ U)
      (fi : ∀ i j, i<n+1 → j<n+1 → f i = f j → i=j)
      (fa : ∀ i j, i<n+1 → j<n+1 → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) :
      (U.filter (G.Adj (f 0))).card = d := by
    by_contra nh
    have dl := degree _ (fm 0 (by omega))
    obtain ⟨l,ll,lu,b,bm,bi,ba⟩ := long_induced_cycle_six U (n+1) (d+1) (by omega) (by omega) hg
      f fm fi fa (by omega) maximal
    have e : l = n+2 := by omega
    subst l
    exact impossible ⟨⟨b,bm,bi,ba⟩⟩
  obtain ⟨D,h0,h2⟩ := CoreCycle.some_high_pair C (by omega) degree noPair
  obtain ⟨x,hx,xf,xc⟩ := CoreCycle.high_private_zero D (by omega) (by omega) (by omega) hg h0
  obtain ⟨z,hz,zf,zc⟩ := CoreCycle.high_private D (by omega) (by omega) (by omega) hg 2 (by omega) h2
  have x0 := (xc 0 (by omega)).mpr rfl
  have z2 := (zc 2 (by omega)).mpr rfl
  have nxz : x ≠ z := by
    rintro rfl
    have := (xc 2 (by omega)).mp z2
    omega
  have noxz : ¬G.Adj x z := by
    intro e
    have := cycle_two_contact_bounds n (by omega) hg D.1 D.2.2.1 D.2.2.2 x z xf zf x0 e.symm 2 (by omega) z2
    omega
  obtain ⟨f,fm,fi,fa,head,_⟩ := Graph133.GirthSixTwoAwayPath.two_away_private_path G U n (by omega)
    D.1 D.2.1 D.2.2.1 D.2.2.2 2 (by decide) (by omega) z x hz hx nxz.symm zf xf zc xc (fun e => noxz e.symm)
  have lowx : (U.filter (G.Adj x)).card = d := head ▸ lowStart f fm fi fa
  let N := U.filter (G.Adj x)
  let B := N.erase (D.1 0)
  have card : B.card+1 = N.card := card_erase_add_one (mem_filter.mpr ⟨D.2.1 0 (by omega),x0⟩)
  have core : d ≤ N.card := degree x hx
  have props (y : V) (hy : y ∈ B) : y ∈ U ∧ G.Adj y x ∧ ∀ i < n, y ≠ D.1 i := by
    obtain ⟨ne,hy'⟩ := mem_erase.mp hy
    obtain ⟨uy,xy⟩ := mem_filter.mp hy'
    refine ⟨uy,xy.symm,?_⟩
    intro i hi eq
    have iz := (xc i hi).mp (eq ▸ xy)
    exact ne (iz ▸ eq)
  let hit := fun y i => i < n ∧ G.Adj y (D.1 i)
  have meets (y : V) (hy : y ∈ B) : ∃ i, hit y i := by
    by_contra h
    have clear : ∀ i < n, ¬G.Adj y (D.1 i) := fun i hi e => h ⟨i,hi,e⟩
    obtain ⟨uy,yx,yf⟩ := props y hy
    have yz : y ≠ z := fun e => noxz (e ▸ yx.symm)
    obtain ⟨g,gm,gi,cc|pp⟩ := Graph133.GirthSixCleanTail.clean_tail_bridge G U n (by omega)
      D.1 D.2.1 D.2.2.1 D.2.2.2 x y z hx uy hz xf yf zf yx.ne.symm nxz yz yx.symm noxz xc clear zc
    · exact impossible ⟨⟨g,gm,gi,cc.2⟩⟩
    · have := maximal (n+2) g gm gi pp.2
      omega
  have bounds (y : V) (hy : y ∈ B) (i : ℕ) (e : hit y i) : 3 ≤ i ∧ i ≤ 2*d-1 := by
    have ⟨lo,hi⟩ := cycle_two_contact_bounds n (by omega) hg D.1 D.2.2.1 D.2.2.2 x y xf (props y hy).2.2
      x0 (props y hy).2.1 i e.1 e.2
    omega
  have step (i : ℕ) (hi : i+1 < n) := (D.2.2.2 i (i+1) (by omega) hi).mpr (Or.inl rfl)
  have sep (y : V) (hy : y ∈ B) (w : V) (hw : w ∈ B) (ne : y ≠ w)
      (i j : ℕ) (yi : hit y i) (wj : hit w j) (le : i ≤ j) : i+2 ≤ j :=
    cycle_two_contacts_separated n hg D.1 D.2.2.1 step x y w xf (props y hy).2.2 (props w hw).2.2 x0
      (props y hy).2.1 (props w hw).2.1 ne i j le wj.1 yi.2 wj.2
  obtain ⟨y,hy,w,hw,ne,cy,cw⟩ := six_contacts d B hit hd (by omega) meets bounds sep
  have c3 (i : ℕ) (hi : i < n) : G.Adj y (D.1 i) ↔ i = 3 :=
    ⟨fun e => (cy i).mp ⟨hi,e⟩, fun e => ((cy i).mpr e).2⟩
  have c5 (i : ℕ) (hi : i < n) : G.Adj w (D.1 i) ↔ i = 5 :=
    ⟨fun e => (cw i).mp ⟨hi,e⟩, fun e => ((cw i).mpr e).2⟩
  have noedge : ¬G.Adj w y := by
    intro e
    have h := hg.trans (triangle_egirth_le_three e (props y hy).2.1 (props w hw).2.1.symm)
    norm_num at h
  obtain ⟨q,qm,qi,qa,start,_⟩ := Graph133.GirthSixTwoAwayPath.two_away_private_path G U n (by omega)
    D.1 D.2.1 D.2.2.1 D.2.2.2 5 (by decide) (by omega) w y (props w hw).1 (props y hy).1 ne.symm
    (props w hw).2.2 (props y hy).2.2 c5 c3 noedge
  exact noPair x hx y (props y hy).1 (props y hy).2.1.symm lowx (start ▸ lowStart q qm qi qa)

theorem odd_core_long_cycle [Fintype V] [Nontrivial V] (hd : 3 ≤ d) (path : G.path = 2*d+3)
    (hg : 6 ≤ G.egirth) (dense : (2*d-1)*Fintype.card V < 2*Nat.card G.edgeSet) :
    ∃ U : Finset V, (∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (U.filter (G.Adj x)).card = d →
        (U.filter (G.Adj y)).card = d → False) ∧
      (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ (2*d+3)) ∧ Nonempty (({c : ℕ → V // (∀ i < (2*d+4), c i ∈ U) ∧ (∀ i j, i < (2*d+4) → j < (2*d+4) → c i = c j → i = j) ∧ (∀ i j, i < (2*d+4) → j < (2*d+4) → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = (2*d+4)) ∨ (j = 0 ∧ i+1 = (2*d+4))))})) := by
  obtain ⟨U,hu,degree,noPair⟩ := Graph133.RadiusThreeDensity.exists_minimal_odd_core G d (by omega) dense
  obtain ⟨m,ml,mu,maximal,n,nl,nu,c,cm,ci,ca⟩ := core_geometry U d hd hg hu degree
  let C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))}) := ⟨c,cm,ci,ca⟩
  rw [path] at mu
  refine ⟨U,degree,noPair,fun k f fm fi fa => (maximal k f fm fi fa).trans mu,?_⟩
  by_cases long : n = 2*d+4
  · exact long ▸ ⟨C⟩
  by_cases full : n = m+1
  · have low (s : ℕ) (hs : s < n) : (U.filter (G.Adj (c s))).card = d := by
      obtain ⟨f,fm,fi,fa,fs,_⟩ := Graph133.GirthSixCycle.rotate_delete_predecessor G U n (by omega) c cm ci ca s hs
      rw [show n-1 = m by omega] at fm fi fa
      have h := max_start_low U m d (by omega) (by omega) (by omega) hg degree maximal f fm fi fa
      rwa [fs] at h
    exact (noPair _ (cm 0 (by omega)) _ (cm 1 (by omega)) ((ca 0 1 (by omega) (by omega)).mpr (by omega))
      (low 0 (by omega)) (low 1 (by omega))).elim
  by_cases eq : n = m
  · have ub : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ n) := eq ▸ maximal
    exact (CoreCycle.exclude_equal_order C (by omega) (by omega) (by omega) hg ub degree noPair).elim
  have short : n=2*d+2 := by omega
  have mn : m=n+1 := by omega
  have ub : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ (n+1)) := mn ▸ maximal
  have H := CoreCycle.long_cycle_from_short C short hd hg ub degree noPair
  rwa [show n+2 = 2*d+4 by omega] at H


end Graph133.Girth

/- Saturation at a high vertex of an induced cycle of order p+1. -/
namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {n d : ℕ}

theorem CoreCycle.high_saturation_zero (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : n = 2*d+4) (hd : 3 ≤ d)
    (hg : 6 ≤ G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ (n-1))) (high : d < (U.filter (G.Adj (C.1 0))).card) :
    ∀ j : ℕ, 2 ≤ j → j ≤ d → ∃ x ∈ U, (∀ i<n, x ≠ C.1 i) ∧
      ∀ i<n, G.Adj x (C.1 i) ↔ i=0 ∨ i=2*j := by
  classical
  let N := U.filter (G.Adj (C.1 0))
  let A := N.erase (C.1 1)
  let B := A.erase (C.1 (n-1))
  have a1 : G.Adj (C.1 0) (C.1 1) := (C.2.2.2 0 1 (by omega) (by omega)).mpr (by omega)
  have al : G.Adj (C.1 0) (C.1 (n-1)) := (C.2.2.2 0 (n-1) (by omega) (by omega)).mpr (by omega)
  have ne : C.1 (n-1) ≠ C.1 1 := fun eq => by have := C.2.2.1 (n-1) 1 (by omega) (by omega) eq; omega
  have cA : A.card+1 = N.card := card_erase_add_one (mem_filter.mpr ⟨C.2.1 1 (by omega),a1⟩)
  have cB : B.card+1 = A.card := card_erase_add_one (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨C.2.1 _ (by omega),al⟩⟩)
  have props (x : V) (hx : x ∈ B) : x ∈ U ∧ G.Adj x (C.1 0) ∧ ∀ i < n, x ≠ C.1 i := by
    obtain ⟨nl,ha⟩ := mem_erase.mp hx
    obtain ⟨nf,hn'⟩ := mem_erase.mp ha
    obtain ⟨hxU,e⟩ := mem_filter.mp hn'
    refine ⟨hxU,e.symm,?_⟩
    intro i hi eq
    have ind := (C.2.2.2 0 i (by omega) hi).mp (eq ▸ e)
    have pick : i = 1 ∨ i = n-1 := by omega
    rcases pick with p|p
    · exact nf (p ▸ eq)
    · exact nl (p ▸ eq)
  let hit := fun x i => 0 < i ∧ i < n ∧ G.Adj x (C.1 i)
  have meets (x : V) (hx : x ∈ B) : ∃ i, hit x i := by
    by_contra h
    have pa (i j : ℕ) (hi : i < n-1) (hj : j < n-1) : G.Adj (C.1 i) (C.1 j) ↔ i+1=j ∨ j+1=i := by
      rw [C.2.2.2 _ _ (by omega) (by omega)]
      omega
    obtain ⟨f,fm,fi,fa⟩ := extend_order (m := n-1) (fun i hi => C.2.1 i (by omega))
      (fun i j hi hj => C.2.2.1 i j (by omega) (by omega)) pa (props x hx).1 (props x hx).2.1
      (fun i hi => (props x hx).2.2 i (by omega)) (fun i pos hi e => h ⟨i,pos,by omega,e⟩)
    have := maximal _ f fm fi fa
    omega
  have limits (x : V) (hx : x ∈ B) (i : ℕ) (e : hit x i) : 4 ≤ i ∧ i ≤ 2*d := by
    have ⟨lo,hi⟩ := cycle_one_contact_bounds n (by omega) hg C.1 C.2.2.1 C.2.2.2 x (props x hx).2.2
      (props x hx).2.1 i e.1 e.2.1 e.2.2
    omega
  have step (i : ℕ) (hi : i+1 < n) := (C.2.2.2 i (i+1) (by omega) hi).mpr (Or.inl rfl)
  have sep (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (xy : x ≠ y) (i j : ℕ)
      (xi : hit x i) (yj : hit y j) (le : i≤j) : i+2 ≤ j := by
    have bound := hg.trans (attachment_separation xi.1 le yj.2.1 xy C.2.2.1 step (props x hx).2.2
      (props y hy).2.2 (props x hx).2.1 (props y hy).2.1 xi.2.2 yj.2.2)
    have h : 6 ≤ j-i+4 := by exact_mod_cast bound
    omega
  have dN : d < N.card := high
  obtain ⟨_,every,_⟩ := six_even_contacts d B hit hd (by omega) meets limits sep
  intro j jl ju
  obtain ⟨x,hx,only⟩ := every j jl ju
  refine ⟨x,(props x hx).1,(props x hx).2.2,?_⟩
  intro i hi
  constructor
  · intro e
    by_cases z : i=0
    · exact Or.inl z
    · exact Or.inr ((only i).mp ⟨by omega,hi,e⟩)
  · rintro (rfl|e)
    · exact (props x hx).2.1
    · exact ((only i).mpr e).2.2


end Graph133.Girth

/- A parity class of a large even cycle in the core has a strict majority
of high vertices. Every pair with a high endpoint in that class has a
connector with exactly the prescribed branch contacts. -/
namespace Graph133.Girth

open SimpleGraph Finset

theorem parity_majority (q : ℕ) (hq : 0 < q) (E O : Finset ℕ) (eSub : E ⊆ range q) (oSub : O ⊆ range q)
    (pairs : ∀ i < q, i ∈ E ∨ i ∈ O)
    (next : ∀ i < q, i ∈ O ∨ (if i+1<q then i+1 else 0) ∈ E) :
    q < 2*E.card ∨ q < 2*O.card := by
  classical
  by_contra h
  have es : 2*E.card ≤ q := le_of_not_gt (fun z => h (Or.inl z))
  have os : 2*O.card ≤ q := le_of_not_gt (fun z => h (Or.inr z))
  have cover : E∪O = range q := by
    ext i
    constructor
    · intro z
      rcases mem_union.mp z with v|v
      · exact eSub v
      · exact oSub v
    · intro z
      exact mem_union.mpr (pairs i (mem_range.mp z))
  have count := card_union_add_card_inter E O
  rw [cover,card_range] at count
  have dis : E∩O = ∅ := card_eq_zero.mp (by omega)
  have nc (i : ℕ) (hi : i ∈ E) : i ∉ O := by
    intro ho
    have t : i ∈ E∩O := mem_inter.mpr ⟨hi,ho⟩
    rw [dis] at t
    exact notMem_empty _ t
  have forward (i : ℕ) (hi : i∈E) := (next i (mem_range.mp (eSub hi))).resolve_left (nc i hi)
  have en : E.Nonempty := card_pos.mp (by omega)
  let k := E.max' en
  have inK : k∈E := E.max'_mem en
  have last : ¬k+1<q := by
    intro le
    have step := forward k inK
    rw [if_pos le] at step
    have lm : k+1 ≤ k := E.le_max' _ step
    omega
  have zero := forward k inK
  rw [if_neg last] at zero
  have whole (i : ℕ) (hi : i<q) : i∈E := by
    induction i with
    | zero => exact zero
    | succ j ih =>
      have s := forward j (ih (by omega))
      rwa [if_pos hi] at s
  have eq : E=range q := Subset.antisymm eSub (fun x hx => whole x (mem_range.mp hx))
  rw [eq,card_range] at es
  omega

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {n d : ℕ}

omit [DecidableEq V] in
theorem CoreCycle.high_parity (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (q : ℕ) (size : n=2*q) (hq : 5≤q)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (noPair : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (U.filter (G.Adj x)).card = d →
      (U.filter (G.Adj y)).card = d → False) :
    ∃ e : ℕ, e<2 ∧ q < 2*((range q).filter (fun i => d < (U.filter (G.Adj (C.1 (2*i+e)))).card)).card := by
  let hi := fun i => d < (U.filter (G.Adj (C.1 i))).card
  let E := (range q).filter (fun i => hi (2*i))
  let O := (range q).filter (fun i => hi (2*i+1))
  have one (a b : ℕ) (ha : a<n) (hb : b<n) (edge : G.Adj (C.1 a) (C.1 b)) : hi a ∨ hi b := by
    by_contra h
    have da := degree _ (C.2.1 a ha)
    have db := degree _ (C.2.1 b hb)
    have na : ¬hi a := fun u => h (Or.inl u)
    have nb : ¬hi b := fun u => h (Or.inr u)
    dsimp [hi] at na nb
    exact noPair _ (C.2.1 a ha) _ (C.2.1 b hb) edge (by omega) (by omega)
  have p (i : ℕ) (b : i<q) : i∈E ∨ i∈O := by
    rcases one (2*i) (2*i+1) (by omega) (by omega) ((C.2.2.2 _ _ (by omega) (by omega)).mpr (Or.inl rfl)) with u|u
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr b,u⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr b,u⟩)
  have t (i : ℕ) (b : i<q) : i∈O ∨ (if i+1<q then i+1 else 0)∈E := by
    by_cases s : i+1<q
    · rw [if_pos s]
      rcases one (2*i+1) (2*(i+1)) (by omega) (by omega) ((C.2.2.2 _ _ (by omega) (by omega)).mpr (by omega)) with u|u
      · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr b,u⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr s,u⟩)
    · rw [if_neg s]
      rcases one (2*i+1) 0 (by omega) (by omega) ((C.2.2.2 _ _ (by omega) (by omega)).mpr (by omega)) with u|u
      · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr b,u⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),u⟩)
  rcases parity_majority q (by omega) E O (filter_subset _ _) (filter_subset _ _) p t with e|o
  · exact ⟨0,by decide,e⟩
  · exact ⟨1,by decide,o⟩

theorem CoreCycle.high_even_pair_zero (C : ({c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i < n → j < n → c i = c j → i = j) ∧ (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)))})) (hn : n=2*d+4) (hd : 3≤d)
    (hg : 6≤G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i < k → j < k → f i = f j → i = j) → (∀ i j, i < k → j < k → (G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i)) → k ≤ (n-1))) (high : d < (U.filter (G.Adj (C.1 0))).card)
    (k : ℕ) (pos : 0<k) (endK : k<n) (evenK : k%2=0) :
    ∃ x ∈ U, (∀ i<n, i%2=0 → x ≠ C.1 i) ∧
      ∀ i<n, i%2=0 → (G.Adj x (C.1 i) ↔ i=0 ∨ i=k) := by
  by_cases two : k=2
  · refine ⟨C.1 1,C.2.1 1 (by omega),?_,?_⟩
    · intro i hi ev eq
      have := C.2.2.1 1 i (by omega) hi eq
      omega
    · intro i hi ev
      rw [C.2.2.2 _ _ (by omega) hi]
      omega
  by_cases last : k=n-2
  · refine ⟨C.1 (n-1),C.2.1 _ (by omega),?_,?_⟩
    · intro i hi ev eq
      have := C.2.2.1 (n-1) i (by omega) hi eq
      omega
    · intro i hi ev
      rw [C.2.2.2 _ _ (by omega) hi]
      omega
  obtain ⟨x,hx,xf,xc⟩ := CoreCycle.high_saturation_zero C hn hd hg maximal high (k/2) (by omega) (by omega)
  have t : 2*(k/2)=k := by omega
  exact ⟨x,hx,fun i hi _ => xf i hi,fun i hi _ => t ▸ xc i hi⟩


end Graph133.Girth

namespace Graph133.GirthSixConnectors

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

/-- Any injectively indexed cyclic order of adjacent vertices bounds girth. -/
theorem cyclic_order_bound (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) (f : ℕ → V)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i+1 < n → G.Adj (f i) (f (i+1)))
    (close : G.Adj (f (n-1)) (f 0)) : G.egirth ≤ (n : ℕ∞) := by
  have edge (i j : Fin n) (h : (i-j).val = 1) : G.Adj (f i.val) (f j.val) := by
    by_cases hji : j ≤ i
    · rw [Fin.sub_val_of_le hji] at h
      have e : i.val = j.val+1 := by have : j.val ≤ i.val := hji; omega
      rw [e]
      exact (step j.val (e ▸ i.isLt)).symm
    · have hj := j.isLt
      have hi := i.isLt
      have hlt : i.val < j.val := lt_of_not_ge hji
      rw [Fin.val_sub, Nat.mod_eq_of_lt (show n-j.val+i.val < n by omega)] at h
      have hi0 : i.val = 0 := by omega
      have hjlast : j.val = n-1 := by omega
      rw [hi0,hjlast]
      exact close.symm
  let hom : cycleGraph n →g G := {
    toFun := fun i => f i.val
    map_rel' := by
      intro i j h
      rcases cycleGraph_adj'.mp h with h | h
      · exact edge i j h
      · exact (edge j i h).symm }
  have mono : Function.Injective hom := by
    intro i j h
    exact Fin.ext (inj i.val j.val i.isLt j.isLt h)
  obtain ⟨v,w,hw,hlen⟩ := (cycleGraph_isContained_iff (show 2 < n by omega)).mp ⟨hom.toCopy mono⟩
  simpa only [hlen] using egirth_le_length hw

theorem no_triangle (hg : 6 ≤ G.egirth) {a b c : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  let f (i : ℕ) := if i=0 then a else if i=1 then b else c
  have hab := ab.ne
  have hbc := bc.ne
  have hca := ca.ne
  have small : G.egirth ≤ (3 : ℕ∞) := by
    apply cyclic_order_bound G (n:=3) (by decide) f
    · intro i j hi hj e
      interval_cases i <;> interval_cases j <;> simp_all [f]
    · intro i hi
      have : i ≤ 1 := by omega
      interval_cases i <;> simp_all [f]
    · simpa [f] using ca
  have bad := hg.trans small
  norm_num at bad

theorem no_square (hg : 6 ≤ G.egirth) {a b c d : V}
    (ac : a ≠ c) (bd : b ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) : False := by
  let f (i : ℕ) := if i=0 then a else if i=1 then b else if i=2 then c else d
  have hab := ab.ne
  have hbc := bc.ne
  have hcd := cd.ne
  have hda := da.ne
  have small : G.egirth ≤ (4 : ℕ∞) := by
    apply cyclic_order_bound G (n:=4) (by decide) f
    · intro i j hi hj e
      interval_cases i <;> interval_cases j <;> simp_all [f]
    · intro i hi
      have : i ≤ 2 := by omega
      interval_cases i <;> simp_all [f]
    · simpa [f] using da
  have bad := hg.trans small
  norm_num at bad

theorem no_pentagon (hg : 6 ≤ G.egirth) {a b c d e : V}
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (be : b ≠ e) (ce : c ≠ e)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ea : G.Adj e a) : False := by
  let f (i : ℕ) := if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e
  have hab := ab.ne
  have hbc := bc.ne
  have hcd := cd.ne
  have hde := de.ne
  have hea := ea.ne
  have small : G.egirth ≤ (5 : ℕ∞) := by
    apply cyclic_order_bound G (n:=5) (by decide) f
    · intro i j hi hj eq
      interval_cases i <;> interval_cases j <;> simp_all [f]
    · intro i hi
      have : i ≤ 3 := by omega
      interval_cases i <;> simp_all [f]
    · simpa [f] using ea
  have bad := hg.trans small
  norm_num at bad

/-- Different unordered pairs have different connectors by their exact incidence. -/
theorem connectors_equal_pair (G : SimpleGraph V)
    (S : Finset V) (high : V → Prop) (conn : V → V → V)
    (inc : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∉ S ∧
      (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b))
    {a b c d : V} (p : (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b))) (q : (c ∈ S ∧ d ∈ S ∧ c ≠ d ∧ (high c ∨ high d)))
    (e : conn a b = conn c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have pa : G.Adj (conn a b) a := ((inc a b p).2 a p.1).mpr (Or.inl rfl)
  have pb : G.Adj (conn a b) b := ((inc a b p).2 b p.2.1).mpr (Or.inr rfl)
  rw [e] at pa pb
  rcases ((inc c d q).2 a p.1).mp pa with h | h
  · rcases ((inc c d q).2 b p.2.1).mp pb with k | k
    · exact False.elim (p.2.2.1 (h.trans k.symm))
    · exact Or.inl ⟨h,k⟩
  · rcases ((inc c d q).2 b p.2.1).mp pb with k | k
    · exact Or.inr ⟨h,k⟩
    · exact False.elim (p.2.2.1 (h.trans k.symm))

/-- Reversing a valid pair gives the same connector; otherwise the two
common neighbors give a square. -/
theorem connectors_swap (G : SimpleGraph V) (hg : 6 ≤ G.egirth)
    (S : Finset V) (high : V → Prop) (conn : V → V → V)
    (inc : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∉ S ∧
      (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b))
    {a b : V} (p : (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b))) :
    conn a b = conn b a := by
  by_contra h
  have q : (b ∈ S ∧ a ∈ S ∧ b ≠ a ∧ (high b ∨ high a)) :=
    ⟨p.2.1,p.1,p.2.2.1.symm,p.2.2.2.symm⟩
  exact no_square hg p.2.2.1 h
    (((inc a b p).2 a p.1).mpr (Or.inl rfl)).symm
    (((inc a b p).2 b p.2.1).mpr (Or.inr rfl))
    (((inc b a q).2 b p.2.1).mpr (Or.inl rfl)).symm
    (((inc b a q).2 a p.1).mpr (Or.inr rfl))

/-- No edge joins any two chosen connectors. A shared branch would make a
triangle; for disjoint pairs a high endpoint supplies a cross-connector and
therefore a pentagon. -/
theorem connectors_nonadj (G : SimpleGraph V) (hg : 6 ≤ G.egirth)
    (S : Finset V) (high : V → Prop) (conn : V → V → V)
    (inc : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∉ S ∧
      (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b))
    {a b c d : V} (p : (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b))) (q : (c ∈ S ∧ d ∈ S ∧ c ≠ d ∧ (high c ∨ high d))) :
    ¬ G.Adj (conn a b) (conn c d) := by
  classical
  intro e
  by_cases shared : ∃ v ∈ S, (v=a ∨ v=b) ∧ (v=c ∨ v=d)
  · obtain ⟨v,hv,hp,hq⟩ := shared
    exact no_triangle hg e (((inc c d q).2 v hv).mpr hq)
      (((inc a b p).2 v hv).mpr hp).symm
  · obtain ⟨v,hv,hh,hp⟩ : ∃ v ∈ S, high v ∧ (v=a ∨ v=b) := by
      rcases p.2.2.2 with ha | hb
      · exact ⟨a,p.1,ha,Or.inl rfl⟩
      · exact ⟨b,p.2.1,hb,Or.inr rfl⟩
    have vc : v ≠ c := fun h => shared ⟨v,hv,hp,Or.inl h⟩
    have vt : (v ∈ S ∧ c ∈ S ∧ v ≠ c ∧ (high v ∨ high c)) := ⟨hv,q.1,vc,Or.inl hh⟩
    have ua := ((inc a b p).2 v hv).mpr hp
    have qc := ((inc c d q).2 c q.1).mpr (Or.inl rfl)
    have tv := ((inc v c vt).2 v hv).mpr (Or.inl rfl)
    have tc := ((inc v c vt).2 c q.1).mpr (Or.inr rfl)
    have uNc : conn a b ≠ c := by
      intro h
      apply (inc a b p).1
      rw [h]
      exact q.1
    have qNv : conn c d ≠ v := by
      intro h
      apply (inc c d q).1
      rw [h]
      exact hv
    have ut : conn a b ≠ conn v c := by
      intro h
      have hit : G.Adj (conn a b) c := by rw [h]; exact tc
      have hc := ((inc a b p).2 c q.1).mp hit
      exact shared ⟨c,q.1,hc,Or.inl rfl⟩
    have qt : conn c d ≠ conn v c := by
      intro h
      have hit : G.Adj (conn c d) v := by rw [h]; exact tv
      have hq := ((inc c d q).2 v hv).mp hit
      exact shared ⟨v,hv,hp,hq⟩
    exact no_pentagon hg uNc ut qt qNv vc.symm e qc tc.symm tv ua.symm

/-- A third neighbor of a connector having a high endpoint is neither a
branch nor any chosen connector, and has no branch contacts. -/
theorem connector_external (G : SimpleGraph V) (hg : 6 ≤ G.egirth)
    (S : Finset V) (high : V → Prop) (conn : V → V → V)
    (inc : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∉ S ∧
      (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b))
    {a b w : V} (p : (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b))) (ha : high a)
    (hw : G.Adj (conn a b) w) (wa : w ≠ a) (wb : w ≠ b) :
    w ∉ S ∧ (∀ v ∈ S, ¬G.Adj w v) ∧
      (∀ c d, (c ∈ S ∧ d ∈ S ∧ c ≠ d ∧ (high c ∨ high d)) → w ≠ conn c d) := by
  have wS : w ∉ S := by
    intro h
    rcases ((inc a b p).2 w h).mp hw with h' | h'
    · exact wa h'
    · exact wb h'
  have wNot (c d : V) (q : (c ∈ S ∧ d ∈ S ∧ c ≠ d ∧ (high c ∨ high d))) : w ≠ conn c d := by
    intro h
    apply connectors_nonadj G hg S high conn inc p q
    rw [← h]
    exact hw
  refine ⟨wS,?_,wNot⟩
  intro v hv h
  have ua := ((inc a b p).2 a p.1).mpr (Or.inl rfl)
  have ub := ((inc a b p).2 b p.2.1).mpr (Or.inr rfl)
  by_cases av : a = v
  · exact no_triangle hg hw (by rwa [av]) ua.symm
  by_cases bv : b = v
  · exact no_triangle hg hw (by rwa [bv]) ub.symm
  have q : (a ∈ S ∧ v ∈ S ∧ a ≠ v ∧ (high a ∨ high v)) := ⟨p.1,hv,av,Or.inl ha⟩
  have ta := ((inc a v q).2 a p.1).mpr (Or.inl rfl)
  have tv := ((inc a v q).2 v hv).mpr (Or.inr rfl)
  have ut : conn a b ≠ conn a v := by
    intro e
    have hit : G.Adj (conn a b) v := by rw [e]; exact tv
    rcases ((inc a b p).2 v hv).mp hit with e' | e'
    · exact av e'.symm
    · exact bv e'.symm
  have uv : conn a b ≠ v := by
    intro e
    apply (inc a b p).1
    rwa [e]
  exact no_pentagon hg wa (wNot a v q) ut uv av hw.symm ua ta.symm tv h.symm

/-- Two different chosen connectors adjacent to an external vertex cannot
have a common branch endpoint. -/
theorem connector_hits_disjoint (G : SimpleGraph V) (hg : 6 ≤ G.egirth)
    (S : Finset V) (high : V → Prop) (conn : V → V → V)
    (inc : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∉ S ∧
      (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b))
    {a b c d w : V} (p : (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b))) (q : (c ∈ S ∧ d ∈ S ∧ c ≠ d ∧ (high c ∨ high d)))
    (hwS : w ∉ S) (different : conn a b ≠ conn c d)
    (hit1 : G.Adj w (conn a b)) (hit2 : G.Adj w (conn c d)) :
    ∀ v, (v=a ∨ v=b) → (v=c ∨ v=d) → False := by
  intro v hp hq
  have hv : v ∈ S := by
    rcases hp with rfl | rfl
    · exact p.1
    · exact p.2.1
  have wv : w ≠ v := by
    intro e
    apply hwS
    rwa [e]
  exact no_square hg wv different hit1 (((inc a b p).2 v hv).mpr hp)
    (((inc c d q).2 v hv).mpr hq).symm hit2.symm

end Graph133.GirthSixConnectors

namespace Graph133.GirthSixPathLift

open SimpleGraph Finset Graph133.GirthSixConnectors

/-- Replace each consecutive pair by its connector, omit the final
branch, and prepend the extra vertex and the connector of the closing pair.
The avoidance hypothesis makes the extra vertex a clean path endpoint. -/
theorem lift_branch_path {V : Type} (G : SimpleGraph V) (hg : 6 ≤ G.egirth)
    (U S : Finset V) (hSU : S ⊆ U)
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y)
    (high : V → Prop) (conn : V → V → V)
    (inc : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∉ S ∧
      (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b))
    (cmem : ∀ a b, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (high a ∨ high b)) → conn a b ∈ U)
    (q : ℕ) (hq : 5 ≤ q) (b : ℕ → V)
    (mem : ∀ i < q, b i ∈ S)
    (inj : ∀ i j, i < q → j < q → b i = b j → i=j)
    (hp : ((b 0) ∈ S ∧ (b (q-1)) ∈ S ∧ (b 0) ≠ (b (q-1)) ∧ (high (b 0) ∨ high (b (q-1)))))
    (ha : high (b 0))
    (step : ∀ k, k+1 < q → ((b k) ∈ S ∧ (b (k+1)) ∈ S ∧ (b k) ≠ (b (k+1)) ∧ (high (b k) ∨ high (b (k+1)))))
    (w : V) (hw : w ∈ U)
    (wt : G.Adj (conn (b 0) (b (q-1))) w)
    (wa : w ≠ b 0) (wz : w ≠ b (q-1))
    (avoid : ∀ k, k+1 < q → ¬G.Adj w (conn (b k) (b (k+1)))) :
    ∃ f : ℕ → V, (∀ i < 2*q, f i ∈ U) ∧
      (∀ i j, i < 2*q → j < 2*q → f i = f j → i=j) ∧
      (∀ i j, i < 2*q → j < 2*q →
        (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) := by
  let T := conn (b 0) (b (q-1))
  let K (k : ℕ) := conn (b k) (b (k+1))
  let f (i : ℕ) : V :=
    if i=0 then w else if i=1 then T else
      if i%2=0 then b (i/2-1) else K (i/2-1)
  have f0 : f 0 = w := by simp [f]
  have f1 : f 1 = T := by simp [f]
  have fB (k : ℕ) : f (2*k+2) = b k := by
    unfold f
    rw [if_neg (by omega : 2*k+2 ≠ 0),if_neg (by omega : 2*k+2 ≠ 1),
      if_pos (by omega : (2*k+2)%2=0)]
    rw [show (2*k+2)/2-1=k by omega]
  have fK (k : ℕ) : f (2*k+3) = K k := by
    unfold f
    rw [if_neg (by omega : 2*k+3 ≠ 0),if_neg (by omega : 2*k+3 ≠ 1),
      if_neg (by omega : (2*k+3)%2 ≠ 0)]
    rw [show (2*k+3)/2-1=k by omega]
  have indexCases (i : ℕ) (hi : i<2*q) :
      i=0 ∨ i=1 ∨ (∃ k, k+1<q ∧ i=2*k+2) ∨ (∃ k, k+1<q ∧ i=2*k+3) := by
    by_cases i0 : i=0
    · exact Or.inl i0
    by_cases i1 : i=1
    · exact Or.inr (Or.inl i1)
    by_cases e : i%2=0
    · exact Or.inr (Or.inr (Or.inl ⟨i/2-1,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i/2-1,by omega,by omega⟩))
  obtain ⟨wS,wNoBranch,wNoConn⟩ := connector_external G hg S high conn inc hp ha wt wa wz
  have wNT : w ≠ T := wNoConn _ _ hp
  have wNB (k : ℕ) (hk : k<q) : w ≠ b k := by
    intro e
    apply wS
    rw [e]
    exact mem k hk
  have wNK (k : ℕ) (hk : k+1<q) : w ≠ K k := wNoConn _ _ (step k hk)
  have tNB (k : ℕ) (hk : k<q) : T ≠ b k := by
    intro e
    apply (inc _ _ hp).1
    change T ∈ S
    rw [e]
    exact mem k hk
  have kNB (k : ℕ) (hk : k+1<q) (j : ℕ) (hj : j<q) : K k ≠ b j := by
    intro e
    apply (inc _ _ (step k hk)).1
    change K k ∈ S
    rw [e]
    exact mem j hj
  have tNK (k : ℕ) (hk : k+1<q) : T ≠ K k := by
    intro e
    rcases connectors_equal_pair G S high conn inc hp (step k hk) e with h | h
    · have e0 := inj 0 k (by omega) (by omega) h.1
      have e1 := inj (q-1) (k+1) (by omega) (by omega) h.2
      omega
    · have e0 := inj 0 (k+1) (by omega) (by omega) h.1
      omega
  have ki (k l : ℕ) (hk : k+1<q) (hl : l+1<q) (e : K k = K l) : k=l := by
    rcases connectors_equal_pair G S high conn inc (step k hk) (step l hl) e with h | h
    · exact inj k l (by omega) (by omega) h.1
    · have e0 := inj k (l+1) (by omega) (by omega) h.1
      have e1 := inj (k+1) l (by omega) (by omega) h.2
      omega
  have fm (i : ℕ) (hi : i<2*q) : f i ∈ U := by
    rcases indexCases i hi with rfl | rfl | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rw [f0]; exact hw
    · rw [f1]; exact cmem _ _ hp
    · rw [fB]; exact hSU (mem k (by omega))
    · rw [fK]; exact cmem _ _ (step k hk)
  have fi (i j : ℕ) (hi : i<2*q) (hj : j<2*q) (e : f i=f j) : i=j := by
    rcases indexCases i hi with rfl | rfl | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rfl
      · rw [f0,f1] at e
        exact False.elim (wNT e)
      · rw [f0,fB] at e
        exact False.elim (wNB l (by omega) e)
      · rw [f0,fK] at e
        exact False.elim (wNK l hl e)
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rw [f1,f0] at e
        exact False.elim (wNT e.symm)
      · rfl
      · rw [f1,fB] at e
        exact False.elim (tNB l (by omega) e)
      · rw [f1,fK] at e
        exact False.elim (tNK l hl e)
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rw [fB,f0] at e
        exact False.elim (wNB k (by omega) e.symm)
      · rw [fB,f1] at e
        exact False.elim (tNB k (by omega) e.symm)
      · rw [fB k,fB l] at e
        have := inj k l (by omega) (by omega) e
        omega
      · rw [fB,fK] at e
        exact False.elim (kNB l hl k (by omega) e.symm)
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rw [fK,f0] at e
        exact False.elim (wNK k hk e.symm)
      · rw [fK,f1] at e
        exact False.elim (tNK k hk e.symm)
      · rw [fK,fB] at e
        exact False.elim (kNB k hk l (by omega) e)
      · rw [fK k,fK l] at e
        have := ki k l hk hl e
        omega
  have wB (k : ℕ) (hk : k+1<q) : ¬G.Adj w (b k) :=
    wNoBranch _ (mem k (by omega))
  have wK (k : ℕ) (hk : k+1<q) : ¬G.Adj w (K k) := avoid k hk
  have tB (k : ℕ) (hk : k+1<q) : G.Adj T (b k) ↔ k=0 := by
    change G.Adj (conn (b 0) (b (q-1))) (b k) ↔ _
    rw [(inc _ _ hp).2 _ (mem k (by omega))]
    constructor
    · rintro (e|e)
      · exact inj k 0 (by omega) (by omega) e
      · have := inj k (q-1) (by omega) (by omega) e
        omega
    · intro e
      exact Or.inl (congrArg b e)
  have tK (k : ℕ) (hk : k+1<q) : ¬G.Adj T (K k) :=
    connectors_nonadj G hg S high conn inc hp (step k hk)
  have BB (k l : ℕ) (hk : k+1<q) (hl : l+1<q) : ¬G.Adj (b k) (b l) :=
    indep _ (mem k (by omega)) _ (mem l (by omega))
  have BK (k l : ℕ) (hk : k+1<q) (hl : l+1<q) :
      G.Adj (b k) (K l) ↔ k=l ∨ k=l+1 := by
    change G.Adj (b k) (conn (b l) (b (l+1))) ↔ _
    rw [G.adj_comm,(inc _ _ (step l hl)).2 _ (mem k (by omega))]
    constructor
    · rintro (e|e)
      · exact Or.inl (inj k l (by omega) (by omega) e)
      · exact Or.inr (inj k (l+1) (by omega) (by omega) e)
    · rintro (e|e)
      · exact Or.inl (congrArg b e)
      · exact Or.inr (congrArg b e)
  have KK (k l : ℕ) (hk : k+1<q) (hl : l+1<q) : ¬G.Adj (K k) (K l) :=
    connectors_nonadj G hg S high conn inc (step k hk) (step l hl)
  have fa (i j : ℕ) (hi : i<2*q) (hj : j<2*q) :
      G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i := by
    rcases indexCases i hi with rfl | rfl | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · simp [f0]
      · rw [f0,f1]
        exact ⟨fun _ => Or.inl rfl,fun _ => wt.symm⟩
      · rw [f0,fB,iff_false_intro (wB l hl)]
        simp
      · rw [f0,fK,iff_false_intro (wK l hl)]
        simp
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rw [f1,f0]
        exact ⟨fun _ => Or.inr rfl,fun _ => wt⟩
      · simp [f1]
      · rw [f1,fB,tB l hl]
        omega
      · rw [f1,fK,iff_false_intro (tK l hl)]
        simp
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rw [fB,f0,G.adj_comm,iff_false_intro (wB k hk)]
        simp
      · rw [fB,f1,G.adj_comm,tB k hk]
        omega
      · rw [fB k,fB l,iff_false_intro (BB k l hk hl)]
        simp; omega
      · rw [fB,fK,BK k l hk hl]
        omega
    · rcases indexCases j hj with rfl | rfl | ⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩
      · rw [fK,f0,G.adj_comm,iff_false_intro (wK k hk)]
        simp
      · rw [fK,f1,G.adj_comm,iff_false_intro (tK k hk)]
        simp
      · rw [fK,fB,G.adj_comm,BK l k hl hk]
        omega
      · rw [fK k,fK l,iff_false_intro (KK k l hk hl)]
        simp; omega
  exact ⟨f,fm,fi,fa⟩

end Graph133.GirthSixPathLift

namespace Graph133.Girth

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {n d : ℕ}

theorem CoreCycle.parity_pair (C : {c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i<n → j<n → c i=c j → i=j) ∧ (∀ i j, i<n → j<n → (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))}) (hn : n=2*d+4) (hd : 3≤d)
    (hg : 6≤G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i<k → j<k → f i=f j → i=j) → (∀ i j, i<k → j<k → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) → k ≤ (n-1))) (s t : ℕ) (hs : s<n) (ht : t<n)
    (ne : s≠t) (par : t%2=s%2) (high : (d < (U.filter (G.Adj (C.1 s))).card)) :
    ∃ x ∈ U, (∀ i<n, i%2=s%2 → x ≠ C.1 i) ∧
      ∀ i<n, i%2=s%2 → (G.Adj x (C.1 i) ↔ i=s ∨ i=t) := by
  let rot := fun i : ℕ => if s+i < n then s+i else s+i-n
  let spec := cycle_rotate n (by omega) C.1 s hs C.2.2.1 C.2.2.2
  let D : {c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i<n → j<n → c i=c j → i=j) ∧ (∀ i j, i<n → j<n → (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))} := ⟨fun i => C.1 (rot i), fun i hi => C.2.1 _ (spec.2.1 i hi), spec.2.2.1, spec.2.2.2⟩
  have ch (i : ℕ) : D.1 i = C.1 (if s+i < n then s+i else s+i-n) := rfl
  have zero : D.1 0 = C.1 s := by simp [ch,hs]
  let back := fun (i : ℕ) => if s ≤ i then i-s else n+i-s
  have bound (i : ℕ) (hi : i<n) : back i < n := by dsimp [back]; split <;> omega
  have recover (i : ℕ) (hi : i<n) : D.1 (back i) = C.1 i := by
    rw [ch]
    have eq : (if s+back i<n then s+back i else s+back i-n)=i := by
      by_cases le : s ≤ i
      · simp only [back,if_pos le]
        split <;> omega
      · simp only [back,if_neg le]
        split <;> omega
    rw [eq]
  have even (i : ℕ) (p : i%2=s%2) : back i % 2 = 0 := by dsimp [back]; split <;> omega
  have b0 : back s = 0 := by simp [back]
  have bi (i j : ℕ) (hi : i<n) (hj : j<n) (eq : back i=back j) : i=j :=
    C.2.2.1 i j hi hj ((recover i hi).symm.trans ((congrArg D.1 eq).trans (recover j hj)))
  have kpos : 0 < back t := Nat.pos_of_ne_zero (fun e => ne (bi t s ht hs (e.trans b0.symm)).symm)
  obtain ⟨x,hx,xf,xc⟩ := CoreCycle.high_even_pair_zero D hn hd hg maximal (zero ▸ high) (back t) kpos (bound t ht) (even t par)
  refine ⟨x,hx,?_,?_⟩
  · intro i hi p
    rw [← recover i hi]
    exact xf _ (bound i hi) (even i p)
  · intro i hi p
    rw [← recover i hi,xc _ (bound i hi) (even i p)]
    constructor
    · rintro (h|h)
      · exact Or.inl (bi i s hi hs (h.trans b0.symm))
      · exact Or.inr (bi i t hi ht h)
    · rintro (rfl|rfl)
      · exact Or.inl b0
      · exact Or.inr rfl

theorem CoreCycle.branch_system (C : {c : ℕ → V // (∀ i < n, c i ∈ U) ∧ (∀ i j, i<n → j<n → c i=c j → i=j) ∧ (∀ i j, i<n → j<n → (G.Adj (c i) (c j) ↔ i+1=j ∨ j+1=i ∨ (i=0 ∧ j+1=n) ∨ (j=0 ∧ i+1=n)))}) (hn : n=2*d+4) (hd : 3≤d)
    (hg : 6≤G.egirth) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i<k → j<k → f i=f j → i=j) → (∀ i j, i<k → j<k → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) → k ≤ (n-1)))
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (noPair : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → (U.filter (G.Adj x)).card = d →
      (U.filter (G.Adj y)).card = d → False) : ∃ S : Finset V, S ⊆ U ∧ S.card=d+2 ∧ (∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) ∧
    S.card < 2*(S.filter (fun v : V => d < (U.filter (G.Adj v)).card)).card ∧ ∃ conn : V → V → V, ∀ a b : V, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b)) → conn a b ∈ U ∧ conn a b ∉ S ∧ (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b) := by
  classical
  let q := d+2
  obtain ⟨e,he,major⟩ := CoreCycle.high_parity C q (by dsimp [q]; omega) (by dsimp [q]; omega) degree noPair
  let b := fun i => C.1 (2*i+e)
  let S := (range q).image b
  have lim (i : ℕ) (hi : i<q) : 2*i+e<n := by dsimp [q] at hi; omega
  have inj (i j : ℕ) (hi : i<q) (hj : j<q) (eq : b i=b j) : i=j := by
    have := C.2.2.1 _ _ (lim i hi) (lim j hj) eq
    omega
  have sc : S.card = q := (card_image_iff.mpr (fun i hi j hj => inj i j (mem_range.mp hi) (mem_range.mp hj))).trans (card_range q)
  have sub : S ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact C.2.1 _ (lim i (mem_range.mp hi))
  have ind : ∀ x∈S, ∀ y∈S, ¬G.Adj x y := by
    intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have orig := (C.2.2.2 _ _ (lim i (mem_range.mp hi)) (lim j (mem_range.mp hj))).mp h
    omega
  let I := (range q).filter (fun i => (d < (U.filter (G.Adj (b i))).card))
  have images : S.filter (fun v : V => d < (U.filter (G.Adj v)).card) = I.image b := by
    ext x
    constructor
    · intro hx
      obtain ⟨hs,h⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨bnd,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,bnd,rfl⟩,h⟩
  have hcard : (S.filter (fun v : V => d < (U.filter (G.Adj v)).card)).card = I.card := by
    rw [images]
    apply card_image_iff.mpr
    intro i hi j hj
    exact inj i j (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  have one (a z : V) (ha : a∈S) (hz : z∈S) (az : a≠z) (high : (d < (U.filter (G.Adj a)).card)) :
      ∃ x∈U, x∉S ∧ (∀ v∈S, G.Adj x v ↔ v=a ∨ v=z) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have sep : 2*i+e ≠ 2*j+e := fun eq => az (congrArg C.1 eq)
    obtain ⟨x,hx,xf,xc⟩ := CoreCycle.parity_pair C hn hd hg maximal _ _ (lim _ (mem_range.mp hi)) (lim _ (mem_range.mp hj))
      sep (by omega) high
    refine ⟨x,hx,?_,?_⟩
    · rintro membership
      obtain ⟨k,hk,eq⟩ := mem_image.mp membership
      exact xf _ (lim _ (mem_range.mp hk)) (by omega) eq.symm
    · intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      have h := xc _ (lim _ (mem_range.mp hk)) (by omega)
      constructor
      · intro edge
        rcases h.mp edge with h|h
        · exact Or.inl (congrArg C.1 h)
        · exact Or.inr (congrArg C.1 h)
      · rintro (eq|eq)
        · exact h.mpr (Or.inl (C.2.2.1 _ _ (lim _ (mem_range.mp hk)) (lim _ (mem_range.mp hi)) eq))
        · exact h.mpr (Or.inr (C.2.2.1 _ _ (lim _ (mem_range.mp hk)) (lim _ (mem_range.mp hj)) eq))
  have both (a z : V) (v : (a ∈ S ∧ z ∈ S ∧ a ≠ z ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) z))) :
      ∃ x∈U, x∉S ∧ (∀ y∈S, G.Adj x y ↔ y=a ∨ y=z) := by
    rcases v.2.2.2 with h|h
    · exact one a z v.1 v.2.1 v.2.2.1 h
    · obtain ⟨x,hx,xf,xc⟩ := one z a v.2.1 v.1 v.2.2.1.symm h
      exact ⟨x,hx,xf,fun y hy => (xc y hy).trans or_comm⟩
  let conn := fun a z => if v : (a ∈ S ∧ z ∈ S ∧ a ≠ z ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) z)) then Classical.choose (both a z v) else a
  refine ⟨S,sub,sc,ind,?_,conn,?_⟩
  · rw [sc,hcard]
    exact major
  · intro a z v
    simpa only [conn,dif_pos v] using Classical.choose_spec (both a z v)


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset
open Graph133.GirthSixConnectors

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {d : ℕ}

theorem BranchSystem.designated [DecidableEq V] (S : Finset V) (card : S.card=d+2) (majority : S.card<2*(S.filter (fun v : V => d < (U.filter (G.Adj v)).card)).card) (hd : 3 ≤ d) :
    ∃ a b : S, a ≠ b ∧ (d < (U.filter (G.Adj a)).card) ∧ (¬ (d < (U.filter (G.Adj b)).card) ∨ ∀ v : S, (d < (U.filter (G.Adj v)).card)) := by
  classical
  have count := majority
  have full := card
  have hasHigh : (S.filter (fun v : V => d < (U.filter (G.Adj v)).card)).Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hasHigh
  obtain ⟨um,uh⟩ := mem_filter.mp hu
  let a : S := ⟨u,um⟩
  by_cases allHigh : ∀ v : S, (d < (U.filter (G.Adj v)).card)
  · have card := card_erase_add_one um
    have nonempty : (S.erase u).Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := nonempty
    obtain ⟨ne,vm⟩ := mem_erase.mp hv
    exact ⟨a,⟨v,vm⟩,fun eq => ne (congrArg Subtype.val eq).symm,uh,Or.inr allHigh⟩
  · obtain ⟨b,bh⟩ := not_forall.mp allHigh
    have ah : (d < (U.filter (G.Adj a)).card) := uh
    exact ⟨a,b,fun eq => bh (eq ▸ ah),ah,Or.inl bh⟩

theorem BranchSystem.third_neighbor [DecidableEq V] (S : Finset V) (subset : S ⊆ U) (conn : V → V → V)
    (incidence : ∀ a b : V, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b)) → conn a b ∈ U ∧ conn a b ∉ S ∧ (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b)) (hd : 3 ≤ d)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card) (a b : S)
    (p : (a.val ∈ S ∧ b.val ∈ S ∧ a.val ≠ b.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b.val))) :
    ∃ w ∈ U, G.Adj (conn a b) w ∧ w ≠ a.val ∧ w ≠ b.val := by
  classical
  let N := U.filter (G.Adj (conn a b))
  obtain ⟨cu,_,inc⟩ := incidence a b p
  have xN : a.val ∈ N := mem_filter.mpr ⟨subset a.property,(inc a a.property).mpr (Or.inl rfl)⟩
  have yN : b.val ∈ N.erase a.val := mem_erase.mpr ⟨p.2.2.1.symm,mem_filter.mpr
    ⟨subset b.property,(inc b b.property).mpr (Or.inr rfl)⟩⟩
  have h1 := card_erase_add_one xN
  have h2 := card_erase_add_one yN
  have mn : d ≤ N.card := degree _ cu
  have left : ((N.erase a.val).erase b.val).Nonempty := card_pos.mp (by omega)
  obtain ⟨w,hw⟩ := left
  obtain ⟨wb,hw⟩ := mem_erase.mp hw
  obtain ⟨wa,hw⟩ := mem_erase.mp hw
  obtain ⟨wu,e⟩ := mem_filter.mp hw
  exact ⟨w,wu,e,wa,wb⟩

theorem BranchSystem.forbidden_symm (S : Finset V) (conn : V → V → V)
    (incidence : ∀ a b : V, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b)) → conn a b ∈ U ∧ conn a b ∉ S ∧ (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b)) (hg : 6 ≤ G.egirth) (w : V)
    {a b : S} (h : ((a.val ∈ S ∧ b.val ∈ S ∧ a.val ≠ b.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b.val)) ∧ G.Adj w (conn a.val b.val))) : ((b.val ∈ S ∧ a.val ∈ S ∧ b.val ≠ a.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) b.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) a.val)) ∧ G.Adj w (conn b.val a.val)) := by
  rcases h with ⟨p,e⟩
  have swap := connectors_swap G hg S (fun v : V => d < (U.filter (G.Adj v)).card) conn (fun x y v => (incidence x y v).2) p
  exact ⟨⟨p.2.1,p.1,p.2.2.1.symm,p.2.2.2.symm⟩,swap ▸ e⟩

theorem BranchSystem.forbidden_unique [DecidableEq V] (S : Finset V) (conn : V → V → V)
    (incidence : ∀ a b : V, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b)) → conn a b ∈ U ∧ conn a b ∉ S ∧ (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b)) (hg : 6 ≤ G.egirth) (w : V)
    (outside : w ∉ S) {a b c : S} (u : ((a.val ∈ S ∧ b.val ∈ S ∧ a.val ≠ b.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b.val)) ∧ G.Adj w (conn a.val b.val))) (v : ((a.val ∈ S ∧ c.val ∈ S ∧ a.val ≠ c.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) c.val)) ∧ G.Adj w (conn a.val c.val))) : b=c := by
  rcases u with ⟨p,hp⟩
  rcases v with ⟨q,hq⟩
  have inc := fun x y h => (incidence x y h).2
  by_cases eq : conn a b = conn a c
  · rcases connectors_equal_pair G S (fun v : V => d < (U.filter (G.Adj v)).card) conn inc p q eq with same|swap
    · exact Subtype.ext same.2
    · exact (p.2.2.1 swap.2.symm).elim
  · exact (connector_hits_disjoint G hg S (fun v : V => d < (U.filter (G.Adj v)).card) conn inc p q outside eq hp hq
      a.val (Or.inl rfl) (Or.inl rfl)).elim


end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph Finset Graph133.GirthSixConnectors

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {d : ℕ}

theorem BranchSystem.longer_path_of_order (S : Finset V) (subset : S ⊆ U) (card : S.card = d+2)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y)
    (majority : S.card < 2*(S.filter (fun v : V => d < (U.filter (G.Adj v)).card)).card)
    (conn : V → V → V) (incidence : ∀ a b : V, (a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a ∨ (fun v : V => d < (U.filter (G.Adj v)).card) b)) → conn a b ∈ U ∧ conn a b ∉ S ∧ (∀ v ∈ S, G.Adj (conn a b) v ↔ v=a ∨ v=b)) (hd : 3 ≤ d) (hg : 6 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card) (maximal : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i<k → j<k → f i=f j → i=j) → (∀ i j, i<k → j<k → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) → k ≤ (2*d+3)))
    (ordering : ∀ {β : Type} [Fintype β] [DecidableEq β] (high : β → Prop) [DecidablePred high]
    (R : β → β → Prop) (a b : β), 5 ≤ Fintype.card β →
    Fintype.card β < 2*((univ : Finset β).filter high).card → high a → a≠b →
    (¬high b ∨ ∀v,high v) → (∀{x y},R x y → R y x) → (∀ x y z,R x y → R x z → y=z) → R a b →
    ∃ p : List β, p.head?=some a ∧ p.getLast?=some b ∧ p.Nodup ∧ p.length=Fintype.card β ∧
      p.IsChain (fun x y => (high x ∨ high y) ∧ ¬R x y)) : False := by
  classical
  obtain ⟨a,z,az,ah,zh⟩ := BranchSystem.designated S card majority hd
  let H := fun v : S => (d < (U.filter (G.Adj v.val)).card)
  have av : a.val≠z.val := fun eq => az (Subtype.ext eq)
  have valid : (a.val ∈ S ∧ z.val ∈ S ∧ a.val ≠ z.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) a.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) z.val)) := ⟨a.property,z.property,av,Or.inl ah⟩
  obtain ⟨w,wu,wt,wa,wz⟩ := BranchSystem.third_neighbor S subset conn incidence hd degree a z valid
  let inc := fun x y h => (incidence x y h).2
  let forbidden := fun (x y : S) => (x.val ∈ S ∧ y.val ∈ S ∧ x.val ≠ y.val ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) x.val ∨ (fun v : V => d < (U.filter (G.Adj v)).card) y.val)) ∧ G.Adj w (conn x.val y.val)
  have outside := (connector_external G hg S (fun v : V => d < (U.filter (G.Adj v)).card) conn inc valid ah wt wa wz).1
  have qsize : Fintype.card S=d+2 := (Fintype.card_coe _).trans card
  let A := (univ : Finset S).filter H
  let emb := Function.Embedding.subtype (fun v => v∈S)
  have mapEq : A.map emb = S.filter (fun v : V => d < (U.filter (G.Adj v)).card) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨xm,xh⟩ := mem_filter.mp hx
      exact mem_map.mpr ⟨⟨x,xm⟩,mem_filter.mpr ⟨mem_univ _,xh⟩,rfl⟩
  have ma : Fintype.card S < 2*A.card := by
    have count := majority
    rw [← mapEq,card_map] at count
    simpa only [Fintype.card_coe] using count
  obtain ⟨p,hp,lp,nd,sz,edges⟩ := ordering H forbidden a z (by omega) ma ah az zh
    (BranchSystem.forbidden_symm S conn incidence hg w) (fun _ _ _ => BranchSystem.forbidden_unique S conn incidence hg w outside) ⟨valid,wt.symm⟩
  let q := d+2
  have len : p.length=q := sz.trans qsize
  have hq : 5≤q := by dsimp [q]; omega
  let idx := fun i => if hi : i<p.length then p[i] else a
  let b := fun i => (idx i).val
  have atIndex (i : ℕ) (hi : i<q) : idx i = p[i]'(by omega) := by simp only [idx,dif_pos (show i<p.length by omega)]
  have u : idx 0 = a := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hp
    exact (atIndex 0 (by omega)).trans (Option.some.inj hp)
  have v : idx (q-1) = z := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at lp
    subst q
    simpa only [← len,idx,dif_pos (show p.length-1<p.length by omega)] using Option.some.inj lp
  have ba : b 0 = a.val := congrArg Subtype.val u
  have bz : b (q-1) = z.val := congrArg Subtype.val v
  have bi (i j : ℕ) (hi : i<q) (hj : j<q) (h : b i=b j) : i=j := by
    have eq : idx i=idx j := Subtype.ext h
    rw [atIndex i hi,atIndex j hj] at eq
    exact nd.getElem_inj_iff.mp eq
  have consecutive (i : ℕ) (hi : i+1<q) :
      (H (idx i) ∨ H (idx (i+1))) ∧ ¬forbidden (idx i) (idx (i+1)) := by
    rw [atIndex i (by omega),atIndex (i+1) hi]
    exact (List.isChain_iff_getElem.mp edges) i (by omega)
  have step (i : ℕ) (hi : i+1<q) : ((b i) ∈ S ∧ (b (i+1)) ∈ S ∧ (b i) ≠ (b (i+1)) ∧ ((fun v : V => d < (U.filter (G.Adj v)).card) (b i) ∨ (fun v : V => d < (U.filter (G.Adj v)).card) (b (i+1)))) :=
    ⟨(idx i).property,(idx (i+1)).property,fun eq => by have := bi i (i+1) (by omega) hi eq; omega,
      (consecutive i hi).1⟩
  obtain ⟨f,fm,fi,fa⟩ := Graph133.GirthSixPathLift.lift_branch_path G hg U S subset independent
    (fun v : V => d < (U.filter (G.Adj v)).card) conn inc (fun x y h => (incidence x y h).1) q hq b (fun i _ => (idx i).property) bi
    (by rw [ba,bz]; exact valid) (by rw [ba]; exact ah) step w wu (by rw [ba,bz]; exact wt)
    (by rw [ba]; exact wa) (by rw [bz]; exact wz) (fun i hi e => (consecutive i hi).2 ⟨step i hi,e⟩)
  have large := maximal (2*q) f fm fi fa
  dsimp [q] at large
  omega

theorem girth_six_odd_degree_bound_of_order [Fintype V] [Nontrivial V] (ordering : ∀ {β : Type} [Fintype β] [DecidableEq β] (high : β → Prop) [DecidablePred high]
    (R : β → β → Prop) (a b : β), 5 ≤ Fintype.card β →
    Fintype.card β < 2*((univ : Finset β).filter high).card → high a → a≠b →
    (¬high b ∨ ∀v,high v) → (∀{x y},R x y → R y x) → (∀ x y z,R x y → R x z → y=z) → R a b →
    ∃ p : List β, p.head?=some a ∧ p.getLast?=some b ∧ p.Nodup ∧ p.length=Fintype.card β ∧
      p.IsChain (fun x y => (high x ∨ high y) ∧ ¬R x y))
    (gap : 9≤G.path) (odd : G.path%2=1) (hg : 6≤G.egirth) :
    2*Nat.card G.edgeSet ≤ (G.path-4)*Fintype.card V := by
  by_contra! dense
  let d := (G.path-3)/2
  have hd : 3≤d := by dsimp [d]; omega
  have path : G.path=2*d+3 := by dsimp [d]; omega
  have k : G.path-4=2*d-1 := by omega
  rw [k] at dense
  obtain ⟨U,degree,noPair,maximal,⟨C⟩⟩ := odd_core_long_cycle hd path hg dense
  have bound : (∀ (k : ℕ) (f : ℕ → V), (∀ i < k, f i ∈ U) → (∀ i j, i<k → j<k → f i=f j → i=j) → (∀ i j, i<k → j<k → (G.Adj (f i) (f j) ↔ i+1=j ∨ j+1=i)) → k ≤ ((2*d+4)-1)) := by rwa [show 2*d+4-1=2*d+3 by omega]
  obtain ⟨S,subset,card,independent,majority,conn,incidence⟩ := CoreCycle.branch_system C rfl hd hg bound degree noPair
  exact BranchSystem.longer_path_of_order S subset card independent majority conn incidence hd hg degree maximal ordering


end Graph133.Girth

namespace Graph133.Girth

open Finset

/-- Insert a new vertex into a matching-avoiding order with a fixed free first vertex.
    Either append it, or, when its unique forbidden partner is the old last vertex,
    insert it immediately after the first vertex. -/
lemma matching_order_insert {V : Type*} [DecidableEq V] (R : V → V → Prop)
    (hsym : forall {x y}, R x y → R y x) (hmatch : ∀ x y z, R x y → R x z → y=z)
    (a x : V) (ha : ∀ y, ¬R a y) (L : List V)
    (hhead : L.head? = some a) (hlen : 3 ≤ L.length) (hnd : L.Nodup)
    (hchain : L.IsChain (fun u v => ¬R u v)) (hx : x ∉ L) :
    ∃ L' : List V, L'.head? = some a ∧ 3 ≤ L'.length ∧ L'.Nodup ∧
      L'.toFinset = insert x L.toFinset ∧ L'.IsChain (fun u v => ¬R u v) := by
  classical
  obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp hhead
  cases T with
  | nil => simp at hlen
  | cons b T =>
    cases T with
    | nil => simp at hlen
    | cons c T =>
      let z := (c::T).getLast (by simp)
      have hzmem : z ∈ c::T := List.getLast_mem (by simp)
      have hlast : (a::b::c::T).getLast? = some z := by
        rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil (by simp)]
        exact List.getLast?_eq_some_getLast (by simp)
      by_cases hzx : R z x
      · have hbz : b ≠ z := by
          intro e
          have hnb := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
          exact hnb (e.symm ▸ hzmem)
        have hxb : ¬R x b := fun h => hbz (hmatch x b z h (hsym hzx))
        have hax : a ≠ x := by
          intro e
          apply hx
          simp [← e]
        have hxtail : x ∉ b::c::T := fun h => hx (List.mem_cons_of_mem a h)
        have hnd' : (a::x::b::c::T).Nodup := by
          exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hax
            (List.nodup_cons.mp hnd).1,
            List.nodup_cons.mpr ⟨hxtail,(List.nodup_cons.mp hnd).2⟩⟩
        refine ⟨a::x::b::c::T,rfl,by simp,hnd',?_,?_⟩
        · ext v
          simp [or_left_comm]
        · exact List.isChain_cons_cons.mpr ⟨ha x,List.isChain_cons_cons.mpr
            ⟨hxb,(List.isChain_cons_cons.mp hchain).2⟩⟩
      · let L₀ := a::b::c::T
        have hdis : List.Disjoint L₀ [x] := by
          intro u hu hu'
          have e : u=x := by simpa using hu'
          exact hx (e ▸ hu)
        have hnd' : (L₀++[x]).Nodup := List.Nodup.append hnd (by simp) hdis
        have hchain' : (L₀++[x]).IsChain (fun u v => ¬R u v) := by
          apply List.IsChain.append hchain (List.isChain_singleton x)
          intro u hu v hv
          have eu : u=z := (show z=u from by simpa [L₀, hlast] using hu).symm
          have ev : v=x := (show x=v from by simpa using hv).symm
          simpa [eu,ev] using hzx
        refine ⟨L₀++[x],by simp [L₀],by simp [L₀],hnd',?_,hchain'⟩
        ext v
        simp [L₀, or_left_comm]

/-- A finite set of at least four vertices with a free designated first vertex can
    be ordered with no consecutive forbidden matching pair. -/
theorem matching_free_order {V : Type*} [DecidableEq V] (R : V → V → Prop)
    (hsym : forall {x y}, R x y → R y x) (hmatch : ∀ x y z, R x y → R x z → y=z)
    (S : Finset V) (a : V) (haS : a∈S) (hS : 4≤S.card) (ha : ∀ y, ¬R a y) :
    ∃ L : List V, L.head?=some a ∧ L.Nodup ∧ L.toFinset=S ∧
      3 ≤ L.length ∧ L.IsChain (fun x y => ¬R x y) := by
  classical
  let T := S.erase a
  have hT : 3≤T.card := by
    dsimp [T]
    rw [Finset.card_erase_of_mem haS]
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (show 1<T.card by omega)
  obtain ⟨b,hb,c,hc,hbc,hrel⟩ : ∃ b∈T, ∃ c∈T, b≠c ∧ ¬R b c := by
    by_cases h : R u v
    · have hcards : ({u,v} : Finset V).card < T.card := by
        simp [huv]
        omega
      obtain ⟨w,hw,hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcards
      have hwu : w ≠ u := fun e => hwn (by simp [e])
      have hwv : w ≠ v := fun e => hwn (by simp [e])
      exact ⟨u,hu,w,hw,hwu.symm,fun huw => hwv (hmatch u w v huw h)⟩
    · exact ⟨u,hu,v,hv,huv,h⟩
  have hba : b≠a := (Finset.mem_erase.mp hb).1
  have hca : c≠a := (Finset.mem_erase.mp hc).1
  let B : Finset V := {a,b,c}
  have hBS : B⊆S := by
    intro x hx
    have : x=a ∨ x=b ∨ x=c := by simpa [B] using hx
    rcases this with rfl | rfl | rfl
    · exact haS
    · exact (Finset.mem_erase.mp hb).2
    · exact (Finset.mem_erase.mp hc).2
  have hbuild : ∀ U : Finset V, B⊆U → ∃ L : List V,
      L.head?=some a ∧ 3≤L.length ∧ L.Nodup ∧ L.toFinset=U ∧
      L.IsChain (fun x y => ¬R x y) := by
    intro U
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      intro hBU
      by_cases hEq : U=B
      · subst U
        refine ⟨[a,b,c],rfl,by simp,?_,?_,?_⟩
        · simp [hba.symm,hca.symm,hbc]
        · ext x
          simp [B]
        · exact List.isChain_cons_cons.mpr ⟨ha b,List.isChain_cons_cons.mpr
            ⟨hrel,List.isChain_singleton c⟩⟩
      · have hproper : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hBU,Ne.symm hEq⟩
        obtain ⟨x,hxU,hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hproper)
        have hsub : B ⊆ U.erase x := by
          intro y hy
          exact Finset.mem_erase.mpr ⟨fun e => hxB (e ▸ hy),hBU hy⟩
        obtain ⟨L,hh,hl,hn,hf,hcL⟩ := ih (U.erase x) (Finset.erase_ssubset hxU) hsub
        have hxL : x ∉ L := by
          intro hx
          have hx' := List.mem_toFinset.mpr hx
          rw [hf] at hx'
          exact (Finset.mem_erase.mp hx').1 rfl
        obtain ⟨L',hh',hl',hn',hf',hcL'⟩ := matching_order_insert R hsym hmatch a x ha L hh hl hn hcL hxL
        refine ⟨L',hh',hl',hn',?_,hcL'⟩
        rw [hf',hf,Finset.insert_erase hxU]
  obtain ⟨L,hh,hl,hn,hf,hcL⟩ := hbuild S hBS
  exact ⟨L,hh,hn,hf,hl,hcL⟩

end Graph133.Girth

namespace Graph133.Girth

open Finset

/-- Assign remaining low vertices to distinct allowed gaps. Each low forbids at most
    two gaps, each gap is forbidden by at most two lows, and in the three-gap
    borderline distinct lows cannot forbid the identical pair of gaps. -/
theorem gap_assignment {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (G : Finset β) (bad : α → Finset β) (hg : 3 ≤ G.card)
    (hcount : Fintype.card α ≤ G.card)
    (hbad : ∀ x, bad x ⊆ G ∧ (bad x).card ≤ 2)
    (hspread : ∀ g ∈ G, ((univ : Finset α).filter (fun x => g ∈ bad x)).card ≤ 2)
    (hborder : G.card = 3 → ∀ x y, x ≠ y → (bad x).card = 2 →
      (bad y).card = 2 → bad x ≠ bad y) :
    ∃ f : α ↪ β, ∀ x, f x ∈ G ∧ f x ∉ bad x := by
  let allowed : α → Finset β := fun x => G \ bad x
  have hcards (x : α) : (allowed x).card + (bad x).card = G.card :=
    Finset.card_sdiff_add_card_eq_card (hbad x).1
  have hcardA (x : α) : G.card-2 ≤ (allowed x).card := by
    have := hcards x
    have := (hbad x).2
    omega
  have hall : ∀ S : Finset α, S.card ≤ (S.biUnion allowed).card := by
    intro S
    have hsub (x : α) (hx : x ∈ S) : allowed x ⊆ S.biUnion allowed := by
      intro g hgx
      exact Finset.mem_biUnion.mpr ⟨x,hx,hgx⟩
    by_cases hsmall : S.card ≤ 2
    · by_cases hzero : S.card = 0
      · omega
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        have hxcard := Finset.card_le_card (hsub x hx)
        have hax := hcardA x
        by_cases hg4 : 4 ≤ G.card
        · omega
        · by_cases hs1 : S.card ≤ 1
          · omega
          · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
            by_contra hnot
            have haC := Finset.card_le_card (hsub a ha)
            have hbC := Finset.card_le_card (hsub b hb)
            have haMin := hcardA a
            have hbMin := hcardA b
            have heqa : allowed a = S.biUnion allowed :=
              Finset.eq_of_subset_of_card_le (hsub a ha) (by omega)
            have heqb : allowed b = S.biUnion allowed :=
              Finset.eq_of_subset_of_card_le (hsub b hb) (by omega)
            have heq : allowed a = allowed b := heqa.trans heqb.symm
            have hBadA : (bad a).card = 2 := by
              have := hcards a
              omega
            have hBadB : (bad b).card = 2 := by
              have := hcards b
              omega
            apply hborder (by omega) a b hab hBadA hBadB
            ext g
            by_cases hgmem : g ∈ G
            · have h : g ∈ allowed a ↔ g ∈ allowed b := by rw [heq]
              simp only [allowed, Finset.mem_sdiff, hgmem, true_and] at h
              constructor
              · intro ha'
                by_contra hb'
                exact (h.mpr hb') ha'
              · intro hb'
                by_contra ha'
                exact (h.mp ha') hb'
            · exact iff_of_false (fun h => hgmem ((hbad a).1 h))
                (fun h => hgmem ((hbad b).1 h))
    · have hFull : G ⊆ S.biUnion allowed := by
        intro g hgmem
        by_contra hnot
        have hSbad : S ⊆ (univ : Finset α).filter (fun x => g ∈ bad x) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hxb
          have hallowed : g ∈ allowed x := Finset.mem_sdiff.mpr ⟨hgmem,hxb⟩
          exact hnot (Finset.mem_biUnion.mpr ⟨x,hx,hallowed⟩)
        have := Finset.card_le_card hSbad
        have := hspread g hgmem
        omega
      have hSC := Finset.card_le_univ S
      have hGC := Finset.card_le_card hFull
      omega
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  exact ⟨⟨f,hf⟩, fun x => Finset.mem_sdiff.mp (hm x)⟩

end Graph133.Girth

namespace Graph133.Girth

open Finset

/-- On a linear high-vertex order, the forbidden matching incidence satisfies the
    abstract Hall gap conditions, including the three-gap borderline. -/
theorem linear_gap_assignment {A V : Type*} [Fintype A] [DecidableEq A]
    (n : ℕ) (hn : 3 ≤ n) (H : Fin (n+1) ↪ V) (R : A → V → Prop)
    (hrow : ∀ a u v, R a u → R a v → u=v)
    (hcol : ∀ v a b, R a v → R b v → a=b)
    (hcount : Fintype.card A ≤ n) :
    ∃ f : A ↪ Fin n, ∀ a, ¬ R a (H (f a).castSucc) ∧ ¬ R a (H (f a).succ) := by
  classical
  let G : Finset (Fin n) := univ
  let bad : A → Finset (Fin n) := fun a => univ.filter
    (fun j => R a (H j.castSucc) ∨ R a (H j.succ))
  have unpack (a : A) (j : Fin n) (hj : j ∈ bad a) :
      ∃ i : Fin (n+1), (i.val=j.val ∨ i.val=j.val+1) ∧ R a (H i) := by
    have hh := (Finset.mem_filter.mp hj).2
    rcases hh with ha | hb
    · exact ⟨j.castSucc,Or.inl rfl,ha⟩
    · exact ⟨j.succ,Or.inr rfl,hb⟩
  have hbad (a : A) : bad a ⊆ G ∧ (bad a).card≤2 := by
    refine ⟨Finset.subset_univ _,?_⟩
    by_contra hnot
    obtain ⟨j,hj,k,hk,l,hl,hjk,hjl,hkl⟩ := Finset.two_lt_card.mp (by omega : 2<(bad a).card)
    obtain ⟨i,hi,hir⟩ := unpack a j hj
    obtain ⟨u,hu,hur⟩ := unpack a k hk
    obtain ⟨v,hv,hvr⟩ := unpack a l hl
    have hiu : i=u := H.injective (hrow a _ _ hir hur)
    have hiv : i=v := H.injective (hrow a _ _ hir hvr)
    rw [← hiu] at hu
    rw [← hiv] at hv
    have h1 : j.val≠k.val := fun h => hjk (Fin.ext h)
    have h2 : j.val≠l.val := fun h => hjl (Fin.ext h)
    have h3 : k.val≠l.val := fun h => hkl (Fin.ext h)
    omega
  have hspread : ∀ j ∈ G, ((univ : Finset A).filter (fun a => j ∈ bad a)).card≤2 := by
    intro j _
    by_contra hnot
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp
      (by omega : 2<((univ : Finset A).filter (fun a => j∈bad a)).card)
    obtain ⟨u,hu,hur⟩ := unpack a j (Finset.mem_filter.mp ha).2
    obtain ⟨v,hv,hvr⟩ := unpack b j (Finset.mem_filter.mp hb).2
    obtain ⟨w,hw,hwr⟩ := unpack c j (Finset.mem_filter.mp hc).2
    have h1 : u.val≠v.val := by
      intro e
      have e' : u=v := Fin.ext e
      rw [← e'] at hvr
      exact hab (hcol _ a b hur hvr)
    have h2 : u.val≠w.val := by
      intro e
      have e' : u=w := Fin.ext e
      rw [← e'] at hwr
      exact hac (hcol _ a c hur hwr)
    have h3 : v.val≠w.val := by
      intro e
      have e' : v=w := Fin.ext e
      rw [← e'] at hwr
      exact hbc (hcol _ b c hvr hwr)
    omega
  have hborder : G.card=3 → ∀ a b, a≠b → (bad a).card=2 →
      (bad b).card=2 → bad a≠bad b := by
    intro _ a b hab hca _ hEq
    obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp (show 1<(bad a).card by omega)
    have hjb : j∈bad b := hEq ▸ hj
    have hkb : k∈bad b := hEq ▸ hk
    obtain ⟨u,hu,hur⟩ := unpack a j hj
    obtain ⟨u',hu',hur'⟩ := unpack a k hk
    obtain ⟨v,hv,hvr⟩ := unpack b j hjb
    obtain ⟨v',hv',hvr'⟩ := unpack b k hkb
    have heu : u=u' := H.injective (hrow a _ _ hur hur')
    have hev : v=v' := H.injective (hrow b _ _ hvr hvr')
    rw [← heu] at hu'
    rw [← hev] at hv'
    have hjkv : j.val≠k.val := fun h => hjk (Fin.ext h)
    have huv : u=v := Fin.ext (by omega)
    rw [← huv] at hvr
    exact hab (hcol _ a b hur hvr)
  have hG : G.card=n := by simp [G]
  obtain ⟨f,hf⟩ := gap_assignment G bad (by omega) (by omega) hbad hspread hborder
  refine ⟨f,?_⟩
  intro a
  have hno := (hf a).2
  constructor
  · intro h
    exact hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩)
  · intro h
    exact hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr h⟩)

end Graph133.Girth

namespace Graph133.Girth

/-- Insert each member of a disjoint low family into its unique assigned gap of an
    ordered high family. The resulting path starts and ends at the first and last highs. -/
theorem interleave_order {A V : Type*} (n : ℕ) (H : Fin (n+1) ↪ V) (L : A ↪ V)
    (f : A ↪ Fin n) (hdisj : ∀ a i, L a ≠ H i) (R : V → V → Prop)
    (hHH : ∀ j : Fin n, R (H j.castSucc) (H j.succ))
    (hHL : ∀ a, R (H (f a).castSucc) (L a) ∧ R (L a) (H (f a).succ)) :
    ∃ p : List V, p.head?=some (H 0) ∧ p.getLast?=some (H (Fin.last n)) ∧
      p.Nodup ∧ p.IsChain R ∧ ∀ v, v ∈ p ↔ (∃ i, H i=v) ∨ (∃ a, L a=v) := by
  classical
  let seg : Fin (n+1) → List V := fun i =>
    if he : ∃ a, (f a).val=i.val then [H i, L (Classical.choose he)] else [H i]
  have hmem (i : Fin (n+1)) (v : V) : v∈seg i ↔
      v=H i ∨ ∃ a, (f a).val=i.val ∧ v=L a := by
    dsimp [seg]
    split
    next he =>
      have hf := Classical.choose_spec he
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact Or.inl h
        · exact Or.inr ⟨Classical.choose he,hf,by simpa using h⟩
      · rintro (h | ⟨a,ha,hv⟩)
        · simp [h]
        · have heq : Classical.choose he = a := f.injective (Fin.ext (hf.trans ha.symm))
          simp [heq,hv]
    next he =>
      constructor
      · intro hm
        exact Or.inl (by simpa using hm)
      · rintro (hm | ⟨a,ha,_⟩)
        · simp [hm]
        · exact (he ⟨a,ha⟩).elim
  have hhead (i : Fin (n+1)) : (seg i).head?=some (H i) := by
    dsimp [seg]
    split <;> rfl
  have hne (i : Fin (n+1)) : seg i ≠ [] := by
    intro he
    have h := hhead i
    rw [he] at h
    simp at h
  have hsegNd (i : Fin (n+1)) : (seg i).Nodup := by
    dsimp [seg]
    split
    next he => simp [(hdisj (Classical.choose he) i).symm]
    next _ => simp
  have hsegDis (i j : Fin (n+1)) (hij : i≠j) : List.Disjoint (seg i) (seg j) := by
    intro v hi hj
    rcases (hmem i v).mp hi with hvi | ⟨a,ha,hvi⟩
    · rcases (hmem j v).mp hj with hvj | ⟨b,hb,hvj⟩
      · exact hij (H.injective (hvi.symm.trans hvj))
      · exact hdisj b i (hvj.symm.trans hvi)
    · rcases (hmem j v).mp hj with hvj | ⟨b,hb,hvj⟩
      · exact hdisj a j (hvi.symm.trans hvj)
      · have hab : a=b := L.injective (hvi.symm.trans hvj)
        subst b
        exact hij (Fin.ext (ha.symm.trans hb))
  have hnodi : (List.ofFn seg).flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨?_,List.pairwise_ofFn.mpr (fun i j hij => hsegDis i j (ne_of_lt hij))⟩
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact hsegNd i
  have hsegChain (i : Fin (n+1)) : (seg i).IsChain R := by
    dsimp [seg]
    split
    next he =>
      have hi : i=(f (Classical.choose he)).castSucc := Fin.ext (Classical.choose_spec he).symm
      apply List.isChain_pair.mpr
      exact (congrArg H hi).symm ▸ (hHL (Classical.choose he)).1
    next _ => exact List.isChain_singleton _
  have hlinks : (List.ofFn seg).IsChain
      (fun l₁ l₂ => ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, R x y) := by
    apply List.isChain_ofFn.mpr
    intro i hi x hx y hy
    let j : Fin n := ⟨i,by omega⟩
    change x ∈ (seg j.castSucc).getLast? at hx
    change y ∈ (seg j.succ).head? at hy
    have ey : H j.succ=y := by simpa [hhead] using hy
    rw [← ey]
    dsimp [seg] at hx
    split at hx
    next he =>
      have hf : f (Classical.choose he)=j := Fin.ext (Classical.choose_spec he)
      have ex : L (Classical.choose he)=x := by simpa using hx
      rw [← ex]
      simpa only [hf] using (hHL (Classical.choose he)).2
    next _ =>
      have ex : H j.castSucc=x := by simpa using hx
      rw [← ex]
      exact hHH j
  have hnill : [] ∉ List.ofFn seg := by
    intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact hne i hi
  have hchain : ((List.ofFn seg).flatten).IsChain R := by
    refine (List.isChain_flatten hnill).mpr ⟨?_,hlinks⟩
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact hsegChain i
  have hfirst : ((List.ofFn seg).flatten).head?=some (H 0) := by
    rw [List.ofFn_succ,List.flatten_cons,List.head?_append_of_ne_nil _ (hne _),hhead]
  have hsegLast : seg (Fin.last n)=[H (Fin.last n)] := by
    dsimp [seg]
    split
    next he =>
      have hf := Classical.choose_spec he
      have hlt := (f (Classical.choose he)).isLt
      exact False.elim (by omega)
    next _ => rfl
  have hlast : ((List.ofFn seg).flatten).getLast?=some (H (Fin.last n)) := by
    rw [List.ofFn_succ_last,List.flatten_append]
    simp [hsegLast]
  refine ⟨(List.ofFn seg).flatten,hfirst,hlast,hnodi,hchain,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨l,hl,hvl⟩ := List.mem_flatten.mp hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    rcases (hmem i v).mp hvl with h | ⟨a,_,h⟩
    · exact Or.inl ⟨i,h.symm⟩
    · exact Or.inr ⟨a,h.symm⟩
  · rintro (⟨i,hi⟩ | ⟨a,ha⟩)
    · exact List.mem_flatten.mpr ⟨seg i,List.mem_ofFn.mpr ⟨i,rfl⟩,
        (hmem i v).mpr (Or.inl hi.symm)⟩
    · exact List.mem_flatten.mpr ⟨seg (f a).castSucc,List.mem_ofFn.mpr ⟨_,rfl⟩,
        (hmem _ v).mpr (Or.inr ⟨a,rfl,ha.symm⟩)⟩

end Graph133.Girth

namespace Graph133.Girth

open Finset

/-- Complete a list containing all vertices except its prescribed free endpoint. -/
lemma complete_order_append {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (a b : V) (P : List V)
    (hhead : P.head?=some a) (hnd : P.Nodup) (hc : P.IsChain R)
    (hmem : ∀ v : V, v∈P ↔ v≠b) (hjoin : ∀ x ∈ P.getLast?, R x b) :
    ∃ p : List V, p.head?=some a ∧ p.getLast?=some b ∧ p.Nodup ∧
      p.length=Fintype.card V ∧ p.IsChain R := by
  have hne : P≠[] := by intro h; simp [h] at hhead
  have hdis : List.Disjoint P [b] := by
    intro z hz hz'
    have e : z=b := by simpa using hz'
    exact (hmem z).mp hz e
  have hnd' : (P++[b]).Nodup := List.Nodup.append hnd (by simp) hdis
  have hall (v : V) : v∈P++[b] := by
    by_cases h : v=b
    · simp [h]
    · exact List.mem_append.mpr (Or.inl ((hmem v).mpr h))
  have hfin : (P++[b]).toFinset=(univ : Finset V) := by
    ext v
    exact ⟨fun _ => mem_univ _,fun _ => List.mem_toFinset.mpr (hall v)⟩
  have hlen : (P++[b]).length=Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd',hfin,card_univ]
  refine ⟨P++[b],?_,?_,hnd',hlen,?_⟩
  · rw [List.head?_append_of_ne_nil _ hne,hhead]
  · rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  · apply List.IsChain.append hc (List.isChain_singleton b)
    intro x hx y hy
    have e : y=b := (show b=y from by simpa using hy).symm
    exact e.symm ▸ hjoin x hx

/-- A split graph with strict high majority has an ordered spanning path with two
    prescribed free endpoints, using no forbidden matching edge. -/
theorem split_order_free_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (R : V → V → Prop) (a b : V)
    (hq : 5≤Fintype.card V) (hmajor : Fintype.card V < 2*S.card)
    (ha : a∈S) (hab : a≠b) (hb : b∉S ∨ S=univ)
    (hsym : ∀ {x y},R x y→R y x) (hmatch : ∀ x y z,R x y→R x z→y=z)
    (hfa : ∀ x,¬R a x) (hfb : ∀ x,¬R b x) :
    ∃ p : List V, p.head?=some a ∧ p.getLast?=some b ∧ p.Nodup ∧
      p.length=Fintype.card V ∧ p.IsChain (fun x y => (x∈S∨y∈S)∧¬R x y) := by
  classical
  let OK : V → V → Prop := fun x y => (x∈S∨y∈S)∧¬R x y
  by_cases hAll : S=univ
  · let T := (univ : Finset V).erase b
    have hT : 4≤T.card := by
      dsimp [T]
      rw [card_erase_of_mem (mem_univ b),card_univ]
      omega
    have haT : a∈T := Finset.mem_erase.mpr ⟨hab,mem_univ _⟩
    obtain ⟨P,hh,hn,hp,_,hc⟩ := matching_free_order R hsym hmatch T a haT hT hfa
    have hmem (v : V) : v∈P ↔ v≠b := by
      rw [← List.mem_toFinset,hp]
      simp [T]
    have hc' : P.IsChain OK := hc.imp (fun x y h => ⟨Or.inl (by rw [hAll]; simp),h⟩)
    apply complete_order_append OK a b P hh hn hc' hmem
    intro x _
    exact ⟨Or.inr (by rw [hAll]; simp),fun h => hfb x (hsym h)⟩
  · have hbS : b∉S := hb.resolve_right hAll
    let T := (univ : Finset V) \ S
    have hbT : b∈T := Finset.mem_sdiff.mpr ⟨mem_univ _,hbS⟩
    have hST : T.card+S.card=Fintype.card V := by
      exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)).trans (card_univ)
    have hTnot (v : V) (hv : v∈T) : v∉S := (Finset.mem_sdiff.mp hv).2
    let A := T.erase b
    have hAc : A.card=T.card-1 := Finset.card_erase_of_mem hbT
    by_cases hSmall : S.card=3
    · have hN : Fintype.card V=5 := by omega
      have hTc : T.card=2 := by omega
      have hSa : (S.erase a).card=2 := by rw [card_erase_of_mem ha,hSmall]
      obtain ⟨u,v,huv,hUV⟩ := Finset.card_eq_two.mp hSa
      have huErase : u∈S.erase a := by rw [hUV]; simp
      have hvErase : v∈S.erase a := by rw [hUV]; simp
      have hu : u∈S := (Finset.mem_erase.mp huErase).2
      have hv : v∈S := (Finset.mem_erase.mp hvErase).2
      have hua : u≠a := (Finset.mem_erase.mp huErase).1
      have hva : v≠a := (Finset.mem_erase.mp hvErase).1
      have hAx : A.card=1 := by omega
      obtain ⟨x,hX⟩ := Finset.card_eq_one.mp hAx
      have hxA : x∈A := by rw [hX]; simp
      have hx : x∈T := (Finset.mem_erase.mp hxA).2
      have hxb : x≠b := (Finset.mem_erase.mp hxA).1
      have hxa : x≠a := fun e => hTnot x hx (e.symm ▸ ha)
      have hxu : x≠u := fun e => hTnot x hx (e.symm ▸ hu)
      have hxv : x≠v := fun e => hTnot x hx (e.symm ▸ hv)
      have hbu : b≠u := fun e => hbS (e.symm ▸ hu)
      have hbv : b≠v := fun e => hbS (e.symm ▸ hv)
      have aTo (y : V) : OK a y := ⟨Or.inl ha,hfa y⟩
      have toB {y : V} (hy : y∈S) : OK y b := ⟨Or.inl hy,fun h => hfb y (hsym h)⟩
      by_cases hxuF : R x u
      · have hxvF : ¬R x v := fun h => huv (hmatch x u v hxuF h)
        have hvuF : ¬R v u := fun h => hxv (hmatch u x v (hsym hxuF) (hsym h))
        refine ⟨[a,x,v,u,b],rfl,rfl,?_,by simpa using hN.symm,?_⟩
        · simp [hxa.symm,hva.symm,hua.symm,hab,hxv,hxu,hxb,huv.symm,hbv.symm,hbu.symm]
        · exact List.isChain_cons_cons.mpr ⟨aTo x,List.isChain_cons_cons.mpr
            ⟨⟨Or.inr hv,hxvF⟩,List.isChain_cons_cons.mpr
              ⟨⟨Or.inl hv,hvuF⟩,List.isChain_cons_cons.mpr ⟨toB hu,List.isChain_singleton _⟩⟩⟩⟩
      · by_cases hxvF : R x v
        · have huvF : ¬R u v := fun h => hxu (hmatch v x u (hsym hxvF) (hsym h))
          refine ⟨[a,x,u,v,b],rfl,rfl,?_,by simpa using hN.symm,?_⟩
          · simp [hxa.symm,hva.symm,hua.symm,hab,hxv,hxu,hxb,huv,hbv.symm,hbu.symm]
          · exact List.isChain_cons_cons.mpr ⟨aTo x,List.isChain_cons_cons.mpr
              ⟨⟨Or.inr hu,hxuF⟩,List.isChain_cons_cons.mpr
                ⟨⟨Or.inl hu,huvF⟩,List.isChain_cons_cons.mpr ⟨toB hv,List.isChain_singleton _⟩⟩⟩⟩
        · refine ⟨[a,u,x,v,b],rfl,rfl,?_,by simpa using hN.symm,?_⟩
          · simp [hxa.symm,hva.symm,hua.symm,hab,hxv,hxu.symm,hxb,huv,hbv.symm,hbu.symm]
          · exact List.isChain_cons_cons.mpr ⟨aTo u,List.isChain_cons_cons.mpr
              ⟨⟨Or.inl hu,fun h=>hxuF (hsym h)⟩,List.isChain_cons_cons.mpr
                ⟨⟨Or.inr hv,hxvF⟩,List.isChain_cons_cons.mpr ⟨toB hv,List.isChain_singleton _⟩⟩⟩⟩
    · have hSh : 4≤S.card := by omega
      obtain ⟨Q,hQhead,hQnd,hQset,_,hQc⟩ := matching_free_order R hsym hmatch S a ha hSh hfa
      let n := S.card-1
      have hlenQ : n+1=Q.length := by
        have hc := List.toFinset_card_of_nodup hQnd
        rw [hQset] at hc
        dsimp [n]
        omega
      let H : Fin (n+1) ↪ V := ⟨fun i => Q.get (Fin.cast hlenQ i),by
        intro i j h
        exact Fin.ext (congrArg (fun z : Fin Q.length => z.val) (hQnd.injective_get h))⟩
      have hHigh (i : Fin (n+1)) : H i∈S := by
        rw [← hQset]
        apply List.mem_toFinset.mpr
        exact List.mem_iff_get.mpr ⟨Fin.cast hlenQ i,rfl⟩
      have hHighCover (v : V) (hv : v∈S) : ∃ i, H i=v := by
        rw [← hQset] at hv
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
        exact ⟨Fin.cast hlenQ.symm i,by simpa [H] using hi⟩
      have hH0 : H 0=a := by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (show 0<Q.length by omega)] at hQhead
        exact Option.some.inj hQhead
      have hHH (j : Fin n) : OK (H j.castSucc) (H j.succ) := by
        refine ⟨Or.inl (hHigh _),?_⟩
        have hh := List.isChain_iff_getElem.mp hQc j.val (by omega)
        exact hh
      let M : A ↪ V := Function.Embedding.subtype _
      have hAc' : Fintype.card A≤n := by
        rw [Fintype.card_coe]
        dsimp [n]
        omega
      have hn : 3≤n := by dsimp [n]; omega
      obtain ⟨f,hf⟩ := linear_gap_assignment n hn H (fun x : A => R x.val)
        (fun x u v hu hv => hmatch x.val u v hu hv)
        (fun v x y hx hy => Subtype.ext (hmatch v x.val y.val (hsym hx) (hsym hy))) hAc'
      have hdisj (x : A) (i : Fin (n+1)) : M x≠H i := by
        intro e
        apply hTnot x.val (Finset.mem_erase.mp x.property).2
        have he : x.val=H i := e
        exact he.symm ▸ hHigh i
      have hHL (x : A) : OK (H (f x).castSucc) (M x) ∧ OK (M x) (H (f x).succ) :=
        ⟨⟨Or.inl (hHigh _),fun h=>(hf x).1 (hsym h)⟩,⟨Or.inr (hHigh _),(hf x).2⟩⟩
      obtain ⟨P,ph,plast,pnd,pchain,pmem⟩ := interleave_order n H M f hdisj OK hHH hHL
      rw [hH0] at ph
      have hmem (v : V) : v∈P ↔ v≠b := by
        rw [pmem]
        constructor
        · rintro (⟨i,hi⟩ | ⟨x,hx⟩)
          · intro e
            exact hbS (e ▸ (hi ▸ hHigh i))
          · intro e
            exact (Finset.mem_erase.mp x.property).1 (hx.trans e)
        · intro hv
          by_cases hvS : v∈S
          · exact Or.inl (hHighCover v hvS)
          · have hvA : v∈A := Finset.mem_erase.mpr ⟨hv,Finset.mem_sdiff.mpr ⟨mem_univ _,hvS⟩⟩
            exact Or.inr ⟨⟨v,hvA⟩,rfl⟩
      apply complete_order_append OK a b P ph pnd pchain hmem
      intro x hx
      have e : H (Fin.last n)=x := by simpa [plast] using hx
      exact ⟨Or.inl (e ▸ hHigh _),fun h => hfb x (hsym h)⟩

/-- A strict-majority split graph admits an ordered spanning path between the
    endpoints of a prescribed matching edge, avoiding every matching edge along the path. -/
theorem split_hamilton_order {V : Type*} [Fintype V] [DecidableEq V]
    (high : V → Prop) [DecidablePred high] (R : V → V → Prop) (a b : V)
    (hq : 5≤Fintype.card V) (hmajor : Fintype.card V<2*((univ : Finset V).filter high).card)
    (ha : high a) (hab : a≠b) (hb : ¬high b ∨ ∀ v,high v)
    (hsym : ∀ {x y},R x y→R y x) (hmatch : ∀x y z,R x y→R x z→y=z)
    (ht : R a b) :
    ∃ p : List V, p.head?=some a ∧ p.getLast?=some b ∧ p.Nodup ∧
      p.length=Fintype.card V ∧ p.IsChain (fun x y=>(high x∨high y)∧¬R x y) := by
  classical
  let S := (univ : Finset V).filter high
  let R' : V→V→Prop := fun x y => R x y ∧ ¬((x=a∧y=b)∨(x=b∧y=a))
  have hsym' {x y : V} (h : R' x y) : R' y x := by
    refine ⟨hsym h.1,?_⟩
    rintro (⟨hy,hx⟩|⟨hy,hx⟩)
    · exact h.2 (Or.inr ⟨hx,hy⟩)
    · exact h.2 (Or.inl ⟨hx,hy⟩)
  have hmatch' (x y z : V) (hy : R' x y) (hz : R' x z) := hmatch x y z hy.1 hz.1
  have hfa' (x : V) : ¬R' a x := by
    intro h
    exact h.2 (Or.inl ⟨rfl,hmatch a x b h.1 ht⟩)
  have hfb' (x : V) : ¬R' b x := by
    intro h
    exact h.2 (Or.inr ⟨rfl,hmatch b x a h.1 (hsym ht)⟩)
  have haS : a∈S := Finset.mem_filter.mpr ⟨mem_univ _,ha⟩
  have hbS : b∉S ∨ S=univ := by
    rcases hb with h|h
    · exact Or.inl (fun hb => h (Finset.mem_filter.mp hb).2)
    · right; ext v; simp [S,h v]
  obtain ⟨p,ph,pl,pnd,plen,pc⟩ := split_order_free_endpoints S R' a b hq hmajor haS hab hbS hsym' hmatch' hfa' hfb'
  refine ⟨p,ph,pl,pnd,plen,?_⟩
  have hpLen : 5≤p.length := by omega
  have h0 : p[0]'(by omega : 0<p.length)=a := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (show 0<p.length by omega)] at ph
    exact Option.some.inj ph
  have hLast : p[p.length-1]'(by omega : p.length-1<p.length)=b := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (show p.length-1<p.length by omega)] at pl
    exact Option.some.inj pl
  apply List.isChain_iff_getElem.mpr
  intro i hi
  obtain ⟨hh,hnR⟩ := List.isChain_iff_getElem.mp pc i hi
  refine ⟨hh.elim (fun h => Or.inl (Finset.mem_filter.mp h).2)
    (fun h => Or.inr (Finset.mem_filter.mp h).2),?_⟩
  intro hr
  apply hnR
  refine ⟨hr,?_⟩
  rintro (⟨h1,h2⟩|⟨h1,h2⟩)
  · have he1 : i=0 := (List.Nodup.getElem_inj_iff pnd).mp (h1.trans h0.symm)
    have he2 : i+1=p.length-1 := (List.Nodup.getElem_inj_iff pnd).mp (h2.trans hLast.symm)
    omega
  · have he1 : i=p.length-1 := (List.Nodup.getElem_inj_iff pnd).mp (h1.trans hLast.symm)
    omega

end Graph133.Girth

namespace Graph133.Girth

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

theorem girth_six_odd_degree_bound (gap : 9 ≤ G.path) (odd : G.path % 2 = 1)
    (hg : 6 ≤ G.egirth) :
    2 * Nat.card G.edgeSet ≤ (G.path - 4) * Fintype.card V := by
  apply girth_six_odd_degree_bound_of_order ?_ gap odd hg
  intro β _ _ H _ R a b hq maj ha az hb sym uniq matched
  exact split_hamilton_order H R a b hq maj ha az hb sym uniq matched

/-- In a finite graph of girth at least six whose longest induced path has
at least eight vertices, the average degree is at most the path order minus four. -/
theorem girth_six_four_degree_bound (gap : 8 ≤ G.path) (hg : 6 ≤ G.egirth) :
    2 * Nat.card G.edgeSet ≤ (G.path - 4) * Fintype.card V := by
  by_cases even : G.path % 2 = 0
  · exact girth_six_even_degree_bound gap even hg
  · exact girth_six_odd_degree_bound (by omega) (by omega) hg


end Graph133.Girth

end Graph133RadiusThreeH3R1H2R1Support

namespace Graph133RadiusThreeH3R1H2R1Support

namespace Neon.W133R3Girth6And7Tight

open SimpleGraph Finset
open Graph133RadiusThreeH3R1H2R1Support.Graph133.RadiusThreeDensity
open Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth
open Graph133RadiusThreeH3R1H2R1Support.Graph133.GirthEquality
open Graph133RadiusThreeH3R1H2R1Support.Graph133.GirthSixCycle

section CommonHelpers

variable {V : Type} {G : SimpleGraph V}

/-- Four distinct vertices forming a 4-cycle give `G.egirth ≤ 4`. -/
theorem four_cycle_egirth_le_four {a b d e : V}
    (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (h1 : G.Adj a b) (h2 : G.Adj b d) (h3 : G.Adj d e) (h4 : G.Adj e a) :
    G.egirth ≤ (4 : ℕ∞) := by
  let q (i : ℕ) : V := if i = 0 then a else if i = 1 then b else if i = 2 then d else e
  apply egirth_le_cyclic_order G (n := 4) (by decide) q
  · intro i j hi hj he
    interval_cases i <;> interval_cases j <;> simp only [q, ↓reduceIte] at he
    all_goals first
      | rfl
      | exact False.elim (hab he) | exact False.elim (hab he.symm)
      | exact False.elim (had he) | exact False.elim (had he.symm)
      | exact False.elim (hae he) | exact False.elim (hae he.symm)
      | exact False.elim (hbd he) | exact False.elim (hbd he.symm)
      | exact False.elim (hbe he) | exact False.elim (hbe he.symm)
      | exact False.elim (hde he) | exact False.elim (hde he.symm)
  · intro i hi
    have : i ≤ 2 := by omega
    interval_cases i
    · simpa [q] using h1
    · simpa [q] using h2
    · simpa [q] using h3
  · simpa [q] using h4

/-- Five distinct vertices forming a 5-cycle give `G.egirth ≤ 5`. -/
theorem five_cycle_egirth_le_five {a b c d e : V}
    (hne : ∀ i j, i < 5 → j < 5 → i ≠ j →
      (if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e) ≠
      (if j = 0 then a else if j = 1 then b else if j = 2 then c else if j = 3 then d else e))
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a) :
    G.egirth ≤ (5 : ℕ∞) := by
  let q (i : ℕ) : V := if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
  apply egirth_le_cyclic_order G (n := 5) (by decide) q
  · intro i j hi hj he
    by_contra hij
    exact hne i j hi hj hij he
  · intro i hi
    have : i ≤ 3 := by omega
    interval_cases i
    · simpa [q] using h1
    · simpa [q] using h2
    · simpa [q] using h3
    · simpa [q] using h4
  · simpa [q] using h5

/-- Six distinct vertices forming a 6-cycle give `G.egirth ≤ 6`. -/
theorem six_cycle_egirth_le_six {a b c d e f : V}
    (hne : ∀ i j, i < 6 → j < 6 → i ≠ j →
      (if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else f) ≠
      (if j = 0 then a else if j = 1 then b else if j = 2 then c else if j = 3 then d else if j = 4 then e else f))
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f a) :
    G.egirth ≤ (6 : ℕ∞) := by
  let q (i : ℕ) : V :=
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else if i = 4 then e else f
  apply egirth_le_cyclic_order G (n := 6) (by decide) q
  · intro i j hi hj he
    by_contra hij
    exact hne i j hi hj hij he
  · intro i hi
    have : i ≤ 4 := by omega
    interval_cases i
    · simpa [q] using h1
    · simpa [q] using h2
    · simpa [q] using h3
    · simpa [q] using h4
    · simpa [q] using h5
  · simpa [q] using h6

/-- No-triangle shortcut from `6 ≤ G.egirth` or `7 ≤ G.egirth`. -/
lemma no_triangle_of_six_le_egirth (hg : 6 ≤ G.egirth) {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : False := by
  have imp := hg.trans (triangle_egirth_le_three h1 h2 h3)
  norm_num at imp

/-- No-4-cycle shortcut from `6 ≤ G.egirth`. -/
lemma no_c4_of_six_le_egirth (hg : 6 ≤ G.egirth) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : False := by
  have imp := hg.trans (four_cycle_egirth_le_four hab hac had hbc hbd hcd h1 h2 h3 h4)
  norm_num at imp

end CommonHelpers



section GirthSevenTight

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

/-- Any longest induced path in a girth-≥7 minimum-degree-`d` core of order `≤ 3d + 2`
has starting degree exactly `d` in the core. -/
theorem girth7_max_start_low_tight (U : Finset V) (m d : ℕ) (hd : 3 ≤ d) (hm : 3 ≤ m)
    (cap : m ≤ 3 * d + 2) (hg : 7 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i)) → s ≤ m)
    (f : ℕ → V) (mem : ∀ i < m, f i ∈ U)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i)) :
    (U.filter (G.Adj (f 0))).card = d := by
  have least := degree _ (mem 0 (by omega))
  by_contra hne
  have hhigh : d + 1 ≤ (U.filter (G.Adj (f 0))).card := by omega
  rcases endpoint_options U 3 m (d + 1) (by decide) (by omega) (by omega)
      (by simpa using hg) f mem inj adj hhigh with free | sat
  · obtain ⟨x, hx, h0, fr, cl⟩ := free
    obtain ⟨q, qm, qi, qa⟩ := extend_order mem inj adj hx h0 fr cl
    have := maximal (m + 1) q qm qi qa
    omega
  · have hsat := sat.1
    omega

/-- If an `(m - 1)`-vertex induced path in a girth-≥7 core (`m ≤ 3d + 2`) starts at a
vertex of degree `> d`, extending it and reversing forces its other endpoint to have degree `d`. -/
theorem girth7_near_max_tail_low_tight (U : Finset V) (m d : ℕ) (hd : 3 ≤ d) (hm : 4 ≤ m)
    (cap : m ≤ 3 * d + 2) (hg : 7 ≤ G.egirth)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i)) → s ≤ m)
    (f : ℕ → V) (mem : ∀ i < m - 1, f i ∈ U)
    (inj : ∀ i j, i < m - 1 → j < m - 1 → f i = f j → i = j)
    (adj : ∀ i j, i < m - 1 → j < m - 1 → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i))
    (high : (U.filter (G.Adj (f 0))).card ≠ d) : (U.filter (G.Adj (f (m - 2)))).card = d := by
  have least := degree _ (mem 0 (by omega))
  have hhigh : d + 1 ≤ (U.filter (G.Adj (f 0))).card := by omega
  rcases endpoint_options U 3 (m - 1) (d + 1) (by decide) (by omega) (by omega)
      (by simpa using hg) f mem inj adj hhigh with free | sat
  · obtain ⟨x, hx, h0, fr, cl⟩ := free
    obtain ⟨q, qm, qi, qa, tail⟩ := extend_order_with_tail mem inj adj hx h0 fr cl
    have size : m - 1 + 1 = m := by omega
    rw [size] at qm qi qa
    let t := fun i => q (m - 1 - i)
    have tm (i : ℕ) (hi : i < m) : t i ∈ U := qm _ (by omega)
    have ti (i j : ℕ) (hi : i < m) (hj : j < m) (eq : t i = t j) : i = j := by
      have h := qi (m - 1 - i) (m - 1 - j) (by omega) (by omega) eq
      omega
    have ta (i j : ℕ) (hi : i < m) (hj : j < m) : G.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i := by
      change G.Adj (q _) (q _) ↔ _
      rw [qa _ _ (by omega) (by omega)]
      omega
    have low := girth7_max_start_low_tight U m d hd (by omega) cap hg degree maximal t tm ti ta
    have first : t 0 = f (m - 2) := by
      change q (m - 1 - 0) = _
      rw [show m - 1 - 0 = m - 2 + 1 by omega, tail]
    rwa [first] at low
  · have hsat := sat.1
    omega

/-- At girth ≥ 7 and `3d + 1 ≤ m`, a longest induced path of order `m` yields an induced cycle
of order `n` with `3d + 1 ≤ n ≤ m + 1` inside the core `U`. -/
theorem long_induced_cycle_seven_ge (U : Finset V) (m d : ℕ) (hd : 3 ≤ d) (hm : 3 * d + 1 ≤ m)
    (hg : 7 ≤ G.egirth) (f : ℕ → V) (mem : ∀ i < m, f i ∈ U)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j)
    (adj : ∀ i j, i < m → j < m → (G.Adj (f i) (f j) ↔ i + 1 = j ∨ j + 1 = i))
    (degree : d ≤ (U.filter (G.Adj (f 0))).card)
    (maximal : ∀ (s : ℕ) (t : ℕ → V), (∀ i < s, t i ∈ U) →
      (∀ i j, i < s → j < s → t i = t j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i)) → s ≤ m) :
    ∃ n, 3 * d + 1 ≤ n ∧ n ≤ m + 1 ∧ ∃ c : ℕ → V, (∀ i < n, c i ∈ U) ∧
      (∀ i j, i < n → j < n → c i = c j → i = j) ∧
      (∀ i j, i < n → j < n → (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i ∨
        (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n))) := by
  classical
  let N := U.filter (G.Adj (f 0))
  let B := N.erase (f 1)
  have h01 : G.Adj (f 0) (f 1) := (adj 0 1 (by omega) (by omega)).mpr (by omega)
  have cB : B.card + 1 = N.card := card_erase_add_one (mem_filter.mpr ⟨mem 1 (by omega), h01⟩)
  have dN : d ≤ N.card := degree
  have source (x : V) (hx : x ∈ B) : x ∈ U ∧ G.Adj x (f 0) := by
    obtain ⟨i, e⟩ := mem_filter.mp (mem_erase.mp hx).2
    exact ⟨i, e.symm⟩
  have fresh (x : V) (hx : x ∈ B) (i : ℕ) (hi : i < m) : x ≠ f i := by
    intro eq
    have e := (adj 0 i (by omega) hi).mp (eq ▸ (source x hx).2.symm)
    have hi1 : i = 1 := by omega
    exact (mem_erase.mp hx).1 (hi1 ▸ eq)
  have step (i : ℕ) (hi : i + 1 < m) : G.Adj (f i) (f (i + 1)) :=
    (adj i (i + 1) (by omega) hi).mpr (by omega)
  have returns (x : V) (hx : x ∈ B) : ∃ i, 0 < i ∧ i < m ∧ G.Adj x (f i) := by
    by_contra! none
    obtain ⟨t, tm, ti, ta⟩ := extend_order mem inj adj (source x hx).1 (source x hx).2 (fresh x hx) none
    have := maximal (m + 1) t tm ti ta
    omega
  let a := fun x => if hx : x ∈ B then Nat.find (returns x hx) else 0
  have spec (x : V) (hx : x ∈ B) : 0 < a x ∧ a x < m ∧ G.Adj x (f (a x)) := by
    simpa only [a, dif_pos hx] using Nat.find_spec (returns x hx)
  have first (x : V) (hx : x ∈ B) : 5 ≤ a x := by
    have h := hg.trans (attachment_depth (spec x hx).1 (spec x hx).2.1 inj step
      (fresh x hx) (source x hx).2 (spec x hx).2.2)
    have hn : 7 ≤ a x + 2 := by exact_mod_cast h
    omega
  have sep (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (hne : x ≠ y) (hle : a x ≤ a y) :
      a x + 3 ≤ a y := by
    have h := hg.trans (attachment_separation (spec x hx).1 hle (spec y hy).2.1 hne inj step
      (fresh x hx) (fresh y hy) (source x hx).2 (source y hy).2 (spec x hx).2.2 (spec y hy).2.2)
    have hn : 7 ≤ a y - a x + 4 := by exact_mod_cast h
    omega
  have last : ∃ x ∈ B, 3 * d - 1 ≤ a x := by
    by_contra! short
    have h := (packing B a 3 (3 * d - 1) (by decide) (by omega) first short sep).1
    omega
  obtain ⟨x, hx, hlast⟩ := last
  have hj := (spec x hx).2.1
  have ends (i : ℕ) (hi : i < a x + 1) : G.Adj x (f i) ↔ i = 0 ∨ i + 1 = a x + 1 := by
    constructor
    · intro e
      by_cases zero : i = 0
      · exact Or.inl zero
      · have hmin : a x ≤ i := by
          simpa only [a, dif_pos hx] using Nat.find_min' (returns x hx)
            (show 0 < i ∧ i < m ∧ G.Adj x (f i) from ⟨by omega, by omega, e⟩)
        exact Or.inr (by omega)
    · rintro (rfl | he)
      · exact (source x hx).2
      · have h : i = a x := by omega
        exact h ▸ (spec x hx).2.2
  obtain ⟨c, cm, ci, ca⟩ := close_path_to_cycle G U (a x + 1) (by omega) f x
    (fun i hi => mem i (by omega)) (fun i j hi hj' => inj i j (by omega) (by omega))
    (fun i j hi hj' => adj i j (by omega) (by omega)) (source x hx).1
    (fun i hi => fresh x hx i (by omega)) ends
  exact ⟨a x + 2, by omega, by omega, c, cm, ci, ca⟩

/-- Helper: on an induced `C_{3d+1}` (`d ≥ 3`) inside a girth-≥7 minimum-degree-`d` core,
if `c 0` has degree `> d`, there is an external neighbor `x` forming two induced `P_{3d+1}`s
`q1 = (x, c 0, ..., c (3d-1))` and `q2 = (x, c 0, c (3d), ..., c 2)`. -/
lemma girth7_c_3d1_extract_x (U : Finset V) (d : ℕ) (hd : 3 ≤ d) (hg : 7 ≤ G.egirth)
    (c : ℕ → V) (cmem : ∀ i < 3 * d + 1, c i ∈ U)
    (cinj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → c i = c j → i = j)
    (cadj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 →
      (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i ∨
        (i = 0 ∧ j + 1 = 3 * d + 1) ∨ (j = 0 ∧ i + 1 = 3 * d + 1)))
    (hhigh : d < (U.filter (G.Adj (c 0))).card) :
    ∃ x ∈ U, G.Adj x (c 0) ∧ (∀ i < 3 * d + 1, x ≠ c i) ∧
      (∀ i, 1 ≤ i → i < 3 * d + 1 → ¬ G.Adj x (c i)) := by
  have fmem : ∀ i < 3 * d, c i ∈ U := fun i hi => cmem i (by omega)
  have finj : ∀ i j, i < 3 * d → j < 3 * d → c i = c j → i = j :=
    fun i j hi hj => cinj i j (by omega) (by omega)
  have fadj : ∀ i j, i < 3 * d → j < 3 * d → (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    rw [cadj i j (by omega) (by omega)]
    omega
  rcases endpoint_options U 3 (3 * d) (d + 1) (by decide) (by omega) (by omega)
      (by simpa using hg) c fmem finj fadj hhigh with free | bad
  · obtain ⟨x, hxU, hx0, hxfr, hxcl⟩ := free
    have hc_last0 : G.Adj (c (3 * d)) (c 0) :=
      (cadj (3 * d) 0 (by omega) (by omega)).mpr (by omega)
    have hc_penult_last : G.Adj (c (3 * d - 1)) (c (3 * d)) :=
      (cadj (3 * d - 1) (3 * d) (by omega) (by omega)).mpr (by omega)
    have hxne_last : x ≠ c (3 * d) := by
      intro eq
      exact hxcl (3 * d - 1) (by omega) (by omega) (eq ▸ hc_penult_last.symm)
    have hxna_last : ¬ G.Adj x (c (3 * d)) := by
      intro h
      exact no_triangle_of_six_le_egirth ((by decide : (6 : ℕ∞) ≤ 7).trans hg) hx0 hc_last0.symm h.symm
    refine ⟨x, hxU, hx0, ?_, ?_⟩
    · intro i hi
      by_cases hl : i = 3 * d
      · exact hl ▸ hxne_last
      · exact hxfr i (by omega)
    · intro i hi1 hi2
      by_cases hl : i = 3 * d
      · exact hl ▸ hxna_last
      · exact hxcl i hi1 (by omega)
  · omega

/-- On an induced `C_{3d+1}` inside a girth-≥7 minimum-degree-`d` core (`3 ≤ d`)
with `G.path ≤ 3*d + 1`, every cycle vertex has core degree exactly `d`. -/
theorem girth7_c_3d1_vertex_degree_eq [Fintype V] [Nontrivial V]
    (U : Finset V) (d : ℕ) (hd : 3 ≤ d) (hg : 7 ≤ G.egirth) (hp : G.path ≤ 3 * d + 1)
    (degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card)
    (c : ℕ → V)
    (cmem : ∀ i < 3 * d + 1, c i ∈ U)
    (cinj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → c i = c j → i = j)
    (cadj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 →
      (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i ∨
        (i = 0 ∧ j + 1 = 3 * d + 1) ∨ (j = 0 ∧ i + 1 = 3 * d + 1))) :
    (U.filter (G.Adj (c 0))).card = d := by
  classical
  have least := degree (c 0) (cmem 0 (by omega))
  by_contra hne
  have hhigh : d < (U.filter (G.Adj (c 0))).card := by omega
  obtain ⟨x, hxU, hx0, hxfr, hxna⟩ := girth7_c_3d1_extract_x U d hd hg c cmem cinj cadj hhigh
  have hc_ne : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → i ≠ j → c i ≠ c j :=
    fun i j hi hj hij h => hij (cinj i j hi hj h)
  let q1 (i : ℕ) : V := Nat.casesOn i x c
  let cRev (i : ℕ) : V := if i = 0 then c 0 else c (3 * d + 1 - i)
  let q2 (i : ℕ) : V := Nat.casesOn i x cRev
  have hq1_inj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → q1 i = q1 j → i = j := by
    rintro (_ | i) (_ | j) hi hj h
    · rfl
    · exact False.elim (hxfr j (by omega) h)
    · exact False.elim (hxfr i (by omega) h.symm)
    · exact congrArg Nat.succ (cinj i j (by omega) (by omega) h)
  have hq1_adj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → (G.Adj (q1 i) (q1 j) ↔ i + 1 = j ∨ j + 1 = i) := by
    rintro (_ | i) (_ | j) hi hj
    · simp [q1]
    · change G.Adj x (c j) ↔ _
      by_cases z : j = 0
      · simp [z, hx0]
      · simp [z, hxna j (by omega) (by omega)]
    · change G.Adj (c i) x ↔ _
      by_cases z : i = 0
      · simp [z, hx0.symm]
      · have hn : ¬ G.Adj (c i) x := fun h => hxna i (by omega) (by omega) h.symm
        simp [z, hn]
    · change G.Adj (c i) (c j) ↔ _
      rw [cadj i j (by omega) (by omega)]
      omega
  have hcRev_inj : ∀ i j, i < 3 * d → j < 3 * d → cRev i = cRev j → i = j := by
    intro i j hi hj h
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [cRev, hi0, hj0, ↓reduceIte] at h
      have := by_contra fun hij : 0 ≠ 3 * d + 1 - j =>
        hc_ne 0 (3 * d + 1 - j) (by omega) (by omega) hij h
      omega
    · simp only [cRev, hi0, hj0, ↓reduceIte] at h
      have := by_contra fun hij : 3 * d + 1 - i ≠ 0 =>
        hc_ne (3 * d + 1 - i) 0 (by omega) (by omega) hij h
      omega
    · simp only [cRev, hi0, hj0, ↓reduceIte] at h
      have := by_contra fun hij : 3 * d + 1 - i ≠ 3 * d + 1 - j =>
        hc_ne (3 * d + 1 - i) (3 * d + 1 - j) (by omega) (by omega) hij h
      omega
  have hcRev_adj : ∀ i j, i < 3 * d → j < 3 * d → (G.Adj (cRev i) (cRev j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · simp [cRev, hi0, hj0]
    · simp only [cRev, hi0, hj0, ↓reduceIte]
      rw [cadj 0 (3 * d + 1 - j) (by omega) (by omega)]
      omega
    · simp only [cRev, hi0, hj0, ↓reduceIte]
      rw [cadj (3 * d + 1 - i) 0 (by omega) (by omega)]
      omega
    · simp only [cRev, hi0, hj0, ↓reduceIte]
      rw [cadj (3 * d + 1 - i) (3 * d + 1 - j) (by omega) (by omega)]
      omega
  have hxfrRev : ∀ i < 3 * d, x ≠ cRev i := by
    intro i hi
    by_cases hi0 : i = 0
    · simpa [cRev, hi0] using hxfr 0 (by omega)
    · simpa [cRev, hi0] using hxfr (3 * d + 1 - i) (by omega)
  have hxnaRev : ∀ i, 0 < i → i < 3 * d → ¬ G.Adj x (cRev i) := by
    intro i hi0 hi_ub
    simpa [cRev, (show i ≠ 0 by omega)] using hxna (3 * d + 1 - i) (by omega) (by omega)
  have hq2_inj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → q2 i = q2 j → i = j := by
    rintro (_ | i) (_ | j) hi hj h
    · rfl
    · exact False.elim (hxfrRev j (by omega) h)
    · exact False.elim (hxfrRev i (by omega) h.symm)
    · exact congrArg Nat.succ (hcRev_inj i j (by omega) (by omega) h)
  have hq2_adj : ∀ i j, i < 3 * d + 1 → j < 3 * d + 1 → (G.Adj (q2 i) (q2 j) ↔ i + 1 = j ∨ j + 1 = i) := by
    rintro (_ | i) (_ | j) hi hj
    · simp [q2]
    · change G.Adj x (cRev j) ↔ _
      by_cases z : j = 0
      · simp [cRev, z, hx0]
      · simp [z, hxnaRev j (by omega) (by omega)]
    · change G.Adj (cRev i) x ↔ _
      by_cases z : i = 0
      · simp [cRev, z, hx0.symm]
      · have hn : ¬ G.Adj (cRev i) x := fun h => hxnaRev i (by omega) (by omega) h.symm
        simp [z, hn]
    · change G.Adj (cRev i) (cRev j) ↔ _
      rw [hcRev_adj i j (by omega) (by omega)]
      omega
  let B := (U.filter (G.Adj x)).erase (c 0)
  have hc0B : c 0 ∈ U.filter (G.Adj x) := mem_filter.mpr ⟨cmem 0 (by omega), hx0⟩
  have hdegx : d ≤ (U.filter (G.Adj x)).card := degree x hxU
  have hBcard : d - 1 ≤ B.card := by
    have hBeq : B.card + 1 = (U.filter (G.Adj x)).card := card_erase_add_one hc0B
    omega
  have memB_prop : ∀ y ∈ B, y ∈ U ∧ G.Adj y x ∧ y ≠ c 0 := by
    intro y hy
    have hy' := mem_erase.mp hy
    have hy'' := mem_filter.mp hy'.2
    exact ⟨hy''.1, hy''.2.symm, hy'.1⟩
  have hstep1 : ∀ i, i + 1 < 3 * d + 1 → G.Adj (q1 i) (q1 (i + 1)) :=
    fun i hi => (hq1_adj i (i + 1) (by omega) hi).mpr (by omega)
  have hstep2 : ∀ i, i + 1 < 3 * d + 1 → G.Adj (q2 i) (q2 (i + 1)) :=
    fun i hi => (hq2_adj i (i + 1) (by omega) hi).mpr (by omega)
  have attach_c (y : V) (hy : y ∈ B) :
      ∃ j, 5 ≤ j ∧ j < 3 * d - 1 ∧ G.Adj y (q1 j) := by
    obtain ⟨hyU, hyx, hyc0⟩ := memB_prop y hy
    have hyx_ne : y ≠ x := hyx.ne
    have hy_not_q1 : ∀ i < 3 * d + 1, y ≠ q1 i := by
      intro i hi eq
      rcases i with _ | i
      · exact hyx_ne eq
      · have hq : q1 (i + 1) = c i := rfl
        rw [hq] at eq
        by_cases hi0 : i = 0
        · exact hyc0 (hi0 ▸ eq)
        · exact hxna i (by omega) (by omega) (eq ▸ hyx.symm)
    have hy_not_c : ∀ i < 3 * d + 1, y ≠ c i := by
      intro i hi eq
      by_cases hlast : i = 3 * d
      · exact hxna (3 * d) (by omega) (by omega) (hlast ▸ eq ▸ hyx.symm)
      · exact hy_not_q1 (i + 1) (by omega) eq
    have hy_not_q2 : ∀ i < 3 * d + 1, y ≠ q2 i := by
      intro i hi eq
      rcases i with _ | i
      · exact hyx_ne eq
      · change y = cRev i at eq
        by_cases hi0 : i = 0
        · simp only [cRev, hi0, ↓reduceIte] at eq
          exact hyc0 eq
        · simp only [cRev, hi0, ↓reduceIte] at eq
          exact hy_not_c (3 * d + 1 - i) (by omega) eq
    have hit1 : ∃ i, 0 < i ∧ i < 3 * d + 1 ∧ G.Adj y (q1 i) := Classical.byContradiction fun hnone => by
      push Not at hnone
      obtain ⟨t, _, ti, ta⟩ := extend_order (fun i hi => by
        rcases i with _ | i
        · exact hxU
        · exact cmem i (by omega)) hq1_inj hq1_adj hyU hyx hy_not_q1 hnone
      have hbig := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
        G t (3 * d + 2) ti ta
      omega
    have hq1_lt5 : ∀ j, 0 < j → j < 5 → ¬ G.Adj y (q1 j) := by
      intro j hj0 hj5 hadj
      have h := hg.trans (attachment_depth hj0 (by omega) hq1_inj hstep1 hy_not_q1 hyx hadj)
      have hn : 7 ≤ j + 2 := by exact_mod_cast h
      omega
    have hq2_lt5 : ∀ j, 0 < j → j < 5 → ¬ G.Adj y (q2 j) := by
      intro j hj0 hj5 hadj
      have h := hg.trans (attachment_depth hj0 (by omega) hq2_inj hstep2 hy_not_q2 hyx hadj)
      have hn : 7 ≤ j + 2 := by exact_mod_cast h
      omega
    obtain ⟨j1, hj1p, hj1m, hj1a⟩ := hit1
    have hj1_ge5 : 5 ≤ j1 := by
      by_contra! hlt
      exact hq1_lt5 j1 hj1p hlt hj1a
    have hj1_lt : j1 < 3 * d - 1 := by
      by_contra! hge
      have hcases : j1 = 3 * d - 1 ∨ j1 = 3 * d := by omega
      rcases hcases with rfl | rfl
      · have hq2 : q2 4 = q1 (3 * d - 1) := by
          rw [show 3 * d - 1 = (3 * d - 2) + 1 by omega]
          change cRev 3 = c (3 * d - 2)
          simp [cRev, show 3 * d + 1 - 3 = 3 * d - 2 by omega]
        exact hq2_lt5 4 (by decide) (by decide) (hq2 ▸ hj1a)
      · have hq2 : q2 3 = q1 (3 * d) := by
          rw [show 3 * d = (3 * d - 1) + 1 by omega]
          change cRev 2 = c (3 * d - 1)
          simp [cRev, show 3 * d + 1 - 2 = 3 * d - 1 by omega]
        exact hq2_lt5 3 (by decide) (by decide) (hq2 ▸ hj1a)
    exact ⟨j1, hj1_ge5, hj1_lt, hj1a⟩
  let idx := fun y => if hy : y ∈ B then Classical.choose (attach_c y hy) else 0
  have hspec (y : V) (hy : y ∈ B) : 5 ≤ idx y ∧ idx y < 3 * d - 1 ∧ G.Adj y (q1 (idx y)) := by
    simpa only [idx, dif_pos hy] using Classical.choose_spec (attach_c y hy)
  have hsep : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ ≠ y₂ → idx y₁ ≤ idx y₂ → idx y₁ + 3 ≤ idx y₂ := by
    intro y₁ hy₁ y₂ hy₂ hne12 hle
    have hs1 := hspec y₁ hy₁
    have hs2 := hspec y₂ hy₂
    have hy1q : ∀ i < 3 * d + 1, y₁ ≠ q1 i := by
      intro i hi eq
      rcases i with _ | i
      · exact (memB_prop y₁ hy₁).2.1.ne eq
      · change y₁ = c i at eq
        by_cases hi0 : i = 0
        · exact (memB_prop y₁ hy₁).2.2 (hi0 ▸ eq)
        · exact hxna i (by omega) (by omega) (eq ▸ (memB_prop y₁ hy₁).2.1.symm)
    have hy2q : ∀ i < 3 * d + 1, y₂ ≠ q1 i := by
      intro i hi eq
      rcases i with _ | i
      · exact (memB_prop y₂ hy₂).2.1.ne eq
      · change y₂ = c i at eq
        by_cases hi0 : i = 0
        · exact (memB_prop y₂ hy₂).2.2 (hi0 ▸ eq)
        · exact hxna i (by omega) (by omega) (eq ▸ (memB_prop y₂ hy₂).2.1.symm)
    have h := hg.trans (attachment_separation (by omega) hle (by omega) hne12 hq1_inj hstep1
      hy1q hy2q (memB_prop y₁ hy₁).2.1 (memB_prop y₂ hy₂).2.1 hs1.2.2 hs2.2.2)
    have hn : 7 ≤ idx y₂ - idx y₁ + 4 := by exact_mod_cast h
    omega
  have hpack := (packing B idx 3 (3 * d - 1) (by decide) (by omega)
    (fun y hy => (hspec y hy).1) (fun y hy => (hspec y hy).2.1) hsep).1
  omega

/-- Uniform girth-≥7 strict density bound: for **all** `r` (both even and odd `G.path - r`),
`(G.path - r) * |V| < 2 * |E|` at girth ≥ 7 forces `3 * ((G.path - r) / 2) + 5 ≤ G.path`. -/
theorem girth_seven_density_bound_strict [Fintype V] [Nontrivial V]
    (r : ℕ) (gap : r + 4 ≤ G.path) (dense : (G.path - r) * Fintype.card V < 2 * Nat.card G.edgeSet)
    (h7 : 7 ≤ G.egirth) : 3 * ((G.path - r) / 2) + 5 ≤ G.path := by
  classical
  have hbase := girth_seven_density_bound r gap dense h7
  by_contra! hsmall
  let k := G.path - r
  let d := k / 2 + 1
  have hk4 : 4 ≤ k := by dsimp [k]; omega
  have hd3 : 3 ≤ d := by dsimp [d]; omega
  have hp : G.path = 3 * d + 1 := by dsimp [d, k] at *; omega
  obtain ⟨U, hU, hexcess, hminimal, hdegree⟩ := exists_minimal_core G k dense
  have degree : ∀ v ∈ U, d ≤ (U.filter (G.Adj v)).card := hdegree
  have seed := grow_to_bound U 3 d (by decide) (by omega) (by simpa using h7) hU degree
  have horder : 3 * (d - 1) + 3 = 3 * d := by omega
  rw [horder] at seed
  obtain ⟨m, hmLower, hmUpper, ⟨f0, f0m, f0i, f0a⟩, maximal⟩ := longest_in_core U (3 * d) seed
  have hm_eq : m = 3 * d + 1 := by
    by_contra hm_ne
    have hm3d : m = 3 * d := by omega
    rw [hm3d] at f0m f0i f0a maximal
    have extreme (t : ℕ → V) (tm : ∀ i < 3 * d, t i ∈ U)
        (ti : ∀ i j, i < 3 * d → j < 3 * d → t i = t j → i = j)
        (ta : ∀ i j, i < 3 * d → j < 3 * d → (G.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i)) :
        (∃ x ∈ U, (∀ i < 3 * d, x ≠ t i) ∧ G.Adj x (t 0) ∧ G.Adj x (t (3 + 2))) ∧
        (∃ x ∈ U, (∀ i < 3 * d, x ≠ t i) ∧ ∀ i < 3 * d, G.Adj x (t i) ↔ i = 0 ∨ i + 1 = 3 * d) := by
      rcases endpoint_options U 3 (3 * d) d (by decide) (by omega) (by omega)
          (by simpa using h7) t tm ti ta (degree _ (tm 0 (by omega))) with free | sat
      · obtain ⟨x, hx, h0, fr, cl⟩ := free
        obtain ⟨q, qm, qi, qa⟩ := extend_order tm ti ta hx h0 fr cl
        have := maximal (3 * d + 1) q qm qi qa
        omega
      · exact sat.2 (by omega)
    obtain ⟨x, hx, fr, ends⟩ := (extreme f0 f0m f0i f0a).2
    obtain ⟨c, cm, ci, ca⟩ := close_path_to_cycle G U (3 * d) (by omega) f0 x f0m f0i f0a hx fr ends
    obtain ⟨q, qi, qs, qc⟩ := rotated_cycle_six_at G U (3 * d + 1) 5 (by omega)
      (by omega) c cm ci ca (fun _ _ _ h1 h2 h3 => no_triangle_of_six_le_egirth ((by decide : (6 : ℕ∞) ≤ 7).trans h7) h1 h2 h3)
      (fun t tm ti ta => (extreme t (by simpa using tm) (by simpa using ti) (by simpa using ta)).1)
    have h6 := egirth_le_cyclic_order G (n := 6) (by decide) q qi qs qc
    have imp := h7.trans h6
    norm_num at imp
  obtain ⟨n, hnLower, hnUpper, c, cmem, cinj, cadj⟩ :=
    long_induced_cycle_seven_ge U m d hd3 (by omega) h7 f0 f0m f0i f0a (degree _ (f0m 0 (by omega))) maximal
  have hn8 : 8 ≤ n := by omega
  have allLow (hnm : n = m + 1) (i : ℕ) (hi : i < n) :
      (U.filter (G.Adj (c i))).card = d := by
    obtain ⟨f, fmem, finj, fadj, hstart, _⟩ :=
      rotate_delete_predecessor G U n (by omega) c cmem cinj cadj i hi
    have he : n - 1 = m := by omega
    rw [he] at fmem finj fadj
    have hl := girth7_max_start_low_tight U m d hd3 (by omega) (by omega) h7 degree maximal f fmem finj fadj
    rwa [hstart] at hl
  have parity : k = 2 * (d - 1) ∨ k = 2 * d - 1 := by dsimp [d]; omega
  rcases parity with even | odd
  · rw [even] at hexcess hminimal
    let C := (Finset.range n).image c
    have hCprops := cycle_image_degree_two G U n hn8 c cmem cinj cadj
    change C.Nonempty ∧ C ⊆ U ∧ ∀ v ∈ C, (C.filter (G.Adj v)).card = 2 at hCprops
    obtain ⟨hne, hsub, hdegC⟩ := hCprops
    have hdegU : ∀ v ∈ C, (U.filter (G.Adj v)).card = d := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi' : i < n := Finset.mem_range.mp hi
      by_cases hnm : n = m + 1
      · exact allLow hnm i hi'
      · have hn3d1 : n = 3 * d + 1 := by omega
        rw [hn3d1] at hi'
        let idx (t : ℕ) : ℕ := if i + t < 3 * d + 1 then i + t else i + t - (3 * d + 1)
        let c' (t : ℕ) : V := c (idx t)
        have hidx_lt : ∀ t < 3 * d + 1, idx t < 3 * d + 1 := fun t ht => by
          dsimp [idx]; split <;> omega
        have hc'mem : ∀ t < 3 * d + 1, c' t ∈ U := fun t ht => cmem _ (by have := hidx_lt t ht; omega)
        have hc'inj : ∀ a b, a < 3 * d + 1 → b < 3 * d + 1 → c' a = c' b → a = b := by
          intro a b ha hb e
          have hm := cinj _ _ (by have := hidx_lt a ha; omega) (by have := hidx_lt b hb; omega) e
          dsimp [idx] at hm; split at hm <;> split at hm <;> omega
        have hc'adj : ∀ a b, a < 3 * d + 1 → b < 3 * d + 1 →
            (G.Adj (c' a) (c' b) ↔ a + 1 = b ∨ b + 1 = a ∨
              (a = 0 ∧ b + 1 = 3 * d + 1) ∨ (b = 0 ∧ a + 1 = 3 * d + 1)) := by
          intro a b ha hb
          change G.Adj (c (idx a)) (c (idx b)) ↔ _
          rw [cadj _ _ (by have := hidx_lt a ha; omega) (by have := hidx_lt b hb; omega)]
          dsimp [idx]; split <;> split <;> omega
        have hdeg0 := girth7_c_3d1_vertex_degree_eq U d hd3 h7 (by omega) degree c' hc'mem hc'inj hc'adj
        have hc'0 : c' 0 = c i := by dsimp [c', idx]; rw [if_pos (by omega)]
        rwa [hc'0] at hdeg0
    exact minimal_even_excess_no_regular_cycle G d (by omega) U C hexcess hminimal hsub hne hdegU hdegC
  · rw [odd] at hexcess hminimal
    have noadj := minimal_odd_excess_no_adjacent_lows G d (by omega) U hexcess hminimal
    by_cases hnm : n = m + 1
    · have h01 : G.Adj (c 0) (c 1) := (cadj 0 1 (by omega) (by omega)).mpr (by omega)
      exact noadj (c 0) (cmem 0 (by omega)) (c 1) (cmem 1 (by omega)) h01
        (allLow hnm 0 (by omega)) (allLow hnm 1 (by omega))
    · have hnEq : n = m := by omega
      apply no_high_to_low_cycle G U n hn8 c cmem cinj cadj
        (fun v => (U.filter (G.Adj v)).card = d)
      · intro x y hx hy hxy hdx hdy
        exact noadj x hx y hy hxy hdx hdy
      · intro f fmem finj fadj high
        rw [hnEq] at fmem finj fadj ⊢
        exact girth7_near_max_tail_low_tight U m d hd3 (by omega) (by omega) h7 degree maximal f fmem finj fadj high


end GirthSevenTight

end Neon.W133R3Girth6And7Tight



namespace Neon.W133R3Girth7R6

open SimpleGraph Finset
open Graph133RadiusThreeH3R1H2R1Support.Graph133.RadiusThreeDensity
open Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth
open Graph133RadiusThreeH3R1H2R1Support.Graph133.GirthEquality
open Graph133RadiusThreeH3R1H2R1Support.Graph133.GirthSixCycle
open Neon.W133R3Girth6And7Tight

section Helpers

variable {V : Type} {G : SimpleGraph V}

lemma no_c5_of_seven {a b c d e : V} (hg : 7 ≤ G.egirth)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a) : False := by
  have h := hg.trans (five_cycle_egirth_le_five (G := G) (a := a) (b := b) (c := c) (d := d) (e := e)
    (fun i j hi hj hij => by
      interval_cases i <;> interval_cases j <;> simp
      all_goals first
        | exact absurd rfl hij | exact hab | exact hab.symm | exact hac | exact hac.symm
        | exact had | exact had.symm | exact hae | exact hae.symm
        | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm
        | exact hbe | exact hbe.symm | exact hcd | exact hcd.symm
        | exact hce | exact hce.symm | exact hde | exact hde.symm)
    h1 h2 h3 h4 h5)
  norm_num at h

lemma no_c6_of_seven {a b c d e f : V} (hg : 7 ≤ G.egirth)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f a) : False := by
  have h := hg.trans (six_cycle_egirth_le_six (G := G) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    (fun i j hi hj hij => by
      interval_cases i <;> interval_cases j <;> simp
      all_goals first
        | exact absurd rfl hij
        | exact hab | exact hab.symm | exact hac | exact hac.symm | exact had | exact had.symm
        | exact hae | exact hae.symm | exact haf | exact haf.symm
        | exact hbc | exact hbc.symm | exact hbd | exact hbd.symm | exact hbe | exact hbe.symm | exact hbf | exact hbf.symm
        | exact hcd | exact hcd.symm | exact hce | exact hce.symm | exact hcf | exact hcf.symm
        | exact hde | exact hde.symm | exact hdf | exact hdf.symm | exact hef | exact hef.symm)
    h1 h2 h3 h4 h5 h6)
  norm_num at h

lemma four_gap_cases (a1 a2 b1 b2 : ℕ)
    (ha1 : 3 ≤ a1 ∧ a1 ≤ 7) (ha2 : 3 ≤ a2 ∧ a2 ≤ 7)
    (hb1 : 3 ≤ b1 ∧ b1 ≤ 7) (hb2 : 3 ≤ b2 ∧ b2 ≤ 7)
    (hag : a1 + 3 ≤ a2 ∨ a2 + 3 ≤ a1) (hbg : b1 + 3 ≤ b2 ∨ b2 + 3 ≤ b1)
    (h11 : a1 ≠ b1) (h12 : a1 ≠ b2) (h21 : a2 ≠ b1) (h22 : a2 ≠ b2) :
    ((a1 = 3 ∧ a2 = 6) ∨ (a1 = 6 ∧ a2 = 3)) ∧ ((b1 = 4 ∧ b2 = 7) ∨ (b1 = 7 ∧ b2 = 4)) ∨
    ((b1 = 3 ∧ b2 = 6) ∨ (b1 = 6 ∧ b2 = 3)) ∧ ((a1 = 4 ∧ a2 = 7) ∨ (a1 = 7 ∧ a2 = 4)) := by
  omega

end Helpers

section C10Obstruction

variable {V : Type} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

/-- Build the induced `P₁₂` `[c_{p-2}, ..., c_0, c_9, ..., c_p, u, z, y1]` for `p ∈ {2, 3, 4}`. -/
lemma c10_p12_of_depth4_attachment [Fintype V] [Nontrivial V]
    (hp : G.path ≤ 11) (c : ℕ → V) (y1 z u : V) (p : ℕ) (hp_rng : p = 2 ∨ p = 3 ∨ p = 4)
    (hc_ne : ∀ i j, i < 10 → j < 10 → i ≠ j → c i ≠ c j)
    (cadj : ∀ i j, i < 10 → j < 10 →
      (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = 10) ∨ (j = 0 ∧ i + 1 = 10)))
    (hy1_c : ∀ i < 10, y1 ≠ c i) (hz_c : ∀ i < 10, z ≠ c i) (hu_c : ∀ i < 10, u ≠ c i)
    (hy1_z_ne : y1 ≠ z) (hy1_u_ne : y1 ≠ u) (hz_u_ne : z ≠ u)
    (hy1_z : G.Adj y1 z) (hz_u : G.Adj z u) (hy1_u_na : ¬ G.Adj y1 u)
    (hy1_c_na : ∀ i < 10, ¬ G.Adj y1 (c i))
    (hz_c_na : ∀ i < 10, ¬ G.Adj z (c i))
    (hu_attach : ∀ i < 10, G.Adj u (c i) ↔ i = p) : False := by
  let idx (i : ℕ) : ℕ := if i ≤ p - 2 then (p - 2) - i else 10 + (p - 2) - i
  have hidx_lt : ∀ i < 9, idx i < 10 := fun i hi => by dsimp [idx]; split <;> omega
  have hidx_inj : ∀ i j, i < 9 → j < 9 → idx i = idx j → i = j := fun i j hi hj e => by
    dsimp [idx] at e; split at e <;> split at e <;> omega
  have hidx_adj : ∀ i j, i < 9 → j < 9 →
      ((idx i + 1 = idx j ∨ idx j + 1 = idx i ∨ (idx i = 0 ∧ idx j + 1 = 10) ∨
        (idx j = 0 ∧ idx i + 1 = 10)) ↔ (i + 1 = j ∨ j + 1 = i)) := fun i j hi hj => by
    dsimp [idx]; split <;> split <;> omega
  have hidx_last : idx 8 = p := by dsimp [idx]; split <;> omega
  let q (i : ℕ) : V :=
    if i < 9 then c (idx i) else if i = 9 then u else if i = 10 then z else y1
  have hq_inj : ∀ i j, i < 12 → j < 12 → q i = q j → i = j := by
    intro i j hi hj he
    by_cases hi9 : i < 9 <;> by_cases hj9 : j < 9
    · simp only [q, hi9, hj9, ↓reduceIte] at he
      have h := by_contra fun hij : idx i ≠ idx j => hc_ne (idx i) (idx j) (hidx_lt i hi9) (hidx_lt j hj9) hij he
      exact hidx_inj i j hi9 hj9 h
    · simp only [q, hi9, hj9, ↓reduceIte] at he
      have hj_cases : j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases hj_cases with rfl | rfl | rfl <;> simp at he
      · exact False.elim (hu_c (idx i) (hidx_lt i hi9) he.symm)
      · exact False.elim (hz_c (idx i) (hidx_lt i hi9) he.symm)
      · exact False.elim (hy1_c (idx i) (hidx_lt i hi9) he.symm)
    · simp only [q, hi9, hj9, ↓reduceIte] at he
      have hi_cases : i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> simp at he
      · exact False.elim (hu_c (idx j) (hidx_lt j hj9) he)
      · exact False.elim (hz_c (idx j) (hidx_lt j hj9) he)
      · exact False.elim (hy1_c (idx j) (hidx_lt j hj9) he)
    · simp only [q, hi9, hj9, ↓reduceIte] at he
      have hi_cases : i = 9 ∨ i = 10 ∨ i = 11 := by omega
      have hj_cases : j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl <;>
        (try rfl) <;> simp only [↓reduceIte] at he
      · exact False.elim (hz_u_ne he.symm)
      · exact False.elim (hy1_u_ne he.symm)
      · exact False.elim (hz_u_ne he)
      · exact False.elim (hy1_z_ne he.symm)
      · exact False.elim (hy1_u_ne he)
      · exact False.elim (hy1_z_ne he)
  have hq_adj : ∀ i j, i < 12 → j < 12 → (G.Adj (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    by_cases hi9 : i < 9 <;> by_cases hj9 : j < 9
    · simp only [q, hi9, hj9, ↓reduceIte]
      rw [cadj (idx i) (idx j) (hidx_lt i hi9) (hidx_lt j hj9)]
      exact hidx_adj i j hi9 hj9
    · simp only [q, hi9, hj9, ↓reduceIte]
      have hj_cases : j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases hj_cases with rfl | rfl | rfl <;> split_ifs <;> (try omega)
      · rw [G.adj_comm, hu_attach (idx i) (hidx_lt i hi9), ← hidx_last]
        constructor
        · intro he; have := hidx_inj i 8 hi9 (by omega) he; omega
        · intro he; have h8 : i = 8 := by omega
          subst h8; rfl
      · exact ⟨fun h => False.elim (hz_c_na (idx i) (hidx_lt i hi9) h.symm), by omega⟩
      · exact ⟨fun h => False.elim (hy1_c_na (idx i) (hidx_lt i hi9) h.symm), by omega⟩
    · simp only [q, hi9, hj9, ↓reduceIte]
      have hi_cases : i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> split_ifs <;> (try omega)
      · rw [hu_attach (idx j) (hidx_lt j hj9), ← hidx_last]
        constructor
        · intro he; have := hidx_inj j 8 hj9 (by omega) he; omega
        · intro he; have h8 : j = 8 := by omega
          subst h8; rfl
      · exact ⟨fun h => False.elim (hz_c_na (idx j) (hidx_lt j hj9) h), by omega⟩
      · exact ⟨fun h => False.elim (hy1_c_na (idx j) (hidx_lt j hj9) h), by omega⟩
    · simp only [q, hi9, hj9, ↓reduceIte]
      have hi_cases : i = 9 ∨ i = 10 ∨ i = 11 := by omega
      have hj_cases : j = 9 ∨ j = 10 ∨ j = 11 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl <;>
        split_ifs <;> (try omega)
      · exact ⟨fun h => False.elim (G.irrefl h), by omega⟩
      · exact ⟨fun _ => by omega, fun _ => hz_u.symm⟩
      · exact ⟨fun h => False.elim (hy1_u_na h.symm), by omega⟩
      · exact ⟨fun _ => by omega, fun _ => hz_u⟩
      · exact ⟨fun h => False.elim (G.irrefl h), by omega⟩
      · exact ⟨fun _ => by omega, fun _ => hy1_z.symm⟩
      · exact ⟨fun h => False.elim (hy1_u_na h), by omega⟩
      · exact ⟨fun _ => by omega, fun _ => hy1_z⟩
      · exact ⟨fun h => False.elim (G.irrefl h), by omega⟩
  have h12 := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
    G q 12 hq_inj hq_adj
  omega

/-- Build the induced `P₁₃` `[c 1, c 0, c 9, c 8, c 7, c 6, z2, y1, z1, c 3, c 4, w1, y2]`
when `z1 ~ c 3, z2 ~ c 6, w1 ~ c 4`. -/
lemma c10_p13_of_36_47 [Fintype V] [Nontrivial V]
    (hp : G.path ≤ 11) (c : ℕ → V) (y1 y2 z1 z2 w1 : V)
    (hc_ne : ∀ i j, i < 10 → j < 10 → i ≠ j → c i ≠ c j)
    (cadj : ∀ i j, i < 10 → j < 10 →
      (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = 10) ∨ (j = 0 ∧ i + 1 = 10)))
    (hz1_c : ∀ i < 10, z1 ≠ c i) (hz2_c : ∀ i < 10, z2 ≠ c i) (hw1_c : ∀ i < 10, w1 ≠ c i)
    (hy1_c : ∀ i < 10, y1 ≠ c i) (hy2_c : ∀ i < 10, y2 ≠ c i)
    (hy12 : y1 ≠ y2) (hy1z1 : y1 ≠ z1) (hy1z2 : y1 ≠ z2) (hy1w1 : y1 ≠ w1)
    (hy2z1 : y2 ≠ z1) (hy2z2 : y2 ≠ z2) (hy2w1 : y2 ≠ w1)
    (hz1z2 : z1 ≠ z2) (hz1w1 : z1 ≠ w1) (hz2w1 : z2 ≠ w1)
    (hy1_z1 : G.Adj y1 z1) (hy1_z2 : G.Adj y1 z2) (hy2_w1 : G.Adj y2 w1)
    (hz1_c3 : G.Adj z1 (c 3)) (hz2_c6 : G.Adj z2 (c 6)) (hw1_c4 : G.Adj w1 (c 4))
    (hy1_na_c : ∀ i < 10, ¬ G.Adj y1 (c i)) (hy2_na_c : ∀ i < 10, ¬ G.Adj y2 (c i))
    (hz1_na_c : ∀ i < 10, i ≠ 3 → ¬ G.Adj z1 (c i))
    (hz2_na_c : ∀ i < 10, i ≠ 6 → ¬ G.Adj z2 (c i))
    (hw1_na_c : ∀ i < 10, i ≠ 4 → ¬ G.Adj w1 (c i))
    (hz1_z2_na : ¬ G.Adj z1 z2) (hy1_y2_na : ¬ G.Adj y1 y2)
    (hy1_w1_na : ¬ G.Adj y1 w1) (hy2_z1_na : ¬ G.Adj y2 z1) (hy2_z2_na : ¬ G.Adj y2 z2)
    (hz1_w1_na : ¬ G.Adj z1 w1) (hz2_w1_na : ¬ G.Adj z2 w1) : False := by
  let idx (i : ℕ) : ℕ := if i < 6 then (11 - i) % 10 else i - 6
  have hidx_lt : ∀ i, (i < 6 ∨ (9 ≤ i ∧ i < 11)) → idx i < 10 := fun i hi => by
    dsimp [idx]; rcases hi with h | h <;> split_ifs <;> omega
  have hidx_inj : ∀ i j, (i < 6 ∨ (9 ≤ i ∧ i < 11)) → (j < 6 ∨ (9 ≤ j ∧ j < 11)) →
      idx i = idx j → i = j := fun i j hi hj e => by
    dsimp [idx] at e
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> split_ifs at e <;> omega
  have hidx_adj : ∀ i j, (i < 6 ∨ (9 ≤ i ∧ i < 11)) → (j < 6 ∨ (9 ≤ j ∧ j < 11)) →
      ((idx i + 1 = idx j ∨ idx j + 1 = idx i ∨ (idx i = 0 ∧ idx j + 1 = 10) ∨
        (idx j = 0 ∧ idx i + 1 = 10)) ↔ (i + 1 = j ∨ j + 1 = i)) := fun i j hi hj => by
    dsimp [idx]
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> split_ifs <;> omega
  let q (i : ℕ) : V :=
    if i < 6 then c (idx i)
    else if i = 6 then z2
    else if i = 7 then y1
    else if i = 8 then z1
    else if i < 11 then c (idx i)
    else if i = 11 then w1
    else y2
  have hq_c_eq : ∀ a, (a < 6 ∨ (9 ≤ a ∧ a < 11)) → q a = c (idx a) := fun a ha => by
    dsimp [q]; rcases ha with h | h <;> split_ifs <;> first | rfl | omega
  have hq6 : q 6 = z2 := by rfl
  have hq7 : q 7 = y1 := by rfl
  have hq8 : q 8 = z1 := by rfl
  have hq11 : q 11 = w1 := by rfl
  have hq12 : q 12 = y2 := by rfl
  have hq_inj : ∀ i j, i < 13 → j < 13 → q i = q j → i = j := by
    intro i j hi hj e
    have hci_inj : ∀ a b, (a < 6 ∨ (9 ≤ a ∧ a < 11)) → (b < 6 ∨ (9 ≤ b ∧ b < 11)) →
        c (idx a) = c (idx b) → a = b := fun a b ha hb hcab =>
      hidx_inj a b ha hb (by_contra fun hij => hc_ne (idx a) (idx b) (hidx_lt a ha) (hidx_lt b hb) hij hcab)
    by_cases hi_c : i < 6 ∨ (9 ≤ i ∧ i < 11) <;> by_cases hj_c : j < 6 ∨ (9 ≤ j ∧ j < 11)
    · rw [hq_c_eq i hi_c, hq_c_eq j hj_c] at e; exact hci_inj i j hi_c hj_c e
    · rw [hq_c_eq i hi_c] at e
      have hj_cases : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 11 ∨ j = 12 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;> simp only [hq6, hq7, hq8, hq11, hq12] at e
      · exact False.elim (hz2_c (idx i) (hidx_lt i hi_c) e.symm)
      · exact False.elim (hy1_c (idx i) (hidx_lt i hi_c) e.symm)
      · exact False.elim (hz1_c (idx i) (hidx_lt i hi_c) e.symm)
      · exact False.elim (hw1_c (idx i) (hidx_lt i hi_c) e.symm)
      · exact False.elim (hy2_c (idx i) (hidx_lt i hi_c) e.symm)
    · rw [hq_c_eq j hj_c] at e
      have hi_cases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 ∨ i = 12 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;> simp only [hq6, hq7, hq8, hq11, hq12] at e
      · exact False.elim (hz2_c (idx j) (hidx_lt j hj_c) e)
      · exact False.elim (hy1_c (idx j) (hidx_lt j hj_c) e)
      · exact False.elim (hz1_c (idx j) (hidx_lt j hj_c) e)
      · exact False.elim (hw1_c (idx j) (hidx_lt j hj_c) e)
      · exact False.elim (hy2_c (idx j) (hidx_lt j hj_c) e)
    · have hi_cases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 ∨ i = 12 := by omega
      have hj_cases : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 11 ∨ j = 12 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;>
        (try rfl) <;> simp only [hq6, hq7, hq8, hq11, hq12] at e
      all_goals first
        | exact False.elim (hy1z2 e.symm) | exact False.elim (hy1z2 e)
        | exact False.elim (hz1z2 e.symm) | exact False.elim (hz1z2 e)
        | exact False.elim (hz2w1 e) | exact False.elim (hz2w1 e.symm)
        | exact False.elim (hy2z2 e.symm) | exact False.elim (hy2z2 e)
        | exact False.elim (hy1z1 e) | exact False.elim (hy1z1 e.symm)
        | exact False.elim (hy1w1 e) | exact False.elim (hy1w1 e.symm)
        | exact False.elim (hy12 e) | exact False.elim (hy12 e.symm)
        | exact False.elim (hz1w1 e) | exact False.elim (hz1w1 e.symm)
        | exact False.elim (hy2z1 e.symm) | exact False.elim (hy2z1 e)
        | exact False.elim (hy2w1 e.symm) | exact False.elim (hy2w1 e)
  have hidx5 : idx 5 = 6 := by decide
  have hidx9 : idx 9 = 3 := by decide
  have hidx10 : idx 10 = 4 := by decide
  have hq_adj : ∀ i j, i < 13 → j < 13 → (G.Adj (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    by_cases hi_c : i < 6 ∨ (9 ≤ i ∧ i < 11) <;> by_cases hj_c : j < 6 ∨ (9 ≤ j ∧ j < 11)
    · rw [hq_c_eq i hi_c, hq_c_eq j hj_c, cadj (idx i) (idx j) (hidx_lt i hi_c) (hidx_lt j hj_c)]
      exact hidx_adj i j hi_c hj_c
    · rw [hq_c_eq i hi_c]
      have hj_cases : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 11 ∨ j = 12 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;> simp only [hq6, hq7, hq8, hq11, hq12]
      · constructor
        · intro h
          have heq : idx i = 6 := by_contra fun hne => hz2_na_c (idx i) (hidx_lt i hi_c) hne h.symm
          have : i = 5 := hidx_inj i 5 hi_c (Or.inl (by omega)) (heq.trans hidx5.symm)
          omega
        · intro h; have hi5 : i = 5 := (by omega)
          subst hi5; rw [hidx5]; exact hz2_c6.symm
      · exact ⟨fun h => False.elim (hy1_na_c (idx i) (hidx_lt i hi_c) h.symm), by omega⟩
      · constructor
        · intro h
          have heq : idx i = 3 := by_contra fun hne => hz1_na_c (idx i) (hidx_lt i hi_c) hne h.symm
          have : i = 9 := hidx_inj i 9 hi_c (Or.inr (by omega)) (heq.trans hidx9.symm)
          omega
        · intro h; have hi9 : i = 9 := (by omega)
          subst hi9; rw [hidx9]; exact hz1_c3.symm
      · constructor
        · intro h
          have heq : idx i = 4 := by_contra fun hne => hw1_na_c (idx i) (hidx_lt i hi_c) hne h.symm
          have : i = 10 := hidx_inj i 10 hi_c (Or.inr (by omega)) (heq.trans hidx10.symm)
          omega
        · intro h; have hi10 : i = 10 := (by omega)
          subst hi10; rw [hidx10]; exact hw1_c4.symm
      · exact ⟨fun h => False.elim (hy2_na_c (idx i) (hidx_lt i hi_c) h.symm), by omega⟩
    · rw [hq_c_eq j hj_c]
      have hi_cases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 ∨ i = 12 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;> simp only [hq6, hq7, hq8, hq11, hq12]
      · constructor
        · intro h
          have heq : idx j = 6 := by_contra fun hne => hz2_na_c (idx j) (hidx_lt j hj_c) hne h
          have : j = 5 := hidx_inj j 5 hj_c (Or.inl (by omega)) (heq.trans hidx5.symm)
          omega
        · intro h; have hj5 : j = 5 := (by omega)
          subst hj5; rw [hidx5]; exact hz2_c6
      · exact ⟨fun h => False.elim (hy1_na_c (idx j) (hidx_lt j hj_c) h), by omega⟩
      · constructor
        · intro h
          have heq : idx j = 3 := by_contra fun hne => hz1_na_c (idx j) (hidx_lt j hj_c) hne h
          have : j = 9 := hidx_inj j 9 hj_c (Or.inr (by omega)) (heq.trans hidx9.symm)
          omega
        · intro h; have hj9 : j = 9 := (by omega)
          subst hj9; rw [hidx9]; exact hz1_c3
      · constructor
        · intro h
          have heq : idx j = 4 := by_contra fun hne => hw1_na_c (idx j) (hidx_lt j hj_c) hne h
          have : j = 10 := hidx_inj j 10 hj_c (Or.inr (by omega)) (heq.trans hidx10.symm)
          omega
        · intro h; have hj10 : j = 10 := (by omega)
          subst hj10; rw [hidx10]; exact hw1_c4
      · exact ⟨fun h => False.elim (hy2_na_c (idx j) (hidx_lt j hj_c) h), by omega⟩
    · have hi_cases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 11 ∨ i = 12 := by omega
      have hj_cases : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 11 ∨ j = 12 := by omega
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;>
        simp only [hq6, hq7, hq8, hq11, hq12]
      all_goals first
        | exact ⟨fun h => False.elim (G.irrefl h), by omega⟩
        | exact iff_of_true hy1_z2.symm (by decide) | exact iff_of_true hy1_z2 (by decide)
        | exact iff_of_true hy1_z1 (by decide) | exact iff_of_true hy1_z1.symm (by decide)
        | exact iff_of_true hy2_w1.symm (by decide) | exact iff_of_true hy2_w1 (by decide)
        | exact ⟨fun h => False.elim (hz1_z2_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hz1_z2_na h), by omega⟩
        | exact ⟨fun h => False.elim (hy1_y2_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hy1_y2_na h), by omega⟩
        | exact ⟨fun h => False.elim (hy1_w1_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hy1_w1_na h), by omega⟩
        | exact ⟨fun h => False.elim (hy2_z1_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hy2_z1_na h), by omega⟩
        | exact ⟨fun h => False.elim (hy2_z2_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hy2_z2_na h), by omega⟩
        | exact ⟨fun h => False.elim (hz1_w1_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hz1_w1_na h), by omega⟩
        | exact ⟨fun h => False.elim (hz2_w1_na h.symm), by omega⟩ | exact ⟨fun h => False.elim (hz2_w1_na h), by omega⟩
  have h13 := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
    G q 13 hq_inj hq_adj
  omega

/-- On an induced `C₁₀` inside a girth-≥7 minimal `k = 5` core (`δ ≥ 3`, no adjacent degree-3
vertices) with `G.path ≤ 11`, every vertex of `C₁₀` has core degree `3`. -/
theorem girth7_c10_vertex_degree_three [Fintype V] [Nontrivial V]
    (U : Finset V) (hg : 7 ≤ G.egirth) (hp : G.path ≤ 11)
    (degree : ∀ v ∈ U, 3 ≤ (U.filter (G.Adj v)).card)
    (noadj : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y →
      (U.filter (G.Adj x)).card = 3 → (U.filter (G.Adj y)).card = 3 → False)
    (maximal : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i)) → s ≤ 11)
    (c : ℕ → V) (cmem : ∀ i < 10, c i ∈ U)
    (cinj : ∀ i j, i < 10 → j < 10 → c i = c j → i = j)
    (cadj : ∀ i j, i < 10 → j < 10 →
      (G.Adj (c i) (c j) ↔ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = 10) ∨ (j = 0 ∧ i + 1 = 10))) :
    (U.filter (G.Adj (c 0))).card = 3 := by
  have least := degree (c 0) (cmem 0 (by omega))
  by_contra hne
  have hhigh : 3 < (U.filter (G.Adj (c 0))).card := by omega
  obtain ⟨x, hxU, hx0, hxfr, hxna⟩ := girth7_c_3d1_extract_x U 3 (by decide) hg c cmem cinj cadj hhigh
  have hc_ne : ∀ i j, i < 10 → j < 10 → i ≠ j → c i ≠ c j :=
    fun i j hi hj hij h => hij (cinj i j hi hj h)
  have hg6 : 6 ≤ G.egirth := (by decide : (6 : ℕ∞) ≤ 7).trans hg
  have hno3 : ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun a b d h1 h2 h3 => no_triangle_of_six_le_egirth hg6 h1 h2 h3
  have hno4 : ∀ a b d e : V, a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → False :=
    fun a b d e hab had hae hbd hbe hde h1 h2 h3 h4 =>
      no_c4_of_six_le_egirth hg6 hab had hae hbd hbe hde h1 h2 h3 h4
  let q1 (i : ℕ) : V := Nat.casesOn i x c
  let cRev (i : ℕ) : V := if i = 0 then c 0 else c (10 - i)
  let q2 (i : ℕ) : V := Nat.casesOn i x cRev
  have hq1_inj : ∀ i j, i < 10 → j < 10 → q1 i = q1 j → i = j := by
    rintro (_ | i) (_ | j) hi hj h
    · rfl
    · exact False.elim (hxfr j (by omega) h)
    · exact False.elim (hxfr i (by omega) h.symm)
    · exact congrArg Nat.succ (cinj i j (by omega) (by omega) h)
  have hq1_adj : ∀ i j, i < 10 → j < 10 → (G.Adj (q1 i) (q1 j) ↔ i + 1 = j ∨ j + 1 = i) := by
    rintro (_ | i) (_ | j) hi hj
    · simp [q1]
    · change G.Adj x (c j) ↔ _
      by_cases z : j = 0
      · simp [z, hx0]
      · simp [z, hxna j (by omega) (by omega)]
    · change G.Adj (c i) x ↔ _
      by_cases z : i = 0
      · simp [z, hx0.symm]
      · have hn : ¬ G.Adj (c i) x := fun h => hxna i (by omega) (by omega) h.symm
        simp [z, hn]
    · change G.Adj (c i) (c j) ↔ _
      rw [cadj i j (by omega) (by omega)]; omega
  have hcRev_inj : ∀ i j, i < 9 → j < 9 → cRev i = cRev j → i = j := by
    intro i j hi hj h
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [cRev, hi0, hj0, ↓reduceIte] at h
      have := by_contra fun hij : 0 ≠ 10 - j => hc_ne 0 (10 - j) (by omega) (by omega) hij h; omega
    · simp only [cRev, hi0, hj0, ↓reduceIte] at h
      have := by_contra fun hij : 10 - i ≠ 0 => hc_ne (10 - i) 0 (by omega) (by omega) hij h; omega
    · simp only [cRev, hi0, hj0, ↓reduceIte] at h
      have := by_contra fun hij : 10 - i ≠ 10 - j => hc_ne (10 - i) (10 - j) (by omega) (by omega) hij h; omega
  have hcRev_adj : ∀ i j, i < 9 → j < 9 → (G.Adj (cRev i) (cRev j) ↔ i + 1 = j ∨ j + 1 = i) := by
    intro i j hi hj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · simp [cRev, hi0, hj0]
    · simp only [cRev, hi0, hj0, ↓reduceIte]; rw [cadj 0 (10 - j) (by omega) (by omega)]; omega
    · simp only [cRev, hi0, hj0, ↓reduceIte]; rw [cadj (10 - i) 0 (by omega) (by omega)]; omega
    · simp only [cRev, hi0, hj0, ↓reduceIte]; rw [cadj (10 - i) (10 - j) (by omega) (by omega)]; omega
  have hxfrRev : ∀ i < 9, x ≠ cRev i := fun i hi => by
    by_cases hi0 : i = 0
    · simpa [cRev, hi0] using hxfr 0 (by omega)
    · simpa [cRev, hi0] using hxfr (10 - i) (by omega)
  have hxnaRev : ∀ i, 0 < i → i < 9 → ¬ G.Adj x (cRev i) := fun i hi0 hi9 => by
    simpa [cRev, (show i ≠ 0 by omega)] using hxna (10 - i) (by omega) (by omega)
  have hq2_inj : ∀ i j, i < 10 → j < 10 → q2 i = q2 j → i = j := by
    rintro (_ | i) (_ | j) hi hj h
    · rfl
    · exact False.elim (hxfrRev j (by omega) h)
    · exact False.elim (hxfrRev i (by omega) h.symm)
    · exact congrArg Nat.succ (hcRev_inj i j (by omega) (by omega) h)
  have hq2_adj : ∀ i j, i < 10 → j < 10 → (G.Adj (q2 i) (q2 j) ↔ i + 1 = j ∨ j + 1 = i) := by
    rintro (_ | i) (_ | j) hi hj
    · simp [q2]
    · change G.Adj x (cRev j) ↔ _
      by_cases z : j = 0
      · simp [cRev, z, hx0]
      · simp [z, hxnaRev j (by omega) (by omega)]
    · change G.Adj (cRev i) x ↔ _
      by_cases z : i = 0
      · simp [cRev, z, hx0.symm]
      · have hn : ¬ G.Adj (cRev i) x := fun h => hxnaRev i (by omega) (by omega) h.symm
        simp [z, hn]
    · change G.Adj (cRev i) (cRev j) ↔ _
      rw [hcRev_adj i j (by omega) (by omega)]; omega
  have hstep1 : ∀ i, i + 1 < 10 → G.Adj (q1 i) (q1 (i + 1)) :=
    fun i hi => (hq1_adj i (i + 1) (by omega) hi).mpr (by omega)
  have hstep2 : ∀ i, i + 1 < 10 → G.Adj (q2 i) (q2 (i + 1)) :=
    fun i hi => (hq2_adj i (i + 1) (by omega) hi).mpr (by omega)
  let B := (U.filter (G.Adj x)).erase (c 0)
  have hc0B : c 0 ∈ U.filter (G.Adj x) := mem_filter.mpr ⟨cmem 0 (by omega), hx0⟩
  have hdegx : 3 ≤ (U.filter (G.Adj x)).card := degree x hxU
  have hBcard : 2 ≤ B.card := by
    have hBeq : B.card + 1 = (U.filter (G.Adj x)).card := card_erase_add_one hc0B
    omega
  have memB_prop : ∀ y ∈ B, y ∈ U ∧ G.Adj y x ∧ y ≠ c 0 := fun y hy => by
    have hy' := mem_erase.mp hy
    have hy'' := mem_filter.mp hy'.2
    exact ⟨hy''.1, hy''.2.symm, hy'.1⟩
  have y_basic (y : V) (hy : y ∈ B) :
      (∀ i < 10, y ≠ c i) ∧ y ≠ x ∧
      (¬ G.Adj y (c 0)) ∧ (¬ G.Adj y (c 1)) ∧ (¬ G.Adj y (c 2)) ∧ (¬ G.Adj y (c 3)) ∧
      (¬ G.Adj y (c 7)) ∧ (¬ G.Adj y (c 8)) ∧ (¬ G.Adj y (c 9)) := by
    obtain ⟨hyU, hyx, hyc0⟩ := memB_prop y hy
    have hyx_ne : y ≠ x := hyx.ne
    have hy_not_q1 : ∀ i < 10, y ≠ q1 i := by
      intro i hi eq
      rcases i with _ | i
      · exact hyx_ne eq
      · change y = c i at eq
        by_cases hi0 : i = 0
        · exact hyc0 (hi0 ▸ eq)
        · exact hxna i (by omega) (by omega) (eq ▸ hyx.symm)
    have hy_not_c : ∀ i < 10, y ≠ c i := by
      intro i hi eq
      by_cases hlast : i = 9
      · exact hxna 9 (by omega) (by omega) (hlast ▸ eq ▸ hyx.symm)
      · exact hy_not_q1 (i + 1) (by omega) eq
    have hy_not_q2 : ∀ i < 10, y ≠ q2 i := by
      intro i hi eq
      rcases i with _ | i
      · exact hyx_ne eq
      · change y = cRev i at eq
        by_cases hi0 : i = 0
        · simp only [cRev, hi0, ↓reduceIte] at eq; exact hyc0 eq
        · simp only [cRev, hi0, ↓reduceIte] at eq; exact hy_not_c (10 - i) (by omega) eq
    have hq1_lt5 : ∀ j, 0 < j → j < 5 → ¬ G.Adj y (q1 j) := fun j hj0 hj5 hadj => by
      have h := hg.trans (attachment_depth hj0 (by omega) hq1_inj hstep1 hy_not_q1 hyx hadj)
      have hn : 7 ≤ j + 2 := by exact_mod_cast h
      omega
    have hq2_lt5 : ∀ j, 0 < j → j < 5 → ¬ G.Adj y (q2 j) := fun j hj0 hj5 hadj => by
      have h := hg.trans (attachment_depth hj0 (by omega) hq2_inj hstep2 hy_not_q2 hyx hadj)
      have hn : 7 ≤ j + 2 := by exact_mod_cast h
      omega
    refine ⟨hy_not_c, hyx_ne,
      hq1_lt5 1 (by decide) (by decide), hq1_lt5 2 (by decide) (by decide),
      hq1_lt5 3 (by decide) (by decide), hq1_lt5 4 (by decide) (by decide),
      hq2_lt5 4 (by decide) (by decide), hq2_lt5 3 (by decide) (by decide),
      hq2_lt5 2 (by decide) (by decide)⟩
  have y_no_c_of_no_mid (y : V) (hy : y ∈ B)
      (h4 : ¬ G.Adj y (c 4)) (h5 : ¬ G.Adj y (c 5)) (h6 : ¬ G.Adj y (c 6)) :
      ∀ i < 10, ¬ G.Adj y (c i) := by
    obtain ⟨_, _, h0, h1, h2, h3, h7, h8, h9⟩ := y_basic y hy
    intro i hi
    interval_cases i <;> assumption
  have y_low_of_no_mid (y : V) (hy : y ∈ B)
      (h4 : ¬ G.Adj y (c 4)) (h5 : ¬ G.Adj y (c 5)) (h6 : ¬ G.Adj y (c 6)) :
      (U.filter (G.Adj y)).card = 3 := by
    have hno := y_no_c_of_no_mid y hy h4 h5 h6
    obtain ⟨hy_c, hyx_ne, _⟩ := y_basic y hy
    obtain ⟨hyU, hyx, _⟩ := memB_prop y hy
    let t (i : ℕ) : V := Nat.casesOn i y q1
    have ht_mem : ∀ i < 11, t i ∈ U := by
      rintro (_ | i) hi
      · exact hyU
      · rcases i with _ | i
        · exact hxU
        · exact cmem i (by omega)
    have ht_inj : ∀ i j, i < 11 → j < 11 → t i = t j → i = j := by
      rintro (_ | i) (_ | j) hi hj e
      · rfl
      · rcases j with _ | j
        · exact False.elim (hyx_ne e)
        · exact False.elim (hy_c j (by omega) e)
      · rcases i with _ | i
        · exact False.elim (hyx_ne e.symm)
        · exact False.elim (hy_c i (by omega) e.symm)
      · exact congrArg Nat.succ (hq1_inj i j (by omega) (by omega) e)
    have ht_adj : ∀ i j, i < 11 → j < 11 → (G.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) := by
      rintro (_ | i) (_ | j) hi hj
      · simp [t]
      · rcases j with _ | j
        · exact ⟨fun _ => by omega, fun _ => hyx⟩
        · change G.Adj y (c j) ↔ _
          exact ⟨fun h => False.elim (hno j (by omega) h), by omega⟩
      · rcases i with _ | i
        · exact ⟨fun _ => by omega, fun _ => hyx.symm⟩
        · change G.Adj (c i) y ↔ _
          exact ⟨fun h => False.elim (hno i (by omega) h.symm), by omega⟩
      · change G.Adj (q1 i) (q1 j) ↔ _
        rw [hq1_adj i j (by omega) (by omega)]; omega
    exact girth7_max_start_low_tight U 11 3 (by decide) (by decide) (by omega) hg degree maximal t ht_mem ht_inj ht_adj
  by_cases hx3 : (U.filter (G.Adj x)).card = 3
  · have hB2 : B.card = 2 := by
      have hBeq : B.card + 1 = (U.filter (G.Adj x)).card := card_erase_add_one hc0B
      omega
    obtain ⟨y1, hy1B, y2, hy2B, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hy1_high : (U.filter (G.Adj y1)).card ≠ 3 := fun h =>
      noadj y1 (memB_prop y1 hy1B).1 x hxU (memB_prop y1 hy1B).2.1 h hx3
    have hy2_high : (U.filter (G.Adj y2)).card ≠ 3 := fun h =>
      noadj y2 (memB_prop y2 hy2B).1 x hxU (memB_prop y2 hy2B).2.1 h hx3
    have hhit1 : ∃ j, 4 ≤ j ∧ j ≤ 6 ∧ G.Adj y1 (c j) := Classical.byContradiction fun hn => by
      push Not at hn
      exact hy1_high (y_low_of_no_mid y1 hy1B (hn 4 (by omega) (by omega))
        (hn 5 (by omega) (by omega)) (hn 6 (by omega) (by omega)))
    have hhit2 : ∃ j, 4 ≤ j ∧ j ≤ 6 ∧ G.Adj y2 (c j) := Classical.byContradiction fun hn => by
      push Not at hn
      exact hy2_high (y_low_of_no_mid y2 hy2B (hn 4 (by omega) (by omega))
        (hn 5 (by omega) (by omega)) (hn 6 (by omega) (by omega)))
    obtain ⟨j1, hj1a, hj1b, ha1⟩ := hhit1
    obtain ⟨j2, hj2a, hj2b, ha2⟩ := hhit2
    have hsep : ∀ y z : V, y ∈ B → z ∈ B → y ≠ z →
        ∀ j l : ℕ, j ≤ l → 4 ≤ j → l ≤ 6 → G.Adj y (c j) → G.Adj z (c l) → j + 3 ≤ l := by
      intro y z hy hz hyz j l hjl hj4 hl6 hyj hzl
      obtain ⟨hy_c, hyx_ne, _⟩ := y_basic y hy
      obtain ⟨hz_c, hzx_ne, _⟩ := y_basic z hz
      have h := hg.trans (attachment_separation (show 0 < j + 1 by omega) (by omega) (show l + 1 < 10 by omega)
        hyz hq1_inj hstep1
        (fun i hi => by rcases i with _ | i; exact hyx_ne; exact hy_c i (by omega))
        (fun i hi => by rcases i with _ | i; exact hzx_ne; exact hz_c i (by omega))
        (memB_prop y hy).2.1 (memB_prop z hz).2.1 hyj hzl)
      have hn : 7 ≤ (l + 1) - (j + 1) + 4 := by exact_mod_cast h
      omega
    by_cases hle : j1 ≤ j2
    · exact absurd (hsep y1 y2 hy1B hy2B hy12 j1 j2 hle hj1a hj2b ha1 ha2) (by omega)
    · exact absurd (hsep y2 y1 hy2B hy1B hy12.symm j2 j1 (by omega) hj2a hj1b ha2 ha1) (by omega)
  · have hB3 : 3 ≤ B.card := by
      have hBeq : B.card + 1 = (U.filter (G.Adj x)).card := card_erase_add_one hc0B
      omega
    let Bmid := @Finset.filter V (fun y => G.Adj y (c 4) ∨ G.Adj y (c 5) ∨ G.Adj y (c 6)) (Classical.decPred _) B
    have memBmid (y : V) : y ∈ Bmid ↔ y ∈ B ∧ (G.Adj y (c 4) ∨ G.Adj y (c 5) ∨ G.Adj y (c 6)) :=
      @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hBmid_le1 : Bmid.card ≤ 1 := by
      by_contra! hgt1
      obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp hgt1
      have ha1B := ((memBmid a1).mp ha1).1
      have ha2B := ((memBmid a2).mp ha2).1
      have hsep (y z : V) (hy : y ∈ B) (hz : z ∈ B) (hyz : y ≠ z)
          (j l : ℕ) (hj4 : 4 ≤ j) (hj6 : j ≤ 6) (hl4 : 4 ≤ l) (hl6 : l ≤ 6)
          (hyj : G.Adj y (c j)) (hzl : G.Adj z (c l)) : False := by
        wlog hjl : j ≤ l generalizing y z j l
        · exact this z y hz hy hyz.symm l j hl4 hl6 hj4 hj6 hzl hyj (by omega)
        obtain ⟨hy_c, hyx_ne, _⟩ := y_basic y hy
        obtain ⟨hz_c, hzx_ne, _⟩ := y_basic z hz
        have h := hg.trans (attachment_separation (show 0 < j + 1 by omega) (by omega) (show l + 1 < 10 by omega)
          hyz hq1_inj hstep1
          (fun i hi => by rcases i with _ | i; exact hyx_ne; exact hy_c i (by omega))
          (fun i hi => by rcases i with _ | i; exact hzx_ne; exact hz_c i (by omega))
          (memB_prop y hy).2.1 (memB_prop z hz).2.1 hyj hzl)
        have hn : 7 ≤ (l + 1) - (j + 1) + 4 := by exact_mod_cast h
        omega
      rcases ((memBmid a1).mp ha1).2 with h14 | h15 | h16 <;>
        rcases ((memBmid a2).mp ha2).2 with h24 | h25 | h26
      · exact hsep a1 a2 ha1B ha2B ha12 4 4 (by omega) (by omega) (by omega) (by omega) h14 h24
      · exact hsep a1 a2 ha1B ha2B ha12 4 5 (by omega) (by omega) (by omega) (by omega) h14 h25
      · exact hsep a1 a2 ha1B ha2B ha12 4 6 (by omega) (by omega) (by omega) (by omega) h14 h26
      · exact hsep a1 a2 ha1B ha2B ha12 5 4 (by omega) (by omega) (by omega) (by omega) h15 h24
      · exact hsep a1 a2 ha1B ha2B ha12 5 5 (by omega) (by omega) (by omega) (by omega) h15 h25
      · exact hsep a1 a2 ha1B ha2B ha12 5 6 (by omega) (by omega) (by omega) (by omega) h15 h26
      · exact hsep a1 a2 ha1B ha2B ha12 6 4 (by omega) (by omega) (by omega) (by omega) h16 h24
      · exact hsep a1 a2 ha1B ha2B ha12 6 5 (by omega) (by omega) (by omega) (by omega) h16 h25
      · exact hsep a1 a2 ha1B ha2B ha12 6 6 (by omega) (by omega) (by omega) (by omega) h16 h26
    let Bfree := B \ Bmid
    have hBfree_ge2 : 2 ≤ Bfree.card := by
      have hsdiff : Bfree.card + (B ∩ Bmid).card = B.card := Finset.card_sdiff_add_card_inter B Bmid
      have hinter : (B ∩ Bmid).card ≤ Bmid.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨y1, hy1f, y2, hy2f, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bfree.card)
    have hy1B : y1 ∈ B := (Finset.mem_sdiff.mp hy1f).1
    have hy2B : y2 ∈ B := (Finset.mem_sdiff.mp hy2f).1
    have hy1_not_mid : ¬ (G.Adj y1 (c 4) ∨ G.Adj y1 (c 5) ∨ G.Adj y1 (c 6)) := fun h =>
      (Finset.mem_sdiff.mp hy1f).2 ((memBmid y1).mpr ⟨hy1B, h⟩)
    have hy2_not_mid : ¬ (G.Adj y2 (c 4) ∨ G.Adj y2 (c 5) ∨ G.Adj y2 (c 6)) := fun h =>
      (Finset.mem_sdiff.mp hy2f).2 ((memBmid y2).mpr ⟨hy2B, h⟩)
    have hy1_na_c : ∀ i < 10, ¬ G.Adj y1 (c i) := y_no_c_of_no_mid y1 hy1B
      (fun h => hy1_not_mid (Or.inl h))
      (fun h => hy1_not_mid (Or.inr (Or.inl h)))
      (fun h => hy1_not_mid (Or.inr (Or.inr h)))
    have hy2_na_c : ∀ i < 10, ¬ G.Adj y2 (c i) := y_no_c_of_no_mid y2 hy2B
      (fun h => hy2_not_mid (Or.inl h))
      (fun h => hy2_not_mid (Or.inr (Or.inl h)))
      (fun h => hy2_not_mid (Or.inr (Or.inr h)))
    obtain ⟨hy1U, hy1x, _⟩ := memB_prop y1 hy1B
    obtain ⟨hy2U, hy2x, _⟩ := memB_prop y2 hy2B
    obtain ⟨hy1_c, hy1x_ne, _⟩ := y_basic y1 hy1B
    obtain ⟨hy2_c, hy2x_ne, _⟩ := y_basic y2 hy2B
    have hy1_y2_na : ¬ G.Adj y1 y2 := fun h => hno3 x y1 y2 hy1x.symm h hy2x
    have hc01 : G.Adj (c 0) (c 1) := (cadj 0 1 (by omega) (by omega)).mpr (by omega)
    have hc12 : G.Adj (c 1) (c 2) := (cadj 1 2 (by omega) (by omega)).mpr (by omega)
    have hc09 : G.Adj (c 0) (c 9) := (cadj 0 9 (by omega) (by omega)).mpr (by omega)
    have hc98 : G.Adj (c 9) (c 8) := (cadj 9 8 (by omega) (by omega)).mpr (by omega)
    have depth3_basic (y : V) (hyB : y ∈ B) (hy_na : ∀ i < 10, ¬ G.Adj y (c i))
        (z : V) (hzy : G.Adj z y) (hzx : z ≠ x) :
        (∀ i < 10, z ≠ c i) ∧ z ≠ y ∧
        (¬ G.Adj z x) ∧ (¬ G.Adj z (c 0)) ∧ (¬ G.Adj z (c 1)) ∧ (¬ G.Adj z (c 2)) ∧
        (¬ G.Adj z (c 8)) ∧ (¬ G.Adj z (c 9)) := by
      have hyx := (memB_prop y hyB).2.1
      have hyx_ne := hyx.ne
      have hy_c := (y_basic y hyB).1
      have hzy_ne : z ≠ y := hzy.ne
      have hz_c : ∀ i < 10, z ≠ c i := fun i hi eq => hy_na i hi (eq ▸ hzy.symm)
      have hz_x_na : ¬ G.Adj z x := fun h => hno3 z y x hzy hyx h.symm
      have hz_c0_na : ¬ G.Adj z (c 0) := fun h =>
        hno4 z y x (c 0) hzy_ne hzx (hz_c 0 (by omega)) hyx_ne (hy_c 0 (by omega)) (hxfr 0 (by omega))
          hzy hyx hx0 h.symm
      have hz_c1_na : ¬ G.Adj z (c 1) := fun h =>
        no_c5_of_seven hg hzy_ne hzx (hz_c 0 (by omega)) (hz_c 1 (by omega)) hyx_ne
          (hy_c 0 (by omega)) (hy_c 1 (by omega)) (hxfr 0 (by omega)) (hxfr 1 (by omega))
          (hc_ne 0 1 (by omega) (by omega) (by omega)) hzy hyx hx0 hc01 h.symm
      have hz_c9_na : ¬ G.Adj z (c 9) := fun h =>
        no_c5_of_seven hg hzy_ne hzx (hz_c 0 (by omega)) (hz_c 9 (by omega)) hyx_ne
          (hy_c 0 (by omega)) (hy_c 9 (by omega)) (hxfr 0 (by omega)) (hxfr 9 (by omega))
          (hc_ne 0 9 (by omega) (by omega) (by omega)) hzy hyx hx0 hc09 h.symm
      have hz_c2_na : ¬ G.Adj z (c 2) := fun h =>
        no_c6_of_seven hg hzy_ne hzx (hz_c 0 (by omega)) (hz_c 1 (by omega)) (hz_c 2 (by omega))
          hyx_ne (hy_c 0 (by omega)) (hy_c 1 (by omega)) (hy_c 2 (by omega))
          (hxfr 0 (by omega)) (hxfr 1 (by omega)) (hxfr 2 (by omega))
          (hc_ne 0 1 (by omega) (by omega) (by omega)) (hc_ne 0 2 (by omega) (by omega) (by omega))
          (hc_ne 1 2 (by omega) (by omega) (by omega)) hzy hyx hx0 hc01 hc12 h.symm
      have hz_c8_na : ¬ G.Adj z (c 8) := fun h =>
        no_c6_of_seven hg hzy_ne hzx (hz_c 0 (by omega)) (hz_c 9 (by omega)) (hz_c 8 (by omega))
          hyx_ne (hy_c 0 (by omega)) (hy_c 9 (by omega)) (hy_c 8 (by omega))
          (hxfr 0 (by omega)) (hxfr 9 (by omega)) (hxfr 8 (by omega))
          (hc_ne 0 9 (by omega) (by omega) (by omega)) (hc_ne 0 8 (by omega) (by omega) (by omega))
          (hc_ne 9 8 (by omega) (by omega) (by omega)) hzy hyx hx0 hc09 hc98 h.symm
      exact ⟨hz_c, hzy_ne, hz_x_na, hz_c0_na, hz_c1_na, hz_c2_na, hz_c8_na, hz_c9_na⟩
    have subcase_z_free (y : V) (hyB : y ∈ B) (hy_na : ∀ i < 10, ¬ G.Adj y (c i))
        (z : V) (hzU : z ∈ U) (hzy : G.Adj z y) (hzx : z ≠ x)
        (hz_nomid : ∀ j, 3 ≤ j → j ≤ 7 → ¬ G.Adj z (c j)) : False := by
      have hyU := (memB_prop y hyB).1
      have hyx := (memB_prop y hyB).2.1
      have hyx_ne := hyx.ne
      have hy_c := (y_basic y hyB).1
      obtain ⟨hz_c, hzy_ne, hz_x_na, hz0, hz1, hz2, hz8, hz9⟩ := depth3_basic y hyB hy_na z hzy hzx
      have hz_na_c : ∀ i < 10, ¬ G.Adj z (c i) := fun i hi => by
        by_cases hmid : 3 ≤ i ∧ i ≤ 7
        · exact hz_nomid i hmid.1 hmid.2
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 8 ∨ i = 9 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
      let Bz := (U.filter (G.Adj z)).erase y
      have hyBz : y ∈ U.filter (G.Adj z) := mem_filter.mpr ⟨hyU, hzy⟩
      have hdegz := degree z hzU
      have hBz_ge2 : 2 ≤ Bz.card := by
        have hBzeq : Bz.card + 1 = (U.filter (G.Adj z)).card := card_erase_add_one hyBz
        omega
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bz.card)
      have u_prop (u : V) (hu : u ∈ Bz) :
          u ∈ U ∧ G.Adj u z ∧ u ≠ y ∧ u ≠ x ∧ (∀ i < 10, u ≠ c i) ∧
          (¬ G.Adj u y) ∧ (¬ G.Adj u x) ∧
          (¬ G.Adj u (c 0)) ∧ (¬ G.Adj u (c 1)) ∧ (¬ G.Adj u (c 9)) ∧
          (∃ p, 2 ≤ p ∧ p ≤ 7 ∧ G.Adj u (c p)) := by
        have hu' := mem_erase.mp hu
        have hu'' := mem_filter.mp hu'.2
        have huU := hu''.1
        have huz := hu''.2.symm
        have huy := hu'.1
        have hux : u ≠ x := fun eq => hno3 z y x hzy hyx (eq ▸ huz)
        have hu_c : ∀ i < 10, u ≠ c i := fun i hi eq => hz_na_c i hi (eq ▸ huz.symm)
        have hu_y_na : ¬ G.Adj u y := fun h => hno3 u z y huz hzy h.symm
        have hu_x_na : ¬ G.Adj u x := fun h => hno4 u z y x huz.ne huy hux hzy_ne hzx hyx_ne huz hzy hyx h.symm
        have hu_c0_na : ¬ G.Adj u (c 0) := fun h =>
          no_c5_of_seven hg huz.ne huy hux (hu_c 0 (by omega)) hzy_ne hzx (hz_c 0 (by omega))
            hyx_ne (hy_c 0 (by omega)) (hxfr 0 (by omega)) huz hzy hyx hx0 h.symm
        have hu_c1_na : ¬ G.Adj u (c 1) := fun h =>
          no_c6_of_seven hg huz.ne huy hux (hu_c 0 (by omega)) (hu_c 1 (by omega))
            hzy_ne hzx (hz_c 0 (by omega)) (hz_c 1 (by omega)) hyx_ne (hy_c 0 (by omega)) (hy_c 1 (by omega))
            (hxfr 0 (by omega)) (hxfr 1 (by omega)) (hc_ne 0 1 (by omega) (by omega) (by omega))
            huz hzy hyx hx0 hc01 h.symm
        have hu_c9_na : ¬ G.Adj u (c 9) := fun h =>
          no_c6_of_seven hg huz.ne huy hux (hu_c 0 (by omega)) (hu_c 9 (by omega))
            hzy_ne hzx (hz_c 0 (by omega)) (hz_c 9 (by omega)) hyx_ne (hy_c 0 (by omega)) (hy_c 9 (by omega))
            (hxfr 0 (by omega)) (hxfr 9 (by omega)) (hc_ne 0 9 (by omega) (by omega) (by omega))
            huz hzy hyx hx0 hc09 h.symm
        have hit_p11 : ∃ p, 2 ≤ p ∧ p ≤ 7 ∧ G.Adj u (c p) := Classical.byContradiction fun hnone => by
          push Not at hnone
          let q11 (i : ℕ) : V :=
            if i = 0 then u else if i = 1 then z else if i = 2 then y else if i = 3 then x else c (i - 4)
          have hq11_c : ∀ a, 4 ≤ a → q11 a = c (a - 4) := fun a ha => by
            dsimp [q11]
            simp only [(show a ≠ 0 by omega), (show a ≠ 1 by omega),
              (show a ≠ 2 by omega), (show a ≠ 3 by omega), ↓reduceIte]
          have hq11_0 : q11 0 = u := if_pos rfl
          have hq11_1 : q11 1 = z := by rfl
          have hq11_2 : q11 2 = y := by rfl
          have hq11_3 : q11 3 = x := by rfl
          have hq11_inj : ∀ i j, i < 12 → j < 12 → q11 i = q11 j → i = j := by
            intro i j hi hj e
            by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4
            · interval_cases i <;> interval_cases j <;> (try rfl) <;>
                simp only [hq11_0, hq11_1, hq11_2, hq11_3] at e
              all_goals first
                | exact False.elim (huz.ne e) | exact False.elim (huz.ne e.symm)
                | exact False.elim (huy e) | exact False.elim (huy e.symm)
                | exact False.elim (hux e) | exact False.elim (hux e.symm)
                | exact False.elim (hzy_ne e) | exact False.elim (hzy_ne e.symm)
                | exact False.elim (hzx e) | exact False.elim (hzx e.symm)
                | exact False.elim (hyx_ne e) | exact False.elim (hyx_ne e.symm)
            · rw [hq11_c j (by omega)] at e
              interval_cases i <;> simp only [hq11_0, hq11_1, hq11_2, hq11_3] at e
              · exact False.elim (hu_c (j - 4) (by omega) e)
              · exact False.elim (hz_c (j - 4) (by omega) e)
              · exact False.elim (hy_c (j - 4) (by omega) e)
              · exact False.elim (hxfr (j - 4) (by omega) e)
            · rw [hq11_c i (by omega)] at e
              interval_cases j <;> simp only [hq11_0, hq11_1, hq11_2, hq11_3] at e
              · exact False.elim (hu_c (i - 4) (by omega) e.symm)
              · exact False.elim (hz_c (i - 4) (by omega) e.symm)
              · exact False.elim (hy_c (i - 4) (by omega) e.symm)
              · exact False.elim (hxfr (i - 4) (by omega) e.symm)
            · rw [hq11_c i (by omega), hq11_c j (by omega)] at e
              have := by_contra fun hij : i - 4 ≠ j - 4 =>
                hc_ne (i - 4) (j - 4) (by omega) (by omega) hij e
              omega
          have hu_y_na' : ¬ G.Adj y u := fun h => hu_y_na h.symm
          have hu_x_na' : ¬ G.Adj x u := fun h => hu_x_na h.symm
          have hz_x_na' : ¬ G.Adj x z := fun h => hz_x_na h.symm
          have hq11_adj : ∀ i j, i < 12 → j < 12 → (G.Adj (q11 i) (q11 j) ↔ i + 1 = j ∨ j + 1 = i) := by
            intro i j hi hj
            by_cases hi4 : i < 4 <;> by_cases hj4 : j < 4
            · interval_cases i <;> interval_cases j <;> simp only [hq11_0, hq11_1, hq11_2, hq11_3]
              all_goals first
                | exact ⟨fun h => False.elim (G.irrefl h), by omega⟩
                | exact iff_of_true huz (by decide) | exact iff_of_true huz.symm (by decide)
                | exact iff_of_true hzy (by decide) | exact iff_of_true hzy.symm (by decide)
                | exact iff_of_true hyx (by decide) | exact iff_of_true hyx.symm (by decide)
                | exact ⟨fun h => False.elim (hu_y_na h), by omega⟩ | exact ⟨fun h => False.elim (hu_y_na' h), by omega⟩
                | exact ⟨fun h => False.elim (hu_x_na h), by omega⟩ | exact ⟨fun h => False.elim (hu_x_na' h), by omega⟩
                | exact ⟨fun h => False.elim (hz_x_na h), by omega⟩ | exact ⟨fun h => False.elim (hz_x_na' h), by omega⟩
            · rw [hq11_c j (by omega)]
              interval_cases i <;> simp only [hq11_0, hq11_1, hq11_2, hq11_3]
              · have hc_na : ¬ G.Adj u (c (j - 4)) := by
                  have : j - 4 = 0 ∨ j - 4 = 1 ∨ (2 ≤ j - 4 ∧ j - 4 ≤ 7) := by omega
                  rcases this with h | h | h
                  · exact h ▸ hu_c0_na
                  · exact h ▸ hu_c1_na
                  · exact hnone (j - 4) h.1 h.2
                exact ⟨fun h => False.elim (hc_na h), by omega⟩
              · exact ⟨fun h => False.elim (hz_na_c (j - 4) (by omega) h), by omega⟩
              · exact ⟨fun h => False.elim (hy_na (j - 4) (by omega) h), by omega⟩
              · by_cases hj4_0 : j - 4 = 0
                · rw [hj4_0]; exact ⟨fun _ => by omega, fun _ => hx0⟩
                · exact ⟨fun h => False.elim (hxna (j - 4) (by omega) (by omega) h), by omega⟩
            · rw [hq11_c i (by omega)]
              interval_cases j <;> simp only [hq11_0, hq11_1, hq11_2, hq11_3]
              · have hc_na : ¬ G.Adj u (c (i - 4)) := by
                  have : i - 4 = 0 ∨ i - 4 = 1 ∨ (2 ≤ i - 4 ∧ i - 4 ≤ 7) := by omega
                  rcases this with h | h | h
                  · exact h ▸ hu_c0_na
                  · exact h ▸ hu_c1_na
                  · exact hnone (i - 4) h.1 h.2
                exact ⟨fun h => False.elim (hc_na h.symm), by omega⟩
              · exact ⟨fun h => False.elim (hz_na_c (i - 4) (by omega) h.symm), by omega⟩
              · exact ⟨fun h => False.elim (hy_na (i - 4) (by omega) h.symm), by omega⟩
              · by_cases hi4_0 : i - 4 = 0
                · rw [hi4_0]; exact ⟨fun _ => by omega, fun _ => hx0.symm⟩
                · exact ⟨fun h => False.elim (hxna (i - 4) (by omega) (by omega) h.symm), by omega⟩
            · rw [hq11_c i (by omega), hq11_c j (by omega), cadj (i - 4) (j - 4) (by omega) (by omega)]
              omega
          have h12 := OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1.le_path_of_fun
            G q11 12 hq11_inj hq11_adj
          omega
        exact ⟨huU, huz, huy, hux, hu_c, hu_y_na, hu_x_na, hu_c0_na, hu_c1_na, hu_c9_na, hit_p11⟩
      obtain ⟨_, hu1z, hu1y, hu1x, hu1_c, hu1y_na, _, hu1_0, hu1_1, hu1_9, p1, hp1a, hp1b, ha1⟩ := u_prop u1 hu1
      obtain ⟨_, hu2z, hu2y, hu2x, hu2_c, hu2y_na, _, hu2_0, hu2_1, hu2_9, p2, hp2a, hp2b, ha2⟩ := u_prop u2 hu2
      have hsep_u : ∀ (u v : V) (hu_c : ∀ i < 10, u ≠ c i) (hv_c : ∀ i < 10, v ≠ c i)
          (huz : G.Adj u z) (hvz : G.Adj v z) (huv : u ≠ v)
          (j l : ℕ) (hj2 : 2 ≤ j) (hl8 : l ≤ 8) (hjl : j ≤ l)
          (huj : G.Adj u (c j)) (hvl : G.Adj v (c l)), j + 3 ≤ l := by
        intro u v hu_c hv_c huz hvz huv j l hj2 hl8 hjl huj hvl
        let m := l - j
        let cyc (t : ℕ) : V := if t < m + 1 then c (j + t) else if t = m + 1 then v else if t = m + 2 then z else u
        have hcyc_lt : ∀ t, t < m + 1 → cyc t = c (j + t) := fun t ht => if_pos ht
        have hcyc_v : cyc (m + 1) = v := by dsimp [cyc]; rw [if_neg (by omega), if_pos rfl]
        have hcyc_z : cyc (m + 2) = z := by dsimp [cyc]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        have hcyc_u : cyc (m + 3) = u := by dsimp [cyc]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hcyc_ge : 7 ≤ m + 4 := by
          have h := hg.trans (egirth_le_cyclic_order G (n := m + 4) (by omega) cyc (fun a b ha hb e => by
            by_cases ha' : a < m + 1 <;> by_cases hb' : b < m + 1
            · rw [hcyc_lt a ha', hcyc_lt b hb'] at e
              have := by_contra fun hab : j + a ≠ j + b =>
                hc_ne (j + a) (j + b) (by omega) (by omega) hab e
              omega
            · rw [hcyc_lt a ha'] at e
              have hb_cases : b = m + 1 ∨ b = m + 2 ∨ b = m + 3 := by omega
              rcases hb_cases with rfl | rfl | rfl
              · rw [hcyc_v] at e; exact False.elim (hv_c (j + a) (by omega) e.symm)
              · rw [hcyc_z] at e; exact False.elim (hz_c (j + a) (by omega) e.symm)
              · rw [hcyc_u] at e; exact False.elim (hu_c (j + a) (by omega) e.symm)
            · rw [hcyc_lt b hb'] at e
              have ha_cases : a = m + 1 ∨ a = m + 2 ∨ a = m + 3 := by omega
              rcases ha_cases with rfl | rfl | rfl
              · rw [hcyc_v] at e; exact False.elim (hv_c (j + b) (by omega) e)
              · rw [hcyc_z] at e; exact False.elim (hz_c (j + b) (by omega) e)
              · rw [hcyc_u] at e; exact False.elim (hu_c (j + b) (by omega) e)
            · have ha_cases : a = m + 1 ∨ a = m + 2 ∨ a = m + 3 := by omega
              have hb_cases : b = m + 1 ∨ b = m + 2 ∨ b = m + 3 := by omega
              rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
              · rfl
              · rw [hcyc_v, hcyc_z] at e; exact False.elim (hvz.ne e)
              · rw [hcyc_v, hcyc_u] at e; exact False.elim (huv e.symm)
              · rw [hcyc_z, hcyc_v] at e; exact False.elim (hvz.ne e.symm)
              · rfl
              · rw [hcyc_z, hcyc_u] at e; exact False.elim (huz.ne e.symm)
              · rw [hcyc_u, hcyc_v] at e; exact False.elim (huv e)
              · rw [hcyc_u, hcyc_z] at e; exact False.elim (huz.ne e)
              · rfl)
            (fun a ha => by
              by_cases ha' : a + 1 < m + 1
              · rw [hcyc_lt a (by omega), hcyc_lt (a + 1) ha']
                exact (cadj (j + a) (j + a + 1) (by omega) (by omega)).mpr (by omega)
              · have ha_eq : a = m ∨ a = m + 1 ∨ a = m + 2 := by omega
                rcases ha_eq with rfl | rfl | rfl
                · rw [hcyc_lt m (by omega), hcyc_v, show j + m = l by omega]
                  exact hvl.symm
                · rw [hcyc_v, hcyc_z]; exact hvz
                · rw [hcyc_z, hcyc_u]; exact huz.symm)
            (by
              rw [show m + 4 - 1 = m + 3 by omega, hcyc_u, hcyc_lt 0 (by omega), Nat.add_zero]
              exact huj))
          exact_mod_cast h
        omega
      have u_unique (u v : V) (hu_c : ∀ i < 10, u ≠ c i) (hv_c : ∀ i < 10, v ≠ c i)
          (huz : G.Adj u z) (hvz : G.Adj v z) (huv : u ≠ v)
          (p q : ℕ) (hp2 : 2 ≤ p) (hp7 : p ≤ 7) (hq2 : 2 ≤ q) (hq7 : q ≤ 7)
          (hup : G.Adj u (c p)) (hvq : G.Adj v (c q))
          (j : ℕ) (hj2 : 2 ≤ j) (hj8 : j ≤ 8) (huj : G.Adj u (c j)) : j = p := by
        by_contra hjp
        have arc_ge7 (a b : ℕ) (ha2 : 2 ≤ a) (hb8 : b ≤ 8) (hab : a < b)
            (hua : G.Adj u (c a)) (hub : G.Adj u (c b)) : a + 5 ≤ b ∧ b ≤ a + 5 := by
          let k1 := b - a
          let cyc1 (t : ℕ) : V := if t < k1 + 1 then c (a + t) else u
          have hc1_lt : ∀ t, t < k1 + 1 → cyc1 t = c (a + t) := fun t ht => if_pos ht
          have hc1_u : cyc1 (k1 + 1) = u := by dsimp [cyc1]; rw [if_neg (by omega)]
          have h1 := hg.trans (egirth_le_cyclic_order G (n := k1 + 2) (by omega) cyc1 (fun s t hs ht e => by
            by_cases hs' : s < k1 + 1 <;> by_cases ht' : t < k1 + 1
            · rw [hc1_lt s hs', hc1_lt t ht'] at e
              have := by_contra fun hst : a + s ≠ a + t => hc_ne (a + s) (a + t) (by omega) (by omega) hst e; omega
            · rw [hc1_lt s hs', show t = k1 + 1 by omega, hc1_u] at e; exact False.elim (hu_c _ (by omega) e.symm)
            · rw [hc1_lt t ht', show s = k1 + 1 by omega, hc1_u] at e; exact False.elim (hu_c _ (by omega) e)
            · omega) (fun s hs => by
            by_cases hs' : s + 1 < k1 + 1
            · rw [hc1_lt s (by omega), hc1_lt (s + 1) hs']
              exact (cadj (a + s) (a + s + 1) (by omega) (by omega)).mpr (by omega)
            · have hs_eq : s = k1 := by omega
              subst hs_eq
              rw [hc1_lt k1 (by omega), hc1_u, show a + k1 = b by omega]; exact hub.symm) (by
            rw [show k1 + 2 - 1 = k1 + 1 by omega, hc1_u, hc1_lt 0 (by omega), Nat.add_zero]; exact hua))
          have hk1_ge5 : a + 5 ≤ b := by have hk1' : 7 ≤ k1 + 2 := (by exact_mod_cast h1); omega
          let k2 := 10 + a - b
          let cyc2 (t : ℕ) : V := if t < k2 + 1 then c ((b + t) % 10) else u
          have hc2_lt : ∀ t, t < k2 + 1 → cyc2 t = c ((b + t) % 10) := fun t ht => if_pos ht
          have hc2_u : cyc2 (k2 + 1) = u := by dsimp [cyc2]; rw [if_neg (by omega)]
          have h2 := hg.trans (egirth_le_cyclic_order G (n := k2 + 2) (by omega) cyc2 (fun s t hs ht e => by
            by_cases hs' : s < k2 + 1 <;> by_cases ht' : t < k2 + 1
            · rw [hc2_lt s hs', hc2_lt t ht'] at e
              have := by_contra fun hst : (b + s) % 10 ≠ (b + t) % 10 =>
                hc_ne _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hst e
              omega
            · rw [hc2_lt s hs', show t = k2 + 1 by omega, hc2_u] at e
              exact False.elim (hu_c _ (Nat.mod_lt _ (by decide)) e.symm)
            · rw [hc2_lt t ht', show s = k2 + 1 by omega, hc2_u] at e
              exact False.elim (hu_c _ (Nat.mod_lt _ (by decide)) e)
            · omega) (fun s hs => by
            by_cases hs' : s + 1 < k2 + 1
            · rw [hc2_lt s (by omega), hc2_lt (s + 1) hs']
              rw [cadj _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]; omega
            · have hs_eq : s = k2 := by omega
              subst hs_eq
              rw [hc2_lt k2 (by omega), hc2_u, show (b + k2) % 10 = a by omega]; exact hua.symm) (by
            rw [show k2 + 2 - 1 = k2 + 1 by omega, hc2_u, hc2_lt 0 (by omega), Nat.add_zero,
              Nat.mod_eq_of_lt (by omega : b < 10)]
            exact hub))
          have hk2_ge5 : b ≤ a + 5 := by have hk2' : 7 ≤ k2 + 2 := (by exact_mod_cast h2); omega
          exact ⟨hk1_ge5, hk2_ge5⟩
        have hsep_vq_p : p + 3 ≤ q ∨ q + 3 ≤ p := by
          by_cases hpq : p ≤ q
          · exact Or.inl (hsep_u u v hu_c hv_c huz hvz huv p q hp2 (by omega) hpq hup hvq)
          · exact Or.inr (hsep_u v u hv_c hu_c hvz huz huv.symm q p hq2 (by omega) (by omega) hvq hup)
        have hsep_vq_j : j + 3 ≤ q ∨ q + 3 ≤ j := by
          by_cases hjq : j ≤ q
          · exact Or.inl (hsep_u u v hu_c hv_c huz hvz huv j q hj2 (by omega) hjq huj hvq)
          · exact Or.inr (hsep_u v u hv_c hu_c hvz huz huv.symm q j hq2 hj8 (by omega) hvq huj)
        rcases lt_or_gt_of_ne hjp with hlt | hgt
        · obtain ⟨_, _⟩ := arc_ge7 j p hj2 (by omega) hlt huj hup; omega
        · obtain ⟨_, _⟩ := arc_ge7 p j hp2 hj8 hgt hup huj; omega
      have hu1_only : ∀ i < 10, G.Adj u1 (c i) ↔ i = p1 := fun i hi => by
        constructor
        · intro ha
          by_cases hrng : 2 ≤ i ∧ i ≤ 8
          · exact u_unique u1 u2 hu1_c hu2_c hu1z hu2z hu12 p1 p2 hp1a hp1b hp2a hp2b ha1 ha2 i hrng.1 hrng.2 ha
          · have : i = 0 ∨ i = 1 ∨ i = 9 := by omega
            rcases this with rfl | rfl | rfl
            · exact False.elim (hu1_0 ha)
            · exact False.elim (hu1_1 ha)
            · exact False.elim (hu1_9 ha)
        · intro h; subst h; exact ha1
      have hu2_only : ∀ i < 10, G.Adj u2 (c i) ↔ i = p2 := fun i hi => by
        constructor
        · intro ha
          by_cases hrng : 2 ≤ i ∧ i ≤ 8
          · exact u_unique u2 u1 hu2_c hu1_c hu2z hu1z hu12.symm p2 p1 hp2a hp2b hp1a hp1b ha2 ha1 i hrng.1 hrng.2 ha
          · have : i = 0 ∨ i = 1 ∨ i = 9 := by omega
            rcases this with rfl | rfl | rfl
            · exact False.elim (hu2_0 ha)
            · exact False.elim (hu2_1 ha)
            · exact False.elim (hu2_9 ha)
        · intro h; subst h; exact ha2
      have hp12_gap : p1 + 3 ≤ p2 ∨ p2 + 3 ≤ p1 := by
        by_cases hle : p1 ≤ p2
        · exact Or.inl (hsep_u u1 u2 hu1_c hu2_c hu1z hu2z hu12 p1 p2 hp1a (by omega) hle ha1 ha2)
        · exact Or.inr (hsep_u u2 u1 hu2_c hu1_c hu2z hu1z hu12.symm p2 p1 hp2a (by omega) (by omega) ha2 ha1)
      by_cases hp1_small : p1 ≤ 4
      · exact c10_p12_of_depth4_attachment hp c y z u1 p1 (by omega) hc_ne cadj hy_c hz_c hu1_c
          hzy_ne.symm hu1y.symm hu1z.ne.symm hzy.symm hu1z.symm (fun h => hu1y_na h.symm) hy_na hz_na_c hu1_only
      · have hp2_small : p2 = 2 ∨ p2 = 3 ∨ p2 = 4 := by omega
        exact c10_p12_of_depth4_attachment hp c y z u2 p2 hp2_small hc_ne cadj hy_c hz_c hu2_c
          hzy_ne.symm hu2y.symm hu2z.ne.symm hzy.symm hu2z.symm (fun h => hu2y_na h.symm) hy_na hz_na_c hu2_only
    let S1 := (U.filter (G.Adj y1)).erase x
    let S2 := (U.filter (G.Adj y2)).erase x
    have hS1_ge2 : 2 ≤ S1.card := by
      have hx1 : x ∈ U.filter (G.Adj y1) := mem_filter.mpr ⟨hxU, hy1x⟩
      have hS1eq : S1.card + 1 = (U.filter (G.Adj y1)).card := card_erase_add_one hx1
      have hdy1 := degree y1 hy1U
      omega
    have hS2_ge2 : 2 ≤ S2.card := by
      have hx2 : x ∈ U.filter (G.Adj y2) := mem_filter.mpr ⟨hxU, hy2x⟩
      have hS2eq : S2.card + 1 = (U.filter (G.Adj y2)).card := card_erase_add_one hx2
      have hdy2 := degree y2 hy2U
      omega
    by_cases hfree1 : ∃ z ∈ S1, ∀ j, 3 ≤ j → j ≤ 7 → ¬ G.Adj z (c j)
    · obtain ⟨z, hzS, hnomid⟩ := hfree1
      exact subcase_z_free y1 hy1B hy1_na_c z (mem_filter.mp (mem_erase.mp hzS).2).1
        (mem_filter.mp (mem_erase.mp hzS).2).2.symm (mem_erase.mp hzS).1 hnomid
    · by_cases hfree2 : ∃ w ∈ S2, ∀ j, 3 ≤ j → j ≤ 7 → ¬ G.Adj w (c j)
      · obtain ⟨w, hwS, hnomid⟩ := hfree2
        exact subcase_z_free y2 hy2B hy2_na_c w (mem_filter.mp (mem_erase.mp hwS).2).1
          (mem_filter.mp (mem_erase.mp hwS).2).2.symm (mem_erase.mp hwS).1 hnomid
      · push Not at hfree1 hfree2
        obtain ⟨z1, hz1S, z2, hz2S, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < S1.card)
        obtain ⟨w1, hw1S, w2, hw2S, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
        have z_mid (y : V) (hyB : y ∈ B) (hy_na : ∀ i < 10, ¬ G.Adj y (c i))
            (hall : ∀ z ∈ (U.filter (G.Adj y)).erase x, ∃ j, 3 ≤ j ∧ j ≤ 7 ∧ G.Adj z (c j))
            (z : V) (hzS : z ∈ (U.filter (G.Adj y)).erase x) :
            G.Adj z y ∧ z ≠ x ∧ (∀ i < 10, z ≠ c i) ∧ z ≠ y ∧
            (∃ p, 3 ≤ p ∧ p ≤ 7 ∧ G.Adj z (c p)) ∧
            (∀ p, 3 ≤ p → p ≤ 7 → G.Adj z (c p) → ∀ i < 10, G.Adj z (c i) ↔ i = p) := by
          have hzy := (mem_filter.mp (mem_erase.mp hzS).2).2.symm
          have hzx := (mem_erase.mp hzS).1
          obtain ⟨hz_c, hzy_ne, _, hz0, hz1, hz2, hz8, hz9⟩ := depth3_basic y hyB hy_na z hzy hzx
          obtain ⟨p, hp3, hp7, hzp⟩ := hall z hzS
          have z_mid_lt : ∀ a b, 3 ≤ a → a ≤ 7 → 3 ≤ b → b ≤ 7 →
              G.Adj z (c a) → G.Adj z (c b) → a < b → False := by
            intro a b ha3 ha7 hb3 hb7 hza hzb hab
            let k := b - a
            let cyc (t : ℕ) : V := if t < k + 1 then c (a + t) else z
            have hc_lt : ∀ t, t < k + 1 → cyc t = c (a + t) := fun t ht => if_pos ht
            have hc_z : cyc (k + 1) = z := by dsimp [cyc]; rw [if_neg (by omega)]
            have hcyc := hg.trans (egirth_le_cyclic_order G (n := k + 2) (by omega) cyc (fun s t hs' ht' e => by
              by_cases hs'' : s < k + 1 <;> by_cases ht'' : t < k + 1
              · rw [hc_lt s hs'', hc_lt t ht''] at e
                have := by_contra fun hst : a + s ≠ a + t => hc_ne (a + s) (a + t) (by omega) (by omega) hst e; omega
              · rw [hc_lt s hs'', show t = k + 1 by omega, hc_z] at e; exact False.elim (hz_c _ (by omega) e.symm)
              · rw [hc_lt t ht'', show s = k + 1 by omega, hc_z] at e; exact False.elim (hz_c _ (by omega) e)
              · omega) (fun s hs' => by
              by_cases hs'' : s + 1 < k + 1
              · rw [hc_lt s (by omega), hc_lt (s + 1) hs'']
                exact (cadj (a + s) (a + s + 1) (by omega) (by omega)).mpr (by omega)
              · have hs_eq : s = k := by omega
                subst hs_eq
                rw [hc_lt k (by omega), hc_z, show a + k = b by omega]; exact hzb.symm) (by
              rw [show k + 2 - 1 = k + 1 by omega, hc_z, hc_lt 0 (by omega), Nat.add_zero]; exact hza))
            have hk_ge5 : 7 ≤ k + 2 := by exact_mod_cast hcyc
            omega
          refine ⟨hzy, hzx, hz_c, hzy_ne, ⟨p, hp3, hp7, hzp⟩, ?_⟩
          intro p' hp'3 hp'7 hzp' i hi
          constructor
          · intro ha
            by_cases hmid : 3 ≤ i ∧ i ≤ 7
            · rcases lt_trichotomy p' i with hlt | rfl | hgt
              · exact False.elim (z_mid_lt p' i hp'3 hp'7 hmid.1 hmid.2 hzp' ha hlt)
              · rfl
              · exact False.elim (z_mid_lt i p' hmid.1 hmid.2 hp'3 hp'7 ha hzp' hgt)
            · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 8 ∨ i = 9 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · exact False.elim (hz0 ha)
              · exact False.elim (hz1 ha)
              · exact False.elim (hz2 ha)
              · exact False.elim (hz8 ha)
              · exact False.elim (hz9 ha)
          · intro h; subst h; exact hzp'
        obtain ⟨hz1y1, hz1x, hz1_c, hz1y1_ne, ⟨pz1, hpz1a, hpz1b, haz1⟩, hz1_only⟩ :=
          z_mid y1 hy1B hy1_na_c hfree1 z1 hz1S
        obtain ⟨hz2y1, hz2x, hz2_c, hz2y1_ne, ⟨pz2, hpz2a, hpz2b, haz2⟩, hz2_only⟩ :=
          z_mid y1 hy1B hy1_na_c hfree1 z2 hz2S
        obtain ⟨hw1y2, hw1x, hw1_c, hw1y2_ne, ⟨pw1, hpw1a, hpw1b, haw1⟩, hw1_only⟩ :=
          z_mid y2 hy2B hy2_na_c hfree2 w1 hw1S
        obtain ⟨hw2y2, hw2x, hw2_c, hw2y2_ne, ⟨pw2, hpw2a, hpw2b, haw2⟩, hw2_only⟩ :=
          z_mid y2 hy2B hy2_na_c hfree2 w2 hw2S
        have same_y_sep (y : V) (hyB : y ∈ B) (z a : V) (hz_c : ∀ i < 10, z ≠ c i) (ha_c : ∀ i < 10, a ≠ c i)
            (hzy : G.Adj z y) (hay : G.Adj a y) (hza : z ≠ a)
            (j l : ℕ) (hj3 : 3 ≤ j) (hl7 : l ≤ 7) (hjl : j ≤ l) (hzj : G.Adj z (c j)) (hal : G.Adj a (c l)) :
            j + 3 ≤ l := by
          let k := l - j
          let cyc (t : ℕ) : V := if t < k + 1 then c (j + t) else if t = k + 1 then a else if t = k + 2 then y else z
          have hc_lt : ∀ t, t < k + 1 → cyc t = c (j + t) := fun t ht => if_pos ht
          have hc_a : cyc (k + 1) = a := by dsimp [cyc]; rw [if_neg (by omega), if_pos rfl]
          have hc_y : cyc (k + 2) = y := by dsimp [cyc]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hc_z : cyc (k + 3) = z := by dsimp [cyc]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hcyc := hg.trans (egirth_le_cyclic_order G (n := k + 4) (by omega) cyc (fun s t hs ht e => by
            by_cases hs' : s < k + 1 <;> by_cases ht' : t < k + 1
            · rw [hc_lt s hs', hc_lt t ht'] at e
              have := by_contra fun hst : j + s ≠ j + t => hc_ne (j + s) (j + t) (by omega) (by omega) hst e; omega
            · rw [hc_lt s hs'] at e
              have ht_cases : t = k + 1 ∨ t = k + 2 ∨ t = k + 3 := by omega
              rcases ht_cases with rfl | rfl | rfl
              · rw [hc_a] at e; exact False.elim (ha_c (j + s) (by omega) e.symm)
              · rw [hc_y] at e; exact False.elim ((y_basic y hyB).1 (j + s) (by omega) e.symm)
              · rw [hc_z] at e; exact False.elim (hz_c (j + s) (by omega) e.symm)
            · rw [hc_lt t ht'] at e
              have hs_cases : s = k + 1 ∨ s = k + 2 ∨ s = k + 3 := by omega
              rcases hs_cases with rfl | rfl | rfl
              · rw [hc_a] at e; exact False.elim (ha_c (j + t) (by omega) e)
              · rw [hc_y] at e; exact False.elim ((y_basic y hyB).1 (j + t) (by omega) e)
              · rw [hc_z] at e; exact False.elim (hz_c (j + t) (by omega) e)
            · have hs_cases : s = k + 1 ∨ s = k + 2 ∨ s = k + 3 := by omega
              have ht_cases : t = k + 1 ∨ t = k + 2 ∨ t = k + 3 := by omega
              rcases hs_cases with rfl | rfl | rfl <;> rcases ht_cases with rfl | rfl | rfl
              · rfl
              · rw [hc_a, hc_y] at e; exact False.elim (hay.ne e)
              · rw [hc_a, hc_z] at e; exact False.elim (hza e.symm)
              · rw [hc_y, hc_a] at e; exact False.elim (hay.ne e.symm)
              · rfl
              · rw [hc_y, hc_z] at e; exact False.elim (hzy.ne e.symm)
              · rw [hc_z, hc_a] at e; exact False.elim (hza e)
              · rw [hc_z, hc_y] at e; exact False.elim (hzy.ne e)
              · rfl)
            (fun s hs => by
              by_cases hs' : s + 1 < k + 1
              · rw [hc_lt s (by omega), hc_lt (s + 1) hs']
                exact (cadj (j + s) (j + s + 1) (by omega) (by omega)).mpr (by omega)
              · have hs_eq : s = k ∨ s = k + 1 ∨ s = k + 2 := by omega
                rcases hs_eq with rfl | rfl | rfl
                · rw [hc_lt k (by omega), hc_a, show j + k = l by omega]; exact hal.symm
                · rw [hc_a, hc_y]; exact hay
                · rw [hc_y, hc_z]; exact hzy.symm)
            (by
              rw [show k + 4 - 1 = k + 3 by omega, hc_z, hc_lt 0 (by omega), Nat.add_zero]; exact hzj))
          have hk_ge3 : 7 ≤ k + 4 := by exact_mod_cast hcyc
          omega
        have hz_gap : pz1 + 3 ≤ pz2 ∨ pz2 + 3 ≤ pz1 := by
          by_cases hle : pz1 ≤ pz2
          · exact Or.inl (same_y_sep y1 hy1B z1 z2 hz1_c hz2_c hz1y1 hz2y1 hz12 pz1 pz2 hpz1a hpz2b hle haz1 haz2)
          · exact Or.inr (same_y_sep y1 hy1B z2 z1 hz2_c hz1_c hz2y1 hz1y1 hz12.symm pz2 pz1 hpz2a hpz1b (by omega) haz2 haz1)
        have hw_gap : pw1 + 3 ≤ pw2 ∨ pw2 + 3 ≤ pw1 := by
          by_cases hle : pw1 ≤ pw2
          · exact Or.inl (same_y_sep y2 hy2B w1 w2 hw1_c hw2_c hw1y2 hw2y2 hw12 pw1 pw2 hpw1a hpw2b hle haw1 haw2)
          · exact Or.inr (same_y_sep y2 hy2B w2 w1 hw2_c hw1_c hw2y2 hw1y2 hw12.symm pw2 pw1 hpw2a hpw1b (by omega) haw2 haw1)
        have hzw_ne (z w : V) (hzy1 : G.Adj z y1) (hwy2 : G.Adj w y2)
            (hzy1_ne : z ≠ y1) (hwy2_ne : w ≠ y2) (hzx : z ≠ x) (hwx : w ≠ x) :
            z ≠ w ∧ z ≠ y2 ∧ w ≠ y1 ∧ ¬ G.Adj z w ∧ ¬ G.Adj z y2 ∧ ¬ G.Adj w y1 := by
          have hzy2_ne' : z ≠ y2 := fun eq => hno3 x y1 y2 hy1x.symm (eq ▸ hzy1.symm) hy2x
          have hwy1_ne' : w ≠ y1 := fun eq => hno3 x y1 y2 hy1x.symm (eq ▸ hwy2) hy2x
          have hzw_ne' : z ≠ w := fun eq =>
            hno4 z y1 x y2 hzy1_ne hzx hzy2_ne' hy1x_ne hy12 hy2x_ne.symm hzy1 hy1x hy2x.symm (eq ▸ hwy2).symm
          have hzy2_na : ¬ G.Adj z y2 := fun h =>
            hno4 z y1 x y2 hzy1_ne hzx hzy2_ne' hy1x_ne hy12 hy2x_ne.symm hzy1 hy1x hy2x.symm h.symm
          have hwy1_na : ¬ G.Adj w y1 := fun h =>
            hno4 w y2 x y1 hwy2_ne hwx hwy1_ne' hy2x_ne hy12.symm hy1x_ne.symm hwy2 hy2x hy1x.symm h.symm
          have hzw_na : ¬ G.Adj z w := fun h =>
            no_c5_of_seven hg hzy1_ne hzx hzy2_ne' hzw_ne' hy1x_ne hy12 hwy1_ne'.symm
              hy2x_ne.symm hwx.symm hwy2_ne.symm hzy1 hy1x hy2x.symm hwy2.symm h.symm
          exact ⟨hzw_ne', hzy2_ne', hwy1_ne', hzw_na, hzy2_na, hwy1_na⟩
        have hzw_disj (z w : V) (hz_c : ∀ i < 10, z ≠ c i) (hw_c : ∀ i < 10, w ≠ c i)
            (hzy1 : G.Adj z y1) (hwy2 : G.Adj w y2) (hzy1_ne : z ≠ y1) (hwy2_ne : w ≠ y2)
            (hzx : z ≠ x) (hwx : w ≠ x) (j : ℕ) (hj10 : j < 10)
            (hzj : G.Adj z (c j)) (hwj : G.Adj w (c j)) : False := by
          obtain ⟨hzw, hzy2, hwy1, _⟩ := hzw_ne z w hzy1 hwy2 hzy1_ne hwy2_ne hzx hwx
          exact no_c6_of_seven hg hzy1_ne hzx hzy2 hzw (hz_c j hj10)
            hy1x_ne hy12 hwy1.symm (hy1_c j hj10) hy2x_ne.symm hwx.symm (hxfr j hj10)
            hwy2_ne.symm (hy2_c j hj10) (hw_c j hj10) hzy1 hy1x hy2x.symm hwy2.symm hwj hzj.symm
        have hpz1w1 : pz1 ≠ pw1 := fun eq => hzw_disj z1 w1 hz1_c hw1_c hz1y1 hw1y2 hz1y1_ne hw1y2_ne hz1x hw1x pz1 (by omega) haz1 (eq ▸ haw1)
        have hpz1w2 : pz1 ≠ pw2 := fun eq => hzw_disj z1 w2 hz1_c hw2_c hz1y1 hw2y2 hz1y1_ne hw2y2_ne hz1x hw2x pz1 (by omega) haz1 (eq ▸ haw2)
        have hpz2w1 : pz2 ≠ pw1 := fun eq => hzw_disj z2 w1 hz2_c hw1_c hz2y1 hw1y2 hz2y1_ne hw1y2_ne hz2x hw1x pz2 (by omega) haz2 (eq ▸ haw1)
        have hpz2w2 : pz2 ≠ pw2 := fun eq => hzw_disj z2 w2 hz2_c hw2_c hz2y1 hw2y2 hz2y1_ne hw2y2_ne hz2x hw2x pz2 (by omega) haz2 (eq ▸ haw2)
        have hz12_na : ¬ G.Adj z1 z2 := fun h => hno3 y1 z1 z2 hz1y1.symm h hz2y1
        have hw12_na : ¬ G.Adj w1 w2 := fun h => hno3 y2 w1 w2 hw1y2.symm h hw2y2
        have hp_cases := four_gap_cases pz1 pz2 pw1 pw2 ⟨hpz1a, hpz1b⟩ ⟨hpz2a, hpz2b⟩
          ⟨hpw1a, hpw1b⟩ ⟨hpw2a, hpw2b⟩ hz_gap hw_gap hpz1w1 hpz1w2 hpz2w1 hpz2w2
        -- Package the symmetry between `(y1, z1, z2, w1)` and `(y2, w1, w2, z1)` into one helper!
        have run_12 (za zb wa : V) (hza_c : ∀ i < 10, za ≠ c i) (hzb_c : ∀ i < 10, zb ≠ c i)
            (hwa_c : ∀ i < 10, wa ≠ c i) (hzab : za ≠ zb)
            (hzay : G.Adj za y1) (hzby : G.Adj zb y1) (hway : G.Adj wa y2)
            (hzax : za ≠ x) (hzbx : zb ≠ x) (hwax : wa ≠ x)
            (hzab_na : ¬ G.Adj za zb)
            (hza3 : G.Adj za (c 3)) (hzb6 : G.Adj zb (c 6)) (hwa4 : G.Adj wa (c 4))
            (hza_only : ∀ p, 3 ≤ p → p ≤ 7 → G.Adj za (c p) → ∀ i < 10, G.Adj za (c i) ↔ i = p)
            (hzb_only : ∀ p, 3 ≤ p → p ≤ 7 → G.Adj zb (c p) → ∀ i < 10, G.Adj zb (c i) ↔ i = p)
            (hwa_only : ∀ p, 3 ≤ p → p ≤ 7 → G.Adj wa (c p) → ∀ i < 10, G.Adj wa (c i) ↔ i = p) : False := by
          obtain ⟨hzaw, hzay2, hway1, hzaw_na, hzay2_na, hway1_na⟩ := hzw_ne za wa hzay hway hzay.ne hway.ne hzax hwax
          obtain ⟨hzbw, hzby2, _, hzbw_na, hzby2_na, _⟩ := hzw_ne zb wa hzby hway hzby.ne hway.ne hzbx hwax
          exact c10_p13_of_36_47 hp c y1 y2 za zb wa hc_ne cadj hza_c hzb_c hwa_c hy1_c hy2_c
            hy12 hzay.ne.symm hzby.ne.symm hway1.symm hzay2.symm hzby2.symm hway.ne.symm hzab hzaw hzbw
            hzay.symm hzby.symm hway.symm hza3 hzb6 hwa4 hy1_na_c hy2_na_c
            (fun i hi hne => (hza_only 3 (by omega) (by omega) hza3 i hi).not.mpr hne)
            (fun i hi hne => (hzb_only 6 (by omega) (by omega) hzb6 i hi).not.mpr hne)
            (fun i hi hne => (hwa_only 4 (by omega) (by omega) hwa4 i hi).not.mpr hne)
            hzab_na hy1_y2_na (fun h => hway1_na h.symm) (fun h => hzay2_na h.symm) (fun h => hzby2_na h.symm) hzaw_na hzbw_na
        have run_21 (wa wb za : V) (hwa_c : ∀ i < 10, wa ≠ c i) (hwb_c : ∀ i < 10, wb ≠ c i)
            (hza_c : ∀ i < 10, za ≠ c i) (hwab : wa ≠ wb)
            (hway : G.Adj wa y2) (hwby : G.Adj wb y2) (hzay : G.Adj za y1)
            (hwax : wa ≠ x) (hwbx : wb ≠ x) (hzax : za ≠ x)
            (hwab_na : ¬ G.Adj wa wb)
            (hwa3 : G.Adj wa (c 3)) (hwb6 : G.Adj wb (c 6)) (hza4 : G.Adj za (c 4))
            (hwa_only : ∀ p, 3 ≤ p → p ≤ 7 → G.Adj wa (c p) → ∀ i < 10, G.Adj wa (c i) ↔ i = p)
            (hwb_only : ∀ p, 3 ≤ p → p ≤ 7 → G.Adj wb (c p) → ∀ i < 10, G.Adj wb (c i) ↔ i = p)
            (hza_only : ∀ p, 3 ≤ p → p ≤ 7 → G.Adj za (c p) → ∀ i < 10, G.Adj za (c i) ↔ i = p) : False := by
          obtain ⟨hzaw, hzay2, hway1, hzaw_na, hzay2_na, hway1_na⟩ := hzw_ne za wa hzay hway hzay.ne hway.ne hzax hwax
          obtain ⟨hzbw, _, hwby1, hzbw_na, _, hwby1_na⟩ := hzw_ne za wb hzay hwby hzay.ne hwby.ne hzax hwbx
          exact c10_p13_of_36_47 hp c y2 y1 wa wb za hc_ne cadj hwa_c hwb_c hza_c hy2_c hy1_c
            hy12.symm hway.ne.symm hwby.ne.symm hzay2.symm hway1.symm hwby1.symm hzay.ne.symm hwab hzaw.symm hzbw.symm
            hway.symm hwby.symm hzay.symm hwa3 hwb6 hza4 hy2_na_c hy1_na_c
            (fun i hi hne => (hwa_only 3 (by omega) (by omega) hwa3 i hi).not.mpr hne)
            (fun i hi hne => (hwb_only 6 (by omega) (by omega) hwb6 i hi).not.mpr hne)
            (fun i hi hne => (hza_only 4 (by omega) (by omega) hza4 i hi).not.mpr hne)
            hwab_na (fun h => hy1_y2_na h.symm) (fun h => hzay2_na h.symm)
            (fun h => hway1_na h.symm) (fun h => hwby1_na h.symm)
            (fun h => hzaw_na h.symm) (fun h => hzbw_na h.symm)
        rcases hp_cases with ⟨hz36, hw47⟩ | ⟨hw36, hz47⟩
        · rcases hz36 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw47 with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact run_12 z1 z2 w1 hz1_c hz2_c hw1_c hz12 hz1y1 hz2y1 hw1y2 hz1x hz2x hw1x hz12_na haz1 haz2 haw1 hz1_only hz2_only hw1_only
          · exact run_12 z1 z2 w2 hz1_c hz2_c hw2_c hz12 hz1y1 hz2y1 hw2y2 hz1x hz2x hw2x hz12_na haz1 haz2 haw2 hz1_only hz2_only hw2_only
          · exact run_12 z2 z1 w1 hz2_c hz1_c hw1_c hz12.symm hz2y1 hz1y1 hw1y2 hz2x hz1x hw1x (fun h => hz12_na h.symm) haz2 haz1 haw1 hz2_only hz1_only hw1_only
          · exact run_12 z2 z1 w2 hz2_c hz1_c hw2_c hz12.symm hz2y1 hz1y1 hw2y2 hz2x hz1x hw2x (fun h => hz12_na h.symm) haz2 haz1 haw2 hz2_only hz1_only hw2_only
        · rcases hw36 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz47 with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact run_21 w1 w2 z1 hw1_c hw2_c hz1_c hw12 hw1y2 hw2y2 hz1y1 hw1x hw2x hz1x hw12_na haw1 haw2 haz1 hw1_only hw2_only hz1_only
          · exact run_21 w1 w2 z2 hw1_c hw2_c hz2_c hw12 hw1y2 hw2y2 hz2y1 hw1x hw2x hz2x hw12_na haw1 haw2 haz2 hw1_only hw2_only hz2_only
          · exact run_21 w2 w1 z1 hw2_c hw1_c hz1_c hw12.symm hw2y2 hw1y2 hz1y1 hw2x hw1x hz1x (fun h => hw12_na h.symm) haw2 haw1 haz1 hw2_only hw1_only hz1_only
          · exact run_21 w2 w1 z2 hw2_c hw1_c hz2_c hw12.symm hw2y2 hw1y2 hz2y1 hw2x hw1x hz2x (fun h => hw12_na h.symm) haw2 haw1 haz2 hw2_only hw1_only hz2_only

end C10Obstruction

section Main

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

/-- Any finite graph of girth ≥ 7 and `G.path ≤ 11` has `2 * |E| ≤ 5 * |V|`. -/
theorem girth_seven_p11_degree_bound [Fintype V] [Nontrivial V]
    (h7 : 7 ≤ G.egirth) (hp : G.path ≤ 11) :
    2 * Nat.card G.edgeSet ≤ 5 * Fintype.card V := by
  classical
  by_contra! hdense
  obtain ⟨U, hU, hexcess, hminimal, hdegree⟩ := exists_minimal_core G 5 hdense
  have degree : ∀ v ∈ U, 3 ≤ (U.filter (G.Adj v)).card := fun v hv => by
    have := hdegree v hv; omega
  have seed := grow_to_bound U 3 3 (by decide) (by decide) (by simpa using h7) hU degree
  rw [show 3 * (3 - 1) + 3 = 9 from rfl] at seed
  obtain ⟨m, hmLower, hmUpper, ⟨f0, f0m, f0i, f0a⟩, maximal⟩ := longest_in_core U 9 seed
  have hm_ge10 : 10 ≤ m := by
    have := strict_min_degree U 3 3 (by decide) (by decide) (by simpa using h7) hU degree
    by_contra! hm9
    have hm_eq9 : m = 9 := by omega
    rw [hm_eq9] at f0m f0i f0a maximal
    have extreme (t : ℕ → V) (tm : ∀ i < 9, t i ∈ U)
        (ti : ∀ i j, i < 9 → j < 9 → t i = t j → i = j)
        (ta : ∀ i j, i < 9 → j < 9 → (G.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i)) :
        (∃ x ∈ U, (∀ i < 9, x ≠ t i) ∧ G.Adj x (t 0) ∧ G.Adj x (t (3 + 2))) ∧
        (∃ x ∈ U, (∀ i < 9, x ≠ t i) ∧ ∀ i < 9, G.Adj x (t i) ↔ i = 0 ∨ i + 1 = 9) := by
      rcases endpoint_options U 3 9 3 (by decide) (by decide) (by decide)
          (by simpa using h7) t tm ti ta (degree _ (tm 0 (by omega))) with free | sat
      · obtain ⟨x, hx, h0, fr, cl⟩ := free
        obtain ⟨q, qm, qi, qa⟩ := extend_order tm ti ta hx h0 fr cl
        have := maximal 10 q qm qi qa
        omega
      · exact sat.2 (by omega)
    obtain ⟨x, hx, fr, ends⟩ := (extreme f0 f0m f0i f0a).2
    obtain ⟨c, cm, ci, ca⟩ := close_path_to_cycle G U 9 (by decide) f0 x f0m f0i f0a hx fr ends
    obtain ⟨q, qi, qs, qc⟩ := rotated_cycle_six_at G U 10 5 (by omega)
      (by omega) c cm ci ca (fun _ _ _ h1 h2 h3 =>
        no_triangle_of_six_le_egirth ((by decide : (6 : ℕ∞) ≤ 7).trans h7) h1 h2 h3)
      (fun t tm ti ta => (extreme t (by simpa using tm) (by simpa using ti) (by simpa using ta)).1)
    have h6 := egirth_le_cyclic_order G (n := 6) (by decide) q qi qs qc
    have imp := h7.trans h6
    norm_num at imp
  obtain ⟨n, hnLower, hnUpper, c, cmem, cinj, cadj⟩ :=
    long_induced_cycle_seven_ge U m 3 (by decide) (by omega) h7 f0 f0m f0i f0a (degree _ (f0m 0 (by omega))) maximal
  have hn8 : 8 ≤ n := by omega
  have noadj := minimal_odd_excess_no_adjacent_lows G 3 (by decide) U hexcess hminimal
  have maximal11 : ∀ (s : ℕ) (g : ℕ → V), (∀ i < s, g i ∈ U) →
      (∀ i j, i < s → j < s → g i = g j → i = j) →
      (∀ i j, i < s → j < s → (G.Adj (g i) (g j) ↔ i + 1 = j ∨ j + 1 = i)) → s ≤ 11 :=
    fun s g gm gi ga => (maximal s g gm gi ga).trans (by omega)
  have allLow (hnm : n = m + 1) (i : ℕ) (hi : i < n) :
      (U.filter (G.Adj (c i))).card = 3 := by
    obtain ⟨f, fmem, finj, fadj, hstart, _⟩ :=
      rotate_delete_predecessor G U n (by omega) c cmem cinj cadj i hi
    have he : n - 1 = m := by omega
    rw [he] at fmem finj fadj
    have hl := girth7_max_start_low_tight U m 3 (by decide) (by omega) (by omega) h7 degree maximal f fmem finj fadj
    rwa [hstart] at hl
  by_cases hn10 : n = 10
  · rw [hn10] at cmem cinj cadj
    have hc01 : G.Adj (c 0) (c 1) := (cadj 0 1 (by omega) (by omega)).mpr (by omega)
    have h0 := girth7_c10_vertex_degree_three U h7 hp degree noadj maximal11 c cmem cinj cadj
    let c1 (t : ℕ) : V := c ((1 + t) % 10)
    have hc1_mem : ∀ t < 10, c1 t ∈ U := fun t _ => cmem _ (Nat.mod_lt _ (by decide))
    have hc1_inj : ∀ a b, a < 10 → b < 10 → c1 a = c1 b → a = b := fun a b ha hb e => by
      have := cinj _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) e; omega
    have hc1_adj : ∀ a b, a < 10 → b < 10 →
        (G.Adj (c1 a) (c1 b) ↔ a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = 10) ∨ (b = 0 ∧ a + 1 = 10)) := by
      intro a b ha hb
      change G.Adj (c ((1 + a) % 10)) (c ((1 + b) % 10)) ↔ _
      rw [cadj _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]; omega
    have h1 := girth7_c10_vertex_degree_three U h7 hp degree noadj maximal11 c1 hc1_mem hc1_inj hc1_adj
    change (U.filter (G.Adj (c 1))).card = 3 at h1
    exact noadj (c 0) (cmem 0 (by omega)) (c 1) (cmem 1 (by omega)) hc01 h0 h1
  · by_cases hnm : n = m + 1
    · have hc01 : G.Adj (c 0) (c 1) := (cadj 0 1 (by omega) (by omega)).mpr (by omega)
      exact noadj (c 0) (cmem 0 (by omega)) (c 1) (cmem 1 (by omega)) hc01
        (allLow hnm 0 (by omega)) (allLow hnm 1 (by omega))
    · have hnEq : n = m := by omega
      apply no_high_to_low_cycle G U n hn8 c cmem cinj cadj
        (fun v => (U.filter (G.Adj v)).card = 3)
      · intro x y hx hy hxy hdx hdy
        exact noadj x hx y hy hxy hdx hdy
      · intro f fmem finj fadj high
        rw [hnEq] at fmem finj fadj ⊢
        exact girth7_near_max_tail_low_tight U m 3 (by decide) (by omega) (by omega) h7 degree maximal f fmem finj fadj high

/-- Complete closure of `r = 5` and `r = 6` at girth ≥ 7: any surviving counterexample of
girth ≥ 7 must satisfy **`7 ≤ G.radius.toNat`** and **`14 ≤ G.path`**. -/
theorem girth_seven_radius_ge_seven [Fintype V] [Nontrivial V]
    (pathLower : 2 * G.radius.toNat - 1 ≤ G.path)
    (gap : G.radius.toNat + 4 ≤ G.path)
    (dense : (G.path - G.radius.toNat) * Fintype.card V < 2 * Nat.card G.edgeSet)
    (h7 : 7 ≤ G.egirth) : 7 ≤ G.radius.toNat ∧ 14 ≤ G.path := by
  classical
  have hstrict := girth_seven_density_bound_strict G.radius.toNat gap dense h7
  have hr7 : 7 ≤ G.radius.toNat := by
    by_contra! hr6
    have hr_cases : G.radius.toNat ≤ 5 ∨ G.radius.toNat = 6 := by omega
    rcases hr_cases with hr5 | hr6'
    · omega
    · rw [hr6'] at pathLower gap dense hstrict
      have hp11 : G.path = 11 := by omega
      have hb := girth_seven_p11_degree_bound h7 (by omega)
      rw [hp11] at dense
      have hdense5 : 5 * Fintype.card V < 2 * Nat.card G.edgeSet := by simpa using dense
      omega
  have hp14 : 14 ≤ G.path := by
    by_contra! hp13
    have hr_eq : G.radius.toNat = 7 := by omega
    have hp_eq : G.path = 13 := by omega
    rw [hr_eq, hp_eq] at hstrict
    omega
  exact ⟨hr7, hp14⟩

end Main

end Neon.W133R3Girth7R6



end Graph133RadiusThreeH3R1H2R1Support

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.radius.toNat + 4 ≤ G.path →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    ¬ (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i))) →
    G.egirth < 6 →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α), G.Connected →
    ¬ (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    5 ≤ G.radius.toNat → 2 * G.radius.toNat - 1 ≤ G.path →
    G.radius.toNat + 4 ≤ G.path →
    (∃ v, G.path < G.radius.toNat + G.indepNeighborsCard v) →
    (G.path - G.radius.toNat) * Fintype.card α < 2 * Nat.card G.edgeSet →
    ¬ (G.path ≤ 8 ∧ ∃ c : Fin 9 → α, Function.Injective c ∧
      (∀ i j : Fin 9, G.Adj (c i) (c j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val + 1 = 9) ∨ (j.val = 0 ∧ i.val + 1 = 9)) ∧
      (∀ v : α, (∀ i, v ≠ c i) → ∃ i, G.Adj v (c i))) →
    6 ≤ G.egirth → G.egirth < 8 →
    (7 ≤ G.egirth → 7 ≤ G.radius.toNat ∧ 14 ≤ G.path ∧ 3*((G.path-G.radius.toNat)/2)+5 ≤ G.path) →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro low high α instF instD instN G connected square radius pathLower gap witness dense excluded
  by_cases six : 6 ≤ G.egirth
  · have r4 : 4 ≤ G.radius.toNat := by
      by_contra! small
      have eq : G.radius.toNat = 3 := by omega
      rw [eq] at gap dense
      exact (Nat.not_lt_of_ge (Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth.girth_six_degree_bound (by omega) six)) dense
    have r5 : 5 ≤ G.radius.toNat := by
      by_contra! small
      have eq : G.radius.toNat = 4 := by omega
      rw [eq] at gap dense
      exact (Nat.not_lt_of_ge (Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth.girth_six_four_degree_bound (by omega) six)) dense
    have short : G.egirth < 8 := by
      by_contra! eight
      obtain ⟨U,ne,_,_,degrees⟩ := Graph133RadiusThreeH3R1H2R1Support.Graph133.RadiusThreeDensity.exists_minimal_core G
        (G.path-G.radius.toNat) dense
      have bound := Graph133RadiusThreeH3R1H2R1Support.Graph133.Girth.strict_min_degree U 4 ((G.path-G.radius.toNat)/2+1)
        (by decide) (by omega) (by simpa using eight) ne degrees
      omega
    apply high G connected square r5 pathLower gap witness dense excluded six short
    intro seven
    obtain ⟨r7,p14⟩ := Graph133RadiusThreeH3R1H2R1Support.Neon.W133R3Girth7R6.girth_seven_radius_ge_seven pathLower gap dense seven
    exact ⟨r7,p14,Graph133RadiusThreeH3R1H2R1Support.Neon.W133R3Girth6And7Tight.girth_seven_density_bound_strict G.radius.toNat gap dense seven⟩
  · exact low G connected square radius pathLower gap witness dense excluded (lt_of_not_ge six)

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1_H3_R1_H2_R1
