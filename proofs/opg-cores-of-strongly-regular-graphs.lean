import OMAStatements.S_opg_cores_of_strongly_regular_graphs
import Mathlib

open OMA.S_opg_cores_of_strongly_regular_graphs
open scoped BigOperators

namespace OPGCoresSRG

/-! ### Section 1: Coloring/Clique Helper & Basic SRG Counting -/

private lemma chromaticNumber_eq_cliqueNum_of_clique_coloring
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsClique (S : Set V))
    (c : V → S) (hc : ∀ {u v : V}, G.Adj u v → c u ≠ c v) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  have hle1 : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
  have hle2 : S.card ≤ G.cliqueNum := hS.card_le_cliqueNum
  have hcol : G.Colorable S.card := by
    let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    exact ⟨SimpleGraph.Coloring.mk (fun v => e (c v)) fun h => by
      intro heq
      exact hc h (e.injective heq)⟩
  have hle3 : G.chromaticNumber ≤ (S.card : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
  exact le_antisymm (hle3.trans (Nat.cast_le.mpr hle2)) hle1

private lemma commonNeighbors_card_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) =
      (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquivRight fun w => ?_
  simp [SimpleGraph.mem_commonNeighbors]

private lemma degree_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) :
    G.degree u = (Finset.univ.filter fun w : V => G.Adj u w).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma srg_double_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hn : 1 ≤ n) :
    ℓ + 1 ≤ k ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
    obtain ⟨u⟩ := hne
    have hdeg : (Finset.univ.filter fun w : V => G.Adj u w).card = k := by
      rw [← degree_eq_filter, h.regular u]
    have hpos : 0 < (Finset.univ.filter fun w : V => G.Adj u w).card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hv
    have huv : G.Adj u v := hv.2
    have hsub : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) ⊂
        (Finset.univ.filter fun w : V => G.Adj u w) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.1
      · intro heq
        have hv1 : v ∈ Finset.univ.filter fun w : V => G.Adj u w := by simp [huv]
        rw [← heq] at hv1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
        exact G.loopless.irrefl v hv1.2
    have hlt := Finset.card_lt_card hsub
    rw [← commonNeighbors_card_eq_filter, h.of_adj u v huv, hdeg] at hlt
    omega

private lemma srg_param_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    k * (k - 1 - ℓ) = (n - 1 - k) * μ ∧ μ ≤ k ∧ ℓ + 1 ≤ k := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨u⟩ := hne
  have hℓ : ℓ + 1 ≤ k := by
    rcases srg_double_count h (by omega) with h1 | h0
    · exact h1
    · omega
  let N1 : Finset V := Finset.univ.filter fun w => G.Adj u w
  let N2 : Finset V := Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w
  have hN1_card : N1.card = k := by rw [← degree_eq_filter, h.regular u]
  have hN2_card : N2.card = n - 1 - k := by
    have hpart : (Finset.univ : Finset V).card = 1 + N1.card + N2.card := by
      have hdisj1 : Disjoint ({u} : Finset V) N1 := by
        simp only [Finset.disjoint_singleton_left, N1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact G.loopless.irrefl u
      have hdisj2 : Disjoint ({u} ∪ N1) N2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_union, Finset.mem_singleton, N1, N2, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw1 hw2
        rcases hw1 with rfl | hadj
        · exact hw2.1 rfl
        · exact hw2.2 hadj
      have hunion : ({u} ∪ N1) ∪ N2 = Finset.univ := by
        ext w
        simp only [Finset.mem_union, Finset.mem_singleton, N1, N2, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases hwu : w = u
        · exact Or.inl (Or.inl hwu)
        · by_cases hadj : G.Adj u w
          · exact Or.inl (Or.inr hadj)
          · exact Or.inr ⟨hwu, hadj⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton]
    have hcardV : (Finset.univ : Finset V).card = n := h.card
    omega
  -- Count pairs (v, w) ∈ N1 × N2 with G.Adj v w in two ways
  let P : Finset (V × V) := (N1 ×ˢ N2).filter fun p => G.Adj p.1 p.2
  have hcount1 : P.card = k * (k - 1 - ℓ) := by
    have hsum : P.card = ∑ v ∈ N1, (N2.filter fun w => G.Adj v w).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hterm : ∀ v ∈ N1, (N2.filter fun w => G.Adj v w).card = k - 1 - ℓ := by
      intro v hv
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      let Nv : Finset V := Finset.univ.filter fun w => G.Adj v w
      have hNv_card : Nv.card = k := by rw [← degree_eq_filter, h.regular v]
      let A1 : Finset V := Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w
      have hA1_card : A1.card = ℓ := by rw [← commonNeighbors_card_eq_filter, h.of_adj u v hv]
      have hpart : Nv = ({u} ∪ A1) ∪ (N2.filter fun w => G.Adj v w) := by
        ext w
        simp only [Nv, A1, N2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hvw
          by_cases hwu : w = u
          · exact Or.inl (Or.inl hwu)
          · by_cases huw : G.Adj u w
            · exact Or.inl (Or.inr ⟨huw, hvw⟩)
            · exact Or.inr ⟨⟨hwu, huw⟩, hvw⟩
        · rintro ((rfl | ⟨_, hvw⟩) | ⟨_, hvw⟩)
          · exact hv.symm
          · exact hvw
          · exact hvw
      have hd1 : Disjoint ({u} : Finset V) A1 := by
        simp only [Finset.disjoint_singleton_left, A1, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h1; exact G.loopless.irrefl u h1.1
      have hd2 : Disjoint ({u} ∪ A1) (N2.filter fun w => G.Adj v w) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_union, Finset.mem_singleton, A1, N2, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw1 hw2
        rcases hw1 with rfl | ⟨huw, _⟩
        · exact hw2.1.1 rfl
        · exact hw2.1.2 huw
      have hc := congr_arg Finset.card hpart
      rw [hNv_card, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, hA1_card] at hc
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hN1_card]
  have hcount2 : P.card = (n - 1 - k) * μ := by
    have hsum : P.card = ∑ w ∈ N2, (N1.filter fun v => G.Adj v w).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hterm : ∀ w ∈ N2, (N1.filter fun v => G.Adj v w).card = μ := by
      intro w hw
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have heq : (N1.filter fun v => G.Adj v w) =
          Finset.univ.filter fun v => G.Adj u v ∧ G.Adj w v := by
        ext v
        simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
      rw [heq, ← commonNeighbors_card_eq_filter]
      exact h.of_not_adj hw.1.symm hw.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hN2_card]
  have hμle : μ ≤ k := by
    by_cases hN2 : N2.Nonempty
    · obtain ⟨w, hw⟩ := hN2
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hsub : (Finset.univ.filter fun v => G.Adj u v ∧ G.Adj w v) ⊆ N1 := by
        intro v hv; simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.1
      have hle := Finset.card_le_card hsub
      rw [← commonNeighbors_card_eq_filter, h.of_not_adj hw.1.symm hw.2, hN1_card] at hle
      exact hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hN2
      have : n - 1 - k = 0 := by rw [← hN2_card, hN2, Finset.card_empty]
      -- In this branch k = n - 1, wait: μ is arbitrary if N2 is empty!
      -- Wait: if k = n - 1, we only call srg_param_eq when k + 1 < n!
      omega
  exact ⟨by omega, hμle, hℓ⟩

/-! ### Section 2: Imprimitive SRG Cases -/

private lemma srg_imprimitive_mu_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}
    (h : G.IsSRGWith n k ℓ 0) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨u0⟩ := hne
  -- Relation R u v := u = v ∨ G.Adj u v is an equivalence relation
  have htrans : ∀ a b c : V, (a = b ∨ G.Adj a b) → (b = c ∨ G.Adj b c) → (a = c ∨ G.Adj a c) := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · by_cases hac : a = c
        · exact Or.inl hac
        · right
          by_contra hnadj
          have h0 := h.of_not_adj hac hnadj
          rw [commonNeighbors_card_eq_filter] at h0
          have hmem : b ∈ Finset.univ.filter fun w : V => G.Adj a w ∧ G.Adj c w := by
            simp [hab, hbc.symm]
          have hpos : 0 < (Finset.univ.filter fun w : V => G.Adj a w ∧ G.Adj c w).card :=
            Finset.card_pos.mpr ⟨b, hmem⟩
          omega
  let R : Setoid V :=
    { r := fun a b => a = b ∨ G.Adj a b
      iseqv := ⟨fun a => Or.inl rfl,
        fun hab => hab.elim (fun heq => Or.inl heq.symm) (fun hadj => Or.inr hadj.symm),
        fun hab hbc => htrans _ _ _ hab hbc⟩ }
  -- Every equivalence class C(u) has card k + 1 and is a clique
  let cls : V → Finset V := fun u => Finset.univ.filter fun v => u = v ∨ G.Adj u v
  have hcls_card : ∀ u : V, (cls u).card = k + 1 := by
    intro u
    have hsplit : cls u = {u} ∪ Finset.univ.filter fun v => G.Adj u v := by
      ext v; simp [cls, eq_comm]
    have hdisj : Disjoint ({u} : Finset V) (Finset.univ.filter fun v => G.Adj u v) := by
      simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      ← degree_eq_filter, h.regular u]
    omega
  have hcls_clique : ∀ u : V, G.IsClique ((cls u : Finset V) : Set V) := by
    intro u a ha b hb hab
    simp only [Finset.mem_coe, cls, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hr := R.iseqv.trans (R.iseqv.symm ha) hb
    exact hr.resolve_left hab
  -- Color each equivalence class independently into Fin (k + 1)
  have hle1 : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
  have hle2 : k + 1 ≤ G.cliqueNum := by
    have := (hcls_clique u0).card_le_cliqueNum
    rwa [hcls_card u0] at this
  let rep : V → V := fun v => Quotient.out (Quotient.mk R v)
  have hrep_rel : ∀ v : V, R.r (rep v) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk R v))
  have hrep_eq : ∀ u v : V, R.r u v → rep u = rep v := by
    intro u v huv
    simp only [rep, Quotient.sound huv]
  let eCls : ∀ u : V, cls u ≃ Fin (k + 1) := fun u =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcls_card u])
  let col : V → Fin (k + 1) := fun v =>
    eCls (rep v) ⟨v, by simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrep_rel v⟩
  have hcol_valid : ∀ {a b : V}, G.Adj a b → col a ≠ col b := by
    intro a b hab heq
    have hr : R.r a b := Or.inr hab
    have hreq : rep a = rep b := hrep_eq a b hr
    have hcol_eq : ∀ {u1 u2 : V} (_ : u1 = u2) (x : cls u1) (y : cls u2),
        eCls u1 x = eCls u2 y → x.val = y.val := by
      rintro u1 _ rfl x y hxy
      exact congr_arg Subtype.val ((eCls u1).injective hxy)
    exact hab.ne (hcol_eq hreq _ _ heq)
  have hcol : G.Colorable (k + 1) := ⟨SimpleGraph.Coloring.mk col hcol_valid⟩
  have hle3 : G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
  exact le_antisymm (hle3.trans (Nat.cast_le.mpr hle2)) hle1

private lemma srg_imprimitive_mu_eq_k {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}
    (h : G.IsSRGWith n k ℓ k) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  have hneigh_eq : ∀ u v : V, ¬ G.Adj u v →
      (Finset.univ.filter fun w : V => G.Adj u w) =
      (Finset.univ.filter fun w : V => G.Adj v w) := by
    intro u v hnadj
    by_cases huv : u = v
    · subst huv; rfl
    · have hcom := h.of_not_adj huv hnadj
      rw [commonNeighbors_card_eq_filter] at hcom
      have hsub1 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) ⊆
          (Finset.univ.filter fun w : V => G.Adj u w) := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
      have hsub2 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) ⊆
          (Finset.univ.filter fun w : V => G.Adj v w) := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
      have h1 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) =
          (Finset.univ.filter fun w : V => G.Adj u w) :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hcom, ← degree_eq_filter, h.regular u])
      have h2 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) =
          (Finset.univ.filter fun w : V => G.Adj v w) :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [hcom, ← degree_eq_filter, h.regular v])
      rw [← h1, h2]
  let R : Setoid V :=
    { r := fun u v => ¬ G.Adj u v
      iseqv := ⟨fun u => G.loopless.irrefl u,
        fun hab hba => hab hba.symm,
        by
          intro x y z hab hbc hac
          have heq := hneigh_eq x y hab
          have hc1 : z ∈ Finset.univ.filter fun w : V => G.Adj x w := by simp [hac]
          rw [heq] at hc1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1
          exact hbc hc1⟩ }
  let Q := Quotient R
  let S : Finset V := Finset.univ.image (fun v : V => Quotient.out (Quotient.mk R v))
  have hS_clique : G.IsClique (S : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    by_contra hnadj
    have hq : Quotient.mk R (Quotient.out (Quotient.mk R u)) =
        Quotient.mk R (Quotient.out (Quotient.mk R v)) := Quotient.sound hnadj
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact hab (congr_arg Quotient.out hq)
  let c : V → S := fun v =>
    ⟨Quotient.out (Quotient.mk R v), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  refine chromaticNumber_eq_cliqueNum_of_clique_coloring hS_clique c ?_
  intro u v huv heq
  have hval : Quotient.out (Quotient.mk R u) = Quotient.out (Quotient.mk R v) :=
    congr_arg Subtype.val heq
  have hq : Quotient.mk R u = Quotient.mk R v := by
    rw [← Quotient.out_eq (Quotient.mk R u), ← Quotient.out_eq (Quotient.mk R v), hval]
  exact Quotient.exact hq huv

/-! ### Section 3: Lemma 2.1 (Second Neighborhood Connectivity in Primitive SRGs) -/

private lemma second_neighborhood_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n)
    (u : V) (X Y : Finset V)
    (hX_sub : X ⊆ Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w)
    (hY_sub : Y ⊆ Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w)
    (hcov : ∀ w : V, w ≠ u → ¬ G.Adj u w → w ∈ X ∨ w ∈ Y)
    (hdisj : Disjoint X Y)
    (hnoedge : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    X = ∅ ∨ Y = ∅ := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne.1
  obtain ⟨y0, hy0⟩ := hne.2
  let N1 : Finset V := Finset.univ.filter fun w => G.Adj u w
  have hN1_card : N1.card = k := by rw [← degree_eq_filter, h.regular u]
  have hcommon_eq : ∀ x ∈ X, ∀ y ∈ Y,
      (N1.filter fun w => G.Adj x w) = (N1.filter fun w => G.Adj y w) := by
    intro x hx y hy
    have hx2 := Finset.mem_filter.mp (hX_sub hx)
    have hy2 := Finset.mem_filter.mp (hY_sub hy)
    have hxy_ne : x ≠ y := Finset.disjoint_left.mp hdisj hx ∘ fun heq => heq ▸ hy
    have hxy_na : ¬ G.Adj x y := hnoedge x hx y hy
    let Cxy : Finset V := Finset.univ.filter fun w => G.Adj x w ∧ G.Adj y w
    have hCxy_card : Cxy.card = μ := by
      rw [← commonNeighbors_card_eq_filter]; exact h.of_not_adj hxy_ne hxy_na
    have hCxy_sub_N1 : Cxy ⊆ N1 := by
      intro w hw
      simp only [Cxy, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnw
      by_cases hwu : w = u
      · subst hwu; exact hx2.2.2 hw.1.symm
      · rcases hcov w hwu hnw with hwX | hwY
        · exact hnoedge w hwX y hy hw.2.symm
        · exact hnoedge x hx w hwY hw.1
    have hsub_x : Cxy ⊆ N1.filter fun w => G.Adj x w := fun w hw => by
      have hw1 := hCxy_sub_N1 hw
      have hw2 := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨hw1, hw2.1⟩
    have hsub_y : Cxy ⊆ N1.filter fun w => G.Adj y w := fun w hw => by
      have hw1 := hCxy_sub_N1 hw
      have hw2 := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨hw1, hw2.2⟩
    have hcx : (N1.filter fun w => G.Adj x w).card = μ := by
      have heq : (N1.filter fun w => G.Adj x w) =
          Finset.univ.filter fun w => G.Adj u w ∧ G.Adj x w := by
        ext w; simp [N1]
      rw [heq, ← commonNeighbors_card_eq_filter]
      exact h.of_not_adj hx2.2.1.symm hx2.2.2
    have hcy : (N1.filter fun w => G.Adj y w).card = μ := by
      have heq : (N1.filter fun w => G.Adj y w) =
          Finset.univ.filter fun w => G.Adj u w ∧ G.Adj y w := by
        ext w; simp [N1]
      rw [heq, ← commonNeighbors_card_eq_filter]
      exact h.of_not_adj hy2.2.1.symm hy2.2.2
    have heq1 : Cxy = N1.filter fun w => G.Adj x w :=
      Finset.eq_of_subset_of_card_le hsub_x (by omega)
    have heq2 : Cxy = N1.filter fun w => G.Adj y w :=
      Finset.eq_of_subset_of_card_le hsub_y (by omega)
    rw [← heq1, heq2]
  -- Every vertex in N2(u) has the exact same μ neighbors S0 := N1.filter (G.Adj x0) in N1
  let S0 : Finset V := N1.filter fun w => G.Adj x0 w
  have hx0_2 := Finset.mem_filter.mp (hX_sub hx0)
  have hS0_card : S0.card = μ := by
    have heq : S0 = Finset.univ.filter fun w => G.Adj u w ∧ G.Adj x0 w := by ext w; simp [S0, N1]
    rw [heq, ← commonNeighbors_card_eq_filter]
    exact h.of_not_adj hx0_2.2.1.symm hx0_2.2.2
  have hS0_ssub : S0 ⊂ N1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have := congr_arg Finset.card heq
    rw [hS0_card, hN1_card] at this
    omega
  obtain ⟨w0, hw0_N1, hw0_notS0⟩ := Finset.exists_of_ssubset hS0_ssub
  -- w0 ∈ N1 \ S0 has NO neighbors in N2(u)
  have hw0_no_N2 : ∀ z : V, z ≠ u → ¬ G.Adj u z → ¬ G.Adj w0 z := by
    intro z hzu hna hadj
    rcases hcov z hzu hna with hzX | hzY
    · have h1 := hcommon_eq z hzX y0 hy0
      have h2 := hcommon_eq x0 hx0 y0 hy0
      have hz_eq : (N1.filter fun w => G.Adj z w) = S0 := h1.trans h2.symm
      have hmem : w0 ∈ N1.filter fun w => G.Adj z w :=
        Finset.mem_filter.mpr ⟨hw0_N1, hadj.symm⟩
      rw [hz_eq] at hmem
      exact hw0_notS0 hmem
    · have h2 := hcommon_eq x0 hx0 z hzY
      have hmem : w0 ∈ N1.filter fun w => G.Adj z w :=
        Finset.mem_filter.mpr ⟨hw0_N1, hadj.symm⟩
      rw [← h2] at hmem
      exact hw0_notS0 hmem
  -- Thus all k - 1 neighbors of w0 other than u lie in N1, so ℓ = k - 1, contradicting srg_param_eq
  have hw0_adj_u : G.Adj u w0 := (Finset.mem_filter.mp hw0_N1).2
  have hsub_w0 : (Finset.univ.filter fun z : V => G.Adj w0 z) ⊆
      insert u (Finset.univ.filter fun z : V => G.Adj u z ∧ G.Adj w0 z) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hzu : z = u
    · exact Or.inl hzu
    · right
      refine ⟨?_, hz⟩
      by_contra hna
      exact hw0_no_N2 z hzu hna hz
  have hcard_le := Finset.card_le_card hsub_w0
  have hu_not_in : u ∉ Finset.univ.filter fun z : V => G.Adj u z ∧ G.Adj w0 z := by
    simp
  rw [Finset.card_insert_of_notMem hu_not_in, ← degree_eq_filter, h.regular w0,
    ← commonNeighbors_card_eq_filter, h.of_adj u w0 hw0_adj_u] at hcard_le
  have hparam := (srg_param_eq h (by omega) (by omega)).1
  have hsub0 : k - 1 - ℓ = 0 := by omega
  rw [hsub0, mul_zero] at hparam
  have hpos : 0 < (n - 1 - k) * μ := Nat.mul_pos (by omega) (by omega)
  omega

/-! ### Section 4: Primitive SRG Roberson Proof (Pure Matrix Algebra, No Spectral Theorem) -/

private lemma srg_primitive_pullback_eigen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n) (f : G →g G) :
    ∃ (τ aE bE cE : ℝ) (Eτ : Matrix V V ℝ),
      bE ≠ cE ∧
      (∀ u v : V, Eτ u v = if u = v then aE else if G.Adj u v then bE else cE) ∧
      Eτ * (Matrix.of fun u v => if G.Adj u v then (1 : ℝ) else 0) = τ • Eτ ∧
      (Matrix.of fun u v => Eτ (f u) (f v)) *
        (Matrix.of fun u v => if G.Adj u v then (1 : ℝ) else 0) =
        τ • (Matrix.of fun u v => Eτ (f u) (f v)) := by
    -- SRG parameters as reals
    obtain ⟨hparam_nat, _, hℓ_le⟩ := srg_param_eq h (by omega) (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (show 0 < μ by omega)
    have hn1k_pos : (0 : ℝ) < (n : ℝ) - 1 - (k : ℝ) := by
      have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hparam_real : (k : ℝ) * ((k : ℝ) - 1 - (ℓ : ℝ)) = ((n : ℝ) - 1 - (k : ℝ)) * (μ : ℝ) := by
      have h1 : ((k * (k - 1 - ℓ) : ℕ) : ℝ) = (((n - 1 - k) * μ : ℕ) : ℝ) :=
        congr_arg Nat.cast hparam_nat
      have hℓ1 : ℓ + 1 ≤ k := hℓ_le
      have hkn1 : k + 1 ≤ n := by omega
      push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show ℓ ≤ k - 1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show k ≤ n - 1 by omega)] at h1
      linarith
    have hk1ℓ_pos : (0 : ℝ) < (k : ℝ) - 1 - (ℓ : ℝ) := by
      have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1 - (ℓ : ℝ)) := by
        rw [hparam_real]; exact mul_pos hn1k_pos hμ_pos
      exact pos_of_mul_pos_right hpos (le_of_lt hk_pos)
    -- Explicit eigenvalues θ > 0 > -1 > τ of x^2 - (ℓ - μ) x - (k - μ) = 0
    set bc : ℝ := (ℓ : ℝ) - (μ : ℝ)
    set cc : ℝ := (k : ℝ) - (μ : ℝ)
    have hcc_pos : 0 < cc := by
      have : (μ : ℝ) < (k : ℝ) := by exact_mod_cast hμk
      linarith
    set Δ : ℝ := bc ^ 2 + 4 * cc
    have hΔ_pos : 0 < Δ := by positivity
    set sΔ : ℝ := Real.sqrt Δ
    have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
    have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
    set θ : ℝ := (bc + sΔ) / 2
    set τ : ℝ := (bc - sΔ) / 2
    have hθ_add_τ : θ + τ = bc := by simp only [θ, τ]; ring
    have hθ_sub_τ : θ - τ = sΔ := by simp only [θ, τ]; ring
    have hθ_mul_τ : θ * τ = -cc := by
      have h1 : θ * τ = (bc ^ 2 - sΔ ^ 2) / 4 := by simp only [θ, τ]; ring
      linarith only [h1, hsΔ_sq, show Δ = bc ^ 2 + 4 * cc from rfl]
    have hθ_pos : 0 < θ := by
      by_contra hle
      push Not at hle
      have h1 : bc + sΔ ≤ 0 := by linarith only [hle, show θ = (bc + sΔ) / 2 from rfl]
      have h2 : sΔ ^ 2 = bc ^ 2 + 4 * cc := hsΔ_sq
      have h3 : 0 ≤ (-bc - sΔ) * (-bc + sΔ) :=
        mul_nonneg (by linarith only [h1]) (by linarith only [h1, hsΔ_pos])
      have h4 : (-bc - sΔ) * (-bc + sΔ) = bc ^ 2 - sΔ ^ 2 := by ring
      linarith only [h2, h3, h4, hcc_pos]
    have hτ_neg : τ < 0 := by
      by_contra hge
      push Not at hge
      have : 0 ≤ θ * τ := mul_nonneg (le_of_lt hθ_pos) hge
      linarith only [this, hθ_mul_τ, hcc_pos]
    have hτ_lt_neg1 : τ < -1 := by
      have hP : (-1 - θ) * (-1 - τ) = 1 + (ℓ : ℝ) - (k : ℝ) := by
        have h1 : (-1 - θ) * (-1 - τ) = 1 + (θ + τ) + θ * τ := by ring
        linarith only [h1, hθ_add_τ, hθ_mul_τ, show bc = (ℓ : ℝ) - (μ : ℝ) from rfl,
          show cc = (k : ℝ) - (μ : ℝ) from rfl]
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ (-1 - θ) * (-1 - τ) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hθ_pos]) (by linarith only [hge])
      linarith only [h1, hP, hk1ℓ_pos]
    have hkn_prod : ((k : ℝ) - θ) * ((k : ℝ) - τ) = (μ : ℝ) * (n : ℝ) := by
      have h1 : ((k : ℝ) - θ) * ((k : ℝ) - τ) = (k : ℝ) ^ 2 - (k : ℝ) * (θ + τ) + θ * τ := by ring
      rw [h1, hθ_add_τ, hθ_mul_τ]
      dsimp only [bc, cc]
      linear_combination hparam_real
    have hθ_lt_k : θ < (k : ℝ) := by
      have hpos : 0 < ((k : ℝ) - θ) * ((k : ℝ) - τ) := by rw [hkn_prod]; exact mul_pos hμ_pos hn_pos
      have h2 : 0 < (k : ℝ) - τ := by linarith only [hk_pos, hτ_neg]
      exact sub_pos.mp (pos_of_mul_pos_left hpos (le_of_lt h2))
    -- Adjacency matrix A, all-ones matrix J, and orthogonal projections E0, Eτ, Eθ
    let A : Matrix V V ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
    let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
    have hA_sym : A.transpose = A := by
      ext u v; simp only [A, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hadj : G.Adj u v
      · simp [hadj, hadj.symm]
      · have hba : ¬ G.Adj v u := fun h' => hadj h'.symm
        simp [hadj, hba]
    have hJ_sym : J.transpose = J := by ext u v; rfl
    have hJJ : J * J = (n : ℝ) • J := by
      ext u v
      simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        mul_one, Finset.sum_const, Finset.card_univ, h.card, nsmul_eq_mul]
    have hAJ : A * J = (k : ℝ) • J := by
      ext u v
      simp only [A, J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        mul_one, Finset.sum_boole]
      rw [← degree_eq_filter, h.regular u]
    have hJA : J * A = (k : ℝ) • J := by
      have := congr_arg Matrix.transpose hAJ
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hA_sym, hJ_sym] at this
      exact this
    have hAA : A * A = cc • (1 : Matrix V V ℝ) + bc • A + (μ : ℝ) • J := by
      ext u v
      simp only [A, J, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
      have hsum : (∑ w : V, (if G.Adj u w then (1 : ℝ) else 0) *
          (if G.Adj w v then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w
        · simp [h1, h2, h2.symm]
        · have h2' : ¬ G.Adj w v := fun h' => h2 h'.symm
          simp [h1, h2, h2']
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hsum]
      by_cases huv : u = v
      · subst huv
        have heq : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj u w) =
            Finset.univ.filter fun w : V => G.Adj u w := by ext w; simp
        rw [heq, ← degree_eq_filter, h.regular u]
        simp only [G.loopless.irrefl u, ↓reduceIte, mul_one, mul_zero, add_zero, cc]
        ring
      · by_cases hadj : G.Adj u v
        · rw [← commonNeighbors_card_eq_filter, h.of_adj u v hadj]
          simp only [huv, hadj, ↓reduceIte, mul_zero, zero_add, mul_one, bc]
          ring
        · rw [← commonNeighbors_card_eq_filter, h.of_not_adj huv hadj]
          simp only [huv, hadj, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    -- Define orthogonal projections E0, Eτ, Eθ
    let E0 : Matrix V V ℝ := (n : ℝ)⁻¹ • J
    let Eτ : Matrix V V ℝ := (θ - τ)⁻¹ • (θ • (1 : Matrix V V ℝ) - A + (((k : ℝ) - θ) / (n : ℝ)) • J)
    let Eθ : Matrix V V ℝ := (1 : Matrix V V ℝ) - E0 - Eτ
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hθτ_ne : θ - τ ≠ 0 := by linarith
    have hE0_sym : E0.transpose = E0 := by simp [E0, hJ_sym]
    have hEτ_sym : Eτ.transpose = Eτ := by
      simp [Eτ, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub, hA_sym, hJ_sym]
    have hEθ_sym : Eθ.transpose = Eθ := by
      simp [Eθ, hE0_sym, hEτ_sym]
    have hE0_sq : E0 * E0 = E0 := by
      simp only [E0, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
      rw [inv_mul_cancel₀ hn_ne, mul_one]
    have hE0_Eτ : E0 * Eτ = 0 := by
      ext u v
      simp only [E0, Eτ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_one, hJA, hJJ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.zero_apply, smul_eq_mul, J, Matrix.of_apply]
      field_simp [hn_ne]
      ring
    have hEτ_E0 : Eτ * E0 = 0 := by
      have := congr_arg Matrix.transpose hE0_Eτ
      rw [Matrix.transpose_mul, hE0_sym, hEτ_sym, Matrix.transpose_zero] at this
      exact this
    have hJEτ : J * Eτ = 0 := by
      have h1 : J = (n : ℝ) • E0 := by simp [E0, smul_smul, mul_inv_cancel₀ hn_ne]
      rw [h1, Matrix.smul_mul, hE0_Eτ, smul_zero]
    have hAEτ : A * Eτ = τ • Eτ := by
      simp only [Eτ, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hAA, hAJ,
        smul_smul]
      conv_rhs => rw [mul_comm, ← smul_smul]
      refine congr_arg (fun M : Matrix V V ℝ => (θ - τ)⁻¹ • M) ?_
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, A, J, smul_eq_mul]
      have hJcoef : ((k : ℝ) - θ) / (n : ℝ) * (k : ℝ) - (μ : ℝ) = τ * (((k : ℝ) - θ) / (n : ℝ)) := by
        field_simp [hn_ne]
        linear_combination hkn_prod
      have hIcoef : -cc = τ * θ := by linarith [hθ_mul_τ]
      have hAcoef : θ - bc = -τ := by linarith [hθ_add_τ]
      linear_combination (if u = v then (1 : ℝ) else 0) * hIcoef +
        (if G.Adj u v then (1 : ℝ) else 0) * hAcoef + hJcoef
    have hEτA : Eτ * A = τ • Eτ := by
      have := congr_arg Matrix.transpose hAEτ
      rw [Matrix.transpose_mul, hA_sym, hEτ_sym, Matrix.transpose_smul, hEτ_sym] at this
      exact this
    have hEτ_sq : Eτ * Eτ = Eτ := by
      conv_lhs =>
        arg 1
        rw [show Eτ = (θ - τ)⁻¹ • (θ • (1 : Matrix V V ℝ) - A + (((k : ℝ) - θ) / (n : ℝ)) • J) from rfl]
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hAEτ, hJEτ,
        smul_zero, add_zero, ← sub_smul, smul_smul, inv_mul_cancel₀ hθτ_ne, one_smul]
    have hEθ_sq : Eθ * Eθ = Eθ := by
      simp only [Eθ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hE0_sq, hEτ_sq, hE0_Eτ, hEτ_E0]
      abel
    have hQ_decomp : A - τ • (1 : Matrix V V ℝ) =
        ((k : ℝ) - τ) • E0 + (θ - τ) • Eθ := by
      have hEτ_mul : (θ - τ) • Eτ = θ • (1 : Matrix V V ℝ) - A + (((k : ℝ) - θ) / (n : ℝ)) • J := by
        simp only [Eτ, smul_smul, mul_inv_cancel₀ hθτ_ne, one_smul]
      have hE0_mul : ((k : ℝ) - θ) • E0 = (((k : ℝ) - θ) / (n : ℝ)) • J := by
        simp only [E0, smul_smul, div_eq_mul_inv]
      ext u v
      have h1 := congr_fun (congr_fun hEτ_mul u) v
      have h2 := congr_fun (congr_fun hE0_mul u) v
      simp only [Eθ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linarith
    -- Explicit entries a, b, c of Eτ
    set aE : ℝ := (θ - τ)⁻¹ * (θ + ((k : ℝ) - θ) / (n : ℝ))
    set bE : ℝ := (θ - τ)⁻¹ * (-1 + ((k : ℝ) - θ) / (n : ℝ))
    set cE : ℝ := (θ - τ)⁻¹ * (((k : ℝ) - θ) / (n : ℝ))
    have hEτ_entry : ∀ u v : V,
        Eτ u v = if u = v then aE else if G.Adj u v then bE else cE := by
      intro u v
      by_cases huv : u = v
      · subst huv
        simp only [Eτ, A, J, aE, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, G.loopless.irrefl u,
          mul_one, sub_zero]
      · by_cases hadj : G.Adj u v
        · simp only [Eτ, A, J, bE, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.one_apply, Matrix.of_apply, smul_eq_mul, huv, hadj, ↓reduceIte,
            mul_zero, mul_one, zero_sub]
        · simp only [Eτ, A, J, cE, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.one_apply, Matrix.of_apply, smul_eq_mul, huv, hadj, ↓reduceIte,
            mul_zero, mul_one, sub_zero, zero_add]
    have hb_ne_c : bE ≠ cE := by
      have : bE - cE = -(θ - τ)⁻¹ := by simp only [bE, cE]; ring
      intro heq
      have h0 : -(θ - τ)⁻¹ = 0 := by linarith
      exact inv_ne_zero hθτ_ne (by linarith)
    have hkb_eq_τa : (k : ℝ) * bE = τ * aE := by
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
      obtain ⟨u0⟩ := hne
      have hdiag := congr_fun (congr_fun hEτA u0) u0
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hEτ_entry u0 u0, ↓reduceIte] at hdiag
      have hsum : (∑ w : V, Eτ u0 w * A w u0) = (k : ℝ) * bE := by
        have hterm : ∀ w : V, Eτ u0 w * A w u0 = if G.Adj u0 w then bE else 0 := by
          intro w
          simp only [A, Matrix.of_apply]
          by_cases hadj : G.Adj u0 w
          · have hne : u0 ≠ w := hadj.ne
            simp [hadj, hadj.symm, hEτ_entry u0 w, hne]
          · have hba : ¬ G.Adj w u0 := fun h' => hadj h'.symm
            simp [hadj, hba]
        simp_rw [hterm]
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
        rw [← degree_eq_filter, h.regular u0]
      linarith
    -- Define pullback matrix Mf u v = Eτ (f u) (f v), prove Mf * A = τ • Mf
    let Mf : Matrix V V ℝ := Matrix.of fun u v => Eτ (f u) (f v)
    have hMf_A : Mf * A = τ • Mf := by
      -- Compute ∑ u, ∑ v, Mf u v * (A - τ • 1) u v = 0 directly
      let Q : Matrix V V ℝ := A - τ • (1 : Matrix V V ℝ)
      have htr_zero : (∑ u : V, ∑ v : V, Mf u v * Q u v) = 0 := by
        have hrow : ∀ u : V, (∑ v : V, Mf u v * Q u v) = (k : ℝ) * bE - τ * aE := by
          intro u
          have hterm : ∀ v : V, Mf u v * Q u v =
              (if v = u then -τ * aE else 0) + (if G.Adj u v then bE else 0) := by
            intro v
            simp only [Mf, Q, A, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul]
            by_cases hvu : v = u
            · subst hvu
              simp [hEτ_entry (f v) (f v)]
              ring
            · have huv : u ≠ v := Ne.symm hvu
              by_cases hadj : G.Adj u v
              · have hfadj : G.Adj (f u) (f v) := f.map_rel hadj
                simp [hvu, huv, hadj, hEτ_entry (f u) (f v), hfadj, hfadj.ne]
              · simp [hvu, huv, hadj]
          simp_rw [hterm, Finset.sum_add_distrib]
          have h1 : (∑ v : V, if v = u then -τ * aE else 0) = -τ * aE := by simp
          have h2 : (∑ v : V, if G.Adj u v then bE else 0) = (k : ℝ) * bE := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
              ← degree_eq_filter, h.regular u]
          rw [h1, h2]; ring
        simp_rw [hrow, hkb_eq_τa, sub_self, Finset.sum_const_zero]
      -- Express as sum of squares over w : V using Eτ = Eτ^T * Eτ and Q = (k-τ) E0^T E0 + (θ-τ) Eθ^T Eθ
      let y : V → V → ℝ := fun w u => Eτ (f u) w
      have hMf_gram : ∀ u v : V, Mf u v = ∑ w : V, y w u * y w v := by
        intro u v
        have h1 := congr_fun (congr_fun hEτ_sq (f u)) (f v)
        simp only [Mf, Matrix.of_apply, Matrix.mul_apply] at h1 ⊢
        rw [← h1]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hsym : Eτ w (f v) = Eτ (f v) w := by
          have := congr_fun (congr_fun hEτ_sym (f v)) w
          simpa [Matrix.transpose_apply] using this
        rw [hsym]
      have hquad_sos : ∀ z : V → ℝ,
          (∑ u : V, ∑ v : V, z u * Q u v * z v) =
          ((k : ℝ) - τ) * (∑ x : V, (E0.mulVec z x) ^ 2) +
          (θ - τ) * (∑ x : V, (Eθ.mulVec z x) ^ 2) := by
        intro z
        have hproj : ∀ (P : Matrix V V ℝ), P.transpose = P → P * P = P →
            (∑ u : V, ∑ v : V, z u * P u v * z v) = ∑ x : V, (P.mulVec z x) ^ 2 := by
          intro P hPsym hPsq
          have h1 : ∀ u v : V, P u v = ∑ x : V, P x u * P x v := by
            intro u v
            have := congr_fun (congr_fun hPsq u) v
            rw [← this, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hs : P u x = P x u := by
              have := congr_fun (congr_fun hPsym x) u
              simpa [Matrix.transpose_apply] using this
            rw [hs]
          calc (∑ u : V, ∑ v : V, z u * P u v * z v)
              = ∑ u : V, ∑ v : V, ∑ x : V, (P x u * z u) * (P x v * z v) := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                  rw [h1 u v, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun x _ => by ring
            _ = ∑ x : V, ∑ u : V, ∑ v : V, (P x u * z u) * (P x v * z v) := by
                  calc (∑ u : V, ∑ v : V, ∑ x : V, (P x u * z u) * (P x v * z v))
                      = ∑ u : V, ∑ x : V, ∑ v : V, (P x u * z u) * (P x v * z v) :=
                          Finset.sum_congr rfl fun u _ => Finset.sum_comm
                    _ = ∑ x : V, ∑ u : V, ∑ v : V, (P x u * z u) * (P x v * z v) :=
                          Finset.sum_comm
            _ = ∑ x : V, (P.mulVec z x) ^ 2 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [sq, Matrix.mulVec, dotProduct, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.mul_sum]
        have hQ_eq : ∀ u v : V, z u * Q u v * z v =
            ((k : ℝ) - τ) * (z u * E0 u v * z v) + (θ - τ) * (z u * Eθ u v * z v) := by
          intro u v
          have hq := congr_fun (congr_fun hQ_decomp u) v
          simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hq ⊢
          rw [hq]; ring
        simp_rw [hQ_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hproj E0 hE0_sym hE0_sq, hproj Eθ hEθ_sym hEθ_sq]
      have htot_sos : (∑ w : V, (((k : ℝ) - τ) * (∑ x : V, (E0.mulVec (y w) x) ^ 2) +
          (θ - τ) * (∑ x : V, (Eθ.mulVec (y w) x) ^ 2))) = 0 := by
        rw [← htr_zero]
        simp_rw [← hquad_sos]
        calc (∑ w : V, ∑ u : V, ∑ v : V, y w u * Q u v * y w v)
            = ∑ u : V, ∑ v : V, ∑ w : V, y w u * y w v * Q u v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ u : V, ∑ v : V, Mf u v * Q u v := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                rw [hMf_gram u v, Finset.sum_mul]
      have hQ_y_zero : ∀ w : V, Q.mulVec (y w) = 0 := by
        intro w
        have hterm_nn : ∀ w' : V, 0 ≤ ((k : ℝ) - τ) * (∑ x : V, (E0.mulVec (y w') x) ^ 2) +
            (θ - τ) * (∑ x : V, (Eθ.mulVec (y w') x) ^ 2) := fun w' =>
          add_nonneg
            (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hw0 : ((k : ℝ) - τ) * (∑ x : V, (E0.mulVec (y w) x) ^ 2) +
            (θ - τ) * (∑ x : V, (Eθ.mulVec (y w) x) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun w' _ => hterm_nn w')).mp htot_sos w (Finset.mem_univ w)
        have ha_nn : 0 ≤ ((k : ℝ) - τ) * (∑ x : V, (E0.mulVec (y w) x) ^ 2) :=
          mul_nonneg (by linarith only [hk_pos, hτ_neg]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hb_nn : 0 ≤ (θ - τ) * (∑ x : V, (Eθ.mulVec (y w) x) ^ 2) :=
          mul_nonneg (by linarith only [hθ_sub_τ, hsΔ_pos]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have ha0 : ((k : ℝ) - τ) * (∑ x : V, (E0.mulVec (y w) x) ^ 2) = 0 := by
          linarith only [hw0, ha_nn, hb_nn]
        have hb0 : (θ - τ) * (∑ x : V, (Eθ.mulVec (y w) x) ^ 2) = 0 := by
          linarith only [hw0, ha_nn, hb_nn]
        have hE0_sum0 : ∑ x : V, (E0.mulVec (y w) x) ^ 2 = 0 :=
          (mul_eq_zero.mp ha0).resolve_left (by linarith only [hk_pos, hτ_neg])
        have hEθ_sum0 : ∑ x : V, (Eθ.mulVec (y w) x) ^ 2 = 0 :=
          (mul_eq_zero.mp hb0).resolve_left (by linarith only [hθ_sub_τ, hsΔ_pos])
        have hE0_y : E0.mulVec (y w) = 0 := by
          ext x
          have hx0 : (E0.mulVec (y w) x) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hE0_sum0 x (Finset.mem_univ x)
          exact sq_eq_zero_iff.mp hx0
        have hEθ_y : Eθ.mulVec (y w) = 0 := by
          ext x
          have hx0 : (Eθ.mulVec (y w) x) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hEθ_sum0 x (Finset.mem_univ x)
          exact sq_eq_zero_iff.mp hx0
        calc Q.mulVec (y w)
            = (((k : ℝ) - τ) • E0 + (θ - τ) • Eθ).mulVec (y w) := by rw [← hQ_decomp]
          _ = ((k : ℝ) - τ) • E0.mulVec (y w) + (θ - τ) • Eθ.mulVec (y w) := by
              simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
          _ = 0 := by rw [hE0_y, hEθ_y, smul_zero, smul_zero, add_zero]
      -- Deduce A * Mf = τ • Mf and transpose to Mf * A = τ • Mf
      have hAMf : A * Mf = τ • Mf := by
        ext u v
        have hstep : ∀ w : V, (A.mulVec (y w)) u = τ * y w u := by
          intro w
          have hq := congr_fun (hQ_y_zero w) u
          simp only [Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hq
          linarith
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        calc (∑ x : V, A u x * Mf x v)
            = ∑ x : V, ∑ w : V, (A u x * y w x) * y w v := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [hMf_gram x v, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ w : V, (A.mulVec (y w) u) * y w v := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          _ = ∑ w : V, (τ * y w u) * y w v :=
                Finset.sum_congr rfl fun w _ => by rw [hstep w]
          _ = τ * Mf u v := by
                rw [hMf_gram u v, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => by ring
      have hMf_sym : Mf.transpose = Mf := by
        ext u v
        have := congr_fun (congr_fun hEτ_sym (f u)) (f v)
        simpa [Mf, Matrix.transpose_apply] using this
      have := congr_arg Matrix.transpose hAMf
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hA_sym, hMf_sym] at this
      exact this
    exact ⟨τ, aE, bE, cE, Eτ, hb_ne_c, hEτ_entry, hEτA, hMf_A⟩

private lemma srg_primitive_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n) (f : G →g G) :
    ∀ u : V,
      (∀ v : V, v ≠ u → ¬ G.Adj u v → f v = f u ∨ G.Adj (f u) (f v)) ∨
      (∀ v : V, v ≠ u → ¬ G.Adj u v → f v ≠ f u ∧ ¬ G.Adj (f u) (f v)) := by
      obtain ⟨τ, _, bE, cE, Eτ, hb_ne_c, hEτ_entry, hEτA, hMf_A⟩ :=
        srg_primitive_pullback_eigen h hμ1 hμk hkn f
      let A : Matrix V V ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
      let Mf : Matrix V V ℝ := Matrix.of fun u v => Eτ (f u) (f v)
      change Eτ * A = τ • Eτ at hEτA
      change Mf * A = τ • Mf at hMf_A
      intro u
      let N2 : Finset V := Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w
      let C2 : Finset V := N2.filter fun w => f w ≠ f u ∧ ¬ G.Adj (f u) (f w)
      let C01 : Finset V := N2.filter fun w => f w = f u ∨ G.Adj (f u) (f w)
      have hnoedge : ∀ v ∈ C2, ∀ w ∈ C01, ¬ G.Adj v w := by
        intro v hv w hw hvw
        simp only [C2, N2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [C01, N2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        -- First: f w ≠ f u since f v ~ f w while f v ≁ f u
        rcases hw.2 with hfw_eq | hfw_adj
        · have hfvw : G.Adj (f v) (f w) := f.map_rel hvw
          rw [hfw_eq] at hfvw
          exact hv.2.2 hfvw.symm
        · -- Now use (Mf * A) u v - (Eτ * A) u v = 0 to show no w ∈ N2 ∩ N1(v) can have f w ~ f u!
          have h1 := congr_fun (congr_fun hMf_A u) v
          have h2 := congr_fun (congr_fun hEτA u) v
          have hMf_uv : Mf u v = cE := by
            simp only [Mf, Matrix.of_apply, hEτ_entry (f u) (f v), hv.2.1.symm, hv.2.2, ↓reduceIte]
          have hEτ_uv : Eτ u v = cE := by
            simp only [hEτ_entry u v, hv.1.1.symm, hv.1.2, ↓reduceIte]
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hMf_uv, hEτ_uv] at h1 h2
          have hdiff : (∑ z : V, (Mf u z - Eτ u z) * A z v) = 0 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
          -- Every term (Mf u z - Eτ u z) * A z v is either 0 or (bE - cE)
          let Bad : Finset V := Finset.univ.filter fun z =>
            G.Adj z v ∧ z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj (f u) (f z)
          have hsum_bad : (∑ z : V, (Mf u z - Eτ u z) * A z v) = (Bad.card : ℝ) * (bE - cE) := by
            have hterm : ∀ z : V, (Mf u z - Eτ u z) * A z v =
                if z ∈ Bad then (bE - cE) else 0 := by
              intro z
              simp only [Bad, A, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hzv : G.Adj z v
              · simp only [hzv, ↓reduceIte, mul_one, true_and]
                by_cases hzu : z = u
                · subst hzu; exact absurd hzv hv.1.2
                · by_cases huz : G.Adj u z
                  · have hfu_fz : G.Adj (f u) (f z) := f.map_rel huz
                    simp [hzu, huz, Mf, hEτ_entry, Ne.symm hzu, hfu_fz, hfu_fz.ne]
                  · -- z ∈ N2(u) and z ~ v; f z cannot equal f u since f z ~ f v and f v ≁ f u
                    have hfz_ne : f u ≠ f z := by
                      intro heq
                      have hfzv : G.Adj (f z) (f v) := f.map_rel hzv
                      rw [← heq] at hfzv
                      exact hv.2.2 hfzv
                    by_cases hfu_fz : G.Adj (f u) (f z)
                    · simp [hzu, huz, hfu_fz, Mf, hEτ_entry, Ne.symm hzu, hfz_ne]
                    · simp [hzu, huz, hfu_fz, Mf, hEτ_entry, Ne.symm hzu, hfz_ne]
              · simp [hzv]
            simp_rw [hterm]
            simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hsum_bad] at hdiff
          have hcard0 : Bad.card = 0 := by
            have hbc : bE - cE ≠ 0 := sub_ne_zero.mpr hb_ne_c
            have : (Bad.card : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hbc
            exact_mod_cast this
          have hw_in_bad : w ∈ Bad := by
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvw.symm, hw.1.1, hw.1.2, hfw_adj⟩
          have hpos : 0 < Bad.card := Finset.card_pos.mpr ⟨w, hw_in_bad⟩
          omega
      have hconn := second_neighborhood_connected h hμ1 hμk hkn u C2 C01
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun w hwu hna => by
          simp only [C2, C01, N2, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : f w = f u ∨ G.Adj (f u) (f w)
          · exact Or.inr ⟨⟨hwu, hna⟩, h1⟩
          · push Not at h1; exact Or.inl ⟨⟨hwu, hna⟩, h1⟩)
        (by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [C2, C01, Finset.mem_filter] at hw1 hw2
          rcases hw2.2 with h1 | h2
          · exact hw1.2.1 h1
          · exact hw1.2.2 h2)
        hnoedge
      rcases hconn with hC2_empty | hC01_empty
      · left
        intro v hvu hna
        by_contra hnot
        push Not at hnot
        have : v ∈ C2 := by simp [C2, N2, hvu, hna, hnot.1, hnot.2]
        rw [hC2_empty] at this
        exact Finset.notMem_empty v this
      · right
        intro v hvu hna
        by_contra hnot
        have h1 : f v = f u ∨ G.Adj (f u) (f v) := by tauto
        have : v ∈ C01 := by simp [C01, N2, hvu, hna, h1]
        rw [hC01_empty] at this
        exact Finset.notMem_empty v this

private lemma srg_primitive_exists_nonneighbor_in_N2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n)
    (u0 x : V) (hax : G.Adj u0 x) :
    ∃ v : V, v ≠ u0 ∧ ¬ G.Adj u0 v ∧ ¬ G.Adj x v := by
  obtain ⟨hparam_nat, _, _⟩ := srg_param_eq h (by omega) hkn
  let N2u : Finset V := Finset.univ.filter fun v => v ≠ u0 ∧ ¬ G.Adj u0 v
  have hN2u_card : N2u.card = n - 1 - k := by
    have hN1u : (Finset.univ.filter fun v => G.Adj u0 v).card = k := by
      rw [← degree_eq_filter, h.regular u0]
    have hdisj1 : Disjoint ({u0} : Finset V) (Finset.univ.filter fun v => G.Adj u0 v) := by
      simp
    have hdisj2 : Disjoint ({u0} ∪ Finset.univ.filter fun v => G.Adj u0 v) N2u := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_singleton, N2u, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv1 with rfl | hadj
      · exact hv2.1 rfl
      · exact hv2.2 hadj
    have hunion : ({u0} ∪ Finset.univ.filter fun v => G.Adj u0 v) ∪ N2u = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_singleton, N2u, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; tauto
    have htot := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, hN1u, Finset.card_univ, h.card] at htot
    omega
  have hNx_N2 : (N2u.filter fun v => G.Adj x v).card = k - 1 - ℓ := by
    let Nx : Finset V := Finset.univ.filter fun v => G.Adj x v
    let Cux : Finset V := Finset.univ.filter fun v => G.Adj u0 v ∧ G.Adj x v
    have hNx_card : Nx.card = k := by rw [← degree_eq_filter, h.regular x]
    have hCux_card : Cux.card = ℓ := by
      rw [← commonNeighbors_card_eq_filter, h.of_adj u0 x hax]
    have hpart : Nx = ({u0} ∪ Cux) ∪ (N2u.filter fun v => G.Adj x v) := by
      ext v
      simp only [Nx, Cux, N2u, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hxv
        by_cases hvu : v = u0
        · exact Or.inl (Or.inl hvu)
        · by_cases huv : G.Adj u0 v
          · exact Or.inl (Or.inr ⟨huv, hxv⟩)
          · exact Or.inr ⟨⟨hvu, huv⟩, hxv⟩
      · rintro ((rfl | ⟨_, hxv⟩) | ⟨_, hxv⟩)
        · exact hax.symm
        · exact hxv
        · exact hxv
    have hd1 : Disjoint ({u0} : Finset V) Cux := by simp [Cux]
    have hd2 : Disjoint ({u0} ∪ Cux) (N2u.filter fun v => G.Adj x v) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_singleton, Cux, N2u, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv1 hv2
      rcases hv1 with rfl | ⟨huv, _⟩
      · exact hv2.1.1 rfl
      · exact hv2.1.2 huv
    have hc := congr_arg Finset.card hpart
    rw [hNx_card, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, hCux_card] at hc
    omega
  have hlt : (N2u.filter fun v => G.Adj x v).card < N2u.card := by
    rw [hNx_N2, hN2u_card]
    have h1 : k * (k - 1 - ℓ) < k * (n - 1 - k) := by
      calc k * (k - 1 - ℓ) = (n - 1 - k) * μ := hparam_nat
        _ < (n - 1 - k) * k := Nat.mul_lt_mul_of_pos_left hμk (by omega)
        _ = k * (n - 1 - k) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left h1
  have hssub : (N2u.filter fun v => G.Adj x v) ⊂ N2u :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
      have := congr_arg Finset.card heq; omega⟩
  obtain ⟨v, hv_N2, hv_not⟩ := Finset.exists_of_ssubset hssub
  have hv2 := (Finset.mem_filter.mp hv_N2).2
  exact ⟨v, hv2.1, hv2.2, fun hadj => hv_not (Finset.mem_filter.mpr ⟨hv_N2, hadj⟩)⟩

private lemma srg_primitive_core_or_clique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n) :
    (∀ f : G →g G, Function.Bijective f) ∨ G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  by_cases hcore : ∀ f : G →g G, Function.Bijective f
  · exact Or.inl hcore
  · right
    push Not at hcore
    obtain ⟨f, hf_not_bij⟩ := hcore
    have hdichot := srg_primitive_dichotomy h hμ1 hμk hkn f
    -- If SOME u0 satisfies the second branch, then ALL vertices do, making f injective (hence bijective)!
    by_cases hex : ∃ u0 : V, ∀ v : V, v ≠ u0 → ¬ G.Adj u0 v → f v ≠ f u0 ∧ ¬ G.Adj (f u0) (f v)
    · exfalso
      obtain ⟨u0, hu0⟩ := hex
      have h_all_N2 : ∀ v : V, v ≠ u0 → ¬ G.Adj u0 v →
          ∀ z : V, z ≠ v → ¬ G.Adj v z → f z ≠ f v ∧ ¬ G.Adj (f v) (f z) := by
        intro v hvu hna
        rcases hdichot v with hbad | hgood
        · exfalso
          have h1 := hu0 v hvu hna
          have h2 := hbad u0 hvu.symm (fun hadj => hna hadj.symm)
          rcases h2 with heq | hadj
          · exact h1.1 heq.symm
          · exact h1.2 hadj.symm
        · exact hgood
      have h_all : ∀ x : V, ∀ z : V, z ≠ x → ¬ G.Adj x z → f z ≠ f x ∧ ¬ G.Adj (f x) (f z) := by
        intro x
        by_cases hxu : x = u0
        · subst hxu; exact hu0
        · by_cases hax : G.Adj u0 x
          · obtain ⟨v, hv_ne, hv_na, hxv_na⟩ :=
              srg_primitive_exists_nonneighbor_in_N2 h hμ1 hμk hkn u0 x hax
            have hxv_ne : x ≠ v := fun heq => hv_na (heq ▸ hax)
            have hv_good := h_all_N2 v hv_ne hv_na x hxv_ne (fun hadj => hxv_na hadj.symm)
            rcases hdichot x with hbad | hgood
            · exfalso
              rcases hbad v hxv_ne.symm hxv_na with heq | hadj
              · exact hv_good.1 heq.symm
              · exact hv_good.2 hadj.symm
            · exact hgood
          · exact h_all_N2 x hxu hax
      have hinj : Function.Injective f := by
        intro x y hxy
        by_contra hne
        by_cases hadj : G.Adj x y
        · have h1 := f.map_rel hadj
          rw [hxy] at h1
          exact G.loopless.irrefl (f y) h1
        · exact (h_all x y (fun heq => hne heq.symm) hadj).1 hxy.symm
      exact hf_not_bij (Finite.injective_iff_bijective.mp hinj)
    · -- Otherwise, EVERY u satisfies the first branch, so Im(f) is a clique!
      push Not at hex
      have hall_clique : ∀ u v : V, f u ≠ f v → G.Adj (f u) (f v) := by
        intro u v hne
        have huv : u ≠ v := fun heq => hne (congr_arg f heq)
        by_cases hadj : G.Adj u v
        · exact f.map_rel hadj
        · rcases hdichot u with hgood | hbad
          · exact (hgood v huv.symm hadj).resolve_left hne.symm
          · obtain ⟨w, hwu, hna, hw_not⟩ := hex u
            have hw := hbad w hwu hna
            exact False.elim (hw.2 (hw_not hw.1))
      let S : Finset V := Finset.univ.image f
      have hS_clique : G.IsClique (S : Set V) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
        obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        exact hall_clique u v hab
      let c : V → S := fun v => ⟨f v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      refine chromaticNumber_eq_cliqueNum_of_clique_coloring hS_clique c ?_
      intro u v huv heq
      have hfv : f u = f v := congr_arg Subtype.val heq
      have h1 := f.map_rel huv
      rw [hfv] at h1
      exact G.loopless.irrefl (f v) h1

/-! ### Section 5: Assemble All Cases -/

private theorem main_proof :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k ℓ μ : ℕ),
      G.IsSRGWith n k ℓ μ →
        (∀ f : G →g G, Function.Bijective f) ∨ G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  intro V _ G _ n k ℓ μ h
  classical
  by_cases hn0 : n = 0
  · left
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by rw [h.card, hn0])
    intro f
    exact ⟨fun a => hempty.elim a, fun b => hempty.elim b⟩
  · by_cases hk0 : k = 0
    · right
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
      obtain ⟨v0⟩ := hne
      have hnoedge : ∀ u v : V, ¬ G.Adj u v := by
        intro u v huv
        have hpos : 0 < G.degree u := by
          rw [degree_eq_filter]; exact Finset.card_pos.mpr ⟨v, by simp [huv]⟩
        have := h.regular u
        omega
      let S : Finset V := {v0}
      have hS : G.IsClique (S : Set V) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, S, Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      exact chromaticNumber_eq_cliqueNum_of_clique_coloring hS
        (fun _ => ⟨v0, Finset.mem_singleton_self v0⟩)
        (fun huv => absurd huv (hnoedge _ _))
    · have hk_le : k + 1 ≤ n := by
        have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
        obtain ⟨u0⟩ := hne
        have hsub : (Finset.univ.filter fun w : V => G.Adj u0 w) ⊂ Finset.univ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
          have : u0 ∈ Finset.univ.filter fun w : V => G.Adj u0 w := by rw [heq]; exact Finset.mem_univ _
          simp at this
        have hlt := Finset.card_lt_card hsub
        rw [← degree_eq_filter, h.regular u0, Finset.card_univ, h.card] at hlt
        omega
      by_cases hkn : k + 1 = n
      · left
        -- Complete graph K_n: every two distinct vertices are adjacent
        have hall_adj : ∀ u v : V, u ≠ v → G.Adj u v := by
          intro u v huv
          by_contra hna
          have hsub : (Finset.univ.filter fun w : V => G.Adj u w) ⊆
              (Finset.univ.erase u).erase v := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h1 => hna (h1 ▸ hw), fun h2 => G.loopless.irrefl u (h2 ▸ hw)⟩
          have hle := Finset.card_le_card hsub
          rw [← degree_eq_filter, h.regular u, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h.card] at hle
          omega
        intro f
        have hinj : Function.Injective f := by
          intro u v hfv
          by_contra hne
          have h1 := f.map_rel (hall_adj u v hne)
          rw [hfv] at h1
          exact G.loopless.irrefl (f v) h1
        exact Finite.injective_iff_bijective.mp hinj
      · have hkn_lt : k + 1 < n := by omega
        obtain ⟨_, hμ_le, _⟩ := srg_param_eq h (by omega) hkn_lt
        by_cases hμ0 : μ = 0
        · subst hμ0
          exact Or.inr (srg_imprimitive_mu_zero h (by omega) hkn_lt)
        · by_cases hμk : μ = k
          · subst hμk
            exact Or.inr (srg_imprimitive_mu_eq_k h)
          · exact srg_primitive_core_or_clique h (by omega) (by omega) hkn_lt

end OPGCoresSRG

theorem OMA.solution : type_of% @OMA.S_opg_cores_of_strongly_regular_graphs.main :=
  OPGCoresSRG.main_proof
