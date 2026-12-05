import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1

/-!
# Reduction Erdos128.erdos_128.R2.H3.R1.H1.R1 of Erdos Problem 128 (R2.H3.R1.H1)

Elementary all-finite-n structural reduction of the 3-colorable open core
`OMA.R_Erdos128_erdos_128_R2_H3_R1.H1`:

1. `exists_maximal_minImbalance_threeColorable_triangleFree`:
   Every 3-colorable triangle-free graph `G` extends to a supergraph `H ≥ G`
   with a proper 3-coloring `c : H.Coloring (Fin 3)` that is simultaneously
   (a) color-class maximal triangle-free (`c u ≠ c v → ¬ H.Adj u v → ∃ z, H.Adj u z ∧ H.Adj v z`),
   and (b) minimum-imbalance (`∑ i, |C_i(c)|^2 ≤ ∑ i, |C_i(c')|^2` over all proper
   3-colorings `c'` of `H`).
2. `hom_andrasfai_of_no_induced_twoK2_between_colors`:
   The quotient-to-Andrasfai embedding (`cjk_quotient_S3` from `R2`) requires only
   color-class maximality and the absence of an induced `2K_2` between any two color classes
   (no `3δ > n` hypothesis). Combined with `not_hom_andrasfai`, every counterexample `(H, c)`
   must contain a 3-colored induced `C_6` `w : Fin 6 → V` (`c (w i) = Fin.ofNat 3 i.val`,
   `H.Adj (w i) (w (i + 1))`) with uniform neighborhood cap `∀ u, |N_H(u) ∩ im(w)| ≤ 2`
   and `∑ i, d_H(w i) ≤ 2 * n`.
3. `main` (Exact `3δ = n` vs. `3δ < n` Dichotomy):
   - `H1`: Exact `3δ(G) = n` (12-type `C_6`-neighborhood boundary) with `6 ∣ n`, every `C_6` vertex
     of exact degree `n / 3`, every vertex of exact `C_6`-degree `2`, exact antipodal
     `C_6`-twin-class symmetry `|T_i| = |T_{i+3}|`, full-twin rigidity (`∀ u ∈ T_i, N(u) = N(w_i)`),
     and complete bipartite cross-edges `X_{c,+} ↔ X_{c+1,-}`, retaining all inherited
     `R2.H3.R1.H1` density, independent-set, bipartite-deletion, color-class, `C_4`, and `C_5` bounds.
   - `H2`: Strict low minimum degree `∃ v, 3 * d(v) < n` core carrying color-class maximality,
     minimum-imbalance 3-coloring optimality, the mandatory 3-colored induced `C_6` with cap-2
     bound, and all inherited `R2.H3.R1.H1` quantitative and cycle bounds.
-/

-- Reduction Erdos128.erdos_128.R2.H3.R1.H1.R1 of Erdos128.erdos_128.R2.H3.R1.H1

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V),
    12 ≤ Fintype.card V →
    6 ∣ Fintype.card V →
    G.Connected →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z) →
    (∀ c' : G.Coloring (Fin 3),
      ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
        ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) →
    (∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val) →
    (∀ i : Fin 6, G.Adj (w i) (w (i + 1))) →
    (∀ v : V, Fintype.card V ≤ 3 * (G.neighborSet v).ncard) →
    (∀ i : Fin 6, 3 * (G.neighborSet (w i)).ncard = Fintype.card V) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard = 2) →
    (∀ i : Fin 6,
      {u : V | G.Adj u (w (i - 1)) ∧ G.Adj u (w (i + 1))}.ncard =
        {u : V | G.Adj u (w (i + 2)) ∧ G.Adj u (w (i + 4))}.ncard) →
    (∀ (i : Fin 6) (u : V), G.Adj u (w (i - 1)) → G.Adj u (w (i + 1)) →
      ∀ v : V, G.Adj u v ↔ G.Adj (w i) v) →
    (∀ (j : Fin 6) (u v : V),
      c u = Fin.ofNat 3 j.val → G.Adj u (w (j + 1)) → G.Adj u (w (j + 4)) →
      c v = Fin.ofNat 3 (j.val + 1) → G.Adj v (w j) → G.Adj v (w (j + 3)) →
      G.Adj u v) →
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ (c' : G.Coloring (Fin 3)) (i : Fin 3),
      37 * Fintype.card V < 250 * {v : V | c' v = i}.ncard) →
    (∃ a b d e : V, a ≠ d ∧ b ≠ e ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b d e f : V, a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f a) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (w : Fin 6 → V),
    12 ≤ Fintype.card V →
    Even (Fintype.card V) →
    G.Connected →
    (∀ u v : V, c u ≠ c v → ¬ G.Adj u v → ∃ z : V, G.Adj u z ∧ G.Adj v z) →
    (∀ c' : G.Coloring (Fin 3),
      ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
        ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) →
    (∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val) →
    (∀ i : Fin 6, G.Adj (w i) (w (i + 1))) →
    (∀ u : V, {i : Fin 6 | G.Adj u (w i)}.ncard ≤ 2) →
    (∑ i : Fin 6, (G.neighborSet (w i)).ncard ≤ 2 * Fintype.card V) →
    (∃ v : V, 3 * (G.neighborSet v).ncard < Fintype.card V) →
    3 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ v : V, Fintype.card V ≤ 25 * (G.neighborSet v).ncard) →
    (∀ u v : V, u ≠ v →
      4 * Fintype.card V ≤ 25 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard) + 3) →
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) →
    (∀ (c' : G.Coloring (Fin 3)) (i : Fin 3),
      37 * Fintype.card V < 250 * {v : V | c' v = i}.ncard) →
    (∃ a b d e : V, a ≠ d ∧ b ≠ e ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b d e f : V, a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f a) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R1

section MaximalMinImbalance

/-- Simultaneous color-class-maximal triangle-free extension with minimum-imbalance
    (`min ∑ |C_i|^2`) proper 3-coloring. -/
lemma exists_maximal_minImbalance_threeColorable_triangleFree
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (h3col : G.Colorable 3) :
    ∃ (H : SimpleGraph V) (c : H.Coloring (Fin 3)),
      G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ u v : V, c u ≠ c v → ¬ H.Adj u v → ∃ z : V, H.Adj u z ∧ H.Adj v z) ∧
      (∀ c' : H.Coloring (Fin 3),
        ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
          ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) := by
  classical
  have hex_min : ∀ (K : SimpleGraph V), K.Colorable 3 →
      ∃ col : V → Fin 3, (∀ u v : V, K.Adj u v → col u ≠ col v) ∧
        ∀ c' : K.Coloring (Fin 3),
          ∑ i : Fin 3, {v : V | col v = i}.ncard ^ 2 ≤
            ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2 := by
    intro K hK3
    let cols : Finset (V → Fin 3) :=
      Finset.univ.filter (fun col : V → Fin 3 => ∀ u v : V, K.Adj u v → col u ≠ col v)
    have hne : cols.Nonempty := by
      obtain ⟨c0⟩ := hK3
      exact ⟨fun v => c0 v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => c0.valid huv⟩⟩
    obtain ⟨col, hmem, hmin⟩ :=
      cols.exists_min_image (fun f : V → Fin 3 => ∑ i : Fin 3, {v : V | f v = i}.ncard ^ 2) hne
    exact ⟨col, (Finset.mem_filter.mp hmem).2, fun c' =>
      hmin (fun v => c' v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => c'.valid huv⟩)⟩
  suffices h : ∀ m : ℕ, ∀ K : SimpleGraph V, K.CliqueFree 3 → K.Colorable 3 →
      Fintype.card (Sym2 V) - #K.edgeFinset ≤ m →
      ∃ (H : SimpleGraph V) (c : H.Coloring (Fin 3)),
        K ≤ H ∧ H.CliqueFree 3 ∧
        (∀ u v : V, c u ≠ c v → ¬ H.Adj u v → ∃ z : V, H.Adj u z ∧ H.Adj v z) ∧
        (∀ c' : H.Coloring (Fin 3),
          ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
            ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2) from
    h (Fintype.card (Sym2 V) - #G.edgeFinset) G hTF h3col (le_refl _)
  intro m
  induction m with
  | zero =>
    intro K hKTF hK3 hm
    obtain ⟨col, hcol, hmin⟩ := hex_min K hK3
    refine ⟨K, SimpleGraph.Coloring.mk col (fun {u v} huv => hcol u v huv), le_refl _, hKTF, ?_, hmin⟩
    intro u v _ hna
    exfalso
    have hcard : #K.edgeFinset ≤ Fintype.card (Sym2 V) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    have heq : K.edgeFinset = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    exact hna (SimpleGraph.mem_edgeFinset.mp (heq ▸ Finset.mem_univ s(u, v)))
  | succ m ih =>
    intro K hKTF hK3 hm
    obtain ⟨col, hcol, hmin⟩ := hex_min K hK3
    obtain ⟨H, hKH, hHTF, hHcol, hHmax⟩ :=
      exists_maximal_threeColorable_triangleFree K hKTF col hcol
    have hsub : K.edgeFinset ⊆ H.edgeFinset := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hKH he
    by_cases heq_card : #K.edgeFinset = #H.edgeFinset
    · have heq_edges : K.edgeFinset = H.edgeFinset :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hHK : H = K := by
        ext u v
        have hiff := Finset.ext_iff.mp heq_edges s(u, v)
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hiff
        exact hiff.symm
      subst hHK
      exact ⟨H, SimpleGraph.Coloring.mk col (fun {u v} huv => hHcol u v huv), le_refl _, hHTF, hHmax, hmin⟩
    · have hlt_card : #K.edgeFinset < #H.edgeFinset :=
        lt_of_le_of_ne (Finset.card_le_card hsub) heq_card
      have hH_le : #H.edgeFinset ≤ Fintype.card (Sym2 V) := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      obtain ⟨H', c', hHH', hH'TF, hH'max, hH'eq⟩ :=
        ih H hHTF ⟨SimpleGraph.Coloring.mk col (fun {u v} huv => hHcol u v huv)⟩ (by omega)
      exact ⟨H', c', hKH.trans hHH', hH'TF, hH'max, hH'eq⟩

end MaximalMinImbalance

section NoTwoK2Andrasfai

/-- General Chen-Jin-Koh quotient-to-Andrasfai theorem without `3δ > n`:
    any color-class-maximal 3-colorable triangle-free graph with no induced `2K_2`
    between any two color classes admits a homomorphism into `And(d)` for some `d ≥ 1`. -/
lemma hom_andrasfai_of_no_induced_twoK2_between_colors
    {V : Type} [Fintype V] (H : SimpleGraph V) (col : V → Fin 3)
    (hHTF : H.CliqueFree 3)
    (hHcol : ∀ u v : V, H.Adj u v → col u ≠ col v)
    (hHmax : ∀ u v : V, col u ≠ col v → ¬ H.Adj u v → ∃ w : V, H.Adj u w ∧ H.Adj v w)
    (hno2K2 : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
      ∀ x1 x2 y1 y2 : V, col x1 = c1 → col x2 = c1 → col y1 = c2 → col y2 = c2 →
        H.Adj x1 y1 → H.Adj x2 y2 → ¬ H.Adj x1 y2 → ¬ H.Adj x2 y1 → False) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (φ : V → Fin (3 * d - 1)),
      ∀ u v : V, H.Adj u v →
        d ≤ ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) ∧
        ((φ v).val + (3 * d - 1) - (φ u).val) % (3 * d - 1) < 2 * d := by
  classical
  let P : Fin 3 → Finset V := fun c => Finset.univ.filter (fun v => col v = c)
  by_cases hemp : ∃ c0 : Fin 3, P c0 = ∅
  · obtain ⟨c0, hc0⟩ := hemp
    refine ⟨1, le_refl 1, fun v => if col v = c0 + 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
    intro u v huv
    have hne := hHcol u v huv
    have hu : col u ≠ c0 := fun hc => Finset.notMem_empty u (hc0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hv : col v ≠ c0 := fun hc => Finset.notMem_empty v (hc0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    generalize hcu : col u = cu at hne hu ⊢; generalize hcv : col v = cv at hne hv ⊢
    fin_cases c0 <;> fin_cases cu <;> fin_cases cv <;> simp_all
  push Not at hemp
  have hP_ne : ∀ c : Fin 3, (P c).Nonempty := hemp
  have hnbhd_total : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x1) ⊆ (P c2).filter (H.Adj x2) ∨
      (P c2).filter (H.Adj x2) ⊆ (P c2).filter (H.Adj x1) := by
    intro c1 c2 hc12 x1 hx1 x2 hx2
    by_contra hnot; push Not at hnot
    obtain ⟨hs1, hs2⟩ := hnot
    obtain ⟨y1, hy1, hy1n⟩ := Finset.not_subset.mp hs1
    obtain ⟨y2, hy2, hy2n⟩ := Finset.not_subset.mp hs2
    have hy1' := Finset.mem_filter.mp hy1; have hy2' := Finset.mem_filter.mp hy2
    exact hno2K2 c1 c2 hc12 x1 x2 y1 y2
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      (Finset.mem_filter.mp hy1'.1).2 (Finset.mem_filter.mp hy2'.1).2
      hy1'.2 hy2'.2
      (fun h => hy2n (Finset.mem_filter.mpr ⟨hy2'.1, h⟩))
      (fun h => hy1n (Finset.mem_filter.mpr ⟨hy1'.1, h⟩))
  have hnbhd_eq_iff : ∀ c1 c2 c3' : Fin 3, c1 ≠ c2 → c1 ≠ c3' → c2 ≠ c3' →
      ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x1) = (P c2).filter (H.Adj x2) →
      (P c3').filter (H.Adj x1) = (P c3').filter (H.Adj x2) := by
    intro c1 c2 c3' h12 h13 h23 x1 hx1 x2 hx2 heq
    have hsub : ∀ u ∈ P c1, ∀ v ∈ P c1, (P c2).filter (H.Adj u) = (P c2).filter (H.Adj v) →
        (P c3').filter (H.Adj u) ⊆ (P c3').filter (H.Adj v) := by
      intro u hu v hv huv z hz
      have hz' := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr; refine ⟨hz'.1, ?_⟩
      by_contra hna
      have hcv : col v = c1 := (Finset.mem_filter.mp hv).2
      have hcz : col z = c3' := (Finset.mem_filter.mp hz'.1).2
      obtain ⟨y, hyv, hyz⟩ := hHmax v z (by rw [hcv, hcz]; exact h13) hna
      have hcy : col y = c2 :=
        fin3_third h13 h12 h23.symm (by rw [← hcv]; exact (hHcol v y hyv).symm)
          (by rw [← hcz]; exact (hHcol z y hyz).symm)
      have hy_in : y ∈ (P c2).filter (H.Adj v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩, hyv⟩
      rw [← huv] at hy_in
      exact not_adj_of_cliqueFree_three hHTF (Finset.mem_filter.mp hy_in).2 hyz.symm hz'.2
    exact Finset.Subset.antisymm (hsub x1 hx1 x2 hx2 heq) (hsub x2 hx2 x1 hx1 heq.symm)
  have hnbhd_opp : ∀ c1 c2 c3' : Fin 3, c1 ≠ c2 → c1 ≠ c3' → c2 ≠ c3' →
      ∀ x1 ∈ P c1, ∀ x2 ∈ P c1,
      (P c2).filter (H.Adj x2) ⊂ (P c2).filter (H.Adj x1) →
      (P c3').filter (H.Adj x1) ⊂ (P c3').filter (H.Adj x2) := by
    intro c1 c2 c3' h12 h13 h23 x1 hx1 x2 hx2 hssub
    have hsub3 : (P c3').filter (H.Adj x1) ⊆ (P c3').filter (H.Adj x2) := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr; refine ⟨hz'.1, ?_⟩
      by_contra hna
      obtain ⟨y, hy1, hy2⟩ := Finset.exists_of_ssubset hssub
      have hy1' := Finset.mem_filter.mp hy1
      have hna_y : ¬ H.Adj x2 y := fun h => hy2 (Finset.mem_filter.mpr ⟨hy1'.1, h⟩)
      have hcx2 : col x2 = c1 := (Finset.mem_filter.mp hx2).2
      have hcy : col y = c2 := (Finset.mem_filter.mp hy1'.1).2
      obtain ⟨z', hz'x2, hz'y⟩ := hHmax x2 y (by rw [hcx2, hcy]; exact h12) hna_y
      have hcz' : col z' = c3' :=
        fin3_third h12 h13 h23 (by rw [← hcx2]; exact (hHcol x2 z' hz'x2).symm)
          (by rw [← hcy]; exact (hHcol y z' hz'y).symm)
      have hna_z' : ¬ H.Adj x1 z' := fun h => not_adj_of_cliqueFree_three hHTF hy1'.2 hz'y h
      exact hno2K2 c1 c3' h13 x1 x2 z z'
        (Finset.mem_filter.mp hx1).2 hcx2 (Finset.mem_filter.mp hz'.1).2 hcz'
        hz'.2 hz'x2 hna_z' hna
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub3, fun heq => ?_⟩
    exact (Finset.ssubset_iff_subset_ne.mp hssub).2
      (hnbhd_eq_iff c1 c3' c2 h13 h12 h23.symm x1 hx1 x2 hx2 heq).symm
  let degNext : Fin 3 → V → ℕ := fun c x => #((P (c + 1)).filter (H.Adj x))
  let degSet : Fin 3 → Finset ℕ := fun c => (P c).image (degNext c)
  let sz : Fin 3 → ℕ := fun c => #(degSet c)
  have hsz_pos : ∀ c : Fin 3, 1 ≤ sz c := fun c => Finset.card_pos.mpr ((hP_ne c).image _)
  let degVal : (c : Fin 3) → Fin (sz c) → ℕ := fun c i =>
    (Finset.orderIsoOfFin (degSet c) rfl ⟨sz c - 1 - i.val, by change sz c - 1 - i.val < sz c; have := i.isLt; omega⟩).val
  have hdegVal_mem : ∀ (c : Fin 3) (i : Fin (sz c)), degVal c i ∈ degSet c := fun c i =>
    (Finset.orderIsoOfFin (degSet c) rfl ⟨sz c - 1 - i.val, by change sz c - 1 - i.val < sz c; have := i.isLt; omega⟩).property
  have hdegVal_strict : ∀ (c : Fin 3) (i j : Fin (sz c)), i < j → degVal c j < degVal c i := by
    intro c i j hij
    have hi := i.isLt; have hj := j.isLt; have hlt' := Fin.lt_def.mp hij
    exact (Finset.orderIsoOfFin (degSet c) (rfl : #(degSet c) = sz c)).strictMono
      (Fin.lt_def.mpr (show sz c - 1 - j.val < sz c - 1 - i.val by omega))
  have hex_rep : ∀ (c : Fin 3) (i : Fin (sz c)), ∃ x ∈ P c, degNext c x = degVal c i :=
    fun c i => Finset.mem_image.mp (hdegVal_mem c i)
  let rep : (c : Fin 3) → Fin (sz c) → V := fun c i => (hex_rep c i).choose
  have hrep_mem : ∀ (c : Fin 3) (i : Fin (sz c)), rep c i ∈ P c := fun c i => (hex_rep c i).choose_spec.1
  have hrep_deg : ∀ (c : Fin 3) (i : Fin (sz c)), degNext c (rep c i) = degVal c i :=
    fun c i => (hex_rep c i).choose_spec.2
  have hex_idx : ∀ (c : Fin 3) (x : V), x ∈ P c → ∃ i : Fin (sz c), degNext c x = degVal c i := by
    intro c x hx
    have hmem : degNext c x ∈ degSet c := Finset.mem_image_of_mem _ hx
    let j : Fin (sz c) := (Finset.orderIsoOfFin (degSet c) (rfl : #(degSet c) = sz c)).symm ⟨degNext c x, hmem⟩
    have hj := j.isLt
    refine ⟨⟨sz c - 1 - j.val, by omega⟩, ?_⟩
    dsimp only [degVal]
    rw [show (⟨sz c - 1 - (sz c - 1 - j.val), by omega⟩ : Fin (sz c)) = j from Fin.ext (by dsimp only; omega)]
    exact (congrArg Subtype.val ((Finset.orderIsoOfFin (degSet c) (rfl : #(degSet c) = sz c)).apply_symm_apply ⟨degNext c x, hmem⟩)).symm
  let idx : (c : Fin 3) → (x : V) → x ∈ P c → Fin (sz c) := fun c x hx => (hex_idx c x hx).choose
  have hidx_deg : ∀ (c : Fin 3) (x : V) (hx : x ∈ P c), degNext c x = degNext c (rep c (idx c x hx)) := by
    intro c x hx; rw [hrep_deg]; exact (hex_idx c x hx).choose_spec
  have hsame_deg_twin : ∀ (c : Fin 3) (x1 x2 : V), x1 ∈ P c → x2 ∈ P c →
      degNext c x1 = degNext c x2 → ∀ w : V, H.Adj x1 w ↔ H.Adj x2 w := by
    intro c x1 x2 hx1 hx2 hdeq w
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hne2 : c ≠ c + 2 := by fin_cases c <;> decide
    have hne12 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hN1 : (P (c + 1)).filter (H.Adj x1) = (P (c + 1)).filter (H.Adj x2) := by
      rcases hnbhd_total c (c + 1) hne1 x1 hx1 x2 hx2 with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (by dsimp only [degNext] at hdeq; omega)
      · exact (Finset.eq_of_subset_of_card_le hsub (by dsimp only [degNext] at hdeq; omega)).symm
    have hN2 : (P (c + 2)).filter (H.Adj x1) = (P (c + 2)).filter (H.Adj x2) :=
      hnbhd_eq_iff c (c + 1) (c + 2) hne1 hne2 hne12 x1 hx1 x2 hx2 hN1
    have hcw : col w = c ∨ col w = c + 1 ∨ col w = c + 2 := by
      generalize col w = cw; fin_cases c <;> fin_cases cw <;> simp
    rcases hcw with hc | hc | hc
    · have ha1 : ¬ H.Adj x1 w := fun h => hHcol x1 w h ((Finset.mem_filter.mp hx1).2.trans hc.symm)
      have ha2 : ¬ H.Adj x2 w := fun h => hHcol x2 w h ((Finset.mem_filter.mp hx2).2.trans hc.symm)
      exact ⟨fun h => (ha1 h).elim, fun h => (ha2 h).elim⟩
    · have hwP : w ∈ P (c + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hiff := Finset.ext_iff.mp hN1 w
      simp only [Finset.mem_filter, hwP, true_and] at hiff; exact hiff
    · have hwP : w ∈ P (c + 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hiff := Finset.ext_iff.mp hN2 w
      simp only [Finset.mem_filter, hwP, true_and] at hiff; exact hiff
  have hrep_adj_mono_right : ∀ (c : Fin 3) (j₁ j₂ : Fin (sz (c + 1))), j₁ < j₂ →
      ∀ (i : Fin (sz c)), H.Adj (rep c i) (rep (c + 1) j₁) → H.Adj (rep c i) (rep (c + 1) j₂) := by
    intro c j₁ j₂ hlt i hadj
    have hne1 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hne2 : c + 1 ≠ c := by fin_cases c <;> decide
    have hne3 : c + 2 ≠ c := by fin_cases c <;> decide
    have hdlt : degNext (c + 1) (rep (c + 1) j₂) < degNext (c + 1) (rep (c + 1) j₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict (c + 1) j₁ j₂ hlt
    have hssub : (P (c + 2)).filter (H.Adj (rep (c + 1) j₂)) ⊂ (P (c + 2)).filter (H.Adj (rep (c + 1) j₁)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq => by have := congrArg Finset.card heq; dsimp only [degNext] at hdlt; rw [show c + 1 + 1 = c + 2 by fin_cases c <;> decide] at hdlt; omega⟩
      rcases hnbhd_total (c + 1) (c + 2) hne1 (rep (c + 1) j₁) (hrep_mem _ j₁) (rep (c + 1) j₂) (hrep_mem _ j₂) with h | h
      · have := Finset.card_le_card h; dsimp only [degNext] at hdlt; rw [show c + 1 + 1 = c + 2 by fin_cases c <;> decide] at hdlt; omega
      · exact h
    have hopp := hnbhd_opp (c + 1) (c + 2) c hne1 hne2 hne3 (rep (c + 1) j₁) (hrep_mem _ j₁)
      (rep (c + 1) j₂) (hrep_mem _ j₂) hssub
    exact (Finset.mem_filter.mp (hopp.1 (Finset.mem_filter.mpr ⟨hrep_mem c i, hadj.symm⟩))).2.symm
  let thr : (c : Fin 3) → Fin (sz c) → ℕ := fun c i =>
    sz (c + 1) - #(Finset.univ.filter (fun j : Fin (sz (c + 1)) => H.Adj (rep c i) (rep (c + 1) j)))
  have hcard_ge : ∀ (N m : ℕ), m ≤ N →
      #(Finset.univ.filter (fun j' : Fin N => m ≤ j'.val)) = N - m := by
    intro N m hm
    refine (Finset.card_bij (fun (j' : Fin N) _ => j'.val - m) ?_ ?_ ?_).trans (Finset.card_range (N - m))
    · intro j' hj'; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj').2; omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; exact Fin.ext (by omega)
    · intro r hr; have hr' := Finset.mem_range.mp hr
      exact ⟨⟨m + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
  have hthr_iff : ∀ (c : Fin 3) (i : Fin (sz c)) (j : Fin (sz (c + 1))),
      H.Adj (rep c i) (rep (c + 1) j) ↔ thr c i ≤ j.val := by
    intro c i j
    set S := Finset.univ.filter (fun j' : Fin (sz (c + 1)) => H.Adj (rep c i) (rep (c + 1) j'))
    have hS_le : #S ≤ sz (c + 1) :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hS_eq : S = Finset.univ.filter (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val) := by
      have hcard_R := hcard_ge (sz (c + 1)) (sz (c + 1) - #S) (Nat.sub_le _ _)
      by_cases hsub : S ⊆ Finset.univ.filter (fun j' : Fin (sz (c + 1)) => sz (c + 1) - #S ≤ j'.val)
      · exact Finset.eq_of_subset_of_card_le hsub (by omega)
      · exfalso
        obtain ⟨j₀, hj₀S, hj₀not⟩ := Finset.not_subset.mp hsub
        have hj₀_lt : j₀.val < sz (c + 1) - #S := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀not; omega
        have hge : Finset.univ.filter (fun j' : Fin (sz (c + 1)) => j₀.val ≤ j'.val) ⊆ S := by
          intro j' hj'
          rcases eq_or_lt_of_le (Fin.le_def.mpr (Finset.mem_filter.mp hj').2) with rfl | hlt
          · exact hj₀S
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hrep_adj_mono_right c j₀ j' hlt i (Finset.mem_filter.mp hj₀S).2⟩
        have := Finset.card_le_card hge
        have := hcard_ge (sz (c + 1)) j₀.val (le_of_lt j₀.isLt)
        omega
    have hmem := Finset.ext_iff.mp hS_eq j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hthr_le : ∀ (c : Fin 3) (i : Fin (sz c)), thr c i ≤ sz (c + 1) := fun _ _ => Nat.sub_le _ _
  have hthr_sm : ∀ (c : Fin 3) (i₁ i₂ : Fin (sz c)), i₁ < i₂ → thr c i₁ < thr c i₂ := by
    intro c i₁ i₂ hlt
    have hdlt : degNext c (rep c i₂) < degNext c (rep c i₁) := by
      rw [hrep_deg, hrep_deg]; exact hdegVal_strict c i₁ i₂ hlt
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hssub : (P (c + 1)).filter (H.Adj (rep c i₂)) ⊂ (P (c + 1)).filter (H.Adj (rep c i₁)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun heq => by have := congrArg Finset.card heq; dsimp only [degNext] at hdlt; omega⟩
      rcases hnbhd_total c (c + 1) hne1 (rep c i₁) (hrep_mem c i₁) (rep c i₂) (hrep_mem c i₂) with h | h
      · have := Finset.card_le_card h; dsimp only [degNext] at hdlt; omega
      · exact h
    obtain ⟨y, hy1, hy2⟩ := Finset.exists_of_ssubset hssub
    have hy1' := Finset.mem_filter.mp hy1
    let j := idx (c + 1) y hy1'.1
    have htwin := hsame_deg_twin (c + 1) y (rep (c + 1) j) hy1'.1 (hrep_mem _ j) (hidx_deg _ y hy1'.1)
    have hadj1 : H.Adj (rep c i₁) (rep (c + 1) j) := ((htwin (rep c i₁)).mp hy1'.2.symm).symm
    have hna2 : ¬ H.Adj (rep c i₂) (rep (c + 1) j) := fun h =>
      hy2 (Finset.mem_filter.mpr ⟨hy1'.1, ((htwin (rep c i₂)).mpr h.symm).symm⟩)
    rw [hthr_iff] at hadj1 hna2; omega
  have hQ_TF : ∀ (i : Fin (sz 0)) (j : Fin (sz 1)) (k : Fin (sz 2)),
      ¬ (thr 0 i ≤ j.val ∧ thr 1 j ≤ k.val ∧ thr 2 k ≤ i.val) := by
    intro i j k ⟨ha, hb, hc⟩
    exact not_adj_of_cliqueFree_three hHTF ((hthr_iff 0 i j).mpr ha) ((hthr_iff 1 j k).mpr hb)
      ((hthr_iff 2 k i).mpr hc).symm
  have hQ_max : ∀ (c : Fin 3) (i : Fin (sz c)) (j : Fin (sz (c + 1))),
      j.val < thr c i →
      ∃ k : Fin (sz (c + 2)),
        H.Adj (rep (c + 1) j) (rep (c + 2) k) ∧ H.Adj (rep (c + 2) k) (rep c i) := by
    intro c i j hlt
    have hne1 : c ≠ c + 1 := by fin_cases c <;> decide
    have hne2 : c ≠ c + 2 := by fin_cases c <;> decide
    have hne12 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    have hna : ¬ H.Adj (rep c i) (rep (c + 1) j) := by rw [hthr_iff c i j]; omega
    have hne_col : col (rep c i) ≠ col (rep (c + 1) j) := by
      rw [(Finset.mem_filter.mp (hrep_mem c i)).2, (Finset.mem_filter.mp (hrep_mem (c + 1) j)).2]
      exact hne1
    obtain ⟨w, hwi, hwj⟩ := hHmax _ _ hne_col hna
    have hcw : col w = c + 2 := fin3_third hne1 hne2 hne12
      (by rw [← (Finset.mem_filter.mp (hrep_mem c i)).2]; exact (hHcol _ w hwi).symm)
      (by rw [← (Finset.mem_filter.mp (hrep_mem (c + 1) j)).2]; exact (hHcol _ w hwj).symm)
    have hwP : w ∈ P (c + 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcw⟩
    let k := idx (c + 2) w hwP
    have htwin := hsame_deg_twin (c + 2) w (rep (c + 2) k) hwP (hrep_mem (c + 2) k) (hidx_deg (c + 2) w hwP)
    exact ⟨k, ((htwin _).mp hwj.symm).symm, (htwin _).mp hwi.symm⟩
  obtain ⟨d, hd, φ0, φ1, φ2, h01, h12, h20⟩ := cjk_quotient_S3 (hsz_pos 0) (hsz_pos 1) (hsz_pos 2)
    (thr 0) (thr 1) (thr 2) (hthr_le 0) (hthr_le 1) (hthr_le 2)
    (hthr_sm 0) (hthr_sm 1) (hthr_sm 2) hQ_TF
    (fun i j hlt => by obtain ⟨k, h1, h2⟩ := hQ_max 0 i j hlt; exact ⟨k, (hthr_iff 1 j k).mp h1, (hthr_iff 2 k i).mp h2⟩)
    (fun j k hlt => by obtain ⟨i, h1, h2⟩ := hQ_max 1 j k hlt; exact ⟨i, (hthr_iff 0 i j).mp h2, (hthr_iff 2 k i).mp h1⟩)
    (fun k i hlt => by obtain ⟨j, h1, h2⟩ := hQ_max 2 k i hlt; exact ⟨j, (hthr_iff 0 i j).mp h1, (hthr_iff 1 j k).mp h2⟩)
  have hsym_mod : ∀ a b : Fin (3 * d - 1),
      (d ≤ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) ∧ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) < 2 * d) →
      (d ≤ (a.val + (3 * d - 1) - b.val) % (3 * d - 1) ∧ (a.val + (3 * d - 1) - b.val) % (3 * d - 1) < 2 * d) := by
    intro a b ⟨hlo, hhi⟩
    have ha := a.isLt; have hb := b.isLt
    by_cases hle : a.val ≤ b.val
    · have ha1 : (b.val + (3 * d - 1) - a.val) % (3 * d - 1) = b.val - a.val := by
        rw [show b.val + (3 * d - 1) - a.val = (b.val - a.val) + (3 * d - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (a.val + (3 * d - 1) - b.val) % (3 * d - 1) = (3 * d - 1) - (b.val - a.val) := by
        rw [show a.val + (3 * d - 1) - b.val = (3 * d - 1) - (b.val - a.val) by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    · have ha1 : (b.val + (3 * d - 1) - a.val) % (3 * d - 1) = b.val + (3 * d - 1) - a.val := Nat.mod_eq_of_lt (by omega)
      have ha2 : (a.val + (3 * d - 1) - b.val) % (3 * d - 1) = a.val - b.val := by
        rw [show a.val + (3 * d - 1) - b.val = (a.val - b.val) + (3 * d - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  let φc : (c : Fin 3) → Fin (sz c) → Fin (3 * d - 1) := fun c =>
    match c with
    | 0 => φ0
    | 1 => φ1
    | 2 => φ2
  have hmem_col : ∀ w : V, w ∈ P (col w) := fun w => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let φ : V → Fin (3 * d - 1) := fun v => φc (col v) (idx (col v) v (hmem_col v))
  refine ⟨d, hd, φ, ?_⟩
  have hstep : ∀ (c1 c2 : Fin 3), c2 = c1 + 1 → ∀ (i1 : Fin (sz c1)) (i2 : Fin (sz c2)),
      H.Adj (rep c1 i1) (rep c2 i2) →
      d ≤ ((φc c2 i2).val + (3 * d - 1) - (φc c1 i1).val) % (3 * d - 1) ∧
      ((φc c2 i2).val + (3 * d - 1) - (φc c1 i1).val) % (3 * d - 1) < 2 * d := by
    rintro c1 _ rfl i1 i2 hadj
    fin_cases c1
    · exact h01 i1 i2 ((hthr_iff 0 i1 i2).mp hadj)
    · exact h12 i1 i2 ((hthr_iff 1 i1 i2).mp hadj)
    · exact h20 i1 i2 ((hthr_iff 2 i1 i2).mp hadj)
  have hrep_adj : ∀ (u v : V), H.Adj u v →
      H.Adj (rep (col u) (idx (col u) u (hmem_col u)))
        (rep (col v) (idx (col v) v (hmem_col v))) := fun u v huv => by
    have hr1 : H.Adj (rep (col u) (idx (col u) u (hmem_col u))) v :=
      (hsame_deg_twin (col u) u (rep (col u) (idx (col u) u (hmem_col u)))
        (hmem_col u) (hrep_mem (col u) (idx (col u) u (hmem_col u)))
        (hidx_deg (col u) u (hmem_col u)) v).mp huv
    exact ((hsame_deg_twin (col v) v (rep (col v) (idx (col v) v (hmem_col v)))
      (hmem_col v) (hrep_mem (col v) (idx (col v) v (hmem_col v)))
      (hidx_deg (col v) v (hmem_col v)) (rep (col u) (idx (col u) u (hmem_col u)))).mp hr1.symm).symm
  intro u v huv
  have hne := hHcol u v huv
  have hdir : col v = col u + 1 ∨ col u = col v + 1 := by
    generalize col u = cu at hne; generalize col v = cv at hne
    fin_cases cu <;> fin_cases cv <;> first | exact (hne rfl).elim | decide
  rcases hdir with h1 | h2
  · exact hstep (col u) (col v) h1 _ _ (hrep_adj u v huv)
  · exact hsym_mod _ _ (hstep (col v) (col u) h2 _ _ (hrep_adj v u huv.symm))

end NoTwoK2Andrasfai

section MainReduction

/-- Relabel a proper 3-coloring by a permutation of `Fin 3`, preserving the sum of
    squared color-class sizes. -/
lemma perm_coloring_preserves_sq_sum
    {V : Type} [Fintype V] (c : V → Fin 3) (σ : Fin 3 ≃ Fin 3) :
    ∑ i : Fin 3, {v : V | σ (c v) = i}.ncard ^ 2 =
      ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 := by
  refine Fintype.sum_equiv σ.symm _ _ ?_
  intro i
  have hset : {v : V | σ (c v) = i} = {v : V | c v = σ.symm i} := by
    ext v; exact (Equiv.eq_symm_apply σ).symm
  rw [hset]

/-- Uniform cap-2 and degree-sum `≤ 2n` for any 3-colored `C_6` in a triangle-free 3-colored graph. -/
lemma c6_cap_two
    {V : Type} [Fintype V] (H : SimpleGraph V) (c : H.Coloring (Fin 3)) (w : Fin 6 → V)
    (hHTF : H.CliqueFree 3)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, H.Adj (w i) (w (i + 1))) :
    (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2) ∧
    ∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * Fintype.card V := by
  classical
  have hcap : ∀ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) ≤ 2 := by
    intro u
    let b : Fin 6 → ℕ := fun i => if H.Adj u (w i) then 1 else 0
    have hcard : #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) =
        b 0 + b 1 + b 2 + b 3 + b 4 + b 5 := by
      rw [Finset.card_filter, Fin.sum_univ_six]
    rw [hcard]
    have hna : ∀ i : Fin 6, b i + b (i + 1) ≤ 1 := by
      intro i; dsimp only [b]
      by_cases hi : H.Adj u (w i) <;> by_cases hj : H.Adj u (w (i + 1))
      · exact (not_adj_of_cliqueFree_three hHTF hi (hw_adj i) hj).elim
      all_goals simp [hi, hj]
    have h01 : b 0 + b 1 ≤ 1 := hna 0
    have h12 : b 1 + b 2 ≤ 1 := hna 1
    have h23 : b 2 + b 3 ≤ 1 := hna 2
    have h34 : b 3 + b 4 ≤ 1 := hna 3
    have h45 : b 4 + b 5 ≤ 1 := hna 4
    have h50 : b 5 + b 0 ≤ 1 := hna 5
    have hcol_zero : ∀ i : Fin 6, c u = c (w i) → b i = 0 := by
      intro i hc; dsimp only [b]
      rw [if_neg (fun h => c.valid h hc)]
    have hcu : c u = 0 ∨ c u = 1 ∨ c u = 2 := by
      generalize c u = cu; fin_cases cu <;> simp
    rcases hcu with hc | hc | hc
    · have := hcol_zero 0 (by rw [hw_col 0]; exact hc)
      have := hcol_zero 3 (by rw [hw_col 3]; exact hc); omega
    · have := hcol_zero 1 (by rw [hw_col 1]; exact hc)
      have := hcol_zero 4 (by rw [hw_col 4]; exact hc); omega
    · have := hcol_zero 2 (by rw [hw_col 2]; exact hc)
      have := hcol_zero 5 (by rw [hw_col 5]; exact hc); omega
  have hcap_ncard : ∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2 := by
    intro u
    rw [Set.ncard_eq_toFinset_card']
    convert hcap u using 2; ext i; simp
  refine ⟨hcap_ncard, ?_⟩
  have hdeg_eq : ∀ i : Fin 6, (H.neighborSet (w i)).ncard = #(Finset.univ.filter (H.Adj (w i))) := by
    intro i; rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
  simp_rw [hdeg_eq]
  have hswap : ∑ i : Fin 6, #(Finset.univ.filter (H.Adj (w i))) =
      ∑ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro i _; simp [H.adj_comm]
  rw [hswap]
  calc ∑ u : V, #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i)))
      ≤ ∑ _u : V, 2 := Finset.sum_le_sum (fun u _ => hcap u)
    _ = 2 * Fintype.card V := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- At the exact `3δ = n` boundary (`∀ v, n ≤ 3 * d(v)`), every vertex of the 3-colored `C_6`
    has degree `n / 3`, every vertex of `V` has `C_6`-degree exactly `2`, antipodal `C_6`-twin
    classes have equal cardinality `|T_i| = |T_{i+3}|`, every vertex in `T_i` is a full twin of
    `w i` in all of `H`, and every cross pair `X_{c,+} ↔ X_{c+1,-}` is complete bipartite. -/
lemma exact_third_boundary_c6_structure
    {V : Type} [Fintype V] (H : SimpleGraph V) (c : H.Coloring (Fin 3)) (w : Fin 6 → V)
    (hHTF : H.CliqueFree 3)
    (hHmax : ∀ u v : V, c u ≠ c v → ¬ H.Adj u v → ∃ z : V, H.Adj u z ∧ H.Adj v z)
    (hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val)
    (hw_adj : ∀ i : Fin 6, H.Adj (w i) (w (i + 1)))
    (hcap : ∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard ≤ 2)
    (hsum : ∑ i : Fin 6, (H.neighborSet (w i)).ncard ≤ 2 * Fintype.card V)
    (hge : ∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard) :
    (∀ i : Fin 6, 3 * (H.neighborSet (w i)).ncard = Fintype.card V) ∧
    (∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard = 2) ∧
    (∀ i : Fin 6,
      {u : V | H.Adj u (w (i - 1)) ∧ H.Adj u (w (i + 1))}.ncard =
        {u : V | H.Adj u (w (i + 2)) ∧ H.Adj u (w (i + 4))}.ncard) ∧
    (∀ (i : Fin 6) (u : V), H.Adj u (w (i - 1)) → H.Adj u (w (i + 1)) →
      ∀ v : V, H.Adj u v ↔ H.Adj (w i) v) ∧
    (∀ (j : Fin 6) (u v : V),
      c u = Fin.ofNat 3 j.val → H.Adj u (w (j + 1)) → H.Adj u (w (j + 4)) →
      c v = Fin.ofNat 3 (j.val + 1) → H.Adj v (w j) → H.Adj v (w (j + 3)) →
      H.Adj u v) := by
  classical
  set n := Fintype.card V
  have hdeg_eq : ∀ i : Fin 6, 3 * (H.neighborSet (w i)).ncard = n := by
    intro i
    by_contra hne
    have hgt : n < 3 * (H.neighborSet (w i)).ncard := lt_of_le_of_ne (hge (w i)) (Ne.symm hne)
    have hstrict : 6 * n < 3 * ∑ j : Fin 6, (H.neighborSet (w j)).ncard := by
      rw [Finset.mul_sum]
      calc 6 * n = ∑ _j : Fin 6, n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ < ∑ j : Fin 6, 3 * (H.neighborSet (w j)).ncard :=
          Finset.sum_lt_sum (fun j _ => hge (w j)) ⟨i, Finset.mem_univ i, hgt⟩
    omega
  have hsum_eq : ∑ i : Fin 6, (H.neighborSet (w i)).ncard = 2 * n := by
    have h3 : 3 * ∑ i : Fin 6, (H.neighborSet (w i)).ncard = 6 * n := by
      rw [Finset.mul_sum]; simp_rw [hdeg_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hswap_ncard : ∑ i : Fin 6, (H.neighborSet (w i)).ncard =
      ∑ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard := by
    have h1 : ∀ i : Fin 6, (H.neighborSet (w i)).ncard = #(Finset.univ.filter (H.Adj (w i))) := by
      intro i; rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
    have h2 : ∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard =
        #(Finset.univ.filter (fun i : Fin 6 => H.Adj u (w i))) := by
      intro u; rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp
    simp_rw [h1, h2, Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro i _; simp [H.adj_comm]
  have hdeg2 : ∀ u : V, {i : Fin 6 | H.Adj u (w i)}.ncard = 2 := by
    intro u
    by_contra hne
    have hstrict : ∑ v : V, {i : Fin 6 | H.Adj v (w i)}.ncard < 2 * n := by
      calc ∑ v : V, {i : Fin 6 | H.Adj v (w i)}.ncard
          < ∑ _v : V, 2 := Finset.sum_lt_sum (fun v _ => hcap v) ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hcap u) hne⟩
        _ = 2 * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  let T : Fin 6 → Finset V := fun k =>
    Finset.univ.filter (fun u : V => H.Adj u (w (k - 1)) ∧ H.Adj u (w (k + 1)))
  let X : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun u : V => H.Adj u (w i) ∧ H.Adj u (w (i + 3)))
  have hnbhd_decomp : ∀ i : Fin 6,
      (H.neighborSet (w i)).ncard = #(T (i - 1)) + #(T (i + 1)) + #(X i) := by
    intro i
    have hi_mm : i - 1 - 1 = i - 2 := by fin_cases i <;> decide
    have hi_mp : i - 1 + 1 = i := by fin_cases i <;> decide
    have hi_pm : i + 1 - 1 = i := by fin_cases i <;> decide
    have hi_pp : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have hN_eq : (H.neighborSet (w i)).ncard = #(Finset.univ.filter (fun u : V => H.Adj u (w i))) := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp [SimpleGraph.mem_neighborSet, H.adj_comm]
    rw [hN_eq]
    have hu_other : ∀ u : V, H.Adj u (w i) →
        (H.Adj u (w (i - 2)) ∧ ¬ H.Adj u (w (i + 2)) ∧ ¬ H.Adj u (w (i + 3))) ∨
        (H.Adj u (w (i + 2)) ∧ ¬ H.Adj u (w (i - 2)) ∧ ¬ H.Adj u (w (i + 3))) ∨
        (H.Adj u (w (i + 3)) ∧ ¬ H.Adj u (w (i - 2)) ∧ ¬ H.Adj u (w (i + 2))) := by
      intro u hui
      let S := Finset.univ.filter (fun j : Fin 6 => H.Adj u (w j))
      have hcard2 : #S = 2 := by
        have := hdeg2 u; rw [Set.ncard_eq_toFinset_card'] at this
        convert this using 2; ext j; simp [S]
      have hna_prev : ¬ H.Adj u (w (i - 1)) := fun h =>
        not_adj_of_cliqueFree_three hHTF h (by simpa using hw_adj (i - 1)) hui
      have hna_next : ¬ H.Adj u (w (i + 1)) := fun h =>
        not_adj_of_cliqueFree_three hHTF hui (hw_adj i) h
      have hsub : S ⊆ ({i, i - 2, i + 2, i + 3} : Finset (Fin 6)) := by
        intro j hj
        have huj := (Finset.mem_filter.mp hj).2
        have hcases : j = i ∨ j = i - 1 ∨ j = i + 1 ∨ j = i - 2 ∨ j = i + 2 ∨ j = i + 3 := by
          fin_cases i <;> fin_cases j <;> decide
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact (hna_prev huj).elim
        · exact (hna_next huj).elim
        · simp
        · simp
        · simp
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
      obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp (show #(S.erase i) = 1 by rw [Finset.card_erase_of_mem hiS, hcard2])
      have hj0_mem : j0 ∈ S.erase i := hj0 ▸ Finset.mem_singleton_self j0
      have hj0_ne : j0 ≠ i := (Finset.mem_erase.mp hj0_mem).1
      have hj0_adj : H.Adj u (w j0) := (Finset.mem_filter.mp (Finset.mem_erase.mp hj0_mem).2).2
      have hj0_in := hsub (Finset.mem_erase.mp hj0_mem).2
      have huniq : ∀ j : Fin 6, j ≠ i → H.Adj u (w j) → j = j0 := fun j hji huj => by
        have : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩⟩
        rwa [hj0, Finset.mem_singleton] at this
      have hne1 : i - 2 ≠ i := by fin_cases i <;> decide
      have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
      have hne3 : i + 3 ≠ i := by fin_cases i <;> decide
      have hne12 : i - 2 ≠ i + 2 := by fin_cases i <;> decide
      have hne13 : i - 2 ≠ i + 3 := by fin_cases i <;> decide
      have hne23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj0_in
      rcases hj0_in with hji | h1 | h2 | h3
      · exact (hj0_ne hji).elim
      · exact Or.inl ⟨h1 ▸ hj0_adj, fun h => hne12 (h1.symm.trans (huniq _ hne2 h).symm),
          fun h => hne13 (h1.symm.trans (huniq _ hne3 h).symm)⟩
      · exact Or.inr (Or.inl ⟨h2 ▸ hj0_adj, fun h => hne12 ((huniq _ hne1 h).trans h2),
          fun h => hne23 (h2.symm.trans (huniq _ hne3 h).symm)⟩)
      · exact Or.inr (Or.inr ⟨h3 ▸ hj0_adj, fun h => hne13 ((huniq _ hne1 h).trans h3),
          fun h => hne23 ((huniq _ hne2 h).trans h3)⟩)
    have hset_eq : Finset.univ.filter (fun u : V => H.Adj u (w i)) =
        (T (i - 1) ∪ T (i + 1)) ∪ X i := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T, X,
        hi_mm, hi_mp, hi_pm, hi_pp]
      constructor
      · intro hui
        rcases hu_other u hui with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
        · exact Or.inl (Or.inl ⟨h1, hui⟩)
        · exact Or.inl (Or.inr ⟨hui, h2⟩)
        · exact Or.inr ⟨hui, h3⟩
      · rintro ((⟨_, hui⟩ | ⟨hui, _⟩) | ⟨hui, _⟩) <;> exact hui
    have hd1 : Disjoint (T (i - 1)) (T (i + 1)) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2; have h2 := (Finset.mem_filter.mp hu2).2
      rw [hi_mm, hi_mp] at h1; rw [hi_pm, hi_pp] at h2
      rcases hu_other u h1.2 with ⟨_, hna, _⟩ | ⟨_, hna, _⟩ | ⟨_, hna, _⟩
      · exact hna h2.2
      · exact hna h1.1
      · exact hna h1.1
    have hd2 : Disjoint (T (i - 1) ∪ T (i + 1)) (X i) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hx := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with h1 | h2
      · have hm := (Finset.mem_filter.mp h1).2; rw [hi_mm, hi_mp] at hm
        rcases hu_other u hx.1 with ⟨_, _, hna⟩ | ⟨_, hna, _⟩ | ⟨_, hna, _⟩
        · exact hna hx.2
        · exact hna hm.1
        · exact hna hm.1
      · have hm := (Finset.mem_filter.mp h2).2; rw [hi_pm, hi_pp] at hm
        rcases hu_other u hx.1 with ⟨_, hna, _⟩ | ⟨_, _, hna⟩ | ⟨_, _, hna⟩
        · exact hna hm.2
        · exact hna hx.2
        · exact hna hm.2
    rw [hset_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hX_sym : ∀ i : Fin 6, X (i + 3) = X i := by
    intro i; ext u
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and,
      show i + 3 + 3 = i by fin_cases i <;> decide]
    exact and_comm
  have hpair_eq : ∀ i : Fin 6, #(T (i - 1)) + #(T (i + 1)) = #(T (i + 2)) + #(T (i + 4)) := by
    intro i
    have hd_i := hdeg_eq i; have hd_opp := hdeg_eq (i + 3)
    have hdec_i := hnbhd_decomp i; have hdec_opp := hnbhd_decomp (i + 3)
    rw [hX_sym i, show i + 3 - 1 = i + 2 by fin_cases i <;> decide,
      show i + 3 + 1 = i + 4 by fin_cases i <;> decide] at hdec_opp
    omega
  have hp0 : #(T 5) + #(T 1) = #(T 2) + #(T 4) := hpair_eq 0
  have hp1 : #(T 0) + #(T 2) = #(T 3) + #(T 5) := hpair_eq 1
  have hp2 : #(T 1) + #(T 3) = #(T 4) + #(T 0) := hpair_eq 2
  have hT03 : #(T 0) = #(T 3) := by omega
  have hT14 : #(T 1) = #(T 4) := by omega
  have hT25 : #(T 2) = #(T 5) := by omega
  have hT_eq : ∀ i : Fin 6, #(T i) = #(T (i + 3)) := fun i => by
    fin_cases i
    · exact hT03
    · exact hT14
    · exact hT25
    · exact hT03.symm
    · exact hT14.symm
    · exact hT25.symm
  have hT_sym : ∀ i : Fin 6,
      {u : V | H.Adj u (w (i - 1)) ∧ H.Adj u (w (i + 1))}.ncard =
        {u : V | H.Adj u (w (i + 2)) ∧ H.Adj u (w (i + 4))}.ncard := by
    intro i
    have hnc : ∀ k : Fin 6, {u : V | H.Adj u (w (k - 1)) ∧ H.Adj u (w (k + 1))}.ncard = #(T k) := fun k => by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp [T]
    have h1 := hnc i; have h2 := hnc (i + 3)
    rw [show i + 3 - 1 = i + 2 by fin_cases i <;> decide,
      show i + 3 + 1 = i + 4 by fin_cases i <;> decide] at h2
    rw [h1, h2]; exact hT_eq i
  -- Full-twin rigidity: every u ∈ T_i has N_H(u) ⊆ N_H(w i), hence N_H(u) = N_H(w i) since |N(u)| ≥ n/3 = |N(w i)|
  have hfull_twin : ∀ (i : Fin 6) (u : V), H.Adj u (w (i - 1)) → H.Adj u (w (i + 1)) →
      ∀ v : V, H.Adj u v ↔ H.Adj (w i) v := by
    intro i u hum hup
    have hcu : c u = c (w i) := by
      have hne1 : c (w (i - 1)) ≠ c (w (i + 1)) := by rw [hw_col, hw_col]; fin_cases i <;> decide
      have hne2 : c (w (i - 1)) ≠ c (w i) := by rw [hw_col, hw_col]; fin_cases i <;> decide
      have hne3 : c (w (i + 1)) ≠ c (w i) := by rw [hw_col, hw_col]; fin_cases i <;> decide
      exact fin3_third hne1 hne2 hne3 (c.valid hum) (c.valid hup)
    have hsub : Finset.univ.filter (H.Adj u) ⊆ Finset.univ.filter (H.Adj (w i)) := by
      intro v hv
      have huv : H.Adj u v := (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hna
      have hcv_ne : c v ≠ c (w i) := by rw [← hcu]; exact (c.valid huv).symm
      have hna_m : ¬ H.Adj v (w (i - 1)) := fun h => not_adj_of_cliqueFree_three hHTF huv.symm hum h
      have hna_p : ¬ H.Adj v (w (i + 1)) := fun h => not_adj_of_cliqueFree_three hHTF huv.symm hup h
      have hna_i : ¬ H.Adj v (w i) := fun h => hna h.symm
      have hcv_cases : c v = c (w (i + 2)) ∨ c v = c (w (i + 4)) := by
        rw [hw_col i] at hcv_ne; rw [hw_col (i + 2), hw_col (i + 4)]
        generalize c v = cv at hcv_ne ⊢
        fin_cases i <;> fin_cases cv <;>
          first | exact (hcv_ne (by decide)).elim | exact Or.inl (by decide) | exact Or.inr (by decide)
      let Sv := Finset.univ.filter (fun k : Fin 6 => H.Adj v (w k))
      have hSv_card : #Sv = 2 := by
        have := hdeg2 v; rw [Set.ncard_eq_toFinset_card'] at this
        convert this using 2; ext k; simp [Sv]
      have hno_consec : ∀ r : Fin 6, Sv ⊆ ({r, r + 1} : Finset (Fin 6)) → False := by
        intro r hsub2
        have hner : r ≠ r + 1 := by fin_cases r <;> decide
        have heq : Sv = ({r, r + 1} : Finset (Fin 6)) :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hner, hSv_card])
        have hvr : H.Adj v (w r) := (Finset.mem_filter.mp (show r ∈ Sv by rw [heq]; simp)).2
        have hvr1 : H.Adj v (w (r + 1)) := (Finset.mem_filter.mp (show r + 1 ∈ Sv by rw [heq]; simp)).2
        exact not_adj_of_cliqueFree_three hHTF hvr (hw_adj r) hvr1
      rcases hcv_cases with hcv2 | hcv4
      · have hna_2 : ¬ H.Adj v (w (i + 2)) := fun h => c.valid h hcv2
        exact hno_consec (i + 3) (fun k hk => by
          have hvk := (Finset.mem_filter.mp hk).2
          have hk_cases : k = i ∨ k = i - 1 ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 3 + 1 := by
            fin_cases i <;> fin_cases k <;> decide
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hna_i hvk).elim
          · exact (hna_m hvk).elim
          · exact (hna_p hvk).elim
          · exact (hna_2 hvk).elim
          · simp
          · simp)
      · have hna_4 : ¬ H.Adj v (w (i + 4)) := fun h => c.valid h hcv4
        exact hno_consec (i + 2) (fun k hk => by
          have hvk := (Finset.mem_filter.mp hk).2
          have hk_cases : k = i ∨ k = i - 1 ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 2 + 1 ∨ k = i + 4 := by
            fin_cases i <;> fin_cases k <;> decide
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hna_i hvk).elim
          · exact (hna_m hvk).elim
          · exact (hna_p hvk).elim
          · simp
          · simp
          · exact (hna_4 hvk).elim)
    have hcard_u : #(Finset.univ.filter (H.Adj u)) = (H.neighborSet u).ncard := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
    have hcard_wi : #(Finset.univ.filter (H.Adj (w i))) = (H.neighborSet (w i)).ncard := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
    have hge_u := hge u; have heq_wi := hdeg_eq i
    have heq_set : Finset.univ.filter (H.Adj u) = Finset.univ.filter (H.Adj (w i)) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro v
    have hiff := Finset.ext_iff.mp heq_set v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hiff
  -- Complete cross-edge rigidity: X_{c,+} ↔ X_{c+1,-} has disjoint C_6-allowed neighborhoods
  have hcross : ∀ (j : Fin 6) (u v : V),
      c u = Fin.ofNat 3 j.val → H.Adj u (w (j + 1)) → H.Adj u (w (j + 4)) →
      c v = Fin.ofNat 3 (j.val + 1) → H.Adj v (w j) → H.Adj v (w (j + 3)) →
      H.Adj u v := by
    intro j u v hcu hu1 hu4 hcv hv0 hv3
    by_contra hna
    have hcuv : c u ≠ c v := by rw [hcu, hcv]; fin_cases j <;> decide
    obtain ⟨z, huz, hvz⟩ := hHmax u v hcuv hna
    have hcz : c z = Fin.ofNat 3 (j.val + 2) := by
      have h1 : c z ≠ Fin.ofNat 3 j.val := by rw [← hcu]; exact (c.valid huz).symm
      have h2 : c z ≠ Fin.ofNat 3 (j.val + 1) := by rw [← hcv]; exact (c.valid hvz).symm
      generalize c z = cz at h1 h2 ⊢
      fin_cases j <;> fin_cases cz <;>
        first | exact (h1 (by decide)).elim | exact (h2 (by decide)).elim | decide
    have hzero : {k : Fin 6 | H.Adj z (w k)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro k hzk
      have hk_cases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 ∨ k = j + 4 ∨ k = j + 5 := by
        fin_cases j <;> fin_cases k <;> decide
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_adj_of_cliqueFree_three hHTF hvz.symm hv0 hzk
      · exact not_adj_of_cliqueFree_three hHTF huz.symm hu1 hzk
      · exact c.valid hzk (by rw [hcz, hw_col]; fin_cases j <;> decide)
      · exact not_adj_of_cliqueFree_three hHTF hvz.symm hv3 hzk
      · exact not_adj_of_cliqueFree_three hHTF huz.symm hu4 hzk
      · exact c.valid hzk (by rw [hcz, hw_col]; fin_cases j <;> decide)
    have hdegz := hdeg2 z
    rw [hzero, Set.ncard_empty] at hdegz
    omega
  exact ⟨hdeg_eq, hdeg2, hT_sym, hfull_twin, hcross⟩

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1.H1 := by
  intro hH1 hH2 V _ G hn12 heven h3col hconn _ _ _ hdeg_ge hpair _ _ _ hC4 hC5 _ hH hTF
  classical
  -- Step 1: Extend G ≤ H to a simultaneous color-class-maximal, minimum-imbalance 3-colorable TF supergraph
  obtain ⟨H, c0, hGH, hHTF, hHmax0, hHeq0⟩ :=
    exists_maximal_minImbalance_threeColorable_triangleFree G hTF h3col
  have hHH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce V').edgeSet.ncard > Fintype.card V ^ 2 := by
    intro V' hV'
    have hG := hH V' hV'
    have hsub : (G.induce V').edgeSet ⊆ (H.induce V').edgeSet :=
      SimpleGraph.edgeSet_mono (fun _ _ hadj => hGH hadj)
    have hle : (G.induce V').edgeSet.ncard ≤ (H.induce V').edgeSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hH3col : H.Colorable 3 := ⟨c0⟩
  have : Nonempty V := hconn.nonempty
  have hHconn : H.Connected :=
    ⟨fun u v => by
      obtain ⟨p⟩ := hconn.preconnected u v
      exact ⟨p.map ⟨id, fun hab => hGH hab⟩⟩⟩
  have hHdeg_mono : ∀ v : V, (G.neighborSet v).ncard ≤ (H.neighborSet v).ncard := fun v =>
    Set.ncard_le_ncard (fun w hw => hGH hw) (Set.toFinite _)
  have hHdeg_ge : ∀ v : V, Fintype.card V ≤ 25 * (H.neighborSet v).ncard := fun v => by
    have := hdeg_ge v; have := hHdeg_mono v; omega
  have hHpair : ∀ u v : V, u ≠ v →
      4 * Fintype.card V ≤ 25 * ((H.neighborSet u).ncard + (H.neighborSet v).ncard) + 3 := fun u v huv => by
    have := hpair u v huv; have := hHdeg_mono u; have := hHdeg_mono v; omega
  have hHC4 : ∃ a b d e : V, a ≠ d ∧ b ≠ e ∧ H.Adj a b ∧ H.Adj b d ∧ H.Adj d e ∧ H.Adj e a := by
    obtain ⟨a, b, d, e, h1, h2, h3, h4, h5, h6⟩ := hC4
    exact ⟨a, b, d, e, h1, h2, hGH h3, hGH h4, hGH h5, hGH h6⟩
  have hHC5 : ∃ a b d e f : V, a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f ∧ H.Adj a b ∧ H.Adj b d ∧ H.Adj d e ∧ H.Adj e f ∧ H.Adj f a := by
    obtain ⟨a, b, d, e, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hC5
    exact ⟨a, b, d, e, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      hGH h11, hGH h12, hGH h13, hGH h14, hGH h15⟩
  -- Step 2: Obtain a mandatory induced 2K_2 between two color classes (else H -> And(d))
  have hex_2K2 : ∃ (c1 c2 : Fin 3), c1 ≠ c2 ∧
      ∃ x1 x2 y1 y2 : V, c0 x1 = c1 ∧ c0 x2 = c1 ∧ c0 y1 = c2 ∧ c0 y2 = c2 ∧
        H.Adj x1 y1 ∧ H.Adj x2 y2 ∧ ¬ H.Adj x1 y2 ∧ ¬ H.Adj x2 y1 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨d, hd, φ, hφ⟩ := hom_andrasfai_of_no_induced_twoK2_between_colors H (fun v => c0 v)
      hHTF (fun u v huv => c0.valid huv) hHmax0
      (fun c1 c2 hc12 x1 x2 y1 y2 h1 h2 h3 h4 h5 h6 h7 h8 =>
        h8 (hnone c1 c2 hc12 x1 x2 y1 y2 h1 h2 h3 h4 h5 h6 h7))
    exact not_hom_andrasfai H hHH (fun K hKTF hKH => five_mul_edges_lt_sq K hKTF hKH) d hd φ hφ
  obtain ⟨c1, c2, hc12, x1, x2, y1, y2, hcx1, hcx2, hcy1, hcy2, h11, h22, h12, h21⟩ := hex_2K2
  obtain ⟨z1, hz1x, hz1y⟩ := hHmax0 x1 y2 (by rw [hcx1, hcy2]; exact hc12) h12
  obtain ⟨z2, hz2x, hz2y⟩ := hHmax0 x2 y1 (by rw [hcx2, hcy1]; exact hc12) h21
  let c3' : Fin 3 := 0 - c1 - c2
  have hc13 : c1 ≠ c3' := by dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
  have hc23 : c2 ≠ c3' := by dsimp only [c3']; fin_cases c1 <;> fin_cases c2 <;> first | exact (hc12 rfl).elim | decide
  have hcz1 : c0 z1 = c3' := fin3_third hc12 hc13 hc23
    (by rw [← hcx1]; exact (c0.valid hz1x).symm) (by rw [← hcy2]; exact (c0.valid hz1y).symm)
  have hcz2 : c0 z2 = c3' := fin3_third hc12 hc13 hc23
    (by rw [← hcx2]; exact (c0.valid hz2x).symm) (by rw [← hcy1]; exact (c0.valid hz2y).symm)
  -- Relabel Fin 3 so c1 ↦ 0, c2 ↦ 1, c3' ↦ 2
  let σfun : Fin 3 → Fin 3 := fun x => if x = c1 then 0 else if x = c2 then 1 else 2
  let σinv : Fin 3 → Fin 3 := fun x => if x = 0 then c1 else if x = 1 then c2 else c3'
  have hσ_left : Function.LeftInverse σinv σfun := by
    intro x; dsimp only [σfun, σinv, c3']
    fin_cases c1 <;> fin_cases c2 <;> fin_cases x <;> first | exact (hc12 rfl).elim | decide
  have hσ_right : Function.RightInverse σinv σfun := by
    intro x; dsimp only [σfun, σinv, c3']
    fin_cases c1 <;> fin_cases c2 <;> fin_cases x <;> first | exact (hc12 rfl).elim | decide
  let σ : Fin 3 ≃ Fin 3 := ⟨σfun, σinv, hσ_left, hσ_right⟩
  let c : H.Coloring (Fin 3) := SimpleGraph.Coloring.mk (fun v => σ (c0 v))
    (fun {u v} huv heq => c0.valid huv (σ.injective heq))
  have hHmax : ∀ u v : V, c u ≠ c v → ¬ H.Adj u v → ∃ z : V, H.Adj u z ∧ H.Adj v z :=
    fun u v hne hna => hHmax0 u v (fun heq => hne (congrArg σ heq)) hna
  have hHeq : ∀ c' : H.Coloring (Fin 3),
      ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2 ≤
        ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2 := fun c' =>
    calc ∑ i : Fin 3, {v : V | c v = i}.ncard ^ 2
        = ∑ i : Fin 3, {v : V | c0 v = i}.ncard ^ 2 := perm_coloring_preserves_sq_sum (fun v => c0 v) σ
      _ ≤ ∑ i : Fin 3, {v : V | c' v = i}.ncard ^ 2 := hHeq0 c'
  let w : Fin 6 → V := ![x1, y1, z2, x2, y2, z1]
  have hw_col : ∀ i : Fin 6, c (w i) = Fin.ofNat 3 i.val := by
    intro i; fin_cases i
    · change σ (c0 x1) = 0; rw [hcx1]; simp [σ, σfun]
    · change σ (c0 y1) = 1; rw [hcy1]; simp [σ, σfun, hc12.symm]
    · change σ (c0 z2) = 2; rw [hcz2]; simp [σ, σfun, hc13.symm, hc23.symm]
    · change σ (c0 x2) = 0; rw [hcx2]; simp [σ, σfun]
    · change σ (c0 y2) = 1; rw [hcy2]; simp [σ, σfun, hc12.symm]
    · change σ (c0 z1) = 2; rw [hcz1]; simp [σ, σfun, hc13.symm, hc23.symm]
  have hw_adj : ∀ i : Fin 6, H.Adj (w i) (w (i + 1)) := by
    intro i; fin_cases i
    · exact h11
    · exact hz2y
    · exact hz2x.symm
    · exact h22
    · exact hz1y
    · exact hz1x.symm
  obtain ⟨hcap, hsum⟩ := c6_cap_two H c w hHTF hw_col hw_adj
  -- Step 3: Split on the exact 3δ = n boundary (H1) vs strict 3δ < n (H2)
  by_cases hge : ∀ v : V, Fintype.card V ≤ 3 * (H.neighborSet v).ncard
  · obtain ⟨hdeg_eq, hdeg2, hT_sym, hfull_twin, hcross⟩ :=
      exact_third_boundary_c6_structure H c w hHTF hHmax hw_col hw_adj hcap hsum hge
    have hdiv3 : 3 ∣ Fintype.card V := ⟨(H.neighborSet (w 0)).ncard, (hdeg_eq 0).symm⟩
    have hdiv2 : 2 ∣ Fintype.card V := even_iff_two_dvd.mp heven
    have hdiv6 : 6 ∣ Fintype.card V := by
      rcases hdiv2 with ⟨k2, hk2⟩; rcases hdiv3 with ⟨k3, hk3⟩
      exact ⟨k2 - k3, by omega⟩
    exact hH1 V H c w hn12 hdiv6 hHconn hHmax hHeq hw_col hw_adj hge hdeg_eq hdeg2 hT_sym
      hfull_twin hcross
      (three_col_edges_gt H hHTF hH3col hHH)
      (five_hundred_thousand_mul_edges_lt H hHTF hHH)
      (five_mul_indep_lt_two_mul_card H hHTF hHH)
      (bipartite_del_gt H hHTF hHH)
      (three_col_class_gt H hHTF hHH)
      hHC4 hHC5 hHH hHTF
  · push Not at hge
    exact hH2 V H c w hn12 heven hHconn hHmax hHeq hw_col hw_adj hcap hsum hge
      (three_col_edges_gt H hHTF hH3col hHH)
      (five_hundred_thousand_mul_edges_lt H hHTF hHH)
      (five_mul_indep_lt_two_mul_card H hHTF hHH)
      hHdeg_ge hHpair
      (bipartite_del_gt H hHTF hHH)
      (three_col_class_gt H hHTF hHH)
      hHC4 hHC5 hHH hHTF

end MainReduction

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H1_R1
