import OMAStatements.S_arxiv_2611_12951

open OMA.S_arxiv_2611_12951

namespace OMA.P_arxiv_2611_12951

def p {n : ℕ} (u v : Fin n) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 3) ∨
    (u.val = 3 ∧ v.val = 0) ∨ (u.val = 1 ∧ v.val = 0)

def q {n : ℕ} (u v : Fin n) : Prop :=
  (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) ∨ (u.val = 1 ∧ v.val = 0)

section DigraphBasics

variable {V : Type*}

lemma walk_append {D : StrictDigraph V} {m l : ℕ} {u w v : V}
    (h1 : WalkLen D m u w) (h2 : WalkLen D l w v) : WalkLen D (m + l) u v := by
  induction l generalizing v with
  | zero =>
    change w = v at h2
    subst h2
    simpa using h1
  | succ l ih =>
    rcases h2 with ⟨x, hwx, hxv⟩
    exact ⟨x, ih hwx, hxv⟩


lemma walk_prefix {D : StrictDigraph V} {m : ℕ} {u v : V} (hw : WalkLen D m u v) :
    ∀ i ≤ m, ∃ w, WalkLen D i u w ∧ WalkLen D (m - i) w v := by
  induction m generalizing v with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact ⟨v, hw, rfl⟩
  | succ m ih =>
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨v, hw, by simp [WalkLen]⟩
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      rcases hw with ⟨x, hux, hxv⟩
      rcases ih hux i him with ⟨w, huw, hwx⟩
      refine ⟨w, huw, ?_⟩
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub]
      exact ⟨x, hwx, hxv⟩

lemma dist_spec {D : StrictDigraph V} (h : IsStrong D) (u v : V) :
    WalkLen D (dist D h u v) u v := by
  classical
  unfold S_arxiv_2611_12951.dist
  exact Nat.find_spec (h u v)

lemma dist_le_of_walk {D : StrictDigraph V} (h : IsStrong D) {m : ℕ} {u v : V}
    (hw : WalkLen D m u v) : dist D h u v ≤ m := by
  classical
  unfold S_arxiv_2611_12951.dist
  exact Nat.find_min' (h u v) hw

lemma dist_self {D : StrictDigraph V} (h : IsStrong D) (u : V) :
    dist D h u u = 0 :=
  Nat.eq_zero_of_le_zero (dist_le_of_walk h rfl)

lemma dist_eq_zero_iff {D : StrictDigraph V} (h : IsStrong D) (u v : V) :
    dist D h u v = 0 ↔ u = v := by
  constructor
  · intro h0
    have hw := dist_spec h u v
    rw [h0] at hw
    exact hw
  · rintro rfl
    exact dist_self h u

lemma dist_triangle_adj {D : StrictDigraph V} (h : IsStrong D) {u w v : V}
    (ha : D.adj w v) : dist D h u v ≤ dist D h u w + 1 :=
  dist_le_of_walk h ⟨w, dist_spec h u w, ha⟩


lemma le_ecc {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D) (u v : V) :
    dist D h u v ≤ ecc D h u :=
  Finset.le_sup (f := dist D h u) (Finset.mem_univ v)

lemma ecc_le_iff {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D) (u : V) (m : ℕ) :
    ecc D h u ≤ m ↔ ∀ v, dist D h u v ≤ m := by
  unfold ecc
  simp [Finset.sup_le_iff]

lemma le_diam {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D) (u : V) :
    ecc D h u ≤ diam D h :=
  Finset.le_sup (f := ecc D h) (Finset.mem_univ u)

lemma diam_le_iff {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D) (m : ℕ) :
    diam D h ≤ m ↔ ∀ u, ecc D h u ≤ m := by
  unfold diam
  simp [Finset.sup_le_iff]

lemma exists_dist_eq_ecc {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D) (v : V) :
    ∃ z : V, dist D h v z = ecc D h v := by
  have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  rcases Finset.exists_mem_eq_sup Finset.univ hne (dist D h v) with ⟨z, _, hz⟩
  exact ⟨z, hz.symm⟩

lemma exists_dist_eq {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D) (v : V)
    {i : ℕ} (hi : i ≤ ecc D h v) : ∃ x : V, dist D h v x = i := by
  rcases exists_dist_eq_ecc h v with ⟨z, hz⟩
  have hw := dist_spec h v z
  rw [hz] at hw
  rcases walk_prefix hw i hi with ⟨x, hvx, hxz⟩
  refine ⟨x, le_antisymm (dist_le_of_walk h hvx) ?_⟩
  by_contra hlt
  push Not at hlt
  have hwalk := walk_append (dist_spec h v x) hxz
  have hle := dist_le_of_walk h hwalk
  rw [hz] at hle
  omega

lemma ecc_pos_of_card_ge_two {V : Type*} [Fintype V] {D : StrictDigraph V} (h : IsStrong D)
    (hn : 2 ≤ Fintype.card V) (v : V) : 1 ≤ ecc D h v := by
  have hne : ∃ u : V, u ≠ v := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      have : Finset.univ ⊆ ({v} : Finset V) := fun x _ => Finset.mem_singleton.mpr (hall x)
      simpa using Finset.card_le_card this
    omega
  rcases hne with ⟨u, huv⟩
  have hpos : 1 ≤ dist D h v u := by
    by_contra h0
    have hd0 : dist D h v u = 0 := by omega
    rw [dist_eq_zero_iff] at hd0
    exact huv hd0.symm
  exact le_trans hpos (le_ecc h v u)

end DigraphBasics

section EulerianBounds

variable {V : Type*} [Fintype V]

lemma outDeg_eq (D : StrictDigraph V) (v : V) [DecidablePred (D.adj v)] :
    outDeg D v = (Finset.univ.filter (D.adj v)).card := by
  unfold outDeg
  congr 1
  ext w
  simp

lemma inDeg_eq (D : StrictDigraph V) (v : V) [DecidablePred (fun w => D.adj w v)] :
    inDeg D v = (Finset.univ.filter (fun w => D.adj w v)).card := by
  unfold inDeg
  congr 1
  ext w
  simp

lemma outDeg_eq_sum (D : StrictDigraph V) (v : V) [DecidablePred (D.adj v)] :
    outDeg D v = ∑ w : V, if D.adj v w then 1 else 0 := by
  rw [outDeg_eq, Finset.card_filter]

lemma inDeg_eq_sum (D : StrictDigraph V) (v : V) [DecidablePred (fun w => D.adj w v)] :
    inDeg D v = ∑ w : V, if D.adj w v then 1 else 0 := by
  rw [inDeg_eq, Finset.card_filter]

noncomputable def arcCount (D : StrictDigraph V) (A B : Finset V) : ℕ := by
  classical
  exact ∑ u ∈ A, ∑ w ∈ B, if D.adj u w then 1 else 0

omit [Fintype V] in
lemma arcCount_eq (D : StrictDigraph V) [DecidableRel D.adj] (A B : Finset V) :
    arcCount D A B = ∑ u ∈ A, ∑ w ∈ B, if D.adj u w then 1 else 0 := by
  unfold arcCount
  congr 1
  ext u
  congr 1
  ext w
  split_ifs <;> rfl

omit [Fintype V] in
lemma arcCount_union_right (D : StrictDigraph V) [DecidableEq V] (A B C : Finset V)
    (hd : Disjoint B C) :
    arcCount D A (B ∪ C) = arcCount D A B + arcCount D A C := by
  classical
  simp only [arcCount_eq]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Finset.sum_union hd

omit [Fintype V] in
lemma arcCount_mono_left (D : StrictDigraph V) {A A' B : Finset V} (hA : A ⊆ A') :
    arcCount D A B ≤ arcCount D A' B := by
  classical
  simp only [arcCount_eq]
  exact Finset.sum_le_sum_of_subset hA

omit [Fintype V] in
lemma arcCount_le_mul (D : StrictDigraph V) (A B : Finset V) :
    arcCount D A B ≤ A.card * B.card := by
  classical
  rw [arcCount_eq]
  calc ∑ u ∈ A, ∑ w ∈ B, (if D.adj u w then 1 else 0)
      ≤ ∑ _u ∈ A, ∑ _w ∈ B, (1 : ℕ) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
        split_ifs <;> omega
    _ = A.card * B.card := by simp

/-- Lemma 2.1: In an Eulerian digraph, `m(A, Aᶜ) = m(Aᶜ, A)` for every `A ⊆ V`. -/
lemma eulerian_cut_balance (D : StrictDigraph V) (hE : IsEulerian D) [DecidableEq V]
    (A : Finset V) : arcCount D A Aᶜ = arcCount D Aᶜ A := by
  classical
  have hsum : ∑ v ∈ A, outDeg D v = ∑ v ∈ A, inDeg D v :=
    Finset.sum_congr rfl fun v _ => hE.2 v
  have hout : ∑ v ∈ A, outDeg D v = arcCount D A A + arcCount D A Aᶜ := by
    simp only [outDeg_eq_sum, arcCount_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hunion : (Finset.univ : Finset V) = A ∪ Aᶜ := (Finset.union_compl A).symm
    rw [hunion, Finset.sum_union disjoint_compl_right]
  have hin : ∑ v ∈ A, inDeg D v = arcCount D A A + arcCount D Aᶜ A := by
    simp only [inDeg_eq_sum, arcCount_eq]
    have hsplit : ∑ v ∈ A, ∑ w : V, (if D.adj w v then 1 else 0) =
        (∑ v ∈ A, ∑ w ∈ A, if D.adj w v then 1 else 0) +
        (∑ v ∈ A, ∑ w ∈ Aᶜ, if D.adj w v then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hunion : (Finset.univ : Finset V) = A ∪ Aᶜ := (Finset.union_compl A).symm
      rw [hunion, Finset.sum_union disjoint_compl_right]
    rw [hsplit]
    congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_comm
  omega

noncomputable def layer (D : StrictDigraph V) (h : IsStrong D) (v : V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun x => dist D h v x = i

noncomputable def layerLe (D : StrictDigraph V) (h : IsStrong D) (v : V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun x => dist D h v x ≤ i

noncomputable def layerGe (D : StrictDigraph V) (h : IsStrong D) (v : V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun x => i ≤ dist D h v x

lemma layer_card_pos (D : StrictDigraph V) (h : IsStrong D) (v : V)
    {i : ℕ} (hi : i ≤ ecc D h v) : 1 ≤ (layer D h v i).card := by
  rcases exists_dist_eq h v hi with ⟨x, hx⟩
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩



lemma arcCount_le_to_ge (D : StrictDigraph V) (h : IsStrong D) (v : V) {i : ℕ} (hi : 1 ≤ i) :
    arcCount D (layerLe D h v (i - 1)) (layerGe D h v i) ≤
      (layer D h v (i - 1)).card * (layer D h v i).card := by
  classical
  have hsub : arcCount D (layerLe D h v (i - 1)) (layerGe D h v i) =
      arcCount D (layer D h v (i - 1)) (layer D h v i) := by
    simp only [arcCount_eq]
    have hL : layer D h v (i - 1) ⊆ layerLe D h v (i - 1) := by
      intro x hx
      simp only [layer, layerLe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    have hR : layer D h v i ⊆ layerGe D h v i := by
      intro x hx
      simp only [layer, layerGe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    symm
    calc ∑ x ∈ layer D h v (i - 1), ∑ y ∈ layer D h v i, (if D.adj x y then 1 else 0)
        = ∑ x ∈ layer D h v (i - 1), ∑ y ∈ layerGe D h v i, (if D.adj x y then 1 else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.sum_subset hR fun y hy hynot => ?_
          simp only [layerGe, layer, Finset.mem_filter, Finset.mem_univ, true_and] at hy hynot
          split_ifs with ha
          · exfalso
            have htri := dist_triangle_adj h (u := v) ha
            omega
          · rfl
      _ = ∑ x ∈ layerLe D h v (i - 1), ∑ y ∈ layerGe D h v i, (if D.adj x y then 1 else 0) := by
          refine Finset.sum_subset hL fun x hx hxnot => ?_
          simp only [layerLe, layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxnot
          refine Finset.sum_eq_zero fun y hy => ?_
          simp only [layerGe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          split_ifs with ha
          · exfalso
            have htri := dist_triangle_adj h (u := v) ha
            omega
          · rfl
  rw [hsub]
  exact arcCount_le_mul D _ _

lemma arcCount_layer_back (D : StrictDigraph V) (hE : IsEulerian D) (v : V)
    {i : ℕ} (hi : 1 ≤ i) :
    arcCount D (layer D hE.1 v i) (layerLe D hE.1 v (i - 1)) ≤
      (layer D hE.1 v (i - 1)).card * (layer D hE.1 v i).card := by
  classical
  have hsub : layer D hE.1 v i ⊆ layerGe D hE.1 v i := by
    intro x hx
    simp only [layer, layerGe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  have hcompl : (layerLe D hE.1 v (i - 1))ᶜ = layerGe D hE.1 v i := by
    ext x
    simp only [Finset.mem_compl, layerLe, layerGe, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  calc arcCount D (layer D hE.1 v i) (layerLe D hE.1 v (i - 1))
      ≤ arcCount D (layerGe D hE.1 v i) (layerLe D hE.1 v (i - 1)) := arcCount_mono_left D hsub
    _ = arcCount D (layerLe D hE.1 v (i - 1))ᶜ (layerLe D hE.1 v (i - 1)) := by rw [hcompl]
    _ = arcCount D (layerLe D hE.1 v (i - 1)) (layerLe D hE.1 v (i - 1))ᶜ :=
        (eulerian_cut_balance D hE _).symm
    _ = arcCount D (layerLe D hE.1 v (i - 1)) (layerGe D hE.1 v i) := by rw [hcompl]
    _ ≤ (layer D hE.1 v (i - 1)).card * (layer D hE.1 v i).card := arcCount_le_to_ge D hE.1 v hi

/-- Lemma 3.1: For `1 ≤ i ≤ ecc(v)`, `n_{i-1} + n_i + n_{i+1} ≥ δ + 1`. -/
lemma lemma_triple (D : StrictDigraph V) (hE : IsEulerian D) {δ : ℕ} (hδ : HasMinDeg D δ)
    (v : V) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ ecc D hE.1 v) :
    δ + 1 ≤ (layer D hE.1 v (i - 1)).card + (layer D hE.1 v i).card +
      (layer D hE.1 v (i + 1)).card := by
  classical
  set A := layer D hE.1 v i
  set B := layer D hE.1 v (i + 1)
  have hApos : 1 ≤ A.card := layer_card_pos D hE.1 v hik
  have hsum_ge : δ * A.card ≤ ∑ u ∈ A, outDeg D u := by
    calc δ * A.card = ∑ _u ∈ A, δ := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ A, outDeg D u := Finset.sum_le_sum fun u _ => (hδ u).1
  have hsum_eq : ∑ u ∈ A, outDeg D u =
      arcCount D A (layerLe D hE.1 v (i - 1)) + arcCount D A (A ∪ B) := by
    have hdisj : Disjoint (layerLe D hE.1 v (i - 1)) (A ∪ B) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [layerLe, A, B, layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx1 hx2
      omega
    rw [← arcCount_union_right D A _ _ hdisj]
    simp only [outDeg_eq_sum, arcCount_eq]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [A, layer, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hwnot => ?_
    split_ifs with ha
    · exfalso
      have htri := dist_triangle_adj hE.1 (u := v) ha
      apply hwnot
      simp only [Finset.mem_union, layerLe, A, B, layer, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    · rfl
  have hback := arcCount_layer_back D hE v hi1
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A, B, layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    omega
  have hfwd : arcCount D A (A ∪ B) ≤ A.card * (A.card + B.card - 1) := by
    rw [arcCount_eq]
    calc ∑ u ∈ A, ∑ w ∈ A ∪ B, (if D.adj u w then 1 else 0)
        ≤ ∑ _u ∈ A, (A.card + B.card - 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huAB : u ∈ A ∪ B := Finset.mem_union_left B hu
          have hcardAB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisjAB
          have herase : ((A ∪ B).erase u).card = A.card + B.card - 1 := by
            rw [Finset.card_erase_of_mem huAB, hcardAB]
          calc ∑ w ∈ A ∪ B, (if D.adj u w then 1 else 0)
              = ∑ w ∈ (A ∪ B).erase u, (if D.adj u w then 1 else 0) := by
                symm
                refine Finset.sum_subset (Finset.erase_subset u (A ∪ B)) fun w hw hwn => ?_
                have hwu : w = u := by
                  by_contra hne
                  exact hwn (Finset.mem_erase.mpr ⟨hne, hw⟩)
                subst hwu
                simp [D.loopless]
            _ ≤ ∑ _w ∈ (A ∪ B).erase u, (1 : ℕ) :=
                Finset.sum_le_sum fun w _ => by split_ifs <;> omega
            _ = A.card + B.card - 1 := by simp [herase]
      _ = A.card * (A.card + B.card - 1) := by simp
  have hcomb : A.card * δ ≤
      A.card * ((layer D hE.1 v (i - 1)).card + A.card + B.card - 1) := by
    change arcCount D A (layerLe D hE.1 v (i - 1)) ≤ (layer D hE.1 v (i - 1)).card * A.card at hback
    have h1 : 1 ≤ A.card + B.card := by omega
    have h2 : (layer D hE.1 v (i - 1)).card * A.card + A.card * (A.card + B.card - 1) =
        A.card * ((layer D hE.1 v (i - 1)).card + A.card + B.card - 1) := by
      zify [h1, show 1 ≤ (layer D hE.1 v (i - 1)).card + A.card + B.card by omega]
      ring
    have hcomm : A.card * δ = δ * A.card := Nat.mul_comm _ _
    omega
  have hdiv : δ ≤ (layer D hE.1 v (i - 1)).card + A.card + B.card - 1 :=
    Nat.le_of_mul_le_mul_left hcomb (by omega)
  omega

lemma sum_layers_le_card (D : StrictDigraph V) (h : IsStrong D) (v : V) (m : ℕ) :
    ∑ i ∈ Finset.range m, (layer D h v i).card ≤ Fintype.card V := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (layer D h v) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact hij (hxi.symm.trans hxj)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

/-- Lemma 3.2: For every vertex `v`, `(δ + 1) * ecc(v) < 3 * n`. -/
lemma lemma_ecc_bound (D : StrictDigraph V) (hE : IsEulerian D) {δ : ℕ} (hδ : HasMinDeg D δ)
    (hn : 2 ≤ Fintype.card V) (v : V) :
    (δ + 1) * ecc D hE.1 v < 3 * Fintype.card V := by
  set k := ecc D hE.1 v
  set n := Fintype.card V
  have hk1 : 1 ≤ k := ecc_pos_of_card_ge_two hE.1 hn v
  set q := (k + 1) / 3
  set r := (k + 1) % 3
  have hqr : k + 1 = 3 * q + r := by omega
  have hr3 : r < 3 := Nat.mod_lt _ (by omega)
  have htriple : ∀ j < q, δ + 1 ≤
      (layer D hE.1 v (3 * j)).card + (layer D hE.1 v (3 * j + 1)).card +
      (layer D hE.1 v (3 * j + 2)).card := by
    intro j hj
    have h1 : 1 ≤ 3 * j + 1 := by omega
    have h2 : 3 * j + 1 ≤ k := by omega
    have hL := lemma_triple D hE hδ v h1 h2
    simpa [Nat.add_sub_cancel] using hL
  have hblocks : q * (δ + 1) ≤ ∑ i ∈ Finset.range (3 * q), (layer D hE.1 v i).card := by
    have hsum_block : ∑ i ∈ Finset.range (3 * q), (layer D hE.1 v i).card =
        ∑ j ∈ Finset.range q, ((layer D hE.1 v (3 * j)).card +
          (layer D hE.1 v (3 * j + 1)).card + (layer D hE.1 v (3 * j + 2)).card) := by
      clear htriple
      induction q with
      | zero => simp
      | succ q ih =>
        have h3 : 3 * (q + 1) = 3 * q + 3 := by omega
        rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        omega
    rw [hsum_block]
    calc q * (δ + 1) = ∑ _j ∈ Finset.range q, (δ + 1) := by simp
      _ ≤ ∑ j ∈ Finset.range q, _ :=
        Finset.sum_le_sum fun j hj => htriple j (Finset.mem_range.mp hj)
  have htot : ∑ i ∈ Finset.range (k + 1), (layer D hE.1 v i).card ≤ n :=
    sum_layers_le_card D hE.1 v (k + 1)
  have hrem_split : ∑ i ∈ Finset.range (k + 1), (layer D hE.1 v i).card =
      (∑ i ∈ Finset.range (3 * q), (layer D hE.1 v i).card) +
      (∑ i ∈ Finset.Ico (3 * q) (k + 1), (layer D hE.1 v i).card) := by
    have hle : 3 * q ≤ k + 1 := by omega
    rw [Finset.sum_range_add_sum_Ico _ hle]
  interval_cases r
  · have hq : q * (δ + 1) ≤ n := by omega
    have hmul : (δ + 1) * (3 * q) ≤ 3 * n := by nlinarith
    have hk_eq : k = 3 * q - 1 := by omega
    have hqpos : 1 ≤ q := by omega
    nlinarith
  · have hlast : 1 ≤ (layer D hE.1 v k).card := layer_card_pos D hE.1 v (le_refl k)
    have hIco : ∑ i ∈ Finset.Ico (3 * q) (k + 1), (layer D hE.1 v i).card =
        (layer D hE.1 v k).card := by
      have h1 : 3 * q = k := by omega
      rw [h1]
      simp
    have hq : q * (δ + 1) + 1 ≤ n := by omega
    nlinarith
  · have hlast2 : δ + 1 ≤ (layer D hE.1 v (k - 1)).card + (layer D hE.1 v k).card := by
      have hL := lemma_triple D hE hδ v hk1 (le_refl k)
      have hemp : (layer D hE.1 v (k + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hle := le_ecc hE.1 v x
        omega
      omega
    have hIco : ∑ i ∈ Finset.Ico (3 * q) (k + 1), (layer D hE.1 v i).card =
        (layer D hE.1 v (k - 1)).card + (layer D hE.1 v k).card := by
      have h1 : 3 * q = k - 1 := by omega
      have h2 : k + 1 = (k - 1) + 2 := by omega
      rw [h1, h2, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
      have h3 : k - 1 + 1 = k := by omega
      rw [h3]
    have hq : (q + 1) * (δ + 1) ≤ n := by nlinarith
    nlinarith

/-- Theorem 1: `avec(D) < 3n / (δ + 1)` for every Eulerian digraph of order `n ≥ 2`. -/
theorem thm1 (V : Type) [Fintype V] (D : StrictDigraph V) (hE : IsEulerian D) (δ : ℕ)
    (hn : 2 ≤ Fintype.card V) (hδ : HasMinDeg D δ) :
    avec D hE.1 < 3 * (Fintype.card V : ℚ) / ((δ : ℚ) + 1) := by
  have hsum : (δ + 1) * ∑ v : V, ecc D hE.1 v < Fintype.card V * (3 * Fintype.card V) := by
    rw [Finset.mul_sum]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    calc ∑ v : V, (δ + 1) * ecc D hE.1 v
        < ∑ _v : V, (3 * Fintype.card V) :=
          Finset.sum_lt_sum_of_nonempty hne fun v _ => lemma_ecc_bound D hE hδ hn v
      _ = Fintype.card V * (3 * Fintype.card V) := by simp
  have hsumQ : ((δ : ℚ) + 1) * (∑ v : V, (ecc D hE.1 v : ℚ)) <
      (Fintype.card V : ℚ) * (3 * (Fintype.card V : ℚ)) := by
    exact_mod_cast hsum
  unfold avec
  have hnQ : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hdQ : (0 : ℚ) < (δ : ℚ) + 1 := by positivity
  rw [div_lt_div_iff₀ hnQ hdQ]
  linarith

omit [Fintype V] in
lemma walk_bipartite_parity {D : StrictDigraph V} {col : V → Bool}
    (hcol : ∀ u w, D.adj u w → col u ≠ col w) :
    ∀ {m : ℕ} {u v : V}, WalkLen D m u v →
      col v = if m % 2 = 0 then col u else !col u := by
  intro m
  induction m with
  | zero =>
    intro u v hw
    change u = v at hw
    subst hw
    simp
  | succ m ih =>
    intro u v hw
    rcases hw with ⟨w, huw, hwv⟩
    have h1 := ih huw
    have hne := hcol w v hwv
    have hflip : col v = !col w := by
      cases hc1 : col w <;> cases hc2 : col v <;> simp_all
    rw [hflip, h1]
    by_cases hm : m % 2 = 0
    · have hsucc : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hsucc]
    · have hsucc : (m + 1) % 2 = 0 := by omega
      simp [hm, hsucc]

lemma bipartite_no_intra_layer (D : StrictDigraph V) (h : IsStrong D) (hB : IsBipartite D)
    (v : V) (i : ℕ) {x y : V} (hx : x ∈ layer D h v i) (hy : y ∈ layer D h v i) :
    ¬ D.adj x y := by
  rcases hB with ⟨col, hcol⟩
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hcx := walk_bipartite_parity hcol (hx ▸ dist_spec h v x)
  have hcy := walk_bipartite_parity hcol (hy ▸ dist_spec h v y)
  intro ha
  exact hcol x y ha (hcx.trans hcy.symm)

/-- Lemma 5.1: For a bipartite Eulerian digraph and `1 ≤ i ≤ ecc(v)`, `n_{i-1} + n_{i+1} ≥ δ`. -/
lemma lemma_bip (D : StrictDigraph V) (hE : IsEulerian D) (hB : IsBipartite D)
    {δ : ℕ} (hδ : HasMinDeg D δ) (v : V) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ ecc D hE.1 v) :
    δ ≤ (layer D hE.1 v (i - 1)).card + (layer D hE.1 v (i + 1)).card := by
  classical
  set A := layer D hE.1 v i
  set B := layer D hE.1 v (i + 1)
  have hApos : 1 ≤ A.card := layer_card_pos D hE.1 v hik
  have hsum_ge : δ * A.card ≤ ∑ u ∈ A, outDeg D u := by
    calc δ * A.card = ∑ _u ∈ A, δ := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ A, outDeg D u := Finset.sum_le_sum fun u _ => (hδ u).1
  have hsum_eq : ∑ u ∈ A, outDeg D u =
      arcCount D A (layerLe D hE.1 v (i - 1)) + arcCount D A B := by
    have hdisj : Disjoint (layerLe D hE.1 v (i - 1)) B := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [layerLe, B, layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega
    rw [← arcCount_union_right D A _ _ hdisj]
    simp only [outDeg_eq_sum, arcCount_eq]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := hu
    simp only [A, layer, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hwnot => ?_
    split_ifs with ha
    · exfalso
      have htri := dist_triangle_adj hE.1 (u := v) ha
      by_cases hwi : dist D hE.1 v w = i
      · exact bipartite_no_intra_layer D hE.1 hB v i hu'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwi⟩) ha
      · apply hwnot
        simp only [Finset.mem_union, layerLe, B, layer, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
    · rfl
  have hback := arcCount_layer_back D hE v hi1
  change arcCount D A (layerLe D hE.1 v (i - 1)) ≤ (layer D hE.1 v (i - 1)).card * A.card at hback
  have hfwd : arcCount D A B ≤ A.card * B.card := arcCount_le_mul D A B
  have hcomb : A.card * δ ≤ A.card * ((layer D hE.1 v (i - 1)).card + B.card) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- Lemma 5.2: For every vertex `v` of a bipartite Eulerian digraph, `δ * ecc(v) < 2n + 2δ`. -/
lemma lemma_bipecc_bound (D : StrictDigraph V) (hE : IsEulerian D) (hB : IsBipartite D)
    {δ : ℕ} (hδ : HasMinDeg D δ) (hδ1 : 1 ≤ δ) (hn : 2 ≤ Fintype.card V) (v : V) :
    δ * ecc D hE.1 v < 2 * Fintype.card V + 2 * δ := by
  set k := ecc D hE.1 v
  set n := Fintype.card V
  have hk1 : 1 ≤ k := ecc_pos_of_card_ge_two hE.1 hn v
  set q := (k + 1) / 4
  set r := (k + 1) % 4
  have hqr : k + 1 = 4 * q + r := by omega
  have hr4 : r < 4 := Nat.mod_lt _ (by omega)
  have hquad : ∀ j < q, 2 * δ ≤
      (layer D hE.1 v (4 * j)).card + (layer D hE.1 v (4 * j + 1)).card +
      (layer D hE.1 v (4 * j + 2)).card + (layer D hE.1 v (4 * j + 3)).card := by
    intro j hj
    have hL1 := lemma_bip D hE hB hδ v (i := 4 * j + 1) (by omega) (by omega)
    have hL2 := lemma_bip D hE hB hδ v (i := 4 * j + 2) (by omega) (by omega)
    have hs1 : 4 * j + 1 - 1 = 4 * j := by omega
    have hs2 : 4 * j + 2 - 1 = 4 * j + 1 := by omega
    have hs3 : 4 * j + 1 + 1 = 4 * j + 2 := by omega
    have hs4 : 4 * j + 2 + 1 = 4 * j + 3 := by omega
    rw [hs1, hs3] at hL1
    rw [hs2, hs4] at hL2
    omega
  have hblocks : 2 * δ * q ≤ ∑ i ∈ Finset.range (4 * q), (layer D hE.1 v i).card := by
    have hsum_block : ∑ i ∈ Finset.range (4 * q), (layer D hE.1 v i).card =
        ∑ j ∈ Finset.range q, ((layer D hE.1 v (4 * j)).card +
          (layer D hE.1 v (4 * j + 1)).card + (layer D hE.1 v (4 * j + 2)).card +
          (layer D hE.1 v (4 * j + 3)).card) := by
      clear hquad
      induction q with
      | zero => simp
      | succ q ih =>
        have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
        rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        omega
    rw [hsum_block]
    calc 2 * δ * q = ∑ _j ∈ Finset.range q, (2 * δ) := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ Finset.range q, _ :=
        Finset.sum_le_sum fun j hj => hquad j (Finset.mem_range.mp hj)
  have hrem : r ≤ ∑ i ∈ Finset.Ico (4 * q) (k + 1), (layer D hE.1 v i).card := by
    calc r = (Finset.Ico (4 * q) (k + 1)).card := by simp; omega
      _ = ∑ _i ∈ Finset.Ico (4 * q) (k + 1), (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ Finset.Ico (4 * q) (k + 1), (layer D hE.1 v i).card := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact layer_card_pos D hE.1 v (by omega)
  have htot : ∑ i ∈ Finset.range (k + 1), (layer D hE.1 v i).card ≤ n :=
    sum_layers_le_card D hE.1 v (k + 1)
  have hsplit : ∑ i ∈ Finset.range (k + 1), (layer D hE.1 v i).card =
      (∑ i ∈ Finset.range (4 * q), (layer D hE.1 v i).card) +
      (∑ i ∈ Finset.Ico (4 * q) (k + 1), (layer D hE.1 v i).card) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  have hn_ge : 2 * δ * q + r ≤ n := by omega
  have hkey : δ * (k + 1) < 2 * n + 3 * δ := by
    have hmul : δ * (k + 1) = 4 * δ * q + δ * r := by
      rw [hqr]
      ring
    interval_cases r <;> nlinarith
  nlinarith

/-- Theorem 2: `avec(D) < 2n / δ + 2` for every bipartite Eulerian digraph of order `n ≥ 2`. -/
theorem thm2 (V : Type) [Fintype V] (D : StrictDigraph V) (hE : IsEulerian D) (δ : ℕ)
    (hn : 2 ≤ Fintype.card V) (hδ1 : 1 ≤ δ) (hB : IsBipartite D) (hδ : HasMinDeg D δ) :
    avec D hE.1 < 2 * (Fintype.card V : ℚ) / (δ : ℚ) + 2 := by
  have hsum : δ * ∑ v : V, ecc D hE.1 v < Fintype.card V * (2 * Fintype.card V + 2 * δ) := by
    rw [Finset.mul_sum]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
    calc ∑ v : V, δ * ecc D hE.1 v
        < ∑ _v : V, (2 * Fintype.card V + 2 * δ) :=
          Finset.sum_lt_sum_of_nonempty hne fun v _ => lemma_bipecc_bound D hE hB hδ hδ1 hn v
      _ = Fintype.card V * (2 * Fintype.card V + 2 * δ) := by simp
  have hsumQ : (δ : ℚ) * (∑ v : V, (ecc D hE.1 v : ℚ)) <
      (Fintype.card V : ℚ) * (2 * (Fintype.card V : ℚ) + 2 * (δ : ℚ)) := by
    exact_mod_cast hsum
  unfold avec
  have hnQ : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hdQ : (0 : ℚ) < (δ : ℚ) := by exact_mod_cast (show 0 < δ by omega)
  have hrhs : 2 * (Fintype.card V : ℚ) / (δ : ℚ) + 2 =
      (2 * (Fintype.card V : ℚ) + 2 * (δ : ℚ)) / (δ : ℚ) := by
    field_simp
  rw [hrhs, div_lt_div_iff₀ hnQ hdQ]
  linarith

end EulerianBounds

section Sharpness1

/-- Extremal Eulerian digraph `D_{δ,k}` on `Fin k × Fin (δ + 2)`. -/
def adj1 (δ k : ℕ) (x y : Fin k × Fin (δ + 2)) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2 ∧
    ¬ ((x.2.val = 0 ∧ y.2.val = 1) ∨
       (x.2.val = 1 ∧ y.2.val = 2) ∨
       (x.2.val = 2 ∧ y.2.val = 0) ∨
       (x.2.val = 1 ∧ y.2.val = 0))) ∨
  (y.1.val = (x.1.val + 1) % k ∧ x.2.val = 1 ∧ y.2.val = 0)

def D1 (δ k : ℕ) : StrictDigraph (Fin k × Fin (δ + 2)) where
  adj := adj1 δ k
  loopless x h := by
    rcases h with ⟨_, hne, _⟩ | ⟨_, h1, h0⟩
    · exact hne rfl
    · omega

def pos1 {δ : ℕ} (u : Fin (δ + 2)) : ℤ :=
  if u.val = 0 then 0 else if u.val = 1 then 2 else 1

lemma pos1_step {δ k : ℕ} {x y : Fin k × Fin (δ + 2)} (h : (D1 δ k).adj x y) :
    (y.1 = x.1 ∧ pos1 y.2 ≤ pos1 x.2 + 1) ∨
    (y.1.val = (x.1.val + 1) % k ∧ pos1 x.2 = 2 ∧ pos1 y.2 = 0) := by
  rcases h with ⟨heq, _, hforb⟩ | ⟨hstep, hx1, hy0⟩
  · left
    refine ⟨heq.symm, ?_⟩
    unfold pos1
    split_ifs <;> omega
  · right
    refine ⟨hstep, ?_, ?_⟩ <;> simp [pos1, hx1, hy0]

lemma walk1_potential {δ k : ℕ} (_hk : 2 ≤ k) {L : ℕ} {x y : Fin k × Fin (δ + 2)}
    (hw : WalkLen (D1 δ k) L x y) :
    ∃ B : ℤ, B % (k : ℤ) = (y.1.val : ℤ) ∧ (x.1.val : ℤ) ≤ B ∧
      3 * B + pos1 y.2 ≤ 3 * (x.1.val : ℤ) + pos1 x.2 + (L : ℤ) := by
  induction L generalizing y with
  | zero =>
    change x = y at hw
    subst hw
    refine ⟨(x.1.val : ℤ), ?_, le_refl _, by omega⟩
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.1.isLt)
  | succ L ih =>
    rcases hw with ⟨w, hxw, hwy⟩
    rcases ih hxw with ⟨B, hBmod, hBge, hBineq⟩
    rcases pos1_step hwy with ⟨hyw, hpos⟩ | ⟨hstep, hpw, hpy⟩
    · refine ⟨B, ?_, hBge, by omega⟩
      rw [hyw]
      exact hBmod
    · refine ⟨B + 1, ?_, by omega, by omega⟩
      calc (B + 1) % (k : ℤ) = (B % (k : ℤ) + 1 % (k : ℤ)) % (k : ℤ) := Int.add_emod _ _ _
        _ = ((w.1.val : ℤ) % (k : ℤ) + 1 % (k : ℤ)) % (k : ℤ) := by
            rw [hBmod, ← Int.emod_eq_of_lt (a := (w.1.val : ℤ)) (b := (k : ℤ)) (by omega)
              (by exact_mod_cast w.1.isLt), Int.emod_emod]
        _ = ((w.1.val : ℤ) + 1) % (k : ℤ) := (Int.add_emod _ _ _).symm
        _ = (y.1.val : ℤ) := by
            rw [hstep]
            exact_mod_cast rfl

lemma walk1_to_b {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin k) (u : Fin (δ + 2)) :
    WalkLen (D1 δ k) (2 - pos1 u).toNat (i, u) (i, ⟨1, by omega⟩) := by
  by_cases h1 : u.val = 1
  · have hu : u = ⟨1, by omega⟩ := Fin.ext h1
    rw [hu]
    simp [pos1, WalkLen]
  · by_cases h0 : u.val = 0
    · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
      rw [hu]
      have hp : (2 - pos1 (⟨0, by omega⟩ : Fin (δ + 2))).toNat = 2 := by simp [pos1]
      rw [hp]
      refine ⟨(i, ⟨2, by omega⟩), ⟨(i, ⟨0, by omega⟩), rfl, ?_⟩, ?_⟩
      · left; exact ⟨rfl, (by intro h; cases h), (by dsimp only; omega)⟩
      · left; exact ⟨rfl, (by intro h; cases h), (by dsimp only; omega)⟩
    · have hp : (2 - pos1 u).toNat = 1 := by simp [pos1, h0, h1]
      rw [hp]
      refine ⟨(i, u), rfl, ?_⟩
      left
      refine ⟨rfl, fun h => h1 (congrArg Fin.val h), by dsimp only; omega⟩

lemma walk1_from_a {δ k : ℕ} (hδ : 2 ≤ δ) (j : Fin k) (v : Fin (δ + 2)) :
    WalkLen (D1 δ k) (pos1 v).toNat (j, ⟨0, by omega⟩) (j, v) := by
  by_cases h0 : v.val = 0
  · have hv : v = ⟨0, by omega⟩ := Fin.ext h0
    rw [hv]
    simp [pos1, WalkLen]
  · by_cases h1 : v.val = 1
    · have hv : v = ⟨1, by omega⟩ := Fin.ext h1
      rw [hv]
      have hp : (pos1 (⟨1, by omega⟩ : Fin (δ + 2))).toNat = 2 := by simp [pos1]
      rw [hp]
      refine ⟨(j, ⟨2, by omega⟩), ⟨(j, ⟨0, by omega⟩), rfl, ?_⟩, ?_⟩
      · left; exact ⟨rfl, (by intro h; cases h), (by dsimp only; omega)⟩
      · left; exact ⟨rfl, (by intro h; cases h), (by dsimp only; omega)⟩
    · have hp : (pos1 v).toNat = 1 := by simp [pos1, h0, h1]
      rw [hp]
      refine ⟨(j, ⟨0, by omega⟩), rfl, ?_⟩
      left
      refine ⟨rfl, fun h => h0 (congrArg Fin.val h).symm, by dsimp only; omega⟩

lemma walk1_blocks {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (i : Fin k) :
    ∀ t ≥ 1, WalkLen (D1 δ k) (3 * t - 2) (i, ⟨1, by omega⟩)
      (⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨(i, ⟨1, by omega⟩), rfl, ?_⟩
      right
      exact ⟨rfl, rfl, rfl⟩
    · have ht1 : 1 ≤ t := by omega
      have hprev := ih ht1
      set j : Fin k := ⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩
      have hstep1 : WalkLen (D1 δ k) 2 (j, ⟨0, by omega⟩) (j, ⟨1, by omega⟩) := by
        have h := walk1_to_b (k := k) hδ j ⟨0, by omega⟩
        simpa [pos1] using h
      have hstep2 : WalkLen (D1 δ k) 1 (j, ⟨1, by omega⟩)
          (⟨(i.val + (t + 1)) % k, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) := by
        refine ⟨(j, ⟨1, by omega⟩), rfl, ?_⟩
        right
        refine ⟨?_, rfl, rfl⟩
        show (i.val + (t + 1)) % k = ((i.val + t) % k + 1) % k
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      have htot := walk_append (walk_append hprev hstep1) hstep2
      have hlen : 3 * t - 2 + 2 + 1 = 3 * (t + 1) - 2 := by omega
      rwa [hlen] at htot

lemma walk1_same_block {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin k) (u v : Fin (δ + 2)) :
    ∃ m ≤ 2, WalkLen (D1 δ k) m (i, u) (i, v) := by
  by_cases huv : u = v
  · subst huv; exact ⟨0, by omega, rfl⟩
  · by_cases ha : (D1 δ k).adj (i, u) (i, v)
    · exact ⟨1, by omega, ⟨(i, u), rfl, ha⟩⟩
    · have hu3 : u.val < 3 := by
        by_contra hge
        apply ha; left; exact ⟨rfl, huv, by dsimp only; omega⟩
      have hv3 : v.val < 3 := by
        by_contra hge
        apply ha; left; exact ⟨rfl, huv, by dsimp only; omega⟩
      refine ⟨2, by omega, ⟨(i, ⟨3, by omega⟩), ⟨(i, u), rfl, ?_⟩, ?_⟩⟩
      · left; exact ⟨rfl, fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
          by dsimp only; omega⟩
      · left; exact ⟨rfl, fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
          by dsimp only; omega⟩

lemma D1_strong {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) : IsStrong (D1 δ k) := by
  intro x y
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    rcases walk1_same_block hδ i u v with ⟨m, _, hw⟩
    exact ⟨m, hw⟩
  · set t := (j.val + k - i.val) % k
    have ht1 : 1 ≤ t := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi := i.isLt
      have hj := j.isLt
      by_cases hlt : i.val < j.val
      · have : j.val + k - i.val = k + (j.val - i.val) := by omega
        rw [show t = (j.val + k - i.val) % k from rfl, this, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · have : j.val + k - i.val < k := by omega
        rw [show t = (j.val + k - i.val) % k from rfl, Nat.mod_eq_of_lt this]
        omega
    have hjt : (⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
      ext
      have hi := i.isLt
      have hj := j.isLt
      show (i.val + (j.val + k - i.val) % k) % k = j.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : i.val + (j.val + k - i.val) = j.val + k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h1 := walk1_to_b (k := k) hδ i u
    have h2 := walk1_blocks hδ hk i t ht1
    rw [hjt] at h2
    have h3 := walk1_from_a (k := k) hδ j v
    exact ⟨_, walk_append (walk_append h1 h2) h3⟩

lemma card_filter_fin_compl_2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (Finset.univ.filter (fun v : Fin n => v ≠ a ∧ v ≠ b)).card = n - 2 := by
  have heq : Finset.univ.filter (fun v : Fin n => v ≠ a ∧ v ≠ b) =
      (Finset.univ \ ({a, b} : Finset (Fin n))) := by
    ext v; simp
  rw [heq]
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hab_card : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

lemma card_filter_fin_compl_3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ.filter (fun v : Fin n => v ≠ a ∧ v ≠ b ∧ v ≠ c)).card = n - 3 := by
  have heq : Finset.univ.filter (fun v : Fin n => v ≠ a ∧ v ≠ b ∧ v ≠ c) =
      (Finset.univ \ ({a, b, c} : Finset (Fin n))) := by
    ext v; simp
  rw [heq]
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have habc_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

lemma card_filter_fin_compl_1 {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (fun v : Fin n => v ≠ a)).card = n - 1 := by
  have heq : Finset.univ.filter (fun v : Fin n => v ≠ a) = Finset.univ.erase a := by
    ext v; simp
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

lemma D1_outDeg {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (x : Fin k × Fin (δ + 2)) :
    outDeg (D1 δ k) x = if x.2.val < 3 then δ else δ + 1 := by
  classical
  rcases x with ⟨i, u⟩
  rw [outDeg_eq_sum, Fintype.sum_prod_type]
  have hneq : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    have hi := i.isLt
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hdisj : ∀ j : Fin k, ∀ v : Fin (δ + 2),
      (if (D1 δ k).adj (i, u) (j, v) then (1 : ℕ) else 0) =
      (if i = j ∧ u ≠ v ∧ ¬ q u v then 1 else 0) +
      (if j.val = (i.val + 1) % k ∧ u.val = 1 ∧ v.val = 0 then 1 else 0) := by
    intro j v
    show (if adj1 δ k (i, u) (j, v) then 1 else 0) = _
    unfold adj1
    by_cases h1 : i = j
    · subst h1
      have h2 : ¬ (i.val = (i.val + 1) % k) := fun heq => hneq (Fin.ext heq.symm)
      simp [q.eq_def, h2]
    · simp [q.eq_def, h1]
  simp_rw [hdisj, Finset.sum_add_distrib]
  have hintra : (∑ j : Fin k, ∑ v : Fin (δ + 2),
      if i = j ∧ u ≠ v ∧ ¬ q u v then (1 : ℕ) else 0) =
      (Finset.univ.filter fun v : Fin (δ + 2) => u ≠ v ∧ ¬ q u v).card := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => by simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinter : (∑ j : Fin k, ∑ v : Fin (δ + 2),
      if j.val = (i.val + 1) % k ∧ u.val = 1 ∧ v.val = 0 then (1 : ℕ) else 0) =
      if u.val = 1 then 1 else 0 := by
    set j1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single j1]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (δ + 2))]
      · simp [j1]
      · intro v _ hv0
        have : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hjj1
      refine Finset.sum_eq_zero fun v _ => ?_
      have : j.val ≠ (i.val + 1) % k := fun h => hjj1 (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hintra, hinter]
  set f0 : Fin (δ + 2) := ⟨0, by omega⟩
  set f1 : Fin (δ + 2) := ⟨1, by omega⟩
  set f2 : Fin (δ + 2) := ⟨2, by omega⟩
  by_cases hu0 : u.val = 0
  · have hfilt : (Finset.univ.filter fun v : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
        Finset.univ.filter fun v : Fin (δ + 2) => v ≠ f0 ∧ v ≠ f1 := by
      ext v; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0, f1]
      omega
    rw [hfilt, card_filter_fin_compl_2 f0 f1 (by simp [f0, f1])]
    simp [hu0]
  · by_cases hu1 : u.val = 1
    · have hfilt : (Finset.univ.filter fun v : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
          Finset.univ.filter fun v : Fin (δ + 2) => v ≠ f0 ∧ v ≠ f1 ∧ v ≠ f2 := by
        ext v; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0, f1,
          f2]; omega
      rw [hfilt, card_filter_fin_compl_3 f0 f1 f2 (by simp [f0, f1]) (by simp [f0, f2])
        (by simp [f1, f2])]
      simp [hu1]; omega
    · by_cases hu2 : u.val = 2
      · have hfilt : (Finset.univ.filter fun v : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
            Finset.univ.filter fun v : Fin (δ + 2) => v ≠ f0 ∧ v ≠ f2 := by
          ext v; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0,
            f2]; omega
        rw [hfilt, card_filter_fin_compl_2 f0 f2 (by simp [f0, f2])]
        simp [hu2]
      · have hge3 : ¬ (u.val < 3) := by omega
        have hfilt : (Finset.univ.filter fun v : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
            Finset.univ.filter fun v : Fin (δ + 2) => v ≠ u := by
          ext v; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          omega
        rw [hfilt, card_filter_fin_compl_1 u]
        simp [hu1, hge3]

lemma D1_inDeg {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (y : Fin k × Fin (δ + 2)) :
    inDeg (D1 δ k) y = if y.2.val < 3 then δ else δ + 1 := by
  classical
  rcases y with ⟨j, v⟩
  rw [inDeg_eq_sum, Fintype.sum_prod_type]
  set iprev : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_iff : ∀ i : Fin k, j.val = (i.val + 1) % k ↔ i = iprev := by
    intro i
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro h
      ext
      show i.val = (j.val + k - 1) % k
      by_cases hlast : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at h
        rw [h]
        have : i.val + 1 + k - 1 = i.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hik : i.val + 1 = k := by omega
        rw [hik, Nat.mod_self] at h
        rw [h]
        have : 0 + k - 1 = k - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro rfl
      show j.val = ((j.val + k - 1) % k + 1) % k
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j.val + k - 1 + 1 = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hneq : iprev ≠ j := by
    intro h
    have h1 := (hprev_iff j).mpr h.symm
    have hj := j.isLt
    by_cases hlast : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at h1; omega
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hdisj : ∀ i : Fin k, ∀ u : Fin (δ + 2),
      (if (D1 δ k).adj (i, u) (j, v) then (1 : ℕ) else 0) =
      (if i = j ∧ u ≠ v ∧ ¬ q u v then 1 else 0) +
      (if i = iprev ∧ u.val = 1 ∧ v.val = 0 then 1 else 0) := by
    intro i u
    show (if adj1 δ k (i, u) (j, v) then 1 else 0) = _
    unfold adj1
    rw [hprev_iff i]
    by_cases h1 : i = j
    · subst h1
      simp [q.eq_def, Ne.symm hneq]
    · simp [q.eq_def, h1]
  simp_rw [hdisj, Finset.sum_add_distrib]
  have hintra : (∑ i : Fin k, ∑ u : Fin (δ + 2),
      if i = j ∧ u ≠ v ∧ ¬ q u v then (1 : ℕ) else 0) =
      (Finset.univ.filter fun u : Fin (δ + 2) => u ≠ v ∧ ¬ q u v).card := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => by simp
    · intro i _ hij
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hinter : (∑ i : Fin k, ∑ u : Fin (δ + 2),
      if i = iprev ∧ u.val = 1 ∧ v.val = 0 then (1 : ℕ) else 0) =
      if v.val = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single iprev]
    · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (δ + 2))]
      · simp
      · intro u _ hu1
        have : u.val ≠ 1 := fun h => hu1 (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hintra, hinter]
  set f0 : Fin (δ + 2) := ⟨0, by omega⟩
  set f1 : Fin (δ + 2) := ⟨1, by omega⟩
  set f2 : Fin (δ + 2) := ⟨2, by omega⟩
  by_cases hv0 : v.val = 0
  · have hfilt : (Finset.univ.filter fun u : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
        Finset.univ.filter fun u : Fin (δ + 2) => u ≠ f0 ∧ u ≠ f1 ∧ u ≠ f2 := by
      ext u; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0, f1,
        f2]; omega
    rw [hfilt, card_filter_fin_compl_3 f0 f1 f2 (by simp [f0, f1]) (by simp [f0, f2])
      (by simp [f1, f2])]
    simp [hv0]; omega
  · by_cases hv1 : v.val = 1
    · have hfilt : (Finset.univ.filter fun u : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
          Finset.univ.filter fun u : Fin (δ + 2) => u ≠ f0 ∧ u ≠ f1 := by
        ext u; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0, f1]
        omega
      rw [hfilt, card_filter_fin_compl_2 f0 f1 (by simp [f0, f1])]
      simp [hv1]
    · by_cases hv2 : v.val = 2
      · have hfilt : (Finset.univ.filter fun u : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
            Finset.univ.filter fun u : Fin (δ + 2) => u ≠ f1 ∧ u ≠ f2 := by
          ext u; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f1,
            f2]; omega
        rw [hfilt, card_filter_fin_compl_2 f1 f2 (by simp [f1, f2])]
        simp [hv2]
      · have hge3 : ¬ (v.val < 3) := by omega
        have hfilt : (Finset.univ.filter fun u : Fin (δ + 2) => u ≠ v ∧ ¬ q u v) =
            Finset.univ.filter fun u : Fin (δ + 2) => u ≠ v := by
          ext u; simp only [q.eq_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          omega
        rw [hfilt, card_filter_fin_compl_1 v]
        simp [hv0, hge3]

lemma D1_ecc {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (hS : IsStrong (D1 δ k))
    (x : Fin k × Fin (δ + 2)) :
    ecc (D1 δ k) hS x = (2 - pos1 x.2).toNat + 3 * k - 3 := by
  rcases x with ⟨i, u⟩
  apply le_antisymm
  · rw [ecc_le_iff]
    rintro ⟨j, v⟩
    by_cases hij : i = j
    · subst hij
      rcases walk1_same_block hδ i u v with ⟨m, hm, hw⟩
      have hd := dist_le_of_walk hS hw
      have hp : 0 ≤ pos1 u ∧ pos1 u ≤ 2 := by unfold pos1; split_ifs <;> omega
      omega
    · set t := (j.val + k - i.val) % k
      have ht1 : 1 ≤ t := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi := i.isLt
        have hj := j.isLt
        by_cases hlt : i.val < j.val
        · have : j.val + k - i.val = k + (j.val - i.val) := by omega
          rw [show t = (j.val + k - i.val) % k from rfl, this, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · have : j.val + k - i.val < k := by omega
          rw [show t = (j.val + k - i.val) % k from rfl, Nat.mod_eq_of_lt this]
          omega
      have htk : t ≤ k - 1 := by
        have := Nat.mod_lt (j.val + k - i.val) (show 0 < k by omega)
        omega
      have hjt : (⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
        ext
        have hi := i.isLt
        have hj := j.isLt
        show (i.val + (j.val + k - i.val) % k) % k = j.val
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i.val + (j.val + k - i.val) = j.val + k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have h1 := walk1_to_b (k := k) hδ i u
      have h2 := walk1_blocks hδ hk i t ht1
      rw [hjt] at h2
      have h3 := walk1_from_a (k := k) hδ j v
      have hd := dist_le_of_walk hS (walk_append (walk_append h1 h2) h3)
      have hpu : 0 ≤ pos1 u ∧ pos1 u ≤ 2 := by unfold pos1; split_ifs <;> omega
      have hpv : 0 ≤ pos1 v ∧ pos1 v ≤ 2 := by unfold pos1; split_ifs <;> omega
      dsimp only
      omega
  · set jprev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    set target : Fin k × Fin (δ + 2) := (jprev, ⟨1, by omega⟩)
    have hle : dist (D1 δ k) hS (i, u) target ≤ ecc (D1 δ k) hS (i, u) := le_ecc hS (i, u) target
    have hw := dist_spec hS (i, u) target
    rcases walk1_potential hk hw with ⟨B, hBmod, hBge, hBineq⟩
    dsimp only at hBge hBineq
    have hdiff_mod : (B - (i.val : ℤ)) % (k : ℤ) = (k : ℤ) - 1 := by
      have hi := i.isLt
      have h1 : (jprev.val : ℤ) = ((i.val : ℤ) + (k : ℤ) - 1) % (k : ℤ) := by
        show (((i.val + k - 1) % k : ℕ) : ℤ) = _
        zify [show 1 ≤ i.val + k by omega]
      calc (B - (i.val : ℤ)) % (k : ℤ)
          = (B % (k : ℤ) - (i.val : ℤ) % (k : ℤ)) % (k : ℤ) := Int.sub_emod _ _ _
        _ = ((((i.val : ℤ) + (k : ℤ) - 1) % (k : ℤ)) - (i.val : ℤ) % (k : ℤ)) % (k : ℤ) := by
            rw [hBmod]; exact congrArg (fun z => (z - (i.val : ℤ) % (k : ℤ)) % (k : ℤ)) h1
        _ = (((i.val : ℤ) + (k : ℤ) - 1) - (i.val : ℤ)) % (k : ℤ) := (Int.sub_emod _ _ _).symm
        _ = ((k : ℤ) - 1) % (k : ℤ) := by ring_nf
        _ = (k : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hBdiff : (k : ℤ) - 1 ≤ B - (i.val : ℤ) := by
      by_contra hlt
      push Not at hlt
      have heq : (B - (i.val : ℤ)) % (k : ℤ) = B - (i.val : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hpt : pos1 target.2 = 2 := by simp [target, pos1]
    rw [hpt] at hBineq
    have hpu : 0 ≤ pos1 u ∧ pos1 u ≤ 2 := by unfold pos1; split_ifs <;> omega
    dsimp only
    omega

/-- Propositions 4.1 & 4.2: Sharpness construction `D_{δ,k}` for Theorem 1. -/
theorem sharp1 (δ k : ℕ) (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (D : StrictDigraph V) (hE : IsEulerian D),
      Fintype.card V = k * (δ + 2) ∧ HasMinDeg D δ ∧
      diam D hE.1 = 3 * k - 1 ∧
      avec D hE.1 = 3 * (k : ℚ) - 2 ∧
      avec D hE.1 = 3 * (Fintype.card V : ℚ) / ((δ : ℚ) + 2) - 2 := by
  have hS : IsStrong (D1 δ k) := D1_strong hδ hk
  have hE : IsEulerian (D1 δ k) := ⟨hS, fun x => by rw [D1_outDeg hδ hk, D1_inDeg hδ hk]⟩
  have hsum_blk : ∀ i : Fin k, ∑ u : Fin (δ + 2), ecc (D1 δ k) hE.1 (i, u) =
      (δ + 2) * (3 * k - 2) := by
    intro i
    have hpt : ∀ u : Fin (δ + 2),
        ecc (D1 δ k) hE.1 (i, u) + (if u.val = 1 then 1 else 0) =
        (3 * k - 2) + (if u.val = 0 then 1 else 0) := by
      intro u
      rw [D1_ecc hδ hk hS (i, u)]
      dsimp only
      unfold pos1
      split_ifs <;> omega
    have hsum_eq :
        ∑ u : Fin (δ + 2), (ecc (D1 δ k) hE.1 (i, u) + (if u.val = 1 then 1 else 0)) =
        ∑ u : Fin (δ + 2), ((3 * k - 2) + (if u.val = 0 then 1 else 0)) :=
      Finset.sum_congr rfl fun u _ => hpt u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_eq
    have h1 : (∑ u : Fin (δ + 2), if u.val = 1 then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (δ + 2))]
      · simp
      · intro u _ hu; have : u.val ≠ 1 := fun h => hu (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h0 : (∑ u : Fin (δ + 2), if u.val = 0 then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (δ + 2))]
      · simp
      · intro u _ hu; have : u.val ≠ 0 := fun h => hu (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    omega
  have hsum_all : ∑ x : Fin k × Fin (δ + 2), ecc (D1 δ k) hE.1 x =
      k * ((δ + 2) * (3 * k - 2)) := by
    rw [Fintype.sum_prod_type]
    simp [hsum_blk]
  have havec1 : avec (D1 δ k) hE.1 = 3 * (k : ℚ) - 2 := by
    unfold avec
    have hcast : (∑ x : Fin k × Fin (δ + 2), (ecc (D1 δ k) hE.1 x : ℚ)) =
        (k : ℚ) * ((δ : ℚ) + 2) * (3 * (k : ℚ) - 2) := by
      rw [← Nat.cast_sum, hsum_all]
      push_cast [show 2 ≤ 3 * k by omega]
      ring
    rw [hcast]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hne : (k : ℚ) * ((δ : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hne]
  refine ⟨Fin k × Fin (δ + 2), inferInstance, D1 δ k, hE, ?_, ?_, ?_, havec1, ?_⟩
  · simp
  · intro x
    rw [D1_outDeg hδ hk, D1_inDeg hδ hk]
    split_ifs <;> omega
  · apply le_antisymm
    · rw [diam_le_iff]
      intro x
      rw [D1_ecc hδ hk hS x]
      have hpu : 0 ≤ pos1 x.2 ∧ pos1 x.2 ≤ 2 := by unfold pos1; split_ifs <;> omega
      omega
    · have hle := le_diam hE.1 (⟨0, by omega⟩, ⟨0, by omega⟩)
      rw [D1_ecc hδ hk hS] at hle
      dsimp only at hle
      simp only [pos1] at hle
      norm_num at hle
      omega
  · rw [havec1]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hd0 : (δ : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hd0]

end Sharpness1

section Sharpness2

/-- Extremal bipartite Eulerian digraph `D'_{δ,k}` on `Fin k × Fin (2 * δ + 2)`.
Even local indices represent part `X` (`0=a, 2=c, 4,6,...=X'`) and odd local indices
represent part `Y` (`1=b, 3=d, 5,7,...=Y'`). -/
def adj2 (δ k : ℕ) (x y : Fin k × Fin (2 * δ + 2)) : Prop :=
  (x.1 = y.1 ∧ x.2.val % 2 ≠ y.2.val % 2 ∧
    ¬ ((x.2.val = 0 ∧ y.2.val = 1) ∨
       (x.2.val = 1 ∧ y.2.val = 2) ∨
       (x.2.val = 2 ∧ y.2.val = 3) ∨
       (x.2.val = 3 ∧ y.2.val = 0) ∨
       (x.2.val = 1 ∧ y.2.val = 0))) ∨
  (y.1.val = (x.1.val + 1) % k ∧ x.2.val = 1 ∧ y.2.val = 0)

def D2 (δ k : ℕ) : StrictDigraph (Fin k × Fin (2 * δ + 2)) where
  adj := adj2 δ k
  loopless x h := by
    rcases h with ⟨_, hpar, _⟩ | ⟨_, h1, h0⟩
    · exact hpar rfl
    · omega

lemma D2_bipartite (δ k : ℕ) : IsBipartite (D2 δ k) := by
  refine ⟨fun x => decide (x.2.val % 2 = 0), ?_⟩
  intro x y h
  rcases h with ⟨_, hpar, _⟩ | ⟨_, h1, h0⟩
  · by_cases hx : x.2.val % 2 = 0
    · have hy : y.2.val % 2 ≠ 0 := by omega
      simp [hx, hy]
    · have hy : y.2.val % 2 = 0 := by omega
      simp [hx, hy]
  · simp [h1, h0]

def pos2 {δ : ℕ} (u : Fin (2 * δ + 2)) : ℤ :=
  if u.val = 0 then 0 else if u.val = 1 then 3 else if u.val % 2 = 0 then 2 else 1

lemma pos2_step {δ k : ℕ} {x y : Fin k × Fin (2 * δ + 2)} (h : (D2 δ k).adj x y) :
    (y.1 = x.1 ∧ pos2 y.2 ≤ pos2 x.2 + 1) ∨
    (y.1.val = (x.1.val + 1) % k ∧ pos2 x.2 = 3 ∧ pos2 y.2 = 0) := by
  rcases h with ⟨heq, hpar, hforb⟩ | ⟨hstep, hx1, hy0⟩
  · left
    refine ⟨heq.symm, ?_⟩
    unfold pos2
    split_ifs <;> omega
  · right
    refine ⟨hstep, ?_, ?_⟩ <;> simp [pos2, hx1, hy0]

lemma walk2_potential {δ k : ℕ} (_hk : 2 ≤ k) {L : ℕ} {x y : Fin k × Fin (2 * δ + 2)}
    (hw : WalkLen (D2 δ k) L x y) :
    ∃ B : ℤ, B % (k : ℤ) = (y.1.val : ℤ) ∧ (x.1.val : ℤ) ≤ B ∧
      4 * B + pos2 y.2 ≤ 4 * (x.1.val : ℤ) + pos2 x.2 + (L : ℤ) := by
  induction L generalizing y with
  | zero =>
    change x = y at hw
    subst hw
    refine ⟨(x.1.val : ℤ), ?_, le_refl _, by omega⟩
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.1.isLt)
  | succ L ih =>
    rcases hw with ⟨w, hxw, hwy⟩
    rcases ih hxw with ⟨B, hBmod, hBge, hBineq⟩
    rcases pos2_step hwy with ⟨hyw, hpos⟩ | ⟨hstep, hpw, hpy⟩
    · refine ⟨B, ?_, hBge, by omega⟩
      rw [hyw]
      exact hBmod
    · refine ⟨B + 1, ?_, by omega, by omega⟩
      calc (B + 1) % (k : ℤ) = (B % (k : ℤ) + 1 % (k : ℤ)) % (k : ℤ) := Int.add_emod _ _ _
        _ = ((w.1.val : ℤ) % (k : ℤ) + 1 % (k : ℤ)) % (k : ℤ) := by
            rw [hBmod, ← Int.emod_eq_of_lt (a := (w.1.val : ℤ)) (b := (k : ℤ)) (by omega)
              (by exact_mod_cast w.1.isLt), Int.emod_emod]
        _ = ((w.1.val : ℤ) + 1) % (k : ℤ) := (Int.add_emod _ _ _).symm
        _ = (y.1.val : ℤ) := by
            rw [hstep]
            exact_mod_cast rfl

lemma walk2_to_b {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin k) (u : Fin (2 * δ + 2)) :
    WalkLen (D2 δ k) (3 - pos2 u).toNat (i, u) (i, ⟨1, by omega⟩) := by
  by_cases h1 : u.val = 1
  · have hu : u = ⟨1, by omega⟩ := Fin.ext h1
    rw [hu]
    simp [pos2, WalkLen]
  · by_cases h0 : u.val = 0
    · have hu : u = ⟨0, by omega⟩ := Fin.ext h0
      rw [hu]
      have hp : (3 - pos2 (⟨0, by omega⟩ : Fin (2 * δ + 2))).toNat = 3 := by simp [pos2]
      rw [hp]
      refine ⟨(i, ⟨4, by omega⟩), ⟨(i, ⟨5, by omega⟩), ⟨(i, ⟨0, by omega⟩), rfl, ?_⟩, ?_⟩, ?_⟩
      · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    · by_cases hev : u.val % 2 = 0
      · have hp : (3 - pos2 u).toNat = 1 := by simp [pos2, h0, h1, hev]
        rw [hp]
        refine ⟨(i, u), rfl, ?_⟩
        left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · have hp : (3 - pos2 u).toNat = 2 := by simp [pos2, h0, h1, hev]
        rw [hp]
        refine ⟨(i, ⟨4, by omega⟩), ⟨(i, u), rfl, ?_⟩, ?_⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

lemma walk2_from_a {δ k : ℕ} (hδ : 2 ≤ δ) (j : Fin k) (v : Fin (2 * δ + 2)) :
    WalkLen (D2 δ k) (pos2 v).toNat (j, ⟨0, by omega⟩) (j, v) := by
  by_cases h0 : v.val = 0
  · have hv : v = ⟨0, by omega⟩ := Fin.ext h0
    rw [hv]
    simp [pos2, WalkLen]
  · by_cases h1 : v.val = 1
    · have hv : v = ⟨1, by omega⟩ := Fin.ext h1
      rw [hv]
      have hp : (pos2 (⟨1, by omega⟩ : Fin (2 * δ + 2))).toNat = 3 := by simp [pos2]
      rw [hp]
      refine ⟨(j, ⟨4, by omega⟩), ⟨(j, ⟨5, by omega⟩), ⟨(j, ⟨0, by omega⟩), rfl, ?_⟩, ?_⟩, ?_⟩
      · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    · by_cases hev : v.val % 2 = 0
      · have hp : (pos2 v).toNat = 2 := by simp [pos2, h0, h1, hev]
        rw [hp]
        refine ⟨(j, ⟨5, by omega⟩), ⟨(j, ⟨0, by omega⟩), rfl, ?_⟩, ?_⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · have hp : (pos2 v).toNat = 1 := by simp [pos2, h0, h1, hev]
        rw [hp]
        refine ⟨(j, ⟨0, by omega⟩), rfl, ?_⟩
        left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

lemma walk2_blocks {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (i : Fin k) :
    ∀ t ≥ 1, WalkLen (D2 δ k) (4 * t - 3) (i, ⟨1, by omega⟩)
      (⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨(i, ⟨1, by omega⟩), rfl, ?_⟩
      right; exact ⟨rfl, rfl, rfl⟩
    · have ht1 : 1 ≤ t := by omega
      have hprev := ih ht1
      set j : Fin k := ⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩
      have hstep1 : WalkLen (D2 δ k) 3 (j, ⟨0, by omega⟩) (j, ⟨1, by omega⟩) := by
        have h := walk2_to_b (k := k) hδ j ⟨0, by omega⟩
        simpa [pos2] using h
      have hstep2 : WalkLen (D2 δ k) 1 (j, ⟨1, by omega⟩)
          (⟨(i.val + (t + 1)) % k, Nat.mod_lt _ (by omega)⟩, ⟨0, by omega⟩) := by
        refine ⟨(j, ⟨1, by omega⟩), rfl, ?_⟩
        right
        refine ⟨?_, rfl, rfl⟩
        show (i.val + (t + 1)) % k = ((i.val + t) % k + 1) % k
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      have htot := walk_append (walk_append hprev hstep1) hstep2
      have hlen : 4 * t - 3 + 3 + 1 = 4 * (t + 1) - 3 := by omega
      rwa [hlen] at htot

lemma walk2_same_block {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin k) (u v : Fin (2 * δ + 2)) :
    ∃ m ≤ 3, WalkLen (D2 δ k) m (i, u) (i, v) := by
  by_cases huv : u = v
  · subst huv; exact ⟨0, by omega, rfl⟩
  · by_cases hpar : u.val % 2 = v.val % 2
    · by_cases hev : u.val % 2 = 0
      · refine ⟨2, by omega, ⟨(i, ⟨5, by omega⟩), ⟨(i, u), rfl, ?_⟩, ?_⟩⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · refine ⟨2, by omega, ⟨(i, ⟨4, by omega⟩), ⟨(i, u), rfl, ?_⟩, ?_⟩⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
    · by_cases hev : u.val % 2 = 0
      · refine ⟨3, by omega, ⟨(i, ⟨4, by omega⟩), ⟨(i, ⟨5, by omega⟩), ⟨(i, u), rfl, ?_⟩, ?_⟩, ?_⟩⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
      · refine ⟨3, by omega, ⟨(i, ⟨5, by omega⟩), ⟨(i, ⟨4, by omega⟩), ⟨(i, u), rfl, ?_⟩, ?_⟩, ?_⟩⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
        · left; exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩

lemma D2_strong {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) : IsStrong (D2 δ k) := by
  intro x y
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    rcases walk2_same_block hδ i u v with ⟨m, _, hw⟩
    exact ⟨m, hw⟩
  · set t := (j.val + k - i.val) % k
    have ht1 : 1 ≤ t := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hi := i.isLt
      have hj := j.isLt
      by_cases hlt : i.val < j.val
      · have : j.val + k - i.val = k + (j.val - i.val) := by omega
        rw [show t = (j.val + k - i.val) % k from rfl, this, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
        omega
      · have : j.val + k - i.val < k := by omega
        rw [show t = (j.val + k - i.val) % k from rfl, Nat.mod_eq_of_lt this]
        omega
    have hjt : (⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
      ext
      have hi := i.isLt
      have hj := j.isLt
      show (i.val + (j.val + k - i.val) % k) % k = j.val
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : i.val + (j.val + k - i.val) = j.val + k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h1 := walk2_to_b (k := k) hδ i u
    have h2 := walk2_blocks hδ hk i t ht1
    rw [hjt] at h2
    have h3 := walk2_from_a (k := k) hδ j v
    exact ⟨_, walk_append (walk_append h1 h2) h3⟩

lemma card_even_2d2 (δ : ℕ) :
    (Finset.univ.filter (fun v : Fin (2 * δ + 2) => v.val % 2 = 0)).card = δ + 1 := by
  have hbij : (Finset.univ : Finset (Fin (δ + 1))).card =
      (Finset.univ.filter (fun v : Fin (2 * δ + 2) => v.val % 2 = 0)).card := by
    refine Finset.card_bij (fun (i : Fin (δ + 1)) _ => (⟨2 * i.val, by omega⟩ : Fin (2 * δ + 2)))
      ?_ ?_ ?_
    · intro i _
      simp
    · intro i1 _ i2 _ h
      ext
      have := congrArg Fin.val h
      dsimp at this
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨v.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      omega
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

lemma card_odd_2d2 (δ : ℕ) :
    (Finset.univ.filter (fun v : Fin (2 * δ + 2) => v.val % 2 ≠ 0)).card = δ + 1 := by
  have hbij : (Finset.univ : Finset (Fin (δ + 1))).card =
      (Finset.univ.filter (fun v : Fin (2 * δ + 2) => v.val % 2 ≠ 0)).card := by
    refine Finset.card_bij (fun (i : Fin (δ + 1)) _ => (⟨2 * i.val + 1, by omega⟩ : Fin (2 * δ + 2)))
      ?_ ?_ ?_
    · intro i _
      simp
    · intro i1 _ i2 _ h
      ext
      have := congrArg Fin.val h
      dsimp at this
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨⟨v.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      omega
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

lemma card_sdiff_singleton {α : Type*} [DecidableEq α] {S : Finset α} {a : α} (ha : a ∈ S) :
    (S.filter (fun x => x ≠ a)).card = S.card - 1 := by
  have : S.filter (fun x => x ≠ a) = S.erase a := by ext x; simp [and_comm]
  rw [this, Finset.card_erase_of_mem ha]

lemma card_sdiff_pair {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (S.filter (fun x => x ≠ a ∧ x ≠ b)).card = S.card - 2 := by
  have : S.filter (fun x => x ≠ a ∧ x ≠ b) = (S.erase a).erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    tauto
  rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
    Finset.card_erase_of_mem ha]
  omega

lemma D2_outDeg {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (x : Fin k × Fin (2 * δ + 2)) :
    outDeg (D2 δ k) x = if x.2.val < 4 then δ else δ + 1 := by
  classical
  rcases x with ⟨i, u⟩
  rw [outDeg_eq_sum, Fintype.sum_prod_type]
  have hneq : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    have hi := i.isLt
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hdisj : ∀ j : Fin k, ∀ v : Fin (2 * δ + 2),
      (if (D2 δ k).adj (i, u) (j, v) then (1 : ℕ) else 0) =
      (if i = j ∧ u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v then 1 else 0) +
      (if j.val = (i.val + 1) % k ∧ u.val = 1 ∧ v.val = 0 then 1 else 0) := by
    intro j v
    show (if adj2 δ k (i, u) (j, v) then 1 else 0) = _
    unfold adj2
    by_cases h1 : i = j
    · subst h1
      have h2 : ¬ (i.val = (i.val + 1) % k) := fun heq => hneq (Fin.ext heq.symm)
      simp [p.eq_def, h2]
    · simp [p.eq_def, h1]
  simp_rw [hdisj, Finset.sum_add_distrib]
  have hintra : (∑ j : Fin k, ∑ v : Fin (2 * δ + 2),
      if i = j ∧ u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v then (1 : ℕ) else 0) =
      (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v).card := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ => by simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinter : (∑ j : Fin k, ∑ v : Fin (2 * δ + 2),
      if j.val = (i.val + 1) % k ∧ u.val = 1 ∧ v.val = 0 then (1 : ℕ) else 0) =
      if u.val = 1 then 1 else 0 := by
    set j1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single j1]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * δ + 2))]
      · simp [j1]
      · intro v _ hv0
        have : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hjj1
      refine Finset.sum_eq_zero fun v _ => ?_
      have : j.val ≠ (i.val + 1) % k := fun h => hjj1 (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hintra, hinter]
  set E := Finset.univ.filter (fun v : Fin (2 * δ + 2) => v.val % 2 = 0)
  set O := Finset.univ.filter (fun v : Fin (2 * δ + 2) => v.val % 2 ≠ 0)
  have hEcard : E.card = δ + 1 := card_even_2d2 δ
  have hOcard : O.card = δ + 1 := card_odd_2d2 δ
  set f0 : Fin (2 * δ + 2) := ⟨0, by omega⟩
  set f1 : Fin (2 * δ + 2) := ⟨1, by omega⟩
  set f2 : Fin (2 * δ + 2) := ⟨2, by omega⟩
  set f3 : Fin (2 * δ + 2) := ⟨3, by omega⟩
  by_cases hu0 : u.val = 0
  · have hfilt : (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
        ¬ p u v) =
        O.filter (fun v => v ≠ f1) := by
      ext v; simp only [p.eq_def, O, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f1]
      omega
    rw [hfilt, card_sdiff_singleton (by simp [O, f1]), hOcard]
    simp [hu0]
  · by_cases hu1 : u.val = 1
    · have hfilt : (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v) =
          E.filter (fun v => v ≠ f0 ∧ v ≠ f2) := by
        ext v; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0,
          f2]; omega
      rw [hfilt, card_sdiff_pair (by simp [E, f0]) (by simp [E, f2]) (by simp [f0, f2]), hEcard]
      simp [hu1]; omega
    · by_cases hu2 : u.val = 2
      · have hfilt : (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
            ¬ p u v) =
            O.filter (fun v => v ≠ f3) := by
          ext v; simp only [p.eq_def, O, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f3]
          omega
        rw [hfilt, card_sdiff_singleton (by simp [O, f3]), hOcard]
        simp [hu2]
      · by_cases hu3 : u.val = 3
        · have hfilt : (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
              ¬ p u v) =
              E.filter (fun v => v ≠ f0) := by
            ext v; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff,
              f0]; omega
          rw [hfilt, card_sdiff_singleton (by simp [E, f0]), hEcard]
          simp [hu3]
        · have hge4 : ¬ (u.val < 4) := by omega
          by_cases hev : u.val % 2 = 0
          · have hfilt : (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
                ¬ p u v) = O := by
              ext v; simp only [p.eq_def, O, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hfilt, hOcard]
            simp [hu1, hge4]
          · have hfilt : (Finset.univ.filter fun v : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
                ¬ p u v) = E := by
              ext v; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hfilt, hEcard]
            simp [hu1, hge4]

lemma D2_inDeg {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (y : Fin k × Fin (2 * δ + 2)) :
    inDeg (D2 δ k) y = if y.2.val < 4 then δ else δ + 1 := by
  classical
  rcases y with ⟨j, v⟩
  rw [inDeg_eq_sum, Fintype.sum_prod_type]
  set iprev : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_iff : ∀ i : Fin k, j.val = (i.val + 1) % k ↔ i = iprev := by
    intro i
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro h
      ext
      show i.val = (j.val + k - 1) % k
      by_cases hlast : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast] at h
        rw [h]
        have : i.val + 1 + k - 1 = i.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hik : i.val + 1 = k := by omega
        rw [hik, Nat.mod_self] at h
        rw [h]
        have : 0 + k - 1 = k - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro rfl
      show j.val = ((j.val + k - 1) % k + 1) % k
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j.val + k - 1 + 1 = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hneq : iprev ≠ j := by
    intro h
    have h1 := (hprev_iff j).mpr h.symm
    have hj := j.isLt
    by_cases hlast : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at h1; omega
    · have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hdisj : ∀ i : Fin k, ∀ u : Fin (2 * δ + 2),
      (if (D2 δ k).adj (i, u) (j, v) then (1 : ℕ) else 0) =
      (if i = j ∧ u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v then 1 else 0) +
      (if i = iprev ∧ u.val = 1 ∧ v.val = 0 then 1 else 0) := by
    intro i u
    show (if adj2 δ k (i, u) (j, v) then 1 else 0) = _
    unfold adj2
    rw [hprev_iff i]
    by_cases h1 : i = j
    · subst h1
      simp [p.eq_def, Ne.symm hneq]
    · simp [p.eq_def, h1]
  simp_rw [hdisj, Finset.sum_add_distrib]
  have hintra : (∑ i : Fin k, ∑ u : Fin (2 * δ + 2),
      if i = j ∧ u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v then (1 : ℕ) else 0) =
      (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v).card := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => by simp
    · intro i _ hij
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hinter : (∑ i : Fin k, ∑ u : Fin (2 * δ + 2),
      if i = iprev ∧ u.val = 1 ∧ v.val = 0 then (1 : ℕ) else 0) =
      if v.val = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single iprev]
    · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * δ + 2))]
      · simp
      · intro u _ hu1
        have : u.val ≠ 1 := fun h => hu1 (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hintra, hinter]
  set E := Finset.univ.filter (fun u : Fin (2 * δ + 2) => u.val % 2 = 0)
  set O := Finset.univ.filter (fun u : Fin (2 * δ + 2) => u.val % 2 ≠ 0)
  have hEcard : E.card = δ + 1 := card_even_2d2 δ
  have hOcard : O.card = δ + 1 := card_odd_2d2 δ
  set f0 : Fin (2 * δ + 2) := ⟨0, by omega⟩
  set f1 : Fin (2 * δ + 2) := ⟨1, by omega⟩
  set f2 : Fin (2 * δ + 2) := ⟨2, by omega⟩
  set f3 : Fin (2 * δ + 2) := ⟨3, by omega⟩
  by_cases hv0 : v.val = 0
  · have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
        ¬ p u v) =
        O.filter (fun u => u ≠ f1 ∧ u ≠ f3) := by
      ext u; simp only [p.eq_def, O, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f1,
        f3]; omega
    rw [hfilt, card_sdiff_pair (by simp [O, f1]) (by simp [O, f3]) (by simp [f1, f3]), hOcard]
    simp [hv0]; omega
  · by_cases hv1 : v.val = 1
    · have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
          ¬ p u v) =
          E.filter (fun u => u ≠ f0) := by
        ext u; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0]
        omega
      rw [hfilt, card_sdiff_singleton (by simp [E, f0]), hEcard]
      simp [hv1]
    · by_cases hv2 : v.val = 2
      · have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
            ¬ p u v) =
            O.filter (fun u => u ≠ f1) := by
          ext u; simp only [p.eq_def, O, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f1]
          omega
        rw [hfilt, card_sdiff_singleton (by simp [O, f1]), hOcard]
        simp [hv2]
      · by_cases hv3 : v.val = 3
        · have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
              ¬ p u v) =
              E.filter (fun u => u ≠ f2) := by
            ext u; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff,
              f2]; omega
          rw [hfilt, card_sdiff_singleton (by simp [E, f2]), hEcard]
          simp [hv3]
        · have hge4 : ¬ (v.val < 4) := by omega
          by_cases hev : v.val % 2 = 0
          · have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
                ¬ p u v) = O := by
              ext u; simp only [p.eq_def, O, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hfilt, hOcard]
            simp [hv0, hge4]
          · have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 ≠ v.val % 2 ∧
                ¬ p u v) = E := by
              ext u; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hfilt, hEcard]
            simp [hv0, hge4]

lemma D2_ecc {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (hS : IsStrong (D2 δ k))
    (x : Fin k × Fin (2 * δ + 2)) :
    ecc (D2 δ k) hS x = (3 - pos2 x.2).toNat + 4 * k - 4 := by
  rcases x with ⟨i, u⟩
  apply le_antisymm
  · rw [ecc_le_iff]
    rintro ⟨j, v⟩
    by_cases hij : i = j
    · subst hij
      rcases walk2_same_block hδ i u v with ⟨m, hm, hw⟩
      have hd := dist_le_of_walk hS hw
      have hp : 0 ≤ pos2 u ∧ pos2 u ≤ 3 := by unfold pos2; split_ifs <;> omega
      dsimp only
      omega
    · set t := (j.val + k - i.val) % k
      have ht1 : 1 ≤ t := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi := i.isLt
        have hj := j.isLt
        by_cases hlt : i.val < j.val
        · have : j.val + k - i.val = k + (j.val - i.val) := by omega
          rw [show t = (j.val + k - i.val) % k from rfl, this, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · have : j.val + k - i.val < k := by omega
          rw [show t = (j.val + k - i.val) % k from rfl, Nat.mod_eq_of_lt this]
          omega
      have htk : t ≤ k - 1 := by
        have := Nat.mod_lt (j.val + k - i.val) (show 0 < k by omega)
        omega
      have hjt : (⟨(i.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
        ext
        have hi := i.isLt
        have hj := j.isLt
        show (i.val + (j.val + k - i.val) % k) % k = j.val
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i.val + (j.val + k - i.val) = j.val + k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have h1 := walk2_to_b (k := k) hδ i u
      have h2 := walk2_blocks hδ hk i t ht1
      rw [hjt] at h2
      have h3 := walk2_from_a (k := k) hδ j v
      have hd := dist_le_of_walk hS (walk_append (walk_append h1 h2) h3)
      have hpu : 0 ≤ pos2 u ∧ pos2 u ≤ 3 := by unfold pos2; split_ifs <;> omega
      have hpv : 0 ≤ pos2 v ∧ pos2 v ≤ 3 := by unfold pos2; split_ifs <;> omega
      dsimp only
      omega
  · set jprev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    set target : Fin k × Fin (2 * δ + 2) := (jprev, ⟨1, by omega⟩)
    have hle : dist (D2 δ k) hS (i, u) target ≤ ecc (D2 δ k) hS (i, u) := le_ecc hS (i, u) target
    have hw := dist_spec hS (i, u) target
    rcases walk2_potential hk hw with ⟨B, hBmod, hBge, hBineq⟩
    dsimp only at hBge hBineq
    have hdiff_mod : (B - (i.val : ℤ)) % (k : ℤ) = (k : ℤ) - 1 := by
      have hi := i.isLt
      have h1 : (jprev.val : ℤ) = ((i.val : ℤ) + (k : ℤ) - 1) % (k : ℤ) := by
        show (((i.val + k - 1) % k : ℕ) : ℤ) = _
        zify [show 1 ≤ i.val + k by omega]
      calc (B - (i.val : ℤ)) % (k : ℤ)
          = (B % (k : ℤ) - (i.val : ℤ) % (k : ℤ)) % (k : ℤ) := Int.sub_emod _ _ _
        _ = ((((i.val : ℤ) + (k : ℤ) - 1) % (k : ℤ)) - (i.val : ℤ) % (k : ℤ)) % (k : ℤ) := by
            rw [hBmod]; exact congrArg (fun z => (z - (i.val : ℤ) % (k : ℤ)) % (k : ℤ)) h1
        _ = (((i.val : ℤ) + (k : ℤ) - 1) - (i.val : ℤ)) % (k : ℤ) := (Int.sub_emod _ _ _).symm
        _ = ((k : ℤ) - 1) % (k : ℤ) := by ring_nf
        _ = (k : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hBdiff : (k : ℤ) - 1 ≤ B - (i.val : ℤ) := by
      by_contra hlt
      push Not at hlt
      have heq : (B - (i.val : ℤ)) % (k : ℤ) = B - (i.val : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hpt : pos2 target.2 = 3 := by simp [target, pos2]
    rw [hpt] at hBineq
    have hpu : 0 ≤ pos2 u ∧ pos2 u ≤ 3 := by unfold pos2; split_ifs <;> omega
    dsimp only
    omega

lemma D2_sum_ecc {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) (hS : IsStrong (D2 δ k)) :
    2 * ∑ x : Fin k × Fin (2 * δ + 2), ecc (D2 δ k) hS x =
      k * (2 * δ + 2) * (8 * k - 5) := by
  have hsum_blk : ∀ i : Fin k, 2 * ∑ u : Fin (2 * δ + 2), ecc (D2 δ k) hS (i, u) =
      (2 * δ + 2) * (8 * k - 5) := by
    intro i
    have hpt : ∀ u : Fin (2 * δ + 2),
        ecc (D2 δ k) hS (i, u) + (if u.val = 1 then 2 else 0) +
        (if u.val % 2 = 0 ∧ u.val ≠ 0 then 1 else 0) =
        (4 * k - 2) + (if u.val = 0 then 1 else 0) := by
      intro u
      rw [D2_ecc hδ hk hS (i, u)]
      dsimp only
      unfold pos2
      split_ifs <;> omega
    have hsum_eq :
        ∑ u : Fin (2 * δ + 2), (ecc (D2 δ k) hS (i, u) + (if u.val = 1 then 2 else 0) +
          (if u.val % 2 = 0 ∧ u.val ≠ 0 then 1 else 0)) =
        ∑ u : Fin (2 * δ + 2), ((4 * k - 2) + (if u.val = 0 then 1 else 0)) :=
      Finset.sum_congr rfl fun u _ => hpt u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_eq
    have h1 : (∑ u : Fin (2 * δ + 2), if u.val = 1 then (2 : ℕ) else 0) = 2 := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * δ + 2))]
      · simp
      · intro u _ hu; have : u.val ≠ 1 := fun h => hu (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h0 : (∑ u : Fin (2 * δ + 2), if u.val = 0 then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * δ + 2))]
      · simp
      · intro u _ hu; have : u.val ≠ 0 := fun h => hu (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hev : (∑ u : Fin (2 * δ + 2), if u.val % 2 = 0 ∧ u.val ≠ 0 then (1 : ℕ) else 0) = δ := by
      rw [← Finset.card_filter]
      set E := Finset.univ.filter (fun u : Fin (2 * δ + 2) => u.val % 2 = 0)
      set f0 : Fin (2 * δ + 2) := ⟨0, by omega⟩
      have hfilt : (Finset.univ.filter fun u : Fin (2 * δ + 2) => u.val % 2 = 0 ∧ u.val ≠ 0) =
          E.filter (fun u => u ≠ f0) := by
        ext u; simp only [p.eq_def, E, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, f0]
      rw [hfilt, card_sdiff_singleton (by simp [E, f0]), card_even_2d2 δ]
      omega
    have hblk1 : (∑ u : Fin (2 * δ + 2), ecc (D2 δ k) hS (i, u)) + 2 + δ =
        (2 * δ + 2) * (4 * k - 2) + 1 := by
      omega
    zify [show 2 ≤ 4 * k by omega, show 5 ≤ 8 * k by omega] at hblk1 ⊢
    linarith
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp [hsum_blk, Nat.mul_assoc]

/-- Propositions 5.1 & 5.2: Sharpness construction `D'_{δ,k}` for Theorem 2. -/
theorem sharp2 (δ k : ℕ) (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (D : StrictDigraph V) (hE : IsEulerian D),
      Fintype.card V = k * (2 * δ + 2) ∧ IsBipartite D ∧ HasMinDeg D δ ∧
      diam D hE.1 = 4 * k - 1 ∧
      avec D hE.1 = 4 * (k : ℚ) - 5 / 2 ∧
      avec D hE.1 = 2 * (Fintype.card V : ℚ) / ((δ : ℚ) + 1) - 5 / 2 := by
  have hS : IsStrong (D2 δ k) := D2_strong hδ hk
  have hE : IsEulerian (D2 δ k) := ⟨hS, fun x => by rw [D2_outDeg hδ hk, D2_inDeg hδ hk]⟩
  have hsum2 := D2_sum_ecc hδ hk hS
  have havec1 : avec (D2 δ k) hE.1 = 4 * (k : ℚ) - 5 / 2 := by
    unfold avec
    have hQ : (2 : ℚ) * (∑ x : Fin k × Fin (2 * δ + 2), (ecc (D2 δ k) hE.1 x : ℚ)) =
        (k : ℚ) * (2 * (δ : ℚ) + 2) * (8 * (k : ℚ) - 5) := by
      have hcast : ((2 * ∑ x : Fin k × Fin (2 * δ + 2), ecc (D2 δ k) hE.1 x : ℕ) : ℚ) =
          ((k * (2 * δ + 2) * (8 * k - 5) : ℕ) : ℚ) := by exact_mod_cast hsum2
      push_cast [show 5 ≤ 8 * k by omega] at hcast
      exact hcast
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    have hd0 : 2 * (δ : ℚ) + 2 ≠ 0 := by positivity
    rw [div_eq_iff (mul_ne_zero hk0 hd0)]
    linarith
  refine ⟨Fin k × Fin (2 * δ + 2), inferInstance, D2 δ k, hE, ?_, D2_bipartite δ k, ?_, ?_,
    havec1, ?_⟩
  · simp
  · intro x
    rw [D2_outDeg hδ hk, D2_inDeg hδ hk]
    split_ifs <;> omega
  · apply le_antisymm
    · rw [diam_le_iff]
      intro x
      rw [D2_ecc hδ hk hS x]
      have hpu : 0 ≤ pos2 x.2 ∧ pos2 x.2 ≤ 3 := by unfold pos2; split_ifs <;> omega
      omega
    · have hle := le_diam hE.1 (⟨0, by omega⟩, ⟨0, by omega⟩)
      rw [D2_ecc hδ hk hS] at hle
      dsimp only at hle
      simp only [pos2] at hle
      norm_num at hle
      omega
  · rw [havec1]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hd0 : (δ : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hd0]
    ring

end Sharpness2

end OMA.P_arxiv_2611_12951

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_12951.main := by
  exact ⟨OMA.P_arxiv_2611_12951.thm1, OMA.P_arxiv_2611_12951.sharp1,
    OMA.P_arxiv_2611_12951.thm2, OMA.P_arxiv_2611_12951.sharp2⟩
