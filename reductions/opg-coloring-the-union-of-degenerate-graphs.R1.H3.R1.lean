import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1

open SimpleGraph OMA.S_opg_coloring_the_union_of_degenerate_graphs Classical
variable {V : Type*} [DecidableEq V]

private theorem neg_core {G : SimpleGraph V} {k : ℕ} (h : ¬ IsDegenerate G k) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k < (S.filter (G.Adj v)).card := by
  unfold IsDegenerate at h
  push Not at h
  exact h

omit [DecidableEq V] in
private theorem transfer {G H : SimpleGraph V} {S T : Finset V} {v u : V}
    (f : V → V) (fi : Set.InjOn f (S : Set V))
    (ht : ∀ w ∈ S, G.Adj v w → f w ∈ T ∧ H.Adj u (f w)) :
    (S.filter (G.Adj v)).card ≤ (T.filter (H.Adj u)).card := by
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr (ht w hs ha)
  · intro w hw z hz eq
    exact fi (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hz).1 eq

private theorem move_inj {S : Finset V} {a b : V} (h : b ∉ S ∨ b = a) :
    Set.InjOn (fun w => if w = a then b else w) (S : Set V) := by
  intro u hu v hv eq
  change u ∈ S at hu
  change v ∈ S at hv
  by_cases h₁ : u = a <;> by_cases h₂ : v = a <;>
    simp_all 

omit [DecidableEq V] in
private theorem core_neighbor {G : SimpleGraph V} {S : Finset V} {k : ℕ} {v : V}
    (h : k < (S.filter (G.Adj v)).card) : ∃ w ∈ S, G.Adj v w := by
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (S.filter (G.Adj v)).card from by
    change k < (S.filter (G.Adj v)).card at h; omega)
  exact ⟨w,Finset.mem_filter.mp hw⟩

private theorem transport_core {G H : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hg : IsDegenerate G k) (hn : S.Nonempty) (hc : ∀ v ∈ S, k < (S.filter (H.Adj v)).card)
    (f : V → V) (hinj : Set.InjOn f (S : Set V))
    (he : ∀ v ∈ S, ∀ w ∈ S, H.Adj v w → G.Adj (f v) (f w)) : False := by
  obtain ⟨_,ht,hd⟩ := hg (S.image f) (hn.image f)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  exact (hc v hv).not_ge (le_trans (transfer f hinj
    (fun w hw h => ⟨Finset.mem_image_of_mem f hw, he v hv w hw h⟩)) hd)

theorem single_color_parameterized
    (add merge : SimpleGraph V → Finset V → V → V → SimpleGraph V)
    (addAdj : ∀ G L x y u v, (add G L x y).Adj u v ↔
        (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) ∧ G.Adj u v) ∨
          ((u = x ∧ v = y ∨ u = y ∧ v = x) ∧ u ≠ v))
    (mergeAdj : ∀ G R x y u v, (merge G R x y).Adj u v ↔
        u ≠ v ∧ ((u ∈ R ∧ v ∈ R ∧ G.Adj u v) ∨
          (u = y ∧ v ∈ R ∧ (G.Adj x v ∨ G.Adj y v)) ∨
          (v = y ∧ u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)))) {G : SimpleGraph V} {k : ℕ} {L R : Finset V} {x y : V}
    (hg : IsDegenerate G k) (hd : Disjoint L R)
    (hxL : x ∉ L) (hyL : y ∉ L) (hxR : x ∉ R) (hyR : y ∉ R) (hxy : x ≠ y) :
    IsDegenerate (add G L x y) k ∨ IsDegenerate (merge G R x y) k := by
  have leftAdj {u v : V} (h : (add G L x y).Adj u v) :
      (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) ∧ G.Adj u v) ∨
      (u = x ∧ v = y) ∨ (u = y ∧ v = x) :=
    ((addAdj G L x y u v).mp h).imp id And.left
  by_contra fail
  obtain ⟨hA,hB⟩ := not_or.mp fail
  obtain ⟨A,an,ac⟩ := neg_core hA
  obtain ⟨B,bn,bc⟩ := neg_core hB
  have both : x ∈ A ∧ y ∈ A := by
    by_contra missing
    apply transport_core hg an ac id Function.injective_id.injOn
    intro u hu v hv h
    rcases leftAdj h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.2.2
    · exact (missing ⟨hu,hv⟩).elim
    · exact (missing ⟨hv,hu⟩).elim
  have leftSupport : ∀ v ∈ A, v = x ∨ v = y ∨ v ∈ L := by
    intro v hv
    obtain ⟨w,_,ha⟩ := core_neighbor (ac v hv)
    rcases leftAdj ha with h|h|h
    · simpa only [Finset.mem_insert] using h.1
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
  have rightSupport : ∀ v ∈ B, v = y ∨ v ∈ R := by
    intro v hv
    obtain ⟨w,_,ha⟩ := core_neighbor (bc v hv)
    rcases ((mergeAdj G R x y _ _).mp ha).2 with h|h|h
    · exact Or.inr h.1
    · exact Or.inl h.1
    · exact Or.inr h.2.1
  have notA : ∀ w ∈ R, w ∉ A := by
    intro w hw ha
    rcases leftSupport w ha with rfl|rfl|hl
    · exact hxR hw
    · exact hyR hw
    · exact Finset.disjoint_left.mp hd hl hw
  have xB : x ∉ B := by
    intro hx
    exact (rightSupport x hx).elim hxy hxR
  have cannot : ∀ a, (a ∉ B ∨ a = y) →
      (∀ w ∈ B, w ∈ R → (G.Adj x w ∨ G.Adj y w) → G.Adj a w) → False := by
    intro a ha all
    apply transport_core hg bn bc (fun w => if w = y then a else w) (move_inj ha)
    intro u hu v hv adj
    rcases ((mergeAdj G R x y _ _).mp adj).2 with h|⟨eq,hr,e⟩|⟨eq,hr,e⟩
    · have uN : u ≠ y := fun eq => hyR (eq ▸ h.1)
      have vN : v ≠ y := fun eq => hyR (eq ▸ h.2.1)
      simpa [uN,vN] using h.2.2
    · subst u
      have vN : v ≠ y := fun eq => hyR (eq ▸ hr)
      simpa [vN] using all v hv hr e
    · subst v
      have uN : u ≠ y := fun eq => hyR (eq ▸ hr)
      simpa [uN] using (all u hu hr e).symm
  have needX : ∃ w ∈ B, w ∈ R ∧ G.Adj x w := by
    by_contra no
    apply cannot y (Or.inr rfl)
    intro w hw hr h
    exact h.resolve_left (fun e => no ⟨w,hw,hr,e⟩)
  have needY : ∃ w ∈ B, w ∈ R ∧ G.Adj y w := by
    by_contra no
    apply cannot x (Or.inl xB)
    intro w hw hr h
    exact h.resolve_right (fun e => no ⟨w,hw,hr,e⟩)
  let U := A ∪ B.erase y
  have inA : ∀ {w}, w ∈ A → w ∈ U := fun hw => Finset.mem_union_left _ hw
  have inB : ∀ {w}, w ∈ B → w ∈ R → w ∈ U := by
    intro w hw hr
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq => hyR (eq ▸ hr),hw⟩)
  have replaceLeft : ∀ a b, a ∈ A → a ≠ b →
      (∀ u, (add G L x y).Adj a u → u ≠ b → G.Adj a u) →
      (∃ w ∈ B, w ∈ R ∧ G.Adj a w) → k < (U.filter (G.Adj a)).card := by
    rintro a b ha hab edges ⟨z,hz,hr,az⟩
    apply lt_of_lt_of_le (ac a ha)
    apply transfer (fun w => if w = b then z else w) (move_inj (Or.inl (notA z hr)))
    intro w hw he
    by_cases eq : w = b
    · simpa [eq] using And.intro (inB hz hr) az
    · simpa [eq] using And.intro (inA hw) (edges w he eq)
  obtain ⟨v,hv,low⟩ := hg U (an.mono (by intro w hw; exact inA hw))
  change (U.filter (G.Adj v)).card ≤ k at low
  apply low.not_gt
  rcases Finset.mem_union.mp hv with ha|hb
  · by_cases vx : v = x
    · subst v
      apply replaceLeft x y both.1 hxy _ needX
      intro w he hwy
      rcases leftAdj he with h|h|h
      · exact h.2.2
      · exact (hwy h.2).elim
      · exact (hxy h.1).elim
    by_cases vy : v = y
    · subst v
      apply replaceLeft y x both.2 hxy.symm _ needY
      intro w he hwx
      rcases leftAdj he with h|h|h
      · exact h.2.2
      · exact (hxy.symm h.1).elim
      · exact (hwx h.2).elim
    apply lt_of_lt_of_le (ac v ha)
    apply transfer id Function.injective_id.injOn
    intro w hw he
    rcases leftAdj he with h|h|h
    · exact ⟨inA hw,h.2.2⟩
    · exact (vx h.1).elim
    · exact (vy h.1).elim
  · obtain ⟨vny,vb⟩ := Finset.mem_erase.mp hb
    let a := if G.Adj v x then x else y
    have atU : a ∈ U := by
      by_cases adj : G.Adj v x
      · simpa [a,adj] using inA both.1
      · simpa [a,adj] using inA both.2
    have ai : a ∉ B ∨ a = y := by
      by_cases adj : G.Adj v x
      · left; simpa [a,adj] using xB
      · right; simp [a,adj]
    apply lt_of_lt_of_le (bc v vb)
    apply transfer (fun w => if w = y then a else w) (move_inj ai)
    intro w hw he
    by_cases wy : w = y
    · subst w
      have e : G.Adj x v ∨ G.Adj y v := by
        rcases ((mergeAdj G R x y _ _).mp he).2 with h|h|h
        · exact (hyR h.2.1).elim
        · exact (vny h.1).elim
        · exact h.2.2
      have va : G.Adj v a := by
        dsimp [a]; split_ifs with ha
        · exact ha
        · exact (e.resolve_left (fun h => ha h.symm)).symm
      simpa  using And.intro atU va
    · rcases ((mergeAdj G R x y _ _).mp he).2 with h|h|h
      · simpa [wy] using And.intro (inB hw h.2.1) h.2.2
      · exact (vny h.1).elim
      · exact (wy h.1).elim

private theorem split_added_left (m n f d t : Prop) :
    ((m ∧ n ∧ (f ∨ d)) ∨ t) ↔ ((m ∧ n ∧ f) ∨ t) ∨ (((m ∧ n ∧ (f ∨ d)) ∨ t) ∧ d) := by
  tauto

private theorem split_added_right (m n f d t : Prop) :
    ((m ∧ n ∧ (f ∨ d)) ∨ t) ↔ (((m ∧ n ∧ (f ∨ d)) ∨ t) ∧ f) ∨ ((m ∧ n ∧ d) ∨ t) := by
  tauto

set_option maxHeartbeats 1000000 in
private theorem two_color_operations {V : Type*} [DecidableEq V] (add merge : SimpleGraph V → Finset V → V → V → SimpleGraph V)
    (addAdj : ∀ G L x y u v,(add G L x y).Adj u v ↔
        (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) ∧ G.Adj u v) ∨
          ((u = x ∧ v = y ∨ u = y ∧ v = x) ∧ u ≠ v))
    (mergeAdj : ∀ G R x y u v,(merge G R x y).Adj u v ↔
        u ≠ v ∧ ((u ∈ R ∧ v ∈ R ∧ G.Adj u v) ∨
          (u = y ∧ v ∈ R ∧ (G.Adj x v ∨ G.Adj y v)) ∨
          (v = y ∧ u ∈ R ∧ (G.Adj x u ∨ G.Adj y u))))
    {G : SimpleGraph V} {L R : Finset V} {x y : V}
    (h : ∃ F D : SimpleGraph V, G = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2)
    (hd : Disjoint L R) (hxL : x ∉ L) (hyL : y ∉ L) (hxR : x ∉ R) (hyR : y ∉ R) (hxy : x ≠ y) :
    (∃ F D : SimpleGraph V, add G L x y = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) ∨
    (∃ F D : SimpleGraph V, merge G R x y = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) := by
  classical
  obtain ⟨F, D, rfl, hF, hD⟩ := h
  let A := add (F ⊔ D) L x y
  by_cases f : IsDegenerate (add F L x y) 1
  · left
    refine ⟨add F L x y, A ⊓ D, ?_, f, ?_⟩
    · ext u v
      simp only [A, addAdj, SimpleGraph.sup_adj, SimpleGraph.inf_adj]
      exact split_added_left .. 
    · exact OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.isDegenerate_congr_dec _
        (OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.isDegenerate_of_le
          (show A ⊓ D ≤ D from inf_le_right) hD)
  by_cases d : IsDegenerate (add D L x y) 2
  · left
    refine ⟨A ⊓ F, add D L x y, ?_, ?_, d⟩
    · ext u v
      simp only [A, addAdj, SimpleGraph.sup_adj, SimpleGraph.inf_adj]
      exact split_added_right ..
    · exact OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.isDegenerate_congr_dec _
        (OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.isDegenerate_of_le
          (show A ⊓ F ≤ F from inf_le_right) hF)
  right
  refine ⟨merge F R x y, merge D R x y, ?_,
    (single_color_parameterized add merge addAdj mergeAdj hF hd hxL hyL hxR hyR hxy).resolve_left f,
    (single_color_parameterized add merge addAdj mergeAdj hD hd hxL hyL hxR hyR hxy).resolve_left d⟩
  ext u v
  simp only [mergeAdj, SimpleGraph.sup_adj, and_or_left, or_assoc, or_left_comm, or_comm]

theorem separator_operations {V : Type*} [DecidableEq V] :
    let Dec : SimpleGraph V → Prop := fun G =>
      ∃ F D : SimpleGraph V, G = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2
    ∃ add merge : SimpleGraph V → Finset V → V → V → SimpleGraph V,
      (∀ G L x y u v, (add G L x y).Adj u v ↔
        (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) ∧ G.Adj u v) ∨
          ((u = x ∧ v = y ∨ u = y ∧ v = x) ∧ u ≠ v)) ∧
      (∀ G R x y u v, (merge G R x y).Adj u v ↔
        u ≠ v ∧ ((u ∈ R ∧ v ∈ R ∧ G.Adj u v) ∨
          (u = y ∧ v ∈ R ∧ (G.Adj x v ∨ G.Adj y v)) ∨
          (v = y ∧ u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)))) ∧
      (∀ {G L R x y}, Dec G → Disjoint L R → x ∉ L → y ∉ L → x ∉ R → y ∉ R →
        x ≠ y → Dec (add G L x y) ∨ Dec (merge G R x y)) := by
  classical
  let sideRestrict (G : SimpleGraph V) (S : Finset V) : SimpleGraph V := {
    Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
    symm := ⟨by rintro u v ⟨hu,hv,h⟩; exact ⟨hv,hu,h.symm⟩⟩
    loopless := ⟨by intro v h; exact G.loopless.irrefl v h.2.2⟩ }

  let leftAdd (G : SimpleGraph V) (L : Finset V) (x y : V) : SimpleGraph V :=
    sideRestrict G (insert x (insert y L)) ⊔ SimpleGraph.edge x y

  let rightMerge (G : SimpleGraph V) (R : Finset V) (x y : V) : SimpleGraph V := {
    Adj u v := u ≠ v ∧ ((u ∈ R ∧ v ∈ R ∧ G.Adj u v) ∨
      (u = y ∧ v ∈ R ∧ (G.Adj x v ∨ G.Adj y v)) ∨
      (v = y ∧ u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)))
    symm := ⟨by
      rintro u v ⟨hn,h|h|h⟩
      · exact ⟨hn.symm,Or.inl ⟨h.2.1,h.1,h.2.2.symm⟩⟩
      · exact ⟨hn.symm,Or.inr (Or.inr h)⟩
      · exact ⟨hn.symm,Or.inr (Or.inl h)⟩⟩
    loopless := ⟨by intro v h; exact h.1 rfl⟩ }


  have addAdj : ∀ G L x y u v,(leftAdd G L x y).Adj u v ↔
        (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) ∧ G.Adj u v) ∨
          ((u = x ∧ v = y ∨ u = y ∧ v = x) ∧ u ≠ v) := by
    intro G L x y u v
    exact or_congr Iff.rfl (SimpleGraph.edge_adj x y u v)
  have mergeAdj : ∀ G R x y u v,(rightMerge G R x y).Adj u v ↔
        u ≠ v ∧ ((u ∈ R ∧ v ∈ R ∧ G.Adj u v) ∨
          (u = y ∧ v ∈ R ∧ (G.Adj x v ∨ G.Adj y v)) ∨
          (v = y ∧ u ∈ R ∧ (G.Adj x u ∨ G.Adj y u))) := by
    intros
    rfl
  exact ⟨leftAdd, rightMerge, addAdj, mergeAdj,
    fun h hd hxL hyL hxR hyR hxy =>
      two_color_operations leftAdd rightMerge addAdj mergeAdj h hd hxL hyL hxR hyR hxy⟩

open SimpleGraph OMA.S_opg_coloring_the_union_of_degenerate_graphs Classical


private theorem match_pair {C : Type*} [DecidableEq C] {a b u v : C}
    (h : a = b ↔ u = v) : ∃ e : Equiv.Perm C, e a = u ∧ e b = v := by
  let s := Equiv.swap a u
  have ha : s a = u := Equiv.swap_apply_left a u
  by_cases hab : a = b
  · exact ⟨s, ha, hab ▸ (h.mp hab ▸ ha)⟩
  · have hv : u ≠ v := fun huv => hab (h.mpr huv)
    have hsb : u ≠ s b := fun heq => hab (s.injective (ha.trans heq))
    refine ⟨s.trans (Equiv.swap (s b) v), ?_, Equiv.swap_apply_left ..⟩
    change Equiv.swap (s b) v (s a) = u
    rw [ha, Equiv.swap_apply_of_ne_of_ne hsb hv]

private theorem glue_palette {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} {x y : V} {f g : V → Fin 5}
    (hA : ∀ {u v}, u ∈ A → v ∈ A → G.Adj u v → f u ≠ f v)
    (hB : ∀ {u v}, u ∈ B → v ∈ B → G.Adj u v → g u ≠ g v)
    (hab : ∀ u ∈ A, u ∈ B → u = x ∨ u = y)
    (hedge : ∀ {u v}, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hpattern : g x = g y ↔ f x = f y) : G.Colorable 5 := by
  obtain ⟨e, hx, hy⟩ := match_pair hpattern
  let c (v : V) := if v ∈ A then f v else e (g v)
  have hleft {v : V} (hv : v ∈ A) : c v = f v := if_pos hv
  have hright {v : V} (hv : v ∈ B) : c v = e (g v) := by
    by_cases hvA : v ∈ A
    · rw [hleft hvA]
      rcases hab v hvA hv with rfl | rfl
      · exact hx.symm
      · exact hy.symm
    · exact if_neg hvA
  refine ⟨Coloring.mk c fun {u v} huv => ?_⟩
  rcases hedge huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hleft hu, hleft hv]
    exact hA hu hv huv
  · rw [hright hu, hright hv]
    exact fun h => hB hu hv huv (e.injective h)

private theorem extend_induced_coloring {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (h : (G.induce (S : Set V)).Colorable 5) :
    ∃ f : V → Fin 5, ∀ {u v}, u ∈ S → v ∈ S → G.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := h
  refine ⟨fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, ?_⟩
  intro u v hu hv huv
  simp only [dif_pos hu, dif_pos hv]
  exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv

private theorem colorable_of_induced_support {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} (hs : ∀ {u v}, G.Adj u v → u ∈ S ∧ v ∈ S)
    (h : (G.induce (S : Set V)).Colorable 5) : G.Colorable 5 := by
  obtain ⟨f, hf⟩ := extend_induced_coloring G h
  exact ⟨Coloring.mk f fun {_ _} huv => hf (hs huv).1 (hs huv).2 huv⟩

section
variable {V : Type*} [DecidableEq V]
variable {leftAdd rightMerge : SimpleGraph V → Finset V → V → V → SimpleGraph V}
variable (addAdj : ∀ G L x y u v, (leftAdd G L x y).Adj u v ↔
  (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) ∧ G.Adj u v) ∨
  ((u = x ∧ v = y ∨ u = y ∧ v = x) ∧ u ≠ v))
variable (mergeAdj : ∀ G R x y u v, (rightMerge G R x y).Adj u v ↔
  u ≠ v ∧ ((u ∈ R ∧ v ∈ R ∧ G.Adj u v) ∨
  (u = y ∧ v ∈ R ∧ (G.Adj x v ∨ G.Adj y v)) ∨
  (v = y ∧ u ∈ R ∧ (G.Adj x u ∨ G.Adj y u))))
include mergeAdj in
private theorem merged_palette (G : SimpleGraph V) {R : Finset V}
    {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) (hx : x ∉ R) (hy : y ∉ R)
    (h : (rightMerge G R x y).Colorable 5) :
    ∃ f : V → Fin 5, f x = f y ∧
      ∀ {u v}, u ∈ insert x (insert y R) → v ∈ insert x (insert y R) →
        G.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := h
  let f (u : V) := if u = x then c y else c u
  have fterm : f x = c y := if_pos rfl
  have fother {u : V} (hu : u ≠ x) : f u = c u := if_neg hu
  have hterminal {u : V} (hu : u ∈ R) (he : G.Adj x u ∨ G.Adj y u) : c y ≠ c u := by
    apply c.valid
    apply (mergeAdj ..).mpr
    exact ⟨fun eq => hy (eq ▸ hu), Or.inr (Or.inl ⟨rfl, hu, he⟩)⟩
  refine ⟨f, fterm.trans (fother hxy.symm).symm, ?_⟩
  intro u v hu hv e
  simp only [Finset.mem_insert] at hu hv
  rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
  · exact (G.loopless.irrefl _ e).elim
  · exact (hn e).elim
  · rw [fterm, fother (fun eq => hx (eq ▸ hv))]
    exact hterminal hv (Or.inl e)
  · exact (hn e.symm).elim
  · exact (G.loopless.irrefl _ e).elim
  · rw [fother hxy.symm, fother (fun eq => hx (eq ▸ hv))]
    exact hterminal hv (Or.inr e)
  · rw [fother (fun eq => hx (eq ▸ hu)), fterm]
    exact (hterminal hu (Or.inl e.symm)).symm
  · rw [fother (fun eq => hx (eq ▸ hu)), fother hxy.symm]
    exact (hterminal hu (Or.inr e.symm)).symm
  · rw [fother (fun eq => hx (eq ▸ hu)), fother (fun eq => hx (eq ▸ hv))]
    exact c.valid (show (rightMerge G R x y).Adj _ _ from (mergeAdj ..).mpr ⟨G.ne_of_adj e, Or.inl ⟨hu, hv, e⟩⟩)

include addAdj in
private theorem added_palette (G : SimpleGraph V) {L : Finset V}
    {x y : V} (hxy : x ≠ y) (h : (leftAdd G L x y).Colorable 5) :
    ∃ f : V → Fin 5, f x ≠ f y ∧
      ∀ {u v}, u ∈ insert x (insert y L) → v ∈ insert x (insert y L) →
        G.Adj u v → f u ≠ f v := by
  obtain ⟨c⟩ := h
  refine ⟨c, c.valid ((addAdj ..).mpr (Or.inr ⟨Or.inl ⟨rfl,rfl⟩, hxy⟩)), ?_⟩
  exact fun {_ _} hu hv e => c.valid ((addAdj ..).mpr (Or.inl ⟨hu, hv, e⟩))

include addAdj mergeAdj in
private theorem color_separation_oriented (G : SimpleGraph V)
    {L R : Finset V} {x y : V} (hxy : x ≠ y) (hxR : x ∉ R) (hyR : y ∉ R)
    (hLR : Disjoint L R)
    (hcover : ∀ {u v}, G.Adj u v →
      (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L)) ∨
      (u ∈ insert x (insert y R) ∧ v ∈ insert x (insert y R)))
    {f g : V → Fin 5} (heq : f x = f y) (hne : g x ≠ g y)
    (hf : ∀ {u v}, u ∈ insert x (insert y L) → v ∈ insert x (insert y L) →
      G.Adj u v → f u ≠ f v)
    (hg : ∀ {u v}, u ∈ insert x (insert y R) → v ∈ insert x (insert y R) →
      G.Adj u v → g u ≠ g v)
    (hmod : (leftAdd G L x y).Colorable 5 ∨ (rightMerge G R x y).Colorable 5) :
    G.Colorable 5 := by
  have inter : ∀ u ∈ insert x (insert y L), u ∈ insert x (insert y R) →
      u = x ∨ u = y := by
    simp only [Finset.mem_insert]
    intro u hu hv
    exact Or.elim hu Or.inl (fun h => Or.elim h Or.inr (fun hl =>
      Or.elim hv Or.inl (fun h' => Or.elim h' Or.inr (fun hr =>
        (Finset.disjoint_left.mp hLR hl hr).elim))))
  rcases hmod with hl | hr
  · obtain ⟨a, ha, hpa⟩ := added_palette addAdj G hxy hl
    exact glue_palette G hpa hg inter hcover ⟨fun h => (hne h).elim, fun h => (ha h).elim⟩
  · have hn : ¬ G.Adj x y := fun e =>
      hf (by simp) (by simp) e heq
    obtain ⟨a, ha, hpa⟩ := merged_palette mergeAdj G hxy hn hxR hyR hr
    exact glue_palette G hf hpa inter hcover ⟨fun _ => heq, fun _ => ha⟩
include addAdj in
private theorem add_support (G : SimpleGraph V)
    {L : Finset V} {x y u v : V} (e : (leftAdd G L x y).Adj u v) :
    u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L) := by
  rcases (addAdj ..).mp e with e | e
  · exact ⟨e.1, e.2.1⟩
  · rcases e.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

include mergeAdj in
private theorem merge_support (G : SimpleGraph V)
    {R : Finset V} {x y u v : V} (e : (rightMerge G R x y).Adj u v) :
    u ∈ insert y R ∧ v ∈ insert y R := by
  rcases ((mergeAdj ..).mp e).2 with ⟨hu,hv,_⟩ | ⟨rfl,hv,_⟩ | ⟨rfl,hu,_⟩ <;> simp [*]


end
private theorem induce_decomposable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (h : (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) G) (S : Set V) : (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) (G.induce S) := by
  obtain ⟨F, D, rfl, hF, hD⟩ := h
  exact ⟨F.induce S, D.induce S, rfl,
    OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.isDegenerate_induce F S hF,
    OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.isDegenerate_induce D S hD⟩

private theorem minimal_has_no_separation {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hdeg : (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) G) (hnc : ¬ G.Colorable 5)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) H → H.Colorable 5)
    (x y : V) (hxy : x ≠ y) (L R : Finset V) (hl : L.Nonempty) (hr : R.Nonempty)
    (hd : Disjoint L R) (hxL : x ∉ L) (hyL : y ∉ L) (hxR : x ∉ R) (hyR : y ∉ R)
    (hedge : ∀ {u v}, G.Adj u v →
      (u ∈ insert x (insert y L) ∧ v ∈ insert x (insert y L)) ∨
      (u ∈ insert x (insert y R) ∧ v ∈ insert x (insert y R))) : False := by
  classical
  obtain ⟨leftAdd, rightMerge, addAdj, mergeAdj, decomposable_leftAdd_or_rightMerge⟩ :=
    separator_operations (V := V)
  have proper : ∀ {S : Finset V} {w : V}, w ∉ S → ∀ H : SimpleGraph V,
      (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) H → (H.induce (S : Set V)).Colorable 5 := by
    intro S w hw H hH
    apply hmin _ _ _ (induce_decomposable H hH _)
    exact Fintype.card_subtype_lt (p := fun u => u ∈ S) (x := w) hw
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hr
  have aR : a ∉ insert x (insert y R) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hxL (h ▸ ha), fun h => hyL (h ▸ ha), Finset.disjoint_left.mp hd ha⟩
  have bL : b ∉ insert x (insert y L) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hxR (h ▸ hb), fun h => hyR (h ▸ hb), Finset.disjoint_left.mp hd.symm hb⟩
  obtain ⟨f,hf⟩ := extend_induced_coloring G (proper bL G hdeg)
  obtain ⟨g,hg⟩ := extend_induced_coloring G (proper aR G hdeg)
  have inter : ∀ u ∈ insert x (insert y L), u ∈ insert x (insert y R) → u = x ∨ u = y := by
    simp only [Finset.mem_insert]
    intro u hu hv
    by_contra! h
    exact Finset.disjoint_left.mp hd ((hu.resolve_left h.1).resolve_left h.2)
      ((hv.resolve_left h.1).resolve_left h.2)
  have choices : ∀ {S T : Finset V}, Disjoint S T → x ∉ S → y ∉ S → x ∉ T → y ∉ T →
      (∃ w, w ∉ insert x (insert y S)) →
      (leftAdd G S x y).Colorable 5 ∨ (rightMerge G T x y).Colorable 5 := by
    intro S T hst xS yS xT yT ⟨w,hw⟩
    rcases decomposable_leftAdd_or_rightMerge hdeg hst xS yS xT yT hxy with h | h
    · exact Or.inl (colorable_of_induced_support _ (add_support addAdj G)
        (proper hw _ h))
    · have hx : x ∉ insert y T := by simp [hxy,xT]
      exact Or.inr (colorable_of_induced_support _ (merge_support mergeAdj G)
        (proper hx _ h))
  apply hnc
  by_cases hpat : g x = g y ↔ f x = f y
  · exact glue_palette G hf hg inter hedge hpat
  · by_cases heq : f x = f y
    · have hne : g x ≠ g y := fun e => hpat ⟨fun _ => heq,fun _ => e⟩
      exact color_separation_oriented addAdj mergeAdj G hxy hxR hyR hd hedge heq hne hf hg
        (choices hd hxL hyL hxR hyR ⟨b,bL⟩)
    · have h : g x = g y := by
        by_contra hn
        exact hpat ⟨fun e => (hn e).elim,fun e => (heq e).elim⟩
      exact color_separation_oriented addAdj mergeAdj G hxy hxL hyL hd.symm (fun e => (hedge e).symm)
        h heq hg hf (choices hd.symm hxR hyR hxL hyL ⟨a,aR⟩)

private theorem cover_pairs {a b c d e f g h : Prop} (p : a ∨ b ∨ c ∨ d)
    (q : e ∨ f ∨ g ∨ h) (r : ¬ (c ∧ h)) (s : ¬ (g ∧ d)) :
    ((a ∨ b ∨ c) ∧ (e ∨ f ∨ g)) ∨ ((a ∨ b ∨ d) ∧ (e ∨ f ∨ h)) := by tauto

set_option maxHeartbeats 1200000 in
private theorem minimal_connected_after_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hdeg : (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) G) (hnc : ¬ G.Colorable 5)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) H → H.Colorable 5)
    (hn : 3 ≤ Fintype.card V) (x y : V) (hxy : x ≠ y) :
    (G.induce {v : V | v ≠ x ∧ v ≠ y}).Connected := by
  classical
  let S : Set V := {v : V | v ≠ x ∧ v ≠ y}
  let H := G.induce S
  have hne : Nonempty S := by
    by_contra hempty
    have h : IsEmpty S := not_nonempty_iff.mp hempty
    have hsub : (Finset.univ : Finset V) ⊆ {x,y} := by
      intro u _
      by_cases hx : u = x
      · simp [hx]
      by_cases hy : u = y
      · simp [hy]
      exact (h.false ⟨u,hx,hy⟩).elim
    have hcard := Finset.card_le_card hsub
    simp [hxy] at hcard
    omega
  refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) hne
  by_contra hnr
  let L := Finset.univ.filter (fun u => ∃ hu : u ∈ S, H.Reachable a ⟨u,hu⟩)
  let R := Finset.univ.filter (fun u => u ∈ S ∧ u ∉ L)
  have auxL {u : V} : u ∈ L ↔ ∃ hu : u ∈ S, H.Reachable a ⟨u,hu⟩ := by simp [L]
  have auxR {u : V} : u ∈ R ↔ u ∈ S ∧ u ∉ L := by simp [R]
  have hd : Disjoint L R := Finset.disjoint_left.mpr (fun _ hu hv => (auxR.mp hv).2 hu)
  have sl {u : V} (hu : u ∈ L) : u ∈ S := (auxL.mp hu).choose
  have sr {u : V} (hu : u ∈ R) : u ∈ S := (auxR.mp hu).1
  have lr {u v : V} (hu : u ∈ L) (hv : v ∈ R) : ¬ G.Adj u v := by
    intro e
    obtain ⟨us,ur⟩ := auxL.mp hu
    exact (auxR.mp hv).2 (auxL.mpr ⟨sr hv,ur.trans
      (show H.Adj ⟨u,us⟩ ⟨v,sr hv⟩ from e).reachable⟩)
  have aL : a.val ∈ L := auxL.mpr ⟨a.property, .refl a⟩
  have bR : b.val ∈ R := auxR.mpr ⟨b.property,fun h => hnr (auxL.mp h).choose_spec⟩
  apply minimal_has_no_separation G hdeg hnc hmin x y hxy L R ⟨a.val,aL⟩ ⟨b.val,bR⟩ hd
    (fun h => (sl h).1 rfl) (fun h => (sl h).2 rfl)
    (fun h => (sr h).1 rfl) (fun h => (sr h).2 rfl)
  have cls (u : V) : u = x ∨ u = y ∨ u ∈ L ∨ u ∈ R := by
    by_cases h₁ : u = x
    · exact Or.inl h₁
    by_cases h₂ : u = y
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr (or_iff_not_imp_left.mpr (fun h => auxR.mpr ⟨⟨h₁,h₂⟩, h⟩)))
  intro u v huv
  simp only [Finset.mem_insert]
  have h₁ := cls u
  have h₂ := cls v
  have nc₁ : ¬ (u ∈ L ∧ v ∈ R) := fun h => lr h.1 h.2 huv
  have nc₂ : ¬ (v ∈ L ∧ u ∈ R) := fun h => lr h.1 h.2 huv.symm
  exact cover_pairs h₁ h₂ nc₁ nc₂
open OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1
open OMA.S_opg_coloring_the_union_of_degenerate_graphs

/-- A minimum-order counterexample has no separating pair. The minimum is taken
over all decomposable graphs, so the argument applies to both modified sides. -/
theorem exists_three_connected_obstruction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) G) (hbad : ¬ G.Colorable 5) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (F D : SimpleGraph W),
      Fintype.card W ≤ Fintype.card V ∧ 8 ≤ Fintype.card W ∧
      Disjoint F D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2 ∧
      ¬ (F ⊔ D).Colorable 5 ∧ (F ⊔ D).Connected ∧
      (∀ v : W, ((F ⊔ D).induce {u : W | u ≠ v}).Connected) ∧
      (∀ x y : W, x ≠ y → ((F ⊔ D).induce {u : W | u ≠ x ∧ u ≠ y}).Connected) ∧
      (∀ v : W, ((F ⊔ D).induce {u : W | u ≠ v}).Colorable 5) ∧
      (∀ v : W, 5 ≤ (F ⊔ D).degree v) ∧ 3 ≤ F.maxDegree ∧ 4 ≤ D.maxDegree ∧
      (5 * Fintype.card W ≤ 2 * (F ⊔ D).edgeFinset.card) ∧
      (∀ (U : Type) [Fintype U] [DecidableEq U] (E K : SimpleGraph U)
        [DecidableRel E.Adj] [DecidableRel K.Adj], Fintype.card U < Fintype.card W →
        IsDegenerate E 1 → IsDegenerate K 2 → (E ⊔ K).Colorable 5) := by
  classical
  let P (n : ℕ) := ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W),
    Fintype.card W = n ∧ (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) H ∧ ¬ H.Colorable 5
  have hex : ∃ n, P n := ⟨Fintype.card V, V, inferInstance, inferInstance, G, rfl, hG, hbad⟩
  let n := Nat.find hex
  have hn : n ≤ Fintype.card V :=
    Nat.find_min' hex ⟨V, inferInstance, inferInstance, G, rfl, hG, hbad⟩
  obtain ⟨W, fW, dW, H, hW, hdec, hnc⟩ := Nat.find_spec hex
  let _ := fW
  let _ := dW
  have hmin : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U),
      Fintype.card U < Fintype.card W → (fun (K : SimpleGraph _) => ∃ F D : SimpleGraph _, K = F ⊔ D ∧ IsDegenerate F 1 ∧ IsDegenerate D 2) K → K.Colorable 5 := by
    intro U _ _ K hlt hK
    by_contra hncK
    exact Nat.find_min hex (show Fintype.card U < n by simpa only [hW] using hlt)
      ⟨U, inferInstance, inferInstance, K, rfl, hK, hncK⟩
  have hcrit : ∀ v : W, (H.induce {u : W | u ≠ v}).Colorable 5 := by
    intro v
    exact hmin _ _ (Fintype.card_subtype_lt (x := v) (p := fun u => u ≠ v) (not_not.mpr rfl))
      (induce_decomposable H hdec _)
  have hn6 : 6 ≤ Fintype.card W := by
    by_contra! h
    exact hnc (colorable_of_card_le H (by omega))
  have hconnected := connected_of_critical H hnc hcrit
  have hsingle := two_connected_of_critical H (by omega) hnc hcrit
  have hpair := minimal_connected_after_pair H hdec hnc hmin (by omega)
  obtain ⟨F', D, heq, hF', hD⟩ := hdec
  obtain ⟨F, hF_def⟩ : ∃ F : SimpleGraph W, F = F' \ D := ⟨_, rfl⟩
  have hF : IsDegenerate F 1 := isDegenerate_of_le (show F ≤ F' from hF_def ▸ sdiff_le) hF'
  have hdis : Disjoint F D := hF_def ▸ disjoint_sdiff_self_left
  have hs : F ⊔ D = H := (show F ⊔ D = F' ⊔ D from hF_def ▸ sdiff_sup_self D F').trans heq.symm
  have hnc' : ¬ (F ⊔ D).Colorable 5 := by rwa [hs]
  have hcrit' : ∀ v : W, ((F ⊔ D).induce {u : W | u ≠ v}).Colorable 5 := by rwa [hs]
  have hmin' := min_degree_ge_five (F ⊔ D) hnc' hcrit'
  have hcard := edge_bound_union F D hF hD (by omega)
  have hdegSum : 5 * Fintype.card W ≤
      2 * (@SimpleGraph.edgeFinset W (F ⊔ D) (F.fintypeEdgeSetSup D)).card := by
    rw [card_edgeFinset_congr (F ⊔ D) (i2 := (F ⊔ D).fintypeEdgeSet),
      ← (F ⊔ D).sum_degrees_eq_twice_card_edges]
    have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset W)) => hmin' v)
    simpa [mul_comm] using h
  have h8 : 8 ≤ Fintype.card W := by omega
  have hsmall : ∀ (U : Type) [Fintype U] [DecidableEq U] (E K : SimpleGraph U)
        [DecidableRel E.Adj] [DecidableRel K.Adj], Fintype.card U < Fintype.card W →
        IsDegenerate E 1 → IsDegenerate K 2 → (E ⊔ K).Colorable 5 := by
    intro U _ _ E K _ _ hlt he hk
    exact hmin U _ hlt ⟨E, K, rfl, isDegenerate_congr_dec E he, isDegenerate_congr_dec K hk⟩
  have hne : (Finset.univ : Finset W).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hf, hd⟩ := maxDegree_bounds F D hne hF hD hmin'
  have hdegLower : 5 * Fintype.card W ≤ 2 * (F ⊔ D).edgeFinset.card := by
    rw [card_edgeFinset_congr (F ⊔ D) (i2 := F.fintypeEdgeSetSup D)]
    exact hdegSum
  refine ⟨W, fW, dW, F, D, ?_, h8, hdis, hF, hD, ?_, ?_, ?_, ?_, ?_, hmin', hf, hd,
    hdegLower, hsmall⟩
  · simpa only [hW] using hn
  all_goals
    rw [hs]
    assumption
/-
The parent reduction by @julianibarz establishes 2-connectivity and excludes
the 11-vertex Ore example conditional on critical graph estimates. The 1995
paper of R. Klein and J. Schönheim, Australas. J. Combin. 12, 201–208,
studies preservation of non-decomposability under Hajós conjunctions and
restricted Ore mergers. Here a minimum counterexample has no separating
pair. The separator argument treats arbitrary neighborhoods of the terminals.

Kostochka and Yancey, “A Brooks-type result for sparse critical graphs”,
arXiv:1408.0482, Theorems 4 and 6, settle the boundary in H2
mathematically. A 6-critical subgraph spans by vertex-criticality.
At n = 8, 9, 10 its minimum possible edge count exceeds 3n − 4.
At n = 11 equality forces a single Ore composition of two copies of K₆,
with a separating vertex pair. For n ≥ 12 the degree-sum lower bound
(28n − 18)/5 exceeds 5n + 2. The formal reduction below retains H2 as
an explicit obligation.
-/

/-- The dense, 3-connected case in the range of the parent's H3. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    12 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    5 * Fintype.card V + 3 ≤ 2 * (F ⊔ D).edgeFinset.card →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) → (F ⊔ D).Colorable 5

/-- The complementary small-order or low-density case at a minimum obstruction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F D : SimpleGraph V)
    [DecidableRel F.Adj] [DecidableRel D.Adj],
    8 ≤ Fintype.card V → IsDegenerate F 1 → IsDegenerate D 2 → Disjoint F D →
    (F ⊔ D).Connected → (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Connected) →
    (∀ x y : V, x ≠ y → ((F ⊔ D).induce {u : V | u ≠ x ∧ u ≠ y}).Connected) →
    (∀ v : V, 5 ≤ (F ⊔ D).degree v) → 3 ≤ F.maxDegree → 4 ≤ D.maxDegree →
    (∀ v : V, ((F ⊔ D).induce {u : V | u ≠ v}).Colorable 5) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] (E K : SimpleGraph U)
      [DecidableRel E.Adj] [DecidableRel K.Adj], Fintype.card U < Fintype.card V →
      IsDegenerate E 1 → IsDegenerate K 2 → (E ⊔ K).Colorable 5) →
    (Fintype.card V ≤ 11 ∨
      (12 ≤ Fintype.card V ∧ 5 * Fintype.card V ≤ 2 * (F ⊔ D).edgeFinset.card ∧
        2 * (F ⊔ D).edgeFinset.card ≤ 5 * Fintype.card V + 2)) → (F ⊔ D).Colorable 5

theorem main : H1 → H2 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.H3 := by
  intro hdense hboundary V _ _ F D _ _ _ hF hD _ _ _ _ _ _ _ _
  classical
  by_contra hn
  obtain ⟨W, fW, dW, F', D', _, h8, hdis, hF', hD', hbad, hcon, hsingle,
    hpair, hcrit, hmin, hmaxF, hmaxD, hlower, hsmall⟩ :=
    exists_three_connected_obstruction (F ⊔ D)
      ⟨F,D,rfl,isDegenerate_congr_dec F hF,isDegenerate_congr_dec D hD⟩ hn
  let _ := fW
  let _ := dW
  apply hbad
  by_cases h12 : 12 ≤ Fintype.card W
  · by_cases he : 5 * Fintype.card W + 3 ≤ 2 * (F' ⊔ D').edgeFinset.card
    · exact hdense W F' D' h12 hF' hD' hdis hcon hsingle hpair hmin hmaxF hmaxD he hcrit
    · exact hboundary W F' D' h8 hF' hD' hdis hcon hsingle hpair hmin hmaxF hmaxD hcrit hsmall
        (Or.inr ⟨h12,hlower,by omega⟩)
  · exact hboundary W F' D' h8 hF' hD' hdis hcon hsingle hpair hmin hmaxF hmaxD hcrit hsmall
      (Or.inl (by omega))

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1
