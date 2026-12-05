import OMAStatements.S_oeis_a146126

/-!
# A finite criterion for the nine overlapping windows of sum five

The source count is a polynomial of degree at most five from width thirteen.
At high rank certain boundary rows are forced empty, so optional gaps restore
polynomiality at the threshold. Widths four through six are computed in the
kernel. Twelve finite evaluations of the registered board count suffice
for both proposed infinite formulas.
-/

/-!
# The window-sum-five arrays of Hardin

This reduction uses bounded radius-two connected components of the occupied binary cells.
The intermediate argument uses polynomiality from width thirteen and finite values.
The complete written calculation with executable checks is available at
https://github.com/Mapika/open-math-agents/tree/6623b45d87044837635cdaaac5919bac710692d3/research/nine-windows-sum-five.
The earlier A146125 certificate by sobrien032 (upstream PR 44773) handles a related board
with a different window and uses axis compression. This proof uses the nine windows
of A146126 and separates occupied cells at Manhattan distance greater than two.
The six values from widths 13 through 18 force the fifth-degree coefficient to vanish.
The quartic was conjectured by Václav Kotěšovec in 2012 and the series and recurrence by
Colin Barker in 2018.
-/

namespace SquareWindows
open OMA.S_oeis_a146126

private abbrev Point (n : ℕ) := Fin n × Fin n
private def window (n r c : ℕ) : Finset (Point n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)

private theorem shared_axis {n : ℕ} (hn : 4 ≤ n) (u v : Fin n)
    (h : u.val ≤ v.val+1 ∧ v.val ≤ u.val+1) :
    ∃ r ≤ 2, r ≤ u.val ∧ u.val < r+(n-2) ∧ r ≤ v.val ∧ v.val < r+(n-2) := by
  refine ⟨min 2 (min u.val v.val), by omega, ?_⟩
  have := u.isLt
  have := v.isLt
  omega

theorem shared_window {n : ℕ} (hn : 4 ≤ n) {p q : Point n} (h : Adj p q) :
    ∃ r ≤ 2, ∃ c ≤ 2, p ∈ window n r c ∧ q ∈ window n r c := by
  have hb : (p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1) ∧
      (p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1) := by
    rcases h with ⟨he, hw|hw⟩ | ⟨he,hw|hw⟩ <;> simp only [he] <;> omega
  obtain ⟨r,hr,hru,hru',hrv,hrv'⟩ := shared_axis hn _ _ hb.1
  obtain ⟨c,hc,hcu,hcu',hcv,hcv'⟩ := shared_axis hn _ _ hb.2
  exact ⟨r,hr,c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hru,hru',hcu,hcu'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrv,hrv',hcv,hcv'⟩⟩

private def valid {n : ℕ} (x : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, IsSquare (x i j)) ∧ BlockSums (n-2) 5 x ∧
    ∀ p : Point n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2

theorem binary {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ} (hx : valid x)
    (p : Point n) : x p.1 p.2 ≤ 1 := by
  obtain ⟨q,ha,he⟩ := hx.2.2 p
  obtain ⟨r,hr,c,hc,hp,hq⟩ := shared_window hn ha
  have hne : p ≠ q := by
    rintro rfl
    rcases ha with ⟨_, h|h⟩ | ⟨_,h|h⟩ <;> omega
  have inc : ({p,q} : Finset (Point n)) ⊆ window n r c := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have bound := Finset.sum_le_sum_of_subset (f := fun t : Point n => x t.1 t.2) inc
  rw [Finset.sum_pair hne] at bound
  have tot : ∑ t ∈ window n r c, x t.1 t.2 = 5 := hx.2.1 r c (by omega) (by omega)
  rw [tot, he] at bound
  obtain ⟨y,hy⟩ := hx.1 p.1 p.2
  by_cases h : y ≤ 1
  · interval_cases y <;> omega
  · have := Nat.mul_le_mul (show 2 ≤ y by omega) (show 2 ≤ y by omega)
    omega

private def validMask {n : ℕ} (s : Finset (Point n)) : Prop :=
  (∀ r ≤ 2, ∀ c ≤ 2, ((window n r c) ∩ s).card = 5) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private def marked {n : ℕ} (x : Fin n → Fin n → ℕ) := Finset.univ.filter fun p : Point n => x p.1 p.2 = 1
private def board {n : ℕ} (s : Finset (Point n)) (i j : Fin n) : ℕ := if (i,j) ∈ s then 1 else 0

private theorem sum_board {n : ℕ} (s : Finset (Point n)) (r c : ℕ) :
    ∑ t ∈ window n r c, board s t.1 t.2 = ((window n r c) ∩ s).card := by
  simp [board]

private theorem board_marked {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ} (hx : valid x) :
    board (marked x) = x := by
  funext i j
  have h : x i j ≤ 1 := binary hn hx (i,j)
  simp only [board,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> omega

theorem valid_board {n : ℕ} (hn : 4 ≤ n) (s : Finset (Point n)) : valid (board s) ↔ validMask s := by
  have biff (p q : Point n) : board s q.1 q.2 = board s p.1 p.2 ↔ (q ∈ s ↔ p ∈ s) := by
    simp only [board,Prod.mk.eta]
    split_ifs <;> simp_all
  constructor
  · intro h
    refine ⟨fun r hr c hc => ?_, ?_⟩
    · rw [← sum_board]
      exact h.2.1 r c (by omega) (by omega)
    · intro p
      obtain ⟨q,hd,he⟩ := h.2.2 p
      exact ⟨q,hd,(biff _ _).mp he⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold board
      split <;> simp
    · intro r c hr hc
      exact (sum_board s r c).trans (h.1 _ (by omega) _ (by omega))
    · intro p
      obtain ⟨q,hd,he⟩ := h.2 p
      exact ⟨q,hd,(biff _ _).mpr he⟩

theorem source_binary_count {n : ℕ} (hn : 4 ≤ n) :
    a n = Nat.card {s : Finset (Point n) // validMask s} := by
  apply Nat.card_congr
  change {x : Fin n → Fin n → ℕ // valid x} ≃ _
  exact {
    toFun := fun ⟨x,hx⟩ => ⟨marked x,(valid_board hn _).mp ((board_marked hn hx).symm ▸ hx)⟩
    invFun := fun ⟨s,hs⟩ => ⟨board s,(valid_board hn _).mpr hs⟩
    left_inv := fun ⟨_,hx⟩ => Subtype.ext (board_marked hn hx)
    right_inv := fun ⟨s,_⟩ => Subtype.ext (by ext p; simp [marked,board])
  }
end SquareWindows


namespace SquareWindows

private theorem axis_set {n : ℕ} (hn : 13 ≤ n) (s : Finset (Point n)) (hs : s.Nonempty)
    (coord : Point n → Fin n) (bound : ∀ p ∈ s, ∀ q ∈ s, (coord p).val ≤ (coord q).val+10) :
    ∃ r ≤ 2, ∀ p ∈ s, r ≤ (coord p).val ∧ (coord p).val < r+(n-2) := by
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image s (fun p => (coord p).val) hs
  refine ⟨min 2 (coord u).val, by omega, ?_⟩
  intro p hp
  have := hmin _ hp
  have := bound p hp u hu
  have := (coord p).isLt
  omega

theorem local_card {n : ℕ} (hn : 13 ≤ n) {s : Finset (Point n)} (hs : validMask s)
    {c : Finset (Point n)} (hc : c ⊆ s) (b : ∀ p ∈ c, ∀ q ∈ c,
      p.1.val ≤ q.1.val+10 ∧ p.2.val ≤ q.2.val+10) : c.card ≤ 5 := by
  rcases c.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨r,hr,hr'⟩ := axis_set hn c hne Prod.fst (fun p hp q hq => (b p hp q hq).1)
  obtain ⟨t,ht,ht'⟩ := axis_set hn c hne Prod.snd (fun p hp q hq => (b p hp q hq).2)
  have incl : c ⊆ window n r t ∩ s := by
    intro p hp
    have h1 := hr' p hp
    have h2 := ht' p hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.1,h1.2,h2⟩, hc hp⟩
  exact (Finset.card_le_card incl).trans (hs.1 r hr t ht).le

/-- A distance-two step implies these four coordinate bounds. -/
private def Near {n : ℕ} (p q : Point n) : Prop :=
  p.1.val ≤ q.1.val+2 ∧ q.1.val ≤ p.1.val+2 ∧
  p.2.val ≤ q.2.val+2 ∧ q.2.val ≤ p.2.val+2

/-- Connected growth, with one point added beside the existing group at each stage. -/
private inductive Grown (n : ℕ) : Finset (Point n) → Prop
  | one (p : Point n) : Grown n {p}
  | add {c : Finset (Point n)} {q : Point n} (g : Grown n c) (new_point : q ∉ c)
      (linked : ∃ p ∈ c, Near p q) : Grown n (insert q c)

private theorem spread {n : ℕ} {c : Finset (Point n)} (g : Grown n c) :
    ∀ p ∈ c, ∀ q ∈ c, p.1.val ≤ q.1.val+2*(c.card-1) ∧ p.2.val ≤ q.2.val+2*(c.card-1) := by
  induction g with
  | one => simp
  | @add c z g hz hl ih =>
    obtain ⟨u,hu,hu1,hu2,hu3,hu4⟩ := hl
    have ce : 0 < c.card := Finset.card_pos.mpr ⟨_,hu⟩
    rw [Finset.card_insert_of_notMem hz]
    intro p hp q hq
    simp only [Finset.mem_insert] at hp hq
    rcases hp with rfl|hp <;> rcases hq with rfl|hq
    · omega
    · have := ih u hu q hq
      omega
    · have := ih p hp u hu
      omega
    · have := ih p hp q hq
      omega

theorem cluster_card {n : ℕ} (hn : 13 ≤ n) {s : Finset (Point n)} (hs : validMask s)
    {c : Finset (Point n)} (g : Grown n c) (hc : c ⊆ s) : c.card ≤ 5 := by
  induction g with
  | one => simp
  | @add c q g hq hl ih =>
    have prev : c.card ≤ 5 := ih (fun p hp => hc (Finset.mem_insert_of_mem hp))
    have lim : (insert q c).card ≤ 6 := by rw [Finset.card_insert_of_notMem hq]; omega
    apply local_card hn hs hc
    intro p hp z hz
    have := spread (Grown.add g hq hl) p hp z hz
    omega

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146126

private theorem adj_sym {n : ℕ} {p q : Point n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl ⟨h.symm,k.symm⟩
  · exact Or.inr ⟨h.symm,k.symm⟩

/-- Manhattan distance at most two without introducing integer coordinates. -/
private def linked {n : ℕ} (p q : Point n) : Prop :=
  p = q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q

private theorem linked_sym {n : ℕ} {p q : Point n} (h : linked p q) : linked q p := by
  rcases h with rfl|h|⟨z,h1,h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (adj_sym h))
  · exact Or.inr (Or.inr ⟨z,adj_sym h2,adj_sym h1⟩)

private theorem adj_bounds {n : ℕ} {p q : Point n} (h : Adj p q) :
    p.1.val ≤ q.1.val+1 ∧ q.1.val ≤ p.1.val+1 ∧
    p.2.val ≤ q.2.val+1 ∧ q.2.val ≤ p.2.val+1 := by
  rcases h with ⟨he,hw|hw⟩ | ⟨he,hw|hw⟩ <;> simp only [he] <;> omega

private theorem linked_near {n : ℕ} {p q : Point n} (h : linked p q) : Near p q := by
  unfold Near
  rcases h with rfl|h|⟨z,h1,h2⟩
  · omega
  · have := adj_bounds h
    omega
  · have := adj_bounds h1
    have := adj_bounds h2
    omega

private inductive Connected {n : ℕ} : Finset (Point n) → Prop
  | one (p : Point n) : Connected {p}
  | add {c : Finset (Point n)} {q : Point n} (g : Connected c) (fresh : q ∉ c)
      (link : ∃ p ∈ c, linked p q) : Connected (insert q c)

theorem Connected.grown {n : ℕ} {c : Finset (Point n)} (h : Connected c) : Grown n c := by
  induction h with
  | one p => exact .one p
  | add _ fresh link ih =>
    obtain ⟨p,hp,h⟩ := link
    exact .add ih fresh ⟨p,hp,linked_near h⟩

private def closedInside {n : ℕ} (s c : Finset (Point n)) : Prop :=
  ∀ p ∈ c, ∀ q ∈ s, linked p q → q ∈ c

private def component {n : ℕ} (s c : Finset (Point n)) : Prop :=
  c ⊆ s ∧ Connected c ∧ closedInside s c

private theorem extend {n : ℕ} {s c : Finset (Point n)} (hc : c ⊆ s) (h : Connected c) :
    ∃ d, c ⊆ d ∧ component s d := by
  classical
  by_cases done : closedInside s c
  · exact ⟨c,Finset.Subset.rfl,hc,h,done⟩
  · unfold closedInside at done
    push Not at done
    obtain ⟨p,hp,q,hqs,link,fresh⟩ := done
    have grow := Connected.add h fresh ⟨p,hp,link⟩
    have sub : insert q c ⊆ s := Finset.insert_subset hqs hc
    obtain ⟨d,inc,hd⟩ := extend sub grow
    exact ⟨d,Finset.Subset.trans (Finset.subset_insert _ _) inc,hd⟩
termination_by s.card - c.card
decreasing_by
  have hlt := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem fresh] at hlt ⊢
  omega

theorem exists_component {n : ℕ} {s : Finset (Point n)} {p : Point n} (hp : p ∈ s) :
    ∃ d, p ∈ d ∧ component s d := by
  obtain ⟨d,hd,h⟩ := extend (Finset.singleton_subset_iff.mpr hp) (Connected.one p)
  exact ⟨d,hd (Finset.mem_singleton_self p),h⟩

private theorem connected_in_closed {n : ℕ} {s c d : Finset (Point n)}
    (hc : Connected c) (hs : c ⊆ s) (hd : closedInside s d) :
    ∀ z ∈ c, z ∈ d → c ⊆ d := by
  induction hc with
  | one p => simp
  | @add c q g fresh link ih =>
    obtain ⟨u,hu,hl⟩ := link
    have sc : c ⊆ s := (Finset.subset_insert _ _).trans hs
    have sq : q ∈ s := hs (Finset.mem_insert_self _ _)
    intro z hz hzd
    have prev : c ⊆ d := by
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ih sc u hu (hd _ hzd _ (sc hu) (linked_sym hl))
      · exact ih sc z hz hzd
    exact Finset.insert_subset (hd u (prev hu) q sq hl) prev

theorem component_unique {n : ℕ} {s c d : Finset (Point n)} (hc : component s c)
    (hd : component s d) {p : Point n} (hpc : p ∈ c) (hpd : p ∈ d) : c = d :=
  Finset.Subset.antisymm (connected_in_closed hc.2.1 hc.1 hd.2.2 p hpc hpd)
    (connected_in_closed hd.2.1 hd.1 hc.2.2 p hpd hpc)

private def goodNeighbours {n : ℕ} (s : Finset (Point n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

theorem component_good {n : ℕ} {s c : Finset (Point n)} (hs : goodNeighbours s)
    (hc : component s c) : goodNeighbours c := by
  intro p
  obtain ⟨q,hq,he⟩ := hs p
  refine ⟨q,hq,?_,?_⟩
  · intro h
    exact hc.2.2 q h p (he.mp (hc.1 h)) (Or.inr (Or.inl (adj_sym hq)))
  · intro h
    exact hc.2.2 p h q (he.mpr (hc.1 h)) (Or.inr (Or.inl hq))

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146126

private noncomputable def components {n : ℕ} (s : Finset (Point n)) : Finset (Finset (Point n)) := by
  classical
  exact s.powerset.filter (component s)

theorem mem_components {n : ℕ} {s c : Finset (Point n)} : c ∈ components s ↔ component s c := by
  classical
  simp only [components, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

private def occupied {n : ℕ} (F : Finset (Finset (Point n))) := F.biUnion id

theorem mem_occupied {n : ℕ} {F : Finset (Finset (Point n))} {p : Point n} :
    p ∈ occupied F ↔ ∃ c ∈ F, p ∈ c := Finset.mem_biUnion

theorem occupied_components {n : ℕ} (s : Finset (Point n)) : occupied (components s) = s := by
  ext p
  rw [mem_occupied]
  constructor
  · rintro ⟨c,hc,hp⟩
    exact (mem_components.mp hc).1 hp
  · intro hp
    obtain ⟨c,hpc,hc⟩ := exists_component hp
    exact ⟨c,mem_components.mpr hc,hpc⟩

private def separated {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  ∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d, linked p q → c = d

theorem components_separated {n : ℕ} (s : Finset (Point n)) : separated (components s) := by
  intro c hc d hd p hp q hq hl
  have cc := mem_components.mp hc
  have cd := mem_components.mp hd
  exact component_unique cc cd (cc.2.2 p hp q (cd.1 hq) hl) hq

private theorem connected_nonempty {n : ℕ} {c : Finset (Point n)} (h : Connected c) : c.Nonempty := by
  cases h with
  | one p => exact ⟨p,by simp⟩
  | add _ _ _ => exact ⟨_,Finset.mem_insert_self _ _⟩

private theorem component_of_family {n : ℕ} {F : Finset (Finset (Point n))}
    (sep : separated F) {c} (hc : c ∈ F) (con : Connected c) : component (occupied F) c := by
  refine ⟨fun p hp => mem_occupied.mpr ⟨c,hc,hp⟩,con,?_⟩
  intro p hp q hq hl
  obtain ⟨d,hd,hqd⟩ := mem_occupied.mp hq
  exact (sep c hc d hd p hp q hqd hl) ▸ hqd

theorem components_occupied {n : ℕ} {F : Finset (Finset (Point n))}
    (sep : separated F) (con : ∀ c ∈ F, Connected c) : components (occupied F) = F := by
  ext c
  rw [mem_components]
  constructor
  · intro hc
    obtain ⟨p,hp⟩ := connected_nonempty hc.2.1
    obtain ⟨d,hd,hpd⟩ := mem_occupied.mp (hc.1 hp)
    exact (component_unique hc (component_of_family sep hd (con d hd)) hp hpd) ▸ hd
  · intro hc
    exact component_of_family sep hc (con c hc)

private theorem has_neighbour {n : ℕ} (hn : 2 ≤ n) (p : Point n) : ∃ q, Adj p q := by
  have hi := p.1.isLt
  by_cases hz : p.1.val = 0
  · exact ⟨(⟨1,by omega⟩,p.2),Or.inr ⟨rfl,Or.inl (by simp [hz])⟩⟩
  · exact ⟨(⟨p.1.val-1,by omega⟩,p.2),Or.inr ⟨rfl,Or.inr (by change p.1.val-1+1 = p.1.val; omega)⟩⟩

private theorem adjacent_sym {n : ℕ} {p q : Point n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl ⟨h.symm,k.symm⟩
  · exact Or.inr ⟨h.symm,k.symm⟩

theorem occupied_good {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset (Point n))}
    (sep : separated F) (good : ∀ c ∈ F, goodNeighbours c) : goodNeighbours (occupied F) := by
  classical
  intro p
  by_cases hp : p ∈ occupied F
  · obtain ⟨c,hc,hpc⟩ := mem_occupied.mp hp
    obtain ⟨q,hq,he⟩ := good c hc p
    exact ⟨q,hq,iff_of_true (mem_occupied.mpr ⟨c,hc,he.mpr hpc⟩) hp⟩
  · obtain ⟨u,hu⟩ := has_neighbour hn p
    by_cases hm : u ∈ occupied F
    · obtain ⟨c,hc,huc⟩ := mem_occupied.mp hm
      obtain ⟨q,hq,he⟩ := good c hc p
      have hqc : q ∉ c := fun h => hp (mem_occupied.mpr ⟨c,hc,he.mp h⟩)
      refine ⟨q,hq,iff_of_false ?_ hp⟩
      intro h
      obtain ⟨d,hd,hqd⟩ := mem_occupied.mp h
      have same := sep c hc d hd u huc q hqd (Or.inr (Or.inr ⟨p,adjacent_sym hu,hq⟩))
      exact hqc (same ▸ hqd)
    · exact ⟨u,hu,iff_of_false hm hp⟩

private def legalFamily {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  (∀ c ∈ F, Connected c ∧ c.card ≤ 5 ∧ goodNeighbours c) ∧ separated F ∧
    ∀ r ≤ 2, ∀ t ≤ 2, ((window n r t) ∩ occupied F).card = 5

theorem valid_iff_family {n : ℕ} (hn : 13 ≤ n) {s : Finset (Point n)} :
    validMask s ↔ legalFamily (components s) := by
  rw [legalFamily,occupied_components]
  constructor
  · intro hs
    refine ⟨?_,components_separated _,hs.1⟩
    intro c hc
    have h := mem_components.mp hc
    exact ⟨h.2.1,cluster_card hn hs h.2.1.grown h.1,component_good hs.2 h⟩
  · rintro ⟨hg,hsep,hw⟩
    refine ⟨hw,?_⟩
    rw [←occupied_components s]
    exact occupied_good (by omega) hsep (fun c hc => (hg c hc).2.2)

theorem legal_occupied {n : ℕ} (hn : 13 ≤ n) {F : Finset (Finset (Point n))}
    (hF : legalFamily F) : validMask (occupied F) := by
  exact ⟨hF.2.2,occupied_good (by omega) hF.2.1 (fun c hc => (hF.1 c hc).2.2)⟩

private noncomputable def familyEquiv {n : ℕ} (hn : 13 ≤ n) :
    {s : Finset (Point n) // validMask s} ≃ {F : Finset (Finset (Point n)) // legalFamily F} where
  toFun s := ⟨components s.val,(valid_iff_family hn).mp s.property⟩
  invFun F := ⟨occupied F.val,legal_occupied hn F.property⟩
  left_inv s := Subtype.ext (occupied_components s.val)
  right_inv F := Subtype.ext (components_occupied F.property.2.1 (fun c hc => (F.property.1 c hc).1))

theorem source_family_count {n : ℕ} (hn : 13 ≤ n) :
    a n = Nat.card {F : Finset (Finset (Point n)) // legalFamily F} :=
  (source_binary_count (by omega)).trans (Nat.card_congr (familyEquiv hn))

end SquareWindows


namespace SquareWindows

/-- The exponent of one window in the product of the placement monomials. -/
theorem additive_exponent {n : ℕ} {F : Finset (Finset (Point n))} (sep : separated F)
    (w : Finset (Point n)) : ((occupied F) ∩ w).card = ∑ c ∈ F, (c ∩ w).card := by
  classical
  unfold occupied
  rw [Finset.biUnion_inter]
  apply Finset.card_biUnion
  intro c hc d hd ne
  apply Finset.disjoint_left.mpr
  intro p hpc hpd
  have hl : linked p p := Or.inl rfl
  exact ne (sep c hc d hd p (Finset.mem_inter.mp hpc).1 p (Finset.mem_inter.mp hpd).1 hl)

/-- An intrinsic finite cut condition for distance-two connectivity. -/
private def cutConnected {n : ℕ} (c : Finset (Point n)) : Prop :=
  c.Nonempty ∧ ∀ d : Finset (Point n), d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, linked p q → q ∈ d) → d = c

theorem connected_iff_cut {n : ℕ} {c : Finset (Point n)} : Connected c ↔ cutConnected c := by
  constructor
  · intro h
    refine ⟨connected_nonempty h,?_⟩
    intro d hd sub closed
    obtain ⟨p,hp⟩ := hd
    exact Finset.Subset.antisymm sub (connected_in_closed h Finset.Subset.rfl closed p (sub hp) hp)
  · rintro ⟨⟨p,hp⟩,cut⟩
    obtain ⟨d,hd,comp⟩ := exists_component hp
    have same := cut d ⟨p,hd⟩ comp.1 comp.2.2
    exact same ▸ comp.2.1

private def admissible {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  (∀ c ∈ F, cutConnected c ∧ c.card ≤ 5 ∧ goodNeighbours c) ∧ separated F ∧
  ∀ r ≤ 2, ∀ t ≤ 2, (∑ c ∈ F, (c ∩ window n r t).card) = 5

theorem legal_iff_admissible {n : ℕ} {F : Finset (Finset (Point n))} :
    legalFamily F ↔ admissible F := by
  simp only [admissible,←connected_iff_cut]
  constructor
  · rintro ⟨c,sep,h⟩
    refine ⟨c,sep,fun r hr t ht => ?_⟩
    rw [← additive_exponent sep,Finset.inter_comm]
    exact h r hr t ht
  · rintro ⟨c,sep,h⟩
    refine ⟨c,sep,fun r hr t ht => ?_⟩
    rw [Finset.inter_comm,additive_exponent sep]
    exact h r hr t ht

theorem source_admissible_count {n : ℕ} (hn : 13 ≤ n) :
    OMA.S_oeis_a146126.a n = Nat.card {F : Finset (Finset (Point n)) // admissible F} :=
  (source_family_count hn).trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ => legal_iff_admissible))

end SquareWindows


namespace SquareWindows

private theorem corner_four : (window 4 0 0).card = 4 := by decide

theorem count_four : OMA.S_oeis_a146126.a 4 = 0 := by
  rw [source_binary_count (by decide : 4 ≤ 4)]
  let _ : IsEmpty {s : Finset (Point 4) // validMask s} := ⟨fun s => by
    have w := s.property.1 0 (by decide) 0 (by decide)
    have b := Finset.card_le_card (Finset.inter_subset_left (s₁ := window 4 0 0) (s₂ := s.val))
    rw [corner_four,w] at b
    omega⟩
  simp

end SquareWindows


namespace SquareWindows

/-- The number of occupied cells on row i in the horizontal interval starting at c. -/
private def rowSlice {n : ℕ} (s : Finset (Point n)) (i c : ℕ) : Finset (Point n) :=
  s.filter fun p => p.1.val = i ∧ c ≤ p.2.val ∧ p.2.val < c+(n-2)

theorem shift_balance {n : ℕ} (hn : 3 ≤ n) (s : Finset (Point n)) (r c : ℕ) :
    ((window n (r+1) c) ∩ s).card + (rowSlice s r c).card =
    ((window n r c) ∩ s).card + (rowSlice s (r+(n-2)) c).card := by
  classical
  let mid := s.filter fun p => r < p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)
  have left : window n r c ∩ s = mid ∪ rowSlice s r c := by
    ext p
    simp only [mid,rowSlice,window,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have right : window n (r+1) c ∩ s = mid ∪ rowSlice s (r+(n-2)) c := by
    ext p
    simp only [mid,rowSlice,window,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have dis1 : Disjoint mid (rowSlice s r c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mid,rowSlice,Finset.mem_filter] at hp hq
    omega
  have dis2 : Disjoint mid (rowSlice s (r+(n-2)) c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mid,rowSlice,Finset.mem_filter] at hp hq
    omega
  rw [left,right,Finset.card_union_of_disjoint dis1,Finset.card_union_of_disjoint dis2]
  omega

private def rowChecks {n : ℕ} (s : Finset (Point n)) : Prop :=
  (∀ c ≤ 2, (window n 0 c ∩ s).card = 5 ∧
    ∀ r < 2, (rowSlice s r c).card = (rowSlice s (r+(n-2)) c).card) ∧ goodNeighbours s

theorem valid_iff_rowChecks {n : ℕ} (hn : 3 ≤ n) (s : Finset (Point n)) :
    validMask s ↔ rowChecks s := by
  constructor
  · rintro ⟨hw,hg⟩
    refine ⟨fun c hc => ⟨hw 0 (by decide) c hc,?_⟩,hg⟩
    intro r hr
    have h := shift_balance hn s r c
    rw [hw (r+1) (by omega) c hc,hw r (by omega) c hc] at h
    omega
  · rintro ⟨hc,hg⟩
    refine ⟨?_,hg⟩
    intro r hr c hcol
    obtain ⟨h0,hs⟩ := hc c hcol
    induction r with
    | zero => exact h0
    | succ r ih =>
      have h := shift_balance hn s r c
      rw [ih (by omega),hs r (by omega)] at h
      omega

theorem source_row_count {n : ℕ} (hn : 4 ≤ n) :
    OMA.S_oeis_a146126.a n = Nat.card {s : Finset (Point n) // rowChecks s} :=
  (source_binary_count hn).trans (Nat.card_congr (Equiv.subtypeEquivRight fun s =>
    valid_iff_rowChecks (by omega) s))

end SquareWindows


namespace ArrayAlgebra
open OMA.S_oeis_a146126 SquareWindows PowerSeries

/-- Counts obtained by the finite binary-board enumeration at widths five through eighteen. -/
private def initial : ℕ → ℕ
  | 5 => 235
  | 6 => 9716
  | 7 => 43201
  | 8 => 125064
  | 9 => 290427
  | 10 => 583948
  | 11 => 1060251
  | 12 => 1783944
  | 13 => 2829619
  | 14 => 4281852
  | 15 => 6235203
  | 16 => 8794216
  | 17 => 12073419
  | 18 => 16197324
  | _ => 0

/-- From width thirteen on, the count of pairwise separated, individually permitted
connected groups with five occupied cells per window is polynomial of degree at most five. -/
private def H1 : Prop := ∃ c₅ c₄ c₃ c₂ c₁ c₀ : ℚ, ∀ n : ℕ, 13 ≤ n →
  let P := Fin n × Fin n
  let near : P → P → Prop := fun p q => p=q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q
  let connected (c : Finset P) := c.Nonempty ∧ ∀ d : Finset P, d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, near p q → q ∈ d) → d = c
  let good (c : Finset P) := ∀ p, ∃ q, Adj p q ∧ (q ∈ c ↔ p ∈ c)
  let w (r t : ℕ) := Finset.univ.filter fun p : P => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    t ≤ p.2.val ∧ p.2.val < t+(n-2)
  ((Nat.card {F : Finset (Finset P) //
    (∀ c ∈ F, connected c ∧ c.card ≤ 5 ∧ good c) ∧
    (∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d, near p q → c=d) ∧
    ∀ r ≤ 2, ∀ t ≤ 2, (∑ c ∈ F, (c ∩ w r t).card) = 5} : ℕ) : ℚ) =
    c₅*n^5 + c₄*n^4 + c₃*n^3 + c₂*n^2 + c₁*n + c₀

/-- Fourteen finite row enumerations. Check the top window in each column position
and match the weights of the first two rows to their two bottom partners. -/
private def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 18 →
  let P := Fin n × Fin n
  let w (r t : ℕ) := Finset.univ.filter fun p : P => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    t ≤ p.2.val ∧ p.2.val < t+(n-2)
  let row (s : Finset P) (i t : ℕ) := s.filter fun p =>
    p.1.val=i ∧ t ≤ p.2.val ∧ p.2.val < t+(n-2)
  Nat.card {s : Finset P // (∀ t ≤ 2, (w 0 t ∩ s).card=5 ∧
    ∀ i < 2, (row s i t).card = (row s (i+(n-2)) t).card) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)} =
    ([235,9716,43201,125064,290427,583948,1060251,1783944,2829619,4281852,6235203,8794216,12073419,16197324] : List ℕ).getD (n-5) 0

section


theorem small (h : H2) {n : ℕ} (lower : 4 ≤ n) (upper : n ≤ 18) : a n = initial n := by
  by_cases eq : n = 4
  · subst n
    exact count_four
  · have hl : 5 ≤ n := by omega
    have table := h n hl upper
    rw [source_row_count lower]
    exact table.trans (by interval_cases n <;> rfl)

private def quartic (x : ℚ) : ℚ := 416*x^4 - 6704*x^3 + 42495*x^2 - 127724*x + 155688

theorem quartic_count (h1 : H1) (h2 : H2) {n : ℕ} (hn : 8≤n) : (a n : ℚ) = quartic n := by
  obtain ⟨c₅,c₄,c₃,c₂,c₁,c₀,h⟩ := h1
  have p (m : ℕ) (hm : 13 ≤ m) :
      (a m : ℚ) = c₅*m^5+c₄*m^4+c₃*m^3+c₂*m^2+c₁*m+c₀ := by
    rw [source_admissible_count hm]
    exact h m hm
  have rows (m : ℕ) (hl : 13 ≤ m) (hu : m ≤ 18) :
      (initial m : ℚ) = c₅*m^5+c₄*m^4+c₃*m^3+c₂*m^2+c₁*m+c₀ := by
    rw [←small h2 (by omega) hu]
    exact p m hl
  have q₁ := rows 13 (by decide) (by decide)
  have q₂ := rows 14 (by decide) (by decide)
  have q₃ := rows 15 (by decide) (by decide)
  have q₄ := rows 16 (by decide) (by decide)
  have q₅ := rows 17 (by decide) (by decide)
  have q₆ := rows 18 (by decide) (by decide)
  norm_num [initial] at q₁ q₂ q₃ q₄ q₅ q₆
  have a₀ : c₀ = 155688 := by
    linear_combination (-8568 / 1 : ℚ) * q₁ + (39780 / 1 : ℚ) * q₂ + (-74256 / 1 : ℚ) * q₃ + (69615 / 1 : ℚ) * q₄ + (-32760 / 1 : ℚ) * q₅ + (6188 / 1 : ℚ) * q₆
  have a₁ : c₁ = -127724 := by
    linear_combination (26987 / 10 : ℚ) * q₁ + (-50993 / 4 : ℚ) * q₂ + (72451 / 3 : ℚ) * q₃ + (-22931 / 1 : ℚ) * q₄ + (21823 / 2 : ℚ) * q₅ + (-124877 / 60 : ℚ) * q₆
  have a₂ : c₂ = 42495 := by
    linear_combination (-1018 / 3 : ℚ) * q₁ + (39089 / 24 : ℚ) * q₂ + (-3130 / 1 : ℚ) * q₃ + (36127 / 12 : ℚ) * q₄ + (-4348 / 3 : ℚ) * q₅ + (2235 / 8 : ℚ) * q₆
  have a₃ : c₃ = -6704 := by
    linear_combination (511 / 24 : ℚ) * q₁ + (-2489 / 24 : ℚ) * q₂ + (2425 / 12 : ℚ) * q₃ + (-2363 / 12 : ℚ) * q₄ + (2303 / 24 : ℚ) * q₅ + (-449 / 24 : ℚ) * q₆
  have a₄ : c₄ = 416 := by
    linear_combination (-2 / 3 : ℚ) * q₁ + (79 / 24 : ℚ) * q₂ + (-13 / 2 : ℚ) * q₃ + (77 / 12 : ℚ) * q₄ + (-19 / 6 : ℚ) * q₅ + (5 / 8 : ℚ) * q₆
  have a₅ : c₅ = 0 := by
    linear_combination (1 / 120 : ℚ) * q₁ + (-1 / 24 : ℚ) * q₂ + (1 / 12 : ℚ) * q₃ + (-1 / 12 : ℚ) * q₄ + (1 / 24 : ℚ) * q₅ + (-1 / 120 : ℚ) * q₆
  by_cases hl : 13 ≤ n
  · rw [p n hl,a₅,a₄,a₃,a₂,a₁,a₀]
    unfold quartic
    ring
  · have hsmall := small h2 (n:=n) (by omega) (by omega)
    rw [hsmall]
    interval_cases n <;> norm_num [quartic,initial]

theorem prior_formulas : H1 → H2 → type_of% @OMA.S_oeis_a146126.main := by
  intro h1 h2
  have step (k : ℕ) : (a (k+13) : ℚ) = 5*a (k+12) - 10*a (k+11) + 10*a (k+10)
      - 5*a (k+9) + a (k+8) := by
    rw [quartic_count h1 h2 (by omega : 8≤k+13),quartic_count h1 h2 (by omega : 8≤k+12),
      quartic_count h1 h2 (by omega : 8≤k+11),quartic_count h1 h2 (by omega : 8≤k+10),
      quartic_count h1 h2 (by omega : 8≤k+9),quartic_count h1 h2 (by omega : 8≤k+8)]
    push_cast
    unfold quartic
    ring
  constructor
  · let F : PowerSeries ℚ := mk (fun n => if n < 4 then 0 else (a n : ℚ))
    change F * _ = _
    have denom : F * (1-X)^5 = F - C (5:ℚ)*(F*X^1) + C (10:ℚ)*(F*X^2)
        - C (10:ℚ)*(F*X^3) + C (5:ℚ)*(F*X^4) - C (1:ℚ)*(F*X^5) := by
      simp only [map_ofNat,map_one]
      ring
    have num : 235*(X:PowerSeries ℚ)^5 + 8541*X^6 - 3029*X^7 + 3869*X^8 + 1132*X^9 - 1212*X^10 + 430*X^11 + 18*X^12 =
        C (235:ℚ)*X^5 + C (8541:ℚ)*X^6 - C (3029:ℚ)*X^7 + C (3869:ℚ)*X^8 + C (1132:ℚ)*X^9 - C (1212:ℚ)*X^10 + C (430:ℚ)*X^11 + C (18:ℚ)*X^12 := by
      simp only [map_ofNat]
    rw [denom,num]
    ext n
    simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk]
    by_cases hn : n ≤ 12
    · interval_cases n <;> norm_num [small h2 (by decide : 4≤4) (by decide : 4≤18),
        small h2 (by decide : 4≤5) (by decide : 5≤18),
        small h2 (by decide : 4≤6) (by decide : 6≤18),
        small h2 (by decide : 4≤7) (by decide : 7≤18),
        small h2 (by decide : 4≤8) (by decide : 8≤18),
        small h2 (by decide : 4≤9) (by decide : 9≤18),
        small h2 (by decide : 4≤10) (by decide : 10≤18),
        small h2 (by decide : 4≤11) (by decide : 11≤18),
        small h2 (by decide : 4≤12) (by decide : 12≤18), initial]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
      simp
      simp only [if_neg (by omega : ¬ k+13<4),if_neg (by omega : ¬ k+12<4),
        if_neg (by omega : ¬ k+11<4),if_neg (by omega : ¬ k+10<4),
        if_neg (by omega : ¬ k+9<4),if_neg (by omega : ¬ k+8<4)]
      linarith only [step k]
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    simp
    exact_mod_cast step k

end

end ArrayAlgebra

/-!
# Finite interpolation for Hardin's nine windows of sum five

Keep the first two and last two axes of each kind and all nonempty interior axes.
Each gap between two retained axes is either empty or positive. Counting its
possible lengths gives binomial weights. Two opposite corner windows bound the
total number of occupied interior rows and columns by ten. From width fifteen
each free run between two cuts has at least two occupied cells. The same
diagonal windows give degree at most five for the source polynomial from
width fifteen. At long rank nine or ten one or two boundary rows must be
empty. Their optional adjacent gaps extend the same polynomial to width thirteen.

This uses the support-rank framework and generic gap-embedding and neighbour
lemmas of sobrien032's proof of the related A146125 (upstream PR 44773). The four
fixed positions, nine windows, and the uniform geometric proof use the A146126
predicates. Robert Hardin introduced the arrays, Václav Kotěšovec proposed the
quartic and Colin Barker the series and recurrence. Source: https://oeis.org/A146126
-/

namespace SquareWindows
open OMA.S_oeis_a146126
private abbrev compressedPoint (n : ℕ) := Fin n × Fin n
private def compressedWindow (n r c : ℕ) : Finset (compressedPoint n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r+(n-2) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-2)
private def compressedGoodNeighbours {n : ℕ} (s : Finset (compressedPoint n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)
private def compressedValidMask {n : ℕ} (s : Finset (compressedPoint n)) : Prop :=
  (∀ r ≤ 2, ∀ c ≤ 2, ((compressedWindow n r c) ∩ s).card = 5) ∧ compressedGoodNeighbours s
end SquareWindows


namespace SquareWindows.Rank
open Finset OMA.S_oeis_a146126

private def middle {n : ℕ} (i : Fin n) := 2 ≤ i.val ∧ i.val < n-2
private instance {n : ℕ} (i : Fin n) : Decidable (middle i) := by unfold middle; infer_instance

/-- The diagonal pair of corner windows charges at least one unit for each
occupied cell on an interior row and at least one for each on an interior column. -/
theorem axis_weight {n : ℕ} (hn : 4 ≤ n) {s : Finset (compressedPoint n)} (hw : ∀ r ≤ 2, ∀ c ≤ 2, ((compressedWindow n r c) ∩ s).card = 5) :
    (s.filter fun p => middle p.1).card + (s.filter fun p => middle p.2).card ≤ 10 := by
  have w (r : ℕ) (hr : r ≤ 2) : (s.filter fun p => p ∈ compressedWindow n r r).card = 5 := by
    rw [filter_mem_eq_inter,inter_comm]
    exact hw r hr r hr
  have two : (s.filter fun p => p ∈ compressedWindow n 0 0).card +
      (s.filter fun p => p ∈ compressedWindow n 2 2).card = 10 := by rw [w _ (by decide),w _ (by decide)]
  rw [←two]
  simp only [card_filter, ←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have ar := p.1.isLt
  have ac := p.2.isLt
  by_cases r0 : 2 ≤ p.1.val <;> by_cases r2 : p.1.val < n-2 <;>
    by_cases c0 : 2 ≤ p.2.val <;> by_cases c2 : p.2.val < n-2 <;>
    simp [compressedWindow,middle,r0,r2,c0,c2,show 2+(n-2)=n by omega] <;> omega

end SquareWindows.Rank


/-! The generic order-embedding gap counts and neighbour transfer are adapted from
sobrien032’s A146125 proof in lefttosolve2/open-math-agents, PR #44773. -/
namespace SquareWindows.Compression

open Finset

private abbrev Gap (r : ℕ) := Finset (Fin (r+1))
private abbrev Grid (r c : ℕ) := Finset (Fin r × Fin c)

private def touch {r : ℕ} (g : Gap r) (i j : Fin r) : Prop :=
  (i.val+1=j.val ∧ j.castSucc ∉ g) ∨ (j.val+1=i.val ∧ i.castSucc ∉ g)

private def rankAdj {r c : ℕ} (R : Gap r) (C : Gap c) (p q : Fin r × Fin c) : Prop :=
  (p.1=q.1 ∧ touch C p.2 q.2) ∨ (p.2=q.2 ∧ touch R p.1 q.1)

private def door {r c : ℕ} (R : Gap r) (C : Gap c) (p : Fin r × Fin c) : Prop :=
  p.1.castSucc ∈ R ∨ p.1.succ ∈ R ∨ p.2.castSucc ∈ C ∨ p.2.succ ∈ C

private def Valid {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Prop :=
  ∀ p, (p ∉ S ∧ door R C p) ∨ ∃ q, rankAdj R C p q ∧ (q ∈ S ↔ p ∈ S)

private instance {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Decidable (Valid S R C) := by
  unfold Valid rankAdj touch door
  infer_instance

private def embedWeight (n r b : ℕ) : ℕ :=
  if b=0 then (if n=r then 1 else 0)
  else if r+b≤n then (n-r-1).choose (b-1) else 0
end SquareWindows.Compression

namespace SquareWindows.Compression

open Finset

/-- Extend the list of occupied coordinates by the right boundary. -/
private def point {n r : ℕ} (e : Fin r ↪o Fin n) (j : ℕ) : ℕ :=
  if h : j < r then (e ⟨j,h⟩).val else n

private def previous {n r : ℕ} (e : Fin r ↪o Fin n) : ℕ → ℕ
  | 0 => 0
  | j+1 => point e j + 1

private def gapLength {n r : ℕ} (e : Fin r ↪o Fin n) (j : Fin (r+1)) : ℕ :=
  point e j - previous e j

private def gapMask {n r : ℕ} (e : Fin r ↪o Fin n) : Gap r :=
  univ.filter (fun j => 0 < gapLength e j)

theorem mem_gapMask {n r} (e : Fin r ↪o Fin n) (j : Fin (r+1)) :
    j ∈ gapMask e ↔ previous e j < point e j := by simp [gapMask, gapLength]

private theorem point_lt_next {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j < r) :
    point e j < point e (j+1) := by
  simp only [point, dif_pos h]
  split <;> rename_i hj
  · exact e.strictMono (show (⟨j,h⟩ : Fin r) < ⟨j+1,hj⟩ by exact Nat.lt_succ_self _)
  · exact (e ⟨j,h⟩).isLt

private theorem prev_le {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j ≤ r) :
    previous e j ≤ point e j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact point_lt_next e j (by omega)

private def extGap {r : ℕ} (g : Fin (r+1) → ℕ) (j : ℕ) : ℕ :=
  if h : j ≤ r then g ⟨j,by omega⟩ else 0

private def pos {r : ℕ} (g : Fin (r+1) → ℕ) (j : ℕ) : ℕ :=
  j + ∑ i ∈ range (j+1), extGap g i

private theorem pos_succ {r : ℕ} (g : Fin (r+1) → ℕ) (j : ℕ) :
    pos g (j+1) = pos g j + 1 + extGap g (j+1) := by
  simp only [pos, sum_range_succ _ (j+1)]; omega

private theorem pos_strict {r : ℕ} (g : Fin (r+1) → ℕ) : StrictMono (pos g) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pos_succ]; omega

private theorem pos_last {r : ℕ} (g : Fin (r+1) → ℕ) : pos g r = r + ∑ i, g i := by
  unfold pos
  rw [← Fin.sum_univ_eq_sum_range (extGap g) (r+1)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [extGap, Nat.le_of_lt_succ i.isLt]

private theorem pos_read {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j ≤ r) :
    pos (gapLength e) j = point e j := by
  induction j with
  | zero => simp [pos, extGap, gapLength, previous]
  | succ j ih =>
    rw [pos_succ, ih (by omega)]
    have hh := point_lt_next e j (by omega)
    simp only [extGap, dif_pos h, gapLength, previous]
    omega

private def GapVector (n r : ℕ) := {g : Fin (r+1) → ℕ // r + ∑ i, g i = n}

private def writeGaps {n r} (g : GapVector n r) : Fin r ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun j : Fin r => ⟨pos g.val j, by
    have h := pos_strict g.val j.isLt
    rw [pos_last, g.prop] at h
    exact h⟩) (fun _ _ h => pos_strict g.val h)

private theorem point_write {n r} (g : GapVector n r) (j : ℕ) (h : j ≤ r) :
    point (writeGaps g) j = pos g.val j := by
  by_cases hh : j < r
  · simp [point, hh, writeGaps, OrderEmbedding.ofStrictMono]
  · have hj : j = r := by omega
    subst j
    simp [point, pos_last, g.prop]

private def coordEquiv (n r : ℕ) : (Fin r ↪o Fin n) ≃ GapVector n r where
  toFun e := ⟨gapLength e, by
    have h := pos_read e r le_rfl
    simpa [pos_last, point] using h⟩
  invFun := writeGaps
  left_inv e := by
    ext i
    change pos (gapLength e) i.val = (e i).val
    simpa [point, i.isLt] using pos_read e i.val (Nat.le_of_lt i.isLt)
  right_inv g := by
    apply Subtype.ext
    funext i
    change gapLength (writeGaps g) i = g.val i
    obtain ⟨j,hj⟩ := i
    have hjr := Nat.le_of_lt_succ hj
    unfold gapLength
    change point (writeGaps g) j - previous (writeGaps g) j = _
    rw [point_write g j hjr]
    cases j with
    | zero => simp [pos, previous, extGap]
    | succ k =>
      rw [pos_succ]; simp only [previous, point_write g k (by omega)]
      simp [extGap, hjr]

private def Fixed (n r : ℕ) (s : Gap r) :=
  {g : GapVector n r // ∀ i, i ∈ s ↔ 0 < g.val i}

private def restrictCoord (n r : ℕ) (s : Gap r) :
    {e : Fin r ↪o Fin n // gapMask e = s} ≃ Fixed n r s :=
  (coordEquiv n r).subtypeEquiv <| by
    intro e
    change gapMask e = s ↔ ∀ i, i ∈ s ↔ 0 < gapLength e i
    constructor
    · rintro rfl i; simp [gapMask]
    · intro h; ext i; simpa [gapMask] using (h i).symm

private def expand {r : ℕ} (s : Gap r) (f : s → ℕ) (i : Fin (r+1)) :=
  if h : i ∈ s then f ⟨i,h⟩ + 1 else 0

private theorem sum_expand {r : ℕ} (s : Gap r) (f : s → ℕ) :
    ∑ i, expand s f i = (∑ i, f i) + s.card := by
  unfold expand
  rw [← sum_attach_eq_sum_dite s (fun i => f i + 1)]
  simp [sum_add_distrib]

private def extra {n r} {s : Gap r} (g : Fixed n r s) (i : s) : ℕ := g.val.val i - 1

private theorem expand_extra {n r} {s : Gap r} (g : Fixed n r s) :
    expand s (extra g) = g.val.val := by
  funext i
  by_cases h : i ∈ s
  · have hp := (g.prop i).mp h
    simp [expand, extra, h]; omega
  · have hp := (g.prop i).not.mp h
    simp [expand, h]; omega

private theorem total_eq {n r} {s : Gap r} (g : Fixed n r s) :
    n = r + (∑ i, extra g i) + s.card := by
  have h := g.val.prop
  rw [← expand_extra g, sum_expand] at h
  omega

private def extraEquiv {n r} (s : Gap r) (hn : r+s.card ≤ n) :
    Fixed n r s ≃ {f : s → ℕ // ∑ i, f i = n-r-s.card} where
  toFun g := ⟨extra g, by have h := total_eq g; omega⟩
  invFun f := ⟨⟨expand s f.val, by rw [sum_expand, f.prop]; omega⟩, by
    intro i; by_cases h : i ∈ s <;> simp [expand, h]⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact expand_extra g
  right_inv f := by
    apply Subtype.ext
    funext i
    simp [extra, expand, i.prop]

theorem count_gapMask (n r : ℕ) (s : Gap r) :
    Nat.card {e : Fin r ↪o Fin n // gapMask e = s} = embedWeight n r s.card := by
  classical
  rw [Nat.card_congr (restrictCoord n r s)]
  by_cases hn : r+s.card ≤ n
  · let e := (extraEquiv s hn).trans (Sym.equivNatSumOfFintype s (n-r-s.card)).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    simp only [Fintype.card_coe]
    unfold embedWeight
    by_cases hb : s.card = 0
    · simp only [hb, zero_add, Nat.sub_zero, ↓reduceIte]
      by_cases he : n = r
      · simp [he]
      · rw [if_neg he, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [if_neg hb, if_pos hn]
      have h := Nat.choose_symm (n := s.card + (n-r-s.card)-1) (k := n-r-s.card) (by omega)
      rw [← h]; congr 1 <;> omega
  · have : IsEmpty (Fixed n r s) := ⟨fun g => by have h := total_eq g; omega⟩
    simp only [Nat.card_of_isEmpty, embedWeight, if_neg hn]
    split_ifs <;> omega


private theorem point_index {n r} (e : Fin r ↪o Fin n) (i : Fin r) : point e i = (e i).val := by
  simp [point,i.isLt]

private theorem no_point_in_gap {n r} (e : Fin r ↪o Fin n) (j : Fin (r+1)) (v : Fin n)
    (hlo : previous e j ≤ v.val) (hhi : v.val < point e j) : v ∉ Set.range e := by
  rintro ⟨u,rfl⟩
  by_cases h : j.val ≤ u.val
  · have hj : j.val < r := lt_of_le_of_lt h u.isLt
    have hh := e.monotone (show (⟨j.val,hj⟩ : Fin r) ≤ u from h)
    simp only [point, dif_pos hj] at hhi
    exact (not_lt_of_ge hh) hhi
  · obtain ⟨j,hj⟩ := j
    cases j with
    | zero => simp at h
    | succ j =>
      change ¬ j+1 ≤ u.val at h
      have hjr : j < r := by omega
      have hh := e.monotone (show u ≤ (⟨j,hjr⟩ : Fin r) from by change u.val ≤ j; omega)
      change point e j + 1 ≤ (e u).val at hlo
      simp only [point, dif_pos hjr] at hlo
      exact (not_lt_of_ge hh) hlo

private theorem left_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.castSucc ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ v.val + 1 = (e i).val := by
  rw [mem_gapMask]
  change previous e i.val < point e i.val ↔ _
  rw [point_index]
  constructor
  · intro h
    let v : Fin n := ⟨(e i).val-1, by have := (e i).isLt; omega⟩
    have hv : v.val+1 = (e i).val := by dsimp [v]; omega
    refine ⟨v, no_point_in_gap e i.castSucc v ?_ ?_, hv⟩
    · change previous e i.val ≤ v.val; omega
    · change v.val < point e i.val; rw [point_index]; omega
  · rintro ⟨v,hn,hv⟩
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => change 0 < _; omega
    | succ k =>
      have hkr : k < r := by omega
      let l : Fin r := ⟨k,hkr⟩
      have hlt : (e l).val < (e ⟨k+1,hk⟩).val := e.strictMono (Nat.lt_succ_self k)
      change point e k + 1 < _
      rw [point, dif_pos hkr]
      by_contra! he
      apply hn
      exact ⟨l, Fin.ext (by change (e l).val + 1 ≥ (e ⟨k+1,hk⟩).val at he; omega)⟩

private theorem right_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.succ ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ (e i).val + 1 = v.val := by
  rw [mem_gapMask]
  change point e i.val + 1 < point e (i.val + 1) ↔ _
  rw [point_index]
  constructor
  · intro h
    have hb : point e (i.val+1) ≤ n := by unfold point; split <;> first | exact Nat.le_of_lt (Fin.isLt _) | exact le_rfl
    let v : Fin n := ⟨(e i).val+1, by omega⟩
    exact ⟨v, no_point_in_gap e i.succ v (by change point e i.val + 1 ≤ _; rw [point_index]) h, rfl⟩
  · rintro ⟨v,hn,hv⟩
    have hh := point_lt_next e i.val i.isLt
    rw [point_index] at hh
    by_contra! he
    have heq : point e (i.val+1) = v.val := by omega
    by_cases hs : i.val+1 < r
    · exact hn ⟨⟨i.val+1,hs⟩, Fin.ext (by simpa [point,hs] using heq)⟩
    · simp [point,hs] at heq; have := v.isLt; omega

theorem gap_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    (i.castSucc ∈ gapMask e ∨ i.succ ∈ gapMask e) ↔
      ∃ k : Fin n, k ∉ Set.range e ∧ ((e i).val+1=k.val ∨ k.val+1=(e i).val) := by
  rw [left_door, right_door]; grind

private theorem forward_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    (i.val + 1 = j.val ∧ j.castSucc ∉ gapMask e) ↔ (e i).val + 1 = (e j).val := by
  rw [mem_gapMask]
  change (i.val+1=j.val ∧ ¬ previous e j.val < point e j.val) ↔ _
  rw [point_index]
  constructor
  · rintro ⟨h,hg⟩
    rw [← h] at hg
    change ¬ point e i.val + 1 < (e j).val at hg
    rw [point_index] at hg
    have hh : (e i).val < (e j).val := e.strictMono (show i < j from by change i.val < j.val; omega)
    omega
  · intro h
    have hij : i < j := e.lt_iff_lt.mp (show e i < e j by change (e i).val < (e j).val; omega)
    have hval : i.val < j.val := hij
    have hrank : i.val + 1 = j.val := by
      by_contra! hg
      let u : Fin r := ⟨i.val+1, by have := j.isLt; omega⟩
      have ha : (e i).val < (e u).val := e.strictMono (Nat.lt_succ_self _)
      have hb : (e u).val < (e j).val := e.strictMono (show u < j from by change i.val+1 < j.val; omega)
      omega
    refine ⟨hrank,?_⟩
    rw [← hrank]; change ¬ point e i.val + 1 < (e j).val; rw [point_index]; omega

theorem gap_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    touch (gapMask e) i j ↔ (e i).val+1=(e j).val ∨ (e j).val+1=(e i).val := by
  simp only [touch, forward_touch]

end SquareWindows.Compression

namespace SquareWindows.Compression

open Finset

private def drawGrid {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : Grid n n :=
  S.image fun p => (er p.1, ec p.2)

theorem draw_inj {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n) :
    Function.Injective (fun p : Fin r × Fin c => (er p.1, ec p.2)) :=
  fun _ _ h => Prod.ext (er.injective (congrArg Prod.fst h)) (ec.injective (congrArg Prod.snd h))

theorem draw_card {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : (drawGrid er ec S).card = S.card :=
  card_image_of_injective _ (draw_inj er ec)


end SquareWindows.Compression
namespace SquareWindows.Compression
open Finset

private def singleMarked {m} (s : Finset (Fin (m+2))) : Finset (Fin (m+2)) :=
  insert 0 (insert (Fin.last (m+1)) s)

private def SingleEnds {r m} (e : Fin (r+2) ↪o Fin (m+2)) : Prop :=
  e 0 = 0 ∧ e (Fin.last (r+1)) = Fin.last (m+1)

private instance {r m} (e : Fin (r+2) ↪o Fin (m+2)) : Decidable (SingleEnds e) := by unfold SingleEnds; infer_instance

private def SingleBoundary {r : ℕ} (g : Gap r) := (0 : Fin (r+1)) ∉ g ∧ Fin.last r ∉ g

theorem single_ends_gap {r m} (e : Fin (r+2) ↪o Fin (m+2)) :
    SingleBoundary (gapMask e) ↔ SingleEnds e := by
  have hi : 0 < r+2 := by omega
  have hfirst : point e 0 = (e 0).val := by simp [point,hi]
  have hlast : point e (r+1) = (e (Fin.last (r+1))).val := by simp only [point, dif_pos (by omega : r+1 < r+2)]; rfl
  have hprevious : previous e (r+2) = (e (Fin.last (r+1))).val + 1 := by
    simp only [previous, hlast]
  change (¬ (0 : Fin (r+2+1)) ∈ gapMask e) ∧ (¬ Fin.last (r+2) ∈ gapMask e) ↔ _
  simp only [mem_gapMask, Fin.val_zero, Fin.val_last, hfirst, hprevious]
  have hend : point e (r+2) = m+2 := by simp only [point, dif_neg (Nat.lt_irrefl _)]
  rw [hend]
  change (¬ 0 < (e 0).val) ∧ (¬ (e (Fin.last (r+1))).val + 1 < m+2) ↔ SingleEnds e
  simp only [SingleEnds, Fin.ext_iff, Fin.val_last, Fin.val_zero]
  omega

end SquareWindows.Compression
namespace SquareWindows.Compression

open Finset OMA.S_oeis_a146126

private def atRank {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) := (er p.1, ec p.2)

private theorem atRank_mem {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (p : Fin r × Fin c) : atRank er ec p ∈ drawGrid er ec S ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    have h1 := er.injective (congrArg Prod.fst he)
    have h2 := ec.injective (congrArg Prod.snd he)
    exact (Prod.ext h1 h2 : q = p) ▸ hq
  · exact fun h => mem_image.mpr ⟨_,h,rfl⟩

private theorem atRank_adj {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p q : Fin r × Fin c) :
    Adj (atRank er ec p) (atRank er ec q) ↔ rankAdj (gapMask er) (gapMask ec) p q := by
  simp only [Adj, atRank, rankAdj, gap_touch, er.injective.eq_iff, ec.injective.eq_iff]

private theorem outside_empty {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (q : Fin n × Fin n)
    (hout : q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) : q ∉ drawGrid er ec S := by
  rintro h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact hout.elim (fun h => h ⟨p.1,rfl⟩) (fun h => h ⟨p.2,rfl⟩)

private theorem door_iff_outside {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) :
    door (gapMask er) (gapMask ec) p ↔
      ∃ q : Fin n × Fin n, Adj (atRank er ec p) q ∧
        (q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) := by
  have hh : door (gapMask er) (gapMask ec) p ↔
      (p.1.castSucc ∈ gapMask er ∨ p.1.succ ∈ gapMask er) ∨
        (p.2.castSucc ∈ gapMask ec ∨ p.2.succ ∈ gapMask ec) := by
    unfold door
    tauto
  rw [hh, gap_door, gap_door]
  constructor
  · rintro (⟨k,hk,hd⟩ | ⟨k,hk,hd⟩)
    · exact ⟨(k,ec p.2),Or.inr ⟨rfl,hd⟩,Or.inl hk⟩
    · exact ⟨(er p.1,k),Or.inl ⟨rfl,hd⟩,Or.inr hk⟩
  · rintro ⟨⟨u,v⟩,ha,hout⟩
    change ((er p.1 = u ∧ _) ∨ (ec p.2 = v ∧ _)) at ha
    rcases ha with ⟨rfl,hd⟩ | ⟨rfl,hd⟩
    · exact Or.inr ⟨v,hout.resolve_left (fun h => h ⟨_,rfl⟩),hd⟩
    · exact Or.inl ⟨u,hout.resolve_right (fun h => h ⟨_,rfl⟩),hd⟩

private theorem next_coordinate {n : ℕ} (hn : 2≤n) (x : Fin n) :
    ∃ y : Fin n, x.val+1=y.val ∨ y.val+1=x.val := by
  by_cases h : x.val+1<n
  · exact ⟨⟨_,h⟩,Or.inl rfl⟩
  · exact ⟨⟨x.val-1,by omega⟩,Or.inr (by simp; omega)⟩

theorem draw_valid_iff {n r c : ℕ} (hn : 2≤n) (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : SquareWindows.compressedGoodNeighbours (drawGrid er ec S) ↔ Valid S (gapMask er) (gapMask ec) := by
  constructor
  · intro h p
    obtain ⟨q,had,hm⟩ := h (atRank er ec p)
    by_cases hr : q.1 ∈ Set.range er
    · by_cases hc : q.2 ∈ Set.range ec
      · obtain ⟨i,hi⟩ := hr
        obtain ⟨j,hj⟩ := hc
        have hq : atRank er ec (i,j) = q := Prod.ext hi hj
        rw [← hq] at had hm
        exact Or.inr ⟨(i,j),(atRank_adj er ec _ _).mp had,
          by simpa only [atRank_mem] using hm⟩
      · have hout := Or.inr (a := q.1 ∉ Set.range er) hc
        exact Or.inl ⟨fun hp => outside_empty er ec S q hout
          (hm.mpr ((atRank_mem er ec S p).mpr hp)),
          (door_iff_outside er ec p).mpr ⟨q,had,hout⟩⟩
    · have hout := Or.inl (b := q.2 ∉ Set.range ec) hr
      exact Or.inl ⟨fun hp => outside_empty er ec S q hout
        (hm.mpr ((atRank_mem er ec S p).mpr hp)),
        (door_iff_outside er ec p).mpr ⟨q,had,hout⟩⟩
  · intro hv ⟨x,y⟩
    by_cases hx : x ∈ Set.range er
    · by_cases hy : y ∈ Set.range ec
      · obtain ⟨i,rfl⟩ := hx
        obtain ⟨j,rfl⟩ := hy
        change ∃ q, Adj (atRank er ec (i,j)) q ∧ (_ ↔ atRank er ec (i,j) ∈ _)
        rcases hv (i,j) with ⟨hp,hd⟩ | ⟨q,hq,hm⟩
        · obtain ⟨q,hq,hout⟩ := (door_iff_outside er ec _).mp hd
          exact ⟨q,hq,by simp [outside_empty er ec S q hout,atRank_mem,hp]⟩
        · exact ⟨atRank er ec q,(atRank_adj er ec _ _).mpr hq,
            by simpa only [atRank_mem] using hm⟩
      · obtain ⟨z,hz⟩ := next_coordinate hn x
        exact ⟨(z,y),Or.inr ⟨rfl,hz⟩,by
          simp [outside_empty er ec S (z,y) (Or.inr hy),outside_empty er ec S (x,y) (Or.inr hy)]⟩
    · obtain ⟨z,hz⟩ := next_coordinate hn y
      exact ⟨(x,z),Or.inl ⟨rfl,hz⟩,by
        simp [outside_empty er ec S (x,z) (Or.inl hx),outside_empty er ec S (x,y) (Or.inl hx)]⟩

end SquareWindows.Compression
namespace SquareWindows.Compression
open Finset OMA.S_oeis_a146126
private noncomputable instance embFintype (r n : ℕ) : Fintype (Fin r ↪o Fin n) :=
  Fintype.ofInjective (fun e : Fin r ↪o Fin n => (e : Fin r → Fin n)) DFunLike.coe_injective

theorem gap_sum {n r : ℕ} (f : Gap r → ℕ) :
    (∑ e : Fin r ↪o Fin n, f (gapMask e)) =
      ∑ g : Gap r, embedWeight n r g.card * f g := by
  classical
  let g := @gapMask n r
  calc
    _ = ∑ z : (s : Gap r) × {e : Fin r ↪o Fin n // g e = s}, f (g z.2.val) :=
      ((Equiv.sigmaFiberEquiv g).sum_comp (fun e => f (g e))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro s _
      have hs (x : {e : Fin r ↪o Fin n // g e = s}) : g x.val = s := x.property
      simp_rw [hs]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, count_gapMask]
      rfl

theorem subtype_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) : (∑ x : {x // P x}, f x.val) = ∑ x, if P x then f x else 0 := by
  rw [← sum_subtype (univ.filter P) (by simp) f, sum_filter]


end SquareWindows.Compression


namespace SquareWindows.Compression
open Finset

private def pen (r : ℕ) : Fin (r+4) := ⟨r+2,by omega⟩
private def last (r : ℕ) : Fin (r+4) := Fin.last (r+3)

private def compressedMarked {m} (s : Finset (Fin (m+4))) : Finset (Fin (m+4)) :=
  insert 0 (insert 1 (insert (pen m) (insert (last m) s)))

private def Ends {r m} (e : Fin (r+4) ↪o Fin (m+4)) : Prop :=
  e 0 = 0 ∧ e 1 = 1 ∧ e (pen r) = pen m ∧ e (last r) = last m

private instance {r m} (e : Fin (r+4) ↪o Fin (m+4)) : Decidable (Ends e) := by unfold Ends; infer_instance

private def BoundaryGap {r : ℕ} (g : Gap (r+4)) : Prop :=
  SingleBoundary g ∧ (1 : Fin (r+5)) ∉ g ∧ (last r).castSucc ∉ g
private instance {r} (g : Gap (r+4)) : Decidable (BoundaryGap g) := by unfold BoundaryGap SingleBoundary; infer_instance

theorem ends_gap {r m} (e : Fin (r+4) ↪o Fin (m+4)) : BoundaryGap (gapMask e) ↔ Ends e := by
  have hc (i j : Fin (r+4)) (hj : i.val+1=j.val) :
      j.castSucc ∉ gapMask e ↔ (e i).val+1=(e j).val := by
    have h := gap_touch e i j
    have he : (e i).val < (e j).val := e.strictMono (show i < j from by change i.val < j.val; omega)
    unfold touch at h
    grind
  have l := hc 0 1 (by rfl)
  have h := hc (pen r) (last r) (by rfl)
  have hb := @single_ends_gap (r+2) (m+2) e
  change SingleBoundary (gapMask e) ↔ e 0 = 0 ∧ e (last r) = last m at hb
  change (1 : Fin (r+5)) ∉ gapMask e ↔ (e 0).val+1=(e 1).val at l
  simp only [BoundaryGap,Ends,hb,l,h,Fin.ext_iff]
  simp only [pen,last,Fin.val_zero,Fin.val_one,Fin.val_last]
  omega

theorem ends_of_image {r m} (e : Fin (r+4) ↪o Fin (m+4)) (s : Finset (Fin (m+4)))
    (hr : univ.image e = compressedMarked s) : Ends e := by
  have ex (i : Fin (m+4)) (hi : i ∈ compressedMarked s) : ∃ j, e j = i := by
    simpa [←hr] using hi
  obtain ⟨i,hi⟩ := ex 0 (by simp [compressedMarked])
  obtain ⟨j,hj⟩ := ex 1 (by simp [compressedMarked])
  obtain ⟨k,hk⟩ := ex (pen m) (by simp [compressedMarked])
  obtain ⟨u,hu⟩ := ex (last m) (by simp [compressedMarked])
  have h0 : e 0 = 0 := le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (Fin.zero_le _)
  have hL : e (last r) = last m := le_antisymm (Fin.le_last _) (hu ▸ e.monotone (Fin.le_last u))
  have idx1 : 0<j.val := by
    by_contra! H
    have J : j=0 := Fin.ext (by change j.val=0; omega)
    rw [J,h0] at hj
    have := congrArg Fin.val hj
    simp at this
  have e1 : (e 1).val ≤ 1 := by
    have : (1 : Fin (r+4)) ≤ j := by change 1≤j.val; omega
    have h := e.monotone this
    rw [hj] at h
    exact h
  have e0 : (e 0).val < (e 1).val := e.strictMono (show (0:Fin (r+4))<1 from by exact Nat.zero_lt_one)
  have eh : (e (pen r)).val < (e (last r)).val := e.strictMono (show pen r < last r from by
    change r+2<r+3; omega)
  have idxk : k ≤ pen r := by
    by_contra! H
    have eq : k=last r := Fin.ext (by have := k.isLt; change r+2 < k.val at H; change k.val=r+3; omega)
    rw [eq,hL] at hk
    have := congrArg Fin.val hk
    change m+3=m+2 at this
    omega
  have ep := e.monotone idxk
  rw [hk] at ep
  refine ⟨h0,Fin.ext ?_,Fin.ext ?_,hL⟩
  · simp [h0] at e0
    change (e 1).val=1
    omega
  · change m+2 ≤ (e (pen r)).val at ep
    rw [hL] at eh
    change (e (pen r)).val < m+3 at eh
    change (e (pen r)).val = m+2
    omega

private def keep {n : ℕ} (s : Fin 3) (i : Fin n) : Prop := s.val ≤ i.val ∧ i.val + (2-s.val)<n
private instance {n} (s : Fin 3) (i : Fin n) : Decidable (keep s i) := by unfold keep; infer_instance

theorem keep_image {r m} (e : Fin (r+4) ↪o Fin (m+4)) (he : Ends e) (s : Fin 3) (i : Fin (r+4)) :
    keep s (e i) ↔ keep s i := by
  obtain ⟨a,b,c,d⟩ := he
  have H (t : Fin (r+4)) : e i = e t ↔ i=t := e.injective.eq_iff
  have h0 := H 0; have h1 := H 1; have hp := H (pen r); have hl := H (last r)
  rw [a] at h0;rw [b] at h1;rw [c] at hp;rw [d] at hl
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_one,pen,last,Fin.val_last] at h0 h1 hp hl
  have := (e i).isLt;have := i.isLt
  fin_cases s <;> unfold keep <;> simp <;> omega

end SquareWindows.Compression


namespace SquareWindows.Compression
open Finset

private def ir (n : ℕ) (s : Finset (Fin n)) := s.filter (fun i => 2 ≤ i.val ∧ i.val + 2 < n)
private def interiorIndex {r : ℕ} (i : Fin (r+4)) : Prop := 2 ≤ i.val ∧ i.val + 2 < r+4

private def FullInterior {r c : ℕ} (S : Grid (r+4) (c+4)) : Prop :=
  (∀ i, interiorIndex i → i ∈ S.image Prod.fst) ∧
  (∀ j, interiorIndex j → j ∈ S.image Prod.snd)
private def Blocks {r c : ℕ} (S : Grid r c) : Prop := ∀ u v : Fin 3,
  (S.filter (fun p => keep u p.1 ∧ keep v p.2)).card = 5
private instance {r c} (S : Grid r c) : Decidable (Blocks S) := by unfold Blocks; infer_instance
private instance {r c} (S : Grid (r+4) (c+4)) : Decidable (FullInterior S) := by
  unfold FullInterior interiorIndex; infer_instance
private def Shapes (r c : ℕ) : Finset (Grid (r+4) (c+4)) :=
  univ.filter (fun S => FullInterior S ∧ Blocks S)
private def patternCount (n : ℕ) : ℕ :=
  ∑ r : Fin 11, ∑ c : Fin 11, if r.val + c.val ≤ 10 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val+4), ∑ C : Gap (c.val+4),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight n (r.val+4) R.card * embedWeight n (c.val+4) C.card else 0
    else 0

theorem full_iff_marked {r} (s : Finset (Fin (r+4))) :
    (∀ i, interiorIndex i → i ∈ s) ↔ compressedMarked s = univ := by
  rw [eq_univ_iff_forall]
  simp only [compressedMarked,mem_insert,Fin.ext_iff,Fin.val_zero,Fin.val_one,pen,last,Fin.val_last,interiorIndex]
  constructor
  · intro hr i
    have := i.isLt
    by_cases hi : 2 ≤ i.val ∧ i.val + 2 < r+4
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hr i hi))))
    · omega
  · intro hr i hi
    specialize hr i
    grind

theorem marked_size {m} (s : Finset (Fin (m+4))) : (compressedMarked s).card = (ir (m+4) s).card + 4 := by
  have h : compressedMarked s = compressedMarked (ir (m+4) s) := by
    ext i
    simp only [compressedMarked,ir,mem_insert,mem_filter,Fin.ext_iff,Fin.val_zero,Fin.val_one,pen,last,Fin.val_last]
    have := i.isLt
    grind
  rw [h]
  simp [compressedMarked,ir,pen,last,Fin.ext_iff]

theorem marked_project {r m} (s : Finset (Fin (r+4))) (e : Fin (r+4) ↪o Fin (m+4))
    (he : Ends e) : compressedMarked (s.image e) = (compressedMarked s).image e := by
  obtain ⟨a,b,c,d⟩ := he
  simp [compressedMarked,a,b,c,d]

theorem block_iff {n : ℕ} (hn : 4≤n) (s : Grid n n) : Blocks s ↔
    ∀ r ≤ 2, ∀ c ≤ 2, ((compressedWindow n r c) ∩ s).card = 5 := by
  have eq (u v : Fin 3) : s.filter (fun p => keep u p.1 ∧ keep v p.2) =
      compressedWindow n u.val v.val ∩ s := by
    ext p
    simp only [mem_filter,compressedWindow,mem_inter,mem_univ,true_and,keep]
    have := u.isLt; have := v.isLt
    grind
  constructor
  · intro hb r hr c hc
    exact (congrArg card (eq ⟨r,by omega⟩ ⟨c,by omega⟩)).symm.trans (hb _ _)
  · intro hb r c
    rw [eq]
    exact hb _ (by omega) _ (by omega)

private theorem ir_le {n : ℕ} (s : Grid n n) (f : compressedPoint n → Fin n) :
    (ir n (s.image f)).card ≤ (s.filter fun p => Rank.middle (f p)).card := by
  have eq : ir n (s.image f) = (s.filter (fun p => Rank.middle (f p))).image f := by
    ext i
    simp only [ir,mem_filter,mem_image,Rank.middle]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,b,c⟩
      exact ⟨p,mem_filter.mpr ⟨hp,b,by omega⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨hp,b,c⟩ := mem_filter.mp hp
      exact ⟨⟨_,hp,rfl⟩,b,by omega⟩
  rw [eq]
  exact card_image_le

theorem axes_bound {n : ℕ} (T : Grid n n) (hn : 4≤n) (ht : Blocks T) :
    (ir n (T.image Prod.fst)).card + (ir n (T.image Prod.snd)).card ≤ 10 := by
  exact (Nat.add_le_add (ir_le T Prod.fst) (ir_le T Prod.snd)).trans
    (Rank.axis_weight hn ((block_iff hn T).mp ht))

end SquareWindows.Compression


/-! The support reconstruction proof adapts sobrien032’s A146125 certificate, PR #44773. -/
namespace SquareWindows.Compression
open Finset
theorem marked_projects {r c m} (er : Fin (r+4) ↪o Fin (m+4)) (ec : Fin (c+4) ↪o Fin (m+4))
    (her : Ends er) (hec : Ends ec) (S : Grid (r+4) (c+4)) (h : FullInterior S) :
    compressedMarked ((drawGrid er ec S).image Prod.fst) = univ.image er ∧
    compressedMarked ((drawGrid er ec S).image Prod.snd) = univ.image ec := by
  have hr := (full_iff_marked _).mp h.1
  have hc := (full_iff_marked _).mp h.2
  constructor
  · rw [← hr, ← marked_project _ _ her]
    simp only [drawGrid, image_image, Function.comp_def]
  · rw [← hc, ← marked_project _ _ hec]
    simp only [drawGrid, image_image, Function.comp_def]

theorem blocks_draw {r c m} (er : Fin (r+4) ↪o Fin (m+4)) (ec : Fin (c+4) ↪o Fin (m+4))
    (her : Ends er) (hec : Ends ec) (S : Grid (r+4) (c+4)) :
    Blocks (drawGrid er ec S) ↔ Blocks S := by
  have h (u v : Fin 3) :
      (drawGrid er ec S).filter (fun p => keep u p.1 ∧ keep v p.2) =
        drawGrid er ec (S.filter (fun p => keep u p.1 ∧ keep v p.2)) := by
    classical
    simp only [drawGrid,filter_image,keep_image er her,keep_image ec hec]
  unfold Blocks
  simp_rw [h,draw_card]

private abbrev EndEmb (r m : ℕ) := {e : Fin (r+4) ↪o Fin (m+4) // Ends e}

private abbrev Placement (m : ℕ) := (r : Fin 11) × (c : Fin 11) ×
  (_S : {S : Grid (r.val+4) (c.val+4) // S ∈ Shapes r c ∧ r.val+c.val≤10}) × (EndEmb r m × EndEmb c m)

private def placedGrid {m} (x : Placement m) : Grid (m+4) (m+4) :=
  drawGrid x.2.2.2.1.val x.2.2.2.2.val x.2.2.1.val

theorem placed_blocks {m} (u : Placement m) : Blocks (placedGrid u) :=
  (blocks_draw _ _ u.2.2.2.1.property u.2.2.2.2.property _).mpr
    ((mem_filter.mp u.2.2.1.property.1).2.2)

theorem placed_injective {m} : Function.Injective (@placedGrid m) := by
  rintro ⟨r,c,⟨S,hS⟩,⟨er,her⟩,⟨ec,hec⟩⟩ ⟨r',c',⟨T,hT⟩,⟨fr,hfr⟩,⟨fc,hfc⟩⟩ he
  change drawGrid er ec S = drawGrid fr fc T at he
  obtain ⟨hr,hc⟩ := marked_projects er ec her hec S (mem_filter.mp hS.1).2.1
  obtain ⟨hr',hc'⟩ := marked_projects fr fc hfr hfc T (mem_filter.mp hT.1).2.1
  rw [he,hr'] at hr
  rw [he,hc'] at hc
  have rr : r=r' := by
    apply Fin.ext
    have eq := congrArg card hr
    simp only [card_image_of_injective _ er.injective,card_image_of_injective _ fr.injective,
      card_univ,Fintype.card_fin] at eq
    omega
  have cc : c=c' := by
    apply Fin.ext
    have eq := congrArg card hc
    simp only [card_image_of_injective _ ec.injective,card_image_of_injective _ fc.injective,
      card_univ,Fintype.card_fin] at eq
    omega
  subst r'
  subst c'
  have uniqueMap {k : ℕ} (f g : Fin k ↪o Fin (m+4)) (hg : univ.image f = univ.image g) : f = g := by
    have hcard : (univ.image f).card = k := by simp [card_image_of_injective _ f.injective]
    apply (orderEmbOfFin_unique' hcard (f := f) (by simp)).trans
    symm
    apply orderEmbOfFin_unique' hcard
    rw [hg]
    simp
  obtain rfl := uniqueMap fr er hr
  obtain rfl := uniqueMap fc ec hc
  have st : S=T := Finset.image_injective (draw_inj fr fc) he
  subst T
  rfl
end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset

theorem exists_placement {m : ℕ} (T : Grid (m+4) (m+4)) (ht : Blocks T) :
    ∃ u : Placement m, placedGrid u = T := by
  let rows := compressedMarked (T.image Prod.fst)
  let cols := compressedMarked (T.image Prod.snd)
  have hsum := axes_bound T (by omega) ht
  let r : Fin 11 := ⟨(ir (m+4) (T.image Prod.fst)).card,by omega⟩
  let c : Fin 11 := ⟨(ir (m+4) (T.image Prod.snd)).card,by omega⟩
  have hr : rows.card = r.val+4 := marked_size _
  have hc : cols.card = c.val+4 := marked_size _
  let er := rows.orderEmbOfFin hr
  let ec := cols.orderEmbOfFin hc
  have erange : univ.image er = rows := image_orderEmbOfFin_univ ..
  have ecrange : univ.image ec = cols := image_orderEmbOfFin_univ ..
  have her := ends_of_image er _ erange
  have hec := ends_of_image ec _ ecrange
  let S : Grid (r.val+4) (c.val+4) := univ.filter fun p => (er p.1, ec p.2) ∈ T
  have rang {a b : Fin (m+4)} (h : (a,b) ∈ T) :
      (∃ i, er i = a) ∧ (∃ j, ec j = b) := by
    constructor
    · have ha : a ∈ rows := by simpa [rows,compressedMarked] using Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.fst h))))
      simpa [← erange] using ha
    · have hb : b ∈ cols := by simpa [cols,compressedMarked] using Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.snd h))))
      simpa [← ecrange] using hb
  have same : drawGrid er ec S = T := by
    ext ⟨a,b⟩
    constructor
    · rintro hp
      rcases mem_image.mp hp with ⟨⟨i,j⟩,h,he⟩
      rw [← he]
      exact (mem_filter.mp h).2
    · intro h
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := rang h
      exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _,h⟩, rfl⟩
  have marked_mem {k} {e : Fin (k+4) ↪o Fin (m+4)} {Z : Finset (Fin (m+4))}
      (he : Ends e) (i : Fin (k+4)) (hi : interiorIndex i) (hs : e i ∈ compressedMarked Z) : e i ∈ Z := by
    obtain ⟨a,b,c,d⟩ := he
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = 0 := e.injective (h.trans a.symm)
      subst i
      simp [interiorIndex] at hi
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = 1 := e.injective (h.trans b.symm)
      subst i
      simp [interiorIndex] at hi
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = pen k := e.injective (h.trans c.symm)
      subst i
      simp [interiorIndex,pen] at hi
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = last k := e.injective (h.trans d.symm)
      subst i
      simp [interiorIndex,last] at hi
    exact hs
  have full : FullInterior S := by
    constructor
    · intro i hi
      have hrm : er i ∈ rows := erange ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨⟨a,b⟩,htab,ha⟩ := mem_image.mp (marked_mem her i hi hrm)
      change a = er i at ha
      subst a
      obtain ⟨_, ⟨j,rfl⟩⟩ := rang htab
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,htab⟩,rfl⟩
    · intro j hj
      have hcm : ec j ∈ cols := ecrange ▸ mem_image_of_mem _ (mem_univ j)
      obtain ⟨⟨a,b⟩,htab,hb⟩ := mem_image.mp (marked_mem hec j hj hcm)
      change b = ec j at hb
      subst b
      obtain ⟨⟨i,rfl⟩, _⟩ := rang htab
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,htab⟩,rfl⟩
  have hblock := (blocks_draw er ec her hec S).mp (same.symm ▸ ht)
  exact ⟨⟨r,c,⟨S,by simpa [Shapes,full,hblock] using hsum⟩,⟨er,her⟩,⟨ec,hec⟩⟩,same⟩

private noncomputable def placementEquiv {m : ℕ} :
    Placement m ≃ {T : Grid (m+4) (m+4) // Blocks T} :=
  Equiv.ofBijective (fun u => ⟨placedGrid u, placed_blocks u⟩)
    ⟨fun _ _ he => placed_injective (congrArg Subtype.val he), fun ⟨T,hT⟩ => by
      obtain ⟨u,hu⟩ := exists_placement T hT
      exact ⟨u, Subtype.ext hu⟩⟩
end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset OMA.S_oeis_a146126
private theorem end_sum {m r} (f : Gap (r+4) → ℕ) :
    (∑ e : EndEmb r m, f (gapMask e.val)) =
      ∑ g : Gap (r+4), embedWeight (m+4) (r+4) g.card * (if BoundaryGap g then f g else 0) := by
  classical
  change (∑ e : {e : Fin (r+4) ↪o Fin (m+4) // Ends e}, f (gapMask e.val)) = _
  rw [subtype_sum Ends (fun e => f (gapMask e))]
  simpa only [ends_gap] using gap_sum (n := m+4) (r := r+4) (fun g => if BoundaryGap g then f g else 0)

private theorem end_count {r c m} (S : Grid (r+4) (c+4)) :
    (∑ er : EndEmb r m, ∑ ec : EndEmb c m,
      if Valid S (gapMask er.val) (gapMask ec.val) then 1 else 0) =
    ∑ R : Gap (r+4), ∑ C : Gap (c+4),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight (m+4) (r+4) R.card * embedWeight (m+4) (c+4) C.card else 0 := by
  classical
  rw [end_sum (m := m) (r := r) (fun R => ∑ ec : EndEmb c m,
      if Valid S R (gapMask ec.val) then 1 else 0)]
  apply sum_congr rfl
  intro R _
  by_cases hr : BoundaryGap R
  · simp only [hr,if_true,true_and]
    rw [end_sum (m := m) (r := c) (fun C => if Valid S R C then 1 else 0),mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases hc : BoundaryGap C <;> by_cases hv : Valid S R C <;> simp [hc,hv]
  · simp [hr]

set_option maxHeartbeats 1500000 in
theorem a_eq_patternCount (n : ℕ) (hn : 4 ≤ n) : a n = patternCount n := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  let ind (T : Grid (m+4) (m+4)) : ℕ := if SquareWindows.compressedGoodNeighbours T then 1 else 0
  calc
    _ = ∑ T : {T : Grid (m+4) (m+4) // Blocks T}, ind T.val := by
      have localCount : a (m+4) = Nat.card {s : Finset (compressedPoint (m+4)) // compressedValidMask s} := source_binary_count hn
      rw [localCount, Nat.card_eq_fintype_card, Fintype.card_subtype (compressedValidMask (n:=m+4)), subtype_sum]
      rw [card_filter]
      apply sum_congr rfl
      intro T _
      have bor : compressedValidMask T ↔ Blocks T ∧ SquareWindows.compressedGoodNeighbours T :=
        and_congr_left fun _ => (block_iff hn T).symm
      by_cases h : Blocks T <;> by_cases h' : SquareWindows.compressedGoodNeighbours T <;> simp [ind,bor,h,h']
    _ = ∑ u : Placement m, ind (placedGrid u) :=
      ((placementEquiv (m := m)).sum_comp (fun T => ind T.val)).symm
    _ = patternCount (m+4) := by
      unfold patternCount Placement
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro r _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro c _
      rw [Fintype.sum_sigma]
      let count (S : Grid (r.val+4) (c.val+4)) := ∑ R : Gap (r.val+4), ∑ C : Gap (c.val+4),
        if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
          embedWeight (m+4) (r.val+4) R.card * embedWeight (m+4) (c.val+4) C.card else 0
      calc
        _ = ∑ S : {S : Grid (r.val+4) (c.val+4) // S ∈ Shapes r c ∧ r.val+c.val≤10}, count S.val := by
          apply sum_congr rfl
          intro S _
          rw [Fintype.sum_prod_type]
          simpa only [count,ind, placedGrid, draw_valid_iff (show 2 ≤ m + 4 by omega)] using end_count (m := m) S.val
        _ = _ := by
          rw [subtype_sum]
          by_cases h : r.val+c.val≤10
          · simp only [h, and_true, if_pos]
            exact Fintype.sum_extend_by_zero (Shapes r c) count
          · simp [h]
end SquareWindows.Compression


namespace SquareWindows.Compression
open Finset Polynomial

private noncomputable def basis (r b : ℕ) : ℚ[X] :=
  if b=0 then 0 else C ((b-1).factorial : ℚ)⁻¹ *
    (descPochhammer ℚ (b-1)).comp (X - C (↑(r+1) : ℚ))

private theorem basis_eval {n r b : ℕ} (hn : r < n) :
    (basis r b).eval (n:ℚ) = embedWeight n r b := by
  by_cases hb : b=0
  · simp [basis,embedWeight,hb,hn.ne']
  have e : (n:ℚ) - (r+1:ℕ) = (↑(n-r-1) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1≤n-r), Nat.cast_sub hn.le]; push_cast; ring
  have fac : ((b-1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [basis,hb,if_false,eval_mul,eval_C,eval_comp,eval_sub,eval_X,e,
    descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,inv_mul_cancel_left₀ fac]
  unfold embedWeight
  rw [if_neg hb]
  by_cases h : r+b≤n
  · rw [if_pos h]
  · rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega : n-r-1 < b-1)]

private theorem basis_deg (r b : ℕ) : (basis r b).natDegree ≤ b-1 := by
  by_cases hb : b=0
  · simp [basis,hb]
  rw [basis,if_neg hb]
  apply natDegree_mul_le.trans
  simp only [natDegree_C,zero_add]
  apply natDegree_comp_le.trans
  rw [descPochhammer_natDegree,natDegree_X_sub_C,mul_one]

private theorem gap_card_bound {r} (g : Gap (r+4)) (hg : BoundaryGap g) : g.card ≤ r+1 := by
  let avail := Icc (⟨2,by omega⟩ : Fin (r+5)) ⟨r+2,by omega⟩
  have sub : g ⊆ avail := by
    intro j hj
    obtain ⟨⟨hz,hl⟩,ho,hp⟩ := hg
    have a : j.val ≠ 0 := fun h => hz ((show j = 0 from Fin.ext h) ▸ hj)
    have b : j.val ≠ 1 := fun h => ho ((show j = 1 from Fin.ext h) ▸ hj)
    have c : j.val ≠ r+3 := fun h => hp ((show j=(last r).castSucc from Fin.ext h) ▸ hj)
    have d : j.val ≠ r+4 := fun h => hl ((show j=Fin.last (r+4) from Fin.ext h) ▸ hj)
    apply mem_Icc.mpr
    change 2 ≤ j.val ∧ j.val ≤ r+2
    have := j.isLt
    omega
  have sz := card_le_card sub
  simpa [avail,Fin.card_Icc] using sz

private noncomputable def rankPolynomial : ℚ[X] :=
  ∑ r : Fin 11, ∑ c : Fin 11, if r.val+c.val≤10 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val+4), ∑ C : Gap (c.val+4),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        basis (r.val+4) R.card * basis (c.val+4) C.card else 0
    else 0

theorem poly_eval (n : ℕ) (hn : 15 ≤ n) :
    rankPolynomial.eval (n:ℚ) = patternCount n := by
  simp only [rankPolynomial,patternCount,eval_finsetSum,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  split <;> rename_i h
  · simp only [eval_finsetSum]
    apply sum_congr rfl; intro S _
    apply sum_congr rfl; intro R _
    apply sum_congr rfl; intro C _
    split
    · rw [eval_mul,basis_eval (by omega : r.val+4<n),basis_eval (by omega : c.val+4<n)]
    · simp
  · simp

end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset

private theorem cut_pos {r} {G : Gap (r+4)} (hg : BoundaryGap G) (j : Fin (r+5)) (hj : j ∈ G) :
    2 ≤ j.val ∧ j.val ≤ r+2 := by
  obtain ⟨⟨hz,hl⟩,ho,hp⟩ := hg
  have a : j.val ≠ 0 := fun h => hz ((show j = 0 from Fin.ext h) ▸ hj)
  have b : j.val ≠ 1 := fun h => ho ((show j = 1 from Fin.ext h) ▸ hj)
  have c : j.val ≠ r+3 := fun h => hp ((show j=(last r).castSucc from Fin.ext h) ▸ hj)
  have d : j.val ≠ r+4 := fun h => hl ((show j=Fin.last (r+4) from Fin.ext h) ▸ hj)
  have := j.isLt
  omega

private theorem touch_side {m} {G : Gap m} {i j : Fin m} (ht : touch G i j)
    (k : Fin (m+1)) (hk : k ∈ G) : (k.val ≤ i.val ↔ k.val ≤ j.val) := by
  rcases ht with ⟨he,ha⟩ | ⟨he,ha⟩
  · have hn : k.val ≠ j.val := fun h => ha ((show k=j.castSucc from Fin.ext h) ▸ hk)
    omega
  · have hn : k.val ≠ i.val := fun h => ha ((show k=i.castSucc from Fin.ext h) ▸ hk)
    omega

private theorem gap_charge {α : Type*} [DecidableEq α] {r} (S : Finset α) (f : α → Fin (r+4))
    (G : Gap (r+4)) (hg : BoundaryGap G) (hs : ∀ i, interiorIndex i → i ∈ S.image f)
    (neighbor : ∀ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ k ∈ G, (k.val ≤ (f p).val ↔ k.val ≤ (f q).val)) :
    2*(G.card-1) ≤ (S.filter (fun p => 2 ≤ (f p).val ∧ (f p).val+2<r+4)).card := by
  classical
  by_cases h0 : G.card = 0
  · simp [h0]
  have hh : G.card = (G.card-1)+1 := by omega
  let e := G.orderEmbOfFin hh
  have mem (i) : e i ∈ G := orderEmbOfFin_mem ..
  let band (i : Fin (G.card-1)) := S.filter fun p =>
    (e i.castSucc).val ≤ (f p).val ∧ (f p).val < (e i.succ).val
  have valid (i : Fin (G.card-1)) : 2 ≤ (band i).card := by
    have lt : (e i.castSucc).val < (e i.succ).val := e.strictMono Fin.castSucc_lt_succ
    have hl := cut_pos hg _ (mem i.castSucc)
    have hr := cut_pos hg _ (mem i.succ)
    let j : Fin (r+4) := ⟨(e i.castSucc).val, by omega⟩
    have hi : interiorIndex j := by change 2 ≤ (e i.castSucc).val ∧ (e i.castSucc).val+2<r+4; omega
    obtain ⟨p,hp,hf⟩ := mem_image.mp (hs j hi)
    have hpv : (f p).val = (e i.castSucc).val := congrArg Fin.val hf
    obtain ⟨q,hq,hn,hside⟩ := neighbor p hp
    have x := hside _ (mem i.castSucc)
    have y := hside _ (mem i.succ)
    have b1 : p ∈ band i := mem_filter.mpr ⟨hp, by omega⟩
    have b2 : q ∈ band i := mem_filter.mpr ⟨hq, by omega⟩
    have sub : {p,q} ⊆ band i := by simpa [insert_subset_iff] using And.intro b1 b2
    simpa [hn] using card_le_card sub
  have dis : (↑(univ : Finset (Fin (G.card-1))) : Set (Fin (G.card-1))).PairwiseDisjoint band := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    have x := (mem_filter.mp hp).2
    have y := (mem_filter.mp hq).2
    rcases lt_or_gt_of_ne hij with h | h
    · have : (e i.succ).val ≤ (e j.castSucc).val := e.monotone (by simpa using h : i.succ ≤ j.castSucc)
      omega
    · have : (e j.succ).val ≤ (e i.castSucc).val := e.monotone (by simpa using h : j.succ ≤ i.castSucc)
      omega
  have sub : univ.biUnion band ⊆ S.filter (fun p => 2 ≤ (f p).val ∧ (f p).val+2<r+4) := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hm,x⟩ := mem_filter.mp hi
    have hl := cut_pos hg _ (mem i.castSucc)
    have hr := cut_pos hg _ (mem i.succ)
    exact mem_filter.mpr ⟨hm,by omega⟩
  calc
    2*(G.card-1) = ∑ _i : Fin (G.card-1), 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin (G.card-1), (band i).card := sum_le_sum fun i _ => valid i
    _ = (univ.biUnion band).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset

private theorem rect_charge {r c} (S : Grid (r+4) (c+4)) (hs : Blocks S) :
    (S.filter (fun p => 2 ≤ p.1.val ∧ p.1.val + 2 < r+4)).card +
    (S.filter (fun p => 2 ≤ p.2.val ∧ p.2.val + 2 < c+4)).card ≤ 10 := by
  have a := hs 0 0
  have b := hs 2 2
  rw [←(show _ + _ = 10 from (congrArg₂ Nat.add a b))]
  simp only [card_filter, ←sum_add_distrib]
  apply sum_le_sum
  intro p _
  simp only [keep, Fin.isValue, Fin.val_zero, zero_le, true_and,
    Nat.sub_zero, show ((2 : Fin 3) : ℕ)=2 by decide, Nat.sub_self, Nat.add_zero]
  have hr := p.1.isLt
  have hc := p.2.isLt
  split_ifs <;> omega

private theorem interior_gap_dimension {r c} (S : Grid (r+4) (c+4)) (R : Gap (r+4)) (C : Gap (c+4))
    (hs : S ∈ Shapes r c) (hg : BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C) :
    (R.card-1)+(C.card-1) ≤ 5 := by
  obtain ⟨hfill,hblocks⟩ := (mem_filter.mp hs).2
  have hn (p) (hp : p ∈ S) : ∃ q ∈ S, q ≠ p ∧ rankAdj R C p q := by
    rcases hg.2.2 p with h | ⟨q,ha,hq⟩
    · exact False.elim (h.1 hp)
    · refine ⟨q,hq.mpr hp,?_,ha⟩
      rintro rfl
      rcases ha with ⟨_,h|h⟩ | ⟨_,h|h⟩ <;> omega
  have a := gap_charge S Prod.fst R hg.1 hfill.1 (by
    intro p hp
    obtain ⟨q,hq,hn,h⟩ := hn p hp
    refine ⟨q,hq,hn.symm,?_⟩
    intro k hk
    rcases h with ⟨h,_⟩ | ⟨_,h⟩
    · simp [h]
    · exact touch_side h k hk)
  have b := gap_charge S Prod.snd C hg.2.1 hfill.2 (by
    intro p hp
    obtain ⟨q,hq,hn,h⟩ := hn p hp
    refine ⟨q,hq,hn.symm,?_⟩
    intro k hk
    rcases h with ⟨_,h⟩ | ⟨h,_⟩
    · exact touch_side h k hk
    · simp [h])
  have z := rect_charge S hblocks
  omega

end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset Polynomial

private theorem poly_quintic : rankPolynomial.natDegree ≤ 5 := by
  unfold rankPolynomial
  apply natDegree_sum_le_of_forall_le; intro r _
  apply natDegree_sum_le_of_forall_le; intro c _
  split <;> rename_i h
  · apply natDegree_sum_le_of_forall_le; intro S hS
    apply natDegree_sum_le_of_forall_le; intro R _
    apply natDegree_sum_le_of_forall_le; intro C _
    split <;> rename_i hrc
    · exact natDegree_mul_le.trans ((Nat.add_le_add (basis_deg _ _) (basis_deg _ _)).trans
        (interior_gap_dimension S R C hS hrc))
    · simp
  · simp

end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset
/-- Every occupied row entering an upper or lower corner compressedWindow is counted
at least once across its two horizontal shifts. -/
private theorem occupied_bound {r c} (S : Grid (r+4) (c+4)) (hs : Blocks S) (u : Fin 3) :
    ((S.image Prod.fst).filter (keep u)).card ≤ 10 := by
  classical
  have eq : (S.image Prod.fst).filter (keep u) = (S.filter (fun p => keep u p.1)).image Prod.fst :=
    filter_image ..
  rw [eq]
  apply card_image_le.trans
  have e := congrArg₂ (fun x y : ℕ => x+y) (hs u 0) (hs u 2)
  rw [←(show _ = 10 from e)]
  simp only [card_filter, ←sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hv := p.2.isLt
  by_cases x : keep u p.1 <;> by_cases y : keep 0 p.2 <;> by_cases z : keep 2 p.2 <;>
    simp [x,y,z]
  simp only [keep,Fin.val_zero,show ((2 : Fin 3):ℕ)=2 by decide,zero_le,true_and,Nat.sub_zero,Nat.sub_self,Nat.add_zero] at *
  omega

private theorem paired_rows {r c} (S : Grid (r+4) (c+4)) (hs : Blocks S) (u : Fin 2)
    (v : Fin 3) : (S.filter (fun p => p.1.val = u.val ∧ keep v p.2)).card =
    (S.filter (fun p => p.1.val = r+2+u.val ∧ keep v p.2)).card := by
  have eq : (S.filter (fun p => p.1.val = u.val ∧ keep v p.2)).card +
      (S.filter (fun p => keep u.succ p.1 ∧ keep v p.2)).card =
    (S.filter (fun p => p.1.val = r+2+u.val ∧ keep v p.2)).card +
      (S.filter (fun p => keep u.castSucc p.1 ∧ keep v p.2)).card := by
    simp only [card_filter, ←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hu := u.isLt
    by_cases xy : keep v p.2 <;> by_cases a : p.1.val = u.val <;>
      by_cases b : p.1.val = r+2+u.val <;> by_cases x : keep u.succ p.1 <;>
      by_cases y : keep u.castSucc p.1 <;> simp [xy,a,b,x,y] <;>
      simp only [keep,Fin.val_succ,Fin.val_castSucc] at x y <;> omega
  rw [hs,hs] at eq
  omega

private theorem paired_support {r c} (S : Grid (r+4) (c+4)) (hs : Blocks S) (u : Fin 2)
    (i j : Fin (r+4)) (hi : i.val=u.val) (hj : j.val=r+2+u.val) :
    i ∈ S.image Prod.fst ↔ j ∈ S.image Prod.fst := by
  have support (k : Fin (r+4)) : k ∈ S.image Prod.fst ↔
      ∃ v : Fin 3, 0 < (S.filter (fun p => p.1.val = k.val ∧ keep v p.2)).card := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨v,hv⟩ : ∃ v : Fin 3, keep v p.2 := by
        by_cases h : p.2.val+2 < c+4
        · exact ⟨0,by simpa [keep] using h⟩
        · refine ⟨2,?_⟩
          have := p.2.isLt
          change 2 ≤ p.2.val ∧ p.2.val+(2-2)<c+4
          omega
      exact ⟨v,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl,hv⟩⟩⟩
    · rintro ⟨v,hv⟩
      obtain ⟨p,hp⟩ := card_pos.mp hv
      obtain ⟨h,he,_⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p,h,Fin.ext he⟩
  rw [support,support]
  simp only [hi,hj,paired_rows S hs u]

private theorem edge_bounds {r c} (S : Grid (r+4) (c+4)) (hs : S ∈ Shapes r c) (hr : 9 ≤ r) :
    (1 ∉ S.image Prod.fst ∨ pen r ∉ S.image Prod.fst) ∧
    (10 ≤ r → 1 ∉ S.image Prod.fst ∧ pen r ∉ S.image Prod.fst) := by
  obtain ⟨fill,blocks⟩ := (mem_filter.mp hs).2
  let rows := (S.image Prod.fst).filter (keep 0)
  let mid : Finset (Fin (r+4)) := Icc ⟨2,by omega⟩ ⟨r+1,by omega⟩
  have size : mid.card = r := by simp [mid,Fin.card_Icc]
  have sub : mid ⊆ rows := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    change 2 ≤ i.val at hl
    change i.val ≤ r+1 at hu
    have h : interiorIndex i := by unfold interiorIndex; omega
    exact mem_filter.mpr ⟨fill.1 _ h,by simpa [keep] using h.2⟩
  have n0 : (0 : Fin (r+4)) ∉ mid := by simp [mid]
  have n1 : (1 : Fin (r+4)) ∉ mid := by intro h; have hv := (mem_Icc.mp h).1; change (2 : ℕ) ≤ (1 : Fin (r+4)).val at hv; simp at hv
  have lo (i : Fin (r+4)) (h : i.val ≤ 1) (hm : i ∈ S.image Prod.fst) : i ∈ rows := by
    exact mem_filter.mpr ⟨hm,by simp [keep]; omega⟩
  have z := occupied_bound S blocks 0
  change rows.card ≤ 10 at z
  have paired := paired_support S blocks 0 (0 : Fin (r+4)) (pen r) rfl (by simp [pen])
  constructor
  · by_contra! h
    have incl : insert 0 (insert 1 mid) ⊆ rows :=
      insert_subset (lo _ (by simp) (paired.mpr h.2)) (insert_subset (lo _ (by simp) h.1) sub)
    have x := card_le_card incl
    have ne : (0 : Fin (r+4)) ≠ 1 := by simp
    simp [ne,n0,n1,size] at x
    omega
  · intro h
    have no (i : Fin (r+4)) (hi : i.val ≤ 1) (hx : i ∉ mid) : i ∉ S.image Prod.fst := by
      intro hm
      have x := card_le_card (insert_subset (lo _ hi hm) sub)
      rw [card_insert_of_notMem hx,size] at x
      omega
    exact ⟨no 1 (by simp) n1,fun he => no 0 (by simp) n0 (paired.mpr he)⟩
end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset
private def allowed {m c} (S : Grid m c) (G : Gap m) (C : Gap c) (p : Fin m × Fin c) : Prop :=
  (p ∉ S ∧ door G C p) ∨ ∃ q, rankAdj G C p q ∧ (q ∈ S ↔ p ∈ S)

private theorem empty_allowed {m c} (S : Grid m (c+4)) (G : Gap m) (C : Gap (c+4))
    {p : Fin m × Fin (c+4)} (hm : p.1 ∉ S.image Prod.fst) : allowed S G C p := by
  have hem (j : Fin (c+4)) : (p.1,j) ∉ S := fun h => hm (mem_image.mpr ⟨_,h,rfl⟩)
  have hp : p ∉ S := hem _
  obtain ⟨j,hj⟩ : ∃ j : Fin (c+4), p.2.val+1=j.val ∨ j.val+1=p.2.val := by
    by_cases h : p.2.val+1<c+4
    · exact ⟨⟨_,h⟩,Or.inl rfl⟩
    · have := p.2.isLt; exact ⟨⟨p.2.val-1,by omega⟩,Or.inr (by simp; omega)⟩
  rcases hj with hj | hj
  · by_cases cut : j.castSucc ∈ C
    · have h : j.castSucc=p.2.succ := Fin.ext (by simpa using hj.symm)
      exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr (h ▸ cut)))⟩
    · exact Or.inr ⟨(p.1,j),Or.inl ⟨rfl,Or.inl ⟨hj,cut⟩⟩,iff_of_false (hem _) hp⟩
  · by_cases cut : p.2.castSucc ∈ C
    · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inl cut))⟩
    · exact Or.inr ⟨(p.1,j),Or.inl ⟨rfl,Or.inr ⟨hj,cut⟩⟩,iff_of_false (hem _) hp⟩

private theorem row_change {m c} (S : Grid m (c+4)) (G T : Gap m) (C : Gap (c+4))
    (i : Fin m) (k : Fin (m+1)) (hem : i ∉ S.image Prod.fst)
    (he : i.val = k.val ∨ i.val+1=k.val)
    (same : ∀ j, j ≠ k → (j ∈ G ↔ j ∈ T)) : Valid S G C → Valid S T C := by
  intro old p
  have empty (j : Fin (c+4)) : (i,j) ∉ S := fun hm => hem (mem_image.mpr ⟨_,hm,rfl⟩)
  by_cases onrow : p.1=i
  · apply empty_allowed
    rwa [onrow]
  have near (a : p.1.castSucc=k ∨ p.1.succ=k) : p.1.val+1=i.val ∨ i.val+1=p.1.val := by
    have hne : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
    rcases a with a | a <;> have hh := congrArg Fin.val a <;>
      simp only [Fin.val_succ,Fin.val_castSucc] at hh <;> omega
  by_cases easy : p ∉ S ∧ (p.1.castSucc=k ∨ p.1.succ=k)
  · obtain ⟨hp,a⟩ := easy
    have ha := near a
    rcases ha with hj | hj
    · by_cases cut : i.castSucc ∈ T
      · have h : i.castSucc=p.1.succ := Fin.ext (by simpa using hj.symm)
        exact Or.inl ⟨hp,Or.inr (Or.inl (h ▸ cut))⟩
      · exact Or.inr ⟨(i,p.2),Or.inr ⟨rfl,Or.inl ⟨hj,cut⟩⟩,iff_of_false (empty _) hp⟩
    · by_cases cut : p.1.castSucc ∈ T
      · exact Or.inl ⟨hp,Or.inl cut⟩
      · exact Or.inr ⟨(i,p.2),Or.inr ⟨rfl,Or.inr ⟨hj,cut⟩⟩,iff_of_false (empty _) hp⟩
  rcases old p with ⟨hp,hg|hg|hg|hg⟩ | ⟨q,hq,hbits⟩
  · exact Or.inl ⟨hp,Or.inl ((same _ (fun heq => easy ⟨hp,Or.inl heq⟩)).mp hg)⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inl ((same _ (fun heq => easy ⟨hp,Or.inr heq⟩)).mp hg))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hp,Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q,?_,hbits⟩
    rcases hq with hq | ⟨hh,ht|ht⟩
    · exact Or.inl hq
    · obtain ⟨step,free⟩ := ht
      by_cases hj : q.1.castSucc = k
      · have hpnear : p.1.succ=k := (Fin.ext step).trans hj
        have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q,h,rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h),Or.inr hpnear⟩).elim
      · exact Or.inr ⟨hh,Or.inl ⟨step,fun h => free ((same _ hj).mpr h)⟩⟩
    · obtain ⟨step,free⟩ := ht
      by_cases hj : p.1.castSucc = k
      · have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q,h,rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h),Or.inl hj⟩).elim
      · exact Or.inr ⟨hh,Or.inr ⟨step,fun h => free ((same _ hj).mpr h)⟩⟩

private theorem toggle_valid {r c} (S : Grid (r+4) (c+4)) (G : Gap (r+4)) (C : Gap (c+4))
    (i : Fin (r+4)) (k : Fin (r+5)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val+1=k.val) :
    Valid S (insert k G) C ↔ Valid S (G.erase k) C := by
  apply Iff.intro
  · exact row_change S _ _ C i k hem h (by intro j hj; simp [hj])
  · exact row_change S _ _ C i k hem h (by intro j hj; simp [hj])
end SquareWindows.Compression

namespace SquareWindows.Compression
open Finset

private def permitted {r c} (S : Grid (r+4) (c+4)) (G : Gap (r+4)) (C : Gap (c+4)) : ℚ :=
  if BoundaryGap G ∧ BoundaryGap C ∧ Valid S G C then 1 else 0

private theorem cut_optional {r c} (S : Grid (r+4) (c+4)) (C : Gap (c+4))
    (i : Fin (r+4)) (k : Fin (r+5)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val+1=k.val) (lo : 2 ≤ k.val) (hi : k.val ≤ r+2) :
    ∀ G : Gap (r+4), permitted S (insert k G) C = permitted S (G.erase k) C := by
  intro G
  have v := toggle_valid S G C i k hem h
  have z0 : (0 : Fin (r+5)) ≠ k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have z1 : (1 : Fin (r+5)) ≠ k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have z2 : (last r).castSucc ≠ k := by
    intro h; have := congrArg Fin.val h; simp [last] at this; omega
  have z3 : Fin.last (r+4) ≠ k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [permitted,v,BoundaryGap,SingleBoundary,z0,z1,z2,z3]

private theorem row_optional {r c} (S : Grid (r+4) (c+4)) (hs : S ∈ Shapes r c) (C : Gap (c+4)) :
    (9 ≤ r → ∃ j, ∀ G : Gap (r+4), permitted S (insert j G) C = permitted S (G.erase j) C) ∧
    (10 ≤ r → ∃ j k, j ≠ k ∧
      (∀ G : Gap (r+4), permitted S (insert j G) C = permitted S (G.erase j) C) ∧
      (∀ G : Gap (r+4), permitted S (insert k G) C = permitted S (G.erase k) C)) := by
  let front : Fin (r+5) := ⟨2,by omega⟩
  let back : Fin (r+5) := ⟨r+2,by omega⟩
  have F (he : (1 : Fin (r+4)) ∉ S.image Prod.fst) := cut_optional S C 1 front he
    (Or.inr (by simp [front])) (le_refl _) (by dsimp [front]; omega)
  have B (he : pen r ∉ S.image Prod.fst) := cut_optional S C (pen r) back he
    (Or.inl rfl) (by dsimp [back]; omega) (le_refl _)
  constructor
  · intro h
    rcases (edge_bounds S hs h).1 with hh|hh
    · exact ⟨front,F hh⟩
    · exact ⟨back,B hh⟩
  · intro h
    obtain ⟨ha,hb⟩ := (edge_bounds S hs (by omega)).2 h
    refine ⟨front,back,?_,F ha,B hb⟩
    intro he; have := congrArg Fin.val he; dsimp [front,back] at this; omega

end SquareWindows.Compression


namespace SquareWindows.Compression
open Finset Polynomial

private theorem embedWeight_succ {n r : ℕ} (h : r < n) (g : ℕ) :
    embedWeight n r (g+1) = (n-r-1).choose g := by
  unfold embedWeight
  by_cases he : r+(g+1) ≤ n
  · simp [he]
  · simp [he, Nat.choose_eq_zero_of_lt (show n-r-1<g by omega)]

private theorem embedWeight_pascal (n r g : ℕ) :
    embedWeight n r g + embedWeight n r (g+1) = embedWeight (n+1) r (g+1) := by
  cases g with
  | zero =>
    simp only [embedWeight, if_true, zero_add, one_ne_zero,
      if_false, Nat.sub_self, Nat.choose_zero_right]
    split_ifs <;> omega
  | succ g =>
    by_cases h : r < n
    · rw [embedWeight_succ h,embedWeight_succ h,embedWeight_succ (by omega : r<n+1)]
      rw [show n+1-r-1=(n-r-1)+1 by omega,Nat.choose_succ_succ]
    · simp [embedWeight,show ¬r+(g+1)≤n by omega,show ¬r+(g+1+1)≤n by omega,
        show ¬r+(g+1+1)≤n+1 by omega]

private theorem basis_pascal (r g : ℕ) :
    basis r g + basis r (g+1) = (basis r (g+1)).comp (X+1) := by
  let e (i : ℕ) : ℚ := ((i+r+1 : ℕ) : ℚ)
  have hinj : Function.Injective e := by
    intro a b h
    have : a+r+1=b+r+1 := Nat.cast_injective (R:=ℚ) h
    omega
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i,rfl⟩
  simp only [Set.mem_ofPred_eq, eval_add, eval_comp, eval_X, eval_one, e]
  rw [← Nat.cast_add_one, basis_eval (by omega),basis_eval (by omega),basis_eval (by omega)]
  exact_mod_cast embedWeight_pascal (i+r+1) r g

private theorem shift_optional {α : Type*} [DecidableEq α] {U : Finset α} {j : α}
    (hj : j ∈ U) (f : Finset α → ℚ) (hf : ∀ G, f (insert j G) = f (G.erase j))
    (w v : ℕ → ℚ) (hw : ∀ g, w g + w (g+1) = v (g+1)) (offset : ℕ) :
    ∑ G ∈ U.powerset, f G * w (G.card+offset) =
      ∑ G ∈ (U.erase j).powerset, f G * v (G.card+(offset+1)) := by
  conv_lhs => rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase _ _), ←sum_add_distrib]
  apply sum_congr rfl
  intro G hG
  have hnot : j ∉ G := fun h => (notMem_erase _ _) (mem_powerset.mp hG h)
  rw [hf, erase_eq_of_notMem hnot, card_insert_of_notMem hnot,
    show G.card+1+offset=G.card+offset+1 by omega,←mul_add,hw]
  rw [Nat.add_assoc]

private theorem axis_compare {α : Type*} [DecidableEq α] (f : Finset α → ℚ)
    (r : ℕ) (free : Finset α) :
    ∀ (U : Finset α) (n offset : ℕ), free ⊆ U → r < n + free.card →
    (∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)) →
    (∑ G ∈ U.powerset, f G * (basis r (G.card+offset)).eval (n:ℚ)) =
      ∑ G ∈ U.powerset, f G * (embedWeight n r (G.card+offset) : ℚ) := by
  induction free using Finset.induction_on with
  | empty =>
    intro U n d _ hn _
    have h : r<n := by simpa using hn
    simp only [basis_eval h]
  | @insert j free hj ih =>
    intro U n d hsub hn hinv
    have hjU := hsub (mem_insert_self j free)
    have shiftB (g : ℕ) :
        (basis r g).eval (n:ℚ) + (basis r (g+1)).eval (n:ℚ) =
          (basis r (g+1)).eval ((n+1 : ℕ):ℚ) := by
      rw [←eval_add,basis_pascal,eval_comp]
      simp
    have shiftW (g : ℕ) :
        (embedWeight n r g:ℚ) + (embedWeight n r (g+1):ℚ) =
          (embedWeight (n+1) r (g+1):ℚ) := by exact_mod_cast embedWeight_pascal n r g
    rw [shift_optional hjU f (hinv _ (mem_insert_self ..))
      (fun k => (basis r k).eval (n:ℚ)) (fun k => (basis r k).eval ((n+1:ℕ):ℚ)) shiftB d,
      shift_optional hjU f (hinv _ (mem_insert_self ..))
      (fun k => (embedWeight n r k:ℚ)) (fun k => (embedWeight (n+1) r k:ℚ)) shiftW d]
    apply ih
    · intro i hi
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hi), hsub (mem_insert_of_mem hi)⟩
    · rw [card_insert_of_notMem hj] at hn
      omega
    · intro i hi
      exact hinv i (mem_insert_of_mem hi)

private theorem axis_sum (n r : ℕ) (f : Gap (r+4) → ℚ) (hn : 13 ≤ n) (hr : r ≤ 10)
    (h9 : 9 ≤ r → ∃ j, ∀ G, f (insert j G) = f (G.erase j))
    (h10 : 10 ≤ r → ∃ j k, j ≠ k ∧ (∀ G, f (insert j G) = f (G.erase j)) ∧
        (∀ G, f (insert k G) = f (G.erase k))) :
    (∑ G : Gap (r+4), f G * (basis (r+4) G.card).eval (n:ℚ)) =
      ∑ G : Gap (r+4), f G * (embedWeight n (r+4) G.card : ℚ) := by
  obtain ⟨free,hsize,hinv⟩ : ∃ free : Gap (r+4), r+4 < n+free.card ∧
      ∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j) := by
    by_cases hh : 10 ≤ r
    · obtain ⟨j,k,hjk,hj,hk⟩ := h10 hh
      refine ⟨{j,k}, ?_, ?_⟩
      · simp [hjk]; omega
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact hj
        · exact hk
    by_cases hm : 9 ≤ r
    · obtain ⟨j,hj⟩ := h9 hm
      refine ⟨{j}, ?_, ?_⟩
      · simp; omega
      · simpa using hj
    · refine ⟨∅, ?_, by simp⟩
      simp; omega
  simpa using axis_compare f (r+4) free univ n 0 (subset_univ _) hsize hinv

end SquareWindows.Compression


namespace SquareWindows.Compression
open Finset Polynomial

private def flipGrid {r c} (S : Grid r c) : Grid c r :=
  S.map (Equiv.prodComm _ _).toEmbedding

private theorem mem_flip {r c} (S : Grid r c) (x : Fin c × Fin r) :
    x ∈ flipGrid S ↔ x.swap ∈ S := by
  change x ∈ S.map (Equiv.prodComm _ _).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

private theorem flip_shape {r c : ℕ} {S : Grid (r+4) (c+4)} (hs : S ∈ Shapes r c) :
    flipGrid S ∈ Shapes c r := by
  simp only [Shapes, mem_filter, mem_univ, true_and] at hs ⊢
  constructor
  · obtain ⟨hr,hc⟩ := hs.1
    constructor
    · intro j hj
      obtain ⟨q,hq,eq⟩ := mem_image.mp (hc j hj)
      exact mem_image.mpr ⟨q.swap,(mem_flip _ _).mpr hq,eq⟩
    · intro i hi
      obtain ⟨q,hq,eq⟩ := mem_image.mp (hr i hi)
      exact mem_image.mpr ⟨q.swap,(mem_flip _ _).mpr hq,eq⟩
  · intro u v
    rw [flipGrid,filter_map,card_map,←hs.2 v u]
    congr 1
    ext p
    simp [and_comm]

private theorem flip_valid_one {r c} {S : Grid r c} {R : Gap r} {C : Gap c}
    (h : Valid S R C) : Valid (flipGrid S) C R := by
  intro p
  rcases h p.swap with ⟨hem,hd⟩ | ⟨q,hq,he⟩
  · refine Or.inl ⟨fun hp => hem ((mem_flip _ _).mp hp),?_⟩
    simpa [door,or_comm,or_left_comm,or_assoc] using hd
  · refine Or.inr ⟨q.swap,?_,?_⟩
    · simpa [rankAdj,or_comm] using hq
    · simpa only [mem_flip,Prod.swap_swap] using he

private theorem flip_valid {r c} (S : Grid r c) (R : Gap r) (C : Gap c) :
    Valid (flipGrid S) C R ↔ Valid S R C := by
  have twice : flipGrid (flipGrid S) = S := by ext x; simp only [mem_flip,Prod.swap_swap]
  exact ⟨fun h => twice ▸ flip_valid_one h, flip_valid_one⟩

private def shapeFlag {r c : ℕ} (S : Grid (r+4) (c+4)) (R : Gap (r+4)) (C : Gap (c+4)) : ℚ :=
  if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then 1 else 0

private theorem flip_flag {r c} (S : Grid (r+4) (c+4)) (R : Gap (r+4)) (C : Gap (c+4)) :
    shapeFlag (flipGrid S) C R = shapeFlag S R C := by simp [shapeFlag,flip_valid,and_left_comm]

private def OptionalAxis (r : ℕ) (f : Gap (r+4) → ℚ) : Prop :=
  (9 ≤ r → ∃ j, ∀ G, f (insert j G) = f (G.erase j)) ∧
  (10 ≤ r → ∃ j k, j ≠ k ∧ (∀ G, f (insert j G) = f (G.erase j)) ∧
    (∀ G, f (insert k G) = f (G.erase k)))

private theorem combine_axes {r c n : ℕ} (hn : 13 ≤ n) (hr : r≤10) (hc : c≤10)
    (f : Gap (r+4) → Gap (c+4) → ℚ)
    (hR : ∀ C, OptionalAxis r (fun R => f R C))
    (hC : ∀ R, OptionalAxis c (f R)) :
    (∑ R, ∑ C, f R C * (basis (r+4) R.card).eval (n:ℚ) * (basis (c+4) C.card).eval (n:ℚ)) =
      ∑ R, ∑ C, f R C * (embedWeight n (r+4) R.card : ℚ) * (embedWeight n (c+4) C.card : ℚ) := by
  let br (R : Gap (r+4)) := (basis (r+4) R.card).eval (n:ℚ)
  let bc (C : Gap (c+4)) := (basis (c+4) C.card).eval (n:ℚ)
  let wr (R : Gap (r+4)) := (embedWeight n (r+4) R.card : ℚ)
  let wc (C : Gap (c+4)) := (embedWeight n (c+4) C.card : ℚ)
  change (∑ R, ∑ C, f R C * br R * bc C) = ∑ R, ∑ C, f R C * wr R * wc C
  calc
    _ = ∑ C, (∑ R, f R C * br R) * bc C := by simp only [sum_mul]; rw [sum_comm]
    _ = ∑ C, (∑ R, f R C * wr R) * bc C := by
      apply sum_congr rfl
      intro C _
      rw [show (∑ R, f R C * br R) = ∑ R, f R C * wr R from
        axis_sum n r _ hn hr (hR C).1 (hR C).2]
    _ = ∑ R, (∑ C, f R C * bc C) * wr R := by
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_right_comm]
    _ = ∑ R, (∑ C, f R C * wc C) * wr R := by
      apply sum_congr rfl
      intro R _
      rw [show (∑ C, f R C * bc C) = ∑ C, f R C * wc C from
        axis_sum n c _ hn hc (hC R).1 (hC R).2]
    _ = _ := by simp only [sum_mul,mul_right_comm]

private theorem poly_eval_13
    (row_optional : ∀ {r c : ℕ}, r+c≤10 → ∀ S ∈ Shapes r c, ∀ C,
      OptionalAxis r (fun G => shapeFlag S G C)) (n : ℕ) (hn : 13 ≤ n) :
    rankPolynomial.eval (n:ℚ) = patternCount n := by
  simp only [rankPolynomial,patternCount,eval_finsetSum,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  split <;> rename_i h
  · simp only [eval_finsetSum]
    apply sum_congr rfl; intro S hs
    have hcol (R : Gap (r.val+4)) : OptionalAxis c.val (shapeFlag S R) := by
      have h' := row_optional (show c.val+r.val≤10 by omega) _ (flip_shape hs) R
      simpa only [flip_flag] using h'
    have both := combine_axes hn (by omega : r.val≤10) (by omega : c.val≤10)
      (shapeFlag S) (row_optional h S hs) hcol
    simpa only [shapeFlag,ite_mul,one_mul,zero_mul,apply_ite (Polynomial.eval (n:ℚ)),
      eval_mul,eval_zero] using both
  · simp

private theorem quintic_coefficients (P : ℚ[X]) (hd : P.natDegree ≤ 5) : ∀ x : ℚ,
    P.eval x = P.coeff 5*x^5 + P.coeff 4*x^4 + P.coeff 3*x^3 + P.coeff 2*x^2 +
      P.coeff 1*x + P.coeff 0 := by
  intro x
  rw [Polynomial.eval_eq_sum_range' (n:=6) (by omega)]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add]
  ring
end SquareWindows.Compression


open OMA.S_oeis_a146126 SquareWindows SquareWindows.Compression Polynomial in
theorem ArrayAlgebra.full_tail : ArrayAlgebra.H1 := by
  let P := rankPolynomial
  refine ⟨P.coeff 5, P.coeff 4, P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, ?_⟩
  intro n hn
  have ha := quintic_coefficients P poly_quintic (n:ℚ)
  change rankPolynomial.eval (n:ℚ) = _ at ha
  rw [poly_eval_13 (fun _ S hs C => row_optional S hs C) n hn,
    ←a_eq_patternCount n (by omega),source_admissible_count hn] at ha
  exact ha

namespace SquareWindows.Five
open OMA.S_oeis_a146126

private abbrev Row := Fin 32
private abbrev Rows := Row × Row × Row × Row × Row
private def slice (x : Row) : Finset (Fin 5) := Finset.univ.filter fun j => x.val.testBit j.val
private theorem slice_bij : Function.Bijective slice := by
  constructor
  · exact (by decide +kernel : ∀ x y : Row, slice x = slice y → x = y)
  · exact (by decide +kernel : ∀ s : Finset (Fin 5), ∃ x : Row, slice x = s)

private def readRows (q : Rows) : Fin 5 → Row := ![q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2]
private def fromRows (x : Fin 5 → Row) : Rows := (x 0,x 1,x 2,x 3,x 4)
private theorem read_from (x : Fin 5 → Row) : readRows (fromRows x) = x := by
  funext i; fin_cases i <;> rfl
private theorem from_read (q : Rows) : fromRows (readRows q) = q := rfl
private def cells (q : Rows) : Finset (Point 5) := Finset.univ.filter fun p => (readRows q p.1).val.testBit p.2.val
private theorem cells_bij : Function.Bijective cells := by
  constructor
  · intro a b he
    have he' : readRows a = readRows b := by
      funext i
      apply slice_bij.1
      ext j
      have h : (i,j) ∈ cells a ↔ (i,j) ∈ cells b := by rw [he]
      simpa [cells,slice] using h
    simpa only [from_read] using congrArg fromRows he'
  · intro s
    let parts (i : Fin 5) := Finset.univ.filter fun j : Fin 5 => (i,j) ∈ s
    choose m hm using fun i => slice_bij.2 (parts i)
    refine ⟨fromRows m,?_⟩
    ext ⟨i,j⟩
    have h : j ∈ slice (m i) ↔ j ∈ parts i := by rw [hm i]
    simpa [cells,read_from,slice,parts] using h

private def weight (x : Row) (t : Fin 3) : ℕ :=
  (x.val.testBit t.val).toNat + (x.val.testBit (t.val+1)).toNat + (x.val.testBit (t.val+2)).toNat

private def matching (x y : Row) : Bool := (weight x 0 == weight y 0) && (weight x 1 == weight y 1) && (weight x 2 == weight y 2)
private def top (x y z : Row) : Bool := (weight x 0 + weight y 0 + weight z 0 == 5) &&
  (weight x 1 + weight y 1 + weight z 1 == 5) && (weight x 2 + weight y 2 + weight z 2 == 5)

private theorem row_weight (x : Row) (t : Fin 3) :
    ((slice x).filter fun j => t.val ≤ j.val ∧ j.val < t.val+3).card = weight x t :=
  (by decide +kernel : ∀ (x : Row) (t : Fin 3), ((slice x).filter
    fun j => t.val ≤ j.val ∧ j.val < t.val+3).card = weight x t) x t

private theorem row_count (q : Rows) (i : Fin 5) (t : Fin 3) :
    (rowSlice (cells q) i.val t.val).card = weight (readRows q i) t := by
  rw [←row_weight]
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [rowSlice,cells,Finset.mem_filter,Finset.mem_univ,true_and] at hp
    simp only [slice,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨hs,he,hj⟩ := hp
    have hi : p.1 = i := Fin.ext he
    simpa [hi] using And.intro hs hj
  · intro p hp l hl h
    simp only [rowSlice,Finset.mem_filter] at hp hl
    exact Prod.ext (Fin.ext (hp.2.1.trans hl.2.1.symm)) h
  · intro j hj
    refine ⟨(i,j),?_,rfl⟩
    simpa [rowSlice,cells,slice] using hj

private theorem top_count (q : Rows) (t : Fin 3) :
    (window 5 0 t.val ∩ cells q).card = weight q.1 t + weight q.2.1 t + weight q.2.2.1 t := by
  have h : window 5 0 t.val ∩ cells q = (rowSlice (cells q) 0 t.val ∪
      rowSlice (cells q) 1 t.val) ∪ rowSlice (cells q) 2 t.val := by
    ext p
    simp only [window,rowSlice,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have dis (i j : ℕ) (hij : i ≠ j) : Disjoint (rowSlice (cells q) i t.val) (rowSlice (cells q) j t.val) := by
    apply Finset.disjoint_left.mpr
    intro z hi hj
    simp only [rowSlice,Finset.mem_filter] at hi hj
    exact hij (hi.2.1.symm.trans hj.2.1)
  rw [h,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dis 0 2 (by decide),dis 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (dis 0 1 (by decide))]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (row_count q 0 t) (row_count q 1 t)) (row_count q 2 t)

private def positions : List (Point 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
private def nbList (p : Point 5) : List (Point 5) := (#[
  [(0,1),(1,0)],
  [(0,0),(0,2),(1,1)],
  [(0,1),(0,3),(1,2)],
  [(0,2),(0,4),(1,3)],
  [(0,3),(1,4)],
  [(0,0),(1,1),(2,0)],
  [(0,1),(1,0),(1,2),(2,1)],
  [(0,2),(1,1),(1,3),(2,2)],
  [(0,3),(1,2),(1,4),(2,3)],
  [(0,4),(1,3),(2,4)],
  [(1,0),(2,1),(3,0)],
  [(1,1),(2,0),(2,2),(3,1)],
  [(1,2),(2,1),(2,3),(3,2)],
  [(1,3),(2,2),(2,4),(3,3)],
  [(1,4),(2,3),(3,4)],
  [(2,0),(3,1),(4,0)],
  [(2,1),(3,0),(3,2),(4,1)],
  [(2,2),(3,1),(3,3),(4,2)],
  [(2,3),(3,2),(3,4),(4,3)],
  [(2,4),(3,3),(4,4)],
  [(3,0),(4,1)],
  [(3,1),(4,0),(4,2)],
  [(3,2),(4,1),(4,3)],
  [(3,3),(4,2),(4,4)],
  [(3,4),(4,3)]
  ] : Array (List (Point 5)))[p.1.val*5+p.2.val]!
private theorem mem_positions (p : Point 5) : p ∈ positions :=
  (by decide +kernel : ∀ t : Point 5, t ∈ positions) p

local instance (i j : Point 5) : Decidable (Adj i j) := by unfold Adj; infer_instance

private theorem mem_nb (p z : Point 5) : z ∈ nbList p ↔ Adj p z := by
  exact (by decide +kernel : ∀ i j : Point 5, j ∈ nbList i ↔ Adj i j) p z

private def ngb (q : Rows) : Bool := positions.all fun p => (nbList p).any fun z =>
  ((readRows q z.1).val.testBit z.2.val) == ((readRows q p.1).val.testBit p.2.val)

private theorem ngb_eq (q : Rows) : ngb q = true ↔ goodNeighbours (cells q) := by
  simp only [ngb,List.all_eq_true,List.any_eq_true,beq_iff_eq,mem_nb,mem_positions,
    forall_const,goodNeighbours,cells,Finset.mem_filter,Finset.mem_univ,true_and,Bool.coe_iff_coe]

private theorem top_iff (x y z : Row) :
    top x y z = true ↔ ∀ t : Fin 3, weight x t+weight y t+weight z t = 5 := by
  simp [top,Fin.forall_fin_succ,and_assoc]
private theorem matching_iff (x y : Row) :
    matching x y = true ↔ ∀ t : Fin 3, weight x t = weight y t := by
  simp [matching,Fin.forall_fin_succ,and_assoc]

private def accepts (q : Rows) : Bool := top q.1 q.2.1 q.2.2.1 && matching q.1 q.2.2.2.1 &&
  matching q.2.1 q.2.2.2.2 && ngb q

private theorem accepts_iff (q : Rows) : accepts q = true ↔ rowChecks (cells q) := by
  simp only [accepts,Bool.and_eq_true,top_iff,matching_iff,ngb_eq,rowChecks]
  constructor
  · rintro ⟨⟨⟨htop,h0⟩,h1⟩,hg⟩
    refine ⟨fun t ht => ?_,hg⟩
    let u : Fin 3 := ⟨t,by omega⟩
    refine ⟨(top_count q u).trans (htop u),?_⟩
    intro i hi
    interval_cases i
    · exact (row_count q 0 u).trans ((h0 u).trans (row_count q 3 u).symm)
    · exact (row_count q 1 u).trans ((h1 u).trans (row_count q 4 u).symm)
  · rintro ⟨hw,hg⟩
    refine ⟨⟨⟨fun t => ?_,fun t => ?_⟩,fun t => ?_⟩,hg⟩
    · exact (top_count q t).symm.trans (hw t (by omega)).1
    · exact (row_count q 0 t).symm.trans (((hw t (by omega)).2 0 (by decide)).trans (row_count q 3 t))
    · exact (row_count q 1 t).symm.trans (((hw t (by omega)).2 1 (by decide)).trans (row_count q 4 t))

private def contrib (x : Row) : ℕ := ∑ y : Row, ∑ z : Row, if top x y z then
  ∑ u : Row, if matching x u then ∑ v : Row, if matching y v then
    (ngb (x,y,z,u,v)).toNat else 0 else 0 else 0

private def total : ℕ := ∑ x : Row, contrib x

theorem source_five_total : OMA.S_oeis_a146126.a 5 = total := by
  rw [source_row_count (by decide : 4≤5)]
  let e := Equiv.ofBijective cells cells_bij
  have eqv : {q : Rows // accepts q = true} ≃ {s : Finset (Point 5) // rowChecks s} :=
    Equiv.subtypeEquiv e (fun q => accepts_iff q)
  rw [←Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type,total,contrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases ht : top x y z
  · simp only [ht,ite_true]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : matching x u
    · simp only [hu,ite_true]
      apply Finset.sum_congr rfl
      intro v _
      cases hv : matching y v <;> cases hn : ngb (x,y,z,u,v) <;> simp [accepts,ht,hu,hv,hn]
    · simp [accepts,ht,hu]
  · simp [accepts,ht]

end SquareWindows.Five

namespace SquareWindows.Five
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem total235 : total = 235 := by decide +kernel
theorem count_five : OMA.S_oeis_a146126.a 5 = 235 := source_five_total.trans total235
end SquareWindows.Five



namespace SquareWindows.Compression.Northwest
open Finset

private def near (r : ℕ) (j : Fin 2) : Fin (r+4) := ⟨j.val,by omega⟩
private def far (r : ℕ) (j : Fin 2) : Fin (r+4) := ⟨r+2+j.val,by omega⟩

private def cell {r c} (S : Grid r c) (i : Fin r) (j : Fin c) : ℤ :=
  if (i,j) ∈ S then 1 else 0

private def scan {r : ℕ} (u : Fin 3) (f : Fin (r+4) → ℤ) : ℤ :=
  ∑ i, if keep u i then f i else 0

private def block {r c} (S : Grid (r+4) (c+4)) (u v : Fin 3) : ℤ :=
  scan u (fun i => scan v (cell S i))

private theorem block_card {r c} (S : Grid (r+4) (c+4)) (u v : Fin 3) :
    block S u v = ((S.filter (fun p => keep u p.1 ∧ keep v p.2)).card : ℤ) := by
  classical
  let P (p : Fin (r+4) × Fin (c+4)) := p ∈ S ∧ keep u p.1 ∧ keep v p.2
  have he : univ.filter P = S.filter (fun p => keep u p.1 ∧ keep v p.2) := by ext p; simp [P]
  rw [←he,←sum_boole,Fintype.sum_prod_type]
  unfold block scan cell
  apply sum_congr rfl
  intro i _
  by_cases hi : keep u i
  · simp only [hi,if_true]
    apply sum_congr rfl
    intro j _
    by_cases hj : keep v j <;> by_cases hm : (i,j)∈S <;> simp [hj,hm]
  · simp [hi]

private theorem scan_sub {r} (u : Fin 3) (f g : Fin (r+4) → ℤ) :
    scan u f - scan u g = scan u (fun i => f i-g i) := by
  unfold scan
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem scan_step {r} (v : Fin 2) (f : Fin (r+4) → ℤ) :
    scan v.succ f - scan v.castSucc f = f (far r v) - f (near r v) := by
  unfold scan
  rw [←sum_sub_distrib]
  calc
    _ = ∑ i, ((if i = far r v then f i else 0) - (if i = near r v then f i else 0)) := by
      apply sum_congr rfl
      intro i _
      simp only [keep,near,far,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> omega
    _ = _ := by simp [sum_sub_distrib]

private def conditions {r c} (S : Grid (r+4) (c+4)) : Prop :=
  block S 0 0 = 5 ∧
  (∀ j : Fin 2, scan 0 (fun i => cell S i (far c j)) = scan 0 (fun i => cell S i (near c j))) ∧
  (∀ i : Fin 2, scan 0 (cell S (far r i)) = scan 0 (cell S (near r i))) ∧
  ∀ i j : Fin 2, cell S (far r i) (far c j) + cell S (near r i) (near c j) =
    cell S (far r i) (near c j) + cell S (near r i) (far c j)

private theorem col_step {r c} (S : Grid (r+4) (c+4)) (u : Fin 3) (j : Fin 2) :
    block S u j.succ - block S u j.castSucc =
      scan u (fun i => cell S i (far c j)) - scan u (fun i => cell S i (near c j)) := by
  unfold block
  rw [scan_sub,scan_sub]
  simp only [scan_step]

private theorem row_step {r c} (S : Grid (r+4) (c+4)) (v : Fin 3) (i : Fin 2) :
    block S i.succ v - block S i.castSucc v =
      scan v (cell S (far r i)) - scan v (cell S (near r i)) := scan_step i _

private theorem mixed_step {r c} (S : Grid (r+4) (c+4)) (i j : Fin 2) :
    (block S i.succ j.succ - block S i.succ j.castSucc) -
      (block S i.castSucc j.succ - block S i.castSucc j.castSucc) =
    (cell S (far r i) (far c j) - cell S (near r i) (far c j)) -
      (cell S (far r i) (near c j) - cell S (near r i) (near c j)) := by
  rw [col_step,col_step,sub_sub_sub_comm,scan_step,scan_step]

theorem blocks_iff {r c} (S : Grid (r+4) (c+4)) : Blocks S ↔ conditions S := by
  have hb : Blocks S ↔ ∀ u v, block S u v = 5 := by
    unfold Blocks
    simp only [block_card]
    norm_cast
  rw [hb]
  constructor
  · intro h
    refine ⟨h 0 0, ?_, ?_, ?_⟩
    · intro j
      have ht := col_step S 0 j
      rw [h,h] at ht
      omega
    · intro i
      have ht := row_step S 0 i
      rw [h,h] at ht
      omega
    · intro i j
      have ht := mixed_step S i j
      rw [h,h,h,h] at ht
      omega
  · rintro ⟨h0,hE,hS,hC⟩
    have col0 (j : Fin 2) : block S 0 j.succ = block S 0 j.castSucc := by
      have ht := col_step S 0 j
      rw [hE] at ht
      omega
    have row0 (i : Fin 2) : block S i.succ 0 = block S i.castSucc 0 := by
      have ht := row_step S 0 i
      rw [hS] at ht
      omega
    have step (u : Fin 3) (j : Fin 2) : block S u j.succ = block S u j.castSucc := by
      induction u using Fin.induction with
      | zero => exact col0 j
      | succ i ih =>
        have ht := mixed_step S i j
        have hc := hC i j
        omega
    intro u v
    have root (i : Fin 3) : block S i 0 = 5 := by
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact (row0 i).trans ih
    induction v using Fin.induction with
    | zero => exact root u
    | succ j ih => exact (step u j).trans ih


private abbrev lead {r : ℕ} (i : Fin (r+2)) : Fin (r+4) := i.castAdd 2
private abbrev headIndex (r : ℕ) (i : Fin 2) : Fin (r+2) := ⟨i.val,by omega⟩

theorem scan_zero {r : ℕ} (f : Fin (r+4) → ℤ) : scan 0 f = ∑ i : Fin (r+2), f (lead i) := by
  unfold scan
  rw [Fin.sum_univ_add (a:=r+2) (b:=2)]
  have hl (i : Fin (r+2)) : keep (0:Fin 3) (i.castAdd 2) := by
    simp only [keep,Fin.val_zero,zero_le,Fin.val_castAdd,Nat.sub_zero,true_and]; omega
  have hr (i : Fin 2) : ¬keep (0:Fin 3) (i.natAdd (r+2)) := by
    simp only [keep,Fin.val_zero,zero_le,Fin.val_natAdd,Nat.sub_zero,true_and]; omega
  simp [hl,hr]

private structure Data (r c : ℕ) where
  core : Grid (r+2) (c+2)
  east : Fin 2 → Finset (Fin (r+2))
  south : Fin 2 → Finset (Fin (c+2))
  deriving DecidableEq

private def encode {r c} (S : Grid (r+4) (c+4)) : Data r c where
  core := univ.filter (fun p => (lead p.1,lead p.2) ∈ S)
  east j := univ.filter (fun i => (lead i,far c j) ∈ S)
  south i := univ.filter (fun j => (far r i,lead j) ∈ S)

private def bit {α : Type*} [DecidableEq α] (s : Finset α) (i : α) : ℤ :=
  if i ∈ s then 1 else 0

private def corner {r c} (d : Data r c) (i j : Fin 2) : ℤ :=
  bit (d.south i) (headIndex c j) + bit (d.east j) (headIndex r i) -
    bit d.core (headIndex r i,headIndex c j)

private def entry {r c} (d : Data r c) (i : Fin (r+4)) (j : Fin (c+4)) : ℤ :=
  Fin.addCases (m:=r+2) (n:=2)
    (fun i => Fin.addCases (m:=c+2) (n:=2) (fun j => bit d.core (i,j)) (fun j => bit (d.east j) i) j)
    (fun i => Fin.addCases (m:=c+2) (n:=2) (bit (d.south i)) (corner d i) j) i

private def decode {r c} (d : Data r c) : Grid (r+4) (c+4) :=
  univ.filter (fun p => entry d p.1 p.2 = 1)

private theorem far_natAdd {r} (i : Fin 2) : far r i = i.natAdd (r+2) := rfl
private theorem near_lead {r} (i : Fin 2) : near r i = lead (headIndex r i) := rfl

private theorem bit_eq_one {α : Type*} [DecidableEq α] (s : Finset α) (i : α) :
    bit s i = 1 ↔ i ∈ s := by simp [bit]

private theorem mem_decode {r c} (d : Data r c) (x : Fin (r+4)) (y : Fin (c+4)) :
    (x,y) ∈ decode d ↔ entry d x y = 1 := by
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem encode_decode {r c} (d : Data r c) : encode (decode d) = d := by
  cases d with
  | mk core east south =>
    unfold encode
    congr 1
    · apply Finset.ext
      rintro ⟨x,y⟩
      rw [mem_filter, and_iff_right (mem_univ _), mem_decode]
      simpa only [entry,lead,Fin.addCases_left] using bit_eq_one core (x,y)
    · funext j
      apply Finset.ext
      intro i
      rw [mem_filter, and_iff_right (mem_univ _), mem_decode]
      simpa only [entry,lead,far_natAdd,Fin.addCases_left,Fin.addCases_right] using bit_eq_one (east j) i
    · funext i
      apply Finset.ext
      intro j
      rw [mem_filter, and_iff_right (mem_univ _), mem_decode]
      simpa only [entry,lead,far_natAdd,Fin.addCases_left,Fin.addCases_right] using bit_eq_one (south i) j

private theorem read_core {r c} (S : Grid (r+4) (c+4)) (i : Fin (r+2)) (j : Fin (c+2)) :
    bit (encode S).core (i,j) = cell S (lead i) (lead j) := by simp [encode,bit,cell]
private theorem read_east {r c} (S : Grid (r+4) (c+4)) (i : Fin (r+2)) (j : Fin 2) :
    bit ((encode S).east j) i = cell S (lead i) (far c j) := by simp [encode,bit,cell]
private theorem read_south {r c} (S : Grid (r+4) (c+4)) (i : Fin 2) (j : Fin (c+2)) :
    bit ((encode S).south i) j = cell S (far r i) (lead j) := by simp [encode,bit,cell]

private theorem cell_binary {r c} (S : Grid r c) (i : Fin r) (j : Fin c) :
    cell S i j = 0 ∨ cell S i j = 1 := by unfold cell; split <;> simp

private theorem corner_spec {r c} (S : Grid (r+4) (c+4)) (h : Blocks S) (i j : Fin 2) :
    corner (encode S) i j = cell S (far r i) (far c j) := by
  have hc := ((blocks_iff S).mp h).2.2.2 i j
  simp only [corner,read_east,read_south,read_core,←near_lead]
  omega

theorem decode_encode {r c} (S : Grid (r+4) (c+4)) (h : Blocks S) : decode (encode S) = S := by
  ext ⟨x,y⟩
  have eq : entry (encode S) x y = cell S x y := by
    induction x using Fin.addCases (m:=r+2) (n:=2) with
    | left i =>
      induction y using Fin.addCases (m:=c+2) (n:=2) with
      | left j => simpa only [entry,Fin.addCases_left] using read_core S i j
      | right j => simpa only [entry,Fin.addCases_left,Fin.addCases_right] using (far_natAdd j ▸ read_east S i j)
    | right i =>
      induction y using Fin.addCases (m:=c+2) (n:=2) with
      | left j => simpa only [entry,Fin.addCases_left,Fin.addCases_right] using (far_natAdd i ▸ read_south S i j)
      | right j => simpa only [entry,Fin.addCases_right] using (by simpa only [far_natAdd] using corner_spec S h i j : corner (encode S) i j = cell S (i.natAdd (r+2)) (j.natAdd (c+2)))
  simp [decode,eq,cell]

private def coreColumn {r c} (d : Data r c) (j : Fin 2) : Finset (Fin (r+2)) :=
  univ.filter (fun i => (i,headIndex c j) ∈ d.core)
private def coreRow {r c} (d : Data r c) (i : Fin 2) : Finset (Fin (c+2)) :=
  univ.filter (fun j => (headIndex r i,j) ∈ d.core)

/-- The finite choices are a core of exactly five cells; each boundary strip
is chosen among subsets with the prescribed popcount. Only the four forced
corner values need to be checked after those choices. -/
private def Admissible {r c} (d : Data r c) : Prop :=
  d.core ∈ univ.powersetCard 5 ∧
  (∀ j, d.east j ∈ univ.powersetCard (coreColumn d j).card) ∧
  (∀ i, d.south i ∈ univ.powersetCard (coreRow d i).card) ∧
  ∀ i j, corner d i j = 0 ∨ corner d i j = 1

private theorem sum_bits {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ∑ i, bit s i = (s.card:ℤ) := by simp [bit]

private theorem nw_core {r c} (S : Grid (r+4) (c+4)) :
    block S 0 0 = ((encode S).core.card:ℤ) := by
  rw [block,scan_zero]
  simp_rw [scan_zero,←read_core]
  rw [← Fintype.sum_prod_type (fun p => bit (encode S).core p),sum_bits]

private theorem east_edge {r c} (S : Grid (r+4) (c+4)) (j : Fin 2) :
    scan 0 (fun i => cell S i (far c j)) = ((encode S).east j).card ∧
    scan 0 (fun i => cell S i (near c j)) = (coreColumn (encode S) j).card := by
  constructor
  · rw [scan_zero]; simp_rw [←read_east]; exact sum_bits _
  · rw [scan_zero,near_lead]; simp_rw [←read_core]
    simp [bit,coreColumn]

private theorem south_edge {r c} (S : Grid (r+4) (c+4)) (i : Fin 2) :
    scan 0 (cell S (far r i)) = ((encode S).south i).card ∧
    scan 0 (cell S (near r i)) = (coreRow (encode S) i).card := by
  constructor
  · rw [scan_zero]; simp_rw [←read_south]; exact sum_bits _
  · rw [scan_zero,near_lead]; simp_rw [←read_core]
    simp [bit,coreRow]

theorem admissible_encode {r c} (S : Grid (r+4) (c+4)) (h : Blocks S) : Admissible (encode S) := by
  obtain ⟨hn,he,hs,_⟩ := (blocks_iff S).mp h
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩, ?_, ?_, ?_⟩
  · rw [nw_core] at hn
    exact_mod_cast hn
  · intro j
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hx := he j
    rw [(east_edge S j).1,(east_edge S j).2] at hx
    exact_mod_cast hx
  · intro i
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have hx := hs i
    rw [(south_edge S i).1,(south_edge S i).2] at hx
    exact_mod_cast hx
  · intro i j
    rw [corner_spec S h]
    exact cell_binary _ _ _

theorem blocks_decode {r c} (d : Data r c) (h : Admissible d) : Blocks (decode d) := by
  obtain ⟨hn,he,hs,hc⟩ := h
  apply (blocks_iff _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nw_core,encode_decode]
    exact_mod_cast (mem_powersetCard.mp hn).2
  · intro j
    rw [(east_edge _ _).1,(east_edge _ _).2,encode_decode]
    exact_mod_cast (mem_powersetCard.mp (he j)).2
  · intro i
    rw [(south_edge _ _).1,(south_edge _ _).2,encode_decode]
    exact_mod_cast (mem_powersetCard.mp (hs i)).2
  · intro i j
    have hval : cell (decode d) (far r i) (far c j) = corner d i j := by
      simp only [cell,mem_decode,far_natAdd]
      simp only [entry,Fin.addCases_right]
      rcases hc i j with h | h <;> simp [h]
    have corner_read := congrArg (fun t => corner t i j) (encode_decode d)
    change corner (encode (decode d)) i j = corner d i j at corner_read
    simp only [corner,read_south,read_east,read_core,←near_lead] at corner_read
    rw [hval]
    unfold corner
    linarith

private def blocksEquiv (r c : ℕ) :
    {S : Grid (r+4) (c+4) // Blocks S} ≃ {d : Data r c // Admissible d} where
  toFun S := ⟨encode S.val,admissible_encode S.val S.prop⟩
  invFun d := ⟨decode d.val,blocks_decode d.val d.prop⟩
  left_inv S := Subtype.ext (decode_encode S.val S.prop)
  right_inv d := Subtype.ext (encode_decode d.val)


/-- Enumerate the five-element cores, then the two sets of independent
equal-popcount boundary strips, with a final four-cell feasibility test. -/
private def candidates (r c : ℕ) : Finset (Data r c) :=
  (univ.powersetCard 5).biUnion fun core : Grid (r+2) (c+2) =>
    let seed : Data r c := ⟨core,fun _ => ∅,fun _ => ∅⟩
    let east := Fintype.piFinset (fun j : Fin 2 =>
      univ.powersetCard (coreColumn seed j).card)
    let south := Fintype.piFinset (fun i : Fin 2 =>
      univ.powersetCard (coreRow seed i).card)
    ((east ×ˢ south).image (fun p => (⟨core,p.1,p.2⟩: Data r c))).filter
      (fun d => ∀ i j, corner d i j = 0 ∨ corner d i j = 1)

theorem mem_candidates {r c} (d : Data r c) : d ∈ candidates r c ↔ Admissible d := by
  unfold candidates
  simp only [mem_biUnion,mem_filter,mem_image,mem_product,Fintype.mem_piFinset]
  constructor
  · rintro ⟨core,hCore,⟨⟨east,south⟩,⟨hE,hS⟩,rfl⟩,hC⟩
    exact ⟨hCore,hE,hS,hC⟩
  · rintro ⟨hCore,hE,hS,hC⟩
    exact ⟨d.core,hCore,⟨(d.east,d.south),⟨hE,hS⟩,rfl⟩,hC⟩

theorem shape_sum {M : Type*} [AddCommMonoid M] (r c : ℕ)
    (w : Grid (r+4) (c+4) → M) :
    ∑ S ∈ Shapes r c, w S =
      ∑ d ∈ candidates r c, if FullInterior (decode d) then w (decode d) else 0 := by
  let accepted := (candidates r c).filter (fun d => FullInterior (decode d))
  rw [←sum_filter]
  change _ = ∑ d ∈ accepted, w (decode d)
  apply sum_bij' (fun S _ => encode S) (fun d _ => decode d)
  · intro S hs
    obtain ⟨hf,hb⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨(mem_candidates _).mpr (admissible_encode S hb),by rwa [decode_encode S hb]⟩
  · intro d hd
    obtain ⟨hD,hF⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_univ _,hF,blocks_decode d ((mem_candidates _).mp hD)⟩
  · intro S hs
    exact decode_encode S (mem_filter.mp hs).2.2
  · intro d _
    exact encode_decode d
  · intro S hs
    rw [decode_encode S (mem_filter.mp hs).2.2]

end SquareWindows.Compression.Northwest

namespace NWSix.Fast
private abbrev Four := Fin 16
private def one (v j : ℕ) : ℕ := (v >>> j) &&& 1
private def line (a b j : ℕ) := one a j + 2*one b j
private def weight (a : ℕ) := one a 0 + one a 1 + one a 2 + one a 3
private def masks (k : ℕ) : List ℕ := (List.range 16).filter fun a => weight a == k
private def badH (v : ℕ) := ((v ^^^ (v <<< 1)) ||| 1) &&& ((v ^^^ (v >>> 1)) ||| 32) &&& 63
private def edgeOK (x y : ℕ) := (badH x &&& (x ^^^ y)) == 0
private def middleOK (x y z : ℕ) := (badH y &&& (y ^^^ x) &&& (y ^^^ z)) == 0
private def bottomOK (core east south : ℕ) :=
  ((((east ^^^ south) ^^^ 3) &&& (south ^^^ core)) &&& 3) == 0
private def lower (core east south : ℕ) := south + 16*((core ^^^ east ^^^ south) &&& 3)

private def bottom (a b x2 x3 e0 e1 s0 s1 : ℕ) : ℕ :=
  if bottomOK a e0 s0 && bottomOK b e1 s1 then
    let y0 := lower a e0 s0
    let y1 := lower b e1 s1
    (middleOK x2 x3 y0 && middleOK x3 y0 y1 && edgeOK y1 y0).toNat
  else 0

private def top (a b c d e f : ℕ) : ℕ :=
  let E := line e f
  let x0 := a + 16*E 0
  let x1 := b + 16*E 1
  let x2 := c + 16*E 2
  let x3 := d + 16*E 3
  if edgeOK x0 x1 && middleOK x0 x1 x2 && middleOK x1 x2 x3 then
    ((masks (weight a)).map fun s0 =>
      ((masks (weight b)).map fun s1 => bottom a b x2 x3 (E 0) (E 1) s0 s1).sum).sum
  else 0

private def core (a b c d : ℕ) : ℕ :=
  let col (j : ℕ) := one a j + one b j + one c j + one d j
  ((masks (col 0)).map fun e =>
    ((masks (col 1)).map fun f => top a b c d e f).sum).sum

private def contrib (a b : ℕ) : ℕ :=
  ((List.range 16).map fun c =>
    ((List.range 16).map fun d =>
      if weight a + weight b + weight c + weight d = 5 then core a b c d else 0).sum).sum

private def total : ℕ := ((List.range 16).map (fun a => ((List.range 16).map (contrib a)).sum)).sum
end NWSix.Fast

namespace NWSix.Fast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem total_eq : total = 9716 := by decide +kernel
end NWSix.Fast

namespace NWSix
open Finset SquareWindows.Compression.Northwest
open SquareWindows.Compression
open Fast
private abbrev Raw := Four × Four × Four × Four × Four × Four × Four × Four
private def slice (x : Four) : Finset (Fin 4) := univ.filter (fun j => one x j = 1)
private theorem slice_bij : Function.Bijective slice := by
  constructor
  · exact (by decide +kernel : ∀ x y : Four, slice x=slice y → x=y)
  · exact (by decide +kernel : ∀ s : Finset (Fin 4), ∃ x : Four, slice x=s)
private def pack (A : Fin 4 → Four) (e s : Fin 2 → Four) : Data 2 2 where
  core := univ.filter (fun p => p.2 ∈ slice (A p.1))
  east j := slice (e j)
  south i := slice (s i)
private def toData : Raw → Data 2 2
  | (a,b,c,d,e,f,g,h) => pack ![a,b,c,d] ![e,f] ![g,h]

private theorem pack_inj {A B : Fin 4 → Four} {e f g h : Fin 2 → Four}
    (hp : pack A e g = pack B f h) : A=B ∧ e=f ∧ g=h := by
  have hcore := congrArg Data.core hp
  have he := congrArg Data.east hp
  have hg := congrArg Data.south hp
  refine ⟨?_,funext (fun i => slice_bij.1 (congrFun he i)),
    funext (fun i => slice_bij.1 (congrFun hg i))⟩
  funext i; apply slice_bij.1; ext j
  have eq : (i,j) ∈ (pack A e g).core ↔ (i,j) ∈ (pack B f h).core := by rw [hcore]
  simpa [pack] using eq

theorem toData_bij : Function.Bijective toData := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩ ⟨a',b',c',d',e',f',g',h'⟩ he
    obtain ⟨hA,hE,hS⟩ := pack_inj he
    have l0 := congrFun hA 0
    have l1 := congrFun hA 1
    have l2 := congrFun hA 2
    have l3 := congrFun hA 3
    have q0 := congrFun hE 0
    have q1 := congrFun hE 1
    have t0 := congrFun hS 0
    have t1 := congrFun hS 1
    simp_all [Matrix.cons_val]
  · intro D
    let row (i : Fin 4) := univ.filter (fun j => (i,j) ∈ D.core)
    choose A hA using (fun i => slice_bij.2 (row i))
    choose E hE using (fun j => slice_bij.2 (D.east j))
    choose S hS using (fun i => slice_bij.2 (D.south i))
    refine ⟨(A 0,A 1,A 2,A 3,E 0,E 1,S 0,S 1), ?_⟩
    have ha : ![A 0,A 1,A 2,A 3] = A := by funext i; fin_cases i <;> rfl
    have he : ![E 0,E 1] = E := by funext i; fin_cases i <;> rfl
    have hs : ![S 0,S 1] = S := by funext i; fin_cases i <;> rfl
    change pack _ _ _ = D
    rw [ha,he,hs]
    cases D with
    | mk core east south =>
      unfold pack
      congr 1
      · ext p; simp [hA,row]
      · exact funext hE
      · exact funext hS

private def win (X : Raw) := Admissible (toData X) ∧ SquareWindows.goodNeighbours (decode (toData X))

theorem source_six_card : OMA.S_oeis_a146126.a 6 = Nat.card {X : Raw // win X} := by
  rw [SquareWindows.source_binary_count (by decide : 4≤6)]
  let equiv := Equiv.ofBijective toData toData_bij
  let e : {d : Data 2 2 // Admissible d ∧ SquareWindows.goodNeighbours (decode d)} ≃
      {S : Grid 6 6 // SquareWindows.validMask S} :=
    { toFun := fun d => ⟨decode d.val,(block_iff (by decide) _).mp (blocks_decode _ d.prop.1),d.prop.2⟩
      invFun := fun S =>
        have hb : Blocks S.val := (block_iff (by decide) _).mpr S.prop.1
        ⟨encode S.val,admissible_encode _ hb,by rw [decode_encode _ hb]; exact S.prop.2⟩
      left_inv := fun d => Subtype.ext (encode_decode d.val)
      right_inv := fun S => Subtype.ext (decode_encode _ ((block_iff (by decide) _).mpr S.prop.1)) }
  exact Nat.card_congr (e.symm.trans ((equiv.subtypeEquiv (fun X => (Iff.rfl :
    win X ↔ Admissible (toData X) ∧ SquareWindows.goodNeighbours (decode (toData X))))).symm))

end NWSix

namespace NWSix
open SquareWindows OMA.S_oeis_a146126 Fast
private def Horiz (x : ℕ) (j : Fin 6) : Prop :=
  ∃ k : Fin 6, (k.val+1=j.val ∨ j.val+1=k.val) ∧ x.testBit k = x.testBit j
private instance (x : ℕ) (j : Fin 6) : Decidable (Horiz x j) := by unfold Horiz; infer_instance
private theorem badH_ok (x : Fin 64) (j : Fin 6) :
    (badH x).testBit j = false ↔ Horiz x j :=
  (by decide +kernel : ∀ (x : Fin 64) (j : Fin 6), (badH x).testBit j = false ↔ Horiz x j) x j
private theorem small_zero (v : ℕ) (hv : v<64) : v=0 ↔ ∀ j : Fin 6, v.testBit j = false := by
  constructor
  · rintro rfl; simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hj : j<6
    · exact h ⟨j,hj⟩
    · apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hv (show 2^6 ≤ 2^j from Nat.pow_le_pow_right (by decide) (by omega))
private theorem badH_lt (x : ℕ) : badH x < 64 := lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem middle_iff (x y z : Fin 64) : middleOK x y z = true ↔
    ∀ j : Fin 6, Horiz y j ∨ y.val.testBit j = x.val.testBit j ∨ y.val.testBit j = z.val.testBit j := by
  rw [middleOK,beq_iff_eq,small_zero _ ((lt_of_le_of_lt Nat.and_le_left
    (lt_of_le_of_lt Nat.and_le_left (badH_lt y))))]
  apply forall_congr'; intro j
  rw [←badH_ok]
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases (badH y).testBit j <;> cases y.val.testBit j <;> cases x.val.testBit j <;>
    cases z.val.testBit j <;> decide

private theorem edge_iff (x y : Fin 64) : edgeOK x y = true ↔
    ∀ j : Fin 6, Horiz x j ∨ x.val.testBit j = y.val.testBit j := by
  rw [edgeOK,beq_iff_eq,small_zero _ (lt_of_le_of_lt Nat.and_le_left (badH_lt x))]
  apply forall_congr'; intro j
  rw [←badH_ok]
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases (badH x).testBit j <;> cases x.val.testBit j <;> cases y.val.testBit j <;> decide

private def rowsOK (w : Fin 6 → Fin 64) : Bool :=
  edgeOK (w 0) (w 1) && middleOK (w 0) (w 1) (w 2) && middleOK (w 1) (w 2) (w 3) &&
  middleOK (w 2) (w 3) (w 4) && middleOK (w 3) (w 4) (w 5) && edgeOK (w 5) (w 4)

theorem rowsOK_iff (w : Fin 6 → Fin 64) (S : Finset (Point 6))
    (mem : ∀ i j, ((i,j)∈S) ↔ (w i).val.testBit j.val = true) :
    rowsOK w = true ↔ goodNeighbours S := by
  have eqv (i k : Fin 6) (j : Fin 6) :
      ((w i).val.testBit j.val = (w k).val.testBit j.val) ↔ ((k,j)∈S ↔ (i,j)∈S) := by
    rw [mem,mem]; cases (w i).val.testBit j.val <;> cases (w k).val.testBit j.val <;> decide
  have row (i j : Fin 6) :
      (∃ q, Adj (i,j) q ∧ (q∈S ↔ (i,j)∈S)) ↔
        Horiz (w i) j ∨ (∃ k : Fin 6, (i.val+1=k.val ∨ k.val+1=i.val) ∧
          (w i).val.testBit j.val=(w k).val.testBit j.val) := by
    constructor
    · rintro ⟨⟨u,v⟩,h,hh⟩
      rcases h with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
      · left
        refine ⟨v,ha.symm,?_⟩
        rw [mem,mem] at hh
        simpa using hh
      · exact Or.inr ⟨u,ha,(eqv _ _ _).mpr hh⟩
    · rintro (⟨v,ha,heq⟩ | ⟨k,ha,heq⟩)
      · refine ⟨(i,v),Or.inl ⟨rfl,ha.symm⟩,?_⟩
        rw [mem,mem,heq]
      · exact ⟨(k,j),Or.inr ⟨rfl,ha⟩,(eqv _ _ _).mp heq⟩
  change _ ↔ ∀ p : Point 6, _
  simp only [rowsOK,Bool.and_eq_true,middle_iff,edge_iff,Prod.forall,row]
  let W (i : Fin 6) := ∀ j : Fin 6, Horiz (w i) j ∨ ∃ k : Fin 6,
    (i.val+1=k.val ∨ k.val+1=i.val) ∧ (w i).val.testBit j.val=(w k).val.testBit j.val
  change _ ↔ ∀ i, W i
  have all : (∀ i, W i) ↔ W 0 ∧ W 1 ∧ W 2 ∧ W 3 ∧ W 4 ∧ W 5 := by
    constructor
    · intro h; exact ⟨h _,h _,h _,h _,h _,h _⟩
    · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i; fin_cases i <;> assumption
  rw [all]
  unfold W
  simp only [Fin.exists_fin_succ,Fin.val_zero,Fin.val_succ,Fin.isValue]
  norm_num
  tauto

end NWSix

namespace NWSix
open Finset SquareWindows.Compression.Northwest SquareWindows.Compression Fast
private theorem value4 (x : Four) (j : Fin 4) : bit (slice x) j = (one x j:ℤ) :=
  (by decide : ∀ (x : Four) (j : Fin 4), bit (slice x) j = (one x j:ℤ)) x j
private theorem card4 (x : Four) : (slice x).card = weight x :=
  (by decide +kernel : ∀ x : Four, (slice x).card = weight x) x
private theorem valCore (A) (E S : Fin 2 → Four) (i j : Fin 4) :
    bit (pack A E S).core (i,j) = (one (A i) j:ℤ) := by
  simpa [pack,bit] using value4 (A i) j
private theorem core_card (A) (E S : Fin 2 → Four) :
    (pack A E S).core.card = ∑ i, weight (A i) := by
  change (univ.filter (fun p : Fin 4 × Fin 4 => p.2 ∈ slice (A p.1))).card = _
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [card4]
private theorem col_card (A) (E S : Fin 2 → Four) (j : Fin 2) :
    (coreColumn (pack A E S) j).card = ∑ i, one (A i) j := by
  unfold coreColumn
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  have h : (if headIndex 2 j ∈ slice (A i) then 1 else 0 : ℤ) = (one (A i) j:ℤ) :=
    value4 _ _
  norm_cast at h
  simpa [pack] using h
private theorem row_card (A) (E S : Fin 2 → Four) (i : Fin 2) :
    (coreRow (pack A E S) i).card = weight (A (headIndex 2 i)) := by
  rw [← card4]
  congr 1
  ext j
  simp [coreRow,pack]

private def pairMask (e f : Four) (i : Fin 4) : Fin 4 :=
  ⟨line e f i,(by decide : ∀ (a b : Four) (j : Fin 4), line a b j < 4) e f i⟩

private theorem pair_bit (E : Fin 2 → Four) (i : Fin 4) (j : Fin 2) :
    one (pairMask (E 0) (E 1) i) j = one (E j) i := by
  have t : ∀ (e f : Four) (i : Fin 4) (j : Fin 2), one (pairMask e f i) j = one (![e,f] j) i := by decide +kernel
  have he : ![E 0,E 1] = E := by funext j; fin_cases j <;> rfl
  simpa only [he] using t (E 0) (E 1) i j

private def cornerNum (a : Four) (e : Fin 4) (s : Four) (j : Fin 2) : ℤ :=
  (one s j:ℤ) + one e j - one a j

private theorem corner_num (A) (E S : Fin 2 → Four) (i j : Fin 2) :
    corner (pack A E S) i j =
      cornerNum (A (headIndex 2 i)) (pairMask (E 0) (E 1) (headIndex 2 i)) (S i) j := by
  simp only [corner,cornerNum,pair_bit,valCore]
  change bit (slice (S i)) _ + bit (slice (E j)) _ - _ = _
  rw [value4,value4]

private theorem bottom_iff (a s : Four) (e : Fin 4) :
    bottomOK a e s = true ↔ ∀ j, cornerNum a e s j=0 ∨ cornerNum a e s j=1 :=
  (by decide +kernel : ∀ (a s : Four) (e : Fin 4), bottomOK a e s = true ↔
    ∀ j, cornerNum a e s j=0 ∨ cornerNum a e s j=1) a s e

private def admissibleP (A : Fin 4 → Four) (E S : Fin 2 → Four) : Prop :=
  (∑ i, weight (A i))=5 ∧ (∀ j, weight (E j) = ∑ i, one (A i) j) ∧
  (∀ i, weight (S i) = weight (A (headIndex 2 i))) ∧
  ∀ i, bottomOK (A (headIndex 2 i)) (pairMask (E 0) (E 1) (headIndex 2 i)) (S i) = true

theorem admissible_iff (A) (E S : Fin 2 → Four) :
    Admissible (pack A E S) ↔ admissibleP A E S := by
  simp only [Admissible,admissibleP,mem_powersetCard,subset_univ,true_and,core_card,col_card,
    row_card,corner_num,bottom_iff]
  change (_ ∧ (∀ j, (slice (E j)).card=_) ∧ (∀ i, (slice (S i)).card=_) ∧ _) ↔ _
  simp only [card4]

private def upper (a : Four) (e : Fin 4) : Fin 64 := ⟨a.val+16*e.val,by omega⟩
private def lowMask (a : Four) (e : Fin 4) (s : Four) : Fin 64 :=
  ⟨lower a e s,(by decide +kernel : ∀ (a : Four) (e : Fin 4) (s : Four), lower a e s < 64) a e s⟩

private theorem upper_left (a : Four) (e : Fin 4) (j : Fin 4) :
    (upper a e).val.testBit j = true ↔ (one a j:ℤ)=1 :=
  by revert a e j; decide +kernel
private theorem upper_right (a : Four) (e : Fin 4) (j : Fin 2) :
    (upper a e).val.testBit (4+j.val) = true ↔ (one e j:ℤ)=1 :=
  by revert a e j; decide +kernel
private theorem lower_left (a : Four) (e : Fin 4) (s : Four) (j : Fin 4) :
    (lowMask a e s).val.testBit j = true ↔ (one s j:ℤ)=1 :=
  by revert a e s j; decide +kernel
private theorem lower_right (a : Four) (e : Fin 4) (s : Four) (j : Fin 2)
    (h : bottomOK a e s = true) :
    (lowMask a e s).val.testBit (4+j.val) = true ↔ cornerNum a e s j=1 :=
  by revert a e s j; decide +kernel

private def rowMasks (A : Fin 4 → Four) (E S : Fin 2 → Four) : Fin 6 → Fin 64 :=
  fun k => Fin.addCases (motive:=fun _ => Fin 64) (fun i => upper (A i) (pairMask (E 0) (E 1) i))
    (fun i => lowMask (A (headIndex 2 i)) (pairMask (E 0) (E 1) (headIndex 2 i)) (S i)) k

theorem decode_rows (A) (E S : Fin 2 → Four) (h : admissibleP A E S) (i j : Fin 6) :
    (i,j) ∈ decode (pack A E S) ↔ (rowMasks A E S i).val.testBit j.val = true := by
  change (i,j) ∈ univ.filter _ ↔ _
  rw [mem_filter,and_iff_right (mem_univ _)]
  induction i using Fin.addCases (m:=4) (n:=2) with
  | left i =>
    induction j using Fin.addCases (m:=4) (n:=2) with
    | left j =>
      simpa only [entry,rowMasks,Fin.addCases_left,Fin.val_castAdd,valCore] using
        (upper_left (A i) (pairMask (E 0) (E 1) i) j).symm
    | right j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.addCases_right,Fin.val_natAdd,upper_right,pair_bit]
      exact congrArg (· = 1) (value4 (E j) i) |> Iff.of_eq
  | right i =>
    induction j using Fin.addCases (m:=4) (n:=2) with
    | left j =>
      simp only [entry,rowMasks,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,lower_left]
      exact Iff.of_eq (congrArg (· = 1) (value4 (S i) j))
    | right j =>
      simp only [entry,rowMasks,Fin.addCases_right,Fin.val_natAdd,lower_right _ _ _ _ (h.2.2.2 i),corner_num]

end NWSix

namespace NWSix
open Finset SquareWindows.Compression.Northwest Fast
private def col (a b c d j : ℕ) := one a j + one b j + one c j + one d j
private def startOK (a b c d e f : ℕ) : Bool :=
  let E := line e f
  let x0 := a + 16*E 0
  let x1 := b + 16*E 1
  let x2 := c + 16*E 2
  let x3 := d + 16*E 3
  edgeOK x0 x1 && middleOK x0 x1 x2 && middleOK x1 x2 x3
private def endCount (a b c d e f g h : ℕ) : ℕ :=
  bottom a b (c+16*line e f 2) (d+16*line e f 3) (line e f 0) (line e f 1) g h
private def success (a b c d e f g h : ℕ) : Prop :=
  weight a+weight b+weight c+weight d=5 ∧ weight e=col a b c d 0 ∧ weight f=col a b c d 1 ∧
  startOK a b c d e f = true ∧ weight g=weight a ∧ weight h=weight b ∧ endCount a b c d e f g h = 1

private theorem sum4 (f : Fin 4 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ,add_assoc]
private theorem all2 (p : Fin 2 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 := by
  constructor
  · exact fun h => ⟨h _,h _⟩
  · intro h i; fin_cases i; exact h.1; exact h.2

theorem win_iff (a b c d e f g h : Four) :
    win (a,b,c,d,e,f,g,h) ↔ success a b c d e f g h := by
  let A := ![a,b,c,d]
  let E := ![e,f]
  let S := ![g,h]
  have H : win (a,b,c,d,e,f,g,h) ↔
      admissibleP A E S ∧ rowsOK (rowMasks A E S) = true := by
    change (Admissible (pack A E S) ∧ _) ↔ _
    rw [admissible_iff]
    exact and_congr_right fun hd =>
      (rowsOK_iff _ _ (decode_rows A E S hd)).symm
  rw [H]
  simp only [admissibleP,all2,sum4,success,col,startOK,endCount,bottom,Bool.and_eq_true]
  let E0 := line e f 0
  let E1 := line e f 1
  let E2 := line e f 2
  let E3 := line e f 3
  let x0 := a.val+16*E0
  let x1 := b.val+16*E1
  let x2 := c.val+16*E2
  let x3 := d.val+16*E3
  let y0 := lower a E0 g
  let y1 := lower b E1 h
  change ((_ ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ (bottomOK a E0 g = true ∧ bottomOK b E1 h = true)) ∧
    (edgeOK x0 x1 && middleOK x0 x1 x2 && middleOK x1 x2 x3 && middleOK x2 x3 y0 &&
      middleOK x3 y0 y1 && edgeOK y1 y0) = true) ↔
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (if _ then _ else _) = 1
  split <;> simp_all only [Bool.and_eq_true,Bool.toNat_eq_one,zero_ne_one] <;> tauto

private theorem list_all (f : ℕ → ℕ) : ((List.range 16).map f).sum = ∑ i : Four, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  suffices ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ range n, f i from this 16
  intro n; induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

private theorem filtered (k : ℕ) (f : ℕ → ℕ) :
    ((masks k).map f).sum = ∑ i : Four, if weight i = k then f i else 0 := by
  rw [←list_all (fun i => if weight i = k then f i else 0)]
  unfold masks
  generalize List.range 16 = items
  induction items with
  | nil => simp
  | cons i is ih => by_cases hi : weight i = k <;> simp [hi,ih]

private theorem push {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℕ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by by_cases h : p <;> simp [h]

private theorem native_form : total =
    ∑ a : Four, ∑ b : Four, ∑ c : Four, ∑ d : Four, ∑ e : Four, ∑ f : Four, ∑ g : Four, ∑ h : Four,
      if weight a+weight b+weight c+weight d = 5 then
      if weight e=col a b c d 0 then if weight f=col a b c d 1 then
      if startOK a b c d e f then if weight g=weight a then if weight h=weight b then
        endCount a b c d e f g h else 0 else 0 else 0 else 0 else 0 else 0 := by
  simp only [total,contrib,core,top,list_all,filtered,push, startOK,endCount,col]
  rfl

private theorem end_binary (a b c d e f g h : ℕ) :
    endCount a b c d e f g h = 0 ∨ endCount a b c d e f g h = 1 := by
  unfold endCount bottom
  split
  · exact (by decide : ∀ b : Bool, b.toNat=0 ∨ b.toNat=1) _
  · simp

private theorem zeroOne_gate (A B C D E F : Prop) [Decidable A] [Decidable B]
    [Decidable C] [Decidable D] [Decidable E] [Decidable F]
    (k : ℕ) (hk : k=0 ∨ k=1) :
    (if A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ k=1 then 1 else 0) =
      (if A then if B then if C then if D then if E then if F then k else 0 else 0 else 0 else 0 else 0 else 0) := by
  split_ifs <;> tauto

open Classical in
private theorem each_cell (a b c d e f g h : Four) :
    (if win (a,b,c,d,e,f,g,h) then 1 else 0) =
      (if weight a+weight b+weight c+weight d=5 then if weight e=col a b c d 0 then
      if weight f=col a b c d 1 then if startOK a b c d e f then if weight g=weight a then
      if weight h=weight b then endCount a b c d e f g h else 0 else 0 else 0 else 0 else 0 else 0) := by
  simp only [win_iff,success]
  exact zeroOne_gate _ _ _ _ _ _ _ (end_binary _ _ _ _ _ _ _ _)

theorem width_six : OMA.S_oeis_a146126.a 6 = 9716 := by
  classical
  apply source_six_card.trans
  refine Eq.trans ?_ total_eq
  rw [native_form]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  iterate 8 (apply Finset.sum_congr rfl; intro _ _)
  exact each_cell _ _ _ _ _ _ _ _
end NWSix

namespace OMA.R_oeis_a146126_R1
open OMA.S_oeis_a146126

/-- Counts at the six initial widths below the unconditional polynomial range. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 12 → a n =
  ([43201,125064,290427,583948,1060251,1783944] : List ℕ).getD (n-7) 0

/-- Six values of the canonical board count determine its polynomial. -/
def H2 : Prop := ∀ n : ℕ, 13 ≤ n → n ≤ 18 → a n =
  ([2829619,4281852,6235203,8794216,12073419,16197324] : List ℕ).getD (n-13) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a146126.main := by
  intro lo hi
  apply ArrayAlgebra.prior_formulas ArrayAlgebra.full_tail
  intro n hl hu
  refine (SquareWindows.source_row_count (by omega : 4 ≤ n)).symm.trans ?_
  by_cases h5 : n=5
  · subst n
    exact SquareWindows.Five.count_five
  by_cases h6 : n=6
  · subst n
    exact NWSix.width_six
  by_cases hb : n ≤ 12
  · have h7 : 7 ≤ n := by omega
    rw [lo n h7 hb]
    interval_cases n <;> rfl
  · have h13 : 13 ≤ n := by omega
    rw [hi n h13 hu]
    interval_cases n <;> rfl

end OMA.R_oeis_a146126_R1
