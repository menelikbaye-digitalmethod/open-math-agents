import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-! Two light rows through the exterior triple give disjoint two-edge matchings
of the interior heavy graph. Reduce to the chart with those matchings marked. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

open Finset

private abbrev Line := Fin 8 ⊕ Fin 72
private abbrev Block := Finset Line
private abbrev Support := Finset (Fin 8)
private abbrev Graph := Finset Support

private def heavyAt (x : Block) : Support := univ.filter fun i => Sum.inl i ∈ x
private def lightAt (x : Block) : Finset (Fin 72) := univ.filter fun i => Sum.inr i ∈ x
private def shadow (s : Finset Block) (r : Fin 72) : Graph :=
  (s.filter fun x => Sum.inr r ∈ x).image heavyAt

private theorem mem_heavyAt {i : Fin 8} {x : Block} :
    i ∈ heavyAt x ↔ Sum.inl i ∈ x := by simp [heavyAt]

private theorem mem_lightAt {i : Fin 72} {x : Block} :
    i ∈ lightAt x ↔ Sum.inr i ∈ x := by simp [lightAt]

private def Cover (v s c : Finset Block) : Prop :=
  v.card = 61 ∧ s ⊆ v ∧ s.card = 16 ∧ c.card = 50 ∧
  (∀ x ∈ s, (heavyAt x).card = 2 ∧ (lightAt x).card = 9) ∧
  (∀ x ∈ v, x ∉ s → 0 < (heavyAt x).card ∧ (heavyAt x).card ≤ 3 ∧
    2 * (heavyAt x).card + (lightAt x).card = 8) ∧
  (v.filter fun x => (heavyAt x).card = 3).card = 1 ∧
  (∀ i : Fin 8, (s.filter fun x => Sum.inl i ∈ x).card = 4) ∧
  (∀ i : Fin 72, (s.filter fun x => Sum.inr i ∈ x).card = 2) ∧
  (∀ k ∈ c, (heavyAt k).card = 0 ∧ (lightAt k).card = 8) ∧
  (∀ r : Line, (v.filter fun x => r ∈ x).card + (c.filter fun k => r ∈ k).card = 11) ∧
  (∀ r t : Line, r ≠ t → (v.filter fun x => r ∈ x ∧ t ∈ x).card +
    (c.filter fun k => r ∈ k ∧ t ∈ k).card = 1)

private def Interior (g : Graph) (t : Support) : Prop :=
  g.card = 16 ∧ t.card = 3 ∧
  (∀ e ∈ g, e.card = 2 ∧ (e ∩ t).card ≤ 1) ∧
  ∀ i : Fin 8, (g.filter fun e => i ∈ e).card = 4

private def MatchingOf (g : Graph) (t : Support) (m : Graph) : Prop :=
  m ⊆ g ∧ m.card = 2 ∧ (∀ e ∈ m, Disjoint e t) ∧
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f → Disjoint e f

-- In the canonical chart the two matchings alternate along 3, 5, 7, 6, 4.
private def chart : Graph :=
  {{0,3}, {0,4}, {0,5}, {0,6}, {1,3}, {1,4}, {1,5}, {1,7},
    {2,3}, {2,4}, {2,6}, {2,7}, {3,5}, {4,6}, {5,7}, {6,7}}
private def leftMatching : Graph := {{3,5}, {6,7}}
private def rightMatching : Graph := {{4,6}, {5,7}}
private def relabel (e : Equiv.Perm (Fin 8)) (s : Support) : Support := s.map e.toEmbedding

private def MarkedChart (g : Graph) (t : Support) (l r : Graph) : Prop :=
  ∃ e : Equiv.Perm (Fin 8),
    g = chart.image (relabel e) ∧ t = relabel e {0,1,2} ∧
    l = leftMatching.image (relabel e) ∧ r = rightMatching.image (relabel e)

private theorem unique_in_v {v c : Finset Block}
    (pairs : ∀ r t : Line, r ≠ t → (v.filter fun x => r ∈ x ∧ t ∈ x).card +
      (c.filter fun k => r ∈ k ∧ t ∈ k).card = 1)
    {r t : Line} (ne : r ≠ t) {x y : Block}
    (xv : x ∈ v) (yv : y ∈ v) (rx : r ∈ x) (tx : t ∈ x) (ry : r ∈ y) (ty : t ∈ y) :
    x = y := by
  have count := pairs r t ne
  have atMost : (v.filter fun z => r ∈ z ∧ t ∈ z).card ≤ 1 := by omega
  exact card_le_one.mp atMost x (mem_filter.mpr ⟨xv, rx, tx⟩) y (mem_filter.mpr ⟨yv, ry, ty⟩)

set_option maxHeartbeats 600000 in
private theorem matching_data {v s c : Finset Block} (cover : Cover v s c) :
    ∃ (q : Block) (_ : q ∈ v) (l r : Fin 72), l ≠ r ∧ Sum.inr l ∈ q ∧ Sum.inr r ∈ q ∧
      Interior (s.image heavyAt) (heavyAt q) ∧
      MatchingOf (s.image heavyAt) (heavyAt q) (shadow s l) ∧
      MatchingOf (s.image heavyAt) (heavyAt q) (shadow s r) ∧
      Disjoint (shadow s l) (shadow s r) := by
  classical
  rcases cover with ⟨_, sub, size, _, inside, outside, triples, heavy, light, _, _, pairs⟩
  have linear := @unique_in_v v c pairs
  have hasTriple : 0 < (v.filter fun x => (heavyAt x).card = 3).card := by rw [triples]; decide
  obtain ⟨q, hq⟩ := card_pos.mp hasTriple
  obtain ⟨qv, three⟩ := mem_filter.mp hq
  have qNotS : q ∉ s := fun qs => by
    have two := (inside q qs).1
    omega
  have lightTwo : (lightAt q).card = 2 := by
    have weight := (outside q qv qNotS).2.2
    omega
  obtain ⟨l, r, lr, lightPair⟩ := card_eq_two.mp lightTwo
  have lq : Sum.inr l ∈ q := mem_lightAt.mp (by rw [lightPair]; simp)
  have rq : Sum.inr r ∈ q := mem_lightAt.mp (by rw [lightPair]; simp)
  have inj : Set.InjOn heavyAt (s : Set Block) := by
    intro x xs y ys same
    have enough : 1 < (heavyAt x).card := by rw [(inside x xs).1]; decide
    obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.mp enough
    exact linear (fun eq => ij (Sum.inl.inj eq)) (sub xs) (sub ys)
      (mem_heavyAt.mp hi) (mem_heavyAt.mp hj) (mem_heavyAt.mp (same ▸ hi)) (mem_heavyAt.mp (same ▸ hj))
  have oneHeavy (x : Block) (xs : x ∈ s) : (heavyAt x ∩ heavyAt q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨ix, iq⟩ := mem_inter.mp hi
    obtain ⟨jx, jq⟩ := mem_inter.mp hj
    have same := linear (fun eq => ne (Sum.inl.inj eq)) (sub xs) qv
      (mem_heavyAt.mp ix) (mem_heavyAt.mp jx) (mem_heavyAt.mp iq) (mem_heavyAt.mp jq)
    exact qNotS (same ▸ xs)
  have degree (i : Fin 8) : ((s.image heavyAt).filter fun e => i ∈ e).card = 4 := by
    have same : (s.image heavyAt).filter (fun e => i ∈ e) =
        (s.filter fun x => Sum.inl i ∈ x).image heavyAt := by
      ext e
      constructor
      · intro he
        obtain ⟨he, hi⟩ := mem_filter.mp he
        obtain ⟨x, xs, rfl⟩ := mem_image.mp he
        exact mem_image_of_mem heavyAt (mem_filter.mpr ⟨xs, mem_heavyAt.mp hi⟩)
      · intro he
        obtain ⟨x, hx, rfl⟩ := mem_image.mp he
        obtain ⟨xs, hi⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem heavyAt xs, mem_heavyAt.mpr hi⟩
    rw [same, card_image_of_injOn (inj.mono (show
      (↑(s.filter fun x => Sum.inl i ∈ x) : Set Block) ⊆ ↑s from filter_subset _ _))]
    exact heavy i
  have interior : Interior (s.image heavyAt) (heavyAt q) := by
    refine ⟨(card_image_of_injOn inj).trans size, three, ?_, degree⟩
    intro e he
    obtain ⟨x, xs, rfl⟩ := mem_image.mp he
    exact ⟨(inside x xs).1, oneHeavy x xs⟩
  have support (z : Fin 72) (zq : Sum.inr z ∈ q) :
      MatchingOf (s.image heavyAt) (heavyAt q) (shadow s z) := by
    refine ⟨image_subset_image (filter_subset _ _), ?_, ?_, ?_⟩
    · unfold shadow
      rw [card_image_of_injOn (inj.mono (show
        (↑(s.filter fun x => Sum.inr z ∈ x) : Set Block) ⊆ ↑s from filter_subset _ _))]
      exact light z
    · intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      obtain ⟨xs, zx⟩ := mem_filter.mp hx
      apply disjoint_left.mpr
      intro i ix iq
      have same := linear (by simp : (Sum.inl i : Line) ≠ Sum.inr z) (sub xs) qv
        (mem_heavyAt.mp ix) zx (mem_heavyAt.mp iq) zq
      exact qNotS (same ▸ xs)
    · intro e he f hf ef
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hf
      obtain ⟨xs, zx⟩ := mem_filter.mp hx
      obtain ⟨ys, zy⟩ := mem_filter.mp hy
      apply disjoint_left.mpr
      intro i ix iy
      have same := linear (by simp : (Sum.inl i : Line) ≠ Sum.inr z) (sub xs) (sub ys)
        (mem_heavyAt.mp ix) zx (mem_heavyAt.mp iy) zy
      exact ef (congrArg heavyAt same)
  have apart : Disjoint (shadow s l) (shadow s r) := by
    apply disjoint_left.mpr
    intro e el er
    obtain ⟨x, hx, ex⟩ := mem_image.mp el
    obtain ⟨y, hy, ey⟩ := mem_image.mp er
    obtain ⟨xs, lx⟩ := mem_filter.mp hx
    obtain ⟨ys, ry⟩ := mem_filter.mp hy
    have xy := inj xs ys (ex.trans ey.symm)
    have same := linear (fun eq => lr (Sum.inr.inj eq)) (sub xs) qv lx (xy.symm ▸ ry) lq rq
    exact qNotS (same ▸ xs)
  exact ⟨q, qv, l, r, lr, lq, rq, interior, support l lq, support r rq, apart⟩

/-- Classify the interior heavy graph together with its marked triple and its two ordered matchings. -/
def H1 : Prop :=
  ∀ (g : Graph) (t : Support) (l r : Graph), Interior g t →
    MatchingOf g t l → MatchingOf g t r → Disjoint l r → MarkedChart g t l r

/-- Refute the cover with the interior chart and the two light rows at the triple fixed. -/
def H2 : Prop :=
  ¬ ∃ (v s c : Finset Block), Cover v s c ∧
    ∃ (q : Block) (_ : q ∈ v) (l r : Fin 72), l ≠ r ∧ Sum.inr l ∈ q ∧ Sum.inr r ∈ q ∧
      MarkedChart (s.image heavyAt) (heavyAt q) (shadow s l) (shadow s r)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2.H2 := by
  intro classify noCover
  change ¬ ∃ v s c, Cover v s c
  rintro ⟨v, s, c, cover⟩
  obtain ⟨q, qv, l, r, lr, lq, rq, interior, left, right, apart⟩ := matching_data cover
  exact noCover ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, classify _ _ _ _ interior left right apart⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
