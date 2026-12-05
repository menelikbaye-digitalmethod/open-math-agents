import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Data.Fintype.Fin

/-! Normalize the 3-secants through point 9 and classify the exterior join. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [0, 5], [3, 5],
    [1, 4, 5], [1], [2], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y, yes, only⟩ := h
  refine ⟨e.symm y, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using yes
  · intro x hx
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using only (e x) hx

private def reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19)) (M : Model) : Model :=
  fun l p => M ((Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))) l)
    ((Equiv.sumCongr t (Equiv.refl (Fin 92))) p)

private lemma valid_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (v : Valid M) : Valid (reindex e t M) := by
  rcases v with ⟨rowSizes, colSizes, rowPairs, colPairs, aSizes, bSizes, cSizes, inside, outside⟩
  let r := Equiv.sumCongr e (Equiv.refl (Fin 37 ⊕ Fin 68))
  let c := Equiv.sumCongr t (Equiv.refl (Fin 92))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (card_filter_relabel c (fun p => M (r l) p = true)).trans (rowSizes (r l))
  · intro p
    exact (card_filter_relabel r (fun l => M l (c p) = true)).trans (colSizes (c p))
  · intro l m ne
    exact unique_relabel c _ (rowPairs (r l) (r m) (fun eq => ne (r.injective eq)))
  · intro p q ne
    exact unique_relabel r _ (colPairs (c p) (c q) (fun eq => ne (c.injective eq)))
  · intro a
    exact (card_filter_relabel t (fun p => M (.inl (e a)) (.inl p) = true)).trans (aSizes (e a))
  · intro b
    exact (card_filter_relabel t (fun p => M (.inr (.inl b)) (.inl p) = true)).trans (bSizes b)
  · intro d
    exact (card_filter_relabel t (fun p => M (.inr (.inr d)) (.inl p) = true)).trans (cSizes d)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inl (t p)) = true).card = 9
    rw [card_filter_relabel e (fun a => M (.inl a) (.inl (t p)) = true)]
    exact inside (t p)
  · intro p
    change _ + 2 * (Finset.univ.filter fun a : Fin 6 => M (.inl (e a)) (.inr p) = true).card = 4
    rw [card_filter_relabel e (fun a => M (.inl a) (.inr p) = true)]
    exact outside p

private lemma fixed_reindex {D : Fin 19 → Finset (Fin 6)}
    (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm

private lemma exterior_point {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (a b : Fin 6)
    (different : a ≠ b) (missing : ∀ p, a ∈ D p → b ∉ D p) :
    ∃ q : Fin 92, A M (.inr q) = {a, b} := by
  obtain ⟨q, hits, _⟩ := valid.2.2.1 (.inl a) (.inl b) (fun eq => different (Sum.inl.inj eq))
  cases q with
  | inl p =>
    have ha : a ∈ D p := fixed p ▸ mem_A.mpr hits.1
    have hb : b ∈ D p := fixed p ▸ mem_A.mpr hits.2
    exact (missing p ha hb).elim
  | inr q =>
    have bound := valid.2.2.2.2.2.2.2.2 q
    have sub : ({a, b} : Finset (Fin 6)) ⊆ A M (.inr q) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_A.mpr hits.1
      · have eq := mem_singleton.mp hd
        subst d
        exact mem_A.mpr hits.2
    exact ⟨q, (eq_of_subset_of_card_le sub (by simp [different]; omega)).symm⟩

private lemma no_medium (M : Model) (valid : Valid M) {q : Fin 92}
    (double : (A M (.inr q)).card = 2) (b : Fin 37) : T M b (.inr q) ≠ true := by
  intro hit
  have count := valid.2.2.2.2.2.2.2.2 q
  have pos := card_pos.mpr ⟨b, mem_B.mpr hit⟩
  omega

private lemma avoid_at_center (M : Model) (valid : Valid M)
    {q : Fin 92} {p : Fin 19} {c : Fin 68}
    (hq : L M c (.inr q) = true) (hp : L M c (.inl p) = true) {a : Fin 6}
    (ha : a ∈ A M (.inr q)) : a ∉ A M (.inl p) := by
  intro both
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inr q) (.inl p) (by simp)
  have eq := (only (.inl a) ⟨mem_A.mp ha, mem_A.mp both⟩).trans
    (only (.inr (.inr c)) ⟨hq, hp⟩).symm
  cases eq

private lemma find_join (M : Model) (valid : Valid M) {x y : Fin 92}
    (different : x ≠ y) (apart : Disjoint (A M (.inr x)) (A M (.inr y)))
    (double : (A M (.inr x)).card = 2) :
    ∃ p : Fin 19, Join M x y p ∧
      Disjoint (A M (.inl p)) (A M (.inr x) ∪ A M (.inr y)) := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inr x) (.inr y) (fun eq => different (Sum.inr.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (mem_A.mpr hits.1) (mem_A.mpr hits.2)).elim
  · exact (no_medium M valid double b hits.1).elim
  · obtain ⟨p, hp⟩ := card_pos.mp (show
        0 < (univ.filter fun p : Fin 19 => L M c (.inl p) = true).card by
      rw [valid.2.2.2.2.2.2.1 c]
      decide)
    have hit := (mem_filter.mp hp).2
    refine ⟨p, ⟨c, hits.1, hits.2, hit⟩, disjoint_left.mpr ?_⟩
    intro a ha hxy
    rcases mem_union.mp hxy with hx | hy
    · exact avoid_at_center M valid hits.1 hit hx ha
    · exact avoid_at_center M valid hits.2 hit hy ha

private def Base (M : Model) : Prop :=
  Valid M ∧ ∀ p, A M (.inl p) = D p

private def Canonical (M : Model) : Prop :=
  Triple M 9 1 13 ∧ Triple M 9 3 11 ∧ Triple M 9 12 14

private def Exterior (M : Model) (x y : Fin 92) : Prop :=
  A M (.inr x) = {2, 5} ∧ A M (.inr y) = {3, 4}

-- The two heavy-line pairs have no selected intersection. Their exterior
-- intersections lie together on a 1-secant whose selected point avoids all four lines.
private lemma exterior_centers (M : Model) (base : Base M) :
    ∃ x y : Fin 92, Exterior M x y ∧ (Join M x y 0 ∨ Join M x y 10) := by
  obtain ⟨x, hx⟩ := exterior_point M base.1 base.2 2 5 (by decide) (by decide)
  obtain ⟨y, hy⟩ := exterior_point M base.1 base.2 3 4 (by decide) (by decide)
  have different : x ≠ y := by
    rintro rfl
    exact (by decide : ({2, 5} : Finset (Fin 6)) ≠ {3, 4}) (hx.symm.trans hy)
  obtain ⟨p, join, sep⟩ := find_join M base.1 different
    (by rw [hx, hy]; decide) (by rw [hx]; decide)
  have centers : ∀ p : Fin 19, Disjoint (D p) (({2, 5} : Finset (Fin 6)) ∪ {3, 4}) →
      p = 0 ∨ p = 10 := by decide
  rw [base.2, hx, hy] at sep
  refine ⟨x, y, ⟨hx, hy⟩, ?_⟩
  rcases centers p sep with rfl | rfl
  · exact Or.inl join
  · exact Or.inr join

-- Once the first two 3-secants through point 9 are pinned, the third is forced.
private lemma canonical_third (M : Model) (base : Base M)
    (first : Triple M 9 1 13) (second : Triple M 9 3 11) : Triple M 9 12 14 := by
  obtain ⟨r, hn, hp, disj9, disj12, hr⟩ := triangle M base.1 base.2 9 12 (by decide) (by decide)
  have candidates : ∀ r : Fin 19, r ≠ 9 → r ≠ 12 → Disjoint (D r) (D 9) →
      Disjoint (D r) (D 12) → r = 3 ∨ r = 13 ∨ r = 14 := by decide
  have blocked {p q : Fin 19} (ne : p ≠ 9) (neq : q ≠ 12)
      (overlap : ¬ Disjoint (D q) (D 12))
      (chosen : Triple M 9 p q) (other : Triple M 9 12 p) : False := by
    obtain ⟨b, b9, bp, bq⟩ := chosen
    obtain ⟨c, c9, c12, cp⟩ := other
    obtain ⟨_, _, only⟩ := base.1.2.2.2.1 (.inl p) (.inl 9) (fun h => ne (Sum.inl.inj h))
    have same := (only (.inr (.inl b)) ⟨bp, b9⟩).trans (only (.inr (.inl c)) ⟨cp, c9⟩).symm
    have eq : b = c := Sum.inl.inj (Sum.inr.inj same)
    subst c
    apply overlap
    apply disjoint_left.mpr
    intro a aq a12
    obtain ⟨_, _, unique⟩ := base.1.2.2.2.1 (.inl q) (.inl 12) (fun h => neq (Sum.inl.inj h))
    have conflict := (unique (.inl a) ⟨mem_A.mp (base.2 q ▸ aq), mem_A.mp (base.2 12 ▸ a12)⟩).trans
      (unique (.inr (.inl b)) ⟨bq, c12⟩).symm
    cases conflict
  rcases candidates r hn hp disj9 disj12 with rfl | rfl | rfl
  · exact (blocked (by decide) (by decide) (by decide) second hr).elim
  · obtain ⟨b, hb9, hb1, hb13⟩ := first
    exact (blocked (by decide) (by decide) (by decide)
      (show Triple M 9 13 1 from ⟨b, hb9, hb13, hb1⟩) hr).elim
  · exact hr

private def Seed (M : Model) : Prop :=
  ∀ b : Fin 37, (univ.filter fun p : Fin 9 =>
    T M b (.inl (Fin.castLE (by decide : 9 ≤ 19) p)) = true).card ≤ 2

private lemma seed_reindex (M : Model) (t : Equiv.Perm (Fin 19))
    (stable : ∀ p : Fin 9, t (Fin.castLE (by decide : 9 ≤ 19) p) = Fin.castLE (by decide) p)
    (seed : Seed M) : Seed (reindex (.refl _) t M) := by
  intro b
  change (univ.filter fun p : Fin 9 =>
    T M b (.inl (t (Fin.castLE (by decide : 9 ≤ 19) p))) = true).card ≤ 2
  simpa only [stable] using seed b

-- Swapping identical heavy-line columns leaves the seed on points 0 through 8 invariant.
private lemma normalize (M : Model) (base : Base M) (seed : Seed M) :
    ∃ N : Model, Base N ∧ Seed N ∧ Canonical N := by
  obtain ⟨u, un, up, ud, ue, first⟩ := triangle M base.1 base.2 9 3 (by decide) (by decide)
  obtain ⟨v, vn, vp, vd, ve, second⟩ := triangle M base.1 base.2 9 1 (by decide) (by decide)
  have us : ∀ u : Fin 19, u ≠ 9 → u ≠ 3 → Disjoint (D u) (D 9) →
      Disjoint (D u) (D 3) → u = 11 ∨ u = 12 := by decide
  have vs : ∀ v : Fin 19, v ≠ 9 → v ≠ 1 → Disjoint (D v) (D 9) →
      Disjoint (D v) (D 1) → v = 13 ∨ v = 14 := by decide
  have finish (t : Equiv.Perm (Fin 19))
      (preserve : ∀ p a, a ∈ D p ↔ a ∈ D (t p))
      (stable : ∀ p : Fin 9, t (Fin.castLE (by decide : 9 ≤ 19) p) = Fin.castLE (by decide) p)
      (h9 : t 9 = 9) (h3 : t 3 = 3) (h1 : t 1 = 1)
      (h11 : t 11 = u) (h13 : t 13 = v) :
      ∃ N : Model, Base N ∧ Seed N ∧ Canonical N := by
    let N := reindex (.refl _) t M
    have nb : Base N :=
      ⟨valid_reindex _ _ M base.1, fixed_reindex _ _ M base.2 preserve⟩
    have f : Triple N 9 3 11 := by
      change Triple M (t 9) (t 3) (t 11)
      rwa [h9, h3, h11]
    have s : Triple N 9 1 13 := by
      change Triple M (t 9) (t 1) (t 13)
      rwa [h9, h1, h13]
    exact ⟨N, nb, seed_reindex M t stable seed, s, f, canonical_third N nb s f⟩
  rcases us u un up ud ue with rfl | rfl <;> rcases vs v vn vp vd ve with rfl | rfl
  · exact finish (.refl _) (by decide) (by decide) rfl rfl rfl rfl rfl
  · exact finish (Equiv.swap 13 14) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact finish (Equiv.swap 11 12) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact finish (Equiv.swap 11 12 * Equiv.swap 13 14) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

private lemma anchor (M : Model) (base : Base M) :
    Triple M 6 8 0 ∨ Triple M 6 8 10 := by
  obtain ⟨r, hn, hp, ds, dt, ht⟩ := triangle M base.1 base.2 6 8 (by decide) (by decide)
  have options : ∀ r : Fin 19, r ≠ 6 → r ≠ 8 → Disjoint (D r) (D 6) →
      Disjoint (D r) (D 8) → r = 0 ∨ r = 10 := by decide
  rcases options r hn hp ds dt with rfl | rfl
  · exact Or.inl ht
  · exact Or.inr ht

private lemma anchor_no_three (M : Model) (base : Base M) (seed : Seed M) :
    Triple M 6 8 10 := by
  rcases anchor M base with h | h
  · obtain ⟨b, h6, h8, h0⟩ := h
    let S := univ.filter fun p : Fin 9 =>
      T M b (.inl (Fin.castLE (by decide : 9 ≤ 19) p)) = true
    have sub : ({6, 8, 0} : Finset (Fin 9)) ⊆ S := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
    have size : ({6, 8, 0} : Finset (Fin 9)).card = 3 := by decide
    have bound := card_le_card sub
    have cap : S.card ≤ 2 := seed b
    omega
  · exact h

def H1 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 0 → Triple M 6 8 10 → False

def H2 : Prop :=
  ∀ (M : Model) (x y : Fin 92), Base M → Seed M → Canonical M →
    Exterior M x y → Join M x y 10 → Triple M 6 8 10 → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2
  rintro ⟨M, valid, fixed, seed⟩
  have base : Base M := ⟨valid, fixed⟩
  have seedM : Seed M := seed
  obtain ⟨N, nb, ns, canon⟩ := normalize M base seedM
  obtain ⟨x, y, outside, j0 | j10⟩ := exterior_centers N nb
  · exact h1 N x y nb ns canon outside j0 (anchor_no_three N nb ns)
  · exact h2 N x y nb ns canon outside j10 (anchor_no_three N nb ns)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
