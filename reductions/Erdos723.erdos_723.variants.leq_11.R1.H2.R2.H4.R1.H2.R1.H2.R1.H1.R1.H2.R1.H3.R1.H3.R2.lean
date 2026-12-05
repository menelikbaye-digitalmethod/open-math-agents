import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R2. 
Symmetry reduction of weight-19 layout 14 (Excludes 14 15, MathCheck case 33):
uses the order-8 automorphism group to collapse the 9 (Join center, p3-matching) pairs
into 4 canonical orbits (Join in {13, 18} x 2 matching orbits).
-/
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R2

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1],[0,2],[1,2],[0,3],[1,3],[0,4],[2,4],[3,4],
     [1,5],[2,3,5],[4,5],[0],[1],[2],[3],[4],[5],[5],[]] :
    List (List (Fin 6)))[p.val]!).toFinset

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

private def Exterior (M : Model) (x y : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4}

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma exterior_point (M : Model) (valid : Valid M)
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

private lemma triangle (M : Model) (valid : Valid M)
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

private lemma conflict (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) {a b c : Fin 19}
    (h1 : Triple M 9 a c) (h2 : Triple M 9 b c)
    (c9 : c ≠ 9) (ab : a ≠ b) (overlap : ¬ Disjoint (D a) (D b)) : False := by
  obtain ⟨u, u9, ua, uc⟩ := h1
  obtain ⟨v, v9, vb, vc⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl 9) (.inl c) (fun h => c9 (Sum.inl.inj h).symm)
  have eq : u = v := by
    exact Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl u)) ⟨u9,uc⟩).trans
      (only (.inr (.inl v)) ⟨v9,vc⟩).symm))
  subst v
  apply overlap
  apply disjoint_left.mpr
  intro d da db
  obtain ⟨_, _, unique⟩ := valid.2.2.2.1 (.inl a) (.inl b) (fun eq => ab (Sum.inl.inj eq))
  have eq := (unique (.inl d) ⟨mem_A.mp (fixed a ▸ da), mem_A.mp (fixed b ▸ db)⟩).trans
    (unique (.inr (.inl u)) ⟨ua,vb⟩).symm
  cases eq

private def Match1 (M : Model) : Prop :=
  Triple M 9 0 15 ∧ Triple M 9 5 12 ∧ Triple M 9 11 18

private def Match2 (M : Model) : Prop :=
  Triple M 9 0 15 ∧ Triple M 9 5 18 ∧ Triple M 9 11 12

private def Match3 (M : Model) : Prop :=
  Triple M 9 0 18 ∧ Triple M 9 5 12 ∧ Triple M 9 11 15

private lemma matching_cases (M : Model) (v : Valid M) (fixed : ∀ p, A M (.inl p) = D p) :
    Match1 M ∨ Match2 M ∨ Match3 M := by
  obtain ⟨a, a9, a0, sa9, sa0, ta⟩ := triangle M v fixed 9 0 (by decide) (by decide)
  obtain ⟨b, b9, b5, sb9, sb5, tb⟩ := triangle M v fixed 9 5 (by decide) (by decide)
  obtain ⟨c, c9, c11, sc9, sc11, tc⟩ := triangle M v fixed 9 11 (by decide) (by decide)
  have ca : a = 15 ∨ a = 18 := by
    have h : ∀ r : Fin 19, r ≠ 9 → r ≠ 0 → Disjoint (D r) (D 9) →
        Disjoint (D r) (D 0) → r = 15 ∨ r = 18 := by decide
    exact h a a9 a0 sa9 sa0
  have cb : b = 12 ∨ b = 18 := by
    have h : ∀ r : Fin 19, r ≠ 9 → r ≠ 5 → Disjoint (D r) (D 9) →
        Disjoint (D r) (D 5) → r = 12 ∨ r = 18 := by decide
    exact h b b9 b5 sb9 sb5
  have cc : c = 12 ∨ c = 15 ∨ c = 18 := by
    have h : ∀ r : Fin 19, r ≠ 9 → r ≠ 11 → Disjoint (D r) (D 9) →
        Disjoint (D r) (D 11) → r = 12 ∨ r = 15 ∨ r = 18 := by decide
    exact h c c9 c11 sc9 sc11
  rcases ca with rfl | rfl <;> rcases cb with rfl | rfl <;>
    rcases cc with rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨ta,tb,tc⟩
    | exact Or.inr (Or.inl ⟨ta,tb,tc⟩)
    | exact Or.inr (Or.inr ⟨ta,tb,tc⟩)
    | exact (conflict M v fixed ta tc (by decide) (by decide) (by decide)).elim
    | exact (conflict M v fixed tb tc (by decide) (by decide) (by decide)).elim
    | exact (conflict M v fixed ta tb (by decide) (by decide) (by decide)).elim

private lemma card_filter_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

private lemma unique_relabel {X Y : Type} (e : X ≃ Y) (P : Y → Prop)
    (h : ∃! y, P y) : ∃! x, P (e x) := by
  obtain ⟨y,yes,only⟩ := h
  refine ⟨e.symm y,?_ ,?_⟩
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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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

private lemma fixed_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (fixed : ∀ p, A M (.inl p) = D p)
    (automorphism : ∀ p a, a ∈ D p ↔ e a ∈ D (t p)) :
    ∀ p, A (reindex e t M) (.inl p) = D p := by
  intro p
  ext a
  rw [mem_A]
  change M (.inl (e a)) (.inl (t p)) = true ↔ a ∈ D p
  rw [← mem_A, fixed]
  exact (automorphism p a).symm

private def e23 : Equiv.Perm (Fin 6) := Equiv.swap 2 3
private def t23 : Equiv.Perm (Fin 19) :=
  Equiv.swap 1 3 * Equiv.swap 2 4 * Equiv.swap 6 7 * Equiv.swap 13 14
private def e14 : Equiv.Perm (Fin 6) := Equiv.swap 1 4
private def t14 : Equiv.Perm (Fin 19) :=
  Equiv.swap 0 5 * Equiv.swap 2 6 * Equiv.swap 4 7 * Equiv.swap 8 10 * Equiv.swap 12 15

private lemma auto23 : ∀ p a, a ∈ D p ↔ e23 a ∈ D (t23 p) := by decide
private lemma auto14 : ∀ p a, a ∈ D p ↔ e14 a ∈ D (t14 p) := by decide

private lemma exterior_reindex (e : Equiv.Perm (Fin 6)) (t : Equiv.Perm (Fin 19))
    (M : Model) (x y : Fin 92) (ext : Exterior M x y)
    (preserve : ∀ a, (e a ∈ ({0,5} : Finset (Fin 6)) ↔ a ∈ ({0,5} : Finset (Fin 6))) ∧
      (e a ∈ ({1,4} : Finset (Fin 6)) ↔ a ∈ ({1,4} : Finset (Fin 6)))) :
    Exterior (reindex e t M) x y := by
  constructor
  · ext a
    rw [mem_A]
    change M (.inl (e a)) (.inr x) = true ↔ a ∈ ({0,5} : Finset (Fin 6))
    rw [← mem_A, ext.1]
    exact (preserve a).1
  · ext a
    rw [mem_A]
    change M (.inl (e a)) (.inr y) = true ↔ a ∈ ({1,4} : Finset (Fin 6))
    rw [← mem_A, ext.2]
    exact (preserve a).2

private def Base (M : Model) (x y : Fin 92) : Prop :=
  Valid M ∧ (∀ p, A M (.inl p) = D p) ∧ Exterior M x y

private lemma base23 (M : Model) (x y : Fin 92) (base : Base M x y) :
    Base (reindex e23 t23 M) x y :=
  ⟨valid_reindex e23 t23 M base.1, fixed_reindex e23 t23 M base.2.1 auto23,
    exterior_reindex e23 t23 M x y base.2.2 (by decide)⟩

private lemma base14 (M : Model) (x y : Fin 92) (base : Base M x y) :
    Base (reindex e14 t14 M) x y :=
  ⟨valid_reindex e14 t14 M base.1, fixed_reindex e14 t14 M base.2.1 auto14,
    exterior_reindex e14 t14 M x y base.2.2 (by decide)⟩

private lemma reduced
    (h1 : ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 13 → Match1 M → False)
    (h2 : ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 13 → Match2 M → False)
    (h3 : ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 18 → Match1 M → False)
    (h4 : ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 18 → Match2 M → False)
    (M : Model) (x y : Fin 92) (base : Base M x y)
    (join : Join M x y 13 ∨ Join M x y 14 ∨ Join M x y 18)
    (mat : Match1 M ∨ Match2 M) : False := by
  rcases join with j | j | j
  · rcases mat with m | m
    · exact h1 M x y base j m
    · exact h2 M x y base j m
  · have nj : Join (reindex e23 t23 M) x y 13 := by
      change Join M x y 14
      exact j
    rcases mat with m | m
    · have nm : Match1 (reindex e23 t23 M) := by
        change Match1 M
        exact m
      exact h1 _ x y (base23 M x y base) nj nm
    · have nm : Match2 (reindex e23 t23 M) := by
        change Match2 M
        exact m
      exact h2 _ x y (base23 M x y base) nj nm
  · rcases mat with m | m
    · exact h3 M x y base j m
    · exact h4 M x y base j m

private lemma center (M : Model) (v : Valid M) (fixed : ∀ p, A M (.inl p) = D p)
    (x y : Fin 92) (ext : Exterior M x y) :
    Join M x y 13 ∨ Join M x y 14 ∨ Join M x y 18 := by
  have ne : x ≠ y := by
    rintro rfl
    have impossible : ({0,5} : Finset (Fin 6)) = {1,4} := ext.1.symm.trans ext.2
    exact (by decide : ({0,5} : Finset (Fin 6)) ≠ {1,4}) impossible
  obtain ⟨p, j, sep⟩ := find_join M v ne
    (by simpa only [ext.1, ext.2] using (show Disjoint ({0,5} : Finset (Fin 6)) {1,4} by decide))
    (by rw [ext.1]; decide)
  have test : ∀ p : Fin 19, Disjoint (D p) (({0,5} : Finset (Fin 6)) ∪ {1,4}) →
      p = 13 ∨ p = 14 ∨ p = 18 := by decide
  have select := test p (by simpa only [fixed p, ext.1, ext.2] using sep)
  rcases select with rfl | rfl | rfl
  · exact Or.inl j
  · exact Or.inr (Or.inl j)
  · exact Or.inr (Or.inr j)

def H1 : Prop := ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 13 → Match1 M → False
def H2 : Prop := ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 13 → Match2 M → False
def H3 : Prop := ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 18 → Match1 M → False
def H4 : Prop := ∀ (M : Model) (x y : Fin 92), Base M x y → Join M x y 18 → Match2 M → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  change ∀ i : Fin 18, 14 ≤ i.val → i.val < 15 → _
  intro i lo hi
  have eq : i = 14 := Fin.ext (by omega)
  subst i
  rintro ⟨M, v, columns⟩
  have fixed (p : Fin 19) : A M (.inl p) = D p := by
    fin_cases p <;> exact columns _
  obtain ⟨x, hx⟩ := exterior_point M v fixed 0 5 (by decide) (by decide)
  obtain ⟨y, hy⟩ := exterior_point M v fixed 1 4 (by decide) (by decide)
  have base : Base M x y := ⟨v, fixed, hx, hy⟩
  have join := center M v fixed x y base.2.2
  rcases matching_cases M v fixed with m | m | m
  · exact reduced h1 h2 h3 h4 M x y base join (Or.inl m)
  · exact reduced h1 h2 h3 h4 M x y base join (Or.inr m)
  · have nm : Match2 (reindex e14 t14 M) := by
      rcases m with ⟨a,b,c⟩
      constructor
      · change Triple M 9 5 12
        exact b
      constructor
      · change Triple M 9 0 18
        exact a
      · change Triple M 9 11 15
        exact c
    have nj : Join (reindex e14 t14 M) x y 13 ∨
        Join (reindex e14 t14 M) x y 14 ∨ Join (reindex e14 t14 M) x y 18 := by
      change Join M x y 13 ∨ Join M x y 14 ∨ Join M x y 18
      exact join
    exact reduced h1 h2 h3 h4 _ x y (base14 M x y base) nj (Or.inr nm)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R2

