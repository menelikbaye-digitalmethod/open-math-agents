import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
In layout one, the three three-secants through point 9 are forced, the three
missing pairs of five-secants meet at exterior double-points with no
three-secants, and the remaining four three-secants through point 0 match
{8, 16, 17, 18} with {5, 13, 14, 15}. Breaking the fiber symmetries on
{14, 15} and {16, 17, 18} reduces layout one to two canonical configurations
for the five three-secants through point 0.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
     [0], [1], [2], [3], [4], [4], [5], [5], [5]] :
    List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))
private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))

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

private def HasTriple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private def Forced9 (M : Model) : Prop :=
  HasTriple M 0 9 12 ∧ HasTriple M 1 9 11 ∧ HasTriple M 2 9 10

private def Join (M : Model) (x y : Fin 92) (p : Fin 19) : Prop :=
  ∃ c : Fin 68, L M c (.inr x) = true ∧ L M c (.inr y) = true ∧ L M c (.inl p) = true

private def Exterior (M : Model) (x y z : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 5} ∧ A M (.inr z) = {2, 4} ∧
  (∃ p ∈ ({4, 11, 13} : Finset (Fin 19)), Join M x z p) ∧
  (∃ q ∈ ({3, 10, 13} : Finset (Fin 19)), Join M y z q)

private def Star0Case1 (M : Model) : Prop :=
  HasTriple M 0 5 16 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 14 17 ∧ HasTriple M 0 15 18

private def Star0Case2 (M : Model) : Prop :=
  HasTriple M 0 5 16 ∧ HasTriple M 0 8 14 ∧ HasTriple M 0 13 17 ∧ HasTriple M 0 15 18

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma mem_B {M : Model} {p : Points} {b : Fin 37} :
    b ∈ B M p ↔ T M b p = true := by simp [B]

private lemma count_equiv {α : Type} [Fintype α] (e : α ≃ α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun a => P (e a)).card = (univ.filter P).card := by
  classical
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

private lemma relabel_valid (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (c : Equiv.Perm (Fin 19))
    (pres : ∀ p, D (c p) = D p) :
    let N : Model := fun l p => M l (Equiv.sumCongr c (Equiv.refl (Fin 92)) p)
    Valid N ∧ ∀ p, A N (.inl p) = D p := by
  intro N
  let ec : Points ≃ Points := Equiv.sumCongr c (Equiv.refl (Fin 92))
  have hN_inl : ∀ l (p : Fin 19), N l (.inl p) = M l (.inl (c p)) := fun _ _ => rfl
  have hN_inr : ∀ l (q : Fin 92), N l (.inr q) = M l (.inr q) := fun _ _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l
    change (univ.filter fun p => M l (ec p) = true).card = 11
    rw [count_equiv ec (fun p => M l p = true)]
    exact valid.1 l
  · intro p
    exact valid.2.1 (ec p)
  · intro l m hlm
    obtain ⟨p, hp, hu⟩ := valid.2.2.1 l m hlm
    refine ⟨ec.symm p, ?_, ?_⟩
    · change M l (ec (ec.symm p)) = true ∧ M m (ec (ec.symm p)) = true
      simpa only [Equiv.apply_symm_apply] using hp
    · intro q hq
      apply ec.injective
      rw [Equiv.apply_symm_apply]
      exact hu (ec q) hq
  · intro p q hpq
    exact valid.2.2.2.1 (ec p) (ec q) (fun h => hpq (ec.injective h))
  · intro a
    change (univ.filter fun p : Fin 19 => M (.inl a) (.inl (c p)) = true).card = 5
    rw [count_equiv c (fun p => M (.inl a) (.inl p) = true)]
    exact valid.2.2.2.2.1 a
  · intro b
    change (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl (c p)) = true).card = 3
    rw [count_equiv c (fun p => M (.inr (.inl b)) (.inl p) = true)]
    exact valid.2.2.2.2.2.1 b
  · intro k
    change (univ.filter fun p : Fin 19 => M (.inr (.inr k)) (.inl (c p)) = true).card = 1
    rw [count_equiv c (fun p => M (.inr (.inr k)) (.inl p) = true)]
    exact valid.2.2.2.2.2.2.1 k
  · intro p
    exact valid.2.2.2.2.2.2.2.1 (c p)
  · intro q
    exact valid.2.2.2.2.2.2.2.2 q
  · intro p
    have hA : A N (.inl p) = A M (.inl (c p)) := by
      ext a
      simp [A, hN_inl]
    rw [hA, fixed (c p), pres p]

private lemma pair_on_B (M : Model) (valid : Valid M) (fixed : ∀ p, A M (.inl p) = D p)
    {p q : Fin 19} (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧
      ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ T M b (.inl r) = true ∧
        Disjoint (D r) (D p) ∧ Disjoint (D r) (D q) := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ r ∈ S, r ≠ p ∧ r ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨r, hr, rp, rq⟩ := sub
    have rh := (mem_filter.mp hr).2
    have sep (t : Fin 19) (ne : r ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D r) (D t) := by
      apply disjoint_left.mpr
      intro d hdr hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl r) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed r ▸ hdr), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨rh, ht⟩).symm
      cases eq
    exact ⟨b, hits.1, hits.2, r, rp, rq, rh, sep p rp hits.1, sep q rq hits.2⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private lemma forced_triple (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q r : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q))
    (third : ∀ s : Fin 19, s ≠ p → s ≠ q →
      Disjoint (D s) (D p) → Disjoint (D s) (D q) → s = r) :
    HasTriple M p q r := by
  obtain ⟨b, hp, hq, s, sp, sq, hs, dp, dq⟩ := pair_on_B M valid fixed neq apart
  have sr := third s sp sq dp dq
  exact ⟨b, hp, hq, sr ▸ hs⟩

private lemma b_line_disj (M : Model) (valid : Valid M) (fixed : ∀ p, A M (.inl p) = D p)
    {b : Fin 37} {p q : Fin 19} (neq : p ≠ q)
    (hp : T M b (.inl p) = true) (hq : T M b (.inl q) = true) :
    Disjoint (D p) (D q) := by
  apply disjoint_left.mpr
  intro d hdp hdq
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  have eq := (only (.inl d) ⟨mem_A.mp (fixed p ▸ hdp), mem_A.mp (fixed q ▸ hdq)⟩).trans
    (only (.inr (.inl b)) ⟨hp, hq⟩).symm
  cases eq

private lemma b_line_unique (M : Model) (valid : Valid M)
    {b1 b2 : Fin 37} {p q : Fin 19} (neq : p ≠ q)
    (h1p : T M b1 (.inl p) = true) (h1q : T M b1 (.inl q) = true)
    (h2p : T M b2 (.inl p) = true) (h2q : T M b2 (.inl q) = true) :
    b1 = b2 := by
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  have eq := (only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm
  exact Sum.inl.inj (Sum.inr.inj eq)

private lemma b_line_third_eq (M : Model) (valid : Valid M)
    {b : Fin 37} {p q r s : Fin 19}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : T M b (.inl p) = true) (hq : T M b (.inl q) = true)
    (hr : T M b (.inl r) = true) (hs : T M b (.inl s) = true) :
    s = p ∨ s = q ∨ s = r := by
  let S := univ.filter fun x : Fin 19 => T M b (.inl x) = true
  have hS3 : S.card = 3 := valid.2.2.2.2.2.1 b
  have hsub : ({p, q, r} : Finset (Fin 19)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
  have hc3 : ({p, q, r} : Finset (Fin 19)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpr]), card_insert_of_notMem (by simp [hqr]), card_singleton]
  have heq : ({p, q, r} : Finset (Fin 19)) = S := eq_of_subset_of_card_le hsub (by omega)
  have hmem : s ∈ ({p, q, r} : Finset (Fin 19)) := heq.symm ▸ mem_filter.mpr ⟨mem_univ _, hs⟩
  simpa only [mem_insert, mem_singleton] using hmem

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

private lemma build_exterior (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) :
    ∃ x y z : Fin 92, Exterior M x y z := by
  obtain ⟨x, hx⟩ := exterior_point M valid fixed 0 5 (by decide) (by decide)
  obtain ⟨y, hy⟩ := exterior_point M valid fixed 1 5 (by decide) (by decide)
  obtain ⟨z, hz⟩ := exterior_point M valid fixed 2 4 (by decide) (by decide)
  have hxz_ne : x ≠ z := by
    rintro rfl
    have := hx.symm.trans hz
    exact absurd this (by decide)
  have hyz_ne : y ≠ z := by
    rintro rfl
    have := hy.symm.trans hz
    exact absurd this (by decide)
  obtain ⟨p, hp, xp⟩ := find_join M valid hxz_ne
    (by simpa only [hx, hz] using (by decide : Disjoint ({0, 5} : Finset (Fin 6)) {2, 4}))
    (by simp [hx])
  obtain ⟨q, hq, yq⟩ := find_join M valid hyz_ne
    (by simpa only [hy, hz] using (by decide : Disjoint ({1, 5} : Finset (Fin 6)) {2, 4}))
    (by simp [hy])
  have test1 : ∀ r : Fin 19, Disjoint (D r) (({0, 5} : Finset (Fin 6)) ∪ {2, 4}) →
      r ∈ ({4, 11, 13} : Finset (Fin 19)) := by decide
  have test2 : ∀ r : Fin 19, Disjoint (D r) (({1, 5} : Finset (Fin 6)) ∪ {2, 4}) →
      r ∈ ({3, 10, 13} : Finset (Fin 19)) := by decide
  refine ⟨x, y, z, hx, hy, hz, ?_, ?_⟩
  · exact ⟨p, test1 p (by simpa only [fixed p, hx, hz] using xp), hp⟩
  · exact ⟨q, test2 q (by simpa only [fixed q, hy, hz] using yq), hq⟩

private lemma build_forced9 (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) : Forced9 M :=
  ⟨forced_triple M valid fixed 0 9 12 (by decide) (by decide) (by decide),
   forced_triple M valid fixed 1 9 11 (by decide) (by decide) (by decide),
   forced_triple M valid fixed 2 9 10 (by decide) (by decide) (by decide)⟩

private lemma classify_star0 (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) :
    ∃ r5 r8 r14 r15 r13 : Fin 19,
      r5 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧
      r8 ∈ ({13, 14, 15} : Finset (Fin 19)) ∧
      ((r8 = 13 ∧ r14 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧ r15 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧
          r5 ≠ r14 ∧ r5 ≠ r15 ∧ r14 ≠ r15 ∧
          HasTriple M 0 5 r5 ∧ HasTriple M 0 8 13 ∧ HasTriple M 0 14 r14 ∧ HasTriple M 0 15 r15) ∨
       (r8 = 14 ∧ r13 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧ r15 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧
          r5 ≠ r13 ∧ r5 ≠ r15 ∧ r13 ≠ r15 ∧
          HasTriple M 0 5 r5 ∧ HasTriple M 0 8 14 ∧ HasTriple M 0 13 r13 ∧ HasTriple M 0 15 r15) ∨
       (r8 = 15 ∧ r13 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧ r14 ∈ ({16, 17, 18} : Finset (Fin 19)) ∧
          r5 ≠ r13 ∧ r5 ≠ r14 ∧ r13 ≠ r14 ∧
          HasTriple M 0 5 r5 ∧ HasTriple M 0 8 15 ∧ HasTriple M 0 13 r13 ∧ HasTriple M 0 14 r14)) := by
  have hB0 : (B M (.inl 0)).card = 5 := by
    have h9 := valid.2.2.2.2.2.2.2.1 0
    have hA0 : (A M (.inl 0)).card = 2 := by rw [fixed 0]; decide
    omega
  obtain ⟨b9, h9_0, h9_9, h9_12⟩ := forced_triple M valid fixed 0 9 12 (by decide) (by decide) (by decide)
  obtain ⟨b8, h8_0, h8_8, r8, hr8_0, hr8_8, h8_r8, hd8_0, hd8_8⟩ :=
    pair_on_B M valid fixed (p := 0) (q := 8) (by decide) (by decide)
  obtain ⟨b16, h16_0, h16_16, _⟩ := pair_on_B M valid fixed (p := 0) (q := 16) (by decide) (by decide)
  obtain ⟨b17, h17_0, h17_17, _⟩ := pair_on_B M valid fixed (p := 0) (q := 17) (by decide) (by decide)
  obtain ⟨b18, h18_0, h18_18, _⟩ := pair_on_B M valid fixed (p := 0) (q := 18) (by decide) (by decide)
  -- Show b9, b8, b16, b17, b18 are pairwise distinct since 5 is in D 9, D 8, D 16, D 17, D 18!
  have ne_of_5 {x y : Fin 19} {bx by_ : Fin 37} (hxy : x ≠ y)
      (hx5 : (5 : Fin 6) ∈ D x) (hy5 : (5 : Fin 6) ∈ D y)
      (hbx : T M bx (.inl x) = true) (hby : T M by_ (.inl y) = true) : bx ≠ by_ := by
    intro heq
    subst heq
    have hd := b_line_disj M valid fixed hxy hbx hby
    exact disjoint_left.mp hd hx5 hy5
  have h9_8 : b9 ≠ b8 := ne_of_5 (by decide) (by decide) (by decide) h9_9 h8_8
  have h9_16 : b9 ≠ b16 := ne_of_5 (by decide) (by decide) (by decide) h9_9 h16_16
  have h9_17 : b9 ≠ b17 := ne_of_5 (by decide) (by decide) (by decide) h9_9 h17_17
  have h9_18 : b9 ≠ b18 := ne_of_5 (by decide) (by decide) (by decide) h9_9 h18_18
  have h8_16 : b8 ≠ b16 := ne_of_5 (by decide) (by decide) (by decide) h8_8 h16_16
  have h8_17 : b8 ≠ b17 := ne_of_5 (by decide) (by decide) (by decide) h8_8 h17_17
  have h8_18 : b8 ≠ b18 := ne_of_5 (by decide) (by decide) (by decide) h8_8 h18_18
  have h16_17 : b16 ≠ b17 := ne_of_5 (by decide) (by decide) (by decide) h16_16 h17_17
  have h16_18 : b16 ≠ b18 := ne_of_5 (by decide) (by decide) (by decide) h16_16 h18_18
  have h17_18 : b17 ≠ b18 := ne_of_5 (by decide) (by decide) (by decide) h17_17 h18_18
  have hStar : ({b9, b8, b16, b17, b18} : Finset (Fin 37)) = B M (.inl 0) := by
    apply eq_of_subset_of_card_le
    · intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact mem_B.mpr (by assumption)
    · rw [card_insert_of_notMem (by simp [h9_8, h9_16, h9_17, h9_18]),
          card_insert_of_notMem (by simp [h8_16, h8_17, h8_18]),
          card_insert_of_notMem (by simp [h16_17, h16_18]),
          card_insert_of_notMem (by simp [h17_18]),
          card_singleton, hB0]
  have b_in_star {b : Fin 37} (h0 : T M b (.inl 0) = true) :
      b = b9 ∨ b = b8 ∨ b = b16 ∨ b = b17 ∨ b = b18 := by
    have hm : b ∈ ({b9, b8, b16, b17, b18} : Finset (Fin 37)) := hStar.symm ▸ mem_B.mpr h0
    simpa only [mem_insert, mem_singleton] using hm
  have hr8_mem : r8 ∈ ({13, 14, 15} : Finset (Fin 19)) := by
    have hdec : ∀ s : Fin 19, s ≠ 0 → s ≠ 8 → Disjoint (D s) (D 0) → Disjoint (D s) (D 8) →
        s ∈ ({13, 14, 15} : Finset (Fin 19)) := by decide
    exact hdec r8 hr8_0 hr8_8 hd8_0 hd8_8
  -- Helper: any q in {5, 13, 14, 15} with q ≠ r8 must lie on b16, b17, or b18!
  have on_161718 (q : Fin 19) (hq : q ∈ ({5, 13, 14, 15} : Finset (Fin 19))) (hqr8 : q ≠ r8) :
      T M b16 (.inl q) = true ∨ T M b17 (.inl q) = true ∨ T M b18 (.inl q) = true := by
    have hq0 : q ≠ 0 := by
      have : ∀ x : Fin 19, x ∈ ({5, 13, 14, 15} : Finset (Fin 19)) → x ≠ 0 := by decide
      exact this q hq
    have hqd : Disjoint (D 0) (D q) := by
      have : ∀ x : Fin 19, x ∈ ({5, 13, 14, 15} : Finset (Fin 19)) → Disjoint (D 0) (D x) := by decide
      exact this q hq
    obtain ⟨bq, hbq0, hbqq, _⟩ := pair_on_B M valid fixed hq0.symm hqd
    rcases b_in_star hbq0 with rfl | rfl | rfl | rfl | rfl
    · rcases b_line_third_eq M valid (by decide) (by decide) (by decide) h9_0 h9_9 h9_12 hbqq with rfl | rfl | rfl <;>
        exact absurd hq (by decide)
    · rcases b_line_third_eq M valid (by decide) hr8_0.symm hr8_8.symm h8_0 h8_8 h8_r8 hbqq with rfl | rfl | h_eq
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact (hqr8 h_eq).elim
    · exact Or.inl hbqq
    · exact Or.inr (Or.inl hbqq)
    · exact Or.inr (Or.inr hbqq)
  -- Helper: distinct points in {5, 13, 14, 15} cannot lie on the same b in {b16, b17, b18}!
  have not_same_b (b : Fin 37) (t : Fin 19) (ht : t ∈ ({16, 17, 18} : Finset (Fin 19)))
      (hb0 : T M b (.inl 0) = true) (hbt : T M b (.inl t) = true)
      {x y : Fin 19} (hx : x ∈ ({5, 13, 14, 15} : Finset (Fin 19)))
      (hy : y ∈ ({5, 13, 14, 15} : Finset (Fin 19))) (hxy : x ≠ y)
      (hbx : T M b (.inl x) = true) (hby : T M b (.inl y) = true) : False := by
    have h0t : (0 : Fin 19) ≠ t := by
      have : ∀ u : Fin 19, u ∈ ({16, 17, 18} : Finset (Fin 19)) → (0 : Fin 19) ≠ u := by decide
      exact this t ht
    have h0x : (0 : Fin 19) ≠ x := by
      have : ∀ u : Fin 19, u ∈ ({5, 13, 14, 15} : Finset (Fin 19)) → (0 : Fin 19) ≠ u := by decide
      exact this x hx
    have htx : t ≠ x := by
      have : ∀ u v : Fin 19, u ∈ ({16, 17, 18} : Finset (Fin 19)) →
          v ∈ ({5, 13, 14, 15} : Finset (Fin 19)) → u ≠ v := by decide
      exact this t x ht hx
    rcases b_line_third_eq M valid h0t h0x htx hb0 hbt hbx hby with rfl | rfl | rfl
    · exact absurd hy (by decide)
    · have : ∀ u v : Fin 19, u ∈ ({16, 17, 18} : Finset (Fin 19)) →
          v ∈ ({5, 13, 14, 15} : Finset (Fin 19)) → u ≠ v := by decide
      exact this y y ht hy rfl
    · exact hxy rfl
  -- Now extract r5 for 5 (since 5 ≠ r8 as r8 ∈ {13, 14, 15})!
  have h5_ne_r8 : (5 : Fin 19) ≠ r8 := by
    intro h
    rw [← h] at hr8_mem
    exact absurd hr8_mem (by decide)
  -- Helper turning `T M b16 (.inl q) = true ∨ ...` into an explicit witness in {16, 17, 18}
  have pick_partner (q : Fin 19) (hq : q ∈ ({5, 13, 14, 15} : Finset (Fin 19))) (hqr8 : q ≠ r8) :
      ∃ t ∈ ({16, 17, 18} : Finset (Fin 19)),
        HasTriple M 0 q t ∧
        (∀ q' ∈ ({5, 13, 14, 15} : Finset (Fin 19)), q' ≠ q → ¬ HasTriple M 0 q' t) := by
    rcases on_161718 q hq hqr8 with h16 | h17 | h18
    · refine ⟨16, by decide, ⟨b16, h16_0, h16, h16_16⟩, ?_⟩
      rintro q' hq' hne ⟨b', hb'0, hb'q', hb'16⟩
      have heq := b_line_unique M valid (p := 0) (q := 16) (by decide) hb'0 hb'16 h16_0 h16_16
      rw [heq] at hb'q'
      exact not_same_b b16 16 (by decide) h16_0 h16_16 hq hq' hne.symm h16 hb'q'
    · refine ⟨17, by decide, ⟨b17, h17_0, h17, h17_17⟩, ?_⟩
      rintro q' hq' hne ⟨b', hb'0, hb'q', hb'17⟩
      have heq := b_line_unique M valid (p := 0) (q := 17) (by decide) hb'0 hb'17 h17_0 h17_17
      rw [heq] at hb'q'
      exact not_same_b b17 17 (by decide) h17_0 h17_17 hq hq' hne.symm h17 hb'q'
    · refine ⟨18, by decide, ⟨b18, h18_0, h18, h18_18⟩, ?_⟩
      rintro q' hq' hne ⟨b', hb'0, hb'q', hb'18⟩
      have heq := b_line_unique M valid (p := 0) (q := 18) (by decide) hb'0 hb'18 h18_0 h18_18
      rw [heq] at hb'q'
      exact not_same_b b18 18 (by decide) h18_0 h18_18 hq hq' hne.symm h18 hb'q'
  obtain ⟨r5, hr5_mem, htr5, huniq5⟩ := pick_partner 5 (by decide) h5_ne_r8
  simp only [mem_insert, mem_singleton] at hr8_mem
  rcases hr8_mem with hr8_eq | hr8_eq | hr8_eq
  · subst hr8_eq
    obtain ⟨r14, hr14_mem, htr14, huniq14⟩ := pick_partner 14 (by decide) (by decide)
    obtain ⟨r15, hr15_mem, htr15, _⟩ := pick_partner 15 (by decide) (by decide)
    have h5_14 : r5 ≠ r14 := fun heq => huniq5 14 (by decide) (by decide) (heq ▸ htr14)
    have h5_15 : r5 ≠ r15 := fun heq => huniq5 15 (by decide) (by decide) (heq ▸ htr15)
    have h14_15 : r14 ≠ r15 := fun heq => huniq14 15 (by decide) (by decide) (heq ▸ htr15)
    exact ⟨r5, 13, r14, r15, 16, hr5_mem, by decide, Or.inl ⟨rfl, hr14_mem, hr15_mem,
      h5_14, h5_15, h14_15, htr5, ⟨b8, h8_0, h8_8, h8_r8⟩, htr14, htr15⟩⟩
  · subst hr8_eq
    obtain ⟨r13, hr13_mem, htr13, huniq13⟩ := pick_partner 13 (by decide) (by decide)
    obtain ⟨r15, hr15_mem, htr15, _⟩ := pick_partner 15 (by decide) (by decide)
    have h5_13 : r5 ≠ r13 := fun heq => huniq5 13 (by decide) (by decide) (heq ▸ htr13)
    have h5_15 : r5 ≠ r15 := fun heq => huniq5 15 (by decide) (by decide) (heq ▸ htr15)
    have h13_15 : r13 ≠ r15 := fun heq => huniq13 15 (by decide) (by decide) (heq ▸ htr15)
    exact ⟨r5, 14, 16, r15, r13, hr5_mem, by decide, Or.inr (Or.inl ⟨rfl, hr13_mem, hr15_mem,
      h5_13, h5_15, h13_15, htr5, ⟨b8, h8_0, h8_8, h8_r8⟩, htr13, htr15⟩)⟩
  · subst hr8_eq
    obtain ⟨r13, hr13_mem, htr13, huniq13⟩ := pick_partner 13 (by decide) (by decide)
    obtain ⟨r14, hr14_mem, htr14, _⟩ := pick_partner 14 (by decide) (by decide)
    have h5_13 : r5 ≠ r13 := fun heq => huniq5 13 (by decide) (by decide) (heq ▸ htr13)
    have h5_14 : r5 ≠ r14 := fun heq => huniq5 14 (by decide) (by decide) (heq ▸ htr14)
    have h13_14 : r13 ≠ r14 := fun heq => huniq13 14 (by decide) (by decide) (heq ▸ htr14)
    exact ⟨r5, 15, r14, 16, r13, hr5_mem, by decide, Or.inr (Or.inr ⟨rfl, hr13_mem, hr14_mem,
      h5_13, h5_14, h13_14, htr5, ⟨b8, h8_0, h8_8, h8_r8⟩, htr13, htr14⟩)⟩

private def perm3 (a b _c : Fin 19) : Equiv.Perm (Fin 19) :=
  if a = 16 then
    if b = 17 then Equiv.refl _ else Equiv.swap 17 18
  else if a = 17 then
    if b = 16 then Equiv.swap 16 17 else (Equiv.swap 16 17) * (Equiv.swap 17 18)
  else
    if b = 17 then Equiv.swap 16 18 else (Equiv.swap 16 18) * (Equiv.swap 17 18)

private lemma perm3_spec (a b c : Fin 19)
    (ha : a ∈ ({16, 17, 18} : Finset (Fin 19)))
    (hb : b ∈ ({16, 17, 18} : Finset (Fin 19)))
    (hc : c ∈ ({16, 17, 18} : Finset (Fin 19)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ p : Fin 19, D (perm3 a b c p) = D p) ∧
    (∀ p : Fin 19, p.val < 16 → perm3 a b c p = p) ∧
    perm3 a b c 16 = a ∧ perm3 a b c 17 = b ∧ perm3 a b c 18 = c := by
  have hdec : ∀ a b c : Fin 19,
      a ∈ ({16, 17, 18} : Finset (Fin 19)) →
      b ∈ ({16, 17, 18} : Finset (Fin 19)) →
      c ∈ ({16, 17, 18} : Finset (Fin 19)) →
      a ≠ b → a ≠ c → b ≠ c →
      (∀ p : Fin 19, D (perm3 a b c p) = D p) ∧
      (∀ p : Fin 19, p.val < 16 → perm3 a b c p = p) ∧
      perm3 a b c 16 = a ∧ perm3 a b c 17 = b ∧ perm3 a b c 18 = c := by
    decide
  exact hdec a b c ha hb hc hab hac hbc

private lemma swap1415_spec :
    (∀ p : Fin 19, D (Equiv.swap (14 : Fin 19) 15 p) = D p) ∧
    (∀ p : Fin 19, p ≠ 14 → p ≠ 15 → Equiv.swap (14 : Fin 19) 15 p = p) ∧
    Equiv.swap (14 : Fin 19) 15 14 = 15 ∧ Equiv.swap (14 : Fin 19) 15 15 = 14 := by
  decide

private lemma lift_triple (M : Model) (c : Equiv.Perm (Fin 19))
    {p q r : Fin 19} (h : HasTriple M (c p) (c q) (c r)) :
    HasTriple (fun l x => M l (Equiv.sumCongr c (Equiv.refl (Fin 92)) x)) p q r := h

/-- Layout one with canonical star at point 0 having 8 paired with 13. -/
def H1 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Valid M → (∀ p, A M (.inl p) = D p) →
    Forced9 M → Exterior M x y z → Star0Case1 M → False

/-- Layout one with canonical star at point 0 having 8 paired with 14. -/
def H2 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Valid M → (∀ p, A M (.inl p) = D p) →
    Forced9 M → Exterior M x y z → Star0Case2 M → False

theorem main : H1 → H2 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  rintro ⟨M, valid, cols⟩
  have v : Valid M := valid
  have fixed (p : Fin 19) : A M (.inl p) = D p := by
    fin_cases p <;> exact cols _
  obtain ⟨r5, r8, r14, r15, r13, hr5, hr8, hcases⟩ := classify_star0 M v fixed
  rcases hcases with ⟨rfl, hr14, hr15, h5_14, h5_15, h14_15, htr5, htr8, htr14, htr15⟩ |
      ⟨rfl, hr13, hr15, h5_13, h5_15, h13_15, htr5, htr8, htr13, htr15⟩ |
      ⟨rfl, hr13, hr14, h5_13, h5_14, h13_14, htr5, htr8, htr13, htr14⟩
  · let c := perm3 r5 r14 r15
    have ⟨hpres, hfix, hc16, hc17, hc18⟩ := perm3_spec r5 r14 r15 hr5 hr14 hr15 h5_14 h5_15 h14_15
    let N : Model := fun l p => M l (Equiv.sumCongr c (Equiv.refl (Fin 92)) p)
    obtain ⟨vN, fixedN⟩ := relabel_valid M v fixed c hpres
    obtain ⟨x, y, z, extN⟩ := build_exterior N vN fixedN
    have f9N := build_forced9 N vN fixedN
    have s1N : Star0Case1 N := by
      refine ⟨lift_triple M c ?_, lift_triple M c ?_, lift_triple M c ?_, lift_triple M c ?_⟩
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 5 (by decide), hc16] using htr5
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 8 (by decide), hfix 13 (by decide)] using htr8
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 14 (by decide), hc17] using htr14
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 15 (by decide), hc18] using htr15
    exact h1 N x y z vN fixedN f9N extN s1N
  · let c := perm3 r5 r13 r15
    have ⟨hpres, hfix, hc16, hc17, hc18⟩ := perm3_spec r5 r13 r15 hr5 hr13 hr15 h5_13 h5_15 h13_15
    let N : Model := fun l p => M l (Equiv.sumCongr c (Equiv.refl (Fin 92)) p)
    obtain ⟨vN, fixedN⟩ := relabel_valid M v fixed c hpres
    obtain ⟨x, y, z, extN⟩ := build_exterior N vN fixedN
    have f9N := build_forced9 N vN fixedN
    have s2N : Star0Case2 N := by
      refine ⟨lift_triple M c ?_, lift_triple M c ?_, lift_triple M c ?_, lift_triple M c ?_⟩
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 5 (by decide), hc16] using htr5
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 8 (by decide), hfix 14 (by decide)] using htr8
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 13 (by decide), hc17] using htr13
      · dsimp only [c]; simpa only [hfix 0 (by decide), hfix 15 (by decide), hc18] using htr15
    exact h2 N x y z vN fixedN f9N extN s2N
  · let c := (Equiv.swap (14 : Fin 19) 15) * (perm3 r5 r13 r14)
    have ⟨hpres3, hfix3, hc16, hc17, hc18⟩ := perm3_spec r5 r13 r14 hr5 hr13 hr14 h5_13 h5_14 h13_14
    have ⟨hpresS, hfixS, hs14, hs15⟩ := swap1415_spec
    have hpres : ∀ p : Fin 19, D (c p) = D p := fun p => by
      change D (Equiv.swap (14 : Fin 19) 15 (perm3 r5 r13 r14 p)) = D p
      rw [hpresS, hpres3]
    let N : Model := fun l p => M l (Equiv.sumCongr c (Equiv.refl (Fin 92)) p)
    obtain ⟨vN, fixedN⟩ := relabel_valid M v fixed c hpres
    obtain ⟨x, y, z, extN⟩ := build_exterior N vN fixedN
    have f9N := build_forced9 N vN fixedN
    have hc0 : c 0 = 0 := by change Equiv.swap 14 15 (perm3 r5 r13 r14 0) = 0; rw [hfix3 0 (by decide), hfixS 0 (by decide) (by decide)]
    have hc5 : c 5 = 5 := by change Equiv.swap 14 15 (perm3 r5 r13 r14 5) = 5; rw [hfix3 5 (by decide), hfixS 5 (by decide) (by decide)]
    have hc8 : c 8 = 8 := by change Equiv.swap 14 15 (perm3 r5 r13 r14 8) = 8; rw [hfix3 8 (by decide), hfixS 8 (by decide) (by decide)]
    have hc13 : c 13 = 13 := by change Equiv.swap 14 15 (perm3 r5 r13 r14 13) = 13; rw [hfix3 13 (by decide), hfixS 13 (by decide) (by decide)]
    have hc14 : c 14 = 15 := by change Equiv.swap 14 15 (perm3 r5 r13 r14 14) = 15; rw [hfix3 14 (by decide), hs14]
    have hc15 : c 15 = 14 := by change Equiv.swap 14 15 (perm3 r5 r13 r14 15) = 14; rw [hfix3 15 (by decide), hs15]
    have hc16' : c 16 = r5 := by
      change Equiv.swap 14 15 (perm3 r5 r13 r14 16) = r5
      rw [hc16]
      exact hfixS r5 (fun h => by rw [h] at hr5; exact absurd hr5 (by decide))
        (fun h => by rw [h] at hr5; exact absurd hr5 (by decide))
    have hc17' : c 17 = r13 := by
      change Equiv.swap 14 15 (perm3 r5 r13 r14 17) = r13
      rw [hc17]
      exact hfixS r13 (fun h => by rw [h] at hr13; exact absurd hr13 (by decide))
        (fun h => by rw [h] at hr13; exact absurd hr13 (by decide))
    have hc18' : c 18 = r14 := by
      change Equiv.swap 14 15 (perm3 r5 r13 r14 18) = r14
      rw [hc18]
      exact hfixS r14 (fun h => by rw [h] at hr14; exact absurd hr14 (by decide))
        (fun h => by rw [h] at hr14; exact absurd hr14 (by decide))
    have s2N : Star0Case2 N := by
      refine ⟨lift_triple M c ?_, lift_triple M c ?_, lift_triple M c ?_, lift_triple M c ?_⟩
      · simpa only [hc0, hc5, hc16'] using htr5
      · simpa only [hc0, hc8, hc14] using htr8
      · simpa only [hc0, hc13, hc17'] using htr13
      · simpa only [hc0, hc15, hc18'] using htr14
    exact h2 N x y z vN fixedN f9N extN s2N

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2
