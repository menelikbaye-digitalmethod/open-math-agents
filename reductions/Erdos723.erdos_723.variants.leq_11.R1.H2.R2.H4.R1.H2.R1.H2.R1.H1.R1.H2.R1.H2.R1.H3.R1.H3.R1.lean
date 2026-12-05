import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
In layout six the missing pairs of five-secants form a matching. Their
exterior intersections have no three-secants. The three joining one-secants
have interior centers on the unused pair of five-secants. The residual graph
also forces the three three-secants through interior point 9.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Finset

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1], [0,2], [1,2], [0,3], [1,3], [0,4], [2,4], [1,5], [2,5],
     [3,4,5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] :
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

private def Forced (M : Model) : Prop :=
  (∃ b : Fin 37, T M b (.inl 0) = true ∧ T M b (.inl 9) = true ∧ T M b (.inl 12) = true) ∧
  (∃ b : Fin 37, T M b (.inl 1) = true ∧ T M b (.inl 9) = true ∧ T M b (.inl 11) = true) ∧
  (∃ b : Fin 37, T M b (.inl 2) = true ∧ T M b (.inl 9) = true ∧ T M b (.inl 10) = true)

private def Exterior (M : Model) (x y z : Fin 92) : Prop :=
  A M (.inr x) = {0, 5} ∧ A M (.inr y) = {1, 4} ∧ A M (.inr z) = {2, 3}

private def OtherJoins (M : Model) (x y z : Fin 92) : Prop :=
  (∃ p ∈ ({10, 17, 18} : Finset (Fin 19)), Join M y z p) ∧
  (∃ p ∈ ({11, 15, 16} : Finset (Fin 19)), Join M z x p)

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

private lemma centers (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) {x y z : Fin 92} (ext : Exterior M x y z) :
    (∃ p ∈ ({12, 13, 14} : Finset (Fin 19)), Join M x y p) ∧ OtherJoins M x y z := by
  rcases ext with ⟨hx, hy, hz⟩
  have select {u v : Fin 92} {U V : Finset (Fin 6)}
      (hu : A M (.inr u) = U) (hv : A M (.inr v) = V)
      (neq : U ≠ V) (sep : Disjoint U V) (cardU : U.card = 2) :
      ∃ p : Fin 19, Join M u v p ∧ Disjoint (D p) (U ∪ V) := by
    have ne : u ≠ v := by
      rintro rfl
      exact neq (hu.symm.trans hv)
    obtain ⟨p, hp, rest⟩ := find_join M valid ne
      (by simpa only [hu, hv] using sep) (hu.symm ▸ cardU)
    exact ⟨p, hp, by simpa only [fixed p, hu, hv] using rest⟩
  obtain ⟨p, hp, xp⟩ := select hx hy (by decide) (by decide) (by decide)
  obtain ⟨q, hq, yq⟩ := select hy hz (by decide) (by decide) (by decide)
  obtain ⟨r, hr, zr⟩ := select hz hx (by decide) (by decide) (by decide)
  have test₁ : ∀ p : Fin 19, Disjoint (D p) (({0, 5} : Finset (Fin 6)) ∪ {1, 4}) →
      p ∈ ({12, 13, 14} : Finset (Fin 19)) := by decide
  have test₂ : ∀ p : Fin 19, Disjoint (D p) (({1, 4} : Finset (Fin 6)) ∪ {2, 3}) →
      p ∈ ({10, 17, 18} : Finset (Fin 19)) := by decide
  have test₃ : ∀ p : Fin 19, Disjoint (D p) (({2, 3} : Finset (Fin 6)) ∪ {0, 5}) →
      p ∈ ({11, 15, 16} : Finset (Fin 19)) := by decide
  exact ⟨⟨p, test₁ p xp, hp⟩, ⟨q, test₂ q yq, hq⟩, ⟨r, test₃ r zr, hr⟩⟩

private lemma forced_triple (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q r : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q))
    (third : ∀ s : Fin 19, s ≠ p → s ≠ q →
      Disjoint (D s) (D p) → Disjoint (D s) (D q) → s = r) :
    ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true := by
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
    have sr := third s sp sq (sep p sp hits.1) (sep q sq hits.2)
    exact ⟨b, hits.1, hits.2, sr ▸ sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

/-- The exterior intersections on pairs 0–5 and 1–4 are joined through point 12. -/
def H1 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Valid M → (∀ p, A M (.inl p) = D p) →
    Exterior M x y z → Forced M → OtherJoins M x y z → Join M x y 12 → False

/-- The same joining line passes through one of the two singleton points on five-secant 3. -/
def H2 : Prop :=
  ∀ (M : Model) (x y z : Fin 92), Valid M → (∀ p, A M (.inl p) = D p) →
    Exterior M x y z → Forced M → OtherJoins M x y z →
    (∃ p ∈ ({13, 14} : Finset (Fin 19)), Join M x y p) → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro first second
  change ∀ i : Fin 18, 6 ≤ i.val → i.val < 7 → _
  intro i lo hi
  have eq : i = 6 := Fin.ext (by omega)
  subst i
  rintro ⟨M, valid, columns⟩
  have v : Valid M := valid
  have fixed (p : Fin 19) : A M (.inl p) = D p := by
    fin_cases p <;> exact columns _
  obtain ⟨x, hx⟩ := exterior_point M v fixed 0 5 (by decide) (by decide)
  obtain ⟨y, hy⟩ := exterior_point M v fixed 1 4 (by decide) (by decide)
  obtain ⟨z, hz⟩ := exterior_point M v fixed 2 3 (by decide) (by decide)
  have ext : Exterior M x y z := ⟨hx, hy, hz⟩
  have forced : Forced M :=
    ⟨forced_triple M v fixed 0 9 12 (by decide) (by decide) (by decide),
     forced_triple M v fixed 1 9 11 (by decide) (by decide) (by decide),
     forced_triple M v fixed 2 9 10 (by decide) (by decide) (by decide)⟩
  obtain ⟨⟨p, hp, join⟩, others⟩ := centers M v fixed ext
  rcases mem_insert.mp hp with rfl | remainder
  · exact first M x y z v fixed ext forced others join
  · exact second M x y z v fixed ext forced others ⟨p, remainder, join⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
