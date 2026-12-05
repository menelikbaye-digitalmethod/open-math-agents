import OMAStatements.S_oeis_a182839
import Mathlib

namespace OMA.A182839H
open OMA.S_oeis_a182839

def IsEdge (e : Edge) : Prop :=
  e.2.2 = e.1.2 + 1 ∧ ((e.1.2 % 2 = 0 ∧ e.2.1 = e.1.1) ∨
    (e.1.2 % 2 = 1 ∧ (e.2.1 = e.1.1 + 1 ∨ e.2.1 = e.1.1 - 1)))

def Inc (e : Edge) (p : Point) : Prop := IsEdge e ∧ (e.1 = p ∨ e.2 = p)

def Free (S : Finset Edge) (p : Point) : Prop :=
  ∃ a, Inc a p ∧ a ∈ S ∧ ∀ b, Inc b p → b ∈ S → b = a

theorem mem_inc (e : Edge) (p : Point) : e ∈ incidentEdges p ↔ Inc e p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  obtain ⟨x, y⟩ := p
  simp only [incidentEdges, orderedEdge, Inc, IsEdge, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem card_one_iff (S : Finset Edge) (p : Point) :
    (incidentEdges p ∩ S).card = 1 ↔ Free S p := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have h1 : a ∈ incidentEdges p ∩ S := by rw [ha]; exact Finset.mem_singleton_self a
    rw [Finset.mem_inter] at h1
    refine ⟨a, (mem_inc a p).1 h1.1, h1.2, ?_⟩
    intro b hb hbS
    have h2 : b ∈ incidentEdges p ∩ S := Finset.mem_inter.2 ⟨(mem_inc b p).2 hb, hbS⟩
    rw [ha] at h2
    exact Finset.mem_singleton.1 h2
  · rintro ⟨a, ha, haS, hu⟩
    refine ⟨a, ?_⟩
    ext b
    rw [Finset.mem_inter, Finset.mem_singleton, mem_inc]
    constructor
    · rintro ⟨h1, h2⟩
      exact hu b h1 h2
    · rintro rfl
      exact ⟨ha, haS⟩

theorem mem_grow (al : Edge → Bool) (S : Finset Edge) (e : Edge) :
    e ∈ grow al S ↔ e ∈ S ∨ ∃ p, Free S p ∧ Inc e p ∧ al e = true := by
  simp only [grow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, card_one_iff, mem_inc]
  constructor
  · rintro (h | ⟨p, ⟨_, hc⟩, he, ha⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hc, he, ha⟩
  · rintro (h | ⟨p, hc, he, ha⟩)
    · exact Or.inl h
    · obtain ⟨a, haI, haS, hu⟩ := hc
      refine Or.inr ⟨p, ⟨⟨a, haS, ?_⟩, ⟨a, haI, haS, hu⟩⟩, he, ha⟩
      rcases haI.2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm

def F (m : ℕ) : Finset Edge := toothpicks (fun _ => true) ((0, 0), (0, 1)) m
def Q (m : ℕ) : Finset Edge := toothpicks inQuadrant ((0, 1), (1, 2)) m

theorem F_two : F 2 = {((0, 0), (0, 1)), ((0,1),(1,2)), ((0,1),(-1,2)), ((1,-1),(0,0)), ((-1,-1),(0,0))} := by
  decide

theorem F_succ (m : ℕ) : F (m + 2) = grow (fun _ => true) (F (m + 1)) := rfl
theorem Q_succ (m : ℕ) : Q (m + 2) = grow inQuadrant (Q (m + 1)) := rfl

def rxp (p : Point) : Point := (-p.1, p.2)
def ryp (p : Point) : Point := (p.1, 1 - p.2)
def rx (e : Edge) : Edge := (rxp e.1, rxp e.2)
def ry (e : Edge) : Edge := (ryp e.2, ryp e.1)
def sx (e : Edge) : ℤ := e.1.1 + e.2.1

theorem rx_rx (e : Edge) : rx (rx e) = e := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  simp [rx, rxp]

theorem ry_ry (e : Edge) : ry (ry e) = e := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  simp [ry, ryp]

theorem inc_rx (e : Edge) (p : Point) : Inc (rx e) (rxp p) ↔ Inc e p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  obtain ⟨x, y⟩ := p
  simp only [Inc, IsEdge, rx, rxp, Prod.mk.injEq]
  omega

theorem inc_ry (e : Edge) (p : Point) : Inc (ry e) (ryp p) ↔ Inc e p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  obtain ⟨x, y⟩ := p
  simp only [Inc, IsEdge, ry, ryp, Prod.mk.injEq]
  omega

theorem rxp_rxp (p : Point) : rxp (rxp p) = p := by
  obtain ⟨x, y⟩ := p
  simp [rxp]

theorem ryp_ryp (p : Point) : ryp (ryp p) = p := by
  obtain ⟨x, y⟩ := p
  simp [ryp]

theorem free_map (S : Finset Edge) (g : Edge → Edge) (gp : Point → Point)
    (hS : ∀ e ∈ S, g e ∈ S) (hg : ∀ e, g (g e) = e)
    (hi : ∀ e p, Inc (g e) (gp p) ↔ Inc e p) (p : Point) (h : Free S p) : Free S (gp p) := by
  obtain ⟨a, ha, haS, hu⟩ := h
  refine ⟨g a, (hi a p).2 ha, hS a haS, ?_⟩
  intro b hb hbS
  have h1 : Inc (g b) p := by
    exact (hi (g b) p).1 (by rw [hg]; exact hb)
  have h2 := hu (g b) h1 (hS b hbS)
  rw [← h2, hg]

theorem grow_symm (S : Finset Edge) (g : Edge → Edge) (gp : Point → Point)
    (hS : ∀ e ∈ S, g e ∈ S) (hg : ∀ e, g (g e) = e)
    (hi : ∀ e p, Inc (g e) (gp p) ↔ Inc e p) :
    ∀ e ∈ grow (fun _ => true) S, g e ∈ grow (fun _ => true) S := by
  intro e he
  rw [mem_grow] at he ⊢
  rcases he with h | ⟨p, hp, hep, _⟩
  · exact Or.inl (hS e h)
  · exact Or.inr ⟨gp p, free_map S g gp hS hg hi p hp, (hi e p).2 hep, rfl⟩

def seedF : Edge := ((0, 0), (0, 1))
def d1 : Edge := ((0, 1), (1, 2))

structure FInv (S : Finset Edge) : Prop where
  edge : ∀ e ∈ S, IsEdge e
  symx : ∀ e ∈ S, rx e ∈ S
  symy : ∀ e ∈ S, ry e ∈ S
  axis : ∀ e ∈ S, sx e = 0 → e = seedF
  seed : seedF ∈ S
  diag : d1 ∈ S

theorem free_x_ne (S : Finset Edge) (hS : FInv S) (p : Point) (h : Free S p) : p.1 ≠ 0 := by
  intro hp
  obtain ⟨a, ha, haS, hu⟩ := h
  have h1 : Inc (rx a) p := by
    have := (inc_rx a p).2 ha
    have e : rxp p = p := by
      obtain ⟨x, y⟩ := p
      have hx : x = 0 := hp
      subst hx
      simp [rxp]
    rwa [e] at this
  have h2 := hu (rx a) h1 (hS.symx a haS)
  have h3 : sx a = 0 := by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := a
    obtain ⟨x, y⟩ := p
    simp only [Inc, IsEdge, rx, rxp, sx, Prod.mk.injEq] at *
    omega
  have h4 := hS.axis a haS h3
  subst h4
  have h5 : p = (0, 0) ∨ p = (0, 1) := by
    rcases ha.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases h5 with rfl | rfl
  · have := hu (ry d1) (by simp only [Inc, IsEdge, ry, ryp, d1]; decide) (hS.symy _ hS.diag)
    revert this
    simp only [ry, ryp, d1, seedF]
    decide
  · have := hu d1 (by simp only [Inc, IsEdge, d1]; decide) hS.diag
    revert this
    simp only [d1, seedF]
    decide

theorem FInv_grow (S : Finset Edge) (hS : FInv S) : FInv (grow (fun _ => true) S) := by
  refine ⟨?_, grow_symm S rx rxp hS.symx rx_rx inc_rx,
    grow_symm S ry ryp hS.symy ry_ry inc_ry, ?_, ?_, ?_⟩
  · intro e he
    rw [mem_grow] at he
    rcases he with h | ⟨p, _, hep, _⟩
    · exact hS.edge e h
    · exact hep.1
  · intro e he hs
    rw [mem_grow] at he
    rcases he with h | ⟨p, hp, hep, _⟩
    · exact hS.axis e h hs
    · exfalso
      apply free_x_ne S hS p hp
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
      obtain ⟨x, y⟩ := p
      simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *
      omega
  · exact (mem_grow _ _ _).2 (Or.inl hS.seed)
  · exact (mem_grow _ _ _).2 (Or.inl hS.diag)

theorem FInv_two : FInv (F 2) := by
  rw [F_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [IsEdge]; decide
  · simp only [rx, rxp]; decide
  · simp only [ry, ryp]; decide
  · simp only [sx, seedF]; decide
  · simp only [seedF]; decide
  · simp only [d1]; decide

theorem FInv_F (m : ℕ) : FInv (F (m + 2)) := by
  induction m with
  | zero => exact FInv_two
  | succ k ih => rw [F_succ]; exact FInv_grow _ ih

theorem inQ_iff (e : Edge) (he : IsEdge e) :
    inQuadrant e = true ↔ 0 ≤ e.1.2 ∧ 0 < sx e := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  simp only [inQuadrant, decide_eq_true_eq, IsEdge, sx] at *
  omega

theorem inQ_of_interior (b : Edge) (p : Point) (hb : Inc b p) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    inQuadrant b = true := by
  rw [inQ_iff b hb.1]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := b
  obtain ⟨x, y⟩ := p
  simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *
  omega

theorem inQ_unique (e a : Edge) (p : Point) (he : Inc e p) (ha : Inc a p)
    (hqe : inQuadrant e = true) (hqa : inQuadrant a = true) (hp : p.1 = 0 ∨ p.2 = 0) : e = a := by
  rw [inQ_iff e he.1] at hqe
  rw [inQ_iff a ha.1] at hqa
  obtain ⟨⟨u, v⟩, ⟨w, z⟩⟩ := e
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := a
  obtain ⟨x, y⟩ := p
  simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *
  omega

theorem restrict_step (S : Finset Edge) (hS : FInv S) :
    (grow (fun _ => true) S).filter (fun e => inQuadrant e = true) =
      grow inQuadrant (S.filter (fun e => inQuadrant e = true)) := by
  ext e
  simp only [Finset.mem_filter, mem_grow]
  constructor
  · rintro ⟨h | ⟨p, hp, hep, _⟩, hq⟩
    · exact Or.inl ⟨h, hq⟩
    · have key : ∃ p', Free S p' ∧ Inc e p' ∧ 1 ≤ p'.1 ∧ 1 ≤ p'.2 := by
        have hx := free_x_ne S hS p hp
        have hq' := (inQ_iff e hep.1).1 hq
        by_cases hy : p.2 = 0
        · refine ⟨ryp p, free_map S ry ryp hS.symy ry_ry inc_ry p hp, ?_, ?_, ?_⟩
          · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
            obtain ⟨x, y⟩ := p
            simp only [Inc, IsEdge, sx, ryp, Prod.mk.injEq] at *
            omega
          · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
            obtain ⟨x, y⟩ := p
            simp only [Inc, IsEdge, sx, ryp, Prod.mk.injEq] at *
            omega
          · obtain ⟨x, y⟩ := p
            simp only [ryp] at *
            omega
        · refine ⟨p, hp, hep, ?_, ?_⟩
          · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
            obtain ⟨x, y⟩ := p
            simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *
            omega
          · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
            obtain ⟨x, y⟩ := p
            simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *
            omega
      obtain ⟨p', ⟨a, ha, haS, hu⟩, hep', h1, h2⟩ := key
      refine Or.inr ⟨p', ⟨a, ha, Finset.mem_filter.2 ⟨haS, inQ_of_interior a p' ha h1 h2⟩, ?_⟩,
        hep', hq⟩
      intro b hb hbS
      exact hu b hb (Finset.mem_filter.1 hbS).1
  · rintro (⟨h, hq⟩ | ⟨p, ⟨a, ha, haG, hu⟩, hep, hq⟩)
    · exact ⟨Or.inl h, hq⟩
    · refine ⟨?_, hq⟩
      rw [Finset.mem_filter] at haG
      by_cases hb : p.1 = 0 ∨ p.2 = 0
      · left
        rw [inQ_unique e a p hep ha hq haG.2 hb]
        exact haG.1
      · right
        have hq' := (inQ_iff a ha.1).1 haG.2
        have h12 : 1 ≤ p.1 ∧ 1 ≤ p.2 := by
          obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := a
          obtain ⟨x, y⟩ := p
          simp only [Inc, IsEdge, sx, Prod.mk.injEq] at *
          omega
        exact ⟨p, ⟨a, ha, haG.1, fun b hb' hbS => hu b hb' (Finset.mem_filter.2
          ⟨hbS, inQ_of_interior b p hb' h12.1 h12.2⟩)⟩, hep, trivial⟩

theorem Q_eq (n : ℕ) : Q (n + 1) = (F (n + 2)).filter (fun e => inQuadrant e = true) := by
  induction n with
  | zero => rw [F_two]; decide
  | succ k ih =>
    show grow inQuadrant (Q (k + 1)) =
      (grow (fun _ => true) (F (k + 2))).filter (fun e => inQuadrant e = true)
    rw [ih, restrict_step _ (FInv_F k)]

theorem card_split3 (S : Finset Edge) (f : Edge → ℤ) :
    S.card = (S.filter (fun e => 0 < f e)).card + (S.filter (fun e => f e < 0)).card +
      (S.filter (fun e => f e = 0)).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun e => 0 < f e)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun e => ¬ 0 < f e)) (fun e => f e < 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : S.filter (fun e => ¬ 0 < f e ∧ f e < 0) = S.filter (fun e => f e < 0) :=
    Finset.filter_congr (fun e _ => by omega)
  have e2 : S.filter (fun e => ¬ 0 < f e ∧ ¬ f e < 0) = S.filter (fun e => f e = 0) :=
    Finset.filter_congr (fun e _ => by omega)
  rw [e1, e2] at h2
  omega

theorem card_split3' (S : Finset Edge) (P : Edge → Prop) [DecidablePred P] (f : Edge → ℤ) :
    (S.filter P).card = (S.filter (fun e => P e ∧ 0 < f e)).card +
      (S.filter (fun e => P e ∧ f e < 0)).card + (S.filter (fun e => P e ∧ f e = 0)).card := by
  have h := card_split3 (S.filter P) f
  rw [Finset.filter_filter, Finset.filter_filter, Finset.filter_filter] at h
  exact h

theorem card_filter_symm (S : Finset Edge) (g : Edge → Edge) (hS : ∀ e ∈ S, g e ∈ S)
    (hg : ∀ e, g (g e) = e) (P P' : Edge → Prop) [DecidablePred P] [DecidablePred P']
    (h : ∀ e ∈ S, P (g e) ↔ P' e) : (S.filter P).card = (S.filter P').card := by
  refine Finset.card_bij' (fun e _ => g e) (fun e _ => g e) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨hS e he.1, ?_⟩
    rw [← h (g e) (hS e he.1), hg]
    exact he.2
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨hS e he.1, (h e he.1).2 he.2⟩
  · intro e _
    exact hg e
  · intro e _
    exact hg e

theorem count (S : Finset Edge) (hS : FInv S) :
    S.card + 2 * (S.filter (fun e => inQuadrant e = true ∧ e.1.2 = 0)).card
      = 4 * (S.filter (fun e => inQuadrant e = true)).card + 1 := by
  have hy := card_split3 S (fun e => e.1.2)
  have hneg : (S.filter (fun e => e.1.2 < 0)).card = (S.filter (fun e => 0 < e.1.2)).card :=
    card_filter_symm S ry hS.symy ry_ry _ _ (fun e he => by
      have := hS.edge e he
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
      simp only [IsEdge, ry, ryp] at *
      omega)
  have hA := card_split3' S (fun e => 0 < e.1.2) sx
  have hA0 : S.filter (fun e => 0 < e.1.2 ∧ sx e = 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun e he h => by
      have := hS.axis e he h.2
      subst this
      simp [seedF] at h)
  have hAs : (S.filter (fun e => 0 < e.1.2 ∧ sx e < 0)).card =
      (S.filter (fun e => 0 < e.1.2 ∧ 0 < sx e)).card :=
    card_filter_symm S rx hS.symx rx_rx _ _ (fun e he => by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
      simp only [rx, rxp, sx] at *
      omega)
  have hC := card_split3' S (fun e => e.1.2 = 0) sx
  have hC0 : S.filter (fun e => e.1.2 = 0 ∧ sx e = 0) = {seedF} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, _, h⟩
      exact hS.axis e he h
    · rintro rfl
      exact ⟨hS.seed, by simp [seedF, sx]⟩
  have hCs : (S.filter (fun e => e.1.2 = 0 ∧ sx e < 0)).card =
      (S.filter (fun e => e.1.2 = 0 ∧ 0 < sx e)).card :=
    card_filter_symm S rx hS.symx rx_rx _ _ (fun e he => by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
      simp only [rx, rxp, sx] at *
      omega)
  have hG := card_split3' S (fun e => inQuadrant e = true) (fun e => e.1.2)
  have hG1 : S.filter (fun e => inQuadrant e = true ∧ 0 < e.1.2) =
      S.filter (fun e => 0 < e.1.2 ∧ 0 < sx e) :=
    Finset.filter_congr (fun e he => by
      rw [inQ_iff e (hS.edge e he)]
      omega)
  have hG2 : S.filter (fun e => inQuadrant e = true ∧ e.1.2 < 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun e he h => by
      rw [inQ_iff e (hS.edge e he)] at h
      omega)
  have hG3 : S.filter (fun e => inQuadrant e = true ∧ e.1.2 = 0) =
      S.filter (fun e => e.1.2 = 0 ∧ 0 < sx e) :=
    Finset.filter_congr (fun e he => by
      rw [inQ_iff e (hS.edge e he)]
      omega)
  rw [hG1, hG2, hG3] at hG
  rw [hA0, hAs] at hA
  rw [hC0, hCs] at hC
  rw [hG3]
  simp only [Finset.card_empty, Finset.card_singleton] at *
  omega

def Good (n : ℤ) (e : Edge) : Prop :=
  IsEdge e ∧ 0 ≤ e.1.2 ∧ 0 < sx e ∧ ((e.1.2 % 4 = 0 ∨ e.1.2 % 4 = 1) → e.1.1 % 2 = 0) ∧
    ((e.1.2 % 4 = 2 ∨ e.1.2 % 4 = 3) → e.1.1 % 2 = 1) ∧ sx e < 2 * n

theorem good_step (n : ℤ) (a e : Edge) (p : Point) (hG : Good n a) (ha : Inc a p) (he : Inc e p)
    (hq : 0 ≤ e.1.2 ∧ 0 < sx e) : Good (n + 1) e := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
  obtain ⟨x, y⟩ := p
  simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *
  omega

theorem good_mono (n : ℤ) (e : Edge) (hG : Good n e) : Good (n + 1) e := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
  simp only [Good, IsEdge, sx] at *
  omega

theorem Q_one : Q 1 = {((0, 1), (1, 2))} := rfl

theorem good_Q (m : ℕ) : ∀ e ∈ Q (m + 1), Good ((m : ℤ) + 1) e := by
  induction m with
  | zero =>
    intro e he
    rw [Q_one, Finset.mem_singleton] at he
    subst he
    simp only [Good, IsEdge, sx]
    decide
  | succ k ih =>
    intro e he
    have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hc]
    change e ∈ grow inQuadrant (Q (k + 1)) at he
    rw [mem_grow] at he
    rcases he with h | ⟨p, ⟨a, ha, haS, _⟩, hep, hq⟩
    · exact good_mono _ e (ih e h)
    · exact good_step _ a e p (ih a haS) ha hep ((inQ_iff e hep.1).1 hq)

def tip (n : ℤ) : Point := if n % 2 = 0 then (n, 1) else (n, 2)
def pick (n : ℤ) : Edge := if n % 2 = 0 then ((n, 1), (n - 1, 2)) else ((n - 1, 1), (n, 2))

theorem zstep_bwd (n : ℤ) (hn : 1 ≤ n) (e : Edge) (hey : e.1.2 ≤ 2) (h : Good (n + 1) e)
    (h' : ¬ Good n e) :
    Inc (pick n) (tip n) ∧ Good n (pick n) ∧ (pick n).1.2 ≤ 2 ∧ Inc e (tip n) ∧
      ∀ b, Inc b (tip n) → b.1.2 ≤ 2 ∧ (Good n b → b = pick n) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
  by_cases hp : n % 2 = 0
  · have ht : tip n = (n, 1) := if_pos hp
    have hk : pick n = ((n, 1), (n - 1, 2)) := if_pos hp
    rw [ht, hk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Inc, IsEdge, Prod.mk.injEq, and_true, true_or, or_true]; omega
    · simp only [Good, IsEdge, sx, and_true, or_true]; omega
    · norm_num
    · simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *
      omega
    · rintro ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ hb
      simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *
      omega
  · have ht : tip n = (n, 2) := if_neg hp
    have hk : pick n = ((n - 1, 1), (n, 2)) := if_neg hp
    rw [ht, hk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Inc, IsEdge, Prod.mk.injEq, and_true, or_true]; omega
    · simp only [Good, IsEdge, sx]; omega
    · norm_num
    · simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *
      omega
    · rintro ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ hb
      simp only [Good, Inc, IsEdge, sx, Prod.mk.injEq] at *
      omega

theorem Z_char (m : ℕ) : ∀ e : Edge, e.1.2 ≤ 2 → Good ((m : ℤ) + 1) e → e ∈ Q (m + 1) := by
  induction m with
  | zero =>
    intro e hey hG
    rw [Q_one, Finset.mem_singleton]
    obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
    simp only [Good, IsEdge, sx, Prod.mk.injEq, Nat.cast_zero] at *
    omega
  | succ k ih =>
    intro e hey hZ
    have hc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hc] at hZ
    change e ∈ grow inQuadrant (Q (k + 1))
    rw [mem_grow]
    by_cases h' : Good ((k : ℤ) + 1) e
    · exact Or.inl (ih e hey h')
    · obtain ⟨h1, h2, h3, h4, h5⟩ := zstep_bwd _ (by omega) e hey hZ h'
      exact Or.inr ⟨tip ((k : ℤ) + 1), ⟨pick ((k : ℤ) + 1), h1, ih _ h3 h2,
        fun b hb hbS => (h5 b hb).2 (good_Q k b hbS)⟩, h4, (inQ_iff e h4.1).2 ⟨hZ.2.1, hZ.2.2.1⟩⟩

theorem c_card (m : ℕ) : ((Q (m + 1)).filter (fun e => e.1.2 = 0)).card = m / 2 := by
  have h : (Q (m + 1)).filter (fun e => e.1.2 = 0) =
      (Finset.Icc 1 (m / 2)).image
        (fun j : ℕ => (((2 * j : ℤ), (0 : ℤ)), ((2 * j : ℤ), (1 : ℤ)))) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨he, hy⟩
      have hZ := good_Q m e he
      obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩ := e
      simp only [Good, IsEdge, sx] at hZ hy
      refine ⟨(e1 / 2).toNat, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · simp only [Prod.mk.injEq]; omega
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj
      refine ⟨Z_char m _ (by norm_num) ?_, rfl⟩
      simp only [Good, IsEdge, sx, and_true]; omega
  rw [h, Finset.card_image_of_injective, Nat.card_Icc]
  · omega
  · intro i j hij
    simp only [Prod.mk.injEq] at hij
    omega

theorem count_F (m : ℕ) : (F (m + 2)).card + 2 * (m / 2) = 4 * (Q (m + 1)).card + 1 := by
  have h := count (F (m + 2)) (FInv_F m)
  rw [← Finset.filter_filter, ← Q_eq, c_card] at h
  exact h

end OMA.A182839H

theorem OMA.solution : type_of% @OMA.S_oeis_a182839.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 := OMA.A182839H.count_F k
  have h2 : (OMA.A182839H.F (k + 3)).card + 2 * ((k + 1) / 2) =
      4 * (OMA.A182839H.Q (k + 2)).card + 1 := OMA.A182839H.count_F (k + 1)
  have key : (4 : ℤ) * OMA.S_oeis_a182839.a182839 (k + 2) =
      OMA.S_oeis_a182839.a182841 (k + 2 + 1) + (OMA.S_oeis_a182839.a010673 (k + 2) : ℤ) := by
    simp only [OMA.S_oeis_a182839.a182839, OMA.S_oeis_a182839.a182841,
      OMA.S_oeis_a182839.a010673, OMA.S_oeis_a182839.a182838, OMA.S_oeis_a182839.a182840,
      Nat.add_sub_cancel]
    change (4 : ℤ) * (((OMA.A182839H.Q (k + 2)).card : ℤ) - (OMA.A182839H.Q (k + 1)).card) =
      ((OMA.A182839H.F (k + 3)).card : ℤ) - (OMA.A182839H.F (k + 2)).card + ((2 * ((k + 2) % 2) : ℕ) : ℤ)
    omega
  rw [eq_div_iff (by norm_num)]
  have := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at this
  linarith
