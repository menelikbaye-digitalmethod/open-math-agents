import FormalConjectures.Wikipedia.HajosConjecture

/-!
Catlin's construction (1979), https://doi.org/10.1016/0095-8956(79)90062-5.

The 13-vertex graph and the universal-vertex argument follow the incumbent
Left to Solve proof (PRs #800 and #66759). The cut argument injects pairs of
branch indices directly into the unused vertices of the separator. To bound the
chromatic number, the finite check runs over triples of bags.
-/

open SimpleGraph HajosConjecture

namespace CP

variable {V : Type*}

def cn (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | none, none => False
    | _, _ => True
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by rintro (_ | a) <;> first | exact id | exact G.loopless.irrefl _⟩

private theorem sw {G : SimpleGraph V} {u v : Option V}
    (p : (cn G).Walk u v) (hp : none ∉ p.support) :
    ∀ a b, some a = u → some b = v → ∃ q : G.Walk a b, q.support.map some = p.support := by
  induction p with
  | nil =>
    rintro a b rfl h
    obtain rfl := Option.some.inj h
    exact ⟨.nil, rfl⟩
  | @cons u w v e p ih =>
    rintro a b rfl hb
    have ht : none ∉ p.support := fun h => hp (List.mem_cons_of_mem _ h)
    cases w with
    | none => exact (ht p.start_mem_support).elim
    | some c =>
      obtain ⟨q, hq⟩ := ih ht c b rfl hb
      exact ⟨q.cons e, congrArg (List.cons (some a)) hq⟩

private theorem im {X : Type*} {H : SimpleGraph X} {a b x : X}
    (p : H.Walk a b) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons e q =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    have hq := hx.resolve_left ha
    rw [← q.dropLast_support_concat] at hq
    exact (List.mem_append.mp hq).resolve_right (by simpa only [List.mem_singleton] using hb)

-- Omit the apex if it is a b, or an endpoint of an ed using it internally.
private theorem ov {n : ℕ} {G : SimpleGraph V} {f : Fin (n + 1) → Option V}
    {P : ∀ a b, (completeGraph _).Adj a b → (cn G).Walk (f a) (f b)}
    (M : IsSubdivisionModel (completeGraph _) (cn G) f P) :
    ∃ d, (∀ a, a ≠ d → f a ≠ none) ∧ ∀ a b h, a ≠ d → b ≠ d →
      none ∉ (P a b h).support.tail.dropLast := by
  classical
  by_cases hf : ∃ a, f a = none
  · obtain ⟨d, hd⟩ := hf
    exact ⟨d, fun a ha h => ha (M.injective (h.trans hd.symm)),
      fun a b h _ _ hx => M.internal_avoid a b h none hx ⟨d, hd⟩⟩
  push Not at hf
  by_cases he : ∃ a b h, none ∈ (P a b h).support.tail.dropLast
  · obtain ⟨d, e, h, hm⟩ := he
    refine ⟨d, fun a _ => hf a, fun a b h' ha hb => ?_⟩
    apply M.internal_disjoint d e h a b h' _ none hm
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨e₁, _⟩ | ⟨e₂, _⟩
    · exact ha e₁.symm
    · exact hb e₂.symm
  · exact ⟨0, fun a _ => hf a, fun a b h _ _ hm => he ⟨a, b, h, hm⟩⟩

theorem uc {n : ℕ} {G : SimpleGraph V} :
    ContainsSubdivision (completeGraph (Fin (n + 1))) (cn G) →
    ContainsSubdivision (completeGraph (Fin n)) G := by
  classical
  rintro ⟨f, P, M⟩
  obtain ⟨d, hf, hP⟩ := ov M
  let j := d.succAbove
  have hj : Function.Injective j := Fin.succAbove_right_injective
  have hn (a) : j a ≠ d := Fin.succAbove_ne _ _
  have hs (a) : ∃ v, some v = f (j a) := by
    cases e : f (j a) with
    | none => exact (hf _ (hn a) e).elim
    | some v => exact ⟨v, rfl⟩
  choose g hg using hs
  let ed {a b : Fin n} (h : (completeGraph _).Adj a b) :
      (completeGraph _).Adj (j a) (j b) := fun he => h (hj he)
  have hq (a b) (h : (completeGraph _).Adj a b) :
      ∃ q : G.Walk (g a) (g b), q.support.map some = (P (j a) (j b) (ed h)).support := by
    apply sw _ _ _ _ (hg a) (hg b)
    intro hx
    apply hP _ _ _ (hn a) (hn b)
    exact im _ hx (hf _ (hn a)).symm (hf _ (hn b)).symm
  choose Q hQ using hq
  have mem (a b) (h : (completeGraph _).Adj a b) (x : V)
      (hx : x ∈ (Q a b h).support.tail.dropLast) :
      some x ∈ (P (j a) (j b) (ed h)).support.tail.dropLast := by
    rw [← hQ a b h]
    simpa only [List.map_tail, List.map_dropLast] using List.mem_map_of_mem (f := some) hx
  refine ⟨g, Q, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b eq
    exact hj (M.injective ((hg a).symm.trans ((congrArg some eq).trans (hg b))))
  · intro a b h
    have hp := (M.isPath (j a) (j b) (ed h)).support_nodup
    rw [← hQ a b h] at hp
    exact (Walk.isPath_def _).mpr (List.Nodup.of_map _ hp)
  · rintro a b h x hx ⟨c, rfl⟩
    exact M.internal_avoid _ _ _ _ (mem _ _ _ _ hx) ⟨j c, (hg c).symm⟩
  · intro a b h c e h' hne x hx hx'
    apply M.internal_disjoint _ _ _ _ _ _ _ _ (mem _ _ h x hx) (mem _ _ h' x hx')
    simpa [Sym2.eq_iff, hj.eq_iff] using hne

theorem bc (G : SimpleGraph (Fin 13))
    (ht : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    (7 : ℕ∞) ≤ G.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  by_contra! hm
  have hsize : Fintype.card (Fin m) * 2 < Fintype.card (Fin 13) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => C v) hsize
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases ht a b c hab hac hbc with h | h | h
  · exact C.valid h (ha.trans hb.symm)
  · exact C.valid h (ha.trans hc.symm)
  · exact C.valid h (hb.trans hc.symm)

theorem cc {V : Type*} {G : SimpleGraph V} (H : SimpleGraph (Option V))
    (ha : ∀ x : V, H.Adj (some x) none)
    (he : ∀ {x y}, G.Adj x y → H.Adj (some x) (some y))
    {n : ℕ} (hn : (n : ℕ∞) ≤ G.chromaticNumber) :
    ((n + 1 : ℕ) : ℕ∞) ≤ H.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  cases m with
  | zero => exact Fin.elim0 (C none)
  | succ m =>
    let e := (finSuccAboveEquiv (C none)).symm
    have hcolor := Coloring.mk (G := G)
      (fun x => e ⟨C (some x), C.valid (ha x)⟩)
      (fun {x y} h heq => C.valid (he h) (congrArg Subtype.val (e.injective heq)))
    exact Nat.succ_le_succ (le_chromaticNumber_iff_coloring.mp hn m hcolor)

private def bag (v : Fin 13) : Fin 5 :=
  if v < 3 then 0 else if v < 6 then 1 else if v < 8 then 2 else if v < 11 then 3 else 4

private def n (i j : Fin 5) : Bool := decide (i + 1 = j ∨ j + 1 = i)

def bg : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ (bag u = bag v ∨ n (bag u) (bag v))
  symm := ⟨by
    rintro u v ⟨huv, h | h⟩
    · exact ⟨huv.symm, Or.inl h.symm⟩
    · exact ⟨huv.symm, Or.inr (by simpa [n, or_comm] using h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem bt : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
    bg.Adj a b ∨ bg.Adj a c ∨ bg.Adj b c := by
  have labels : ∀ i j k : Fin 5,
      (i = j ∨ n i j = true) ∨ (i = k ∨ n i k = true) ∨ (j = k ∨ n j k = true) := by
    decide +kernel
  intro a b c hab hac hbc
  rcases labels (bag a) (bag b) (bag c) with h | (h | h)
  · exact Or.inl ⟨hab, h⟩
  · exact Or.inr (Or.inl ⟨hac, h⟩)
  · exact Or.inr (Or.inr ⟨hbc, h⟩)

private def ls (B : Finset (Fin 13)) (i : Fin 5) := B.filter (fun v => bag v = i)

private def rs (B : Finset (Fin 13)) (i : Fin 5) :=
  B.filter (fun v => bag v ≠ i ∧ n i (bag v) = false)

private def bd (B : Finset (Fin 13)) (i : Fin 5) :=
  (Finset.univ \ B).filter (fun v => n i (bag v) = true)

-- Any walk from a bag to a non-neighboring bag must enter a neighboring bag.
private theorem walk_exit {a b : Fin 13} (p : bg.Walk a b) (i : Fin 5)
    (ha : bag a = i) (hb : bag b ≠ i) :
    ∃ x ∈ p.support, n i (bag x) = true := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a v b h p ih =>
    by_cases hv : bag v = i
    · obtain ⟨x, hx, hn⟩ := ih hv hb
      exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩
    · refine ⟨v, List.mem_cons_of_mem _ p.start_mem_support, ?_⟩
      exact ha ▸ (h.2.resolve_left (fun he => hv (he.symm.trans ha)))

-- Check the five possible cuts for every placement of the seven b vertices.
set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem ce : ∀ B ∈ (Finset.univ : Finset (Fin 13)).powersetCard 7,
    ∃ i : Fin 5, (bd B i).card < (ls B i).card * (rs B i).card := by
  refine @of_decide_eq_true _ Finset.decidableDforallFinset ?_
  decide +kernel

open Finset

private theorem base_no_subdivision : ¬ ContainsSubdivision (completeGraph (Fin 7)) bg := by
  classical
  rintro ⟨f, P, M⟩
  let e : Fin 7 ↪ Fin 13 := ⟨f, M.injective⟩
  let B := univ.map e
  have hB (v) : v ∈ B ↔ v ∈ Set.range f := by simp [B, e, Set.mem_range]
  obtain ⟨i, hi⟩ := ce B (mem_powersetCard.mpr ⟨subset_univ _, by simp [B]⟩)
  let L : Finset (Fin 7) := univ.filter fun v => bag (f v) = i
  let R : Finset (Fin 7) := univ.filter fun v => bag (f v) ≠ i ∧ n i (bag (f v)) = false
  have left_bag (v : L) : bag (f v) = i := (mem_filter.mp v.2).2
  have right_bag (v : R) : bag (f v) ≠ i ∧ n i (bag (f v)) = false :=
    (mem_filter.mp v.2).2
  let edge (p : L × R) : (completeGraph (Fin 7)).Adj p.1 p.2 :=
    fun h => (right_bag p.2).1 (h ▸ left_bag p.1)
  have hit (p : L × R) : ∃ x ∈ bd B i, x ∈ (P p.1 p.2 (edge p)).support.tail.dropLast := by
    obtain ⟨x, hx, hn⟩ := walk_exit (P p.1 p.2 (edge p)) i (left_bag p.1) (right_bag p.2).1
    have self : ∀ j : Fin 5, n j j = false := by decide
    have hx' := im (P p.1 p.2 (edge p)) hx
      (by rintro rfl; simp [left_bag p.1, self] at hn)
      (by rintro rfl; simp [(right_bag p.2).2] at hn)
    exact ⟨x, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
      fun h => M.internal_avoid _ _ _ _ hx' ((hB x).mp h)⟩, hn⟩, hx'⟩
  choose x hx hwalk using hit
  have hinj : Function.Injective (fun p : L × R => (⟨x p, hx p⟩ : bd B i)) := by
    intro p q h
    have he : s((p.1 : Fin 7), (p.2 : Fin 7)) = s((q.1 : Fin 7), (q.2 : Fin 7)) := by
      by_contra hne
      have hvertex : x p = x q := congrArg Subtype.val h
      apply M.internal_disjoint _ _ (edge p) _ _ (edge q) hne _ (hwalk p)
      rw [hvertex]
      exact hwalk q
    rcases Sym2.eq_iff.mp he with hl | hr
    · exact Prod.ext (Subtype.ext hl.1) (Subtype.ext hl.2)
    · exact ((right_bag q.2).1 (hr.1 ▸ left_bag p.1)).elim
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_coe] at hle
  have hleft : (ls B i).card = L.card := by simp [ls, B, filter_map, e, L]
  have hright : (rs B i).card = R.card := by simp [rs, B, filter_map, e, R]
  exact hi.not_ge (by simpa only [hleft, hright] using hle)

end CP

open CP

theorem OMA.solution : type_of% @HajosConjecture.hajos_conjecture.variants.catlin := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨Fin 13, inferInstance, bg, bc _ bt, base_no_subdivision⟩
  | succ n hn ih =>
    obtain ⟨V, _, G, hc, hs⟩ := ih
    exact ⟨Option V, inferInstance, cn G, cc _ (fun _ => trivial) (fun h => h) hc,
      fun h => hs (uc h)⟩
