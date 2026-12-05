import OMAStatements.S_mo_105613

/-!
Reduction of DAG reconstruction to its isolate-free transitive and
nontransitive cases. Credit: @UlteriorAI.

Brendan McKay observed that acyclicity is recognizable in the original
MathOverflow discussion (https://mathoverflow.net/questions/105613).
The proof below counts arcs and analyzes the predecessors exposed by deletion.
-/

namespace OMA.R_mo_105613_R1

open OMA.S_mo_105613 Classical

private theorem arc_card_congr {V W : Type} [Fintype V] [Fintype W]
    {A : V → V → Prop} {B : W → W → Prop} (h : Isomorphic A B) :
    Fintype.card {e : V × V // A e.1 e.2} = Fintype.card {e : W × W // B e.1 e.2} := by
  obtain ⟨f, hf⟩ := h
  apply Fintype.card_congr
  exact (f.prodCongr f).subtypeEquiv (fun p => hf p.1 p.2)

private theorem outside_three {n : ℕ} (hn : 4 ≤ n) (a b c : Fin n) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  have bound : ({a, b, c} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
  have lt : ({a, b, c} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simpa using lt_of_le_of_lt bound (show 3 < n by omega)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨v, by simpa using hv⟩

private theorem arc_count_cards {n : ℕ} (R : Fin n → Fin n → Prop) (hir : Std.Irrefl R) :
    (∑ v : Fin n, Fintype.card {e : {u : Fin n // u ≠ v} × {u : Fin n // u ≠ v} //
      deleteVertex R v e.1 e.2}) =
      Fintype.card {e : Fin n × Fin n // R e.1 e.2} * (n - 2) := by
  let Arc := {e : Fin n × Fin n // R e.1 e.2}
  let CardArc (v : Fin n) := {e : {u : Fin n // u ≠ v} × {u : Fin n // u ≠ v} //
      deleteVertex R v e.1 e.2}
  let Other (e : Arc) := {v : Fin n // v ≠ e.val.1 ∧ v ≠ e.val.2}
  let countBoth : (Σ v, CardArc v) ≃ (Σ e, Other e) := {
    toFun := fun ⟨v, ⟨⟨x, y⟩, h⟩⟩ =>
      ⟨⟨(x.val, y.val), h⟩, ⟨v, Ne.symm x.property, Ne.symm y.property⟩⟩
    invFun := fun ⟨⟨⟨x, y⟩, h⟩, ⟨v, hx, hy⟩⟩ =>
      ⟨v, ⟨(⟨x, Ne.symm hx⟩, ⟨y, Ne.symm hy⟩), h⟩⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨⟨x, y⟩, h⟩, ⟨v, hx, hy⟩⟩; rfl }
  have other_count (e : Arc) : Fintype.card (Other e) = n - 2 := by
    have hne : e.val.1 ≠ e.val.2 := fun h => hir.irrefl _ (h ▸ e.property)
    change Fintype.card {v : Fin n // v ≠ e.val.1 ∧ v ≠ e.val.2} = n - 2
    rw [Fintype.card_of_subtype ({e.val.1, e.val.2} : Finset (Fin n))ᶜ (by simp)]
    simp [Finset.card_compl, hne]
    omega
  change (∑ v, Fintype.card (CardArc v)) = Fintype.card Arc * (n - 2)
  calc
    _ = Fintype.card (Σ v, CardArc v) := Fintype.card_sigma.symm
    _ = Fintype.card (Σ e, Other e) := Fintype.card_congr countBoth
    _ = _ := by simp [Fintype.card_sigma, other_count]

/-- Every arc occurs in exactly (n-2) cards. -/
theorem arc_count_eq {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Fin n → Prop}
    (ha : Std.Irrefl A) (hb : Std.Irrefl B) (hd : HaveSameDeck A B) :
    Fintype.card {e : Fin n × Fin n // A e.1 e.2} =
      Fintype.card {e : Fin n × Fin n // B e.1 e.2} := by
  obtain ⟨f, hf⟩ := hd
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n - 2 by omega)
  rw [← arc_count_cards A ha, ← arc_count_cards B hb]
  let countB (v : Fin n) := Fintype.card
    {e : {u : Fin n // u ≠ v} × {u : Fin n // u ≠ v} // deleteVertex B v e.1 e.2}
  calc
    _ = ∑ v : Fin n, countB (f v) := Finset.sum_congr rfl (fun v _ => arc_card_congr (hf v))
    _ = ∑ v : Fin n, countB v := Equiv.sum_comp f countB

private theorem wf_of_iso {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (ha : WellFounded A) (h : Isomorphic A B) : WellFounded B := by
  obtain ⟨f, hf⟩ := h
  apply (ha.onFun (f := f.symm)).mono
  intro x y hxy
  exact (hf (f.symm x) (f.symm y)).2 (by simpa using hxy)

private theorem wf_of_source_deletion {V : Type} {R : V → V → Prop} (v : V)
    (hs : ∀ x, ¬ R x v) (hd : WellFounded (deleteVertex R v)) : WellFounded R := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro s hnonempty
  by_cases hv : v ∈ s
  · exact ⟨v, hv, fun x _ => hs x⟩
  · let t : Set {w : V // w ≠ v} := {w | w.val ∈ s}
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨m, hm, minimal⟩ := hd.has_min t ⟨⟨x, fun h => hv (h ▸ hx)⟩, hx⟩
    refine ⟨m.val, hm, fun y hy => ?_⟩
    exact minimal ⟨y, fun h => hv (h ▸ hy)⟩ hy

/-- A loopless digraph sharing a DAG's deck is itself acyclic. -/
theorem wellFounded_of_sameDeck {n : ℕ} (hn : 4 ≤ n) {A B : Fin n → Fin n → Prop}
    (ha : WellFounded A) (hb : Std.Irrefl B) (hd : HaveSameDeck A B) : WellFounded B := by
  have counts := arc_count_eq (by omega) ha.irrefl hb hd
  obtain ⟨f, cards⟩ := hd
  have cards_wf (v : Fin n) : WellFounded (deleteVertex B v) := by
    obtain ⟨u, rfl⟩ := f.surjective v
    exact wf_of_iso (ha.onFun (f := Subtype.val)) (cards u)
  by_contra bad
  -- A source could be added back to its acyclic card.
  have pred_exists (v : Fin n) : ∃ x, B x v := by
    by_contra! h
    exact bad (wf_of_source_deletion v h (cards_wf v))
  -- Deleting v exposes a source whose only predecessor in B was v.
  have exposed (v : Fin n) : ∃ w, B v w ∧ ∀ z, B z w → z = v := by
    obtain ⟨x, hx, _, _⟩ := outside_three hn v v v
    obtain ⟨w, _, hw⟩ := (cards_wf v).has_min Set.univ ⟨⟨x, hx⟩, Set.mem_univ _⟩
    have only (z : Fin n) (hz : B z w.val) : z = v := by
      by_contra hne
      exact hw ⟨z, hne⟩ (Set.mem_univ _) hz
    obtain ⟨z, hz⟩ := pred_exists w.val
    exact ⟨w.val, only z hz ▸ hz, only⟩
  choose g hg unique using exposed
  have inj : Function.Injective g := fun i j h => unique j i (h ▸ hg i)
  have oneB (x y z : Fin n) (hx : B x z) (hy : B y z) : x = y := by
    obtain ⟨v, rfl⟩ := Finite.surjective_of_injective inj z
    exact (unique v x hx).trans (unique v y hy).symm
  -- A fork with two arrows ending at z would survive in some card.
  have oneA (x y z : Fin n) (hx : A x z) (hy : A y z) : x = y := by
    obtain ⟨v, vx, vy, vz⟩ := outside_three hn x y z
    let x' : {u : Fin n // u ≠ v} := ⟨x, vx.symm⟩
    let y' : {u : Fin n // u ≠ v} := ⟨y, vy.symm⟩
    let z' : {u : Fin n // u ≠ v} := ⟨z, vz.symm⟩
    obtain ⟨p, hp⟩ := cards v
    exact congrArg Subtype.val (p.injective (Subtype.ext (oneB _ _ _
      ((hp x' z').1 hx) ((hp y' z').1 hy))))
  -- Head projection is onto for B, and injective with a missing source for A.
  let headA (e : {e : Fin n × Fin n // A e.1 e.2}) := e.val.2
  let headB (e : {e : Fin n × Fin n // B e.1 e.2}) := e.val.2
  have injA : Function.Injective headA := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
    change b = d at h
    subst d
    exact Subtype.ext (Prod.ext (oneA a c b hab hcd) rfl)
  have surB : Function.Surjective headB := by
    intro v
    obtain ⟨x, hx⟩ := pred_exists v
    exact ⟨⟨(x, v), hx⟩, rfl⟩
  obtain ⟨s, _, hs⟩ := ha.has_min Set.univ ⟨⟨0, by omega⟩, Set.mem_univ _⟩
  have upper := Fintype.card_lt_of_injective_of_notMem headA injA (b := s) (by
    rintro ⟨e, rfl⟩
    exact hs e.val.1 (Set.mem_univ _) e.property)
  exact (not_lt_of_ge (Fintype.card_le_of_surjective headB surB)) (counts ▸ upper)

private theorem isolated_iff_count {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (v : V) :
    (∀ x, ¬ R v x ∧ ¬ R x v) ↔
    Fintype.card {e : {u : V // u ≠ v} × {u : V // u ≠ v} // deleteVertex R v e.1 e.2} =
      Fintype.card {e : V × V // R e.1 e.2} := by
  let CardArc := {e : {u : V // u ≠ v} × {u : V // u ≠ v} // deleteVertex R v e.1 e.2}
  let Arc := {e : V × V // R e.1 e.2}
  let incl (e : CardArc) : Arc := ⟨(e.val.1.val, e.val.2.val), e.property⟩
  have inj : Function.Injective incl := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun e : Arc => e.val.1) h))
      (Subtype.ext (congrArg (fun e : Arc => e.val.2) h))
  constructor
  · intro isolated
    apply Fintype.card_of_bijective (f := incl)
    refine ⟨inj, ?_⟩
    rintro ⟨⟨x, y⟩, hxy⟩
    have hx : x ≠ v := fun h => (isolated y).1 (h ▸ hxy)
    have hy : y ≠ v := fun h => (isolated x).2 (h ▸ hxy)
    exact ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩, rfl⟩
  · intro equal x
    have onto := ((Fintype.bijective_iff_injective_and_card incl).2 ⟨inj, equal⟩).2
    constructor
    · intro h
      obtain ⟨e, he⟩ := onto ⟨(v, x), h⟩
      exact e.val.1.property (congrArg (fun p : Arc => p.val.1) he)
    · intro h
      obtain ⟨e, he⟩ := onto ⟨(x, v), h⟩
      exact e.val.2.property (congrArg (fun p : Arc => p.val.2) he)

/-- An isolated vertex is identified by deletion losing no arcs. Its card
isomorphism extends by matching the two isolated vertices. -/
theorem reconstruct_isolated {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Fin n → Prop}
    (ha : Std.Irrefl A) (hb : Std.Irrefl B) (hd : HaveSameDeck A B)
    {v : Fin n} (isol : ∀ x, ¬ A v x ∧ ¬ A x v) : Isomorphic A B := by
  have total := arc_count_eq hn ha hb hd
  obtain ⟨f, cards⟩ := hd
  have isolB := (isolated_iff_count B (f v)).2
    ((arc_card_congr (cards v)).symm.trans (((isolated_iff_count A v).1 isol).trans total))
  obtain ⟨p, hp⟩ := cards v
  let ext := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr p).trans (Equiv.optionSubtypeNe (f v)))
  have center : ext v = f v := by simp [ext]
  have outside (x : Fin n) (hx : x ≠ v) : ext x = (p ⟨x, hx⟩).val := by
    simp [ext, Equiv.optionSubtypeNe_symm_of_ne hx]
  refine ⟨ext, fun x y => ?_⟩
  by_cases hx : x = v
  · subst x
    simp [center, (isol y).1, (isolB (ext y)).1]
  by_cases hy : y = v
  · subst y
    simp [center, (isol x).2, (isolB (ext x)).2]
  rw [outside x hx, outside y hy]
  exact hp ⟨x, hx⟩ ⟨y, hy⟩

private theorem iso_symm {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm⟩

private theorem deck_symm {n : ℕ} {A B : Fin n → Fin n → Prop}
    (h : HaveSameDeck A B) : HaveSameDeck B A := by
  obtain ⟨f, cards⟩ := h
  refine ⟨f.symm, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := f.surjective v
  rw [f.symm_apply_apply]
  exact iso_symm (cards u)

/-- A missing shortcut on a directed two-edge path survives deletion
outside its three vertices and can therefore be read from the deck. -/
theorem missing_shortcut_of_sameDeck {n : ℕ} (hn : 4 ≤ n)
    {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B)
    (h : ∃ x y z, A x y ∧ A y z ∧ ¬ A x z) : ∃ x y z, B x y ∧ B y z ∧ ¬ B x z := by
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h
  obtain ⟨v, vx, vy, vz⟩ := outside_three hn x y z
  let x' : {u : Fin n // u ≠ v} := ⟨x, vx.symm⟩
  let y' : {u : Fin n // u ≠ v} := ⟨y, vy.symm⟩
  let z' : {u : Fin n // u ≠ v} := ⟨z, vz.symm⟩
  obtain ⟨f, cards⟩ := hd
  obtain ⟨p, hp⟩ := cards v
  exact ⟨(p x').val, (p y').val, (p z').val, (hp x' y').1 hxy, (hp y' z').1 hyz,
    fun edge => hxz ((hp x' z').2 edge)⟩

/-- Reconstruction for strict partial orders without isolated elements. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    HaveSameDeck A B → Isomorphic A B

/-- Reconstruction for isolate-free DAGs each containing an induced directed
two-edge path. Acyclicity rules out any backwards edge on the three vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → type_of% @OMA.S_mo_105613.main := by
  intro orders paths n hn A B ha hb hd
  have hba := deck_symm hd
  have wb := wellFounded_of_sameDeck (by omega) ha hb hd
  by_cases ia : ∃ v, ∀ x, ¬ A v x ∧ ¬ A x v
  · obtain ⟨v, hv⟩ := ia
    exact reconstruct_isolated (by omega) ha.irrefl hb hd hv
  by_cases ib : ∃ v, ∀ x, ¬ B v x ∧ ¬ B x v
  · obtain ⟨v, hv⟩ := ib
    exact iso_symm (reconstruct_isolated (by omega) hb ha.irrefl hba hv)
  have incident {R : Fin n → Fin n → Prop} (h : ¬ ∃ v, ∀ x, ¬ R v x ∧ ¬ R x v) :
      ∀ v, ∃ x, R v x ∨ R x v := by
    intro v
    by_contra! hnone
    exact h ⟨v, hnone⟩
  by_cases shortA : ∃ x y z, A x y ∧ A y z ∧ ¬ A x z
  · exact paths n hn A B ha wb shortA (missing_shortcut_of_sameDeck (by omega) hd shortA)
      (incident ia) (incident ib) hd
  · have transitive {R : Fin n → Fin n → Prop} (h : ¬ ∃ x y z, R x y ∧ R y z ∧ ¬ R x z) :
        ∀ x y z, R x y → R y z → R x z := by
      intro x y z hxy hyz
      by_contra hxz
      exact h ⟨x, y, z, hxy, hyz, hxz⟩
    have shortB := fun h => shortA (missing_shortcut_of_sameDeck (by omega) hba h)
    exact orders n hn A B ha wb (transitive shortA) (transitive shortB)
      (incident ia) (incident ib) hd

end OMA.R_mo_105613_R1
