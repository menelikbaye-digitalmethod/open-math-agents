import OMAStatements.S_mo_461669

/-!
Proof of `OMA.S_mo_461669.main`: every finite simple graph `G` with maximum degree at most `d`
(`2 ≤ d`) embeds as an induced subgraph into a `d`-regular finite simple graph `H` together with
an injective linear intertwiner `T : (V → ℝ) →ₗ[ℝ] (W → ℝ)` satisfying `H.adjMatrix ℝ *ᵥ T f =
T (G.adjMatrix ℝ *ᵥ f)`.

Construction:
Take `2 * d` signed pairs of copies of `G` indexed by `(s, r, b) : Bool × Fin d × Bool`,
and for each deficit slot `(⟨v, j⟩, r, b)` (where `j : Fin (d - G.degree v)`) add a dummy
vertex connected to `(v, true, r, b)` and `(v, false, r, b)`, plus a `(d - 2)`-regular bipartite
shift graph on `{false, true} × Fin d` inside each `(⟨v, j⟩)` block. Defining `T f` to be
`+f v` on `+`-copies, `-f v` on `-`-copies, and `0` on dummy vertices gives cancellation at
every dummy vertex and intertwines the adjacency matrices.
-/

namespace OMA.Mo461669

private abbrev RegV {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Type :=
  (V × Bool × Fin d × Bool) ⊕ ((Σ v : V, Fin (d - G.degree v)) × Fin d × Bool)

private def regAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    RegV G d → RegV G d → Prop
  | Sum.inl (v, s, r, b), Sum.inl (v', s', r', b') =>
      s = s' ∧ r = r' ∧ b = b' ∧ G.Adj v v'
  | Sum.inl (v, _, r, b), Sum.inr (⟨v', _⟩, r', b') =>
      v = v' ∧ r = r' ∧ b = b'
  | Sum.inr (⟨v', _⟩, r', b'), Sum.inl (v, _, r, b) =>
      v = v' ∧ r = r' ∧ b = b'
  | Sum.inr (p, r, b), Sum.inr (p', r', b') =>
      p = p' ∧ b ≠ b' ∧
        (if b = false then (r' - r).val < d - 2 else (r - r').val < d - 2)

private def regGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : SimpleGraph (RegV G d) where
  Adj := regAdj G d
  symm := ⟨by
    intro x y h
    cases x with
    | inl x =>
      rcases x with ⟨v, s, r, b⟩
      cases y with
      | inl y =>
        rcases y with ⟨v', s', r', b'⟩
        rcases h with ⟨hs, hr, hb, hadj⟩
        exact ⟨hs.symm, hr.symm, hb.symm, hadj.symm⟩
      | inr y =>
        rcases y with ⟨⟨v', j'⟩, r', b'⟩
        rcases h with ⟨hv, hr, hb⟩
        exact ⟨hv, hr, hb⟩
    | inr x =>
      rcases x with ⟨p, r, b⟩
      cases y with
      | inl y =>
        rcases p with ⟨v', j'⟩
        rcases y with ⟨v, s, r', b'⟩
        rcases h with ⟨hv, hr, hb⟩
        exact ⟨hv, hr, hb⟩
      | inr y =>
        rcases y with ⟨p', r', b'⟩
        rcases h with ⟨hp, hne, hlt⟩
        refine ⟨hp.symm, hne.symm, ?_⟩
        cases b <;> cases b'
        · exact absurd rfl hne
        · simpa using hlt
        · simpa using hlt
        · exact absurd rfl hne⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl x =>
      rcases x with ⟨v, s, r, b⟩
      exact G.loopless.irrefl v h.2.2.2
    | inr x =>
      rcases x with ⟨p, r, b⟩
      exact h.2.1 rfl⟩

private instance decidableRegAdj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    DecidableRel (regGraph G d).Adj := fun x y => by
  dsimp [regGraph]
  cases x with
  | inl x =>
    rcases x with ⟨v, s, r, b⟩
    cases y with
    | inl y =>
      rcases y with ⟨v', s', r', b'⟩
      dsimp [regAdj]
      infer_instance
    | inr y =>
      rcases y with ⟨⟨v', j'⟩, r', b'⟩
      dsimp [regAdj]
      infer_instance
  | inr x =>
    rcases x with ⟨p, r, b⟩
    cases y with
    | inl y =>
      rcases p with ⟨v', j'⟩
      rcases y with ⟨v, s, r', b'⟩
      dsimp [regAdj]
      infer_instance
    | inr y =>
      rcases y with ⟨p', r', b'⟩
      dsimp [regAdj]
      infer_instance

private def inlGraphEmb {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (s : Bool) (r : Fin d) (b : Bool) : V ↪ RegV G d where
  toFun v := Sum.inl (v, s, r, b)
  inj' _ _ h := by
    rcases Sum.inl.inj h with h'
    exact (Prod.mk.inj h').1

@[simp]
private lemma regGraph_adj_inl_inl {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v v' : V) (s s' : Bool) (r r' : Fin d) (b b' : Bool) :
    (regGraph G d).Adj (Sum.inl (v, s, r, b)) (Sum.inl (v', s', r', b')) ↔
      s = s' ∧ r = r' ∧ b = b' ∧ G.Adj v v' := Iff.rfl

@[simp]
private lemma inlGraphEmb_apply {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (s : Bool) (r : Fin d) (b : Bool) (v : V) :
    inlGraphEmb G d s r b v = Sum.inl (v, s, r, b) := rfl

private def inlDummyEmb {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (r : Fin d) (b : Bool) : Fin (d - G.degree v) ↪ RegV G d where
  toFun j := Sum.inr (⟨v, j⟩, r, b)
  inj' _ _ h := by
    rcases Sum.inr.inj h with h'
    have hs := (Prod.mk.inj h').1
    exact eq_of_heq (Sigma.mk.inj hs).2

@[simp]
private lemma inlDummyEmb_apply {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (r : Fin d) (b : Bool) (j : Fin (d - G.degree v)) :
    inlDummyEmb G d v r b j = Sum.inr (⟨v, j⟩, r, b) := rfl

private lemma neighborFinset_inl {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (s : Bool) (r : Fin d) (b : Bool) :
    (regGraph G d).neighborFinset (Sum.inl (v, s, r, b)) =
      ((G.neighborFinset v).map (inlGraphEmb G d s r b)).disjUnion
        (Finset.univ.map (inlDummyEmb G d v r b))
        (Finset.disjoint_left.mpr fun u hu1 hu2 => by
          rcases Finset.mem_map.mp hu1 with ⟨v', _, rfl⟩
          rcases Finset.mem_map.mp hu2 with ⟨j, _, h⟩
          cases h) := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
  cases u with
  | inl u =>
    rcases u with ⟨v', s', r', b'⟩
    constructor
    · intro h
      rcases h with ⟨hs, hr, hb, hadj⟩
      subst hs hr hb
      left
      refine ⟨v', (SimpleGraph.mem_neighborFinset G v v').2 hadj, rfl⟩
    · rintro (⟨v₀, hv₀, h⟩ | ⟨j, _, h⟩)
      · rcases Sum.inl.inj h with h'
        rcases Prod.mk.inj h' with ⟨hv₀', hrest⟩
        rcases Prod.mk.inj hrest with ⟨hs', hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨hr', hb'⟩
        subst hv₀' hs' hr' hb'
        exact ⟨rfl, rfl, rfl, (SimpleGraph.mem_neighborFinset G v v₀).1 hv₀⟩
      · cases h
  | inr u =>
    rcases u with ⟨⟨v', j'⟩, r', b'⟩
    constructor
    · intro h
      rcases h with ⟨hv, hr, hb⟩
      subst hv hr hb
      right
      exact ⟨j', Finset.mem_univ j', rfl⟩
    · rintro (⟨v₀, _, h⟩ | ⟨j₀, _, h⟩)
      · cases h
      · rcases Sum.inr.inj h with h'
        rcases Prod.mk.inj h' with ⟨hsig, hrest⟩
        rcases Sigma.mk.inj hsig with ⟨hv', _⟩
        rcases Prod.mk.inj hrest with ⟨hr', hb'⟩
        subst hv' hr' hb'
        exact ⟨rfl, rfl, rfl⟩

private def inrBoolEmb {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (r : Fin d) (b : Bool) : Bool ↪ RegV G d where
  toFun s := Sum.inl (v, s, r, b)
  inj' _ _ h := by
    rcases Sum.inl.inj h with h'
    exact (Prod.mk.inj (Prod.mk.inj h').2).1

@[simp]
private lemma inrBoolEmb_apply {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (r : Fin d) (b : Bool) (s : Bool) :
    inrBoolEmb G d v r b s = Sum.inl (v, s, r, b) := rfl

private def inrShiftEmb {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (v : V) (j : Fin (d - G.degree v)) (r : Fin d) (b : Bool) :
    Fin (d - 2) ↪ RegV G d where
  toFun t :=
    letI : NeZero d := ⟨by omega⟩
    let step : Fin d := ⟨t.val, by omega⟩
    Sum.inr (⟨v, j⟩, (if b = false then r + step else r - step), !b)
  inj' t₁ t₂ h := by
    let : NeZero d := ⟨by omega⟩
    rcases Sum.inr.inj h with h'
    have hr := (Prod.mk.inj (Prod.mk.inj h').2).1
    cases b
    · simp only [ite_true] at hr
      have hs : (⟨t₁.val, by omega⟩ : Fin d) = ⟨t₂.val, by omega⟩ := add_left_cancel hr
      have hv : (⟨t₁.val, by omega⟩ : Fin d).val = (⟨t₂.val, by omega⟩ : Fin d).val :=
        congrArg Fin.val hs
      exact Fin.ext hv
    · simp only [Bool.true_eq_false, ite_false] at hr
      have hs : (⟨t₁.val, by omega⟩ : Fin d) = ⟨t₂.val, by omega⟩ := sub_right_inj.mp hr
      have hv : (⟨t₁.val, by omega⟩ : Fin d).val = (⟨t₂.val, by omega⟩ : Fin d).val :=
        congrArg Fin.val hs
      exact Fin.ext hv

@[simp]
private lemma inrShiftEmb_apply {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (v : V) (j : Fin (d - G.degree v)) (r : Fin d) (b : Bool) (t : Fin (d - 2)) :
    inrShiftEmb G d hd v j r b t =
      let : NeZero d := ⟨by omega⟩
      Sum.inr (⟨v, j⟩, (if b = false then r + ⟨t.val, by omega⟩ else r - ⟨t.val, by omega⟩), !b) := rfl

private lemma neighborFinset_inr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (v : V) (j : Fin (d - G.degree v)) (r : Fin d) (b : Bool) :
    (regGraph G d).neighborFinset (Sum.inr (⟨v, j⟩, r, b)) =
      (Finset.univ.map (inrBoolEmb G d v r b)).disjUnion
        (Finset.univ.map (inrShiftEmb G d hd v j r b))
        (Finset.disjoint_left.mpr fun u hu1 hu2 => by
          rcases Finset.mem_map.mp hu1 with ⟨s, _, rfl⟩
          rcases Finset.mem_map.mp hu2 with ⟨t, _, h⟩
          cases h) := by
  let : NeZero d := ⟨by omega⟩
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
  cases u with
  | inl u =>
    rcases u with ⟨v', s', r', b'⟩
    constructor
    · intro h
      rcases h with ⟨hv, hr, hb⟩
      subst hv hr hb
      left
      exact ⟨s', Finset.mem_univ s', rfl⟩
    · rintro (⟨s₀, _, h⟩ | ⟨t, _, h⟩)
      · rcases Sum.inl.inj h with h'
        rcases Prod.mk.inj h' with ⟨hv', hrest⟩
        rcases Prod.mk.inj (Prod.mk.inj hrest).2 with ⟨hr', hb'⟩
        subst hv' hr' hb'
        exact ⟨rfl, rfl, rfl⟩
      · cases h
  | inr u =>
    rcases u with ⟨p', r', b'⟩
    constructor
    · intro h
      rcases h with ⟨hp, hne, hlt⟩
      subst hp
      right
      cases hb : b <;> cases hb' : b' <;> subst hb hb'
      · exact absurd rfl hne
      · have hlt' : (r' - r).val < d - 2 := by simpa using hlt
        refine ⟨⟨(r' - r).val, hlt'⟩, Finset.mem_univ _, ?_⟩
        rw [inrShiftEmb_apply]
        simp only [ite_true]
        have hs : (⟨(r' - r).val, by omega⟩ : Fin d) = r' - r := Fin.ext rfl
        rw [hs, add_sub_cancel]
        rfl
      · have hlt' : (r - r').val < d - 2 := by simpa using hlt
        refine ⟨⟨(r - r').val, hlt'⟩, Finset.mem_univ _, ?_⟩
        rw [inrShiftEmb_apply]
        simp only [Bool.true_eq_false, ite_false]
        have hs : (⟨(r - r').val, by omega⟩ : Fin d) = r - r' := Fin.ext rfl
        rw [hs, sub_sub_cancel]
        rfl
      · exact absurd rfl hne
    · rintro (⟨s₀, _, h⟩ | ⟨t, _, h⟩)
      · cases h
      · rw [inrShiftEmb_apply] at h
        rcases Sum.inr.inj h with h'
        rcases Prod.mk.inj h' with ⟨hp, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hr', hb'⟩
        subst hp hr' hb'
        refine ⟨rfl, ?_, ?_⟩
        · cases b <;> decide
        · cases b
          · simp only [ite_true]
            have hc : r + (⟨t.val, by omega⟩ : Fin d) - r = ⟨t.val, by omega⟩ :=
              add_sub_cancel_left r _
            rw [hc]
            exact t.isLt
          · simp only [Bool.true_eq_false, ite_false]
            have hc : r - (r - (⟨t.val, by omega⟩ : Fin d)) = ⟨t.val, by omega⟩ :=
              sub_sub_cancel r _
            rw [hc]
            exact t.isLt

private def embedMap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    (V → ℝ) →ₗ[ℝ] (RegV G d → ℝ) where
  toFun f
    | Sum.inl (v, s, _, _) => if s then f v else -f v
    | Sum.inr _ => 0
  map_add' f g := by
    ext x
    cases x with
    | inl x =>
      rcases x with ⟨v, s, r, b⟩
      cases s <;> simp [add_comm]
    | inr x =>
      simp
  map_smul' c f := by
    ext x
    cases x with
    | inl x =>
      rcases x with ⟨v, s, r, b⟩
      cases s <;> simp
    | inr x =>
      simp

@[simp]
private lemma embedMap_inl {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (f : V → ℝ) (v : V) (s : Bool) (r : Fin d) (b : Bool) :
    embedMap G d f (Sum.inl (v, s, r, b)) = if s then f v else -f v := rfl

@[simp]
private lemma embedMap_inr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (f : V → ℝ) (p : (Σ v : V, Fin (d - G.degree v)) × Fin d × Bool) :
    embedMap G d f (Sum.inr p) = 0 := rfl

end OMA.Mo461669

theorem OMA.solution : type_of% @OMA.S_mo_461669.main := by
  intro V _ _ G _ d hd hdeg
  refine ⟨OMA.Mo461669.RegV G d, inferInstance, OMA.Mo461669.regGraph G d, inferInstance, ?_⟩
  let r0 : Fin d := ⟨0, by omega⟩
  let ι : V ↪ OMA.Mo461669.RegV G d := OMA.Mo461669.inlGraphEmb G d true r0 false
  let T : (V → ℝ) →ₗ[ℝ] (OMA.Mo461669.RegV G d → ℝ) := OMA.Mo461669.embedMap G d
  refine ⟨ι, T, ?_, ?_, ?_, ?_⟩
  · intro v w
    simp [ι]
  · intro w
    cases w with
    | inl w =>
      rcases w with ⟨v, s, r, b⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        OMA.Mo461669.neighborFinset_inl, Finset.card_disjUnion,
        Finset.card_map, Finset.card_map, Finset.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree]
      have hv := hdeg v
      omega
    | inr w =>
      rcases w with ⟨⟨v, j⟩, r, b⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        OMA.Mo461669.neighborFinset_inr G d hd, Finset.card_disjUnion,
        Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_bool,
        Finset.card_fin]
      omega
  · intro f g hfg
    ext v
    have hv := congrFun hfg (ι v)
    simpa [T, ι] using hv
  · intro f
    ext w
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    cases w with
    | inl w =>
      rcases w with ⟨v, s, r, b⟩
      rw [OMA.Mo461669.neighborFinset_inl, Finset.sum_disjUnion,
        Finset.sum_map, Finset.sum_map]
      have hzero :
          (∑ j : Fin (d - G.degree v), T f (OMA.Mo461669.inlDummyEmb G d v r b j)) = 0 := by
        simp [T]
      rw [hzero, add_zero]
      cases s <;> simp [T, SimpleGraph.adjMatrix_mulVec_apply]
    | inr w =>
      rcases w with ⟨⟨v, j⟩, r, b⟩
      rw [OMA.Mo461669.neighborFinset_inr G d hd, Finset.sum_disjUnion,
        Finset.sum_map, Finset.sum_map]
      have hzero :
          (∑ t : Fin (d - 2), T f (OMA.Mo461669.inrShiftEmb G d hd v j r b t)) = 0 := by
        simp [T]
      rw [hzero, add_zero]
      have hbool : (∑ s : Bool, T f (OMA.Mo461669.inrBoolEmb G d v r b s)) = 0 := by
        simp [T]
      rw [hbool]
      rfl
