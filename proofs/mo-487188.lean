import OMAStatements.S_mo_487188

namespace Disproof_mo_487188

open SimpleGraph
open Classical

def finSet (G : SimpleGraph ℕ) : Set ℕ :=
  {v : ℕ | (G.neighborSet v).Finite}

private lemma sym2_mem_eq_pair {α : Type*} {a b x : α} (hx : x ∈ s(a, b)) :
    x = a ∨ x = b := by
  simpa [Sym2.mem_iff] using hx

private lemma sym2_map_inj_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y hxy
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hxy ⊢
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨hf h1, hf h2⟩
      · right; exact ⟨hf h1, hf h2⟩

private lemma adj_sym2_other {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {x : V}
    (hx : x ∈ (e : Sym2 V)) :
    ∃ y : V, G.Adj x y ∧ (e : Sym2 V) = s(x, y) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases sym2_mem_eq_pair hx with rfl | rfl
    · exact ⟨b, he, rfl⟩
    · exact ⟨a, he.symm, Sym2.eq_swap⟩

private lemma edge_pair_adj {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {x y : V}
    (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) (hne : x ≠ y) :
    G.Adj x y := by
  rcases adj_sym2_other hx with ⟨z, hxz, he⟩
  rw [he] at hy
  rcases sym2_mem_eq_pair hy with rfl | rfl
  · exact (hne rfl).elim
  · exact hxz

private noncomputable def edgeFrom {V : Type*} {G : SimpleGraph V} (e₀ : G.edgeSet) (x z : V) : G.edgeSet :=
  if hz : G.Adj x z then ⟨s(x, z), hz⟩ else e₀

private lemma edgeFrom_pos {V : Type*} {G : SimpleGraph V} (e₀ : G.edgeSet) {x z : V} (hz : G.Adj x z) :
    edgeFrom e₀ x z = ⟨s(x, z), hz⟩ := dif_pos hz

private lemma lineGraph_neighborSet_finite_iff (G : SimpleGraph ℕ) (e : G.edgeSet) :
    (G.lineGraph.neighborSet e).Finite ↔ ∀ x ∈ (e : Sym2 ℕ), (G.neighborSet x).Finite := by
  constructor
  · intro hfin x hx
    rcases adj_sym2_other hx with ⟨y, hxy, he⟩
    have hf_inj : Set.InjOn (edgeFrom e x) (G.neighborSet x \ {y}) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
      have h1 : s(x, z₁) = s(x, z₂) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.1 h1 with ⟨_, h⟩ | ⟨_, hzx⟩
      · exact h
      · exfalso; exact G.loopless.irrefl x (hzx ▸ hz₁.1)
    have hf_sub : edgeFrom e x '' (G.neighborSet x \ {y}) ⊆ G.lineGraph.neighborSet e := by
      rintro e' ⟨z, hz, rfl⟩
      rw [edgeFrom_pos e hz.1, mem_neighborSet, lineGraph_adj_iff_exists]
      refine ⟨?_, x, hx, Sym2.mem_mk_left x z⟩
      intro hEq
      have h1 : (e : Sym2 ℕ) = s(x, z) := congrArg Subtype.val hEq
      rw [he] at h1
      rcases Sym2.eq_iff.1 h1.symm with ⟨_, hzy⟩ | ⟨_, hxz⟩
      · exact hz.2 hzy
      · exact G.loopless.irrefl x (hxz ▸ hz.1)
    have hdiff : (G.neighborSet x \ {y}).Finite :=
      (hfin.subset hf_sub).of_finite_image hf_inj
    exact hdiff.of_sdiff (Set.finite_singleton y)
  · intro hforall
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hx : (G.neighborSet x).Finite := hforall x (by simp)
      have hy : (G.neighborSet y).Finite := hforall y (by simp)
      have hsub : G.lineGraph.neighborSet ⟨s(x, y), he⟩ ⊆
          (Subtype.val ⁻¹' ((fun z => s(x, z)) '' G.neighborSet x)) ∪
          (Subtype.val ⁻¹' ((fun z => s(y, z)) '' G.neighborSet y)) := by
        intro e' he'
        rw [mem_neighborSet, lineGraph_adj_iff_exists] at he'
        rcases he' with ⟨_, w, hw1, hw2⟩
        change w ∈ s(x, y) at hw1
        rcases sym2_mem_eq_pair hw1 with rfl | rfl
        · left
          rcases adj_sym2_other hw2 with ⟨z, hwz, he'⟩
          exact ⟨z, hwz, by simp [he']⟩
        · right
          rcases adj_sym2_other hw2 with ⟨z, hwz, he'⟩
          exact ⟨z, hwz, by simp [he']⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.Finite.union ?_ ?_
      · exact (hx.image _).preimage Subtype.coe_injective.injOn
      · exact (hy.image _).preimage Subtype.coe_injective.injOn

lemma encard_eq_nat_finite {α : Type*} {s : Set α} {n : ℕ} (h : s.encard = n) :
    s.Finite ∧ s.ncard = n := by
  have hlt : s.encard < ⊤ := by rw [h]; exact ENat.natCast_lt_top n
  have hfin : s.Finite := Set.encard_lt_top_iff.1 hlt
  refine ⟨hfin, ?_⟩
  have h1 : (s.ncard : ℕ∞) = s.encard := hfin.cast_ncard_eq
  rw [h] at h1
  exact Nat.cast_injective h1

lemma finSet_infinite {G : SimpleGraph ℕ}
    (hdeg : ∃ N : ℕ, ∀ n ≥ N, ∃ v : ℕ, (G.neighborSet v).encard = n) :
    (finSet G).Infinite := by
  rcases hdeg with ⟨N, hN⟩
  intro hfin
  let s : Finset ℕ := hfin.toFinset
  let M := s.sup (fun v => (G.neighborSet v).ncard)
  rcases hN (max N (M + 1)) (le_max_left _ _) with ⟨v, hv⟩
  rcases encard_eq_nat_finite hv with ⟨hvfin, hvnc⟩
  have hvle : (G.neighborSet v).ncard ≤ M :=
    Finset.le_sup (f := fun v => (G.neighborSet v).ncard) (hfin.mem_toFinset.2 hvfin)
  omega

private lemma mem_finSet_of_iso {G : SimpleGraph ℕ} (φ : G ≃g G.lineGraph)
    (v : ↥(finSet G)) : ∀ x ∈ (φ v.1 : Sym2 ℕ), x ∈ finSet G := by
  intro x hx
  have hfinv : (G.neighborSet v.1).Finite := v.2
  have hfine : (G.lineGraph.neighborSet (φ v.1)).Finite := by
    have himg : G.lineGraph.neighborSet (φ v.1) = φ '' G.neighborSet v.1 := by
      ext e'
      simp only [mem_neighborSet, Set.mem_image]
      constructor
      · intro hadj
        refine ⟨φ.symm e', ?_, by simp⟩
        simpa using (φ.symm.map_rel_iff).2 hadj
      · rintro ⟨w, hw, rfl⟩
        exact φ.map_rel_iff.2 hw
    rw [himg]
    exact hfinv.image φ
  exact (lineGraph_neighborSet_finite_iff G (φ v.1)).1 hfine x hx

private lemma mem_finSet_symm_of_iso {G : SimpleGraph ℕ} (φ : G ≃g G.lineGraph)
    (e : (G.induce (finSet G)).edgeSet) :
    φ.symm ⟨Sym2.map Subtype.val (e : Sym2 ↥(finSet G)), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => simpa using he⟩ ∈ finSet G := by
  let eG : G.edgeSet := ⟨Sym2.map Subtype.val (e : Sym2 ↥(finSet G)), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => simpa using he⟩
  have hfineG : (G.lineGraph.neighborSet eG).Finite := by
    rw [lineGraph_neighborSet_finite_iff]
    intro x hx
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      simp only [eG, Sym2.map_mk] at hx
      rcases sym2_mem_eq_pair hx with rfl | rfl
      · exact a.2
      · exact b.2
  have himg : G.neighborSet (φ.symm eG) = φ.symm '' G.lineGraph.neighborSet eG := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro hadj
      refine ⟨φ w, ?_, by simp⟩
      simpa using φ.map_rel_iff.2 hadj
    · rintro ⟨e', he', rfl⟩
      exact φ.symm.map_rel_iff.2 he'
  change (G.neighborSet (φ.symm eG)).Finite
  rw [himg]
  exact hfineG.image φ.symm

private lemma attachWith_edgeSet {G : SimpleGraph ℕ} (e : G.edgeSet)
    (h : ∀ x ∈ (e : Sym2 ℕ), x ∈ finSet G) :
    (e.1.attachWith h) ∈ (G.induce (finSet G)).edgeSet := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (G.induce (finSet G)).Adj ⟨x, h x (by simp)⟩ ⟨y, h y (by simp)⟩
    exact he

noncomputable def restrictIso (G : SimpleGraph ℕ) (φ : G ≃g G.lineGraph) :
    G.induce (finSet G) ≃g (G.induce (finSet G)).lineGraph where
  toFun v := ⟨(φ v.1 : Sym2 ℕ).attachWith (mem_finSet_of_iso φ v),
    attachWith_edgeSet (φ v.1) (mem_finSet_of_iso φ v)⟩
  invFun e := ⟨φ.symm ⟨Sym2.map Subtype.val (e : Sym2 ↥(finSet G)), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => simpa using he⟩, mem_finSet_symm_of_iso φ e⟩
  left_inv v := by
    apply Subtype.ext
    dsimp only
    simp only [Sym2.attachWith_map_subtypeVal, Subtype.coe_eta]
    exact φ.left_inv v.1
  right_inv e := by
    apply Subtype.ext
    dsimp only
    let eG : G.edgeSet := ⟨Sym2.map Subtype.val (e : Sym2 ↥(finSet G)), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => simpa using he⟩
    have hEq : eG = φ (φ.symm eG) := (φ.right_inv eG).symm
    have hval : Sym2.map Subtype.val (e : Sym2 ↥(finSet G)) = ((φ (φ.symm eG) : G.edgeSet) : Sym2 ℕ) :=
      congrArg Subtype.val hEq
    apply sym2_map_inj_of_inj Subtype.coe_injective
    rw [Sym2.attachWith_map_subtypeVal]
    exact hval.symm
  map_rel_iff' {u v} := by
    simp only [lineGraph_adj_iff_exists, Equiv.coe_fn_mk]
    have hφ : (G.induce (finSet G)).Adj u v ↔ G.lineGraph.Adj (φ u.1) (φ v.1) := by
      change G.Adj u.1 v.1 ↔ G.lineGraph.Adj (φ u.1) (φ v.1)
      exact φ.map_rel_iff.symm
    rw [hφ, lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, ⟨⟨x, hx⟩, hxu, hxv⟩⟩
      refine ⟨?_, x, ?_, ?_⟩
      · intro heq
        apply hne
        apply Subtype.ext
        apply sym2_map_inj_of_inj Subtype.coe_injective
        rw [Sym2.attachWith_map_subtypeVal, Sym2.attachWith_map_subtypeVal]
        exact congrArg Subtype.val heq
      · have hx' : x ∈ Sym2.map Subtype.val ((φ u.1 : Sym2 ℕ).attachWith (mem_finSet_of_iso φ u)) :=
          Sym2.mem_map.2 ⟨⟨x, hx⟩, hxu, rfl⟩
        simpa [Sym2.attachWith_map_subtypeVal] using hx'
      · have hx' : x ∈ Sym2.map Subtype.val ((φ v.1 : Sym2 ℕ).attachWith (mem_finSet_of_iso φ v)) :=
          Sym2.mem_map.2 ⟨⟨x, hx⟩, hxv, rfl⟩
        simpa [Sym2.attachWith_map_subtypeVal] using hx'
    · rintro ⟨hne, x, hxu, hxv⟩
      refine ⟨?_, ⟨x, mem_finSet_of_iso φ u x hxu⟩, ?_, ?_⟩
      · intro heq
        apply hne
        apply Subtype.ext
        have h1 := congrArg (Sym2.map Subtype.val) (congrArg Subtype.val heq)
        simpa [Sym2.attachWith_map_subtypeVal] using h1
      · dsimp only [Sym2.attachWith]; rw [Sym2.mem_pmap_iff]; exact ⟨x, hxu, rfl⟩
      · dsimp only [Sym2.attachWith]; rw [Sym2.mem_pmap_iff]; exact ⟨x, hxv, rfl⟩

private lemma walk_lineGraph_to_walk {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (q : G.lineGraph.Walk e₁ e₂) (hq : 1 ≤ q.length) :
    ∃ x ∈ (e₁ : Sym2 V), ∃ y ∈ (e₂ : Sym2 V), ∃ r : G.Walk x y, r.length ≤ q.length - 1 := by
  induction q with
  | nil => simp at hq
  | @cons e₁ e' e₂ hadj q' ih =>
    rcases (lineGraph_adj_iff_exists.1 hadj) with ⟨_, w, hw1, hw'⟩
    cases q' with
    | nil =>
      exact ⟨w, hw1, w, hw', Walk.nil, by simp⟩
    | @cons _ e'' _ hadj' q'' =>
      have hlen : 1 ≤ (Walk.cons hadj' q'').length := by simp
      rcases ih hlen with ⟨x', hx', y, hy, r', hr'⟩
      by_cases hwx : w = x'
      · refine ⟨w, hw1, y, hy, r'.copy hwx.symm rfl, ?_⟩
        simp only [Walk.length_copy, Walk.length_cons] at hr' ⊢
        omega
      · have hadj_wx : G.Adj w x' := edge_pair_adj hw' hx' hwx
        refine ⟨w, hw1, y, hy, Walk.cons hadj_wx r', ?_⟩
        simp only [Walk.length_cons] at hr' ⊢
        omega

private lemma walk_to_lineGraph_reachable {V : Type*} {G : SimpleGraph V}
    {x y : V} (w : G.Walk x y) :
    ∀ {e₁ e₂ : G.edgeSet}, x ∈ (e₁ : Sym2 V) → y ∈ (e₂ : Sym2 V) →
      G.lineGraph.Reachable e₁ e₂ := by
  induction w with
  | @nil u =>
    intro e₁ e₂ hx₁ hx₂
    by_cases he : e₁ = e₂
    · subst he; exact Reachable.refl _
    · exact Adj.reachable (lineGraph_adj_iff_exists.2 ⟨he, u, hx₁, hx₂⟩)
  | @cons u z y huz w' ih =>
    intro e₁ e₂ hx₁ hy₂
    let e' : G.edgeSet := ⟨s(u, z), huz⟩
    have h1 : G.lineGraph.Reachable e₁ e' := by
      by_cases he : e₁ = e'
      · subst he; exact Reachable.refl _
      · exact Adj.reachable (lineGraph_adj_iff_exists.2 ⟨he, u, hx₁, Sym2.mem_mk_left u z⟩)
    have h2 : G.lineGraph.Reachable e' e₂ := ih (Sym2.mem_mk_right u z) hy₂
    exact h1.trans h2

private lemma walk_eq_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = 0) : u = v := by
  cases p <;> simp at hp <;> rfl

lemma induce_connected {G : SimpleGraph ℕ} (hconn : G.Connected)
    (φ : G ≃g G.lineGraph) (hne : (finSet G).Nonempty) :
    (G.induce (finSet G)).Connected := by
  let H := G.induce (finSet G)
  let ψ := restrictIso G φ
  have hnonemp : Nonempty ↥(finSet G) := ⟨⟨hne.some, hne.some_mem⟩⟩
  refine ⟨fun u v => ?_⟩
  by_contra hnot
  let P : ℕ → Prop := fun n =>
    ∃ a b : ↥(finSet G), ¬ H.Reachable a b ∧ ∃ p : G.Walk a.1 b.1, p.length = n
  have hex : ∃ n, P n := by
    rcases hconn u.1 v.1 with ⟨p⟩
    exact ⟨p.length, u, v, hnot, p, rfl⟩
  let D := Nat.find hex
  rcases Nat.find_spec hex with ⟨a, b, hab, p, hp⟩
  have hDpos : 1 ≤ D := by
    by_contra hD0
    have h0 : p.length = 0 := by omega
    have hab_eq : a = b := Subtype.ext (walk_eq_of_length_zero p h0)
    subst hab_eq
    exact hab (Reachable.refl _)
  let q : G.lineGraph.Walk (φ a.1) (φ b.1) := p.map φ.toHom
  have hqlen : 1 ≤ q.length := by rw [Walk.length_map, hp]; exact hDpos
  rcases walk_lineGraph_to_walk q hqlen with ⟨x, hx, y, hy, r, hr⟩
  have hxF : x ∈ finSet G := mem_finSet_of_iso φ a x hx
  have hyF : y ∈ finSet G := mem_finSet_of_iso φ b y hy
  have hnot_xy : ¬ H.Reachable ⟨x, hxF⟩ ⟨y, hyF⟩ := by
    intro hreach
    rcases hreach with ⟨w⟩
    have hxψ : (⟨x, hxF⟩ : ↥(finSet G)) ∈ ((ψ a : H.edgeSet) : Sym2 ↥(finSet G)) := by
      change (⟨x, hxF⟩ : ↥(finSet G)) ∈ (φ a.1 : Sym2 ℕ).attachWith (mem_finSet_of_iso φ a)
      dsimp only [Sym2.attachWith]
      rw [Sym2.mem_pmap_iff]
      exact ⟨x, hx, rfl⟩
    have hyψ : (⟨y, hyF⟩ : ↥(finSet G)) ∈ ((ψ b : H.edgeSet) : Sym2 ↥(finSet G)) := by
      change (⟨y, hyF⟩ : ↥(finSet G)) ∈ (φ b.1 : Sym2 ℕ).attachWith (mem_finSet_of_iso φ b)
      dsimp only [Sym2.attachWith]
      rw [Sym2.mem_pmap_iff]
      exact ⟨y, hy, rfl⟩
    have hreach_e : H.lineGraph.Reachable (ψ a) (ψ b) :=
      walk_to_lineGraph_reachable w hxψ hyψ
    rcases hreach_e with ⟨we⟩
    exact hab ⟨(we.map ψ.symm.toHom).copy (ψ.left_inv a) (ψ.left_inv b)⟩
  have hrlt : r.length < D := by
    have hqeq : q.length = D := by rw [Walk.length_map, hp]
    omega
  exact Nat.find_min hex hrlt ⟨⟨x, hxF⟩, ⟨y, hyF⟩, hnot_xy, r, rfl⟩

noncomputable def hdeg {V : Type*} (H : SimpleGraph V) (v : V) : ℕ :=
  (H.neighborSet v).ncard

lemma induce_neighborSet_finite {G : SimpleGraph ℕ} (v : ↥(finSet G)) :
    ((G.induce (finSet G)).neighborSet v).Finite := by
  have hsub : Subtype.val '' ((G.induce (finSet G)).neighborSet v) ⊆ G.neighborSet v.1 := by
    rintro w ⟨u, hu, rfl⟩
    exact hu
  exact (v.2.subset hsub).of_finite_image Subtype.coe_injective.injOn

private lemma lineGraph_ncard_eq {V : Type*} (H : SimpleGraph V)
    (hfin : ∀ v : V, (H.neighborSet v).Finite) (x y : V) (hxy : H.Adj x y) :
    (H.lineGraph.neighborSet ⟨s(x, y), hxy⟩).ncard + 2 = hdeg H x + hdeg H y := by
  let e : H.edgeSet := ⟨s(x, y), hxy⟩
  have hfx_inj : Set.InjOn (edgeFrom e x) (H.neighborSet x \ {y}) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
    have h1 := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 h1 with ⟨_, h⟩ | ⟨_, hzx⟩
    · exact h
    · exfalso; exact H.loopless.irrefl x (hzx ▸ hz₁.1)
  have hfy_inj : Set.InjOn (edgeFrom e y) (H.neighborSet y \ {x}) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
    have h1 := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 h1 with ⟨_, h⟩ | ⟨_, hzy⟩
    · exact h
    · exfalso; exact H.loopless.irrefl y (hzy ▸ hz₁.1)
  have hdisj : Disjoint (edgeFrom e x '' (H.neighborSet x \ {y})) (edgeFrom e y '' (H.neighborSet y \ {x})) := by
    rw [Set.disjoint_iff]
    rintro e' ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
    rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
    have h1 := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 h1 with ⟨hxy', _⟩ | ⟨hy, _⟩
    · exact H.ne_of_adj hxy hxy'.symm
    · exact hz₁.2 hy.symm
  have hunion : H.lineGraph.neighborSet e =
      (edgeFrom e x '' (H.neighborSet x \ {y})) ∪ (edgeFrom e y '' (H.neighborSet y \ {x})) := by
    ext e'
    simp only [mem_neighborSet, lineGraph_adj_iff_exists, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hne, w, hw1, hw2⟩
      change w ∈ s(x, y) at hw1
      have hwxy : w = x ∨ w = y := sym2_mem_eq_pair hw1
      rcases adj_sym2_other hw2 with ⟨z, hwz, he'⟩
      rcases hwxy with rfl | rfl
      · left
        refine ⟨z, ⟨hwz, ?_⟩, ?_⟩
        · intro hzy; rw [Set.mem_singleton_iff] at hzy; apply hne; apply Subtype.ext; simp [e, he', hzy]
        · rw [edgeFrom_pos e hwz]; apply Subtype.ext; exact he'.symm
      · right
        refine ⟨z, ⟨hwz, ?_⟩, ?_⟩
        · intro hzx; rw [Set.mem_singleton_iff] at hzx; apply hne; apply Subtype.ext; simp [e, he', hzx, Sym2.eq_swap]
        · rw [edgeFrom_pos e hwz]; apply Subtype.ext; exact he'.symm
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · rw [edgeFrom_pos e hz.1]
        refine ⟨?_, x, by simp [e], Sym2.mem_mk_left x z⟩
        intro hEq
        have h1 : (e : Sym2 V) = s(x, z) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.1 h1.symm with ⟨_, hzy⟩ | ⟨_, hxz⟩
        · exact hz.2 hzy
        · exact H.loopless.irrefl x (hxz ▸ hz.1)
      · rw [edgeFrom_pos e hz.1]
        refine ⟨?_, y, by simp [e], Sym2.mem_mk_left y z⟩
        intro hEq
        have h1 : (e : Sym2 V) = s(y, z) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.1 h1.symm with ⟨hyx, _⟩ | ⟨_, hzx⟩
        · exact H.ne_of_adj hxy hyx.symm
        · exact hz.2 hzx
  have hfinx : (edgeFrom e x '' (H.neighborSet x \ {y})).Finite := (hfin x).sdiff.image _
  have hfiny : (edgeFrom e y '' (H.neighborSet y \ {x})).Finite := (hfin y).sdiff.image _
  rw [hunion, Set.ncard_union_eq hdisj hfinx hfiny]
  rw [Set.InjOn.ncard_image hfx_inj, Set.InjOn.ncard_image hfy_inj]
  have hx1 : (H.neighborSet x \ {y}).ncard + 1 = hdeg H x := by
    have hmem : y ∈ H.neighborSet x := hxy
    have := Set.ncard_sdiff_singleton_add_one hmem (hfin x)
    simpa [hdeg] using this
  have hy1 : (H.neighborSet y \ {x}).ncard + 1 = hdeg H y := by
    have hmem : x ∈ H.neighborSet y := hxy.symm
    have := Set.ncard_sdiff_singleton_add_one hmem (hfin y)
    simpa [hdeg] using this
  omega

private lemma hdeg_iso {V : Type*} (H : SimpleGraph V)
    (hfin : ∀ v : V, (H.neighborSet v).Finite) (ψ : H ≃g H.lineGraph)
    (v x y : V) (hxy : H.Adj x y) (hψ : (ψ v : Sym2 V) = s(x, y)) :
    hdeg H v + 2 = hdeg H x + hdeg H y := by
  have himg : H.lineGraph.neighborSet (ψ v) = ψ '' H.neighborSet v := by
    ext e'
    simp only [mem_neighborSet, Set.mem_image]
    constructor
    · intro hadj
      refine ⟨ψ.symm e', ?_, by simp⟩
      simpa using ψ.symm.map_rel_iff.2 hadj
    · rintro ⟨w, hw, rfl⟩
      exact ψ.map_rel_iff.2 hw
  have hnc : (H.lineGraph.neighborSet (ψ v)).ncard = hdeg H v := by
    rw [himg, Set.ncard_image_of_injective _ ψ.injective]
    rfl
  have hEq : ψ v = ⟨s(x, y), hxy⟩ := Subtype.ext hψ
  rw [← hnc, hEq]
  exact lineGraph_ncard_eq H hfin x y hxy

private lemma hdeg_ge_one {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    (hinf : Infinite V) (hfin : ∀ v : V, (H.neighborSet v).Finite) (v : V) :
    1 ≤ hdeg H v := by
  by_contra h0
  have hzero : hdeg H v = 0 := by omega
  have hemp : H.neighborSet v = ∅ := by
    rw [← Set.ncard_eq_zero (hfin v)]
    exact hzero
  obtain ⟨w, hw⟩ := ((Set.infinite_univ (α := V)).sdiff (Set.finite_singleton v)).nonempty
  rcases hconn v w with ⟨p⟩
  cases p with
  | nil => exact hw.2 rfl
  | @cons _ u _ hvu _ =>
    have : u ∈ H.neighborSet v := hvu
    rw [hemp] at this
    exact this

private lemma exists_adj_of_hdeg_pos {V : Type*} {H : SimpleGraph V}
    {v : V} (hv : 1 ≤ hdeg H v) : ∃ z : V, H.Adj v z := by
  have hne : (H.neighborSet v).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have : hdeg H v = 0 := by simp [hdeg, h0]
    omega
  exact hne

private lemma exists_adj_ne_of_hdeg_ge_two {V : Type*} {H : SimpleGraph V}
    {v x : V} (hv : 2 ≤ hdeg H v) : ∃ z : V, H.Adj v z ∧ z ≠ x := by
  have hdiff : (H.neighborSet v \ {x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : H.neighborSet v ⊆ {x} := Set.diff_eq_empty.1 hemp
    have hle : (H.neighborSet v).ncard ≤ ({x} : Set V).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_singleton x)
    simp only [Set.ncard_singleton] at hle
    change hdeg H v ≤ 1 at hle
    omega
  rcases hdiff with ⟨z, hz1, hz2⟩
  exact ⟨z, hz1, hz2⟩

private lemma hdeg_two_other {V : Type*} {H : SimpleGraph V}
    (hfin : ∀ v : V, (H.neighborSet v).Finite) {v a b z : V}
    (hv : hdeg H v = 2) (ha : H.Adj v a) (hb : H.Adj v b) (hab : a ≠ b) (hz : H.Adj v z) :
    z = a ∨ z = b := by
  by_contra hnot
  push_neg at hnot
  have hsub : {a, b, z} ⊆ H.neighborSet v := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hle : ({a, b, z} : Set V).ncard ≤ hdeg H v :=
    Set.ncard_le_ncard hsub (hfin v)
  have h3 : ({a, b, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair hnot.2.symm]
    simp [hab, hnot.1.symm]
  omega

private lemma hdeg_one_unique {V : Type*} {H : SimpleGraph V}
    (hfin : ∀ v : V, (H.neighborSet v).Finite) {v a z : V}
    (hv : hdeg H v = 1) (ha : H.Adj v a) (hz : H.Adj v z) :
    z = a := by
  by_contra hne
  have hsub : {a, z} ⊆ H.neighborSet v := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  have hle : ({a, z} : Set V).ncard ≤ hdeg H v := Set.ncard_le_ncard hsub (hfin v)
  have h2 : ({a, z} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm hne)
  omega

private lemma adj_iso_of_hdeg_one {V : Type*} {H : SimpleGraph V}
    (hfin : ∀ v : V, (H.neighborSet v).Finite) (h1 : ∀ v : V, 1 ≤ hdeg H v)
    (ψ : H ≃g H.lineGraph) {u : V} (hu : hdeg H u = 1) :
    ∃ a b : V, H.Adj a b ∧ (ψ u : Sym2 V) = s(a, b) ∧ hdeg H a = 1 ∧ hdeg H b = 2 := by
  rcases hψu : (ψ u) with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hsum := hdeg_iso H hfin ψ u x y he (congrArg Subtype.val hψu)
    have hx1 := h1 x
    have hy1 := h1 y
    have hxy : (hdeg H x = 1 ∧ hdeg H y = 2) ∨ (hdeg H x = 2 ∧ hdeg H y = 1) := by omega
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨x, y, he, rfl, hx, hy⟩
    · exact ⟨y, x, he.symm, Sym2.eq_swap, hy, hx⟩

private lemma pendant_lift {V : Type*} {H : SimpleGraph V}
    (hfin : ∀ v : V, (H.neighborSet v).Finite) (h1 : ∀ v : V, 1 ≤ hdeg H v)
    (ψ : H ≃g H.lineGraph) :
    ∀ (m : ℕ) (c u : V) (w : H.Walk c u), w.length = m →
      hdeg H u = 1 →
      (∀ i < m, hdeg H (w.getVert i) = 2) →
      (∀ i, i + 2 ≤ m → w.getVert i ≠ w.getVert (i + 2)) →
      ∃ (b u' : V) (w' : H.Walk b u'),
        w'.length = m + 1 ∧ hdeg H u' = 1 ∧
        (∀ i < m + 1, hdeg H (w'.getVert i) = 2) ∧
        (∀ i, i + 2 ≤ m + 1 → w'.getVert i ≠ w'.getVert (i + 2)) ∧
        (∀ i ≤ m, (ψ (w.getVert i) : Sym2 V) = s(w'.getVert i, w'.getVert (i + 1))) := by
  intro m
  induction m with
  | zero =>
    intro c u w hlen hu _ _
    have hcu : c = u := walk_eq_of_length_zero w hlen
    subst hcu
    rcases adj_iso_of_hdeg_one hfin h1 ψ hu with ⟨a, b, hab, hψ, ha, hb⟩
    refine ⟨b, a, Walk.cons hab.symm Walk.nil, by simp, ha, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      simpa using hb
    · intro i hi; omega
    · intro i hi
      have : i = 0 := by omega
      subst this
      simpa [Sym2.eq_swap] using hψ
  | succ m ih =>
    intro c u w hlen hu hdeg2 hnoback
    cases w with
    | nil => simp at hlen
    | @cons c c₁ u hcc₁ w₁ =>
      have hw₁len : w₁.length = m := by simpa using hlen
      have hc2 : hdeg H c = 2 := by
        have := hdeg2 0 (by omega)
        simpa using this
      have hdeg2₁ : ∀ i < m, hdeg H (w₁.getVert i) = 2 := by
        intro i hi
        have := hdeg2 (i + 1) (by omega)
        simpa [Walk.getVert_cons_succ] using this
      have hnoback₁ : ∀ i, i + 2 ≤ m → w₁.getVert i ≠ w₁.getVert (i + 2) := by
        intro i hi
        have := hnoback (i + 1) (by omega)
        simpa [Walk.getVert_cons_succ] using this
      rcases ih c₁ u w₁ hw₁len hu hdeg2₁ hnoback₁ with
        ⟨b₁, u', w'₁, hw'₁len, hu', hdeg2', hnoback', hψ₁⟩
      have hψc₁ : (ψ c₁ : Sym2 V) = s(b₁, w'₁.getVert 1) := by
        have := hψ₁ 0 (Nat.zero_le m)
        simpa [Walk.getVert_zero] using this
      have hadjψ : H.lineGraph.Adj (ψ c) (ψ c₁) := ψ.map_rel_iff.2 hcc₁
      rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpc, hpc₁⟩
      rw [hψc₁] at hpc₁
      have hp_eq : p = b₁ := by
        rcases sym2_mem_eq_pair hpc₁ with rfl | rfl
        · rfl
        · exfalso
          rcases adj_sym2_other hpc with ⟨q, hqadj, hψc⟩
          cases m with
          | zero =>
            have hw₁_nil : w'₁.length = 1 := hw'₁len
            have hu'_eq : w'₁.getVert 1 = u' := by rw [← hw₁_nil, Walk.getVert_length]
            have hdeg_a1 : hdeg H (w'₁.getVert 1) = 1 := by rw [hu'_eq]; exact hu'
            have h_b1 : H.Adj (w'₁.getVert 1) b₁ := by
              simpa [Walk.getVert_zero] using (w'₁.adj_getVert_succ (by omega : 0 < w'₁.length)).symm
            have hq_eq : q = b₁ := hdeg_one_unique hfin hdeg_a1 h_b1 hqadj
            apply hneψ; apply Subtype.ext; rw [hψc, hψc₁, hq_eq, Sym2.eq_swap]
          | succ m' =>
            have hdeg_a1 : hdeg H (w'₁.getVert 1) = 2 := hdeg2' 1 (by omega)
            have h_b1 : H.Adj (w'₁.getVert 1) b₁ := by
              simpa [Walk.getVert_zero] using (w'₁.adj_getVert_succ (by omega : 0 < w'₁.length)).symm
            have h_a2 : H.Adj (w'₁.getVert 1) (w'₁.getVert 2) :=
              w'₁.adj_getVert_succ (by omega : 1 < w'₁.length)
            have hne_ba : b₁ ≠ w'₁.getVert 2 := by
              simpa [Walk.getVert_zero] using hnoback' 0 (by omega)
            rcases hdeg_two_other hfin hdeg_a1 h_b1 h_a2 hne_ba hqadj with rfl | rfl
            · apply hneψ; apply Subtype.ext; rw [hψc, hψc₁, Sym2.eq_swap]
            · have hψ_w1 : (ψ (w₁.getVert 1) : Sym2 V) = s(w'₁.getVert 1, w'₁.getVert 2) :=
                hψ₁ 1 (by omega)
              have hEq_ψ : ψ c = ψ (w₁.getVert 1) := by apply Subtype.ext; rw [hψc, hψ_w1]
              have hEq_c : c = w₁.getVert 1 := ψ.injective hEq_ψ
              have hnb0 := hnoback 0 (by omega)
              simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at hnb0
              exact hnb0 hEq_c
      have hpc_b₁ : b₁ ∈ (ψ c : Sym2 V) := hp_eq ▸ hpc
      rcases adj_sym2_other hpc_b₁ with ⟨b₂, hb₁b₂, hψc⟩
      have hb₂_ne : b₂ ≠ w'₁.getVert 1 := by
        intro heq; apply hneψ; apply Subtype.ext; rw [hψc, hψc₁, heq]
      have hb₁_deg2 : hdeg H b₁ = 2 := by
        simpa [Walk.getVert_zero] using hdeg2' 0 (by omega)
      have hb₂_deg2 : hdeg H b₂ = 2 := by
        have hsum := hdeg_iso H hfin ψ c b₁ b₂ hb₁b₂ hψc
        omega
      refine ⟨b₂, u', Walk.cons hb₁b₂.symm w'₁, by simp [hw'₁len], hu', ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hb₂_deg2
        | succ i => simpa [Walk.getVert_cons_succ] using hdeg2' i (by omega)
      · intro i hi
        cases i with
        | zero => simpa [Walk.getVert_zero, Walk.getVert_cons_succ] using hb₂_ne
        | succ i => simpa [Walk.getVert_cons_succ] using hnoback' i (by omega)
      · intro i hi
        cases i with
        | zero => simpa [Walk.getVert_zero, Walk.getVert_cons_succ, Sym2.eq_swap] using hψc
        | succ i => simpa [Walk.getVert_cons_succ] using hψ₁ i (by omega)

private lemma pendant_deg_ge_three_induction {V : Type*} {H : SimpleGraph V}
    (hfin : ∀ v : V, (H.neighborSet v).Finite) (h1 : ∀ v : V, 1 ≤ hdeg H v)
    (ψ : H ≃g H.lineGraph) :
    ∀ k : ℕ, ∀ (b u : V) (w : H.Walk b u), 1 ≤ w.length →
      3 ≤ hdeg H b → hdeg H u = 1 →
      (∀ i, 0 < i → i < w.length → hdeg H (w.getVert i) = 2) →
      (∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2)) →
      ∀ z : V, H.Adj b z → z ≠ w.getVert 1 → k ≤ hdeg H z := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro b u w hwlen hb3 hu hdeg2 hnoback z hbz hzne
    cases w with
    | nil => simp at hwlen
    | @cons b c₁ u hbc₁ w₁ =>
      have hdeg2₁ : ∀ i < w₁.length, hdeg H (w₁.getVert i) = 2 := by
        intro i hi
        have := hdeg2 (i + 1) (by omega) (by simp; omega)
        simpa [Walk.getVert_cons_succ] using this
      have hnoback₁ : ∀ i, i + 2 ≤ w₁.length → w₁.getVert i ≠ w₁.getVert (i + 2) := by
        intro i hi
        have := hnoback (i + 1) (by simp; omega)
        simpa [Walk.getVert_cons_succ] using this
      rcases pendant_lift hfin h1 ψ w₁.length c₁ u w₁ rfl hu hdeg2₁ hnoback₁ with
        ⟨x₁, u', w'₁, hw'₁len, hu', hdeg2', hnoback', hψ₁⟩
      have hψc₁ : (ψ c₁ : Sym2 V) = s(x₁, w'₁.getVert 1) := by
        have := hψ₁ 0 (Nat.zero_le _)
        simpa [Walk.getVert_zero] using this
      have hadjψ : H.lineGraph.Adj (ψ b) (ψ c₁) := ψ.map_rel_iff.2 hbc₁
      rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpb, hpc₁⟩
      rw [hψc₁] at hpc₁
      have hp_eq : p = x₁ := by
        rcases sym2_mem_eq_pair hpc₁ with rfl | rfl
        · rfl
        · exfalso
          rcases adj_sym2_other hpb with ⟨q, hqadj, hψb⟩
          cases hmlen : w₁.length with
          | zero =>
            have hw₁_nil : w'₁.length = 1 := by rw [hw'₁len, hmlen]
            have hu'_eq : w'₁.getVert 1 = u' := by rw [← hw₁_nil, Walk.getVert_length]
            have hdeg_a1 : hdeg H (w'₁.getVert 1) = 1 := by rw [hu'_eq]; exact hu'
            have h_x1 : H.Adj (w'₁.getVert 1) x₁ := by
              simpa [Walk.getVert_zero] using (w'₁.adj_getVert_succ (by omega : 0 < w'₁.length)).symm
            have hq_eq : q = x₁ := hdeg_one_unique hfin hdeg_a1 h_x1 hqadj
            apply hneψ; apply Subtype.ext; rw [hψb, hψc₁, hq_eq, Sym2.eq_swap]
          | succ m' =>
            have hdeg_a1 : hdeg H (w'₁.getVert 1) = 2 := hdeg2' 1 (by omega)
            have h_x1 : H.Adj (w'₁.getVert 1) x₁ := by
              simpa [Walk.getVert_zero] using (w'₁.adj_getVert_succ (by omega : 0 < w'₁.length)).symm
            have h_a2 : H.Adj (w'₁.getVert 1) (w'₁.getVert 2) :=
              w'₁.adj_getVert_succ (by omega : 1 < w'₁.length)
            have hne_xa : x₁ ≠ w'₁.getVert 2 := by
              simpa [Walk.getVert_zero] using hnoback' 0 (by omega)
            rcases hdeg_two_other hfin hdeg_a1 h_x1 h_a2 hne_xa hqadj with rfl | rfl
            · apply hneψ; apply Subtype.ext; rw [hψb, hψc₁, Sym2.eq_swap]
            · have hψ_w1 : (ψ (w₁.getVert 1) : Sym2 V) = s(w'₁.getVert 1, w'₁.getVert 2) :=
                hψ₁ 1 (by omega)
              have hEq_ψ : ψ b = ψ (w₁.getVert 1) := by apply Subtype.ext; rw [hψb, hψ_w1]
              have hEq_b : b = w₁.getVert 1 := ψ.injective hEq_ψ
              have hnb0 := hnoback 0 (by simp; omega)
              simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at hnb0
              exact hnb0 hEq_b
      have hpb_x₁ : x₁ ∈ (ψ b : Sym2 V) := hp_eq ▸ hpb
      rcases adj_sym2_other hpb_x₁ with ⟨y₁, hx₁y₁, hψb⟩
      have hx₁_deg2 : hdeg H x₁ = 2 := by
        simpa [Walk.getVert_zero] using hdeg2' 0 (by omega)
      have hy₁_deg : hdeg H y₁ = hdeg H b := by
        have hsum := hdeg_iso H hfin ψ b x₁ y₁ hx₁y₁ hψb
        omega
      have hy₁_ne : y₁ ≠ w'₁.getVert 1 := by
        intro heq; apply hneψ; apply Subtype.ext; rw [hψb, hψc₁, heq]
      let w' : H.Walk y₁ u' := Walk.cons hx₁y₁.symm w'₁
      have hne_zc1 : z ≠ c₁ := by simpa [Walk.getVert_cons_succ] using hzne
      have hadjψ_z : H.lineGraph.Adj (ψ b) (ψ z) := ψ.map_rel_iff.2 hbz
      rcases lineGraph_adj_iff_exists.1 hadjψ_z with ⟨hnez, r, hrb, hrz⟩
      rw [hψb] at hrb
      rcases sym2_mem_eq_pair hrb with hrx | hry
      · exfalso
        have hrz' : x₁ ∈ (ψ z : Sym2 V) := hrx ▸ hrz
        rcases adj_sym2_other hrz' with ⟨t, hxt, hψz⟩
        have hx₁_a1 : H.Adj x₁ (w'₁.getVert 1) := by
          simpa [Walk.getVert_zero] using w'₁.adj_getVert_succ (by omega : 0 < w'₁.length)
        rcases hdeg_two_other hfin hx₁_deg2 hx₁y₁ hx₁_a1 hy₁_ne hxt with rfl | rfl
        · apply hnez; apply Subtype.ext; rw [hψz, hψb, Sym2.eq_swap]
        · have hEq_ψ : ψ z = ψ c₁ := by apply Subtype.ext; rw [hψz, hψc₁]
          exact hne_zc1 (ψ.injective hEq_ψ)
      · have hrz' : y₁ ∈ (ψ z : Sym2 V) := hry ▸ hrz
        rcases adj_sym2_other hrz' with ⟨t, hy₁t, hψz⟩
        have ht_ne : t ≠ x₁ := by
          intro heq; apply hnez; apply Subtype.ext; rw [hψz, hψb, heq, Sym2.eq_swap]
        have hsum_z := hdeg_iso H hfin ψ z y₁ t hy₁t hψz
        have htk : k ≤ hdeg H t := by
          refine ih y₁ u' w' (by simp [w']) (by omega) hu' ?_ ?_ t hy₁t ?_
          · intro i hi0 hi
            cases i with
            | zero => omega
            | succ i =>
              simp only [w', Walk.getVert_cons_succ]
              exact hdeg2' i (by simp only [w', Walk.length_cons] at hi; omega)
          · intro i hi
            cases i with
            | zero =>
              simpa [w', Walk.getVert_zero, Walk.getVert_cons_succ] using hy₁_ne
            | succ i =>
              simp only [w', Walk.getVert_cons_succ]
              exact hnoback' i (by simp only [w', Walk.length_cons] at hi; omega)
          · simpa [w', Walk.getVert_cons_succ] using ht_ne
        omega

private lemma no_deg_one_if_deg_ge_three {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hfin : ∀ v : V, (H.neighborSet v).Finite)
    (h1 : ∀ v : V, 1 ≤ hdeg H v) (ψ : H ≃g H.lineGraph)
    (h3 : ∃ b : V, 3 ≤ hdeg H b) (u₀ : V) (hu₀ : hdeg H u₀ = 1) : False := by
  let P : ℕ → Prop := fun m =>
    ∃ (b u : V) (w : H.Walk b u), w.length = m ∧ 3 ≤ hdeg H b ∧ hdeg H u = 1
  have hex : ∃ m, P m := by
    rcases h3 with ⟨b₀, hb₀⟩
    rcases hconn b₀ u₀ with ⟨w₀⟩
    exact ⟨w₀.length, b₀, u₀, w₀, rfl, hb₀, hu₀⟩
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨b, u, w, hwlen, hb3, hu1⟩
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have h0 : w.length = 0 := by omega
    have hbu : b = u := walk_eq_of_length_zero w h0
    subst hbu
    omega
  have hdeg2 : ∀ i, 0 < i → i < w.length → hdeg H (w.getVert i) = 2 := by
    intro i hi0 hi
    have hge1 : 1 ≤ hdeg H (w.getVert i) := h1 _
    have hle2 : hdeg H (w.getVert i) ≤ 2 := by
      by_contra hgt2
      have hge3 : 3 ≤ hdeg H (w.getVert i) := by omega
      have hw'lt : (w.drop i).length < m := by
        rw [Walk.drop_length]; omega
      exact Nat.find_min hex hw'lt ⟨w.getVert i, u, w.drop i, rfl, hge3, hu1⟩
    have hne1 : hdeg H (w.getVert i) ≠ 1 := by
      intro heq1
      have hw'lt : (w.take i).length < m := by
        rw [Walk.take_length]; omega
      exact Nat.find_min hex hw'lt ⟨b, w.getVert i, w.take i, rfl, hb3, heq1⟩
    omega
  have hnoback : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2) := by
    intro i hi heq
    let w' : H.Walk b u := (w.take i).append ((w.drop (i + 2)).copy heq.symm rfl)
    have hw'lt : w'.length < m := by
      simp only [w', Walk.length_append, Walk.take_length, Walk.length_copy, Walk.drop_length]
      omega
    exact Nat.find_min hex hw'lt ⟨b, u, w', rfl, hb3, hu1⟩
  rcases exists_adj_ne_of_hdeg_ge_two (by omega : 2 ≤ hdeg H b) with ⟨z, hbz, hzne⟩
  have hcontra := pendant_deg_ge_three_induction hfin h1 ψ (hdeg H z + 1) b u w
    (by omega) hb3 hu1 hdeg2 hnoback z hbz hzne
  omega

private lemma no_deg_ge_three_of_ge_two {V : Type*} {H : SimpleGraph V}
    (hfin : ∀ v : V, (H.neighborSet v).Finite) (h2 : ∀ v : V, 2 ≤ hdeg H v)
    (ψ : H ≃g H.lineGraph) (h3 : ∃ v : V, 3 ≤ hdeg H v) : False := by
  let P : ℕ → Prop := fun n => 3 ≤ n ∧ ∃ v : V, hdeg H v = n
  have hex : ∃ n, P n := by
    rcases h3 with ⟨v, hv⟩
    exact ⟨hdeg H v, hv, v, rfl⟩
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd3 : 3 ≤ d := hd_spec.1
  have hd_min : ∀ w : V, 3 ≤ hdeg H w → d ≤ hdeg H w := fun w hw =>
    Nat.find_min' hex ⟨hw, w, rfl⟩
  have hsplit : ∀ y : V, hdeg H y = d →
      ∃ x' y' : V, H.Adj x' y' ∧ (ψ y : Sym2 V) = s(x', y') ∧ hdeg H x' = 2 ∧ hdeg H y' = d := by
    intro y hy
    rcases hψy : (ψ y) with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hsum := hdeg_iso H hfin ψ y a b he (congrArg Subtype.val hψy)
      have ha2 := h2 a
      have hb2 := h2 b
      have hcases : (hdeg H a = 2 ∧ hdeg H b = d) ∨ (hdeg H a = d ∧ hdeg H b = 2) := by
        by_contra hnot
        have ha3 : 3 ≤ hdeg H a := by omega
        have hb3 : 3 ≤ hdeg H b := by omega
        have had := hd_min a ha3
        have hbd := hd_min b hb3
        omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨a, b, he, rfl, ha, hb⟩
      · exact ⟨b, a, he.symm, Sym2.eq_swap, hb, ha⟩
  have hind : ∀ k : ℕ, ∀ y x : V, hdeg H y = d → H.Adj y x → hdeg H x = 2 →
      ∀ z : V, H.Adj y z → z ≠ x → k ≤ hdeg H z := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ _; exact Nat.zero_le _
    | succ k ih =>
      intro y x hy hyx hx2 z hyz hzx
      rcases hsplit y hy with ⟨x', y', hx'y', hψy, hx'2, hy'd⟩
      have hadjψ : H.lineGraph.Adj (ψ y) (ψ z) := ψ.map_rel_iff.2 hyz
      rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hnez, p, hpy, hpz⟩
      rw [hψy] at hpy
      rcases sym2_mem_eq_pair hpy with hpx | hpy'
      · exfalso
        have hpz' : x' ∈ (ψ z : Sym2 V) := hpx ▸ hpz
        rcases adj_sym2_other hpz' with ⟨t, hxt, hψz⟩
        have hψx_adj : H.lineGraph.Adj (ψ y) (ψ x) := ψ.map_rel_iff.2 hyx
        rcases lineGraph_adj_iff_exists.1 hψx_adj with ⟨hnex, px, hpxy, hpxx⟩
        rw [hψy] at hpxy
        have hpx_eq : px = x' := by
          rcases sym2_mem_eq_pair hpxy with rfl | hpx_y
          · rfl
          · exfalso
            have hpxx' : y' ∈ (ψ x : Sym2 V) := hpx_y ▸ hpxx
            rcases adj_sym2_other hpxx' with ⟨tx, hy'tx, hψx⟩
            have htx_ne : tx ≠ x' := by
              intro heq; apply hnex; apply Subtype.ext; rw [hψx, hψy, heq, Sym2.eq_swap]
            have hsumx := hdeg_iso H hfin ψ x y' tx hy'tx hψx
            have htx2 := h2 tx
            omega
        have hpx_x' : x' ∈ (ψ x : Sym2 V) := hpx_eq ▸ hpxx
        rcases adj_sym2_other hpx_x' with ⟨wx, hx'wx, hψx⟩
        have hwx_ne : wx ≠ y' := by
          intro heq; apply hnex; apply Subtype.ext; rw [hψx, hψy, heq]
        rcases hdeg_two_other hfin hx'2 hx'y' hx'wx hwx_ne.symm hxt with rfl | rfl
        · apply hnez; apply Subtype.ext; rw [hψz, hψy, Sym2.eq_swap]
        · have hEq : ψ z = ψ x := by apply Subtype.ext; rw [hψz, hψx]
          exact hzx (ψ.injective hEq)
      · have hpz' : y' ∈ (ψ z : Sym2 V) := hpy' ▸ hpz
        rcases adj_sym2_other hpz' with ⟨t, hy't, hψz⟩
        have ht_ne : t ≠ x' := by
          intro heq; apply hnez; apply Subtype.ext; rw [hψz, hψy, heq, Sym2.eq_swap]
        have hsumz := hdeg_iso H hfin ψ z y' t hy't hψz
        have htk : k ≤ hdeg H t := ih y' x' hy'd hx'y'.symm hx'2 t hy't ht_ne
        omega
  rcases hd_spec.2 with ⟨y₀, hy₀⟩
  rcases hsplit y₀ hy₀ with ⟨x₁, y₁, hx₁y₁, _, hx₁2, hy₁d⟩
  rcases exists_adj_ne_of_hdeg_ge_two (by omega : 2 ≤ hdeg H y₁) with ⟨z, hy₁z, hzne⟩
  have hcontra := hind (hdeg H z + 1) y₁ x₁ hy₁d hx₁y₁.symm hx₁2 z hy₁z hzne
  omega

lemma hdeg_le_two {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hinf : Infinite V) (hfin : ∀ v : V, (H.neighborSet v).Finite)
    (ψ : H ≃g H.lineGraph) : ∀ v : V, hdeg H v ≤ 2 := by
  have h1 := hdeg_ge_one hconn hinf hfin
  by_contra hnot
  push_neg at hnot
  by_cases h_one : ∃ u : V, hdeg H u = 1
  · rcases h_one with ⟨u₀, hu₀⟩
    exact no_deg_one_if_deg_ge_three hconn hfin h1 ψ hnot u₀ hu₀
  · push_neg at h_one
    have h2 : ∀ v : V, 2 ≤ hdeg H v := fun v => by
      have hv1 := h1 v
      have hvne := h_one v
      omega
    exact no_deg_ge_three_of_ge_two hfin h2 ψ hnot

-- Section 4: Counting neighbors outside finSet G

noncomputable def kout (G : SimpleGraph ℕ) (v : ↥(finSet G)) : ℕ :=
  (G.neighborSet v.1 \ finSet G).ncard

lemma gdeg_eq_hdeg_add_kout (G : SimpleGraph ℕ) (v : ↥(finSet G)) :
    (G.neighborSet v.1).ncard = hdeg (G.induce (finSet G)) v + kout G v := by
  let H := G.induce (finSet G)
  have hunion : G.neighborSet v.1 = (Subtype.val '' H.neighborSet v) ∪ (G.neighborSet v.1 \ finSet G) := by
    ext w
    simp only [Set.mem_union, Set.mem_image, Set.mem_diff, mem_neighborSet, H]
    constructor
    · intro hw
      by_cases hwF : w ∈ finSet G
      · left; exact ⟨⟨w, hwF⟩, hw, rfl⟩
      · right; exact ⟨hw, hwF⟩
    · rintro (⟨⟨w, hwF⟩, hw, rfl⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint (Subtype.val '' H.neighborSet v) (G.neighborSet v.1 \ finSet G) := by
    rw [Set.disjoint_iff]
    rintro w ⟨⟨⟨w', hwF⟩, _, rfl⟩, ⟨_, hnot⟩⟩
    exact hnot hwF
  have hfin1 : (Subtype.val '' H.neighborSet v).Finite := (induce_neighborSet_finite v).image _
  have hfin2 : (G.neighborSet v.1 \ finSet G).Finite := v.2.sdiff
  rw [hunion, Set.ncard_union_eq hdisj hfin1 hfin2, Set.ncard_image_of_injective _ Subtype.coe_injective]
  rfl

private lemma kout_iso (G : SimpleGraph ℕ) (φ : G ≃g G.lineGraph)
    (v x y : ↥(finSet G)) (hxy : (G.induce (finSet G)).Adj x y)
    (hψ : (restrictIso G φ v : Sym2 ↥(finSet G)) = s(x, y)) :
    kout G v = kout G x + kout G y := by
  let H := G.induce (finSet G)
  have hφv : (φ v.1 : Sym2 ℕ) = s(x.1, y.1) := by
    have := congrArg (Sym2.map Subtype.val) hψ
    simpa [restrictIso, Sym2.attachWith_map_subtypeVal] using this
  have hφv_eq : φ v.1 = ⟨s(x.1, y.1), hxy⟩ := Subtype.ext hφv
  let e : G.edgeSet := ⟨s(x.1, y.1), hxy⟩
  have hfx_inj : Set.InjOn (edgeFrom e x.1) (G.neighborSet x.1 \ finSet G) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
    have h1 := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 h1 with ⟨_, h⟩ | ⟨_, hzx⟩
    · exact h
    · exfalso; exact G.loopless.irrefl x.1 (hzx ▸ hz₁.1)
  have hfy_inj : Set.InjOn (edgeFrom e y.1) (G.neighborSet y.1 \ finSet G) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
    have h1 := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 h1 with ⟨_, h⟩ | ⟨_, hzy⟩
    · exact h
    · exfalso; exact G.loopless.irrefl y.1 (hzy ▸ hz₁.1)
  have hdisj : Disjoint (edgeFrom e x.1 '' (G.neighborSet x.1 \ finSet G))
      (edgeFrom e y.1 '' (G.neighborSet y.1 \ finSet G)) := by
    rw [Set.disjoint_iff]
    rintro e' ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
    rw [edgeFrom_pos e hz₁.1, edgeFrom_pos e hz₂.1] at hEq
    have h1 := congrArg Subtype.val hEq
    rcases Sym2.eq_iff.1 h1 with ⟨hxy', _⟩ | ⟨hy, _⟩
    · exact G.ne_of_adj hxy hxy'.symm
    · exact hz₁.2 (hy ▸ y.2)
  let S_out : Set G.edgeSet := {e' ∈ G.lineGraph.neighborSet (φ v.1) | ∃ z ∈ (e' : Sym2 ℕ), z ∉ finSet G}
  have hS_eq : S_out = (edgeFrom e x.1 '' (G.neighborSet x.1 \ finSet G)) ∪
      (edgeFrom e y.1 '' (G.neighborSet y.1 \ finSet G)) := by
    ext e'
    simp only [S_out, Set.mem_setOf_eq, mem_neighborSet, hφv_eq, lineGraph_adj_iff_exists,
      Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨⟨hne, w, hw1, hw2⟩, z₀, hz₀, hz₀_not⟩
      change w ∈ s(x.1, y.1) at hw1
      have hwxy : w = x.1 ∨ w = y.1 := sym2_mem_eq_pair hw1
      rcases adj_sym2_other hw2 with ⟨z, hwz, he'⟩
      rcases hwxy with rfl | rfl
      · have hz_not : z ∉ finSet G := by
          rw [he'] at hz₀
          rcases sym2_mem_eq_pair hz₀ with rfl | rfl
          · exfalso; exact hz₀_not x.2
          · exact hz₀_not
        left
        refine ⟨z, ⟨hwz, hz_not⟩, ?_⟩
        rw [edgeFrom_pos e hwz]; apply Subtype.ext; exact he'.symm
      · have hz_not : z ∉ finSet G := by
          rw [he'] at hz₀
          rcases sym2_mem_eq_pair hz₀ with rfl | rfl
          · exfalso; exact hz₀_not y.2
          · exact hz₀_not
        right
        refine ⟨z, ⟨hwz, hz_not⟩, ?_⟩
        rw [edgeFrom_pos e hwz]; apply Subtype.ext; exact he'.symm
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · rw [edgeFrom_pos e hz.1]
        refine ⟨⟨?_, x.1, Sym2.mem_mk_left x.1 y.1, Sym2.mem_mk_left x.1 z⟩,
          z, Sym2.mem_mk_right x.1 z, hz.2⟩
        intro hEq
        have h1 : (e : Sym2 ℕ) = s(x.1, z) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.1 h1.symm with ⟨_, hzy⟩ | ⟨_, hxz⟩
        · exact hz.2 (hzy ▸ y.2)
        · exact G.loopless.irrefl x.1 (hxz ▸ hz.1)
      · rw [edgeFrom_pos e hz.1]
        refine ⟨⟨?_, y.1, Sym2.mem_mk_right x.1 y.1, Sym2.mem_mk_left y.1 z⟩,
          z, Sym2.mem_mk_right y.1 z, hz.2⟩
        intro hEq
        have h1 : (e : Sym2 ℕ) = s(y.1, z) := congrArg Subtype.val hEq
        rcases Sym2.eq_iff.1 h1.symm with ⟨hyx, _⟩ | ⟨_, hzx⟩
        · exact G.ne_of_adj hxy hyx.symm
        · exact hz.2 (hzx ▸ x.2)
  have himg_φ : S_out = φ '' (G.neighborSet v.1 \ finSet G) := by
    ext e'
    simp only [S_out, Set.mem_setOf_eq, mem_neighborSet, Set.mem_image, Set.mem_diff]
    constructor
    · rintro ⟨hadj, z, hz, hz_not⟩
      refine ⟨φ.symm e', ⟨?_, ?_⟩, by simp⟩
      · simpa using φ.symm.map_rel_iff.2 hadj
      · intro hF
        have hmem := mem_finSet_of_iso φ ⟨φ.symm e', hF⟩ z (by simpa using hz)
        exact hz_not hmem
    · rintro ⟨w, ⟨hw_adj, hw_not⟩, rfl⟩
      refine ⟨φ.map_rel_iff.2 hw_adj, ?_⟩
      by_contra hnot
      push_neg at hnot
      have hfine : (G.lineGraph.neighborSet (φ w)).Finite :=
        (lineGraph_neighborSet_finite_iff G (φ w)).2 hnot
      have himg_w : G.neighborSet w = φ.symm '' G.lineGraph.neighborSet (φ w) := by
        ext u
        simp only [mem_neighborSet, Set.mem_image]
        constructor
        · intro hu; refine ⟨φ u, ?_, by simp⟩; exact φ.map_rel_iff.2 hu
        · rintro ⟨eu, heu, rfl⟩; simpa using φ.symm.map_rel_iff.2 heu
      have hwF : w ∈ finSet G := by
        change (G.neighborSet w).Finite
        rw [himg_w]
        exact hfine.image φ.symm
      exact hw_not hwF
  have hfin_x : (edgeFrom e x.1 '' (G.neighborSet x.1 \ finSet G)).Finite := x.2.sdiff.image _
  have hfin_y : (edgeFrom e y.1 '' (G.neighborSet y.1 \ finSet G)).Finite := y.2.sdiff.image _
  have hnc_S : S_out.ncard = kout G v := by
    rw [himg_φ, Set.ncard_image_of_injective _ φ.injective]
    rfl
  rw [← hnc_S, hS_eq, Set.ncard_union_eq hdisj hfin_x hfin_y,
    Set.InjOn.ncard_image hfx_inj, Set.InjOn.ncard_image hfy_inj]
  rfl

private lemma recurrence_int_zero (f : ℤ → ℕ) (c : ℤ)
    (hf : ∀ n : ℤ, f (n + c) = f n + f (n + 1)) : ∀ n : ℤ, f n = 0 := by
  have hge2 : ∀ (g : ℤ → ℕ) (d : ℕ), 2 ≤ d →
      (∀ n : ℤ, g (n + d) = g n + g (n + 1)) → ∀ n : ℤ, g n = 0 := by
    intro g d hd hg
    let S : ℤ → ℕ := fun n => ∑ j ∈ Finset.range d, g (n + j)
    have hS_step : ∀ n : ℤ, S (n + 1) = S n + g (n + 1) := by
      intro n
      have hdpos : 0 < d := by omega
      have h1 : S (n + 1) + g n = S n + g (n + d) := by
        simp only [S]
        have hL : (∑ j ∈ Finset.range d, g (n + 1 + j)) + g n =
            ∑ j ∈ Finset.range (d + 1), g (n + j) := by
          rw [Finset.sum_range_succ', Nat.cast_zero, Int.add_zero]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          push_cast
          ring
        have hR : (∑ j ∈ Finset.range d, g (n + j)) + g (n + d) =
            ∑ j ∈ Finset.range (d + 1), g (n + j) := by
          rw [Finset.sum_range_succ]
        rw [hL, hR]
      have hgn := hg n
      omega
    have hS_antitone : Antitone (fun k : ℕ => S (-(k : ℤ))) := by
      apply antitone_nat_of_succ_le
      intro k
      have hstep := hS_step (-(k + 1 : ℕ))
      have heq : (-(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
      rw [heq] at hstep
      omega
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ≥ K, S (-(k : ℤ)) = S (-(K : ℤ)) := by
      have hmin : ∃ K : ℕ, ∀ k : ℕ, S (-(K : ℤ)) ≤ S (-(k : ℤ)) := by
        let Q : ℕ → Prop := fun m => ∃ k : ℕ, S (-(k : ℤ)) = m
        have hQ : ∃ m, Q m := ⟨S (-(0 : ℤ)), 0, rfl⟩
        rcases Nat.find_spec hQ with ⟨K, hKm⟩
        refine ⟨K, fun k => ?_⟩
        rw [hKm]
        exact Nat.find_min' hQ ⟨k, rfl⟩
      rcases hmin with ⟨K, hKmin⟩
      refine ⟨K, fun k hk => le_antisymm (hS_antitone hk) (hKmin k)⟩
    have hg_neg : ∀ n : ℤ, n ≤ -(K : ℤ) → g n = 0 := by
      intro n hn
      let k : ℕ := (K + 1) + (-(K : ℤ) - n).toNat
      have hk_ge : K + 1 ≤ k := by omega
      have hkn : n = -(k : ℤ) + 1 := by omega
      rw [hkn]
      have hstep := hS_step (-(k : ℤ))
      have h1 := hK k (by omega)
      have hk1 : (-(k : ℤ) + 1) = -((k - 1 : ℕ) : ℤ) := by omega
      have h2 := hK (k - 1) (by omega)
      have hS_eq : S (-(k : ℤ) + 1) = S (-(K : ℤ)) := by rw [hk1, h2]
      rw [hS_eq, h1] at hstep
      omega
    have hg_nonneg : ∀ m : ℕ, g (-(K : ℤ) + m) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        have hstep := hg (-(K : ℤ) + m - d)
        have heq : (-(K : ℤ) + m - d) + d = -(K : ℤ) + m := by omega
        rw [heq] at hstep
        have hA : g (-(K : ℤ) + m - d) = 0 := by
          by_cases hm : m ≤ d
          · exact hg_neg _ (by omega)
          · have hm' : m - d < m := by omega
            have heqA : -(K : ℤ) + m - d = -(K : ℤ) + ↑(m - d) := by omega
            rw [heqA]
            exact ih (m - d) hm'
        have hB : g (-(K : ℤ) + m - d + 1) = 0 := by
          by_cases hm : m + 1 ≤ d
          · exact hg_neg _ (by omega)
          · have hm' : m + 1 - d < m := by omega
            have heqB : -(K : ℤ) + m - d + 1 = -(K : ℤ) + ↑(m + 1 - d) := by omega
            rw [heqB]
            exact ih (m + 1 - d) hm'
        omega
    intro n
    by_cases hn : n ≤ -(K : ℤ)
    · exact hg_neg n hn
    · have heq : n = -(K : ℤ) + ↑(n + K).toNat := by omega
      rw [heq]
      exact hg_nonneg _
  rcases Int.lt_trichotomy c 0 with hc0 | rfl | hc0
  · let d : ℕ := (1 - c).toNat
    have hd2 : 2 ≤ d := by omega
    have hdc : (d : ℤ) = 1 - c := by omega
    let g : ℤ → ℕ := fun n => f (-n)
    have hg0 : ∀ n : ℤ, g n = 0 := by
      refine hge2 g d hd2 ?_
      intro n
      have hfn := hf (-n - 1)
      have heq1 : -n - 1 + c = -(n + d) := by omega
      have heq2 : -n - 1 + 1 = -n := by omega
      have heq3 : -n - 1 = -(n + 1) := by omega
      rw [heq1, heq2, heq3] at hfn
      simp only [g]
      omega
    intro n
    have := hg0 (-n)
    simpa [g] using this
  · intro n
    have h0 := hf (n - 1)
    simp only [Int.add_zero] at h0
    have : n - 1 + 1 = n := by omega
    rw [this] at h0
    omega
  · by_cases hc1 : c = 1
    · subst hc1
      intro n
      have h0 := hf n
      omega
    · have hc2 : 2 ≤ c.toNat := by omega
      have hceq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (le_of_lt hc0)
      refine hge2 f c.toNat hc2 ?_
      intro n; rw [hceq]; exact hf n

private lemma closed_subset_eq_univ {V : Type*} {H : SimpleGraph V} (hconn : H.Connected)
    (S : Set V) (hne : S.Nonempty) (hclosed : ∀ u ∈ S, ∀ v : V, H.Adj u v → v ∈ S) :
    S = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  rcases hne with ⟨u, hu⟩
  rcases hconn u v with ⟨w⟩
  induction w with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    exact ih (hclosed a hu b hab)

private noncomputable def nextPair {V : Type*} (H : SimpleGraph V) (p : V × V) : V × V :=
  if h : 2 ≤ hdeg H p.2 then
    (p.2, (exists_adj_ne_of_hdeg_ge_two (H := H) (x := p.1) h).choose)
  else
    (p.2, p.1)

private noncomputable def rayWalk {V : Type*} (H : SimpleGraph V) (a b : V) (n : ℕ) : V :=
  ((Nat.iterate (nextPair H) n (a, b))).1

private lemma rayWalk_zero {V : Type*} (H : SimpleGraph V) (a b : V) :
    rayWalk H a b 0 = a := rfl

private lemma rayWalk_one {V : Type*} (H : SimpleGraph V) (a b : V) :
    rayWalk H a b 1 = b := by
  rw [rayWalk, Function.iterate_one]
  dsimp only [nextPair]
  split_ifs <;> rfl

private lemma rayWalk_succ_pair {V : Type*} (H : SimpleGraph V) (a b : V) (n : ℕ) :
    (Nat.iterate (nextPair H) n (a, b)).2 = rayWalk H a b (n + 1) := by
  simp only [rayWalk, Function.iterate_succ_apply']
  dsimp only [nextPair]
  split_ifs <;> rfl

private lemma rayWalk_adj {V : Type*} (H : SimpleGraph V) {a b : V} (hab : H.Adj a b) :
    ∀ n : ℕ, H.Adj (rayWalk H a b n) (rayWalk H a b (n + 1)) := by
  have hpair : ∀ n : ℕ, H.Adj (Nat.iterate (nextPair H) n (a, b)).1 (Nat.iterate (nextPair H) n (a, b)).2 := by
    intro n
    induction n with
    | zero => exact hab
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      dsimp only [nextPair]
      split_ifs with h
      · exact (exists_adj_ne_of_hdeg_ge_two (H := H) (x := (Nat.iterate (nextPair H) n (a, b)).1) h).choose_spec.1
      · exact ih.symm
  intro n
  rw [← rayWalk_succ_pair]
  exact hpair n

private lemma rayWalk_ne_two {V : Type*} (H : SimpleGraph V) {a b : V} (n : ℕ)
    (hdeg : 2 ≤ hdeg H (rayWalk H a b (n + 1))) :
    rayWalk H a b (n + 2) ≠ rayWalk H a b n := by
  have h1 : rayWalk H a b (n + 2) = (Nat.iterate (nextPair H) (n + 1) (a, b)).2 :=
    (rayWalk_succ_pair H a b (n + 1)).symm
  rw [h1]
  simp only [Function.iterate_succ_apply']
  dsimp only [nextPair]
  split_ifs with h'
  · exact (exists_adj_ne_of_hdeg_ge_two (H := H) (x := rayWalk H a b n) h').choose_spec.2
  · exfalso
    rw [rayWalk_succ_pair H a b n] at h'
    exact h' hdeg

lemma kout_zero_of_hdeg_le_two {G : SimpleGraph ℕ} (hconn : G.Connected)
    (φ : G ≃g G.lineGraph) (hinf : (finSet G).Infinite) :
    ∃ M : ℕ, ∀ v : ↥(finSet G), kout G v ≤ M := by
  let H := G.induce (finSet G)
  let ψ := restrictIso G φ
  have hHconn : H.Connected := induce_connected hconn φ hinf.nonempty
  haveI : Infinite ↥(finSet G) := hinf.to_subtype
  have hfin : ∀ v : ↥(finSet G), (H.neighborSet v).Finite := induce_neighborSet_finite
  have h1 : ∀ v : ↥(finSet G), 1 ≤ hdeg H v := hdeg_ge_one hHconn inferInstance hfin
  have hle2 : ∀ v : ↥(finSet G), hdeg H v ≤ 2 := hdeg_le_two hHconn inferInstance hfin ψ
  by_cases h_one : ∃ v₀ : ↥(finSet G), hdeg H v₀ = 1
  · rcases h_one with ⟨v₀, hv₀⟩
    have huniq : ∀ u : ↥(finSet G), hdeg H u = 1 → u = v₀ := by
      intro u hu
      by_contra hne
      let P : ℕ → Prop := fun m => ∃ w : H.Walk v₀ u, w.length = m
      have hex : ∃ m, P m := by rcases hHconn v₀ u with ⟨w⟩; exact ⟨w.length, w, rfl⟩
      rcases Nat.find_spec hex with ⟨w, _⟩
      have hwpos : 1 ≤ w.length := by
        by_contra h0
        have : w.length = 0 := by omega
        exact hne (walk_eq_of_length_zero w this).symm
      have hnoback : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2) := by
        intro i hi heq
        let w' : H.Walk v₀ u := (w.take i).append ((w.drop (i + 2)).copy heq.symm rfl)
        have hw'lt : w'.length < Nat.find hex := by
          simp only [w', Walk.length_append, Walk.take_length, Walk.length_copy, Walk.drop_length]
          omega
        exact Nat.find_min hex hw'lt ⟨w', rfl⟩
      have hclosed : ∀ x ∈ ({z | z ∈ w.support} : Set ↥(finSet G)),
          ∀ y : ↥(finSet G), H.Adj x y → y ∈ ({z | z ∈ w.support} : Set ↥(finSet G)) := by
        intro x hx y hxy
        simp only [Set.mem_setOf_eq] at hx ⊢
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        have hilen : i ≤ w.length := by
          have := w.length_support
          omega
        have hget : w.support[i] = w.getVert i := (w.getVert_eq_support_getElem hilen).symm
        rw [hget] at hxy
        by_cases hi0 : i = 0
        · subst hi0
          rw [Walk.getVert_zero] at hxy
          have hadj1 : H.Adj v₀ (w.getVert 1) := by
            simpa [Walk.getVert_zero] using w.adj_getVert_succ hwpos
          have hy_eq : y = w.getVert 1 := hdeg_one_unique hfin hv₀ hadj1 hxy
          rw [hy_eq]; exact w.getVert_mem_support 1
        · by_cases hilast : i = w.length
          · subst hilast
            rw [Walk.getVert_length] at hxy
            have hadj_last : H.Adj u (w.getVert (w.length - 1)) := by
              have := w.adj_getVert_succ (by omega : w.length - 1 < w.length)
              have heq1 : w.length - 1 + 1 = w.length := by omega
              rw [heq1, Walk.getVert_length] at this
              exact this.symm
            have hy_eq : y = w.getVert (w.length - 1) := hdeg_one_unique hfin hu hadj_last hxy
            rw [hy_eq]; exact w.getVert_mem_support _
          · have hdegx : hdeg H (w.getVert i) = 2 := by
              have h1x := h1 (w.getVert i)
              have h2x := hle2 (w.getVert i)
              have hprev : H.Adj (w.getVert i) (w.getVert (i - 1)) := by
                have := w.adj_getVert_succ (by omega : i - 1 < w.length)
                have heq1 : i - 1 + 1 = i := by omega
                rw [heq1] at this
                exact this.symm
              have hnext : H.Adj (w.getVert i) (w.getVert (i + 1)) :=
                w.adj_getVert_succ (by omega : i < w.length)
              have hne_pn : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
                have := hnoback (i - 1) (by omega)
                have heq1 : i - 1 + 2 = i + 1 := by omega
                rwa [heq1] at this
              have hsub : {w.getVert (i - 1), w.getVert (i + 1)} ⊆ H.neighborSet (w.getVert i) := by
                intro q hq
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
                rcases hq with rfl | rfl <;> assumption
              have hle := Set.ncard_le_ncard hsub (hfin _)
              rw [Set.ncard_pair hne_pn] at hle
              change 2 ≤ hdeg H (w.getVert i) at hle
              omega
            have hprev : H.Adj (w.getVert i) (w.getVert (i - 1)) := by
              have := w.adj_getVert_succ (by omega : i - 1 < w.length)
              have heq1 : i - 1 + 1 = i := by omega
              rw [heq1] at this
              exact this.symm
            have hnext : H.Adj (w.getVert i) (w.getVert (i + 1)) :=
              w.adj_getVert_succ (by omega : i < w.length)
            have hne_pn : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
              have := hnoback (i - 1) (by omega)
              have heq1 : i - 1 + 2 = i + 1 := by omega
              rwa [heq1] at this
            rcases hdeg_two_other hfin hdegx hprev hnext hne_pn hxy with rfl | rfl
            · exact w.getVert_mem_support _
            · exact w.getVert_mem_support _
      have huniv := closed_subset_eq_univ hHconn {z | z ∈ w.support} ⟨v₀, w.start_mem_support⟩ hclosed
      have hfin_V : (Set.univ : Set ↥(finSet G)).Finite := by
        rw [← huniv]
        exact w.support.finite_toSet
      exact (Set.infinite_univ.not_finite hfin_V).elim
    rcases exists_adj_of_hdeg_pos (by omega : 1 ≤ hdeg H v₀) with ⟨v₁, hv₀v₁⟩
    let ray := rayWalk H v₀ v₁
    have hray_adj : ∀ n : ℕ, H.Adj (ray n) (ray (n + 1)) := rayWalk_adj H hv₀v₁
    have hray_inj : Function.Injective ray := by
      by_contra hnot
      have hex : ∃ n : ℕ, ∃ a < n, ray a = ray n := by
        rw [Function.Injective] at hnot
        push_neg at hnot
        rcases hnot with ⟨a, b, hab, hne⟩
        rcases lt_trichotomy a b with h | rfl | h
        · exact ⟨b, a, h, hab⟩
        · exact (hne rfl).elim
        · exact ⟨a, b, h, hab.symm⟩
      let n := Nat.find hex
      have hspec : ∃ a < n, ray a = ray n := Nat.find_spec hex
      rcases hspec with ⟨a, han, hEq⟩
      have hmin : ∀ m < n, ¬ ∃ a < m, ray a = ray m := fun m hm => Nat.find_min hex hm
      have hne_v0 : ∀ m, 0 < m → m < n → ray m ≠ v₀ := by
        intro m hm0 hmn hm
        exact hmin m hmn ⟨0, hm0, hm.symm⟩
      have hnoback : ∀ m, m + 1 < n → ray (m + 2) ≠ ray m := by
        intro m hm
        have hm1_ne : ray (m + 1) ≠ v₀ := hne_v0 (m + 1) (by omega) (by omega)
        have hdeg2 : 2 ≤ hdeg H (ray (m + 1)) := by
          have := h1 (ray (m + 1))
          have hne1 : hdeg H (ray (m + 1)) ≠ 1 := fun h => hm1_ne (huniq _ h)
          omega
        exact rayWalk_ne_two H m hdeg2
      cases a with
      | zero =>
        have hn2 : 2 ≤ n := by
          by_contra hn
          have hn1 : n = 1 := by omega
          rw [hn1] at hEq
          exact H.ne_of_adj (hray_adj 0) hEq
        have hadj_prev : H.Adj v₀ (ray (n - 1)) := by
          have := (hray_adj (n - 1)).symm
          have heq1 : n - 1 + 1 = n := by omega
          rw [heq1, ← hEq] at this
          exact this
        have hprev_eq : ray (n - 1) = ray 1 := hdeg_one_unique hfin hv₀ (hray_adj 0) hadj_prev
        cases hn_eq : n with
        | zero => omega
        | succ n' =>
          cases n' with
          | zero => omega
          | succ n'' =>
            cases n'' with
            | zero =>
              have hnb := hnoback 0 (by omega)
              rw [show (0 + 2 : ℕ) = n by omega, ← hEq] at hnb
              exact hnb rfl
            | succ n''' =>
              exact hmin (n - 1) (by omega) ⟨1, by omega, hprev_eq.symm⟩
      | succ a' =>
        let a := a' + 1
        have ha_ne : ray a ≠ v₀ := hne_v0 a (by omega) han
        have ha_deg2 : hdeg H (ray a) = 2 := by
          have h1a := h1 (ray a); have h2a := hle2 (ray a)
          have hne1 : hdeg H (ray a) ≠ 1 := fun h => ha_ne (huniq _ h)
          omega
        have hprev_a : H.Adj (ray a) (ray a') := (hray_adj a').symm
        have hnext_a : H.Adj (ray a) (ray (a + 1)) := hray_adj a
        have hne_pn : ray a' ≠ ray (a + 1) := (hnoback a' (by omega)).symm
        have hprev_n : H.Adj (ray a) (ray (n - 1)) := by
          have := (hray_adj (n - 1)).symm
          have heq1 : n - 1 + 1 = n := by omega
          rw [heq1, ← hEq] at this
          exact this
        rcases hdeg_two_other hfin ha_deg2 hprev_a hnext_a hne_pn hprev_n with h1' | h2'
        · exact hmin (n - 1) (by omega) ⟨a', by omega, h1'.symm⟩
        · by_cases hn_eq : n - 1 = a + 1
          · have hnb := hnoback a (by omega)
            have heq_a2 : a + 2 = n := by omega
            rw [heq_a2] at hnb
            exact hnb hEq.symm
          · by_cases hlt : a + 1 < n - 1
            · exact hmin (n - 1) (by omega) ⟨a + 1, hlt, h2'.symm⟩
            · have heq_na : n - 1 = a := by omega
              rw [heq_na] at h2'
              exact H.ne_of_adj (hray_adj a) h2'
    have hray_surj : Function.Surjective ray := by
      have hclosed : ∀ u ∈ Set.range ray, ∀ w : ↥(finSet G), H.Adj u w → w ∈ Set.range ray := by
        rintro u ⟨n, rfl⟩ w huw
        cases n with
        | zero =>
          exact ⟨1, (hdeg_one_unique hfin hv₀ (hray_adj 0) huw).symm⟩
        | succ n =>
          have hne0 : ray (n + 1) ≠ v₀ := fun h => by
            have := hray_inj (h.trans (rayWalk_zero H v₀ v₁).symm)
            omega
          have hdeg2 : hdeg H (ray (n + 1)) = 2 := by
            have h1n := h1 (ray (n + 1)); have h2n := hle2 (ray (n + 1))
            have hne1 : hdeg H (ray (n + 1)) ≠ 1 := fun h => hne0 (huniq _ h)
            omega
          have hprev : H.Adj (ray (n + 1)) (ray n) := (hray_adj n).symm
          have hnext : H.Adj (ray (n + 1)) (ray (n + 2)) := hray_adj (n + 1)
          have hne_pn : ray n ≠ ray (n + 2) :=
            (rayWalk_ne_two H n (by change 2 ≤ hdeg H (ray (n + 1)); omega)).symm
          rcases hdeg_two_other hfin hdeg2 hprev hnext hne_pn huw with rfl | rfl
          · exact ⟨n, rfl⟩
          · exact ⟨n + 2, rfl⟩
      have huniv := closed_subset_eq_univ hHconn (Set.range ray) ⟨v₀, 0, rfl⟩ hclosed
      intro w
      have : w ∈ Set.range ray := by rw [huniv]; trivial
      exact this
    have hψ_ray : ∀ n : ℕ, (ψ (ray n) : Sym2 ↥(finSet G)) = s(ray n, ray (n + 1)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero =>
          rcases adj_iso_of_hdeg_one hfin h1 ψ hv₀ with ⟨a, b, hab, hψ0, ha, _⟩
          have ha_eq : a = v₀ := huniq a ha
          subst ha_eq
          have hb_eq : b = ray 1 := hdeg_one_unique hfin hv₀ (hray_adj 0) hab
          rw [hb_eq] at hψ0
          exact hψ0
        | succ n =>
          have ihn := ih n (by omega)
          have hadjψ : H.lineGraph.Adj (ψ (ray n)) (ψ (ray (n + 1))) := ψ.map_rel_iff.2 (hray_adj n)
          rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpn, hpn1⟩
          rw [ihn] at hpn
          have hp_eq : p = ray (n + 1) := by
            rcases sym2_mem_eq_pair hpn with rfl | rfl
            · exfalso
              rcases adj_sym2_other hpn1 with ⟨q, hqn, hψn1⟩
              cases n with
              | zero =>
                have hq_eq : q = ray 1 := hdeg_one_unique hfin hv₀ (hray_adj 0) hqn
                apply hneψ; apply Subtype.ext; rw [hψn1, ihn, hq_eq]
              | succ m =>
                have hne0 : ray (m + 1) ≠ v₀ := fun h => by
                  have := hray_inj (h.trans (rayWalk_zero H v₀ v₁).symm)
                  omega
                have hdeg2 : hdeg H (ray (m + 1)) = 2 := by
                  have h1m := h1 (ray (m + 1)); have h2m := hle2 (ray (m + 1))
                  have hne1 : hdeg H (ray (m + 1)) ≠ 1 := fun h => hne0 (huniq _ h)
                  omega
                have hprev : H.Adj (ray (m + 1)) (ray m) := (hray_adj m).symm
                have hnext : H.Adj (ray (m + 1)) (ray (m + 2)) := hray_adj (m + 1)
                have hne_pn : ray m ≠ ray (m + 2) := fun h => by
                  have := hray_inj h; omega
                rcases hdeg_two_other hfin hdeg2 hprev hnext hne_pn hqn with rfl | rfl
                · have hψm := ih m (by omega)
                  have hEq : ψ (ray (m + 2)) = ψ (ray m) := by apply Subtype.ext; rw [hψn1, hψm, Sym2.eq_swap]
                  have hinj := hray_inj (ψ.injective hEq)
                  omega
                · apply hneψ; apply Subtype.ext; rw [hψn1, ihn]
            · rfl
          have hpn1' : ray (n + 1) ∈ (ψ (ray (n + 1)) : Sym2 ↥(finSet G)) := hp_eq ▸ hpn1
          rcases adj_sym2_other hpn1' with ⟨q, hqn1, hψn1⟩
          have hne0 : ray (n + 1) ≠ v₀ := fun h => by
            have := hray_inj (h.trans (rayWalk_zero H v₀ v₁).symm)
            omega
          have hdeg2 : hdeg H (ray (n + 1)) = 2 := by
            have h1n := h1 (ray (n + 1)); have h2n := hle2 (ray (n + 1))
            have hne1 : hdeg H (ray (n + 1)) ≠ 1 := fun h => hne0 (huniq _ h)
            omega
          have hprev : H.Adj (ray (n + 1)) (ray n) := (hray_adj n).symm
          have hnext : H.Adj (ray (n + 1)) (ray (n + 2)) := hray_adj (n + 1)
          have hne_pn : ray n ≠ ray (n + 2) := fun h => by
            have := hray_inj h; omega
          rcases hdeg_two_other hfin hdeg2 hprev hnext hne_pn hqn1 with rfl | rfl
          · exfalso; apply hneψ; apply Subtype.ext; rw [hψn1, ihn, Sym2.eq_swap]
          · exact hψn1
    have hk_zero : ∀ n : ℕ, kout G (ray (n + 1)) = 0 := by
      intro n
      have hkn := kout_iso G φ (ray n) (ray n) (ray (n + 1)) (hray_adj n) (hψ_ray n)
      omega
    refine ⟨kout G v₀, fun v => ?_⟩
    rcases hray_surj v with ⟨n, rfl⟩
    cases n with
    | zero => exact le_refl _
    | succ n => rw [hk_zero n]; exact Nat.zero_le _
  · push_neg at h_one
    have h2 : ∀ v : ↥(finSet G), hdeg H v = 2 := fun v => by
      have hv1 := h1 v; have hv2 := hle2 v; have hvne := h_one v; omega
    let z₀ : ↥(finSet G) := hinf.nonempty.some_mem |> fun h => ⟨_, h⟩
    rcases exists_adj_of_hdeg_pos (by have := h2 z₀; omega : 1 ≤ hdeg H z₀) with ⟨z₁, hz₀z₁⟩
    let rayPos := rayWalk H z₀ z₁
    let rayNeg := rayWalk H z₁ z₀
    let z : ℤ → ↥(finSet G)
      | Int.ofNat n => rayPos n
      | Int.negSucc n => rayNeg (n + 2)
    have hz_adj : ∀ n : ℤ, H.Adj (z n) (z (n + 1)) := by
      intro n
      cases n with
      | ofNat n => exact rayWalk_adj H hz₀z₁ n
      | negSucc n =>
        cases n with
        | zero =>
          have heq1 : (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 := rfl
          rw [heq1]
          change H.Adj (rayNeg 2) z₀
          have h := (rayWalk_adj H hz₀z₁.symm 1).symm
          simpa [rayNeg, rayWalk_one] using h
        | succ n =>
          have heq1 : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := rfl
          rw [heq1]
          exact (rayWalk_adj H hz₀z₁.symm (n + 2)).symm
    have hz_noback : ∀ n : ℤ, z (n + 1) ≠ z (n - 1) := by
      intro n
      cases n with
      | ofNat n =>
        cases n with
        | zero =>
          have heq1 : (Int.ofNat 0 + 1 : ℤ) = Int.ofNat 1 := rfl
          have heq2 : (Int.ofNat 0 - 1 : ℤ) = Int.negSucc 0 := rfl
          rw [heq1, heq2]
          change rayPos 1 ≠ rayNeg 2
          rw [show rayPos 1 = z₁ from rayWalk_one H z₀ z₁]
          have := rayWalk_ne_two H (a := z₁) (b := z₀) 0 (by rw [h2])
          exact this.symm
        | succ n =>
          have heq1 : (Int.ofNat (n + 1) + 1 : ℤ) = Int.ofNat (n + 2) := by
            change (↑(n + 1) : ℤ) + 1 = ↑(n + 2); omega
          have heq2 : (Int.ofNat (n + 1) - 1 : ℤ) = Int.ofNat n := by
            change (↑(n + 1) : ℤ) - 1 = ↑n; omega
          rw [heq1, heq2]
          exact rayWalk_ne_two H n (by rw [h2])
      | negSucc n =>
        cases n with
        | zero =>
          have heq1 : (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 := rfl
          have heq2 : (Int.negSucc 0 - 1 : ℤ) = Int.negSucc 1 := rfl
          rw [heq1, heq2]
          change rayPos 0 ≠ rayNeg 3
          rw [show rayPos 0 = z₀ from rayWalk_zero H z₀ z₁]
          have := rayWalk_ne_two H (a := z₁) (b := z₀) 1 (by rw [h2])
          rw [show rayWalk H z₁ z₀ 1 = z₀ from rayWalk_one H z₁ z₀] at this
          exact this.symm
        | succ n =>
          have heq1 : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := by
            change -(↑(n + 2) : ℤ) + 1 = -(↑(n + 1) : ℤ); omega
          have heq2 : (Int.negSucc (n + 1) - 1 : ℤ) = Int.negSucc (n + 2) := by
            change -(↑(n + 2) : ℤ) - 1 = -(↑(n + 3) : ℤ); omega
          rw [heq1, heq2]
          exact (rayWalk_ne_two H (n + 2) (by rw [h2])).symm
    have hz_inj : Function.Injective z := by
      by_contra hnot
      have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ a : ℤ, z a = z (a + d) := by
        rw [Function.Injective] at hnot
        push_neg at hnot
        rcases hnot with ⟨a, b, hab, hne⟩
        rcases lt_trichotomy a b with h | rfl | h
        · refine ⟨(b - a).toNat, by omega, a, ?_⟩
          have heq : a + ↑(b - a).toNat = b := by omega
          rwa [heq]
        · exact (hne rfl).elim
        · refine ⟨(a - b).toNat, by omega, b, ?_⟩
          have heq : b + ↑(a - b).toNat = a := by omega
          rw [heq]; exact hab.symm
      let d := Nat.find hex
      have hd_spec : 1 ≤ d ∧ ∃ a : ℤ, z a = z (a + d) := Nat.find_spec hex
      rcases hd_spec with ⟨hd1, a, hza⟩
      have hd_min : ∀ m < d, ¬ (1 ≤ m ∧ ∃ a : ℤ, z a = z (a + m)) := fun m hm => Nat.find_min hex hm
      have hd2 : 2 ≤ d := by
        by_contra hd
        have : d = 1 := by omega
        rw [this] at hza
        exact H.ne_of_adj (hz_adj a) hza
      have hd3 : 3 ≤ d := by
        by_contra hd
        have : d = 2 := by omega
        rw [this] at hza
        have := hz_noback (a + 1)
        have heq1 : a + 1 + 1 = a + (2 : ℕ) := by omega
        have heq2 : a + 1 - 1 = a := by omega
        rw [heq1, heq2] at this
        exact this hza.symm
      have hpred : z (a + ↑d - 1) = z (a - 1) := by
        have hprev_d : H.Adj (z a) (z (a + ↑d - 1)) := by
          have := (hz_adj (a + ↑d - 1)).symm
          have heq1 : a + ↑d - 1 + 1 = a + ↑d := by omega
          rw [heq1, ← hza] at this
          exact this
        have ha_prev : H.Adj (z a) (z (a - 1)) := by
          have := (hz_adj (a - 1)).symm
          have heq1 : a - 1 + 1 = a := by omega
          rwa [heq1] at this
        have ha_next : H.Adj (z a) (z (a + 1)) := hz_adj a
        have hne_apn : z (a - 1) ≠ z (a + 1) := (hz_noback a).symm
        rcases hdeg_two_other hfin (h2 (z a)) ha_prev ha_next hne_apn hprev_d with h | h
        · exact h
        · exfalso
          have hd2' : 1 ≤ d - 2 := by omega
          have heq : (a + 1) + ↑(d - 2) = a + ↑d - 1 := by omega
          exact hd_min (d - 2) (by omega) ⟨hd2', a + 1, by rw [heq, h]⟩
      let S : Set ↥(finSet G) := (fun i : ℕ => z (a + ↑i)) '' {i : ℕ | i < d}
      have hclosed : ∀ u ∈ S, ∀ w : ↥(finSet G), H.Adj u w → w ∈ S := by
        rintro u ⟨i, hi, rfl⟩ w huw
        have hprev : H.Adj (z (a + ↑i)) (z (a + ↑i - 1)) := by
          have := (hz_adj (a + ↑i - 1)).symm
          have heq1 : a + ↑i - 1 + 1 = a + ↑i := by omega
          rwa [heq1] at this
        have hnext : H.Adj (z (a + ↑i)) (z (a + ↑i + 1)) := hz_adj (a + ↑i)
        have hne_pn : z (a + ↑i - 1) ≠ z (a + ↑i + 1) := (hz_noback (a + ↑i)).symm
        rcases hdeg_two_other hfin (h2 _) hprev hnext hne_pn huw with rfl | rfl
        · cases i with
          | zero =>
            refine ⟨d - 1, by simp only [Set.mem_setOf_eq]; omega, ?_⟩
            dsimp only
            have heq : a + ↑(d - 1) = a + ↑d - 1 := by omega
            rw [heq, hpred]; simp
          | succ i' =>
            refine ⟨i', by simp only [Set.mem_setOf_eq] at hi ⊢; omega, ?_⟩
            dsimp only
            have heq : a + ↑i' = a + ↑(i' + 1) - 1 := by omega
            rw [heq]
        · by_cases hi_last : i + 1 = d
          · refine ⟨0, by simp only [Set.mem_setOf_eq]; omega, ?_⟩
            dsimp only
            simp only [Nat.cast_zero, add_zero]
            rw [hza]
            have heq2 : a + ↑i + 1 = a + ↑d := by omega
            rw [heq2]
          · refine ⟨i + 1, by simp only [Set.mem_setOf_eq] at hi ⊢; omega, ?_⟩
            dsimp only
            have heq : a + ↑(i + 1) = a + ↑i + 1 := by omega
            rw [heq]
      have huniv := closed_subset_eq_univ hHconn S ⟨z a, 0, by simp only [Set.mem_setOf_eq]; omega, by simp⟩ hclosed
      have hfinS : S.Finite := (Set.finite_lt_nat d).image _
      have hfinU : (Set.univ : Set ↥(finSet G)).Finite := huniv ▸ hfinS
      exact (Set.infinite_univ.not_finite hfinU).elim
    have hz_surj : Function.Surjective z := by
      have hclosed : ∀ u ∈ Set.range z, ∀ w : ↥(finSet G), H.Adj u w → w ∈ Set.range z := by
        rintro u ⟨n, rfl⟩ w huw
        have hprev : H.Adj (z n) (z (n - 1)) := by
          have := (hz_adj (n - 1)).symm
          have heq1 : n - 1 + 1 = n := by omega
          rwa [heq1] at this
        have hnext : H.Adj (z n) (z (n + 1)) := hz_adj n
        have hne_pn : z (n - 1) ≠ z (n + 1) := (hz_noback n).symm
        rcases hdeg_two_other hfin (h2 (z n)) hprev hnext hne_pn huw with rfl | rfl
        · exact ⟨n - 1, rfl⟩
        · exact ⟨n + 1, rfl⟩
      have huniv := closed_subset_eq_univ hHconn (Set.range z) ⟨z 0, 0, rfl⟩ hclosed
      intro v
      have : v ∈ Set.range z := by rw [huniv]; trivial
      exact this
    have hedge_z : ∀ e : H.edgeSet, ∃ c : ℤ, (e : Sym2 ↥(finSet G)) = s(z c, z (c + 1)) := by
      intro e
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases hz_surj u with ⟨n, rfl⟩
        have hprev : H.Adj (z n) (z (n - 1)) := by
          have := (hz_adj (n - 1)).symm
          have heq1 : n - 1 + 1 = n := by omega
          rwa [heq1] at this
        have hnext : H.Adj (z n) (z (n + 1)) := hz_adj n
        have hne_pn : z (n - 1) ≠ z (n + 1) := (hz_noback n).symm
        rcases hdeg_two_other hfin (h2 (z n)) hprev hnext hne_pn he with rfl | rfl
        · refine ⟨n - 1, ?_⟩
          have heq : n - 1 + 1 = n := by omega
          dsimp only
          rw [heq, Sym2.eq_swap]
        · exact ⟨n, rfl⟩
    rcases hedge_z (ψ (z 0)) with ⟨c, hψ0⟩
    have hadj01 : H.lineGraph.Adj (ψ (z 0)) (ψ (z 1)) := ψ.map_rel_iff.2 (hz_adj 0)
    rcases lineGraph_adj_iff_exists.1 hadj01 with ⟨hne01, p01, hp0, hp1⟩
    rw [hψ0] at hp0
    rcases sym2_mem_eq_pair hp0 with rfl | rfl
    · -- ψ (z 1) contains z c, so ψ (z 1) = s(z (c - 1), z c) = s(z (c - 1), z (c - 1 + 1))
      have hp1' : z c ∈ (ψ (z 1) : Sym2 ↥(finSet G)) := hp1
      rcases adj_sym2_other hp1' with ⟨q, hcq, hψ1⟩
      have hc_prev : H.Adj (z c) (z (c - 1)) := by
        have := (hz_adj (c - 1)).symm
        have heq1 : c - 1 + 1 = c := by omega
        rwa [heq1] at this
      have hc_next : H.Adj (z c) (z (c + 1)) := hz_adj c
      have hne_cpn : z (c - 1) ≠ z (c + 1) := (hz_noback c).symm
      have hq_eq : q = z (c - 1) := by
        rcases hdeg_two_other hfin (h2 (z c)) hc_prev hc_next hne_cpn hcq with rfl | rfl
        · rfl
        · exfalso; apply hne01; apply Subtype.ext; rw [hψ1, hψ0]
      rw [hq_eq] at hψ1
      have hψ_rev : ∀ n : ℤ, (ψ (z n) : Sym2 ↥(finSet G)) = s(z (c - n), z (c - n + 1)) := by
        have hpos : ∀ m : ℕ, (ψ (z m) : Sym2 ↥(finSet G)) = s(z (c - m), z (c - m + 1)) := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ih =>
            cases m with
            | zero => simpa using hψ0
            | succ m =>
              cases m with
              | zero =>
                rw [show (↑(0 + 1 : ℕ) : ℤ) = 1 from rfl,
                  show c - 1 + 1 = c by omega, Sym2.eq_swap]
                exact hψ1
              | succ m =>
                have hadjψ := ψ.map_rel_iff.2 (hz_adj (m + 1))
                rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpA, hpB⟩
                have ihm : (ψ (z ((m : ℤ) + 1)) : Sym2 ↥(finSet G)) =
                    s(z (c - ((m : ℤ) + 1)), z (c - ((m : ℤ) + 1) + 1)) := by
                  simpa [Nat.cast_add, Nat.cast_one] using ih (m + 1) (by omega)
                rw [ihm] at hpA
                have hp_eq : p = z (c - ((m : ℤ) + 1)) := by
                  rcases sym2_mem_eq_pair hpA with rfl | rfl
                  · rfl
                  · exfalso
                    rcases adj_sym2_other hpB with ⟨r, hrr, hψr⟩
                    have hprev_r : H.Adj (z (c - ((m : ℤ) + 1) + 1)) (z (c - ((m : ℤ) + 1))) := by
                      exact (hz_adj (c - ((m : ℤ) + 1))).symm
                    have hnext_r : H.Adj (z (c - ((m : ℤ) + 1) + 1)) (z (c - ((m : ℤ) + 1) + 2)) := by
                      have := hz_adj (c - ((m : ℤ) + 1) + 1)
                      have heq : c - ((m : ℤ) + 1) + 1 + 1 = c - ((m : ℤ) + 1) + 2 := by omega
                      rwa [heq] at this
                    have hne_r : z (c - ((m : ℤ) + 1)) ≠ z (c - ((m : ℤ) + 1) + 2) := by
                      have := (hz_noback (c - ((m : ℤ) + 1) + 1)).symm
                      have heq1 : c - ((m : ℤ) + 1) + 1 - 1 = c - ((m : ℤ) + 1) := by omega
                      have heq2 : c - ((m : ℤ) + 1) + 1 + 1 = c - ((m : ℤ) + 1) + 2 := by omega
                      rwa [heq1, heq2] at this
                    rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
                    · apply hneψ; apply Subtype.ext; rw [hψr, ihm, Sym2.eq_swap]
                    · have ihm0 := ih m (by omega)
                      have heq1 : c - (m : ℤ) = c - ((m : ℤ) + 1) + 1 := by omega
                      have heq2 : c - (m : ℤ) + 1 = c - ((m : ℤ) + 1) + 2 := by omega
                      rw [heq2, heq1] at ihm0
                      rw [show ((m : ℤ) + 1 + 1) = (m : ℤ) + 2 by omega] at hψr hneψ
                      have hEq : ψ (z ((m : ℤ) + 2)) = ψ (z m) := by apply Subtype.ext; rw [hψr, ihm0]
                      have hzz : z ((m : ℤ) + 2) = z m := ψ.injective hEq
                      have hinj : (m : ℤ) + 2 = (m : ℤ) := hz_inj hzz
                      omega
                have hpB' : z (c - ((m : ℤ) + 1)) ∈ (ψ (z ((m : ℤ) + 1 + 1)) : Sym2 ↥(finSet G)) := hp_eq ▸ hpB
                rcases adj_sym2_other hpB' with ⟨r, hrr, hψr⟩
                have hprev_r : H.Adj (z (c - ((m : ℤ) + 1))) (z (c - ((m : ℤ) + 1) - 1)) := by
                  have := (hz_adj (c - ((m : ℤ) + 1) - 1)).symm
                  have heq : c - ((m : ℤ) + 1) - 1 + 1 = c - ((m : ℤ) + 1) := by omega
                  rwa [heq] at this
                have hnext_r : H.Adj (z (c - ((m : ℤ) + 1))) (z (c - ((m : ℤ) + 1) + 1)) := hz_adj _
                have hne_r : z (c - ((m : ℤ) + 1) - 1) ≠ z (c - ((m : ℤ) + 1) + 1) := (hz_noback _).symm
                rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
                · have heq0 : (↑(m + 1 + 1) : ℤ) = (m : ℤ) + 1 + 1 := by omega
                  have heq1 : c - (↑(m + 1 + 1) : ℤ) = c - ((m : ℤ) + 1) - 1 := by omega
                  have heq2 : c - (↑(m + 1 + 1) : ℤ) + 1 = c - ((m : ℤ) + 1) := by omega
                  rw [heq2, heq1, heq0, Sym2.eq_swap]; exact hψr
                · exfalso; apply hneψ; apply Subtype.ext; rw [hψr, ihm]
        have hneg : ∀ m : ℕ, (ψ (z (-(m : ℤ))) : Sym2 ↥(finSet G)) = s(z (c + m), z (c + m + 1)) := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ih =>
            cases m with
            | zero => simpa using hψ0
            | succ m =>
              have hadjψ : H.lineGraph.Adj (ψ (z (-(m : ℤ)))) (ψ (z (-(m + 1 : ℤ)))) := by
                have := (hz_adj (-(m + 1 : ℤ))).symm
                have heq : -(m + 1 : ℤ) + 1 = -(m : ℤ) := by omega
                rw [heq] at this
                exact ψ.map_rel_iff.2 this
              rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpA, hpB⟩
              have ihm : (ψ (z (-(m : ℤ))) : Sym2 ↥(finSet G)) = s(z (c + m), z (c + m + 1)) :=
                ih m (by omega)
              rw [ihm] at hpA
              have hp_eq : p = z (c + m + 1) := by
                rcases sym2_mem_eq_pair hpA with rfl | rfl
                · exfalso
                  rcases adj_sym2_other hpB with ⟨r, hrr, hψr⟩
                  have hprev_r : H.Adj (z (c + m)) (z (c + m - 1)) := by
                    have := (hz_adj (c + m - 1)).symm
                    have heq : c + m - 1 + 1 = c + m := by omega
                    rwa [heq] at this
                  have hnext_r : H.Adj (z (c + m)) (z (c + m + 1)) := hz_adj _
                  have hne_r : z (c + m - 1) ≠ z (c + m + 1) := (hz_noback _).symm
                  rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
                  · have hψ1m : (ψ (z (1 - (m : ℤ))) : Sym2 ↥(finSet G)) = s(z (c + m - 1), z (c + m)) := by
                      cases m with
                      | zero =>
                        rw [show (1 - ((0 : ℕ) : ℤ)) = 1 by omega,
                          show c + ((0 : ℕ) : ℤ) - 1 = c - 1 by omega,
                          show c + ((0 : ℕ) : ℤ) = c by omega, Sym2.eq_swap]
                        exact hψ1
                      | succ m' =>
                        have hih := ih m' (by omega)
                        have heq1 : (1 - ↑(m' + 1) : ℤ) = -↑m' := by omega
                        have heq2 : c + ↑(m' + 1) - 1 = c + ↑m' := by omega
                        have heq3 : c + ↑(m' + 1) = c + ↑m' + 1 := by omega
                        rwa [heq1, heq2, heq3]
                    have hEq : ψ (z (-(m + 1 : ℤ))) = ψ (z (1 - (m : ℤ))) := by
                      apply Subtype.ext; rw [hψr, hψ1m, Sym2.eq_swap]
                    have hzz : z (-(m + 1 : ℤ)) = z (1 - (m : ℤ)) := ψ.injective hEq
                    have hinj : (-(m + 1 : ℤ)) = 1 - (m : ℤ) := hz_inj hzz
                    omega
                  · apply hneψ; apply Subtype.ext; rw [hψr, ihm]
                · rfl
              have hpB' : z (c + m + 1) ∈ (ψ (z (-(m + 1 : ℤ))) : Sym2 ↥(finSet G)) := hp_eq ▸ hpB
              rcases adj_sym2_other hpB' with ⟨r, hrr, hψr⟩
              have hprev_r : H.Adj (z (c + m + 1)) (z (c + m)) := (hz_adj (c + m)).symm
              have hnext_r : H.Adj (z (c + m + 1)) (z (c + m + 2)) := by
                have := hz_adj (c + m + 1)
                have heq : c + m + 1 + 1 = c + m + 2 := by omega
                rwa [heq] at this
              have hne_r : z (c + m) ≠ z (c + m + 2) := by
                have := (hz_noback (c + m + 1)).symm
                have heq1 : c + m + 1 - 1 = c + m := by omega
                have heq2 : c + m + 1 + 1 = c + m + 2 := by omega
                rwa [heq1, heq2] at this
              rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
              · exfalso; apply hneψ; apply Subtype.ext; rw [hψr, ihm, Sym2.eq_swap]
              · have heq0 : -(↑(m + 1) : ℤ) = -((m : ℤ) + 1) := by omega
                have heq1 : c + ↑(m + 1) = c + m + 1 := by omega
                have heq2 : c + ↑(m + 1) + 1 = c + m + 2 := by omega
                rw [heq2, heq1, heq0]; exact hψr
        intro n
        cases n with
        | ofNat m => exact hpos m
        | negSucc m =>
          have h := hneg (m + 1)
          have heq1 : (Int.negSucc m : ℤ) = -↑(m + 1) := rfl
          have heq2 : c - (-↑(m + 1) : ℤ) = c + ↑(m + 1) := by omega
          rw [heq1, heq2]
          exact h
      have hk0 : ∀ n : ℤ, kout G (z n) = 0 := by
        intro n
        have hk1 := kout_iso G φ (z (n - 1)) (z (c - (n - 1))) (z (c - (n - 1) + 1))
          (hz_adj (c - (n - 1))) (hψ_rev (n - 1))
        have hk2 := kout_iso G φ (z (c - (n - 1))) (z (n - 1)) (z (n - 1 + 1)) (hz_adj (n - 1)) (by
          have := hψ_rev (c - (n - 1))
          have heq : c - (c - (n - 1)) = n - 1 := by omega
          rwa [heq] at this)
        have heq3 : n - 1 + 1 = n := by omega
        rw [heq3] at hk2
        omega
      refine ⟨0, fun v => ?_⟩
      rcases hz_surj v with ⟨n, rfl⟩
      rw [hk0 n]
    · -- ψ (z 1) contains z (c + 1), so ψ (z 1) = s(z (c + 1), z (c + 2))
      have hp1' : z (c + 1) ∈ (ψ (z 1) : Sym2 ↥(finSet G)) := hp1
      rcases adj_sym2_other hp1' with ⟨q, hcq, hψ1⟩
      have hc_prev : H.Adj (z (c + 1)) (z c) := (hz_adj c).symm
      have hc_next : H.Adj (z (c + 1)) (z (c + 2)) := by
        have := hz_adj (c + 1)
        have heq : c + 1 + 1 = c + 2 := by omega
        rwa [heq] at this
      have hne_cpn : z c ≠ z (c + 2) := by
        have := (hz_noback (c + 1)).symm
        have heq1 : c + 1 - 1 = c := by omega
        have heq2 : c + 1 + 1 = c + 2 := by omega
        rwa [heq1, heq2] at this
      have hq_eq : q = z (c + 2) := by
        rcases hdeg_two_other hfin (h2 (z (c + 1))) hc_prev hc_next hne_cpn hcq with rfl | rfl
        · exfalso; apply hne01; apply Subtype.ext; rw [hψ1, hψ0, Sym2.eq_swap]
        · rfl
      rw [hq_eq] at hψ1
      have hψ_fwd : ∀ n : ℤ, (ψ (z n) : Sym2 ↥(finSet G)) = s(z (c + n), z (c + n + 1)) := by
        have hpos : ∀ m : ℕ, (ψ (z m) : Sym2 ↥(finSet G)) = s(z (c + m), z (c + m + 1)) := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ih =>
            cases m with
            | zero => simpa using hψ0
            | succ m =>
              cases m with
              | zero =>
                rw [show (↑(0 + 1 : ℕ) : ℤ) = 1 from rfl, show c + 1 + 1 = c + 2 by omega]
                exact hψ1
              | succ m =>
                have hadjψ := ψ.map_rel_iff.2 (hz_adj (m + 1))
                rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpA, hpB⟩
                have ihm : (ψ (z ((m : ℤ) + 1)) : Sym2 ↥(finSet G)) =
                    s(z (c + ((m : ℤ) + 1)), z (c + ((m : ℤ) + 1) + 1)) := by
                  simpa [Nat.cast_add, Nat.cast_one] using ih (m + 1) (by omega)
                rw [ihm] at hpA
                have hp_eq : p = z (c + (m + 1) + 1) := by
                  rcases sym2_mem_eq_pair hpA with rfl | rfl
                  · exfalso
                    rcases adj_sym2_other hpB with ⟨r, hrr, hψr⟩
                    have hprev_r : H.Adj (z (c + (m + 1))) (z (c + (m + 1) - 1)) := by
                      have := (hz_adj (c + (m + 1) - 1)).symm
                      have heq : c + (m + 1) - 1 + 1 = c + (m + 1) := by omega
                      rwa [heq] at this
                    have hnext_r : H.Adj (z (c + (m + 1))) (z (c + (m + 1) + 1)) := hz_adj _
                    have hne_r : z (c + (m + 1) - 1) ≠ z (c + (m + 1) + 1) := (hz_noback _).symm
                    rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
                    · have ihm0 := ih m (by omega)
                      have heq1 : c + (m : ℤ) = c + (m + 1) - 1 := by omega
                      have heq2 : c + (m : ℤ) + 1 = c + (m + 1) := by omega
                      rw [heq2, heq1] at ihm0
                      rw [show (↑m + 1 + 1 : ℤ) = ↑m + 2 by omega] at hψr
                      have hEq : ψ (z ((m : ℤ) + 2)) = ψ (z m) := by apply Subtype.ext; rw [hψr, ihm0, Sym2.eq_swap]
                      have hzz : z ((m : ℤ) + 2) = z m := ψ.injective hEq
                      have hinj : ((m : ℤ) + 2 : ℤ) = (m : ℤ) := hz_inj hzz
                      omega
                    · apply hneψ; apply Subtype.ext; rw [hψr, ihm]
                  · rfl
                have hpB' : z (c + (m + 1) + 1) ∈ (ψ (z ((m : ℤ) + 1 + 1)) : Sym2 ↥(finSet G)) := hp_eq ▸ hpB
                rcases adj_sym2_other hpB' with ⟨r, hrr, hψr⟩
                have hprev_r : H.Adj (z (c + (m + 1) + 1)) (z (c + (m + 1))) := (hz_adj _).symm
                have hnext_r : H.Adj (z (c + (m + 1) + 1)) (z (c + (m + 1) + 2)) := by
                  have := hz_adj (c + (m + 1) + 1)
                  have heq : c + (m + 1) + 1 + 1 = c + (m + 1) + 2 := by omega
                  rwa [heq] at this
                have hne_r : z (c + (m + 1)) ≠ z (c + (m + 1) + 2) := by
                  have := (hz_noback (c + (m + 1) + 1)).symm
                  have heq1 : c + (m + 1) + 1 - 1 = c + (m + 1) := by omega
                  have heq2 : c + (m + 1) + 1 + 1 = c + (m + 1) + 2 := by omega
                  rwa [heq1, heq2] at this
                rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
                · exfalso
                  apply hneψ; apply Subtype.ext; rw [hψr, ihm, Sym2.eq_swap]
                · have heq1 : (↑(m + 1 + 1) : ℤ) = ↑m + 1 + 1 := by omega
                  have heq2 : c + ↑(m + 1 + 1) + 1 = c + (↑m + 1) + 2 := by omega
                  have heq3 : c + ↑(m + 1 + 1) = c + (↑m + 1) + 1 := by omega
                  rw [heq2, heq3, heq1]
                  exact hψr
        have hneg : ∀ m : ℕ, (ψ (z (-(m : ℤ))) : Sym2 ↥(finSet G)) = s(z (c - m), z (c - m + 1)) := by
          intro m
          induction m using Nat.strong_induction_on with
          | h m ih =>
            cases m with
            | zero => simpa using hψ0
            | succ m =>
              have hadjψ : H.lineGraph.Adj (ψ (z (-(m : ℤ)))) (ψ (z (-(m + 1 : ℤ)))) := by
                have := (hz_adj (-(m + 1 : ℤ))).symm
                have heq : -(m + 1 : ℤ) + 1 = -(m : ℤ) := by omega
                rw [heq] at this
                exact ψ.map_rel_iff.2 this
              rcases lineGraph_adj_iff_exists.1 hadjψ with ⟨hneψ, p, hpA, hpB⟩
              have ihm := ih m (by omega)
              rw [ihm] at hpA
              have hp_eq : p = z (c - m) := by
                rcases sym2_mem_eq_pair hpA with rfl | rfl
                · rfl
                · exfalso
                  rcases adj_sym2_other hpB with ⟨r, hrr, hψr⟩
                  have hprev_r : H.Adj (z (c - m + 1)) (z (c - m)) := (hz_adj _).symm
                  have hnext_r : H.Adj (z (c - m + 1)) (z (c - m + 2)) := by
                    have := hz_adj (c - m + 1)
                    have heq : c - m + 1 + 1 = c - m + 2 := by omega
                    rwa [heq] at this
                  have hne_r : z (c - m) ≠ z (c - m + 2) := by
                    have := (hz_noback (c - m + 1)).symm
                    have heq1 : c - m + 1 - 1 = c - m := by omega
                    have heq2 : c - m + 1 + 1 = c - m + 2 := by omega
                    rwa [heq1, heq2] at this
                  rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
                  · apply hneψ; apply Subtype.ext; rw [hψr, ihm, Sym2.eq_swap]
                  · have hψ1m : (ψ (z (1 - (m : ℤ))) : Sym2 ↥(finSet G)) = s(z (c - m + 1), z (c - m + 2)) := by
                      cases m with
                      | zero =>
                        rw [show (1 - ((0 : ℕ) : ℤ)) = 1 by omega,
                          show c - ((0 : ℕ) : ℤ) + 1 = c + 1 by omega,
                          show c - ((0 : ℕ) : ℤ) + 2 = c + 2 by omega]
                        exact hψ1
                      | succ m' =>
                        have hih := ih m' (by omega)
                        have heq1 : (1 - ↑(m' + 1) : ℤ) = -↑m' := by omega
                        have heq2 : c - ↑(m' + 1) + 1 = c - ↑m' := by omega
                        have heq3 : c - ↑(m' + 1) + 2 = c - ↑m' + 1 := by omega
                        rwa [heq1, heq2, heq3]
                    have hEq : ψ (z (-(m + 1 : ℤ))) = ψ (z (1 - (m : ℤ))) := by
                      apply Subtype.ext; rw [hψr, hψ1m]
                    have hzz : z (-(m + 1 : ℤ)) = z (1 - (m : ℤ)) := ψ.injective hEq
                    have hinj : (-(m + 1 : ℤ)) = 1 - (m : ℤ) := hz_inj hzz
                    omega
              have hpB' : z (c - m) ∈ (ψ (z (-(m + 1 : ℤ))) : Sym2 ↥(finSet G)) := hp_eq ▸ hpB
              rcases adj_sym2_other hpB' with ⟨r, hrr, hψr⟩
              have hprev_r : H.Adj (z (c - m)) (z (c - m - 1)) := by
                have := (hz_adj (c - m - 1)).symm
                have heq : c - m - 1 + 1 = c - m := by omega
                rwa [heq] at this
              have hnext_r : H.Adj (z (c - m)) (z (c - m + 1)) := hz_adj _
              have hne_r : z (c - m - 1) ≠ z (c - m + 1) := (hz_noback _).symm
              rcases hdeg_two_other hfin (h2 _) hprev_r hnext_r hne_r hrr with rfl | rfl
              · have heq0 : -(↑(m + 1) : ℤ) = -((m : ℤ) + 1) := by omega
                have heq1 : c - (↑(m + 1) : ℤ) = c - ↑m - 1 := by omega
                have heq2 : c - ↑m - 1 + 1 = c - ↑m := by omega
                rw [heq0, heq1, heq2, Sym2.eq_swap]; exact hψr
              · exfalso; apply hneψ; apply Subtype.ext; rw [hψr, ihm]
        intro n
        cases n with
        | ofNat m => exact hpos m
        | negSucc m =>
          have h := hneg (m + 1)
          have heq1 : (Int.negSucc m : ℤ) = -↑(m + 1) := rfl
          have heq2 : c + (-↑(m + 1) : ℤ) = c - ↑(m + 1) := by omega
          rw [heq1, heq2]
          exact h
      have hk0 : ∀ n : ℤ, kout G (z n) = 0 := by
        refine recurrence_int_zero (fun n => kout G (z n)) (-c) ?_
        intro n
        have hk := kout_iso G φ (z (n - c)) (z (c + (n - c))) (z (c + (n - c) + 1))
          (hz_adj _) (hψ_fwd (n - c))
        have heq1 : c + (n - c) = n := by omega
        have heq2 : n + -c = n - c := by omega
        rw [heq1] at hk
        rw [heq2, hk]
      refine ⟨0, fun v => ?_⟩
      rcases hz_surj v with ⟨n, rfl⟩
      rw [hk0 n]

end Disproof_mo_487188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487188.main) := by
  rintro ⟨G, hconn, ⟨φ⟩, N, hdeg⟩
  have hinf := Disproof_mo_487188.finSet_infinite ⟨N, hdeg⟩
  obtain ⟨M, hM⟩ := Disproof_mo_487188.kout_zero_of_hdeg_le_two hconn φ hinf
  have hHconn := Disproof_mo_487188.induce_connected hconn φ hinf.nonempty
  haveI : Infinite ↥(Disproof_mo_487188.finSet G) := hinf.to_subtype
  have hle2 := Disproof_mo_487188.hdeg_le_two hHconn inferInstance
    Disproof_mo_487188.induce_neighborSet_finite (Disproof_mo_487188.restrictIso G φ)
  rcases hdeg (max N (M + 3)) (le_max_left _ _) with ⟨v, hv⟩
  rcases Disproof_mo_487188.encard_eq_nat_finite hv with ⟨hvfin, hvnc⟩
  have h1 := Disproof_mo_487188.gdeg_eq_hdeg_add_kout G ⟨v, hvfin⟩
  rw [hvnc] at h1
  have h2 := hle2 ⟨v, hvfin⟩
  have h3 := hM ⟨v, hvfin⟩
  omega
