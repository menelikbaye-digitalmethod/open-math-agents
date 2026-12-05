import OMAStatements.S_mo_396281

open CategoryTheory MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open SSet.modelCategoryQuillen

namespace OMA.P_mo_396281

/-- the collapse of the edge -/
abbrev sg : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.σ 0
/-- the end point of the edge -/
abbrev tg : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.δ 0

structure Spx (U : Prop) (m : SimplexCategory) where
  v : ((⦋0⦌ : SimplexCategory) ⟶ m) → Bool
  c : ((⦋1⦌ : SimplexCategory) ⟶ m) → Bool
  deg : ∀ p, c (sg ≫ p) = false
  tgt : ∀ e, c e = true → v (tg ≫ e) = true
  top : U → ∀ p, v p = true

theorem Spx.ext' {U : Prop} {m : SimplexCategory} {a b : Spx U m}
    (h1 : a.v = b.v) (h2 : a.c = b.c) : a = b := by
  cases a; cases b; simp_all

def Spx.map {U : Prop} {m n : SimplexCategory} (φ : n ⟶ m) (a : Spx U m) : Spx U n where
  v p := a.v (p ≫ φ)
  c e := a.c (e ≫ φ)
  deg p := by rw [Category.assoc]; exact a.deg _
  tgt e h := by rw [Category.assoc]; exact a.tgt _ h
  top hU p := a.top hU _

def K (U : Prop) : SSet.{0} where
  obj m := Spx U m.unop
  map φ := ↾(Spx.map φ.unop)
  map_id m := by
    ext a
    exact Spx.ext' (by funext p; simp [Spx.map]) (by funext p; simp [Spx.map])
  map_comp φ ψ := by
    ext a
    exact Spx.ext' (by funext p; simp [Spx.map]) (by funext p; simp [Spx.map])

theorem K_map_v {U : Prop} {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a : (K U).obj m)
    (p : (⦋0⦌ : SimplexCategory) ⟶ n.unop) :
    Spx.v ((K U).map φ a) p = Spx.v a (p ≫ φ.unop) := rfl

theorem K_map_c {U : Prop} {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (a : (K U).obj m)
    (e : (⦋1⦌ : SimplexCategory) ⟶ n.unop) :
    Spx.c ((K U).map φ a) e = Spx.c a (e ≫ φ.unop) := rfl

/-- naturality of a map out of a horn, along a simplex of the horn -/
theorem horn_nat {U : Prop} {n : ℕ} {i : Fin (n + 1)} (g : (Λ[n, i] : SSet.{0}) ⟶ K U)
    {m : SimplexCategoryᵒᵖ} (s : Δ[n].obj m) (hs : s ∈ Λ[n, i].obj m)
    {k : SimplexCategory} (q : k ⟶ m.unop)
    (h : SSet.stdSimplex.objEquiv.symm (q ≫ SSet.stdSimplex.objEquiv s) ∈ Λ[n, i].obj (op k)) :
    g.app (op k) ⟨_, h⟩ = (K U).map q.op (g.app m ⟨s, hs⟩) := by
  have := congrFun (congrArg (fun t => t.hom) (g.naturality q.op)) ⟨s, hs⟩
  exact this

theorem mem_of_comp {n : ℕ} {i : Fin (n + 1)} {k l : SimplexCategory} (q : l ⟶ k)
    (r : k ⟶ ⦋n⦌) (h : SSet.stdSimplex.objEquiv.symm r ∈ (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op k)) :
    SSet.stdSimplex.objEquiv.symm (q ≫ r) ∈ (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op l) :=
  (Λ[n, i] : SSet.Subcomplex.{0} _).map q.op h

theorem horn_nat' {U : Prop} {n : ℕ} {i : Fin (n + 1)} (g : (Λ[n, i] : SSet.{0}) ⟶ K U)
    {k l : SimplexCategory} (q : l ⟶ k) (r : k ⟶ ⦋n⦌)
    (h0 : SSet.stdSimplex.objEquiv.symm r ∈ (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op k))
    (h : SSet.stdSimplex.objEquiv.symm (q ≫ r) ∈ (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op l)) :
    g.app (op l) ⟨_, h⟩ = (K U).map q.op (g.app (op k) ⟨_, h0⟩) :=
  horn_nat g _ h0 q h

open Classical in
/-- the filler of a horn in `K U` -/
noncomputable def filler {U : Prop} {n : ℕ} {i : Fin (n + 1)} (g : (Λ[n, i] : SSet.{0}) ⟶ K U) :
    (K U).obj (op ⦋n⦌) where
  v p := if h : SSet.stdSimplex.objEquiv.symm p ∈ Λ[n, i].obj (op ⦋0⦌) then
    Spx.v (g.app _ ⟨_, h⟩) (𝟙 _) else true
  c e := if h : SSet.stdSimplex.objEquiv.symm e ∈ Λ[n, i].obj (op ⦋1⦌) then
    Spx.c (g.app _ ⟨_, h⟩) (𝟙 _) else false
  deg p := by
    split_ifs with h
    · have h0 : SSet.stdSimplex.objEquiv.symm p ∈ (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op ⦋0⦌) := by
        have := mem_of_comp tg _ h
        rwa [← Category.assoc, SimplexCategory.δ_comp_σ_self' (by rfl), Category.id_comp] at this
      have := horn_nat' g sg p h0 h
      rw [this, K_map_c]
      exact Spx.deg _ (𝟙 _)
    · rfl
  tgt e he := by
    split_ifs at he with h
    have h0 := mem_of_comp tg _ h
    rw [dif_pos h0, horn_nat' g tg e h h0, K_map_v]
    exact Spx.tgt _ _ he
  top hU p := by
    split_ifs with h
    · exact Spx.top _ hU _
    · rfl

theorem filler_spec {U : Prop} {n : ℕ} {i : Fin (n + 1)} (g : (Λ[n, i] : SSet.{0}) ⟶ K U) :
    Λ[n, i].ι ≫ SSet.yonedaEquiv.symm (filler g) = g := by
  ext m ⟨s, hs⟩
  apply Spx.ext'
  · funext p
    have h : SSet.stdSimplex.objEquiv.symm (p ≫ SSet.stdSimplex.objEquiv s) ∈
        (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op ⦋0⦌) :=
      (Λ[n, i] : SSet.Subcomplex.{0} _).map p.op hs
    have := horn_nat g s hs p h
    change (filler g).v (p ≫ SSet.stdSimplex.objEquiv s) = _
    simp only [filler]
    rw [dif_pos h, this, K_map_v]
    exact congrArg _ (Category.id_comp p)
  · funext p
    have h : SSet.stdSimplex.objEquiv.symm (p ≫ SSet.stdSimplex.objEquiv s) ∈
        (Λ[n, i] : SSet.Subcomplex.{0} _).obj (op ⦋1⦌) :=
      (Λ[n, i] : SSet.Subcomplex.{0} _).map p.op hs
    have := horn_nat g s hs p h
    change (filler g).c (p ≫ SSet.stdSimplex.objEquiv s) = _
    simp only [filler]
    rw [dif_pos h, this, K_map_c]
    exact congrArg _ (Category.id_comp p)

instance kan (U : Prop) : SSet.KanComplex (K U) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  exact ⟨⟨{
    l := SSet.yonedaEquiv.symm (filler t)
    fac_left := filler_spec t
    fac_right := by subsingleton }⟩⟩

/-- the total space: two vertices `false`, `true`; labelled edges may only end at `true` -/
abbrev X : SSet.{0} := K False
/-- the base: one vertex, edges labelled by `Bool` -/
abbrev Y : SSet.{0} := K True

def fSpx {m : SimplexCategory} (a : Spx False m) : Spx True m where
  v _ := true
  c := a.c
  deg := a.deg
  tgt _ _ := rfl
  top _ _ := rfl

def f : X ⟶ Y where
  app m := ↾(fSpx (m := m.unop))
  naturality _ _ _ := by
    ext a
    exact Spx.ext' rfl rfl

theorem f_c {m : SimplexCategoryᵒᵖ} (a : X.obj m) (e : (⦋1⦌ : SimplexCategory) ⟶ m.unop) :
    Spx.c (f.app m a) e = Spx.c a e := rfl

/-- the vertex `0` of `Δ[1]` -/
noncomputable abbrev z0 : (Δ[1] : SSet.{0}).obj (op ⦋0⦌) := SSet.stdSimplex.obj₀Equiv.symm 0

theorem edge_eq {S : SSet.{0}} {m : SimplexCategoryᵒᵖ} (x : (S ⊗ Δ[1]).obj m)
    (e : (⦋1⦌ : SimplexCategory) ⟶ m.unop)
    (hz : (Δ[1] : SSet.{0}).map (tg ≫ e).op x.2 = z0) :
    (S ⊗ Δ[1]).map e.op x = SSet.ι₀.app (op ⦋1⦌) (S.map e.op x.1) := by
  have h1 : ((S ⊗ Δ[1]).map e.op x) = (S.map e.op x.1, (Δ[1] : SSet.{0}).map e.op x.2) := rfl
  rw [h1]
  refine Prod.ext rfl ?_
  have hw : (Δ[1] : SSet.{0}).map tg.op ((Δ[1] : SSet.{0}).map e.op x.2) = z0 := hz
  have h0 : ((Δ[1] : SSet.{0}).map e.op x.2 : (Δ[1] : SSet.{0}) _⦋1⦌) 1 = 0 :=
    congrArg (fun t : (Δ[1] : SSet.{0}) _⦋0⦌ => t 0) hw
  have hm := SSet.stdSimplex.monotone_apply ((Δ[1] : SSet.{0}).map e.op x.2)
  apply SSet.stdSimplex.ext
  intro i
  have hi : i ≤ 1 := Fin.le_last i
  have h5 : ((Δ[1] : SSet.{0}).map e.op x.2 : (Δ[1] : SSet.{0}) _⦋1⦌) i ≤ 0 :=
    (hm hi).trans_eq h0
  exact le_antisymm h5 (Fin.zero_le _)

section lift
variable {S : SSet.{0}} (u : S ⟶ X) (vv : S ⊗ Δ[1] ⟶ Y) (w : u ≫ f = SSet.ι₀ ≫ vv)
include w

theorem w_app {m : SimplexCategoryᵒᵖ} (y : S.obj m) :
    vv.app m (SSet.ι₀.app m y) = f.app m (u.app m y) :=
  (congrFun (congrArg (fun t => (t.app m).hom) w) y).symm

open Classical in
noncomputable def Hsimp (m : SimplexCategoryᵒᵖ) (x : (S ⊗ Δ[1]).obj m) : Spx False m.unop where
  v p := if (Δ[1] : SSet.{0}).map p.op x.2 = z0 then Spx.v (u.app m x.1) p else true
  c e := Spx.c (vv.app m x) e
  deg p := Spx.deg (vv.app m x) p
  tgt e he := by
    split_ifs with hz
    · have h1 : vv.app _ ((S ⊗ Δ[1]).map e.op x) = Y.map e.op (vv.app m x) :=
        congrFun (congrArg (fun t => t.hom) (vv.naturality e.op)) x
      have h2 : u.app _ (S.map e.op x.1) = X.map e.op (u.app m x.1) :=
        congrFun (congrArg (fun t => t.hom) (u.naturality e.op)) x.1
      rw [edge_eq x e hz, w_app u vv w, h2] at h1
      have h3 := congrArg (fun t => Spx.c t (𝟙 _)) h1
      simp only [f_c, K_map_c] at h3
      apply Spx.tgt
      rw [← he]
      simpa using h3
    · rfl
  top h := h.elim

end lift

section lift2
variable {S : SSet.{0}} (u : S ⟶ X) (vv : S ⊗ Δ[1] ⟶ Y) (w : u ≫ f = SSet.ι₀ ≫ vv)

noncomputable def H : S ⊗ Δ[1] ⟶ X where
  app m := ↾(Hsimp u vv w m)
  naturality m n φ := by
    ext x
    have h2 : u.app _ (S.map φ x.1) = X.map φ (u.app m x.1) :=
      congrFun (congrArg (fun t => t.hom) (u.naturality φ)) x.1
    have h1 : vv.app _ ((S ⊗ Δ[1]).map φ x) = Y.map φ (vv.app m x) :=
      congrFun (congrArg (fun t => t.hom) (vv.naturality φ)) x
    apply Spx.ext'
    · funext p
      change (if (Δ[1] : SSet.{0}).map p.op ((Δ[1] : SSet.{0}).map φ x.2) = z0 then
        Spx.v (u.app _ (S.map φ x.1)) p else true) =
        (if (Δ[1] : SSet.{0}).map (p ≫ φ.unop).op x.2 = z0 then
        Spx.v (u.app m x.1) (p ≫ φ.unop) else true)
      rw [h2]
      rfl
    · funext e
      change Spx.c (vv.app _ ((S ⊗ Δ[1]).map φ x)) e = Spx.c (vv.app m x) (e ≫ φ.unop)
      rw [h1]
      rfl

theorem H_left : SSet.ι₀ ≫ H u vv w = u := by
  ext m y
  apply Spx.ext'
  · funext p
    change (if (Δ[1] : SSet.{0}).map p.op (SSet.ι₀.app m y).2 = z0 then
        Spx.v (u.app m y) p else true) = _
    have hz : (Δ[1] : SSet.{0}).map p.op (SSet.ι₀.app m y).2 = z0 :=
      SSet.stdSimplex.ext _ _ (fun i => rfl)
    rw [if_pos hz]
    rfl
  · funext e
    change Spx.c (vv.app m (SSet.ι₀.app m y)) e = _
    rw [w_app u vv w]
    rfl

theorem H_right : H u vv w ≫ f = vv := by
  ext m x
  apply Spx.ext'
  · funext p
    exact (Spx.top (vv.app m x) trivial p).symm
  · rfl

end lift2

theorem hur (S : SSet.{0}) : HasLiftingProperty (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) f :=
  ⟨fun {u vv} sq => ⟨⟨{
    l := H u vv sq.w
    fac_left := H_left u vv sq.w
    fac_right := H_right u vv sq.w }⟩⟩⟩

/-- the vertex `false` of `X` -/
def pt : X.obj (op ⦋0⦌) where
  v _ := false
  c _ := false
  deg _ := rfl
  tgt _ h := by simp at h
  top h := h.elim

theorem sg_ne (p : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) : sg ≫ p ≠ 𝟙 _ := by
  intro h
  have h0 := congrArg (fun q : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => q.toOrderHom 0) h
  have h1 := congrArg (fun q : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => q.toOrderHom 1) h
  have h2 : (sg ≫ p).toOrderHom 0 = (sg ≫ p).toOrderHom 1 :=
    congrArg p.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  have h3 : (0 : Fin 2) = 1 := h0.symm.trans (h2.trans h1)
  exact absurd h3 (by decide)

open Classical in
/-- the nondegenerate edge of `Y` with label `true` -/
noncomputable def eY : Y.obj (op ⦋1⦌) where
  v _ := true
  c e := decide (e = 𝟙 _)
  deg p := by simpa using sg_ne p
  tgt _ _ := rfl
  top _ _ := rfl

theorem id_notMem : SSet.stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)) ∉
    (Λ[1, 1] : SSet.Subcomplex.{0} _).obj (op ⦋1⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  rintro ⟨j, -, hr⟩
  exact hr ⟨j, rfl⟩

theorem tg_mem : SSet.stdSimplex.objEquiv.symm tg ∈
    (Λ[1, 1] : SSet.Subcomplex.{0} _).obj (op ⦋0⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  refine ⟨0, by decide, ?_⟩
  rintro ⟨a, ha⟩
  have h1 : (SSet.stdSimplex.objEquiv.symm tg : (Δ[1] : SSet.{0}) _⦋0⦌) a = 1 := by
    fin_cases a
    rfl
  exact absurd (h1.symm.trans ha) (by decide)

theorem sq_comm : (SSet.const pt : (Λ[1, 1] : SSet.{0}) ⟶ X) ≫ f =
    (Λ[1, 1] : SSet.Subcomplex.{0} _).ι ≫ SSet.yonedaEquiv.symm eY := by
  ext m ⟨s, hs⟩
  apply Spx.ext'
  · rfl
  · funext e
    change false = decide (e ≫ SSet.stdSimplex.objEquiv s = 𝟙 _)
    symm
    rw [decide_eq_false_iff_not]
    intro h
    have h' : SSet.stdSimplex.objEquiv.symm (e ≫ SSet.stdSimplex.objEquiv s) ∈
        (Λ[1, 1] : SSet.Subcomplex.{0} _).obj (op ⦋1⦌) :=
      (Λ[1, 1] : SSet.Subcomplex.{0} _).map e.op hs
    rw [h] at h'
    exact id_notMem h'

theorem notFib : ¬ Fibration f := by
  intro hf
  have : HasLiftingProperty (Λ[1, 1] : SSet.Subcomplex.{0} _).ι f :=
    inferInstanceAs (HasLiftingProperty (SSet.horn.{0} (0 + 1) (1 : Fin (0 + 2))).ι f)
  have sq : CommSq (SSet.const pt : (Λ[1, 1] : SSet.{0}) ⟶ X)
      (Λ[1, 1] : SSet.Subcomplex.{0} _).ι f (SSet.yonedaEquiv.symm eY) := ⟨sq_comm⟩
  obtain ⟨l, hl, hr⟩ : ∃ l : Δ[1] ⟶ X, (Λ[1, 1] : SSet.Subcomplex.{0} _).ι ≫ l = SSet.const pt ∧
      l ≫ f = SSet.yonedaEquiv.symm eY := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hR : f.app _ (l.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))) =
      Y.map (𝟙 (⦋1⦌ : SimplexCategory)).op eY :=
    congrFun (congrArg (fun t => (t.app (op ⦋1⦌)).hom) hr) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hc : Spx.c (l.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (𝟙 _) = true := by
    have := congrArg (fun t => Spx.c t (𝟙 _)) hR
    simp only [f_c, K_map_c] at this
    rw [this]
    simp [eY]
  have hv := Spx.tgt _ _ hc
  have hL : l.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm tg) =
      (SSet.const pt : (Λ[1, 1] : SSet.{0}) ⟶ X).app (op ⦋0⦌) ⟨_, tg_mem⟩ :=
    congrFun (congrArg (fun t => (t.app (op ⦋0⦌)).hom) hl) ⟨_, tg_mem⟩
  have hN : l.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm tg) =
      X.map tg.op (l.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))) :=
    congrFun (congrArg (fun t => t.hom) (l.naturality tg.op)) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have h4 := congrArg (fun t => Spx.v t (𝟙 _)) (hN.symm.trans hL)
  simp only [K_map_v] at h4
  have h5 : Spx.v (l.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))) (tg ≫ 𝟙 _) = false := by
    rw [Category.comp_id, ← Category.id_comp tg]
    exact h4
  rw [h5] at hv
  exact absurd hv (by decide)

end OMA.P_mo_396281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396281.main) := by
  intro h
  exact OMA.P_mo_396281.notFib
    (h _ _ OMA.P_mo_396281.f (OMA.P_mo_396281.kan _) (OMA.P_mo_396281.kan _) OMA.P_mo_396281.hur)
