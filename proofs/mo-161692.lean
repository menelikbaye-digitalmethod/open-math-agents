import OMAStatements.S_mo_161692
import Mathlib

open OMA.S_mo_161692

namespace OMA

def plen {G : RGraph} : ∀ {x y : G.V}, IdFreePath G x y → ℕ
  | _, _, IdFreePath.nil _ => 0
  | _, _, IdFreePath.cons _ _ p => plen p + 1

theorem hom_ext' {X Y : RGraph} (F G : RGraphHom X Y) (hV : ∀ x, F.toV x = G.toV x)
    (hE : ∀ (x y : X.V) (e : X.E x y), HEq (F.toE e) (G.toE e)) : F = G := by
  cases F with
  | mk FV FE Fid =>
  cases G with
  | mk GV GE Gid =>
  have h1 : FV = GV := funext hV
  subst h1
  have h2 : @FE = @GE := by
    funext x y e
    exact eq_of_heq (hE x y e)
  subst h2
  rfl

theorem isId_map {G H : RGraph} (F : RGraphHom G H) {x y : G.V} (e : G.E x y) (h : IsIdEdge e) :
    IsIdEdge (F.toE e) := by
  obtain ⟨hxy, he⟩ := h
  subst hxy
  subst he
  exact ⟨rfl, F.map_id x⟩

theorem isId_heq {G : RGraph} {x y : G.V} (e : G.E x y) (h : IsIdEdge e) :
    HEq e (G.idEdge x) := by
  obtain ⟨hxy, he⟩ := h
  subst hxy
  subst he
  rfl

theorem heq_idEdge (D : RGraph) {a b : D.V} (h : a = b) : HEq (D.idEdge a) (D.idEdge b) := by
  subst h; rfl

theorem cast_path_heq {H : RGraph} {a b c : H.V} (hh : b = a) (q : IdFreePath H b c) :
    HEq (hh ▸ q : IdFreePath H a c) q := by
  subst hh; rfl

theorem mcons_nid {G H : RGraph} (f : RGraphHom G H) {x y z : G.V} (e : G.E x y) (he : ¬ IsIdEdge e)
    (p : IdFreePath G y z) (h : ¬ IsIdEdge (f.toE e)) :
    freeCatMapPath f (IdFreePath.cons e he p) = IdFreePath.cons (f.toE e) h (freeCatMapPath f p) := by
  simp only [freeCatMapPath, dif_neg h]

theorem mcons_id {G H : RGraph} (f : RGraphHom G H) {x y z : G.V} (e : G.E x y) (he : ¬ IsIdEdge e)
    (p : IdFreePath G y z) (h : IsIdEdge (f.toE e)) :
    HEq (freeCatMapPath f (IdFreePath.cons e he p)) (freeCatMapPath f p) := by
  simp only [freeCatMapPath, dif_pos h]
  exact cast_path_heq _ _

theorem map_heq {G H : RGraph} (f : RGraphHom G H) {a b c d : G.V} (q : IdFreePath G a b)
    (q' : IdFreePath G c d) (h1 : a = c) (h2 : b = d) (hq : HEq q q') :
    HEq (freeCatMapPath f q) (freeCatMapPath f q') := by
  subst h1; subst h2; cases hq; rfl

theorem cons_heq {G : RGraph} {x y z z' : G.V} (e : G.E x y) (he : ¬ IsIdEdge e)
    (p : IdFreePath G y z) (p' : IdFreePath G y z') (hz : z = z') (hp : HEq p p') :
    HEq (IdFreePath.cons e he p) (IdFreePath.cons e he p') := by
  subst hz; cases hp; rfl

theorem len_heq {D : RGraph} {x y x' y' : D.V} (p : IdFreePath D x y) (p' : IdFreePath D x' y')
    (hx : x = x') (hy : y = y') (h : HEq p p') : plen p = plen p' := by
  subst hx; subst hy; rw [eq_of_heq h]

theorem len_zero' {G : RGraph} : ∀ {a b : G.V} (α : IdFreePath G a b), plen α = 0 →
    HEq α (IdFreePath.nil a : IdFreePath G a a)
  | _, _, IdFreePath.nil _, _ => HEq.rfl
  | _, _, IdFreePath.cons _ _ _, h => by simp [plen] at h

theorem map_eq_heq {G H : RGraph} {F F' : RGraphHom G H} (h : F = F') {x y : G.V}
    (α : IdFreePath G x y) : HEq (freeCatMapPath F α) (freeCatMapPath F' α) := by
  subst h; rfl

theorem map_comp {G H K : RGraph} (f : RGraphHom H K) (g : RGraphHom G H) :
    ∀ {x y : G.V} (e : IdFreePath G x y),
      HEq (freeCatMapPath (RGraphHom.comp f g) e) (freeCatMapPath f (freeCatMapPath g e))
  | _, _, IdFreePath.nil x => HEq.rfl
  | _, _, IdFreePath.cons (y := y) e he p => by
    have ih := map_comp f g p
    by_cases h1 : IsIdEdge (g.toE e)
    · have h2 : IsIdEdge ((RGraphHom.comp f g).toE e) := isId_map f _ h1
      refine (mcons_id (RGraphHom.comp f g) e he p h2).trans (ih.trans ?_)
      obtain ⟨hxy, _⟩ := h1
      exact (map_heq f _ _ hxy rfl (mcons_id g e he p ⟨hxy, by assumption⟩)).symm
    · rw [mcons_nid g e he p h1]
      by_cases h2 : IsIdEdge (f.toE (g.toE e))
      · refine (mcons_id (RGraphHom.comp f g) e he p h2).trans (ih.trans ?_)
        exact (mcons_id f (g.toE e) h1 _ h2).symm
      · rw [mcons_nid (RGraphHom.comp f g) e he p h2, mcons_nid f (g.toE e) h1 _ h2]
        exact cons_heq _ _ _ _ rfl ih


theorem cons_inj_heq {D : RGraph} {x y z x' y' z' : D.V} (e : D.E x y) (he : ¬ IsIdEdge e)
    (p : IdFreePath D y z) (e' : D.E x' y') (he' : ¬ IsIdEdge e') (p' : IdFreePath D y' z')
    (hx : x = x') (hz : z = z') (h : HEq (IdFreePath.cons e he p) (IdFreePath.cons e' he' p')) :
    y = y' ∧ HEq e e' ∧ HEq p p' := by
  subst hx; subst hz
  have h' := eq_of_heq h
  injection h' with h0 h1 h2 h3 h4
  exact ⟨by assumption, by assumption, by assumption⟩

def PB {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraph where
  V := {bc : B.V × C.V // f.toV bc.1 = g.toV bc.2}
  E a a' := {ee : B.E a.1.1 a'.1.1 × C.E a.1.2 a'.1.2 // HEq (f.toE ee.1) (g.toE ee.2)}
  idEdge a := ⟨(B.idEdge a.1.1, C.idEdge a.1.2), by
    simp only
    rw [f.map_id, g.map_id]
    exact heq_idEdge D a.2⟩

def pr1 {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraphHom (PB f g) B where
  toV a := a.1.1
  toE e := e.1.1
  map_id _ := rfl

def pr2 {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraphHom (PB f g) C where
  toV a := a.1.2
  toE e := e.1.2
  map_id _ := rfl

theorem pb_comm {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) :
    RGraphHom.comp f (pr1 f g) = RGraphHom.comp g (pr2 f g) :=
  hom_ext' _ _ (fun a => a.2) (fun _ _ e => e.2)

theorem merge {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) :
    ∀ {b1 b2 : B.V} (β : IdFreePath B b1 b2) {c1 c2 : C.V} (γ : IdFreePath C c1 c2)
      (h1 : f.toV b1 = g.toV c1) (h2 : f.toV b2 = g.toV c2),
      HEq (freeCatMapPath f β) (freeCatMapPath g γ) →
      ∃ α : IdFreePath (PB f g) ⟨(b1, c1), h1⟩ ⟨(b2, c2), h2⟩,
        HEq (freeCatMapPath (pr1 f g) α) β ∧ HEq (freeCatMapPath (pr2 f g) α) γ ∧
        plen α ≤ plen β + plen γ := by
  intro b1 b2 β
  induction β with
  | nil b =>
    intro c1 c2 γ
    induction γ with
    | nil c =>
      intro h1 h2 _
      exact ⟨IdFreePath.nil _, HEq.rfl, HEq.rfl, le_refl _⟩
    | @cons c1 c1' c2 c0 hc γ' ih =>
      intro h1 h2 hMM
      by_cases hg : IsIdEdge (g.toE c0)
      · have h1' : f.toV b = g.toV c1' := h1.trans hg.1
        obtain ⟨α', hα1, hα2, hαl⟩ := ih h1' h2 (hMM.trans (mcons_id g c0 hc γ' hg))
        have hpe : HEq (f.toE (B.idEdge b)) (g.toE c0) := by
          rw [f.map_id]
          exact (heq_idEdge D h1).trans (isId_heq _ hg).symm
        let pe : (PB f g).E ⟨(b, c1), h1⟩ ⟨(b, c1'), h1'⟩ := ⟨(B.idEdge b, c0), hpe⟩
        have hpn : ¬ IsIdEdge pe := fun hid => hc (isId_map (pr2 f g) pe hid)
        refine ⟨IdFreePath.cons pe hpn α', ?_, ?_, ?_⟩
        · have hid1 : IsIdEdge ((pr1 f g).toE pe) := ⟨rfl, rfl⟩
          exact (mcons_id (pr1 f g) pe hpn α' hid1).trans hα1
        · have hid2 : ¬ IsIdEdge ((pr2 f g).toE pe) := hc
          rw [mcons_nid (pr2 f g) pe hpn α' hid2]
          exact cons_heq _ _ _ _ rfl hα2
        · simp only [plen] at hαl ⊢
          omega
      · exfalso
        rw [mcons_nid g c0 hc γ' hg] at hMM
        have := len_heq _ _ h1 h2 hMM
        simp [plen, freeCatMapPath] at this
  | @cons b1 b1' b2 b0 hb β' ihβ =>
    intro c1 c2 γ h1 h2 hMM
    by_cases hf : IsIdEdge (f.toE b0)
    · have h1' : f.toV b1' = g.toV c1 := hf.1.symm.trans h1
      obtain ⟨α', hα1, hα2, hαl⟩ := ihβ γ h1' h2 ((mcons_id f b0 hb β' hf).symm.trans hMM)
      have hpe : HEq (f.toE b0) (g.toE (C.idEdge c1)) := by
        rw [g.map_id]
        exact (isId_heq _ hf).trans (heq_idEdge D h1)
      let pe : (PB f g).E ⟨(b1, c1), h1⟩ ⟨(b1', c1), h1'⟩ := ⟨(b0, C.idEdge c1), hpe⟩
      have hpn : ¬ IsIdEdge pe := fun hid => hb (isId_map (pr1 f g) pe hid)
      refine ⟨IdFreePath.cons pe hpn α', ?_, ?_, ?_⟩
      · have hid1 : ¬ IsIdEdge ((pr1 f g).toE pe) := hb
        rw [mcons_nid (pr1 f g) pe hpn α' hid1]
        exact cons_heq _ _ _ _ rfl hα1
      · have hid2 : IsIdEdge ((pr2 f g).toE pe) := ⟨rfl, rfl⟩
        exact (mcons_id (pr2 f g) pe hpn α' hid2).trans hα2
      · simp only [plen] at hαl ⊢
        omega
    · rw [mcons_nid f b0 hb β' hf] at hMM
      revert h1 h2 hMM
      induction γ with
      | nil c =>
        intro h1 h2 hMM
        exfalso
        have := len_heq _ _ h1 h2 hMM
        simp [plen, freeCatMapPath] at this
      | @cons c1 c1' c2 c0 hc γ' ihγ =>
        intro h1 h2 hMM
        by_cases hg : IsIdEdge (g.toE c0)
        · have h1' : f.toV b1 = g.toV c1' := h1.trans hg.1
          obtain ⟨α', hα1, hα2, hαl⟩ := ihγ h1' h2 (hMM.trans (mcons_id g c0 hc γ' hg))
          have hpe : HEq (f.toE (B.idEdge b1)) (g.toE c0) := by
            rw [f.map_id]
            exact (heq_idEdge D h1).trans (isId_heq _ hg).symm
          let pe : (PB f g).E ⟨(b1, c1), h1⟩ ⟨(b1, c1'), h1'⟩ := ⟨(B.idEdge b1, c0), hpe⟩
          have hpn : ¬ IsIdEdge pe := fun hid => hc (isId_map (pr2 f g) pe hid)
          refine ⟨IdFreePath.cons pe hpn α', ?_, ?_, ?_⟩
          · have hid1 : IsIdEdge ((pr1 f g).toE pe) := ⟨rfl, rfl⟩
            exact (mcons_id (pr1 f g) pe hpn α' hid1).trans hα1
          · have hid2 : ¬ IsIdEdge ((pr2 f g).toE pe) := hc
            rw [mcons_nid (pr2 f g) pe hpn α' hid2]
            exact cons_heq _ _ _ _ rfl hα2
          · simp only [plen] at hαl ⊢
            omega
        · rw [mcons_nid g c0 hc γ' hg] at hMM
          obtain ⟨hmid, hee, htail⟩ := cons_inj_heq _ _ _ _ _ _ h1 h2 hMM
          obtain ⟨α', hα1, hα2, hαl⟩ := ihβ γ' hmid h2 htail
          let pe : (PB f g).E ⟨(b1, c1), h1⟩ ⟨(b1', c1'), hmid⟩ := ⟨(b0, c0), hee⟩
          have hpn : ¬ IsIdEdge pe := fun hid => hb (isId_map (pr1 f g) pe hid)
          refine ⟨IdFreePath.cons pe hpn α', ?_, ?_, ?_⟩
          · have hid1 : ¬ IsIdEdge ((pr1 f g).toE pe) := hb
            rw [mcons_nid (pr1 f g) pe hpn α' hid1]
            exact cons_heq _ _ _ _ rfl hα1
          · have hid2 : ¬ IsIdEdge ((pr2 f g).toE pe) := hc
            rw [mcons_nid (pr2 f g) pe hpn α' hid2]
            exact cons_heq _ _ _ _ rfl hα2
          · simp only [plen] at hαl ⊢
            omega

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_161692.main := by
  intro A B C D p q f g hw
  obtain ⟨hpq, hfac⟩ := hw
  have hpqV : ∀ x, f.toV (p.toV x) = g.toV (q.toV x) :=
    fun x => congrFun (congrArg RGraphHom.toV hpq) x
  constructor
  · apply hom_ext'
    · intro x; exact hpqV x
    · intro x y e
      have h1 := map_comp f p e
      have h2 := map_comp g q e
      have h3 : HEq (freeCatMapPath (RGraphHom.comp f p) e)
          (freeCatMapPath (RGraphHom.comp g q) e) := map_eq_heq hpq e
      exact h1.symm.trans (h3.trans h2)
  · intro X u v huv
    have hV : ∀ x, f.toV (u.toV x) = g.toV (v.toV x) :=
      fun x => congrFun (congrArg RGraphHom.toV huv) x
    have hE : ∀ (x y : X.V) (e : X.E x y),
        HEq (freeCatMapPath f (u.toE e)) (freeCatMapPath g (v.toE e)) :=
      fun x y e => congr_arg_heq (fun F : RGraphHom X (freeCat D) => F.toE e) huv
    obtain ⟨s, hs1, hs2⟩ := hfac (PB f g) (pr1 f g) (pr2 f g) (pb_comm f g)
    let hh : RGraphHom X (freeCat A) :=
      { toV := fun x => s.toV ⟨(u.toV x, v.toV x), hV x⟩
        toE := fun {x y} e => freeCatMapPath s
          (Classical.choose (merge f g (u.toE e) (v.toE e) (hV x) (hV y) (hE x y e)))
        map_id := by
          intro x
          have hα := Classical.choose_spec
            (merge f g (u.toE (X.idEdge x)) (v.toE (X.idEdge x)) (hV x) (hV x)
              (hE x x (X.idEdge x)))
          have e1 : plen (u.toE (X.idEdge x)) = 0 := by rw [u.map_id]; rfl
          have e2 : plen (v.toE (X.idEdge x)) = 0 := by rw [v.map_id]; rfl
          have hl := hα.2.2
          have hz : plen (Classical.choose (merge f g (u.toE (X.idEdge x)) (v.toE (X.idEdge x))
              (hV x) (hV x) (hE x x (X.idEdge x)))) = 0 := by omega
          have h0 := eq_of_heq (len_zero' _ hz)
          show freeCatMapPath s (Classical.choose _) = IdFreePath.nil _
          rw [h0]
          rfl }
    refine ⟨hh, ?_, ?_⟩
    · apply hom_ext'
      · intro x
        exact congrFun (congrArg RGraphHom.toV hs1) _
      · intro x y e
        have hα := Classical.choose_spec
          (merge f g (u.toE e) (v.toE e) (hV x) (hV y) (hE x y e))
        exact (map_comp p s _).symm.trans ((map_eq_heq hs1 _).trans hα.1)
    · apply hom_ext'
      · intro x
        exact congrFun (congrArg RGraphHom.toV hs2) _
      · intro x y e
        have hα := Classical.choose_spec
          (merge f g (u.toE e) (v.toE e) (hV x) (hV y) (hE x y e))
        exact (map_comp q s _).symm.trans ((map_eq_heq hs2 _).trans hα.2.1)
