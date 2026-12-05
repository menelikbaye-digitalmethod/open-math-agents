import OMAStatements.S_mo_423525

namespace OMA.S_mo_423525

open Set Topology

abbrev RO := TopologicalSpace.Opens ℝ
abbrev Box (n : ℕ) := Fin n → RO
abbrev Code (R : Type*) := ∀ n, Box n → (Fin n → R) → Prop

variable {R : Type*}

def Covered (w : Code R) (p : R → ℝ) : Prop :=
  ∃ n U a, w n U a ∧ ∀ i, p (a i) ∈ U i

theorem open_covered (w : Code R) : IsOpen {p | Covered w p} := by
  apply isOpen_iff_forall_mem_open.2
  rintro p ⟨n, U, a, hw, hp⟩
  refine ⟨⋂ i, (fun q : R → ℝ => q (a i)) ⁻¹' (U i : Set ℝ), ?_, ?_, ?_⟩
  · exact fun q hq => ⟨n, U, a, hw, mem_iInter.mp hq⟩
  · exact isOpen_iInter_of_finite fun i => (U i).isOpen.preimage (continuous_apply _)
  · exact mem_iInter.mpr hp

theorem code_for_open (s : Set (R → ℝ)) (hs : IsOpen s) :
    ∃ w : Code R, ∀ p, Covered w p ↔ p ∈ s := by
  classical
  refine ⟨fun _ U a => ∀ q : R → ℝ, (∀ i, q (a i) ∈ U i) → q ∈ s, ?_⟩
  intro p
  constructor
  · rintro ⟨n, U, a, h, hmem⟩
    exact h p hmem
  · intro hp
    obtain ⟨I, u, hi, hsub⟩ := isOpen_pi_iff.mp hs p hp
    let e := I.equivFin.symm
    refine ⟨I.card, fun j => ⟨u (e j), (hi _ (e j).property).1⟩,
      fun j => (e j).val, ?_, fun j => (hi _ (e j).property).2⟩
    intro q hq
    apply hsub
    intro i hI
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hI⟩
    have hmem : q (e j).val ∈ u (e j).val := hq j
    simpa only [hj] using hmem

def Matches (c : RO → Code R) (p : R → ℝ) (r : ℝ) : Prop :=
  ∀ U : RO, Covered (c U) p ↔ r ∈ U

def HomPoint [Ring R] (p : R → ℝ) : Prop :=
  p 0 = 0 ∧ p 1 = 1 ∧ (∀ a b, p (a+b) = p a + p b) ∧
    ∀ a b, p (a*b) = p a * p b

def Good [Ring R] (w : Code R) : Prop :=
  (∀ p, ¬ Covered w p → HomPoint p) ∧
  (∀ a b : R, (∀ p, ¬ Covered w p → p a = p b) → a = b) ∧
  (∀ c : RO → Code R, (∀ p, ¬ Covered w p → ∃ r, Matches c p r) →
    ∃ a : R, ∀ p, ¬ Covered w p → Matches c p (p a))

theorem continuous_of_matches {S : Set (R → ℝ)} (c : RO → Code R) (f : S → ℝ)
    (h : ∀ p : S, Matches c p.val (f p)) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  let V : RO := ⟨U, hU⟩
  have heq : f ⁻¹' U = Subtype.val ⁻¹' {p | Covered (c V) p} :=
    Set.ext fun p => (h p V).symm
  rw [heq]
  exact (open_covered _).preimage continuous_subtype_val

theorem matches_of_continuous {S : Set (R → ℝ)} (f : ContinuousMap S ℝ) :
    ∃ c : RO → Code R, ∀ (p : S) (U : RO), Covered (c U) p.val ↔ f p ∈ U := by
  classical
  have hop (U : RO) := U.isOpen.preimage f.continuous
  have hambient (U : RO) := isOpen_induced_iff.mp (hop U)
  choose t ht he using hambient
  choose c hc using fun U => code_for_open (t U) (ht U)
  refine ⟨c, fun p U => (hc U p.val).trans ?_⟩
  exact Set.ext_iff.mp (he U) p

theorem matches_unique {c : RO → Code R} {p : R → ℝ} {r s : ℝ}
    (hr : Matches c p r) (hs : Matches c p s) : r = s := by
  by_contra h
  let U : RO := ⟨{s}ᶜ, isOpen_compl_singleton⟩
  have hmem : r ∈ U := h
  exact ((hs U).mp ((hr U).mpr hmem) : s ≠ s) rfl

theorem spatial_of_good [Ring R] (w : Code R) (hw : Good w) : Spatial R := by
  classical
  let S := {p : R → ℝ | ¬ Covered w p}
  let coord (a : R) : ContinuousMap S ℝ :=
    ⟨fun p => p.val a, (continuous_apply a).comp continuous_subtype_val⟩
  let E : R →+* ContinuousMap S ℝ :=
    { toFun := coord
      map_zero' := ContinuousMap.ext fun p => (hw.1 p.val p.property).1
      map_one' := ContinuousMap.ext fun p => (hw.1 p.val p.property).2.1
      map_add' := fun a b => ContinuousMap.ext fun p => (hw.1 p.val p.property).2.2.1 a b
      map_mul' := fun a b => ContinuousMap.ext fun p => (hw.1 p.val p.property).2.2.2 a b }
  refine ⟨S, inferInstance, ⟨RingEquiv.ofBijective E ⟨?_, ?_⟩⟩⟩
  · intro a b h
    exact hw.2.1 a b fun p hp => DFunLike.congr_fun h (⟨p, hp⟩ : S)
  · intro f
    obtain ⟨c, hc⟩ := matches_of_continuous f
    obtain ⟨a, ha⟩ := hw.2.2 c fun p hp => ⟨f ⟨p, hp⟩, hc ⟨p, hp⟩⟩
    exact ⟨a, ContinuousMap.ext fun p => matches_unique (ha p.val p.property) (hc p)⟩

/-- On the closure of the evaluation image, continuous real-valued functions
are coordinates: pull them back to X and then use density. -/
theorem good_of_representation [Ring R] {X : Type*} [TopologicalSpace X]
    (e : R ≃+* ContinuousMap X ℝ) : ∃ w : Code R, Good w := by
  classical
  let d (x : X) (a : R) : ℝ := e a x
  have hd : Continuous d := continuous_pi fun a => (e a).continuous
  let S := closure (range d)
  obtain ⟨w, hw⟩ := code_for_open Sᶜ isClosed_closure.isOpen_compl
  have hS (p : R → ℝ) : ¬ Covered w p ↔ p ∈ S := by
    simp only [hw, mem_compl_iff, not_not]
  have hx (x : X) : d x ∈ S := subset_closure (mem_range_self x)
  let j (x : X) : S := ⟨d x, hx x⟩
  have hj : Continuous j := hd.subtype_mk _
  have hdense : DenseRange j := by
    intro p
    rw [closure_subtype]
    change p.val ∈ closure (Subtype.val '' range j)
    rw [← range_comp, show Subtype.val ∘ j = d from rfl]
    exact p.property
  have extS {f g : S → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ x, f (j x) = g (j x)) : f = g :=
    hdense.equalizer hf hg (funext h)
  let ev (a : R) (p : S) := p.val a
  have hev (a : R) : Continuous (ev a) := (continuous_apply a).comp continuous_subtype_val
  refine ⟨w, ?_, ?_, ?_⟩
  · intro p hp
    let y : S := ⟨p, (hS p).mp hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrFun (extS (hev 0) (g := fun _ => 0) continuous_const
        (fun x => by change e 0 x = 0; simp)) y
    · exact congrFun (extS (hev 1) (g := fun _ => 1) continuous_const
        (fun x => by change e 1 x = 1; simp)) y
    · intro a b
      exact congrFun (extS (hev (a + b)) ((hev a).add (hev b))
        (fun x => by change e (a + b) x = e a x + e b x; simp)) y
    · intro a b
      exact congrFun (extS (hev (a * b)) ((hev a).mul (hev b))
        (fun x => by change e (a * b) x = e a x * e b x; simp)) y
  · intro a b hab
    exact e.injective (ContinuousMap.ext fun x => hab (d x) ((hS _).mpr (hx x)))
  · intro c h
    choose f hf using fun y : S => h y.val ((hS _).mpr y.property)
    have hcont := continuous_of_matches c f hf
    let g : ContinuousMap X ℝ := ⟨f ∘ j, hcont.comp hj⟩
    obtain ⟨a, ha⟩ := e.surjective g
    have hfg : ev a = f := extS (hev a) hcont fun x => DFunLike.congr_fun ha x
    refine ⟨a, fun p hp => ?_⟩
    let y : S := ⟨p, (hS p).mp hp⟩
    change Matches c p (ev a y)
    rw [congrFun hfg y]
    exact hf y

/- Compilation of the open-set description into formulas. Real numbers and
real open sets occur only as indices of Boolean combinations or quantifier
blocks. The only relations quantified on the model have finite arity. -/

abbrev Assignment (P : ℕ → Type) (R : Type*) := ∀ n, P n → (Fin n → R) → Prop
abbrev OpenNames (P : ℕ → Type) := ∀ n, Box n → P n
abbrev PointNames (P : ℕ → Type) := ℝ → P 1

variable {V : Type} {P : ℕ → Type} [Ring R]

def interpCode (ρ : Assignment P R) (w : OpenNames P) : Code R :=
  fun n U => ρ n (w n U)

def Reads (ρ : Assignment P R) (z : PointNames P) (p : R → ℝ) : Prop :=
  ∀ a r, ρ 1 (z r) (fun _ => a) ↔ p a = r

def atValue (z : PointNames P) (a : Term V) (r : ℝ) : Formula V P :=
  .rel (z r) fun _ => a

theorem atValue_spec {ρ : Assignment P R} {z : PointNames P} {p : R → ℝ}
    (h : Reads ρ z p) (x : V → R) (a : Term V) (r : ℝ) :
    (atValue z a r).Realize x ρ ↔ p (a.eval x) = r := h _ _

def literal (b : Prop) : Formula V P :=
  .anyOf fun _ : PLift b => .allOf fun i : Empty => i.elim

theorem literal_spec (b : Prop) (x : V → R) (ρ : Assignment P R) :
    (literal b).Realize x ρ ↔ b := by
  simp [literal, Formula.Realize]

def pointOK (z : PointNames P) : Formula V P :=
  .allV Unit (.anyOf fun r : ℝ => .allOf fun s : ℝ =>
    .iff' (atValue z (.var (.inl ())) s) (literal (r = s)))

theorem pointOK_spec (z : PointNames P) (x : V → R) (ρ : Assignment P R) :
    (pointOK z).Realize x ρ ↔ ∃ p, Reads ρ z p := by
  classical
  change (∀ a : Unit → R, ∃ r : ℝ, ∀ s : ℝ,
    (ρ 1 (z s) (fun _ => a ()) ↔ (literal (r = s)).Realize (Sum.elim a x) ρ)) ↔ _
  simp only [literal_spec]
  constructor
  · intro h
    choose f hf using fun a : R => h (fun _ => a)
    exact ⟨f, hf⟩
  · rintro ⟨p, h⟩ a
    exact ⟨p (a ()), h _⟩

def inside (w : OpenNames P) (z : PointNames P) : Formula V P :=
  .anyOf fun n : ℕ => .anyOf fun U : Box n => .exV (Fin n)
    (.conj (.rel (w n U) fun i => .var (.inl i))
      (.allOf fun i : Fin n => .anyOf fun r : (U i : Set ℝ) =>
        atValue z (.var (.inl i)) r.val))

theorem inside_spec {p : R → ℝ} (w : OpenNames P) {z : PointNames P} (x : V → R)
    {ρ : Assignment P R} (h : Reads ρ z p) :
    (inside w z).Realize x ρ ↔ Covered (interpCode ρ w) p := by
  change (∃ (n : ℕ) (U : Box n) (a : Fin n → R), ρ n (w n U) a ∧
    ∀ i, ∃ r : (U i : Set ℝ), ρ 1 (z r.val) (fun _ => a i)) ↔ _
  unfold Reads at h
  simp [h, Covered, interpCode]

abbrev WithPoint (P : ℕ → Type) := fun n => ℝ ⊕ P n

def onSpace (w : OpenNames P) (body : Formula V (WithPoint P)) : Formula V P :=
  .allR (fun _ => ℝ) <| .imp (pointOK Sum.inl) <| .imp
    (.neg (inside (fun n U => Sum.inr (w n U)) Sum.inl)) body

def extendR {I : ℕ → Type} (q : Assignment I R) (ρ : Assignment P R) :
    Assignment (fun n => I n ⊕ P n) R := fun n => Sum.elim (q n) (ρ n)

theorem onSpace_spec (w : OpenNames P) (body : Formula V (WithPoint P))
    (x : V → R) (ρ : Assignment P R) (A : (R → ℝ) → Prop)
    (hb : ∀ (q : Assignment (fun _ => ℝ) R) (p : R → ℝ),
      Reads (extendR q ρ) Sum.inl p → (body.Realize x (extendR q ρ) ↔ A p)) :
    (onSpace w body).Realize x ρ ↔ ∀ p, ¬ Covered (interpCode ρ w) p → A p := by
  change (∀ q : Assignment (fun _ => ℝ) R,
    (pointOK Sum.inl).Realize x (extendR q ρ) →
    ¬ (inside (fun n U => Sum.inr (w n U)) Sum.inl).Realize x (extendR q ρ) →
    body.Realize x (extendR q ρ)) ↔ _
  constructor
  · intro h p hp
    let q : Assignment (fun _ => ℝ) R := fun n r a =>
      ∀ i : Fin n, p (a i) = r
    have hr : Reads (extendR q ρ) Sum.inl p := by
      intro a r
      change (∀ _ : Fin 1, p a = r) ↔ p a = r
      simp
    apply (hb q p hr).mp
    apply h q ((pointOK_spec _ _ _).mpr ⟨p, hr⟩)
    exact fun hi => hp ((inside_spec _ _ hr).mp hi)
  · intro h q hok hn
    obtain ⟨p, hr⟩ := (pointOK_spec _ _ _).mp hok
    apply (hb q p hr).mpr
    exact h p fun hi => hn ((inside_spec _ _ hr).mpr hi)

def matchF (c : RO → OpenNames P) (z : PointNames P) (r : ℝ) : Formula V P :=
  .allOf fun U : RO => .iff' (inside (c U) z) (literal (r ∈ U))

theorem matchF_spec (c : RO → OpenNames P) {z : PointNames P} {p : R → ℝ} (r : ℝ)
    (x : V → R) {ρ : Assignment P R} (h : Reads ρ z p) :
    (matchF c z r).Realize x ρ ↔ Matches (fun U => interpCode ρ (c U)) p r := by
  change (∀ U : RO, (inside (c U) z).Realize x ρ ↔ (literal (r ∈ U)).Realize x ρ) ↔ _
  simp only [inside_spec _ _ h, literal_spec, Matches]

def equalValues (z : PointNames P) (a b : Term V) : Formula V P :=
  .anyOf fun r : ℝ => .conj (atValue z a r) (atValue z b r)

theorem equalValues_spec {z : PointNames P} {p : R → ℝ} (a b : Term V) (x : V → R)
    {ρ : Assignment P R} (h : Reads ρ z p) :
    (equalValues z a b).Realize x ρ ↔ p (a.eval x) = p (b.eval x) := by
  change (∃ r, (atValue z a r).Realize x ρ ∧ (atValue z b r).Realize x ρ) ↔ _
  simp [atValue_spec h, eq_comm]

omit [Ring R] in
theorem allPairs {A : R → R → Prop} :
    (∀ q : Bool → R, A (q false) (q true)) ↔ ∀ a b, A a b := by
  exact ⟨fun h a b => h (Bool.rec a b), fun h q => h _ _⟩

def binaryF (z : PointNames P)
    (t : Term (Bool ⊕ V) → Term (Bool ⊕ V) → Term (Bool ⊕ V)) (op : ℝ → ℝ → ℝ) :
    Formula V P :=
  let a : Term (Bool ⊕ V) := .var (.inl false)
  let b : Term (Bool ⊕ V) := .var (.inl true)
  .allV Bool (.allOf fun r : ℝ => .allOf fun s : ℝ =>
    .imp (atValue z a r) (.imp (atValue z b s) (atValue z (t a b) (op r s))))

def homF (z : PointNames P) : Formula V P :=
  .conj (atValue z .zero 0) <| .conj (atValue z .one 1) <| .conj
    (binaryF z Term.add (· + ·)) (binaryF z Term.mul (· * ·))

theorem binaryF_spec {z : PointNames P} {p : R → ℝ} (x : V → R) {ρ : Assignment P R}
    (h : Reads ρ z p) (t : Term (Bool ⊕ V) → Term (Bool ⊕ V) → Term (Bool ⊕ V))
    (op : ℝ → ℝ → ℝ) (opR : R → R → R)
    (ht : ∀ y a b, (t a b).eval y = opR (a.eval y) (b.eval y)) :
    (binaryF z t op).Realize x ρ ↔ ∀ a b, p (opR a b) = op (p a) (p b) := by
  change (∀ (q : Bool → R) (r s : ℝ),
    (atValue z (.var (.inl false)) r).Realize (Sum.elim q x) ρ →
    (atValue z (.var (.inl true)) s).Realize (Sum.elim q x) ρ →
    (atValue z (t (.var (.inl false)) (.var (.inl true))) (op r s)).Realize (Sum.elim q x) ρ) ↔ _
  simp only [atValue_spec h, ht, Term.eval, Sum.elim_inl]
  simpa using (allPairs (A := fun a b => p (opR a b) = op (p a) (p b)))

theorem homF_spec {z : PointNames P} {p : R → ℝ} (x : V → R) {ρ : Assignment P R}
    (h : Reads ρ z p) : (homF z).Realize x ρ ↔ HomPoint p := by
  change ((atValue z .zero 0).Realize x ρ ∧ (atValue z .one 1).Realize x ρ ∧
    (binaryF z Term.add (· + ·)).Realize x ρ ∧ (binaryF z Term.mul (· * ·)).Realize x ρ) ↔ _
  rw [binaryF_spec x h _ _ (· + ·) (fun _ _ _ => rfl),
      binaryF_spec x h _ _ (· * ·) (fun _ _ _ => rfl),
      atValue_spec h, atValue_spec h]
  rfl

def injectiveF (w : OpenNames P) : Formula V P :=
  let a : Term (Bool ⊕ V) := .var (.inl false)
  let b : Term (Bool ⊕ V) := .var (.inl true)
  .allV Bool (.imp (onSpace w (equalValues Sum.inl a b)) (.equal a b))

theorem injectiveF_spec (w : OpenNames P) (x : V → R) (ρ : Assignment P R) :
    (injectiveF w).Realize x ρ ↔
    ∀ a b : R, (∀ p, ¬ Covered (interpCode ρ w) p → p a = p b) → a = b := by
  rw [← allPairs]
  apply forall_congr'
  intro q
  change ((onSpace w (equalValues Sum.inl (.var (.inl false)) (.var (.inl true)))).Realize
      (Sum.elim q x) ρ → q false = q true) ↔ _
  rw [onSpace_spec _ _ _ _ (fun p => p (q false) = p (q true))
    (fun _ _ h => equalValues_spec _ _ _ h)]

abbrev WithFamily (P : ℕ → Type) := fun n => (RO × Box n) ⊕ P n

def oldOpen (w : OpenNames P) : OpenNames (WithFamily P) :=
  fun n U => .inr (w n U)

def newFamily (U : RO) : OpenNames (WithPoint (WithFamily P)) :=
  fun _ B => .inr (.inl (U, B))

def totalF (w : OpenNames P) : Formula V (WithFamily P) :=
  onSpace (oldOpen w) (.anyOf fun r : ℝ => matchF newFamily Sum.inl r)

def coordinateF (w : OpenNames P) : Formula V (WithFamily P) :=
  .exV Unit <| onSpace (oldOpen w) <| .allOf fun r : ℝ =>
    .imp (atValue Sum.inl (.var (.inl ())) r) (matchF newFamily Sum.inl r)

def curriedCode (k : Assignment (fun n => RO × Box n) R) (U : RO) : Code R :=
  fun n B => k n (U, B)

theorem totalF_spec (w : OpenNames P) (x : V → R) (ρ : Assignment P R)
    (k : Assignment (fun n => RO × Box n) R) :
    (totalF w).Realize x (extendR k ρ) ↔ ∀ p, ¬ Covered (interpCode ρ w) p →
      ∃ r, Matches (curriedCode k) p r := by
  apply onSpace_spec
  intro q p h
  apply exists_congr
  intro r
  exact matchF_spec _ r x h

theorem coordinateF_spec (w : OpenNames P) (x : V → R) (ρ : Assignment P R)
    (k : Assignment (fun n => RO × Box n) R) :
    (coordinateF w).Realize x (extendR k ρ) ↔
      ∃ a : R, ∀ p, ¬ Covered (interpCode ρ w) p → Matches (curriedCode k) p (p a) := by
  let F : Formula (Unit ⊕ V) (WithPoint (WithFamily P)) := .allOf fun r : ℝ =>
    .imp (atValue Sum.inl (.var (.inl ())) r) (matchF newFamily Sum.inl r)
  have hh (a : Unit → R) : (onSpace (oldOpen w) F).Realize (Sum.elim a x) (extendR k ρ) ↔
      ∀ p, ¬ Covered (interpCode ρ w) p → Matches (curriedCode k) p (p (a ())) := by
    apply onSpace_spec
    intro q p h
    change (∀ r, (atValue Sum.inl (.var (.inl ())) r).Realize (Sum.elim a x) (extendR q (extendR k ρ)) →
      (matchF newFamily Sum.inl r).Realize (Sum.elim a x) (extendR q (extendR k ρ))) ↔ _
    simp only [atValue_spec h, matchF_spec _ _ _ h, Term.eval, Sum.elim_inl]
    exact ⟨fun hr => hr _ rfl, fun hr _ he => he ▸ hr⟩
  change (∃ a : Unit → R, (onSpace (oldOpen w) F).Realize (Sum.elim a x) _) ↔ _
  simp only [hh]
  exact ⟨fun ⟨a, h⟩ => ⟨a (), h⟩, fun ⟨a, h⟩ => ⟨fun _ => a, h⟩⟩

def surjectiveF (w : OpenNames P) : Formula V P :=
  .allR (fun n => RO × Box n) (.imp (totalF w) (coordinateF w))

theorem surjectiveF_spec (w : OpenNames P) (x : V → R) (ρ : Assignment P R) :
    (surjectiveF w).Realize x ρ ↔
    ∀ c : RO → Code R, (∀ p, ¬ Covered (interpCode ρ w) p → ∃ r, Matches c p r) →
      ∃ a : R, ∀ p, ¬ Covered (interpCode ρ w) p → Matches c p (p a) := by
  change (∀ k, (totalF w).Realize x (extendR k ρ) →
    (coordinateF w).Realize x (extendR k ρ)) ↔ _
  simp only [totalF_spec, coordinateF_spec]
  exact ⟨fun h c => h (fun n v => c v.1 n v.2), fun h k => h (curriedCode k)⟩

def goodF (w : OpenNames P) : Formula V P :=
  .conj (onSpace w (homF Sum.inl)) (.conj (injectiveF w) (surjectiveF w))

theorem goodF_spec (w : OpenNames P) (x : V → R) (ρ : Assignment P R) :
    (goodF w).Realize x ρ ↔ Good (interpCode ρ w) := by
  change ((onSpace w (homF Sum.inl)).Realize x ρ ∧
    (injectiveF w).Realize x ρ ∧ (surjectiveF w).Realize x ρ) ↔ _
  rw [onSpace_spec _ _ _ _ HomPoint (fun _ _ h => homF_spec x h),
    injectiveF_spec, surjectiveF_spec]
  rfl

def spatialSentence : Sentence := .exR Box (goodF fun _ U => .inl U)

theorem spatialSentence_spec (R : Type*) [Ring R] :
    spatialSentence.Holds R ↔ Spatial R := by
  change (∃ w : Code R, (goodF (fun _ U => Sum.inl U)).Realize
    (Empty.elim : Empty → R) (extendR w (fun _ => Empty.elim))) ↔ _
  simp only [goodF_spec]
  constructor
  · rintro ⟨w, hw⟩
    exact spatial_of_good w hw
  · rintro ⟨X, t, ⟨e⟩⟩
    exact good_of_representation e

end OMA.S_mo_423525

theorem OMA.solution : type_of% @OMA.S_mo_423525.main :=
  ⟨OMA.S_mo_423525.spatialSentence, OMA.S_mo_423525.spatialSentence_spec⟩
