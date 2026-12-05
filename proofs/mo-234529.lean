import OMAStatements.S_mo_234529

/- Joel David Hamkins suggested testing ultrapowers, and YCor suggested an
unbounded-width obstruction, in comments on 2016-03-26. Only the adaptation
using a quotient of order three, the edge construction, and its Lean
formalization are this submission's own. -/

open OMA.S_mo_234529 FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter Function
open scoped BigOperators
noncomputable section

namespace EdgeGroup

abbrev F := ZMod 3
abbrev Q := Multiplicative F
abbrev Edge := {p : ℕ × ℕ // p.1 ≠ p.2}
abbrev Mask := ℕ → Fˣ
abbrev Rot := Edge →₀ F

def sgn (b : Mask) (e : Edge) : Fˣ := b e.1.1 / b e.1.2

def scale (b : Mask) (m : Rot) : Rot :=
  Finsupp.onFinset m.support (fun e => (sgn b e : F)*m e) (fun e he => by
    rw [Finsupp.mem_support_iff]; exact right_ne_zero_of_mul he)

theorem scale_app (b : Mask) (m : Rot) (e) : scale b m e = (sgn b e : F)*m e := rfl

theorem scale_mul (b c : Mask) (m : Rot) : scale (b*c) m = scale b (scale c m) := by
  ext e
  have hs : sgn (b*c) e = sgn b e * sgn c e := by simp [sgn,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  simp only [scale_app,hs,Units.val_mul,mul_assoc]

theorem scale_one (m : Rot) : scale 1 m = m := by ext e; simp [scale_app,sgn]

def scaleEquiv (b : Mask) : Rot ≃+ Rot where
  toFun := scale b
  invFun := scale b⁻¹
  left_inv m := by rw [←scale_mul,inv_mul_cancel,scale_one]
  right_inv m := by rw [←scale_mul,mul_inv_cancel,scale_one]
  map_add' m n := by ext; simp [scale_app,mul_add]

def action : Mask →* MulAut (Multiplicative Rot) where
  toFun b := (scaleEquiv b).toMultiplicative
  map_one' := by ext m : 1; exact scale_one _
  map_mul' b c := by ext m : 1; exact scale_mul b c _

abbrev G := SemidirectProduct (Multiplicative Rot) Mask action

def coord (g : G) (e : Edge) : F := g.left.toAdd e

theorem cmul (g h : G) (e : Edge) : coord (g*h) e = coord g e + (sgn g.right e : F)*coord h e := rfl

theorem masksq (b : Mask) : b*b = 1 := by
  funext j
  exact (by decide : ∀ c : Fˣ, c*c = 1) (b j)

theorem kill_two (f : G →* Q) (x : G) (hx : x*x = 1) : f x = 1 := by
  have h1 := congrArg f hx
  rw [map_mul,map_one] at h1
  exact (by decide : ∀ z : Q, z*z=1 → z=1) _ h1

theorem kill_right (f : G →* Q) (b : Mask) : f (SemidirectProduct.inr b) = 1 :=
  kill_two f _ (by rw [←map_mul,masksq,map_one])

theorem kill_single (f : G →* Q) (e : Edge) (c : F) :
    f (SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single e c))) = 1 := by
  classical
  let b : Mask := fun j => if j=e.1.1 then -1 else 1
  let x : G := ⟨Multiplicative.ofAdd (Finsupp.single e c), b⟩
  have eqs : sgn b e = -1 := by simp [sgn,b,e.2.symm]
  have hx : x*x=1 := by
    apply SemidirectProduct.ext
    · change Finsupp.single e c + scale b (Finsupp.single e c) = 0
      ext k
      by_cases h : k=e
      · subst k; simp [scale_app,eqs]
      · simp [scale_app,Finsupp.single_eq_of_ne h]
    · exact masksq b
  have eq : SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single e c)) * SemidirectProduct.inr b = x :=
    SemidirectProduct.inl_left_mul_inr_right x
  have h := congrArg f eq
  simpa [map_mul,kill_right,kill_two f x hx] using h

theorem kill (f : G →* Q) (g : G) : f g = 1 := by
  have hl (m : Rot) : f (SemidirectProduct.inl (Multiplicative.ofAdd m)) = 1 := by
    induction m using Finsupp.induction_linear with
    | zero => exact map_one (f.comp SemidirectProduct.inl)
    | single i x => exact kill_single f i x
    | add m n hm hn =>
      change f (SemidirectProduct.inl (Multiplicative.ofAdd m * Multiplicative.ofAdd n)) = 1
      rw [map_mul,map_mul,hm,hn,one_mul]
  rw [←SemidirectProduct.inl_left_mul_inr_right g,map_mul,kill_right,mul_one]
  exact hl g.left.toAdd

structure Index where
  n : ℕ
  edge : Edge
  lt₁ : edge.val.1 < n
  lt₂ : edge.val.2 < n

def homogeneous (b : ℕ → Mask) : Set Index := {x | b x.n x.edge.1.1 = b x.n x.edge.1.2}

theorem fine : ∃ U : Ultrafilter Index, ∀ b : ℕ → Mask, homogeneous b ∈ U := by
  classical
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range homogeneous) (by
    intro T hT
    choose b hb using fun t : T => hT t.property
    let n := Fintype.card (T → Fˣ)+1
    let color (i : Fin n) (t : T) := b t n (i:ℕ)
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simp [n])
    let x : Index := ⟨n,⟨(i,j),fun hij => ne (Fin.ext hij)⟩,i.isLt,j.isLt⟩
    refine ⟨x,?_⟩
    intro s hs
    have he := congrFun eq (⟨s,hs⟩ : T)
    have hset : homogeneous (b ⟨s,hs⟩) = s := hb ⟨s,hs⟩
    rw [←hset]; exact he )
  exact ⟨U,fun b => hU ⟨b,rfl⟩⟩

def clique (n : ℕ) (c : F) : Rot := by
  classical
  let S := ((Finset.range n) ×ˢ (Finset.range n)).subtype (fun p : ℕ × ℕ => p.1 ≠ p.2)
  exact Finsupp.onFinset S (fun e => if e ∈ S then c else 0) (fun e he => by
    by_contra hn; simp [hn] at he)

theorem clique_eval (x : Index) (c : F) : clique x.n c x.edge = c := by
  classical
  simp [clique,Finsupp.onFinset_apply,x.lt₁,x.lt₂]


universe v u

abbrev V (U : Ultrafilter Index) := U.map Index.n
abbrev Base := ULift.{v} G
abbrev Ultra (U : Ultrafilter Index) := Germ (V U).toFilter Base.{v}

theorem hasval (U : Ultrafilter Index) (f : Index → F) : ∃ c, ∀ᶠ x in U, f x = c :=
  Ultrafilter.eventually_exists_iff.mp (.of_forall fun x => ⟨f x,rfl⟩)

def val (U : Ultrafilter Index) (f : Index → F) := Classical.choose (hasval U f)

theorem val_eq (U : Ultrafilter Index) {f : Index → F} {v : F} (h : ∀ᶠ x in U, f x = v) : val U f = v := by
  obtain ⟨x,hx,hv⟩ := ((Classical.choose_spec (hasval U f)).and h).exists
  exact hx.symm.trans hv

def get (s : ℕ → Base) (x : Index) := coord (s x.n).down x.edge

def eval (U : Ultrafilter Index) (z : Ultra.{v} U) : F :=
  z.liftOn (fun s => val U (get s)) (by
    intro s t h
    apply val_eq
    have hst : ∀ᶠ (x : Index) in U, s x.n = t x.n := h
    filter_upwards [hst,Classical.choose_spec (hasval U (get t))] with x hx ex
    simpa only [get,hx,val] using ex)

def onto (U : Ultrafilter Index) (hU : ∀ b, homogeneous b ∈ U) : Ultra.{v} U →* Q where
  toFun z := Multiplicative.ofAdd (eval U z)
  map_one' := by
    change val U (get (fun _ => (1:Base))) = 0
    exact val_eq _ (.of_forall fun _ => rfl)
  map_mul' z w := by
    induction z using Germ.inductionOn with | _ s =>
      induction w using Germ.inductionOn with | _ t =>
        change val U (get (s*t)) = val U (get s)+val U (get t)
        apply val_eq
        filter_upwards [hU (fun n => (s n).down.right),Classical.choose_spec (hasval U (get s)),
          Classical.choose_spec (hasval U (get t))] with x hx hs ht
        change (s x.n).down.right x.edge.val.1 = (s x.n).down.right x.edge.val.2 at hx
        change coord ((s x.n).down * (t x.n).down) x.edge = _
        simp only [cmul,sgn,hx,div_self',Units.val_one,one_mul]
        exact congrArg₂ (·+·) hs ht

theorem surj (U : Ultrafilter Index) (hU : ∀ b, homogeneous b ∈ U) : Surjective (onto.{v} U hU) := by
  intro c
  let s (n : ℕ) : Base.{v} := ⟨⟨Multiplicative.ofAdd (clique n c.toAdd),1⟩⟩
  refine ⟨Germ.ofFun s,?_⟩
  change val U (get s) = c.toAdd
  exact val_eq U (.of_forall fun x => clique_eval x c.toAdd)

theorem los (U : Ultrafilter Index) (φ : groupLanguage.Sentence) :
    @BoundedFormula.Realize groupLanguage (Ultra.{v} U) (interpret _) _ _ φ isEmptyElim Fin.elim0 ↔
    @BoundedFormula.Realize groupLanguage Base.{v} (interpret _) _ _ φ isEmptyElim Fin.elim0 := by
  letI baseS : groupLanguage.Structure Base.{v} := interpret _
  let systems : ∀ _ : ℕ, groupLanguage.Structure Base.{v} := fun _ => baseS
  letI model := @Ultraproduct.«structure» ℕ (fun _ : ℕ => Base.{v}) (V U) groupLanguage systems
  have eq : interpret (Ultra.{v} U) = model := by
    apply Structure.ext
    · funext n f x
      let s (i) : ℕ → Base.{v} := Quotient.out (x i)
      have hx : x = fun i => Germ.ofFun (s i) := by funext i; exact (Quotient.out_eq _).symm
      rw [hx]
      change _ = funMap f (fun i => (s i : (V U).toFilter.Product (fun _ => Base.{v})))
      let ps := @Ultraproduct.setoidPrestructure ℕ (fun _ : ℕ => Base.{v}) (V U) groupLanguage systems
      have hm := @funMap_quotient_mk' groupLanguage _ ((V U).toFilter.productSetoid (fun _ => Base.{v})) ps n f s
      exact Eq.trans (by cases f <;> rfl) hm.symm
    · funext n r; nomatch r
  rw [eq]
  have hh := @Ultraproduct.boundedFormula_realize_cast ℕ (fun _ : ℕ => Base.{v}) (V U) groupLanguage systems (fun _ => inferInstance) Empty 0 φ
    (isEmptyElim : Empty → ℕ → Base.{v}) (Fin.elim0 : Fin 0 → ℕ → Base.{v})
  have e1 : (fun i : Empty => ((isEmptyElim i : ℕ → Base.{v}) : (V U).toFilter.Product (fun _ => Base.{v}))) = isEmptyElim := Subsingleton.elim _ _
  have e2 : (fun i : Fin 0 => ((Fin.elim0 i : ℕ → Base.{v}) : (V U).toFilter.Product (fun _ => Base.{v}))) = Fin.elim0 := Subsingleton.elim _ _
  rw [e1,e2] at hh
  refine hh.trans ?_
  have eb (i : ℕ) : (fun x : Empty => (isEmptyElim x : ℕ → Base.{v}) i) = isEmptyElim := Subsingleton.elim _ _
  have ef (i : ℕ) : (fun x : Fin 0 => (Fin.elim0 x : ℕ → Base.{v}) i) = Fin.elim0 := Subsingleton.elim _ _
  simp only [eb,ef]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h.exists
    exact hi
  · intro h
    exact .of_forall fun i => h

end EdgeGroup
open EdgeGroup

theorem OMA.solution : type_of% @OMA.S_mo_234529.main := by
  intro all
  obtain ⟨U,hU⟩ := fine
  obtain ⟨φ,hφ⟩ := all (ULift Q)
  let F := (MulEquiv.ulift.symm : Q ≃* ULift Q).toMonoidHom.comp (onto U hU)
  have hf : Surjective F := MulEquiv.ulift.symm.surjective.comp (surj U hU)
  have h := (hφ (Ultra U)).mpr ⟨F,hf⟩
  obtain ⟨g,hg⟩ := (hφ Base).mp ((los U φ).mp h)
  let k := MulEquiv.ulift.toMonoidHom.comp (g.comp (MulEquiv.ulift.symm : G ≃* Base).toMonoidHom)
  have hk : Surjective k := MulEquiv.ulift.surjective.comp (hg.comp MulEquiv.ulift.symm.surjective)
  obtain ⟨x,hx⟩ := hk (Multiplicative.ofAdd (1:ZMod 3))
  have he := kill k x
  rw [hx] at he
  exact (by decide : Multiplicative.ofAdd (1:ZMod 3) ≠ 1) he
