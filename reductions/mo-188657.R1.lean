import OMAStatements.S_mo_188657

-- Credit: @baenregod
/-! Composite periods descend by restricting to a closed, uniquely geodesic
fixed locus. The small-model lemma closes one point under the motion, all
geodesic parameters and limits of convergent sequences. This allows both
prime-period hypotheses to be stated in the bottom universe. -/
namespace OMA.R_mo_188657_R1
open Set Function OMA.S_mo_188657
universe u
/-- The only remaining case is an odd prime period. -/
def H1 : Prop := ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
  UniquelyGeodesic X → ∀ f : X → X, Isometry f → ∀ p : ℕ, p.Prime → Odd p →
    f^[p] = id → ∃ x, f x = x

/-- A period-two isometry has a fixed point; no completeness is needed here. -/
def H2 : Prop := ∀ (X : Type) [MetricSpace X] [Nonempty X],
  UniquelyGeodesic X → ∀ f : X → X, Isometry f → f^[2] = id → ∃ x, f x = x

theorem fixed_geo {X : Type*} [MetricSpace X] (g : UniquelyGeodesic X)
    {f : X → X} (hf : Isometry f) : UniquelyGeodesic {x : X // f x = x} := by
  intro x y
  obtain ⟨γ,⟨iso,a,b⟩,uniq⟩ := g (x : X) (y : X)
  have same : f ∘ γ = γ := uniq _ ⟨hf.comp iso,by simp [a,x.property],by simp [b,y.property]⟩
  let G : Icc (0 : ℝ) (dist x y) → {t : X // f t = t} :=
    fun s => ⟨γ s,congrFun same s⟩
  refine ⟨G,⟨iso,Subtype.ext a,Subtype.ext b⟩,?_⟩
  rintro δ ⟨d,dx,dy⟩
  have e : (fun s => (δ s : X)) = γ :=
    uniq _ ⟨d,congrArg Subtype.val dx,congrArg Subtype.val dy⟩
  exact funext fun t => Subtype.ext (congrFun e t)

theorem prime_period (h : H1) (inv : H2) {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (ge : UniquelyGeodesic X) {f : X → X} (iso : Isometry f) {p : ℕ} (hp : p.Prime)
    (period : f^[p] = id) : ∃ x, f x = x := by
  rcases hp.eq_two_or_odd' with e|odd
  · subst p; exact inv X ge f iso period
  · exact h X ge f iso p hp odd period

theorem small_periods : H1 → H2 → type_of% @OMA.S_mo_188657.main.{0} := by
  intro h inv X _ _ _ ge f iso ⟨k,hk,per⟩
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases one : k = 1
    · subst k
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x,by simpa using congrFun per x⟩
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ k := Nat.minFac_dvd _
    let m := k / p
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hk dvd) hp.pos
    have less : m < k := Nat.div_lt_self hk hp.one_lt
    let F := f^[p]
    have iterIso (n : ℕ) : Isometry (f^[n]) := by
      induction n with
      | zero => exact isometry_id
      | succ n hi => exact hi.comp iso
    have isoF : Isometry F := iterIso p
    have period : F^[m] = id := by
      change (f^[p])^[k/p] = id
      rwa [← Function.iterate_mul, Nat.mul_div_cancel' dvd]
    obtain ⟨z,hz⟩ := ih m less F isoF hm period
    let T := {x : X | F x = x}
    have closed : IsClosed T := isClosed_eq isoF.continuous continuous_id
    let : CompleteSpace T := closed.completeSpace_coe
    let : Nonempty T := ⟨⟨z,hz⟩⟩
    have geoT : UniquelyGeodesic T := fixed_geo ge isoF
    let r : T → T := fun x => ⟨f x,by
      change f^[p] (f x) = f x
      rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',show f^[p] x = x from x.2]⟩
    have ir : Isometry r := fun x y => iso x.val y.val
    have sem : Function.Semiconj (Subtype.val : T → X) r f := fun _ => rfl
    have pr : r^[p] = id := funext fun x => Subtype.ext <|
      ((sem.iterate_right p) x).trans x.2
    obtain ⟨w,hw⟩ := prime_period h inv geoT ir hp pr
    exact ⟨w,congrArg Subtype.val hw⟩

open Filter Topology
/-- Close one point under arbitrary countably-ary operations with small labels.
Well-founded trees code all constructed points in the bottom universe. -/
theorem small_hull {X : Type u} {I : Type} (x : X) (op : I → (ℕ → X) → X) :
    ∃ T : Set X, Small.{0} T ∧ x ∈ T ∧
      ∀ i (s : ℕ → X), (∀ n, s n ∈ T) → op i s ∈ T := by
  classical
  let B : Option I → Type := fun a => a.elim Empty (fun _ => ℕ)
  let alg : (Σ a, B a → X) → X := fun z => match z with
    | ⟨none,_⟩ => x
    | ⟨some i,s⟩ => op i s
  let eval := WType.elim X alg
  refine ⟨range eval,inferInstance,⟨WType.mk none Empty.elim,rfl⟩,?_⟩
  intro i s hs
  choose t ht using hs
  refine ⟨WType.mk (some i) t,?_⟩
  change op i (fun n => eval (t n)) = op i s
  exact congrArg (op i) (funext ht)

/-- A counterexample in any universe would have a small counterexample. -/
theorem from_small
    (sm : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y] [Nonempty Y],
      UniquelyGeodesic Y → ∀ r : Y → Y, Isometry r →
      (∃ k : ℕ, 0 < k ∧ r^[k] = id) → ∃ y, r y = y)
    (X : Type u) [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (geo : UniquelyGeodesic X) (f : X → X) (iso : Isometry f)
    (per : ∃ k : ℕ, 0 < k ∧ f^[k] = id) : ∃ x, f x = x := by
  classical
  let x₀ : X := Classical.choice ‹Nonempty X›
  let γ (a b : X) := (geo a b).choose
  let lim (s : ℕ → X) := if h : ∃ x, Tendsto s atTop (𝓝 x) then h.choose else x₀
  let I := Bool ⊕ ℝ
  let op (i : I) (s : ℕ → X) : X := match i with
    | .inl true => f (s 0)
    | .inl false => lim s
    | .inr t => if h : t ∈ Icc 0 (dist (s 0) (s 1)) then γ (s 0) (s 1) ⟨t,h⟩ else x₀
  obtain ⟨T,small,base,close⟩ := small_hull x₀ op
  let : Small.{0} T := small
  have hT : IsClosed T := IsSeqClosed.isClosed (by
    intro s x hs conv
    have ex := show ∃ y, Tendsto s atTop (𝓝 y) from ⟨x,conv⟩
    have a : lim s ∈ T := close (.inl false) s hs
    simpa [lim,ex,tendsto_nhds_unique ex.choose_spec conv] using a)
  have stable (x : X) (hx : x ∈ T) : f x ∈ T := close (.inl true) (fun _ => x) (fun _ => hx)
  have arcs (a b : X) (ha : a ∈ T) (hb : b ∈ T) (s : Icc 0 (dist a b)) : γ a b s ∈ T := by
    let v (n : ℕ) := if n = 0 then a else b
    have mem (n : ℕ) : v n ∈ T := by by_cases h : n=0 <;> simp [v,h,ha,hb]
    have t := close (.inr (s : ℝ)) v mem
    simpa [op,v,s.property.1,s.property.2] using t
  let Y := Shrink.{0} T
  let e : Y ≃ T := (equivShrink T).symm
  letI : MetricSpace Y := MetricSpace.induced e e.injective inferInstance
  let ie : Y ≃ᵢ T := ⟨e,MetricSpace.isometry_induced e e.injective⟩
  let : CompleteSpace T := hT.completeSpace_coe
  let : CompleteSpace Y := ie.completeSpace_iff.mpr inferInstance
  let : Nonempty Y := ⟨e.symm ⟨x₀,base⟩⟩
  let emb (y : Y) : X := e y
  have inj : Injective emb := Subtype.val_injective.comp e.injective
  have un : UniquelyGeodesic Y := by
    intro a b
    let v := γ (emb a) (emb b)
    obtain ⟨⟨vi,va,vb⟩,uniq⟩ := (geo (emb a) (emb b)).choose_spec
    let w (s : Icc 0 (dist a b)) : Y :=
      e.symm ⟨v s,arcs _ _ (e a).property (e b).property s⟩
    have ew (s : Icc 0 (dist a b)) : emb (w s) = v s := by simp [emb,w]
    have wi : Isometry w := by
      intro s t
      change edist (emb (w s)) (emb (w t)) = _
      rw [ew,ew]; exact vi s t
    refine ⟨w,⟨wi,inj ((ew _).trans va),inj ((ew _).trans vb)⟩,?_⟩
    rintro z ⟨zi,za,zb⟩
    have ev : emb ∘ z = v :=
      uniq _ ⟨zi,congrArg emb za,congrArg emb zb⟩
    exact funext fun s => inj ((congrFun ev s).trans (ew s).symm)
  let r (y : Y) : Y := e.symm ⟨f (emb y),stable _ (e y).property⟩
  have eq : Semiconj emb r f := fun y => by simp [emb,r]
  have ri : Isometry r := by
    intro a b
    change edist (emb (r a)) (emb (r b)) = edist (emb a) (emb b)
    rw [eq a,eq b]; exact iso _ _
  obtain ⟨k,hk,period⟩ := per
  have rp : r^[k] = id := funext fun y => inj (((eq.iterate_right k) y).trans (congrFun period _))
  obtain ⟨y,hy⟩ := sm Y un r ri ⟨k,hk,rp⟩
  exact ⟨emb y,(eq y).symm.trans (congrArg emb hy)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_188657.main := by
  intro odd inv
  exact from_small (small_periods odd inv)
end OMA.R_mo_188657_R1
