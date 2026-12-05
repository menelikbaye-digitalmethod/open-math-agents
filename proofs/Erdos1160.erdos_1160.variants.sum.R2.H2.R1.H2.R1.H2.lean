import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.Basic

/- Erdos1160Tables -/
section

/-! Relating the canonical count of group isomorphism classes to finite
multiplication tables modulo simultaneous relabeling of their entries. -/

namespace Erdos1160.Tables

open CategoryTheory

/-- The group isomorphism classes counted by the upstream function. -/
def q47 (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n}

/-- A labeled multiplication table which is realized by a group law. -/
def q65 (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }

instance {n : ℕ} : Finite (q65 n) := by
  unfold q65
  infer_instance

/-- Bundle a labeled table as a finite group. -/
noncomputable abbrev model {n : ℕ} (t : q65 n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance

/-- Evaluate a product using the multiplication of the specified bundled group. -/
def product (G : FiniteGrp) (a b : G) : G := a * b

theorem q73 {n : ℕ} (t : q65 n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b

/-- The isomorphism class of a labeled table. -/
noncomputable def groupClass {n : ℕ} (t : q65 n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)

/-- A multiplication-preserving bijection gives an isomorphism in the category
of finite groups. -/
theorem q28 {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩

/-- Every group of order n can be labeled with the elements of Fin n. -/
theorem q23 (n : ℕ) : Set.range (@groupClass n) = q47 n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, Nat.card_fin n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : q65 n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply q28 e
    intro a b
    exact (congrArg (fun z => e z) (q73 t a b)).trans (e.apply_symm_apply (e a * e b))

theorem q17 (n : ℕ) : (q47 n).Finite := by
  rw [← q23]
  exact Set.finite_range _

theorem q92 {n : ℕ} (hn : 0 < n) : 0 < Erdos1160.g n := by
  let : NeZero n := ⟨hn.ne'⟩
  let G := @FiniteGrp.of (Multiplicative (Fin n)) inferInstance (inferInstanceAs (Finite (Fin n)))
  change 0 < (q47 n).ncard
  exact ((Set.ncard_pos (q17 n)).2
    ⟨Quotient.mk _ G, G, Nat.card_fin n, rfl⟩)

end Erdos1160.Tables

end

/- DirectFactorExchange -/
section

namespace Erdos1160.DirectFactors

open Function

/-- A finite monoid element has an idempotent positive power. -/
theorem q24 {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ x^(n+n) = x^n := by
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => x^k) (fun _ => Set.mem_univ _)
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have hp : x^i * x^d = x^i := by
    rw [← pow_add, show i+d=j by dsimp [d]; omega]
    exact he.symm
  have periodic (k : ℕ) : x^i * x^(d*k) = x^i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hp]
  let n := d*(i+1)
  have hi : i ≤ n := by
    dsimp [n]
    have := Nat.mul_le_mul_right (i+1) hd
    omega
  refine ⟨n, Nat.mul_pos hd (Nat.succ_pos _), ?_⟩
  calc
    x^(n+n) = x^(n-i) * (x^i * x^n) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi, ← pow_add]
    _ = x^n := by rw [show x^i*x^n=x^i from periodic (i+1), ← pow_add, Nat.sub_add_cancel hi]

/-- A directly indecomposable finite group has no decomposition with two
nontrivial group factors. -/
def q75 (A : Type) [Group A] : Prop :=
  ∀ (B C : Type) [Group B] [Group C] [Finite B] [Finite C],
    (A ≃* B × C) → Subsingleton B ∨ Subsingleton C

private def multiply {A B C : Type*} [Group A] [Group B] [Group C]
    (u : A →* C) (v : B →* C) (h : ∀ a b, Commute (u a) (v b)) : A × B →* C where
  toFun x := u x.1 * v x.2
  map_one' := by simp
  map_mul' x y := by
    change u (x.1*y.1) * v (x.2*y.2) = (u x.1*v x.2)*(u y.1*v y.2)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (u y.1), (h y.1 x.2).eq]
    simp only [mul_assoc]

private theorem q31 {A B : Type*} [Group A] [Group B]
    (p : A →* B) (s : B →* A) (hs : ∀ b, p (s b) = b)
    (hc : ∀ b (k : p.ker), Commute (s b) k.val) :
    Bijective (multiply s p.ker.subtype hc) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨b,k⟩ hk
    change s b * k.val = 1 at hk
    have hb := congrArg p hk
    rw [map_mul, hs, k.property, mul_one, map_one] at hb
    subst b
    simpa using hk
  · intro a
    refine ⟨⟨p a, ⟨(s (p a))⁻¹*a, ?_⟩⟩, ?_⟩
    · change p ((s (p a))⁻¹*a) = 1
      simp [hs]
    · change s (p a) * ((s (p a))⁻¹ * a) = a
      simp

private def normalMap {A : Type} [Group A] (f : Monoid.End A) : Prop :=
  ∀ a x, f (a*x*a⁻¹) = a*f x*a⁻¹

private theorem q63 {A : Type} [Group A] {f : Monoid.End A}
    (hf : normalMap f) (n : ℕ) : normalMap (f^n) := by
  induction n with
  | zero => intro a x; rfl
  | succ n ih =>
    intro a x
    rw [pow_succ]
    change (f^n) (f (a*x*a⁻¹)) = a * (f^n) (f x) * a⁻¹
    rw [hf, ih]

/-- Fitting's dichotomy for a normal endomorphism on a finite directly
indecomposable group. The power is taken under composition. -/
private theorem q22 {A : Type} [Group A] [Finite A]
    (hA : q75 A) (f : Monoid.End A) (hf : normalMap f) :
    Bijective f ∨ ∃ n : ℕ, 0 < n ∧ ∀ x, (f^n) x = 1 := by
  classical
  letI : Finite (Monoid.End A) := Finite.of_injective _ (DFunLike.coe_injective :
    Injective (fun z : Monoid.End A => (z : A → A)))
  obtain ⟨n,hn,hh⟩ := q24 f
  let e := f^n
  have idem (x : A) : e (e x) = e x := by
    rw [pow_add] at hh
    exact DFunLike.congr_fun hh x
  let p := e.rangeRestrict
  let s := e.range.subtype
  have hs (b : e.range) : p (s b) = b := by
    apply Subtype.ext
    obtain ⟨x,hx⟩ := b.property
    change e b.val = b.val
    rw [← hx]
    exact idem x
  have hc (b : e.range) (k : p.ker) : Commute (s b) k.val := by
    obtain ⟨x,hx⟩ := b.property
    have hk : e k.val = 1 := congrArg Subtype.val k.property
    have h := q63 hf n k.val x
    change e (k.val*x*k.val⁻¹) = k.val*e x*k.val⁻¹ at h
    rw [map_mul, map_mul, map_inv, hk, one_mul, inv_one, mul_one] at h
    change b.val * k.val = k.val * b.val
    rw [← hx]
    exact (eq_mul_inv_iff_mul_eq.mp h)
  let iso := MulEquiv.ofBijective _ (q31 p s hs hc)
  rcases hA _ _ iso.symm with h | h
  · right
    exact ⟨n,hn,fun x => congrArg Subtype.val (@Subsingleton.elim _ h (p x) 1)⟩
  · left
    have he : Injective p := (injective_iff_map_eq_one _).mpr fun x hx =>
      congrArg Subtype.val (@Subsingleton.elim _ h (⟨x,hx⟩ : p.ker) 1)
    apply (Finite.injective_iff_bijective).mp
    intro x y hxy
    apply he
    apply Subtype.ext
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change (f^n) x = (f^n) y
    rw [hk,pow_succ]
    exact congrArg (f^k) hxy

section Exchange

variable {A B H K : Type} [Group A] [Group B] [Group H] [Group K]

private def leftIn (e : A × B ≃* H × K) : A →* H :=
  (MonoidHom.fst H K).comp (e.toMonoidHom.comp (MonoidHom.inl A B))

private def leftOut (e : A × B ≃* H × K) : H →* A := leftIn e.symm

private def component (e : A × B ≃* H × K) : Monoid.End A := (leftOut e).comp (leftIn e)

private theorem q26 (e : A × B ≃* H × K) : normalMap (component e) := by
  intro a x
  let u := e (a,1)
  let v := e (x,1)
  have conj : e (a*x*a⁻¹,1) = u*v*u⁻¹ := by
    change e (a*x*a⁻¹,1) = e (a,1)*e (x,1)*(e (a,1))⁻¹
    rw [←map_inv, ←map_mul, ←map_mul]
    simp
  have proj : ((u*v*u⁻¹).1, (1:K)) = u * (v.1,1) * u⁻¹ := by ext <;> simp
  change (e.symm ((e (a*x*a⁻¹,1)).1,1)).1 = a*(e.symm (v.1,1)).1*a⁻¹
  rw [conj, proj, map_mul, map_mul, map_inv]
  simp [u]

private theorem q25 [Finite A] (ha : q75 A)
    (e : A × B ≃* H × K) :
    Bijective (component e) ∨ Bijective (component (e.trans (MulEquiv.prodComm (M:=H) (N:=K)))) := by
  let f := component e
  let g := component (e.trans (MulEquiv.prodComm (M:=H) (N:=K)))
  have split (x : A) : f x * g x = x := by
    change (e.symm ((e (x,1)).1,1)).1 * (e.symm (1,(e (x,1)).2)).1 = x
    rw [← Prod.fst_mul, ← map_mul]
    simp
  rcases q22 ha f (q26 e) with h | ⟨n,hn,h⟩
  · exact Or.inl h
  · right
    apply Finite.injective_iff_bijective.mp
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have fix : f x = x := by simpa only [show g x = 1 from hx,mul_one] using split x
    have iter (k : ℕ) : (f^k) x = x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ]
        change (f^k) (f x) = x
        rw [fix, ih]
    exact (iter n).symm.trans (h x)

/-- If the projection through the first factor is invertible, that factor
absorbs the indecomposable group and the complementary factors can be read
off from the kernel of the opposite projection. -/
private theorem q42 (e : A × B ≃* H × K) (hf : Bijective (component e)) :
    ∃ (T : Subgroup H), Nonempty (H ≃* A × T) ∧ Nonempty (B ≃* T × K) := by
  let p := leftOut e
  let i := leftIn e
  let f := MulEquiv.ofBijective (component e) hf
  let s := i.comp f.symm.toMonoidHom
  have hs (a : A) : p (s a) = a := f.apply_symm_apply a
  have hc (a : A) (k : p.ker) : Commute (s a) k.val := by
    have hk : (e.symm (k.val,1)).1 = 1 := k.property
    have cs : Commute (f.symm a,(1:B)) (e.symm (k.val,1)) := by
      change (_,_) * _ = _ * (_,_)
      ext <;> simp [hk]
    have hc' := (cs.map e.toMonoidHom).map (MonoidHom.fst H K)
    simpa [s, i, leftIn] using hc'
  refine ⟨p.ker, ⟨(MulEquiv.ofBijective _ (q31 p s hs hc)).symm⟩, ?_⟩
  let w : p.ker × K →* B := (MonoidHom.snd A B).comp
    (e.symm.toMonoidHom.comp (p.ker.subtype.prodMap (MonoidHom.id K)))
  have inj : Injective w := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨h,k⟩ hk
    change (e.symm (h.val,k)).2 = 1 at hk
    let a := (e.symm (h.val,k)).1
    have ea : e (a,1) = (h.val,k) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Prod.ext rfl hk.symm
    have fa : f a = 1 := by
      change p (e (a,1)).1 = 1
      rw [ea]
      exact h.property
    have ha : a = 1 := f.injective (fa.trans f.map_one.symm)
    rw [ha, show ((1,1) : A × B) = 1 from rfl, map_one] at ea
    exact Prod.ext (Subtype.ext (congrArg Prod.fst ea.symm)) (congrArg (Prod.snd (α:=H)) ea.symm)
  have sur : Surjective w := by
    intro b
    let v := e (1,b)
    let a := f.symm (p v.1)
    let z := e (a,1)
    have hz : p z.1 = p v.1 := f.apply_symm_apply _
    refine ⟨⟨⟨(z⁻¹*v).1, ?_⟩,(z⁻¹*v).2⟩, ?_⟩
    · change p (z.1⁻¹*v.1) = 1
      simp [hz]
    · change (e.symm (z⁻¹*v)).2 = b
      simp [z,v]
  exact ⟨(MulEquiv.ofBijective w ⟨inj,sur⟩).symm⟩

/-- Exchange an indecomposable factor into one side of a second binary
decomposition and decompose its original complement at the same time. -/
theorem exchange [Finite A] (ha : q75 A) (e : A × B ≃* H × K) :
    (∃ T : Subgroup H, Nonempty (H ≃* A × T) ∧ Nonempty (B ≃* T × K)) ∨
    (∃ T : Subgroup K, Nonempty (K ≃* A × T) ∧ Nonempty (B ≃* H × T)) := by
  rcases q25 ha e with l | r
  · exact Or.inl (q42 e l)
  · obtain ⟨T,h,⟨b⟩⟩ := q42 (e.trans (MulEquiv.prodComm (M:=H) (N:=K))) r
    exact Or.inr ⟨T,h,⟨b.trans MulEquiv.prodComm⟩⟩

end Exchange

open CategoryTheory Tables

abbrev q90 := Quotient (isIsomorphicSetoid FiniteGrp.{0})
private abbrev cl (A : FiniteGrp.{0}) : q90 := Quotient.mk _ A
private abbrev prodGrp (A B : FiniteGrp.{0}) := FiniteGrp.of (A × B)

private theorem q81 {A B : FiniteGrp.{0}} (e : A ≃* B) : cl A = cl B :=
  Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩

private noncomputable def equivOfEq {A B : FiniteGrp.{0}} (h : cl A = cl B) : A ≃* B :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Quotient.exact h).some).groupIsoToMulEquiv

private def attach (A : FiniteGrp.{0}) : q90 → q90 :=
  Quotient.map (prodGrp A) (by
    rintro B C ⟨e⟩
    apply Quotient.exact
    exact q81 ((MulEquiv.refl A).prodCongr
      ((inducedFunctor FiniteGrp.toGrp).mapIso e).groupIsoToMulEquiv))

/-- The ordered pairs of isomorphism types whose direct product has type G. -/
def pairs (G : FiniteGrp.{0}) : Set (q90 × q90) :=
  {p | ∃ H K : FiniteGrp.{0}, p = (cl H,cl K) ∧ Nonempty (G ≃* H × K)}

private theorem cover {G A B : FiniteGrp.{0}} (e : G ≃* A × B) (ha : q75 A) :
    pairs G ⊆ (fun p : q90 × q90 => (attach A p.1,p.2)) '' pairs B ∪
      (fun p : q90 × q90 => (p.1,attach A p.2)) '' pairs B := by
  rintro _ ⟨H,K,rfl,⟨v⟩⟩
  rcases exchange ha (e.symm.trans v) with ⟨T,⟨h⟩,⟨b⟩⟩ | ⟨T,⟨h⟩,⟨b⟩⟩
  · let F := FiniteGrp.of T
    exact Or.inl ⟨(cl F,cl K),⟨F,K,rfl,⟨b⟩⟩,Prod.ext (q81 h.symm) rfl⟩
  · let F := FiniteGrp.of T
    exact Or.inr ⟨(cl H,cl F),⟨H,F,rfl,⟨b⟩⟩,Prod.ext rfl (q81 h.symm)⟩

private theorem atom (G : FiniteGrp.{0}) (hg : 1 < Nat.card G) :
    ∃ A B : FiniteGrp.{0}, q75 A ∧ 1 < Nat.card A ∧ Nonempty (G ≃* A × B) := by
  classical
  by_cases h : q75 G
  · let e : G × PUnit ≃* G := MulEquiv.prodUnique
    exact ⟨G,FiniteGrp.of PUnit,h,hg,⟨e.symm⟩⟩
  · unfold q75 at h
    push Not at h
    obtain ⟨X,Y,gx,gy,fx,fy,e,nx,ny⟩ := h
    let _ := gx
    let _ := gy
    let _ := fx
    let _ := fy
    have hx : 1 < Nat.card X := by
      have hn : Nat.card X ≠ 1 := fun h => not_subsingleton X (Nat.card_eq_one_iff_unique.mp h).1
      have := Nat.card_pos (α:=X)
      omega
    have hy : 1 < Nat.card Y := by
      have hn : Nat.card Y ≠ 1 := fun h => not_subsingleton Y (Nat.card_eq_one_iff_unique.mp h).1
      have := Nat.card_pos (α:=Y)
      omega
    have hc : Nat.card G = Nat.card X * Nat.card Y :=
      (Nat.card_congr e.toEquiv).trans (Nat.card_prod _ _)
    obtain ⟨A,B,ha,hcard,⟨u⟩⟩ := atom (FiniteGrp.of X) hx
    exact ⟨A,prodGrp B (FiniteGrp.of Y),ha,hcard,
      ⟨(e.trans (u.prodCongr (MulEquiv.refl Y))).trans MulEquiv.prodAssoc⟩⟩
termination_by Nat.card G
decreasing_by change Nat.card X < Nat.card G; rw [hc]; nlinarith

private theorem trivialClass {G : FiniteGrp.{0}} (h : Nat.card G = 1) :
    cl G = cl (FiniteGrp.of PUnit) := by
  haveI := (Nat.card_eq_one_iff_unique.mp h).1
  letI : Unique G := uniqueOfSubsingleton 1
  let e : G ≃ PUnit := Equiv.ofUnique G PUnit
  exact q81 (B:=FiniteGrp.of PUnit) { e with map_mul' := fun _ _ => rfl }

/-- All ordered direct product decompositions, up to isomorphism of the
two factors, have total count at most the order of the original group. -/
theorem q58 (G : FiniteGrp.{0}) :
    (pairs G).Finite ∧ (pairs G).ncard ≤ Nat.card G := by
  classical
  by_cases hg : 1 < Nat.card G
  · obtain ⟨A,B,ha,hA,⟨e⟩⟩ := atom G hg
    have hc : Nat.card G = Nat.card A * Nat.card B :=
      (Nat.card_congr e.toEquiv).trans (Nat.card_prod _ _)
    obtain ⟨fin,cnt⟩ := q58 B
    have ff := (fin.image (fun p : q90 × q90 => (attach A p.1,p.2))).union
      (fin.image (fun p : q90 × q90 => (p.1,attach A p.2)))
    refine ⟨ff.subset (cover e ha), ?_⟩
    apply (Set.ncard_le_ncard (cover e ha) ff).trans
    apply (Set.ncard_union_le _ _).trans
    have hh := Nat.add_le_add (Set.ncard_image_le (s:=pairs B)
      (f:=fun p => (attach A p.1,p.2)) fin) (Set.ncard_image_le (s:=pairs B)
      (f:=fun p => (p.1,attach A p.2)) fin)
    exact hh.trans (by rw [hc]; nlinarith)
  · have pos : 0 < Nat.card G := Nat.card_pos
    let t := cl (FiniteGrp.of PUnit)
    have sub : pairs G ⊆ ({(t,t)} : Set (q90 × q90)) := by
      rintro _ ⟨H,K,rfl,⟨v⟩⟩
      have h : Nat.card G = Nat.card H * Nat.card K :=
        (Nat.card_congr v.toEquiv).trans (Nat.card_prod _ _)
      have eq : Nat.card H * Nat.card K = 1 := by omega
      have hH := Nat.eq_one_of_mul_eq_one_right eq
      have hK : Nat.card K = 1 := by simpa [hH] using eq
      exact Prod.ext (trivialClass hH) (trivialClass hK)
    exact ⟨(Set.finite_singleton _).subset sub,
      (Set.ncard_le_ncard sub (Set.finite_singleton _)).trans (by simp; omega)⟩
termination_by Nat.card G
decreasing_by rw [hc]; have := Nat.card_pos (α:=B); nlinarith


/-- Uniform product estimate for the number of finite groups. -/
theorem q46 (a b : ℕ) : g a * g b ≤ (a*b) * g (a*b) := by
  classical
  let F := (q17 (a*b)).toFinset
  let S (c : q90) := pairs c.out
  have mem (c : q90) : c ∈ F ↔ c ∈ q47 (a*b) := Set.Finite.mem_toFinset _
  have sub : q47 a ×ˢ q47 b ⊆ ⋃ c ∈ F, S c := by
    rintro ⟨x,y⟩ ⟨⟨H,hH,rfl⟩,⟨K,hK,rfl⟩⟩
    let G := prodGrp H K
    have card : Nat.card G = a*b := (Nat.card_prod H K).trans (congrArg₂ (·*·) hH hK)
    refine Set.mem_iUnion.mpr ⟨cl G,Set.mem_iUnion.mpr ⟨(mem _).mpr ⟨G,card,rfl⟩, ?_⟩⟩
    exact ⟨H,K,rfl,⟨equivOfEq (Quotient.out_eq (cl G))⟩⟩
  have fin : (⋃ c ∈ F, S c).Finite :=
    F.finite_toSet.biUnion (fun c _ => (q58 c.out).1)
  have H : ∀ c ∈ F, (S c).ncard ≤ a*b := by
    intro c hc
    obtain ⟨G,hG,e⟩ := (mem c).mp hc
    have h := Nat.card_congr (equivOfEq (c.out_eq.trans e.symm)).toEquiv
    exact (q58 c.out).2.trans (h.trans hG).le
  calc
    g a * g b = (q47 a ×ˢ q47 b).ncard := Set.ncard_prod.symm
    _ ≤ _ := Set.ncard_le_ncard sub fin
    _ ≤ ∑ c ∈ F, (S c).ncard := F.set_ncard_biUnion_le S
    _ ≤ ∑ _c ∈ F, a*b := Finset.sum_le_sum H
    _ = (a*b)*g (a*b) := by
      have hf : F.card = g (a*b) := (Set.ncard_eq_toFinset_card _ (q17 (a*b))).symm
      simp [hf,Nat.mul_comm]


end Erdos1160.DirectFactors

end

/- NilpotentCounts -/
section

/-! Bounds for isomorphism classes of nilpotent groups via their Sylow subgroups. -/

open CategoryTheory
open scoped BigOperators

namespace Erdos1160.NilpotentCounts
open Erdos1160.Tables

/-- An abstract Sylow profile records one isomorphism class for each prime dividing the order. -/
abbrev q85 (n : ℕ) := ∀ p : n.primeFactors, q47 (p.val ^ n.factorization p.val)

def q21 (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsNilpotent G}

noncomputable def rep {k : ℕ} (c : q47 k) : FiniteGrp.{0} :=
  Classical.choose c.property

theorem q69 {k : ℕ} (c : q47 k) :
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep c) = c.val :=
  (Classical.choose_spec c.property).2

noncomputable def realize {n : ℕ} (x : q85 n) : FiniteGrp.{0} :=
  FiniteGrp.of (∀ p, rep (x p))

noncomputable def realizeClass {n : ℕ} (x : q85 n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := Quotient.mk _ (realize x)

noncomputable def sylowProfile (G : FiniteGrp.{0}) : q85 (Nat.card G) := by
  intro p
  letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let P : Sylow p.val G := default
  exact ⟨Quotient.mk _ (FiniteGrp.of P), FiniteGrp.of P, P.card_eq_multiplicity, rfl⟩

theorem q10 (G : FiniteGrp.{0}) [Group.IsNilpotent G] :
    realizeClass (sylowProfile G) = Quotient.mk _ G := by
  apply Quotient.sound
  let E : (∀ p : (Nat.card G).primeFactors,
      ∀ P : Sylow p.val G, P) ≃* G := Sylow.directProductOfNormal fun _ => inferInstance
  let L (p : (Nat.card G).primeFactors) :
      (∀ P : Sylow p.val G, P) ≃* rep (sylowProfile G p) := by
    letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let P : Sylow p.val G := default
    have h : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep (sylowProfile G p)) =
        Quotient.mk _ (FiniteGrp.of P) := q69 _
    let i := Classical.choice (Quotient.exact h)
    let e := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    letI : Unique (Sylow p.val G) := Sylow.unique_of_normal P inferInstance
    exact (MulEquiv.piUnique (fun Q : Sylow p.val G => Q)).trans e.symm
  let e : realize (sylowProfile G) ≃* G := (MulEquiv.piCongrRight L).symm.trans E
  exact q28 e.toEquiv e.map_mul

theorem q12 (n : ℕ) :
    q21 n ⊆ Set.range (@realizeClass n) := by
  rintro _ ⟨G, ⟨rfl,h⟩,rfl⟩
  letI := h
  exact ⟨sylowProfile G, q10 G⟩

instance profilesFinite (n : ℕ) : Finite (q85 n) := by
  letI (p : n.primeFactors) : Finite (q47 (p.val ^ n.factorization p.val)) :=
    (q17 _).to_subtype
  unfold q85
  infer_instance

/-- The nilpotent contribution at a fixed order is bounded by the product of the
numbers of groups of its prime-power orders. -/
theorem q18 (n : ℕ) :
    (q21 n).ncard ≤ ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  calc
    _ ≤ (Set.range (@realizeClass n)).ncard :=
      Set.ncard_le_ncard (q12 n) (Set.finite_range _)
    _ ≤ Nat.card (q85 n) := Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
    _ = ∏ p : n.primeFactors, g (p.val ^ n.factorization p.val) := by
      rw [Nat.card_pi]
      rfl
    _ = _ := Finset.prod_finset_coe (fun p => g (p ^ n.factorization p)) n.primeFactors

end Erdos1160.NilpotentCounts

end

/- LiftPresentations -/
section

namespace Erdos1160.CentralLifts

open scoped commutatorElement

variable {I J : Type} {p : ℕ}

abbrev Grp (R : J → FreeGroup I) := PresentedGroup (Set.range R)

def newRel (R : J → FreeGroup I) (c : J → Fin p) : Unit ⊕ (I ⊕ J) → FreeGroup (Option I)
  | .inl _ => FreeGroup.of none ^ p
  | .inr (.inl i) => ⁅FreeGroup.of (none : Option I), FreeGroup.of (some i)⁆
  | .inr (.inr j) => FreeGroup.map some (R j) * (FreeGroup.of none ^ (c j).val)⁻¹

abbrev q95 (R : J → FreeGroup I) (c : J → Fin p) := Grp (newRel R c)

def z (R : J → FreeGroup I) (c : J → Fin p) : q95 R c := PresentedGroup.of none

def old (R : J → FreeGroup I) (c : J → Fin p) (i : I) : q95 R c := PresentedGroup.of (some i)

theorem relation {A B : Type} (S : B → FreeGroup A) (j : B) :
    PresentedGroup.mk (Set.range S) (S j) = 1 :=
  PresentedGroup.one_of_mem ⟨j,rfl⟩

theorem q93 (R : J → FreeGroup I) (c : J → Fin p) : z R c ^ p = 1 := by
  simpa only [newRel, map_pow, z, PresentedGroup.of] using relation (newRel R c) (.inl ())

theorem q40 (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    Commute (z R c) (old R c i) := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [newRel, map_commutatorElement, z, old, PresentedGroup.of] using
    relation (newRel R c) (.inr (.inl i))

theorem q68 (R : J → FreeGroup I) (c : J → Fin p) :
    z R c ∈ Subgroup.center (q95 R c) := by
  rw [Subgroup.center_eq_iInf (PresentedGroup.closure_range_of (Set.range (newRel R c)))]
  simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_singleton_iff]
  rintro _ ⟨_ | i,rfl⟩
  · rfl
  · exact (q40 R c i).eq

instance q79 (R : J → FreeGroup I) (c : J → Fin p) :
    (Subgroup.zpowers (z R c)).Normal where
  conj_mem n hn g := by
    have hcenter : n ∈ Subgroup.center (q95 R c) := (Subgroup.zpowers_le.mpr (q68 R c)) hn
    have hc := Subgroup.mem_center_iff.mp hcenter g
    rwa [hc, mul_inv_cancel_right]

def inc (R : J → FreeGroup I) (c : J → Fin p) : FreeGroup I →* q95 R c :=
  (PresentedGroup.mk (Set.range (newRel R c))).comp (FreeGroup.map some)

theorem q84 (R : J → FreeGroup I) (c : J → Fin p) (j : J) :
    inc R c (R j) = z R c ^ (c j).val := by
  apply eq_of_mul_inv_eq_one
  simpa only [newRel, map_mul, map_inv, map_pow, inc, MonoidHom.comp_apply, z, PresentedGroup.of]
    using relation (newRel R c) (.inr (.inr j))

def q59 (R : J → FreeGroup I) (c : J → Fin p) :
    Grp R →* (q95 R c ⧸ Subgroup.zpowers (z R c)) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (inc R c)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change (QuotientGroup.mk' _) (inc R c (R j)) = 1
    rw [q84, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)

theorem q32 (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    q59 R c (PresentedGroup.of i) = (QuotientGroup.mk' _) (old R c i) := by rfl

theorem q4 (R : J → FreeGroup I) (c : J → Fin p) :
    Function.Surjective (q59 R c) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers (z R c)) y
  change (QuotientGroup.mk' _) x ∈ (q59 R c).range
  have h : (q59 R c).range.comap (QuotientGroup.mk' (Subgroup.zpowers (z R c))) = ⊤ := by
    apply top_unique
    rw [← PresentedGroup.closure_range_of (Set.range (newRel R c))]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_ | i,rfl⟩
    · change (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) ∈ (q59 R c).range
      have hz : (QuotientGroup.mk' (Subgroup.zpowers (z R c))) (z R c) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
      rw [hz]
      exact Subgroup.one_mem _
    · exact ⟨PresentedGroup.of i,q32 R c i⟩
  exact (show x ∈ (q59 R c).range.comap (QuotientGroup.mk' _) by rw [h]; trivial)

theorem q67 (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
    Nat.card (q95 R c) ≤ Nat.card (Grp R) * p := by
  let N := Subgroup.zpowers (z R c)
  have hc : Nat.card N ≤ p := by
    rw [show Nat.card N = orderOf (z R c) from Nat.card_zpowers _]
    exact Nat.le_of_dvd hp (orderOf_dvd_iff_pow_eq_one.mpr (q93 R c))
  rw [Nat.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := N)), Nat.card_prod]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective (q59 R c) (q4 R c)) hc

theorem q51 (R : J → FreeGroup I) (c : J → Fin p) [Finite (Grp R)] (hp : 0 < p) :
    Finite (q95 R c) := by
  let N := Subgroup.zpowers (z R c)
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (q93 R c)
  let : Finite N := Nat.finite_of_card_ne_zero (by rw [show Nat.card N = orderOf (z R c) from Nat.card_zpowers _]; exact fun e => by simp [e] at hd; omega)
  let : Finite (q95 R c ⧸ N) := Finite.of_surjective (q59 R c) (q4 R c)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm

end Erdos1160.CentralLifts

end

/- RealizeLift -/
section

namespace Erdos1160.CentralLifts

open scoped commutatorElement

variable {I J : Type} {p : ℕ}

theorem q33 {U Q : Type} [Group U] [Group Q] [Finite U]
    (R : J → FreeGroup I) (q : U →* Q) (hq : Function.Surjective q)
    (u : U) (hu : orderOf u = p) (hcenter : u ∈ Subgroup.center U)
    (hker : q.ker = Subgroup.zpowers u) (e : Grp R →* Q) (he : Function.Surjective e) :
    ∃ c : J → Fin p, ∃ f : q95 R c →* U, Function.Surjective f := by
  classical
  choose x hx using (fun i : I => hq (e (PresentedGroup.of i)))
  let X := FreeGroup.lift x
  have hqX : q.comp X = e.comp (PresentedGroup.mk (Set.range R)) :=
    FreeGroup.ext_hom _ _ (fun i => by simpa [X, PresentedGroup.of] using hx i)
  have hrel (j : J) : X (R j) ∈ Subgroup.zpowers u := by
    rw [← hker, MonoidHom.mem_ker]
    change (q.comp X) (R j) = 1
    rw [hqX, MonoidHom.comp_apply, relation, map_one]
  have existsTwist (j : J) : ∃ t : Fin p, X (R j) = u ^ t.val := by
    have h := (isOfFinOrder_of_finite u).mem_zpowers_iff_mem_range_orderOf.mp (hrel j)
    obtain ⟨k,hk,heq⟩ := Finset.mem_image.mp h
    exact ⟨⟨k,hu ▸ Finset.mem_range.mp hk⟩,heq.symm⟩
  choose c hc using existsTwist
  let y : Option I → U := fun o => o.elim u x
  let Y := FreeGroup.lift y
  have hu1 : Y (FreeGroup.of none) = u := by simp [Y,y]
  have hxi (i : I) : Y (FreeGroup.of (some i)) = x i := by simp [Y,y]
  have hXY : Y.comp (FreeGroup.map some) = X := FreeGroup.ext_hom _ _ (fun i => by simp [Y,X,y])
  have rels : ∀ w ∈ Set.range (newRel R c), Y w = 1 := by
    rintro w ⟨(_ | (i | j)),rfl⟩
    · simpa only [newRel, map_pow, hu1, ← hu] using pow_orderOf_eq_one u
    · rw [newRel, map_commutatorElement, hu1, hxi, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hcenter _).symm
    · simp only [newRel,map_mul,map_inv,map_pow,hu1]
      change (Y.comp (FreeGroup.map some)) (R j) * (u ^ (c j).val)⁻¹ = 1
      rw [hXY,hc,mul_inv_cancel]
  let f : q95 R c →* U := PresentedGroup.toGroup rels
  have fgen (i : Option I) : f (PresentedGroup.of i) = y i := PresentedGroup.toGroup.of rels
  have hcomp : (q.comp f).comp (inc R c) = e.comp (PresentedGroup.mk (Set.range R)) := by
    apply FreeGroup.ext_hom
    intro i
    change q (f (PresentedGroup.of (some i))) = e (PresentedGroup.of i)
    rw [fgen]
    exact hx i
  refine ⟨c,f,?_⟩
  have uin : u ∈ f.range := ⟨PresentedGroup.of none, fgen none⟩
  have kernel : q.ker ≤ f.range := hker ▸ (Subgroup.zpowers_le.mpr uin)
  intro a
  obtain ⟨b,hb⟩ := he (q a)
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective (Set.range R) b
  let v := inc R c w
  have qv : q (f v) = q a := (DFunLike.congr_fun hcomp w).trans hb
  have ha : a * (f v)⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,qv,mul_inv_cancel]
  obtain ⟨r,hr⟩ := kernel ha
  exact ⟨r*v,by rw [map_mul,hr,inv_mul_cancel_right]⟩

theorem q11 {p k : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (h : Nat.card G = p^(k+1)) :
    ∃ u : G, u ∈ Subgroup.center G ∧ orderOf u = p := by
  obtain ⟨j,hj,hz⟩ := IsPGroup.card_center_eq_prime_pow h (by omega)
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p
    (hz ▸ (dvd_pow_self _ (Nat.ne_of_gt hj)))
  exact ⟨t.val,t.property,(Subgroup.orderOf_coe t).trans ht⟩

theorem q0 {G : Type} [Group G] (u : G) (hz : u ∈ Subgroup.center G) :
    (Subgroup.zpowers u).Normal where
  conj_mem n hn g := by
    have hc := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
    rwa [hc,mul_inv_cancel_right]

theorem q16 {G : Type} [Group G] {u : G}
    [_n : (Subgroup.zpowers u).Normal] {p k : ℕ} (hp : 0 < p)
    (ho : orderOf u = p) (h : Nat.card G = p^(k+1)) :
    Nat.card (G ⧸ Subgroup.zpowers u) = p^k := by
  apply Nat.mul_left_cancel hp
  calc
    p * Nat.card (G ⧸ Subgroup.zpowers u) = Nat.card (Subgroup.zpowers u) * (Subgroup.zpowers u).index := by
      rw [Nat.card_zpowers, ho, Subgroup.index_eq_card]
    _ = Nat.card G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, pow_succ, mul_comm]

end Erdos1160.CentralLifts

end

/- LiftCodes -/
section

namespace Erdos1160.CentralLifts

def Gen : ℕ → Type
  | 0 => Empty
  | k + 1 => Option (Gen k)

def Rel : ℕ → Type
  | 0 => Empty
  | k + 1 => Unit ⊕ (Gen k ⊕ Rel k)

def q91 (p : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => q91 p k × (Rel k → Fin p)

def relations {p : ℕ} : {k : ℕ} → q91 p k → Rel k → FreeGroup (Gen k)
  | 0, _, r => nomatch r
  | k + 1, c, r => newRel (relations (k := k) c.1) c.2 r

instance genFinite (k : ℕ) : Finite (Gen k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Option (Gen k)))

instance relFinite (k : ℕ) : Finite (Rel k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Unit ⊕ (Gen k ⊕ Rel k)))

instance codeFinite (p k : ℕ) : Finite (q91 p k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ k ih => exact inferInstanceAs (Finite (q91 p k × (Rel k → Fin p)))

theorem q80 (k : ℕ) : Nat.card (Gen k) = k := by
  induction k with
  | zero => simp [Gen]
  | succ k ih =>
    change Nat.card (Option (Gen k)) = k+1
    letI := Fintype.ofFinite (Gen k)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using congrArg (· + 1) ih

theorem q39 (k : ℕ) : 2 * Nat.card (Rel k) = k*(k+1) := by
  induction k with
  | zero => simp [Rel]
  | succ k ih =>
    change 2 * Nat.card (Unit ⊕ (Gen k ⊕ Rel k)) = (k+1)*(k+1+1)
    simp only [Nat.card_sum, Nat.card_unique, q80]
    nlinarith only [ih]

theorem q29 (p k : ℕ) :
    Nat.card (q91 p (k+1)) = Nat.card (q91 p k) * p ^ Nat.card (Rel k) := by
  change Nat.card (q91 p k × (Rel k → Fin p)) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]

theorem q6 (p k : ℕ) (hp : 0 < p) :
    (Nat.card (q91 p k))^6 ≤ p^(k^3) := by
  induction k with
  | zero => simp [q91]
  | succ k ih =>
    rw [q29, mul_pow, ← pow_mul]
    calc
      _ ≤ p^(k^3) * p^(Nat.card (Rel k)*6) := Nat.mul_le_mul_right _ ih
      _ = p^(k^3 + Nat.card (Rel k)*6) := (pow_add _ _ _).symm
      _ ≤ p^((k+1)^3) := Nat.pow_le_pow_right hp (by
        have h := q39 k
        nlinarith only [h])

end Erdos1160.CentralLifts

end

/- PrimePowerUpper -/
section

namespace Erdos1160.CentralLifts

open CategoryTheory

abbrev q87 {p k : ℕ} (c : q91 p k) := Grp (relations c)

theorem q50 {p : ℕ} (c : q91 p 0) : Subsingleton (q87 c) := by
  let : IsEmpty (Gen 0) := inferInstanceAs (IsEmpty Empty)
  have h := PresentedGroup.closure_range_of (Set.range (relations c))
  rw [Set.range_eq_empty (PresentedGroup.of : Gen 0 → q87 c), Subgroup.closure_empty] at h
  exact (subsingleton_iff_forall_eq (1 : q87 c)).2 (fun g =>
    ((Subgroup.eq_bot_iff_forall _).mp h.symm) g trivial)

theorem q49 {p : ℕ} (hp : 0 < p) (k : ℕ) (c : q91 p k) : Finite (q87 c) := by
  induction k with
  | zero => let := q50 c; infer_instance
  | succ k ih =>
    let : Finite (q87 c.1) := ih c.1
    exact q51 (relations c.1) c.2 hp

theorem q61 {p : ℕ} (hp : 0 < p) (k : ℕ) (c : q91 p k) : Nat.card (q87 c) ≤ p^k := by
  induction k with
  | zero =>
    let := q50 c
    rw [Nat.card_unique, pow_zero]
  | succ k ih =>
    let : Finite (q87 c.1) := q49 hp _ _
    exact (q67 (relations c.1) c.2 hp).trans (by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (ih c.1))

theorem covered {p : ℕ} (hp : p.Prime) (k : ℕ) (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = p^k) :
    ∃ c : q91 p k, ∃ f : q87 c →* G, Function.Surjective f := by
  let : Fact p.Prime := ⟨hp⟩
  induction k generalizing G with
  | zero =>
    have hone : Nat.card G = 1 := hG.trans (pow_zero _)
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hone).1
    exact ⟨(),1,fun g => ⟨1,Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    obtain ⟨u,hz,ho⟩ := q11 hG
    let N := Subgroup.zpowers u
    let : N.Normal := q0 u hz
    have hQ := q16 hp.pos ho hG
    obtain ⟨c,f,hf⟩ := ih (G ⧸ N) hQ
    obtain ⟨j,v,hv⟩ := q33 (relations c) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      u ho hz (QuotientGroup.ker_mk' N) f hf
    exact ⟨(c,j),v,hv⟩

noncomputable def classOfModel {p k : ℕ} (hp : 0 < p) (c : q91 p k) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) := by
  let : Finite (q87 c) := q49 hp _ _
  exact Quotient.mk _ (FiniteGrp.of (q87 c))

theorem q35 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p^k) ≤ Nat.card (q91 p k) := by
  let f := @classOfModel p k hp.pos
  have h : Tables.q47 (p^k) ⊆ Set.range f := by
    rintro _ ⟨G,hG,rfl⟩
    obtain ⟨c,v,hv⟩ := covered hp k G hG
    let : Finite (q87 c) := q49 hp.pos _ _
    have hcard : Nat.card (q87 c) = Nat.card G :=
      le_antisymm ((q61 hp.pos _ _).trans (le_of_eq (show Nat.card G = p^k from hG).symm))
        (Nat.card_le_card_of_surjective v hv)
    let e := MulEquiv.ofBijective v ((Nat.bijective_iff_surjective_and_card v).2 ⟨hv,hcard⟩)
    exact ⟨c,Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩⟩
  calc
    g (p^k) ≤ (Set.range f).ncard := Set.ncard_le_ncard h (Set.finite_range f)
    _ ≤ Nat.card (q91 p k) := Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective

/-- Uniform elementary upper bound for the number of groups of prime-power order. -/
theorem prime_power_upper {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p^k)^6 ≤ p^(k^3) :=
  (Nat.pow_le_pow_left (q35 hp k) 6).trans (q6 p k hp.pos)

end Erdos1160.CentralLifts

end

/- OddPowerComparison -/
section

namespace Erdos1160Enumeration

/-- If an odd prime power lies below 2^m, its exponent k is at most 7m/11. -/
theorem odd_power_exponent {p k m : ℕ} (hp : 3 ≤ p) (hn : p^k ≤ 2^m) :
    11*k ≤ 7*m := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    (2 : ℕ)^(11*k) = (2^11)^k := Nat.pow_mul _ _ _
    _ ≤ (3^7)^k := Nat.pow_le_pow_left (by decide) _
    _ = (3^k)^7 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 7 k]
    _ ≤ (2^m)^7 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hp k).trans hn) 7
    _ = 2^(7*m) := by rw [← Nat.pow_mul, Nat.mul_comm]

end Erdos1160Enumeration

end

/- NilpotentMixed -/
section

/-! A split upper bound retaining the exact contribution from the Sylow 2-subgroup. -/

namespace Erdos1160.NilpotentCounts
open Erdos1160.Tables
open scoped BigOperators

theorem q8 {m n : ℕ} (hn : 0 < n) (hnm : n ≤ 2^m) :
    (q21 n).ncard^6 ≤ g (2^(n.factorization 2))^6 *
      2^((m - n.factorization 2) * (7*(m - n.factorization 2)/11)^2) := by
  let a := n.factorization 2
  let K := 7*(m-a)/11
  let s := n.primeFactors.erase 2
  let q := ∏ p ∈ s, p ^ n.factorization p
  have ha : a ≤ m := Nat.factorization_le_of_le_pow hnm
  have he : 2^a * q = n := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    change 2^a * q = ∏ p ∈ n.primeFactors, p^n.factorization p
    by_cases h2 : 2 ∈ n.primeFactors
    · exact Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h2
    · have hzero : a = 0 := Finsupp.notMem_support_iff.mp h2
      simp [q,s,hzero,Finset.erase_eq_of_notMem h2]
  have hq : 0 < q := Finset.prod_pos (fun p hp => Nat.pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos)
  have hqm : q ≤ 2^(m-a) := by
    apply Nat.le_of_mul_le_mul_left (c := 2^a) _ (Nat.pow_pos (by decide : 0 < 2))
    rw [he, ← pow_add, Nat.add_sub_of_le ha]
    exact hnm
  have split : ∏ p ∈ n.primeFactors, g (p^n.factorization p) ≤
      g (2^a) * ∏ p ∈ s, g (p^n.factorization p) := by
    by_cases h2 : 2 ∈ n.primeFactors
    · exact (Finset.mul_prod_erase _ (fun p => g (p ^ n.factorization p)) h2).ge
    · have hpos := q92 (Nat.pow_pos (by decide : 0 < 2) (n := a))
      simpa [s,Finset.erase_eq_of_notMem h2] using
        (Nat.mul_le_mul_right (∏ p ∈ n.primeFactors, g (p ^ n.factorization p))
          (show 1 ≤ g (2^a) from hpos))
  have hbound (p : ℕ) (hp : p ∈ s) :
      g (p^n.factorization p)^6 ≤ (p^n.factorization p)^(K^2) := by
    let k := n.factorization p
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hge : 3 ≤ p := by
      have := Finset.ne_of_mem_erase hp
      have := hpr.two_le
      omega
    have hd : p^k ∣ q := Finset.dvd_prod_of_mem (fun z => z ^ n.factorization z) hp
    have hslope := Erdos1160Enumeration.odd_power_exponent hge ((Nat.le_of_dvd hq hd).trans hqm)
    have hk : k ≤ K := by dsimp [K]; omega
    calc
      _ ≤ p^(k^3) := Erdos1160.CentralLifts.prime_power_upper hpr k
      _ = (p^k)^(k^2) := by rw [← Nat.pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos hpr.pos) (Nat.pow_le_pow_left hk 2)
  calc
    _ ≤ (g (2^a) * ∏ p ∈ s, g (p^n.factorization p))^6 :=
      Nat.pow_le_pow_left ((q18 n).trans split) 6
    _ = g (2^a)^6 * ∏ p ∈ s, g (p^n.factorization p)^6 := by rw [mul_pow, Finset.prod_pow]
    _ ≤ g (2^a)^6 * ∏ p ∈ s, (p^n.factorization p)^(K^2) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' hbound)
    _ = g (2^a)^6 * q^(K^2) := by rw [Finset.prod_pow]
    _ ≤ g (2^a)^6 * (2^(m-a))^(K^2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqm _)
    _ = _ := by rw [← Nat.pow_mul]

end Erdos1160.NilpotentCounts

end

/- PresentationCount -/
section

/-!
Counting abstract groups using marked presentations. A finite family may
contain several isomorphic groups. If an isomorphism preserving all marks
determines the parameter, each class has at most as many parameters as
there are ordered tuples of marks in one representative.
-/

namespace Erdos1160.PresentationCount

open CategoryTheory

/-- Count by the fibers of a map between finite types. -/
theorem q3 {A B : Type*} [Finite A] [Finite B] (f : A → B)
    (M : ℕ) (h : ∀ b : B, Nat.card {a : A // f a = b} ≤ M) :
    Nat.card A ≤ Nat.card B * M := by
  classical
  let : Fintype B := Fintype.ofFinite B
  calc
    Nat.card A = ∑ b : B, Nat.card {a : A // f a = b} := by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
    _ ≤ ∑ _b : B, M := Finset.sum_le_sum (fun b _ => h b)
    _ = Nat.card B * M := by simp [Nat.card_eq_fintype_card]

end Erdos1160.PresentationCount

end

/- RelativeCodes -/
section

namespace Erdos1160.PresentationCount

open CategoryTheory

/-- If comparisons with one fixed representative have finite codes, and a
code determines the source parameter, the number of isomorphic parameters
in each class is at most the size of the code space. -/
theorem q1 {A C : Type*} [Finite A] [Finite C] {n : ℕ}
    (X : A → FiniteGrp.{0}) (hN : ∀ a, Nat.card (X a) = n)
    (code : ∀ a b : A, (X a ≃* X b) → C)
    (sep : ∀ (a b r : A) (e : X a ≃* X r) (f : X b ≃* X r),
      code a r e = code b r f → a = b) :
    Nat.card A ≤ Erdos1160.g n * Nat.card C := by
  classical
  let classOf (a : A) : Tables.q47 n := ⟨Quotient.mk _ (X a), X a, hN a, rfl⟩
  let : Finite (Tables.q47 n) := (Tables.q17 n).to_subtype
  apply q3 classOf (Nat.card C)
  intro c
  let F := {a : A // classOf a = c}
  by_cases hn : Nonempty F
  · let r := Classical.choice hn
    have sameClass (a : F) : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (X a.val)
        = Quotient.mk _ (X r.val) :=
      congrArg Subtype.val (a.property.trans r.property.symm)
    let transport (a : F) : X a.val ≃* X r.val :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso
        (Classical.choice (Quotient.exact (sameClass a)))).groupIsoToMulEquiv
    let encode (a : F) : C := code a.val r.val (transport a)
    exact Nat.card_le_card_of_injective encode (fun {a b} h =>
      Subtype.ext (sep a.val b.val r.val (transport a) (transport b) h))
  · have empty : IsEmpty F := not_nonempty_iff.mp hn
    change Nat.card F ≤ Nat.card C
    simp

end Erdos1160.PresentationCount

end

/- BilinearExtension -/
section

namespace Erdos1160Growth

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The central extension built from an arbitrary biadditive map, with two visible coordinates. -/
structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W

namespace BilinearExtension

variable {B : V →+ V →+ W}

theorem ext {x y : BilinearExtension B} (hb : x.base = y.base)
    (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  congr

instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩

@[simp] theorem q77 (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem q74 (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem q83 (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem q72 (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem q78 : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem q66 : (1 : BilinearExtension B).fiber = 0 := rfl

instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp

def projection (B : V →+ V →+ W) : BilinearExtension B →* Multiplicative V where
  toFun x := Multiplicative.ofAdd x.base
  map_mul' _ _ := rfl
  map_one' := rfl

def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]

open scoped commutatorElement

theorem q19 (x y : BilinearExtension B) :
    ⁅x, y⁆ = ⟨0, B x.base y.base - B y.base x.base⟩ := by
  rw [commutatorElement_def]
  apply BilinearExtension.ext <;> simp [map_add, map_neg]
  abel

variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}

end BilinearExtension

end Erdos1160Growth

end

/- SharpFamily -/
section

open scoped BigOperators commutatorElement

namespace Erdos1160Growth.SharpFamily

abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev q94 (d s : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin (d-s)
abbrev q88 (d s : ℕ) := q94 d s → V s

variable {d s : ℕ}

def basis {k : ℕ} (i : Fin k) : V k := Pi.single i 1

def entry (t : q88 d s) (i j : Fin d) : V s :=
  if h : j < i then t (.inl ⟨i, ⟨j.val,h⟩⟩)
  else if i = j then
    if hl : i.val < s then basis ⟨i.val, hl⟩
    else t (.inr ⟨i.val - s, by have := i.isLt; omega⟩)
  else 0

theorem q52 {t : q88 d s} (i : Fin s) (hs : s ≤ d) :
    entry t (Fin.castLE hs i) (Fin.castLE hs i) = basis i := by
  simp [entry, i.isLt]

theorem q55 {t : q88 d s} {i j : Fin d} (h : i < j) : entry t i j = 0 := by
  simp [entry, not_lt_of_ge (le_of_lt h), ne_of_lt h]

theorem q36 {t u : q88 d s} (h : ∀ i j, entry t i j = entry u i j) : t = u := by
  funext k
  rcases k with ⟨i,j⟩ | k
  · let j' : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hj : j' < i := j.isLt
    simpa [entry,hj,j'] using h i j'
  · have hk : s + k.val < d := by have := k.isLt; omega
    let i : Fin d := ⟨s + k.val, hk⟩
    have hi : ¬ i.val < s := by simp [i]
    simpa [entry,hi,i] using h i i

def form (t : q88 d s) : V d →+ V d →+ V s where
  toFun a :=
    { toFun := fun b k => ∑ i, ∑ j, a i * b j * entry t i j k
      map_zero' := by funext k; simp
      map_add' := by
        intro b c
        funext k
        simp [mul_add, add_mul, Finset.sum_add_distrib] }
  map_zero' := by ext b k; simp
  map_add' := by
    intro a b
    ext c k
    simp [add_mul, Finset.sum_add_distrib]

abbrev G (t : q88 d s) := BilinearExtension (form t)

def gen (t : q88 d s) (i : Fin d) : G t := ⟨basis i, 0⟩
def Z (t : q88 d s) (z : V s) : G t := ⟨0, z⟩

lemma q60 (t : q88 d s) (i j : Fin d) :
    form t (basis i) (basis j) = entry t i j := by
  funext k
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b k) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem q56 {k : ℕ} (v : V k) : v + v = 0 := by
  funext j
  exact (show ∀ x : ZMod 2, x + x = 0 by decide) (v j)

theorem q86 (t : q88 d s) (i : Fin d) : gen t i * gen t i = Z t (entry t i i) := by
  apply BilinearExtension.ext
  · exact q56 (basis i)
  · change 0 + 0 + form t (basis i) (basis i) = entry t i i
    rw [zero_add, zero_add, q60]

theorem q76 (t : q88 d s) (i j : Fin d) (h : j < i) :
    ⁅gen t i, gen t j⁆ = Z t (entry t i j) := by
  rw [BilinearExtension.q19]
  apply BilinearExtension.ext
  · rfl
  · change form t (basis i) (basis j) - form t (basis j) (basis i) = _
    rw [q60, q60, q55 h, sub_zero]
    rfl

theorem q57 (t : q88 d s) : Function.Injective (Z t) :=
  fun _ _ h => congrArg BilinearExtension.fiber h

theorem q89 (t : q88 d s) (u v : V s) : Z t (u + v) = Z t u * Z t v := by
  apply BilinearExtension.ext <;> simp [Z]

end Erdos1160Growth.SharpFamily

end

/- SharpAux -/
section

namespace Erdos1160Growth.BilinearExtension

open scoped commutatorElement

private theorem q14 {s : ℕ} (w : Fin s → ZMod 2) : w+w = 0 := by
  funext i
  have h : ∀ z : ZMod 2, z+z = 0 := by decide
  exact h (w i)

theorem lift_square_eq_of_base_eq {V : Type*} [AddCommGroup V] {s : ℕ}
    {B : V →+ V →+ (Fin s → ZMod 2)} {a b : BilinearExtension B} (h : a.base = b.base) :
    a * a = b * b := by
  apply BilinearExtension.ext
  · simp only [q77, h]
  · simp only [q74, q14, zero_add, h]

theorem lift_commutator_eq_of_base_eq {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    {B : V →+ V →+ W} {a b c d : BilinearExtension B}
    (hac : a.base = c.base) (hbd : b.base = d.base) :
    ⁅a,b⁆ = ⁅c,d⁆ := by
  rw [q19, q19, hac, hbd]

end Erdos1160Growth.BilinearExtension

end

/- SharpRecovery -/
section

namespace Erdos1160Growth.SharpFamily

open scoped commutatorElement

variable {d s : ℕ}

/-- Two homomorphisms from different presentations that agree on all coordinate fibers
agree on every element of the common central vector space. -/
theorem q54 {R : Type*} [Group R] {t u : q88 d s}
    (e : G t →* R) (f : G u →* R)
    (h : ∀ i : Fin s, e (Z t (basis i)) = f (Z u (basis i))) (w : V s) :
    e (Z t w) = f (Z u w) := by
  have hz : e (Z t 0) = f (Z u 0) := e.map_one.trans f.map_one.symm
  induction w using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb => rw [q89, q89, map_mul, map_mul, ha, hb]
  | single i x =>
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact h i

/-- Projecting the images of the d generators into the elementary abelian quotient
gives a complete code for presentations mapping isomorphically into one fixed target. -/
theorem q5 (hs : s ≤ d) (t u r : q88 d s)
    (e : G t ≃* G r) (f : G u ≃* G r)
    (h : ∀ i : Fin d, (e (gen t i)).base = (f (gen u i)).base) : t = u := by
  have hsquare (i : Fin d) : e (Z t (entry t i i)) = f (Z u (entry u i i)) := by
    rw [← q86, ← q86, map_mul, map_mul]
    exact BilinearExtension.lift_square_eq_of_base_eq (h i)
  have hfix (i : Fin s) : e (Z t (basis i)) = f (Z u (basis i)) := by
    simpa only [q52 i hs] using hsquare (Fin.castLE hs i)
  have recover {v w : V s} (hv : e (Z t v) = f (Z u w)) : v = w := by
    have hsame := q54 e.toMonoidHom f.toMonoidHom hfix v
    exact q57 u (f.injective (hsame.symm.trans hv))
  apply q36
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [q55 hij, q55 hij]
  · exact recover (hsquare i)
  · apply recover
    rw [← q76 t i j hji, ← q76 u i j hji, map_commutatorElement, map_commutatorElement]
    exact BilinearExtension.lift_commutator_eq_of_base_eq (h i) (h j)

end Erdos1160Growth.SharpFamily

end

/- SharpSlots -/
section

namespace Erdos1160Growth.SharpFamily

theorem q30 (d : ℕ) :
    Nat.card ((i : Fin d) × Fin i.val) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)

end Erdos1160Growth.SharpFamily

end

/- SharpCount -/
section

namespace Erdos1160Growth.SharpFamily

private instance {d s : ℕ} (t : q88 d s) : Finite (G t) :=
  Finite.of_equiv _ (BilinearExtension.coordinateEquiv (form t)).symm

private def bundled {d s : ℕ} (t : q88 d s) : FiniteGrp.{0} := FiniteGrp.of (G t)

private theorem q44 {d s : ℕ} (t : q88 d s) : Nat.card (bundled t) = 2 ^ (d+s) := by
  change Nat.card (BilinearExtension (form t)) = _
  rw [BilinearExtension.card]
  simp only [V, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]

theorem q37 {d s : ℕ} (hs : s ≤ d) :
    Nat.card (q88 d s) = 2 ^ (s * (d * (d - 1) / 2 + d - s)) := by
  change Nat.card (q94 d s → Fin s → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  unfold q94
  rw [Nat.card_sum, q30, Nat.card_fin]
  have h : d * (d - 1) / 2 + (d - s) = d * (d - 1) / 2 + d - s := by omega
  rw [h]

/-- Lower bound from the explicit family with s diagonal squares fixed to a
fiber basis. A comparison with a representative needs only d base vectors
of d bits each. -/
theorem q7 {d s : ℕ} (hs : s ≤ d) :
    2 ^ (s * (d * (d - 1) / 2 + d - s)) ≤
      Erdos1160.g (2 ^ (d+s)) * 2 ^ (d*d) := by
  let code (a r : q88 d s) (e : bundled a ≃* bundled r) (i : Fin d) : V d :=
    (e (gen a i) : G r).base
  have sep (a b r : q88 d s) (e : bundled a ≃* bundled r) (f : bundled b ≃* bundled r)
      (h : code a r e = code b r f) : a = b :=
    q5 hs a b r e f (congrFun h)
  have h := Erdos1160.PresentationCount.q1 bundled q44 code sep
  rw [q37 hs] at h
  change _ ≤ _ * Nat.card (Fin d → Fin d → ZMod 2) at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

end Erdos1160Growth.SharpFamily

end

/- SharpAllOrders -/
section

namespace Erdos1160Growth.SharpFamily

private theorem q34 (m d s : ℕ) (hs : s ≤ d) (horder : d+s=m)
    (hexp : 2*m^3 + (d*d)*27 ≤ (s*(d*(d-1)/2+d-s))*27 + 12*m^2) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  have count := Nat.pow_le_pow_left (q7 hs) 27
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, horder] at count
  apply Nat.le_of_mul_le_mul_right (c := 2^((d*d)*27)) _ (Nat.pow_pos (by decide))
  calc
    2^(2*m^3) * 2^((d*d)*27) = 2^(2*m^3+(d*d)*27) := (pow_add _ _ _).symm
    _ ≤ 2^((s*(d*(d-1)/2+d-s))*27+12*m^2) := Nat.pow_le_pow_right (by decide) hexp
    _ = _ := pow_add _ _ _
    _ ≤ (Erdos1160.g (2^m)^27 * 2^((d*d)*27)) * 2^(12*m^2) :=
      Nat.mul_le_mul_right _ count
    _ = _ := Nat.mul_right_comm _ _ _

private theorem q43 (u : ℕ) :
    (2*u)*(2*u-1)/2 = u*(2*u-1) := by
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

private theorem q48 (u : ℕ) :
    (2*u+1)*(2*u+1-1)/2 = (2*u+1)*u := by
  have h : 2*u+1-1 = 2*u := by omega
  rw [h, show (2*u+1)*(2*u) = (2*u+1)*u*2 by ring, Nat.mul_div_cancel _ (by decide)]

/-- The sharp cubic and quadratic terms of Higman's lower bound, with all denominators
cleared and a single estimate valid in each of the three residue classes. -/
theorem higman_lower_all (m : ℕ) (hm : 3 ≤ m) :
    2^(2*m^3) ≤ Erdos1160.g (2^m)^27 * 2^(12*m^2) := by
  let k := m/3-1
  have cases_m : m=3*(k+1) ∨ m=3*(k+1)+1 ∨ m=3*(k+1)+2 := by
    dsimp [k]
    omega
  have even_pred : 2*(k+1)-1 = 2*k+1 := by omega
  rcases cases_m with h | h | h
  · apply q34 m (2*(k+1)) (k+1) (by omega) (by omega)
    rw [h, q43, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+1) = (k+1)*(2*k+1)+(k+1) := by omega
    rw [sub_id]
    exact le_of_eq (by ring)
  · apply q34 m (2*(k+1)) (k+2) (by omega) (by omega)
    rw [h, q43, even_pred]
    have sub_id : (k+1)*(2*k+1)+2*(k+1)-(k+2) = (k+1)*(2*k+1)+k := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 27*k+10)
    ring
  · apply q34 m (2*(k+1)+1) (k+2) (by omega) (by omega)
    rw [h, q48]
    have sub_id : (2*(k+1)+1)*(k+1)+(2*(k+1)+1)-(k+2) =
        (2*(k+1)+1)*(k+1)+(k+1) := by omega
    rw [sub_id]
    apply Nat.le.intro (k := 18*k+23)
    ring

end Erdos1160Growth.SharpFamily

end

/- Cancellation -/
section

namespace Erdos1160.Cancellation

abbrev C₂ := Multiplicative (Fin 2)

lemma q70 (x : C₂) : x*x=1 := by
  have h : ∀ t : C₂, t * t = 1 := by decide
  exact h x

lemma q41 (f : C₂ →* C₂) : (∀ x, f x = x) ∨ (∀ x, f x = 1) := by
  let t : C₂ := Multiplicative.ofAdd 1
  have exhaust : ∀ x : C₂, x = 1 ∨ x = t := by decide
  rcases exhaust (f t) with ht | ht
  · right
    intro x
    rcases exhaust x with rfl | rfl
    · exact map_one _
    · exact ht
  · left
    intro x
    rcases exhaust x with rfl | rfl
    · exact map_one _
    · exact ht

lemma q64 {K : Type*} [Group K] {x y u v : K} (h : Commute y u) :
    (x*y)*(u*v) = (x*u)*(y*v) := by
  calc
    _ = x * ((y*u)*v) := by simp [mul_assoc]
    _ = x * ((u*y)*v) := by rw [h.eq]
    _ = _ := by simp [mul_assoc]

def pairMul {A K : Type*} [Group A] [Group K] (f g : A →* K)
    (hc : ∀ x y, Commute (g x) (f y)) : A →* K where
  toFun x := f x * g x
  map_one' := by simp
  map_mul' x y := by simpa only [map_mul] using (q64 (x := f x) (v := g y) (hc x y)).symm

lemma q38 {K : Type*} [Group K] (p q : K →* C₂) (s t : C₂ →* K)
    (hs : ∀ x, p (s x) = x) (ht : ∀ x, q (t x) = x)
    (sc : ∀ x k, Commute (s x) k) (tc : ∀ x k, Commute (t x) k) :
    ∃ u : C₂ →* K, (∀ x, p (u x) = x) ∧ (∀ x, q (u x) = x) ∧ (∀ x k, Commute (u x) k) := by
  rcases q41 (q.comp s) with h | h
  · exact ⟨s,hs,h,sc⟩
  rcases q41 (p.comp t) with j | j
  · exact ⟨t,j,ht,tc⟩
  refine ⟨pairMul s t (fun x y => tc x (s y)), ?_, ?_, ?_⟩
  · intro x
    change p (s x * t x) = x
    have htx : p (t x) = 1 := j x
    simp [hs, htx]
  · intro x
    change q (s x * t x) = x
    have hsx : q (s x) = 1 := h x
    simp [ht, hsx]
  · intro x k
    exact (sc x k).mul_left (tc x k)

def project {K : Type*} [Group K] (p : K →* C₂) (s : C₂ →* K)
    (sc : ∀ x k, Commute (s x) k) : K →* K :=
  pairMul (MonoidHom.id K) (s.comp p) (fun x y => sc (p x) y)

lemma q53 {K : Type*} [Group K] (p : K →* C₂) (s : C₂ →* K)
    (hs : ∀ x, p (s x) = x) (sc : ∀ x k, Commute (s x) k) (x : K) :
    project p s sc x ∈ p.ker := by
  change p (x * s (p x)) = 1
  rw [map_mul, hs, q70]

lemma q20 {K : Type*} [Group K] (p q : K →* C₂) (s : C₂ →* K)
    (hp : ∀ x, p (s x) = x) (sc : ∀ x k, Commute (s x) k) (x : K) (hx : p x = 1) :
    project p s sc (project q s sc x) = x := by
  change (x * s (q x)) * s (p (x * s (q x))) = x
  rw [map_mul, hx, one_mul, hp, mul_assoc, ← map_mul, q70, map_one, mul_one]

def kernelEquiv {K : Type*} [Group K] (p q : K →* C₂) (s : C₂ →* K)
    (hp : ∀ x, p (s x) = x) (hq : ∀ x, q (s x) = x) (sc : ∀ x k, Commute (s x) k) :
    p.ker ≃* q.ker where
  toFun x := ⟨project q s sc x, q53 q s hq sc x⟩
  invFun y := ⟨project p s sc y, q53 p s hp sc y⟩
  left_inv x := Subtype.ext (q20 p q s hp sc x x.property)
  right_inv y := Subtype.ext (q20 q p s hq sc y y.property)
  map_mul' x y := Subtype.ext (map_mul (project q s sc) x.val y.val)

def factorKernel {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) :
    H ≃* ((MonoidHom.snd H C₂).comp e.toMonoidHom).ker where
  toFun h := ⟨e.symm (h,1), by change (e (e.symm (h,1))).2 = 1; simp⟩
  invFun x := (e x.val).1
  left_inv h := by simp
  right_inv x := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl x.property.symm
  map_mul' h k := by
    apply Subtype.ext
    exact map_mul e.symm (h,1) (k,1)

def sectionOfEquiv {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) : C₂ →* K :=
  e.symm.toMonoidHom.comp (MonoidHom.inr H C₂)

lemma q13 {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) (z : C₂) :
    ((MonoidHom.snd H C₂).comp e.toMonoidHom) (sectionOfEquiv e z) = z := by
  change (e (e.symm (1,z))).2 = z
  simp

lemma q2 {K H : Type*} [Group K] [Group H] (e : K ≃* H × C₂) (z : C₂) (k : K) :
    Commute (sectionOfEquiv e z) k := by
  apply e.injective
  change e (e.symm (1,z) * k) = e (k * e.symm (1,z))
  simp only [map_mul, e.apply_symm_apply]
  apply Prod.ext
  · simp
  · simp [mul_comm]

theorem q71 {G H : Type*} [Group G] [Group H] (e : G × C₂ ≃* H × C₂) :
    Nonempty (G ≃* H) := by
  let i := MulEquiv.refl (G × C₂)
  let p := (MonoidHom.snd G C₂).comp i.toMonoidHom
  let q := (MonoidHom.snd H C₂).comp e.toMonoidHom
  obtain ⟨s,hp,hq,hc⟩ := q38 p q (sectionOfEquiv i) (sectionOfEquiv e)
    (q13 i) (q13 e)
    (q2 i) (q2 e)
  exact ⟨((factorKernel i).trans (kernelEquiv p q s hp hq hc)).trans (factorKernel e).symm⟩

end Erdos1160.Cancellation

end

/- Monotonicity -/
section

namespace Erdos1160.Cancellation

open CategoryTheory
open Erdos1160.Tables

abbrev q62 := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def withC2 (G : FiniteGrp.{0}) : FiniteGrp.{0} := FiniteGrp.of (G × C₂)

def doubleClass : q62 → q62 :=
  Quotient.map withC2 (by
    rintro G H ⟨i⟩
    let e : G ≃* H := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    let f : withC2 G ≃* withC2 H := e.prodCongr (MulEquiv.refl C₂)
    exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩)

lemma q9 : Function.Injective doubleClass := by
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ G H =>
    intro h
    obtain ⟨i⟩ := Quotient.exact (show Quotient.mk _ (withC2 G) = Quotient.mk _ (withC2 H) from h)
    let f : G × C₂ ≃* H × C₂ := ((inducedFunctor FiniteGrp.toGrp).mapIso i).groupIsoToMulEquiv
    obtain ⟨e⟩ := q71 f
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

lemma q27 (n : ℕ) : Set.MapsTo doubleClass (q47 n) (q47 (n * 2)) := by
  rintro _ ⟨G,hG,rfl⟩
  refine ⟨withC2 G, ?_, rfl⟩
  change Nat.card (G × C₂) = n * 2
  rw [Nat.card_prod, show Nat.card G = n from hG]
  exact congrArg (n * ·) (Nat.card_fin 2)

theorem q45 (n : ℕ) : g n ≤ g (n * 2) :=
  Set.ncard_le_ncard_of_injOn doubleClass (q27 n)
    (Set.injOn_of_injective q9) (q17 _)

theorem g_two_pow_mono (m : ℕ) : g (2 ^ m) ≤ g (2 ^ (m + 1)) := by
  simpa only [pow_succ] using q45 (2 ^ m)

end Erdos1160.Cancellation

end

/- NilpotentViaProducts -/
section

namespace Erdos1160.DirectFactors

open Filter NilpotentCounts

private theorem q82 {t : ℕ} (ht : 1000 ≤ t) :
    2^(t*(7*t/11)^2) ≤ g (2^(t-2))^6 := by
  let k := 7*t/11
  have hk : 11*k ≤ 7*t := by dsimp [k]; omega
  have cub : 27*(t*k^2) ≤ 11*t^3 := by
    have h := Nat.mul_le_mul_left t (Nat.mul_le_mul hk hk)
    nlinarith only [h]
  have margin : 11*t^3 + 72*(t-2)^2 ≤ 12*(t-2)^3 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 1000+u-2=998+u by omega]
    ring_nf
    omega
  let r := t-2
  let y := g (2^r)
  have lower := Erdos1160Growth.SharpFamily.higman_lower_all r (by dsimp [r]; omega)
  have raised : (2:ℕ)^(12*r^3) ≤ y^(6*27)*2^(72*r^2) := by
    have p := Nat.pow_le_pow_left lower 6
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at p
    convert p using 2 <;> ring
  have cap : (2:ℕ)^(27*(t*k^2))*2^(72*r^2) ≤ y^(6*27)*2^(72*r^2) := by
    rw [←Nat.pow_add]
    apply le_trans _ raised
    apply Nat.pow_le_pow_right (by decide)
    dsimp [r]
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  change ((2:ℕ)^(t*k^2))^27 ≤ (y^6)^27
  rw [←Nat.pow_mul, ←Nat.pow_mul, Nat.mul_comm (t*k^2)]
  exact Nat.le_of_mul_le_mul_right cap (by positivity)

/-- There is one threshold for every mixed order below the cutoff. -/
theorem q15 :
    ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2^m), (¬ ∃ k : ℕ, n=2^k) →
      (q21 n).ncard ≤ 2^(m-2)*g (2^(m-2)) := by
  refine eventually_atTop.mpr ⟨1000000002, ?_⟩
  intro m hm n hn hmix
  obtain ⟨hpos,hlt⟩ := Finset.mem_Ico.mp hn
  let a := n.factorization 2
  let t := m-a
  have ham : a ≤ m := Nat.factorization_le_of_le_pow hlt.le
  have hsum : a+t=m := by dsimp [t]; omega
  obtain ⟨q,hq⟩ := Nat.ordProj_dvd n 2
  change n = 2^a*q at hq
  have hq' : 2 ≤ q := by
    by_contra! h
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp [hq] at hpos
    · exact hmix ⟨a,by simpa using hq⟩
  have ha : 2^(a+1) ≤ n := by rw [hq,Nat.pow_succ]; exact Nat.mul_le_mul_left _ hq'
  have ha' := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.trans_lt hlt)
  have h := q8 hpos hlt.le
  change (q21 n).ncard^6 ≤ g (2^a)^6 * 2^(t*(7*t/11)^2) at h
  by_cases ht : 1000 ≤ t
  · have hxy : (q21 n).ncard ≤ g (2^a)*g (2^(t-2)) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      rw [Nat.mul_pow]
      exact h.trans (Nat.mul_le_mul_left _ (q82 ht))
    have eq : 2^a*2^(t-2) = 2^(m-2) := by rw [←Nat.pow_add, show a+(t-2)=m-2 by omega]
    exact hxy.trans (eq ▸ q46 (2^a) (2^(t-2)))
  · have ht' : t ≤ 1000 := by omega
    have hk : 7*t/11 ≤ 1000 := by omega
    have exp : t*(7*t/11)^2 ≤ 6*(m-2) := by
      have b := Nat.mul_le_mul ht' (Nat.pow_le_pow_left hk 2)
      omega
    have mono := monotone_nat_of_le_succ Cancellation.g_two_pow_mono
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    apply h.trans
    rw [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm (m-2) 6, Nat.mul_comm (2^_)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (mono (show a ≤ m-2 by omega)) 6)
      (Nat.pow_le_pow_right (by decide) exp)

theorem nested_leaf :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1.H2 := by
  filter_upwards [q15] with m h
  exact fun n hn hmix _ => h n hn hmix


end Erdos1160.DirectFactors

end

/-- The remaining large two-part range of the nilpotent step in reduction 7374. -/
theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H2_R1.H2 :=
  Erdos1160.DirectFactors.nested_leaf
