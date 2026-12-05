import OMAStatements.S_mo_247916


namespace BooleanHeisenberg
noncomputable section
open Equiv

abbrev Space (B : Type*) := (B → ZMod 3) × ZMod 3
abbrev Letters (B : Type*) := (Space B ⊕ Space B) ⊕ Fin 5
abbrev T (B : Type*) [Fintype B] [DecidableEq B] := ↥(alternatingGroup (Letters B))

private lemma letters_card (B : Type*) [Fintype B] : 5 ≤ Nat.card (Letters B) := by
  classical
  simp [Letters, Nat.card_eq_fintype_card]

lemma simple (B : Type*) [Fintype B] [DecidableEq B] : IsSimpleGroup (T B) :=
  alternatingGroup.isSimpleGroup (letters_card B)

lemma perfect (B : Type*) [Fintype B] [DecidableEq B] : Group.IsPerfect (T B) :=
  ⟨commutator_alternatingGroup_eq_top (letters_card B)⟩

lemma nonabelian (B : Type*) [Fintype B] [DecidableEq B] : ¬ IsMulCommutative (T B) := by
  let := simple B
  let := perfect B
  exact Group.IsPerfect.not_isMulCommutative _

variable {B C : Type*} [Fintype B] [DecidableEq B]

private def liftPerm : Perm (Space B) →* T B where
  toFun f := ⟨Perm.sumCongr (Perm.sumCongr f f) (1 : Perm (Fin 5)), by
    simp [Perm.mem_alternatingGroup, Perm.sign_sumCongr, Int.units_mul_self]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

private lemma liftPerm_inj : Function.Injective (liftPerm (B := B)) := by
  intro f g he
  apply Equiv.ext
  intro x
  have hx := congrArg (fun z : T B => z.val (Sum.inl (Sum.inl x))) he
  exact Sum.inl.inj (Sum.inl.inj hx)

private def central (B : Type*) (a : ZMod 3) : Perm (Space B) where
  toFun z := (z.1, z.2 + a)
  invFun z := (z.1, z.2 - a)
  left_inv z := by simp
  right_inv z := by simp

private def shear (b : B) : Perm (Space B) where
  toFun z := (z.1, z.2 + z.1 b)
  invFun z := (z.1, z.2 - z.1 b)
  left_inv z := by simp
  right_inv z := by simp

private def shift (u : B → C → ZMod 3) (c : C) : Perm (Space B) where
  toFun z := (fun b => z.1 b + u b c, z.2)
  invFun z := (fun b => z.1 b - u b c, z.2)
  left_inv z := by simp
  right_inv z := by simp

def chi (B : Type*) [Fintype B] [DecidableEq B] (a : ZMod 3) : T B := liftPerm (central B a)
def W (b : B) : T B := liftPerm (shear b)
def Y (u : B → C → ZMod 3) (c : C) : T B := liftPerm (shift u c)

lemma chi_zero (B : Type*) [Fintype B] [DecidableEq B] : chi B 0 = 1 := by
  unfold chi
  rw [show central B 0 = 1 by ext z <;> simp [central], map_one]

lemma chi_inj (B : Type*) [Fintype B] [DecidableEq B] : Function.Injective (chi B) := by
  intro a b he
  have h := liftPerm_inj he
  simpa [central] using congrArg (fun f : Perm (Space B) => (f (0,0)).2) h

lemma chi_add (B : Type*) [Fintype B] [DecidableEq B] (a b : ZMod 3) :
    chi B (a+b) = chi B a * chi B b := by
  unfold chi
  rw [← map_mul]
  congr 1
  apply Equiv.ext
  rintro ⟨z,t⟩
  change (z,t+(a+b)) = (z,t+b+a)
  congr 1
  abel

lemma chi_comm_W (a : ZMod 3) (b : B) : Commute (chi B a) (W b) := by
  apply Commute.map (f := liftPerm)
  change central B a * shear b = shear b * central B a
  apply Equiv.ext
  rintro ⟨z,t⟩
  change (z,t+z b+a) = (z,t+a+z b)
  congr 1
  abel

lemma chi_comm_Y (a : ZMod 3) (u : B → C → ZMod 3) (c : C) : Commute (chi B a) (Y u c) := by
  apply Commute.map (f := liftPerm)
  rfl

lemma edge (u : B → C → ZMod 3) (b : B) (c : C) :
    W b * Y u c = chi B (u b c) * Y u c * W b := by
  unfold W Y chi
  simp only [← map_mul]
  congr 1
  apply Equiv.ext
  rintro ⟨z,t⟩
  change ((fun i => z i + u i c),t+(z b+u b c)) = ((fun i => z i + u i c),t+z b+u b c)
  rw [add_assoc]

end
end BooleanHeisenberg


namespace BooleanWreath
open SemidirectProduct
open scoped Pointwise

variable {N P : Type*} [Group N] [Group P] (φ : P →* MulAut N)

def Stable (L : Subgroup N) : Prop :=
  ∀ (p : P) (n : N), n ∈ L → φ p n ∈ L

def extend (L : Subgroup N) (hL : Stable φ L) : Subgroup (N ⋊[φ] P) where
  carrier := {x | x.left ∈ L}
  one_mem' := L.one_mem
  mul_mem' {a b} ha hb := L.mul_mem ha (hL a.right b.left hb)
  inv_mem' {a} ha := hL a.right⁻¹ a.left⁻¹ (L.inv_mem ha)

theorem mem_extend {L : Subgroup N} {hL : Stable φ L} {x : N ⋊[φ] P} :
    x ∈ extend φ L hL ↔ x.left ∈ L := Iff.rfl

def base (K : Subgroup (N ⋊[φ] P)) : Subgroup N :=
  K.comap SemidirectProduct.inl

theorem base_extend (L : Subgroup N) (hL : Stable φ L) :
    base φ (extend φ L hL) = L := by
  ext n
  rfl

theorem inr_mem {D : Subgroup N} {hD : Stable φ D} {K : Subgroup (N ⋊[φ] P)}
    (hK : extend φ D hD ≤ K) (p : P) : SemidirectProduct.inr p ∈ K :=
  hK (show SemidirectProduct.inr p ∈ extend φ D hD from D.one_mem)

theorem stable_base {D : Subgroup N} {hD : Stable φ D} {K : Subgroup (N ⋊[φ] P)}
    (hK : extend φ D hD ≤ K) : Stable φ (base φ K) := by
  intro p n hn
  change (SemidirectProduct.inl (φ p n) : N ⋊[φ] P) ∈ K
  rw [SemidirectProduct.inl_aut]
  exact K.mul_mem (K.mul_mem (inr_mem φ hK p) hn) (inr_mem φ hK p⁻¹)

theorem mem_iff_left {D : Subgroup N} {hD : Stable φ D} {K : Subgroup (N ⋊[φ] P)}
    (hK : extend φ D hD ≤ K) (x : N ⋊[φ] P) : x ∈ K ↔ x.left ∈ base φ K := by
  constructor
  · intro hx
    have he : (SemidirectProduct.inl x.left : N ⋊[φ] P) = x * SemidirectProduct.inr x.right⁻¹ := by
      apply SemidirectProduct.ext <;> simp
    change SemidirectProduct.inl x.left ∈ K
    rw [he]
    exact K.mul_mem hx (inr_mem φ hK _)
  · intro hx
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact K.mul_mem hx (inr_mem φ hK _)

theorem extend_base {D : Subgroup N} {hD : Stable φ D} {K : Subgroup (N ⋊[φ] P)}
    (hK : extend φ D hD ≤ K) : extend φ (base φ K) (stable_base φ hK) = K := by
  ext x
  exact (mem_iff_left φ hK x).symm

def overgroupIso (D : Subgroup N) (hD : Stable φ D) :
    Set.Ici (extend φ D hD) ≃o {L : Subgroup N // D ≤ L ∧ Stable φ L} where
  toFun K := ⟨base φ K.val, fun {n} hn => K.property (show SemidirectProduct.inl n ∈ extend φ D hD from hn),
    stable_base φ K.property⟩
  invFun L := ⟨extend φ L.val L.property.2, fun {x} hx => L.property.1 (show x.left ∈ D from hx)⟩
  left_inv K := Subtype.ext (extend_base φ K.property)
  right_inv L := Subtype.ext (base_extend φ L.val L.property.2)
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      exact (mem_iff_left φ B.property x).mpr (h ((mem_iff_left φ A.property x).mp hx))
    · intro h n hn
      exact h hn

theorem mem_extend_mul_iff {A B : Subgroup N} (hA : Stable φ A) (hB : Stable φ B)
    (x : N ⋊[φ] P) :
    x ∈ (extend φ A hA : Set (N ⋊[φ] P)) * (extend φ B hB : Set (N ⋊[φ] P)) ↔
      x.left ∈ (A : Set N) * (B : Set N) := by
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    exact ⟨a.left,ha,φ a.right b.left,hB a.right b.left hb,congrArg SemidirectProduct.left hab⟩
  · rintro ⟨a,ha,b,hb,hab⟩
    refine ⟨⟨a,1⟩,ha,⟨b,x.right⟩,hb,?_⟩
    apply SemidirectProduct.ext <;> simp [hab]

theorem inl_mem_extend_mul_iff {A B : Subgroup N} (hA : Stable φ A) (hB : Stable φ B)
    (n : N) :
    SemidirectProduct.inl n ∈ (extend φ A hA : Set (N ⋊[φ] P)) * (extend φ B hB : Set (N ⋊[φ] P)) ↔
      n ∈ (A : Set N) * (B : Set N) :=
  mem_extend_mul_iff φ hA hB _

theorem lift_nonfactorable {A B C D E F : Subgroup N}
    (hA : Stable φ A) (hB : Stable φ B) (hC : Stable φ C)
    (hD : Stable φ D) (hE : Stable φ E) (hF : Stable φ F) (n : N)
    (hAB : n ∈ (A : Set N) * (B : Set N)) (hCD : n ∈ (C : Set N) * (D : Set N))
    (hEF : n ∉ (E : Set N) * (F : Set N)) :
    SemidirectProduct.inl n ∈ (extend φ A hA : Set (N ⋊[φ] P)) * (extend φ B hB : Set (N ⋊[φ] P)) ∧
    SemidirectProduct.inl n ∈ (extend φ C hC : Set (N ⋊[φ] P)) * (extend φ D hD : Set (N ⋊[φ] P)) ∧
    SemidirectProduct.inl n ∉ (extend φ E hE : Set (N ⋊[φ] P)) * (extend φ F hF : Set (N ⋊[φ] P)) :=
  ⟨(inl_mem_extend_mul_iff φ hA hB n).mpr hAB, (inl_mem_extend_mul_iff φ hC hD n).mpr hCD,
    fun h => hEF ((inl_mem_extend_mul_iff φ hE hF n).mp h)⟩

def permutationAction (Q Ω T : Type*) [Group Q] [MulAction Q Ω] [Group T] : Q →* MulAut (Ω → T) where
  toFun p :=
    { toFun := fun f i => f (p⁻¹ • i)
      invFun := fun f i => f (p • i)
      left_inv := by intro f; funext i; simp
      right_inv := by intro f; funext i; simp
      map_mul' := by intro f g; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext i
    change f ((1 : Q)⁻¹ • i) = f i
    simp
  map_mul' p q := by
    apply MulEquiv.ext
    intro f
    funext i
    change f ((p*q)⁻¹ • i) = f (q⁻¹ • (p⁻¹ • i))
    simp [mul_smul]

theorem permutationAction_apply {Q Ω T : Type*} [Group Q] [MulAction Q Ω] [Group T]
    (p : Q) (f : Ω → T) (i : Ω) :
    permutationAction Q Ω T p f i = f (p⁻¹ • i) := rfl

def diagonal (Ω T : Type*) [Group T] : Subgroup (Ω → T) where
  carrier := {f | ∃ t, f = fun _ => t}
  one_mem' := ⟨1,rfl⟩
  mul_mem' := by
    rintro f g ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,rfl⟩
  inv_mem' := by
    rintro f ⟨a,rfl⟩
    exact ⟨a⁻¹,rfl⟩

theorem mem_diagonal {Ω T : Type*} [Group T] (f : Ω → T) :
    f ∈ diagonal Ω T ↔ ∃ t, f = fun _ => t := Iff.rfl

theorem stable_diagonal (Q Ω T : Type*) [Group Q] [MulAction Q Ω] [Group T] :
    Stable (permutationAction Q Ω T) (diagonal Ω T) := by
  rintro p f ⟨t,rfl⟩
  exact ⟨t,rfl⟩

end BooleanWreath


namespace BoolInterval.Scott
open Subgroup
variable {Ω T : Type*} [Group T] [IsSimpleGroup T]

def evalAt (K : Subgroup (Ω → T)) (i : Ω) : K →* T where
  toFun f := f.val i
  map_one' := rfl
  map_mul' _ _ := rfl

def Agrees (K : Subgroup (Ω → T)) (i j : Ω) := ∀ f : K, f.val i = f.val j

variable (K : Subgroup (Ω → T)) (diag : ∀ t : T, (fun _ : Ω => t) ∈ K)
include diag

private theorem sepPair (i j : Ω) (h : ¬ Agrees K i j) :
    ((evalAt K j).ker).map (evalAt K i) = ⊤ := by
  classical
  have surj : Function.Surjective (evalAt K i) := fun t => ⟨⟨_, diag t⟩, rfl⟩
  have norm := Subgroup.Normal.map (inferInstance : (evalAt K j).ker.Normal) _ surj
  rcases norm.eq_bot_or_eq_top with hb | ht
  · apply False.elim
    apply h
    intro f
    let g : K := f * (⟨_,diag (f.val j)⟩ : K)⁻¹
    have hg : g ∈ (evalAt K j).ker := by
      change f.val j * (f.val j)⁻¹ = 1
      simp
    have hm : (evalAt K i) g ∈ ((evalAt K j).ker).map (evalAt K i) := ⟨g,hg,rfl⟩
    rw [hb, Subgroup.mem_bot] at hm
    change f.val i * (f.val j)⁻¹ = 1 at hm
    exact mul_inv_eq_one.mp hm
  · exact ht

private theorem sepFinite (hnc : ¬ IsMulCommutative T) (i : Ω) (s : Finset Ω)
    (hs : ∀ j ∈ s, ¬ Agrees K i j) :
    ∃ N : Subgroup K, N.Normal ∧ N.map (evalAt K i) = ⊤ ∧
      ∀ f ∈ N, ∀ j ∈ s, (evalAt K j) f = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, inferInstance, ?_, by simp⟩
    rw [← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top_of_surjective _ (fun t => ⟨⟨_,diag t⟩,rfl⟩)
  | @insert j s hj ih =>
    obtain ⟨N,hN,hi,hz⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    let _ : N.Normal := hN
    let M := (evalAt K j).ker
    let _ : M.Normal := (evalAt K j).normal_ker
    have hm : M.map (evalAt K i) = ⊤ := sepPair K diag i j (hs j (Finset.mem_insert_self _ _))
    have hc : ⁅(⊤ : Subgroup T), (⊤ : Subgroup T)⁆ = ⊤ := by
      rcases (Subgroup.commutator_normal (⊤ : Subgroup T) ⊤).eq_bot_or_eq_top with hh|hh
      · exact (hnc ((commutator_eq_bot_iff T).mp hh)).elim
      · exact hh
    refine ⟨N ⊓ M, inferInstance, top_unique ?_, ?_⟩
    · have hx : (⁅N,M⁆).map (evalAt K i) = ⊤ := by rw [Subgroup.map_commutator,hi,hm,hc]
      rw [← hx]
      exact Subgroup.map_mono (le_inf (Subgroup.commutator_le_left _ _) (Subgroup.commutator_le_right _ _))
    · intro f hf k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hf.2
      · exact hz f hf.1 k hk

theorem isolate [Finite Ω] (hnc : ¬ IsMulCommutative T) (i : Ω) (t : T) :
    ∃ f : K, f.val i = t ∧ ∀ j, ¬ Agrees K i j → f.val j = 1 := by
  classical
  let _ := Fintype.ofFinite Ω
  let s := Finset.univ.filter fun j => ¬ Agrees K i j
  obtain ⟨N,_,hmap,hz⟩ := sepFinite K diag hnc i s (fun j hj => (Finset.mem_filter.mp hj).2)
  have ht : t ∈ N.map (evalAt K i) := by rw [hmap]; exact Subgroup.mem_top _
  obtain ⟨f,hf,ht⟩ := ht
  exact ⟨f,ht,fun j hj => hz f hf j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

theorem rigidity [Finite Ω] (hnc : ¬ IsMulCommutative T) (f : Ω → T) :
    f ∈ K ↔ ∀ i j, Agrees K i j → f i = f j := by
  classical
  constructor
  · intro hf i j he
    exact he ⟨f,hf⟩
  · intro hf
    let _ := Fintype.ofFinite Ω
    have aux (s : Finset Ω) : ∃ x : K, ∀ j ∈ s, x.val j = f j := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1,by simp⟩
      | @insert i s _ ih =>
        obtain ⟨x,hx⟩ := ih
        obtain ⟨y,hy,hout⟩ := isolate K diag hnc i ((x.val i)⁻¹ * f i)
        refine ⟨x*y,?_⟩
        intro j hj
        change x.val j * y.val j = f j
        by_cases he : Agrees K i j
        · rw [← he x, ← he y, hy, ← hf i j he, mul_inv_cancel_left]
        · have hne : j ≠ i := by rintro rfl; exact he (fun _ => rfl)
          rw [hout j he, mul_one, hx j ((Finset.mem_insert.mp hj).resolve_left hne)]
    obtain ⟨x,hx⟩ := aux Finset.univ
    exact (funext (fun j => hx j (Finset.mem_univ j))) ▸ x.property

end BoolInterval.Scott

namespace BoolInterval.Scott

variable {Ω T P : Type*} [Group T] [IsSimpleGroup T] [Group P] [MulAction P Ω]

def kernelSetoid (K : Subgroup (Ω → T)) : Setoid Ω where
  r := Agrees K
  iseqv :=
    ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

def constBlocks (E : Setoid Ω) : Subgroup (Ω → T) where
  carrier := {f | ∀ i j, E i j → f i = f j}
  one_mem' := fun _ _ _ => rfl
  mul_mem' hx hy i j h := congrArg₂ (· * ·) (hx i j h) (hy i j h)
  inv_mem' hx i j h := congrArg (·⁻¹) (hx i j h)

theorem kernelSetoid_constBlocks (E : Setoid Ω) : kernelSetoid (constBlocks (T := T) E) = E := by
  classical
  ext i j
  constructor
  · intro h
    by_contra hn
    obtain ⟨t,ht⟩ := exists_ne (1:T)
    let f : Ω → T := fun k => if E i k then t else 1
    have hf : f ∈ constBlocks E := by
      intro u v huv
      have hiff : E i u ↔ E i v := ⟨fun hu => E.trans hu huv, fun hv => E.trans hv (E.symm huv)⟩
      simp [f,hiff]
    have hz := h (⟨f,hf⟩ : constBlocks E)
    change f i = f j at hz
    simp [f,hn,ht] at hz
  · intro h f
    exact f.property i j h

abbrev StableBases (φ : P →* MulAut (Ω → T)) (D : Subgroup (Ω → T)) :=
  {K : Subgroup (Ω → T) // D ≤ K ∧ ∀ (p:P) (f:Ω → T), f ∈ K → φ p f ∈ K}

abbrev StableRelations (P Ω : Type*) [SMul P Ω] :=
  {E : Setoid Ω // ∀ (p:P) ⦃x y : Ω⦄, E x y → E (p • x) (p • y)}

variable (φ : P →* MulAut (Ω → T)) (act : ∀ p f i, φ p f i = f (p⁻¹ • i))
  (D : Subgroup (Ω → T)) (hD : ∀ f, f ∈ D ↔ ∃ t : T, f = fun _ => t)

def stableKernel (K : StableBases φ D) : StableRelations P Ω := by
  refine ⟨kernelSetoid K.val,?_⟩
  intro p i j h f
  let g : K.val := ⟨φ p⁻¹ f.val, K.property.2 p⁻¹ f.val f.property⟩
  have hm := h g
  change φ p⁻¹ f.val i = φ p⁻¹ f.val j at hm
  simpa only [act, inv_inv] using hm

def stableBlocks (E : StableRelations P Ω) : StableBases φ D := by
  refine ⟨constBlocks E.val, ?_, ?_⟩
  · intro f hf
    obtain ⟨t,rfl⟩ := (hD f).mp hf
    intro i j _
    rfl
  · intro p f hf i j h
    rw [act, act]
    exact hf _ _ (E.property p⁻¹ h)

def stableAntiIso [Finite Ω] (hnc : ¬ IsMulCommutative T) :
    StableBases φ D ≃o (StableRelations P Ω)ᵒᵈ where
  toFun := fun K => OrderDual.toDual (stableKernel φ act D K)
  invFun := fun E => stableBlocks φ act D hD (OrderDual.ofDual E)
  left_inv K := by
    apply Subtype.ext
    ext f
    change (∀ i j, Agrees K.val i j → f i = f j) ↔ f ∈ K.val
    exact (rigidity K.val (fun t => K.property.1 ((hD _).2 ⟨t,rfl⟩)) hnc f).symm
  right_inv E := by
    apply congrArg OrderDual.toDual
    apply Subtype.ext
    exact kernelSetoid_constBlocks (T := T) (OrderDual.ofDual E).val
  map_rel_iff' := by
    intro A B
    change (kernelSetoid B.val ≤ kernelSetoid A.val) ↔ A.val ≤ B.val
    constructor
    · intro h f hf
      apply (rigidity B.val (fun t => B.property.1 ((hD _).2 ⟨t,rfl⟩)) hnc f).mpr
      intro i j hij
      exact (h hij) ⟨f,hf⟩
    · intro h i j hij f
      exact hij ⟨f.val,h f.property⟩

theorem mem_stableAntiIso_symm [Finite Ω] (hnc : ¬ IsMulCommutative T)
    (E : StableRelations P Ω) (f : Ω → T) :
    f ∈ ((stableAntiIso φ act D hD hnc).symm (OrderDual.toDual E)).val ↔
      ∀ i j, E.val i j → f i = f j := Iff.rfl

end BoolInterval.Scott



namespace BooleanPrincipal


def Stable (G : Type*) {X : Type*} [SMul G X] (r : Setoid X) : Prop :=
  ∀ (g : G) ⦃x y : X⦄, r x y → r (g • x) (g • y)

abbrev StableSetoid (G X : Type*) [SMul G X] := {r : Setoid X // Stable G r}

variable {G X I : Type*} [Group G] [MulAction G X] {A : I → Type*}
variable (coord : (i : I) → X → A i)


def mask (S : Set I) : Setoid X where
  r x y := ∀ i, i ∉ S → coord i x = coord i y
  iseqv := ⟨fun _ _ _ => rfl, fun e i hi => (e i hi).symm,
    fun e f i hi => (e i hi).trans (f i hi)⟩

def Preserves (G : Type*) [SMul G X] : Prop :=
  ∀ i (g : G) ⦃x y : X⦄, coord i x = coord i y → coord i (g • x) = coord i (g • y)

theorem mask_stable (hc : Preserves coord G) (S : Set I) : Stable G (mask coord S) :=
  fun g _ _ h i hi => hc i g (h i hi)

theorem mask_mono {S T : Set I} (h : S ⊆ T) : mask coord S ≤ mask coord T :=
  fun _ _ e i hi => e i (fun hS => hi (h hS))


def orbitPair (G : Type*) [SMul G X] (x y a b : X) : Prop :=
  ∃ g : G, a = g • x ∧ b = g • y

def principal (G : Type*) [SMul G X] (x y : X) : Setoid X :=
  Relation.EqvGen.setoid (orbitPair G x y)

theorem principal_stable (x y : X) : Stable G (principal G x y) := by
  intro g a b h
  change Relation.EqvGen (orbitPair G x y) a b at h
  change Relation.EqvGen (orbitPair G x y) (g • a) (g • b)
  induction h with
  | rel a b h =>
    obtain ⟨k, rfl, rfl⟩ := h
    exact .rel _ _ ⟨g*k, (mul_smul ..).symm, (mul_smul ..).symm⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem principal_pair (x y : X) : principal G x y x y :=
  Relation.EqvGen.rel _ _ ⟨1, (one_smul _ _).symm, (one_smul _ _).symm⟩

theorem principal_le {x y : X} {r : Setoid X} (hr : Stable G r) (hxy : r x y) :
    principal G x y ≤ r := by
  apply Setoid.eqvGen_le
  rintro a b ⟨g,rfl,rfl⟩
  exact hr g hxy


theorem stable_le_of_base (x₀ : X) (trans : ∀ a : X, ∃ g : G, g • x₀ = a)
    {r s : Setoid X} (hr : Stable G r) (hs : Stable G s)
    (h : ∀ b, r x₀ b → s x₀ b) : r ≤ s := by
  intro a b hab
  obtain ⟨g,rfl⟩ := trans a
  have h' := hr g⁻¹ hab
  simp only [inv_smul_smul] at h'
  simpa only [smul_inv_smul] using hs g (h _ h')


def panels (S : Set I) : Setoid X :=
  Relation.EqvGen.setoid (fun x y => ∃ i ∈ S, mask coord {i} x y)

theorem panels_le {S : Set I} {r : Setoid X}
    (h : ∀ i ∈ S, mask coord {i} ≤ r) : panels coord S ≤ r := by
  apply Setoid.eqvGen_le
  rintro a b ⟨i, hi, hab⟩
  exact h i hi hab

theorem panels_le_mask (S : Set I) : panels coord S ≤ mask coord S :=
  panels_le coord fun _ hi => mask_mono coord (Set.singleton_subset_iff.mpr hi)


structure Certificate (G : Type*) [Group G] [MulAction G X] (x₀ : X) : Prop where
  transitive : ∀ a : X, ∃ g : G, g • x₀ = a
  preserves : Preserves coord G
  axis_nontrivial : ∀ i, ∃ z, mask coord {i} x₀ z ∧ coord i x₀ ≠ coord i z
  connected : ∀ (S : Set I) z, mask coord S x₀ z → panels coord S x₀ z
  forces_panel : ∀ y i, coord i x₀ ≠ coord i y → ∀ z,
    mask coord {i} x₀ z → principal G x₀ y x₀ z

def changed (x₀ : X) (r : Setoid X) : Set I :=
  {i | ∃ y, r x₀ y ∧ coord i x₀ ≠ coord i y}

theorem changed_mask (x₀ : X)
    (haxis : ∀ i, ∃ z, mask coord {i} x₀ z ∧ coord i x₀ ≠ coord i z)
    (S : Set I) : changed coord x₀ (mask coord S) = S := by
  ext i
  constructor
  · rintro ⟨y,hy,hi⟩
    by_contra hn
    exact hi (hy i hn)
  · intro hi
    obtain ⟨z,hz,hne⟩ := haxis i
    exact ⟨z, mask_mono coord (Set.singleton_subset_iff.mpr hi) hz, hne⟩

theorem mask_changed (x₀ : X) (h : Certificate coord G x₀) (r : StableSetoid G X) :
    mask coord (changed coord x₀ r.val) = r.val := by
  let S := changed coord x₀ r.val
  change mask coord S = r.val
  apply le_antisymm
  · have axis i (hi : i ∈ S) : mask coord {i} ≤ r.val := by
      obtain ⟨y,hy,hy'⟩ := hi
      apply stable_le_of_base x₀ h.transitive (mask_stable coord h.preserves _) r.property
      intro z hz
      exact principal_le r.property hy (h.forces_panel y i hy' z hz)
    apply stable_le_of_base x₀ h.transitive (mask_stable coord h.preserves _) r.property
    exact fun z hz => panels_le coord axis (h.connected S z hz)
  · apply stable_le_of_base x₀ h.transitive r.property (mask_stable coord h.preserves _)
    intro z hz i hi
    by_contra hne
    exact hi ⟨z,hz,hne⟩


def orderIso (x₀ : X) (h : Certificate coord G x₀) :
    StableSetoid G X ≃o Set I where
  toFun r := changed coord x₀ r.val
  invFun S := ⟨mask coord S,mask_stable coord h.preserves S⟩
  left_inv r := Subtype.ext (mask_changed coord x₀ h r)
  right_inv := changed_mask coord x₀ h.axis_nontrivial
  map_rel_iff' := by
    intro r s
    constructor
    · intro hrs
      change r.val ≤ s.val
      rw [← mask_changed coord x₀ h r, ← mask_changed coord x₀ h s]
      exact mask_mono coord hrs
    · rintro hrs i ⟨z,hz,hne⟩
      exact ⟨z,hrs hz,hne⟩

theorem orderIso_symm_val (x₀ : X) (h : Certificate coord G x₀) (S : Set I) :
    ((orderIso coord x₀ h).symm S).val = mask coord S := rfl


def differences (x y : X) : Set I := {i | coord i x ≠ coord i y}

theorem forces_of_principal_masks (x₀ : X)
    (hc : ∀ y, mask coord (differences coord x₀ y) ≤ principal G x₀ y)
    (y : X) (i : I) (hi : coord i x₀ ≠ coord i y) (z : X)
    (hz : mask coord {i} x₀ z) : principal G x₀ y x₀ z :=
  hc y (mask_mono coord (Set.singleton_subset_iff.mpr hi) hz)


theorem coord_smul_iff (hc : Preserves coord G) (i : I) (g : G) (x y : X) :
    coord i (g • x) = coord i (g • y) ↔ coord i x = coord i y := by
  refine ⟨fun e => ?_, fun e => hc i g e⟩
  simpa only [inv_smul_smul] using hc i g⁻¹ e

theorem stable_smul_iff {r : Setoid X} (hr : Stable G r) (g : G) (x y : X) :
    r (g • x) (g • y) ↔ r x y := by
  refine ⟨fun e => ?_, fun e => hr g e⟩
  simpa only [inv_smul_smul] using hr g⁻¹ e

theorem principal_smul (g : G) (x y : X) :
    principal G (g • x) (g • y) = principal G x y := by
  apply le_antisymm
  · exact principal_le (principal_stable x y) (principal_stable x y g (principal_pair x y))
  · apply principal_le (principal_stable _ _)
    exact (stable_smul_iff (principal_stable (g • x) (g • y)) g x y).mp (principal_pair _ _)

theorem panels_stable (hc : Preserves coord G) (S : Set I) : Stable G (panels coord S) := by
  intro g a b h
  change Relation.EqvGen (fun u v => ∃ i ∈ S, mask coord {i} u v) a b at h
  change Relation.EqvGen _ (g • a) (g • b)
  induction h with
  | rel a b e =>
    obtain ⟨i, hi, ha⟩ := e
    exact .rel _ _ ⟨i,hi,mask_stable coord hc _ g ha⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2


def Represents (G : Type*) [SMul G X] (x₀ : X) (reps : Set X) : Prop :=
  ∀ z : X, ∃ w ∈ reps, ∃ g : G, g • x₀ = x₀ ∧ g • w = z

theorem connected_of_representatives (x₀ : X) (reps : Set X)
    (hr : Represents G x₀ reps) (hc : Preserves coord G)
    (h : ∀ (S : Set I), ∀ z ∈ reps, mask coord S x₀ z → panels coord S x₀ z)
    (S : Set I) (z : X) (hz : mask coord S x₀ z) : panels coord S x₀ z := by
  obtain ⟨w, hw, g, hg, rfl⟩ := hr z
  have hzw : mask coord S x₀ w :=
    (stable_smul_iff (mask_stable coord hc S) g x₀ w).mp (by simpa only [hg] using hz)
  simpa only [hg] using panels_stable coord hc S g (h S w hw hzw)

theorem forces_of_representatives (x₀ : X) (reps : Set X)
    (hr : Represents G x₀ reps) (hc : Preserves coord G)
    (h : ∀ y ∈ reps, ∀ i, coord i x₀ ≠ coord i y → ∀ z ∈ reps,
      mask coord {i} x₀ z → principal G x₀ y x₀ z)
    (y : X) (i : I) (hy : coord i x₀ ≠ coord i y) (z : X) (hz : mask coord {i} x₀ z) :
    principal G x₀ y x₀ z := by
  obtain ⟨v, hv, g, hg, rfl⟩ := hr y
  obtain ⟨w, hw, k, hk, rfl⟩ := hr z
  have hv' : coord i x₀ ≠ coord i v := fun he => hy (by simpa only [hg] using hc i g he)
  have hw' : mask coord {i} x₀ w :=
    (stable_smul_iff (mask_stable coord hc {i}) k x₀ w).mp (by simpa only [hk] using hz)
  have hp : principal G x₀ (g • v) = principal G x₀ v := by
    simpa only [hg] using principal_smul g x₀ v
  rw [hp]
  simpa only [hk] using principal_stable x₀ v k (h v hv i hv' w hw hw')


theorem principal_le_differences (hc : Preserves coord G) (a b : X) :
    principal G a b ≤ mask coord (differences coord a b) := by
  apply principal_le (mask_stable coord hc _)
  intro i hi
  by_contra hne
  exact hi hne

theorem axis_le_panels {S : Set I} {i : I} (hi : i ∈ S) :
    mask coord {i} ≤ panels coord S := fun a b e => Relation.EqvGen.rel a b ⟨i,hi,e⟩

theorem panels_mono {S T : Set I} (h : S ⊆ T) : panels coord S ≤ panels coord T :=
  panels_le coord (fun _ hi => axis_le_panels coord (h hi))


theorem connected_of_joins (hbot : mask coord ∅ = ⊥)
    (hjoin : ∀ (S T : Set I), mask coord (S ∪ T) ≤ mask coord S ⊔ mask coord T)
    (S : Set I) (hf : S.Finite) : mask coord S ≤ panels coord S := by
  induction S, hf using Set.Finite.induction_on with
  | empty => rw [hbot]; exact bot_le
  | @insert i S _ _ ih =>
    rw [← Set.singleton_union]
    apply (hjoin {i} S).trans
    apply sup_le
    · exact axis_le_panels coord (Or.inl (Set.mem_singleton i))
    · exact ih.trans (panels_mono coord Set.subset_union_right)


theorem certificateOfJoins [Finite I] (x₀ : X) (reps : Set X) (hr : Represents G x₀ reps)
    (ht : ∀ a : X, ∃ g : G, g • x₀ = a) (hc : Preserves coord G)
    (ha : ∀ i, ∃ z, mask coord {i} x₀ z ∧ coord i x₀ ≠ coord i z)
    (hb : mask coord ∅ = ⊥)
    (hj : ∀ (S T : Set I), mask coord (S ∪ T) ≤ mask coord S ⊔ mask coord T)
    (hp : ∀ y ∈ reps, ∀ z ∈ reps, mask coord (differences coord x₀ y) x₀ z →
       principal G x₀ y x₀ z) : Certificate coord G x₀ where
  transitive := ht
  preserves := hc
  axis_nontrivial := ha
  connected S _ e := connected_of_joins coord hb hj S (Set.toFinite S) e
  forces_panel := forces_of_representatives coord x₀ reps hr hc (fun y hy _i hi z hz e =>
    hp y hy z hz (mask_mono coord (Set.singleton_subset_iff.mpr hi) e))

end BooleanPrincipal

namespace ChamberObstruction
open scoped Pointwise
variable {O A B C T F : Type*} [Group T] [AddCommGroup F]

def depends {I : Type*} (π : O → I) : Subgroup (O → T) where
  carrier := {f | ∀ i j, π i = π j → f i = f j}
  one_mem' := by simp
  mul_mem' := by intro x y hx hy i j h; exact congrArg₂ (·*·) (hx i j h) (hy i j h)
  inv_mem' := by intro x hx i j h; exact congrArg Inv.inv (hx i j h)

theorem factors_of_depends {I : Type*} (π : O → I) (f : O → T) (hf : f ∈ depends π) :
    ∃ g : I → T, ∀ i, g (π i) = f i := by
  classical
  refine ⟨fun k => if h : ∃ i, π i = k then f h.choose else 1, ?_⟩
  intro i
  have h : ∃ j, π j = π i := ⟨i,rfl⟩
  simp only [dif_pos h]
  exact hf _ _ h.choose_spec

theorem bad_products_direct (a : O → A) (b : O → B) (c : O → C)
    (L : A → B → F) (U : B → C → F) (M : A → C → F)
    (flat : ∀ o, L (a o) (b o) + U (b o) (c o) = M (a o) (c o))
    (z : F → T) (hzm : ∀ r s, z (r+s) = z r * z s) (W : B → T) (Y : C → T)
    (obstruct : ∀ (P : A → T) (V : B → C → T), ¬ ∀ o, z (L (a o) (b o)) = P (a o) * V (b o) (c o))
    (edge : ∀ j k, W j * Y k = z (U j k) * Y k * W j) :
    ∃ f : O → T,
      f ∈ (depends (T := T) (fun o => (a o, b o)) : Set (O → T)) * (depends (T := T) c : Set (O → T)) ∧
      f ∈ (depends (T := T) (fun o => (a o, c o)) : Set (O → T)) * (depends (T := T) b : Set (O → T)) ∧
      f ∉ (depends (T := T) a : Set (O → T)) * (depends (T := T) (fun o => (b o,c o)) : Set (O → T)) := by
  let f (o : O) := z (L (a o) (b o)) * W (b o) * Y (c o)
  refine ⟨f,?_,?_,?_⟩
  · refine ⟨fun o => z (L (a o) (b o)) * W (b o),?_, fun o => Y (c o),?_,rfl⟩
    · intro i j hij
      simp only [Prod.mk.injEq] at hij
      simp only [hij.1,hij.2]
    · intro i j hij
      simp only [hij]
  · refine ⟨fun o => z (M (a o) (c o)) * Y (c o),?_, fun o => W (b o),?_,?_⟩
    · intro i j hij
      simp only [Prod.mk.injEq] at hij
      simp only [hij.1,hij.2]
    · intro i j hij
      simp only [hij]
    · funext o
      change z (M (a o) (c o)) * Y (c o) * W (b o) = z (L (a o) (b o)) * W (b o) * Y (c o)
      rw [← flat o,hzm,mul_assoc (z (L _ _)) (W _),edge]
      simp only [mul_assoc]
  · rintro ⟨p,hp,v,hv,he⟩
    obtain ⟨P,hP⟩ := factors_of_depends a p hp
    obtain ⟨V,hV⟩ := factors_of_depends (fun o => (b o,c o)) v hv
    apply obstruct P (fun j k => V (j,k) * (W j * Y k)⁻¹)
    intro o
    rw [hP, hV o, ← mul_assoc]
    apply (eq_mul_inv_iff_mul_eq).2
    have heo := congrFun he o
    change p o * v o = z (L (a o) (b o)) * W (b o) * Y (c o) at heo
    simpa only [mul_assoc] using heo.symm

end ChamberObstruction

namespace BooleanCounter
open scoped Pointwise
open BooleanWreath BoolInterval.Scott BooleanPrincipal ChamberObstruction

abbrev Statement := ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
  (∃ r : ℕ, Nonempty (Set.Ici H ≃o Set (Fin r))) →
  ∀ (A B Ac Bc Ic : Set.Ici H), IsCompl A Ac → IsCompl B Bc → IsCompl (A ⊓ B) Ic →
  ((A.val : Set G) * Ac.val) ∩ ((B.val : Set G) * Bc.val) ⊆ ((A ⊓ B).val : Set G) * Ic.val

abbrev AB : Set (Fin 3) := {0,1}
abbrev AC : Set (Fin 3) := {0,2}

private theorem subsets_AB : IsCompl AB ({2} : Set (Fin 3)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; constructor <;> ext i <;> fin_cases i <;> norm_num [AB,AC,Set.mem_inter_iff,Set.mem_union] <;> decide
private theorem subsets_AC : IsCompl AC ({1} : Set (Fin 3)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; constructor <;> ext i <;> fin_cases i <;> norm_num [AB,AC,Set.mem_inter_iff,Set.mem_union] <;> decide
private theorem subsets_I : IsCompl (AB ⊓ AC) ({1,2} : Set (Fin 3)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; constructor <;> ext i <;> fin_cases i <;> norm_num [AB,AC,Set.mem_inter_iff,Set.mem_union] <;> decide

theorem refute (Ω P T : Type) [Finite Ω] [Group P] [Finite P] [MulAction P Ω] [Group T]
    [IsSimpleGroup T] [Finite T] (hnc : ¬ IsMulCommutative T)
    {V : Fin 3 → Type} (coord : (i : Fin 3) → Ω → V i) (x₀ : Ω)
    (h : Certificate coord P x₀) (f : Ω → T)
    (hAB : f ∈ (constBlocks (T := T) (mask coord ABᶜ) : Set (Ω → T)) * (constBlocks (T := T) (mask coord ({2} : Set (Fin 3))ᶜ) : Set (Ω → T)))
    (hAC : f ∈ (constBlocks (T := T) (mask coord ACᶜ) : Set (Ω → T)) * (constBlocks (T := T) (mask coord ({1} : Set (Fin 3))ᶜ) : Set (Ω → T)))
    (hn : f ∉ (constBlocks (T := T) (mask coord (AB ⊓ AC)ᶜ) : Set (Ω → T)) * (constBlocks (T := T) (mask coord ({1,2} : Set (Fin 3))ᶜ) : Set (Ω → T))) : ¬ Statement := by
  intro hmain
  let φ := permutationAction P Ω T
  let D := diagonal Ω T
  have hD := stable_diagonal P Ω T
  let H := extend φ D hD
  let E := overgroupIso φ D hD
  let F := stableAntiIso φ (fun _ _ _ => rfl) D (fun _ => Iff.rfl) hnc
  let J := orderIso coord x₀ h
  let e : Set (Fin 3) ≃o Set.Ici H := (((OrderIso.compl (Set (Fin 3))).trans J.symm.dual).trans F.symm).trans E.symm
  let : Finite ((Ω → T) ⋊[φ] P) := Finite.of_equiv ((Ω → T) × P) SemidirectProduct.equivProd.symm
  have incl := hmain _ H ⟨3,⟨e.symm⟩⟩ (e AB) (e AC) (e {2}) (e {1}) (e {1,2})
    (e.isCompl subsets_AB) (e.isCompl subsets_AC) (by simpa only [map_inf] using e.isCompl subsets_I)
  have transport (S R : Set (Fin 3)) :
      SemidirectProduct.inl (φ := φ) f ∈ ((e S).val : Set ((Ω → T) ⋊[φ] P)) * ((e R).val : Set ((Ω → T) ⋊[φ] P)) ↔
        f ∈ (constBlocks (T := T) (mask coord Sᶜ) : Set (Ω → T)) * (constBlocks (T := T) (mask coord Rᶜ) : Set (Ω → T)) := by
    let B₀ (I : Set (Fin 3)) := F.symm (J.symm.dual ((OrderIso.compl (Set (Fin 3))) I))
    exact inl_mem_extend_mul_iff φ (B₀ S).property.2 (B₀ R).property.2 f
  have hh := @incl (SemidirectProduct.inl (φ := φ) f) ⟨(transport _ _).2 hAB,(transport _ _).2 hAC⟩
  apply hn
  apply (transport _ _).1
  simpa only [map_inf] using hh

end BooleanCounter

namespace BooleanCounter
open scoped Pointwise
open BoolInterval.Scott BooleanPrincipal ChamberObstruction

private theorem mask_one {Ω I : Type*} {V : I → Type*} (c : (i : I) → Ω → V i) (i : I) :
    mask c ({i} : Set I)ᶜ = Setoid.ker (c i) := by
  classical
  ext x y
  change (∀ j, j ∉ ({i} : Set I)ᶜ → c j x = c j y) ↔ c i x = c i y
  simp

private theorem mask_pair {Ω I : Type*} {V : I → Type*} (c : (i : I) → Ω → V i) (i j : I) :
    mask c ({i,j} : Set I)ᶜ = Setoid.ker (fun x => (c i x,c j x)) := by
  classical
  ext x y
  change (∀ k, k ∉ ({i,j} : Set I)ᶜ → c k x = c k y) ↔ (c i x,c j x)=(c i y,c j y)
  constructor
  · intro h
    exact Prod.ext (h i (by simp)) (h j (by simp))
  · intro h k hk
    have hk' : k=i ∨ k=j := by
      simpa only [Set.mem_compl_iff,not_not,Set.mem_insert_iff,Set.mem_singleton_iff] using hk
    obtain rfl | rfl := hk'
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

theorem refute_products {Ω P T : Type} [Finite Ω] [Group P] [Finite P] [MulAction P Ω]
    [Group T] [IsSimpleGroup T] [Finite T] (hnc : ¬ IsMulCommutative T)
    {V : Fin 3 → Type} (c : (i : Fin 3) → Ω → V i) (x₀ : Ω)
    (cert : Certificate c P x₀) (f : Ω → T)
    (hAB : f ∈ (depends (T := T) (fun o => (c 0 o,c 1 o)) : Set (Ω → T)) * (depends (T := T) (c 2) : Set (Ω → T)))
    (hAC : f ∈ (depends (T := T) (fun o => (c 0 o,c 2 o)) : Set (Ω → T)) * (depends (T := T) (c 1) : Set (Ω → T)))
    (hn : f ∉ (depends (T := T) (c 0) : Set (Ω → T)) * (depends (T := T) (fun o => (c 1 o,c 2 o)) : Set (Ω → T))) :
    ¬ Statement := by
  apply refute Ω P T hnc c x₀ cert f
  · rw [mask_pair c 0 1,mask_one c 2]
    exact hAB
  · rw [mask_pair c 0 2,mask_one c 1]
    exact hAC
  · have hs : AB ⊓ AC = ({0} : Set (Fin 3)) := by
      ext i
      change ((i=0 ∨ i=1) ∧ (i=0 ∨ i=2)) ↔ i=0
      fin_cases i <;> decide
    rw [hs,mask_one c 0,mask_pair c 1 2]
    exact hn

theorem refute_chamber_reindex {Ω P B : Type} [Finite Ω] [Group P] [Finite P] [MulAction P Ω]
    [Fintype B] [DecidableEq B] {V : Fin 3 → Type} (c : (i : Fin 3) → Ω → V i)
    (x₀ : Ω) (cert : Certificate c P x₀) (q : V 1 → B)
    (L : V 0 → V 1 → ZMod 3) (U : B → V 2 → ZMod 3) (M : V 0 → V 2 → ZMod 3)
    (flat : ∀ o, L (c 0 o) (c 1 o) + U (q (c 1 o)) (c 2 o) = M (c 0 o) (c 2 o))
    (obstruct : ∀ (u : V 0 → BooleanHeisenberg.T B) (v : V 1 → V 2 → BooleanHeisenberg.T B),
      ¬ ∀ o, BooleanHeisenberg.chi B (L (c 0 o) (c 1 o)) = u (c 0 o) * v (c 1 o) (c 2 o)) :
    ¬ Statement := by
  let _ : IsSimpleGroup (BooleanHeisenberg.T B) := BooleanHeisenberg.simple _
  obtain ⟨f,hAB,hAC,hn⟩ := bad_products_direct (c 0) (c 1) (c 2) L (fun b => U (q b)) M flat
    (BooleanHeisenberg.chi B) (BooleanHeisenberg.chi_add _) (fun b => BooleanHeisenberg.W (q b))
    (BooleanHeisenberg.Y U) obstruct (fun b k => BooleanHeisenberg.edge U (q b) k)
  exact refute_products (BooleanHeisenberg.nonabelian _) c x₀ cert f hAB hAC hn

end BooleanCounter

namespace BooleanCounter

abbrev numericCoord {O : Type} (a : O → Fin 2835) (b c : O → Fin 567)
    (i : Fin 3) (x : O) : Nat := if i.val = 0 then (a x).val else if i.val = 1 then (b x).val else (c x).val

theorem from_numeric {O P : Type} [Finite O] [Group P] [Finite P] [MulAction P O]
    (a : O → Fin 2835) (b c : O → Fin 567) (x₀ : O)
    (h : BooleanPrincipal.Certificate (numericCoord a b c) P x₀)
    (L : Fin 2835 → Fin 567 → ZMod 3) (U : Fin 567 → Fin 567 → ZMod 3)
    (M : Fin 2835 → Fin 567 → ZMod 3)
    (flat : ∀ x, L (a x) (b x) + U (b x) (c x) = M (a x) (c x))
    (noFactor : ∀ {T : Type} [Group T] (z : ZMod 3 → T), z 0 ≠ z 2 →
      ∀ (u : Fin 2835 → T) (v : Fin 567 → Fin 567 → T),
      (∀ x, u (a x) * v (b x) (c x) = z (L (a x) (b x))) → False) : ¬ Statement := by
  apply refute_chamber_reindex (V := fun _ => Nat) (numericCoord a b c) x₀ h (fun n => (Fin.ofNat 567 n))
    (fun i j => L (Fin.ofNat 2835 i) (Fin.ofNat 567 j)) (fun i j => U i (Fin.ofNat 567 j)) (fun i j => M (Fin.ofNat 2835 i) (Fin.ofNat 567 j))
  · intro x
    simpa [numericCoord] using flat x
  · intro u v he
    apply noFactor (BooleanHeisenberg.chi (Fin 567)) _ (fun i => u i.val) (fun i j => v i.val j.val)
    · intro x
      simpa [numericCoord] using (he x).symm
    · exact fun he => (by decide : (0 : ZMod 3) ≠ 2) (BooleanHeisenberg.chi_inj _ he)

end BooleanCounter


namespace BooleanGenerated

variable {Ω J : Type*}

def tablePerm (f g : Ω → Ω) (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    Equiv.Perm Ω := ⟨f,g,hgf,hfg⟩

variable (move : J → Equiv.Perm Ω)

abbrev P := Subgroup.closure (Set.range move)

def generator (j : J) : P move := ⟨move j, Subgroup.subset_closure ⟨j,rfl⟩⟩

theorem generator_act (j : J) (x : Ω) : generator move j • x = move j x := rfl

def signedGenerator (j : J) (reverse : Bool) : P move :=
  if reverse then (generator move j)⁻¹ else generator move j

def signedMove (j : J) (reverse : Bool) (x : Ω) : Ω :=
  if reverse then (move j).symm x else move j x

theorem signed_act (j : J) (reverse : Bool) (x : Ω) :
    signedGenerator move j reverse • x = signedMove move j reverse x := by
  cases reverse <;> rfl


theorem stable_iff [Finite Ω] (r : Ω → Ω → Prop) :
    (∀ (g : P move) ⦃x y : Ω⦄, r x y → r (g • x) (g • y)) ↔
      ∀ j ⦃x y⦄, r x y → r (move j x) (move j y) := by
  refine ⟨fun h j => @h (generator move j),?_⟩
  intro h g
  have hg : g.val ∈ Submonoid.closure (Set.range move) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact g.property
  let K : Submonoid (Equiv.Perm Ω) := {
    carrier := {k | ∀ ⦃x y⦄, r x y → r (k x) (k y)}
    one_mem' := fun _ _ hxy => hxy
    mul_mem' := fun ha hb _ _ hxy => ha (hb hxy) }
  have hle : Submonoid.closure (Set.range move) ≤ K := Submonoid.closure_le.mpr (by
    rintro _ ⟨j,rfl⟩
    exact h j)
  exact hle hg

theorem stable_iff_signed [Finite Ω] (r : Ω → Ω → Prop) :
    (∀ (g : P move) ⦃x y : Ω⦄, r x y → r (g • x) (g • y)) ↔
      ∀ j b ⦃x y⦄, r x y → r (signedMove move j b x) (signedMove move j b y) := by
  constructor
  · intro h j b x y hxy
    simpa only [signed_act] using h (signedGenerator move j b) hxy
  · intro h
    exact (stable_iff move r).mpr fun j => @h j false

theorem preserves_iff [Finite Ω] {I : Type*} {A : I → Type*} (coord : (i : I) → Ω → A i) :
    (∀ i (g : P move) ⦃x y : Ω⦄, coord i x = coord i y → coord i (g • x) = coord i (g • y)) ↔
      ∀ i j ⦃x y : Ω⦄, coord i x = coord i y → coord i (move j x) = coord i (move j y) :=
  forall_congr' fun i => stable_iff move (fun x y => coord i x = coord i y)

theorem preserves_of_coordMoves [Finite Ω] {I : Type*} {A : I → Type*} (coord : (i : I) → Ω → A i)
    (v : (i : I) → J → A i → A i) (hv : ∀ i j x, coord i (move j x) = v i j (coord i x)) :
    ∀ i (g : P move) ⦃x y : Ω⦄, coord i x = coord i y → coord i (g • x) = coord i (g • y) := by
  apply (preserves_iff move coord).mpr
  intro i j x y he
  rw [hv,hv,he]

def evalWord : List (J × Bool) → P move
  | [] => 1
  | (j,b)::w => evalWord w * signedGenerator move j b

def runWord : List (J × Bool) → Ω → Ω
  | [], x => x
  | (j,b)::w, x => runWord w (signedMove move j b x)

theorem word_act (w : List (J × Bool)) (x : Ω) :
    evalWord move w • x = runWord move w x := by
  induction w generalizing x with
  | nil => simp [evalWord,runWord]
  | cons jb w ih => simp [evalWord,runWord,mul_smul,signed_act,ih]


theorem transitive_of_predecessors (root : Ω) (rank : Ω → ℕ)
    (step : ∀ x ≠ root, ∃ y j b, rank y < rank x ∧ signedMove move j b y = x) :
    ∀ x : Ω, ∃ g : P move, g • root = x := by
  intro x
  induction x using (measure rank).wf.induction with
  | h x ih =>
    by_cases hroot : x = root
    · exact ⟨1,by simpa only [one_smul] using hroot.symm⟩
    obtain ⟨y,j,b,hy,he⟩ := step x hroot
    obtain ⟨g,hg⟩ := ih y hy
    exact ⟨signedGenerator move j b * g, by rw [mul_smul,hg,signed_act,he]⟩

theorem transitive_of_words (root : Ω) (w : Ω → List (J × Bool))
    (hw : ∀ x, runWord move (w x) root = x) : ∀ x, ∃ g : P move, g • root = x :=
  fun x => ⟨evalWord move (w x),(word_act move (w x) root).trans (hw x)⟩

section Numeric

variable {n : ℕ} (step : ℕ → Ω → Ω)
    (fwdInv : ∀ (j : Fin n) x, step (j.val+n) (step j.val x) = x)
    (invFwd : ∀ (j : Fin n) x, step j.val (step (j.val+n) x) = x)


def tableAction (j : Fin n) : Equiv.Perm Ω :=
  tablePerm (step j.val) (step (j.val+n)) (fwdInv j) (invFwd j)

abbrev tableGroup := P (tableAction step fwdInv invFwd)

theorem table_realizes (k : ℕ) (hk : k < 2*n) :
    ∃ g : tableGroup step fwdInv invFwd, ∀ x, step k x = g • x := by
  by_cases h : k < n
  · exact ⟨generator _ ⟨k,h⟩,fun _ => rfl⟩
  · let j : Fin n := ⟨k-n,by omega⟩
    refine ⟨(generator (tableAction step fwdInv invFwd) j)⁻¹,?_⟩
    intro x
    change step k x = step ((k-n)+n) x
    congr 2
    omega

theorem table_realizes_all (outside : ∀ k, 2*n ≤ k → ∀ x, step k x = x) (k : ℕ) :
    ∃ g : tableGroup step fwdInv invFwd, ∀ x, step k x = g • x := by
  rcases lt_or_ge k (2*n) with hk | hk
  · exact table_realizes step fwdInv invFwd k hk
  · exact ⟨1,fun x => (outside k hk x).trans (one_smul _ _).symm⟩

theorem table_transitive (root : Ω) (rank : Ω → ℕ)
    (parent : ∀ x ≠ root, ∃ y k, k < 2*n ∧ rank y < rank x ∧ step k y = x) :
    ∀ x, ∃ g : tableGroup step fwdInv invFwd, g • root = x := by
  intro x
  induction x using (measure rank).wf.induction with
  | h x ih =>
    by_cases hx : x = root
    · exact ⟨1,by simpa only [one_smul] using hx.symm⟩
    obtain ⟨y,k,hk,hy,hx⟩ := parent x hx
    obtain ⟨g,hg⟩ := ih y hy
    obtain ⟨a,ha⟩ := table_realizes step fwdInv invFwd k hk
    exact ⟨a*g,by rw [mul_smul,hg,← ha,hx]⟩

end Numeric
end BooleanGenerated

namespace BooleanOrbitPaths

open BooleanPrincipal

variable {L K X G : Type*} [Group G] [MulAction G X]

def run (step : L → X → X) (letters : List L) (x : X) : X :=
  letters.foldl (fun a s => step s a) x

def Realizes (G : Type*) [SMul G X] (step : L → X → X) : Prop :=
  ∀ s, ∃ g : G, ∀ x, step s x = g • x

theorem realizes_run_of_mem (step : L → X → X) (w : List L)
    (hr : ∀ s ∈ w, ∃ g : G, ∀ x, step s x = g • x) :
    ∃ g : G, ∀ x, run step w x = g • x := by
  induction w with
  | nil => exact ⟨1, fun x => (one_smul G x).symm⟩
  | cons s w ih =>
    obtain ⟨g,hg⟩ := hr s (List.mem_cons_self ..)
    obtain ⟨h,hh⟩ := ih (fun t ht => hr t (List.mem_cons_of_mem s ht))
    refine ⟨h*g, fun x => ?_⟩
    change run step w (step s x) = _
    rw [hh, hg, mul_smul]

theorem realizes_run (step : L → X → X) (hr : Realizes G step) (w : List L) :
    ∃ g : G, ∀ x, run step w x = g • x :=
  realizes_run_of_mem step w (fun s _ => hr s)

theorem class_move_iff {r : Setoid X} (hr : Stable G r) {o : X} (g : G)
    (hg : r o (g • o)) (x : X) : r o (g • x) ↔ r o x := by
  constructor
  · intro h
    exact (stable_smul_iff hr g o x).mp (r.trans (r.symm hg) h)
  · intro h
    exact r.trans hg (hr g h)

theorem class_word_iff {r : Setoid X} (hr : Stable G r) {o : X}
    (move : K → X → X) (hm : Realizes G move) (w : List K)
    (hbase : ∀ s ∈ w, r o (move s o)) (x : X) :
    r o (run move w x) ↔ r o x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    change r o (run move w (move s x)) ↔ r o x
    have hs := hbase s (List.mem_cons_self ..)
    obtain ⟨g,hg⟩ := hm s
    rw [hg o] at hs
    rw [ih (fun t ht => hbase t (List.mem_cons_of_mem s ht)), hg x]
    exact class_move_iff hr g hs x

def admissible [DecidableEq X] (move : X → X) (o y : X) : Bool :=
  decide (move o = o ∨ move o = y ∨ move y = o)

theorem base_of_admissible {r : Setoid X} (hr : Stable G r)
    {o y : X} (hoy : r o y) (move : X → X)
    (hm : ∃ g : G, ∀ x, move x = g • x) (ha : move o = o ∨ move o = y ∨ move y = o) :
    r o (move o) := by
  rcases ha with h|h|h
  · exact h.symm ▸ r.refl o
  · exact h.symm ▸ hoy
  · obtain ⟨g,hg⟩ := hm
    have ht := hr g hoy
    rw [← hg o, ← hg y, h] at ht
    exact r.symm ht

def validate [DecidableEq X] (step : L → X → X) (shortWordWord : K → List L)
    (o y z : X) (path : List K) : Bool :=
  (path.all (fun s => admissible (run step (shortWordWord s)) o y)) &&
    decide (run (fun s => run step (shortWordWord s)) path o = z)

theorem principal_of_endpoint (step : K → X → X) (hm : Realizes G step)
    (o y z : X) (path : List K)
    (hbase : ∀ s ∈ path, principal G o y o (step s o))
    (hend : run step path o = z) : principal G o y o z := by
  rw [← hend]
  exact (class_word_iff (principal_stable o y) step hm path hbase o).mpr
    ((principal G o y).refl o)

theorem certificate_sound [DecidableEq X] (step : L → X → X) (hm : Realizes G step)
    (shortWordWord : K → List L) (o y z : X) (path : List K)
    (hc : validate step shortWordWord o y z path = true) : principal G o y o z := by
  let move := fun s => run step (shortWordWord s)
  have hmove : Realizes G move := fun s => realizes_run step hm (shortWordWord s)
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp hc
  apply principal_of_endpoint move hmove o y z path _ (of_decide_eq_true he)
  intro s hs
  exact base_of_admissible (principal_stable o y) (principal_pair o y) (move s)
    (hmove s) (of_decide_eq_true (List.all_eq_true.mp ha s hs))

theorem forces_panel_of_paths {I R J : Type*} {A : I → Type*}
    (coord : (i : I) → X → A i) (o : X) (rep : R → X) (panel : J → X)
    (axisOf : J → I) (move : R → K → X → X) (path : R → J → List K)
    (hr : Represents G o (Set.range rep)) (hpres : Preserves coord G)
    (hmove : ∀ r, Realizes G (move r))
    (hok : ∀ r k, move r k o = o ∨ move r k o = rep r ∨ move r k (rep r) = o)
    (hend : ∀ r j, coord (axisOf j) o ≠ coord (axisOf j) (rep r) →
      run (move r) (path r j) o = panel j)
    (hcover : ∀ i s, mask coord {i} o (rep s) → rep s = o ∨
      ∃ j, axisOf j = i ∧ panel j = rep s)
    (y : X) (i : I) (hy : coord i o ≠ coord i y) (z : X) (hz : mask coord {i} o z) :
    principal G o y o z := by
  apply forces_of_representatives coord o (Set.range rep) hr hpres _ y i hy z hz
  rintro _ ⟨a,rfl⟩ i hi _ ⟨b,rfl⟩ hb
  rcases hcover i b hb with h | ⟨j,hj,hz'⟩
  · exact h.symm ▸ (principal G o (rep a)).refl o
  · rw [← hz']
    apply principal_of_endpoint (move a) (hmove a) o (rep a) (panel j) (path a j)
    · intro k _
      exact base_of_admissible (principal_stable o (rep a)) (principal_pair o (rep a))
        (move a k) (hmove a k) (hok a k)
    · exact hend a j (hj.symm ▸ hi)

end BooleanOrbitPaths


namespace U43Cert

private def tableB : ℕ := 0x1e818816f1d716c16a1ff1f81d21d41ca10c1d313f10021013011821a1b511919616715f1be12510a2201c910b2061331071b318d1771bb1611591f71d01501c01741682281b611a1bf15c14122a1f4149631a0a12122115b1402221ce14e2181a514c1a31731641fe1a116221518413421e1851351b811c1091cc12510813e1371106126061492091ea1e621313d0b522c0d70b11cc11710e22b0f80a62290e60ca21c1561441fb1761611c01b91192251a21631e51bc15a1fd1fa1911d517116b2141be1482071ca14e1bd18716e1d51cd10b234a0a15463359c148221a070fe1cf18a14f2141cb10d21b1fb19522c555149230205148a2d9e419a62b9f61492325a71542159ff1051d81721662231b711b2221ed16a2111ea15f1d016214021f19a94ba315e019a21c9610d85f61c10fe2235cc0a32081cd14d21c10a0f922e1310cb1c218f1752071ed1ec1ef1a41652240d70b41d60f807514313210f21f0e60c72350b10a122d0eb0af1c10eb0832330b40a161ca0e1549f51dd9371fd1b615820918c1351b419418e2101a51091d11b11841e81a215c1d71ce10c21613d1001ff1631411d119315e2061a01101bd1a115b1be1441171eb17716022715d1422261080f920f1b118b2111b218c1d81cf10d2231951902171f01e920118917020a1f793522e5771486359e319a2339f41dd6146061db6329e31216291dc1482121861361e918a17222f1160ec2191a011d2041b915721d1ba1581c31bb11b2141f01661c319017620a1aa18060f1e81211c25c00d2636600149a359a710522d5e11db6345e31da636a051dd1dd1c1155233200127a341e01056311da1a723520a1db2301a61552241e1154a2c9f31df230a001df22d1a714723419b14b2340f70cc22c4a448e20b20519f20e1b31862001fc1ad2121e71692151e51932181180ec2201ef16b22e1da58a12a11e0fd2360ff0ed61b1da1b82059e51b66329e01db21f1de1da22b1dd5dca2a205127629555127a279d319a5e65b5155223210154a16a011da22819118fa3618e98521d1fa1752251d218820e9ef5eaa351d2584a2f19a5612199d819a6145b80ac6301f40fe1e41d6105a3699c0fe1d55960d82049960fe2165770d221858a0d2a071bc0a3a11a0f0ac219a0e1df1b81301161bc18b1341ec1d416c2271d25741cc97555022f9e61652139ec15a1371330cb2321260ff2149ea55e1b815f55a22699118e2019fa1941c91a414da2658a149a18a011481c919114b9e45ca1946165c31495f81a753421e1e61672239fa98718e1881375e81bd0d2a2e1c30ac2262010ac1ff9d00ac2281a419b2051c417c20e1691602022001ac21f0ed0b322b49f06b61c1dd9d81fe5d71279de5d61542255d51275e05cd9752231dd1d39e39ce174a1d5d10fe9f718f17321c5f89682165ca50b21b6060d21f61ef9415ec99c54061e9eb93d9750b40335404ff05b1c10f70b71d648e473a22a080ac1530fd0f2a2f1dd1731b219618523318f18b20418e1741d81c998c22f9ca58b1e258796f6319ed91922e13e11d1f55cd9851d31ce5842291260b32240d506b1bc06b45d21b1b71592165e61935ed9e51d89ea1d695ba2a1d250b5ce1875552055cd1881f51cc19a1f71f49ca5f81dc5c96205d40d220489742414313f0b522e0d502d23221f00923022b00923522400923422d00923622900923322c0091b445d4551d08728635b50b305f1d145583d1dc4db4591b80ad06322a0e80af2300f50751d317d10f22c0ee0c92360c709a22d0988722301010ea21f0ad8972331060fa2348e505559658d5095cd8cc05f1cc0a405d22d1240b720a1f21a82011a315d1521381041c917710c20697516821b18f574a131731542001a25712271f91701f81bf16f2211f716e1c21ba11a21913110721a1941685e5177167a3516551a2365649165e75d1118a131df56122e5f81502145cd54e23498650a2321d99329c156515c2369ed95ba3558d50820a5f051020f15e15a1c35b555822e1b655721f1e110522b9f312762a1df99ca295f61df2209ff1a62255d119b19d1821462245e014720f5c21a61e41ab1971ee1e31b01e11ae16d18113b10420c1de1ac1dd1531286299f414a22c1dc0fe62d1de1211db5d654ba245e41da21a60719ba229bd1a619e17f14562b99c14a1fe19b5961f61f11c51f518d1362031f41c81dc1c719219812e0fd1da1521392171cb14f99496f16121999196ea341939639f71d21c39fa1c15841be18896e2281bc1275ba9a7171a0a9b996aa2216993f62b56c562a3316b9639e21b81499ef1de1b65ec1e15b5a195730d8a2414b12121d1fe0a39fd1b40ac9b150f090225a040a39cd5090905c915108c2140e902a2300d544d1d309f04721589704c6279370a314c53408c18a0f404f9330c90372160a40431a486344d1a28b401da1a9bf0d81e513d06a1b51b41579ca47501913a4e80dba101f50d82230f60319f793107194c0e602c1e78fa01011e8b80751810cc4c020f4684241c006b83d22f09802d9418fa01f5b10b705b2334734682340e80832310f50a621617d1512351060ee2320ca09a2360980551d60ea0b61c18974812240fa0c92298e58722160a00121770f60495f91f65091814a68541798778755ec4a60365ce4ca01d21c0810431824ca05917a4c706f1989010bf1784af88917e4ba8b69a10b605f14308105d1178c901b62915050c23216854e23418f14d9b950105b9f99260149e656006a17b4b107717e08386f1988af45922a1240cc2314a44681524a848314512b1141db1110d41da0c50952100d504c1910830361781040e31ab1800aba159cf5a55d45b41055e01bb0eca261db5775f65b19759b299c1749c05959071d91891732129ed57121f56c55762d96b15816a56514322b58c16863256756261e54f14c2081711655c256491720196354022696294123095d9181d356b95f1f556c15e5d458d15163158515063016e94e22c56f54d60798614c5f99bd10a17f8b44545e79e45172131511329ff95d55621b9a195c2061a295b5bf16451d2009761511fe18715020e94e13421354d93597614c14b1530a687e1794c28b71a79895511e8559110a2415c55a6295590b562c9931582305675571f618312f1f51eb1e71f41b016d20c1dc1af1a917e0fd1da1150e320d1f31c61db1781221f31ee1ae1db13811220b1c51a71a619813a5e156095621a6091272171df1cca27a101dfa331f61a6a351de19b17a14612c19f1830a2a1d5d5147a2a9dc1a661f20a1472021c70fb221a091471461391121dd1030da1df0d109e1e419913c2031e31c61f91e21d91e01ad19220d1e11c817912d1041df1200f22021e01af1df12b11e1fc1de1c71dd12a114a119c014a9dc58914ca201fd1219e21db1432329e419ba1e6081462361f31a617b14513a5d45d014a6315e119b2131f514620c1ad0fb62c20514a628a041452031ae0fc2066010fda151fd14a62e5e214520d1b00fc225a210fd5f00ee0145720b103419517506a1200ca8a81e44de4595e60750339e54c900e2190ad03d1ef90600d19649904f2364b04a017b0c00b31954ed0101954750391f055f0711aa19c19919b18212d1e18e04541461221151de0ba0661e08bf8911df0e20cd1470dd0cd1540e40b915549288614710309ea1158650f9e397251d22f14c11c1e25b911a1be9ba91923211b1181f39f09175d09764cb22f17c4c71f10bb87363155911617f5568c8a0c0c58ad1fa5a00451ee1c80ab1fc1af0a22320f64a51f34d94a921d09842f21c0bd0161f68dc45463157d57022d58b56f61f98c16e22855995621059396a1f31b35316181db5c32085c21055f39c1148a229c01215bf5bc1479f49b995f2121da1be9dc5ba15e217171567172556155a119bd1051f39a196a99c96051d5d11cb57da2a1a01695bc9724b52239b91631e21641425ef18a16c2185ec16ba339eb53e5ce1b854d21c5b695b5b517355c2245695445d71d10d861e5d01212135d80a36125430ac15694009022f60e0a39b591d0909b951708c9ce8ea01f2270f402a23549f44d1be0e50471370a002121a46804c20609804ca091a40a31a191008c1730e904f5cd0d700c22148e04756012401413f4b303f53d4b603795f4ca0365f711700a1304ff03713707306395109a02313410605f19411000a9098b301b5c90c905b10f4ff01711690c05a2179d30d857453306a99118907161e5b41a65e15b21871de5b11882281d91312255701331280f84941224eb09d1394e80939418830199c01445429d65a55905b45895082201b397d2125b158c23699097d1e590900a5d21440459e95d48ec2354794582330e98ae1de0d38861dd0dd0c31e38dc07720a4db46f22a4f44a52250ae46012b0f50ce12c4f50e05d55a51361a456011621a9a31a01cc9a25572279a1958a351a0166a1d5901251c517c0a25ea17d04a6295a55702045b790e5bf5a40fe1de9a393d1a255e14b1e49a195f9bd1b71a0628a210d81e756a0712180d601620848e02d9b94e600c5ba92401f17193f0719560d702321149f42f11d4a102c21e0ae4384f90cc0371888b10361cb99c12519e4eb0de19d8f84dc1f21ab19c19b18112c19e19a1981a919a17b1a28f70221a81990ab15850a05a1bc4f48211c10f60741bf07443862b5d911c2211bb54461b14814314b54293f1e51e09415e69e354021859f4ea1e959693f9bb5b453e60716693d15e1510089b28c701956f50a0415ca5b308c1f74f50465f80ee01195c10805e9f49cf4f913112c0f661e1a80f519d8f98f494247501c13b4fa4910f28e609d21e09882b4f90a100f1874e604b18892401519d12448d1d60e90821d40828401395130d99ac4e90e41385268925b18a100b9401330072311d60091b55250071ff1e80032181b80052202080041b64af01d1d587204321205501a0ac0900260d208c02e5760ea0141ef90f00a5760c703418250a02a1120b147e5920b20aa1540df0cf1558bf06651010601718a06b03c1318b703f21807303d2224a545c1940ff00d17704d0351ff49943123307c03017b51d0c62344b24a01c18bc04823607845815210107a17a4c90bf5724f70101f08830391f817607117b50082a9354ed01f9850b505a1ac1920a258c51805e98616b04a9f95e090f1fd51d51ba2a15a51a6299ea91922017291822511b51722494f8cb2049f28c71815094c660310307320f9f091617990f8c81f20cd4ad1d08e782121f4f40742110744609330d40965bc1b311c9c11661445b258b1431fe54293e21914111916114091a9bd13c0ea9dc1b793f2341e993e1f69bb93d2221d40039b95310069741560085ba8b101918f50704156790004156c9180411ba54208c1e20640329ef4eb0465ec0ed0115ed1a504a54e50005e9fb5bf8f993012e8f621b9c40f51a993f0f49b38b101c19e1138915b00e509522849f82b4ec49a00f1718a104b96a51301512e12688d0e38d749421d08245c13009e09613b0e60db1c81294f42131d30051d11bc0042091960039a109a00b53f93400722a1c10091c01b40041fd1c20032261be0059c95300071d01bd00422e20600522f2100051d51a40042071d70035cd13d00621c1cc0052211fe0042251bf0031f50680325350a601d1bd44d0431730550350a306a03a1f406383222704d01a0a308c0261e085d8320d809002e14903702019c43d42f16107203c0ac07103a1890ca03918316b01f1154b88b411e8cc87f5b25130221fe46402d1610e704923409b0522318bc0292190990122360884501f68a889d1748b600e19688143c1d80c605c22f0ae04417f91803122b1130b62324818642358c60992318e78ae1c20a0449a091804b31154b30861128ff47f5fc0d144d1dc09447e11d4cc01b2078a441e1d307403b1788b60a91825060ba97c0c345520a4ce47e15e8cc00d1e88a40351c30b006022e07403e15503b0315e70af0342098d64312320a703023487b0652294d64b21c41a71831a91a617f2058e00772004de46f1f30c20611451281201db0ef0bb1f44c048d1da1020f114b4c006114a1020ef14b4a949c14a111095a1d15d51020559550f22615610ea0955110d2175b190c2101b250b9ff183906a3350d10a1fe5974ca1de5955095f05d5100223a0b4ff22e5994b460d0d10a41fd17c4c9a2a54f5082269804b117a5514b09970c348120d1778b7221989507a031f55062009c114a5ff9c01469fe9bf1451f213c0fc9c35be0fd1fd1bd14617c14b12f17b14a12e17a14912d17914812c6109d81049e39d61476071d514560f9d414620b12f0fba0e5d31046091d114518015513c17a14713b1540370251e20920761a40f64285d09a310e61f9fb11c5ba56213720f93693221858453518a1851345d51c49245e11cb1335d49ab4f82305fb9325d152f0f79e49cf1319e25be0d215e9300719ec57206a1d54e98122130e50242220d542720e06402f1b80bd0281254e80135b50f500b1ef0ec06a1178eb02c1d80970275404f800c5100e80235eb59902c95b95902e9a30c701817114c00812549b0951f50b004012550603f1f74b300e5f80af0339b2536090a111669302179aa4e82165c511313312d0e71f553c4eb13b1258e95ad8d509e5d995705e12d4ee86612a89a4931b01234999c40dd4989ed0b503a16350e0261a98dc8a15aa0df0a05c70da09f16255d0261de06302b1f509c0571bd4f40165ab11f4e952f4e50e212e8e04d712c8f74615af1234e75c54f60df1288f74929bb5b609021b09702b1e58e804b5e65260159cf0b401818e55904a19318b08b5604b403919390d04a9991680225971440101959410065fb97c02c58454f02e18016e01fa0b51a04b19891684956d1118721f25a00141ba9760071f115c04617e0b504f19910206b0cd4b54a81990d00b01144c788916d0c80b91c04934761891130102204640472120e703122908786c23009605222d0960561430990212350874501e189d0891c207343c2010b205c2260a50441ac11505717a50703123111310122a0ad8642308c809922c8e70822070a082a2279f10b318214c4b21534b788617f0ff4c21800bb44d1e40b809495110101b1ff4ad41e21b0c804020608203b1204c90a911450607a5ee0c54559834c60c411190708917c4c80c19c81140572004ce0b818750100d1d74ad03520e0c806021308203e14b03b02a59656d50161f15d1009f98a60345f19a50145b297200799317c0222109fc4759f298504618150844f59210346ba0b17d0101f09ca00659750c04b1798cb0495830cd4721e88d604f23008406522d4d64b01024cb0b89c612047619c0ba89119b0e20c319a12308057095b05a1b64ee02216e51b04551a4cb05e1c616d0ab16310705a18d16907096855d04518c1670695d09b05262005429301c35ad09a9f41e7110a2020c4af9d794f90f62c9e910e22d10d5079d618e90c2249fa50b61e9ee4ff2149f290621a97650a2139834caa2250d509a2298050162b51b5006079990ff60f1f18b417e1108b2a0b1024a42125978c91fe59550820e1f24cca0b2088b11989174b020211108122517c8cc602161901a15960500a021e28ff22120347510310047e9800cf0b254d10247715b10387760b2015011fc1e88b762c5869072281fc10620696d8af1a819715519d17914717e15413a17f15412e17813912796c9320451d915d0691d215c07015b15008f6081e814a62721c14622621b1451aa1970fc21d21a0fd6236191469b89770fd1b71760fc1b61750ab1b51740fb1bc9960fd1a70c248d1a60f10bb1480f30aa14912908a1f119f14b19e17e14a19d18114918214813ba206111042049d7147218a1214522f2171461f11c40fb1ba1910ab622a151041b91940fb216a141451bb1950fc1cc9731041cb1720fb1ca16a0a21c91710fc5d09c21041f01cf0fb1ec1ce0a21ef1cd0fc98091901560d90e0141a2589007a0310802020c15804618b15304f1180d18b89ee8c608011a0d18ba55c1038bf1e38a809394c0b60171fd88181a1e20c60381be0ae0422098be8772328768531f384903e1ae17f0785711150ae22f0bf0bc51d0cd06d5f10d08742314850519560c3451a0c0b948258458301160c91c0101e793500620c0b5025a0d58c04b17856244912a1211201a74d947a1a60d40c514811f0c11490e10c411f1050c41291050aaa111990b620318a0cc2049f98cb2185920ca21760d4c99911208c821520288319411e8829f91124812165fc4c79f81148c65951158ad96455004a16614f07016c14e06916b14d08b98d15a04519015906918f15807016815708f22b09b05614b43d0272180db0792170d90761b44e94281f449c47a1d14944769340f209921e4788614f90ef4879c70f34d62160de0781d488d8795310f108812f0e10bd22d5eb90e6081cb11ca171549371559369339f31945352001911341fe5ae5132199ab9245fb5c29331e292f8f89cf1a49329af11207621c5a88f79ff9905311be5ab8fa96690b05e61e6150d21940f90719f958806a13f4f800f1c00f681222609f0242250e542720106802f1cc0d60281304f50131c90e800b5ca12602218752506a90f8f502c1c308e0275340eb00c1094f802358d50b02e93608301818751d0085bb18800a1c41790845a817a44e9f213b47c93f0da09b9a397500a2284a58401018ec03f5718b700e96a0c70335a39410905b71a713022819f0e89c09aa51319e8ec0e71c55bf0eb93d13a8e953c0f18d598496905e13a4ea86612d0de89a9c411f8995ae0d40981d95830231d28cb03a1a558502e94d50d02694e51c0261eb54d05a1a90ed8611384ce0a11ad1298a09aa0ef89f22012f8fa1af1435265eb9d713022f9af5131f11a947c9b395f00a56491902e14451a02e1ac17e8481fb96205ea221c609a1b912209922408886c1f385d02b1f683882821c0e007821b0d30571d18e70161e049287f1bd09d0572288794660ec0dd0889ae0e44bd2190dc0791bf09147893d0e288753c0f00d612b5240d359f4f40f01c51528515a88e70e112a0fa89c1c60f60f321a93c1261cc9c64ee1e85d91252269c852499712d4a7a1d5af0d75b112b0d616594f04517016406916f16307016e16208f2109c51261c75a40ee9e313612520f9c7924a0b12e0a79ce5cb09021708e02b9330eb00f1940f804b1910fa0159cf96a00a5b74a601820e1ae0d79b51384d61224ea09c15312b12116f13e04a1eb1860701ea18506918415a08b2210dc0481370db07b22e09406c22587b8619cd0ef4a71d399f4ed1bc1ad0fa20a1b38f96099c60f86081ad8f720219e4bc5411224f6a071c84f51b61394f454212b8d55ec9360085e95800239ea11603a9a095c02e95711b02615893e0269ed9aa05b5bb513020a0d0f286e9990e388899011905a1d81b04a11400e38a01b712809f52f0b501c14412e0601ac4970955b75260251a91a005c59f0ef08e2204db8291430e008422f0930501f112207d2228844669b90dd07c97d0f14d95fc12b8965d24db0d45fb11f8e05a50ef09c5fa8de0952271730029a10f900621614300521520f00421e2110032231610022171d80021a704342f21407201e20a4350241a70420310d80710411490340231e404082814803f0251e483c02d14803902c10505f0111dc45c01612105b0151e304701a0fe04601917c50b015a029320145ce96000760211602020394e04655715244f56411402d96d90d00f5631158125591208241190d185415d0d04c05080bb07e9a815345158c1020ba11b0cf8c22050930899560b701720907381a2170b20382100a50421ff8be8592330578531de44f03e59f17b84e1ad17a0781d50ce0579f71538ae58b0bb85422e0c20bc14c0bb06d60d0aa87422a48546d1511028515970c408219995b01160313e0105f95b600699251b00f20d8cb0259c617984854e12001220296304b14d11e44998d11242454f11502d96791c0451fb11b0691fa11a07018e11908f5f11c30b65c29928cc9c158d4cba039c04ca5bf1920c919893c88415f1524c85ee1be88395e11248297215388120d9bd0c717816a8c616011e0ad2154de0481b80dc07b21409103021309d06c21109187b5a10e28a71bb1238bc21206604e1ba0dd8629a30e40be2211aa4ed5c81374fa1fd5704f92239c74f822e5c64f760d12c0bc1ce12a0f62279ad0f59b28f40f21cf0e34d55f85420089fa10803a17d50c02e98b58602698c5320269fa52f05b9cf92402020c0e306e17c12a8881e958b05a2251ac8a11cd1288a09b313849f9aa10801c57d12d4601a80dd0979cb0fa0255a513b05c1c609e08e21a8e08291cc0de08422706104e2260ce05019712807d5b20ef86221d88d8845b10f107c1cf1294be22308d0309b30f30bc0f28ee4d956d12249616c0dd8db5661230dc2121770025b10ec00621913700521a20400422821d00321418a00221b1c300215504302722306b01e20543502d19c04202a0d206a04119a03402c19a03f0201f683c0241540390230fe05b0111dd0170101dd01800f1e106001612705f01520004c01a10504b0191da0180131db01701420b9180251fc5650229ee9860131fc18b01516d56902391911503110a0c58a85fc0b008a1620c38599ab11e86d5850c50c211150c8c01e08490441fd8bd82a21f07c04e22b87b86222a4be0292294790672270b80962208c803b2260c00be5c517f8301c718247958c1144162248c84bd1fd0bc06f98711407498411146f20409647a5090c5857a038a508a22309b07e20f4b003e1fe4a909b11150f0765f20c10ae5fb0c588698e0c44b817708707e2214b00421f50620591ad11e4525fa0c18a99971070209ee18e01f16d5570115c818142959297002c12010b82a1964a785921f06e0572100c20a71870bb08413812711519c0d387f19b0da0d119a0f00d00fe0df0d01230fe0b9a1d5830b760c1730b66081e70b521c56d8b421ba0c0b39aa17e87b1e61158b221aa0d0a69e51788a51f01208a42199ee8b19ec1124b09e711447320b5bc0af9bb1984ae9ba1790721b917a0ad5611371041601360fb15f1350a215e1340fc1120fe0e398a9430fd1891420fc1881410ab1871400fb1141050f220609d0561b449486d2050400212044db04e2010d90515c90d48bea151c44ee1b85ac4eda095690ec2145ae8eb2131ac4eaa0c13a0be5a21384e92129b08e89ba0e70e39a312a4985cf53508c1d40e54321318d701317489a0469750f70119a898603719095003a1c41160185e69cb0089c7153056a0312a8535801384879a20e20655bb4ca01c9ea13c05fa119c84e61a11390bd9bb0f24e519f14d03619e10e0409af0d44649ab90d03f1fb5680411c558b03353e13a8385c50f10685ac96403756916503a5fb9ac01b98013a0652100ce0521a409d4511e345c41220f0dc03020b13948520e0d306d5b50da8bc1690e48e05670e20de8ed0e38d31930e286159212889b56f0ef0e096e0f10669901294de56b0dd08d58f0f10dc5700f30db93e0da49c5860950935850e18ce18411f8d91ad18f05f9b30f70259b050a01811c11808f9f250a02556d1500221fc95d01320c1d200b9ee5620155851538219fc19002358411403117890d04c6029fa00c11e90c02818615204710b0c58595860c48bf1160c348919f17886d5580cd8c250d0c10ba1630c30c01f444f0442204a90881d78bd44922c0a704e22d0848621d64be04822407806721e88587e21409608921a4b203b2130be0ba19e9994621ab1824305b017b0799581124161f71114792220a885322b8c64bd2070bc0549ef15207494e4bf0bb5570cd06f20f09688651010345760b0cf0a52120a809b1fe4c603e20e06705420809b07f5170d18766024ae0801648ba0b91660c388616b8b80802258b88531610a80872154c60421e20620549b015245222108807f5ef0d10791b81834a61b717f0a59b51814a49f150002099215a01fa039ea00c19254d0119af19882915c1520285ee16602c15b11242a1b618244d15351b84720d9ed00b17891a02195d11e04c2010670591e84a787722c87606e2284898852060bf0a71710cd0841e90d14a91ed0d007f9650d04a81210e10c198f10e04a1e910d0701ed10c06916510b08b16152f8e696012e8bd15f12d86455e12c0e51d81970b79ee9d78b69d61644b56025d50b45d416d0b318192f07b97511e0b21d39920a61741208a59891524a420c5d18b19881538b01789764739f25d04a69cf1814a59ce19884d5cd17b0a458d8c20aa9900bb4a958f0aa07f5684a808a1cc9994af1cb1820ae5ca17b4729c91980ad12811e1051110f10d814410808b1e81b41041e71b30fb1e61b20a21e51b10fc1311100a213311d0a21270f00cf1521220fe9d71a40fd1f91a30fc1f81a20ab1f71a10fb13d10f0ab15113f0ab20b56f00c9eb1988289ea17904717a55a83254f4c008a57010207a96e0aa08921148986e18a0b80882048c84442180a907d21706f0659c411405059111144821588747a9940c58785f90c447b21608507a5f80c54295950c148419756700b9fb1790219fa17e04c98e17f82b0dd0d20d11270e40800e40d00ac1230cf0ac1f11a40839a317e4825a21814551a118208113210008f13e10708b1d30940561bc49386d20a83802120909206c2088e004e14109e8671d80920515408be09e5b70df0a72078d38509b60da8585420f007c2069a88ee5b41ae0ed2059a38ec1fd1ac4eb2049b08eaa0319d0be5ca1280e99ff1af8e853512b4e71cb1228989c89190361b71a208c1bf0d543293d0e601355e8d704695f0ea0111ad15c00e9c551b03756615a03a13c8cb0185b71910089ae178456a021380539830f28875ce0f146555a1394401c415800e1cb4af01c1d21c405f5680ef4912015c74e69c912a4bd1391360e59ab56203693212c8409ab0e286419f95d03f1e916b04199f1900171a855703319d11c8389c80da0685d75a84e69f919d4bd9f712e8e51aa98c00e1c894f03718e17003a5e95c601b17c12c0651ac58403698e1288409f813a86498e0d446158d0ef4ce58b0f34d31be0930521d00ce4512000604121ff8d98501fe4de0305f212b0859350d44581c309c06d5340bc09598c12949d9cb11f07c1fd09c06c1ca0958671360e14a79930e385c1a00e20d35d90e14dc1ee13949b1ed4e00da1eb0f04de5440dd8921ea0dc09e5e90df4db1e819f8d71e719e8d69e619d48e9e513b0d59650da0661640dd8931630e40ce1620e48d910e10a08b18a13c8d798913b4d698713a0d51a85660171ae56c05f9a30ea0259b090c00e19d9830621c790001816812a85c98812e88e9320d449215d4ce09e55c0df89d15b0df8d31030e20d21a511608f1c20928525f009e46e5ec0df0885ef0df47d1aa1770a197612d4a019e17489f54e93c00d9c618d03f9d916e0415ad97d0345eb5c80171fc12d8589d20f28425af50b03355012b0381a99750689fb0e30639c71a50399fa12a03b1d913845d1d78d94565f90d44535f811f4871f70e148595a09e4915590e209d55812389455712309c2051f600120e1f50022001dc0011f41f30011db1da0001e104c01e12704b01d1df01c0131df01b01419b03600b14703300c1a601f00d9f256c00c1d91814289d219884717b55003256f08a0865eb10347a95a0cf08921d87e86e1730890882084b244421c08607d21b0770659aa1120505e610304821a8878865e51034781ea0cf4865f00cf87b21908507f5ec0d14295e70d04841f118f00b9e917e0211ed18144c18256542b1a00cb08b58013748317a13688217f53505517e93448119609c85259509546e5910e148899411f87d9c55c28a19f013a4a09ef12d89f96312f00d1af55903f1eb1930411b05a00341d95af0179ee1a98589ed0e30421c695b0335651228381ec12c8689eb12a0635ae1440391ea13843b9e90f285d1e88d34565e70da8535e60f04875e50f008590e4d909e50d0d489d11f50c09490b0e149c20a1e40012011e20021e31e10011461040001e01de0011df1dd0001dc04701e12104601d1db01c00f1da01b0101a603300b1450fd00014a03600c19b02200d99914f01318257041617b16f82d19896e8275590bf0805690cd07f5930b907e1c306f0581c287c0541c107d0511c04ba4621bf0a847d53c11506c95f0c30301be0ba07c95e0c387b1670b987a5720808791bd0bf06556a0cd84e9600b98781a00800771bc0bf4671bb0cd86c1ba0b98769b90b905257c96400f17b16641217a56c82417996b82f1b808606e5b71030569b60cf86d5b50cf86c0ef0d80c51210f308a0f30c40a31290c10a35b41970751b31794741b217e06b1b117f8731781330721090ec0ab0bb0a30951170f90a20c30ac09e1730660489720dd87d96a0e409b9710e48539ab99689a59512c8991a91948985ab16901b9b056705b9424ed0201af1930195ae58500d19213b86716f12b83e9ad51801c96e0f286019e99189759012203d1ac96b01d18f1288445701394439ab18e01958d12c03e19e58c03d1a918b43c18a08d0295890f10851880f309618712906e11c8d309511b0da89411a0f08931190f08921235164915aa13e03998612d03b1a998505d19e18481a0ba49208c0ed0ca08b18355901317f16981618256702d59318142756c0a90805d911147f1500c147e1d80770581d787c06f1d607d46d1d54c24621d48b847d12f12046c1750bb4301d30c007c97410207b5d20c447a5890aa0791d10c006518810204e97608a8781320c18771d00c04679cf10206c5ce08a8765cd0aa05213111506b98d18000f59017a01218f17f82417e16882f1cc0a906e1cb1114569ca0c446d5c90c106c57d08a06f0f00d20b917d0b508f9090e389757c14347517b54287417a54146b17914087315393f86b93e0cf46f4db0b806a93d1200720da0cd0ac4d94c00900fa0b108f14c1300ab0e80b70690eb0cc0690e10d80aa8e08a80711020d40a31561250a20f50b60701010f80705a517842790e0d04591a44ba8589a30c30509a20800575a10808561a011e02f11f0d808a8dc0890711521258550ea0a608b0f70af08f1770610489760ef87d17512949b9740f30535c417309a1a917209919d9714985c597001b1c756f05b1364ee0201c816e0199c751a00d96d12e46756c13903e9ae10701c56b13846016a13b49716912b43d9c616801d5671228441661288435561288979c516501956413a03e56312c83d56212d43c1180df48d1610910295600e288555f12389615e12306e15009548d54f0f189454e0f309354d12989254c12248e11f10a8910c249c0900ee0b408f9170f248e5c49320391a995d03b15c13b05d19d15b41a12950808d0d38bf08c1260c708b15112905812a11086819f55a01d19e55984419d95844355713b4359560e44679070e106619c15500119b14700019a15400014a02200e14505e0060fc0ab0010fd05a0071460450081531440279a50aa4591b44c28581b30bb4505b20aa4579b108a45657d15202f12408f0831148ec85512351d0581511394685a815001d19d94f44454e13a44314d12e03514c0f38670e40b54661a714b0011a614a00014914800014701f00e14605a0060fb0a200110405e00714504a00812010e02b91c0c445413707a0539360c50521350c18515340c485052408a44f9330c404e1321128325310aa0480df0d20804de47e06a93011e04d1114eb84c0e90b804b0b309a0704b209804547a06a0610c90a106987f07106611f50f86512b51d06492f91c03412e51b84212d91a06312c91901e12b51881a5170f08620f34cb0611294c74600d90c605f12a1160350c809c05b0f60ad05a91c11582b5440b985414307f0535420d10521410d08515400d08504ea0b944f13f0d004e4e80c584753e11483213d0b90481130804490e707e04689d08c07711308b0758e747305e4b30958631128f984d1034f84478f70aa8490f60a80460f50d144c0f408904b8c849f04a8918860710ff0e60708e54b004509409046f4a948d06a1060d70690d58c604a9261110328ee0c40311250c14305240cd02f4ce0904591024d702d09906b05a4a087205e5100df46513850f46453c90e03413b10d04212e50c86313a50b01e1060da46313950a01a0f34ca45c5090e10621000f08614ff0d445d0e40b40600b209205f0e94a405e0c909e45d1385084351234b105c0d30b005b4f448105a1235010440dd0b704312250701e11f5068420f00af04012110500010404a00a0fb0700020a20690030fc08b0041030fa8329260cf4319300cf03051310242f07c87602e8d685902c0a705702e4d605e0550c309a82d49987702c1298cc0445010f104312890001e4ff0df44211f0750401270fe0000fd04500a0fc0690020ab0700030fb08f0040ee0d102b8ed0d042a8ec0808290eb0d04284ea0bb4274e94ba0250e80cf4218e70bf0200c209801f09308c4548be04f0370870780410ae09103f4e60cd0240e50c002207486404a05104603808246804548504804106d04b0400e40b683e0e24cc03d0e38cb03c0e20ca43c0e14c983b09b08403a8e08c80390df0838380824660370de0810360dd4c74350dc4c60340db0ad0330ed0c502b0fa0c142a4f908a4294f80c44280f70c30278bc46d0260f64c20254f50c18214f40c00200d50bf01f8bd05402385304e03a4be05102609605b04f0884790414bd05a44d0bc44903f07486103f0bb8a10240a006f0230ba09f02206005704b4a589704a09b05f04907605c0468ae48e0450d70b90160d60860150d58b801308705f03186205202e87945c02c4a948e0140be0470330bc04c0360f34b703e0ef4b683d0f28b583c0f18b483c0f00b343b09687b03a4db4b20390e18a60384a588d0370e00a40360ef4b14354de4b00340dc0730330d48af01e0ce0ae01d09d87201c8d34ad01b0d20ac0000ab08f0054e60aa0160bd0a90150e50a80134a703743106e03a03006505602e0a703602d88484002c07f4640140da8a641e0a509301d0ce44d01c8d98a401b0d80a30000a208b00509b04701885343201749a08a81209907a01109848900f08805b02a07d02801906745002604803e02547846002389788601007b03d02244482902008404301f08502101d09604c01c86e82b01b09508341a09408201949345501809288101708802d0184a10800120a007f01149f87e00f87c03f82a07d04102946203442847d42701786c45802604203002507c03302487b43802347a46801007906302206503982104e03b02007805d01f08e07700c46703901606c03b01547645d01485281a01388742401c88542f01b09e87541a09d07401949406b01809c07301708d07200e08c07100108b07000909706f00c06e01901605603e01586d83d01406c43c01309106b00e09006a00108f06900906502700d06405900b85803481205004201186305701045641e00f06202f00e06105500d05802b00d06805400b05301d01205204401145104301085003500f85d44f00704e03500c06703200e06604d00d45c04c00a05b04b00205a04a00906384900704801a00c06004700a05f04600205e04500903e83200843d03100603c03000b03b42f00a03a02e00983802d00803702c00304402b00804302a00602901e00b43582800704202700a04102600903402500404002400803f02300303302200583c02100703902000403601f00501a01600601901500501801400401701300301e41200601d01100501c01000401b00f00300d00c00200e00b00200800700100a006001009001000004003000005002000
private def tableC : ℕ := 0xa210fe0f2a1d1304f42319590f2a355481306279460d861d94b0a3636156127a2752a0fca2195609aa3554b12fa2c1ac0d2a3552a0fd6331298fe6319320f1a2c559127a339ae1286365580f221918816f22d1850be6335ac0f162e94613022f1490a3a365320f32325580f1a2f5460fba2f5a60fca2e52a0a31c41a409a6320fe0d22191b21516309450fc2291a60d85bf13c065a2b13209a9d21bd08f9d79a906c23315909aa1f98a12962d5d712722b1ac0f222912a0fb62415512822714912f1f71871759d45c31302211550f1a289e212f20519a17220716a10f1c3133109a2f1314f4a2e54513122c15812918117613c21b1821751f41a21651f916b1511b517112520d12b120a2954b13122b95512962d5d313062a5d70fca039d20f11a118a1661f11df10d2330e30a221711410922b0db0bd62e9a612fa15a0509a6319ae0d222c53212862994913023012f0f41e25b1065a0296d08fa344f40d820418a06c5e35bb0651ee9d608b5f717408b215a0706520517f1711ef19d1741d61af1289bd5a70fc2241270fe2025c60a3a179e30fb1b115a0f29a954a1306049f90d860d5e40f221d1450fba22a190d262a5d30f11f71d509aa20a070fda329590f322415809a6349480fb63494b0fc6155f41312262021292271481312249ac0f31a71a057220718216e1e01c410c21520017b2221f617c20318610421418716ea345490fda1c93c1312301480a36369550d262b5ae127232156128a0b9f9129a221f713123155612962d1a71571b118510422c11307e20e1b21221bb15311e2201fb1be21c21317a2261ef1802011dc17421a1380f920d18b10a2181b71842221f51a01b419612422519813920c1bf19c21f20a1eb1ee19913b2061db10ea1c20508b18113303f62621b1476055bf0fd21a1a515aa191d50fd20d5af0fb61ba0b0a31e45d612f21c1c01b71941440ffa26a0e06c1f818417a1af18258020b1bc17c2041c01792161fd19d2281350d01a91971691f11e01651dc19698120219a1392132041ea21a1db1282095ef5226175e21282281e30f2a305fa57f1e35e09a01a218a10c1f41a110d22e0d50cf1c313d10622a1200e42091681502270e308a20911410b23511107e22f1130b02290db0ba2341150cc20a1fa1bf20e1840a321a9ee0fb9f39d21305f05e09591f21df1322305dc50c2295b95986255740d2a031d406c9f61875451f818852a2245c75222245ea5231db9c512f16b13c12221b16a1231db9c75a15ea1d41a21f918116f1ee1b7971a039960fc2019551395ef53a0fe2211110b02311150bc2241340cc2310d50ce1e11db1b82281af147a305460fd61fa0e1a51f39a706c96b11005e2151fd1801a91350f920217f13a2281691361e21df97c22620117b1e057a14a21715013d2001725329fd9711592355ea96f22c0e20d19fa1e456b1d21b956a1ed9a61261e20e104120309204a21755a08b93a0e403f22e1340bc20f1e50ff2162001dc6099d10fc21a20090f20914a1275fd5a154b6005a21486215fb57622d21890d21c2070d25ef1df1a62015e0946a145c606c55413905e1100db014a14984129613981145a2958050d22a9f697f2285f096f6011a91762285ef1751df1c41666001c316f9fd1c516e2350fa0e21144b401821416d0d81824bc03306c04804408f05e02e06505e02208b05a02e06c05a02206504803f90a0950149264d500f1f30d40439500de01499d10b08c1888d501e2199a408b9c319608f2265f10d81c59af0656091d306c5a292605a21f21b08f1a112b04421a5e406517250a05a20892a9142280d40311df8db01b2205f408b22260515761b6040f31d91900f5a359c796ea2c97c95122c97a90f1b51981725eb9b215a5f15c60f39ee9c50f21c31a70f19c29bb1281f41bf0d21d41bd1279bc98252a9f51bb50ca0e1ba56861d1fc13d21f20c1b96311b716ea2e97c17520620558b1e11b59049dc1b315a1d39b29802085c41532221de5851c29b10fb9be9815561c09ae1821f312b1211bd1361101f01b91a41fa1f21c61e41b41521fc1e31a32121ff14c1e21a819b1c21ba1245f49d51576031ad54a1f39d11ad1cd15e14c1e31d61a52001ef0ff1d71b01771c513310b1d61371261f61c716d1f81ea1d52061d41671fe1d31831e61d014d1d21891702081d110e5f99c61471c45740fd5d71c31ad1c55c21a51c119314d1f81c00f56251a4131a0c9a28fe20a1a195561320d99a2319a096f217201523a2117917521a197110a181bb52522d9f519a1831545461d259d16b1e497b56a20e1881761d61c057f1f39be1982360de08a1b11781542320f80e52240cf09523449245922b12c0b422e4d446b2350da44f9f68cf05f18290605e5e04bf03612b8d10182320c20ba22f4c00739c08b005f22589104a98111101b9060c200f1b10c101d2361050e02290af4919f39961271c30940161e78af4ae21d11f1052010bd05b2318a088d18a8738381d588603d1441080e11cd1194d49854cc0185549130145a20f80331e40bb03d21709202696a13803f60d1db08b5f198408f2351450d82229c4065a0b1b506c9b255005a22a54a08f5b31140442255d506598796905a61307e0199bc87e05b1fe9c69141cd5184c11ab9084941d20dd02d1a90cd01d9710e301b2124f00cd21052e8931c18ed4da1cb4ec4dc1c98ea8c022a0c00311b389501b1d58da42f9f21a916e1d497c1711db97a17222d0da0261c64a18532304e14a11ce4ef8941c913e4931c18ec4cd6285c208b5df98503f19053e4df2231e80ff1c71a009b1ea1b709b1395050331db0df02d1d81cb0f515712d10262f1779201f315310aa0b19b50a2201c71bc2171f29512091f050f62c1ec1372161b50f32189b25491f31c01661d65be9651f51b34f41fd1bd9512031bc52522f1b61781bb95a12f1ba9320e46139ac56a5bc56b15821b1b493d62717b56521d59d16623517e1539df1d11b760a1c357560c1c5176206149933a211fe18b1d091b0c11fc5d58e461f5b50d81b455912b9f89b31589f69b21aca3619f16861f17e1381d11a90f160a57154660c1a657220658a17820f1188dd1ab9168929b555313b1b01850fe1f81b19982141b01971af99c5811eb196182a171e414721d1a60fd2196151ada162141a51c916414d2182130f51d35bd1ad1f51bc0f59f75bf1ad1f61be0f51ee5bb1471ed1ba14d2201b852b1bd1380d01f21eb1a41f01c619c1fe1ed1e42081e31672101e914c18d14711c1e21de1731c21b61831de1a71951c81a51621a719b13b21e1dd0f51dc1800a41fa1b90a422a5d4157a1c5c41ad6219ae0f360b9f11a5225a201ad1ab16114c20a1f00ff20d9e21a520c1f20ff2046021a52011fd0ff1ec1d716c6161b69331d61860be1fb1f516d1fc1e11d421e1e91a61d31ba1521e71ce14d1da1d217e1d11b81a32121a619e1a519118f1ec1da1af2231e71ae1ad1aa15f1e51c11ac1af1891771d01ae17d1ad15c1431ac16414422207d85313c4dd42422c4e14772110f08df9ea12008c1960e10201af09102f1a14de01e1e407f023a0888a0509ef1ba05a1ce0d40c522647703d2024e10162278df87da075a41572061a314c9fb1210901cf19e0f517913706d18b57c06d1eb19c0a419f19b0a419a1250d997612406d1de1990a42341ec18b61c19f18661658a0a35f59ae588218187956a0b1fc9869f71ba536a3117e17821058a12c1421070c21b81851841b453f89298f8eb0de1554a84961ad14f11a1a511d0ee1e19bc0441529230665500f80179fd0a202a9fa9090909f11a30be1fb1ee5a21a75a1579a331b819761d59c19a5bf15251020b1be1a01bb1210e41f71b312322d1541371ee19f1951d798817b2181d51791c259d9872271eb5251b499793c22a18b11e1d39b359c6071891681a3150545a191830d062919f59722b19a17b60e56d0f39c096b4f49be56a1496071ed8f9a2e17a17623398097fa361dc1985d519b55421d0de0a22031781262290e50b42340ce09523349246b23012c0f82364d445922b0da07314a0bb0635f08ba05f9e051e05e1878fa0365ef4ba0191385050189b28d10332300c20bd2324c044f20088a05f1e206b02b1334bf0292204a146321408d4431f98914311d70df04613246042f20e46104a53a4c201e1b545104f21a0c00430fe05c0231c68d442f1c50da04a2260924231484e90672270e00bf22c49147c2248df8861ed1b61961fb1d15391e317953a1e19ae1101ac1a316917d0f786b19e4cb4731dd4ae44f20d09301616c1591546021739206241b6153a351524bea34179951a2615255012a05c42f1594aa4641da94810a1a05530222005ed03f57f16706d19d17b0a497a5040901a04be08c9f05830441a312c01f1e80ad0591e94ad0a01731695492301b89686361670d0a2b1eb166a3259c565a2216711e17395615014713f1031458c688e9c617716962b19910b1c51681062041671269f61b156622a9f856518395511e23311f0bf21d8dc8869be0b002a0e44bc0291d707302b1c20b806322788d08913c06b45151e4cc0172078598389ed91201f2054614311e30dd0461a41701501e64cb07c1ff8f78896095d21572081e114c1e01a114d1df1a214d15a0b305d1571411011560eb0679950ba03420156c0449954e001f61617051063319b1092141b310f96d15410e20d5bc90d61320310c61b1e70b022710e90b1ed10a4fea291679091458510272090930242210880422350b38941c30a00601c507d03e15890786e2151779061e11030a09e91960d119591c88916d09442015e4a94861e58f64739268d101721548941a1a90af0382280a10521ff4a10839f657303f9da8e202c1dd0b947195b0cf89c1d94c74b31e305901a1ac44a43c08f03f03a1568438350f205000e0a302a01e12f02901c1d60cd0119690e300f9b289500c23422e00823522f00821f07d4630f446002318a0dc4242064f008821e0ef4dd58c0e08c319817f0d91dc99706d2220c042396b91300a1f408d82656a11301e58353402c1d406102398291100c5b40ce05017b0f904858d1890d4a1320605a1dc10903a9805680221900ed87f2104da49921c47785d1f78df0162318dc87d1894ef8881a70b803d1a60eb4471a518c15b14b11786e1490e649d1f11a858b1891861551c25b99889fa1d71871b458654b22b1fc1362251a857862320952c20851a4d45aa1135071ba9859481a89408921ca4eb0d59da4ce0341c099504456c51501f12491d04a19552a5101f716c909a341fb10f23210e0f96361fa10d6339b990c22a99e8b0a1418390ba1c10e50a5f91ed90913002c0281ae02b0261598518321bb09402422c08702522708802521d0870422328b88945884fa00d1d607c0601f307703e1498c888014690705519595810616c94e8a01e89840d118394f0891bf0940461e688607155c0b48a81108bf01720b87c41a1bb08903822d0860521930c78a11d890086b5730e502c19914e04a15e0f68af14f0ba4810d80360150fb0340140fc0500131d304f01a14684343c08b04403a12703901412803701309a03601014b44a8350f103400f0d20330150a303301012f03900f13003700e1a603102b09a02a01b0f10290210f202801f1df10500d1bd0c101151e11100f1728de00c23022900818810600b5e08c200c23222b0089df10a00b23623300820e1f900696a5500099a24e300a2312240081b58df81d1e40e60741cf91b8e11449190611d10b905d1350f8029a0c4a205b19a10e02e9b78be03a20a48a0191529220221fe55109014a0910325148e30135fd8e504060012c0101b491b0872169f908f9861710446081f505ea189a303f9ba07e0375ce1a70c21cf4c508d21e8d78611114ee4b65b616e08c21c8d48275334db00e2014e00151cb8ea0912124e84c093f8e70951de59a08c1c206102718591100e9be1150451c05150152011b40092190dc81153b4bd05097c90404858b97a02e5f29b005a9b51841471b418314d5800d00905eb0f908c59c53606621117d0ff1fb17c09b57b13d06617a17909b9c717806617e17709b56610e0661ec17009ba321de13d6261ec13562053c09a54513b5381f214853a5f094b1396121e48d5a151fe9386111a90e52086021376271de136226a1e0db2079d05155439171112101af4951b65a41351ce53c13454113b4da98e4e9095a2060f9115ac13b1332121c411f17e16c15a2121dd1592111e61581ca1921571c919415621019e15558a96d14718916c14d18816b14c18716a14c1d91ab14b19f17314a1e81d01491ff1cf1481cc15d1471d81cd1461ce17d14517415793c17314c13b22520500697d5760401e10bd0391da13212619558a52163259d52563412490422f9a0523a2f9b79222285e848a6251a35219ff1d20fa21f12490621757d4a21f41e19202211120fa21d8a00612294dd47797308a0395720b40365544bc0285718f800d1f88cf02a1a48af43519605903523007f47c1f78734605a18b40121d206b03c21945c04f2074c487623307904d20449304114903883217015b4435ef11f0451c487f4431a708d02f1ee0dc0202344b909316c54b11e1dd1a40bf9f91e607e1a311d07c19e57410517315b8af5914c60bc1ae49846f1614ac47d1948ab84f15c0ce4679600d18aa2290b203022b4694581648c908956307e46e5620cc4c82328b586853a12600b19e1660455830b003450289c08a55d0fa0a81935008a01e98a787751d0ce06f5034a507e17d0b38a72334cd4b99b30d101220d0af05c2030a10542154c10410fe0e60701180fb0ca2074e181d1454970701d40d60761d546405715803d01618a8e787622f09f04d1a70c30741bb1170571ba8ec8b15400e34982224964721568638241b11070721b013e0b21410db0c419f53e4eb1411154d622352e4dc1400e28975ec5dd01421688685d5868fa0292188ce05b97796e02217512402e19956502e1f58ce01956790c0229b81980901138e40136131340405bc13401019e18c09f13b52e087a2d9d108f18853504420a1b405e60c9da03fa064ba0379cf5c68c220612d4c020f51688d1d00d789212d0c24b65fc56508c21f8da82752b0d500e9f80e20459f68e20152114990912234e887f51a8e70de98d8e60e51ec92e0e913f12c0971e891a09f17e92208c1d107f0279358de00e60a92c04560c0e50152069f60091d19c10e36041de52b1f14dd8111c648047214b05d8241af0970762029ab51f2090eb0722085184b258c1134c422688e0571484530161a90e90571a89080b158d0d50981b08b00501eb93d02e1be13b05a17e11750817d9408795b956806d1b81670a41661650d91ac0c40a51af0b90531550c30821ae1170551ad14e1401ac4e94470fd0d70ad1598d68a60fc0e80cb2031d98cea0e16c0f9a0b5940bca191b093d1d61cb4e21a85350f41da53c50b5f413b9375c714a53a5ea1e2139a1e203112623a228d52061561382125b50e522e1fe13722d5901341f91895361d41d08db1cf1b19151b018c8c09cc1170db6111d58952085581356055cd92ca1e1bb5341ba8ee4da1c80e90e322814412ca1f9904e318914692b60e9d05121c354451f1de5070ef13492d8c317a5080c41800ef4c461b9c11341ab15a9111ec9bf533a2321a91fa191c18e29a91961571a819514c17114d13917214d13a1691380f50f44aa4961190f30c90f60f20ed0f10ef0831b017015a1e91cf1591e81ce15818e16315720f19315621e1ff15520f16412a1aa16312914f12d1281cc1621271c119412a1b75530661b615209b17510f0d31761510d31db1b11471da1b014d1b218114c1b318214c1cb15e14b1a819914a2111e71492101dd14816014714214012810119016114618f1601272231e61451ca15c1291cb1611321c816013118d15b1301ca15f12f1d91cd1321cc1911311301030ee16314312f22d0b60562204808691ac05d01d1c49070491d60eb04c2001188b71fc11b91791a1120e61b99170ea1dc5074ed59f50c0902160c04321864950135f55120402189120109ce8d00501fc12504860c1ba00b1e61aa0872185ca08d2105dc03319f58d0385421154809b850d03a1b893f45198f0e286421709804d21646444c1a603d4112140eb0301bd1170691bc4ec0b51851260ff1999250661fe12409b16e1230d316f1220d318b1210d31531200d322a5cb115a1c5449135ae1a8114211a0b1136252100e020a9408df20d59091220c18f06198e1144dd2236041111fd91a4dc5ca1358e113249d4971310f70c51300ae09912f1080c712a0c38a61290cb0991280f70d713e1270a997095102e5a11540091e79a001e1dd5250409ed0cf03957716f0669fc17d01420a95c4735e997801f17751c4319620bd0555ea1e601b5ff95302c15250302615d0a2047220199926a2e17052122513a12517496912420c1bd52321a60a9225e61d10f89ff1f448a62c12412197d56d4fa1e19060f41dd8ee479a051e90a2a311521201d59948fa14b4e746f22f1120d12240890612214dd4a116d48903c56c87e03956b0cc0361690b402856a0cc00d1f28bd02a1840a04351db04f0351d40b30532210af07f1f14608599810bc0121ee07303c20206b45c23507905617449302d1550380270fe0520461611420b11e954104e1cd99207294f10e04313204103b1e191f02c21b87f82615a08d0321d30dc0412360bb09319918451e9e71db8bf22d1dd47e1da90107c1ee9e69051ed9028af5921054c614649c4981e749e47d1618ab07c96008a86755f0f84aa1b50984742310b103022f07587222e8b544b22e45804c1a60c44811640ca0771d90c94591910ba06e9630c80bf1e455e8fa2145938ce61d1994f96161dd0f81c916007212a04603b23609f05623307505718c1640851584e749c1d35610bc1f516047319b1980229b351000b9f21ed0071e998001b1e890f0459a30a203499b90d06d5fe19e00f9e719702c19b10102695f0cf4479ff1fa01e5e696801f1679028315920b08551e88b848351c0b04811d913f0b75010a246f1944bb0a914e0bd0a51d41935051c41618bda211701046201e80cc1ab9634571e29938f81f25920590f48d60820f30e80ae0f20c50ad0f10ec0ac9d95c65055e51c54bd1c41731049ff1c24cc1c195d05722e4cd0bb53a0bf01217487c03c1bd08905c21a0860540f40520411844c102d5d85bf8f81be96245919e8bb49e1861540ff0fe8c888e0fd0ed0ab1160fc0c912e0fb07156410902159d15e01e97d16e01516413601f17c9634312269d84bf21a1940ba6051954be1bd17d8bd1e915a8bc1d01620691bc54e8bb5e81c30ba1c014f0b95921548b814903e02d13c8b64742300b104923687b87222b4b744b23206204c22d0c80b21f90b905220f95c8301cb9010761564b64816155d98b421319186b16311e0b316d0b244716c0c705715b0b409d2144b30541830ca07251c0bf4a655e4be01c1fb59301b1dd50c0101cf16002596153702c17b9600261524c68ac22351d4781a04f64aa12150089c1770c84a91ea4ab8a80f305f00c15803101a0d801b0190fb0210180fc01f01712905b00a13104001297151e0091878d500a58557200721813b00922721d00821913c0069f85e100721b2140065a20e40072071f700622a1f30049fd58300522d2030045e05860052091c30042280e705621f49686914686301d20e4e90491c310704c1c053e0b74e80e409f21549784b2134c58581854998791fa11b4b613d1194d61b65181071e59418b71791174e81361168c31ec1750902200924329384c20131f20e00405f051f010a125200505fe90f0482081c000b1e758d44e1e918f0871e89de00f2009c888d1fb5184b69d01b70331b612d0385430e04805b616f03a17e14185158e0e546422a0c404d21c88e44c1ae45341120b0c384b22551703016194008520a49905820d0e906920c1080b51148d74791354c509f12a4a84641291161001280ea0ab12711b0a79f95c91159cd1c251317e9749142121d7513a111c58e09ca1938b11f813f4df1f79c99121f698e8619c81868dda101d39111f518d4dc18f12b0e156112002117a56401e5e697c00a19e59801558b95e01f19c55d83115c1098465e717900c19d10182495f0d00411a75644bf62515e4ba6241770be2029ff0bd21c97d4bc21055c8692011034bb5f19e98ba1f091c4b91911064b815903e0202240b204923587b0572344b78682344690622170b20a81f40b80521cb1910301441030761484b60a51e31640b41ef16386b9621104b31a40b286e1a34ac4571010d189d2254bb0541734a907214e0bc4a61930d001c1eb16101b9e959c00c1e85220102111630251fb51c82419353d02c5921790261911204419ff17b00a9620be0461e54b98ac1cf54e07819d0ae8aa1094f706f0fd05b00c14802601a0d201e01912701c01812802c01713105f00a1290450129819690091390db00a1821350075f058900922c2210081f118a0061f41c400656b9140072021b50062171c50042262160032151740039be9a300522821a0049b213800520d1bb00420418400322222000321b51704215a0d60781bf0e606821a0b606821909887821891b09f1fe0f08eb11f4ee4d619d0ec8e719492d0b51b75168eb1c75190e95bc9a800b1894cf03717912104819d13602e9b94d003a5fa9970229cf56505f1b48e201c1ce5c70361e653f86a1ff1c80881fd4e88625f81a805e2100be03720194287f1a092e4986231990181fe51a85c9aa11f08ea1e19a05b1ba51502161110e0291ec5400605ca12c8961245168e712291b8e660f96e05b13b51f02121259d00d19418f07b1234ea8961f44e982514a0e60841f309804b15e51a47a1f14c48841f00f08795c150b0509de1660489ab59c0331fb1420381351100f557090f06d1fc10e0a410d10c0d913d10b0d91681090d9217a0f8e52165cb8de1b01a64e4a151cf0e3a141ce0e298e1640b221318c8e120f1bd4e01bc9aa0911cc1858dfa1e1bf4de1be8ee4dd9420e44dc1ee5c14db1ed9ca4cd18794049418f1884da19015e0fe18f15d0fd13f11d0fc18e15c0fb1141060f51931440f41921430f314e1410f21911420f110a0ff0e41e59510151d89b60145ef1da0075e710b01c9e55230401c755f04a1af1614d120e5648cf23019b4d01f75e68cf61f19e0b41ce99184c1f65024b3a195e78ce2189014b895f1264bb22f0c18b890a8fa0281bf0a082b20907c05121707703b2058b749d23187884e1840b10671450540201e59c807595f1440491905024741eb90281d20b0cd04622a0c60b11d755e0cc1f815d44f95c10a4b91db0b50811da07106991d0f88701f40b507022c4854761ee0b70a51ed49e84c10550388220e49f49d23087806a21f89c8851ce9020569d919a0101e51b800fa135730059ff90402121e15d0425d857f0451dc5620430d00ad89c1eb4cb0a81d88ca4b819c0ca07021155b8841fb0c84ad1798ac8821208cb48117b4c789d17a4f74c60be4ae0a510e4c889e1ec4ab09d1224c904712389c07121a0c60872054b303b21508806711b0a30832050eb0421d10970782040d60681e30640302030e70681ef5160752028b687820152e09f1388ea0b51e20960491f291907b1330ed0b71ea0f08e718b4ed8e61b80ec4e91d818d0b519c4eb4d71374ea09717b4e90c56005b000b5cb1520295a88a203759c10b0481fb93702e9c712003a5ea57802261e9b601762317505f2064e001c2125b90361d090184d1ff12d46a1e75438881be8d78621c81a00605fe9900281fd98905e9d05090371c094387f17c1078991eb53e0989cf1240181de58c45c5cc13448e61195105b2080e50215fa5cd00da1e9700291fc4ee8605c81120961680e88971678e70c51651080e61fc14402899090c05b5899120215fb9d000d1d994307b19b5440291fa54386060f1848d51aa1830c19cc1814d41f99078251c20c30841d708e0491c50c404b1938ee87a1f80ed07b1f78e78841f60ef47918212d0cd1865168b71d30800301f58ea47512b9190b55ea9c100d1ab1040509ec176048a231b80171c197c0331eb1ca03810e0ea4b611910d48010c8f04d61371040d31328c68801310f60ea13011910012f0f009e98a95e4a218995d8a118811d47d18755c0a05f45ab8e51c914a4de19f56d8e41e25d04e31f39cf0e29cc15e4b21f292d0e15f19cd4e01f01cc0919431334df1e35ce4de1ef9418dd9aa1384dc1d21cd8d51e19cc4c11e08ee4cd1df5430d41534d78c31524b689910f4d748015153e4d61cb1a48db1c81a30cd1a258d8949ca1a14da12b11e0ff1050e309b1180c709a1d81ab0fe1621420fd18c11c0fc1aa1920fb18c1030d218d11d0d21360f90d91501330f51e51c90f418e15f0f311a1020f21c815d0f11401020d814f1410d81ee08e0421ed8ed87a1879160b118852e04e1784d64c51774e80c41758ec8c35ec9cb01754492205f1a852c01c21152302a2101eb0121e89428621c75404545905770181ea98f85c58e18b45322396f0191b751a03e5ca13743d1960640251959160851398ea0b213a91b86a1110d10a41970d90d01150d90cf1340d90ce1db1c90c21da98e4931b251a4c11c81b34c00ef0d80a712e0d209e9d856501599f1940141f519500759b97d0139e912101c1fa14e4165d950d0401b959104a56310b02d9e896700e18094f8115920f9020a221e58d11f35d84cf21b1da0d01d619e4cf5e714a4b421295f84c20055b0b320d5dd8ce20c51d8b81601508bb1d709f08122b0c10b39065050282048af82b1b10a005122a07d03b15a07b06e1f98b708222908484e1740b145515505402d1d89aa47519096244920f91c87417a50301d1f84844711af0670621a40cd4202280b10aa17c4a94a66049e50cc1fd95f84f16915d0b91d20b509c1e18a78699020fa07021b0b50a622748507422688184e1960b706f19508384c94f0cc8829e51a90a21a895f4a117295d8a01a706e06222549f08222408406a21c4a58852101030561e309f09c1ef8a788417190247d1c78a787017e4ad4a610f4ca0a59941750109d997e00f60a16c0059dd55200e5e60f90212235928421a091d41159496f0451b755c4431518cb06e96012102019e1770131ea15b41615d10442d2138ca0761670ca0a81044c946f21e14f4841801004c80f90ab48119b4c78aa1fa0c94c610b4f64a51d81b18b01b016288618191c4a19921828af1dc89e88219f0ae89d19a0ad4471250ac89c0f009a07159393c8b099213b4869911398af22206f84e1f30aa08721b4bb03b14a07b06721291c44d2040884551fd0a907694e13a8a11244aa8a71de0c94a61984f646e17f4a50831130fa0a40ec0a90a35d99240131de59141619850302d17f563423a0756487e20696347d1e016207c1d40580551c40a687922107a0741f14c647b22088147a1ab11d0681f08f68301e207906f1f24834781df94f0771069000762028c80752018ab0491100c94745e559900e1fe55f41116e50202016f15d02f1b94a68711b84cb0701654f74671664a906f1470900070fd04500d1a508c0051ad06600b0f509b00313912b0051bd1a90041bf1a400321f1c60031e31db0021ee1e20021e41c20021d20960421e111947a1e08ed8b11df4ef44e1764c508e1994ed4c419892e8c320f5de0175cb19805f9b053401c1cf97f02a1ce97a0121dd98e8621dc58c05420f1670185aa18045c17f11648e5cc136853a1e10d0191b94ee03e54213d43d1db0800251da8ea0851b21194b21b34f046a1080d20ca1905744c218f17389317253f0c198e1718c059490e0131ec55c41612250142d9601238239d91bb47e1ba99147d16b96307c1e405804721487907021d07a4762194a847b21647a06f1c994f0682189000301d30a50791f549e07816a1038771268ab0761f74aa0751f60c944910a8f68741d817000e1fc56281151c10c02059210d82f1994c68711fe4f687016e50086716f89e46f15708c0070f304000d1ad09000514c0f50011a506d00b0ff0a40031871330051d61b100420b16d00321c1d50031d319600214d0ff0011d71d20021d41d10021a40d684d1a34e846a1a20c58881a18ec87a1970e649919b4d709819a5188975c99a00125cd92103757e52303a61253703961199f0285ca19e85817b93f03b9c917903619d98e4511250e88645c819785d21058b03419c58d85298f1688631080d00961c11970341ca19b85214012586319a98f02b16d49745616c0c544e16b49908716a90808560f17602a5aa19905417f92d8535cc1980350de0bf09b1780d30be0e50d30bd12c0d30ba5ab19649519514249418c1394931aa13a89218d16909111a1010a30c20b409b11c0ee09a0bc0a40951dc56100c19f96082419a95b04195f12543220919448a20855c8771a21600891d589c86a2030a808820e0b843e20d07a0701d10750471cd15b04b20c0ad84220b88786e20a8ac8741a19018861504cb0781d609d0852000f70251694ae48420907006a2084ad0561a14cb0691a20ca0689b759300a1b659201d17514e0461911760271708a80831fc10088210c0ab85510d0a74811684a94672078c84622068ab0681df8c90721e007184d4c00b306d0f00ca06c1840e684d1830d786a1824e808818151847a16649909617051949816e0ef0975ab5800125c98f903759f97f03a1d09360395cf97e0281cc17d05817c12d43b9cd17b0369cc17a85116f4ed46415354305d1ce93d0341791410529aa1788631040ef8969cd9780349cc1770521764ee86317554302b18c11008d1740c345617349904e1720d708717113e0851cb16602a1c817045498d16f4535ca16e43553e0be08e0e20d90b013e0d80ac11490186b16d54489516c54389416b54189316a14289215494188d92e0f948e4e10af08c9401260910d50cc0a44d44b90660ef0a906514e12d0a31160ae08b1190cb08b0e00d30a28df8a00900f80db09b15b13f09a0ea0ad08f0f70ed08f1694ec47510b8f04801c996803998e16703b16691a85d5c816581a11e10807b11f0d308a8dc09008915013f87f11809e08f0ec0a708b9c756400c17e96382415114f44196210f8321b556188a1b41600771b295f8891c64a586a1c50c80881c40b943e1c308207a1c20750551c194e84b1c04ae0421bf8874471be4c74741b315b4861540ad4781bd0a60851bc4cb02511e0f788455b12b86b1bb08206a1ba4ae05616a4ad86916b4ac06813d08346e9b995e00a1b855d81d16551d84616615c0271b709d0831b64f78821754ae0551764c748154e13347318b0718670bb49206611b0ac06591c0e44731b54aa4621b48c90681b30f60721b208344d1534c706e0da8b806d12e0c706c15314f02718510384f1b10a604e1b04cb84d1818f784c1824a904b19795b43213789e04715706d00914c0a400214d0d90061af15a0021ae1580011ad1570001ac1560011591550011541180751208ec4801ab95303915214243b58c10f05d9aa15141a15053e07b13e08b08391a10a87f16851d02714f13844f1a909d04e1a88f744d1714ae84c1720c784b17814e8321970ac44714706600914d09b00214c0d30061a714a0021a61480011a514700014b1460011491450011260f005812191b46419052501998f12403e13f12343d58e12203c53e08a86398d12103c1060ef86258c12002b1120d907e4dd08c47c92d11e0615191050601170af05f0c50ab06c0c34aa05a07f4770660c909906587d06d06118b50282318651d05918a4a885818950084b1888ab4571878a705618648384213651c82f1784ca05512c4c74410d40c60401850a90490c80920450eb0a504491b11085851810986454410f01954310e03e14110d43d54210c03c5180b086314110b03c5160bf85c52e10a86214010902b10807e85d10707c05b89409007310808f07190746f03f0c24ab4431068ee8610fa4ed45c8ec0a205d0eb0a005b0ea0d18600e908905f8c849705e88d88606d0f60d706c8d64a805a09308c46b4a14910661000e80650e68c605e92e10545491b0bd45313f10443553e0cc8524cd08c4590f84e88510c406705e49886e05a13d50342313550245913c4c685813b0f604b13a50005713949e0561000d50431384710420e54ca04613750102f1360a78554f60db04a1150ac0410c00aa04011749c03f0c909504a1354c74491344a98460da0a80454e94810441344f70271110ae02613349e02511f5008230e20a70200ff0d30041320fe0011310fd0001300fc00012f0fb0000fa0ef05492e0ce85392d0f90355080f80520798720488e785905009f0570484e705a0550c50bc4514c487305012c8cb0274f70e302612b8a70251124f642311f0710200f50d900412a0f40011290f30001280f20001270f100011b0d103e8f00cf43d91a0d081a1190cf03c5180b443b5174b30391160ce0359070b80340c30bb0330c109044f8b705004a0870740220a608d01f4d70cc0380d60b903688007004405104c04008246403f48504203a0690450381150ad4321134cb8311148ca0301130ca81d0e04c902f0b108402e8df8c801c11208302d08246102c0dd08101b1114c78240dc4c60210e10a501e0f00bf03e0ef0ba43d4ee0be41a4ed0bd03c0ec0bc03b8b546903a0eb4bb0394ea0ba4354e90b90340e60b80338b604f03784e0490484b704c03a0b205f04a0884760224b605e4470b544303787f07001f0b489903809806b0370b309703605c05704549d88e0440b105b0430720600408a649603f0e80b002b0e708602a0e68af02808705b03187b04d02e87646002c4a14960290b70410360b50460330e54ae8320de4ad4310e48ac8300e38ac01d0e20ab82f0b287802e4e14aa01c0e089e42d49d89102c0df09c01b0de4a98244dd4a80210dc06f01e0db8a74110cd0a601009486e00f8da4a500e0d90a40080d80a30004d70a202b0b60a102a0d60a002849f05043106a04803007505602e09f03302d88483802c48007d0290d589e8110c109d0100cd44700f8d489c00e0d309b0080d209a0000b104102984e4320284c508a41a0c40770190c348901708805f02607a02a02406244b02205404202147445c01f88e88601807805301e43e82501c08403d01b08501d0190b204601886a8270170c20834160930820154c14550140c088101308802d02949907e81a09807d01949787c01787903782607a03a02547b03942447a02842386845802203b03002107903602087845101f47746401807605d01e07503481d05204901c07406301b09607301246203401606805201547246301484d82b01388742001888542f01709587141609407001549306701409206f01309106e00a09006d00808f06c00008e06b01206a02a01605605401586985301406843501308d06700a08c06600808b06500007502301208005900d85803981104b03b01085d05700f45641a00e07b02f00d07f05500c05802701206404f00d04e01901104d03e01044c03d00f84b03c00e86344a00b04903c00c06203200d06104700c46004600505f04500405e04400105d84300b04202b00c05c04100505b04000405a03f00105483200b45303100903503000a05242f00904802e00885102d00705002c00603e02700b03d02600902501a00a43c82400703b02300903a02200803902100603802000703701f00603601e00283501d00703401c00603301b00202b01600502a01500402901400302801300301a41100501901000401800f00301700e00301200c00200d00a00200b007001009005001008001000006003000004002000
private def tableBC : ℕ := 0xa26a0e6099ef1d31ba9b298056815255092206c05a0222226081f55e39e09c45bb1a056755351e90c06505e022a1ca1360d2062051db19a58b97a17210e50a08b05a02e21a215a072005fe5ed5e417b96a13890f0f906504803fa0ba031fc1e11d49bc1b598697c17112590406c048044a2da185f15df9d19b89b79a398598450d8be08f03f03a21f21b20a1eb9c31b419618217593d12490608f05e02e2306162106001dd5dc5a258a14812c50c0f80a303301063121c2079d01c01b79ae18297d16e5150d24bc0330152201fb5f41ee9d61be5a219956513b93792608b05a02e60c9ec9da1c55bf9af59c18117613c13310b06504803f2161fd9f99d21bd19d98997096b95113611008f05e02e6282199f05c29b95b69a418858316f5354d008b04403aa145fa5f29d75c69b09a999798797796e96906c05a022a33a2321a9e71e11db1b89ae19712891f1108bf02c017a325f15f09e95e09cf5c659c5659590f38c28ba05f00c2246201e81ce5c75bc56b15853c1345220cc09a03601022b2281fc1e31ac1a316916414413612c0f20b402801f2255f85ea1e25d55b11a819b19857855413906505e02222b226a1e2022019ff19a17b9551391290db0bd05b00a62e62d5fe5d39905839615549465375341304bc02c0286331c35ac1a719b56454413b13351f1090f14bf029021a351e45d65cb1b458655e15254b12f8fa8e24be02901c2041f39de1c09a71a199518a17916612b12106c048044a2f61ea039ed5e99b65a69969789269120fc8d101f01723261720f5e25de19357315655053d1280f80e502c017233a15a059fd1e91cf98097f9711590e30a209a02a01b22ca149f81e81ce9b398497a15812990f0e20d104501263620f2061d41bd1931671561381275054e00d001c018636a1e20a9ff1fa1f41bf1a195510d4de0d248a01e01922f61b211a0b1e79be9a056a1495231130b00a302a01e2276252101f21eb1dd1a414853a1315250e00bf0400122352236136049f95ea1e698196f1451110d807e01b019a2f20d5af59058957756154612b1209120fb8d1021018a2e623a221f79f65e618797c1755451318d58cf05f00a22961f21260c5b95b51a619e5985720e50d80b4036015a34a192186115e71d59b21799515490fd8ce89505b00c63462a5ec5d79cb58b56c95e94b51e5150fc4cc01f01761d2025f09d95c69ab59c19a94b13951f5050a30330106349ff9cf1c21ba9b19859481245159040fb4cc021018a3060a6055fa5d85cd5bf57f57154692c0fd8f804500d225a20a1060f1d35bd1ad15c1435179118e0080469030a162141e31d65ce1cb1a519118f0eb4e24de06404c03062621e21b1ee1cc5c15bb15d1479345174db08e45704262d2226051f51de1a71a059a1955855721574be08c0076309ce9bd5a759b97d94553b9380fc8d04c24bd05001362ea1e9e91bb9b09a697095a53412f1210e44bc02901c629a069e89d49d05c39679495331305094db4ba03700ea2ca22a199f61e51c19b21ac97c9518e20d28d103301522862621b5ef1ec1da1af1825801751471350d009000762b6232095e75ae1a819914a52c12711410b4b401c018a1c6125d75c41c31ad1aa15f54451f91310748e04c44961fa0e20d9e21d01c81a55901629120e90e389606984922461b6136045ea9e59c19ac56a1345230f30cc04000d61f21aa0e60a5eb9b21a517e16c15a1389220f908c005231a1260d5e49dd5b495955252b5200f20d50ce05000e2326112085e61d11a955813510e0f90f80f10e50290216242101d61af19e1891861771551284cf0be495037013a2321a2046021ab1a515a91f11d9110ee0d60b607806822ca1f59598a1581299249211165061004e749c4854766246176019ea5e21555391289230ea4b20ab4a84964496219fe5f15c69ae5a818e98b15f5140f38dd8a10530112315fd9ee9c59b757196e95911a1020f28dc87d83e8206316001c81c31a71a057216f15d9320f10a008d06002fa171fe9fa5f99f21ed1e49c656b55114791490909000721d2125ef1df1c41a619e59d57416611f1050fd04500d2196156005d71c35b01ad18857b57716f13d10606600b60c9f71d35bf5bd1ba9b31ad59c15253692351006600ba232226096055d25cd1ca19215792c4eb0d54964724425f91db1cf1c99c61b11601471429151070c2080072025227a221f79de1cc5ba1911851489361318df87d4530162309fa1e45d65c097f56b16314312f0f407f47c46002321e6039f75c95bf1ad14f54a11a5124e74e68de48446862d6296185d31b218094913011910d1004c84b24804306299f39d25be9b999816a9491301030ee8dd87783e82da2021da075ed1a69995260fd0f90ed0c40ab48107a47663062a1fa1f65d758717f9451160fc0c94c64b148e449227a1c5da14893c13110e90b50a0f60ea4b60a5485074a211d81b11b01ab18517015a9111040fe0f28b005000e21da199fc1d51b01a616214293d0fd4e48dc88603d411630213a039dc99618c58194511c90c0fc8e18a185482022920d5bc5af1aa19258298012a90d0fb0af49105c42f22a5fc9f85f49ea5e19d55d45a25651571200e408c007a1ca136035e05c41ad59f58697a57354a50c50409000562160e5fb5f59d09ae58897d57656d5124fa0f304000d225a209fb1f39d19be9b81ad9a319813912b12109000520d60b9f19e29df5bc9a81a599b18b57c90d10a06d00b21f20c20a1fa1f21f01eb1c61bf1b91a419c0ff0a40032082046021e31d61c01a557f17916753a13712606d00b2262162152012001fd1ef1dc19d18017b1740ff0a4003a162149fd1c55c25b61a599d18758316e13310b08c00522222020b1fb1f61f51c71be1bc1a017c16d0f509b00321c2182132041f81ea1d51c01b718417a1790f509b0036212161e11b59ae9701191109040f30c909847a47406fa296155fd5f45d95ab5a158054b13150d8e58b4040012a1d5e55c99a95a859954a9351308f94f48de8a203700e22aa029f69c759f97f57396d54a93a1200e408f03f03aa282271e89e29de1d097396914993612f0e308a03900fa355ff9f39da9d25cf97e95354813090a8fa8e202c0286272262015f15e09d89cd17b5659464e00d84bf0360152312285f01e35e09a096f9590f60f20ed0b10aa06403021da179fc9e31ce9a317d95014593d0fb0de0a2034014631a039da9d99d29cd97e9789329260f14d54ce03400fa2f6155f45e11cc1915771311201064f48c14b845244162e2015e09a997a97654a9461301030ee8cd4bb46381d62ea281ef9e29df9a657c97516314312f8d486b83182ba2b1f21eb1df1cb1c41a41661611328db8bd09a02a01ba2e6251c81a41a31701601505451315210cd8bb454420a35a001ea9d45c39a218d56f15b5481308b3494853416a355fd1db1ca9c79c55a196e15f54b12f8da04f84a035225a205e85d71c31ad95e14f11a4cc0ba49f08248107a2046021ff5e51c81c55c21a51628cc0c84bd088475455a1c1d35c45bd1ad57d56114e1400bd0bc4a60a54850795f91ee9e61d99c65bb14713f9051030b70a548287e46a2285e89b51af1841611601471424d10b10aa48a067062231a0b9f95c99be9a059498196f5561291150bc04501222c5d95cd9c29bb9ba5321289249211138e407e0370132172015f71dc5b357e17456c55a52311410908b04403a62da2c6125ec5dd5d756c55955453712791387e0390146366119ee5e69c599f9959685589065050f24e002801fa212181f71d59c99941871791759569128fa09a03601062a2212105fe5d319e58b58315551e1110f10b003400f22921a9ee1c199f19799519412a1100fb0db0ba034014633a0b9f95ed1ca19b15c12950a1098fe8cd8b98528462326189c29bb19d5871561401281251018b889486382462d62b1f55d75ae59a18f18857b1601274da47342b426a2e60f20e1f818818417a17656452a8d58cf0a302a01e22ba141aa99998418316395512911e90b0c10b385482da331d61c01af9ae18258057f14f12d1280cd0b90530116369f39dc1cc5be9989965811621561278d48598438352249f39ed1d89b61ab99695312790a0fe0cf095039014a356055bf19516215214252a5100fd4be8b349444643b6346099fb5f09d118c94b13911c90f0fc8b949385d424634a179f29e31aa19297955194813a0fb89285982681a2196156039e75d91ad15c54a1430ce8b44a848847b467a1621420d9e25dd1a559311d4f80ee8ce07a87907086f9f71f31e65d89d15bf1ad1aa15f8f84cf0aa08787584721a60b9f11e91a519419118f15a0c68bc0ba08707b06e61fa0e1e31d61a519e18c16415b4cf0b409f09d09c0856091ff5f49d55d259415712d1024fa4b549c88a47046a62da075dd1a75a418e5641631574c84bf4b287e06e0621df1c91b41a218316416094f14d0ca8c90890770720682226059e95e59a91961571411010d10b78a289d06f84e2181ee5bb1b79b519918497155314713b92551e0660091fe1ed1e41d31c21ba1b61b419618315214d12409b00222f2025c69779739691495200ec8c80a90a38800758722301e51e11db1c99c51b896812f9060f40c20bd03900fa3661b6045da18e56715f5325260f34d08bb89344143b22b9f65eb9b21b11ac56615a11a1020f20c10b305d01d23262a1f85d31c81b399c96515d5580f14c044f43141a636a22a1918316795511e1080d20d00ca0a809607b07262621b9e71db1d81b118d14711c8bf0b58b00a608104e1e61e01da1d01b01a116214d9014cb88607c07106984d2121ff1b21a819518195f14c91c8f74a188908344d84c609a075f05d25b95a458957096a56815755090f06d0092082061fc1e31e11db1d41d11b81a316714c10e0a40021f41f11e01df1c41a21a118a16616514d10d10c0d900622aa075d45d05cb5a41571411151010db4d60c447604d1ed1e09ca1c11ba1a119314d8ee8ed8ec4da4cd8b187a2115f49d55ab9a919618e1631578e98e5495064857025a27609a089d15c159452a51490e50b0fc8e388a05001322c226a082029ec1ca15c1589379351294e147703d01622420c5ea1d41bd1a218f1601275230fe08906105c02321d61320d5af19c99a9811451180fb0ca49707a476070a1160b9f11cd1c55c21a518c15b9138e00c44c348404b62421a60a1db9c75a11551401289221010df08605402d2312262029735565529501295200cb8b609988187884e22c21a2001db97a17253212890f0f70d70c60870800252242095ef5c714a53a12752211b0fe0e60a708407006aa35a081c497e57495352a5140fd0d74c30ad0a68798566349fd9bd5a79a197955194b9170fc0e80cb46e86946263421a2009fb9ee1a294811890f0fb0ca8b70b68a5068a2fa1c9c09b759396b54493c1319229134f48b005f00a2242169b61b59ac19295314353b5330f38df88685d81d228a215ef1e317917514e14153a0fe0f20dd0a10520462216011fb1d11a91911761551425390f10af07f038027a346066059ec5bf98b5491330fd0ed4e60b70ab89d468a2f6099ef5df9d19b75a69221160fc4eb0c9875472847a2fa17a019e31e05a054612e1230fb89f89c89807184da1761260f1e49b518d18414711c0e64e58d589807484d2122061ff1c81b31a318214c12d4f04e80cd4c008846a2081e11cd9cc1b218115e14c51a1195184d44c14b247a62d5ce1a799017415793c53412d1020c30c24b60744561e61d01b41aa18317214d53f13a91b0d70c189208786a1da1c91b098e18c17116414d13e1398ea8c00b24930852352265f19a355295014513e0d88c68be0ac88e87b0572282101af58a96d14714413f12c1030e70974950760561e71df1ce1a258d18916c14d5434ef0d40c589488844e2101e918f18817316b14c54113b52e4da49989308704e1ab1a819518716a16114c1429409169080b14948920851f51d81cb1bc9aa18d1691380f54ec8ea4dc0b5091475a35a2060fa079c79bc98296e56452a9110fd87e05b00c231a1f6061aa98a57e5781635565381298dc87d06302422c6175f25e25df17c15114f53212d1284e147744143ba2c2091f01e01cc57a16255914a12750f09107c051032a362162001dc5cb1b51981725615320f38de88a05f00ca29a1c1c81b459f99758616054b93c1310dd07745d024227a181eb1ca1bb5b215f95a14912f52588d0890388322245f15c69ac9a39779690f30e88c48be0ae8a508406aa2120c9fb9ee9c51a29760fe0f28c80c50ad88e88884222160a1c31a75a15795751550f10ec0c30ac08207a0742196151f39d19cf5c11ad14e1408e30e209889787804ba1d9f39d29c019d96b9661304f40ae8aa0998968878422271e45d69be97b56a16514912f1080e60c749d48507462da1d1f55d31b399c59a18d15b1304f44dc486452441a30a191d599b1831545460fd0d70d00ad89c89847886aa2c1fd1d41bd97c17155995113e1270d60a90a6085076a27a039eb9bc99698252a1250fc0e80cb8a8888864825a29a221f716c16754b13111e9090f78e70c588486f44e2309f55dc1bb9b395a12f50c0f40f08d609e08287806aa3660e9ba19f56d1685320f30e88e40ae89f89d89785622ba1360d5e41ac19a17b96a0f24e90c50ad469458447232a039d29bc19d96b5581250f10ec8e78b50ac89c868633a1fa0c9b99a299098a95e12990c8fe4e34a205b00aa30a20a079b818f58956815d54612b0fd0e10a106341d62aa271f85d718857b96513f52a11d0fc4df47d44643b21d5f61c29b159d18e98716615c1450fb8a0061851027a3261b6041de5b495913d52b1190f34d60c94b54a64686361f89dc1b31b199815a5581070f60f20ed07b07206e63362a1f65d31b25ac18017f0f10ef4c44a508347944d2299f81c25b99b159898812e12a0fb0c38a608407184e633a149b89b09979859841298fe8e60cb09947987044d2321d65be1af99c5819651561280f70eb0d706706204c62b9f39eb9c05ae99698296613e1278b70a989886f84b2336205b89b459715b15913f53c92b09a49246b8518322011dc1b49a999719698197617496915793c12406d0092252052021b519a19817f17217114d13a1391250d900620f2001ef1e59c81861549411185160ff8dd8b788d0751f81d91c019015094313f53e1330f50ed4df0b787f07b23561f5b517e15314f14514193b1380da0d885144f0276319f29df1d11b71a916e9320f10ef09d09708307804ea2f6259b65a81a49789351310f74f40d60c589f48284d62ea0a9d45c357c9759719461305070ae09985885544c62e20c1db9c59a697a97617212f1080c78c40b508184b22f6162061b658a17814e14993312d4c00a30730388322069f61db9c71b15a158a17896d56615414710e0660091ec1da1d71d21b01af18917e17717016c15a14d09b00221920e1f91b218818117616f16b15114c13c1220d300621b2142071f71b318718217516e16a14c12310f0d30061ee1e21de1a81a719f19b19919517314c14a13b0a400221e2122101ff1e91dd1cf1a619e15915514c1480f50012232111e81e71e61d01ce1ae17d15814d1491450ff0012331f71d599b16c1591541189090c74aa09a075464057a342141fb1f51b359316d54410f4f40d88ce89501b019a3260e19256d96c95995414390e8f90f34b849483e82063660d1fa5e49bc96b55814e14110d0f24bb49343d416633213a039d29b95ac19116a14290c0f189286b84a83c62721458316d55414f94614150e10b0d808d48944303c63221c2079ed12e50e90a0fe4f90d28c809e88e46244c2296049f95ed1a65671405261091020d80af49103102b22a5d41ca99e59319217415793c9050c60b18b04584551cd1b399218217315e15b14c13b0f68af4a948607204b1ed1e71ce1ba99117114d1399028af4ae49e47d05684c21e1f81dd1c016915d14f1380f50b94ae48447144f0421f61d91be1909621351105020f50c94c74b34744594496326255ef59d19057415e53a5250fe0d24c24ba01e019a341c418f57417316915d5495241040fd0b989343e42da2fa0c9bd5a75a65a097213f12311d0fc8c14b843d811a2f21a60a9ee9b718e57115c5469220fb0c087304383ca2c6251ac1a318d57416952452111d0d209107c44a43ca3461f5e15b55241061044f40ef0d88aa0a78960698626311f41e11bf9ae18c9529201101030d20a008d82b82661d20e19918456c14e94b12d51e4f90a30a046104a435a171e41cc58a17d96d55e15d1478fa8b28a80a20580471c119318917216c95d94e14d13a5000c78a18a005784b2061ab1a318816b96316114c11d4ac8ab47d07c0684572102081e91e118716a55c14c1034ad8a70a087786905622320c1f21e859218615451d0ff8b80ad4834780598422011fd19418595f1441261030ff4bb8ab0a907684f04919117615315114f12c1200d38cb4c70ba48106e4410272112001ef17d16355b12b11e0ff0f70b38a788486b02522821a1bd1a91971691381361351100f90f50d90d0004a14a039d91d45c619312e5054ce0c70b38a106c854053a211c41a417317015b95615013f1048af09a87f4434356282201ff5f49e85c213e8cc4b84a108b88a08346345216816616515c13451d1094f70d90ce4a906f4678460271f51cf1bc19e16015054e1330f54cb8bb49e07847302522d2031d61b11861851781541371261040ff0d30be00421120a1f01cc18517d9401260ff0f08df49909187905818b16e96012312111f5025000d389c08a07186782302020c1f219418f14492d12b11e9191080ff0e10b507b06163621c20799f18d98998696895511d8d40d2859838827a2e61619558a17052a52111b5108a80a308386405884c22ba0b1fc9f99899869551361291161008c34b788244ba335f59c29bb1b99ae58812891710c0ea0ab87585785563662d6181fa5d758715612711b10d4b60a749f48145661d61ba0b1fc5b498694b13d11b9170a348708346e442a2b9fc1f71d55ba93613211c0ee4e48da09a87346042f23020e5ba1b81851849681480ec4e90b10a90a30670492182131cf5ca19e18c13591b1100f58e14c509f08d8582232011fd1e894252e91a10a0ff4e80e44dc09f87f862a2d2169f91e69dd9d11088f88b908f88607e07185d85221e1f61dd1be98e1141060f50ef8ee4dd8d74798628611ec1c81c71a017054092e5191050e90e309b498060454632a22a199de1b018c18593d1030fe0d28c005c84f023a342265f19ec5a898b1409351024f40d8092860059423a2b6201da59953c13212650b0f08c609a880071069058a2e6159fe5f454513b5389371310f60ea4b589747004ba355f29c79a996e54a54893a1301191008e947b467857a35a281f01ea9e256f54b93912f0f08e709e87986f856a21a15a06a051fe18b9569380f08eb09a888071867842a2ea082029fe5c693752a11a5141010d40a306b45c82f224a081c49b61a41589539351189070c70b209a86e049a2c1f45ec1bf1ac93b53793312e4e90d209e887447825a2322221aa125e49c491f1000e80d50c047f06504342322a20d1f31bb18b15312b12112011e10a0ff0e40d30041d91d81cd1cb1ab19016115e14c14b1461320fe0f50011de1dc5aa19958c1801135070fa0ef4ed4c40a445c0549cc17e17a1791771411175080f84e80db0c409b052851a2d21f21b9d15c11909340f70ed8e38da08f87f8278266276049f91de98994613652b5070ef0d80a7488855425a2661ea0ea031d41d09120f68db0d789206c06184a0232172091c51c316815013d13311410b1091060f50d900420f1e51c91c11ac19419316415614d14412a0ff0f40011ca1ad1aa19218e16315f15c15714312f1290fb0f30001cc1c81a519118f16216015d1471421311270fd0f100022521a5e45d519495e0fa0ef4bb0ba0a908606505443d224a15a0559597715811c5060ee8be09a08906103101aa025ff9d21bd17d96d8fa0f70ed8bd08f08986b05c83ca1c2172055e957d55a0ec0bc4b30a74a208b07745d03b2011e19bc56c14e1030eb0bd4bb0a50a087e05b0440395f19e91e89c31969840ea0d18ba0ad8a008f8600590355f09c059518394f11c0e98ba8b98b008908105f84483417817596214e10f0e50d34ca0be0bd4ae0a505504683220f20a1f01e595c91c10a0ff8f60e44b98ac8744738301b659217a1791521055034f70e34c68ac09b88202601d59213651c10d10c0f90e20d90b00ab0a748185582f0201fb17e17c17796351c0de0c80bf4ad4a94a609b4318242225e51c59c49af96111b0d14bd8b90ac07d06585303ea26a0e1f35d89a71640f04cf0ca0bf8b807706c03e83d23061ba0b5da19b14811a50a1014d00a307f47c02601a5f71ee9e69d699e1741199050cf0cb08b87c07386003c22a21f21b9e799e54a1184bb8b48b009e08f07d46303b2009f65ed57355b1171028cf0b30af49c88a05f03f83921960d9e79dd1db9a41160ce8bf4af0ae08b45c04f035218a0c1da1a311d1079018ce4b84a207c86f05b43f4342045e59d79a918a15e0f60d78cc8af8a287306c83882b18757216915d55c90a8fa0d60b90b48a80a045a03602819a19795f95b1251150d90d00cf0ad0ac89c4470414322182131d81cb1911141069019000f58ca4b807686b0301eb1b819c16755d1139020fa4cb0ca0a80a407083181d16f15d1371221045010e00d34c90a289e46f04702f42d1fb1e95939805219000df4d00c84ad0a009c49041c01b19817f56313d11210b5034f60d94a508307e46e02d4231eb5ea1e61619208f90dd4cb8ab0a888c08107c82101b19f19d19b17b9601111010d14c70ae8aa0a489d0268249ff1fa17a5641099044f70dc0c94c649048906f02101e1e79a059d15e90b0f60e10be8af4ae0aa0a588c01e81c1fc1dc18056294f10e1000d50cc4c80a489e8820438119e51dd9999525255230d40c60b94ac09c47186604040e23623322721d11f1050e30e00de0d30bf0a209b08a0081e25d85bf5b199313c1008f80e80b04a006b06545102b1f29be5b059256293b0e78bd0b008685a05985545002a9929911825541399065050e68c64bc0b88af05e0330281fe1c71a055f12491d0f84f60db4aa8a709b87004a4111e85d857f57016790f0da0ca8b80a88a548306d04540e23522f22c2211131121110fa0e20d90d10b00a407e0081fc1fa1b954311b91711110e4ee0ea0d14b60a486003e54214113d11911510d10c10b8f00d94d60cf48043d03c5cc19817f13613492e92d1160f90d90ce8c348e8530351e89de9d919a97e5220cd8c90ad0a688c05944701000f1eb1ca19f19c19b58d53e4eb4d70d50cc0a4098852038628a1c2051cd5c254452c1199134d40cb08b4614314276316259ae5a897e9785749175141080d20ca4b1855430a12211a0b9d71b59a91130f08e58df8cd0ca06c84681d225a11a105d51c59af8e00da0c909909589106504a82f60a9f85b45a814093f92c0e20df0c889709245e04541ca23a106092041d318a12e92c9110dc0c749306c041424a085fd5f558d18911a5124e68e58dc0d40c645e0408211fe1ea1b798f12451a5160f08eb8e70de0bf09b85c03e58e98d18b16f12212191b4ed8e60e50d30bd46445303c1b819d98e17b16793f0ec4e98e70c50bc0a409545103b9d01b79ab59c5535365168eb8d70c30bb4920668390335ca16e13f13712c1231040ef4ea0d30ba09789643d4351ce9cd5c717b97893d9194e90d60d40c50b98660360342105dc1c119758b97c9078ed0e64da0b849946d0340332121ce5c75b999195f9200d00b745084c44a04183a0369fd1f89a858955f15d8cf0b60a20a185e44f04743702a2105dc9d01b796255c5090be0b586904644343a0370331fb1b617c15214212d5181070c24b60b409b89943b0382129c95b91795681371174ea4e84c00b309706d83903619a98f1681401255181090e80e20d90b089786486302b5fc9cf17e56554492251b1175084e64e10af08c05f428220217a0f5f45ab55a1161118e50ae09248d08b43202622a2169f95cb5c954a1150ea8de0c00ad49108f4320312292141b01a699f19716d13e0eb4e40d80b20ac447030215a071e25d05cf5b111b1154e30e14c10ac06504141da141f39cf1ce5c69a70e20d40c58c20ab88d06c04382f613a061f25b058c13492d0e10e08c30c00aa85a04081c21e5e39ce5bf5bb13c9340ef8de4dd0a94940654464245ef9be9ba14193b11f1154ee0dd0da4d60a885a0458212191ee9d69cb5c19a40ec0e20dc4db8cd0a708b0208112186009ed5ca1c81a312c9120cd0a689608d43f01f0109ca1a118f18853512b0eb0e14de4da8d50a504401e80e23423122e2241341150d90d50cf0ce0cc0bc0a40950081ad15714f14e14114012d12811a1021010f20d80a300058c17515354312010f8ec0e04d70d38c30a248005d02b2111cb16695252390e8ea0b60a149909609186602a8296115fe99f99095113e90c4f00eb0df0d60a049005b0281c19ab59c97c56395d10b90409f05785004803303102d20f5f19d29cd1bd9841184e08dd4d50c109e08f82d0115f09e15cc5bc1aa18313451f0c109d49148e84482c0101df5cc5859815439339171110df8db0d409c83f01b40e23223022b22912c0f80e50db0d30c20bd0ba0b409b0081a518d18c15b14713f13011d11c1030fc0ee0d209a000215a075e31d95bb5640c94b409948987e06545943841a613a065ef9ba5915634ba09807e07d46e06b85a0370195e056b16356211e9100cc4c84bf0b309747c85e0368171fa1de1b919959114e0c94c60bc4a60a409587104a4165fe1e51b819e5989518f64cb09449047307086e01500f19e59417796f16690e0c88bb4a949e09206f866045013a1e61119a97095b95194f10e0b108405b04304102e029a0b6091d31b55945610c50bc0ab88a47c06c45104f01a20a6081f51b416095c8ce0c448a07747306705e8500199b25a256055f5509260f88d10c30bb4aa48905a0330179b35a195b52b5141010d18b489d08e08606b4444180126239cf19917556514e12491d0b287805f04a04602e0181ec1ea1b717055c15b0c20b44ab8a809d09b0834434165fc9d85b697d16e5655008f709308c08246b8670158141ec1dd59f99417550c0c14ae4ab09d09005544f8140105d959b97d57692450d8c70c08b30aa4a788186d0400135e69b958b97c96895e0a90a608d08647146d06701f00a23623423322e4d44cd0bb4b909349208c46b06645900813e12711b0f10ef0ec0d80ac0a90a70a308b08306500098114e53a93351c8e40bf0bc4a60a109607383f8290129ff9b759317b15393d4c70a189d09188306e86642c00a23523222f22b0da0c14c08b80b389409007306d44f00812f12e1181080fb0f00d20ca0c709e09a08f07106c0009aa17817615153e11f4ee4d60d34c50be08e08a86341a6231ec5cb9b819817592e8ec0e98dc8c309008905f8175cb19b19815254492250310108847605f02d02902602260f99097796e56711c90c10208707405b03102282041860f1cf97f1765675249160e74c508e08d08646d02a418223a1e5b81b659296f95d10d08584283a82f01d0194171fb1eb1ca59316114293d9370b108403d03802e42c01b60d5f71db1c999017413e1120df0c249308b08302d41660c9f69da58f58e5730e58e209308246446103f02c0151c81b358e5869719140e90e30dd4c089508184401b4135c819716616591a1121080e60d90d049909607e85d81aa1e19b97054411910f10d4d709848007d46d461029019a1e60f9de1b619a96e5181078ef0dd89788c07c05b4172111cf59f97f57e16316052307a03a02a8280250240239cd9c959217b1799601210f90798720484370360260209cc59d18e98b17a56415e5364b207805385142e41f01e22399919017796f5250ed4e80c487f0778660640198189ff1fa1e79c89a059715354388807686005d42c82201e5ea1e91e61aa18f98057856808707406305c02281f01b1ce5ab58097a1085044ef0d08c40968940900734500125fc1ec1dd97d5765405258ee479072063060448040814a029c35ab19696d14411f1080e149589408f0710208162011c099556c9439425154e009488087f07004401f0155aa56a54253a9381135078e40dc4c209206f83f01e0139a218d1871699401264e38d589849409106e45a40f00a23122722421d8df8dc8a009088d08988687d06d0610081311280fd0f70f60f20ed0ea0d70c50ad0ab08f06c0002101eb5c99a053e52e8f90be09889308e88c06b03701260f9ec9de1cb19117616615c06a04803002a0274170165d81b619f59458d57f96f12d4b506905304583a0384149cc5ca19e59b59897d17716e06885805243542201501318c96b5541411399131100db0c449308d06705e01400a23022c2292214e14dd0af4a149108c07f47c4770660081301291191161000fc0f30e80cb0c90ae09908b0650001df58556a94f9381055030cc88207706404f83f81800d5fa5ea5cd9c199757855b54e06244b83403202281600d5e71dc9971795611378ac89e88287d06d06104782c00c2101eb1ce58b97a93d10390207505603402e02381d01258818657193551d1024fa8f808087d47005944482900d18853a1261069008d54c28ab07605d45784301e40f00b2125fb9d059d13753691c50107b44d83902f42e02400d9e99c759c1785645364ca4a707f47747006605541f00c60a9be9a316c92c1150c70ac07405c05704504181f00522a22821a1f30d40c60c00b10aa08705b0430400310041ae15814b1461179074e749c49846f86e05a05503f0011df1b391050a0f68db8c989507407206384a01b81440b6135fd1831731348e50ca4a947607206084604082c80522d2172031c50da0c80b20a809208805f04a0450260041ac1a61561480eb4e90c44b60a548106705e4470440012125ea9c159d92090b4f04ec0e70cd88c08005945000d5c95ab9a058016815314f51d4680584390278220120115fe1e89de19e18c16691a90f09f85d05c05704804500f1e59d89c85aa19997056595107505605402e01a01580e9b217255053f11a50a4e78de0c189507f05a05581400c5fb5fa9d05cd92151b9185098c18b689006404f03700d9fe5fc19096215f54452510f04e4494488324280190119d919a99498f17554312410e87b04d03e02e02b4130109e55d99b857e54153f52350d4b705104c04083d03a80f1e81dd98e16795294252250c86204b43c03b82201040ea082009c01b013e1188b70b28b088a46305f05004a80b9e95e759c98d17914112110b05284e04904803c01c00c5e098292d11e9115060ee8cd8c20b606185e04780f00c9b213913812b9195058ea8d10b50b246004603301800520d1bd1bb1a91170e90af08906905f05c0570450380041491451320fe0e68c88c649d49788e88007005e044001a0c9bc5ba1a89080ec8b50b14a287e45d05b04383740b1dc9c758c56456114012010948505404203a02b02100c5e01875861339168fa0ed4bf0b70b105c0410360290052091d61c31b11070eb0a007c07206005b05104c04000415915512a0f48d60c34aa4a88a649608246405a03f0016005bc5b09a813412c4f78cb04d03e02742581c01000b98197196951e1114f70e30ae08444c03d02601b00f0092185f058913b51f9129000f604b03b03002302101000922c22722121d08808748507a47607404203a0250220089f85ef5e11da11f0e20a708407106904503842c02000721b2141f41c40b50a608d87f87907044303782601f00660c2081c01ba5150e54ae4ad05605404283202101500b1a156a9541501134de4cb8ad07806905383101e4148099a296b1149134e44e38ca0ac86803503041d81300a4072062019f61b48e24e08c98ab06805204942f01c0150092312302292240b20b108487806a84e04904803002e0082072021f71b54e18df8c84aa07546203481d01c0160065f51f25ed5955120e089e48347805104c04042d81f40722520e2051f98b749f49d89108246105004a43102c0061e31db1d71d20df0dd0b509f09c08104603302d01b0021859821729359118de0c70a984b04903c42400e00c8072191f118a13c4dd0dc4c64a847b8580394240218110061ee1e21d31960e10dc0b70a507906f04103602001e0021df58892e50a5061054fa4ef06245444e03282800d40b2182011b413b52e91b8ce0bd09f08705b4538500310099ff5e697c17b93f92d9040f906a04803b03503002100a57156a15053e11e1088f80cc48507b85202f81700d80923623523322f09f87b07907587205705604d04802e0085a21821350f84e80e44c54bc09f08885103302d0290072071f71f118a8e74c488487687346085905083802c0069b353a12611b5100f00d10bf06a05803e02741701200b2069f65f05894f08ef8cf8ba08807905f03d4370260099b99b759395e11a0ee4d08be07a83e03a02541c01a00a1f81f25ed9e19190ed8cf8bd07b07a83c83902a0244075a19819691541180ec0bc8b407a07503b82802301200923423222e22b4b78b546986806245804c44b03a02200822521b2142055170eb4bb4b305404203b03903002100658557256b9144d70cc0b48994870790380360208180072192021b513c8b609887847406b45c45104f03701f0061d41d11af15a0d60b90b309707807605d05303601e0021f55ef1da1959168ea8ce4ba08547583543401d01900720e1f91f41c49074e90b90b805204943e03482501c0061e41c21a714a0e60c30bb0b808407406303d03301b00218713913312b0db8d58a749e05602501a41180e00a0051d61bd1b11a90cd0c10a609d08504e01d01901101000420b1bf1a416d0cd0b209488786e44704642001800f00321f21c1d51c68da8d44a589c88586a42f82701700e0035e09b25861388c289588347104d04202b01641300c00520d2091c31bb09409308207a07006a02a0240160150042152041841744c10b149308806745504102d0290140032262222202160c009288147a06f84e4320284230130039fd9be9a35830e84d70b00a206a46203402b02a01600522d22821a2030e70b60a108606805605405202a01500422222021f1c64a149648007d4728694638530290140032041bf1a41840e60d68af0a006884d43582b02801300361320a17396c8c549948a07e05804e43981a01901180522a2171f31c50c409807d07704d04b03e03b01901000422621c2161d588e88647746485d05744c03d01800f00321520b17416d0c349748987c45684b03c41a01700e0031af1a715a14a09108d07b06e06706203202f00d00a0021e41d41d11c207f07506105805504702702301200c0021ee1e21d71d209608e07306b04904203c02b01200c0021e31db1d319608006405904f03503002501a00d00a00213212a0fe0f446005c05204604103b42f02300900500108f08b06c06505e05a04804403f03a02e02200800100015915514914505485103e03883202d02702000b0070011ac15614b14686305d44a84343c83582401d00b0070011ae1a615814845303d03102b02601a0164110090050010d80d20a309a03603302a01e01b01901501000400200012f1270fb0f103903402902101c01801400f0060030001301280fc0f205003702c02801f01701300e0060030001311290fd0f305f05b04504001200d00c00a0040020001ad1a515714709008c06d06600b00900800700500100014d14c0ff0f50d90d30a409b008006004003002001000

private def getSmall (v : ℕ) (t j : ℕ) : ℕ :=
  (v >>> (36*t+12*j)) % 4096

private def getBig (b j : ℕ) : ℕ :=
  (tableBC >>> (180*b+12*j)) % 4096

abbrev Chamber := Fin 2835 × Fin 3 × Fin 3

def coordA (x : Chamber) : Fin 2835 := x.1
def coordB (x : Chamber) : Fin 567 :=
  ⟨(getSmall tableB x.1 x.2.1 % 1024) % 567, Nat.mod_lt _ (by decide)⟩
def coordC (x : Chamber) : Fin 567 :=
  ⟨(getSmall tableC x.1 x.2.2 % 1024) % 567, Nat.mod_lt _ (by decide)⟩

private def smallLabel (v : ℕ) (t n : ℕ) : ℕ :=
  let a := getSmall v t 0
  let b := getSmall v t 1
  let c := getSmall v t 2
  if a%1024=n then a/1024 else if b%1024=n then b/1024 else if c%1024=n then c/1024 else 0

private def bigLabel (b c : ℕ) : ℕ :=
  let k := if (getBig b 7)%1024 < c then 8 else 0
  let k := if (getBig b (k+3))%1024 < c then k+4 else k
  let k := if (getBig b (k+1))%1024 < c then k+2 else k
  let k := if (getBig b k)%1024 < c then k+1 else k
  let w := getBig b k
  if k<15 && w%1024=c then w/1024 else 0

def edgeAB (t : Fin 2835) (b : Fin 567) : ZMod 3 := smallLabel tableB t b
def edgeAC (t : Fin 2835) (c : Fin 567) : ZMod 3 := smallLabel tableC t c
def edgeBC (b c : Fin 567) : ZMod 3 := bigLabel b c

private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | s, n+1 => f s && checkRange f (s+1) n

private theorem checkRange_true {f : ℕ → Bool} {n s : ℕ}
    (h : checkRange f s n = true) {j : ℕ} (hj : j < n) : f (s+j) = true := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa using ha
    | succ j =>
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih hb (j := j) (by omega)

private def checkFlag (t i j : ℕ) : Bool :=
  let b := (getSmall tableB t i % 1024) % 567
  let c := (getSmall tableC t j % 1024) % 567
  (smallLabel tableB t b + bigLabel b c)%3 == smallLabel tableC t c % 3

private def checkPanel (t : ℕ) : Bool :=
  checkRange (fun i => checkRange (checkFlag t i) 0 3) 0 3

set_option maxRecDepth 16384 in
private theorem flatChunk0 : checkRange checkPanel 0 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk1 : checkRange checkPanel 63 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk2 : checkRange checkPanel 126 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk3 : checkRange checkPanel 189 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk4 : checkRange checkPanel 252 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk5 : checkRange checkPanel 315 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk6 : checkRange checkPanel 378 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk7 : checkRange checkPanel 441 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk8 : checkRange checkPanel 504 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk9 : checkRange checkPanel 567 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk10 : checkRange checkPanel 630 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk11 : checkRange checkPanel 693 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk12 : checkRange checkPanel 756 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk13 : checkRange checkPanel 819 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk14 : checkRange checkPanel 882 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk15 : checkRange checkPanel 945 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk16 : checkRange checkPanel 1008 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk17 : checkRange checkPanel 1071 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk18 : checkRange checkPanel 1134 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk19 : checkRange checkPanel 1197 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk20 : checkRange checkPanel 1260 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk21 : checkRange checkPanel 1323 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk22 : checkRange checkPanel 1386 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk23 : checkRange checkPanel 1449 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk24 : checkRange checkPanel 1512 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk25 : checkRange checkPanel 1575 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk26 : checkRange checkPanel 1638 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk27 : checkRange checkPanel 1701 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk28 : checkRange checkPanel 1764 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk29 : checkRange checkPanel 1827 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk30 : checkRange checkPanel 1890 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk31 : checkRange checkPanel 1953 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk32 : checkRange checkPanel 2016 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk33 : checkRange checkPanel 2079 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk34 : checkRange checkPanel 2142 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk35 : checkRange checkPanel 2205 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk36 : checkRange checkPanel 2268 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk37 : checkRange checkPanel 2331 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk38 : checkRange checkPanel 2394 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk39 : checkRange checkPanel 2457 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk40 : checkRange checkPanel 2520 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk41 : checkRange checkPanel 2583 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk42 : checkRange checkPanel 2646 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk43 : checkRange checkPanel 2709 63 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem flatChunk44 : checkRange checkPanel 2772 63 = true := by decide +kernel

private theorem check_all (t : Fin 2835) : checkPanel t = true := by
  have h := t.isLt
  by_cases h0 : t.val < 63
  · have hl := checkRange_true flatChunk0 (j := t.val-0) (by omega)
    rwa [show 0 + (t.val-0) = t.val by omega] at hl
  by_cases h1 : t.val < 126
  · have hl := checkRange_true flatChunk1 (j := t.val-63) (by omega)
    rwa [show 63 + (t.val-63) = t.val by omega] at hl
  by_cases h2 : t.val < 189
  · have hl := checkRange_true flatChunk2 (j := t.val-126) (by omega)
    rwa [show 126 + (t.val-126) = t.val by omega] at hl
  by_cases h3 : t.val < 252
  · have hl := checkRange_true flatChunk3 (j := t.val-189) (by omega)
    rwa [show 189 + (t.val-189) = t.val by omega] at hl
  by_cases h4 : t.val < 315
  · have hl := checkRange_true flatChunk4 (j := t.val-252) (by omega)
    rwa [show 252 + (t.val-252) = t.val by omega] at hl
  by_cases h5 : t.val < 378
  · have hl := checkRange_true flatChunk5 (j := t.val-315) (by omega)
    rwa [show 315 + (t.val-315) = t.val by omega] at hl
  by_cases h6 : t.val < 441
  · have hl := checkRange_true flatChunk6 (j := t.val-378) (by omega)
    rwa [show 378 + (t.val-378) = t.val by omega] at hl
  by_cases h7 : t.val < 504
  · have hl := checkRange_true flatChunk7 (j := t.val-441) (by omega)
    rwa [show 441 + (t.val-441) = t.val by omega] at hl
  by_cases h8 : t.val < 567
  · have hl := checkRange_true flatChunk8 (j := t.val-504) (by omega)
    rwa [show 504 + (t.val-504) = t.val by omega] at hl
  by_cases h9 : t.val < 630
  · have hl := checkRange_true flatChunk9 (j := t.val-567) (by omega)
    rwa [show 567 + (t.val-567) = t.val by omega] at hl
  by_cases h10 : t.val < 693
  · have hl := checkRange_true flatChunk10 (j := t.val-630) (by omega)
    rwa [show 630 + (t.val-630) = t.val by omega] at hl
  by_cases h11 : t.val < 756
  · have hl := checkRange_true flatChunk11 (j := t.val-693) (by omega)
    rwa [show 693 + (t.val-693) = t.val by omega] at hl
  by_cases h12 : t.val < 819
  · have hl := checkRange_true flatChunk12 (j := t.val-756) (by omega)
    rwa [show 756 + (t.val-756) = t.val by omega] at hl
  by_cases h13 : t.val < 882
  · have hl := checkRange_true flatChunk13 (j := t.val-819) (by omega)
    rwa [show 819 + (t.val-819) = t.val by omega] at hl
  by_cases h14 : t.val < 945
  · have hl := checkRange_true flatChunk14 (j := t.val-882) (by omega)
    rwa [show 882 + (t.val-882) = t.val by omega] at hl
  by_cases h15 : t.val < 1008
  · have hl := checkRange_true flatChunk15 (j := t.val-945) (by omega)
    rwa [show 945 + (t.val-945) = t.val by omega] at hl
  by_cases h16 : t.val < 1071
  · have hl := checkRange_true flatChunk16 (j := t.val-1008) (by omega)
    rwa [show 1008 + (t.val-1008) = t.val by omega] at hl
  by_cases h17 : t.val < 1134
  · have hl := checkRange_true flatChunk17 (j := t.val-1071) (by omega)
    rwa [show 1071 + (t.val-1071) = t.val by omega] at hl
  by_cases h18 : t.val < 1197
  · have hl := checkRange_true flatChunk18 (j := t.val-1134) (by omega)
    rwa [show 1134 + (t.val-1134) = t.val by omega] at hl
  by_cases h19 : t.val < 1260
  · have hl := checkRange_true flatChunk19 (j := t.val-1197) (by omega)
    rwa [show 1197 + (t.val-1197) = t.val by omega] at hl
  by_cases h20 : t.val < 1323
  · have hl := checkRange_true flatChunk20 (j := t.val-1260) (by omega)
    rwa [show 1260 + (t.val-1260) = t.val by omega] at hl
  by_cases h21 : t.val < 1386
  · have hl := checkRange_true flatChunk21 (j := t.val-1323) (by omega)
    rwa [show 1323 + (t.val-1323) = t.val by omega] at hl
  by_cases h22 : t.val < 1449
  · have hl := checkRange_true flatChunk22 (j := t.val-1386) (by omega)
    rwa [show 1386 + (t.val-1386) = t.val by omega] at hl
  by_cases h23 : t.val < 1512
  · have hl := checkRange_true flatChunk23 (j := t.val-1449) (by omega)
    rwa [show 1449 + (t.val-1449) = t.val by omega] at hl
  by_cases h24 : t.val < 1575
  · have hl := checkRange_true flatChunk24 (j := t.val-1512) (by omega)
    rwa [show 1512 + (t.val-1512) = t.val by omega] at hl
  by_cases h25 : t.val < 1638
  · have hl := checkRange_true flatChunk25 (j := t.val-1575) (by omega)
    rwa [show 1575 + (t.val-1575) = t.val by omega] at hl
  by_cases h26 : t.val < 1701
  · have hl := checkRange_true flatChunk26 (j := t.val-1638) (by omega)
    rwa [show 1638 + (t.val-1638) = t.val by omega] at hl
  by_cases h27 : t.val < 1764
  · have hl := checkRange_true flatChunk27 (j := t.val-1701) (by omega)
    rwa [show 1701 + (t.val-1701) = t.val by omega] at hl
  by_cases h28 : t.val < 1827
  · have hl := checkRange_true flatChunk28 (j := t.val-1764) (by omega)
    rwa [show 1764 + (t.val-1764) = t.val by omega] at hl
  by_cases h29 : t.val < 1890
  · have hl := checkRange_true flatChunk29 (j := t.val-1827) (by omega)
    rwa [show 1827 + (t.val-1827) = t.val by omega] at hl
  by_cases h30 : t.val < 1953
  · have hl := checkRange_true flatChunk30 (j := t.val-1890) (by omega)
    rwa [show 1890 + (t.val-1890) = t.val by omega] at hl
  by_cases h31 : t.val < 2016
  · have hl := checkRange_true flatChunk31 (j := t.val-1953) (by omega)
    rwa [show 1953 + (t.val-1953) = t.val by omega] at hl
  by_cases h32 : t.val < 2079
  · have hl := checkRange_true flatChunk32 (j := t.val-2016) (by omega)
    rwa [show 2016 + (t.val-2016) = t.val by omega] at hl
  by_cases h33 : t.val < 2142
  · have hl := checkRange_true flatChunk33 (j := t.val-2079) (by omega)
    rwa [show 2079 + (t.val-2079) = t.val by omega] at hl
  by_cases h34 : t.val < 2205
  · have hl := checkRange_true flatChunk34 (j := t.val-2142) (by omega)
    rwa [show 2142 + (t.val-2142) = t.val by omega] at hl
  by_cases h35 : t.val < 2268
  · have hl := checkRange_true flatChunk35 (j := t.val-2205) (by omega)
    rwa [show 2205 + (t.val-2205) = t.val by omega] at hl
  by_cases h36 : t.val < 2331
  · have hl := checkRange_true flatChunk36 (j := t.val-2268) (by omega)
    rwa [show 2268 + (t.val-2268) = t.val by omega] at hl
  by_cases h37 : t.val < 2394
  · have hl := checkRange_true flatChunk37 (j := t.val-2331) (by omega)
    rwa [show 2331 + (t.val-2331) = t.val by omega] at hl
  by_cases h38 : t.val < 2457
  · have hl := checkRange_true flatChunk38 (j := t.val-2394) (by omega)
    rwa [show 2394 + (t.val-2394) = t.val by omega] at hl
  by_cases h39 : t.val < 2520
  · have hl := checkRange_true flatChunk39 (j := t.val-2457) (by omega)
    rwa [show 2457 + (t.val-2457) = t.val by omega] at hl
  by_cases h40 : t.val < 2583
  · have hl := checkRange_true flatChunk40 (j := t.val-2520) (by omega)
    rwa [show 2520 + (t.val-2520) = t.val by omega] at hl
  by_cases h41 : t.val < 2646
  · have hl := checkRange_true flatChunk41 (j := t.val-2583) (by omega)
    rwa [show 2583 + (t.val-2583) = t.val by omega] at hl
  by_cases h42 : t.val < 2709
  · have hl := checkRange_true flatChunk42 (j := t.val-2646) (by omega)
    rwa [show 2646 + (t.val-2646) = t.val by omega] at hl
  by_cases h43 : t.val < 2772
  · have hl := checkRange_true flatChunk43 (j := t.val-2709) (by omega)
    rwa [show 2709 + (t.val-2709) = t.val by omega] at hl
  by_cases h44 : t.val < 2835
  · have hl := checkRange_true flatChunk44 (j := t.val-2772) (by omega)
    rwa [show 2772 + (t.val-2772) = t.val by omega] at hl
  omega

theorem flat (x : Chamber) :
    edgeAB (coordA x) (coordB x) + edgeBC (coordB x) (coordC x) =
      edgeAC (coordA x) (coordC x) := by
  obtain ⟨t,i,j⟩ := x
  have hi := checkRange_true (check_all t) i.isLt
  have hj := checkRange_true hi j.isLt
  have hval := beq_iff_eq.mp hj
  unfold edgeAB edgeBC edgeAC
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  simpa only [coordA,coordB,coordC,Nat.zero_add] using hval

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
theorem obstruction (fa : Fin 2835 → ZMod 3) (fb fc : Fin 567 → ZMod 3)
    (hab : ∀ x, edgeAB (coordA x) (coordB x) = fb (coordB x) - fa (coordA x))
    (hbc : ∀ x, edgeBC (coordB x) (coordC x) = fc (coordC x) - fb (coordB x))
    (hac : ∀ x, edgeAC (coordA x) (coordC x) = fc (coordC x) - fa (coordA x)) : False := by
  have z0 : (0 : ZMod 3) = fb 0 - fa 0 := hab (0, 0, 0)
  have z1 : (0 : ZMod 3) = fc 3 - fb 0 := hbc (1, 0, 1)
  have z2 : (0 : ZMod 3) = fc 3 - fb 15 := hbc (7, 1, 0)
  have z3 : (2 : ZMod 3) = fc 75 - fb 15 := hbc (47, 0, 2)
  have z4 : (0 : ZMod 3) = fc 75 - fb 17 := hbc (57, 0, 2)
  have z5 : (0 : ZMod 3) = fc 4 - fb 17 := hbc (9, 1, 0)
  have z6 : (0 : ZMod 3) = fc 4 - fa 0 := hac (0, 0, 2)
  have bad : (2 : ZMod 3) = 0 := by
    linear_combination z0 + z1 - z2 + z3 - z4 + z5 - z6
  exact (by decide : (2 : ZMod 3) ≠ 0) bad


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
theorem noFactor {T : Type*} [Group T] (z : ZMod 3 → T) (hz : z 0 ≠ z 2)
    (u : Fin 2835 → T) (v : Fin 567 → Fin 567 → T)
    (h : ∀ x, u (coordA x) * v (coordB x) (coordC x) =
      z (edgeAB (coordA x) (coordB x))) : False := by
  have e0 : u 0 * v 0 0 = z 0 := h (0,0,0)
  have e1 : u 1 * v 0 0 = z 0 := h (1,0,0)
  have e2 : u 1 * v 3 3 = z 0 := h (1,1,1)
  have e3 : u 7 * v 3 3 = z 0 := h (7,0,0)
  have e4 : u 7 * v 15 14 = z 0 := h (7,1,1)
  have e5 : u 47 * v 15 14 = z 0 := h (47,0,0)
  have e6 : u 47 * v 80 75 = z 2 := h (47,2,2)
  have e7 : u 57 * v 80 75 = z 0 := h (57,2,2)
  have e8 : u 57 * v 17 16 = z 0 := h (57,0,0)
  have e9 : u 9 * v 17 16 = z 0 := h (9,1,1)
  have e10 : u 9 * v 5 4 = z 0 := h (9,0,0)
  have e11 : u 0 * v 5 4 = z 0 := h (0,2,2)

  have h01 : u 0 = u 1 := mul_right_cancel (e0.trans e1.symm)
  have h17 : u 1 = u 7 := mul_right_cancel (e2.trans e3.symm)
  have h747 : u 7 = u 47 := mul_right_cancel (e4.trans e5.symm)
  have h579 : u 57 = u 9 := mul_right_cancel (e8.trans e9.symm)
  have h90 : u 9 = u 0 := mul_right_cancel (e10.trans e11.symm)
  have h5747 : u 57 = u 47 := h579.trans (h90.trans (h01.trans (h17.trans h747)))
  rw [h5747] at e7
  exact hz (e7.symm.trans e6)

end U43Cert

namespace U43Action
open U43Cert
private def rows (k : ℕ) : ℕ :=
  if k = 0 then 0x2abe0aa012bf18a3d82b340aad02aba0adf82bec0a9e82a700af4a2c41ca9d22bc40a9882aa20a6212a943acb8247a0aea42ba48b0802bce0ad782ad00ab202c108a6062b814b09027ec3ae502bc809fc0ec158ab54ebdc0901625e88b0652be20a3862ac10af6429680aa21273c4aa602b24cb1192bae0a6416a3809d00270009bf127a04b0f02c4809b6026c609e282a361a93129018aa16290c0b0d02b4c3b0c02b5a0b07a2bf4c97b0eb1c3ae8825f03ac68eb100aef0ebc20895623e21aedaea7dbaee1274e3a0a027980a7f0293589482eb140a210e94c092b8eaf1baca02bfc0b0e02aa40a586eae03afe02c0c08c9824480a63666e4063166b6c0a7302c2c0ae622be80abb92c280ade827958ab70ec0809024e9c58ace02b3d8a376242438f415cd1d9c12ab680ad91243a472976a923b0012a2a090f169d44a768e94839988ea019a46026dc4a23624c43a590232009bc8e6e80a288e72e592c92a184a858e3b25a9402c0448ae720693a96728fd8a9a0df2e0a1682278094180e002ad88e539c89602b884a89622b5ca6562b9d8887629758a5f621d0087162ae40ab68ea05893f12118494f021940aec027bc367202288082a022c80a7d2eb8439aa7253689130e129c84962aac3924121a149950263848456268588af2e8f13af90247dba840ea0e38f04ebd589a06269005a7499151932660a607dc41c7848540267008f78e2c18a209156807f3028640a180262588f10e3a20a996d99c0ab102181465a11d2a09d50e78606f9911044959025620991029aa05cc624e507d76277806744d9da08a50628cb3286e244488b02b90088902815ca031201d8a0811e7d8a07725ae08dd020e80964013f009ff027e20ac08e50239f68eb0609f58e7d039f38ddca377182944487d01e3c0a3b0e7199a6d02729b4202212c07d8023d849707278c39ed6e8723aaa02631874801d1da8670e6b187ca8273208530163d09420e516384c093602a136e8cc59fa81ed5466b02b8c4add163ca290a0a89208f592544ba8c868d089c50271cc9ee8e41a872e0dcb589ce86b700ad28a724a8ef165321abe8a894ba880ea8d39b482b5008d5aea093956a23503ad5824c2c82362762092da248987c902921c7416158e0a1b81944382b828c809284d529899e72b444a2e12b41c83f61c48071171c2183cb025f6384201c380a950263446af0257c099081fca069502904499a72b30b6d601bc04a5c61a20089071b6c077f024ce076b0265c09f00265806c1022040a3a8e5e23ac38eb2149768eb0a09750e5d009730dacc06b28dc7c075b022a1b7f901e0407b101d700a010259c095781a8c096901a92099202004069c0228435d68231406fd0210004180261208e101b100a798e232396a8246c88ce8da0a09820102c090d0e3a98a5402afd8a476241e07c582311885202af6b9f212764371d8e1568671019c00a1422aea0a45021b807368a88805d5823280a6982142189b8e4f039e051c720927021c18a7c028c6c86d897dc2a4e028b63ab3828ac47d99209cb95c01db209a35295c08b58e848071581d0c391c6eab20835a28f8b752420d0072311c89c64ea193488fa823e63aa78293039bb86721ba74966f949ec8e3b59a788aa404a91064318a7b923fa874d0d8e608ff6240dba9b624568a972234a891401d5e8756618da06352e4462a779299e390b8aa48272a6ea3d1a7a4296dca8b118c8484e72a1c5730020c188eb6e772064172541c8e76a238098b00c7d895a01ae406d901aa00a02818540999020b63780920c4098f015800919ae460376202712874c0d7fe35fe02552038b0dd42374f0229e0a490e9f8384f8198448b48e844b7c8017cc368e129a054f161d8c06d871909d62e0da1807f681b7007d001da409df0da5a37c4126b6871b829c0b8ab529bd8a727283c3a6e6a0e149b8a1d24066982838c5d49174e05d28e5108a6c028bc056e929ac093531f3049430e77408c30130489380a24c4a66728304a617261c45c661715c5ba72614076e0289c377e0170805c10282c0a5e621cd8471016f40a0901f8809f1021dc030f016cd897e0260407b91220007c061d8405ab616a805a012898088f61b740a392a75038289274a48c78db8a07a60167a07830295a49238e2640a550209109d78608585ed024a9c1ef80ef2374e8dd2e06a98185a08da8d84c06eb816520a5081c6a0a4f024d185ce419bc392f92421b56971f6c09ab0292dca4aa1f76371782912ca4261be8482e0254c070a02360099b62074055f015740775028a4081602290c81401ea409174245a0429a4da6395e02399c588025c807580dadc09218276c0a36828d6092531c4db54b027688a30627ad07fc61f9406e862575c83c00b340680028b18558014dc3536628a8080c12628470601c1407041085c03f17119a369a01bc445d78203c45c301f05ca0601485852261e8d879801fec09fd01dd8051701e34097f01c01886901804096e80ed6022c05782077701d9c0a000285c06fe013ec04fa0221405e5017c9b8ba81af8024681d9007e8116ec096c016a044e161f9805c701c9994b00137849a90e6c0886381cec0a1f0287a0a1d0134db4d261b1c0a1a0183586a201de807eb8d3e405290285449628dd0209ea0219805c9813098a10825860a0d6ca8d8806721f988d7014f98598612d988e2122e0098600f8c05e911658093e615a804af0d2b988df0126c0307816e005b7016d801a8015d8485601a98049f0e1a806ea0200c052071249855e01e540a0401e51851d61e4c04966125444941147c48046125d879b61e68079900971c83d0238c087c0185007fe0de1836b80d230051b0de1034870161036a701e20080201814096f81aac08e40222007ee01d6836ba0178407ea027fa096301468080d00ea4061b627e439f78203a07708262005f86e60c092682304175501fc007ef00a3c07e711d94065d0216c087601e2c082c00f1003cd8e080099301af006100e16439c3ae708869d01de208cc8e6ce88cb811220447815fe09040234008cf827a409e706790389d6669e47d311109b9a60193c38482226806526d0f036aa1196db9d60596033ba6db30476d6e74435f96e7358628623a438bc15cc98432023f008fb20d7e0449a1c9c09bd6d8fdb725622ec58f30d0b439b5126c9c50f012800843026bc49ae82525093b8228208220108409a88156409a58164189a26267c499d72079c70b01b0007910204c058001e8408120265008110105c04160105446026166989520218984c881f38096501da007010235847468161c35646d61804090d02183ff8a0bc0557120dc06e4114ca05b500ae0486c815c6052f01ef985e40d324388a015ec44048215e080a0167405db91ea847e401700087b112cc096d02185c33801e4006497187c03df0187804e261bb584e800f6803d961f44445201b48044f01138073d10f5184ed0256c045b81294067f0260008db011b807ed0d1c0070f00f20085a0123c35ac0115c037d6d41d89798e5de385e8dac6397101364043b6236646ac01f5008d382370078e02160034f025a0096681ce0060790ee183af010f838b601fd40800020ec046b011ca066c0e58007bf00e80068c0142d86650ce6c039a6198c447d01428047a011e588be1223404f601f3c350271355b8b98255635fb619f407fd01555c53801cc5d6f20154c338a70e2445cf0e52e05a36252988c20e51c09378251808978e30043820ce05893d919cc393a01cd5b9360dcdd837b0cde9876a09a5c392e119b436916d19186891196587446e4a6044361cf8065571182361a01a15c6506dab9892001369b7d60e475091aa1802a55691cb207de1179d9568649fdb9107189188e5699f056436cd983724610ac363e6c889b62a0217639058cd8034450240288fda10b8864a818bc08a9318ec062c61f819629723b9c1c06cd79b35c01cbd8626610c4022461901b62274d9591c60187406cf0139c04e901b4587e3613c004ea80dc003531238208de01e1407a800ecc035080f24075d8d3fc07d560d2a034901fe2085f80ef8369f8180d869261a4c050c0150586b4020cc08d182170033f0511188cd6dfddb5f50199988c6050d9b668010d4066a0e2fd84340ccf1b33b00ce838bd00e21c55470f84384d1191db4dd70b4c03ca01e2433350d4aa08b701a0e052d01688033080cbe057580fe433f500fd006e0022cc48b1822b208aa8229ac7c300ca833290e27cc56b0e27185b1019dc089841740387562251889211eec4884016f8088301ee807ae01b94080901eb4088202219c7ac10c78031d00c700540021fc0879612e406b500e9c02e101534331671d7c087a621e005b4021c8486f2d9d4356f01779830c60c2c030101f85c572121ae080b812a8061c6162c031871ef1827101f7c06de120da06df9129c458e01c6188642108803ef0104044b801049c1ec019ec06f50dbd1877b0124035100cbc4054e81aec063a8154002eb80baa05738109c04240108c07a5016544593811a006ef81ec00577815b407c60214604c30126807b30dec987b77137186486ccdc356202095b84781530352702110070d02104083e014ec0542020e408180205d8815120c8b679719e005ec6474d854f01b0804a601c8207a70152036f702099b2d20d594031300b4432bd6caf002b16d630450861b4182fb1207d840200ae5881c00fec04be0206c07160e06402c800acc02b201b8c081000bdd86f3914b004f20d334021401b9a06ff80b5c458d00b5a02d500aa002a781e75880861e5dc7a411471880561f0806e70da6c050e813d607ff0d43604840d20c329f8ca7a072101098348a0d44e35128d424078201810060661c0d87fa60d08329800a5c029601400036f0195003c000e38429401d5006fc01fd007f1011780290811bc06988d15405740133037ec6d95dc28a80a2436560dfa603a501b0e04e501b5006ca00d6006200090c33570166d877360d58028101b55c567617a1c36705359b73f0df68036d6194db69e6cdb037426df49836b0c9f8027d0c9f1b4ca0177c02ac014b805e20df3402aa0c9e80279009e034bf0169587c780b6c35700103402da009d9b275809a835ad11c0983fd71ef58305109c987b800be4054701ed805cd0ded002d90c9b0426b01ebe07ab00c4445a10128c057e00b0405510069402c00160405ae00afc32650098c059f116bc03e70097d87a261e80079e71e70449161e59879211e3037600120a360f8de2834818d44432578c95a35140c5de32510ccd037870122634888ca6c315e8d1ec069400d1003a101a40068f611d8060a8da81860e00eb4424a61462377d01df0339201de404ec8091e077400e9a340f00f44028201dbe33aa8199186c660906024001b16039301d98039000e3d861980f3841360d844075e00d4634690092e445101b4c03e000a3006ce01b3403c501d6633b780ed8063481d4e0751017e986380d7f5b43f01cf1b74500dd5865c01a10337401ce807396cdcc3229008a00227017c1b5ef017b831b46dccc04306189c035a61cac0728018f4042c60d89b64c01094058200bc032f2015f6057c01078071401c6403000d64404b100bfc021c6086e02106dc40070c01c240707014c40218114fdc2f80156c04f400f09b32500aac06fb00bf1c6f80dbd802f60c848021161bb802ce11bb042ca00b2406e90d2d18599709cc440e0cfdc05e301454333600ad405dd8177003e60098006e160b1c456100b1a43e810b14020390808020100c3443f201260016270c6446da00c2406d700f7006cb00a0c02350114c023461b2406c8608cc01f8007dc01f660f48023f0118c04f30116841f4807cc448d8d83006bf01af4344c816140609807c601f001ad803cc814e98315011d403430182c34568dac2345801ab58293911e001ea807a434778d13606a500f18344b8112806a11115204737056203a8813de069900a4633c1013be34ee00de1b3770c499b39e01a34024f011f8034c00939868b01a2983766c93401dd6077181db00e46346c81a1c02480118a046100ee643718c5c40681019f9c5eb619e802c204c8c032200c84310f60df80662619b803a46d98005cb6ce8c365f6d97983990c74401d06073c34396d0e004370c53432888185c04fd006f204d06133db4ce0c5a9864b30725b6466991003646d88d83590d8f0062b018dc0633818c1b62d10d75836161894062100f7804670137c016c60e36261810730334d0ceee0612008e403bd0d62432380cf0c0608008dc01bb806e831b90d41405040140c01726088e85fc1070e01b6817d9b5f4017c43225617a835e600cc805da00fe0320700fe802060176405d88081431b10c6c001af0cc9835ca01744038601720353900e1401ad606b181a10d2b005c4616fc05bc016e444a9006a841a9112ddc320016c985b000b2d841d0099004ab10ff185a900ff982619169835a460e1181a300688059c00f90459700c6843e200b9185921106c341a8051182fa614f1c58a10ae84314014d005330106432de00b76010600bb8057a0160c32200d0a0026e0087c0579015e202dc0087831960c65401940cc2002f500a98056c00bd202e90064841918064004bc0d2ee04ba0c5a005241148e02e2005ec05660d51405440c605b2cc1104c455c0086444b26101804056150c03eb10faa03e9004f5c1c10d549c49d00c48049c0c58c054961518018a6cad8440a614f4019b00bf5852b006680411014c185356c6640180005fd817e6131804c5013103169614a0052681494018d60a88051e00a91817a005e585198145a32530ca6602550d20004868d1f003bf0141831b76140404fe10754328d0119604f80078803ab0d39001e10d1aa04eb0cd5241e00c5c2016f005b804e60138c04e0006f584db0d35c04d46d345b1ca6132c040c0131c317c0d301b4bd00638326f00c3984b51082c031071288020a00c5c44a8012b432096059c01666059404a401284049e0060833ed9126403f3607fd825b0124c025d60969b16100580048e8d22e329a0094204850c949b29d0d1fe339700e580395604b9b1e8911d001e300910045f011b601d900e5234500c760345d0117183cf0075c015700558315501164334780d1833450045833d700f5803d5604ddb1e60079431e40c2ec0221a511841d48053e04400d0f4043a00735b433610bc02c3810a8036890b9c32e600b9431070d07d841c00671b2151100c44140062442cf10fd801886100404000101db1870050c01426050582680099c026660398032d0ccb0032b0c44033f090fb843ec0061583e57067c019e0067580980046c31b200f7403db60f60015100f4e03d0108e831ed00ed203c7808c403b28ce7432300cec603b00ceba022f004d401340c4cc03ac80a1a02850ca1030f00ce88039f60e70039860564023d008f0323b00370038c0c8aa03870ce0c037f00df183796c779b37260dba30d590da8022d80518912990d8c314a60479b33d8045243402cd6c31476c468035560d48034e00d2c33480c548034100cfa011c80ce5b1c70060c033300cc4032e0c4f8332760c9181d260698430610c6c01fe00c1042ed007f4030300c09830a607f1810e00435810c60bf832af00ab802ad003e982f300bbc32ec00ba0314560b8c42e080b7c019700b6002d46047db1b300b40020e00835820c0032002c470520816b90af802bb00adc02b460ac1810960aa402a500a8582a0003dd829c805d031756c5d800f600a54029200a38028b00a1c013000a0181f9909ec02776c9d03270009b58269004fd82620c97982596096180e360952015b00571b15d0c388024c00924024500908323e004b400dd008d83232608b8022b804aa02260034580b30071180a70c7ea01be00632421d6c86802161084d820f6040002080081032006030c00c26c7ec00d2003ae41f50c7c831ee007ac31e70c54000bc0077c30ea60769b1d60045c00e90072e418b9044800c9607380113003c400ed002adb0aa0029001c800715b0cf6070a41846c6fdb0cd6c4540131006e000bd006d601226c4080138006b831ab0069c01a460681813a00265b198603e001930063c00fb6c24c00920c2ba40e70061800e4002b18111003e40127605f580ca004f00178005cc30f4003d430880c3bdb153005b400de0031401210025400fd90530014b00395810a00591809a60410015f0056830e00c38400790c3680124005500087003c9b086001d80075001b9814e801ce00b1004edb12f001fd81490027a31200016db06f9031801056c500008d003f000ec002300108004e4008b0019c00660019400b9004b001320028c01180034c00a20018800610015db12b0027c00af0017c00b8004a240a09040c01250048c009d00161b11d6c210008000465b0b6002d400330035200839032e40b46c18c004d0025801016c42c007e003a000ee001f580ff003f9b07c0012c004a0012400c0002fc00be000d4007a603cc00d80035c003b002c00082902c80069902a1b0d600240008f60238002b0022580df0020640360036c00d90011000ad9014600cc0014030ce8c340004f000e5b0386c0ea4059900f000c70031000c10011c009b002e800b70014800a6001c64043000b0405e24109b0789029400a9001040032000c4303000284006a901b1b06b00081b09c000d00097002500091000fc008a000f9803d0c214005500150305300064007b0011980450c1dc0074001ca00700c1b5b02d001a0006400170406000174005a6c158002600068004e0013000480005000130008c302100100001d0007000280c07c002e000ddb01b00079b02a000a400170009c002f00038002200059b00d00094002400030000a0002400080004400100003c00050006000150004800060002c00070000c0004000080000000040
  else if k = 1 then 0x2ae20ab712ad40ad502bc03aef0eb900abc82b1c3aec02b083a9742a008a7e629f03a6d829aa0a660297c0a59029610a52028f98ab902b4c0a46028ec0af20e8a18adb6288d89fb02bdc39f982c383b0d0e7d00a3c22c2409e54e79189e30e7843a8972b2439d30ec300aa612afc4a5d6271a89c50270d3a0f727a04af5629c58a4b0290189b56e6d00b0f02ab00afa026913a4802a38099502701898c62b00097c02af40ae60e884cb0a0e8280976029683aae0ec203a5302b300ae212a3cbaca02c2e0940128640afb02c4a0b11125ec3b10024ae39ef02ab40974027b8891f02b0c3ab202b50091d0e47189196e454b9e066b8c4a4c028e64a92629780a6f7240c0902a27e0095902935ba6b0240008ff6e3f10b072290d88f66299e3a4102a8d8a7b928924abe4eb400a42029ba194c823ba0ae772444a9dc923a418e78287009f00252108d562c1909c782c1589780ec103a919233938c8029d51a31362be4a782a8d2c9a1026240ada6286ecaa172a322b03829560a9b02c0a094a424f65a948ec0409d06225008930224409120221d8b0002a880ae16229409ce8eb103aff02bf88a2d924862a6c824de3ac102bf40870122cc59df8e6a5ba9c6ea940ad90231d394712b44093e6ebe408a80e75d0a9662a340a9302b6188eb0abf18835a2bb50af80265c0aa49225988299263989d2169d2c89d4e67c0a77566962a1d026fd8a57924a99818020bc099462bd989648253808cb62a424af4622640ac8522a859d616122ba2f02a100a70b26982aba0222c38838e3e9393806838b7ca81f20093a4e2618add72851389f262b189900eb1809f30201007a401e70079901e6007940210839968e66c077e8e62009f5027880af301dc80af182a780888024c409fd02bb80a0901db4089002a0c0ab302ac1075761d3539a86251609a342b7049b0a26dc0aeb2eba98ae90e7f00ae80ea9daa4f8e30837426ea1e49ae8e689073e0e0943a442287c573a01cdd8ae50e8d459600e99588746296e391071ccd973271d5a073065cbd9a7f82b828adf01cb60ade2e414372a16b398a2e623d508a925ca1a7276a352b72575c9149e601c8d9ad76eb58072285d3c39178279e87db8a76e382781c7209230e1140a4e6e7ad8716128681a3086b48b9e9227688a7301c498a32022b98965021280a000257c08d301c380a3a028063acf028a5885b01c1dc9580282c381f028d9881d02b3586ed02065ca72027f806db021f5c6d311b1a07ec0de3e36c08e5dc086102218096b02b2c0ab60dacc0748029f4398002b14087c82ac4095301dec085a01ab987e301b2207b601ef0097d01dcc06cd01ce436a001f4a099d0289e0963622c4389c86744399a01a50469061a3c068a01ad00a9d02644068591a080918024680973019f4074b6d9e9867702898067502a2e0851029a4867302a088a491226989ea819bec93b8dc6a066d0eaec473c0291dba68959a839438e844b668028542a548e14836660d995b7fa0198989f601d10086f0a2d2465c0196d8ab48e8b1a92081966365711992065371949c9ab0da440a56864a60aaf019388aab0eaa9864d025500aa96e55409b181d440aa84e435b66c0e9840a8846735c6446d90c29146d920064105901963f118f9c63b158e409c20e3f43aa002a7e86368ea680a996d8d5b9040ea6088cf02858b85c018c9c73f02a5589be218c008710d8bc18346d8b0262a06a2a0629758a00a3f0589d9a86098905a858188c58ab1187c461d01870061a61afc07e1021f806b201f0006110183037d5918144603018080a81626eab999017f806a601d7c38fb029e8b5fd01b983a25617e405f8629e40a4a2d9b845f60d7d405f30277835f1117c04764017b84840017b185e86178c05e2022e037ed0223406f7824ba4a501594039620dbe03a769267985d48283188e51288059bd4a91435d20dcd64a5c01d1826600174045cf8d9600a0d49cb98a332e58625ca025198a220284185c8028e185c6029900a63021e98a62027c408770192408b6017040a180dfa808018e7dc0a60625f80755020180a178db2c45b6716e587df023780986725d605ab0224985aa021e1888f0185585a96273d87b911b3988f30e944492f0569805a3616b9b7cd61761859a0164635904197db5a50211c058e01bf0097f0161db6b60160835810e3e40993025c4057a0d5e6057861689857089f583718024d8394b015b6056b0d5a0077f0159635646e67007b30e87ab8640158809aa01a2c075a02808379b022f4055d11bf5c83d0e0e9c5dd020f1c81b01565b6f661ec80a3da23c5b72cad8d23555015500a2a01544055001538054c0152c0a379173429ad81c65b9d80d525854871514369c01500098f014f0098d01bb00839014dc098a728ac06eb814d0053361e9d88130e0498711014fdc530114b4052a014a185258d491c521016dc052002210080502820079e11ef808898d44e05110143c050b11ddc0509024cc0500613f6363801bf804fb61438070461dc435d981c0005198d3dc08b70260c34ef0e2280774013ad865e113a044e501389896f0137808df01374087f01b5004da0136649af85d1404d77135834d36215038d99134404d07259a04ce1133404cc01326386b6130c34c26284e07140284805d181c6c04c0012fc04bc01f0985bc1237004b8020080790025b004b41179008731165c45bb025b404af6de9988490e0d804ac012adc4ba81eb837ad6171404b7712a186ff21282081461ed184980e81c079371e89849601c1584950200c479d6281808410147c0a0502810049401e5807090280c07a371e49849001ef409828d23a050d01c1804898121c05b80120c048b8dc30048201204047e019e584784182d884d027fe37540153c3972011b8052c011b007fc013e8375001fa4096a027e807f20d1a805da0119409f20118584ee6140c045f01da187670d1bc045c022fc05061116005b301d8038d00dd6434560d14c044d0210c075e0d12e39ed6272a088501df404f90111c091601dd409b20d84c09ec2dc8239516d10c0442625e406978229017da024c0044002775b43f0d0f1b8f702764343a124fc04390275409680d0dc49d4610d988a6910c809cc6a72dc43102725a9c86a27989c4820ceb64c06704542d0e6f199bb650b039b9766e0c9b66a6ce25128dd3234250108834210e6b207c60250a08266e14c041f0269c441e01f24041b0268188110142184a60266004170de18047001059879501054499271e3007a061fcd8413011ed841101fc007a941fd8083e72188067b0102804090e2c038b5820dd85d305b8a0407910180405015f1849e01064098b0207008178127005350181806dc0233033f700fcc254381bd2040060fb033e988fa183e411b9c098701665c3e2011f586466cf8003df61f78098510f7403fe00f7185e9021c9896900f61b88210f5d85c4025ba03d50e61203d30cf4983cf8cf32068d1260638e000fe804ca0d0a003c80128c03c501850063a0217c045a02568097a0237403c38d29403bb025c186ab00ed986ad0138033b401aa186a70e34403c900ec186086137c25018a59c03ae0ceb443aa82084069b0da0c068700ea0374780e9033a102578439f617b5c92202575895c00e61b6c110e5c08440256c03950ce4c069900e42395790e38069a02558063701004038a00e81895200e2406fb025418782610c0194f00e18094d00e08094900e05c56f0d93c0944b231849410e44c337f6e4f0337e024e4037b024d439346e49a0379124c983786e28c08666df9c4376724b4092c60dd5b9288e280092710dc605070186c092572491c36d022c8367002479091b01cac263308da0088e02430042b71b5db3666e43db90e04d95b90b0a429a90912421c5e709885b90715adc090601fdc06810240638fe6e0ca364b063e1c35e6e3d008f208d7424dc0e3c01625023bc28ed763b008ea68e20262b023a058e6157ad863c6d6d408e410d6188e3023880654023858354057d0437710d40087661ae0074e00f1c08db00d38034d0cdb0334902368378060d20034701a8d834501ba008d810d1008d702358046360d0004240234808cd01118033e90cf648ca02325833c6231438c40186048c300e3c08c11230043ce122f84692722f186226179836cf022ed863d057a8333601ee808ba022e4033200cc0045d80cbe083b01650832e01dbc07f1821a9832b00ca80329022b606f50a29c37c78228848a18cc9d882804c99c3701226c03230225c03200225407ac01b2405c3614b8088c00c78351b00f28031d61f0447b700c70088061e24080802205c62000c5c076100c68033b00d5c0385021b1b310015f4087b021e4087560c39c30c6e1b808650167a086d62159830a6cc25c3086169204c400c840306021a406da7114587b810c0c03020177104c7012b448688e19c83006e18c02ff00bf4050c01571c3430cbe008606d08c02f20157c04a40e178385d0cbb802eb00edc05ac01bc182e80216438588215d82e500b8dc2e28cd4c02df8cb79c2dc8e15616710cb6c385080b68084f0d320045262138035c65549b84c8e12db2d20e11802d10cb39c58401579883f11629c2cc00b2808386d53402c760b0c0831020c0036471599b82e020b4077c0e0b00558020ac082a00af588246208dc2bc0149a08220cfa806e380ae802b912080081070e7984141207802b700b0003e700acc081a00baa06e902058081560ac232af0203c42ad0d708080e01de402ab02034030b0203182a70151a080b8e029c41a00a9188090201c079a0147802a260a8585bf00a7c07ef8ce50029e0122a04c60d222380081c8637ff0127437fe01fd0078d0162c07fd10a6187fb01c41865501d8c450560d18076a0113986a185fe582930135047f88ca4207f561dd83753011b407ee00a38028d00a5c043500a2832890ce6807eb0ddad828700a1807e860a1004b661f9842830139987e500a08028501f9183b801aa836a205f8807e0018b4338701f7407dc909f987d971f60327d013f847d76112807d401f4dc47301f4447d001f3c04840daf437ce8d5a805930145432ae0167407cc0df2d82766df1407c4009d4049901f0c02dd01ebe027301efc07ab713a5831b01eec4270009e402d6009b047b56cfd0059211ec407b0709a4326801ea982660dc3c06b00160c36ba00990026701ea204080dbbc05100dba802612098004bd01e94325d61e84079f01e5c04930096d825961e44025701e3a03b20095807878d45a078b81452378a0121834850132c378801e14078401200347f0de0c06d86093d87026100d83d401e04824b10f64024a010f404cf00920324701c2c076601de804f801de0024501dc0024e60e8c324200904376e00900060160fe4376c608fa0769008f405df81d94023b01ad4038c01d88023901d7432380c8dc375c015a58598608d1831961409875b008c607588d348022d00fd40752017f0022b308aa474a01d25822901d0c07410c8a0347401d01b3be0dcf4473b00ee6473811cd984f300d08036a01cd00731019e0242a0c88c07290dc983647710bc322101af003b10c880071f017fc058601c78371d0c871871701c54021b00fb847130148c06ee00860470d0dc298708114f447030085847010085582300c87c32f40084c021201be806f90d27c36f391bc806f10083c347a60838468001b85820c01b44020b00ff1820a01af804620c81c06e5008180448012b806e404c88020390ac8020201070431111b8032c90151006df85b7985390098c32d411b7441fe01b6401f911b5806d5607e186d201b41828b009c9847601b31b6ca608f186c70d1e406c50db1181f300df046c38d7bc41f10db0a01f0016f806a501aec061200f1836b9007b806b18c7f581f760dd001eb010ec31ed007a836af007a4343891384057e01ab181e70daa401e60123404270da9181e481a7c369e10db8024401a7601e201a6031e10ccd4337a01a5834680cdc83695019f98693614f981dc0079402fc613c001db01a39b68c00d2d86890d46006880076403910da1a35f201a1001d70116401d4719fc067c0189814db019d805af0082582d00d9d0067270745b66b6d9a401d00cf40466700e94066311985b61711975c65a6cf00023360e8836568172c422f00eb00651018383281010cc01c90192801c701915b6426d54dc35b0071401c40070dc1c1018c5b62e0559da363006fc01be0187985b00089c324c01864257400a4803510d85801bb01840060f0c6e8339660bc4360d0182806090141006070181005890d0d002806180001b6617ee45fa917dd85b1009358226006cc41b21179403a60c6c4027a0178402b40178005de8176c032d0c83405d70175805d5006b585ce61731c1ac60b8205c900fc8059c0171c01a91170035bd616e804b5016c8044f6069c05b40069801d80c6c002c68069003ed116b401a3016a1c1a20169db52901685b5a07167d81a00d66c019f109bc459601654019d0d63db58d00b60358c00e6d819b60be9819a0162002d700664026b0103402c411614034a0c65802ef0d600019500678057f014da0194015ec02c10c9b40577006484576715d6319100c9205738d5c9c4bb015c6356e0d5b001fc60bf832f7012c402aa00f94418b1158c35610ce0c32b601581c1890156c01880156803eb0061c355760c4e020500bcc45560060c02e70d4e80190006b8354a6151c027461508054110600453b00b3c017f60cc4053800fc0017e014ca353101314052f0cab0352b00b5402620c8444527006bc018f01489817a01475851c60a80351a0145c029d0ca7001760c5d001730142984f40073d81f5606e404ff00d4802910d3f20170013d804f5005bc03db013c834f10c5b834ed013b004e3013a804e701390036b00d05816b8136184d5007d801ce0cccc04b200804021d01305b4be00aed84b900f698167112cc03041059982e6012c042f50059404aa0d2a404a10129c32650d28803e60caa4349b41268021e60800049760584049260580049160960348f01230025500950015d0c5e4015b00568047c611a5833a60d540477111d401f2011c834710055e046b00eac01560119c04660d19001550d182045e00f59845b0054c04570115434540c758323561141837360768044c8103c336f0077c34490053d8445511124441010f833560cce4014c00528042e0051c042901098040e0c97d827701081841d006ac021961060414301048441060509840c0102c02a81050404040d008432c00ffc03fd00fec03846061803f800fd802c50064c33f190fbc027800978013c00f8c03c260b658198604e433e110f7983c1609f002956078203d10092403cd0cf2c013580f1003bd004d003bf00ef033ba0c4cc33b50cecc039c00ebe01310cea403a70c7d2022e0c4bc01dd60e740399008c8039200c54338d008d8312c00e2dc1298049c03806cdf43296609ec3125004900123004880369004ec036700478036200d8403607052c035f00468035a00d6401180c45c334f00d303294005b401150ccfd81211044c033810cdc433400c5002a600af8332860c95821a006a9831f10438031800c58010d60c48030f00c34010c60c1c330510bb003010c42802fb60be402f6007ed810860bc002ed00ba402040cb9042e100afc02a50041401040040c32d31040402cd00b2c02c80c82000ff003f802c2003f180fb00ae042b560ac40164003e580f860a8c02520057c00f600a6c30f500a680299003c800f10ca3c028c00a2031b8003bc327f803a800e80039c0271109b9826a005f400e500390025c0096801780038802530c38402510094000de6c37432468090c023f0c4c8023a0036c00da0c360022c604ac40d10089401c20089000d60033802220032c00ca0032402170085182100042c00c70031980c3007fc01c80030001fa0c2f800bd002f001ef807b001e80c55001e30c2e801de002e400b600754014e102c001d38030401d2002ac01cd0073001cb0072801b5102a400a80071800b40029800a50070000d0006f431bc0c28c01b70c28001b400270009b002698099006a001a56068581400067000970065d80966024d818e00634018c0c244018a00240018500610008e00609818100234017c605ed80890c5dc0175003d180df005c801710c21c016c0c2180084902880081005a800d4105a40168001f8016300588007a0c578015c0038180f300565b1580c1d801520054430c400540008f005240073003a4408c001bc014d00464006d0c520006b001a801460051401440019c013f004f9806600364013d002000128004e800b5004e00137004d80062004c0012e001840094004b400bf00474005f901c84075004a8007d6016400aa001603126002b401200047c005600470011b0014c0116003b000850045000506c248004f00448011100441810f0012c01090041d804a002dc01066027801020040000d7003f400fa0034c00690022800f70c11580f0003b800a1003b6404300109b0eb0030800410c39800af60134007b0038c303d60124005c1037000b1001d000d5002c840396c154c0d2000e000cf0c0ea40cd00330008b001a000c8003140063001200065002ec00b80018000b3900c80054501dc40310014640ae002b030300029c007050174c0a4000b8005a9027db09d00100007c00130009800254007800190002a000a400886009c008300209b07f0c1380025000900079600880021001b240716c1b800370007c001d0006c001a00178005b0015c002f0014800186c05c00140011c004600048004400045b03f000f8000f000f0003b000380036000340035000718034000cc000a6c0b5b02c0002400106c0ac0013600a000266c055b02300080001e00030300b00065b016000203007000100003000180005000000001000080
  else if k = 2 then 0x2bc40ac512bb80af302bf80aac02aa00af802bac0ad702a6c0aea82c144b0612abe0acb02ab80acf62b440a9802c380af402aedcade828f40a9e02c2c0ab802b298a3262bf40b0f027e43b12027da0a190ec400ad34e7980b0a02c1e0a9d02b7c0a3662ad80ad602a643a8d02a380a4862b200ae802bee09c00a73c49bf1299049d002afdcb0902b9409fa0eae80aed2ea8a3b00029000b016290d8aa902ad43b0302bd9897a02b800979825d80b111294839748e7bc0959027d03ad87272229e2029f40afc72b500a7f02bdc0a0a02b980acc0ea800a6b0eaa83a6a02965bb0482c08091e82c340a7c02ac83acd02c30094d026a849a00643c590b72b4a3a7212ad00a4da2be40ae9024058b08027903ae40ebfc09000e83c3995629884a8902a180a858e3c8090a36b880ae3023be59c9029d03a93023b029b902a480a918e5f03a830e4640a7e023554ab902a040abc02aac0a3f8e46c39f80e6e008b01242428f416a2838ad62a8448ac623deb8a5626f18a1c8e7780ab30eac4094f0225e4895863d98a6102b684a3702a504a65026900a5d0221c0a5f0262408e86a88d8ab06e4c5b868124920941824e609e30eb103855027ca492d8214e0a9fa212819126232508498eb858913223203846824fd4ace62114098e72b400a7b8e45e0afa020d639788e66039cc420a60a6302b9d89d4126ed28288abd58823824c248228267dc81a0e4b08a1f91fd407fb027f00a270e1d189b3821c61a5a6226e089e01f640a2b9212c08b5029b637d30269e0aef0e23007ef024ac393592196886761f2e07c5ae3100a960df0db8a652251c7ba02adc07ae028218a07628198a05028100a0301e3a078501e0c0800023303776028a007720eb543af20e9e439f70ebc2077102b0039f30e94247e501d800ac2023f1b9e10e71038a061d2a07c98253808384abb0074862a683a530eaf409ed0df31c7d70e9b00864623c238b281d0189ae0251a373b1218e4923828d449b68dcd8286e82b640adc11cd139c1168e488a9363490a8b02afa19c34dcb84757627b039c72e45009cd16b741adb11ca6b90e129b98a34265593a87029e009b56e74e39b76dc8d1a25820d0094001c7947dc02764082a4228587d882a9847172df758a1a81c56074302980071362494c99e12a942a2e72684484401c4988d601c41870f028e8370d01c300a9562574071f01efc076701fd206fd02905c81e62521388001b780a5c01b9406dd11b68080902598095781e44078b0204c081201d70097d0ea1036b302b240ac7828ee39770eb1806b28eb0e39730dabc082e022a997e801d9606a80220406a701db0076b0249c09268261008d701a6c083902488369601f12069502104099401a90078001ab00ac1025603983826e8b8ce81a0a383d01da008fe8df800a69027a00aa7022ae0674019d8885102630b8a2827623670019ca893c8dc763a55826c40a44319ae07b57250e366901c6e0a548230226670d9c60a159227dc6a3021bdba586e8c246611213e4a4f828b10a160d96a48606209889680259e09a25295a09d58258836510e0ae391d82ab6091f819393a7a0e3503a82019368a3e81c8948ff8e7080a474292d8645823e1daa4166f44906219f01aa372a3d5a7605cc448af32435063981d3438fa6d8da0a9c62a5c39158e546372d627b9b6352240db7566e441da70ae99986318e9d4562f02a4007522e7723a8c95c9da64276a2018e7118b826410e96d98eb11c9857307621008770221808d992174361501ec4061401b64070b0236838e191e8409650266c0a803246835ff0272886a901d8a374b8e55605fb627f837518e2c40a4a2291835f70e1b628b39284007c7019b407d4124e215ef61ce008bd62139c83071f3c07550222007ee017800a1d0175838c59276e08ca029dc4907517524a73629c5894c825c1a9cb5574e45d502834ca6f61d2445d18251e09ac627ad89347288405cc01d1c2a228209285c9821998a689224dca678a831c89671f9005c6021c985c40170c05c20286005c001db805bf022e00a5e0238805e10239005b8016dc096c0262c0878016c8082001ae037b811b5805ad121fc08e3016a407e10289987bb722418a248969d09326e74608c68567c080f11b84083a0295c4a13622618a14a277589d6916304861624a585858217838e00d7f8374c8d5fc082d0d84807b0120304a5101c660a4e815ba0949019b8392e922f1c7b761f683a1e029302a498d58eb7410e9160a4202674075b0157c095e015780560620700953015700774021a409630279c95761155c4a3c8e6c805564d800070a022edc67b625c408590dad809208e6b48a38828ce154a624a105490226a8a31828be0542621f406ec72635853b020f8081b628b4354401638354661ddc059481ea80980025fc053101c1c086b1203836990215846e491e98098501b29c80701879c79401e88051c71fcc051a027fc05170de3437050156c0a290141187e71195a35fa61da60a2a026420802013e8076601c040a17022dc04f6817d1b7eb0d3b00779825bc07f9116f009f10224804e361eb408750254007df61b5409a8626bc04d80e1303a20026ae09df0d965b4d4623044a1b0133c065d01df408ba013e004c502781ca128163c89e98130608c3013000a11ae5820a0e6de91c4e7012e58992014f58597612d5c8737282c04b3021ec484d61ed9893d712ee05d0012f588de0215c46e30282407e2012a405b91205006f101a9404a10202806df91f09c4970201008d801428479f61488049511e49869371475849311478449201480468c12014049171e718982016ad848f0280a07fe0d224398101230051901e10350d8120a3a0101e203a000141407648256c05bd01b7007d001d660609011c407e981d400816027f4046b020ec0467627ec39f501198076f0e22805f6025a8096901b1c37f682548099101fc4096e81e0606a20234235b4027c00457016b005100e5f8084301130077c81d6039c5623e5b8b90112004fc823c538cb8dde004478d85809040e16e38cf8e7aa08a412795889c0510406f98110039a5010fc38470e76984d06d9403663010e409d71135804386e2f8043602748166562738b6446d90db90812395d6406271848fd610b8064a818c9b9bead8a838ee66398562c6d8c009b42a458c4818d0940993026c0c9428d738893a8108008548107c09a94d07839a68106c09a36267186fa6266989990105c09970265808db020c406c101060081001b0007fd01050447b6104847f001041840c81178098f0102c04fb01c4587458152005450d06a056201071859281bc987a90165405d70167004b70207dc5729164c05a10100805130cfdc09880202e47af0126e486a015ce07a592628098711df803e30261808dc017b445546e1e807de00f7803dd0148443dc60ff444e60139403db61a2403d702021c61d00f58076a0d1cc04778daac06a111290370901c180580011b6046f8cf2603cb00f1e063a821f033c4020b003c100efd897b025d633bc0dac039720135d843d6256806c401a3808d1025b4096b00ecc07a802570093301d8c06c310f41c619011a4068381568096400ea4080d00fe003a40e584095f00e7c079b711f185f901424039c61aa8039701e54460300e5806cc016f805e581a183618613d0069d82552338b0d4e18416019f9867d62430282f61549b67960f85b3860252904c30252c03820251289368251403800214038c200dfdb93e80df8393b00dec09370d7c0373560df1873d00de1b92f117cc05f56cddd87d10134d8375024aa47d66d36983b921fe2338e00dc0443c6cdb589210dcf8344302470b918a0da5442901cae0649617998367097a0491181ccdb7326e3b5d8e90dcbd863b610a833620d0b0363f61ae6090580d8004450e40a08fb40d7d8449a1ca9b8f58dc9008f3023a8136111c95b35d01ca0335b00d98362560d680627610c836216cd6416236d13c035802019c6c90114c0357013f8469f01a15850011d3808df02374034f02160034e811c204268cd30036c0cf1a034b01182077b00d1804ea011e9834401258468b011f80343620c808d302170333f11111b8cd61fdd869100cf008c70ddb4065f6dfb1b66000cec04330199838bf60ce406d810e1dc33808e25c5e96191843370992186878143a33330ccc80885022d804c60ce14052c80cc4057700cb434ca00cb006ef022d038a7022ba48a890ca038a381ecc03270dc7103260227405b000c8c0899812bc05c76224405a80223c088e02234031e0222c088901a20077f01f98031d00c7c47ab1220c088200c6c031871d840316021f803150172c031400c48387911d78079060c3c0876017140870212fc34bc00c89856d60c9006e901681886c00fc5057b01bb8045161628054000c1407bd612c186f00205606ea01bce053700c01b7ca42060340e0e18842fb1166804750d621854c00bfc085f8123833cd8cbbc02ee01afc085a01274354f80bb0059d00b9c04a300b9805db020dc45710114006e081bae457500c3002db0e14a05a3612c8032a00b6805696136d82d30d37584090cb498848adbd4053a020fd88420210002cd020f007fc01a7004220cb443836120ccb38a61b5db2c2119e9b2eb00b04357d80bca02c00161c02bd6209d882501be002ed0205d86f70e06402bb6e085839e6166404b800ae007be60add881d0158402b501a01859100af002d000b3002b400c1e081100ab984a700cc002ac0d776032500cda02ab00b8243c260b7a02d400b7642e381e7806d211e5842a301e60479a6200dc29f8e00407890121037ff0d21c04f580a7a06e70d20c348801d74348b01792378780e6c029801e80469000e84029700d04378201fe9829560d4c036e8185c439d01868435201d4e06fb01fc8028f01f38028e81fb6051581a10028c0132c043500a4c039100a2c03b501fa802850181c03da00a0c07c101b3c06ce00f4407e360f80028200d558280613798566609fc356861961827e61f6c36ae61ce8040f6df55865c609f5b36a01cfdb7d2009ed83f5009e834f20176403fa0c9e402a90d77c37cd009dc0675009d837c881f1805a60cfd807b26169407b4809d037c0614fc06ed009c407bc709c1c7b9015b0026e0165985c8009d402d800c68026d0101007ac0099c052f0109002650db0835790107407a7010a002640caf8357e0c98806e290b2d82c71097807a301810479d10970079911e5c07937095e378f0161032f00de28050f0095a078c0d44405160094c02998146035120de1a37218c942029a0d808024f01a49870361819824e60f3846c58d16805890cf4806c600cd2377a0184206bd8c91806be80914077500910069e0090c377361dc0028600e8c324a00ea032420182a023d81bf8028d008f183af811d803ae808e6075f00edc043e0c8e8361c008d4059b615d00620008d0023181d6803510c8c03633a1d50074f8c8b016370d7f1b64f008a5b74601d1037420d15436ad6194db22800dc8373c01ce5b22601cdc04f100895b5f101890342f60890043161cb0035e618f03222018f8364b0128002200d83e372001298021f01564321c61c68071801c5834a201bd1871401bda021a6dc20070e019fc021701c10421601c08421501c0184d56d634321401bfe06fc00abd85650c86c02fe0cbe9c213612a8020e11ba002b67083403010c82c46d010c25c3ef0132432070da6006e6012f804cd0081803e51080e459e20f9c03fb00986020200b10426000fa0420000fa843f0007fd83f3107f806db009cd86786d38801f801b5006d301b4586cd613a401f7608c806cb01b2001f500eb44249011d004e401a81c3ac811e045838c7c406bb00e4a06bc807bc06ba8183201ee81adc01ed8149d86b5007b036b4608e001ea0dac4334700dd00657407cc0456007ac04ed0079806a600d28334d80794045b8116603d410f3e02410c788069a01188337d6c92231e10da5c34640cde405080077586940150584ff01a3d850c0077001de0c930068d01a2801da60a2831d980f2a04ef00a4401d80d95401d500d5246810d55585ea7074c35ec719dc05de00748030a619cc01d10d9bc066c6d9a833a76d99186680074183a201989b65e60738365b00ee801cd610e832928195041cc0d40606526183431ca0d344064c30725b647058a033636c71833656d8f4362d118e00634610b5862b0070036290189806220987c061b006f404e060e324502013f4044b0c6ec06130184603b181838060b00ec831ba0c8d833bb0182001b8018140601606dc05060c70535fd106da01c3817e005f2006d185ee017ac15e7054aa01b1011ca35e30d78805dc014b801b08081005da0d76001ae015ac01ad6174835cf0d734052b0168805ca0169181ab6c6a845ba1170405bb006a005b6012b001a7116d5c1a6016cc05b1016bc01a5016b8320a1068c45aa009a1c2c6815c001ac60e0d83fc7069005328067c4598009b0026f6067983ff0d641b5860101c32121066c458b11019c2e100864419a0067032d600aa042df0153a01960d2343582016040547015f0055100656019700874057a015e001930c7f4052380a9402f9014a242f30149a05249063c056f0d5a8018e0d2b4019100bd4018d6149405670d59185580d4d402b310624055d014d0049a60ae9818860628049910c36018560fb042238154c45500d534018201278354b614d805436cb298180014f8053c61005c539014cc02cf105fd818100660040a614c1817d014b43529005f004c70cbd04192105ec02e200a85851f005e802a4605e5851b8d45201778094432540d1fc34858142c0507005c98503606f004f000dc60390005c004f9013de045d013cc04ee00e50316f0c5c401df0d19404eb005b404e801384016c0137d84dc0d36584d26c5a834ce6133034c8005a584c40130834ae012e833e26059c44b6012d1c303612c404ab00c100166605a0320860c39c4a80059004a50d27c31630d27003ee80fac016201260025901250016160968325d0058184908d22a015e80a6c348600948329c0d202047d011e5815900e6001f29118c03d300e9a3157811b8046c011a804680d18403ab0c558315800758045f81171815401150345880ef8015200d20345201138015160f60044d8112831500c79c3221a511821d48053e04426d0ec014d010dc04346d0c002c3810ac022da909c34230051582e801085840801065b2f81050c04150104c041101034040560bf441426051001866100c44000050183fe10c44413f009a583f90cfd0013e00cb803f290fb4013d60fa403e660f9002e4004e801a06072d814a60f7c03d9604ddb3d50078e03b80092e43cc004d603c800f1603c380f0033b600ef43134004d8322e0ced003b0004c801f480ea803a50c4c032870ce6433a060e68012e0ce55839380e3c312d008f8038d008ae03880ce1003810cde9812600dd8337360dbc31fa60dac33686c70801476cd9031b2005ae433d8072003402cd703129906cdb35600a50035000d2431160cd14034200cfa018c68ce981be6c714033500cbe011000cac032960c2d83216cc80410e00c70031910c5c031300c20031010435810f607ed830610c09810b60bd832fc10bdc010960ac002e900bc432ea8041c02e50ca9c42d70041802dc00b6432d5606d5911a6cb2002ce00b2581006083d82c560538411e6cafc02b100ae402b2603e802ad00aa802a600a8802a0603dc029d805d8015c0c5d0317300a59828800a4002890c3c0028400a0401c4909f03278609a83272109ad80e66099802630c97c025b6096180e360956015d0c5d4315b00568324d008fc02478090030dc008ec00db008dc0233608bc322a8061042270045580d9007e5814900356c1c76c472d21e6084002180084580c80083182090081402016039580c4007f000bf6c3f401f66c7a031f0807a400bb0079000ba0078030b90076c31d7002d800d70046d21bf904a000c76073c00da6c36000b5003bc00b700465b1149060db11d0051ad12a2462db1206c34400a3006e4314c6047e40de6c2ba4111006bc01a1606a401a260260019d6025db1996025801940064000c06c3e400946040800906c61d80c60023c01380024c008d005f80104002680178003d830f30022000f5002ac0087005b80122002c800a20020e40eb002f580860030c007e6c595813c60328015f6038800df0c1e400e10c44db07600554015300495b14b00490012b001d18148b01c8007100231b1180021400a70c1b100cd002e00070883900067005040127603fc0082004ec00e800199b08a00415b1396c19000ea601880133004c4012f003300121004b00123001800075003b8005e90174005b6c44a406a001f400f20018400a16c16800cf0c15400540c2900117003b400a96c14400950014000526c170404c003e0004b00430010a6c420009f0040d80fc00129b07b00405b0fe0012000fb00349b04700304007a603d000f1003a400d00010c00ec9031400689010800446039db0ac000fc00910022580e0000f000599037400b300359803a0035000d30032e1039000ec004e003388037002b400360020640c900309b035002f80034002f000aa002d00032002c640b00027040af6c2a00077900c400336c10000a600294302f00275b0a000278002d001b4002c0026c009900249b02b00238008b000f9b045601fd808400200002600158007c00119b03d601e0006e001cc006f00080006b001a400650018c00576c17c005800064005300060004f0013400490007c0015000a0001100104001700040002300050000e000e0002a00079801b00034001d000280030000b800250005980290008800090002c002700090000700084001c00018001200068001300014000f0003000080001030030c0080000600058
  else if k = 3 then 0x2c300b0992a700ae802b81cb0722b2a0afa02bf18b0b82c19cb0e42c29caeb62c0c0ae502c120a8702a163b1282b21c91e02c218b1002c444ab4028f409ed0ea6189dc82ab60adf028640aa80256409f4824058ab1429b43abb12bf98afb82be60a24825000b028291839be56a40064566c35ca9e82bba09cd0ea3d1a8c8673a1a8b018c59af882aba0a4d429643a6a0e6f64a9101c4809b9629040af4822780ad602bfc0acd82ab1ca52027bc0ad7825d00a3b81acc0772029e438f586922292b0274e0a9b12ac18a586e7840a7c026c40a210ec3e0aed2e7958948227e9bacb82abc0ac982ba98a5a01d203afd82bd908482a8d20a750ea500a678e4383aa402bce0aba62a800ade02ba60b0562bdc08c80ebc60636a26f1b84562a2039090eb444a3772b741ada2a3c8072966b8e5ad28eb3d3a7612a8438ad62c004a6346b18075881c8c1a0a0e465c93102adc39b60e88d8a6f923f9baf28eafe1a112ea943a8912c060a8a8e43c1a7b8252d194c817523ab20e4864ad30e63137ca3251a08a9029e2389101cd19a86623b015c6023a18874026258a266297588298aa043ad50eb91b9d1864fa1864127684a9a02b0e0a1f8e4aa385111c72cad4224400abe8611ec9a95644619a872ae4393d0a74ab98e12b3809950267188a565938bac50245d8ac70216409a4827318a92621c598266e93239a36a3c1b92e4e31c18a712b40094a66841c8a28a8a4083902bc006860221d89c482bd60a7e6e75a0abd8e94039478df20496092aaa3a150e275bac0822e807f102b32074606268c8b46a4822a2d569c0aa6e0279da8aa6e985c47102aac098802818479f62821c8076280dca0411ea20858028a8080d01780369a027da0a280ea7dbaef027e6376f02b060466027e0380e0196a58df01adc097b01cb98a530e46db93b31f1c489992a8c45d2068720aec62ae039e40285839e30e869b8b30d946293932b9e089f029544380961401943064da3696864a2aae60e9583a4596724090a02b722ae216981894e6e5590aa202b8587576e70c48fc4e9e9b9c5218d28a8e0270408ef02b6caad90a2b9984a6e4193a7302b6138d54eada0a80726d509ec0d931ca7d8e319392f0d9be585252698c898726edbaa76692ac5cc4e84a4a6c9296c18706a8d58a2e023d01a407267d871002679c95d023598980020b4099300f2c0a420211009530102c04f901f3a07f002a544560129acb5aa0155c0a5f61704031f72614087b12498098481abc05ac01afc0415025b408da025d83a8402aa60ac48e5e436b002b0803bc825e2085e0157c09970228c978001ab209f102370061301a8c06a40255e09680259e06fb01dd407830269619df8a84d4952020f0099d01db0076501fa009fb0dfac09660243506818e33639710259409b38d8b9a58f5242d8563929c64a2c729dd88b292acd3929059ba29380e88137db069a209dd52af2373686910aa570d3622719128be4740526b809d789f6a5441964b4c76b02494ba990d7de1a300e6c0b949923124ab582512ba510a4c8d9830249e09d4819ae196105d0e49628a6b118352e5e80a3c4247489512d92dc9b4220cd391c620c9ba97a0d7c87dd527218a4b8aa983a620a740375221cc5c8956299009a00e2f01a96723c536378d8e23915223e83a9d22409390022896063362718172b423fc072c4e6a9b674926e0ba6696a4c27246270008d22e8d9ba8d018a9c67c629c8272f622ec44320e8e1864011f81c366666180878022480764017fc397e025b006a602080099602a0c0781120f804fb026500a82a10a5957f0e6e8b6b98d85805fd0ce2c0955822d8022c9228247418a9fc09af0a8c4b9d58a3de47d89198806c51276615f16db0e4588723b408e60223039fe0df4007ba0112037c41287419238e4d149eb51f164a0f8e41d8a74228fdb8ac7174409e886839a71a925c098ab62835b749921811715119a64a4f0278a37456686c3863929a5ca1e127a9c9d88a83049cb6e994089411710089312389887201ee40a0901f3c0885016e0076e01df40a5c61f90088801b680688016e446d900c3c087a0187807b101d7c08e4116a406ca01b58087f0238c07de0297806dd622180a326a09d99a27211a58235603c47b01167c0777021b855d611d2a48245295046718942806f272155a44c8e5dc08d3017f0085d01d3209980280a06e101b784a2b0632a45ce5293a49db11c74271e9590814b07226c44c1923e1b71792926da4771ed55a4362669879101d6c055c02074041862578082e0236009ff020580a0000ca0c80c115d84a3eacda689b22e468b55d01c9995ed71c340a3a0260408a1115ba4a3901c4e0a33661bd96f50e53cc84f25756468c62378058b620fc4831021040679019da45350dc5035436dfcc06f00205405800085c097f01c240857127dc080102628059c81bae07b8016c9ca05016b5849470a8dc7a261a70083b01a64078d0d45c070701a4c096301419b8d991f5207510dde037fb013e0055a01bf8099081efc07660282c07790d7b98a278179433920e56c08e1116d806150223c04df60c7006d5023a985e961f8588c93198419378a88a19f28619a48c591cf004ce6d1de393585345b69f917000a180e85c04c70e69e282b92851c5c9927a649ab1168d881a9219c483851e5dc3166139d86fc01c0806d0016d5898701de8077f022100596715a40868752b435ca0d2e9b881021a8480b01b9401a801f8805bc0165207aa02804049c0d5c846f39124807c27147dc81c0156c4a070124c479361488058c61e48051d0125c051e1200d841010971c80561e79897201d84082c01a9407ff00bc0075e01e1003f801230029d01098061201e2837f501a4006ab825ba06db01fb8088b00f20077c01b7003ca0da0c380200ea409fd0200004e0627f00770027d439f30220c0665024cc095c013b437508e35c028f01fd0095a01b1004ea11d3a398b00f1009f00123c048901aa0098201ae831ef825f609ee210ba88cc022e437698e728844601a7637f78daa4336082382033f9230e48a6b679807d31627029e069f5809de91d10091386504c73a0dcfc07f891d08093c85ab8043a61a86037b6249255f06273da8eb61ccc084e698a007320271cb449a23f589c2618fdb9bf6a3cdb72802541a42d61c9c39b771802a255015e8083d021b61897866b44822924e848b112060394d91c6037cb91c5835a74a684081e0266c081302664071f01aec070c00b34041401be846c101c2c081001ff4468d6207c09920181184c48e64407010263c095f0263407cc9609436f80d01c36f70d065b571122f5c81401bc40532815ce059800bec03f1414bc07a501668048401768331e01bb846e49202a086c01ebe0592820d845ba722dc088e02024087d020bc03886e1d8087561b38059b61f0186d361ef006c901b3c03d560ebe06d1621f806d400f6003b500f3d866311f9c465d915f637041236c070e01fb437ea01dec3706011c038d08115c387c01e2c060e0140d897c0dac40975825cc084201cf834376e5bc07f901828063a0df94034f025ac0785025a809690181c47d18092cc738913cc07538e1a4046b02590051a0144c35f301f5e476801c0d886201a2d873761a49839561182054161c01878200e60045b0222402468e56204fd711a004fc8d7ed895481555c8110206c067e02421a6d800ce1b67d01549b4af022c2456f024b2469701f66384c0630259458650a13786e308093f959b0085490cf1873b8997db6660cdd83656099a8093094745876d60de5b619908a434d3019ca24396d949b35422304128800a50027e0d0f1892285341865b6247eb55662461c9163245105c7709fc05e67559c09126a39c16440243046240d90c37250c889b42a018f5b62c01d8a34450241609048240d064a623ed08f92d8ed88f66a3b9c630620c1935b10d79b62d718bd81c06e3a5b2246189584300239421c60d88593646ca0c044f021e403de00f7c028100dc608be90d48436e92344375c00ecc08dd01e3803b70217c32570172c027c60ed003450db1c075980d2036cc00a61847a02085850500e80029662350885a0d111885c0e33c08ce6232c843661a4587dc15cd585f60cce433816d0d007ec617d434330e2fdb67b70f8423877154db7b660b4c264611371b46e0d45406e60178c08b801d5035d90c68405df8ccac33010178834f200cb83307022d44420922bc07c3822a018a400c8c37b3020a8c5cf01be493c001734384b906b584de7225987bb0224184b301eb8088d01784088a016fc03e300c6c07ac016a187e6116f807ab0220807bd6220006d262019c4ff007b034b101278080861e3c05b461e400877021cdc54a25f1835a60cc2805a560c8436df91924086b0126e44aa01b8006cb614f802710150003fd72135c7a90165604a7015d6421c614dd88653106c053901e8007be60ae003150e185c5646c841875a0d440078601c8005820105c085b0d5e4357e8cb9434040160406c20cba033ff0e15845a1810f836e30167a46e9809d9b30c0214e44bc00c4c0677009a807df00cdc34db6191da2bd6d025b84991514040d01c200843014ec084001e84079b720e805906cac58837120d105387074c36d7617ac126500bac349d0109e02630cb483587020a205620d52432e100aed854800b4038190de544694612d80402012e0041271019c70a00850056100e29c42100b2038176d00c02ad015ee081200ac18577009e803300d31803c260fe6027800b7044be00a9602de00b7c42d481e6404b911470079671e8c479c02010433401dd006980146437fe0ca70051b01214351801218029a01e30029b0d3d4317700d10039b01ff0047c011f4034201ad1b50900d0407fa60dbc068571404037d6ca48450001fda36950117807f201fbc046201fa4329f0c90c368401776033a00e34345f80a10368e01a1e32870da24035800f6805b36187404e60103c028061148035601f8d87736168003670559985e770db5b6580d99e16506135d85746c9edb44200dac07d56d359836a6df49b2ac00fd4352c0132c033500aa806ff8d32802a901f3432db0d9d587c9915b404c000fbc0274012fc02d88ded037c101ba0030501bb4031860c2585bd00694056c01eddc32900b6407b26cc1802660175c07ad009a405db00b0404240d53c04a400b2d82620cbc402bf0de9c34a3016b807a61151c025e0080e47a401508449101e75c79a71e6007941160c06b601d74048e01e20325401200348d011fc32510d458378701e2402530d83c015e0dc84048b0c77586020180c03970142c01db00eba073d847a005b10092403ac21438077e0161434ec8daf404f60d3bc0776011b0028c01a78035561dc4345d8073d81f481194023b0ddaa346a81d9c04f7808f9b763104d833d0107aa076000d1c04e4011d801f80187003d70115404e8007d8034a00f1e3458804cc375601d5435fa61d3e074d81d2c83756193d874705965844000f4432260d364037301ab5b43f0cdc80739619a181b4613c405f40dcc1835a610bd862601cb4072a00d89b63c0d0ad87220065834a00124002e701540319400c0035590dc6e458e0107c049a00869841e00bfa06f60dc45c70f014c4067f01c14053401bb1841301258445000ad4358d009dc36fd01005c54b00bd806f46d029c20c61bbc041101628053c7083c06ea0c68c04b5609a1852b006c434c90db9c032d00fec052d0c6bc02c710f9446e22097d83250080042c50098643e600b1043e810fb0416260fc00499109b005c300ff8067a6c8d404e201394045100f7401f50187c023361b3403dc008c806c8608fc06c660f4c04d56c7c843d20116444820113606c001af836098daf036100c79a060c81ae033c500fd9834c01ad40295606e431bb0dac803b10089c338c9115003bb0079036aa00f0e06a7004d636110079c06a291a810158111d201700c904069b00a1835890ce4c316e0d98031266cdf0324f01420047b00e7c03a700769860500935846401a3c039e00930068a6055e328a011b4323d00ea801550c5c406550d3f8468201a01c2c2157a9867801720010f61778032400e9036736d9c2166d6cdfd84756c73985f860e6406646cdf983a20d978365c6053433ba010f40657506f046540186246536c5a9860d01350364d0053c964811905b35900d8d8622758f80629018e40635618c83361618ac035c6189c06230d880016c0186c04e36186a41cc0d85c42390d12c06140115a034e016c001b80c7c002370d82c334d808d806080d81981726180583bf0070c45fe10705a223317e582256d7c805ef0d7b015e80481c352a8d79003f70cccc31ae0d33032058177033320081035d80ce18056b0174e05d00cc9c3527006ad83260ce0c05a46cf9045c57170804a9016ec05b70067c44ac0165dc31901485c39d009b805af00af801651059c05ab60c0d820101309838401689830e60674059d00c5c05990043804b460681859301644314461070018000848053d10abd84a200b38417e6161802a60041802e080880354e81610042500bbc02f90064c04a50c87a02a8115f032ee0087435780c431852500b8c041d0063e052810b8802f38149045700c5a0356a012f432e9005ec02f50149a05680d59401816d518314300acc455e0083842ed60bf00141615603498104f5030d00fb801b63155025510058c054d01284054c6062835446066dc2ca114fc02fa60add853a005f40218106640536614cc02b6606600530614b80169614a4040c00640418d606484523805e9852060a8582a2005e0047200a6435140d44835110d43c050d0143001b70141c05046140801d50cee641e200e4004fa00ea2328e013d0016d0c91c01e00d3c004ee0ca3601df013ac34e9006f404e10119d84dd0d36831ca6134984cf0d334017c0132004c50d30db18e0d2ee020b70f8804b700ff18270712c80164006a40209612b804ab009bdc208612a004a600608049f00c4833e9907fd83eb60fc8016161255825960948325b0057d83cd00940348a0d22004870c96834830d204347e004b9b47960e7184789078c04736076403a60d1be33910091404690c55032900075c346301184324400758345c6d16833bd0c45803be00d2c0453004ddb44e00f6d83b28c2ec044a007ac31d41111c41c910884d4430c735843b0d0e034356d0c4033e510b0022b550a031070108c02ec0d089819c0d068818900be0441600b30021601038314060ae44187010218405608544186610000310003998311709b583fa0c44003f400cc433f39061583ed00fa803e760c10009860b9181a4606d5c11a6cf80015160f6583d660f52023a0cf38423100f3203c98cf1a01ee00f0431320cd40022f0cee003b6007b4022e0cec033ad10eac30f000e94028b00e8c03a160565839a00e5803948c370038f0c908338e0cda1238904e14038260779b37a60ddd837460dc0118c6cdb0022a1072c014a60d9401b3004a642c3507e9833d64d7431b2005ac935700d4c03510c548034900d18334300d00418410ced81c4006f9b3360c4f8032f80cb0332a607498322607f8032010c74031a1069c43140042d8272007f1830b00c2001a6107ed830260bfc32fd003e982f700ad002f400bc8314560baa02e600b54419700b5c02dd80b6832d660539911e6cb4402cf0032002c90084d82c62070801476cb0002bc60ae9c10900ac982ae00aac02a700a9000f760a81829e0c5cc315c603d8317600a5d829300a4401300ca2402850ca0801bf909f40279609d43273704fc026b0099c026400981825d0038d825800958315a0c5d580e200574024e009280248004b402400c8f03122008e00234608c0022d1072042280c4b180d66062d812860472c1f96c4aad21f6086d821900400021160835820a60818020260405b0be007f580c16c481b1f76c7cc31f10054001e900794314c6078401310077031d8004bc00d00047e41c59047401046074001536c495b0a96c49000b4003f5b0d59071db1020046d21142460db1380018800d1006e800b600522c0f16c29db0a46c6c001ac006a8013a00689819e604f1b19a60429b1950064400ff6c415b08e6052581086c62001276024401190019c0093005fc00c00039db179005d000880c3cc00f40c1d9b0ab6c5bc30d8002bc00576c34c00cd4845d806e0012c00c36c5980090603ec01600056c30790c37c30e00021c01136c55800ef0036c0074003680085004ad8146b41a440ee00195b0bc0052c0112601b631116c208006b9023400e40050800f90031c00b10019000990022db13b00318008a004e5b0a3003a981340045400ba003140060002e400a10048c007f6016db0950026e40ec0033d40780012580dd6c275b1216c14db0ae242724056003ac9118000cc00b70016400cc000e1b0ed6c2c240a6901f800f80043400e56025c00b80012000c9001f1b10360258007b003f800fc000d400d26c310007a0c3d400f26c0ec00d90013640719017a40a0000c000e9603a0002b602b180940022430e100350403a9037800440035c0081000d840b2000dc304f002cc00cb90139b0ce8c0f000ad0014640ca0011c00c26c2fc0084902f40052002d400639027e404c901760083240bdb0730010400aa6c2a1b05c8010030a500288007790081b09e001c0305f90156409a000fc00926c23c008c00119b03d60218002c90064008000169b07d600f9b045601c84075001a2402d001bdb06c6c1a800660010e4061000d240260016000540c0a80050000ca404a0009c000f000a1b02500108002e0004800236c0280014000e5b01100059b02100020000e0007400310007c001800079b00700068000c000a400170002c00240008800050007000150006c00060004c00100003400090000db0046c00800016c001b
  else if k = 4 then 0x28f4caa842bf9cb0872c144abb62ba1ca98b2b200b0472ba84ade1247a0adf12b24cb0d72c394a768eb8a3ab4b2bfccb1252aa4497a32b954b0a52c1a05cc0ec1dc8272ea6d4af17119a0ae001dbc368602c44844126271bafa32b584aac52c41c9a32e4b9baf4328c1b8ad4a43a0848624058b0372bcd49c9928dd1b018eb4638f28e8458a9c72be4c93ea674938a24e7040aa48e1118ad2610618aee725100af832b5d4aeb52abe03bc81ac00afc91d6006b10216437cf01dc038a4a9528c745723190aa0226c009af6d969c7366a9598a1a42ba6c9e08e855b89d819869b0f52b16ca9d32c31c8c7724a49acb72ab5cae729d068a6492a2e3a77ae98a19bf86c0ac5f7b6bd8cb0bb2bf4cb097286d89d166b35472b4e28eb71062a361a8a129ce2acf4eb8e19096ea4e1a8f6243c1adc8dca5d9cf966f61a634642a5734765d43ac78192c492f6cda6a93d22914ca446e95cb970b590839f381f0c8a6f26a4239cd8ac003ad98ea1a5a0e2242c25d2b252e86f9267640a204e4aab851724de0674222aab6dd626f98add22a1447e4024a188e261711831f622400847b208c3846461b65ae642aadb74a21f6087cc665dc3abd4ea69b8ca22191486891f74886fa63e19af5b68d6b9bb8613c9abcaaa04895d6266d899d615800676a19314afb510a419730e5ec09a82e4969a883291c9a396ea9c9ae1329281a9982b5489ea72635ca713672e1af751dd409ff027d60af202249873182750966b121421935b2bb18ab321080c9a5867ca9acc2e791b9f70ebc0055a028ac9a6b2227c892126586190712afc981ab2a8e08ac821cc498601c7995b60281028076e81c379f6e8143a06096d2030f020040952008b0140b022e8380e028c43a1801fac39fc0289e3aef822323ac102bb5c96b01b6406b28d8cdb746658b84949028510822b2312aad82687d89a78294487d96e941b9472eaa8093c01f101a4f124cad6692226589d79677a06960e6ba071512a98a7dc6eb918aba2a9ca1a8c023d01adb868cec5d1b62edda740e326972c40d7e464aa242048fd627b80a928668219ce023b19ada9279ed826262f1a8ef864b0c83241ed499162d55ab8ea0a6dc086e269fe3ad4226b189da922cdba696169c99cc8292cbad3a22d62a680a5369910828da38d6626e6299a11be809a1026518ad002a55867f02b18081d02044081e1290c095e0285c0a2a0205a03a9020fc4ace1215636a5015c405c511f880a6511a2005c1013a8465d820f0096d01c104997023740ac3020b4085e02b2ac99882368097c02a0e0ac4028e83ac20d05008d80299c13af1181c48580115c05a9011dc27f811f5243b591cf4099101c0407f4019c009d609f2c27f202600099f11b0c44ed9118047718eb00060a12540a4fc81de0355d01f3807268e3f99a1e6174eaabe61d24da662e6f20a5471f4cbab5ae1321a120e7b60a1d8218c156eb24c0ca9f32ae549faa19be59ad01306c5ce31d0e4a136225c4ab84a954461912932193f26add2ab66e9f9b824322b8d74776ac90ab1a9914145b922f809c82aac0866781758166e0619e58334eabac9188d80288e67647c391a6ea09b9b20e8f837562e409ba382a6a48713329252aa596a1e07e04a6cdca0d32a8a2aa19655ac8a8b6138a76281aa43634ad0b80a9e9270a3449ae3b45903023e489c70e3ecba970e688da962a528b32826a5211c06ea46367c49c5e8a8e888882752b6a2631c66e41a93630e1c2d2241234ad42f76824034f0225006c5918dc37a80123c087f01e2c07fd02a1236cc01c38069902908083422a00133f06430c9040241408e00e7f838b90e33837698e2624a602a490ba7d329f18a6c8a9edb5d571991b95c8226c13810e3860678127b01a7a669e6374f816f007ab01a043a220e28457da9563cca4ea29e1ca102e2998a752e8b097c5aa2bdba2d2a3d8a5c9318c45a70669b889b8629b589420e12dc71a3218099e60e9a889d5820a848b131d0189a6961c988383623d85a8622580886629840a5e0220c05bb027ec07b900f8c07ac01b6c07bb1297c08e4022dc031c01df80a01027c0075f012480a0281ec4076e11e3c049701e14098101e3803370e61dca5d029700563b2448da5b229694a59a55cc457511b7c076602962493601c6dc9e921f2189609547405eb6294ec6bd025e608cf0e16834446d8e00a520e1e806e48202c49e58df25c8a76253dca2f624801a4d8a46c15e7622d21941220a2a911623a00a482e919c711729040810020f8084301b000a4000f2c07090236c06fd02590069a028fe47a591b8248d4428f189b5ae475b996027119387614c40a3b0e20408c08e4e88849263c08a340e8ca02c80e30e89b682149079d00f1003fd028b9c99901c3403386e3d5b42101bd1b5900203406e9915de470a01aec075b01c300404827e4399200ffe349b01bba477a01e8c4a0305e5c450a016c987c0013e006fb021a4078861231884201488028f011f4069f11ab047538e32c07ef01a5409fd020e40a290200008d702238085f01a5dba2881132077c02306068e8282c075e0289803df0222c02d36e89494db6191daa240e88c38c5165165a212dc66c82b05ab5b65b01fe64a1c21108096a812a40a190e800033502859c9468e14e4939224ecc9dd00b640895253621a0f22020080401e58046b00c60041200bed8a0c01eb4088d017000567719180a0ab0ca405a20d9dd86a600c06086b116f4088a01fb805bf0167245d7921dc04270d76e480a921f9831661b28097201e684a0805508069301ff1879e110418862621e584b90187807941156d882101e81c8120184808df01f94078a60954098b01ff984850145d87890ca6c075c01ffdb45e00a5986a181ce20889021ec49850091a34f600c6c07590d11a376701fec095f01fd404520256239f8027d809f48df9804340da26476382610138b0ddd8098f01bf0066381daa295b817f4061401b5809f1021e0015e81ad8084001fa407ea027bc39142e71a98cd017e9b954020c0a7550e55438b68dd2c08d38dd3436b98e7ae49e8359c8b9e366789c9e170dcc39df91ce589dc6276c427c61f5587810089c09d805f49b4d9625a605ee6e74d91260e740962274d6439ca61885b364618d539c52e40089c30d8adb9c024d71b3616e6e9b35b6d8b4464d4a6d0c5840d5f03217026c5c92282196492d226ad493480bd809aa25bd833808484189a42dc21899e02670081c01c1c070501e84053b01c7c070f026540993021040580025c4468f609c5c4f90201403f98e0e809908146807f102638098c9206432b16152c08176d590386c00b0996f301baa45578262a06ec01b4006ef11b864857912dc429d0177036da01bc60837115ec4532115ca0595012aa098960c740988022e006130155188bd04ecc04dc00a05823301e9006c860ae1c35661dcc04e80259e41f60200c07e30187c096f906f0c9839195a276510afc098201054097f00f2401ef8d3b202cd01a1c03600e38c397e021d803136ce80097d825e00976825d0383100dac36520df4606a2825b845fc8dae0396c0220008de01b1e46aa9255c096800a48c96691035b5fb6d3e80783025940963005de33766e58a477400934049410d0805f201fe8050b0249e41db61e6406b401814095a9220803c80e5640158214e5b44781d5035e001b5db9530154c33e16e54495520d6200388014e183210e53894ae02531937a0252187d781f6e16511250c11b46ce64394069979b7c750739893800ce807ec61cdc09338073db93170ce438bf0d7e006c4809edb4376e4adc16a0d34801f22249811368892642266d339892304534043b01c88991c224644917724540568121d437b605b540913a1898335a6e4348625010c18629023cc072a01ca1b63e017fa085b0e174057f01cb638ff223f088fa018f188f7a10ac3362623c64632110a9b630018f5b8ee7188d88eb023a437336189c38e7123940644008c804df6147c41516113806cb6116647e81186a06575111637600208005ab62370023781de432548cb85b7440ced8344d8e36407ed8c7c236a490931850361e700159011e5868d0235406390185a38d18e34237f622331b3a20d7c5b8c864ddc31de0d7e404640198838c200df03668019a8038901bc9c6801218444dd01659c5c711edc16098094402050d76031a801d44027801f1806ff0d4b40576806bc07cd0d33007b081cee18b2222c098ab262a5b8a5245a003840e28285a46e27a04b16c684089a809d005e66d6e9c8930224407d001ee005b9116dc0809012cc05e10170808880221c48851221006e501df40402120b007a200a8dc41d6c851b4686cbc4051c021f4087c61a9c06b7021d048718ded0326a0130807b2015bc08369159844a79164c459f921aa46cd6165c481f11628470210d9d97af1167446de8215a02bb61065b866a060583c06d244030511ef0453a6074db53602094046f01200048a0087835780d570085c0098c37a78d540080c8065035ae01294080f80c1e07aa11635b8151164a43f1706ad84ba0e151010f613cdb30b0173c36486d2c185a072134421a6d50d884a24511b60e6e1158416020b806bf020f4025c720ec04080dc60052f820d4067a7206d882f0d9f831930d27031070cba835820cbf805350e0a5b41a80670069e6d530041c0d594371601e48068a614f447bd1166445b57066407910090d837d017a9858601c5008180101442ce6205048130086006e2106b804c40c44034f46ccbc35e30cfaa04756c640416250fba42e911a318520016b585b312019860461f05c25302008051200a660784611ca07870db9c0516013d604900143c07860143436988076805066de4c012e6ce69869461504339601818070300eb044735078e45af6d40a047491fdc069b01efc07f301fc001e08dae8329c80695b3ef6caa8366c0c8ea24610ce4e376c91d6a32478df9e01f561381879800f6d81376d2c9b4e960f6586d361b44059b017a007e161f7c07de00dc984d101c7414386c735b3250136983ba61cf037d6010f5b65301d0802040131c332c0c4f833f40176806e600cc4352e0d7880383012b5b7ca00c8801d201ad5b4c300c9005708173407c2112d407be114fc458b60825c7ba007b1843e609fdb5de0172807b300c21c3e461e9a47ae006a587a990874049e0cb9831456d6c1b4a60d08c357a01c8002ec0d60405a180f45b3e990a9646d261254058c61c00479b6139d879560a68379001220025081e35b3cd81e30048b0183e05e40146433340120c051b01204075d8160c048e00d05839560e7181b761804078260e32478004756256c6d1e246a0b121a077f011b4077b0d84006bc0c75c077701171b26e6d49db62061dca316e81db43352913ba33aa0ddac415581da004eb0ca41b76491b1943d390d160761002ee04a26d3fa035500f5581bd60c51b61b61b5001e481afa33490d846375701a08069d0dd42074e81d30b36a0d0e9b7487133d81ca0d2f9844301834373f01cf834d40d970073a00e8db7356d9cc05f600d94373201cc0072f01cb8035d0dc9c072501c9037230098802e501c8431630d27c06c200b4034070dc7005440062836846d08805460164606f801c48055e01c2c06af01c1801877166004007124dc2ed6ca3185b16d33436fe005f9855801bdc06f5014cdc2fc11bc2414111bb5c53010ae586eb04999c6e80026184e46c9dc032b0121c01696d1a5b4c80d3c832d490fb246e37148c44ff6cfce02dd1063e45261126242f390bd202c59063543ed8067586dc009adc6d86ca0003d800f5804e3605b183e06138586cf61b3804676114c06c960db846178073225616cf5206188118e047f807a406c100f1c046e0ce4805e50c45a022f8d6a803b08d14032b56d269b50c60f1601320dace01b98dab83654005c6460b8d16236ab904cc06a8006e236088cd4036a310e3843b8807a041540ca10069c00372352b6c902046c0d0d4366d00dfdb29500e6003bf605c8040e60e85850761a48069101a400504611f8068b605b6323b8161430f000a2404f78da1503ce8d4064683817b0067d719ec067960b6805d00d9d40327010cc3379619c415ef60895b54700e0804f1019980665017d186600197c036c6d965865801100045a1195603ad80e3423740d940064f0135d864e006d59649150c43643019040640018fc063b018ea0636010b0062f018b0062a618a00624607dc061d6187184e6007cc04f090a22422e0cd20061500794315000fedb3510112a33b40d83001eb8cef403c380771860361809847c6072e05ff10720418c6874005f5017cc05f0017b415e90caa4332e0d45004c5005f033360d4a435df81776040c0cfe835d900b60330a61751b4bb8063805cb6cca804bd0172005a600689c5c60170c05be011c405b80039841fc114f803021147843f66cd31b4d50154433196042c05ac0059442e0115a805a50168c04ab70ff9c59e10430459a7059184a8709c8459410b44058e0107c014000ab5c4b660321858960845c4137161c03e79149642e390af832e80144403120c60833c16cbc8354d0d5fa0200915f604a10d0a03579012d043f2907fd45746cb5441855126642a6104f543850d5b4056b0130032c610b7243e5814a205696cbfc356201524317d60831855f003e8439d0cac9c53c0156402d68097dc10690fc2014e71554521f0d53c354e8d290321b6152035456c619c2b061501c20d6040184556cae842c97100dc537614d1c21360bf5841170818352c0d4aa34cb0c80a02df9097a4524805e18521003dd82a000a90029e0146205150144c32f001440350e0093805096142185050092a4500913f641d600a1c04fb008f0312d00be5b2910ce3e345f80f4204ef0090a33ab011a802340139584e260f7804de048a1b4d66134c04d0006c034ca0d32404c6006b034bf012f001fb709a5c4b870679813a70e9db27310b918306712bc04ac70691831060c5dc1950d28c34a001274019100806417b30c36415f6125800e36057182586097582560123604260122433f8005d58484012080297611ec047a00e7c0293011da44549077c323e811c232850c4c002cb0092033a50d19633708118a028b0ce52045d008fe12300115a03cc00d38328261144044f00f74023800f1a044b0c7b801c2811204184107e9c27d610fc043c010e404360d0c8012ab10b4011cb4b0004250d09032ef00af1841e0106d81986083d841700ab9c1091103db21960bddc40a01025840670ad182cf61005c1fd60ff00320109c002ab00fdc33f50cccc32a700f9a419790fae43e820829831a70f8841a700d00811d00d5d83dc00f6803d760d4c43d290f3e42360c79e33ca8cd18315200f0801f10cef803bb80ee403b78cd2c33b280ec603ae1076003a88ce9a028e0ce90034300e79839b60e5c01e100e44039000914036f8446d238a04e18033b60df9837b60de0037500dc4122b10db4011490da1b1206cd980138003f4011f90cf840d524d780102004a1b35860d50013400d34034a8cd1e03446051ad33d00cf000a46c29db27900cc833300ccb4027560c99b3236082001a060c780267604fc43156c6a9831160c38430c00c25c26d60c11830370c00018800be802f870add82f59099002ee0cbac32e70c98202e290b1202de90b6c02d7308b4b11900b48019a60b3042ca7085842c720b0d814960b0432bd0050802b660acc42af60ab032a8805e402a200a84029f00220325a0c3cc30f400a60029490558028d0ca2a028680a0d80cf509f8027a6c9d9810d009bdc26c609a182650c98581600096c02590095c00790c94830df00380324f0092c016f0c9100241008f4007f608e40235608c40148b08a802290048581170044581c56088c01126c884022060870017f00854421210838020b0081c02036040d80e76c7f800996c7e401f86c7d011ba007b401ea00798009d6c78801230077431d90015db0bc0075000cd4871c008b60744012b6c1b800dd0052c00f1006fdb1c9003ac91c40070c01c1002b891be6c1d000b4006ec003b006d800b36c6cc01b2006c401ad0059801a61068c419f001f1b19b003f801960064a00656c4ec00fb6062c00496c62401396c32401830012000be00600002b00249b17a003d40176005d0017300181b0d6605c00033002bdb1530034db16b002a9813100190008e6c59c003560309b16100384015d0056c015a0028400d00055c00b50014800de002dc00f26c4bd814f0013e00c56c42800ed00531814a0017e31470020c9084901ec00c10050c008f000fc00b16c32800ac60404013c0025000fc004200085002a5b1350035c0044003b1b0bd00364011800495b12c001c5b0ee6c10400956c4a400384849c00e96c49001226c281b11e000c000730046800860045400ba001ac005e242c001130029640a84822800910043800bf0011c00b86c26800d26c41401040031000e8003fc007d603e400f80031c003e6c3d800a2003bc00db0014c005b90331b06f0035200ea0023000e500390009700119b0e200338202f9018400da00360006d0015230826c1a210a600344009b901dc909c9016920cb00102404a0031800c3003000058901d400b9002d80056002c9206c6c0b6009f000d0909e002b640ab001a640700c0b210789028c0042000da4063901ca008090081206600258009300240008d0022400236c21c005000132408100174007e001e800286c09a4076000c4003c90134906a9006640670013a4062000e4005c801640055000300051000de404b000a400210011400080010c002400068003d0001c000f000e9b00500059b013000b8000b00048003200040000600078001b000700027000a8001500088002500034001f00074001800024001700050001100038000a00005b0006c00a40040000c0
  else if k = 5 then 0x2b580adf92c19cad702ab40acd02b2c0aa002a700af302bec0ac9a2ba4caee62bd90aa802a600a7212a244aae02aa40ac852c418b0a02a780a3d02ba20aec02b948a3862c1e8afa82bc00b0402b020ac10eaec4abdae94c0ade82bf48afc42b160a6062a7d0af10282809d0129904a4c0ebd0cb0b82a6e09cf167000aa202a380a8d1299e3af982b2a09b1826d80acc0e6fe19a012679ca9462a540b0e026313aff82abc0ae0525e8cac60eb0e3ab402b08097b8e5e209f8827ee394e626ee1948aeac1ba9d925020a5a02aa83a990e9663aed2ebe0092b82bdc0a2102b988b1282c320b0d0247a0a460e78c0aac02c0a091382b840b000ea2a39b82eb8c4acf62c444abc6ec260b0542c200901629b43a236ec0e08ff429bdc995029cc0ad1123d019090a42848f22ab700ad28a72628ef12a220a63626e438ec169d84a758e8ec3a3a8e6d0ba5862a09aab7023203a4d4e4c40907923c489598e42e18f792a163a861243e5aa1022b5ca96622c138ae622ad99ed02284089e0285a09398230058f68e255ca6162b745aa56ac04489372bd58a5d6221d8a5e6262588f072b900a7d02aadb924021a248650253c0ab202a1039f2121560853024b40ab662448384a7212688c90e6a9c94d62a04093f0211acace02115898e12b418a6e624713b0f828f8b9ef0e5f6387146b9d8a93620a608288272109d4166900930b208d88a00267c492c8e069892a12058083a029e6388c0e1d009ba4e7320a7f624f00ab30e8ae47d901f6207d70279239a781f4c0a280289c07f2029ae07cc1250509d56e48808c44df1608ac0e29947c36e250488802ae40883028144a037201c0a0871e7c0a0712376096b01fcc09fd01de2080102bbc3af20e74e07720e7f20771827e639f78e7d839f58e51c4881026040a520e71639e56e436382221f24074a02b6047490aae00a9a61d2039e60eb4e0a1c824d4c8b50e848089a023a2082a0209109460e6ba086389cec2a1d0e1c03aba8e1ba47360eb6c0ae2127062734627720a78967b1b9be46441b9c6527b9a9c70234a8757add590a8f46b680ad912438c7296e9ee39118a9e80aa4022a68a8012b540723126de0752a1c89cad481f71071e11c7608b2a2779884b0292dc7dd0dc5e074691d0c0715828d8092531c4d8a40628dd871212685c711728b8083f62635c8db02a0e3982026000a4301c20075b025940a170264608d70290849941278988e3020504a2661db8089211ee4088e02572076c0254c087c01b0007fd021f409988eb103ac70eba906b38e5f236b28e5e639770e5d809750e0b806af0279dc78181fe606d901f940a028255e096701a90096a01a8e06fd027fc077701f2e37c481a580992020c4081e7249c06c4023840a19028620969826ce86828e33a084201c0409ca4e399ca5502999ca4aa26f22676819d1871c22ad53672019c009d88e289089b0e7643a69827ea3a5711ed5866b924d8371b819a40a142225c16718199c389d521498984828cdaa7e0e6c2c84f9198449ada29de4ab18e181c65a8268cb93301dae08275291448678e6b1882b819440a3c6ebfa064e2247db9564193688d5ae3503835220d20900a23f40a490ea9808f885915ca8716a3249510e42188f5867341a920e139b94c8271286398dd3409026ea5cbaeb618da89036241a8635a1cb8072d4245609148eafa2a2d8e7a049cb92a4457250e73a1a250e8e4b9bd158b1c90c6a9d258e96e54187320e89208e5660c1c64365dfc079001eec495b0185a07b1018540a0101aa006bf0216636ac9210007bf01be849b5ae6c836a9823fa85ff81d30074b8255635fb6dd4e3751824e80aa7829f0086d8d7dc2960025298899019cc376a099b845f261a2445ed01cc4572615fae068381ee805e101a7409238e31635d61293805d5828b18a3f4e9c5ca627175208af3174e0631525c1b8ca8174aca0f0a0e14a0e4e94009620dc6a05ce529a807476973189378dd00086601724866f8e9940abf617198896117144a0c1261dc873623900688025623a0b01b940a0901df80a5f616e9c7ee0170c05c1016ec097e021e805b401f0189f101e3c06db116ad85b3616a8088001d8405c7629700886616a04a5b624c985a74e4f8092f85bae059e81e9807fb02910c9df0df200a540163d07db81c0186d872880c60981ac6363a8d7f8076201ae407580da9806e281ea40944a28bc09db02524056e824e228c7823b5c5e91275c19ea02921ca4761d050563829584a4161580071f0265c055e02578099d61574079102074069a02800055a022a8c6f001652091da246806000155938d8023a986f20210c08da8dd7c09a58293c0a32821be49284d529b5646e19089af61c64086261d70053e61c41c83e014ec0538029c0b536015640558620e40557120dc070c01c240707014c4080a11dc2077502054459d81b8405bd014858a0661f05c51d61e5d87a401e0c096401a6c05170de34367f0208588020141d896f0182a05fa6e2e6069c013e80a290264204f901da0076701df406bd0d3c5b7cf8dde404ec81f9c476511f88082001b74061b6220805a0718b9a5960192448488e8c4884c013600929927a40a136193c360d61aa807451134986cc122dc06860dbf804c8022704a6c8277609ab0230c04c1815bc094b822cc45d1014700808721e5869501ba184b66166185c411700087b112cc0569712c009d2312b8056b0d5a9896d015c804aa816fc05bc016e444a901b7848360184c054d021ac05770147c48046125d870a012580a0461255c52261250479561e5007930200c05207124987a001e79879c01244470d01b5809f001a9c07fe0124037600123035e40de10048301e30361401e2038690142c096e0236649850222c0471011c0358501f40046e01d5207f502000083b011ac04e1627d239f381dbe04668e23407376e49a09830198c18b601bf007f401178076401fa008be0234c08780123c05ac0115c060f8e5b0097101df0344c8e0b438fca23ed8769013f004488246c84470233238cb0217639050e344385c8287a08a80278409e065be604410196db9200d34db9a961f2a04d90d96006c711109b7da010f0043b6da880666624f616686ea41d43201cc1867c763ac06286270c39c26192a042e023cdba8b750b4072a01f81a727618fd891912461c5110153a0972028c049458e4d208b1821520420016418847814dc39218108408266e670099b7106006bb02658055f0105c070f0210404160266984150204c0812020444508612e186fb01ff1852981fc4095f013ec040b021104a1b91024354b0102005870d619852f919ec080c1262845738101006d061008485781e9403ff0e07d851b0d4aa05be01bbc4532021b203f16175c0593916544872022e0098600f8c08df022f5c3e10262c04de713a0045201b28061c61501861f0113c044e01ce043df0139c03da00f6587d40118d84608256804ea81540097f01c3803cb01fa803ca0dd68058001dec08e001e2c382c00f1005b1018040974025ce36b08cef239930194983ba61aac078001cf4485b82378078501ea003b30259a096801f4403af111d9860781355b7550258c051a0203403a9013d636620e2d2398f011f4060401815865f6d1e804796230443a001a4c039b00e69865d126200392022e80654710f835e082552038b0206c06c100e29c68001908558800e2005557155005ca0284205a60e844b66a0e94409430250808500ce0006600da5c39d1017cc38a7817d40a22017e186910d191868e10e0588c610df8037b6cde98763010fc073c6e87c465c61ce834f0713b436577140004d66dcfdb9a60d94db7420e45e8916410a40369518ce06d57159db5e86cd9d9a3428d9806416e2f1d8e771891b7286d8f5b42c00d880630015fe0904811143360023ea08f94d126035f823b84aa368d79b632022ec335d118bd8361018ec062d71ccd84300189d835a0191183646188dd3590139406d401b4806200166d877361954045b80d4c43700216a08dc01e38085800d3c045801d64348d8d1d407d260f3003be0d1de33c780d2406a191425878201428060661c0d87fa0193298d08e33c04446ccfc46816111987356ddb5b92e04cf1b5f900cec08c20dfb1b33a0d0d9b435010d038610154da38960ce037b711371c64868cdc07ed01b9c33f901324377a01fda04cc0169183f580fd006df90cd4033000cbe080b82586093b8229648a48228e33280172036770e14484af0e855837d6cca407c780c9837e102245889070c7d880902228088901b70031e01708088400c7407e60223dc31c11eb807ad01eb006ed016a4087e60c5985cb00c54049a0127c04b911adc0877621d8030f01f904a3524c3034c260c2d86756177804a7021d4449b121aa06e000c1c04e261c0983fd71ef5830501ed805761215a057580c04441e01c5189da21644052701508459a00bec434c0e0bc06f80dbd803c801e1832f00d09c04a001c2c074e8129404248108c06e410bc402eb00baa057181ea845db813cc057b8167c46ea812fc05a50227e457000b8405cd0ded0084d7191da4dd60b4c354801bddb9a88159403ef02358083d01e84083c00b340410028a807160206406f11192e467e717adc67a0cb09c4a3015f805510160605ae0d58838250268982bd6153034b100af002d200b4432c80156c0602616d4041271ef982b800bf1c55c00f098325019f408180e05d82b16cbe002f701bba041400ac986e90132805df014b802b50178a07cd00aa0056100a9e02a600b5c42d682015880661e8dc79810a8c079d6147987890ddd8029f811ca37ff00a7a33f80d21c350e8d436348a0d60c37210146605168180c069261a30050c0150586b460a58334400d0c034201a15c29401408060e00a4c436f027f807f001fbc07ce00a3c03aa81a1c05188103c03d1014b438bf6186803a68ce9406c5011b602890d866061d01b3c061e00a0c04e900a30028201b4587e360a04035601f7845e7715a1827f0d941b6ae02758127e01369b6846c9f5b7d66df55827c6cdb5836c6cdac352c013c8327a0133406e60dbfe02780cab002ab00aa8356d01f198898409d9b4c3014e4027500b6c32da80b6435b20162c031871ef1827110ff986da00b2d841d01f7c07b30dec9826a0cc80031111670031b009ac05921153c06c20099404a6009b8026401c8007a70c98c02c100afc37b0015b0026000f98079661e6d879a11e64425c01e8984936161036b80c95e33cd8de2802568d43c34828d206378700a6632530d45435140d23a348b8ca6802508ce78068d00a60047e01a2c068a60ee003b58d1e003c00092803ad71a62088501af004f601af8024680e4e069900a2a0455015d003570203a32908197983d200e42038f0195a3247013e002410090186c380f40423a0ceec06b600ef634f400eba03dc01b2c04530090c36c901b2003b480f2603b180ec0072ba1d42074f808b04637017f1865961d11ba1a108a4344301a78322801cf836ad6089c03756cdd003730d7d9b5f4017c4322561cbc0626010c58224018d107240d0ad863e0c8880833a8bb8057a014403428015e40578016380718027ad021c6108803130086c03000cbfe02f60e574070601c1407041085c02ce11629c2b301630446900fec34be009e4095200ae586f50dbd182106cb2802c961b8e0218114f402120084406f384c3984b770c41853a00cc805da0ccd033fa0085005d901760025f60f9c080f7080e458d0080842619080402c710b1a02c500fb4449900fcc01ff70c1847b800c0c05ea0d14406d300d6001f800f8001f761b3806cd607d80235008d0023361b1981f480f500468007cc423f01168475d8cf0e099901794061001ae801ef80ec8344d01d78034a01039b3a7013fc029701820334d0e17a335081ce5b38e91a81844b8112807f8807c20612007b631ea807a4369f007a204741078e028d0d196077400eae05b0011aa34eb00dfdb37c0c778047b01a5001dd60e8401ec0c770069001a3d83790c76d824f00938024d60912345f011bc03948d174045c613f843548475438cd0d9e5c678117b1c1d30cc9c032400c2981d2019b4366c629a011d100e0806b56c74186650d99181cf6ce91b3a30ce65b440610f4043a0c735838d8d86005010073234d76135034d10c72808328c88644db09900362268d95b1c60d0a9b35b618e0372c818a9b35c618a401c00d0bd83630d39804e30138001bd60a224617106f004568d84606a5006ec03510ce7401ba0d832060b006e43239808e03237011f003bf0141831b70070535fd086da01c3817c1b5ef017b831b46db5c05660cfdc05e30d21031b100cd801b00177605dc806bc32070c81802050d74035cf0e835b1ad60ca8340d006b1838600e1403840cc5c08e2616e005b7016d801a800c1043e411665c26c116b5c3c100be4054700b0004a8109bdc87f009c983e81168d85a20068583e200b9007af806a444b51069841a30068985a10107c341c0067032b661029c53f10bf584b20104405306101c32e300b8201970109405820109831960cbc801a500654057d815f202df0065032200c87c021e0cc09819210b5405af00646019000bd402f480ba404c00d2f404ad0c63805281149a05250063585e60152435460c62802151100c481c00b3c4314610040400014d403f010fba43ec00615c22380e1c24a401284049e0c60805456d510018100be8453c61bb0418000ae843f6005fd8534014cc05436c5f9819b0066801990132c040c0131c317c01490052380b88017b00a8987c260a90017a605e405138d44a02510c5de04800c954029c8141405040140c0172013f403b9905c403a88d3de0766005c0029101140016f013be04ee0cdc6016e0078a01e10c78033de0119c04df005b186466d34004cf0d339b16a0131804c50131031696d2f1b4bb805a033fc112d185970059c027300bb40166612b044ab012e831650082c020a00825849d00c48049c0058c330d90fc8049860589825b61e49c25d00969b1616058184898d222329b0c57a029d0c949b4850c952039f00e718398005640454911cd815800e44046c81fa601570092004e40c55834628118403d30055401d90076031d7007c8334e00d2c33480054833dd00f6d83d80054581ee007ac31e70054001c981fdc214f807520439010e00437005340339618958340a18f1b22da8bbc32ec00ba031456d06d841a8051002cc1104c48100050c4219114ac014261018040561065b1416062401886061c0270009b40269604fc033300cc4032e0c4f833eb90fa803e9004f5825e6069c01a400681813a00522016b90f5c03d600f5581370cf3e03ce104d833c680f14085f804d401f10162401340cede03b60c92e41330c8c402300c8bc324900a38028b0ca1c31300c739b39760e598395004b9b24500908323e004b402920c8ae0552606ad837800ddd83760c49802266cd48312a909ed83686c47c01b301884011e6c529833e8047242c30d8adb11a6c51c028060dba034780d1833450c458029560cf60114810cdb18b007e4032d0ccb0032b0c440332360c89810f00c68431911eac010e006a844a200435830900c2003210c43181fe007f401fc60869b2b700ad002b000425818f00b9c32e600b94310700b7842dd80b700106009d032a56051a412990aedb2161084d820f0040002006046db1b20098832d06cabc02ae60ab580fa609dc32d400a8402a0603dc04868c5d001756c5d830f60cd05838c00a1a028500a1000f000d55818390da982a960b6002680099d82660039982be00f95c2590096000e3011fe315b0c571b15d0038831da00eb2023d008f0323b0037000f1006e001f5004c8022a8035603720c3a800e90071580cf0061101bf6c721219360bf9820e00835820c603200164606b832c4703e000d26c42c00c20044402326d16431e60079431e4002ec0117005b400d100931b154002f000b30053a01c7902ba40fb60e89b0ab0037400aa0044db0ed00334018c6c711b0a76c6d601fa0c6f800a46c2e4012c008d831180070a4125004a000fd0081033836067c019e6067580980039c017d6030c021d0cbcc00c96c39000ac0044800996c500009300249b0eb9031801056c66180fc004200178605cc00f40c3d4008800369b1240077c30f26c2540123003140138904bd812b0025801010082000e8603fc015f6056800e0003843079003bc01530075800760037800750021c0086001fc01cb9028200b8004e4014c601b8011d601be31196c1c4009e903e401276061800670032800ee00198013c004edb06500234008c0022c0115004c4022e0018800bd002bc00610028c00a200275b14b0020800d30021000b10040a4073903f981226c484005700201b1490c17c00580048000ba002dc0052002b640b20033a30a900134006300395810a6c7ec004b0026800ec0012801040040c3049001f8007d601f000c70031000c10011c007a603cc30db00364004400298009f9020e40789029400d06025c009460244003f0022580df0c166403c0036000d7000ec00d4800ea005e900e430cb9035980386c141b04f001464081900d800c0002fc00be000d4009c002d800b5000cc00b00016d2032000d040cc6c0c5b069902a1b0b46c0c00043001083041001800072801c0306d000b4009b000b000900023c008e000ac0064000f9803d0c1d0005d00169b0560009800480011980450c1a00085001aa406c6c1adb0206c1dc008a0013000a10015400540c14c001900084003700170407b00074001c0008c301a000bc00140004c00280c05c002700139b02200079b02500090001f000b8004000028001b00059b009000a8002900020000e00034000c0006000150004800060004400100003c00050001c000b0000c0004000080000000040
  else if k = 6 then 0x2bfe0afa12bec0ab482c1c8ae072c480b0982c19cb1192bf18b0d42c21ca9b62c0a0b0402b960a7482a184aca02ba98aa982c298ae982c2c0ae882b5e0a9a02aa08a2482b360aa0829e63a98828a009f902b7a0ab34e7958b0562ab18a9c82c3c09dc8274c3b0302961ba8c9673459c862c39caf302a740a900a73a19be46a3d19bd066e0bac582b2c0a590e9350a6b0ea2e3a92128b80a8a2e9080ac98285a0aaf82c320aad82bf9ca3b02a100a3d025e63a52825d809f6828660a788a92e2a218e5023aeb12a7d8a460e7903a7e0e6da092b82be409482e9b43aed22ae98aae02b5a0af482b21ca0a02872397a82bc409a96a4403a760ea8409e8127240a880ea7809fa6eb7e090142c400abb1294c09310ebd98915a241dc98e12a9008f4068dd8ad102b880adc2a70408ef02b6e2ad9029ce3a7512a503b010298d8b008e5ec08da023568a5a0e6d5c8c80288db9b18eadc0a7182711bac00e99a394a62a244aa50e2b509b9023b0194c928411a7b9283c0aec0e696498c4eb4c389a7250a0aa38e3d65894024280a852a43c1a0c727318989621d00a5c6221d89a40aaac0ad40eae5b93d0e74839da1219049ed0eb1c092906880389f0214a4ad5228d23911866a2c848b6afa184772b9039d1964f91845626540ace0267dc8ac6e0d6baf8024748ac3820b40829023a18a91723c1b9a262a9a08276a1c598c64e4bc393a926840a113652dc8550a8000a2a027ec37eb8297588fe82b9e0a7c61f6a2ab50e510ba518e26448b40a79a089c0e781baf201f3c37ce027883a1b0df29c9603269a4a774e8b1c8af8e2a198a46e25847ee02a04388d02819c79f0282048070280c4a047216207a8020e4083b022e4377501dc809590eac1b9f88e7d0380e027f207700ebbe076f01f66296d01d7c0ac601d5d0af70e6cc38b132261c7c8922a62a0e65d200ab26278c09e10e27a3ab801d15996185d0e494132bd608511295048c08a25e19378688a08c5864960abc82912ba578a438373466b6a2add0e8e188956dd4909d002449872e4e3f029c34289609c611cad89c0023c8072966b8cdad292a59b9aa6e3493acf623d93723729f439b42246509518e0cd3ab6024b938c7064e0071c12480a7c7123e1ba493691dc7cc866b149628a8e60a33661bdc71202424399e62671c95d02901871002111870e0216409710236c0a4102358099701c0406fe01fc606fc0290c46fa029a8b761020300a5e6282407bb0239009860260e092701d6c082c0266408110237c075881acc39ef0247809780e5d2085e025f036b182b1006b001e4409530229926ac01e02097e0237806a601a9006a30259c09668255c095201a6807fb0248619230a87646fb020f8099b01dac07e801d940af001a1a09688272888cd81a0609930257c091b4dc9998245272db717929be0a702a8b5a92d92ac50a1f8e9a2066f8a4aab9d7099ba274052b98066b9695a2a4505cee29eb51c6849dd5251437db8675a37d38a2c8c76c024a15a7f0198659af0e8c4b934519d24abd0294239470a75299268261009324dcda58b38d9462a6c9284a164eaebf4091c4245d89ec6e0c93a8071931ca3c6192d4903419288741899159a488a9300a720aa88395621908494e6273c0a930d9f198ae626e8b638818de063622400baee623fd08fa029e9b72c62714b6342240836334e129b8c4918c59abf8a68027286ea3809062e8c9b9bf018c1c8bc02988273361f8186286e98186440a2ec0624061ec48760224187e711d3209f1020800613025b006c0025f407f9920f007680266989b72d801085d023c536160dae605fc017ed89548dd5405fa4215247dd52a643a300a6c0b7d7924b2474a919b00656099c255ee6d86646f27242028ea1286007540d78406dc0233005d61284d99df0e5264719119da45d4026f1aa87622adc8a562835ba67017482a2f11d26da3f6974409704a8ae182b1232a49db02b300a1a6dd18184c1285149e9926adc71d89719890b6224c4891123880a650171187e401b6c05c1022e8377d016fc0688022140a26621c8088b01ee0076e016d807b1016d0087701b2806d901adc0985121fc061e0238c05a901b5806d56297c05a87223c0a366a68d98266a1a0571e89b84059f01ec0469c01ed5d7c411f62458f52954489b91a4c058872288a6100e5cc085b017f4357f0d7fc3a3a02804080f115d84860659a6456e926b4ca4f12760282349cc59596719c425c9926edb56392a9d1a4ab21ba5a9562650055f01abc081c01574081e12360071f025780801015680a2901f0cc55711b78491f4d55889182e459b81d018b9a6d8020f4099801e3c07cb917394a5b8552a08706a8d5b6f80e194c86d35c6e460462370070201c44084001e84067e01f1645430dc6035356e0e8081401bc4070f014c4067f01c14086c127cc09ff020dc47af01b8a06da016b58a05616c9c79361470479661ddc080d01dd0078d0145c37041142807f50140d86ab01cf6474f8d3f2378301d980816013e40a170263c04f801df806be0d7c5895801af404f60e56806c4116e446a80221804e061eb007de62399c569021d40913317dc59430a4da56728e30e469691d1004d16dfe2074715339b6a1822e0088c0264204c40dbe65715929a544c19287849ea1169838b0922d445d381e8dc4b901b4987f00162d85b561b4005c5022dc088e0202404b0717a58846352e835cf012b5b87d021ac46e08170804a9016ec05b701ea405950280a049e0d26c46e90125c051e1200d855c016300a0761e49849471474055b7124dc5220124807c27147dc54211244479d61e680843016a805ac0184807ff0d44006b601e1034840123034850160c06a501e28096301a2c08d9125bc07b9011c4088801dec06bc0dee807ed0dfd83869011ac09640146804df62b0404660ddc409f702224065f6257009330118237538da54045e01fbc095b02384045b118ea37900115c087c01e2c048e01854084201614360982a0e09c76d12404480d780369d8e43507f70dda6344681d8a34458216a04444219a48a392aa834410a854289d69d08092291cf008c9864e4c73e01ab8347789f58066785cfc343761a7e4691624fe25f662991a73201cbc090c710c988eb627b9842e023e4b8fb210b40a8d69c9c07240e0c1a63f0e3cd8a82090a4048001608070d0213e58500693ac4209229e493b11c58384991c5038a112060382882b40041872674041701afc082e01c2c0706014ec08100158007fd01aec041401b04469461ef806fd01a3184c78dfc8040b01efc096501c2045cc49bdc36f50d06438250d01db7a592185c6f002054040401b9044b601049880a80ffc3571812e003f80178c07ae01b8e457300fc508570167005a192158487361de8077f022100881019ec0553621e007e101b2406d1616cd86cb61ef406ce01b5003d80181c059b621e406cf00f55860a00f4d88c111d9008be915e4370700f2c098000f28346e00f20370c01d6838d18cf1039f00123c03c001419bac200ef006b2025dc098201ce8043a6e5ba078180ed4074e0dd7003b302374078e025a4096a00ebe473880eb887d1911a007508e00803a9027f408000146406730275624fb0150587fc01a4185f861e080398013b4070362085869260e5584ea0220c04ec8e89c0501713cc07780ce2c09558ce29c415019f40679023b585ed70f85b81b00e1c056b0206a44c2623de43816d96a186384e0229ae9651a137f6d9a809248998808a0910d984d889994376d00de5b6c51230807dc08e9036666cdd836c390dd5864f627ca54406136433713198c138d0cdbc036d6d961b9de8535d8442628f93369026c9c91a718d585a000d9c45666579c4ae16990c06400e13823666e39c472a6cd88063c6d0ac363261aa433600241239058ea5e835f6270a88fd60d783ad8698bd862a62541962b718ec035c023b9c36101cc0035a010bc06266190433590cd8dd62268d6003da021f804e601148035600d52465d90dba43521234007e500d3c096b01e1403b100f1c348201ad4036b00f1603480daa803c98cd1436a210d11839b01c01847c011f4034261c8a98e00ccfc48cf0e17006826111d833c60ded8930897d435f00d0cc369700ce808bf6dcd583390dfb1882f70ce0255208e2187df60cdc24db7191dd7ea0ccd005e20176835c0027f835dd8ce1004f280cb834a701b9835df0ccac34aa0219c4822929ba33288279c28aa00c9c35cd0214cc5ca0e69cb60e01ecc37c990e18064972984031f7224803e300c78098801f4005be016e004b301eac031c01b75c88212228031b01f9807bc616ad84e762021c47500d30031301270080662604030f6262c087a016e987132569435a360c85b7c660c29857581378086a015ca43070202e06d361ba0030501bb4031871eddc59481eaa030101b7e03000d565b94f3107c040d01e6d881f6100803a70e2f5c54b00bd804700cbc0049001604057a0204c08d30d5f636c28cba0353281c80057e0cb94352f020d8459291355b6ee81e9846f310b6c3675020aa44c0012c4032900b6407b600b4c36460137182d20161db94d91524353902634497200b3408310210407a011fcc04210cb20398a01935868070b0815ea6d9e1b2c10109034a400bc602bf00af584090169d25480d514049a00b40356200aed88176d258468d6166002b80166802fb11005c55e00ad4058d01555c59060ac588190d04c02b001bbe041600ab586ea00ab003f50d32c03fb00cd632aa00b7c432500b5202e300b7042a581e70031670a8d87a271e5c479901480051501a6405180d44c07fe0121835e400a7436980ca70329b0d610029a011c8029900a60047a02188050500e80029601fe9b60300a5586b460a500500013f405b100e30468571a0e38d700a3c099101fd0045d811b4350e0ca30069e01764043400a20046c00a1c376a0d1be32840dd8c42830113c07c06139403de01154035560f7c028101dcd87e36171dc27f0d799b567609f8343c024f214d66134183d16cda8365b009f187d26d941827b0df55b27a00cc034ca0131803f90c9e007cd0d4b002770dbfe32766cc31884b912fc04bc0149c02d80d5b4027481ec9b521114f802710150003fd60c0d85c3009b805af02135c677009a807b40cc64026901674031d0099805930099402eb0d28c049d00be402be0109c0263016b8054f01e9c359e9107403e510b1c479801040425c62015c79e11e90049501098075e01234048901e20047f0c954375d0095002530d44805140db9c02510cf3402500d22834880c93c050801424039f01814024d6092e47d48d150037d6ceb2024960a7c0a0b01ae832468d79433920d1a8069b0117e02430da100280627d4046200e64023f013dc023e0da3a04ef813e80465808edb689008e833ce1112e06b80cd3a045000ee002350138803dd0103c061f008cc03cc8217e3350008bc072da22d8322c11d440639017f982290d34c0935950fc04390d5d033720194982270dce586596c89836ad6d7e582256d7c805ef0e3a4322401894043061d5a872560888042a618f408d468880354e81e1802ef01294321e00871853701756441e0106c02e100bf8058e0086906f46e0fd85800085c097f01c240411014f5c40301e5444e400850356100aa4099201019c5646c84186f60d4f1c20f615ec0534014fc040a7083005770cf880597709c183f60081c352a81e2403330cf0984cc0c81402039097806eb20f9804be00b10020100fa0425f60800026190fa441ff60fac03f210c8045bd009c805ec047e0061c0187403dc00f5c0232613a001f661b200451007d586cd607d203d200f3c043e0d16446c6607c84257007c2099601de431ef8ddf0044c8c7ba03c301d8003b4814ad81ec0d72c0341008dc02390e5d603b700dcc0292907a006110079c06c7018300614008c633bb0079036cc811e201e3111cd01e20ce40077600a3a339d0091c31e000e0831de00ddc31dd61808039e00e5c031500931850b0076c037a01a28047b00768068f6076633a60dfa4324500a4001d70c75434f00cee648ce014e1c1d309b5db5eb70ca801d200c2c03220074585f36e766537e60de184ff6ce8837376073d865e6d9b5b1ce61990344360735843b010e0061a8073025020185e44da6c72804d20133db834a075094dd0a395a1c601885b364610b1b35d61d360914418b1b1c00cd6d862d110c58365013a401bd0138404676195d01bc0186041bb0c7a806a700d34034780f0402360113401b9018203456006e0360b0d43001b70141c0504006d8474b9088cc1c1699a181b4613c405f40d9e9b5680c6c434c90146c03320ccb402040d4b431af8176033f7006b835dc0c6b584af020e143260cc8c33ef00e0c05d00c6ad85a20c6a4498771b9401a801f8805bc0069c4317012d5830601f0585890c694056c0098832097082c088000c2582c5015bc01a10169004b46068005d7012b004b7007f8030e6067585db01088319c0d06a019b00b2806ec00add82ed0086041990102002d50065c02dd8065834a001e3002ee00b9c02cb6087435500c65202d7015e034250064c057c0c7f182e200b78054700bce052411494018f814a044c30c63834ae012ee31900063581921148e05e805530318a01510318900be0470a0085804a260ae44187014d833f31061503ed00fa841c330e2454a600608049f0cc4805656c605854660601c2121162802b660abd840e0c66002ce105f98558614c182fa605f4053301334017c0132004c500ba4417b00bd40526805e8080470a8402a2605e184f50c5dc378701458050f0d444029e0d81981726180583bf619500171013f8417000904076700a340286811a401df00e4c016e0195404eb0cea0316d0d3b83620005b0061b0138d86480194c316a0183584d46d4b80169614a4040c0d5c1b1680d2f401677068c0599009bdc26870c50020860f900165015a804a800ff18164012ac05510058c054d0d28433ec9058983f061264016101e51c25900948325b6057c060f0057837210122c04830c96834870c95833a100564039a60e5806a05056004740055c028a01a1e3244008f404f40c75833aa0055433d401171b3910055034610c7cc33510c54803490cd1803e00054583d960f5801f10054001e90c794314f1232e422134724465c0c53433ba0d0f4333b6d89d833d518f9b22a54bc8314560baa02e60d645814461071814300acc481200854020e114e8018660bf0014161619840000b304140610158273704fd826b6099d83360c4f8032f80cb03498904f5830d00fb84260606a8013a60689819e6070981476d14c01376d13803db0118e01360cf40413500d280759807b401e6016c0322e0d1620133011d803b000f1a01320ced8324a00a44013000a24328500741b47e604b8347900e718248004b402400c8f032930c8b445540c6b1866060498046460df1822860d4c31c8009f5822b10538411e6d88c3129906cc034010610033e658a5b16b906c9b28200dc043bd0c45803be0cd2c329700b0d41fa710d581c5006fc03fa0c44003f400cc435c86043c032460438026c01eb401a61067c44b2007ed83fe0043185de00c09831a1042d83080086c32ba7042582b200ab80191010a031070108c02ec00a98410600aa042e0809d432a76072db14a60af03219004000211008358202606d4411a6c99002d16cbf400fa00bdd82b4009e402d600a9180f700a80050d005cc015c603d801760cd0d838e00eac30f00ce94328b0cd5c01be48db182ab60b683310003980311109b402c000f9d825d6038c025861204315a005d580e20c57431dc60eb443948c370038f0c90831256c6e801f7604d0036848631a3740c4c580d00071d810260452c1836c356d19560bfd82cf0032002c96084d8166006c002c620429b0c10043400be6c46402346d16833b28c2ec044a0c7ac312f005bc312c00939b1560053180d66051ad1c49052580ff60e8db1246c48800b40054c00a96c4e1b12a9062db12800522c11c247e5b0fd0028c00ea608e000ba0046d20dd6c33d80cd6c818038560c10009800b9181a460421b17f00405b21f00bd001046c49d809160474013c6c50801056c23801206c23400e40066980c7002640179605d03088003cc30f40021db1136c78400db0034c009d6c2bc00a4482f1807f601f800f86c82980976032401606056c00790037c00e00c1d800ab6c76000da003600085003bc00740052d811f901e040ec0022db117004ac00ae301ae30eb2427c006d9019c00930062000c60030000b80022800e76c195b1396c3e40064004ec0062003440230002e400b60025400a100454006000484006e001c400c50027240ee0029d2069001f180f16c15db1236c159b1126c26e405300445b0bd0014800b500204005e9013c00aa6c29a40b09012c00c3007f580960024000b1001ec00fb00125b0fe0039580480040d80ca0011c00c26c2fc007a0c3d430de0011000d70018e405b4833000730010400b360268003f60249b08f0022430e10c2b40051903c9b03b003640059000f040839013830386c3a400ce8c0ddb0cb900d800d4100ea40fc000d400d26c310005f904600033002dc004d9020a405c8015600b26c101b0a0000c000ed6c294004c900bc30a86c1840068900b4006f001b1b0849017640e8000ac00ac60250006600119b03d601d4003490098005800150304a000f9b045601a80086001de40206c279b0700c1c8408c000ca40a2000b2401900200005a6c09400390010e407d600b80012000a1b02a000c400270003c00236c038001d00141b01800059b01a00030000a0005000420005c001100079b00b00084000800090001f0001c00290006c00060004c001000088000500070001500024000d0000db0046c00800016c001b
  else 0x2bf4caee42ba1caaf32c08cb0372ab1ca9db2be4ca9b72c3dcaf672be20b0e12c25cadf72a82cadb8e9d03afe52c41ca9c52b164a3d32bad4ad652b2d4a2b32a794a49b6b954ade3289c0af37286009f582b35c9f2728818ac932c204ab4b2c31caa74695c8afa327498a908ac023a3352bc40b0512c1c4a6342a2e39cd8a6f64a738e79d2aca32ba84a30426bd09a7a2b3d8ada8e66c0a912e6344a983286d3aa9725eacb0452c280a83826600aaeb25d4097d025cc39f3025600a104a5358a512e9169b0d62745193e324d49930264bdb947aebfeca1f424a88929a64910ac88247acaa872ba4ca566e7800afc12c448a344a751190f96b463a0e8242a190996aed093f524064aad52b5dcaf432941ba3182c2ec8f90e3dd199a623d22a8e8a70628f28e9da3a8d623be1a948a73c0aa48ea4c48ec8e8dd490e829ca5a621236a397682461ba444235029b08e4b9b8c75231988c46e2eda8ba8e2c1caa3aec0638ad4e7243a92867422a2d56295aa774a29108a2623161a154227109ab6269419700a52d398712a964a872aa8a28900232518860223c0873021c8086f421b8c86daa1a24a7c4ead9893412525c860b216439e442789b9dd122c6884f864ca29a84e8c829102611d3a364a119ca7e529f5b994023580844020fc0838924583b12520d1882d0e5d03a356e44d1adc2a68a3a48ae09c39ccb209a09fa0eb91b85162079c8a9462b12a164a64407f101fae09f68df9007e049f7437dc0e2d437d94e9acb9e66253d894381f4d0a9a62ad487cf0e7e4099201f31cab26e7a88937625143ad8622bd37c3429c5090b51eec07e601ed6c8e401e7c2a060e80c1a040e82018070a1f6088101f380a290233837f3027dc088c024f6880e0ddc40a190ddc00a2881dbe3a7982872a75f0220007580e7080944822f0274a928bdc86541d2559bcb627438558e869b74769d19c74572ace37439276207c701d058740126b64a6c01cec29d996584189b8289127366ab50ba9969cd12a89966fc0a75866a60a2c89cc58add9249518fb0dd5aa72d4e0c1a72b0e4023ad201ca52aa18a9918a888a52a0a4789c99b9a08628d89b20208e0833adc89490c7245c371e72ae80ab96e75a093b026b9871a31c5d2912428e539e58225e5a1d89c4d3ae74e3e1599d02702295d11c440a4161c400a426267c481d025e6097f020c4070802671870702034096501bf6076701be80a2e71be6478b01bba06dd61b6c08747282c077d01da826c591b0408770257806bf01adc06b3825dc0a3a02bed485e81ac80a520dac60a840dac03a3b0de840704129eed6c791aa8498101a9c09f101f46073881a8406cc91a7e469a020e8069901a5a4a128a18e57750264c0a4362306076381a26468601dca36a202422c7500dd4c067f027fc067c4a5591852719d929a4a99d1aa6ea23d939eb019c989e14df2e37da96b30066e0a284384b419ad99314ab56aa7f4277c07c8520a907c94199c0a688219c0a21b1c66066382772d661725014a816eb99b71b426e1465a729aabaaa4a981868e919582a38aa321365109c760a134a140291a0ec1a08326d935084e0a465b64c12476364b726d5364a01d5d3645a21c158496268e0a8c0ab8a0642423494a7006a1a5a8f6e7104a11123aaa8d00234408fd02451bae061cb1063542541a9c3618d108fa4d8cc08fc42929a631a22a1181a6e738263e02b66362e920a109b9898a5c8fe166f9a627026cc16260e12006231246dd6220221406b80e97d88be8233c378f01a94097e01848083c025e0060a025c407ef026858600020d4874d8e39ad5fd8d7f2385d0e3303755017e9b7f60293d09c8a97ddaaab72af087db167a29824a17c407e8820ae365f0e49806d70a6e999ca767f038cd0db68088401d3e39a68613229ac6d75508995175128aa6e4b15ae32683605d34a99ab5d26e41ed853622b985d14aafe9a96aeb4cb8b41573a8a14417320ab182bb1b8c00972609da6232a49361224807c54a38805c50289985c402970089461fb807b9027d237e201eb4077f016ec05ba1224585b9116e0088e01a20082c01a9808dd01e9185ac016ad877e12160079861d7807a801ad806480d6a04a0c1225985a78e3a2da4baa6c52a5895bcc07af1167248000293649209563e871c92938c94209e6585ea1227927ed025ec0638015fc06390e1703ac20e5b406e99164a098c8d5b887ca920888a697288a2a464a41915661251a28a07158d28294ab858a5bb2964a56062b41884101ff4070601d6c098e12108055c02608055a01bf807f20225556e311686455602355091f2e6dc86af01d4915530d578097c016d007d70a268454a6e12a9af54e6ed2586024b54a5a0e7a6c79301850059912654499701c3c05546283ec6f80d4d406f56e6420573114c8453101e4409960210c0577827ec0816015ee085611e9645bf01f080a076d479870001f0406ca014680a0001fc007846de2988db01e71877601a4007d4925a444fc017ed07740258c04f90257c06fb013e007f501eb006098d99589f80dd64075a0186444ea81db8078e0298406c90262004dd6243494dc0136c0a4c4274db6708a2ce59e36e951067181344073e625a249484dce9b6ac8170c0ac10254805d90e94da9600530408547219186693177808aba67782a78412e4451c7200c04fa012dc453f116284887112cc088b0170805e60991c29b64969834ad0168c087c0175e0595112a407ba0222408b7015d444a79237c057d8d2aa483791b480808116cc070c01e49ca056de6c482101810049361e80468c0139c080611f00049161e54450a01508053b0123c087a021d8048c6d22808dc01e3587870dffd85150d43c08780145d869b011e5873d011dc24710220805b601fa4046f0e02406100e550346b01da00a2a01a5406ce0119a39598eb003af00e1ec44640d3b6446011d9218cb8d1780777021a406c31116e476b82416045701854087f01f94048181e140811013b237790eb1004490245537510da0837f78e3b6d5e00111a08b981116074c0d111374e02955094c55105c92b767b5aabd718343938913380aa6a2261843b010e839660134835d6890dc074261e02066402add94356ea15d625610c40a25810c0042f010b806368e71c8a972d8f40a8a758f1b42c02546342b010a834290193924260d278070a02829a4d80908008667227d47d8b156008f0a150c09d5114d8091151060084572a55870902360081c0204004160204c083d01c49870e01050070d0260045030165c49640125045dd0d02c083b01d980801026780a6d49064040801c58340702061b6f1017b1c6e48101246eb1202a440271bb403ff09bc2481590ff405140131c05b70215e03f1714bc46ea920da486a0164e0a6560f8c088801b9409f000f85b6806dd8006460113804e16125d84e001bb003d960f60059b62364061b61e8803d561b4586a491168c8e191976095c1108c03cb02100055d01132385f011b43812013d8374b8daa035a901d7004be6da2c03bc827be3ac302b18041500ee837d66dfe043b591a8e49040cecc05aa01ec4098b0181e43af11aae0781811cec7f91151db4470cea404fb020e408d70143607ec6e75c37f40141d879d00e68039900e60070361f9e060101489839561505876c9261806ba02bbc038e21075b38b8112008b60d7ac4999015483389723c4938801555c387622f447b2628fe83840299d043401d2133800a588093c9648423a3013c43a23117b809db417bc092380de8037902309b765817c83ab0a8ddc0376019a9b983810e007d502ae1c37460dcc061731b12137080ee404cf01ab4366f10db0036b00da40723268f8ca82127168367155a5b7de65ed80928098840365029e8336400d8c0362018ec062a6d8c9836100d8205ff0216808e00cd7c072e2e40eb9ee6d8b448a6158ac035d027b0472410d70072a6cd6d863f00d6806240d910364100d65862861ccdd7306d19d86c801e58035760d59844f61862093310f3e03d3817fa334f01d8406d901e40044a8d1b8048881585b43c0cd2003b78e55c45e580ec6396e11410068a01475834360d09847a02472833f118ea076201aa6369d6dd51b5f4019780a9fb50cc033b00de1833a01a4405f86cce4037f61cddb33808e280861614e183370d378084d6171db3c70d21c05290d31005bd01a04032f812bc032e81b9837a691320032b0178837a99248828c370ca1b94ea69bec9cbb4e14356a0e4e544ba02bdc33256d2b808a750c8805e710c7c098912979831e016f0098501ee007ab00c7407ae022e0088d01719c5c110c6c05c002824053d7280a051f12011840d6d289b4ff6d5e4052060c3c061360f10096b0224d89aa48c84030b01735b30a01ecc349b8159dc59d90c1c459411eaa44df00c15c53e11048059a117a1c6df00c04459e115ca441a8205c08b250bfc05746d25584b56166042f9619e802f6014dc03920dc84348001534349c01c14063700baa02e881c8036e21127c02e50160438149176e086b10b85b86c11b82098a012ee05a202506c2da011d5b2d900c3002d36d92447b77168045440dbd03871b0b4403d16e90002cd0105c09530160007946285c02c80102406ef826d2b2c215b61867e0d9ec33120d5f002c00cafe32eb0d51806f602af942d00caf0337d0106c02bb6d07c056461e7805060cae1c4b610c60054010b24070b0162586846d9e182b16161c054b0cac1c40671b84482e0100445578131435dc00aac33a76caaa33300cb5204686cfac42f490a9603f011ff002a301484061e10c584862016b4048301bf004860ca7a07886144c029d00cd0029c0d46402f000a68351000a64050e0cefd868f02014029760a59839b6142db29500e5d8605613fa038c90a4e43ef6d152029292556028f01a70070102008038f8ddec0512814adb56c6cfd0337b00d4e42870118a395b91af2045d0e61044e361b34049260d54028260fedb3dd60a0583da613a1861f609fc25e901b5407df61351873961f12236a609f58313010e4327c0196004d9009ec044061949840c0d76002a90c9e4327800fd434cc0c9dc0333014b434bd01690093ab0b603275010f98323009d00327815bc3797009c5c6e810bed84b800b9045be01391b5cb6d5a1826a019d404c26c9a5c30971b7a07d000c0dc59f91284357800af832640d155b2e70c98c042401294326201540380b00f01b2de90faa487900970049601a4c4410721f8058c0144408de011fc025681ff984890160c02540d23803f8011ca07890094404840094004820161003cd80e5807fa00d05824e009340602611d2496a0492a45276d3f645013145a031c0091a358500f24347000e9437bf00a1003f66d6bdb3d762bca02408d7cc03ce808fa04ef0e568428981e0c023b011a9b92790dc4461a90eda396c008e202b56c92643d601dcc023400f08323301870060b8dfaa022f0cd2a38ffac8b0468381de236168e16db43d01f480aed48dc80228012c584d06c89c064f01109b2260135db65b6c89433a40ddb433820c89003660d90188e576408022200d7806300d8b1ba3c08b9837a70c954021f0c87834a00d07008190287942fe0086c05b16d514321a6152605906eb3982170157c06c0025c802f771ef402ad71e6982146ce75869e6ccb439fd0084402106156434210c83dc5341203e02b2716d4420c71045c80c8cc21c81f00828034c6ccb036ff8c94c02060cc55b2050d32403ee80b8e457170b1204f36d49243e580fca4200914a20499907fd02f59080a42d5812ad888a007f0467d6cf6d87e300a000232007dc04e6607d804e260f7c01f560f78045260f420459907ce449a6ca2201f290e36348b808dc083e007be36be01a1c33ca008c203be820800345807b002ed6d635b39f607a8034602b1e01e98134d81e800eb601e78d830396790d2436d60079601e480f0e396f1078c436f81408428501184398f00786326e6c78202410c77804366d7e4339c61ad0024c0077182cb0d1f181db61421866c0ce8001da01414047d608f204ee8cf2001d80075c028a8ceb8436e051e247690c74c25ed019e4082f6074802db0d73c34c300df008bf0dc5623a26c7418539017c031cf619cc03816073805f60da5db1cd00db437440d36981cc088fe01d588f5041ca00dd5b6ae0d10c3a80a4721b5966871804320dcbd88e90d8bd87276dae439c690700042d0dca1b7256d90db7320c6f581f861b3d8453006f001f41118e434b00ec038e3008d831ba00c51b1e60c6e6344b0cd4001b8807b83458806dd81dd01a48047e607e908d30870841b5006d001d16199806600e06db8750ccc437cd0121402040c6c034c60c6bc352a0ccd431ae0132c33f900c9007b4023d52383006b1b4d5012f001ab6130006770c8244a5d606a006dc0220c077a007f5c31161ef8026671e8d81a56d141b6b56cbbc31a36099d8a0100688425e90684056b00ca581a0712b1c576809adc58b10679819d70c5c47b08067002d20d53002ae6101447bc60668028c6c665c21271c60019790fa203e990bb035ae00a6c021d00654340f6d27431940d538352310bc401930d2903427009b182f390646460e6cc3442a79063e43ed10b5a418e00e1807c600ca8318d50b1e02e010fce47e16c628030001088320d614cd86bb0062042430061dc2b372094318540b5c43e790642018461bc9a1820c88006c200bc8318100871859160ad0440061b41c198605fd83c16c839817e10b29c6f760ae5817d60859c2fc705f03207013c833360c5ee020300b74449890a8005b2705e4017800a84017700a7c06e7013d60786012403518805c8024f61e0983a1005c6424b01a81428b0d171b7fb0077c316f0d039823d0c5ba039000d4a4290005b602450cea8016c608d586d460f8004b06c5a8022961cfd865c6c5a5b1b10177c03fa005a181ad61720026d10c084702708200166711a5b19f6059583e27169402727059181a760ff9c1630c658057e0d0a001626064a02c670a9a42586156dc160005d4315f00965815e0095c078c0183e351b0057035e401236015900a60069401819815800a5246549090834eb8ddf231d600558053a60a1a315500e9a023a8891e015400a383393813c21152008c40611807c4315160a0c06d3018800150008e403c58cd44318c4e7f821cb10538014d009f9b73c0194db37e6e39c4148023b811460051582c10d60834a60051002bd61595b213614c0071f006184142116c1b2af6050442f871c5182186050002b760b39813f007f984b4706a8013e00ab035e30d334013d60aa2026090ba642e2304e8020b60c644273708a9c138004ddb35801b2c04e9604d823540195d01eb0d82236bd8c8b80134012c983478c4cc03cc00eb041f08c4c8034e0d1360500904c001d9013de32480d7d4312e0cd11868d61430012d00788046c00a440476844a805886d2fc012600cf006626d9a184d66cf4a1340810fc311f00cf84128023adb14960474011c008b6011b023cdb1206c465b45161b194116004d403bb8ceca347b604500368699b5b112004440110009e835da014b8010f009d835706069184a86178401fb0043444f46c9a1810c10c81c5ca006a5810b009c183e461520010900625853c0086582019041c02650d5e835510c41a02610149843ec90c9803e630cf591020107831000066c041370ae9c2df308ac40fd00bb8358e603e801430102982cf60cc8325f503dc017a00a9186988c3d40252603d000f300e7803b8903c001570d19603948cf7180eb0196433f76d74000e600438030e10c1184250d494c0e300584025d61d7600e10096980e00037c060301a1500dc005c0045f80eac30ed007b4061d60d3400d500b0dc6500034181220033c01836053ec0cd006dad4a36d589b0c800600040310bf401a61132832dc303040104009bdc0ff6c71404e56d95610bb006ec03b400ef430e90091000d661425b28d002cc01256c88ec0ae006f9b0ac01cd430b46c2a8012f002a5b14c6071db1c39029c01f900886d1d424290018b002d4014b00f1a00a200726409d0051db14a614b0356d60260016700c184310003480215102f8054f0cb16409200244013c606fc00c200ad9808e0042001c4002fc010360b30408c0022c02a26022000f6005cc01740c35db12100e440086002c5b0d1002e1b11e481fc00ab6c23c013b6cc68407d001f0025b601e400e200568315b00364012300ea23085001d400b6001d000ba003c581c14820200ec6c24db06e00374016b301e0112924209b0690031000fe00be9808a0019800d36c240006500391b0c9001900097003ec00b7004ac045680284006100255b0d80018000db0045c01136c17890c56c27800ee6c46920589030d8057003a980bc6c26c91b26c1bc009c906cdb0520021c00de002a1b05b0016401316c1ae406d9025001396cff1807b0012800af6c3000049003e1b0990012000c70039db047001f80127602680046005d830440028c00bd0032e40cc481c5b041001364153600fc008d60429b0ca000f8015d0c14e406c480ec00620046000a50013a00b26c154308100490007300175b0a0000de4056901c220350012c01056c3a0004f900cc0076003c9b0ce8c27d2040000c60083901a890300018e412c6c17c002f001ca308400368002d0010c00d4800d240384810a402b0019c01016c3f00096001e9b028002e400260014400b0001a240c600225b023000e6411500081b032002b4902c9014240e56016920ef00064003a00298007790070005c8015220f900048002a000f5b013000f2400f0009400456c040002900130900d00058000c0005000150009000369002c000900079b01100020001d00068000700060002100018000e000b8001b00014000a0009c00220005c001f0000400000000a40046c00db
private def vertexB (k : ℕ) : ℕ :=
  if k = 0 then 0x1c175a328ae2d8d6338561a87e308b2368a9c370a2178a317a1f58ba2f8d1d886dd0896266d1bc889a484dd78819685e0f74e1e6017c7f1e362a105de04801be665838a1f65ce06585f158d596e9a3475dc8459c555ee649ce53197635b36314f53a276c9cf545e17921d829a76994b52a0551d9b561d484a246e20e8216450e197b1e74c1bd5a9603b1aa67d3c71dac6fe238a5cc805fe4de167e195495d1621763e61c799f04fdab711a87152f6b9c64a1b0779dd56a18645f94cd8e6b4f238df376d05835145b614689564ca0b6ed5c46d447a9e9402076d94244167598b58317844a0354d2059602479524557a825416dd177f5ca4251a5753e7c986471366150e4350c695fa765077fd3572d0f63d7032d7d749fb429f77d1215ed827bda07b5eb461e5781df3f927769043f550755756253173568725c84e52a4b59d7015f5c93d6e56b6d5b16bd2b489386a59e37d2e52524684ed47d3b669983917f651935bd904218b61d846057e3b979335745c56e5b169459625795b55cb655146408d14194d2dd48514ab28913500d7498d6284a03c13a36929278ea3dd34398fa2f49a264e8190e14b0d448cce3cc9d2549424cef198ac3d4f41a0dd184a32ecaa228dc314ff464af404ae20c8230cb9444862007f1e88839c8740ca9304542ccc942ca6330a51d47431cc6154d83f0cf2fc59258b12c04d348fb3e0f6238f136c9129ceb3a4973947c388e03788d3647122cd534c6a23cd01bcbc2f8c016057328c81c8c43087719c9b1d8ba1b4512e0842d0b21acad240692a0651e0292908c1c09f2149c14c980f46e248380dc5a10c400fc5e2247d1ec4e2047e188301e4480a8521cc2408c450c46c0b42c1284218c3e0986017c3b1741e1102e0745c16c1c068190602f13c560ac3a1304b09c49140160c841054471181404811040350d0330343c0e436038210801f02c28094220301b05c1303c080240a01807010050080300400
  else if k = 1 then 0x22f89a2e8721885a138da34819cc74e19842287da356fdbe771d46f1c06e21e87633779d58aa327ce31741e18c1e4846296f59c7c19562577659b481e2d5cda45c97669d617fdd1709596b1ba7c56379627555d885d607e60d5d14f7294e6a1b2719e865d857de126294b851c377e1b7762376dda67df475d4386a228ad417fa156c16c6d62c6b9ed6e5666dde95c1a3781fd4de208962483e216b5fa7261f71d8f736086a9ea685cf641cb6edfb5a5b3675eb8054649a047116f6c5247652d6a60e515496197a79e09831715411b469af6d9656015f56de382d5c57999799625757f5ed8d6097944d64605985f91182a02561ef81603651c56895a435ce5a10c6ad6b4d5c86397c7e184801f26318760d8862d6e7f175535067d54840d02405937b9ec55cff78904669543f5a666cfa7592f749343e0f73d5364b92c3c4ef7053c59d403acea3a0e65093b6793a388dd48cda361a535da04a4d4348d1390cd330ed6499142cca324c7314c35f4bb5e0b72d8ee5b56a464b42ccb12bd562b14a54d52544a6530a351cfb3f1442853f4f8db4f4dc37c9e4e4e14e10e4709a4cd3238131379303551f2552b3c0e93cce74a8f43d92836527494a73952234d21480c42a8874791d20d1845cba458c0454d0450b22e4c62c0991f0a0448c8304a84410f1d50a424c2420bf41c782b5051c0cf1d8b8359001e4a43f8693e4bc27cf225892250ec2f89818c9d38c9b2209c1805f22c5d1705b23c8022493338572148232c841cc8a1b47e14cbd1d051294ae13ca92d47b2044c12cab1246e1fc5211c4628843108400f83d25c3b0e091240362388d230330c444218560b42a1f46c1e8501dc28090721c4221bc211ac6a07c581a0670746608c651901a18819094610b05e0d42016827164160bc15154370ac540484e0c8110e44d0fc4a120341141e1041c06c3c0e81805c300b81404c290981003c0a020070180e0140d0300b0240400c0100800
  else if k = 2 then 0x236892348ce1f8c62b87a288b62c8c1c18a62e701bf6fa356f5d370dd88ca2f819ff7fa017f60982207839d5751d1842117d61582d97835e08621785a1d7cde27c5f28699c8721b86599589a06e5566edf483df68160280dcd73d7c5f55162da5535cc6c54c6cdde52e0469e0a529e46995551d9b55e2050dd68521388944849617bd3f7c1e85c53d5c9c54f19f721ae885378aa2789a2588d777dd337e59661d31625737953079d2f6a1c46a9ab6b1ad4a9af785dd7a98a65125655fa7192b48a00769217f153831b8685a3619804755b4f964569187ada46d5176dd93459695b515549924511e7b5ee481125e1796f140441426d1c972d194391b60d324350f6115d4710b53d8e429fb74134425365a1086418d54107765f877105661817b159595007a5e678ddf3f92776d46515d275d743e5767398f729c74e1284b13b7095e3b1606e96c6d9b26c0f238d39679a937d3a520e6688eb3859d6697b3917e645675b8cb5c18c621856097f3d57a335755a96f5acb55996357d5c560b4551042ecd12994e31d493f4fb3f0a1504ea3a0f444cf63c12e368f3278d726935490f83a4f739d263951f4b49548cd94a4d33509c248f1380ac3b8d627cdd378a34088a2a89144483468b32c4c63fcc830cb931489200a81f87d2648540cb8310ba2bc7543106328b2324b02dcae204d8288cf1dcc01b9011d0a4348ab3e8a0354ef234dc194ed2f4981906238866184db338711a48e2746a1c0d03085819c592f056330822b4c11bcbf2f853148541b0502a44e2d8a51cc722408b1fca7120791348c23c6821c9426c970f09624c420e45e0d43b0d05a218880c0841547a1f07b0a4780a0761ac2f0944a0846d09c2011438078600983e07440068631702e17c440641b1745b05c24058571303a0ac150b4121444f11c4112c32044131244603c430fc0e0d83d0dc0d0cc310b00c0882a08c0b07c1c060140400a0240801c0600c020140400400
  else if k = 3 then 0x22c87dd68da358d1c184a238c6298aa308cdbd8ba276d232899a47a196891d1741e2871c286df58621775e2f852136f17781d436496d6014b83e0982161555fd7f1ee4ddf3811ff7fa0d51162475b96899c85a007717c6654c6ca0c535cd5f58b6961a545b1739a777a19781e3521e1525f466954681b88822d879d562957752254c1ef79a013b17157dad721c76a9a8732218ae28701736fe22495f76460e3e5875d61d4fde57b1ac6c1af719ae7119f38d2f828fe7ae114cd947e1fb4f1394ae05415da82d5260e15559ba432036850e56d584015a7b610441b5504b564d6c7c914479f1449787a5974552054d9874d17501b6819094d53e4655c8090b615c94c91a6111c63107639d26f90f4d1ca32d685bd4e429507e9f97d9db6057e7c163461657a9e77912777ddd48545519d9761315d18873d9072dc54a9224e9a970d3d5796a6ed666ddb36ad383c9284b12d2799d698a168cf52559e66d8237579655694216e63d8d625865fd7a3a17b201765c9704596b59d645815d564c751cfd228cf20d4f2c54a410a22ac9a509243e09f3dcd53693b37cf13c0e635d3644ceb260ea394fa3a4d44b91f388923bcd9384d32712936cd2498683d923380d82a9022ec613047546d0632881324ad2e4cd3107e30cb82a0961909b34089444c2298af434ff2d0732cca440455320a33ed03164ba21ccc134b22b0fc3b48e3d0f3244de2f8ee25ce72f4bc3908d198dc24c6a1c0d6338711a4d12fca71f054194512d872318c51dcc0188881b46f15c76218792dc6b2c0ae2308f2a467210302949022ca014c9d1f499180852505d0cc45170630d84a1e86e1e0292087f160481ec4e1306c1d04907c5a11c5613c221781a0e0350b8430601e100420f02605c3d0705f0ec1b16c1209050084410c4100582d1482f0a03a03c2a0504b09c13118440343f0e43e038370d03202c2c0942b030230801d06415044070240602808008030100500400
  else 0x2348c1c18d6368cdd6441098aa248c6328b5307290f4d22b4d540579748a5257256a4f57157d884c57561db645d416d594475a1455205fd486e956689e55514c449146c505739516c91e2d58c8be228519a3e5db769825ee2e89d5258e254215832d6089a1d88d493f8ec49ddd791df82921815f6459b96262c7e1337dd4e645cb78a21871cf8a206701384ace36a53a7357287dec4fdef799b77d620861bb87a107553686e1a865224a9394a0f24b52c6c13b699e35bd4285e15859674b9c86bd9b801f4606035e97684e127e9538454d599867ed19681f983e0e8255c4296e661fc809797ba0d63d7e5b5928320b65608762077c2047fd8b5a5ea5e17074a01589ed64157575e96117d79dfe70dfd4310064d1b7ad0b695d751df37c9f17090d7655b511e8529e1781de770a22ad6c68dd474dd17418d7319d71dc6715c46cdbf6f9bd6f1646e1b4679ae6b5ac6adaa249a869c98690642719f671991999765959615185ad8e6293e60d801a17c225775cd4f469075a165585325684d554fb1f8541cd501554b3f1465149f50ce725ced3a52634d3c3708d380d5395373d08e3b8f63e8d63acd94bcde244e41852936d233ccce3c4712f5243e0933886a2e0c03091f16481470b01acb62c9012a0bf1bcc52e91140c7644c571dcd12a4c42b4a4438c61c8b7320cc295063289041086408d01e0ae3fcb4230fd264f73d4943c0ef144a03a8e83986d274e137cdd368d8128d7350d21147f33c7b210cd0c0be1d0c931c7a30cc1138792f0bb2589b2e488208b32c4af2b05e2a86c29c62298a3168a11589e1209a070292545f10c8f0605b0f48b2285221c8520c801407d1f065050671d44b0c4700406e1182a1a4170cc0d0e83718c1b0d834038260f83f174600e4441700f07c5802c4108c4f04c2214c200302e0ac2c1244c0943211c1d108400f0190ec380d4150bc2d0a01109c240841e068160480202403010050280801c0600001
private def vertexC (k : ℕ) : ℕ :=
  if k = 0 then 0x2248c2278c62c8da2f8a61d7122b886258d60e8b95a8b6337254a8c9a7791ab8d1d4869f982608851af74a28785cb7059073a176d5b47b9ed7ddf66f5bc80ddb7d1b16c1897619d769fb779b6715a36a5a85cdf3815836edba5b2047f5eb7f9b876564651e579e165b5846f8e44797a5857782e0a7fde96918a746205d1bf88a0f73544878ee8411a8458d66dc286e2a81e2688e06659954f13b80a01549a059d8075a005a5147c5f087d5655dae73d41866188714b51dd37d52b4299f7a95e7b1246dd045e4be5be1584de67a14f40e124fd4063dcc4960d831504d5a2781e37bd384197e5e1fa64d995c1fc4390d6e53d3e5d77e1864999c5a0d0789f24cd106212371d8b4857d5391c6795b405dd47502575c64c9ac6b5583f9df5fddc42db358d923fcf5521d54a946695a63d1d04b58c50dca720f043dc3701546156b599766c91f609554c0fd28d3e6a9125c9453c929269a14dd7b65d09669984553a581914618e35cef2d8c53818736ce5309814d97c54d205d5715b91b3116a331655895f570ad535593f131360f8544d1400ae531494a0f3348ec421423a12e39c99260ea3a464389393552c3053433495250934447f34d2f4588037861365272d1222888a370bf3d8a73dca620c824651723913374912f10c2c1052187e1f4772210721cfa2847927cba13cab3249e32c9d1c47031cc61549b3ecce2e0592c8a92a047290f13b4eb258e638ce137c8d3688c194d6350901b0cf1acb52dcb916057328c81b8c3300bd2ec731a8622c4722cc691384c2bc842b0aa19ca51988b280751d0252706d23c970f485248380dc3f14c51140442247a1e0492045218c3e1805f1f07b0c076108261342e1bc2007c5a0c4680b42c1783b1742b150220a85c16c29068190602f1285609c48118450d4340cc0d08c4312c160c83a05441100140441003c3c0e4360481d0701b02828090210780c05c130240e02c080140401c060080300400
  else if k = 1 then 0x2288b62a86a178360980df38d5d67163470e366f6167ddbb6e2206c62287db66a61c6d6337d1ea8ca26856026ddb47f1ba7798a8c5eb82db98c1ce815d081d848be146758060dcf5ee117d9f07c579895fb71e198b99c7e5fa771ac7a5cb832187b567785a3665595615679d6b6060f549ef6b9615dd7052e2c7554952146516067fa08625437b18f6a1aa7d5c68ad3c8a5554ed7a6917c89da08921082a2384e1e86e124e9a2885ab4c9db4c5ee6c1c8875c94a9964a5bf799b2621bc51124805f26516e7957547da65919b5cd5d5717e72942465164560e735a14e513446047fd7277e0043d90439be7f5c07e112765666617464d825a9d84359a5b55e781714152c7a17654595589637695f5816c64991400fe791e33f5e2708fa4d1dd594f83dcf65314d75cf4751d33cdd27459f7318e3b4ea3a108395c4705b361ce3388e03795336daf6b53049cec35d68355a7695284bcd148d9e4950c33cce65ccc32cc93c0c5634ef37d8c62cc261978614bf5fd7d5bd222f4bc2e93e374b45a4b02b8ad2ad5b2915a55cfc3c5542895053d4e26d4a51cf23ed1b460995052e385403713f27cd64f4954e1373ad3645d3541ce94ccda34c8f4b4e64acd43648b4988a4852021d1e47483470b32a4b9468b730d14220924407e42d0a2a909318a831079261063209424d042810340871404bb31cb827874294ff1b0f91c8af39ca71d89c3d4653b8b525c63390b22c4c01805f3605d1705b348d0224c13345721482328841bc53144be1a47c1484e2d8701309d150a6128a12b07820446114a310c6a1f44d104402683d2583b0e091240362388d230330c43e218560b4752007b1fc500987a1a07712c730902a0806e1b41e1ac1d19c6606c581903c18819070610dc5e0ac2116823164160bc151542c0d4480502809c4f044490c8100d04707c44108390fc1a0e80f05c300b82904c0b094220600e024070480503404030060280800c0100800
  else if k = 2 then 0x2248a61d8c62c8ce2f8c2277c632886028d5f78b9d36ee36741e28adee74a108d1db6f60785da386596791a9819cf73a1e70609815da69d89839f886a13835d462a2a60ded6797b6d1796657770e088a1736a1d66d5b08b56c6ea208019c5c167775e65f5e864e1575622701546157c7a5b68720c57961719f478e0489a1f6122384a11641436adc8511ca67dd74f1b17e57483de16bd3b86d95895ef5f9b76e1dc7cdfd4d550711f26fdae51d5672d42851f582d4855d5a861266199b71dff491ec6818b7ed535ba166f1647956258dcd6398f5012d66a03829145a5a177dd1805104cd52481b979dde7f90e7f10c7e90b4d9c27d90a4adeb42597529f04193861d227a9044dd94645927615f581d95715d409a456558695ac555e0661804f5b240d1c3fcf552d6d515a66b546525c9731aa3b98d46919545c56f8e44796a595756cce0604fe4bcd84c4d7631125c52a3c4d23cda24859d341684957f455394054e3a13f4f8ed45cec47d883092c36d823e57a2f9785d9725bcea41d6b3316653d5b474ac535323eca33f4b443cd1278c7530f449c9a4a4c526541461163a5083ad1b39c973893a354e5301343509536892444dd34d304b8d638cdf365283e123228a22350520cab2a4c63d8c83c0b630d131fce12f10d2c0bf2247e2807c1e8c4214fa2bc7b1d4bd2cca71c500328aa324a82b8a62049b3f0ce1ccb91a8f71c09c290f23bc983989637891184dc2506623c803346d22ccf2ec58188592d45632c822948e304ba1acb82c8b71384d13c682c44b284492b49d1bc6e2306c1f49f1087611c90194640f08724c520e45e0d43b0d05a218880c084154380ac600f82a1dc791e0251d0241c84819c2f084440746908c1c0fc51068631703a17c54064281745b05c20058571182e09c1514c50048360b4111304a10422114320401310c400383d0dc0d0cc310b00c078290981f0281b0601401c0f0140802c04024060080300400
  else if k = 3 then 0x22c89e29886318ae348763076e33891ee8b9968bd3c82e328418a8d9f17ddce8d6025d1d387d7274a1983a154ea2384a11735bf52987711b36bd2b898e45b62578e205adb27a168621534350f69171859a2685847896a871826062d5419748d255f5e9679dd57a097ce03479c084d7879d518a96959193869d16d5bb716288361e741cf5112d7053f72d1a5960775e04569c364139851df709e069d335d58b6693d889147f60c751386a555694fe83cee791866c5456b61b42a187e1664dde65bd6e411c72f97c7fa175516176503539c95018d729aa67dd54d60a8020881a0541a017c9767ed367fd0c4897f661fc3e5fa771f9499f67d4d07ad7b7d1107c1ef7b5ec485ea6ddd84714f79501475944095b57dbd6b95951d32561e17790b6e5da645623d4ff4a9d66994955cf4521ab63141731c8638ea5f9c6615be6f1ba6e1b66d0c26c1ac28d2f3f099508956a146268f14a1a3681096759c66d99445955719235d8f4211930d1836d8947cde38183601205e9795dd735c1163596c1f96758d60574c753156360fb4c08a548ce20ca95354b349273c8e8315434f8ed25cec3992e190eb3553b448e324913300e2350da4d0df26d313bd174b0e129129289243e0b41fcba1c50032881324a546c8e41d15184dc2c10e330bd1f0bc2bca02c8802c4cf224b52dd052ec9e29cf62b06f2ac9c3dc55320d33f4fa164b321ccb11caa364f33c0963a4e73948d244dd3346d22cb63046623cd12e09f1e44f1d44c2b46e318c424cbf1ccb92147b220691ac571e872218762b8672a0a62406528462210302748c1b0981804e2505d0cc44170630d83f1dc6a1d0252081a0e03514c181f45810878124461a0221c04306c5e104561281e1682b144520f02e05c3d0a45f0ec2816c110804b0743a0c40f1500d140390582d1342f09048038260504508c131003e048370d0320282c0842a09c0c07c1c064150141001c080240302c020180400400
  else 0x2278b236876358ba32886335aa298bd818ad718c572442344b5828c1353913f891144e91e6f1e4685857d52685cee5058c7290a805d57be2a81a1f8215a6cdf25420c69e224750c8b5223416577df9701af86d885a5f4801d481583711984815156d025394f649e0829fd839c38556e40dde5b2255815d6f9f05adb284da34e11a63540721d07321250e237b1a2551067d9866a9c67e228862266d21c7f0f97f9046e94a8120d626204e4a33d4fb63e1e4ee1661c9a3fde186a1975d7542d1c2f9ea675236d936665738516357dff5f542846107060f771b07460b75a0981ded80e027899a6712140580681097e9707ed9b5fd95715f774db85f137769f37c5e37b90e7ad775bd5c7a5e8645e7775627999e7952b4c0d85312f3f1d24917a435db765d86b5a549d333c8d2534f14a18e73dce735cb7248071da8709bf6f5bb6e5b76d4926c5316b9ac564c36acc06a5296994b525a45499f5e58b65d761859665193399903a49646ceb3518a3747f3858459d7e5ed3d5e174598643bd6d22568591615784755cfd561565547c54c4f1bc5551cf352146514d625d4441c8e3c1174b8b64f8ed3693c370913948d454df4b134305131993239d19334e31b52a2bd252e4bb47c59204a819cad2a8f72611845894449112810f2e06b2fcb3414fa1c90815c7334469130a12f4a5270c61b8ae320cb275003288c3f8863e0cf1d0a63d8ac240f4310ec3a8e824ce2380de36cd90fcd7354d31107d33878210cc0c0b71c0c931cc5308772f0ba094491d8b52d0b2108b12c088208ab2a4a72905a2886827c7b2789b178990a4562545f14c8f0605b0f48b2284d21c8520c170cc0d0dc631f84b1e8791d414188221c4450c46c03c6a10026194280d834048480f850174600e4541700e06c580283a07c4a0a8521443c04c1e1381c0302e09c2c10c4608432104190ec380d4150bc2d0902b040230801d0681600c11008080180b0100901c0500001
def root : Chamber := (0,0,0)

def coord (i : Fin 3) (x : Chamber) : ℕ :=
  if i.val = 0 then x.1.val else if i.val = 1 then (coordB x).val else (coordC x).val

def code (x : Chamber) : ℕ := 9*x.1.val+3*x.2.1.val+x.2.2.val

private def slot (k : ℕ) : ℕ := if k < 6 then k else if k = 6 then 1 else if k = 7 then 2 else k-2
private def row (k : ℕ) (t : Fin 2835) : ℕ := ((rows (slot k)) >>> (18*t.val)) % 262144
private def turn (v : ℕ) (x : Fin 3) : Fin 3 :=
  ⟨(v%3 + (if v<3 then x.val else 3-x.val))%3, Nat.mod_lt _ (by decide)⟩
private def moveA (r : ℕ) : Fin 2835 := ⟨(r >>> 6)%2835, Nat.mod_lt _ (by decide)⟩
private def moveB (r : ℕ) := turn ((r >>> 3)%8)
private def moveC (r : ℕ) := turn (r%8)

def step (k : ℕ) (x : Chamber) : Chamber :=
  if k < 10 then
    let r := row k x.1
    (moveA r,moveB r x.2.1,moveC r x.2.2)
  else x

private def vertex (i : Fin 3) (k : Fin 5) (v : ℕ) : ℕ :=
  if i.val = 0 then (moveA (row k (Fin.ofNat 2835 v))).val
  else (((if i.val = 1 then vertexB else vertexC) k.val) >>> (10*v)) % 1024

private def bCode (r : ℕ) : Fin 8 := ⟨(r >>> 3)%8, Nat.mod_lt _ (by decide)⟩
private def cCode (r : ℕ) : Fin 8 := ⟨r%8, Nat.mod_lt _ (by decide)⟩
private def reverseCode (c : Fin 8) := if c.val<3 then (3-c.val)%3 else c.val
private theorem turn_inverse : ∀ c d : Fin 8, reverseCode c = d.val →
    ∀ i : Fin 3, turn d (turn c i) = i := by decide +kernel
private def good (t : Fin 2835) : Prop :=
  (∀ k : Fin 5,
    let r := row k t
    let q := row (k.val+5) (moveA r)
    moveA q = t ∧ reverseCode (bCode r) = (bCode q).val ∧
      reverseCode (cCode r) = (cCode q).val) ∧
  (∀ k : Fin 5, ∀ a : Fin 3,
    let r := row k t
    (coordB (moveA r,moveB r a,0)).val = vertex 1 k (coordB (t,a,0)) ∧
    (coordC (moveA r,0,moveC r a)).val = vertex 2 k (coordC (t,0,a)))
private instance goodDec (t : Fin 2835) : Decidable (good t) := by unfold good; infer_instance

private def range (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | s, n+1 => p s && range p (s+1) n

private theorem range_get {p : ℕ → Bool} {s n : ℕ} (h : range p s n = true)
    {j : ℕ} (hj : j<n) : p (s+j) = true := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa using ha
    | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih hb (j:=j) (by omega)

private def test (t : ℕ) := decide (good (Fin.ofNat 2835 t))
set_option maxRecDepth 16384 in
private theorem rowCheck0 : range test 0 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck1 : range test 35 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck2 : range test 70 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck3 : range test 105 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck4 : range test 140 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck5 : range test 175 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck6 : range test 210 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck7 : range test 245 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck8 : range test 280 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck9 : range test 315 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck10 : range test 350 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck11 : range test 385 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck12 : range test 420 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck13 : range test 455 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck14 : range test 490 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck15 : range test 525 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck16 : range test 560 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck17 : range test 595 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck18 : range test 630 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck19 : range test 665 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck20 : range test 700 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck21 : range test 735 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck22 : range test 770 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck23 : range test 805 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck24 : range test 840 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck25 : range test 875 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck26 : range test 910 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck27 : range test 945 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck28 : range test 980 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck29 : range test 1015 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck30 : range test 1050 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck31 : range test 1085 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck32 : range test 1120 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck33 : range test 1155 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck34 : range test 1190 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck35 : range test 1225 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck36 : range test 1260 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck37 : range test 1295 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck38 : range test 1330 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck39 : range test 1365 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck40 : range test 1400 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck41 : range test 1435 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck42 : range test 1470 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck43 : range test 1505 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck44 : range test 1540 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck45 : range test 1575 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck46 : range test 1610 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck47 : range test 1645 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck48 : range test 1680 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck49 : range test 1715 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck50 : range test 1750 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck51 : range test 1785 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck52 : range test 1820 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck53 : range test 1855 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck54 : range test 1890 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck55 : range test 1925 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck56 : range test 1960 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck57 : range test 1995 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck58 : range test 2030 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck59 : range test 2065 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck60 : range test 2100 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck61 : range test 2135 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck62 : range test 2170 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck63 : range test 2205 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck64 : range test 2240 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck65 : range test 2275 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck66 : range test 2310 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck67 : range test 2345 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck68 : range test 2380 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck69 : range test 2415 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck70 : range test 2450 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck71 : range test 2485 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck72 : range test 2520 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck73 : range test 2555 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck74 : range test 2590 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck75 : range test 2625 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck76 : range test 2660 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck77 : range test 2695 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck78 : range test 2730 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck79 : range test 2765 35 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem rowCheck80 : range test 2800 35 = true := by decide +kernel


private def GoodRange (s n : ℕ) : Prop :=
  ∀ t : Fin 2835, s ≤ t.val → t.val < s+n → good t

private theorem coverRange {s n : ℕ} (hc : range test s n = true) : GoodRange s n := by
  intro t ha hb
  have hh := range_get hc (j := t.val-s) (by omega)
  rw [show s+(t.val-s)=t.val by omega] at hh
  have hg : good (Fin.ofNat 2835 t.val) := of_decide_eq_true hh
  have hnat : Fin.ofNat 2835 t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  exact hnat ▸ hg

private theorem mergeRange {s a b : ℕ} (ha : GoodRange s a) (hb : GoodRange (s+a) b) :
    GoodRange s (a+b) := by
  intro t hst hend
  by_cases h : t.val < s+a
  · exact ha t hst h
  · exact hb t (by omega) (by omega)
private theorem rBlock0 : GoodRange 0 35 := (coverRange rowCheck0)
private theorem rBlock35 : GoodRange 35 35 := (coverRange rowCheck1)
private theorem rBlock70 : GoodRange 70 35 := (coverRange rowCheck2)
private theorem rBlock105 : GoodRange 105 35 := (coverRange rowCheck3)
private theorem rBlock140 : GoodRange 140 35 := (coverRange rowCheck4)
private theorem rBlock175 : GoodRange 175 35 := (coverRange rowCheck5)
private theorem rBlock210 : GoodRange 210 35 := (coverRange rowCheck6)
private theorem rBlock245 : GoodRange 245 35 := (coverRange rowCheck7)
private theorem rBlock280 : GoodRange 280 35 := (coverRange rowCheck8)
private theorem rBlock315 : GoodRange 315 35 := (coverRange rowCheck9)
private theorem rBlock350 : GoodRange 350 35 := (coverRange rowCheck10)
private theorem rBlock385 : GoodRange 385 35 := (coverRange rowCheck11)
private theorem rBlock420 : GoodRange 420 35 := (coverRange rowCheck12)
private theorem rBlock455 : GoodRange 455 35 := (coverRange rowCheck13)
private theorem rBlock490 : GoodRange 490 35 := (coverRange rowCheck14)
private theorem rBlock525 : GoodRange 525 35 := (coverRange rowCheck15)
private theorem rBlock560 : GoodRange 560 35 := (coverRange rowCheck16)
private theorem rBlock595 : GoodRange 595 35 := (coverRange rowCheck17)
private theorem rBlock630 : GoodRange 630 35 := (coverRange rowCheck18)
private theorem rBlock665 : GoodRange 665 35 := (coverRange rowCheck19)
private theorem rBlock700 : GoodRange 700 35 := (coverRange rowCheck20)
private theorem rBlock735 : GoodRange 735 35 := (coverRange rowCheck21)
private theorem rBlock770 : GoodRange 770 35 := (coverRange rowCheck22)
private theorem rBlock805 : GoodRange 805 35 := (coverRange rowCheck23)
private theorem rBlock840 : GoodRange 840 35 := (coverRange rowCheck24)
private theorem rBlock875 : GoodRange 875 35 := (coverRange rowCheck25)
private theorem rBlock910 : GoodRange 910 35 := (coverRange rowCheck26)
private theorem rBlock945 : GoodRange 945 35 := (coverRange rowCheck27)
private theorem rBlock980 : GoodRange 980 35 := (coverRange rowCheck28)
private theorem rBlock1015 : GoodRange 1015 35 := (coverRange rowCheck29)
private theorem rBlock1050 : GoodRange 1050 35 := (coverRange rowCheck30)
private theorem rBlock1085 : GoodRange 1085 35 := (coverRange rowCheck31)
private theorem rBlock1120 : GoodRange 1120 35 := (coverRange rowCheck32)
private theorem rBlock1155 : GoodRange 1155 35 := (coverRange rowCheck33)
private theorem rBlock1190 : GoodRange 1190 35 := (coverRange rowCheck34)
private theorem rBlock1225 : GoodRange 1225 35 := (coverRange rowCheck35)
private theorem rBlock1260 : GoodRange 1260 35 := (coverRange rowCheck36)
private theorem rBlock1295 : GoodRange 1295 35 := (coverRange rowCheck37)
private theorem rBlock1330 : GoodRange 1330 35 := (coverRange rowCheck38)
private theorem rBlock1365 : GoodRange 1365 35 := (coverRange rowCheck39)
private theorem rBlock1400 : GoodRange 1400 35 := (coverRange rowCheck40)
private theorem rBlock1435 : GoodRange 1435 35 := (coverRange rowCheck41)
private theorem rBlock1470 : GoodRange 1470 35 := (coverRange rowCheck42)
private theorem rBlock1505 : GoodRange 1505 35 := (coverRange rowCheck43)
private theorem rBlock1540 : GoodRange 1540 35 := (coverRange rowCheck44)
private theorem rBlock1575 : GoodRange 1575 35 := (coverRange rowCheck45)
private theorem rBlock1610 : GoodRange 1610 35 := (coverRange rowCheck46)
private theorem rBlock1645 : GoodRange 1645 35 := (coverRange rowCheck47)
private theorem rBlock1680 : GoodRange 1680 35 := (coverRange rowCheck48)
private theorem rBlock1715 : GoodRange 1715 35 := (coverRange rowCheck49)
private theorem rBlock1750 : GoodRange 1750 35 := (coverRange rowCheck50)
private theorem rBlock1785 : GoodRange 1785 35 := (coverRange rowCheck51)
private theorem rBlock1820 : GoodRange 1820 35 := (coverRange rowCheck52)
private theorem rBlock1855 : GoodRange 1855 35 := (coverRange rowCheck53)
private theorem rBlock1890 : GoodRange 1890 35 := (coverRange rowCheck54)
private theorem rBlock1925 : GoodRange 1925 35 := (coverRange rowCheck55)
private theorem rBlock1960 : GoodRange 1960 35 := (coverRange rowCheck56)
private theorem rBlock1995 : GoodRange 1995 35 := (coverRange rowCheck57)
private theorem rBlock2030 : GoodRange 2030 35 := (coverRange rowCheck58)
private theorem rBlock2065 : GoodRange 2065 35 := (coverRange rowCheck59)
private theorem rBlock2100 : GoodRange 2100 35 := (coverRange rowCheck60)
private theorem rBlock2135 : GoodRange 2135 35 := (coverRange rowCheck61)
private theorem rBlock2170 : GoodRange 2170 35 := (coverRange rowCheck62)
private theorem rBlock2205 : GoodRange 2205 35 := (coverRange rowCheck63)
private theorem rBlock2240 : GoodRange 2240 35 := (coverRange rowCheck64)
private theorem rBlock2275 : GoodRange 2275 35 := (coverRange rowCheck65)
private theorem rBlock2310 : GoodRange 2310 35 := (coverRange rowCheck66)
private theorem rBlock2345 : GoodRange 2345 35 := (coverRange rowCheck67)
private theorem rBlock2380 : GoodRange 2380 35 := (coverRange rowCheck68)
private theorem rBlock2415 : GoodRange 2415 35 := (coverRange rowCheck69)
private theorem rBlock2450 : GoodRange 2450 35 := (coverRange rowCheck70)
private theorem rBlock2485 : GoodRange 2485 35 := (coverRange rowCheck71)
private theorem rBlock2520 : GoodRange 2520 35 := (coverRange rowCheck72)
private theorem rBlock2555 : GoodRange 2555 35 := (coverRange rowCheck73)
private theorem rBlock2590 : GoodRange 2590 35 := (coverRange rowCheck74)
private theorem rBlock2625 : GoodRange 2625 35 := (coverRange rowCheck75)
private theorem rBlock2660 : GoodRange 2660 35 := (coverRange rowCheck76)
private theorem rBlock2695 : GoodRange 2695 35 := (coverRange rowCheck77)
private theorem rBlock2730 : GoodRange 2730 35 := (coverRange rowCheck78)
private theorem rBlock2765 : GoodRange 2765 35 := (coverRange rowCheck79)
private theorem rBlock2800 : GoodRange 2800 35 := (coverRange rowCheck80)
private theorem covered0_70 : GoodRange 0 70 := mergeRange (a:=35) (b:=35) rBlock0 rBlock35
private theorem covered70_70 : GoodRange 70 70 := mergeRange (a:=35) (b:=35) rBlock70 rBlock105
private theorem covered140_70 : GoodRange 140 70 := mergeRange (a:=35) (b:=35) rBlock140 rBlock175
private theorem covered210_70 : GoodRange 210 70 := mergeRange (a:=35) (b:=35) rBlock210 rBlock245
private theorem covered280_70 : GoodRange 280 70 := mergeRange (a:=35) (b:=35) rBlock280 rBlock315
private theorem covered350_70 : GoodRange 350 70 := mergeRange (a:=35) (b:=35) rBlock350 rBlock385
private theorem covered420_70 : GoodRange 420 70 := mergeRange (a:=35) (b:=35) rBlock420 rBlock455
private theorem covered490_70 : GoodRange 490 70 := mergeRange (a:=35) (b:=35) rBlock490 rBlock525
private theorem covered560_70 : GoodRange 560 70 := mergeRange (a:=35) (b:=35) rBlock560 rBlock595
private theorem covered630_70 : GoodRange 630 70 := mergeRange (a:=35) (b:=35) rBlock630 rBlock665
private theorem covered700_70 : GoodRange 700 70 := mergeRange (a:=35) (b:=35) rBlock700 rBlock735
private theorem covered770_70 : GoodRange 770 70 := mergeRange (a:=35) (b:=35) rBlock770 rBlock805
private theorem covered840_70 : GoodRange 840 70 := mergeRange (a:=35) (b:=35) rBlock840 rBlock875
private theorem covered910_70 : GoodRange 910 70 := mergeRange (a:=35) (b:=35) rBlock910 rBlock945
private theorem covered980_70 : GoodRange 980 70 := mergeRange (a:=35) (b:=35) rBlock980 rBlock1015
private theorem covered1050_70 : GoodRange 1050 70 := mergeRange (a:=35) (b:=35) rBlock1050 rBlock1085
private theorem covered1120_70 : GoodRange 1120 70 := mergeRange (a:=35) (b:=35) rBlock1120 rBlock1155
private theorem covered1190_70 : GoodRange 1190 70 := mergeRange (a:=35) (b:=35) rBlock1190 rBlock1225
private theorem covered1260_70 : GoodRange 1260 70 := mergeRange (a:=35) (b:=35) rBlock1260 rBlock1295
private theorem covered1330_70 : GoodRange 1330 70 := mergeRange (a:=35) (b:=35) rBlock1330 rBlock1365
private theorem covered1400_70 : GoodRange 1400 70 := mergeRange (a:=35) (b:=35) rBlock1400 rBlock1435
private theorem covered1470_70 : GoodRange 1470 70 := mergeRange (a:=35) (b:=35) rBlock1470 rBlock1505
private theorem covered1540_70 : GoodRange 1540 70 := mergeRange (a:=35) (b:=35) rBlock1540 rBlock1575
private theorem covered1610_70 : GoodRange 1610 70 := mergeRange (a:=35) (b:=35) rBlock1610 rBlock1645
private theorem covered1680_70 : GoodRange 1680 70 := mergeRange (a:=35) (b:=35) rBlock1680 rBlock1715
private theorem covered1750_70 : GoodRange 1750 70 := mergeRange (a:=35) (b:=35) rBlock1750 rBlock1785
private theorem covered1820_70 : GoodRange 1820 70 := mergeRange (a:=35) (b:=35) rBlock1820 rBlock1855
private theorem covered1890_70 : GoodRange 1890 70 := mergeRange (a:=35) (b:=35) rBlock1890 rBlock1925
private theorem covered1960_70 : GoodRange 1960 70 := mergeRange (a:=35) (b:=35) rBlock1960 rBlock1995
private theorem covered2030_70 : GoodRange 2030 70 := mergeRange (a:=35) (b:=35) rBlock2030 rBlock2065
private theorem covered2100_70 : GoodRange 2100 70 := mergeRange (a:=35) (b:=35) rBlock2100 rBlock2135
private theorem covered2170_70 : GoodRange 2170 70 := mergeRange (a:=35) (b:=35) rBlock2170 rBlock2205
private theorem covered2240_70 : GoodRange 2240 70 := mergeRange (a:=35) (b:=35) rBlock2240 rBlock2275
private theorem covered2310_70 : GoodRange 2310 70 := mergeRange (a:=35) (b:=35) rBlock2310 rBlock2345
private theorem covered2380_70 : GoodRange 2380 70 := mergeRange (a:=35) (b:=35) rBlock2380 rBlock2415
private theorem covered2450_70 : GoodRange 2450 70 := mergeRange (a:=35) (b:=35) rBlock2450 rBlock2485
private theorem covered2520_70 : GoodRange 2520 70 := mergeRange (a:=35) (b:=35) rBlock2520 rBlock2555
private theorem covered2590_70 : GoodRange 2590 70 := mergeRange (a:=35) (b:=35) rBlock2590 rBlock2625
private theorem covered2660_70 : GoodRange 2660 70 := mergeRange (a:=35) (b:=35) rBlock2660 rBlock2695
private theorem covered2730_70 : GoodRange 2730 70 := mergeRange (a:=35) (b:=35) rBlock2730 rBlock2765
private theorem covered0_140 : GoodRange 0 140 := mergeRange (a:=70) (b:=70) covered0_70 covered70_70
private theorem covered140_140 : GoodRange 140 140 := mergeRange (a:=70) (b:=70) covered140_70 covered210_70
private theorem covered280_140 : GoodRange 280 140 := mergeRange (a:=70) (b:=70) covered280_70 covered350_70
private theorem covered420_140 : GoodRange 420 140 := mergeRange (a:=70) (b:=70) covered420_70 covered490_70
private theorem covered560_140 : GoodRange 560 140 := mergeRange (a:=70) (b:=70) covered560_70 covered630_70
private theorem covered700_140 : GoodRange 700 140 := mergeRange (a:=70) (b:=70) covered700_70 covered770_70
private theorem covered840_140 : GoodRange 840 140 := mergeRange (a:=70) (b:=70) covered840_70 covered910_70
private theorem covered980_140 : GoodRange 980 140 := mergeRange (a:=70) (b:=70) covered980_70 covered1050_70
private theorem covered1120_140 : GoodRange 1120 140 := mergeRange (a:=70) (b:=70) covered1120_70 covered1190_70
private theorem covered1260_140 : GoodRange 1260 140 := mergeRange (a:=70) (b:=70) covered1260_70 covered1330_70
private theorem covered1400_140 : GoodRange 1400 140 := mergeRange (a:=70) (b:=70) covered1400_70 covered1470_70
private theorem covered1540_140 : GoodRange 1540 140 := mergeRange (a:=70) (b:=70) covered1540_70 covered1610_70
private theorem covered1680_140 : GoodRange 1680 140 := mergeRange (a:=70) (b:=70) covered1680_70 covered1750_70
private theorem covered1820_140 : GoodRange 1820 140 := mergeRange (a:=70) (b:=70) covered1820_70 covered1890_70
private theorem covered1960_140 : GoodRange 1960 140 := mergeRange (a:=70) (b:=70) covered1960_70 covered2030_70
private theorem covered2100_140 : GoodRange 2100 140 := mergeRange (a:=70) (b:=70) covered2100_70 covered2170_70
private theorem covered2240_140 : GoodRange 2240 140 := mergeRange (a:=70) (b:=70) covered2240_70 covered2310_70
private theorem covered2380_140 : GoodRange 2380 140 := mergeRange (a:=70) (b:=70) covered2380_70 covered2450_70
private theorem covered2520_140 : GoodRange 2520 140 := mergeRange (a:=70) (b:=70) covered2520_70 covered2590_70
private theorem covered2660_140 : GoodRange 2660 140 := mergeRange (a:=70) (b:=70) covered2660_70 covered2730_70
private theorem covered0_280 : GoodRange 0 280 := mergeRange (a:=140) (b:=140) covered0_140 covered140_140
private theorem covered280_280 : GoodRange 280 280 := mergeRange (a:=140) (b:=140) covered280_140 covered420_140
private theorem covered560_280 : GoodRange 560 280 := mergeRange (a:=140) (b:=140) covered560_140 covered700_140
private theorem covered840_280 : GoodRange 840 280 := mergeRange (a:=140) (b:=140) covered840_140 covered980_140
private theorem covered1120_280 : GoodRange 1120 280 := mergeRange (a:=140) (b:=140) covered1120_140 covered1260_140
private theorem covered1400_280 : GoodRange 1400 280 := mergeRange (a:=140) (b:=140) covered1400_140 covered1540_140
private theorem covered1680_280 : GoodRange 1680 280 := mergeRange (a:=140) (b:=140) covered1680_140 covered1820_140
private theorem covered1960_280 : GoodRange 1960 280 := mergeRange (a:=140) (b:=140) covered1960_140 covered2100_140
private theorem covered2240_280 : GoodRange 2240 280 := mergeRange (a:=140) (b:=140) covered2240_140 covered2380_140
private theorem covered2520_280 : GoodRange 2520 280 := mergeRange (a:=140) (b:=140) covered2520_140 covered2660_140
private theorem covered0_560 : GoodRange 0 560 := mergeRange (a:=280) (b:=280) covered0_280 covered280_280
private theorem covered560_560 : GoodRange 560 560 := mergeRange (a:=280) (b:=280) covered560_280 covered840_280
private theorem covered1120_560 : GoodRange 1120 560 := mergeRange (a:=280) (b:=280) covered1120_280 covered1400_280
private theorem covered1680_560 : GoodRange 1680 560 := mergeRange (a:=280) (b:=280) covered1680_280 covered1960_280
private theorem covered2240_560 : GoodRange 2240 560 := mergeRange (a:=280) (b:=280) covered2240_280 covered2520_280
private theorem covered0_1120 : GoodRange 0 1120 := mergeRange (a:=560) (b:=560) covered0_560 covered560_560
private theorem covered1120_1120 : GoodRange 1120 1120 := mergeRange (a:=560) (b:=560) covered1120_560 covered1680_560
private theorem covered2240_595 : GoodRange 2240 595 := mergeRange (a:=560) (b:=35) covered2240_560 rBlock2800
private theorem covered0_2240 : GoodRange 0 2240 := mergeRange (a:=1120) (b:=1120) covered0_1120 covered1120_1120
private theorem covered0_2835 : GoodRange 0 2835 := mergeRange (a:=2240) (b:=595) covered0_2240 covered2240_595
private theorem good_all (t : Fin 2835) : good t := covered0_2835 t (Nat.zero_le _) t.isLt

private theorem step_eq {k : ℕ} (hk : k < 10) (x : Chamber) :
    step k x = (moveA (row k x.1), moveB (row k x.1) x.2.1, moveC (row k x.1) x.2.2) :=
  if_pos hk

theorem fwdInv (k : Fin 5) (x : Chamber) : step (k.val+5) (step k.val x) = x := by
  rcases x with ⟨t,b,c⟩
  rw [step_eq (show k.val+5 < 10 by omega),step_eq (show k.val < 10 by omega)]
  have h := (good_all t).1 k
  exact Prod.ext h.1 (Prod.ext (turn_inverse _ _ h.2.1 b) (turn_inverse _ _ h.2.2 c))

theorem invFwd (k : Fin 5) (x : Chamber) : step k.val (step (k.val+5) x) = x := by
  have h : Function.LeftInverse (step (k.val+5)) (step k.val) := fwdInv k
  obtain ⟨y, rfl⟩ := Finite.surjective_of_injective h.injective x
  rw [h y]

abbrev G := BooleanGenerated.tableGroup step fwdInv invFwd

theorem realize (k : ℕ) : ∃ g : G, ∀ x, step k x = g • x :=
  BooleanGenerated.table_realizes_all step fwdInv invFwd (fun n hn x => if_neg (by omega)) k

theorem preserves : BooleanPrincipal.Preserves coord G := by
  apply BooleanGenerated.preserves_of_coordMoves (BooleanGenerated.tableAction step fwdInv invFwd)
    coord vertex
  intro i k x
  change coord i (step k.val x) = vertex i k (coord i x)
  rcases x with ⟨t,b,c⟩
  rw [step_eq (show k.val < 10 by omega)]
  fin_cases i
  · change (moveA (row k t)).val = (moveA (row k (Fin.ofNat 2835 t.val))).val
    simp
  · exact ((good_all t).2 k b).1
  · exact ((good_all t).2 k c).2

end U43Action


namespace U43Witness

open U43Cert BooleanOrbitPaths

private def repTable (r : Nat) : Nat :=
  let k := r / 32
  let v := if k = 0 then 0xff61fc807401270028001834985580894110402f808500301098072839f06e407cc15182250414070801880e1003e0168002002d002c006c0048000 else
    if k = 1 then 0x1706243479c8f151c8c38946c00d4a1a5e33c05f78cc3193e31a462701c904e208a410780020042303c5e3880816b62b745480a71141c27a84bf08a6 else
    if k = 2 then 0x89010b407383a60422071c00e8033107e4cf4a51938c18ec4dc4303932925f8486c5cf8a6423704654862908120dc41648088fc91f803e4c7b306df else
    if k = 3 then 0x3ea00bd34495704c92965452d25714a407ba4fef1f803cae7938e8e13361bbc71a0c5297bb2eb05a6cb37164a2c4c5634a9e037703e20aa026a844e else
    if k = 4 then 0x2cea4f95d4fba7b616ed564f7f39fa2fdee038714b7e66f72d7e12cc996668e8cfdd986aa576166bffca1c8ae11304157440007f90f86038c1d20379 else
    if k = 5 then 0x8f645ff4eb63817800cafa8b3c8a9214f043284c18c6e18aa30585e608060fec22aa1bd430580864c9e0c4c0a120bb00edffe3fa37ddef331e2710a5 else
    if k = 6 then 0x8092d4e0e902f962c5a5fa9bf53aa126f2e319c08144383b3374669f316678e130565fe30979738b50134ecb3c95f49b9254f4a6e942926edd6db53b else
    if k = 7 then 0x1694eec2ce6b88823ba9576c969effad431e9eaf82c617524aef2aa6d517937855f9aefafeb302d5091166d38931a344313381a2b2ca53c25ece3897 else
    if k = 8 then 0x1a7222c149fa8a1044e114224cc3ce2f84550d3285e9676e0f1d684707da111c132c8390cca1e3455046a88c70272831d09bc0cf718a43dac6998b60 else
    0x110c4009519
  (v >>> (15*(r%32))) % (2^15)

private def transTable (r : Nat) : Nat :=
  let k := r / 32
  let v := if k = 0 then 0x8a09900a000000005050480500000000228248282000000011414214100000000a09900a08000000045048050400000000228248280000000011414214000000000a09900a0000000004504805000000000282482820000000014142141000000000a0900a080000000050490500000000000028322800000000141421400000000000a0920a00000000005064500000000000282842800000000014120140000000000a0a0a00000000000050505000000000002282820000000000011414000000000000a0a0800000000000050500000000000002282000000000000011400000000000000a08000000000000005000000000000000200000000000000001 else
    if k = 1 then 0xa0920c8a0000000050508645000000002826828428000000141241421400000000a0c8948a000000050508508500000000282825228000000141913201400000008a0c8900a00000000505064850000000282482802800000014142140140000000a0a0948a0000000050504c8050000000228282402800000014141241410000000a0810a0a080000005048050504000000282828428200000011413201410000000a0a0900a080000005050490500000000282482828000000014142141400000000a0a0a10a0000000005050490500000000282482828000000014142141400000000a0810a0a0000000050480505000000002828284280000000141912014 else
    if k = 2 then 0x8a0900a0a080000050490508504000000283225228200000141421421410000000a0a0c90a0800000050504a4504000002828264028200000114141201410000000a0920c80a00000005050864050000002824824828000000114124141400000008a0a10a0a00000005050485050000000002824832280000000141421914000000a0920a10a000000050508508500000000282482682800000014142134140000000a0c80c90a000000050490490500000000283232428000000114124141400000008a0a10a0a000000050504850500000002830402828000000141320141400000008a0900a0a0000000505064850000000028248208280000001414210414 else
    if k = 3 then 0xa0c8a10a080000450504c8050400002828248282800000141414214140000008a0a090a0a00000050504805050000000022824832280000001141421914000008a0920a10a000000050504905050000002828284282800000114141214140000008a09900a0a00000050504805050000002828432428000000114124191400000008a0a10c8a000000045049050850000000282482522800000114191320140000000a09a0c90a0000000050644905000000028284324280000001418414214000000a0920948a000000005064508500000002282826402800000141241241410000000a0c8c90a08000005050485050400000283040282820000014132014141 else
    if k = 4 then 0xa0c8c90a0a0000005050485050500000282832428028000011414142141400000a0820a10a0a0000050504a44105000002828324282800000141414121414000000a0a0948a0a0000005050648505000002828252280280000141413201414000008a0a0900a0a000005050490410500000282824832280000014141421914000000a0a0920a10a000005049050508500000282842828428000014141421421400000a0a0810a10a000005050480508500000282824828028000014141241414100000a0a0a10a0a08000045050485050400002282640282820000141412014141000008a0920a10a08000000506449050400000282843242820000014124129141 else
    if k = 5 then 0xa0920a0c90a000005050850648500002832248280282000014184142141400000a0a0a10c90a000050490504a4500000282842825228000014124141241410000a0a10a0920a0800005064648505040002828282428282000141413201414100008a0a0900a0a080005050490508504000282482828428200014142141421410000a0a0810a10a08000505048050850400028248282482800001414214124140000000a0c8c90a0a0000504905085050000028282824282800000141419241414000000a0a0920c8a00000050505086450000282824828428000014124141421400000a0a10a0a10a00000050490504905000002828428248280000141241241414 else
    if k = 6 then 0xa00a0920c8a0000000506464864500000282832426828000140141421914000000a09c8948c8a00000050644a464500000282825232280000014191320141400000a0a0c90c8a00000050504a44d050000028323040282800014124134142140000a0a109a0a10a00005005049050850000228248282842800012919129191410000a00a10a0a10a000050648504a4500000282824282842800001412914142140000a0a0c90948a000005049041050850000028248322522800001414219129140000a0a0c90a10a000004505040850850000028283242842800014124140142140000a0a10a00a10a0000450504805085000002824828252280000141421412914 else
    if k = 7 then 0xa0a10c20c90a00005065449064850002282842824828000014124191921400000a0a10c8c90a000045049050850500002824828242828000001419192191400008a0920a0a10a000004a4644a464500002828242828428000014124191291400000a0a10c8948a000005049064064850000228284282482800014014214124140000a0c90a0c90a000000504a450490500000283242824828000014124191921400000a0a10c8c90a00005064c85064850000272322482828200014124141214140000a0c80a10a0a08000450504c805050000282482832428000014142141921400000a0c20a10a0a08000505050864850000002832032432280000141341921914 else
    if k = 8 then 0xc8c90a0c8920a00504a464410508500232284283224828114132014141201400c8a10a0c8920a08504c805050480504003228428322482801413201414120140008a0c89900a0a0800450646080505040228282428284282001141241412141400008a0c89900a0a0000450646080505000228282428284280014120141912014000a0810a0a0900a0005048050504805000228284282482820014142145192141000a0920a090a0a0800450504c8050504000283226402828200014191820141410008a0920a0a10a0800004a4644a46450002828242828428200014141921291410008a0a0810a10a08005049050050850400228282402842820001414142192141 else
    0x464508506449050628264028282402820191421901414214
  (v >>> (65*(r%32))) % (2^65)

private def pathTable (r : Nat) : Nat :=
  let k := r / 32
  let v := if k = 0 then 0x10d380000003187000000000008000000000100000002e3000000000c60000622007a000084e48880000310711000006221c4000000058da000000011b400000504d4800000109a9000001333c0000000667800001708c61000006118c2000001533c00000006678000000484d4800000109a900005830e0600001061c0c00000018d3000000021c6000000000008000000000100000002c38000000008700000000000800000000010000000009000000000020000000000080000000001000141e99e0000043d33c000009843840000030870800000002e3000000000c600000104298000003148d4000109c70a0000208610400000000b8c00000000318000000a0e3000000021c60000000000080000000001000000005800000000010000000000008000000000100000010cb8000000318700000000b8c0000000031800000468810000008c03c000041d1c680000831e8d000000002c380000000087000040211680000119e998000023440e0000008318300000000b0e0000000021c0000000000200000000004000000632c0000000871800000002c3800000000870000010f4680000033309c000109871e80018e24d4c00000000b080000000021000018832e6000151065cc001982066880004160b208000006288200000084f0c0000018d07a00000213998000199c61a00013338c3400000000b08000000002100000043d1a000000861cc00006331420000414c68d00000058000000000100000000660cb880006348109800010a32e2000021a04260000000018c0000000171800000468c300000084e66000040cc34000043410650000005800000000010000000000000008000000000100000090e3000000021c60000000016000000000040000c6032e6000032206600002468cb9800008d19730000000189e0000001713c0002a3c0c4c0000c78189800018e1643000198329c400000006460000000400000000008050000000030b200000004020000000082c80000040410000000c882000000a0d2660000021a4cc000000120a800000004150000011a6680000004340000002a3d99000000c7b3200000004c280000000185000000427a2000000100260010e16768c003338cb0d000018c166300013182cc600000005c4800000001890000000140a00000000414000000009040000000020800000000002000000000040000141a2e0000004345c00000090cb8000000219700000005c4800000001890000005468b00000018d160000002632c0000000c65800000016128000000042530861a2c304410c345860810430cb0c10308619618200000000b04000000002080000000000200000000004000000000080000000001000000000b0000000000200000000000800000000010000000000200000000004000000000080000000001 else
    if k = 1 then 0x233c028000064730000000131e2c00000063c5800002c60460000008c08c00000809e2000001874d08000021919900002004c34000000061480000005c290000000c9318000001188000000121a2e0000004345c000004205a800000cc0c4000000230180000028603000011b0c1200000426594000001063840000160c708000000c9118000001070000000121e2e00000043c5c000004205e80000087a60000043410680000cce699c00018c66a30000213d3460000000460800000008430000004265a80000504cb500000c31828000002138c8000033618380000438a240000404598c0000c60bd0c00010630e1000021c2d0000000000b060000000020c0000001411800000004230000610598400008533c0c00018a6866000030830a4000001401d2000000403a4000004399a000000ccd070000087b32a0000189a0d0000004009e0000008cd4600000103300000003246a40000000061000000005c200000030e9200000040088000031a2f1000004105a2000001858d2000002028c800000010cb8000001419700000cc024c000018f6910000021a1b380000434a670003210a284000642c100800084d4608000191a9a1600000000b060000000020c000000140a800000004150000085086a0000109c2140001010734800030c933500000032220000002a4440000020a7b38000062888c00004301460000010e241c000000150a0000000061400000c8ce000000020c60c0001934610000020c20ed0000000542800000001850000031031a000006260c4000064d1840000082004d0000000c888000000a9110000008cf4780000198231000000628460000041713400000000028000000000080000000000200000000004000000000080000000001000a8c072300003180e4600000000c440000000988800002c0c61800000818c300000c31838000018f69100000043080000004861000000086832a000019a221000000018cb0000001519600000866178000010c6c34000030b09900000617a3200000c664680000a8cc8d0000031340680000082d4d00000c7b32800000214234000004399a000000ccd0700000c4f38e000010c34f000000000418000000058300004688028000084e32d0000021a381000006185a300000b8819800000310330000000805800000019199000066664440000c4402d00000001852000000170a400004265c680000ccc32f4000031a2d200000410594000008da28c00000234214000107491a000020a92340000085182a0000105461400000017360000000066c00004152468000083a48d0000021460a8000041518500000005c4800000001890000000c85c800000101900000630f49800008664918000000108e8000001611d00004332444000086310800000308711000006221c20000000584a00000001094 else
    if k = 2 then 0x150a000000006140000000467a0000000ccd0000020c2368000042508300000c3134800000318718000004260100000484c0200000cc1288000010e241c00002a6062000000cc0c40000000483a000000010740000203da380000438907000054d1448000019a28900000064cd0000004c99a000000106384000019998900000233d1e000006261350000010e6680000033341c0000231673800006168340000000432e0000005065c00000404c3000006218cc0000010e1180000031421c000000c888000000a91100000418c3840000c41c60c00000002c180000000083000000050460000000108c000000189a000000020b300000c20c48000019b0308000000c870000000a90e00000019333200000313c1c00000460ce8000058c19d0000082e69a0000031984000012066a28000040cd4500000c51178000019a2854000190a60300002310ccc000046723480000ccc18d0000000b061000000020c200000000184000000015080000063843000000820330000011818c000018c2518000030bd22000006601320000010c34000000213d180000046042000000cd0c5000064783880000105e2d0000004065c800004060c2000008236780000b046cf000018f6002000030b38220000000639200000008018000031a4d10000008d08500000151964000000632c80000200693000006349c900000cd31780000020699800000430c30000050618600000ccd00c000018e4cd00000208cd2000032300c4000066718680000c8cc380000191c2f00000236723c00000185a8800000210c10000020bd3300000404f4500000131a2c00000063458000030b41e0000066783c000008c00c00000100a680000031e8c200000668c26000000001840000000170800000668420000008cd460000082f02c000003232c00000001052800000160a5000063d184c000084c209800010e699a00003334107000000046080000000843000000010c0000000032470000630a46400008c033300000000041800000005830000002015200000213d18000031341a8000046733c0000011818a000018c25180000008054800000a00a900000c39a4c0000118c30c00017184a30000063094600000c70c38000018f49300000008659000000020600000082c018000011800c800082d4cc6000198191c200033300688000620d04c000000002e1000000000c200020b3330800062910630000ccc01a20001883413000000005c4800000001890000a8c072300003180e460000000082a0000000905400002e4381000000c8702000008ce320000010c34f00000008c19000000185c50000080a38800000330310000006265a00000544cb40000002039a0000024073400003342d20000066cc8400000152140000000642800000040458000000c8ce900000105a9a00001846d08 else
    if k = 3 then 0x33071a0000063c33d00000c2c6600000191a8c80000231673800004389070000000626800000008064000000121280000000425000062181400000c41068000018866a2000004284020000438986800008603cf000018cc2300000202514c00000860b040000c4c18f0000190872200002080a2400000b8a3180000031463000018621a30000218c0660000646624c0000c4e38500000214d8680000631b4600004241cd80000809a9b000000010c300000018c8600000b1821800000230430000021461e800004351340000082e2720000101e0cc000030e6530000063094600000a9b32c000003366580001034643000004118c300000c73660000018c25180000219402000000871870000082991800009053230000023448280000630946000001093c0000003227b400018466a1000031c29c4000058321980000106433000000624d4800000819a40000406832800008086658000198c61e0000046864200004230b0c000084e3018000020e6138000043d1a300000c40108000018c6d180000008074800000cce4400031800c8c0006330cd18000000b8cb0000000319600000821cd8000018906080008418ce200010a3c18400000000b000000000020000002a30e3000000c61c600000ccd48c000018c0cd0000000821e000000b043c0000426a168000019a221000000013110000000062200000c8d20c0000030c2080001863001000021269460000084083a000010d44d0000030b2930000063094600000c4e3980000021c61c000004101a000004820340000085121a000018c25180000210482000004292350000000404000000048080000004621e0000058c43c0000429884e000087a1414000004399a00000010d27000066214380000c442850000030b1860000008ccb500000c910cc00001093040000021045e8000046081400000141966000000432cc0000324693800004349800000084116a0000032209c000005040200000010804000008ccb28000085197100000043c0a00000587814000000201d2000002803a4000006319a8000008cd460000018a33800000310330000020b45a000004065300000428cb880000c999680000021e05200002c3c0a40000660181a0000852303400000628ce0000046199c0000087b33a000003143140000064843800000c843900000030c720000004349c0000061006000000c400200000a8c38c0000031871800002018660000062988c00000199c280000021185000010300c2000021cd9a400000cc1c680000109a89800002362cb800004389070000430cc28000086038d0000030a7330000063419400000c43698000018e2050000004006300000080630000000208600000006349800000419228000008d24300000c8e18c000018e42c00000001040000000031960000082180a000011a4640 else
    if k = 4 then 0x647a18000008213000000105a680000030b4f400000081880000008c10c00000a9a108000003342100000334282000000c281400000860c68000018f4d0c0000283063800000860c70000098c38c0000031871800002e38c3000000c71860000002866a00000008cd400000469128000008480500000c3211a000010a100800003220638000043066000006219a880000865e0500000066842000005cd084000040058040000c641d240000233846000006284350000087266000008c18690000020b00a80000419b420000084c02c0000c8a333000002e28c6000000c518c00000a0819a0000021033400002344e20000008382300000863078000010d0408000020687000000633182000001093c00000030c20800002032068000042864200000c70b200000190b2180000066cd4800000819a400000c8cc880000106431000000631a1000006331820000010f048000002028c800018e68d20000043988700004168268000084d04d00008612899000119e1b4600000b0460800000208c10000000141280000000425000000326c000000264d8000000002e3000000000c60000081a10c000018415080001088ccb00003196a1d00000100c64000016018c800000010cb000000020c2000000040200000000c86400002c60860000008c10c0000011a10a00000330310000006179a8000008699400000020140000002304300000008cca000000106490000002632c0000000c65800002c0c0300000081806000001063040000020870800083a38e2000021471c400000191a840000030c408000c2d42e200002104610000064600ce000086a48c0000188830a000006465300000000427a000000504f400000614ca000004c2994000008d1478000010d20d000010f0c1e00003138a2700033399864000610d431800000016310000000046200006320c2c00008cc619800082c3d1e8001063c08700000005844000000010880000043c12000000c61c60000010839a00001210734000004106180000644d420000002a2780000000c4f00000062012000000cda4c000008201880000198190c00002828468000008508d00000105e600000120bcc000019b421200002038d1700000cd31080000c60b31800000010180000001203000000c3102c00000230430000000109a80000003334000000009840000000030800011a28548000234d1e9000000054d8000000019b000000081b48000009036900000000b0e0000000021c0000008603000000a0c060000644e24c0000870b318000020220b00002c0441600000a0932e0000021265c00019106638000061870200000863672000010e241c00002146a380000410c800000010861800001210c3000003104a600000081b1900000a8c38c00000318718000187351a0000333199c00000cc3688000010e241c else
    if k = 5 then 0x2a48c0000000c9180000009003920000020072400010991a20000234c1440000010c18e0000141831c00003210e180000410e100000011a30a000018c285800018802e200000414ca70000000098c00000000318000020b0638000043063300006173688000086a60300000324c400000008661900004105986000410e42900000041019000000c2e43000009070c60000020e18c000000c9b0000000b936000006189e04000428d17100000218da380000460066000001883980000184385000080c6858000185060c4000313403c0000418e4c40000000c8a60000001886000000a00b320000020166400000642c800000648e3d00000cd810e000018a48d40000321c0a0000063c13c000000326c000000264d800000203930000004388c2000063063280000c8d461000000430a380000080c300000082c22c000018c02d000000668c2000004209840000010839a000010d3888000031e6110000008c0c60000430cb8e000410628c8000000130a0000000061400000000b0e0000000021c0000000281000000000820000466a668000084d44d00214980d2200410a6d1020000002a2780000000c4f0000032444000002102f0400000ccce1a000010a22d000000018cb0000001519600000118b860000023330c000023421e0000008310300000006460000000548c0000030c88600000629802000008734380000100cd1800000015360000000066c000008231860000190878000000002c380000000087000000054480000000189000003215138000043c31000000000b0e0000000021c00002838c380000087187000001043040000120860800002128e1000030c20a40000610c3980000851c710000033491a00000667244000042708080000c326910000000030a00000002a140000414ccc00000801c60000019a32c2000030b0e32000001893480000151269000000019100000001322000000160152000000402a400002142a3000006168b40000000010e0000000121c00010c26a30000311841c00020c78308000428f0610000c2d0da300010e6213200000000b0000000000200000151466600000628ccc00000850c48000011817100001913c1200003242f4c0000000542800000001850000119c4020000324201c00000101c4a0000021c21c00010e171200000402cb90000010f6660000121eccc0000319988000000840cd0000010f6680000020301800018f331900000634e3200000b8e10c0000031c21800002a62ca000000cc59400000024166000000082cc000100320a80000419b0300028030a0800008061410000101c913000031e00390000460f31800001019ce4000021e0cb0000233d1a400000000118000000012300000008402000000b08040000000666800000054cd000000422d1800004845a30000084c24c0000119c530 else
    if k = 6 then 0x20345c800021a930000004c90e0000001921c000000040712800000871070000010906800000333894000006301a000000c41c4000001861040000021c41c000000c2f380000010d3200000c6118400001841d1800002c2182000000843040000000082a0000000a0540001880726000020071800000644f0480000879c4c8000000020e8000000281d00000991960000003232c00001933412000021e73320000018947a00000213090000004391e800000851850000010418600000318518000000020e8000000061c0000018748c0000031807000002c60860000008c10c0002198c04c000430cc998000101e8a30000233514600000005c2800000001850000000c2d380000010f3200004008164000082f00d000000410f30000008c10c0000000082a00000001850000000865300000018ca70000011a68800000230430000c31c21e000189c21820000407a28c00008cd45180000001711000000006220000404e34000008ccbd0800018d005800003318c1400000c4c2080000b898410000192668000003100e4c00006600c88000083244d000000468830000058d106000001093da000014127b4000000101480000012029000001722200000006444000000010cb80000014197000001873040000031320800002e10a1000000c21420000019a10800000214234000004808c800000101190000002e4600000000c8c000002a22d1000000c45a20000010430400001208608000020c71200002c18e240000010f6680000141ecd0000020b99e0000063d13400000b010400000020208000019a66820000043c5e300000984384000003087080001181d220000214414400000a003920000020072400002648c0000000c918000004689a9800008510d30000000c698000000a8d3000000c89868000099130d0000021e6080000064cc200000460e318000418e26400000040180000004065900000018438800000330708000028008000000080100000008c1a920000cc630500000063318000005c663000004209c9a00008d182c000019a660200003243a3c000008646880000b0c8d10000031a612000000865820000084119a0000106201000000410368000058206d0000000668a000000010940000201c330000063511900000000b8c0000000031800000424f6800000860c70000086118e000018cb29000018c352600002307304000042518480000809a0900008c638e2000021471c400000c8d448000018f4898000c3999820000210c61000000c4e684000018420f000002c065c80000080cb90000000504a00000001094000030c441000004031a900000000b8c0000000031800019348a3800021849a40000403a1c00000c38064000000660e20000008d1830000668c04a0000cd21010000184018300002367242000008cc29800008d30510 else
    if k = 7 then 0x31478000002a28f000000090020000000200400000020c7a6000006109420000019818800000040c4000002610e1000000c21c200000031018000002e20300000062688000000c2d2000000878b3a000002066a4000170cc410000061988200000a8c38c0000031871800002438c380000087187000000310c0000000645300000318463000004321820000010e10e0000121c21c00019827a2000031041a000004266100000084c209800003368500000064c424000008663c00000b0cc780000000820b00000018cc30000000632c0000004c65800002c68a20000008d1440000003080600000041908000020c2068000008318300004021ec000008c33514000000100c800000140190000086a27a0000c8839800000214893000000c214200000191868000003338c00000043011000000c46470000081b42a0000021c21c0000063c5800000010f170000018e62e0000021941800002c68a20000008d14400000a91960000003232c000000420420000048408400006219a98000468c291000002838c3800000871870000098c38c00000318718000000c4300000001914c0003110d4480000cc4385000011828c8000123051900000010a38800001614710000031046600000435335000000206d2000002138c0000020c2a30000040d2300000468c3060000851c710000033491a00000667244000040064280000809c91000002814ca800000829950000098c38c000003187180001708da100000611b420000018e10c0000151c21800002018c100000618c19000001883980000171073000010839120000210064d00004192348000084a461000002330a60000234c14400030a0d448000080f0708000841e60200018cb0e100000010a3880000161471000019832e2000153065c40000428cb880000c2a3050000020c7a200000419b03000008cf44e000010f0ccc00000000420000000048400000023018000002c6030000141168b80000422d170000000098c0000000031800002e1061000000c20c20000542ca68000018594d000002642c8000000c859000004291848000085105100000008d1e80000084f460000438d484000080330c800002191a10000041719000031c7b30c0006609c280000000120a8000000041500000000b8c00000000318000101e033000191c8d06000043c0660000610c8408000000c8a600000018860000041c002c0000c922708000109a862000021849a40000010a31a000018c851800000084c28000008d3460000410e292000082c3040000020a60b000006331e300000004052000000500a400000424d2800004849a50000018c6060000020c518000000101e0000000313900000988388000003107100000214d180000008710700000833106000080c869400002620e2000000c41c40000019a1080000021c41c else
    if k = 8 then 0x84d069a00010d308340000000000080000000001000868309a000109a0c260000000010e0000000141c000000000020000000000400000063880000000c88000010307148000321182000000021ece00000243d9c000000170e0000000061c0000000082a0000000a05400019a29a280000610cc60000002e32c0000000c658000000030a00000002a14000064518c00000823021000000002c180000000083000063c1c4c00008063064000000190800000013210000000058c60000000118c000030870a000006141c200032263300000087086a4000000b0cb800000021970000083182a0000105460c0001054998000031831e0000001619ce0000004339c00000424128000008da25000000009000000000020003343300a200661a440840000011b04a000002128940000000240000000000800084144084000310d08530000020631a00000468cc200000900b3200000201664000031c38300002185106000000054440000000188800019332d000002348c0500000c9a29a000010860800000218233000006350c70000000482a0000000105400000002e3000000000c60000419a4600000c40670c00000012118000000042300000000b8c0000000031800002818c18000008318300000985a4c0000030b4980000061c1a000005c3834000000000008000000000100000438cb800000865870000018e30e0000021c61800000000002000000000040020b20b2c000432c10c800086582cb00010590c1600000000000800000000010000001859000000130b20000002c18400000008308000c722203000101970c2000001093480000121269000003330620000066063400000119e32000002024cc000031a2f1000000c89e0000058211860000104230c00002a10e1000000c21c20000090d2660000021a4cc0000042631800006687040000616a268000084d44d000002462d20000008c5a4001734d2108000669a421000000642e28000008c19000000004c440000000188800000002c3800000000870000084344000001930534000000130a0000000061400000000b0e0000000021c00000000610000000054200030c2c30400008218608000189e08100003235334000043862000000c603918000021990a80000083183000008c4100000011a191c0000001431800000004630000642a3000000c4039300000202182000006108c2000043410680000831969000002360748000042188300000c619180000b8c3230000000028000000000080000001894480000033609000460a1886000c31031020000018a1080000151421000010e6046000004241e300023309e880000863351c000000028000000000080000001041840000030c20800628a19a20008c14310c00000021452000002828a40000001012000000033690000084cb20000087820f0 else
    0xc280000000a8500000000212800000024250003269801a000660069a40000000211800000028230000000018400000001308000c60b908000191001000000084d30c000010c34d00000000000200000000004000430d30c000086130d0
  (v >>> (258*(r%32))) % (2^258)

private def panelTable (r : Nat) : Nat :=
  let v : Nat := 0x8002000600180090009
  (v >>> (15*(r%32))) % (2^15)


private def chart (v : Nat) : Chamber :=
  (Fin.ofNat 2835 (v/9), Fin.ofNat 3 (v/3), Fin.ofNat 3 v)

def rep (r : Fin 291) : Chamber := chart (repTable r)
def panel (j : Fin 6) : Chamber := chart (panelTable j)
def axisOf (j : Fin 6) : Fin 3 := Fin.ofNat 3 (j.val/2)

private def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, v =>
    if v ≤ 1 then [] else (v % (2^width)) :: digits width fuel (v >>> width)

def transport (r : Fin 291) : List Nat :=
  digits 4 16 (transTable r)

def shortWord (r : Fin 291) (k : Fin 8) : List Nat :=
  let f := match k.val % 4 with
    | 0 => transport r
    | 1 => [2, 5]
    | 2 => [3]
    | _ => [0, 1, 5]
  if k.val < 4 then f else f.reverse.map (fun a => (a+5)%10)

def path (r : Fin 291) (j : Fin 6) : List (Fin 8) :=
  let v := ((pathTable r) >>> (43*j.val)) % (2^43)
  (digits 3 14 v).map (Fin.ofNat 8)

private def Good (r : Fin 291) : Prop :=
  run U43Action.step (transport r) U43Action.root = rep r ∧
  (∀ k : Fin 8, (run U43Action.step (shortWord r k) U43Action.root=U43Action.root ∨
      run U43Action.step (shortWord r k) U43Action.root=rep r ∨
      run U43Action.step (shortWord r k) (rep r)=U43Action.root)) ∧
  (∀ j : Fin 6, U43Action.coord (axisOf j) U43Action.root ≠ U43Action.coord (axisOf j) (rep r) →
    run (fun k => run U43Action.step (shortWord r k)) (path r j) U43Action.root = panel j) ∧
  ((transport r).all (fun a => decide (a < 10)) = true) ∧
  (∀ k : Fin 8, (shortWord r k).all (fun a => decide (a < 10)) = true)

private instance (r : Fin 291) : Decidable (Good r) := by unfold Good; infer_instance

private def row (n : Nat) : Bool := decide (Good (Fin.ofNat 291 n))

private def chunk : Nat → Nat → Bool
  | _, 0 => true
  | s, n+1 => row s && chunk (s+1) n

private theorem extract {s n : Nat} (h : chunk s n = true) {j : Nat} (hj : j<n) :
    row (s+j) = true := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa using ha
    | succ j => simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih hb (j:=j) (by omega)

set_option maxRecDepth 65536 in
private theorem chunk0 : chunk 0 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk8 : chunk 8 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk16 : chunk 16 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk24 : chunk 24 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk32 : chunk 32 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk40 : chunk 40 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk48 : chunk 48 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk56 : chunk 56 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk64 : chunk 64 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk72 : chunk 72 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk80 : chunk 80 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk88 : chunk 88 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk96 : chunk 96 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk104 : chunk 104 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk112 : chunk 112 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk120 : chunk 120 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk128 : chunk 128 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk136 : chunk 136 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk144 : chunk 144 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk152 : chunk 152 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk160 : chunk 160 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk168 : chunk 168 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk176 : chunk 176 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk184 : chunk 184 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk192 : chunk 192 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk200 : chunk 200 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk208 : chunk 208 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk216 : chunk 216 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk224 : chunk 224 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk232 : chunk 232 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk240 : chunk 240 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk248 : chunk 248 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk256 : chunk 256 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk264 : chunk 264 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk272 : chunk 272 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk280 : chunk 280 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
private theorem chunk288 : chunk 288 3 = true := by decide +kernel

private theorem good (r : Fin 291) : Good r := by
  have H : row r.val = true := by
    have hn := r.isLt
    by_cases h0 : r.val < 8
    · have h := extract chunk0 (j:=r.val - 0) (by omega)
      rwa [show 0 + (r.val - 0) = r.val by omega] at h
    by_cases h8 : r.val < 16
    · have h := extract chunk8 (j:=r.val - 8) (by omega)
      rwa [show 8 + (r.val - 8) = r.val by omega] at h
    by_cases h16 : r.val < 24
    · have h := extract chunk16 (j:=r.val - 16) (by omega)
      rwa [show 16 + (r.val - 16) = r.val by omega] at h
    by_cases h24 : r.val < 32
    · have h := extract chunk24 (j:=r.val - 24) (by omega)
      rwa [show 24 + (r.val - 24) = r.val by omega] at h
    by_cases h32 : r.val < 40
    · have h := extract chunk32 (j:=r.val - 32) (by omega)
      rwa [show 32 + (r.val - 32) = r.val by omega] at h
    by_cases h40 : r.val < 48
    · have h := extract chunk40 (j:=r.val - 40) (by omega)
      rwa [show 40 + (r.val - 40) = r.val by omega] at h
    by_cases h48 : r.val < 56
    · have h := extract chunk48 (j:=r.val - 48) (by omega)
      rwa [show 48 + (r.val - 48) = r.val by omega] at h
    by_cases h56 : r.val < 64
    · have h := extract chunk56 (j:=r.val - 56) (by omega)
      rwa [show 56 + (r.val - 56) = r.val by omega] at h
    by_cases h64 : r.val < 72
    · have h := extract chunk64 (j:=r.val - 64) (by omega)
      rwa [show 64 + (r.val - 64) = r.val by omega] at h
    by_cases h72 : r.val < 80
    · have h := extract chunk72 (j:=r.val - 72) (by omega)
      rwa [show 72 + (r.val - 72) = r.val by omega] at h
    by_cases h80 : r.val < 88
    · have h := extract chunk80 (j:=r.val - 80) (by omega)
      rwa [show 80 + (r.val - 80) = r.val by omega] at h
    by_cases h88 : r.val < 96
    · have h := extract chunk88 (j:=r.val - 88) (by omega)
      rwa [show 88 + (r.val - 88) = r.val by omega] at h
    by_cases h96 : r.val < 104
    · have h := extract chunk96 (j:=r.val - 96) (by omega)
      rwa [show 96 + (r.val - 96) = r.val by omega] at h
    by_cases h104 : r.val < 112
    · have h := extract chunk104 (j:=r.val - 104) (by omega)
      rwa [show 104 + (r.val - 104) = r.val by omega] at h
    by_cases h112 : r.val < 120
    · have h := extract chunk112 (j:=r.val - 112) (by omega)
      rwa [show 112 + (r.val - 112) = r.val by omega] at h
    by_cases h120 : r.val < 128
    · have h := extract chunk120 (j:=r.val - 120) (by omega)
      rwa [show 120 + (r.val - 120) = r.val by omega] at h
    by_cases h128 : r.val < 136
    · have h := extract chunk128 (j:=r.val - 128) (by omega)
      rwa [show 128 + (r.val - 128) = r.val by omega] at h
    by_cases h136 : r.val < 144
    · have h := extract chunk136 (j:=r.val - 136) (by omega)
      rwa [show 136 + (r.val - 136) = r.val by omega] at h
    by_cases h144 : r.val < 152
    · have h := extract chunk144 (j:=r.val - 144) (by omega)
      rwa [show 144 + (r.val - 144) = r.val by omega] at h
    by_cases h152 : r.val < 160
    · have h := extract chunk152 (j:=r.val - 152) (by omega)
      rwa [show 152 + (r.val - 152) = r.val by omega] at h
    by_cases h160 : r.val < 168
    · have h := extract chunk160 (j:=r.val - 160) (by omega)
      rwa [show 160 + (r.val - 160) = r.val by omega] at h
    by_cases h168 : r.val < 176
    · have h := extract chunk168 (j:=r.val - 168) (by omega)
      rwa [show 168 + (r.val - 168) = r.val by omega] at h
    by_cases h176 : r.val < 184
    · have h := extract chunk176 (j:=r.val - 176) (by omega)
      rwa [show 176 + (r.val - 176) = r.val by omega] at h
    by_cases h184 : r.val < 192
    · have h := extract chunk184 (j:=r.val - 184) (by omega)
      rwa [show 184 + (r.val - 184) = r.val by omega] at h
    by_cases h192 : r.val < 200
    · have h := extract chunk192 (j:=r.val - 192) (by omega)
      rwa [show 192 + (r.val - 192) = r.val by omega] at h
    by_cases h200 : r.val < 208
    · have h := extract chunk200 (j:=r.val - 200) (by omega)
      rwa [show 200 + (r.val - 200) = r.val by omega] at h
    by_cases h208 : r.val < 216
    · have h := extract chunk208 (j:=r.val - 208) (by omega)
      rwa [show 208 + (r.val - 208) = r.val by omega] at h
    by_cases h216 : r.val < 224
    · have h := extract chunk216 (j:=r.val - 216) (by omega)
      rwa [show 216 + (r.val - 216) = r.val by omega] at h
    by_cases h224 : r.val < 232
    · have h := extract chunk224 (j:=r.val - 224) (by omega)
      rwa [show 224 + (r.val - 224) = r.val by omega] at h
    by_cases h232 : r.val < 240
    · have h := extract chunk232 (j:=r.val - 232) (by omega)
      rwa [show 232 + (r.val - 232) = r.val by omega] at h
    by_cases h240 : r.val < 248
    · have h := extract chunk240 (j:=r.val - 240) (by omega)
      rwa [show 240 + (r.val - 240) = r.val by omega] at h
    by_cases h248 : r.val < 256
    · have h := extract chunk248 (j:=r.val - 248) (by omega)
      rwa [show 248 + (r.val - 248) = r.val by omega] at h
    by_cases h256 : r.val < 264
    · have h := extract chunk256 (j:=r.val - 256) (by omega)
      rwa [show 256 + (r.val - 256) = r.val by omega] at h
    by_cases h264 : r.val < 272
    · have h := extract chunk264 (j:=r.val - 264) (by omega)
      rwa [show 264 + (r.val - 264) = r.val by omega] at h
    by_cases h272 : r.val < 280
    · have h := extract chunk272 (j:=r.val - 272) (by omega)
      rwa [show 272 + (r.val - 272) = r.val by omega] at h
    by_cases h280 : r.val < 288
    · have h := extract chunk280 (j:=r.val - 280) (by omega)
      rwa [show 280 + (r.val - 280) = r.val by omega] at h
    by_cases h288 : r.val < 291
    · have h := extract chunk288 (j:=r.val - 288) (by omega)
      rwa [show 288 + (r.val - 288) = r.val by omega] at h
    omega
  have hh : Good (Fin.ofNat 291 r.val) := of_decide_eq_true H
  have eq : Fin.ofNat 291 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  exact eq ▸ hh

theorem reached (r : Fin 291) : run U43Action.step (transport r) U43Action.root = rep r :=
  (good r).1

theorem shortWord_ok (r : Fin 291) (k : Fin 8) :
    run U43Action.step (shortWord r k) U43Action.root = U43Action.root ∨
    run U43Action.step (shortWord r k) U43Action.root = rep r ∨
    run U43Action.step (shortWord r k) (rep r) = U43Action.root := (good r).2.1 k

theorem endpoint (r : Fin 291) (j : Fin 6)
    (hd : U43Action.coord (axisOf j) U43Action.root ≠ U43Action.coord (axisOf j) (rep r)) :
    run (fun k => run U43Action.step (shortWord r k)) (path r j) U43Action.root = panel j :=
  (good r).2.2.1 j hd

theorem transport_lt (r : Fin 291) (a : Nat) (ha : a ∈ transport r) : a < 10 :=
  of_decide_eq_true (List.all_eq_true.mp (good r).2.2.2.1 a ha)

theorem shortWord_lt (r : Fin 291) (k : Fin 8) (a : Nat) (ha : a ∈ shortWord r k) : a < 10 :=
  of_decide_eq_true (List.all_eq_true.mp ((good r).2.2.2.2 k) a ha)

end U43Witness

namespace U43Witness
open U43Action U43Cert
private def covered (r : Fin 291) : Prop :=
  ∀ i : Fin 3, (∀ k : Fin 3, k ≠ i → coord k root = coord k (rep r)) →
  rep r = root ∨ ∃ j : Fin 6, axisOf j = i ∧ panel j = rep r
private instance (r : Fin 291) : Decidable (covered r) := by unfold covered; infer_instance

set_option maxRecDepth 16384 in
private theorem allCovered : ∀ r : Fin 291, covered r := by decide +kernel

theorem panel_cover (i : Fin 3) (r : Fin 291) (hr : BooleanPrincipal.mask coord {i} root (rep r)) :
    rep r = root ∨ ∃ j : Fin 6, axisOf j = i ∧ panel j = rep r :=
  allCovered r i (fun k hk => hr k hk)

end U43Witness


namespace U43Forest

private def forestBand : ℕ → ℕ
  | 0 => 0x31cb29a6c72c94d46d33432d4db514b09949b236d1a55954969a55524b65b2592592cb6566c52196d1a5ce187496164652d33532d51944996db5125c454671b3592cb1d87171577d955cfc959adbae58e51ab864a6991592992372c76db6192c353d55d6d94d96c92cb2393172d9251a5b2c906874b2d874d2d86591ca75a696f42e552d52576571c954b5495d54ba6395cce3b231abb61adda6d76bb2b934b3591db3456c55db65b15b25b46b558ec191933924b64964b29ae4569574925b2330cb6cccc975addb3556c91d769859d1991db6d8f591d963735b71b21764569965f29f2c96196192da61a6d461b6c575575575ae9b25c699652696ec963973b296dcb61a6bb2dadcafd96386c6ed66486bb24b6b5242ec92cb69b3c2e5d5c8f5863975ae396376c963524d2dc649744644f5b6bb6bd754dc774d348ddb5cd25765d63964d1d529a738ed8c6561a6385186355bb258e596c75b915b6cb7d56592c199925199b2cb6985db69a5bb6390c6e374cce3b0d524b3552bb1cae5b2cb2d72b71db2c77176cb1ccec96c72c73333452c534755261d29946924874b24b54a64a6c5248e3463b23d518f4b5bb6bd148e4d23b1dd1d2ec66cb6971472da5dce996976976526552d525755319f24a6cf7cb5952387196c953c6d963d2c75dac6d138e18ec8d487cb1d923b2396436cd65d65b3d365d6cd25935865a6cd59b29b2da6d1adb54b5db4645d51475154c5136cd3554e518d86451b1a48641a5b25511965b1496555d75b75d75db6524c75db4c965b4b7259652e9b6585b861d59f212d4d1b2e9c611acb2c865f06a7573494b72d86393c93ca65b24b0d94d971a7135cd2dd21a6db252c6ccd715af31ad673374864869d6556195b964859f23a5db5d67cb4b8f491d9631a9b1da6d92d729923b6c91db7590db3454d974b4d72b86c6edae9725513d06746934446b4646b96d18954c31525d50c72454d56474c56c191b0686190645495151db5d52595575d6e596530994c265a6531c2dd70b92484bb2c8e5f2491171b97d955b7d72570695c521b641a3329921f69a548f4b34b0995dd2c755755469d5db4b9651b4a552f576d8e5b1cb65675b3591cb1d87472c931769b14b5384691d75b1a192cb61924b61b35929725964b14269954263a549595655655659652ed1ad2d3654a64d34b24934a746e96e9d29d5b725aeb19c71153cb35b35f34f2cb1b2dc6e56e9725964961661d25b61a46b21b2d1a1d25535b75c54b2c7748ec8c6d15d6576cd6c71d973925d19d24961d1bd6497492171d76c35136cb09b1b535b35c5476c75d75d75d771961535b3595492cb1db24b24b1c85d91d71d72495cb61d19b2d9599742dc925d1ba7455c1a4b551ad52572d87494c8f4b2cf0c869d2c763c6552dd1da4b50b535a742e9964b3c52391dd5131132cd6c46b861b69954859b148ed6f196372d7067068ec95c95c925925925975c6bc6dd6dd71706d5d2d5b751a996c96ca6ca652e98462e186c2e1869b06b6db75269b11969674469735d148ec91c72595c95c95c73552cb0ca63714665b59b59b59664b6476492492da75af4ae9ae9d1cd6db5471b84696986c865865b2392d92b8eb8e4b35b34b2cb2cd4bcedb542d950656d85d85585576d25425491dd0932dd15975a65b74b1dd357597752ed964d61b34b7486b86dd2dd21b71b3152d734c71b63b63c63c6d929d6cd64d64b25c6dd21d3186571cb1b7257296ed929186924b06b6db0cae3ae933cd1dd23b6d53495d95db34d0b76d2e491487cb4bf1ca5db33b1c74c76c465765d1166c969b5cb2d675d6c871d35875b5c91c5246e470c51b52575d854b24b2c76492cb2c95d95db1db25a5c8611a4ae971ba6d729969b5c251b11d6cb2445db2176176175d664b21b19b1985125526d8e3709d64c6d32432cb6b66db299692ecc63d2d2e32d9b69c7cc54b2cd3156534d95570636192d50692190645355d74b4d14d346565b2d14d374d75554635d351c6427d86174926dd6dd74a64b6cd53a6b4654ec72dc6dc61b21b64b53a53913929a71b61b69b69861a64b6486486d863b23a61a618d9a6c1b1b75a71b61b71b6db6dc54d1527dd3db0926d86d971f21b75961d75735575b5cd35b74d29b6d77cc467469312dc18664b94d19419d5069659462cc75555330b2d352571b2db71b74d75554655556d324d1486c90c33d97d963b15f691b476cd63d0d525f65f6c92c94ba75a7591d92995ccecce5ce5b11d6dd6d7616f5959969965965a69729a5571ca698f4b74ae3ae3d2d2e186d2cb86d6e566365b65b8f5a74a74d74d69535b5cb698ecd65919959959965c69f3cd29a7cc69b69b69a6952db256f56ec6ec964751ad191192b8ecb2cb23463b1432433dd7564c961d3d26125bf6cb2936ccecf4df69b25469464975d65a5cd5c729b63b25b2db2d96c92d92db2db24b75af519d771d65b35b3597596c86486186186186db29d54b14575b6176176d76d86485d91d91d924f4c44c461b31309f719358ecd3dd4da53d2cb2919196c6edb24ae5729961c64771a64b63a6392392992ccdcce4ce4714d69b3d761f35869959961961655a65565565555b64af4aedaedd15ae476456455d869d2dd21d21b5b2e52db6db6cbb2372572c72c974d2dd2dd2dd34a64724729729929c74d29c71d29a75a751a9663d6cd2b92bb2bb24b2492592c92c911b24464464451b34af1aecaecd2571b72596595c4d4529513513529d6c96ca6ca75c542d42dd86b521b6b86b86b861765b15b1db1d55b86585b6db6e172172571c71c965714b1495495cd6cd7cd75d75b219118518518619215245245249118e432d8eda4cd7dd3d32492bf74ce41b4a74d06b65b2552cb34971a65a4b8e3b296e5a63a5ba5b8ec929929b29b24a6caf552c521d74b35b35d35d2c92176476476493dd69d51a69975b61b21b2db2d861925865865861714654c69a5552d8e9b69b69b6db74b35b2db2dd6576476496495d92530c1a455431d35b96518d74dd54b7c71d86c52d86cb6cb6cb6db15b25b2cb2c96db61b61b61b6d921761ae4ae485994d84d64d66186c92c861861b25b3573597596cf35c71b35d71f0bb19535b359548ec8e3b6cb238edd6dd2db6db7495d95d96596576574630674d7064469596cd1911a5b11b5195196d75525525d25d57119dacbb246c6b646ed6ed6edb6992dd2da6da749646e496596591572455571c555665761759759851ac9261aeb2518d94694634636746f4af4d34d2b8e38dc8e38e38cc91d51d31d314974d0bd25d25d245599199199248db51b5235236eb90c90caccae42c6706d6cb241a3b658e58e58e3ae3a63a6ba6b8f3b21b21ce1cec96dc6cc65c65b3519c19cb24f0692dd64d64d6492dd2d92db6db64a7d93d929929f5552b51d55d55496572572572595da5555da6955db2572172c72c96946b86ba6ba6191b85b9249246e3a716718f18e9d1b96b9749746dc71c8dc71c71c875675661661d6476db5475db6464b2f42d92d92ecaedb2db2db2c854654661661525924264964964a532e32e92e94e5714b1495495c8dbd5bd63d636eb92d92daedae4729706c69c741ad8e9b69b69b6dae3b63b6bb6b8f3b25b25ce5cecb29b2cb2cb2cb2d96db75965b652cc35419330b2ebb24ae4ae4aeb91455492492450d249909349349a63b53b69b698e5b3573597596ca6c8e98e98e9a6d96db75965b652cc354193194199715655655659c5b871871871c6519c19c95c94676184c85d85d85cd2d92d72d72484d19d1a11a135c66472472471ca6c8e98e98e9a5c64c70c70c71c6f1adbadbadb6d51a419555554670c32131c31c32dd3d93db7db7485d94d9619617537212e14e14cb75d75475d75d759709649649659b29b6cb6cb6cb1c45b51b71b7146dd45945d45946d91d77492475d90b91c924924711514754454454654b51b59b5945b754714754714b2596c96596c9513152554554498fd86d863863b6c1a1b21b21b2c92992d924924b5d965b6576575da75b31b29b29c61b1c85c85c85c50990c914914334b64f64d24d3d5061ac19419419dd5c95c75c76586d569561561a5d965b6576575d72145c45c45c46cc5bd5bb1bb3592966466466466491c95c91c95cb2567566c66cd599146546546548612d52e12d52dc19951971971456326125525526c8d3b138d3b1356c55571571554d51c19c35c34656332431531531bd1b6e46e46db91d36435d364359a54ad465465472c19b19c19b18cd4b2e53252cbb541ad1941ad19d74694674674d51335c35335418c2c65062c6306
  | 1 => 0xd2d6fcd25d25b35f2592b77db6dd65d6d959915b75255b64a46f5456932daed32975b5236d14598db25476565985d5512d4b64b63b65b54855a5456556586c6e1d2195bb2c564b5db6d931565313969969ccc873a7d861ce9f54d29d2db5c506aed86d96d86b965a65d25b6dd298ddf258ddc5d8e4869729b6dd24a75b2d96996bd6ca61925961a6c724869b61561b2da64a75a64b75864b19b6ba7186ca642e196496daed91452d96b52b91d563b5da63d13b6dd2dae5d1d71555dd23b5dd2918692973c56d655869d59d2cf1b924f251adf2590d73494d96d66d8e352db6d511b6c964b1db34d63b2cd6dae4d6c755755d2c8ddd4b96471972434985cb6552125d6dd71b71d509725b71b21b6d96492196586496d4d16dc8dc6e576366590d92576575496546595b4e59659659656e346b8dc86d2e3ad596d955ad9b651942e9b7546d8c6b6976b76955d3146dc8dc6e4ae371590d91576575c65b71b665add65d6db759763725a7375372591456dcedb74ce476dad5d7386532d76bb55d2cb5456552d52c84b92bb64724c6c72dc7455c734b4bd7456cd34929b2932572193d961f2486dd3492cb7d76d925725b6d95cc5b955a6b96956196db61b29961464659b2da65475f1c965d5c72566c46193585d66d8f575dd61d6db61a69d19675b5485c729f6c8d4b3496cb63925f46b6c363923ad4ae1b35ce9b2d91bb238db86531b915b2c92db5492db1932596531935956596955b34c8e5b1b96526c25d96956db4ca6bb65b46b65ac68e996bb24964ae392c6ddb6b92336c8e5934b23b21d51951d5d95566975976951c2ec963b6496cd4ca7d524b29524f5cb25b33b3495c86572cd6172c969b53ae3b634e966c961671969664a5cd1d924b19874b6d961a61a6ca55a6dae9b29d64674a64a59d5ca7591cd75b5ca6d92cb3cb29b4cc5ccedc69ccccedcfd86d873f5c6e5ae3a71706ae5ae5b65b6b969d34969a74969a6b921a63929a5c663923d19b5cb65b75a65a6dd59725865d5cb59855ae1934c6156c869929d1cb21d25d2c7638f4b2cae492cb24d2b9658dd4fc4ed969f21965b6172dc6566da75964774a75a64b2192cd6464b64b64bd24933b65ae5b24add911911911b55955a6c965559863b69b2cb2586bb7197186d76b961a5d96ca63959b3587546cb59733a6485ccdcb7546db1d864a49b6cb6356cb2d95dd2c96b51572ca6cd61d61b2da75774ae1765af5921aecaed865913935924764d24b65321b2365491195d975d65d11974659a5c925d3485c71c71c73546545bb73cd16f36f52496db949b21264a75711865d23533b33c5493571c7698e4d6596bb7596bb54a6b929a5baeca55929355b69d15d69b6c92186c27585cb5c861b75b65b21b73aed86dd1b95b97596d963aed96cae196c865929b21b24729974961a6972c6e592c965a6ca5c52152572da6bb64afdb2db2b75c45576546d749923b63b2cd0cb5352cb6d914f5dd73b1db74ccdd5c735d65b1c96d513aedb234e976dc65764c6c75c674934d59a5cc5c73472492db2486986592ca6dd1326cd2d265d1586d5611a156194d674c65a59d59731871c5cb59924b6491496492ca73d2c87332cb2996da6da6db24d29935c74d648e1a5da698748e444b2f491c92cb2d8eda5db59b1db356ecb6cadd85471cd61661a6df74a6db3d72d92db69524b6953492d874ce4874f1b8648656ddf2496db4db75925b19524b2452db3492d924964cf4d5332c3294f3d5d714554d1cadd71d65c65d45b73596d946b2db1476d96d32c65db6496995db65a65ced8c98ec8f3273addb348dd961ae4a64675d24af4a6da64864929a6176197cf2486bad5c55b2cc6bb29964961a49b1bf25f3496d97c96946545446592345c4658d5861d23b6db6d8f3d1dd6c565d6c76b949725a5c265b6195495495d96519da74461a69515c6d8e1c718d5b6b874854aebb55d297692f48d5523a638eca6c1adaf42696eb72db34af456db75d29921d29b64329d1997d919934f5496b6ddced51bb61a65b21b2d9698edcec8e3ce9865b2985db2485192ba6ba64d51b65861b2995b859b33c7396cb598ebcebb2185dae386dd11861523b24b75a64a6cd5486db2db61c54d24ae5525906d14969d19969a54ae986bb19a5dadbb258db1a5adb915b6c91cb6392919c861a46a6c8e1f558658658e39096c9b24963b0d46447136db332e5949ce594b6c6659b1b8591a5a73ced96596db75b6d96db6d95471145951d314b1cd25d2cb3571b75c32475b74c55571555b6eb5638e48e334d7632e965970b2e972571c65c72571992145d5219215147697344ddb467646e396d6fd56d6f4d2d97326d755a5591dad156bb134eb954b2bc5d509a64523b7457cb2db7dd3474c86185db71324f6592d921ae476d8e34ed8ed75c955735b2dd1c569655b6596c5618eda6c72c561464a6947db63471d69859d59a71b19c59c65ae566bb658f5965b6b92d734d0975c8d9d64a65659969521b2c52db65521f4dc6532b374d6c96c919d211a4b65adb96586b6fc923965cc96ecb699256eb46470db2cb0d1993251ad72c96cb468d5b54addb5d8db8ec8f46dd863b24d5db24a65b0696cd5c96cb0676c92da5cb2c76d6e5d6d52576d915b5574b96d56d1a186baebb46c55a64965564c74569729ad5974a64b34a5484cb3485cf5cf5cf7553352cae5954b6d929965924b25a5ba73d1b6e99618ebb6b763921464b59469b7146db65863b1991b66c96166596966bb654e5cedb6bb6c51db69b2cb6c86cd75861b75521adc52daf553db51b6bb2d6fd52cb35524b2c1a4d1dd64d74964f1b9248c677c6e592cb2c725964b06659b2db29a6b324adc70cb6b6e3b23d2db738ec77592cc75aec2cc94c2f57652e919b1a9709706b6dd6db65765b6576595d94d725971af196d96d95165c51c66519ca75d65d59b2970c84d32176574c91b71d75b91b74d7546db34d75b65c31971c72472575d95d75551d71925c64b2d565d5147549248545316ecae4d2c534ce9af1b6d2e4d6c96caf5ce9b1d56957476bc5577c93c56b9291a4af1b5c87192c915b1c2ec7349243259096e364cb7d95d57d565b5486db6452d761965f2df2596c969a74934a69929965b29b5992996191966172c8e16f575bc5daf16e9b218691a4ae96ec5535241ad6e171dd55b6b764975adbae58dbd6485c7242e996490bb2592976c4dcd6570d87396c95cf2cf2597552d921b2c86486dd5336d6e995d4dc764925c75a5c1b46edaed6ed52db24569cf391d8e595bb24ce96ecb699156ebc64b31919521a6452b46566d9259498f476ba49b258ddb34d34469c6cd5d44c92590c64684b71c84b94631c85d925949749364b55d7532d186a69b61b651ad86c925b2cb359236e36ec95d8cdb24b24d6d96c861665b2db2dd5d65c35c66476c9697299541a9921525946851673a5c8612e99541ac1a5b25b6dd14924b3491492592c6e5d65d5baec915b6d76d8e4565a65965b69b46b1d56db6d769b1c92b915b6dc6495b94cd5bd2532576b763d6b764771725b1186576d8e5d5db1d72bd6da6c864855b258dbb65b1b865864ad9ae991486d764d6475dd6da6cce1ce5b0ca536f36ed861b1b924ad592592592b8e58ddb258d9921b5cb6d85191386d921861d53adc96386c6ed52dad3b2db2b66d6d3ad3d2cb254e472371dd75f5cb35b1996ca7451db64b6db2db1d6fc8636e586b6e592992cf63a64cec514cd58d41b550b924914cf58f4a5ba5dd258ec771931d5db6c85193552c521d6c86c514861b5426dd2db1db6c26b8eb8f5b2c1a3d2c8ec775d5cb33b2cb25b2cb3333546d4753552548ecb3cb2cb06adb564b25961af4ce1b1b565b6c564b5daedb7556c6e452cb241a1b15a5152da6c92456cb24a6dd6497c72432c8dc329c64ae9f6492cb64a64d14a6c921a5b6db923d25b7486185db6da63969969a74b25864a69b4bb6586956b6f596bd1bb29865c54765a5bb638db875b1b92cd29723d34724b2cb6c865c75921b2cb5cb6392d4f136cd31c4bb21b7591bb59d6451b6db923ad48ed665c5ca59913d2bad3b6985371dd34735d2d714a69925b1ba74b7c4c6d2c8ed19dd1b8e5b5b7156fc8e36e196d6ec92d925b2dd64654b591a4a5553426c864b6db11d636e36cc86d8ddb24b2452d96c96b7251acb1cd293642e196554b946d64d4636556c663359b59b2cb63a691998ec19d763d4c8e386d6ddb63d2cae58e4974b1d8e3b6c66dcf4761865a59d24b6c96592b92d56c564564b1cd64a5c96192c2dd464b59b6419dcd995975976526546d465765
  | 2 => 0x1a4b0976db5d26c459ae351c52331b1a471d55d71455c3248eb2dd8e3253f5452d764763a544ed4e5b2593571cb1cc73d71874769749d21869b33269965ccca6995c969965f61b15aed86594d861b46a61a6d96db758c9b758e9b6bd21d35aecb6c66592cd25b2c924aed524aedd69723869d63a69b69c5d71c36da69b21924b6d929aec45195c86b455cedb2bb2db1572cd6492dd1c919a75d34b6cd19861b1db74d5d86cd63ceb75d94b761b21731c6175db6195d921b1d8e165d6698758f4d4965cc4cd19964af1969a6bd7485db34b5d934a6cd2b2d9729b2d76452475d52db1dd2935d749b25c598d9c71a59af4665a54925aec72ba6cd6c32992572576c91c949a63ad3a638c995d521b5d95d92cd13b74b2cc51aed865861b5daf195cb1cc73b25921b2c90cb21933b358e4975cd596165d96c66396445c47591c72d863b618f48f4865a71961d719648542d4d2164bb5d65145c74b4598ecd5c729b1371586490c55d54c73471c91c75c92476490d91390db1c5146ec7146dc765954713714524b63b24b6d51d511ae4b2cd5471cd35b1cd2571356d92b56db53b65b25865b6596491b92445186435bce995bd7335c72471c66965c659d5dd19cf566186c86152452195456455495456c965a6c6f595c9514d5911951569675cf5a5dd196dd2e125d6dd249925469724accb5dd3591d375b6caf5865a6c86cb6cc6586c725b71b69a51911919864a6986bb46864b59d2176d661965f2db234ed95c66491c9752dca55724d6b72993485c734b09cf4b24b3496db2b9656e4b29c64d29b5d861b7487cb6cd19934c75b2da616e3d6d6edd3484c264d0c2e1963b1db63b6576596cb1c96cd65b74969925b14b6176194d8e42ddb0b92bd0b924b2486cb2c869d24563b6db63ae455da6597593471d8e575d8ec7618cbb61b51b6184ba5c92187395da7486cb29a6d9746d475b464ae1535b11a6d19196c971f5ca5b86cc5192db5546db64c5d52cb54521a6194b75db64365a65b21653a5b33d374d24d34d2d87584da6596176592bb5bb6bb75a5cc73873c73b6ba6596b57466b729864d63d1c711b35661b09b6c93166cb2bb46924a74b59c748e986cd6c734d75b65b54b2cf6d56c52186185454c5236d45198dc24675571c85d95170cb71ce4b74cccf7d96596d969f5436caed92544da6d965969b61969a638f5a75b6975d6e596d91d96485c724ae9d64d6176b6e1b6bd6ca6492cce576c92da6186bb2986dae5d75b6b935661b61919b65853b2c964b69b2432cd2d92cd34325b1192b965b138ed673b238ed729c64b23a69d14d7535d97535dd61929a61269961b6d92db2cb2db74b5c969b75b4d719c64714c6d71da55b6d6e9769d5dd4c8dd8f5335764f64f2bd7d965721b61f25365b25b25b23b25a65a65a65b65a6d75596dd55b2db198d48f4669b35a74b63a65b75a5c95cb29465d64d1dd23d65934b299649649647158eda6b973a5572d721d6cb1c85cb74d35d34d1c92dd1d76cb6476c8e9cdd1a42dd75d665a64a6575da748f4929b1d8e5b2b8e9b348f4474729514d2cb31b35af1aecd7486b72bb61874865af1d34d6196db1551551552bd73724d23ce1d65c5c72c653971aebb24731721af194d875d25931865659b6cd21949874b5cb75d0c92d451ae186cd35359cd98e3a5db5192c929a7586ba748eb87476b729964954a6973164d965d1d375c64b6db0c971934929924d65d2495c72572cd6cb2586c561961961adccf3a74a7356596caecb258e5921b5c92db7492c2e3b4934b66c71951971d454674b65731774d1c3239233251a5324d59d6466166435d85d3616613596d16d9b1445b51d65d52531951132c8e192db21a7551d529754519535b29725d6990bae4d55b6bd2584c96196b96545c36185145c864664659664659711d1db19cf4b1465c9245146648d552355165155b6e16db56555b75d65d7534e376cb65b33b7496c5631958d471456cc74cf471db192646c991d7652538d95554d38d555c4638d555c8c9b64cf4669cc9b7196336c3594f5d6bb1bd24b35b6592472972c53186cadc851af1874a6986bb65864b3164c971d5cb2d96366cd13921929a61b6d961a6b965a7192ba5c664511954b5c454d5972146b67492bb2bd21b64aed555b2b555b55aedc554edb556dcc64c5b674715d2dd1dd2db55b5d96596db357612e185c725b0b76d8e38ed8cb76d46bb1455d911aedce38d58d9ae586bae56ec92566c921d25d4b674d1da5dd21af4a5c55d95c555a69b24861ce5b2992171c26d32593551986951967545d91ca75921665d2d91dd0db2c91c9616dc90b66bb35d64b34f6b95171c72596c459b2552c86195c93572cb5b85cd6992c51176cb6156475d56cf7456566596b861b6592c8e38edacbaf4b238ec924b71963a69959b2496c6f4d2c925b6c329925d2592524bd6d4dd846974321b54b3453585db638dd92371dd51b2d72db2dc6cb2b92166d964b3455db2d555a6986dc5586db61b2476cc69771b2ca64d251a5aec6e5665b4bb65969b1151ca511ac31476475150cb5dd1b91b2f474c765665a4695d6e1b6d6d37136d530c97495db3433d764d64761d7d746d7492d6dd1ac725965b29b25955a69a65d65a618ebb2bb21b2391171c92ba71935d5d76dc6dd75b19924b3396cb23b2c964b6db2466d8e3d69b6cd61519661b6dd21d2da6186bb6986da65a54a65b54d2d8dd7538e1b754ddb6bb1d87571dd23575a65761b6c7248619644d59149157658646d98d96e5751b1585d85576536985d86970d8dcd7d6dd1a4ae519d72db4c74d56d6e16598dbb23525a6185d965b4d6548614d9b6118c86cb34a69c49f6446da6d851b5c1a5a6c6f596ca5192df69d24b7564dd4d761769864b29b2992186cb34b65b25d0caecd6dae5975f6d84b864b5b6c68e3b358edb6c96da65b6dc71969a5d965963769a5c66551cd25b5c974b6596db6dd597238ed651675a5d92bb59b297748dd75b96bd1d92b86db6c861765ae4b342dbb25a7486526d859b71b19b51d5985dd6170b72184bd64ae56f376d6e4aeb55156cb11aeca64561b6d56c865b6d85ca55869ae4ae385d92b96572b72c963959734859474a59b5d923cdd92d8dd8f495daeb75cd75b5477576dd6485d724b5d964b6d85df5c76db6d96186ca6552172cad9b35b2d665d1cd2c734734d2565c66491cd11cedb2c96b46cb21964a6c85191c77465d75da5cd6166dd69653d75919b59b59b7486195bcedcdb86db6c96d8edced965b29b2c961969d6db13a69949b6c46d86c851b5d6f3a656f5cddb5d92dd1dd64b5da648e4929b1d86c375b21869724c5db24b5d864b5cd6931c71cb6193d661b7dd61cf5b2db1cd55ce9b25869965b298e572b8e97358e4f6172cf61935b29964964a6cb24909934d64d64b29d64b25d6db2192d66da64d218533218e54f485d51c6ecb1c76bb4985d2d925bb758e9b75a69975771b15d1dc5db7395db298e4761aeb725b21b25aeb764c64c64c6d965523525765549b21cf1ce1ccc725ae4b2452c8f54fcb2cb3cb251adccd8ec2ebb0992c4698d1ae465c921d25d6d671529ad9ae9af5864729b5db3586d66192dd348e951d95cd2972d764d63719874f5c85dd6c724d74b6191964c749ce156dd6d6e4d5175996dc6172d721a5dd6186185ba5c91993573172b92997db15954b5985c86567566d8fdb6cb53863925ad9659d6197186d92ba6b924a5592992c929a55b2396596da6c72476c934d29b246e5c61c5b72b75d964a6db6492d9296e56cb84b661b75d74b2d71d77475d851b5192d6dd8636e3921ae9965ae5d69ae596d75daddd2565c861663d1c66971486496b91c929c7186ca6d265a6ba6b561574b61d2bb5c934b69721869961a69a71731a6b871d6486cb24769ce4c6cb2591472cd19ced951b2df11974a74a6d91cd21b2191c721b1c92c8e34edaedaebd5966524955bd1ba61851669c5c96d954a6dad4875761775d5d6ed86baed91352c875769919d694d591b2f554d72926d92492dd29261b5b87d865f21aecd34d2cd5caed91ca6392992b965b2da69a74971d2c725c6c734729d3473595d714b1c96cb2d95426396caf4925aec7758d5d6d95d32d865c5cb2533dd35d1c75c72496975d4f44e4369961859b196d1769965d34d6c75ca6491c975b5cd64a6d66452dd64c6cb2476cd64d2376caec765d21d1db74659321d6cb6c92392172166366c874f59a65724d6b70990956372524c56cb6dd2b92d934b61929a6992c961b2dc61c6cb61b6cc61b7595dd2cb29924b1485db34ad132c851
  | 3 => 0x753746954764324765b2491c92475d73472c90d735d6476db73b61b61ccb86d96bb61d24774d2caf1d2cad18e986da63d6566db65f65b6595c91b91dae4d6572cb619216611a592d93c969864f29665921b699296616e3d336db964b5556966566492b86da6c87175c861b2186d85c56b924b6cd6c5656f4764b6b765f2593172d92c8618696ed8656e196952d90966d95995b6e492b919af45742fd55b76346cb4c85c8edb6951495992d51cb344f5b2d4dcb6c56596c56d95192d6ed8646d18e1661d63cf18698ecb537691a3c64669b64671a5c86496db218dc919729d3566591d95b91d8eb7648cbb558cba59d6186d85476d751aecd4bae187572496cd61565864925ae546daed5319648636e3921a61b5db69864975529a6c46dd69b346f4cdc724d25b61b6c5146eda6d92d964a64b6db2493145cb6c925ae9b69ae9924b64b35b3492cd6356b66cb2b8dda55a618dc569b1d924d61b2c75cb348f5b2d8dc924b63b24b6d924b6cd0d9247549656db9656eb9746e56dcb54974b6984db69874534d24b5cb6db74b75b7595d761d7495b96d3616e5d6d85486d86ca6d66595cd5c96486385dae596176b91bb2592dd1c66cc6194c465921569a69519b4da5da6591d7698fc754846f6d87c55da61a5d515329b29861b2ca65f0bd64964d64b2dc6d8cd46565c71d934d349342e496472cd7592cb6cb5485c72d45cb7493593491cf74af4714d5c2f5b74b1436d5519556ed86baec96db21b2186d86c2ec57597557571db7487187484dc6dd6945ca6453392c6e4b6da63b2d96d9646d4b75919723a69364b6cc6cc64664b34b54b6bd21b2db2d95c8edb6557472126da6184bb65734b06574b5b8d9865d596656e5659d64b646d972596c66595c72987c929d21725665a6ca6595991d76175bd1b92566467c664d19b21b618f1b7d865769a69cd1d25b251a94ecb064e3b5c95c8e471cb6bd2593493cb5dae58d9555d5bb2ca65946b29b6c96196171b729d2c76d7649248ebc6571bb2195b86d92bb6b934a61d2bacb97494bb2bd33b35d74b2dd1cd33b598f4adb373d6b6e4ce9b65b6586c46db642492e45249248e4aed8e391db33b2c725d7586c965a63b2c9638ed925b2393d96cd69d65b1c935b74b34ced653d1d929a6491ba64b067597538e495c27585bd34d19a6d51c92dd3556d76186d921b2d864a6d8e1a7d91c86496db218dc873a69a73a5186d906a7496cd6484d72576392d36492bb6192bb2496d96596cb25b6386cb23a71a75b2c865d2c86c94bb24d7435dd4b77c964d6ca64764b0d725c65b0bb3176b86c86dc54a6d72446495176b963a555546e9b7146591b86d72957495cb34721d2d71bc5d85c46cb5985486d52cb6196c9241ad76c524921b14b2da6492db64d29b0dd21d2c7313558eb91d8edad5a74b6586d86cd69ae59698646e9b2b1911ac714ae986556c721a463646e46ed90d863c4c719d498dc97c6ec1b56d58db7259352dc91b854a5db5151d86596b965b1d8dcd2132c275c6cd1ca6db6c71d859b0dd6195c2e1b216534db85c2d496d96d96d965b69b64775b65a75c6dc6d96d86dc7492c774f63b2577176d76596dc6b869a618736dbb19924aed646c698dc70c9258e9d29a69724664d1d8618646e16ddb638e3d5dd5db4b91477593474b76dd2d86195d75174d86b76d851ac9963ae4651665265d25a69d0953470b52996cd61721ce1b6dcdc52baebb31b315238ddb1175d733d2d96566d56565c851af4875adcaecd6c9248ec735264cedd6d94976dd1175db74465d2c754aeb665d6c86172c921b09263d63b69d49b6b87486b934b6bd74861b2cb35b6dd7392d973b71c6bb2bd25b3145cc69325325b29b74d29553729c64a69b6ca73c71919671a4c971269d25569c65261cedb6d873b2d86ca6db21875b2db65974b3476db6c97196d76dc46463b6b76cf2da5496c91592c52485b6cd9248dd6e192475b363d21a5d4dd729854d3d1a9a6df64a554649644499064636e345c51931991d75565550bad1b6b92dad9b6986c95c865865d6d8ec56cb63b2376b96b755765775871b2d865b64b29665925b6552c56d8ec865509a6d2eda6576d723aeb91c7654dd915b1591d95d97d51c1ad76c52c946506b1972c86975d8c9a617247156d5b5c925353924b1d4cd96db6d50696190672156b8e18eb3249256d59556dc92c86c9156cd754265a752e194c771d2b8619111a57647346e5adc52c86985c76c52db65b6d95d9554db65165b96476dc5c44cd65b49761559561765775b152e3b6194bb6d76c76d55d2d986492da65b614559219157658e371b85b725b5376456956476576991d96dd2c761915923915765459ad4ad94e1b6555c86175596d76d96d91c92cb09b5c975575975f6c77193493191cb59d25925d25a54a7472474c969874729b5db1486c8c9534649765a5dd59d1d77592c519531b11b2ba51711d29529b6d929a6d924d3487585d6f4d21add969a59cf4c65773a6dd1da75b75ae185db61b5db6495d74b565b6d92db5d934924d2daedae493456386baecf2cc63a6c861a6586da6d9646d456b914b25a64929a5bd65c6cc6c6e1371a61b21951b29869cec861b2cb31925b65b6c92c954b19321961d49f6d97456c734f64c5d36cd2d90da69d33929673a75b6cb1485455cb2476486cb149147657246e4711d69519719506a54715ae595c519b2455b55492c2556e492d19b54c72192576176531990d51c95c5258cc8f58ecb35334ae597d86bd7da5dd21a61765365b698edb6c8e5c69d33b71b65a64469729b6d964af5aecaf5d6cd6c661925961b6cb6196ca54925b75b6c96cb6d975854b19b6ba7587d921a6d45586c92d52b1acf6b92d2dd2edb697138e46e48dc65170d56cb2436518990692cb54524f2391592356151c8e16e18dc6512e5369929354549b19921aec93165186cd2d86bb1176492d45d7612e175dd5c761b51ce1b2dc73b2c85ca75c5d735d69b5c914b2d92472191da5db2496153175d75494dc6595c965d258e576c555874a5db21b2152b864b1c474b33734b2c463959cf5c65d23a6d924953729b6ca64a71b75b25cd1b61261b336f1c5d71bb3d706924b2d90c86c955659b34559a7486d85d92d86176cd758edb358ed94b6ebd25d1d2d1a61961f6c95da51865b69b6146bd24ced451669a5dd6187186ba5c96cd5d96bd5c8e52e4b64ae3709d19969d2d9498f58e9331c6366dd6c96cd6d1a586997cf2da61f24964b2d86192c861929d1bd2c87386db35cedf21cec915b2c95c92cae492db2492baf46ed92bb64734ae191daf56d59654ec8ec8e997ca64c63b696e19716ecaf57648e4b616dba6d91b961969b11465b2dc656e1b6b859aec57497d8ec7638e4b14a54a634f44d9b35d5366d76d96475db63525b1ba5bb1b92486472d92492c961aeb96bb3495db638ddd23b1db5d965b7496cb6c6f571db5db1b55591986d869569d1d75dd651a5a5c871871871b5c85b96d9648d9919929d2d865864925b23763b24469b19b24b25d65b6d75196d751ce9cdc8698737196eb71b85bb5c52bd6cd6caec519b6572cb6db59b2d92dd64364b6cd49d75c75735b5d6f495d964d34b15d19b2cb74b2d55596466cb6db21b3446c86cae9ad191966b524d2bb2dce5b2436c364d2db4d919b358f48f58d9875b2cb6cb2c86352366d4518e9b1cb75cdcce1d65524b2daebb14b69924923b2da6985d76195c761a69d698e98f527d76575dd25d2d531b2c97df2cd69b33a69d34cedb6b921934aecb55b25725669715934b59a75b2464db74861b35361b6bce38e5a63ae346db295298ec965b11ae5aecc6192b661b2b96185c85cadc871724a6dd2486bb54354cec76cd3375c8e4b6475d94b52977576186c45c96d97196db21d2cc6c76cc75b232e432cb2491c46975d75494695b73175c31c75bb2d56d953b15b4bd21ae196c95c52cb33535b2c46d674b19259aedb6c92c934664b2b733cd9d19cd59646d16e492c76daf4964924b2dc65b51c65b6d36d66596cd6c9649616e49616ecb34b74265b65d09b61af4ae1774b6392d52c91b8ecb75b33b75a73b69af48698f4a69b74b7177476dc7191d65db249316fd1a15211a1ae49134e49152d14eb9246536dc51d56cb2175518ca6d96d3359752612ecb2ccf386d91bd1dae4c61b1d77494c77496da5d565563769a6cb63865add86c72196d96db71721b23b53f7cb61664c61a4c324921729a71514b0d925a59725b24669b15965b15a65861b61d6cb6cc7192ba71b2b871ad9665674d2592165c95c85985593d4ec52d
  | 4 => 0x929a6c855855a69965569d6c46cb7591db35acb5249092f485c56dd6c95d91992d86c921b1c92d8e3a648e98dc85b96d8648d992955db2d555b55b6ba6b961575b5cb2d96195dd2d56c95c96596da69921d69929865969b1c86d96c51474b26d514964b19b243499258edf618e5b7d8e5b1d96566c951b2597596ca6cf33775d7175db2b72465984c91c2ec91d91d664b0b4dc56c565713929b14351b1452925195126556c52d335d2d55c51c93466d92d96c969b55865a741a5d1db6165d661d1d975675861759d64a6dd6dd6c97155bb71b65761aed534ad3b25b14b5c96db6b954c6d96572d925711b238e9b195118e336cc5d75cce5a64919a5592994bd2995cd65a648dd8e476c91b965b6595db6365d6e58d976595b66cc75b19c65b2d76186db6185dd6c761a6cd3c763d1c50bd0972386c8e5d6bb6b85c924d2c724c6cb2c4d54eca55b25b654e375ca6592cd54a64a64b25661b299658e9b6b924921c6431db35acb96d759c64b2ca6186c925b31ce9525875b0c8e9b65b6cb2c92c85d92cb21921b5c759749d5555ca5cd63a556d5761b157216e472cb258e4f248f4b651ad96591b85b92c85d6e4855ae984b95d865a75b5557572ca6cd25a75ae4b74a5492472973471cd6972493567344db6d4ddb1da74874adb85ba6b8e486ba6992171d4ed56c51cd2c653c65663c6c8dd96172373175992cb34f64a7475c84c91cd1d86ccedd2dce53298e5b6596d446934365f13ae5d65b2d474d19b69b5c75c8e5aeb72395cceb92db659748dd66b65d675d63769ae9769d1586b76b50da59b7465cd6db248e492d56992bb64959564b59ce9875f2486dd74b1dd2565987466997372456d725b24b65af5ae5b6976396bb1db2bb23b15719d15b656ec674d632e4ad1d6371c93572c8e9a6cd5c95c969d61d69721875b74934b59924d2985c56dd6d95d92486d6ed6ed6d496496d664925a61b0c95c87431c8d48ed664923b5b91c8edc63925864b6db6db6d4658e5aec8e395db15665af47616e5d2575bd7596bb2db31529a6c85bd2d56cced1a4865a6cb6ca6c869a6596196596996dc65b4696196571c7298ec8e593c92192cb24f2596d775d25669923b23ad3724b25b61b6c9246ed96492bb24b2caf3861b6d86d6ed91bb2b9736e5773a69b2c87592991dd35c7cadd91db4695d929969cf1a71a61733aecb64d2435db3491c909b64d33724c6cb69965b64d1c8ecd4b974b24d3d97db1c734b63d24d2c67cb3cd2366d7658eca75d6ca69975a5985c724261646d2bb64d34a6dd63b5c45354c7236f595c6ec865aecd6cb1cd33d63ceb92bb6186caf5b64b6b4d372dcedc71669ae4935b065552ec675a75b6486972cd64b14d1991992c3632ec84d85c8ec664d6c94984b961b5dd24859a65b6186995d65354bd6cb1c2e5b13661d6564cb53a54a74469b2cc69d6db06a5d6e9b6992d85d96dd5cb24b1392491c6db92490d7246e5b2d8d5b29a6596376d76394693486da59969d2991d861b2bd2b91b8d9861d59a65b15d35f4b2e5455b2b765514959861a6bb6196b863721b11b6cb2355d929b2d934ae5664a54a69a658f575d7757468e585cb6c85c96d919729d3566192d2555698658e9d5356cad3ad9b34b15b2d92466cb2db14525a6bb5575175592c45db13755b5cb5596371db154d5b2591bf2dd4619d72376596d8eb713c6425d331d5dc5c96c97596cf21b258d9b1d963f2cd6cb2cd33523d2c929b34d3372dc5d864b4d76596b85cb5c76371b85cb29521d1b8ec92492cb2cd24b1b6dbd3491d75dd1c7649342d1d2db65b6b6e5d2d933a6d721b2c91c921b2cb54521b6cb6486c5246e4ae5763955935adcb7395c92c8ecc6b95db31721d24b492614e466cb35451a5c911b6ca5446c934724a6dd2196c963ad19648d4971c6d775c6d75452156597c95196c7648f3764b23b75b3594d361d73ae4aed451b6b55d929b6d924ae1f13a6372ca61b3192532991c8f4a5cb54c5c925b1bd34b33b3492b76566376596b974b2cb34b1496d71ccdcd75cd5c65b24b2596d72ba59974a749256dc96595c4f151377171cb5d8dca63b2c969b6c964b7465976dd19b2471c92c6dc92496396425d2656598d9653353655b5b77396da55b6b86186b849b6b454761a5dc51b6c92376db6c76cb65763b6cb5da74371754931a61d296ec9656e176c865d2c85d96cb6195c92496cd6452db6192cb6da75734a64c558ec56d546b2325df145147591bc863b5db63b2176b86c751a5d461d64669b64675a63a63959875263974b2c734b3595992186cb64b5976476b52cb1476da64929b64929913b21a53b2c93595cd5dad9ae593576976486bd648ddc6d8ed7646ecd65d5ba65b2c71cd25b5c8f4adc965af56e586db5d94dd0dd6db6cb6186cb2d96cb61d25d21d2c955aec96baec974d2ca5d96c565d11b5da5db5d925b6596d95d6e193131d25d31dd21d61adc96585bb298dc92b97372b9657656d4b64d34a6ca5592cd1d761874b746dd775964b646e5761271d35a69721b3476da65ce5b1451d76dd6dc546ddd656638f577496966d724a65af4531b21b54b2daf4cdcd3496cd4c92c66c56472595b6f495b6e5b2c8dc96c863b23d5d74dd5d963964725d24923965529b55954b1cb1d8ed56cd6c95d724d3477495cb51b3152d75dd34b35919d19d2c763b5c85d86c8e5b252e5b2594bb1b56b8e9d6c95db21b74f7476166cd1dd2dd1952172186c86385cd25a59b19a59911969b2cb29b2156c6ddce5b295558ed66b973655573b5cadcb5c56496b66d66b664765af1c6395dc6d8646e586bc5971bd248495254e492cb2d45cb5c91c969a4b734a61d49b0cb09b31ae38e396c95cb29b25b3cb6cb29b14921aecae5529aebb1b85ba6cb2cb2356cb2c96cb2cd6ccf3d61b6991d929a7152d761869b61c5d861d2d92b91d86cae4961a64663d3472db7196196d35bd25365934cd186db51b5bb69d1d74dd65965b2996c669a6bb35b64b6b8e372dd64b2ca5d87592455c56490d715b2c92cb14714b1555c555b147156e4965b5c72b51cd6c92956591c965b6595d19d951b6186c45546ca556595696d956191c7158517154ec919969d536646d451b91551b9152cb86450b55590b91585d2d56db85b6d16516e4919924a516648ddd19d2dc636495649212542554dc8e371391372c91c724b1c7246656db96baf46646e4ae5b23b158eb92492db0cb69d5d764a5dd5db65765865b65961b6c8e192db11b3446b46cb1146576595db6db1d861b35b61aec85d946765b6cb5d65955965c72c65426dd6486bb64b34b2b86cb3186196d865965ae5b69921d6992d84bd744dd71d95cd2146176cb2b96cd59d65b1cd35924f2d7467257358dc725d5c723b6465cc64b348dc8656ecb3595c56ba61963b295746e192c6f5ad57199656dc97567190925c90c4f1664861b2d92c66596cb2c96c525a5352d8dda654e570b86cae1f5cce4f1b96db698eca5dd211a1d2da6996596985ba6396baed95d923f2c8dc96c863f2bb5555dad596d2e596596d96d2ec72cd25b5c4f4b59a75ce9664d6db35954864b6d921b69d24b6d865d5baebd1b96b873a69673a71865b2485cae1725b59675ce9674d6dccdcf4b6d933b51a619216e946c84c45384c721664b21b2586d72ccecb2c97552177352d91da54934acb84db612cd4dcb618e4b2d8dda5d964a6976192955d76d565b6475dd2492d76495bd7595b6ec36475d9248ed774b2bb65d51aec951b15ae3523ae1d252d172530bd2393d92d929f63b1b97196cb356e5b1d8e566c95186c71c84cb2119db35d7576996c92966991466425dcd445475c35b92c56c919ae532cd11511b0d71c45975945c7639653348e3b2c6656f472d7649546edb6196387519d32d96c97c90c92d731c74b1cb34864a6976392374b2e1873b33b4b764b2dae4c6475146baec96cd11559f2ca7496366556dd6d95ca75d6475c76597572b6e1521b29ad4c6d95c66d565b1c725965a65b5c45ca6db2195472db65951a6db1175bd69963c63765261a5ca64859d5d965b64774b6daf592d92c8eca65d2dd23ce9b74b6485d8e4964b21d65b6996d965b6ca74965aec91db25b1d54d964b5d6f4d5db2da64965b6c76c96db65cf41adb5d95d95d9515296d56e56d592c725b64864b4d553769c6490c66d94cd2c654b29b1d375b492d4c6d8dcb7151133db6552576d96d75536584972cd61b1d27d94c19cd5db0b1a544cb5c46b19571d75c56174c7214dc71c721711b2cd2c924a546616e39736eb96576d8d5759a65b214ebb615066f1713721
  | 5 => 0xb69b49ae36dc925864474319b34964b618e471572371565c8eb96c8dd86192c929b29921559d1db24d1575d661915b4cb3155971db246dcd1966d86472c661724b2c6e5d21b64915b6b32595bb6c56585db2c95b719d2431ca4d65b951875a59959a6966977185b871871cddb5d76d2e1923669b6426db5c7659348f4869b1c2cb26bd7396bd29b6172d72d961b5db61949764859a5c91955b8ec855b2191492c755564b1c864764b247553619248db6edd1b85165976c90d55d924b34859963863d4d924ae446587c9237198d3aecb2535573456446335cadc724f19b2986192c72391db15925b1c5648f5b3c6e38e4724a749199254558e1b24d14561721965b6b52bb6c72186586c6dca5c26d506cc9725d616ebb242ecb61964d6596d76d96171db65accb6bb1c93591cb1d76d933d54c616697598d386964da4d50d729974b258d996c66c95db6d76596d96546352986352cb2595c9639596747356e36f4b2466c8ecd2d8db4dca748db6e166bb354694f4724565559721b1b91d369d512e9b25455d11b3c91177cf2495c52cd6952393cb614f52614e4b6d34d7598618dcd5c71c55567532d761c6375d709b2c9348ecb19ad5b21715b21ae492c86d92db2472dd15724854b4ba75964a64b4da54b31735b29b29b2172b91d7696e471dd2ca5c65c364a6c85b6edd6b96d96bb49b14d69961b6386586cd5992cb09764a74721b6d325b33b74b7396db6dd6c96cd6d964d2cb6d56191456bb25965725465a69b2cb6992455cb19974861c63b51b11b74b34b3466492b55956b95bd2c45b86c974b71a54b64a74f6c8f4865cd1b1da6d86352db6d55db54b6cb1552c95592c71c564451a6546db69559261561b3c65586156db1b6dbb33b69ae591591b763725ae172c91485d7516e16e191965973567592b959ced9196d5b14b24b24464b23c6435d724d13b2951495ba5b95c93c87c9357218e5a6ba6584c95486972dc61964465b19a7496d863969ae9961b6996d273b6d769a74973709b74ce1adc8e1d6d56192db5dc7596db65b2c76595176db61b2956192ba71b3575d851969911d2c965f6596365c92485952c6c9b71b6995da6b861ae476176b875b356d986995b67467466cd29d0cb34b6dd6bb5da556e46d5b24a75b2186c92c92c86166c6634e1b29a648657252e5d3465cd3465c8dd52baeb85486c8edb558ed659d61719b75d1c7616e4563b6b9246d48e586552db6d66995b86996566bd2dcedd2cb61b61721b6576b72995b6d9675b34b1c6e5955955524764924f3c85d534d59a5dd3592991991d4d94dd95c85cd5c85cd2cb646ec92492bb2c46147cae1b29ae4d14a65965a74674763663765b21b34b21b3576da65d54d65b61869b64869761a6d92452d92da6551cae9b7db24f25564f2cb1592993c91993c929914add754f24751b118516db92cb2c4e94e492cb346f493471c85bd34b59b54b197698e491c71cb2386c6db924924b33d2daedd2c94bd2565997465995da64d61673535969564a65cd986d76576d86d95dadd85dae4324761b6491d86591d95d965b6596575da65a5d94b95d96c965a65525b34b61b69a6146b8eb92452db2db6d56496bb55763a6d92492d90ca7556d87d56db7595c263b248ed735965b5d31db74a4dae9accc64d69a55d251a59598649658d4b2cadcb1d96596d74bd24b55a64aedd29b2b931b71914b2c86386cb65b244e5a69b61951c61a64b61769c6db65b64925b6cb55665ae575d6e4b498d9923259963969751769b6cb4bd73b73d63975a6bb6972c925b1c96566c95d8e1b19a617198e1c69561b2ca65a6985587cb2955dc591bd9194e49199198ecb24d75d1db2976d324b1c72ca5c9244f1d534e391c71df6b659a5b55550bb54d65965d5dd3593492165936c96495db24b2c8e36596656748e4d6cb64b65b75d24f74b7566cd2d86d8dc734b63514b3451b6ec929b618e172ca63d6c3492d5973b1d92476b91152c8ec8ec929a6356c92cc5b92db318e9b2df748e5a5585ca55b2167176b734d2171c764b5dc5d65993137496987486936ca53b5995c71db1d919f216ebb5d55c71c564b15b744e36ec5248e9af12eb96dae9b6c8eca6530bb21b15b65365b6586372156c92491d754f6d86975caed334965974b749256ed67d76db5cb6da6bd7396576496d91d961aeca64571c7595985485975c725763b2c92972bb21a6391cd159658dc855f2153591971bad3d24f1bd1c74d96485475dd11ae19649612658ecd735218ec8558eb36b8e573466b55c65d66bd7555452d96451194c2ed2cc974959f6d71db55aedb6c72dc658e4573f69b74ce595d4e5b5b76586171172195c865c6172bb64b6c2ec92d86c92d86cd299246d5a556f5d6cb1c91c575adc92491b70c92452c51d52c85d935b2491b6ecd2d96ca54b6b36d6694d5559a6456cb2186170d86c96c724735b3471c7248646ec85c4d3b19b245594f3b64ae56596cdd29555569a698dd86db6dc61c6cd236ec75574ca7476491b9211a195d8ed8dd965965b61761b65b29d2475cae58dcd2196ba6b95dd658d5ad97639598e356ba5d8e5a63b6371c955b15964a6d92485db74869924b6ccec86c95c965d1c72336bd1397c96976cae5d64763b356e5659c6db746f485cb6c85cd2d96ca637248cc96dae1869b6146b91bb6b9736ec76996b86b95d85492d92c969864b21855cc687cb6956c85dce9769934924b64b6db5c91d96c8eb95486c95c66596d55b92d86bae9b64ae5951b61721b65b6d374764771b75b2190db2cb75ae5b25d6b6d196d95c964d1cb23d6d86186bb49a61a6492c733721d2bb2952596495b91c8edd63925664963969b59b35865b6b325973ae9a6594b96596155d72c1a9b1b96385da6da5d52d76d8e1d618ccc6da55864ae985da6c863529b2da6596c66c8e5665864aed1adaebd2db6492176d915ae4929d75f15b2371cd25b2596ba61c6c65196c96b92bb6556caf3b53929b6db33919929d29861855b61773b5da6486cb65b21d6d973b63b6cce466d96bd2bb6555caedb6c97476c465d6492db6191cb6b6dd6d4cf3d6b6e4563b6b9246e364c969874a599346ebaf56e4ae365965991c923a64a6ca64929921361d216dbc4db15925aed5618e991dd4dd74d69b1c855969b55b25563b6d95566dce492bb2392cae5553b6d955a6d4749658c676db1cb218e172c96cd2186136cb2b961b6576b72d85471171172585c95465965475992592d555b65969921719b75d1c76186d66d865b5d725ae596d95d6d4975b34b64365f25d6ccf5a545216ec86d92d85bd2d45c72c665a65c6cc61c4d364b29a64a55a64b15769955774661a69ad1b6db7519992b6d16e9a6446cb21861b1b86c8e3a59a559198e16d966485b8e4d2cb19974b1c95d7649246ec91db6dc64b65b3571db598e391965daf496492d75bd13b2b7344f472c7338e472cb239118cd711b336f455b951b15b216ec92d664b24a64ae9d13af4a7166cb238d571566c8e9a696747348ec861861ae4aecac9849861cdbae4ae3aecd5c92cce4d2bb2391cae4b6d92465c934b5d9248dbd54d6dd61461a6cb358ebb24b1c72392cce3723924b1c869d64d2d66c87c859a6b864c7cd518e38e1b1c76d85c724b21b248646648cd64d8ed753ce572471bd2d92daf485cb6dcddb14cf3d2d66c56d92d8d996d87186986cc6dd3471c97471cd218ddf617736f4924a5ca5591c90d361864b246cdc749759652cc76c665523274925f6db65c6bc6597da69d65ce9f6586c56b8dd8eb95c85c85c951b25b6cb5b66dd75964654664759921b69b75d64d7575991952986465daecb5152591546574976595991b57172956c969d75d6d8612e3855b55864715d2cb6dd2386db1c8e445d4e4b34525935919924a5556195d71d96196d91d96576595bb51b6996da7370977492c5716e186386c76171b26cb2176d96d76595dd54ae596dc64561b6576d72d85465171166591c854719714b598646d933496570c77496cb6bb65d2592176c746535474ce5b6d76db65cf576db2dd738ed95586c565b6591c65c92585186db5d921965d6572445966191c96cae1d65c6bb2d66171492585974cd65a65951965ae472d764875addd5dae5b4c64bb7445191b95ba64b2992d64c75d254b75a4686546cd696d5b19769765725761b656e3d29cd4b63864b1175cc5b729b11929b5992546da5d95da6595d554b2485b9518e1b3197576986596d96bae3b6595dc6c8dd56cb6376c77572d96976c6f4964769765b2d76576d965755925b6da7476b969a5cc6c56cd29b29b25
  | 6 => 0x2cb1c924664913c648598e9a5c65cb2cd24724d23d2486c71b72c85585dadc65cb11924b3c65c65d52186465955965cd2455cb23b1c664d5c6d995c759adb6634d54e3a618cbb1c959b1dc5591391c66c861764754b13921adb9138e46eb774d51b2c92cb0da6936185b86152cb1c92446491ba6c93486991b56ca63b1956c70b9244dc71971c564921b2caecb14924a4da54b1ba64569b294649135248ec71572cb3cb1c935b3591595590d76474d6f156db2c959b5cb6d93196595475db294e1aecb6596b92dce99154e4915b2c8ecb1cd24aec65ba5dd61c65b2c2ecb33924b696e5b2975cb1d76d261d25759a6ba5c975d6384972c84db1cb6d529769d1477395185156cb1c72cb3492b93492492471cb2490d35da5596395566965b85191185d8dd86b96c864921924a696e49248e351b6e16db76db5b85156b6d9b19c61d1c85391ca61864b21b5cc7476495c9654f45647256e42e1a6d8615648e4b69b1446351592db24661a646cd91191c71985c924a7472467191591485965c91955392945952c65b72bd2db61f4971cf19964915923b5ca73d15b74921965861863b2c723d649248dd75995492b6ec92496c854b5c35172985c91c85946c76396c76b92526cc59554b248e14dc765923addb6d6db6638d58e372c711c73661961534b2b665b1db1d7595558d555c861929a53a6966186165b66176187492bb4b934d1db6c8e17218f5d24a5da7571b669add965265965923861c657697248e5769265d6596596db49b6d964d25a69969a5c725b35b2185c6e992585977576cadca69a6b95586195555586cb1b921d3c86db5df2cb64d7552395cb69b24525f2c72db5cb1c6e491196192966bd2446dad59746f1951b4bb34924b2c6ec72c52476452132d4f594d863965d5491455b6d9ac9935d1c964969b49963669a6436c963864c647518eda6c77c721b2d734d25d3465556475d6dd751965a69755b5cb7596c
  | _ => 0

private def hashShift : ℕ := 0x50c1214278ca0630e956c5a36008d44e30ac1680000007481df3168ab756eed89001640057a8544006bc259c00000021400000012a0000329109d8426d4a005234df4004ea7c00fa00000007242801a2f66b00000006aaf4008e000000000003ec01005ca5906fc0800000000f2d1ae5873000d80030180f4e8441dc00f0001e1c8e50000014bf00001ec0040bb1c86e001d000005cabc687577390cc6d001d400000003400d26f801c2d00007000e1000017cde740005e006e1e8ca6c26001b40000185b061000051c00000107cdb00340000001800beb02ca3d90491980044a500314000031001ae002f80000005e00040000d160b28100001a83569801a4b42730170cc0a050744800000868f220e03c750030c0cbc5e804fec1002f40c03

private def hashValues : ℕ := 0x2657c1f422495e7f07078c6ec3b074ba9463209831069986310e6b124869325a6d16bf57189eaf640b15926a83894cc547e0510e484e2b4c8535ec08646e263d2001513ace12ed78b49fa8e2f8ed94d12b379447004b91d42b03964e28a85b0a401363a79fd116ab98162828ab00a757c450588877a62083608c5c80447d821e719149bdce265b3a468b1860c0b48365c491e0a3d081e46c36a68b8e021479c2c85030d22cc6e064e83f252d5dd058ab3a1a7935c75710f5bb7c429f1c81a0c0f71a308d0a5333430968099e0637519cde0c01d296347b0b160ae4e3f195d012061ddf29d623ddc4fa22b751a2a52009a0bc54ae4781b6b8b4b6975588d76a853b6542cf89b609e35402252086282e87a7d8fa5554eb208cc9b1c1f394f055348b820b2393688f1b0e1a169166a36cf8032903470227fc84630842891601791004c05e000bc3404

end U43Forest

namespace U43Forest
open U43Cert

private def tag (n : ℕ) := (forestBand (n/4096) >>> (6*(n%4096))) % 64
private def rank (x : Chamber) := tag (U43Action.code x) / 8
private def dir (x : Chamber) := tag (U43Action.code x) % 8

private def rootIndex (n : ℕ) : Fin 291 :=
  let b := (hashShift >>> (9*(n%256))) % 512
  Fin.ofNat 291 ((hashValues >>> (9*((n/256+b)%512))) % 512)

private def chart (n : ℕ) : Chamber :=
  (Fin.ofNat 2835 (n/9), Fin.ofNat 3 (n/3), Fin.ofNat 3 n)

private theorem chart_code (x : Chamber) : chart (U43Action.code x) = x := by
  rcases x with ⟨⟨t,ht⟩,⟨e,he⟩,⟨f,hf⟩⟩
  apply Prod.ext
  · apply Fin.ext
    change (9*t+3*e+f)/9%2835 = t
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (9*t+3*e+f)/3%3 = e
      omega
    · apply Fin.ext
      change (9*t+3*e+f)%3 = f
      omega

private def move (d : ℕ) (x : Chamber) : Chamber :=
  let s := U43Action.step
  match d with
  | 0 => s 5 (s 2 x)
  | 1 => s 3 x
  | 2 => s 5 (s 1 (s 0 x))
  | 3 => s 7 (s 0 x)
  | 4 => s 8 x
  | 5 => s 5 (s 6 (s 0 x))
  | _ => x

private def valid (x : Chamber) : Prop :=
  if rank x = 0 then U43Witness.rep (rootIndex (U43Action.code x)) = x
  else dir x < 6 ∧ rank (move (dir x) x) < rank x
private instance validDec (x : Chamber) : Decidable (valid x) := by unfold valid; infer_instance

private def rangeCheck (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | s, n+1 => p s && rangeCheck p (s+1) n

private theorem at_checked {p : ℕ → Bool} {s n : ℕ} (h : rangeCheck p s n = true)
    {j : ℕ} (hj : j<n) : p (s+j) = true := by
  induction n generalizing s j with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa using ha
    | succ j => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih hb (j:=j) (by omega)

private def check (n : ℕ) := decide (valid (chart n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok0 : rangeCheck check 0 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok1 : rangeCheck check 315 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok2 : rangeCheck check 630 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok3 : rangeCheck check 945 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok4 : rangeCheck check 1260 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok5 : rangeCheck check 1575 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok6 : rangeCheck check 1890 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok7 : rangeCheck check 2205 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok8 : rangeCheck check 2520 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok9 : rangeCheck check 2835 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok10 : rangeCheck check 3150 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok11 : rangeCheck check 3465 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok12 : rangeCheck check 3780 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok13 : rangeCheck check 4095 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok14 : rangeCheck check 4410 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok15 : rangeCheck check 4725 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok16 : rangeCheck check 5040 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok17 : rangeCheck check 5355 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok18 : rangeCheck check 5670 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok19 : rangeCheck check 5985 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok20 : rangeCheck check 6300 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok21 : rangeCheck check 6615 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok22 : rangeCheck check 6930 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok23 : rangeCheck check 7245 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok24 : rangeCheck check 7560 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok25 : rangeCheck check 7875 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok26 : rangeCheck check 8190 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok27 : rangeCheck check 8505 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok28 : rangeCheck check 8820 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok29 : rangeCheck check 9135 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok30 : rangeCheck check 9450 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok31 : rangeCheck check 9765 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok32 : rangeCheck check 10080 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok33 : rangeCheck check 10395 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok34 : rangeCheck check 10710 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok35 : rangeCheck check 11025 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok36 : rangeCheck check 11340 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok37 : rangeCheck check 11655 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok38 : rangeCheck check 11970 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok39 : rangeCheck check 12285 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok40 : rangeCheck check 12600 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok41 : rangeCheck check 12915 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok42 : rangeCheck check 13230 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok43 : rangeCheck check 13545 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok44 : rangeCheck check 13860 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok45 : rangeCheck check 14175 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok46 : rangeCheck check 14490 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok47 : rangeCheck check 14805 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok48 : rangeCheck check 15120 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok49 : rangeCheck check 15435 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok50 : rangeCheck check 15750 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok51 : rangeCheck check 16065 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok52 : rangeCheck check 16380 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok53 : rangeCheck check 16695 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok54 : rangeCheck check 17010 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok55 : rangeCheck check 17325 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok56 : rangeCheck check 17640 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok57 : rangeCheck check 17955 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok58 : rangeCheck check 18270 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok59 : rangeCheck check 18585 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok60 : rangeCheck check 18900 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok61 : rangeCheck check 19215 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok62 : rangeCheck check 19530 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok63 : rangeCheck check 19845 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok64 : rangeCheck check 20160 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok65 : rangeCheck check 20475 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok66 : rangeCheck check 20790 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok67 : rangeCheck check 21105 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok68 : rangeCheck check 21420 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok69 : rangeCheck check 21735 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok70 : rangeCheck check 22050 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok71 : rangeCheck check 22365 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok72 : rangeCheck check 22680 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok73 : rangeCheck check 22995 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok74 : rangeCheck check 23310 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok75 : rangeCheck check 23625 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok76 : rangeCheck check 23940 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok77 : rangeCheck check 24255 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok78 : rangeCheck check 24570 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok79 : rangeCheck check 24885 315 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ok80 : rangeCheck check 25200 315 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem blocks (i : Fin 81) : rangeCheck check (315*i.val) 315 = true := by
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · exact ok41
  · exact ok42
  · exact ok43
  · exact ok44
  · exact ok45
  · exact ok46
  · exact ok47
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok51
  · exact ok52
  · exact ok53
  · exact ok54
  · exact ok55
  · exact ok56
  · exact ok57
  · exact ok58
  · exact ok59
  · exact ok60
  · exact ok61
  · exact ok62
  · exact ok63
  · exact ok64
  · exact ok65
  · exact ok66
  · exact ok67
  · exact ok68
  · exact ok69
  · exact ok70
  · exact ok71
  · exact ok72
  · exact ok73
  · exact ok74
  · exact ok75
  · exact ok76
  · exact ok77
  · exact ok78
  · exact ok79
  · exact ok80

private theorem valid_all (x : Chamber) : valid x := by
  let n := U43Action.code x
  have hn : n < 25515 := by
    dsimp [n, U43Action.code]
    have := x.1.isLt
    have := x.2.1.isLt
    have := x.2.2.isLt
    omega
  have h := at_checked (blocks ⟨n/315,by omega⟩) (j:=n%315) (by omega)
  change check (315*(n/315)+n%315) = true at h
  rw [Nat.div_add_mod] at h
  have hv : valid (chart (U43Action.code x)) := of_decide_eq_true h
  rwa [chart_code] at hv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem fixes (d : Fin 6) : move d U43Action.root = U43Action.root := by
  fin_cases d <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem realizes_moves (G : Type*) [Group G] [MulAction G Chamber]
    (hs : ∀ k : ℕ, ∃ g : G, ∀ x, U43Action.step k x = g • x) (d : Fin 6) :
    ∃ g : G, ∀ x, move d x = g • x := by
  have comp {f h : Chamber → Chamber} (a : ∃ g : G, ∀ x, f x = g • x)
      (b : ∃ g : G, ∀ x, h x = g • x) : ∃ g : G, ∀ x, f (h x) = g • x := by
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u*v,fun x => by rw [hu,hv,mul_smul]⟩
  fin_cases d
  · exact comp (f:=U43Action.step 5) (h:=U43Action.step 2) (hs 5) (hs 2)
  · exact hs 3
  · exact comp (f:=U43Action.step 5) (h:=fun x => U43Action.step 1 (U43Action.step 0 x)) (hs 5)
      (comp (f:=U43Action.step 1) (h:=U43Action.step 0) (hs 1) (hs 0))
  · exact comp (f:=U43Action.step 7) (h:=U43Action.step 0) (hs 7) (hs 0)
  · exact hs 8
  · exact comp (f:=U43Action.step 5) (h:=fun x => U43Action.step 6 (U43Action.step 0 x)) (hs 5)
      (comp (f:=U43Action.step 6) (h:=U43Action.step 0) (hs 6) (hs 0))

theorem represents (G : Type*) [Group G] [MulAction G Chamber]
    (hs : ∀ k : ℕ, ∃ g : G, ∀ x, U43Action.step k x = g • x) :
    BooleanPrincipal.Represents G U43Action.root (Set.range U43Witness.rep) := by
  have aux (n : ℕ) : ∀ x : Chamber, rank x = n →
      ∃ w ∈ Set.range U43Witness.rep, ∃ g : G, g • U43Action.root = U43Action.root ∧ g • w = x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      have hv := valid_all x
      by_cases hz : rank x = 0
      · rw [valid, if_pos hz] at hv
        exact ⟨x,⟨_,hv⟩,1,one_smul _ _,one_smul _ _⟩
      · rw [valid, if_neg hz] at hv
        let d : Fin 6 := ⟨dir x,hv.1⟩
        obtain ⟨g,hg⟩ := realizes_moves G hs d
        have hg0 : g • U43Action.root = U43Action.root := (hg _).symm.trans (fixes d)
        obtain ⟨w,hw,k,hk,hy⟩ := ih (rank (move d x)) (hx ▸ hv.2) (move d x) rfl
        refine ⟨w,hw,g⁻¹*k,?_,?_⟩
        · rw [mul_smul,hk]
          exact (congrArg (fun y : Chamber => g⁻¹ • y) hg0.symm).trans (inv_smul_smul g U43Action.root)
        · rw [mul_smul,hy,hg,inv_smul_smul]
  exact fun x => aux (rank x) x rfl

end U43Forest


namespace U43Gallery
open U43Cert U43Action BooleanPrincipal

private def codes : Array Nat := #[
0,
9,
61924877131186194,
1126282161684498,
781684604931,
8590491651,
458890726217293157051238982483986,
2536510135130572512425828548626,
8723623250481581380547936259,
19357349256251322663469059,
43855387705290467964387881227722643505158,
5754485509747491890594721952454042234184925193,
9436046295058,
7712858139182837293446060139309522562232338743314,
5752481910555554263906803407061757789717659657,
10076377008011121321129716840623047358640277815314,
10590189487678052413659564653719704757179955937298,
43708506881003040336639244381924836802563,
12131613685507703549853648636630320355031432953874,
4298113042,
5720598570653935731315904282248825765506973714,
5717288277868400382451040187409676323617636370,
142770182,
18872088920082,
119213359526387543550796644494567141739626499,
146653687723890703631181210215672946065178627,
32774,
8592556050,
43752371739526138215149975102459942043651,
43710500738208524913187352910475695783939,
78696244893576696552447672338,
267845634,
85659657614556960598755246098,
5920675242371004851775825568345186584017895433,
98203625470757100529883545618,
99596329265764457076084441106,
45332835894640537493021491922903799693330,
235597181295095785942355331877609476394057746,
23626377145840108817076889310522812432390,
5962228119774988112129440385227953916040052745,
179148192711593707642951758869130057144598546,
45560135616079009884307622761157987139602,
23829750580751139537340300004331985469446,
9681146499712829172088850,
65538,
43906397212449243533800898229392746872841,
19506104935377476946755602,
19527355746681213886136338,
168470782352975150080523814111838214,
929789803133828422205443,
2658206373411579923790968782866,
45703527189096833059502046644969709535238,
45727619621349462890275404143589753618450,
266174209759020163111009353915485987950559250,
3143013482028473006459427008421783312288055305,
996198081799182808023043,
2666910705721590578026788814866,
45853066479483107823558814779496794718214,
415489246067106316597083827477531157164069274648585,
24206589592635076072699269854539514281987,
792376856058439787694520682583770392049214364483587,
24368092026232671551914403584249238814723,
201885982769544098889169580837512746684121106,
45514941509277214370068052362256601579538,
153276238573587623314301714629098542445101074,
46176237492609605573340935248705135050770,
3201814723646540299966534685555906878040309769,
1190186396190098122244102,
156348283728378496315009007634,
159133688662041796440293376018,
796076310302529621415624013305407156426644183351302,
353635383046739419841344401933631494,
2808351822850268817353676055891679313922,
6082966669231119866386390226632637115281178633,
425537146743362422744108461378471411270788949999625,
6104135116213510915339914755892626208081838089,
231765510136504022236551627603417592695881746,
45533550838125512550096439366088358101010,
3258263915556847734096029367563232551684308998,
803780652173796351419402547656412075714733157285891,
46816265655607408942005690144568522571794,
134459772134215337790110744984770154272391186,
805116566126527704753790923232424376207237857574918,
2120472288659987556701413605549083230214,
357681754634035844383641049451397122,
3314713107534168760867813764460578572487262211,
46829558021766156532054926680711422803986,
183939569152784006183573148289212538120306706,
73901818867020759043,
19351372465009145158434834,
334614140621287808358287723021238278,
22129654957504966788017827160819861684233,
384808895063875901381549920836220921692468812972050,
167324817351348618561540216844746755,
760494753837123160844686520399137895546219551260690,
150042506947528392710,
19668142371568475403976722,
19707987642762982165315602,
756053124956317699433091720575191413748340991459346,
43886458635318766197922934985548807798793,
384272246359602059152029644279920680136016600760338,
20947249372837122164293635,
3335097537986565116870077060149771231724830729,
813029287701867354558171972453755366251457638203395,
3351561885635195463952469611748088077385990153,
813854243110626110225161663523762454392996502863878,
47402293528168647758613284670040879693827,
47527906532088411257508010408677617467395,
21135850323149901964935171,
820328288124896258465179726250424824436497499979779,
831321033798670075770280324407356354063696305094662,
2359760602879678497260247326041195872258,
357245679423193593534367559512653830,
833376286132813558173032929854448301236262542409734,
39340347685448189475220575863832594,
2292565965764741735841794,
840364144084784664249102487071497545622102666674182,
841440296980131324274851452833550614150885567102994,
464495596729704302932095873392480842348459986386953,
856806163034447286958670567020652973198383548235782,
380910361452822855989794043584249858,
1761584340094436725191078722430969217030,
48786879958348954975174008150294546,
860197329338061052410470573095809027393561866305542,
6187066643119679545780578398318575982011908102,
860930939999310580489522262294162469324508157837330,
147679787962604224515,
22111045608370274368012767724036202954761,
758439501479396501570269894030800325090117455708178,
758930478257503753083596305436078182802205420027922,
333458034414859451004092152128503811,
5882084204580216966091520756526927099936669702,
2614259165774687974881994604562,
152186236708337418242,
5828596851612186834377986723667945644889243654,
776083272001211133668144471234606419068456867332105,
5951622115514779644930182324157555122803605510,
433255760896495762598163341081917649041212594061321,
8166455745785477930896813228923661844498,
8286085352690724769130249458613784412178,
6653229821244981057682620672858157115721285635,
897514431968643328959051376010805236913061081120777,
52397570442385767555284776334279043448850,
6878765250221107325054166939931620047997763593,
3420903792310692115765166889134402678254370819,
6547474697282417435242089934579481128892497938,
906043729253628165559525922796754044948157215408146,
551870732739843712458766352385,
72561711106265165430534253694287890,
789679337149984054373421009803921994040352253542409,
912140977915181623764259524919660583297730319351826,
818247344920666445137250466919596124891538184339465,
1292975254256260048147720635572183401863741446,
3545649533450263979662120235001532340171112450,
904228256511766962486374505178945186129985231912978,
890686427174524423651718973631741780369252658708498,
7013180532256386076120516144528258962568413190,
919642649021252658603093512208954475519087854878738,
3298161638913338601337645785061702010005880841,
3355307736558599143084760136936759477164736518,
6080200830527803086083774122914543455019630598,
10260490642281254133995596369797644812306,
926002513523198769337868639997787978040235878383625,
7112489294555138444291620212921259787904778243,
54383452218741316953321569812789693251602,
7135900902552972160637297075492039309354237958,
7141389017562538766885407765359163696279584786,
6073906921774260788574562687851192050454134790,
83894507472305536279914780350349330,
54706457074467418528719155593630489673734,
46814770256632740497289341004996169334787,
7142085919862467200485417371061308853234302994,
11402962104658389326756418538108600975378,
7213801658039563811817398752699530788073275398,
343553680847265712274554091364941842,
342640965451675384368148356256497682,
397597132740746053686817523912905588443111150321682,
347620335008600728967266348822954002,
45612474361676448404551438204676132208646,
20274602157786788891131905,
1390749201314488862962218565650,
3066615418388743890892486748943708974563065865,
3228906845248858905503051407231159505826349065,
179742817488511051109671493665030162,
779186132310529369669231619636890042421766014369810,
2757861305985022170473930326022,
502506347539521582390817958009101948921470418550793,
1427827369802125722195666795974140299058380806,
6959867405190040697567686016310192140492079122,
26783982279162227104752391546808847335427,
818407198144182551453251689118701893436249292013577,
259220046111853690787648290889793545,
401404625091173383144501307722563593,
4167026213640194514336317294103966209594785798,
95710286338159883344649397713403910,
964823946687499870537362163343016136664345088622601,
56219794705258616349507662712635665154066,
56251862571577910463904263206459439251458,
50485574820085261652058543062155270,
1672089468036777752045763031314818376414986242,
263814047052910057805510411461853193,
861156447186541730813580077807886418358967066689545,
506411327019143615609857825284038177455431881719817,
1686203213566343280496955576924902156891258882,
395380703480311456382681746759352329,
264787609793342467556083606159949825,
56500928571014372020679593021133615005714,
7056824119153158853865376797719029878476668931,
892684588927748279865857295061159500606976491520009,
432573855852924507346951306878058498,
56796185588706883756289994578651200290818,
251629296522148634464003651999629321,
807514360651958706855932819275733995944397514211337,
9538888550940412297848774745711836790802,
6975090392988506960040410515166280805851463698,
6143248828894617459570261760661383691041308673,
9975541088450001699814147366282634854418,
6955925544543088966040059734021010619915436050,
444045835774792011251321169181869632078222753792009,
494560689048945283885586939791586211423879174,
1061226132961331986007779389887315145665839110,
6358504931043502613361653824386365059036807169,
903851460246163226313047454268381660897582181777426,
7142630374781060370493419544726227960822366226,
913705253582194444861835444540691672551443043188754,
928377471716242207947274307526260950054421367095314,
57003380575279657501083127629966702837766,
6206754169334569308042214541843098611448545289,
6292560427596699420568291716314301606064488450,
1648320067601498501306572537858,
802660650290213881723250442243,
6262419344733080580081121062795428994064318473,
440742658556346291743891318134439939,
27699162736504754903011805326574048804867,
14315968269381837845226593234495667699730,
3391633842870469443480739080117044264771420163,
394508553213482506775205346836742153,
236082710833910047566983649652244489,
811111052184580113660949950789853727672444491530249,
7353356604821991380155562483162154092999901190,
14477473664289767634483716580313232572434,
110728175147062980609550534491275270,
389077896648431876533936365369819145,
1847707307259693780147491766273,
6698681003708441927448546112239718496999636993,
58177762469643197557771314565825490190345,
957733326052994330384710855089146812232608296599570,
444758606382026596505932324770086914,
6400232034477052223341150865023033233043521539,
36950660185336840152027093998735679946761,
6542226142492590597768825970954967264113852434,
426359247424197592179025038207924045410304850919433,
3095163855051047145292621316099,
116569509112914661691647342861647878,
922756927490053105283345246650633071920725134802962,
407142637878915518170632384547575867787802402357257,
3108168295792727151246101565826476306585223177,
2666020928563531648305707515910,
352320819295782671365181456031154194,
2657316596253966853834611261446,
5998118653441915090302525314617291313688477705,
3312700953105803697743843277824778633217,
3132211476109737641388670120761054889485205506,
2729195038248280409704859893762,
348453187855993891055281140084113426,
349594082100531607527282408788983826,
11277318555445985530773507,
2569838458510798728614802938840040505347,
182754778293894052591195276356616210,
1430518327598847616502908092422,
584029813374982,
78718455463479738377,
78313128404639940617,
35483845900886356816979091502944297025554,
78480459237271443443473552656990211,
77157056730936932378561138703106051,
59649229086847358332664299076868832362514,
854457400259520264604939885058397728157859849,
2745878342217655615650618572803,
2770598645978085865794811101187,
5123253611085367586848786,
5183241177558338038136850,
76272982161235640338,
148814703723063279634,
23421568013913489410,
23777898875989426182,
1164108227346434,
155196353104269672457,
159736016163275276297,
598151773224962,
1144643286892550
]
private def unpack (u : Nat) : Chamber :=
 (⟨(u/9)%2835,Nat.mod_lt _ (by decide)⟩,⟨(u/3)%3,Nat.mod_lt _ (by decide)⟩,⟨u%3,Nat.mod_lt _ (by decide)⟩)
private def axis (w : Nat) : Fin 3 := ⟨((w >>> 15)%4)%3,Nat.mod_lt _ (by decide)⟩

private def stepOK (z x y : Chamber) (i : Fin 3) : Bool := decide
  (coord i root ≠ coord i z ∧ ∀ j : Fin 3, j ≠ i → coord j x = coord j y)

private def checkPath (z : Chamber) : Nat → Nat → Chamber → Bool
  | 0, _, x => x == z
  | n+1, w, x =>
    if w=0 then x == z else
      let y := unpack (w%32768)
      stepOK z x y (axis w) && checkPath z n (w >>> 17) y

private theorem path_sound (S : Set (Fin 3)) (z : Chamber) (hz : mask coord S root z)
    {n w : Nat} {x : Chamber} (hp : checkPath z n w x=true) : panels coord S x z := by
  induction n generalizing w x with
  | zero =>
    have he : x=z := beq_iff_eq.mp hp
    exact he ▸ (panels coord S).refl' x
  | succ n ih =>
    by_cases hw : w=0
    · have he : x=z := by simpa [checkPath,hw] using hp
      exact he ▸ (panels coord S).refl' x
    · simp only [checkPath,if_neg hw,Bool.and_eq_true] at hp
      let i := axis w
      let y := unpack (w%32768)
      have h : coord i root ≠ coord i z ∧ ∀ j : Fin 3, j ≠ i → coord j x = coord j y :=
        of_decide_eq_true hp.1
      have his : i ∈ S := by
        by_contra hi
        exact h.1 (hz i hi)
      have hxy : panels coord S x y := Relation.EqvGen.rel x y ⟨i,his,fun j hj => h.2 j hj⟩
      exact (panels coord S).trans' hxy (ih hp.2)

private def checkRep (j : Nat) : Bool :=
  checkPath (U43Witness.rep ⟨j%291,Nat.mod_lt _ (by decide)⟩) 10 (codes.getD j 0) root

private def sweep (f : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | i,n+1 => f i && sweep f (i+1) n

private theorem sweep_sound {f : Nat → Bool} {s n : Nat} (h : sweep f s n=true)
    {k : Nat} (hk : k<n) : f (s+k)=true := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero => simpa using ha
    | succ k => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih hb (k:=k) (by omega)

set_option maxRecDepth 16000 in
private theorem block0 : sweep checkRep 0 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block8 : sweep checkRep 8 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block16 : sweep checkRep 16 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block24 : sweep checkRep 24 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block32 : sweep checkRep 32 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block40 : sweep checkRep 40 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block48 : sweep checkRep 48 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block56 : sweep checkRep 56 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block64 : sweep checkRep 64 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block72 : sweep checkRep 72 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block80 : sweep checkRep 80 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block88 : sweep checkRep 88 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block96 : sweep checkRep 96 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block104 : sweep checkRep 104 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block112 : sweep checkRep 112 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block120 : sweep checkRep 120 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block128 : sweep checkRep 128 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block136 : sweep checkRep 136 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block144 : sweep checkRep 144 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block152 : sweep checkRep 152 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block160 : sweep checkRep 160 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block168 : sweep checkRep 168 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block176 : sweep checkRep 176 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block184 : sweep checkRep 184 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block192 : sweep checkRep 192 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block200 : sweep checkRep 200 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block208 : sweep checkRep 208 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block216 : sweep checkRep 216 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block224 : sweep checkRep 224 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block232 : sweep checkRep 232 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block240 : sweep checkRep 240 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block248 : sweep checkRep 248 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block256 : sweep checkRep 256 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block264 : sweep checkRep 264 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block272 : sweep checkRep 272 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block280 : sweep checkRep 280 8=true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem block288 : sweep checkRep 288 3=true := by decide +kernel

private theorem all_reps (j : Fin 291) : checkRep j = true := by
  have hj := j.isLt
  by_cases h0 : j.val < 8
  · have hw := sweep_sound block0 (k:=j.val-0) (by omega)
    simpa only [show 0+(j.val-0)=j.val by omega] using hw
  by_cases h8 : j.val < 16
  · have hw := sweep_sound block8 (k:=j.val-8) (by omega)
    simpa only [show 8+(j.val-8)=j.val by omega] using hw
  by_cases h16 : j.val < 24
  · have hw := sweep_sound block16 (k:=j.val-16) (by omega)
    simpa only [show 16+(j.val-16)=j.val by omega] using hw
  by_cases h24 : j.val < 32
  · have hw := sweep_sound block24 (k:=j.val-24) (by omega)
    simpa only [show 24+(j.val-24)=j.val by omega] using hw
  by_cases h32 : j.val < 40
  · have hw := sweep_sound block32 (k:=j.val-32) (by omega)
    simpa only [show 32+(j.val-32)=j.val by omega] using hw
  by_cases h40 : j.val < 48
  · have hw := sweep_sound block40 (k:=j.val-40) (by omega)
    simpa only [show 40+(j.val-40)=j.val by omega] using hw
  by_cases h48 : j.val < 56
  · have hw := sweep_sound block48 (k:=j.val-48) (by omega)
    simpa only [show 48+(j.val-48)=j.val by omega] using hw
  by_cases h56 : j.val < 64
  · have hw := sweep_sound block56 (k:=j.val-56) (by omega)
    simpa only [show 56+(j.val-56)=j.val by omega] using hw
  by_cases h64 : j.val < 72
  · have hw := sweep_sound block64 (k:=j.val-64) (by omega)
    simpa only [show 64+(j.val-64)=j.val by omega] using hw
  by_cases h72 : j.val < 80
  · have hw := sweep_sound block72 (k:=j.val-72) (by omega)
    simpa only [show 72+(j.val-72)=j.val by omega] using hw
  by_cases h80 : j.val < 88
  · have hw := sweep_sound block80 (k:=j.val-80) (by omega)
    simpa only [show 80+(j.val-80)=j.val by omega] using hw
  by_cases h88 : j.val < 96
  · have hw := sweep_sound block88 (k:=j.val-88) (by omega)
    simpa only [show 88+(j.val-88)=j.val by omega] using hw
  by_cases h96 : j.val < 104
  · have hw := sweep_sound block96 (k:=j.val-96) (by omega)
    simpa only [show 96+(j.val-96)=j.val by omega] using hw
  by_cases h104 : j.val < 112
  · have hw := sweep_sound block104 (k:=j.val-104) (by omega)
    simpa only [show 104+(j.val-104)=j.val by omega] using hw
  by_cases h112 : j.val < 120
  · have hw := sweep_sound block112 (k:=j.val-112) (by omega)
    simpa only [show 112+(j.val-112)=j.val by omega] using hw
  by_cases h120 : j.val < 128
  · have hw := sweep_sound block120 (k:=j.val-120) (by omega)
    simpa only [show 120+(j.val-120)=j.val by omega] using hw
  by_cases h128 : j.val < 136
  · have hw := sweep_sound block128 (k:=j.val-128) (by omega)
    simpa only [show 128+(j.val-128)=j.val by omega] using hw
  by_cases h136 : j.val < 144
  · have hw := sweep_sound block136 (k:=j.val-136) (by omega)
    simpa only [show 136+(j.val-136)=j.val by omega] using hw
  by_cases h144 : j.val < 152
  · have hw := sweep_sound block144 (k:=j.val-144) (by omega)
    simpa only [show 144+(j.val-144)=j.val by omega] using hw
  by_cases h152 : j.val < 160
  · have hw := sweep_sound block152 (k:=j.val-152) (by omega)
    simpa only [show 152+(j.val-152)=j.val by omega] using hw
  by_cases h160 : j.val < 168
  · have hw := sweep_sound block160 (k:=j.val-160) (by omega)
    simpa only [show 160+(j.val-160)=j.val by omega] using hw
  by_cases h168 : j.val < 176
  · have hw := sweep_sound block168 (k:=j.val-168) (by omega)
    simpa only [show 168+(j.val-168)=j.val by omega] using hw
  by_cases h176 : j.val < 184
  · have hw := sweep_sound block176 (k:=j.val-176) (by omega)
    simpa only [show 176+(j.val-176)=j.val by omega] using hw
  by_cases h184 : j.val < 192
  · have hw := sweep_sound block184 (k:=j.val-184) (by omega)
    simpa only [show 184+(j.val-184)=j.val by omega] using hw
  by_cases h192 : j.val < 200
  · have hw := sweep_sound block192 (k:=j.val-192) (by omega)
    simpa only [show 192+(j.val-192)=j.val by omega] using hw
  by_cases h200 : j.val < 208
  · have hw := sweep_sound block200 (k:=j.val-200) (by omega)
    simpa only [show 200+(j.val-200)=j.val by omega] using hw
  by_cases h208 : j.val < 216
  · have hw := sweep_sound block208 (k:=j.val-208) (by omega)
    simpa only [show 208+(j.val-208)=j.val by omega] using hw
  by_cases h216 : j.val < 224
  · have hw := sweep_sound block216 (k:=j.val-216) (by omega)
    simpa only [show 216+(j.val-216)=j.val by omega] using hw
  by_cases h224 : j.val < 232
  · have hw := sweep_sound block224 (k:=j.val-224) (by omega)
    simpa only [show 224+(j.val-224)=j.val by omega] using hw
  by_cases h232 : j.val < 240
  · have hw := sweep_sound block232 (k:=j.val-232) (by omega)
    simpa only [show 232+(j.val-232)=j.val by omega] using hw
  by_cases h240 : j.val < 248
  · have hw := sweep_sound block240 (k:=j.val-240) (by omega)
    simpa only [show 240+(j.val-240)=j.val by omega] using hw
  by_cases h248 : j.val < 256
  · have hw := sweep_sound block248 (k:=j.val-248) (by omega)
    simpa only [show 248+(j.val-248)=j.val by omega] using hw
  by_cases h256 : j.val < 264
  · have hw := sweep_sound block256 (k:=j.val-256) (by omega)
    simpa only [show 256+(j.val-256)=j.val by omega] using hw
  by_cases h264 : j.val < 272
  · have hw := sweep_sound block264 (k:=j.val-264) (by omega)
    simpa only [show 264+(j.val-264)=j.val by omega] using hw
  by_cases h272 : j.val < 280
  · have hw := sweep_sound block272 (k:=j.val-272) (by omega)
    simpa only [show 272+(j.val-272)=j.val by omega] using hw
  by_cases h280 : j.val < 288
  · have hw := sweep_sound block280 (k:=j.val-280) (by omega)
    simpa only [show 280+(j.val-280)=j.val by omega] using hw
  by_cases h288 : j.val < 291
  · have hw := sweep_sound block288 (k:=j.val-288) (by omega)
    simpa only [show 288+(j.val-288)=j.val by omega] using hw
  omega

theorem rep_connected (S : Set (Fin 3)) (z : Chamber) (hz : z ∈ Set.range U43Witness.rep)
    (hm : mask coord S root z) : panels coord S root z := by
  obtain ⟨j,rfl⟩ := hz
  have ht := all_reps j
  simp only [checkRep,Nat.mod_eq_of_lt j.isLt] at ht
  exact path_sound S _ hm ht

theorem axes_nontrivial (i : Fin 3) :
    ∃ z : Chamber, mask coord {i} root z ∧ coord i root ≠ coord i z := by
  fin_cases i
  · refine ⟨unpack 9, ?_, ?_⟩
    · intro j hj; fin_cases j <;> first | contradiction | decide +kernel
    · decide +kernel
  · refine ⟨unpack 6, ?_, ?_⟩
    · intro j hj; fin_cases j <;> first | contradiction | decide +kernel
    · decide +kernel
  · refine ⟨unpack 2, ?_, ?_⟩
    · intro j hj; fin_cases j <;> first | contradiction | decide +kernel
    · decide +kernel

end U43Gallery

namespace BooleanCounter
open BooleanPrincipal BooleanOrbitPaths

theorem certificate_of_word_data {P X I R J K : Type} [Group P] [MulAction P X]
    {V : I → Type} (coord : (i:I) → X → V i) (o : X)
    (step : Nat → X → X) (realize : Realizes P step)
    (rep : R → X) (transport : R → List Nat) (panel : J → X) (axisOf : J → I)
    (shortWord : R → K → List Nat) (path : R → J → List K)
    (hr : Represents P o (Set.range rep)) (hpr : Preserves coord P)
    (axis : ∀ i, ∃ z, mask coord {i} o z ∧ coord i o ≠ coord i z)
    (connected : ∀ (S : Set I) z, z ∈ Set.range rep → mask coord S o z → panels coord S o z)
    (reached : ∀ r, run step (transport r) o = rep r)
    (ok : ∀ r k, run step (shortWord r k) o = o ∨ run step (shortWord r k) o = rep r ∨ run step (shortWord r k) (rep r) = o)
    (endpoint : ∀ r j, coord (axisOf j) o ≠ coord (axisOf j) (rep r) → run (fun k => run step (shortWord r k)) (path r j) o = panel j)
    (cover : ∀ i s, mask coord {i} o (rep s) → rep s = o ∨ ∃ j, axisOf j = i ∧ panel j = rep s) :
    Certificate coord P o := by
  refine ⟨?_,hpr,axis,connected_of_representatives coord o _ hr hpr connected,?_⟩
  · intro y
    obtain ⟨_,⟨i,rfl⟩,g,_,hgy⟩ := hr y
    obtain ⟨k,hk⟩ := realizes_run step realize (transport i)
    refine ⟨g*k,?_⟩
    rw [mul_smul,← hk,reached,hgy]
  · exact forces_panel_of_paths coord o rep panel axisOf (fun r k => run step (shortWord r k)) path hr hpr
      (fun r k => realizes_run step realize _) ok endpoint cover

end BooleanCounter

namespace U43Final
open U43Cert U43Action BooleanPrincipal BooleanOrbitPaths

private theorem action_certificate : Certificate coord G root :=
  BooleanCounter.certificate_of_word_data coord root step realize
    U43Witness.rep U43Witness.transport U43Witness.panel U43Witness.axisOf
    U43Witness.shortWord U43Witness.path (U43Forest.represents G realize) preserves
    U43Gallery.axes_nontrivial U43Gallery.rep_connected U43Witness.reached
    U43Witness.shortWord_ok U43Witness.endpoint U43Witness.panel_cover

end U43Final

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247916.main) := by
  exact BooleanCounter.from_numeric U43Cert.coordA U43Cert.coordB U43Cert.coordC U43Action.root
    U43Final.action_certificate U43Cert.edgeAB U43Cert.edgeBC U43Cert.edgeAC U43Cert.flat U43Cert.noFactor
