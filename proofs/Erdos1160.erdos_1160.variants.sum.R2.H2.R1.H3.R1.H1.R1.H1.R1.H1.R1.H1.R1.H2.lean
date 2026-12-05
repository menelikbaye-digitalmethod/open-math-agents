import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
open scoped commutatorElement BigOperators Matrix
namespace Z
noncomputable section
open scoped Classical
open CategoryTheory (isIsomorphicSetoid inducedFunctor InducedCategory)
open Nat (card card_eq_fintype_card card_pos card_zpowers prime_two)
open Module (finrank natCard_eq_pow_finrank Dual)
open LinearMap (ker range proj ext)
open Submodule (finrank_mono finrank_le)
open Subgroup (center closure zpowers map_mono relIndex_ker card_top mem_bot zpowers_le subgroupOfEquivOfLe)
open MonoidHom (map_closure)
open QuotientGroup (mk')
open Submodule.Quotient (induction_on)
open Finset (univ sum_mul sum_const card_univ sum_le_sum sum_add_distrib mem_filter mem_univ)
open Subtype (val_injective)
abbrev ᾚ := FiniteGrp.{0}
abbrev ᾛ := @Subgroup
abbrev ᾜ := @Submodule
abbrev ᾝ := @Finset
abbrev ᾞ := @Finite
abbrev ᾟ := @Group
abbrev ᾠ := @AddCommGroup
abbrev ᾡ := @Module
abbrev ᾢ := @Multiplicative
abbrev ᾣ := @Additive
abbrev ᾤ := @isIsomorphicSetoid
abbrev ᾥ {α β} := @Function.Surjective α β
abbrev ᾦ {α β} := @Function.Injective α β
abbrev ᾧ {R M} [Ring R] [ᾠ M] [ᾡ R M] (p : ᾜ R M) (x : M) := Submodule.Quotient.mk (p := p) x
abbrev ᾨ {α : Sort*} {p : α → Prop} {a b : Subtype p} := @Subtype.ext α p a b
abbrev ᾩ {α : Sort*} {p : α → Prop} := @Subtype.val α p
abbrev ᾪ {a b : α × β} := @Prod.ext _ _ a b
abbrev ᾫ {α β} [ᾞ α] := @Finite.of_surjective α β _
abbrev ᾬ (α : Type*) [ᾞ α] := Fintype.ofFinite α
abbrev ᾭ := Finset.range
abbrev ᾮ {n m} := @Nat.mul_le_mul_right n m
abbrev ᾯ (k : ℕ) {n m : ℕ} (h : n ≤ m) := Nat.mul_le_mul_left k h
abbrev ᾰ {a b c d} := @Nat.mul_le_mul a b c d
abbrev ᾱ {n i j : ℕ} (hn : 0 < n) (h : i ≤ j) := Nat.pow_le_pow_right hn h
abbrev ᾲ {i j : ℕ} (h : i ≤ j) := @Nat.pow_le_pow_left i j h
abbrev ᾳ {α β} [ᾞ β] := @Nat.card_le_card_of_injective α β _
abbrev ᾴ {α β} := @Nat.card_congr α β
abbrev ᾶ := Nat.card_zmod
abbrev ᾷ := Nat.card_fin
abbrev Ᾰ := Nat.mul_comm
abbrev Ᾱ := Nat.zero_le
abbrev Ὰ {a} := @Nat.pow_right_injective a
abbrev Ά := Nat.card_prod
abbrev ᾼ {α : Type*} := @Nat.card_coe_set_eq α
abbrev ι {α : Sort*} {β : Sort*} (f : α → β) {a b : α} (h : a = b) := congrArg f h
abbrev ῂ {α : Sort*} {β : α → Sort*} {f g : ∀ x, β x} := @congrFun α β f g
abbrev ῃ (G : Type) [ᾟ G] [ᾞ G] := FiniteGrp.of G
abbrev ῄ {α} := (@Multiplicative.toAdd α).injective
abbrev ῆ {α} := @Multiplicative.ofAdd α
abbrev ῇ {α} (s : Setoid α) := Quotient.mk s
abbrev Ὲ {α} [PartialOrder α] {a b} := @le_antisymm α _ a b
abbrev Έ {F α β} [Mul α] [Mul β] [FunLike F α β] [MulHomClass F α β] (f : F) := map_mul f
abbrev Ὴ {G} [Semigroup G] (a b c : G) := mul_assoc a b c
abbrev Ή {M} [Monoid M] (a : M) := pow_add a
abbrev ῌ (R : Type*) [DivisionRing R] := Module.finrank_self R
section
variable {G H} [ᾟ G] [ᾟ H]
abbrev ῐ {s : Set G} := @Subgroup.subset_closure G _ s
abbrev ῑ (K : ᾛ G) {s : Set G} := @Subgroup.closure_le G _ K s
abbrev ῒ (f : G →* H) {K : ᾛ G} := @Subgroup.map_eq_bot_iff G _ H _ K f
abbrev ΐ {z : G} (h : z ∈ Subgroup.center G) := Subgroup.mem_center_iff.mp h
abbrev ῖ {z : G} (h : ∀ g, g * z = z * g) := Subgroup.mem_center_iff.mpr h
abbrev ῗ (N : ᾛ G) [N.Normal] := QuotientGroup.mk'_surjective N
abbrev Ῐ (N : ᾛ G) [N.Normal] := QuotientGroup.ker_mk' N
abbrev Ῑ {N : ᾛ G} [N.Normal] (x : G) := @QuotientGroup.eq_one_iff G _ N _ x
abbrev Ὶ {a b : G} := @commutatorElement_eq_one_iff_mul_comm G _ a b
abbrev Ί (a b : G) := commutatorElement_def a b
abbrev ῠ (f : G →* H) (a b : G) := map_commutatorElement f a b
abbrev ῡ [ᾞ G] {φ : G →* H} (h : ᾥ φ) := frattini_le_comap_frattini_of_surjective h
abbrev ῢ (a b : G) := inv_mul_cancel_right a b
end
section
variable {R M N} [Ring R] [ᾠ M] [ᾠ N] [ᾡ R M] [ᾡ R N]
abbrev ΰ (p : ᾜ R M) := Submodule.Quotient.mk_surjective p
abbrev ῤ (p : ᾜ R M) {x : M} := Submodule.Quotient.mk_eq_zero p (x := x)
abbrev ῥ (p : ᾜ R M) {x y : M} := Submodule.Quotient.eq p (x := x) (y := y)
abbrev ῦ {p : ᾜ R M} (x : M) := Submodule.Quotient.mk (p := p) x
abbrev ῧ {f : M →ₗ[R] N} := LinearMap.ker_eq_bot (f := f)
end
section
variable {R M N} [DivisionRing R] [ᾠ M] [ᾠ N] [ᾡ R M] [ᾡ R N]
abbrev Ῠ [Module.Finite R M] (f : M →ₗ[R] N) := LinearMap.finrank_range_add_finrank_ker f
abbrev Ῡ {f : M →ₗ[R] N} (hf : ᾦ f) := LinearMap.finrank_range_of_inj hf
end
section
abbrev ᾇ := ZMod 2
lemma ᾎ : (2:ᾇ)=0 := rfl
lemma ἲ (a : ᾇ) : a+a=0 := (show ∀ a : ᾇ,a+a=0 by decide) a
lemma ἠ (a : ᾇ) : a=0 ∨ a=1 := (show ∀ a : ᾇ,a=0 ∨ a=1 by decide) a
def ᾏ {M N : Type*} [ᾠ M] [ᾠ N] [ᾡ ᾇ M] [ᾡ ᾇ N]
    (f : M → N) (h : ∀ x y, f (x + y) = f x + f y) : M →ₗ[ᾇ] N :=
  ⟨⟨f, h⟩, λ k x => by rcases ἠ k with rfl | rfl <;> [simpa using add_left_cancel (a := f 0) (by simpa using (h 0 0).symm); simp]⟩
def ᾐ {M : Type*} [ᾠ M] [ᾡ ᾇ M] (s : Set M) (a : 0 ∈ s) (b : ∀ {x y}, x ∈ s → y ∈ s → x + y ∈ s) : ᾜ ᾇ M :=
  ⟨⟨⟨s, b⟩, a⟩, λ k _ hx => by rcases ἠ k with rfl | rfl <;> simpa⟩
variable {G : Type*} [ᾟ G]
abbrev ᾑ (G : Type*) := G → ᾇ
abbrev ᾒ (G : Type*) := G → G → ᾇ
abbrev ᾓ (G : Type*) := G → G → G → ᾇ
def ᾔ (F : ᾒ G) (x y z : G) : ᾇ := F y z + F (x*y) z + F x (y*z) + F x y
structure ὔ (G : Type*) [ᾟ G] where
  val : ᾒ G
  À : ∀ x,val 1 x=0
  Á : ∀ x,val x 1=0
  Â : ∀ x y z,ᾔ val x y z=0
namespace ὔ
variable (c : ὔ G)
def ύ (v w : G × ᾇ) : G × ᾇ := (v.1*w.1,v.2+w.2+c.1 v.1 w.1)
lemma ω (u v w : G×ᾇ) : c.ύ (c.ύ u v) w = c.ύ u (c.ύ v w) := by
  apply ᾪ (Ὴ ..)
  have h := c.Â u.1 v.1 w.1
  dsimp [ᾔ] at h
  change u.2+v.2+c.1 u.1 v.1+w.2+c.1 (u.1*v.1) w.1 =
    u.2+(v.2+w.2+c.1 v.1 w.1)+c.1 u.1 (v.1*w.1)
  grind
def ὼ (x : G) : G×ᾇ := (x,0)
def ώ : G×ᾇ := (1,1)
def ᾀ : G×ᾇ := (1,0)
def ᾈ (t : ᾑ (G×ᾇ)) (x y : G×ᾇ) : ᾇ := t x + t y + t (c.ύ x y)
def ᾉ (F : ᾒ (G×ᾇ)) (x y z : G×ᾇ) : ᾇ :=
  F y z + F (c.ύ x y) z + F x (c.ύ y z) + F x y
def ᾁ (x y z : G) : ᾇ :=
  c.1 x y*c.1 (x*y) z + c.1 y z*c.1 x (y*z)
def έ (u : ᾒ G) (a : ᾑ G) (b : ᾇ) (x y : G×ᾇ) : ᾇ :=
  u x.1 y.1 + a x.1*y.2 + b*(x.2*y.2+(x.2+y.2)*c.1 x.1 y.1)
lemma ŧ (u : ᾒ G) (a : ᾑ G) (b : ᾇ) (x y z : G×ᾇ) :
    c.ᾉ (c.έ u a b) x y z =
      ᾔ u x.1 y.1 z.1 + a x.1*c.1 y.1 z.1 + b*c.ᾁ x.1 y.1 z.1 +
      (a x.1+a y.1+a (x.1*y.1))*z.2 := by
  have h := c.Â x.1 y.1 z.1
  dsimp [ᾔ] at h
  dsimp [ᾉ,έ,ύ,ᾔ,ᾁ]
  grind
def ἀ (F : ᾒ (G×ᾇ)) : Prop :=
  (∀x,F ᾀ x=0) ∧ (∀x,F x ᾀ=0)
def ἳ (F : ᾒ (G×ᾇ)) : Prop :=
  ∀ x y z, x.1=1 ∨ y.1=1 ∨ z.1=1 → c.ᾉ F x y z=0
def ἁ (F : ᾒ (G×ᾇ)) (x : G×ᾇ) : ᾇ := x.2*F ώ (ὼ x.1)
def ὴ (F : ᾒ (G×ᾇ)) (x y : G×ᾇ) : ᾇ := F x y + c.ᾈ (ἁ F) x y
lemma Œ (v : G×ᾇ) : c.ύ ᾀ v=v := by
  cases v; simp [ύ,ᾀ,c.À]
lemma ł (v : G×ᾇ) : c.ύ v ᾀ=v := by
  cases v; simp [ύ,ᾀ,c.Á]
lemma Β {F : ᾒ (G×ᾇ)} (a : ἀ F) : ἀ (c.ὴ F) := by
  constructor
  · intro x
    rw [ὴ,ᾈ,c.Œ,a.1]
    simp [ἁ,ᾀ,ἲ]
  · intro x
    rw [ὴ,ᾈ,c.ł,a.2]
    simp [ἁ,ᾀ,ἲ]
lemma œ (F : ᾒ (G×ᾇ)) (x y z : G×ᾇ) :
    c.ᾉ (c.ὴ F) x y z = c.ᾉ F x y z := by
  simp [ᾉ,ὴ,ᾈ,c.ω]
  grind
lemma Ĵ {F : ᾒ (G×ᾇ)} (a : ἀ F) (x : G) : c.ὴ F ώ (ὼ x)=0 := by
  simp [ὴ,ἁ,ᾈ,ώ,ὼ,ύ,c.À,show F (1,1) (1,0)=0 from a.2 _,ἲ]
end ὔ
end
open ὔ
section
namespace ὔ
variable {G : Type*} [ᾟ G] (c : ὔ G)
lemma ἴ (x : G) : c.ύ ώ (ὼ x)=(x,1) := by simp [ώ,ὼ,ύ,c.À]
lemma ἵ (x : G) : c.ύ (ὼ x) ώ=(x,1) := by simp [ώ,ὼ,ύ,c.Á]
lemma ὕ : c.ύ (ώ (G:=G)) ώ=ᾀ := by simp [ώ,ᾀ,ύ,c.À,ἲ]
lemma ἡ (x y : G) (j : ᾇ) : c.ύ (ὼ x) (y,j)=(x*y,j+c.1 x y) := by simp [ὼ,ύ]
lemma Ũ {x y : ᾇ} (h : x+y=0) : x=y := by
  grind
lemma û (F : ᾒ (G×ᾇ)) (f : ἀ F) (g : c.ἳ F)
    (k : ∀x,F ώ (ὼ x)=0) :
    ∃ (u : ᾒ G) (a : ᾑ G) (d : ᾇ), F=c.έ u a d ∧ (∀x,u 1 x=0) ∧ (∀x,u x 1=0) ∧ (∀x y,a (x*y)=a x+a y) := by
  let d := F ώ ώ
  let a (x : G) := F (ὼ x) ώ
  let u (x y : G) := F (ὼ x) (ὼ y)
  have l (x : G) (i : ᾇ) : F ώ (x,i) = d*i := by
    rcases ἠ i with rfl|rfl
    · simpa [mul_zero,ὼ] using k x
    · rw [mul_one]
      have h := g ώ ώ (ὼ x) (Or.inl rfl)
      simp [ᾉ,c.ὕ,c.ἴ,f.1,k,zero_add,add_zero] at h
      exact Ũ h
  have b (x y : G) (j : ᾇ) :
      F (x,1) (y,j) = F (ὼ x) (y,j) + d*(j+c.1 x y) := by
    have h := g ώ (ὼ x) (y,j) (Or.inl rfl)
    simp [ᾉ,c.ἴ,c.ἡ,k,add_zero,l] at h
    grind
  have e (x y : G) : F (ὼ x) (y,1)=u x y + a x + d*c.1 x y := by
    have h := g (ὼ x) ώ (ὼ y) (Or.inr (Or.inl rfl))
    simp [ᾉ,c.ἵ,c.ἴ,k,zero_add] at h
    have m := b x y 0
    simp [zero_add] at m
    change F (x,1) (ὼ y)=u x y + d*c.1 x y at m
    rw [m] at h
    dsimp [a]
    grind
  have n : F=c.έ u a d := by
    funext x y
    obtain ⟨x,i⟩ := x
    obtain ⟨y,j⟩ := y
    rcases ἠ i with rfl|rfl <;> rcases ἠ j with rfl|rfl
    · simp [έ,zero_mul,mul_zero,add_zero];rfl
    · simpa [έ,ὼ,add_assoc,add_comm,add_left_comm] using e x y
    · simpa [έ,u,ὼ] using b x y 0
    · rw [b,e]
      dsimp [έ]
      grind
  refine ⟨u,a,d,n,λ x=>f.1 _,λ x=>f.2 _,?_⟩
  intro x y
  have h := g (ὼ x) (ὼ y) ώ (Or.inr (Or.inr rfl))
  rw [n,c.ŧ] at h
  have o (x : G) : u x 1=0 := f.2 _
  simp [ὼ,ώ,ᾔ,ᾁ,o,c.Á,mul_one,zero_mul,mul_zero,add_zero,zero_add] at h
  grind
end ὔ
end
section
namespace ὔ
variable {G : Type*} [ᾟ G] (c : ὔ G)
def ή (u : ᾒ G) : Prop := (∀x,u 1 x=0) ∧ (∀x,u x 1=0)
def ὶ (z : ᾓ G) : Prop := (∀x y,z 1 x y=0) ∧ (∀x y,z x 1 y=0) ∧ (∀x y,z x y 1=0)
def ἢ (a : ᾑ G) : Prop := ∀ x y,a (x*y)=a x+a y
def Γ (z : ᾓ G) : Prop :=
  ∃ F : ᾒ (G×ᾇ),ἀ F ∧ ∀ x y w,c.ᾉ F x y w=z x.1 y.1 w.1
lemma ũ (z : ᾓ G) (g : ὶ z) :
    c.Γ z ↔ ∃ (u : ᾒ G) (a : ᾑ G) (d : ᾇ), ή u ∧ ἢ a ∧
      ∀ x y w,z x y w=ᾔ u x y w + a x*c.1 y w + d*c.ᾁ x y w := by
  constructor
  · rintro ⟨F,j,f⟩
    have e : c.ἳ F := by
      intro x y w h
      rw [f]
      rcases h with h|h|h
      · rw [h,g.1]
      · rw [h,g.2.1]
      · rw [h,g.2.2]
    have hrel' : c.ἳ (c.ὴ F) := λ x y w h => (c.œ F x y w).trans (e _ _ _ h)
    obtain ⟨u,a,d,i,m,n,b⟩ := c.û (c.ὴ F) (c.Β j) hrel' (c.Ĵ j)
    refine ⟨u,a,d,⟨m,n⟩,b,λ x y w=>?_⟩
    have h := (f (ὼ x) (ὼ y) (ὼ w)).symm
    rw [←c.œ F,i,c.ŧ] at h
    simpa [ὼ] using h
  · rintro ⟨u,a,d,k,b,f⟩
    have l : a 1=0 := by simpa using b 1 1
    refine ⟨c.έ u a d,⟨?_,?_⟩,?_⟩
    · intro x; simp [έ,ᾀ,k.1,l,c.À]
    · intro x; simp [έ,ᾀ,k.2,c.Á]
    · intro x y w
      rw [c.ŧ,f,b]
      simp [ἲ]
end ὔ
end
section
variable (G : Type*) [ᾟ G]
def ἣ : ᾜ ᾇ (ᾑ G) := ᾐ {u | u 1=0} rfl λ {x y} hx hy => by change x 1+y 1=0; rw [show x 1=0 from hx,show y 1=0 from hy,add_zero]
def ἤ : ᾜ ᾇ (ᾒ G) := ᾐ {u | ή u} ⟨λ _=>rfl,λ _=>rfl⟩ λ a b => ⟨λ i=>(congrArg₂ (·+·) (a.1 i) (b.1 i)).trans (zero_add _),λ i=>(congrArg₂ (·+·) (a.2 i) (b.2 i)).trans (zero_add _)⟩
def ἂ : ᾜ ᾇ (ᾑ G) := ᾐ {u | ἢ u} (λ _ _ => by simp) λ {a b} ha hb x y => by change a (x*y)+b (x*y)=(a x+b x)+(a y+b y); rw [ha x y,hb x y]; abel
def ἶ : (ἣ G) →ₗ[ᾇ] (ἤ G) :=
  ᾏ (λ g => ⟨λ x y => g.1 y+g.1 (x*y)+g.1 x, ⟨λ y=>by simp [show g.1 1=0 from g.2,ἲ],λ x=>by simp [show g.1 1=0 from g.2,ἲ]⟩⟩)
    λ u v => by apply ᾨ;funext x y;change (u.1 y+v.1 y)+(u.1 (x*y)+v.1 (x*y))+(u.1 x+v.1 x)=_;dsimp;abel
def ἷ : (ἤ G) →ₗ[ᾇ] ᾓ G := ᾏ (λ u => ᾔ u.1) λ _ _ => by funext _ _ _;dsimp [ᾔ];abel
abbrev Τ := range (ἷ G)
abbrev ὖ := ker (ἷ G)
variable {G} (c : ὔ G)
def Ŕ : (ἂ G × ᾇ) →ₗ[ᾇ] ᾓ G :=
  ᾏ (λ a x y w => a.1.1 x*c.1 y w+a.2*c.ᾁ x y w) λ _ _ => by funext _ _ _;dsimp;ring
def Ğ : (ἂ G × ᾇ) →ₗ[ᾇ] ((ᾓ G) ⧸ Τ G) :=
  (Τ G).mkQ.comp (Ŕ c)
lemma Ń {z : ᾓ G} (f : ὶ z) :
    c.Γ z ↔ (Τ G).mkQ z ∈ range (Ğ c) := by
  rw [c.ũ z f]
  constructor
  · rintro ⟨u,a,e,b,g,h⟩
    refine ⟨(⟨a,g⟩,e),?_⟩
    change ᾧ (Τ G) (λ x y w=>a x*c.1 y w+e*c.ᾁ x y w)=ῦ z
    apply (ῥ (Τ G)).mpr
    refine ⟨⟨u,b⟩,?_⟩
    funext x y w
    change ᾔ u x y w = (a x*c.1 y w+e*c.ᾁ x y w)-z x y w
    rw [h]
    grind
  · rintro ⟨⟨a,e⟩,he⟩
    change ᾧ (Τ G) (λ x y w=>a.1 x*c.1 y w+e*c.ᾁ x y w)=ῦ z at he
    obtain ⟨u,b⟩ := (ῥ (Τ G)).mp he
    refine ⟨u.1,a.1,e,u.2,a.2,λ x y w=>?_⟩
    have d := ῂ (ῂ (ῂ b x) y) w
    change ᾔ u.1 x y w=(a.1 x*c.1 y w+e*c.ᾁ x y w)-z x y w at d
    grind
lemma ì [ᾞ G] :
    finrank ᾇ (range (Ğ c)) +
      finrank ᾇ (ker (Ğ c)) =
      finrank ᾇ (ἂ G)+1 := by
  have H := Ῠ (Ğ c)
  rw [Module.finrank_prod,ῌ] at H
  exact H
end
section
namespace ὔ
variable {G : Type*} [ᾟ G] (c : ὔ G)
def ί (_ : ὔ G) := G × ᾇ
instance : ᾟ c.ί where
  one := ᾀ
  mul := c.ύ
  mul_assoc := c.ω
  one_mul x := by
    obtain ⟨x,j⟩ := x
    change c.ύ ᾀ (x,j)=(x,j)
    simp [ύ,ᾀ,c.À]
  mul_one x := by
    obtain ⟨x,j⟩ := x
    change c.ύ (x,j) ᾀ=(x,j)
    simp [ύ,ᾀ,c.Á]
  inv x := (x.1⁻¹,x.2+c.1 x.1⁻¹ x.1)
  inv_mul_cancel x := by
    obtain ⟨x,j⟩ := x
    change (x⁻¹*x,j+c.1 x⁻¹ x+j+c.1 x⁻¹ x)=ᾀ
    rw [inv_mul_cancel]
    apply ι (λ b:ᾇ => ((1:G),b))
    ring_nf
    simp [ᾎ]
instance [ᾞ G] : ᾞ c.ί := inferInstanceAs (ᾞ (G×ᾇ))
def ἥ : c.ί →* G where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl
lemma ŕ : ᾥ c.ἥ := λ x => ⟨ὼ x,rfl⟩
lemma ğ : c.ἥ.ker ≤ center c.ί := by
  rintro ⟨x,j⟩ (a : x=1)
  subst x
  apply ῖ
  rintro ⟨y,k⟩
  change c.ύ (y,k) (1,j) = c.ύ (1,j) (y,k)
  simp [ύ,c.À,c.Á,add_comm]
lemma ἃ [ᾞ G] : card c.ί=2*card G := by
  change card (G×ᾇ)=_
  rw [Ά,ᾶ,Ᾰ]
end ὔ
end
section
namespace ὔ
variable {G : Type*} [ᾟ G] (c : ὔ G)
def Ū (F : ᾒ (G×ᾇ)) (x : G) : ᾇ := F (ὼ x) ώ+F ώ (ὼ x)
def ἄ (F : ᾒ (G×ᾇ)) : ᾇ := F ώ ώ
def Ἰ (F : ᾒ (G×ᾇ)) (x y : G) : ᾇ := c.ὴ F (ὼ x) (ὼ y)
lemma ἦ {F : ᾒ (G×ᾇ)} (e : ἀ F) (o : c.ἳ F) :
    ἢ (Ū F) ∧ ή (c.Ἰ F) ∧
      c.ὴ F=c.έ (c.Ἰ F) (Ū F) (ἄ F) := by
  have b := λ x y z h=> (c.œ F x y z).trans (o _ _ _ h)
  obtain ⟨u,d,p,f,j,k,a⟩ := c.û (c.ὴ F)
    (c.Β e) b (c.Ĵ e)
  have g : d 1=0 := by simpa using a 1 1
  have l : c.Ἰ F=u := by
    funext x y
    change c.ὴ F (ὼ x) (ὼ y)=u x y
    rw [f]
    simp [έ,ὼ]
  have m : Ū F=d := by
    funext x
    have h := ῂ (ῂ f (ὼ x)) ώ
    have i : F ((1,1) : G×ᾇ) (1,0)=0 := e.2 _
    simpa [ὴ,ἁ,ᾈ,ώ,ὼ,ύ,έ,Ū,i,c.Á,k] using h
  have n : ἄ F=p := by
    have h := ῂ (ῂ f ώ) ώ
    have i : F ((1,1) : G×ᾇ) (1,0)=0 := e.2 _
    simpa [ὴ,ἁ,ᾈ,ώ,ὼ,ύ,έ,ἄ,i,c.À,j,g,ἲ] using h
  rw [l,m,n]
  exact ⟨a,⟨j,k⟩,f⟩
lemma Ŗ (v : ὖ c.ί) : c.ἳ v.1.1 := by
  intro x y z _
  exact ῂ (ῂ (ῂ v.2 x) y) z
lemma ĵ (v : ὖ c.ί) : ἀ v.1.1 := v.1.2
def ἅ : (ὖ c.ί) →ₗ[ᾇ] (ἂ G × ᾇ) :=
  ᾏ (λ v => (⟨Ū v.1.1,(c.ἦ (c.ĵ v) (c.Ŗ v)).1⟩,ἄ v.1.1))
    λ v w => ᾪ (ᾨ (funext λ x => by change (v.1.1 (ὼ x) ώ+w.1.1 (ὼ x) ώ)+(v.1.1 ώ (ὼ x)+w.1.1 ώ (ὼ x))=_; dsimp [Ū]; abel)) rfl
lemma ἆ : range (c.ἅ)=ker (Ğ c) := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨e,d,i⟩ := c.ἦ (c.ĵ v) (c.Ŗ v)
    apply (ῤ _).mpr
    refine ⟨⟨c.Ἰ v.1.1,d⟩,?_⟩
    funext x y z
    have h : c.ᾉ v.1.1 (ὼ x) (ὼ y) (ὼ z)=0 :=
      ῂ (ῂ (ῂ v.2 (ὼ x)) (ὼ y)) (ὼ z)
    rw [←c.œ v.1.1,i,c.ŧ] at h
    simp [ὼ,mul_zero,add_zero] at h
    change ᾔ _ x y z=Ū v.1.1 x*c.1 y z+ἄ v.1.1*c.ᾁ x y z
    grind
  · intro g
    obtain ⟨u,d⟩ := (ῤ (Τ G)).mp (g)
    have b : p.1.1 1=0 := by simpa using p.1.2 1 1
    have f : ἀ (c.έ u.1 p.1.1 p.2) := by
      exact ⟨λ x=>by simp [έ,ᾀ,u.2.1,b,c.À],
             λ x=>by simp [έ,ᾀ,u.2.2,c.Á]⟩
    let a : ὖ c.ί := ⟨⟨c.έ u.1 p.1.1 p.2,f⟩,by
      funext x y z
      change G×ᾇ at x y z
      change c.ᾉ (c.έ u.1 p.1.1 p.2) x y z=0
      rw [c.ŧ,p.1.2]
      have h := ῂ (ῂ (ῂ d x.1) y.1) z.1
      change ᾔ u.1 x.1 y.1 z.1=p.1.1 x.1*c.1 y.1 z.1+p.2*c.ᾁ x.1 y.1 z.1 at h
      rw [h]
      grind⟩
    refine ⟨a,?_⟩
    apply ᾪ
    · apply ᾨ
      funext x
      change Ū (c.έ u.1 p.1.1 p.2) x=p.1.1 x
      simp [Ū,έ,ὼ,ώ,u.2.1,u.2.2,c.À,c.Á,b]
    · change ἄ (c.έ u.1 p.1.1 p.2)=p.2
      simp [ἄ,έ,ώ,u.2.1,c.À,b,ἲ]
end ὔ
end
section
namespace ὔ
variable {G : Type*} [ᾟ G] (c : ὔ G)
def ἇ (g : ἣ G) (x : G×ᾇ) := x.2*g.1 x.1
def Ἱ (u : ὖ G) (g : ἣ G) (x y : G×ᾇ) : ᾇ :=
  u.1.1 x.1 y.1+c.ᾈ (ἇ g) x y
lemma ū (u : ὖ G) (g : ἣ G) : ἀ (c.Ἱ u g) := by
  have a : g.1 1=0 := g.2
  exact ⟨λ x=>by simp [Ἱ,ᾈ,ᾀ,ύ,ἇ,c.À,u.1.2.1,a,ἲ],
    λ x=>by simp [Ἱ,ᾈ,ᾀ,ύ,ἇ,c.Á,u.1.2.2,a,ἲ]⟩
lemma ń (u : ὖ G) (g : ἣ G) :
    ∀ x y z,c.ᾉ (c.Ἱ u g) x y z=0 := by
  intro x y z
  have h := ῂ (ῂ (ῂ u.2 x.1) y.1) z.1
  change ᾔ u.1.1 x.1 y.1 z.1=0 at h
  simp [ᾉ,Ἱ,ᾈ,c.ω]
  dsimp [ύ] at *
  dsimp [ᾔ] at h
  grind
def ŗ : (ὖ G × ἣ G) →ₗ[ᾇ] ὖ c.ί :=
  ᾏ (λ a => ⟨⟨c.Ἱ a.1 a.2,c.ū ..⟩,funext λ x => funext λ y => funext λ z => c.ń a.1 a.2 x y z⟩)
    λ a b => ᾨ (ᾨ (funext λ x => funext λ y => by change c.Ἱ (a.1+b.1) (a.2+b.2) x y=c.Ἱ a.1 a.2 x y+c.Ἱ b.1 b.2 x y; dsimp [Ἱ,ᾈ,ἇ]; ring))
lemma Ġ (u : ὖ G) (g : ἣ G) (x : G) :
    c.Ἱ u g ώ (ὼ x)=g.1 x := by
  simp [Ἱ,ᾈ,ώ,ὼ,ύ,ἇ,u.1.2.1,show g.1 1=0 from g.2,c.À]
lemma ġ (u : ὖ G) (g : ἣ G) (x : G) :
    c.Ἱ u g (ὼ x) ώ=g.1 x := by
  simp [Ἱ,ᾈ,ώ,ὼ,ύ,ἇ,u.1.2.2,show g.1 1=0 from g.2,c.Á]
lemma č (u : ὖ G) (g : ἣ G) (x y : G) :
    c.Ἱ u g (ὼ x) (ὼ y)=u.1.1 x y+c.1 x y*g.1 (x*y) := by
  simp [Ἱ,ᾈ,ὼ,ύ,ἇ]
lemma Ď : ᾦ (c.ŗ) := by
  rintro ⟨u,g⟩ ⟨v,h⟩ he
  have b (x y : G×ᾇ) : c.Ἱ u g x y=c.Ἱ v h x y :=
    ι (λ a : ὖ c.ί => a.1.1 x y) he
  have d : g=h := by
    apply ᾨ
    funext x
    exact (c.Ġ u g x).symm.trans ((b ώ (ὼ x)).trans (c.Ġ v h x))
  subst h
  apply ι (λ a : ὖ G=>(a,g))
  apply ᾨ;apply ᾨ
  funext x y
  have e := b (ὼ x) (ὼ y)
  rwa [c.č,c.č,add_left_inj] at e
lemma Ř : range (c.ŗ)=ker (c.ἅ) := by
  ext v
  constructor
  · rintro ⟨⟨u,g⟩,rfl⟩
    apply ᾪ
    · apply ᾨ;funext x
      change c.Ἱ u g (ὼ x) ώ+c.Ἱ u g ώ (ὼ x)=0
      rw [c.ġ,c.Ġ,ἲ]
    · change c.Ἱ u g ώ ώ=0
      simp [Ἱ,ᾈ,ώ,ύ,ἇ,c.À,show g.1 1=0 from g.2,u.1.2.1]
  · intro h
    have e : Ū v.1.1=0 := ι (λ a : ἂ G × ᾇ=>a.1.1) h
    have f : ἄ v.1.1=0 := ι Prod.snd (h)
    obtain ⟨_,j,d⟩ := c.ἦ (c.ĵ v) (c.Ŗ v)
    rw [e,f] at d
    have b (x y : G×ᾇ) : c.ὴ v.1.1 x y=c.Ἰ v.1.1 x.1 y.1 := by
      simpa [έ] using ῂ (ῂ d x) y
    let g : ἣ G := ⟨λ x=>v.1.1 ώ (ὼ x),v.1.2.2 _⟩
    let u : ὖ G := ⟨⟨c.Ἰ v.1.1,j⟩,by
      funext x y z
      have h := (c.œ v.1.1 (ὼ x) (ὼ y) (ὼ z)).trans (ῂ (ῂ (ῂ v.2 (ὼ x)) (ὼ y)) (ὼ z))
      change c.ᾉ (c.ὴ v.1.1) (ὼ x) (ὼ y) (ὼ z)=0 at h
      change ᾔ (c.Ἰ v.1.1) x y z=0
      simpa [ᾉ,b,ὼ,ύ,ᾔ] using h⟩
    refine ⟨(u,g),?_⟩
    apply ᾨ;apply ᾨ;funext x y
    change c.Ἰ v.1.1 x.1 y.1 + c.ᾈ (ἁ v.1.1) x y = v.1.1 x y
    have i := b x y
    dsimp [ὴ] at i
    grind
lemma ü [ᾞ G] :
    finrank ᾇ (ὖ c.ί) = finrank ᾇ (ὖ G) +
      finrank ᾇ (ἣ G) + finrank ᾇ (ker (Ğ c)) := by
  have h := Ῠ (c.ἅ)
  rw [c.ἆ,←c.Ř,Ῡ c.Ď,Module.finrank_prod] at h
  omega
end ὔ
end
section
variable (G : Type*) [ᾟ G]
def ř : ἣ G →ₗ[ᾇ] ὖ G :=
  (ἶ G).codRestrict _ (λ g=>by
    funext x y z
    change (g.1 z+g.1 (y*z)+g.1 y)+(g.1 z+g.1 ((x*y)*z)+g.1 (x*y))+
      (g.1 (y*z)+g.1 (x*(y*z))+g.1 x)+(g.1 y+g.1 (x*y)+g.1 x)=0
    rw [Ὴ]
    grind)
abbrev ᾕ := (ὖ G) ⧸ range (ř G)
abbrev ᾖ := finrank ᾇ (ᾕ G)
abbrev ᾗ := finrank ᾇ (ἂ G)
def Ģ : (ker (ř G)) ≃ₗ[ᾇ] (ἂ G) where
  toFun g := ⟨g.1.1,λ x y=>by
    have h := ι (λ a : ὖ G=>a.1.1 x y) g.2
    change g.1.1 y+g.1.1 (x*y)+g.1.1 x=0 at h
    grind⟩
  invFun a := ⟨⟨a.1,by change a.1 1=0; simpa using a.2 1 1⟩,by
    apply ᾨ;apply ᾨ;funext x y
    change a.1 y+a.1 (x*y)+a.1 x=0
    rw [a.2];grind⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma Ŭ [ᾞ G] :
    ᾖ G + finrank ᾇ (ἣ G) = finrank ᾇ (ὖ G)+ᾗ G := by
  have a := (range (ř G)).finrank_quotient_add_finrank
  have b := Ῠ (ř G)
  rw [(Ģ G).finrank_eq] at b
  change finrank ᾇ (ᾕ G) + finrank ᾇ (range (ř G)) = finrank ᾇ (ὖ G) at a
  change finrank ᾇ (ᾕ G)+_=_+finrank ᾇ (ἂ G)
  omega
lemma ģ [ᾞ G] : finrank ᾇ (ἣ G)+1=card G := by
  let _ := ᾬ G
  let f : (G→ᾇ) →ₗ[ᾇ] ᾇ := proj (1:G)
  have a : Function.Surjective f := λ x=>⟨λ _=>x,rfl⟩
  have b : f.ker=ἣ G := rfl
  have h := Ῠ f
  rw [b,LinearMap.range_eq_top.mpr a,finrank_top,ῌ,Module.finrank_fintype_fun_eq_card] at h
  rw [card_eq_fintype_card]
  exact (Nat.add_comm ..).trans h
variable {G} (c : ὔ G)
def Ś : ἂ G →ₗ[ᾇ] ἂ c.ί :=
  ᾏ (λ a => ⟨λ x=>a.1 x.1,λ x y=>a.2 x.1 y.1⟩) λ _ _ => rfl
lemma ď : ᾦ (Ś c) := by
  intro a b h;apply ᾨ;funext x
  exact ι (λ f : ἂ c.ί=>f.1 (ὼ x)) h
def ἧ : Prop := ∀a : ἂ c.ί,a.1 ώ=0
lemma Ă (f : ἧ c) : ᾥ (Ś c) := by
  intro a
  have d (x : G) (j : ᾇ) : a.1 ((x,j) : G×ᾇ)=a.1 (ὼ x) := by
    rcases ἠ j with rfl|rfl
    · rfl
    · have h := a.2 (ώ : c.ί) (ὼ x)
      have e : c.ύ ώ (ὼ x)=(x,1) := by simp [ύ,ώ,ὼ,c.À]
      change a.1 (c.ύ ώ (ὼ x))=_ at h
      rwa [e,f,zero_add] at h
  have b (x y : G) : a.1 (ὼ (x*y))=a.1 (ὼ x)+a.1 (ὼ y) := by
    have h := a.2 (ὼ x) (ὼ y)
    change a.1 (c.ύ (ὼ x) (ὼ y))=_ at h
    simpa [ὼ,ύ,zero_add,d] using h
  refine ⟨⟨λ x=>a.1 (ὼ x),b⟩,?_⟩
  apply ᾨ;funext x
  exact (d x.1 x.2).symm
lemma Ἲ (a : ἧ c) : ᾗ c.ί=ᾗ G :=
  (LinearEquiv.ofBijective (Ś c) ⟨ď c,Ă c a⟩).finrank_eq.symm
end
instance finite_h₂ {G : Type*} [ᾟ G] [ᾞ G] : ᾞ (ᾕ G) := ᾫ _ (ΰ _)
lemma Ņ (d : ℕ) : card ((i : Fin d) × Fin i.1) = d * (d - 1) / 2 := by
  rw [Nat.card_sigma]; simp only [ᾷ]
  exact (Fin.sum_univ_eq_sum_range (λ i : ℕ => i) d).trans (Finset.sum_range_id d)
lemma ś (d : ℕ) : d*(d-1)/2+d=d*(d+1)/2 := by
  cases d with | zero => rfl | succ n => simp [show (n+1)*(n+1+1)=(n+1)*n+2*(n+1) by ring]; omega
abbrev V (d : ℕ) := Fin d → ᾇ
abbrev ᾂ (d : ℕ) := (Σ i : Fin d, Fin i.1) ⊕ Fin d
abbrev P (d s : ℕ) := ᾂ d → V s
def ᾊ {d : ℕ} : ᾂ d → Fin d := Sum.elim Sigma.fst id
def ᾋ {d : ℕ} : ᾂ d → Fin d := Sum.elim (λ h => ⟨h.2.1, h.2.2.trans h.1.2⟩) id
def ᾌ {d : ℕ} (i : Fin d) : V d := λ j => if j = i then 1 else 0
lemma ņ {d } (x : V d) : x + x = 0 := funext λ i => ἲ (x i)
def ᾃ {d s : ℕ} (a : P d s) : V d →+ V d →+ V s where
  toFun x := ⟨⟨λ y => ∑ l, (x (ᾊ l) * y (ᾋ l)) • a l, by simp⟩, λ y z => by simp [mul_add, add_smul, sum_add_distrib]⟩
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp [add_mul, add_smul, sum_add_distrib]
lemma Ἳ {d s } (a b : P d s) : ᾃ (a + b) = ᾃ a + ᾃ b := by
  ext x y r; simp [ᾃ, sum_add_distrib]
lemma Ἴ {d } {l b : ᾂ d} (a : ᾊ l = ᾊ b) (c : ᾋ l = ᾋ b) : l = b := by
  rcases l with ⟨i, j⟩ | i <;> rcases b with ⟨i', j'⟩ | i' <;> simp only [ᾊ, ᾋ, Sum.elim_inl, Sum.elim_inr, id] at a c
  · subst a; exact ι Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (ι (λ x : Fin d => x.1) c))))
  · have := ι Fin.val a; have := ι Fin.val c; have := j.2; dsimp at *; omega
  · have := ι Fin.val a; have := ι Fin.val c; have := j'.2; dsimp at *; omega
  · exact ι Sum.inr a
lemma Δ {d s } (a : P d s) (l : ᾂ d) : ᾃ a (ᾌ (ᾊ l)) (ᾌ (ᾋ l)) = a l := by
  change ∑ k, (ᾌ (ᾊ l) (ᾊ k) * ᾌ (ᾋ l) (ᾋ k)) • a k = a l
  rw [Finset.sum_eq_single l]
  · simp [ᾌ]
  · intro k _ hk; by_cases b : ᾊ k = ᾊ l <;> by_cases c : ᾋ k = ᾋ l <;> simp [ᾌ, b, c]
    exact absurd (Ἴ b c) hk
  · simp
lemma Ἀ {d s } (a : P d s) (i j : Fin d) (h : i < j) : ᾃ a (ᾌ i) (ᾌ j) = 0 := by
  refine Finset.sum_eq_zero λ k _ => ?_
  by_cases b : ᾊ k = i <;> by_cases e : ᾋ k = j <;> simp [ᾌ, b, e]
  rcases k with ⟨r, c⟩ | r <;> simp [ᾊ, ᾋ] at b e
  · exact absurd (b ▸ e ▸ c.2 : j < i) (not_lt.mpr h.le)
  · exact absurd (b.symm.trans e) h.ne
def Ἁ {G : Type*} [ᾟ G] {d : ℕ} (g : Fin d → G) : ℕ → V d → G
  | 0, _ => 1
  | k + 1, x => Ἁ g k x * if h : k < d then if x ⟨k, h⟩ = 1 then g ⟨k, h⟩ else 1 else 1
lemma Ù {G : Type*} [ᾟ G] {d s } (p : G →* ᾢ (V d))
    (O : ᾥ p) (t : p.ker ≤ center G) (e : p.ker ≃* ᾢ (V s)) :
    ∃ (σ : V d → G) (u : P d s), σ 0 = 1 ∧ (∀ x, p (σ x) = ῆ x) ∧
      ∀ x y, σ x * σ y = (e.symm (ῆ (ᾃ u x y)) : G) * σ (x + y) := by
  let z (v : V s) : G := e.symm (ῆ v)
  have o (v w) : z (v + w) = z v * z w := by simp [z, ofAdd_add]
  have m (v) (x : G) : x * z v = z v * x := ΐ (t (e.symm _).2) x
  let g (i : Fin d) := (O (ῆ (ᾌ i))).choose
  have F (i) : p (g i) = ῆ (ᾌ i) := (O _).choose_spec
  let n (i) : p.ker := ⟨g i * g i, by change p _ = 1; rw [Έ, F, ← ofAdd_add, ņ]; rfl⟩
  let h (i j) : p.ker := ⟨g i * g j * (g i)⁻¹ * (g j)⁻¹, by change p _ = 1; simp [F, mul_inv_cancel_comm]⟩
  let u : P d s := Sum.elim (λ q => (e (h q.1 ⟨q.2.1, q.2.2.trans q.1.2⟩)).toAdd) (λ i => (e (n i)).toAdd)
  let f (i) (x : V d) : G := if x i = 1 then g i else 1
  have Q (k) : Ἁ g k 0 = 1 := by induction k with | zero => rfl | succ k ih => simp [Ἁ, ih]
  have r (k) (x : V d) : p (Ἁ g k x) = ῆ (λ j => if j.1 < k then x j else 0) := by
    induction k with
    | zero => simp [Ἁ]; rfl
    | succ k ih =>
      simp only [Ἁ, Έ, ih]
      split_ifs with c h1
      · rw [F, ← ofAdd_add]; congr 1; funext j; simp only [Pi.add_apply, ᾌ, Fin.ext_iff]
        split_ifs <;> try omega
        · simp
        · simp [show j = ⟨k, c⟩ from Fin.ext (by omega), h1]
        · simp
      · rw [map_one, mul_one]; congr 1; funext j
        have H := (ἠ (x ⟨k, c⟩)).resolve_right h1
        split_ifs <;> try omega
        · rfl
        · have : j = ⟨k, c⟩ := Fin.ext (show j.1 = k by omega); simp [this, H]
        · rfl
      · rw [map_one, mul_one]; congr 1; funext j; simp [show j.1 < k ↔ j.1 < k + 1 by omega]
  have I (i j) (a b : V d) : f i a * f j b = z ((a i * b j) • (e (h i j)).toAdd) * (f j b * f i a) := by
    rcases ἠ (a i) with ha | ha <;> rcases ἠ (b j) with hb | hb <;> simp [f, z, ha, hb, h]
  have J (i) (a b : V d) : f i a * f i b = z ((a i * b i) • (e (n i)).toAdd) * f i (a + b) := by
    rcases ἠ (a i) with ha | ha <;> rcases ἠ (b i) with hb | hb <;>
      simp [f, z, ha, hb, n, show (1 : ᾇ) + 1 = 0 by decide]
  have C (k) (i : Fin d) (S : k ≤ i.1) (a b : V d) :
      f i a * Ἁ g k b = z (∑ j : Fin k, (a i * b ⟨j.1, by omega⟩) • (e (h i ⟨j.1, by omega⟩)).toAdd) * (Ἁ g k b * f i a) := by
    induction k with
    | zero => simp [Ἁ, z]
    | succ k ih =>
      have c : k < d := by omega
      rw [Fin.sum_univ_castSucc, o]; simp only [Ἁ, c, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]
      change f i a * (Ἁ g k b * f ⟨k, c⟩ b) = z _ * z _ * (Ἁ g k b * f ⟨k, c⟩ b * f i a)
      rw [← Ὴ, ih (by omega), Ὴ (z _), Ὴ (Ἁ g k b), I i ⟨k, c⟩ a b,
        ← Ὴ (Ἁ g k b), m, Ὴ (z _), ← Ὴ (z _) (z _), Ὴ, Ὴ, Ὴ]
  let A (a b : V d) (i : Fin d) : V s :=
    (∑ j : Fin i.1, (a i * b ⟨j.1, j.2.trans i.2⟩) • u (.inl ⟨i, j⟩)) + (a i * b i) • u (.inr i)
  have D (k) (R : k ≤ d) (a b : V d) :
      Ἁ g k a * Ἁ g k b = z (∑ i : Fin k, A a b ⟨i.1, by omega⟩) * Ἁ g k (a + b) := by
    induction k with
    | zero => simp [Ἁ, z]
    | succ k ih =>
      have c : k < d := by omega
      let E := ∑ i : Fin k, A a b ⟨i.1, by omega⟩
      let B := ∑ j : Fin k, (a ⟨k, c⟩ * b ⟨j.1, by omega⟩) • (e (h ⟨k, c⟩ ⟨j.1, by omega⟩)).toAdd
      let M := (a ⟨k, c⟩ * b ⟨k, c⟩) • (e (n ⟨k, c⟩)).toAdd
      simp only [Ἁ, c, ↓reduceDIte, Fin.sum_univ_castSucc, o, Fin.val_castSucc, Fin.val_last]
      change (Ἁ g k a * f ⟨k, c⟩ a) * (Ἁ g k b * f ⟨k, c⟩ b) =
        z E * z (A a b ⟨k, c⟩) * (Ἁ g k (a + b) * f ⟨k, c⟩ (a + b))
      calc (Ἁ g k a * f ⟨k, c⟩ a) * (Ἁ g k b * f ⟨k, c⟩ b)
          = Ἁ g k a * (f ⟨k, c⟩ a * Ἁ g k b) * f ⟨k, c⟩ b := by group
        _ = Ἁ g k a * (z B * (Ἁ g k b * f ⟨k, c⟩ a)) * f ⟨k, c⟩ b := by
            rw [C k ⟨k, c⟩ le_rfl a b]
        _ = z B * (Ἁ g k a * Ἁ g k b) * (f ⟨k, c⟩ a * f ⟨k, c⟩ b) := by
            rw [← Ὴ (Ἁ g k a), m]; group
        _ = z B * (z E * Ἁ g k (a + b)) * (z M * f ⟨k, c⟩ (a + b)) := by
            rw [ih (by omega), J ⟨k, c⟩ a b]
        _ = z E * z (A a b ⟨k, c⟩) * (Ἁ g k (a + b) * f ⟨k, c⟩ (a + b)) := by
            have N : z (A a b ⟨k, c⟩) = z B * z M := o ..
            rw [N, ← Ὴ (z B), m E, Ὴ (z E * z B), ← Ὴ (Ἁ g k (a + b)), m M]; group
  refine ⟨Ἁ g d, u, Q d, λ x => by rw [r]; congr 1; funext j; simp [j.2], λ x y => ?_⟩
  rw [D d le_rfl x y]; congr 2
  change ∑ i : Fin d, A x y i = ∑ l : ᾂ d, (x (ᾊ l) * y (ᾋ l)) • u l
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← sum_add_distrib]; rfl
structure Ἠ {d s : ℕ} (u : P d s) where
  fst : V d
  snd : V s
instance {d s : ℕ} (u : P d s) : ᾞ (Ἠ u) :=
  Finite.of_equiv (V d × V s) ⟨λ x => ⟨x.1, x.2⟩, λ x => (x.1, x.2), λ _ => rfl, λ _ => rfl⟩
instance {d s : ℕ} (u : P d s) : ᾟ (Ἠ u) where
  mul x y := ⟨x.1 + y.1, x.2 + y.2 + ᾃ u x.1 y.1⟩
  one := ⟨0, 0⟩
  inv x := ⟨x.1, x.2 + ᾃ u x.1 x.1⟩
  mul_assoc x y z := congrArg₂ Ἠ.mk (add_assoc ..) (by
    change x.2 + y.2 + ᾃ u x.1 y.1 + z.2 + ᾃ u (x.1 + y.1) z.1 =
      x.2 + (y.2 + z.2 + ᾃ u y.1 z.1) + ᾃ u x.1 (y.1 + z.1)
    simp only [map_add, AddMonoidHom.add_apply]; abel)
  one_mul x := congrArg₂ Ἠ.mk (zero_add _) (by change 0 + x.2 + ᾃ u 0 x.1 = x.2; simp)
  mul_one x := congrArg₂ Ἠ.mk (add_zero _) (by change x.2 + 0 + ᾃ u x.1 0 = x.2; simp)
  inv_mul_cancel x := congrArg₂ Ἠ.mk (ņ x.1)
    (by change x.2 + ᾃ u x.1 x.1 + x.2 + ᾃ u x.1 x.1 = 0; rw [add_assoc (x.2 + _)]; exact ņ _)
lemma ŭ {G : Type*} [ᾟ G] {d s } (p : G →* ᾢ (V d))
    (i : ᾥ p) (b : p.ker ≤ center G) (e : p.ker ≃* ᾢ (V s)) :
    ∃ u : P d s, Nonempty (Ἠ u ≃* G) := by
  obtain ⟨σ, u, _, hσ, c⟩ := Ù p i b e
  refine ⟨u, ⟨⟨⟨λ x => σ x.1 * e.symm (ῆ x.2), λ g => ⟨(p g).toAdd, (e ⟨(σ (p g).toAdd)⁻¹ * g, by change p _ = 1; simp [hσ]⟩).toAdd⟩,
    λ ⟨x, a⟩ => by
      have f : p (σ x * e.symm (ῆ a)) = ῆ x := by rw [Έ, hσ, (e.symm _).2, mul_one]
      dsimp; simp [f],
    λ g => by simp⟩, λ x y => ?_⟩⟩⟩
  have h := ΐ (b (e.symm (ῆ x.2)).2) (σ y.1)
  calc σ (x.1 + y.1) * e.symm (ῆ (x.2 + y.2 + ᾃ u x.1 y.1))
      = σ (x.1 + y.1) * (e.symm (ῆ (ᾃ u x.1 y.1)) * ((e.symm (ῆ x.2) : G) * e.symm (ῆ y.2))) := by
        rw [add_comm (x.2 + y.2)]; simp [ofAdd_add]
    _ = e.symm (ῆ (ᾃ u x.1 y.1)) * σ (x.1 + y.1) * ((e.symm (ῆ x.2) : G) * e.symm (ῆ y.2)) := by rw [← Ὴ, (ΐ (b (e.symm (ῆ (ᾃ u x.1 y.1))).2) (σ (x.1 + y.1)))]
    _ = σ x.1 * (σ y.1 * e.symm (ῆ x.2)) * e.symm (ῆ y.2) := by rw [← c]; group
    _ = _ := by rw [h]; group
lemma Ü {G : Type*} [ᾟ G] [ᾞ G] {d }
    (h : ∀ x : G, x*x=1) (b : card G = 2^d) :
    Nonempty (G ≃* ᾢ (V d)) := by
  have a (x : G) : x⁻¹=x := inv_eq_of_mul_eq_one_left (h x)
  let _ : CommGroup G := { ‹ᾟ G› with
    mul_comm := λ x y => by rw [← a (x*y), mul_inv_rev, a, a] }
  let _ : ᾡ (ZMod 2) (ᾣ G) := AddCommGroup.zmodModule (λ x => by rw [two_nsmul]; exact h x.toMul)
  let _ : Fintype (ᾣ G) := ᾬ _
  have c := Module.card_eq_pow_finrank (K := ZMod 2) (V := ᾣ G)
  rw [← card_eq_fintype_card, ZMod.card] at c
  change card G = 2^finrank (ZMod 2) (ᾣ G) at c
  rw [b] at c
  have e : finrank (ZMod 2) (ᾣ G) = d := Ὰ (by decide) c.symm
  exact ⟨(Module.finBasisOfFinrankEq (ZMod 2) (ᾣ G) e).equivFun.toAddEquiv.toMultiplicativeRight⟩
def Ἂ (E : Type*) [ᾟ E] : Subgroup E := closure (Set.range (λ x : E => x*x))
instance squareCore_normal {E : Type*} [ᾟ E] : (Ἂ E).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp; apply top_unique; apply Subgroup.le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩; exact ῐ ⟨h*g*h⁻¹, by group⟩
lemma Υ : frattini (ᾢ (ZMod 2)) = ⊥ := by
  let _ : Fact (card (ᾢ (ZMod 2))).Prime := ⟨by change (card (ZMod 2)).Prime; rw [ᾶ]; decide⟩
  exact Ὲ (frattini_le_coatom ⟨bot_ne_top, λ H h => H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)⟩) bot_le
lemma ä {E : Type*} [ᾟ E] [ᾞ E] : frattini E ≤ Ἂ E := by
  let K := Ἂ E; let π := mk' K
  have b (x : E ⧸ K) : x*x=1 := by
    obtain ⟨y,rfl⟩ := ῗ K x; rw [← Έ]
    exact (Ῑ _).mpr (ῐ ⟨y,rfl⟩)
  obtain ⟨n,g⟩ := (show IsPGroup 2 (E ⧸ K) from λ x => ⟨1, by rw [pow_one,pow_two]; exact b x⟩).exists_card_eq
  obtain ⟨e⟩ := Ü b g
  intro x d; apply (Ῑ x).mp; apply e.injective; rw [map_one]
  refine ι ῆ (funext λ i => ?_)
  let f : ᾢ (V n) →* ᾢ (ZMod 2) := ⟨⟨λ v => ῆ (v.toAdd i), rfl⟩, λ _ _ => rfl⟩
  let ψ := f.comp (e.toMonoidHom.comp π)
  have c : Function.Surjective f := λ v => ⟨ῆ (λ _ => v.toAdd), rfl⟩
  have a := ῡ (φ := ψ) (c.comp (e.surjective.comp (ῗ K))) d
  change ψ x ∈ frattini (ᾢ (ZMod 2)) at a
  rw [Υ] at a
  exact ι Multiplicative.toAdd (mem_bot.mp a)
lemma å {G : Type*} [ᾟ G] [ᾞ G] {p m } [Fact p.Prime]
    (g : card G = p^m) (H : ᾛ G) (k : IsCoatom H) : H.index = p := by
  let d := (Fact.out : p.Prime)
  obtain ⟨h,b⟩ := ((IsPGroup.of_card g).to_subgroup H).exists_card_eq
  have l : h < m := by
    have j : card H < card G := lt_of_le_of_ne H.card_le_card_group (λ f => k.1 (H.eq_top_of_card_eq f))
    rw [b,g] at j; exact lt_of_not_ge (λ n => j.not_ge (ᾱ d.pos n))
  obtain ⟨J,c,i⟩ := Sylow.exists_subgroup_card_pow_succ (G := G) (g ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) b
  have e : H ≠ J := λ f => by rw [← f, b] at c; exact (Nat.pow_lt_pow_right d.one_lt (Nat.lt_succ_self h)).ne c
  have a := H.index_mul_card
  rw [k.2 J (lt_of_le_of_ne i e), card_top] at c
  rw [c,b,pow_succ,Ᾰ (p^h) p] at a
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos d.pos) a
lemma ă {G : Type*} [ᾟ G] [ᾞ G] {m } (b : card G = 2^m) :
    Ἂ G ≤ frattini G := by
  simp only [frattini, Order.radical, le_iInf_iff, Ἂ]
  intro H a; apply (ῑ _).mpr; rintro _ ⟨z,rfl⟩
  exact H.mul_self_mem_of_index_two (å b H a) z
lemma æ {G : Type*} [ᾟ G] [ᾞ G] {m } (h : card G = 2^m) :
    frattini G = Ἂ G := Ὲ ä (ă h)
section
variable {G : Type*} [ᾟ G] (c : ὔ G)
def Ŝ : (ἂ G) →ₗ[ᾇ] (ᾓ G ⧸ Τ G) :=
  (Ğ c).comp (LinearMap.inl ᾇ _ _)
abbrev Ὠ := ker (Ŝ c)
def Ἃ : ker (Ğ c) →ₗ[ᾇ] ᾇ :=
  (LinearMap.snd ᾇ _ _).comp (ker (Ğ c)).subtype
def ὗ := finrank ᾇ (range (Ἃ c))
lemma ŝ : ὗ c ≤ 1 :=
  (finrank_le (range (Ἃ c))).trans_eq (ῌ ..)
def Ἵ : Ὠ c ≃ₗ[ᾇ] (ker (Ἃ c)) where
  toFun a := ⟨⟨(a.1,0),a.2⟩,rfl⟩
  invFun p := ⟨p.1.1.1,by
    have b : p.1.1.2=0 := p.2
    change Ğ c (p.1.1.1,0)=0
    rw [←b];exact p.1.2⟩
  left_inv _ := rfl
  right_inv p := by
    apply ᾨ;apply ᾨ
    exact ᾪ rfl (p.2).symm
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
lemma Ą [ᾞ G] :
    finrank ᾇ (ker (Ğ c)) =
      finrank ᾇ (Ὠ c)+ὗ c := by
  have h := Ῠ (Ἃ c)
  rw [←(Ἵ c).finrank_eq] at h
  exact h.symm.trans (Nat.add_comm ..)
lemma Ἄ [ᾞ G] (d : ἧ c) :
    ᾖ c.ί+1 = ᾖ G + finrank ᾇ (ker (Ğ c)) := by
  have a := Ŭ c.ί
  have e := Ŭ G
  have f := c.ü
  have b := ģ c.ί
  have g := ģ G
  rw [c.ἃ] at b
  rw [Ἲ c d] at a
  omega
lemma Đ [ᾞ G] (a : ἧ c) :
    ᾖ c.ί+1=ᾖ G+finrank ᾇ (Ὠ c)+ὗ c ∧
      finrank ᾇ (range (Ğ c))+ᾖ c.ί=ᾗ G+ᾖ G := by
  have h := Ἄ c a
  have h' := ì c
  refine ⟨by rw [h,Ą,Nat.add_assoc],?_⟩
  change _=finrank ᾇ (ἂ G)+ᾖ G
  omega
lemma í [ᾞ G] (h : (ώ : c.ί) ∈ frattini c.ί) : ἧ c := by
  intro a
  let f : c.ί →* ᾢ ᾇ := {
    toFun := λ x=>ῆ (a.1 x)
    map_one' := by change a.1 1=0; simpa using a.2 1 1
    map_mul' := λ x y=>a.2 x y }
  have b : Ἂ c.ί ≤ f.ker := by
    apply (ῑ _).mpr
    rintro _ ⟨x,rfl⟩
    change a.1 (x*x)=0
    rw [a.2,ἲ]
  exact b (ä h)
end
section
variable {G H J : Type*} [ᾟ G] [ᾟ H] [ᾟ J]
def Ἶ (f : H→*G) : ᾓ G →ₗ[ᾇ] ᾓ H := ᾏ (λ θ x y z => θ (f x) (f y) (f z)) λ _ _ => rfl
def Χ (f : H→*G) : ἤ G →ₗ[ᾇ] ἤ H :=
  ᾏ (λ u => ⟨λ x y=>u.1 (f x) (f y),⟨λ x=>by simp [u.2.1],λ y=>by simp [u.2.2]⟩⟩) λ _ _ => rfl
def Ἷ (f : H→*G) : (ᾓ G ⧸ Τ G) →ₗ[ᾇ] (ᾓ H ⧸ Τ H) :=
  (Τ G).mapQ (Τ H) (Ἶ f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨Χ f u,?_⟩
    funext x y z
    change u.1 (f y) (f z) + u.1 (f (x*y)) (f z)+u.1 (f x) (f (y*z))+u.1 (f x) (f y)=_
    simp only [Έ];rfl)
lemma Ů (f : H→*G) (g : J→*H) : Ἷ (f.comp g)=(Ἷ g).comp (Ἷ f) := by
  apply ext
  intro θ
  induction θ using induction_on with
  | _ θ => rfl
lemma Ï (c : ὔ G) :
    range (Ğ c) = ker (Ἷ c.ἥ) := by
  ext v
  induction v using induction_on with
  | _ θ =>
    have b : ᾧ (Τ G) θ ∈ ker (Ἷ c.ἥ) ↔ c.Γ θ := by
      change ᾧ (Τ c.ί) (Ἶ c.ἥ θ)=0 ↔ _
      rw [ῤ]
      constructor
      · rintro ⟨F,h⟩
        exact ⟨F.1,F.2,λ x y z => ῂ (ῂ (ῂ h x) y) z⟩
      · rintro ⟨F,f,h⟩
        exact ⟨⟨F,f⟩,funext (λ x=>funext (λ y=>funext (λ z=>h x y z)))⟩
    rw [b]
    apply Iff.symm
    by_cases j : ὶ θ
    · exact Ń c j
    · apply iff_of_false
      · rintro ⟨F,f,i⟩
        have d (g:G×ᾇ) : F (1,0) g=0 := f.1 _
        have e (g:G×ᾇ) : F g (1,0)=0 := f.2 _
        apply j
        refine ⟨λ x y=>?_,λ x y=>?_,λ x y=>?_⟩
        · have h := (i ᾀ (ὼ x) (ὼ y)).symm
          change θ 1 x y=c.ᾉ F ᾀ (ὼ x) (ὼ y) at h
          simpa [ᾉ,ύ,ᾀ,ὼ,c.À,d,ἲ] using h
        · have h := (i (ὼ x) ᾀ (ὼ y)).symm
          change θ x 1 y=c.ᾉ F (ὼ x) ᾀ (ὼ y) at h
          simpa [ᾉ,ύ,ᾀ,ὼ,c.À,c.Á,d,e,ἲ] using h
        · have h := (i (ὼ x) (ὼ y) ᾀ).symm
          change θ x y 1=c.ᾉ F (ὼ x) (ὼ y) ᾀ at h
          simpa [ᾉ,ύ,ᾀ,ὼ,c.Á,e,ἲ] using h
      · rintro ⟨p,k⟩
        change ᾧ (Τ G) (Ŕ c p)=ῦ θ at k
        obtain ⟨u,m⟩ := (ῥ (Τ G)).mp k
        have a (x y z : G) : θ x y z = ᾔ u.1 x y z+p.1.1 x*c.1 y z+p.2*c.ᾁ x y z := by
          have h := ῂ (ῂ (ῂ m x) y) z
          change ᾔ u.1 x y z=p.1.1 x*c.1 y z+p.2*c.ᾁ x y z-θ x y z at h
          grind
        have l : p.1.1 1=0 := by simpa using p.1.2 1 1
        apply j
        refine ⟨λ x y=>?_,λ x y=>?_,λ x y=>?_⟩ <;>
          rw [a] <;> simp [ᾔ,ᾁ,c.Á,c.À,l,u.2.1,u.2.2,ἲ]
lemma ą [ᾞ G] (c : ὔ G) (a : ἧ c) :
    finrank ᾇ (ker (Ἷ c.ἥ)) + ᾖ c.ί = ᾗ G+ᾖ G := by
  rw [←Ï c]
  exact (Đ c a).2
end
section
variable {A : Type*} [CommGroup A]
def ὀ (θ : ᾓ A) (x y z : A) : ᾇ :=
  θ x y z+θ x z y+θ y x z+θ y z x+θ z x y+θ z y x
lemma Ĥ (u : ᾒ A) (x y z : A) : ὀ (ᾔ u) x y z=0 := by
  simp [ὀ,ᾔ,mul_comm y x,mul_comm z x,mul_comm z y]
  grind
def Ὡ {X : Type*} (a : ᾑ X) (u : ᾒ X) (x y z : X) : ᾇ := a x*u y z
variable {Y : Type*} [ᾟ Y]
end
section
variable {E G : Type*} [ᾟ E] [ᾟ G]
lemma ĥ (F : E →* G) (Í : ᾥ F)
    (j : F.ker ≤ center E) (m : card F.ker=2) :
    ∃ c : ὔ G, ∃ e : E ≃* c.ί, ∀ x, c.ἥ (e x)=F x := by
  let i : ᾢ ᾇ ≃* F.ker := mulEquivOfPrimeCardEq
    (by change card (ZMod 2) = 2; simp) m
  let k (b : ᾇ) : E := i (ῆ b)
  have D : k 0=1 := ι ᾩ i.map_one
  have l (b d : ᾇ) : k (b+d)=k b*k d := ι ᾩ (i.map_mul (ῆ b) (ῆ d))
  have H : Function.Injective k := λ _ _ e => ι Multiplicative.toAdd (i.injective (ᾨ e))
  have I (x : E) (b : ᾇ) : x*k b=k b*x := ΐ (j (i (ῆ b)).2) x
  let s (x : G) : E := if x=1 then 1 else (Í x).choose
  have q : s 1=1 := if_pos rfl
  have r (x : G) : F (s x)=x := by
    by_cases J : x=1
    · subst x; rw [q,F.map_one]
    · simpa [s,J] using (Í x).choose_spec
  let X (x : G) (b : ᾇ) := k b * s x
  have w (x : G) (b : ᾇ) : F (X x b)=x := by
    change F (k b * s x)=x
    rw [F.map_mul,((i (ῆ b)).2),r,one_mul]
  have t (x : G) : ᾦ (X x) := λ _ _ e => H (mul_right_cancel e)
  have A (u : E) : ∃ b, X (F u) b=u := by
    let n : F.ker := ⟨u*(s (F u))⁻¹,by change F (_*_)=1; rw [F.map_mul,F.map_inv,r,mul_inv_cancel]⟩
    refine ⟨(i.symm n).toAdd,?_⟩
    change (i (i.symm n) : E)*s (F u)=u
    rw [i.apply_symm_apply]
    exact ῢ u _
  have ύ (x y : G) : ∃ b, X (x*y) b=s x*s y := by
    obtain ⟨b,v⟩ := A (s x*s y)
    rw [F.map_mul,r,r] at v
    exact ⟨b,v⟩
  let f (x y : G) := (ύ x y).choose
  have g (x y : G) : X (x*y) (f x y)=s x*s y := (ύ x y).choose_spec
  have B (x y : G) (b d : ᾇ) : X x b * X y d=X (x*y) (b+d+f x y) := by
    change (k b*s x)*(k d*s y)=k (b+d+f x y)*s (x*y)
    rw [l,l,Ὴ (k b*k d) (k (f x y)),← show X (x*y) (f x y)=k (f x y)*s (x*y) from rfl,g]
    rw [Ὴ (k b) (s x),←Ὴ (s x),I,Ὴ,Ὴ]
  have a (x : G) : X x 0=s x := by change k 0*s x=_;rw [D,one_mul]
  let c : ὔ G := {
    val := f
    À := λ x => t x (by simpa [one_mul,q,a] using (g 1 x))
    Á := λ x => t x (by simpa [mul_one,q,a] using (g x 1))
    Â := λ x y z => by
      have C := Ὴ (X x 0) (X y 0) (X z 0)
      simp [B,zero_add,add_zero,Ὴ] at C
      have M := t _ C
      dsimp [ᾔ]
      grind
  }
  let o : c.ί →* E := {
    toFun := λ z => X z.1 z.2
    map_one' := (a 1).trans q
    map_mul' := λ x y => (B _ _ _ _).symm
  }
  have p : Function.Bijective o := by
    constructor
    · rintro ⟨x,b⟩ ⟨y,d⟩ h
      change X x b=X y d at h
      have N := (w x b).symm.trans ((ι F h).trans (w y d))
      subst y
      exact ᾪ rfl (t x h)
    · intro u
      obtain ⟨b,v⟩ := A u
      exact ⟨((F u,b) : G×ᾇ),v⟩
  let e := MulEquiv.ofBijective o p
  refine ⟨c,e.symm,λ x => ?_⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact (w u.1 u.2).symm
end
section
variable {E G H : Type*} [ᾟ E] [ᾟ G] [ᾟ H]
def ů (f : E→*G) : ἂ G →ₗ[ᾇ] ἂ E :=
  ᾏ (λ a => ⟨λ x=>a.1 (f x),λ x y=>by change a.1 (f (x*y))=_;rw [Έ,a.2]⟩) λ _ _ => rfl
def Ἡ (f : E→*G) : ὖ G →ₗ[ᾇ] ὖ E :=
  ᾏ (λ u => ⟨Χ f u.1,by funext x y z; have h := ῂ (ῂ (ῂ u.2 (f x)) (f y)) (f z); change ᾔ u.1.1 (f x) (f y) (f z)=0 at h; change u.1.1 (f y) (f z)+u.1.1 (f (x*y)) (f z)+u.1.1 (f x) (f (y*z))+u.1.1 (f x) (f y)=0; simpa [Έ,ᾔ] using h⟩) λ _ _ => rfl
def Ş (i : E≃*G) : ἂ G ≃ₗ[ᾇ] ἂ E :=
  LinearEquiv.ofLinearMap (ů i.toMonoidHom) (ů i.symm.toMonoidHom)
    (by ext a x;change a.1 (i.symm (i x))=a.1 x;rw [i.symm_apply_apply])
    (by ext a x;change a.1 (i (i.symm x))=a.1 x;rw [i.apply_symm_apply])
def Ἅ (i : E≃*G) : ὖ G ≃ₗ[ᾇ] ὖ E :=
  LinearEquiv.ofLinearMap (Ἡ i.toMonoidHom) (Ἡ i.symm.toMonoidHom)
    (by apply ext; intro a;apply ᾨ;apply ᾨ;funext x y
        change a.1.1 (i.symm (i x)) (i.symm (i y))=a.1.1 x y
        rw [i.symm_apply_apply,i.symm_apply_apply])
    (by apply ext; intro a;apply ᾨ;apply ᾨ;funext x y
        change a.1.1 (i (i.symm x)) (i (i.symm y))=a.1.1 x y
        rw [i.apply_symm_apply,i.apply_symm_apply])
lemma ὁ (i : E≃*G) : ᾗ E=ᾗ G := (Ş i).finrank_eq.symm
lemma ὂ [ᾞ E] [ᾞ G] (i : E≃*G) : ᾖ E=ᾖ G := by
  have a := Ŭ E
  have c := Ŭ G
  have b := ģ E
  have d := ģ G
  rw [ᾴ i.toEquiv] at b
  rw [ὁ i,←(Ἅ i).finrank_eq] at a
  omega
lemma Ķ (i : E≃*G) : ᾦ (Ἷ i.toMonoidHom) := by
  have inv : Function.LeftInverse (Ἷ i.symm.toMonoidHom) (Ἷ i.toMonoidHom) := by
    intro x
    induction x using induction_on with
    | _ x =>
      apply ι (ᾧ (Τ G))
      funext a b c
      change x (i (i.symm a)) (i (i.symm b)) (i (i.symm c))=x a b c
      rw [i.apply_symm_apply,i.apply_symm_apply,i.apply_symm_apply]
  exact inv.injective
lemma ķ [ᾞ E] [ᾞ G] (f : E→*G) (l : ᾥ f)
    (a : f.ker ≤ center E) (m : card f.ker=2) (hΦ : f.ker ≤ frattini E) :
    finrank ᾇ (ker (Ἷ f)) + ᾖ E = ᾗ G+ᾖ G ∧ ᾗ E=ᾗ G := by
  obtain ⟨c,⟨i,j⟩⟩ := ĥ f l a m
  have g : c.ἥ.comp i.toMonoidHom=f := MonoidHom.ext j
  have b : (ώ:c.ί) ∈ frattini c.ί := by
    obtain ⟨u,k⟩ := i.surjective (ώ:c.ί)
    have d : u ∈ f.ker := by
      rw [MonoidHom.mem_ker,←j u,k];rfl
    have e : i u∈frattini c.ί := ῡ (φ:=i.toMonoidHom) i.surjective (hΦ d)
    rwa [k] at e
  have h := í c b
  refine ⟨?_,(ὁ i).trans (Ἲ c h)⟩
  rw [ὂ i,←g,Ů,LinearMap.ker_comp,ῧ.mpr (Ķ i),Submodule.comap_bot]
  exact ą c h
end
section
variable {E G : Type*} [ᾟ E] [ᾟ G]
def ὃ (f : E→*G) : ᾕ G →ₗ[ᾇ] ᾕ E :=
  (range (ř G)).mapQ (range (ř E)) (Ἡ f) (by
    rintro _ ⟨u,rfl⟩
    refine ⟨⟨λ x=>u.1 (f x),by change u.1 (f 1)=0;rw [map_one];exact u.2⟩,?_⟩
    apply ᾨ;apply ᾨ
    funext x y
    change u.1 (f y)+u.1 (f (x*y))+u.1 (f x)=u.1 (f y)+u.1 (f x*f y)+u.1 (f x)
    rw [Έ])
def ὄ (a : ἂ G) : ὖ G →ₗ[ᾇ] ᾓ G :=
  ᾏ (λ u => Ὡ a.1 u.1.1) λ u v => by funext x y z;change a.1 x*(u.1.1 y z+v.1.1 y z)=_;rw [mul_add];rfl
def ὅ (a : ἂ G) : ᾕ G →ₗ[ᾇ] (ᾓ G ⧸ Τ G) :=
  (range (ř G)).mapQ (Τ G) (ὄ a) (by
    rintro _ ⟨t,rfl⟩
    have b : a.1 1=0 := by simpa using a.2 1 1
    have c : t.1 1=0 := t.2
    let u (x y : G) : ᾇ := a.1 x*t.1 y
    refine ⟨⟨u,⟨λ x=>by simp [u,b],λ x=>by simp [u,c]⟩⟩,?_⟩
    funext x y z
    change ᾔ u x y z=a.1 x*(t.1 z+t.1 (y*z)+t.1 y)
    dsimp [ᾔ,u]
    rw [a.2]
    grind)
lemma Ψ (f : E→*G) (a : ἂ G) (v : ᾕ G) :
    Ἷ f (ὅ a v) = ὅ (ů f a) (ὃ f v) := by
  induction v using induction_on with
  | _ u => rfl
lemma Ý (c : ὔ G) (a : ἂ G) :
    ὅ a (ῦ (⟨⟨c.1,⟨c.À,c.Á⟩⟩,
      funext λ x=>funext λ y=>funext λ z=>c.Â x y z⟩ : ὖ G)) = Ŝ c a := by
  apply ι (ᾧ (Τ G))
  funext x y z
  change a.1 x*c.1 y z = a.1 x*c.1 y z+0*_
  simp
end
section
variable {G : Type*} [ᾟ G] (c : ὔ G)
def Ἆ : ᾕ G := ῦ (⟨⟨c.1,⟨c.À,c.Á⟩⟩,
      funext λ x=>funext λ y=>funext λ z=>c.Â x y z⟩ : ὖ G)
lemma î (h : Ἆ c≠0) : ἧ c := by
  intro a
  by_contra g
  have e : a.1 ώ=1 := (ἠ _).resolve_left g
  have b (x : G) (i : ᾇ) : a.1 ((x,i) : G×ᾇ)=a.1 (ὼ x)+i := by
    rcases ἠ i with rfl|rfl
    · simp [ὼ]
    · have f : c.ύ (ὼ x) ώ=(x,1) := by simp [ύ,ώ,ὼ,c.Á]
      have b := a.2 (ὼ x) ώ
      change a.1 (c.ύ (ὼ x) ώ)=_ at b
      rwa [f,e] at b
  apply h
  apply (ῤ _).mpr
  let t : ἣ G := ⟨λ x=>a.1 (ὼ x),by
    change a.1 (1:c.ί)=0
    simpa using a.2 1 1⟩
  refine ⟨t,?_⟩
  apply ᾨ;apply ᾨ;funext x y
  have d := a.2 (ὼ x) (ὼ y)
  change a.1 (c.ύ (ὼ x) (ὼ y))=a.1 (ὼ x)+a.1 (ὼ y) at d
  change a.1 ((x*y,0+0+c.1 x y) : G×ᾇ)=a.1 (ὼ x)+a.1 (ὼ y) at d
  rw [zero_add,zero_add,b] at d
  change a.1 (ὼ y)+a.1 (ὼ (x*y))+a.1 (ὼ x)=c.1 x y
  grind
def Ἢ : ᾓ G ⧸ Τ G := (Τ G).mkQ c.ᾁ
lemma đ (a : ἂ G) (e : ᾇ) :
    Ğ c (a,e)=Ŝ c a+e • Ἢ c := by
  change (Τ G).mkQ _ = (Τ G).mkQ _+e • (Τ G).mkQ _
  rw [←map_smul,←map_add]
  congr 1
  funext x y z
  change a.1 x*c.1 y z+e*c.ᾁ x y z=(a.1 x*c.1 y z+0*c.ᾁ x y z)+e*c.ᾁ x y z
  simp
lemma ĸ :
    ὗ c=1 ↔ Ἢ c ∈ range (Ŝ c) := by
  have b : range (Ἃ c)=⊤ ↔ (1:ᾇ) ∈ range (Ἃ c) := by
    constructor
    · intro h;rw [h];trivial
    · intro h;apply top_unique;intro x _
      rcases ἠ x with rfl|rfl
      · exact Submodule.zero_mem _
      · exact h
  have d : ὗ c=1 ↔ range (Ἃ c)=⊤ := by
    constructor
    · intro h;exact Submodule.eq_top_of_finrank_eq (h.trans (ῌ ..).symm)
    · intro h;rw [ὗ,h,finrank_top,ῌ]
  rw [d,b]
  constructor
  · rintro ⟨p,i⟩
    have f : p.1.2=1 := i
    refine ⟨p.1.1,?_⟩
    have e : Ğ c (p.1.1,p.1.2)=0 := p.2
    rw [đ,f,one_smul] at e
    have g : Ἢ c+Ἢ c=0 := by rw [←two_smul ᾇ,ᾎ,zero_smul]
    exact add_right_cancel (e.trans g.symm)
  · rintro ⟨a,j⟩
    refine ⟨⟨(a,1),?_⟩,rfl⟩
    change Ğ c (a,1)=0
    rw [đ,one_smul,j,←two_smul ᾇ,ᾎ,zero_smul]
end
section
variable {G : Type*} [ᾟ G]
def ὔ.Ὑ (c : ὔ G) : ὖ G :=
  ⟨⟨c.1,c.À,c.Á⟩,by funext x y z; exact c.Â x y z⟩
def Ὓ (z : ὖ G) : ὔ G :=
  ⟨z.1.1,z.1.2.1,z.1.2.2,
    λ x y w => ῂ (ῂ (ῂ z.2 x) y) w⟩
def Ἇ (c h : ὔ G) (t : G → ᾇ)
    (a : ∀ x y, t y + t (x*y) + t x = c.1 x y - h.1 x y) : c.ί ≃* h.ί where
  toFun x := (x.1,x.2+t x.1)
  invFun x := (x.1,x.2+t x.1)
  left_inv x := ᾪ rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,ἲ,add_zero])
  right_inv x := ᾪ rfl (by change x.2+t x.1+t x.1=x.2; rw [add_assoc,ἲ,add_zero])
  map_mul' x y := by
    change ((x.1*y.1,x.2+y.2+c.1 x.1 y.1+t (x.1*y.1)) : G × ᾇ) =
      (x.1*y.1,(x.2+t x.1)+(y.2+t y.1)+h.1 x.1 y.1)
    congr 1
    grind
def Ε (x : ᾕ G) : ὔ G :=
  Ὓ ((ΰ (range (ř G))) x).choose
lemma Ē (c : ὔ G) :
    ∃ x : ᾕ G, ∃ e : c.ί ≃* (Ε x).ί,
      ∀ g : c.ί, (Ε x).ἥ (e g)=c.ἥ g := by
  let x : ᾕ G := ῦ c.Ὑ
  let a := ((ΰ (range (ř G))) x).choose
  have h : (ῦ c.Ὑ : ᾕ G) = Submodule.Quotient.mk a :=
    ((ΰ (range (ř G))) x).choose_spec.symm
  obtain ⟨t,d⟩ := (ῥ _).mp h
  have b (y z : G) : t.1 z + t.1 (y*z) + t.1 y = c.1 y z - (Ε x).1 y z :=
    ι (λ j : ὖ G => j.1.1 y z) d
  exact ⟨x,Ἇ c (Ε x) t.1 b,λ _ => rfl⟩
end
section
variable {G E : Type*} [ᾟ G] [ᾟ E]
lemma Ζ :
    ∀ a b c d A B C D : ᾇ, a+b+c+d=0 → A+B+C+D=0 →
    a*A+b*B+c*C+d*D =
      (d+D)*(b+B)+(a+A)*(c+C)-(d*b+a*c + (D*B+A*C)) := by decide
def Ὀ (u v w : ᾇ) := w+u*v+u*w+v*w
lemma ş :
    ∀ x y z xy yz xyz : ᾇ,
      Ὀ y z yz + Ὀ xy z xyz + Ὀ x yz xyz + Ὀ x y xy =
      (y+xy+x)*(z+xyz+xy)+(z+yz+y)*(yz+xyz+x) := by decide
lemma Ω (u : ᾇ) : Ὀ 0 u u=0 ∧ Ὀ u 0 u=0 :=
  (show ∀u : ᾇ,Ὀ 0 u u=0 ∧ Ὀ u 0 u=0 by decide) u
def ἐ (G : Type*) [ᾟ G] : ὖ G →ₗ[ᾇ] (ᾓ G ⧸ Τ G) :=
  ᾏ (λ u => Ἢ (Ὓ u)) λ u v => by
    change ῦ _ = ῦ _ + ῦ _
    rw [←Submodule.Quotient.mk_add]; apply (ῥ _).mpr
    refine ⟨⟨λ x y => u.1.1 x y * v.1.1 x y,⟨λ y => by simp [u.1.2.1],λ x => by simp [u.1.2.2]⟩⟩,?_⟩
    funext x y z; exact Ζ _ _ _ _ _ _ _ _ ((Ὓ u).Â x y z) ((Ὓ v).Â x y z)
def ὸ (G : Type*) [ᾟ G] : ᾕ G →ₗ[ᾇ] (ᾓ G ⧸ Τ G) :=
  (range (ř G)).liftQ (ἐ G) (by
    rintro _ ⟨t,rfl⟩
    apply (ῤ _).mpr
    let F (x y : G) := Ὀ (t.1 x) (t.1 y) (t.1 (x*y))
    have a : t.1 1=0 := t.2
    refine ⟨⟨F,⟨λ y => by simpa only [F,a,one_mul] using (Ω (t.1 y)).1,
      λ x=>by simpa only [F,a,mul_one] using (Ω (t.1 x)).2⟩⟩,?_⟩
    funext x y z
    change Ὀ _ _ _ + Ὀ _ _ (t.1 ((x*y)*z)) +
      Ὀ _ _ _ +Ὀ _ _ _ =
      (t.1 y+t.1 (x*y)+t.1 x)*(t.1 z+t.1 ((x*y)*z)+t.1 (x*y))+
      (t.1 z+t.1 (y*z)+t.1 y)*(t.1 (y*z)+t.1 (x*(y*z))+t.1 x)
    rw [Ὴ]
    exact ş ..)
lemma Ĺ (c : ὔ G) : ὸ G (Ἆ c)=Ἢ c := rfl
lemma Η (f : E →* G) (u : ᾕ G) :
    Ἷ f (ὸ G u)=ὸ E (ὃ f u) := by
  induction u using induction_on with
  | _ v =>
    apply ι (ᾧ (Τ E))
    funext x y z
    change v.1.1 (f x) (f y)*v.1.1 (f x*f y) (f z)+
      v.1.1 (f y) (f z)*v.1.1 (f x) (f y*f z)=
      v.1.1 (f x) (f y)*v.1.1 (f (x*y)) (f z)+
      v.1.1 (f y) (f z)*v.1.1 (f x) (f (y*z))
    rw [Έ,Έ]
end
abbrev Ὕ (d : ℕ) := ᾢ (Fin d → ᾇ)
abbrev Ὢ (d : ℕ) := ᾂ d → ᾇ
def Ὣ {d : ℕ} (u : Ὢ d) : P d 1 := λ l _ => u l
def Ὁ {d : ℕ} (B : V d →+ V d →+ V 1) : ὖ (Ὕ d) :=
  ⟨⟨λ x y => B x.toAdd y.toAdd 0,
    λ y => by change B 0 y.toAdd 0=0; simp,
    λ x => by change B x.toAdd 0 0=0; simp⟩,by
    funext x y z
    change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
      B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
    simp only [map_add,AddMonoidHom.add_apply,Pi.add_apply]
    grind⟩
def β (d : ℕ) : Ὢ d →ₗ[ᾇ] ὖ (Ὕ d) :=
  ᾏ (λ u => Ὁ (ᾃ (Ὣ u))) λ u v => by apply ᾨ;apply ᾨ;funext x y;change ᾃ (Ὣ u+Ὣ v) x.toAdd y.toAdd 0=_;rw [Ἳ];rfl
def Ὂ (d : ℕ) : Ὢ d →ₗ[ᾇ] ᾕ (Ὕ d) :=
  (range (ř (Ὕ d))).mkQ.comp (β d)
lemma Θ (d : ℕ) : ᾦ (Ὂ d) := by
  apply ῧ.mp
  apply le_bot_iff.mp
  intro u e
  obtain ⟨g,f⟩ := (ῤ _).mp (e)
  let C (x y : V d) : ᾇ := ᾃ (Ὣ u) x y 0
  have b (x y : V d) : g.1 (ῆ y) + g.1 (ῆ (x+y)) + g.1 (ῆ x)=C x y :=
    ι (λ z : ὖ (Ὕ d) => z.1.1 (ῆ x) (ῆ y)) f
  have c (x y : V d) : C x y=C y x := by
    rw [←b,←b y x,add_comm y x]
    abel
  have a (x : V d) : C x x=0 := by
    rw [←b,ņ]
    rw [show g.1 (ῆ 0)=0 from g.2,add_zero,ἲ]
  funext l
  rcases l with p | i
  · let k := (Sum.inl p : ᾂ d)
    calc
      u (.inl p) = C (ᾌ (ᾊ k)) (ᾌ (ᾋ k)) := (ῂ (Δ (Ὣ u) k) 0).symm
      _ = C (ᾌ (ᾋ k)) (ᾌ (ᾊ k)) := c _ _
      _ = 0 := ῂ (Ἀ (Ὣ u) _ _ p.2.isLt) 0
  · exact (ῂ (Δ (Ὣ u) (.inr i)) 0).symm.trans (a (ᾌ i))
lemma Ű (d : ℕ) : ᾥ (Ὂ d) := by
  intro z
  obtain ⟨b, rfl⟩ := ΰ (range (ř (Ὕ d))) z
  let c := Ὓ b
  let e : c.ἥ.ker ≃* Ὕ 1 := {
    toFun := λ w => ῆ (λ _ => w.1.2)
    invFun := λ v => ⟨(1, v.toAdd 0), rfl⟩
    left_inv := λ ⟨⟨x, a⟩, k⟩ => ᾨ (ᾪ (k.symm) rfl)
    right_inv := λ v => ῄ (funext λ j => ι v.toAdd (Subsingleton.elim 0 j))
    map_mul' := λ f n => by
      apply ῄ; funext j
      change f.1.2 + n.1.2 + c.1 f.1.1 n.1.1 = f.1.2 + n.1.2
      rw [show f.1.1 = 1 from f.2, c.À, add_zero] }
  obtain ⟨σ, u, o, hπ, g⟩ := Ù c.ἥ c.ŕ c.ğ e
  let t := λ l => u l 0
  have m : Ὣ t = u := funext λ l => funext λ i => ι (u l) (Subsingleton.elim 0 i)
  refine ⟨t, (ῥ _).mpr ⟨⟨λ x => (σ x.toAdd).2, ι Prod.snd o⟩,
    ᾨ (ᾨ (funext λ x => funext λ y => ?_))⟩⟩
  have h := ι Prod.snd (g x.toAdd y.toAdd)
  have k (a : Ὕ d) : (σ a.toAdd).1 = a := hπ a.toAdd
  change (σ x.toAdd).2 + (σ y.toAdd).2 + c.1 (σ x.toAdd).1 (σ y.toAdd).1 =
    ᾃ u x.toAdd y.toAdd 0 + (σ (x.toAdd + y.toAdd)).2 + c.1 1 (σ (x.toAdd + y.toAdd)).1 at h
  rw [k, k, c.À, add_zero] at h
  change (σ y.toAdd).2 + (σ (x.toAdd + y.toAdd)).2 + (σ x.toAdd).2 = ᾃ (Ὣ t) x.toAdd y.toAdd 0 - c.1 x y
  rw [m]
  linear_combination (norm := (ring_nf; simp [ᾎ])) h
def Ň (d : ℕ) : Ὢ d ≃ₗ[ᾇ] ᾕ (Ὕ d) :=
  LinearEquiv.ofBijective (Ὂ d) ⟨Θ d, Ű d⟩
lemma ű (d : ℕ) : ᾖ (Ὕ d)=d*(d-1)/2+d := by
  change finrank ᾇ (ᾕ (Ὕ d))=_
  rw [←(Ň d).finrank_eq]
  change finrank ᾇ (ᾂ d → ᾇ)=_
  rw [Module.finrank_fintype_fun_eq_card,←card_eq_fintype_card]
  simp only [ᾂ,Nat.card_sum,Ņ,ᾷ]
lemma Ñ {d } (u : Ὢ d) (z : ὖ (Ὕ d))
    (c : ῦ z = Ň d u) :
    (∀ i, z.1.1 (ῆ (ᾌ i)) (ῆ (ᾌ i))=u (.inr i)) ∧
    (∀ p : (i : Fin d) × Fin i.1, let l : ᾂ d := .inl p
      let x : Ὕ d := ῆ (ᾌ (ᾊ l))
      let y : Ὕ d := ῆ (ᾌ (ᾋ l))
      z.1.1 x y + z.1.1 y x=u l) := by
  obtain ⟨g,e⟩ := (ῥ _).mp (c)
  let C (x y : V d) := ᾃ (Ὣ u) x y 0
  have a (x y : V d) : g.1 (ῆ y) + g.1 (ῆ (x+y)) + g.1 (ῆ x)=
      z.1.1 (ῆ x) (ῆ y) - C x y :=
    ι (λ t : ὖ (Ὕ d) => t.1.1 (ῆ x) (ῆ y)) e
  constructor
  · intro i
    have h := a (ᾌ i) (ᾌ i)
    rw [ņ,show g.1 (ῆ 0)=0 from g.2,add_zero,ἲ] at h
    exact (sub_eq_zero.mp h.symm).trans (ῂ (Δ (Ὣ u) (.inr i)) 0)
  · intro p
    let l : ᾂ d := .inl p
    let x := ᾌ (ᾊ l)
    let y := ᾌ (ᾋ l)
    have h := a x y
    have h' := a y x
    rw [add_comm y x] at h'
    have b : C x y=u l := ῂ (Δ (Ὣ u) l) 0
    have hl' : C y x=0 := ῂ (Ἀ (Ὣ u) _ _ p.2.isLt) 0
    dsimp
    rw [←b]
    rw [hl'] at h'
    grind
def Ų (d : ℕ) : ἂ (Ὕ d) ≃ₗ[ᾇ] Dual ᾇ (V d) where
  toFun a :=
    let h : V d →+ ᾇ := {
      toFun := λ x => a.1 (ῆ x)
      map_zero' := by have h := a.2 1 1; change a.1 1=0; simpa using h
      map_add' x y := a.2 (ῆ x) (ῆ y)
    }
    h.toZModLinearMap 2
  invFun f := ⟨λ x=>f x.toAdd,λ x y=>f.map_add x.toAdd y.toAdd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma Š {d } (a : ἂ (Ὕ d)) (p : a ≠ 0) :
    ∃ (φ : Ὕ d ≃* Ὕ d) (k : Fin d), ∀ x : Ὕ d, a.1 (φ x) = x.toAdd k := by
  have e : ∃ k : Fin d, a.1 (ῆ (ᾌ k)) = 1 := by
    by_contra h; push Not at h; apply p; apply ᾨ; funext x
    have n (k : Fin d) : a.1 (ῆ (ᾌ k)) = 0 := (ἠ _).resolve_right (h k)
    have b : x.toAdd = ∑ k, x.toAdd k • ᾌ k := funext λ j => by simp [ᾌ]
    have o : ∀ (s : ᾝ (Fin d)) (v : Fin d → ᾇ), a.1 (ῆ (∑ k ∈ s, v k • ᾌ k)) = 0 := by
      classical intro s v; induction s using Finset.induction_on with
      | empty => simpa using a.2 1 1
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, ofAdd_add, a.2, ih, add_zero]
        rcases ἠ (v i) with hvi | hvi
        · simpa [hvi] using a.2 1 1
        · simp [hvi, n i]
    simpa [← b] using o univ x.toAdd
  obtain ⟨k, q⟩ := e
  let f : V d →ₗ[ᾇ] ᾇ := Ų d a
  have g : f (ᾌ k) = 1 := q
  let T : V d →ₗ[ᾇ] V d := ᾏ (λ v i => if i = k then f v else v i) λ u v => funext λ i => by dsimp; split_ifs <;> simp [map_add]
  have c (v : V d) : f (T v) = v k := by
    have l : T v = v + (f v + v k) • ᾌ k := funext λ i => by
      change (if i = k then f v else v i) = _; split_ifs with h <;> simp [ᾌ, h]; grind
    rw [l, map_add, map_smul, g, smul_eq_mul, mul_one]; grind
  have m (v : V d) : T (T v) = v := funext λ i => by
    change (if i = k then f (T v) else (if i = k then f v else v i)) = v i
    split_ifs with h <;> simp [h, c]
  refine ⟨(LinearEquiv.ofInvolutive T m).toAddEquiv.toMultiplicative, k, λ x => c x.toAdd⟩
def Ὗ {G : Type*} (v : ᾓ G) (x y : G) := v x x y+v x y x+v y x x
lemma ĺ {G : Type*} [CommGroup G] (u : ἤ G) (x y : G)
    (a : x*x=1) : Ὗ (ᾔ u.1) x y=0 := by
  simp [Ὗ,ᾔ,a,mul_comm y x,u.2.1,u.2.2]
  grind
lemma Ι {G : Type*} [CommGroup G] (c : ὔ G) (x y : G)
    (b : x*x=1) : Ὗ c.ᾁ x y=c.1 x y+c.1 y x := by
  have a := c.Â x y x
  simp [ᾔ,mul_comm y x] at a
  simp [Ὗ,ᾁ,b,mul_comm y x,c.À,c.Á,mul_zero,zero_add,add_zero]
  have h : ∀ p q r s : ᾇ, q+s+r+p=0 → p*r+(p*s+q*r)+q*s=p+q := by decide
  exact h _ _ _ _ a
def ἑ {d : ℕ} (x y : Ὕ d) :
    (ᾓ (Ὕ d) ⧸ Τ (Ὕ d)) →ₗ[ᾇ] ᾇ :=
  (Τ (Ὕ d)).liftQ (ᾏ (λ v=>Ὗ v x y) λ _ _ => by dsimp [Ὗ];abel) (by
    rintro _ ⟨u,rfl⟩
    exact ĺ u x y (ι ῆ (ņ x.toAdd)))
lemma ē {d } (x y : Ὕ d) (c : ὔ (Ὕ d))
    (a : ἂ (Ὕ d)) (b : a.1 x=0) (e : a.1 y=0) :
    ἑ x y (Ἢ c - ὅ a (Ἆ c)) = c.1 x y+c.1 y x := by
  rw [map_sub]
  change Ὗ c.ᾁ x y-Ὗ (Ὡ a.1 c.1) x y=_
  rw [Ι c x y (ι ῆ (ņ x.toAdd))]
  simp [Ὗ,Ὡ,b,e]
def Ļ {n : ℕ} (p : Fin (n+1)) : Ὕ (n+1) →* Ὕ n where
  toFun x := ῆ (λ i=>x.toAdd (p.succAbove i))
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev ᾍ (n : ℕ) := (i : Fin n) × Fin i.1
def Ἣ (n : ℕ) : (ᾍ n → ᾇ) →ₗ[ᾇ] Ὢ n :=
  ᾏ (λ u => Sum.elim u λ _=>0) λ _ _ => by funext i;cases i <;> simp
lemma ų {n } (a : ἂ (Ὕ (n+1))) (d : a ≠ 0) :
    ∃ (R : Ὕ (n+1) →* Ὕ n) (x : Fin n → Ὕ (n+1)) (e : Ὕ (n+1)),
      (∀i,R (x i)=ῆ (ᾌ i)) ∧ (∀i,a.1 (x i)=0) ∧ R e=1 ∧ a.1 e=1 := by
  obtain ⟨φ,p,c⟩ := Š a d
  let y (i : Fin n) : Ὕ (n+1) := ῆ (p.insertNth 0 (ᾌ i))
  let v : Ὕ (n+1) := ῆ (p.insertNth 1 (λ _=>0))
  let R := (Ļ p).comp φ.symm.toMonoidHom
  have b (w : Ὕ (n+1)) : R (φ w)=Ļ p w :=
    ι (Ļ p) (φ.symm_apply_apply w)
  refine ⟨R,λ i=>φ (y i),φ v,?_,?_,?_,?_⟩
  · intro i; rw [b]
    apply ῄ
    funext j
    exact Fin.insertNth_apply_succAbove (α:=λ _=>ᾇ) p 0 (ᾌ i) j
  · intro i; rw [c]
    exact Fin.insertNth_apply_same (α:=λ _=>ᾇ) p 0 (ᾌ i)
  · rw [b]
    apply ῄ
    funext j
    exact Fin.insertNth_apply_succAbove (α:=λ _=>ᾇ) p 1 (λ _=>0) j
  · rw [c]
    exact Fin.insertNth_apply_same (α:=λ _=>ᾇ) p 1 (λ _=>0)
lemma š (d : ℕ) :
    d*(d-1)/2 ≤ finrank ᾇ (range (ὸ (Ὕ d)-ὅ 0)) := by
  let T := (Ὂ d).comp (Ἣ d)
  let F := (ὸ (Ὕ d)-ὅ 0).comp T
  have e : Function.Injective F := by
    apply ῧ.mp
    apply le_bot_iff.mp
    intro u f
    funext p
    let l : ᾂ d := .inl p
    let z := β d (Ἣ d u)
    let c := Ὓ z
    let x : Ὕ d := ῆ (ᾌ (ᾊ l))
    let y : Ὕ d := ῆ (ᾌ (ᾋ l))
    have zero : Ἢ c-ὅ 0 (Ἆ c)=0 := f
    have a := ē x y c 0 rfl rfl
    rw [zero,map_zero] at a
    exact ((Ñ (Ἣ d u) z rfl).2 p).symm.trans a.symm
  have b := finrank_mono (LinearMap.range_comp_le_range T (ὸ (Ὕ d)-ὅ 0))
  change finrank ᾇ (range F) ≤ _ at b
  rw [Ῡ e,
    Module.finrank_fintype_fun_eq_card,←card_eq_fintype_card,
    Ņ] at b
  exact b
lemma Ħ {n } (a : ἂ (Ὕ (n+1))) (m : a ≠ 0) :
    ᾖ (Ὕ n) ≤ finrank ᾇ (range (ὸ (Ὕ (n+1))-ὅ a)) := by
  obtain ⟨R,x,e,d,f,g,o⟩ := ų a m
  let T := (ὃ R).comp (Ὂ n)
  let F := (ὸ (Ὕ (n+1))-ὅ a).comp T
  have j : Function.Injective F := by
    apply ῧ.mp
    apply le_bot_iff.mp
    intro u k
    let z := β n u
    let c := Ὓ (Ἡ R z)
    have zero : Ἢ c-ὅ a (Ἆ c)=0 := k
    funext l
    rcases l with p | i
    · let l : ᾂ n := .inl p
      let r := ᾊ l
      let s := ᾋ l
      have b := ē (x r) (x s) c a (f r) (f s)
      rw [zero,map_zero] at b
      change 0=z.1.1 (R (x r)) (R (x s))+z.1.1 (R (x s)) (R (x r)) at b
      rw [d,d] at b
      exact ((Ñ u z rfl).2 p).symm.trans b.symm
    · have b := ι (ἑ (x i) e) zero
      rw [map_sub,map_zero] at b
      change Ὗ c.ᾁ (x i) e-Ὗ (Ὡ a.1 c.1) (x i) e=0 at b
      rw [Ι c (x i) e (ι ῆ (ņ (x i).toAdd))] at b
      simp [Ὗ,Ὡ,f,o,zero_mul,zero_add,one_mul] at b
      change z.1.1 (R (x i)) (R e)+z.1.1 (R e) (R (x i))-z.1.1 (R (x i)) (R (x i))=0 at b
      rw [d,g,z.1.2.1,z.1.2.2,zero_add,zero_sub,neg_eq_zero] at b
      exact ((Ñ u z rfl).1 i).symm.trans b
  have h := finrank_mono (LinearMap.range_comp_le_range T (ὸ (Ὕ (n+1))-ὅ a))
  rw [show ((ὸ (Ὕ (n+1))-ὅ a).comp T)=F from rfl,Ῡ j,
    (Ň n).finrank_eq] at h
  exact h
lemma Ŵ {d } (a : ἂ (Ὕ d)) :
    d*(d-1)/2 ≤ finrank ᾇ (range (ὸ (Ὕ d)-ὅ a)) := by
  by_cases c : a=0
  · subst a; exact š d
  cases d with
  | zero => simp
  | succ n =>
    have h := Ħ a c
    rw [ű] at h
    have b : (n+1)*((n+1)-1)/2=n*(n-1)/2+n := by
      cases n with
      | zero => decide
      | succ j =>
        simp only [Nat.add_sub_cancel]
        rw [show (j+1+1)*(j+1)=(j+1)*j+2*(j+1) by ring]
        omega
    rwa [b]
def ὠ {d : ℕ} (i : Fin d) : Ὕ d := ῆ (ᾌ i)
lemma ħ {G : Type*} [ᾟ G] (g : ἤ G) (x : G) (a : x*x=1) :
    ᾔ g.1 x x x=0 := by simp [ᾔ,a,g.2.1,g.2.2,ἲ]
lemma Ὤ {d } (i : Fin d) : ὠ i*ὠ i=1 :=
  congrArg ῆ (ņ (ᾌ i))
lemma Ú {d } (a : ἂ (Ὕ d)) (k : Fin d)
    (r : ∀i,(a.1 (ὠ i))=if i=k then 1 else 0) : ᾦ (ὅ a) := by
  apply ῧ.mp
  apply le_bot_iff.mp
  intro v x
  obtain ⟨w,rfl⟩ := Ű d v
  let z := β d w
  let u (i j : Fin d) := z.1.1 (ὠ i) (ὠ j)
  let θ := Ὡ a.1 z.1.1
  obtain ⟨g,y⟩ := (ῤ (Τ (Ὕ d))).mp
    (x)
  have n : ᾔ g.1=θ := y
  have e (i j : Fin d) : a.1 (ὠ i)*u i j + a.1 (ὠ i)*u j i + a.1 (ὠ j)*u i i=0 := by
    change Ὗ θ (ὠ i) (ὠ j)=0
    rw [←n]
    exact ĺ _ _ _ (Ὤ i)
  have o (i j l : Fin d) : a.1 (ὠ i)*(u j l+u l j)+a.1 (ὠ j)*(u i l+u l i)+
      a.1 (ὠ l)*(u i j+u j i)=0 := by
    have h := Ĥ g.1 (ὠ i) (ὠ j) (ὠ l)
    rw [n] at h
    dsimp [ὀ,θ,Ὡ] at h
    simpa [u,mul_add,add_assoc] using h
  have q : a.1 (ὠ k)=1 := by simp [r]
  have c (i : Fin d) : u i i=0 := by
    by_cases h : i=k
    · subst i
      have h := ħ g (ὠ k) (Ὤ k)
      rw [n] at h
      change a.1 (ὠ k)*u k k=0 at h
      simpa [q,one_mul] using h
    · simpa [r,h] using e i k
  have b (i j : Fin d) (C : i≠j) : u i j+u j i=0 := by
    by_cases A : i=k
    · subst i
      simpa [q,c] using e k j
    by_cases B : j=k
    · subst j
      simpa [q,c,add_comm] using e k i
    simpa [r,A,B] using o k i j
  have f : w=0 := by
    funext slot
    rcases slot with p|i
    · let l : ᾂ d := .inl p
      have m : ᾋ l < ᾊ l := p.2.isLt
      have h := b (ᾊ l) (ᾋ l) m.ne'
      have s : u (ᾊ l) (ᾋ l)=w l := ῂ (Δ (Ὣ w) l) 0
      have t : u (ᾋ l) (ᾊ l)=0 := ῂ (Ἀ (Ὣ w) _ _ m) 0
      simpa [s,t,l] using h
    · exact (ῂ (Δ (Ὣ w) (.inr i)) 0).symm.trans (c i)
  change Ὂ d w=0
  rw [f,map_zero]
lemma Ò {S : Type*} [ᾠ S] [ᾡ ᾇ S] [ᾞ S]
    (L : ᾜ ᾇ S) (P : S→Prop) (m n : ℕ)
    (b : ∀s : S,card {x : L // P (s+x.1)}*m ≤ card L*n) :
    card {x : S // x∉L ∧ P x}*m ≤ card {x : S // x∉L}*n := by
  let X := {s : S // s∉L}
  let G := {s : S // s∉L ∧ P s}
  let W := (s : X) × {x : L // P (s.1+x.1)}
  let := ᾬ X
  let := ᾬ L
  let e : W ≃ G×L := {
    toFun z := (⟨z.1.1+z.2.1.1,λ h=>z.1.2 ((L.add_mem_iff_left z.2.1.2).mp h),z.2.2⟩,z.2.1)
    invFun z := ⟨⟨z.1.1-z.2.1,λ h=>z.1.2.1 (by simpa [sub_add_cancel] using L.add_mem h z.2.2)⟩,
      ⟨z.2,by simpa [sub_add_cancel] using z.1.2.2⟩⟩
    left_inv := by
      rintro ⟨⟨x,h⟩,⟨l,hl⟩⟩
      apply Sigma.ext (ᾨ (add_sub_cancel_right x l.1))
      apply (Subtype.heq_iff_coe_eq (by intro u; dsimp;rw [add_sub_cancel_right])).2
      rfl
    right_inv := by rintro ⟨⟨x,h⟩,⟨l,hl⟩⟩;simp [sub_add_cancel] }
  have h := sum_le_sum (s:=univ) (λ x (_ : x∈univ) => b (x : X).1)
  rw [←sum_mul] at h
  have c : (∑x:X,card {l : L // P (x.1+l.1)})=card G*card L := by
    rw [←Ά,←ᾴ e]
    rw [Nat.card_sigma]
  rw [c,sum_const,card_univ,←card_eq_fintype_card,smul_eq_mul] at h
  have a : (card G*m)*card L≤(card X*n)*card L := by
    convert h using 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_right a card_pos
lemma ŵ {d } (a : ἂ (Ὕ d)) (l : a≠0) : ᾦ (ὅ a) := by
  obtain ⟨φ,k,m⟩ := Š a l
  let b := ů φ.toMonoidHom a
  have e (j : Fin d) : b.1 (ὠ j)=if j=k then 1 else 0 := by
    change a.1 (φ (ὠ j))=_; rw [m]; simp [ὠ,ᾌ,eq_comm]
  have f := Ú b k e
  intro x y h
  have g := ι (Ἷ φ.toMonoidHom) h
  rw [Ψ,Ψ] at g
  have i := ι (ὃ φ.symm.toMonoidHom) (f g)
  have c (z : ᾕ (Ὕ d)) : ὃ φ.symm.toMonoidHom (ὃ φ.toMonoidHom z)=z := by
    induction z using induction_on with
    | _ u =>
      apply ι (ᾧ (range (ř (Ὕ d))))
      apply ᾨ;apply ᾨ;funext x y
      change u.1.1 (φ (φ.symm x)) (φ (φ.symm y))=_
      rw [φ.apply_symm_apply,φ.apply_symm_apply]
  exact (c x).symm.trans (i.trans (c y))
lemma Ĩ {S T : Type*} [ᾠ S] [ᾡ ᾇ S] [ᾞ S]
    [ᾠ T] [ᾡ ᾇ T] (f : S→ₗ[ᾇ] T) (c : T) :
    card {x : S // c+f x=0}≤card (ker f) := by
  let P := {x : S // c+f x=0}
  by_cases h : Nonempty P
  · let b := Classical.choice h
    let m (x : P) : ker f := ⟨x.1-b.1,by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact add_left_cancel (x.2.trans b.2.symm)⟩
    exact ᾳ m (λ x y h=>ᾨ (sub_left_inj.mp (ι ᾩ h)))
  · have : IsEmpty P := not_nonempty_iff.mp h
    simp
lemma Ć {Y : Type} [ᾟ Y] [ᾞ Y] {d r K : ℕ} (f : Y →* Ὕ d)
    (B : ᾕ (Ὕ d) →ₗ[ᾇ] (ᾓ (Ὕ d) ⧸ Τ (Ὕ d)))
    (C : ᾕ Y →ₗ[ᾇ] (ᾓ Y ⧸ Τ Y))
    (a : ∀ v, C (ὃ f v) = Ἷ f (B v))
    (l : r ≤ finrank ᾇ (range B))
    (h : finrank ᾇ (ker (Ἷ f)) ≤ K) (z : ᾕ Y) :
    card {x : range (ὃ f) // C (z + x.1) = 0} * 2 ^ r ≤
      card (range (ὃ f)) * 2 ^ K := by
  let L := range (ὃ f)
  let T := C.comp L.subtype
  let W := (Ἷ f).comp (range B).subtype
  let b : ker W →ₗ[ᾇ] ker (Ἷ f) :=
    ((range B).subtype.comp (ker W).subtype).codRestrict _ (λ x => x.2)
  have g : finrank ᾇ (ker W) ≤ K :=
    (LinearMap.finrank_le_finrank_of_injective (f := b) (λ _ _ he => ᾨ (ᾨ (ι (λ t : ker (Ἷ f) => t.1) he)))).trans h
  have c : range W ≤ range T := by
    rintro _ ⟨⟨_, v, rfl⟩, rfl⟩; exact ⟨(ὃ f).rangeRestrict v, a v⟩
  have i := Ῠ W
  have j := Ῠ T
  have k := finrank_mono c
  have e : finrank ᾇ (ker T) + r ≤ finrank ᾇ L + K := by omega
  simp only [map_add]
  apply (ᾮ _ (Ĩ T (C z))).trans
  rw [natCard_eq_pow_finrank (K := ᾇ) (V := ker T),
    natCard_eq_pow_finrank (K := ᾇ) (V := L), ᾶ, ← Ή, ← Ή]
  exact ᾱ (by decide) e
section
variable {I J : Type} {p : ℕ}
lemma Ô {G : Type} [ᾟ G] (u : G) (a : u ∈ center G) :
    (zpowers u).Normal where
  conj_mem n hn g := by
    rwa [(ΐ ((zpowers_le.mpr a) hn) g),mul_inv_cancel_right]
lemma ć {G : Type} [ᾟ G] {u : G}
    [_n : (zpowers u).Normal] {p k } (a : 0 < p)
    (b : orderOf u = p) (h : card G = p^(k+1)) :
    card (G ⧸ zpowers u) = p^k := by
  apply Nat.mul_left_cancel a
  calc
    p * card (G ⧸ zpowers u) = card (zpowers u) * (zpowers u).index := by
      rw [card_zpowers, b, Subgroup.index_eq_card]
    _ = card G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, pow_succ, mul_comm]
end
section
variable {p m : ℕ} {G Q : Type} [ᾟ G] [ᾟ Q] [ᾞ G] [ᾞ Q]
lemma Þ (f : p.Prime) (d : IsPGroup p G)
    (N : ᾛ G) [N.Normal] (l : p ∣ card N) :
    ∃ u : G, u ∈ N ∧ u ∈ center G ∧ orderOf u = p := by
  let _ : Fact p.Prime := ⟨f⟩
  have hp' := d.of_equiv ConjAct.toConjAct
  have a : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N := λ _ => smul_one _
  obtain ⟨b,n,c⟩ := hp'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N l a
  let C := N ⊓ center G
  have i : (b : G) ∈ center G := by
    apply ῖ
    intro g
    have h := ι ((↑) : N → G) (n (ConjAct.toConjAct g))
    change g * (b:G) * g⁻¹ = b at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have j := (Subgroup.nontrivial_iff_exists_ne_one C).mpr
    ⟨b,⟨b.2,i⟩,λ e => c (ᾨ e.symm)⟩
  obtain ⟨k,o,q⟩ := (d.to_subgroup C).nontrivial_iff_card.mp j
  obtain ⟨u,r⟩ := exists_prime_orderOf_dvd_card' (G := C) p (q ▸ dvd_pow_self _ (Nat.ne_of_gt o))
  exact ⟨u,u.2.1,u.2.2,(Subgroup.orderOf_coe u).trans r⟩
omit [ᾞ G] [ᾞ Q] in
lemma ň (a : p.Prime) {e } (b : card G = p^(m+e))
    (c : card Q = p^m) (f : G →* Q) (d : ᾥ f) :
    card f.ker = p^e := by
  apply Nat.mul_left_cancel (n := p^m) (pow_pos a.pos _)
  calc
    p^m * card f.ker = f.ker.index * card f.ker := by
      rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f d]
      simp [c]
    _ = card G := f.ker.index_mul_card
    _ = p^m * p^e := b.trans (Ή _ _ _)
end
lemma Ţ {U V W : Type*} [ᾠ U] [ᾠ V] [ᾠ W]
    [ᾡ ᾇ U] [ᾡ ᾇ V] [ᾡ ᾇ W] [ᾞ U] [ᾞ V]
    (f : U →ₗ[ᾇ] V) (g : V →ₗ[ᾇ] W) :
    finrank ᾇ (ker (g.comp f)) ≤
      finrank ᾇ (ker g)+finrank ᾇ (ker f) := by
  let h : (ker (g.comp f)) →ₗ[ᾇ] (ker g) :=
    (f.comp (ker (g.comp f)).subtype).codRestrict _ (λ u=>u.2)
  let k : (ker h) →ₗ[ᾇ] (ker f) := ᾏ (λ x=>⟨x.1.1,ι ᾩ x.2⟩) λ _ _=>rfl
  have a := Ῠ h
  have b := finrank_le (range h)
  have c := LinearMap.finrank_le_finrank_of_injective (f := k)
    (λ _ _ h=>ᾨ (ᾨ (ι (λ z : ker f=>z.1) h)))
  omega
lemma ŉ {Q Y : Type} [ᾟ Q] [ᾞ Q] [ᾟ Y] [ᾞ Y] {m }
    (v : card Q=2^m) (j : ℕ) (n : card Y=2^(m+j))
    (f : Y→*Q) (s : ᾥ f) (hΦ : f.ker ≤ frattini Y) :
    finrank ᾇ (ker (Ἷ f)) + ᾖ Y ≤ j*ᾗ Q+ᾖ Q ∧ ᾗ Y=ᾗ Q := by
  induction j generalizing Y with
  | zero =>
    let i := MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨s,n.trans v.symm⟩)
    have l : ker (Ἷ i.toMonoidHom)=⊥ := ῧ.mpr (Ķ i)
    change finrank ᾇ (ker (Ἷ i.toMonoidHom))+_≤_ ∧ _
    have A : finrank ᾇ (ker (Ἷ i.toMonoidHom))=0 := by rw [l];exact finrank_bot ..
    exact ⟨by rw [A,zero_add,zero_mul,zero_add];exact (ὂ i).le,ὁ i⟩
  | succ j ih =>
    have b := ň prime_two n v f s
    obtain ⟨u,E,y,z⟩ := Þ prime_two (IsPGroup.of_card n) f.ker
      (b ▸ dvd_pow_self 2 (Nat.succ_ne_zero j))
    let N := zpowers u
    let _ : N.Normal := Ô u y
    let q := mk' N
    have o := ῗ N
    have t : N ≤ f.ker := zpowers_le.mpr E
    let F := QuotientGroup.lift N f t
    have B : Function.Surjective F := λ x=>by obtain ⟨a,rfl⟩ := s x;exact ⟨q a,rfl⟩
    have p : F.ker ≤ frattini (Y ⧸ N) := by
      intro w D
      obtain ⟨a,rfl⟩ := o w
      exact ῡ o (hΦ (D))
    obtain ⟨g,rank⟩ := ih (ć (by decide) z (k:=m+j) n) F B p
    have r : q.ker=N := Ῐ _
    have C : card q.ker=2 := by rw [r];exact (card_zpowers u).trans z
    have c : q.ker ≤ center Y := r.le.trans (zpowers_le.mpr y)
    obtain ⟨one,h⟩ := ķ q o c C (r.le.trans (t.trans hΦ))
    have d : F.comp q=f := rfl
    let _ : ᾞ (ᾓ Q ⧸ Τ Q) := ᾫ _ (ΰ (Τ Q))
    let _ : ᾞ (ᾓ (Y ⧸ N) ⧸ Τ (Y ⧸ N)) := ᾫ _ (ΰ (Τ (Y ⧸ N)))
    have e := Ţ (Ἷ F) (Ἷ q)
    rw [←Ů,d] at e
    change finrank ᾇ (ker (Ἷ F))+ᾖ (Y ⧸ N) ≤ j*ᾗ Q+ᾖ Q at g
    change ᾗ (Y ⧸ N)=ᾗ Q at rank
    rw [rank] at one
    rw [Nat.succ_mul]
    exact ⟨by omega,h.trans rank⟩
lemma Κ (d : ℕ) : card (Ὕ d)=2^d := by
  change card (Fin d→ᾇ)=_
  rw [Nat.card_fun,ᾶ,ᾷ]
lemma ĩ (d : ℕ) : ᾗ (Ὕ d)=d := by
  change finrank ᾇ (ἂ (Ὕ d))=_
  rw [(Ų d).finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
section
variable {G : Type*} [ᾟ G]
def ὡ (v : ᾕ G) : ἂ G →ₗ[ᾇ] (ᾓ G ⧸ Τ G) :=
  ᾏ (λ a => ὅ a v) λ a b => by
    induction v using induction_on with
    | _ u =>
      change (Τ G).mkQ _ = (Τ G).mkQ _+(Τ G).mkQ _
      rw [←map_add];congr 1;funext x y z
      change (a.1 x+b.1 x)*u.1.1 y z=a.1 x*u.1.1 y z+b.1 x*u.1.1 y z
      rw [add_mul]
def ὢ (v : ᾕ G) := finrank ᾇ (ker (ὡ v))
lemma Ĕ (c : ὔ G) : ὢ (Ἆ c)=finrank ᾇ (Ὠ c) := by
  have a : ὡ (Ἆ c)=Ŝ c := ext (Ý c)
  rw [ὢ,a]
end
def ὣ {Y : Type*} [ᾟ Y] (v : ᾕ Y) := ∃a : ἂ Y,(ὸ Y-ὅ a) v=0
def Ç {Y : Type*} [ᾟ Y] (v : ᾕ Y) := 0 < ὢ v ∨ ὣ v
lemma γ {Y : Type*} [ᾟ Y] (c : ὔ Y) :
    ὣ (Ἆ c) ↔ ὗ c=1 := by
  rw [ĸ]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    exact (sub_eq_zero.mp (by
      rw [←Ĺ,←Ý];exact b)).symm
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    dsimp
    rw [sub_eq_zero,Ĺ]
    exact b.symm.trans (Ý c a).symm
lemma Ŋ {Y : Type*} [ᾟ Y] (c : ὔ Y) :
    Ç (Ἆ c) ↔ 0 < finrank ᾇ (Ὠ c) ∨ ὗ c=1 := by
  rw [Ç,Ĕ,γ]
lemma δ {A X : Type*} [ᾞ A] [ᾞ X] (P : A→X→Prop) {q N : ℕ}
    (h : ∀a,card {x : X // P a x}*q ≤ N) :
    card {x : X // ∃a,P a x}*q ≤ card A*N := by
  let := ᾬ A
  let S := {x : X // ∃a,P a x}
  let T := (a : A) × {x : X // P a x}
  let b (x : S) : T := ⟨x.2.choose,⟨x.1,x.2.choose_spec⟩⟩
  have d : Function.Injective b := λ _ _ he=>ᾨ (ι (λ t : T=>t.2.1) he)
  have c := ᾮ q (ᾳ b d)
  change card S*q ≤ card T*q at c
  apply c.trans
  rw [Nat.card_sigma,sum_mul]
  simpa [←card_eq_fintype_card] using sum_le_sum (s:=univ) (λ (a : A) _=>h a)
lemma ἒ {X : Type*} [ᾞ X] (P Q : X → Prop) :
    card {x : X // P x ∨ Q x} ≤ card {x : X // P x} + card {x : X // Q x} := by
  have h := Set.ncard_union_le {x : X | P x} {x : X | Q x}
  rwa [← ᾼ, ← ᾼ, ← ᾼ] at h
lemma Ī {Y : Type} [ᾟ Y] [ᾞ Y] {d n }
    (B : card Y = 2 ^ (d + n)) (f : Y →* Ὕ d) (r : ᾥ f)
    (hΦ : f.ker ≤ frattini Y) (z : ᾕ Y) :
    card {x : range (ὃ f) // Ç (z + x.1)} * 2 ^ (d * (d - 1) / 2) ≤
      card (range (ὃ f)) * 2 ^ (d + 1 + (d * n + (d * (d - 1) / 2 + d) - ᾖ Y)) := by
  obtain ⟨g, rank⟩ := ŉ (Κ d) n B f r hΦ
  rw [ĩ, ű, Ᾰ n d] at g
  let L := range (ὃ f)
  let K := d * n + (d * (d - 1) / 2 + d) - ᾖ Y
  let D := d * (d - 1) / 2
  have o : finrank ᾇ (ker (Ἷ f)) ≤ K := by omega
  have inj : ᾦ (ů f) := λ a b A => ᾨ (funext λ x => by
    obtain ⟨y, rfl⟩ := r x; exact ι (λ c : ἂ Y => c.1 y) A)
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank.symm).1 inj
  have e : card (ἂ Y) = 2 ^ d := by
    rw [natCard_eq_pow_finrank (K := ᾇ), ᾶ, ← ĩ d, ← rank]
  have p := δ (λ (a : ἂ Y) (x : L) => (ὸ Y - ὅ a) (z + x.1) = 0)
    (q := 2 ^ D) (N := card L * 2 ^ K) (λ a => by
      obtain ⟨b, rfl⟩ := i a
      exact Ć f (ὸ (Ὕ d) - ὅ b) (ὸ Y - ὅ (ů f b))
        (λ v => by change ὸ Y _ - ὅ _ _ = Ἷ f (ὸ _ v - ὅ b v); rw [map_sub, Η, Ψ])
        (Ŵ b) o z)
  rw [e] at p
  have s : card {x : L // 0 < ὢ (z + x.1)} * 2 ^ D ≤ 2 ^ d * (card L * 2 ^ K) := by
    have j : card {x : L // 0 < ὢ (z + x.1)} ≤
        card {x : L // ∃ a : {a : ἂ Y // a ≠ 0}, ὅ a.1 (z + x.1) = 0} := by
      refine ᾳ (λ x => ⟨x.1, ?_⟩) (λ _ _ h => ᾨ (Subtype.mk.inj h))
      obtain ⟨⟨a, m⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero (R := ᾇ) |>.mp x.2
      exact ⟨⟨a, λ l => hne (ᾨ l)⟩, m⟩
    have t := δ (λ (a : {a : ἂ Y // a ≠ 0}) (x : L) => ὅ a.1 (z + x.1) = 0)
      (q := 2 ^ D) (N := card L * 2 ^ K) (λ ⟨a, m⟩ => by
        obtain ⟨b, rfl⟩ := i a
        have u : b ≠ 0 := λ l => m (by rw [l, map_zero])
        exact Ć f (ὅ b) (ὅ (ů f b))
          (λ v => (Ψ f b v).symm)
          (by rw [Ῡ (ŵ b u)]; change D ≤ ᾖ (Ὕ d); rw [ű]; omega)
          o z)
    have k : card {a : ἂ Y // a ≠ 0} ≤ 2 ^ d :=
      e ▸ ᾳ ᾩ val_injective
    exact ((ᾮ _ j).trans t).trans (ᾮ _ k)
  have w := (ᾮ (2 ^ D) (ἒ (λ x : L => 0 < ὢ (z + x.1)) (λ x : L => ὣ (z + x.1)))).trans
    ((Nat.add_mul ..).le.trans (Nat.add_le_add s p))
  exact w.trans (le_of_eq (by rw [Ή, pow_succ]; ring))
lemma ý {Y : Type} [ᾟ Y] [ᾞ Y] {d n }
    (a : card Y = 2 ^ (d + n)) (f : Y →* Ὕ d) (b : ᾥ f)
    (hΦ : f.ker ≤ frattini Y) :
    card {x : ᾕ Y // x ∉ range (ὃ f) ∧ Ç x} * 2 ^ (d * (d - 1) / 2) ≤
      card {x : ᾕ Y // x ∉ range (ὃ f)} * 2 ^ (d + 1 + (d * n + (d * (d - 1) / 2 + d) - ᾖ Y)) :=
  Ò _ Ç _ _ (Ī a f b hΦ)
section
variable {G : Type*} [ᾟ G]
abbrev Ὥ (G : Type*) [ᾟ G] := (⊤ : ᾛ G).lowerCentralSeries 1
def Ŷ (x y : G) : Ὥ G :=
  ⟨⁅x,y⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
end
section
abbrev ᾘ := ᾢ ᾇ
variable {E Q : Type*} [ᾟ E] [ᾟ Q]
end
lemma ī {G : Type*} [ᾟ G] (K : ᾛ G) [hn : K.Normal]
    (m : card K = 2) : K ≤ center G := by
  intro x d
  apply ῖ
  intro y
  by_cases h : x=1
  · simp [h]
  let a : K := ⟨x,d⟩
  let b : K := ⟨y*x*y⁻¹,hn.conj_mem _ d y⟩
  have f : a ≠ 1 := λ e => h (ι ᾩ e)
  have g : b ≠ 1 := by
    intro l
    have i : y*x*y⁻¹=1 := ι ᾩ l
    have he' : (y*x*y⁻¹)*y = y := by rw [i, one_mul]
    exact h (by simpa using he')
  have c := (Nat.card_eq_two_iff' (1 : K)).mp m
  have j : b=a := c.unique g f
  have k : y*x*y⁻¹=x := ι ᾩ j
  simpa using ι (· * y) k
lemma ţ {G H : Type*} [ᾟ G] [ᾟ H] (f : G →* H) (a : ᾥ f) :
    (Ἂ G).map f = Ἂ H := by
  rw [Ἂ,Ἂ,map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨f g,(f.map_mul ..).symm⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := a g
    exact ⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
section
def ζ (G : Type*) [ᾟ G] : Subgroup G :=
  closure (Set.range (λ x : Ἂ G => x.1*x.1) ∪
    Set.range (λ z : Ἂ G × G => ⁅z.1.1,z.2⁆))
lemma ŋ {G H : Type*} [ᾟ G] [ᾟ H] (q : G →* H) (a : ᾥ q) :
    (ζ G).map q ≤ ζ H := by
  rw [ζ,map_closure,ῑ]
  have h (u : Ἂ G) : q u.1 ∈ Ἂ H :=
    (ţ q a).le (⟨_,u.2,rfl⟩)
  rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
  · rw [Έ]
    exact ῐ (.inl ⟨⟨q u.1,h u⟩,rfl⟩)
  · rw [ῠ]
    exact ῐ (.inr ⟨(⟨q u.1,h u⟩,q x),rfl⟩)
instance {G : Type*} [ᾟ G] : (ζ G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr λ e => ŋ e.toMonoidHom e.surjective
lemma ĕ {G : Type*} [ᾟ G] [ᾞ G] {m } (a : card G=2^m)
    (b : frattini G ≤ center G) (c : ∀u:frattini G,u*u=1) : ζ G=⊥ := by
  apply eq_bot_iff.mpr
  rw [ζ,ῑ]
  have hΦ := æ a
  rintro _ (⟨v,rfl⟩|⟨⟨v,x⟩,rfl⟩)
  · let w : frattini G := ⟨v.1,hΦ.ge v.2⟩
    exact mem_bot.mpr (ι ᾩ (c w))
  · exact mem_bot.mpr (Ὶ.mpr
      (ΐ (b (hΦ.ge v.2)) x).symm)
variable {G Q : Type} [ᾟ G] [ᾟ Q] [ᾞ G] [ᾞ Q] {m : ℕ}
omit [ᾞ Q] in
lemma Ō (e : card Q=2^m) (j : ℕ) (c : card G=2^(m+(j+1)))
    (f : G →* Q) (d : ᾥ f) :
    ∃ (Y : ᾚ) (q : G →* Y) (k : Y →* Q), ᾥ q ∧
      ᾥ k ∧ k.comp q=f ∧ card Y=2^(m+1) := by
  induction j generalizing G with
  | zero => exact ⟨ῃ G,MonoidHom.id G,f,Function.surjective_id,d,rfl,c⟩
  | succ j ih =>
    have a := ň prime_two c e f d
    obtain ⟨u,g,h,i⟩ := Þ prime_two (IsPGroup.of_card c) f.ker
      (a ▸ dvd_pow_self 2 (Nat.succ_ne_zero _))
    let N := zpowers u
    let _ : N.Normal := Ô u h
    let π := mk' N
    let F := QuotientGroup.lift N f (zpowers_le.mpr g)
    have b : Function.Surjective F := λ y => by
      obtain ⟨x,rfl⟩ := d y
      exact ⟨π x,rfl⟩
    obtain ⟨Y,q,k,l,n,o,p⟩ := ih (ć (by decide) i (k := m+(j+1)) c) F b
    exact ⟨Y,q.comp π,k,l.comp (ῗ N),n,
      by rw [←MonoidHom.comp_assoc,o];rfl,p⟩
omit [ᾞ G] [ᾞ Q] in
lemma Λ {Y : Type*} [ᾟ Y] (q : G →* Y) (b : ᾥ q)
    (k : Y →* Q) (f : G →* Q) (c : k.comp q=f) : k.ker ≤ f.ker.map q := by
  intro y a
  obtain ⟨x,rfl⟩ := b y
  exact ⟨x,c ▸ a,rfl⟩
end
section
variable {F Q : Type} [ᾟ F] [ᾟ Q]
def Ĭ (π : F →* Q) (g : F) (r : π.ker) : π.ker :=
  ⟨g*r.1*g⁻¹,(inferInstance : π.ker.Normal).conj_mem _ r.2 _⟩
def ŷ (π : F →* Q) : ᾛ (π.ker →* ᾘ) where
  carrier := {chi | ∀g r,chi (Ĭ π g r)=chi r}
  one_mem' := λ _ _ => rfl
  mul_mem' := by intro a b c d g r; change a _ * b _ = a r * b r; rw [c g r,d g r]
  inv_mem' := by intro a c g r; change (a _)⁻¹ = (a r)⁻¹; rw [c g r]
instance {π : F →* Q} [Group.FG F] [ᾞ Q] : ᾞ (ŷ π) := by
  have c : Group.FG π.ker := inferInstance
  obtain ⟨ι,_,f,c⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp c
  let C (a : ŷ π) (i : ι) : ᾘ := a.1 (f (FreeGroup.of i))
  apply Finite.of_injective C
  intro a b d
  apply ᾨ
  have h : a.1.comp f=b.1.comp f := FreeGroup.ext_hom _ _ (λ i => ῂ d i)
  apply MonoidHom.ext
  intro r
  obtain ⟨v,rfl⟩ := c r
  exact DFunLike.congr_fun h v
instance (π : F →* Q) : ᾡ (ZMod 2) (ᾣ (ŷ π)) :=
  AddCommGroup.zmodModule (λ x => by
    rw [two_nsmul]
    apply ᾨ
    apply MonoidHom.ext
    intro r
    change x.toMul.1 r * x.toMul.1 r=1
    exact (show ∀v : ᾘ,v*v=1 by decide) _)
end
section
variable {d : ℕ} {Q : Type} [ᾟ Q]
lemma Ė (U : Type*) [ᾟ U] : Ὥ U ≤ Ἂ U := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have a (z : U) : z*z∈Ἂ U := ῐ ⟨z,rfl⟩
  have b : ⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹) := by rw [Ί];group
  rw [b]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (a x) (a (x⁻¹*y))) (a y⁻¹)
lemma ė (U : Type*) [ᾟ U] :
    let Y := U ⧸ ζ U
    Ἂ Y ≤ center Y ∧ ∀v:Ἂ Y,v*v=1 := by
  dsimp
  let π := mk' (ζ U)
  have hπ := ῗ (ζ U)
  have a (v : Ἂ (U ⧸ ζ U)) : ∃u:Ἂ U, π u.1=v.1 := by
    have h := (ţ π hπ).ge v.2
    obtain ⟨y,e,f⟩ := h
    exact ⟨⟨y,e⟩,f⟩
  constructor
  · intro v c
    obtain ⟨u,b⟩ := a ⟨v,c⟩
    apply ῖ
    intro y
    obtain ⟨w,rfl⟩ := hπ y
    change π w * v = v * π w
    rw [←show π u.1=v from b]
    apply Eq.symm
    apply Ὶ.mp
    rw [←ῠ]
    exact (Ῑ _).mpr (ῐ (.inr ⟨(u,w),rfl⟩))
  · intro v
    obtain ⟨u,b⟩ := a v
    apply ᾨ
    change v.1*v.1=1
    rw [←b,←Έ]
    exact (Ῑ _).mpr (ῐ (.inl ⟨u,rfl⟩))
end
section
variable {d m : ℕ} {Q : Type} [ᾟ Q] [ᾞ Q]
lemma Ę {G H : Type*} [ᾟ G] [ᾟ H] (f : G →* H) (b : ᾥ f) :
    (ζ G).map f=ζ H := by
  apply Ὲ (ŋ f b)
  have a (w : Ἂ H) : ∃u:Ἂ G,f u.1=w.1 := by
    obtain ⟨x,g,e⟩ := (ţ f b).ge w.2
    exact ⟨⟨x,g⟩,e⟩
  apply (ῑ _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · obtain ⟨w,c⟩ := a u
    exact ⟨w.1*w.1,ῐ (.inl ⟨w,rfl⟩),by rw [Έ,c]⟩
  · obtain ⟨v,rfl⟩ := b x
    obtain ⟨w,c⟩ := a u
    exact ⟨⁅w.1,v⁆,ῐ (.inr ⟨(w,v),rfl⟩),by rw [ῠ,c]⟩
lemma ç (Y : Type*) [ᾟ Y] : ζ Y ≤ Ἂ Y := by
  apply (ῑ _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · exact (Ἂ Y).mul_mem u.2 u.2
  · exact Ė Y (Ŷ u.1 x).2
end
lemma ļ {E G : Type*} [ᾟ E] [ᾟ G] (F : E →* G) (Í : ᾥ F)
    (a : F.ker ≤ center E) (b : card F.ker=2) :
    ∃ x : ᾕ G, ∃ e : E ≃* (Ε x).ί, ∀ g, (Ε x).ἥ (e g)=F g := by
  obtain ⟨c,i,d⟩ := ĥ F Í a b
  obtain ⟨x,j,f⟩ := Ē c
  exact ⟨x,i.trans j,λ g => (f (i g)).trans (d g)⟩
def Ὦ {X : Type*} (a : ℕ → X → ᾝ X) : ℕ → ℕ → X → ℕ
  | 0, _, _ => 1
  | k+1, i, x => ∑ y ∈ a i x, Ὦ a k (i+1) y
section
structure Ὧ (Q : Type) [ᾟ Q] (m : ℕ) where
  Î : ᾚ
  Ã : Î →* Q
  Í : ᾥ Ã
  Ë : Ã.ker ≤ ζ Î
  È : ℕ
  Ì : card Î=2^(m+È)
  É : ℕ
  Ç : Bool
variable {Q : Type} [ᾟ Q] {m : ℕ}
def ὤ [ᾞ Q] (b : card Q=2^m) : Ὧ Q m :=
  ⟨ῃ Q,MonoidHom.id Q,Function.surjective_id,by
    intro g a; exact (show g=1 from a) ▸ (ζ Q).one_mem,0,b,0,false⟩
lemma Ἤ {A B : Type} [ᾟ A] [ᾟ B] (g : A→*B) (c : ᾥ g)
    (d : g.ker ≤ ζ A) (k : B→*Q) (a : k.ker ≤ ζ B) :
    (k.comp g).ker ≤ ζ A := by
  have b := Subgroup.comap_map_eq_self d
  rw [Ę g c] at b
  exact (Subgroup.comap_mono (f:=g) a).trans b.le
abbrev ὥ (x : Ὧ Q m) :=
  {z : ᾕ x.Î // (Ε z).ἥ.ker ≤ ζ (Ε z).ί}
def ᾄ (x : Ὧ Q m) (a : ὥ x) : Ὧ Q m := by
  let c := Ε a.1
  refine ⟨ῃ c.ί,x.Ã.comp c.ἥ,x.Í.comp c.ŕ,
    Ἤ c.ἥ c.ŕ a.2 x.Ã x.Ë,x.È+1,?_,
    ὢ a.1,decide (Ç a.1)⟩
  rw [show card (ῃ c.ί)=card c.ί from rfl,c.ἃ,x.Ì,
    ←Nat.add_assoc,pow_succ,Ᾰ]
def Ὃ (i : ℕ) (x : Ὧ Q m) : ᾝ (Ὧ Q m) := by
  letI := ᾬ (ὥ x)
  exact if i=x.È then univ.image (ᾄ x) else ∅
lemma Μ {i } {x y : Ὧ Q m} : y∈Ὃ i x ↔ i=x.È ∧ ∃a,y=ᾄ x a := by
  let := ᾬ (ὥ x)
  by_cases h : i=x.È
  · simp [Ὃ,h,eq_comm]
  · simp [Ὃ,h]
def Ἥ {X T : Type*} [DecidableEq T] (a : X→T) (b : ℕ→X→ᾝ X) :
    ℕ→ℕ→X→ᾝ T
  | 0,_,x => {a x}
  | k+1,i,x => (b i x).biUnion (λ y=>Ἥ a b k (i+1) y)
lemma Ť {X T : Type*} [DecidableEq T] (a : X→T) (b : ℕ→X→ᾝ X)
    (t i : ℕ) (x : X) : (Ἥ a b t i x).card ≤ Ὦ b t i x := by
  induction t generalizing i x with
  | zero => simp [Ἥ,Ὦ]
  | succ t ih =>
    exact Finset.card_biUnion_le.trans (sum_le_sum (λ y _=>ih (i+1) y))
abbrev Ὄ := Quotient (ᾤ ᾚ)
def ό (x : Ὧ Q m) : Ὄ := ῇ _ x.Î
lemma ὦ [DecidableEq Ὄ] {G : Type} [ᾟ G] [ᾞ G] (t : ℕ) (x : Ὧ Q m)
    (n : card G=2^(m+x.È+t)) (f : G→*x.Î) (s : ᾥ f)
    (u : f.ker ≤ ζ G) :
    ῇ (ᾤ ᾚ) (ῃ G) ∈ Ἥ ό Ὃ t x.È x := by
  induction t generalizing G x with
  | zero =>
    let e := MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2 ⟨s,n.trans x.Ì.symm⟩)
    apply Finset.mem_singleton.mpr
    exact Quotient.sound ⟨InducedCategory.isoMk (F:=FiniteGrp.toGrp) e.toGrpIso⟩
  | succ j ih =>
    obtain ⟨Y,q,k,o,i,v,C⟩ := Ō x.Ì j n f s
    have r : card k.ker=2 := by simpa using ň prime_two C x.Ì k i
    have h : k.ker ≤ ζ Y :=
      (Λ q o k f v).trans ((map_mono (f:=q) u).trans (ŋ q o))
    obtain ⟨z,e,p⟩ := ļ k i (ī _ r) r
    let c := Ε z
    have Ë : c.ἥ.ker ≤ ζ c.ί := by
      intro a B
      obtain ⟨b,rfl⟩ := e.surjective a
      have l : k b=1 := (p b).symm.trans B
      exact ŋ e.toMonoidHom e.surjective ⟨b,h l,rfl⟩
    let a : ὥ x := ⟨z,Ë⟩
    let y := ᾄ x a
    let g := e.toMonoidHom.comp q
    have w : g.ker ≤ ζ G := by
      intro b l;apply u
      change f b=1
      rw [←v,MonoidHom.comp_apply]
      have A : q b=1 := e.injective ((l).trans e.map_one.symm)
      rw [A,map_one]
    have d : card G=2^(m+y.È+j) := by
      change card G=2^(m+(x.È+1)+j)
      convert n using 2; omega
    exact Finset.mem_biUnion.mpr ⟨y,Μ.mpr ⟨rfl,⟨a,rfl⟩⟩,(ih y d g (e.surjective.comp o) w)⟩
def η (Q : Type) [ᾟ Q] (m t : ℕ) : Set Ὄ :=
  {v | ∃G : ᾚ, card G=2^(m+t) ∧
    (∃ f : G→*Q,ᾥ f ∧ f.ker ≤ ζ G) ∧ ῇ _ G=v}
lemma ō [ᾞ Q] (b : card Q=2^m) (t : ℕ) :
    (η Q m t).ncard ≤ Ὦ Ὃ t 0 (ὤ b) := by
  let v := ὤ b
  have a : η Q m t ⊆ ↑(Ἥ ό Ὃ t 0 v) := by
    rintro _ ⟨G,hG,⟨f,hf,hk⟩,rfl⟩
    exact ὦ t v hG f hf hk
  exact ((Set.ncard_le_ncard a (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)).trans
    (Ť ό Ὃ t 0 v)
end
section
variable {Y V : Type} [ᾟ Y] [ᾟ V] (p : Y →* V) (hk : p.ker = Ἂ Y)
include hk in
lemma Ð (a : ŷ p) :
    ζ Y ≤ a.1.ker.map p.ker.subtype := by
  apply (ῑ _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · let w : p.ker := ⟨u.1,by rw [hk];exact u.2⟩
    refine ⟨w*w,?_,rfl⟩
    change a.1 (w*w)=1
    rw [Έ]
    exact (show ∀ t : ᾘ,t*t=1 by decide) _
  · let w : p.ker := ⟨u.1,by rw [hk];exact u.2⟩
    refine ⟨w*Ĭ p x w⁻¹,?_,?_⟩
    · change a.1 (_*_)=1
      rw [Έ,a.2,map_inv,mul_inv_cancel]
    · change u.1*(x*u.1⁻¹*x⁻¹)=⁅u.1,x⁆
      rw [Ί];group
def ï :
    (Ἂ (Y ⧸ ζ Y) →* ᾘ) ≃ ŷ p := by
  let q := mk' (ζ Y)
  let W := Ἂ (Y ⧸ ζ Y)
  have i : (Ἂ Y).map q=W := ţ q (ῗ (ζ Y))
  let f := (q.comp p.ker.subtype).codRestrict W (λ w => i ▸ (show q w.1 ∈ (Ἂ Y).map q from ⟨w.1,hk ▸ w.2,rfl⟩))
  have j : Function.Surjective f := by
    intro z
    obtain ⟨w,d,h⟩ := i.ge z.2
    exact ⟨⟨w,hk ▸ d⟩,ᾨ h⟩
  let g (c : W →* ᾘ) : ŷ p := ⟨c.comp f,λ x w => by
    apply ι c
    apply ᾨ
    change q (x*w.1*x⁻¹)=q w.1
    have b : q x*q w.1=q w.1*q x := ΐ ((ė Y).1 (f w).2) (q x)
    rw [Έ,Έ,map_inv,b,mul_inv_cancel_right]⟩
  apply Equiv.ofBijective g
  constructor
  · intro u v b
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := j x
    exact ι (λ a : ŷ p => a.1 y) b
  · intro a
    have k : f.ker ≤ a.1.ker := by
      intro w d
      have h : q w.1=1 := ι ᾩ (d)
      obtain ⟨v,l,e⟩ := Ð p hk a ((Ῑ _).mp h)
      exact (ᾨ e) ▸ l
    exact ⟨f.liftOfSurjective j ⟨a.1,k⟩,ᾨ (f.liftOfRightInverse_comp _ _ _)⟩
lemma Õ {A : Type} [ᾟ A] [ᾞ A] {s }
    (b : ∀x:A,x*x=1) (c : card A=2^s) :
    card (A →* ᾘ)=2^s := by
  obtain ⟨e⟩ := Ü b c
  let h : (Ὕ s →* ᾘ) ≃ ἂ (Ὕ s) := {
    toFun f := ⟨λ x=>(f x).toAdd,λ x y=>f.map_mul x y⟩
    invFun a := { toFun := λ x=>ῆ (a.1 x)
                  map_one' := by change a.1 1=0;simpa using a.2 1 1
                  map_mul' := a.2 }
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [ᾴ ((e.monoidHomCongrLeftEquiv.trans h).trans (Ų s).toEquiv)]
  let _ : ᾞ (Dual ᾇ (V s)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ := ᾬ (Dual ᾇ (V s))
  rw [card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ᾇ),Subspace.dual_finrank_eq,Module.finrank_fin_fun,ZMod.card]
include hk in
lemma ð {s } [ᾞ Y] [ᾞ V]
    (a : card (Ἂ (Y ⧸ ζ Y))=2^s) :
    finrank ᾇ (ᾣ (ŷ p))=s := by
  let _ := ᾬ (ᾣ (ŷ p))
  have h : card (ᾣ (ŷ p))=2^s :=
    (ᾴ (ï p hk).symm).trans
      (Õ (ė Y).2 a)
  rw [card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ᾇ),ZMod.card] at h
  exact Ὰ (by decide) h
end
section
variable {Y V : Type} [ᾟ Y] [ᾟ V] (p : Y →* V)
structure κ where
  s : V → Y
  one : s 1=1
  right : ∀x,p (s x)=x
def μ (a : ᾥ p) : κ p := by
  let s (x : V) : Y := if x=1 then 1 else (a x).choose
  refine ⟨s,if_pos rfl,λ x => ?_⟩
  dsimp [s]
  split
  · rename_i hx;rw [hx,map_one]
  · exact (a x).choose_spec
variable {p} (S : κ p)
def Ὅ (y : Y) : p.ker :=
  ⟨y*(S.s (p y))⁻¹,by change p (_*_)=1;rw [Έ,map_inv,S.right,mul_inv_cancel]⟩
def ὰ (x y : V) : p.ker :=
  ⟨S.s x*S.s y*(S.s (x*y))⁻¹,by change p (_*_)=1;rw [Έ,Έ,map_inv,S.right,S.right,S.right,mul_inv_cancel]⟩
variable (a : ᾣ (ŷ p))
def Ÿ (y : Y) : ᾇ := (a.toMul.1 (Ὅ S y)).toAdd
def ξ (x y : V) : ᾇ := (a.toMul.1 (ὰ S x y)).toAdd
lemma ę : Ÿ S a 1=0 := by
  have h : Ὅ S 1=1 := ᾨ (by simp [Ὅ,S.one])
  simp [Ÿ,h]
lemma ñ (w : p.ker) : Ÿ S a w.1=(a.toMul.1 w).toAdd := by
  have h : Ὅ S w.1=w := ᾨ (by simp [Ὅ,show p w.1=1 from w.2,S.one])
  simp [Ÿ,h]
lemma Ź (x y : Y) :
    Ÿ S a (x*y)=Ÿ S a x+Ÿ S a y+ξ S a (p x) (p y) := by
  have b : Ὅ S (x*y)=Ὅ S x * Ĭ p (S.s (p x)) (Ὅ S y) *
      ὰ S (p x) (p y) := by
    apply ᾨ
    change x*y*(S.s (p (x*y)))⁻¹=(x*(S.s (p x))⁻¹*(S.s (p x)*(y*(S.s (p y))⁻¹)*(S.s (p x))⁻¹))*
      (S.s (p x)*S.s (p y)*(S.s (p x*p y))⁻¹)
    rw [Έ];group
  rw [Ÿ,b,a.toMul.1.map_mul,a.toMul.1.map_mul,a.toMul.2]
  rfl
def Ŏ : ὖ V :=
  ⟨⟨ξ S a,λ x => by
      have e : ὰ S 1 x=1 := ᾨ (by simp [ὰ,S.one])
      simp [ξ,e],
    λ x => by
      have e : ὰ S x 1=1 := ᾨ (by simp [ὰ,S.one])
      simp [ξ,e]⟩,by
    funext x y z
    change ᾔ (ξ S a) x y z=0
    have h := ι (Ÿ S a) (Ὴ (S.s x) (S.s y) (S.s z))
    simp only [Ź,Έ,S.right] at h
    dsimp [ᾔ]
    grind⟩
def ź : ᾣ (ŷ p) →+ ᾕ V where
  toFun a := ῦ (Ŏ S a)
  map_zero' := ι (ᾧ (range (ř V))) (show Ŏ S 0=0 by rfl)
  map_add' a b := ι (ᾧ (range (ř V))) (show Ŏ S (a+b)=Ŏ S a+Ŏ S b by rfl)
lemma ß (a : ᾣ (ŷ p)) : ź S a ∈ ker (ὃ p) := by
  change (ῦ (Ἡ p (Ŏ S a)) : ᾕ Y)=0
  apply (ῤ _).mpr
  refine ⟨⟨Ÿ S a,ę S a⟩,?_⟩
  apply ᾨ;apply ᾨ;funext x y
  change Ÿ S a y+Ÿ S a (x*y)+Ÿ S a x=ξ S a (p x) (p y)
  rw [Ź]
  grind
lemma à
    (b : ∀ χ : Y→*ᾘ,p.ker ≤ χ.ker) : ᾦ (ź S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  obtain ⟨t,d⟩ := (ῤ _).mp (e)
  have ht' (x y : V) : t.1 y+t.1 (x*y)+t.1 x=ξ S a x y :=
    ι (λ z : ὖ V => z.1.1 x y) d
  let χ : Y →* ᾘ := {
    toFun y := ῆ (Ÿ S a y+t.1 (p y))
    map_one' := by change Ÿ S a 1+t.1 (p 1)=0;rw [map_one,ę,zero_add];exact t.2
    map_mul' x y := by
      change Ÿ S a (x*y)+t.1 (p (x*y))=(Ÿ S a x+t.1 (p x))+(Ÿ S a y+t.1 (p y))
      rw [Ź,Έ,←ht']
      grind }
  apply ᾨ;apply MonoidHom.ext;intro w
  have c := b χ w.2
  change Ÿ S a w.1+t.1 (p w.1)=0 at c
  rw [ñ,w.2,t.2,add_zero] at c
  exact c
lemma Ĉ (x : ᾕ V) (e : x ∈ ker (ὃ p)) :
    ∃ a : ᾣ (ŷ p),ź S a=x := by
  obtain ⟨z,rfl⟩ := ΰ (range (ř V)) x
  obtain ⟨t,f⟩ := (ῤ _).mp (e)
  let c := Ὓ z
  have b (u v : Y) : t.1 v+t.1 (u*v)+t.1 u=c.1 (p u) (p v) :=
    ι (λ z : ὖ Y => z.1.1 u v) f
  have left (v : Y) (w : p.ker) : t.1 (w.1*v)=t.1 w.1+t.1 v := by
    have h := b w.1 v
    rw [w.2,c.À] at h
    grind
  have right (v : Y) (w : p.ker) : t.1 (v*w.1)=t.1 v+t.1 w.1 := by
    have h := b v w.1
    rw [w.2,c.Á] at h
    grind
  let χ : p.ker →* ᾘ := {
    toFun w := ῆ (t.1 w.1)
    map_one' := t.2
    map_mul' w v := left v.1 w }
  have d (g : Y) (w : p.ker) : χ (Ĭ p g w)=χ w := by
    have h := left g (Ĭ p g w)
    change t.1 (g*w.1*g⁻¹*g)=t.1 (g*w.1*g⁻¹)+t.1 g at h
    rw [ῢ,right g w] at h
    change t.1 (g*w.1*g⁻¹)=t.1 w.1
    linear_combination -h
  let a := Additive.ofMul (⟨χ,d⟩ : ŷ p)
  refine ⟨a,(ῥ _).mpr ?_⟩
  refine ⟨⟨λ v=>t.1 (S.s v),by change t.1 (S.s 1)=0;rw [S.one];exact t.2⟩,?_⟩
  apply ᾨ;apply ᾨ;funext u v
  have h := b (S.s u) (S.s v)
  rw [S.right,S.right] at h
  have l := left (S.s (u*v)) (ὰ S u v)
  change t.1 (S.s u*S.s v*(S.s (u*v))⁻¹*S.s (u*v))=t.1 (ὰ S u v).1+t.1 (S.s (u*v)) at l
  rw [ῢ] at l
  change t.1 (S.s v)+t.1 (S.s (u*v))+t.1 (S.s u)=t.1 (ὰ S u v).1-c.1 u v
  grind
def þ (c : ᾥ p)
    (b : ∀ χ : Y→*ᾘ,p.ker ≤ χ.ker) :
    ᾣ (ŷ p) ≃ₗ[ᾇ] ker (ὃ p) := by
  let S := μ p c
  let f := ((ź S).toZModLinearMap 2).codRestrict _ (ß S)
  exact LinearEquiv.ofBijective f ⟨λ _ _ e => à S b (ι ᾩ e),
    λ y => by obtain ⟨a,d⟩ := Ĉ S y.1 y.2;exact ⟨a,ᾨ d⟩⟩
end
lemma Ö {Y : Type} [ᾟ Y] (χ : Y→* ᾘ) :
    Ἂ Y≤χ.ker := by
  apply (ῑ _).mpr
  rintro _ ⟨u,rfl⟩
  change χ (u*u)=1
  rw [Έ]
  exact (show ∀v : ᾘ,v*v=1 by decide) _
lemma Ó {Y V : Type} [ᾟ Y] [ᾟ V] [ᾞ Y] [ᾞ V]
    (p : Y→*V) (c : ᾥ p) (b : p.ker=Ἂ Y) {s }
    (d : card (Ἂ (Y ⧸ ζ Y))=2^s) :
    finrank ᾇ (range (ὃ p))+s=ᾖ V := by
  let e := þ c (λ χ => b ▸ Ö χ)
  have h := e.finrank_eq
  rw [ð p b d] at h
  have a := Ῠ (ὃ p)
  rw [←h] at a
  exact a
lemma ĉ {Y : Type} [ᾟ Y] [ᾞ Y] {d s }
    (p : Y→*Ὕ d) (a : ᾥ p) (b : p.ker=Ἂ Y)
    (c : card (Ἂ (Y ⧸ ζ Y))=2^s) :
    finrank ᾇ (range (ὃ p))+s=d*(d+1)/2 := by
  rw [Ó p a b c,ű]
  exact ś d
section
variable {Q : Type} [ᾟ Q] {m d s : ℕ}
lemma Ż (x : Ὧ Q m) (c : ζ Q=⊥) :
    Nonempty ((x.Î ⧸ ζ x.Î) ≃* Q) := by
  have a : ζ x.Î ≤ x.Ã.ker := by
    intro u b
    have h : x.Ã u∈ζ Q := ŋ x.Ã x.Í ⟨u,b,rfl⟩
    rw [c] at h; exact h
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (Ὲ a x.Ë)).trans
    (QuotientGroup.quotientKerEquivOfSurjective x.Ã x.Í)⟩
lemma ἓ (x : Ὧ Q m) (a : ζ Q=⊥) (c : card (Ἂ Q)=2^s) :
    card (Ἂ (x.Î ⧸ ζ x.Î))=2^s := by
  obtain ⟨e⟩ := Ż x a
  have b := ᾴ (e.subgroupMap (Ἂ _)).toEquiv
  change card (Ἂ _) = card ((Ἂ _).map e.toMonoidHom) at b
  rw [ţ e.toMonoidHom e.surjective] at b
  exact b.trans c
def Ἦ (p : Q →* Ὕ d) (x : Ὧ Q m) := p.comp x.Ã
lemma ż (p : Q →* Ὕ d) (b : p.ker=Ἂ Q) (x : Ὧ Q m) :
    (Ἦ p x).ker=Ἂ x.Î := by
  have a := Subgroup.comap_map_eq_self (x.Ë.trans (ç x.Î))
  rwa [ţ x.Ã x.Í,←b] at a
lemma è (p : Q→*Ὕ d) (a : ᾥ p) (b : p.ker=Ἂ Q)
    (c : ζ Q=⊥) (e : card (Ἂ Q)=2^s) (x : Ὧ Q m) :
    finrank ᾇ (range (ὃ (Ἦ p x)))+s=d*(d+1)/2 :=
  ĉ (Ἦ p x) (a.comp x.Í) (ż p b x) (ἓ x c e)
lemma Ž (i : ℕ) (x : Ὧ Q m) (P : ᾕ x.Î→Prop) (c : Ὧ Q m→Prop)
    [DecidablePred c] (h : ∀z : ὥ x,c (ᾄ x z)→P z.1) :
    ((Ὃ i x).filter c).card ≤ card {z : ᾕ x.Î // P z} := by
  let S := (Ὃ i x).filter c
  have b (y : S) : ∃ a : ὥ x, y.1=ᾄ x a :=
    (Μ.mp (mem_filter.mp y.2).1).2
  let a (y : S) := (b y).choose
  have f (y : S) : y.1=ᾄ x (a y) := (b y).choose_spec
  let e (y : S) : {z : ᾕ x.Î // P z} :=
    ⟨(a y).1,h _ ((f y) ▸ (mem_filter.mp y.2).2)⟩
  have g : Function.Injective e := by
    intro y w k
    have j : a y=a w := ᾨ (ι (λ z : {z : ᾕ x.Î // P z}=>z.1) k)
    exact ᾨ ((f y).trans ((ι (ᾄ x) j).trans (f w).symm))
  simpa only [Nat.card_eq_finsetCard,S] using ᾳ e g
lemma ἔ (i : ℕ) (x : Ὧ Q m) : (Ὃ i x).card ≤ 2^(ᾖ x.Î) := by
  simpa [
    natCard_eq_pow_finrank (K:=ᾇ) (V:=ᾕ x.Î),ᾶ,ᾖ] using (Ž i x (λ _=>True) (λ _=>True) (λ _ _=>trivial))
lemma ĭ {G : Type*} [ᾟ G] (z : ᾕ G) : Ἆ (Ε z)=z :=
  (ΰ (range (ř G)) z).choose_spec
def ά (b i : ℕ) (x : Ὧ Q m) := if i=x.È then ᾖ x.Î-b else 0
lemma ο {b i } {x y : Ὧ Q m} (l : y∈Ὃ i x) (o : b < ᾖ x.Î)
    (hν : ∀a : ὥ x, a.1≠0) :
    ά b (i+1) y ≤ ά b i x+y.É ∧
      (y.Ç=false → ά b (i+1) y+1 ≤ ά b i x) := by
  obtain ⟨rfl,z,rfl⟩ := Μ.mp l
  let c := Ε z.1
  have g := Đ c (î _ ((ĭ z.1) ▸ hν z))
  have f := g.1
  rw [←Ĕ,ĭ] at f
  have n := ŝ c
  have h : (ᾄ x z).È=x.È+1 := rfl
  simp only [ά,h,if_true]
  constructor
  · change ᾖ c.ί-b ≤ ᾖ x.Î-b+ὢ z.1
    omega
  · intro k
    have e := of_decide_eq_false k
    rw [←ĭ z.1,Ŋ] at e
    change ¬(0 < finrank ᾇ (Ὠ c) ∨ ὗ c=1) at e
    have hε : ὗ c=0 := by omega
    have hâ : finrank ᾇ (Ὠ c)=0 := by omega
    have j := Ĕ c
    rw [ĭ] at j
    change ᾖ c.ί-b+1 ≤ ᾖ x.Î-b
    omega
end
section
variable {Y V : Type} [ᾟ Y] [ᾟ V] (p : Y→*V) (c : ὔ Y)
lemma Ě : Ἆ c ∈ range (ὃ p) ↔
    ∃ b : ὔ V, ∃ f : c.ί →* b.ί, b.ἥ.comp f=p.comp c.ἥ ∧
      f ώ=ώ := by
  constructor
  · rintro ⟨x,o⟩
    obtain ⟨z,rfl⟩ := ΰ (range (ř V)) x
    let b := Ὓ z
    obtain ⟨t,n⟩ := (ῥ _).mp (o)
    have k (x y : Y) : t.1 y+t.1 (x*y)+t.1 x=b.1 (p x) (p y)-c.1 x y :=
      ι (λ a : ὖ Y => a.1.1 x y) n
    let f : c.ί →* b.ί := {
      toFun v := (p v.1,v.2+t.1 v.1)
      map_one' := ᾪ p.map_one (by change 0+t.1 1=0;rw [zero_add];exact t.2)
      map_mul' x y := ᾪ (p.map_mul x.1 y.1) (by
        change x.2+y.2+c.1 x.1 y.1+t.1 (x.1*y.1)=(x.2+t.1 x.1)+(y.2+t.1 y.1)+b.1 (p x.1) (p y.1)
        linear_combination (norm := (ring_nf; simp [ᾎ])) k x.1 y.1) }
    exact ⟨b,f,rfl,ᾪ p.map_one (by change 1+t.1 1=1;rw [t.2,add_zero])⟩
  · rintro ⟨b,f,q,r⟩
    have e (v : c.ί) : (f v).1=p v.1 := DFunLike.congr_fun q v
    let d (x : Y) : c.ί := (x,0)
    let g : c.ί := ώ
    let t (x : Y) := (f (d x)).2
    have l : t 1=0 := ι (λ z : b.ί => z.2) f.map_one
    have j (v : Y) (i : ᾇ) : (f ((v,i) : c.ί)).2=t v+i := by
      rcases ἠ i with rfl|rfl
      · exact (add_zero _).symm
      · have m : ((v,1) : c.ί)=d v*g := by
          change (v,1)=c.ύ (v,0) (1,1)
          simp [ύ,c.Á]
        rw [m,f.map_mul,r]
        change (f (d v)).2+1+b.1 (f (d v)).1 1=t v+1
        rw [b.Á,add_zero]
    refine ⟨Ἆ b,(ῥ _).mpr ?_⟩
    refine ⟨⟨t,l⟩,?_⟩
    apply ᾨ;apply ᾨ;funext u v
    have h := ι (λ z : b.ί=>z.2) (f.map_mul (d u) (d v))
    change (f ((u*v,0+0+c.1 u v):c.ί)).2=(f (d u)).2+(f (d v)).2+b.1 (f (d u)).1 (f (d v)).1 at h
    rw [zero_add,zero_add,j,e (d u),e (d v)] at h
    change t (u*v)+c.1 u v=t u+t v+b.1 (p u) (p v) at h
    change t v+t (u*v)+t u=b.1 (p u) (p v)-c.1 u v
    linear_combination (norm := (ring_nf; simp [ᾎ])) h
lemma é {X : Type} [ᾟ X] (b : ὔ X) (k : b.ἥ.ker) :
    k.1*k.1=1 := by
  rcases k with ⟨⟨x,i⟩,h⟩
  change x=1 at h
  subst x
  change b.ύ (1,i) (1,i)=(1,0)
  simp [ύ,b.À,ἲ]
lemma Ċ {X : Type} [ᾟ X] (b : ὔ X) :
    (ώ : b.ί) ∈ b.ἥ.ker := rfl
open scoped commutatorElement in
lemma ÿ {X E : Type} [ᾟ X] [ᾟ E]
    (b : ὔ X) (f : E →* b.ί) (d : ∀x:X,x*x=1) :
    ζ E ≤ f.ker := by
  have a : Ἂ E ≤ (b.ἥ.comp f).ker := by
    apply (ῑ _).mpr
    rintro _ ⟨y,rfl⟩
    change (b.ἥ.comp f) (y*y)=1
    rw [Έ];exact d _
  apply (ῑ _).mpr
  rintro _ (⟨w,rfl⟩|⟨⟨w,x⟩,rfl⟩)
  · change f (w.1*w.1)=1
    rw [f.map_mul]
    exact é b ⟨f w.1,a w.2⟩
  · change f ⁅w.1,x⁆=1
    rw [ῠ,Ὶ]
    exact (ΐ (b.ğ (a w.2)) (f x)).symm
lemma Û (d : ᾥ p)
    (a : ŷ (p.comp c.ἥ))
    (e : (a.1 ⟨ώ,show p 1=1 from map_one p⟩).toAdd=1) :
    Ἆ c ∈ range (ὃ p) := by
  let g := p.comp c.ἥ
  let S := μ g (d.comp c.ŕ)
  let A := Additive.ofMul a
  let b := Ὓ (Ŏ S A)
  let f : c.ί →* b.ί := {
    toFun x := (g x,Ÿ S A x)
    map_one' := ᾪ g.map_one (ę S A)
    map_mul' x y := ᾪ (g.map_mul x y) (Ź S A x y) }
  apply (Ě p c).mpr
  refine ⟨b,f,rfl,ᾪ (map_one p) ?_⟩
  exact (ñ S A ⟨ώ,map_one p⟩).trans e
end
section
lemma Ā {A : Type} [ᾟ A] [ᾞ A]
    (b : ∀x:A,x*x=1) (w : A) (e : w≠1) :
    ∃ χ : A →* ᾘ,(χ w).toAdd=1 := by
  have c : IsPGroup 2 A := λ u => ⟨1,by simpa [pow_one,pow_two] using b u⟩
  obtain ⟨s,a⟩ := c.exists_card_eq
  obtain ⟨i⟩ := Ü b a
  have d : ∃ j, (i w).toAdd j≠0 := by
    by_contra! h
    apply e
    exact i.injective ((funext h).trans i.map_one.symm)
  obtain ⟨j,f⟩ := d
  let χ : A →* ᾘ :=
    (show ᾢ (V s) →* ᾘ from
      { toFun := λ x=>ῆ (x.toAdd j)
        map_one' := rfl
        map_mul' _ _ := rfl }).comp i.toMonoidHom
  exact ⟨χ,(ἠ _).resolve_left f⟩
variable {E Y V : Type} [ᾟ E] [ᾟ Y] [ᾟ V]
lemma ò (f : E→*Y) (l : ᾥ f)
    (m : f.ker ≤ center E) (n : ∀x:f.ker,x.1*x.1=1)
    (w : E) (o : f w∈Ἂ Y) :
    let q := mk' (ζ E)
    q w∈center (E ⧸ ζ E) ∧ q w*q w=1 := by
  let q := mk' (ζ E)
  have c := ῗ (ζ E)
  obtain ⟨v,i,e⟩ := (ţ f l).ge o
  let k : f.ker := ⟨v⁻¹*w,by change f (_*_)=1;rw [Έ,map_inv,e,inv_mul_cancel]⟩
  have j : w=v*k.1 := by simp [k]
  have b : q v∈center (E ⧸ ζ E) := (ė E).1
    ((ţ q c).le ⟨v,i,rfl⟩)
  have d : q v*q v=1 := ι ᾩ ((ė E).2
    ⟨q v,(ţ q c).le ⟨v,i,rfl⟩⟩)
  have g : q k.1∈center (E ⧸ ζ E) := by
    apply ῖ
    intro z
    obtain ⟨x,rfl⟩ := c z
    rw [←Έ,←Έ,ΐ (m k.2) x]
  have h : q k.1*q k.1=1 := (q.map_mul ..).symm.trans (by rw [n k,map_one])
  change q w∈_ ∧ q w*q w=1
  rw [j,q.map_mul]
  refine ⟨(center _).mul_mem b g,?_⟩
  have a : Commute (q v) (q k.1) := (ΐ b _).symm
  calc
    q v * q k.1 * (q v * q k.1) = (q v*q k.1)^2 := (pow_two _).symm
    _ = q v ^ 2*q k.1^2 := a.mul_pow 2
    _ = 1 := by rw [pow_two,pow_two,d,h,one_mul]
lemma ċ [ᾞ E] (p : Y→*V) (k : p.ker=Ἂ Y)
    (f : E→*Y) (l : ᾥ f) (m : f.ker ≤ center E)
    (n : ∀x:f.ker,x.1*x.1=1) (z : f.ker) (o : z.1∉ζ E) :
    ∃ a : ŷ (p.comp f),(a.1 ⟨z.1,by change p (f z.1)=1;rw [show f z.1=1 from z.2,map_one]⟩).toAdd=1 := by
  let q := mk' (ζ E)
  let g := p.comp f
  let W := g.ker.map q
  let h := (q.comp g.ker.subtype).codRestrict W (λ x=>⟨x.1,x.2,rfl⟩)
  have c (w : g.ker) := ò f l m n w.1 (k ▸ (w.2))
  have d (v : W) : v*v=1 := by
    obtain ⟨w,r,e⟩ := v.2
    apply ᾨ
    change v.1*v.1=1
    rw [←e]
    exact (c ⟨w,r⟩).2
  let b : g.ker := ⟨z.1,by change p (f z.1)=1;rw [z.2,map_one]⟩
  have i : h b≠1 := by
    intro j;apply o
    exact (Ῑ _).mp (ι ᾩ j)
  obtain ⟨χ,hχ⟩ := Ā d (h b) i
  let a := χ.comp h
  refine ⟨⟨a,?_⟩,hχ⟩
  intro x w
  apply ι χ
  apply ᾨ
  change q (x*w.1*x⁻¹)=q w.1
  rw [Έ,Έ,map_inv,ΐ (c w).1 (q x),mul_inv_cancel_right]
end
section
variable {Y V : Type} [ᾟ Y] [ᾟ V] [ᾞ Y]
lemma ó (p : Y→*V) (i : ᾥ p) (j : p.ker=Ἂ Y)
    (k : ∀x:V,x*x=1) (c : ὔ Y) :
    (ώ : c.ί) ∈ ζ c.ί ↔ Ἆ c ∉ range (ὃ p) := by
  constructor
  · intro g h
    obtain ⟨b,f,_,d⟩ := (Ě p c).mp h
    have e : f (ώ : c.ί)=1 := ÿ b f k g
    rw [d] at e
    exact (by decide : (1:ᾇ)≠0) (ι (λ w : b.ί => w.2) e)
  · intro h
    by_contra g
    obtain ⟨a,l⟩ := ċ p j c.ἥ c.ŕ c.ğ
      (é c) ⟨ώ,Ċ c⟩ g
    exact h (Û p c i a l)
lemma Į {d } (p : Y→*Ὕ d)
    (a : ᾥ p) (b : p.ker=Ἂ Y) (c : ὔ Y) :
    (ώ : c.ί) ∈ ζ c.ί ↔ Ἆ c ∉ range (ὃ p) :=
  ó p a b (λ x => show x.toAdd+x.toAdd=0 from ņ _) c
end
lemma ā {count Ç d s i K : ℕ} (k : 64 ≤ d)
    (l : 16*s ≤ d) (m : 8*i ≤ d) (n : K ≤ d*(s+i)+s)
    (a : Ç*2^(d*(d-1)/2) ≤ count*2^(d+1+K)) :
    Ç*2^(d^2/4) ≤ count := by
  have e := ᾯ d l
  have f := ᾯ d m
  have g := Nat.div_mul_le_self (d^2) 4
  have h := ι (d*·) (show d-1+1=d by omega)
  have j := ᾯ d k
  have b : d^2/4+(d+1+K) ≤ d*(d-1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith only [e,f,g,h,j,n,l,k]
  apply Nat.le_of_mul_le_mul_right (c := 2^(d+1+K)) _ (by positivity)
  rw [Nat.mul_assoc,←Ή]
  exact (ᾯ Ç (ᾱ (by decide) b)).trans a
section
structure ᾅ (d s : ℕ) where
  Î : ᾚ
  Ì : card Î=2^(d+s)
  Æ : Î →* Ὕ d
  Í : ᾥ Æ
  Å : Æ.ker=Ἂ Î
  Ä : ζ Î=⊥
  Ê : card (Ἂ Î)=2^s
variable {d s : ℕ} (R : ᾅ d s)
abbrev ὺ := Ὧ R.Î (d+s)
abbrev ᾙ (d s : ℕ) := d*(d+1)/2-s
lemma ŏ (x : ὺ R) :
    finrank ᾇ (range (ὃ (Ἦ R.Æ x)))=ᾙ d s := by
  have h := è R.Æ R.Í R.Å R.Ä R.Ê x
  dsimp [ᾙ];omega
lemma Ν (x : ὺ R) : ᾙ d s ≤ ᾖ x.Î := by
  rw [←ŏ R x]
  exact finrank_le _
lemma ť (x : ὺ R) : ᾙ d s+ά (ᾙ d s) x.È x=ᾖ x.Î := by
  simp only [ά,if_true]
  have h := Ν R x
  omega
lemma Ő (x : ὺ R) (a : ὥ x) :
    a.1∉range (ὃ (Ἦ R.Æ x)) := by
  rw [←ĭ a.1]
  exact (Į (Ἦ R.Æ x) (R.Í.comp x.Í) (ż _ R.Å x) _).mp (a.2 rfl)
lemma Ξ (x : ὺ R) (a : ὥ x) : ᾙ d s < ᾖ x.Î := by
  let S := range (ὃ (Ἦ R.Æ x))
  have b : S<⊤ := lt_top_iff_ne_top.mpr (λ c=>Ő R x a (show a.1∈S from c.symm ▸ Submodule.mem_top))
  have h := Submodule.finrank_lt_finrank_of_lt b
  rw [finrank_top,ŏ] at h
  exact h
def ᾆ (i : ℕ) (x : ὺ R) := if i=x.È then d*(s+i)+(d*(d-1)/2+d)-ᾖ x.Î else 0
lemma ἕ (i : ℕ) (x : ὺ R) : ᾆ R i x ≤ d*(s+i)+s := by
  by_cases h : i=x.È
  · rw [ᾆ,if_pos h,ś]
    have a := Ν R x
    dsimp [ᾙ] at a
    omega
  · simp [ᾆ,h]
lemma Ἧ {i } (x : ὺ R) (P : ᾕ x.Î→Prop)
    (b : ὺ R→Prop) [DecidablePred b]
    (c : ∀a : ὥ x,b (ᾄ x a)→P a.1) {n k }
    (f : card {z:ᾕ x.Î // z∉range (ὃ (Ἦ R.Æ x)) ∧ P z}*n ≤
      card {z:ᾕ x.Î // z∉range (ὃ (Ἦ R.Æ x))}*k) :
    ((Ὃ i x).filter b).card*n ≤ 2^(ᾖ x.Î)*k := by
  apply ((ᾮ n (Ž i x (λ z=>z∉range (ὃ (Ἦ R.Æ x)) ∧ P z) b (λ a h=>And.intro (Ő R x a) (c a h)))).trans f).trans
  apply ᾮ k
  have e := ᾳ
    (ᾩ : {z:ᾕ x.Î // z∉range (ὃ (Ἦ R.Æ x))}→ᾕ x.Î)
    val_injective
  rwa [natCard_eq_pow_finrank (K:=ᾇ) (V:=ᾕ x.Î),ᾶ] at e
lemma ὐ (x : ὺ R) : card x.Î=2^(d+(s+x.È)) := by
  rw [x.Ì,Nat.add_assoc]
lemma ρ (x : ὺ R) : (Ἦ R.Æ x).ker ≤ frattini x.Î :=
  (ż _ R.Å x).le.trans (ă (ὐ R x))
lemma Ἐ {i } (x : ὺ R) (b : 64 ≤ d) (c : 16*s ≤ d) (e : 8*i ≤ d) :
    ((Ὃ i x).filter (λ y=>y.Ç)).card*2^(d^2/4) ≤ 2^(ᾙ d s+ά (ᾙ d s) i x) := by
  by_cases f : i=x.È
  · subst i
    rw [ť]
    apply ā b c e (ἕ R x.È x)
    simpa [ᾆ,if_true] using (Ἧ R (i:=x.È) x Ç (λ v=>v.Ç) (λ a h=>of_decide_eq_true h) (ý (ὐ R x) (Ἦ R.Æ x) (R.Í.comp x.Í) (ρ R x)))
  · simp [Ὃ,f]
end
lemma ὑ {G H : Type*} [ᾟ G] [ᾟ H] (f : G→*H) :
    (Ἂ G).map f ≤ Ἂ H := by
  rw [Ἂ,map_closure,ῑ]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact (Έ f x x).symm ▸ ῐ ⟨f x,rfl⟩
lemma ς {G H : Type*} [ᾟ G] [ᾟ H] (f : G→*H) :
    (ζ G).map f ≤ ζ H := by
  rw [ζ,map_closure,ῑ]
  have a (x : Ἂ G) : f x.1∈Ἂ H := ὑ f ⟨x.1,x.2,rfl⟩
  rintro _ ⟨_,(⟨x,rfl⟩|⟨⟨x,y⟩,rfl⟩),rfl⟩
  · rw [Έ];exact ῐ (.inl ⟨⟨_,a x⟩,rfl⟩)
  · rw [ῠ];exact ῐ (.inr ⟨(⟨_,a x⟩,f y),rfl⟩)
lemma ô (G : Type*) [ᾟ G] : (Ἂ G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr (λ e=>ὑ e.toMonoidHom)
lemma á {G : Type*} [ᾟ G] (H : ᾛ G) (h : Ἂ G ≤ H) :
    H.Normal := by
  constructor
  intro x a g
  have w := h (Ė G (Ŷ g x).2)
  have e : g*x*g⁻¹=⁅g,x⁆*x := by rw [Ί];group
  exact e ▸ H.mul_mem w a
lemma ž {G : Type} [ᾟ G] [ᾞ G] {m }
    (c : card G=2^m) (h : Ἂ G ≤ ζ G) : Ἂ G=⊥ := by
  induction m generalizing G with
  | zero =>
    have k : card G=1 := c
    have d : Subsingleton G := (Nat.card_eq_one_iff_unique.mp k).1
    exact eq_bot_iff.mpr (λ x _=>mem_bot.mpr (d.elim x 1))
  | succ m ih =>
    obtain ⟨u,_,i,j⟩ := Þ prime_two (IsPGroup.of_card c) ⊤
      (by rw [card_top,c];exact dvd_pow_self _ (Nat.succ_ne_zero _))
    let N := zpowers u
    let _ : N.Normal := Ô u i
    let q := mk' N
    have e := ῗ N
    have f : Ἂ (G ⧸ N) ≤ ζ (G ⧸ N) := by
      rw [←ţ q e,←Ę q e]
      exact map_mono h
    have l := ih (ć (by decide) j c) f
    have g : Ἂ G ≤ N := (Ῐ N) ▸
      (ῒ _).mp ((ţ q e).trans l)
    have a : card N=2 := (card_zpowers u).trans j
    have b : N ≤ center G := zpowers_le.mpr i
    have ᾌ (x : N) : x*x=1 := by
      simpa [a,pow_two] using (pow_card_eq_one' (x:=x))
    have z := ĕ c (by rw [æ c];exact g.trans b)
      (λ x=>by
        exact ᾨ (ι (λ z : N=>z.1) (ᾌ ⟨x.1,(g ((æ c).le x.2))⟩)))
    exact eq_bot_iff.mpr (h.trans z.le)
lemma Ο {G : Type} [ᾟ G] [ᾞ G] {m } (e : card G=2^m)
    (H : ᾛ G) (g : Ἂ G ≤ H)
    (b : Ἂ G≤(Ἂ H).map H.subtype ⊔ ζ G) :
    (Ἂ H).map H.subtype=Ἂ G := by
  let := á H g
  let := ô H
  let K := (Ἂ H).map H.subtype
  let q := mk' K
  have c := ῗ K
  have a : K.map q=⊥ := (ῒ _).mpr (Ῐ K).ge
  have le := map_mono (f:=q) b
  change (Ἂ G).map q ≤ (K ⊔ ζ G).map q at le
  rw [ţ q c,Subgroup.map_sup,a,bot_sup_eq,Ę q c] at le
  obtain ⟨n,h⟩ := ((IsPGroup.of_card e).to_quotient K).exists_card_eq
  have d := (ῒ _).mp ((ţ q c).trans (ž h le))
  exact Ὲ (ὑ H.subtype) (d.trans (Ῐ K).le)
lemma Ἑ {G : Type*} [ᾟ G] (H : ᾛ G) (r : Ἂ G ≤ H)
    (hΦ : (Ἂ H).map H.subtype=Ἂ G) :
    (ζ H).map H.subtype=ζ G := by
  let := á H r
  let K := (ζ H).map H.subtype
  let q := mk' K
  let h := q.comp H.subtype
  have d (x : H) (k : x∈ζ H) : h x=1 := (Ῑ _).mpr ⟨x,k,rfl⟩
  have a (x : Ἂ H) : h x.1*h x.1=1 := by
    rw [←Έ]
    exact d _ (ῐ (.inl ⟨x,rfl⟩))
  have b (x : Ἂ H) (y : H) : h x.1*h y=h y*h x.1 := by
    apply Ὶ.mp
    rw [←ῠ]
    exact d _ (ῐ (.inr ⟨(x,y),rfl⟩))
  have i (g : G) (x : H) (k : x∈Ἂ H) :
      q (g*x.1*g⁻¹)=h x := by
    let h' := q.comp ((MulAut.conj g).toMonoidHom.comp H.subtype)
    apply MonoidHom.eqOn_closure (f:=h') (g:=h) (s:=Set.range (λ y : H=>y*y)) _ k
    rintro _ ⟨y,rfl⟩
    let n := ⁅g,y.1⁆
    obtain ⟨w,m,t⟩ := (hΦ.ge (Ė G (Ŷ g y.1).2))
    have o : g*y.1*g⁻¹=w.1*y.1 := by rw [←show n=w.1 from t.symm];dsimp [n,Ί];group
    have p : h' y =h w*h y := by change q (g*y.1*g⁻¹)=q w.1*q y.1;rw [o,Έ]
    rw [Έ,Έ,p]
    have c := b ⟨w,m⟩ y
    calc
      h w*h y*(h w*h y) = (h w*(h y*h w))*h y := by group
      _ = (h w*h w)*(h y*h y) := by rw [←c];group
      _ = h y*h y := by rw [a ⟨w,m⟩,one_mul]
  refine Ὲ (ς H.subtype) ?_
  change ζ G ≤ K
  rw [←Ῐ K,ζ,ῑ]
  rintro _ (⟨x,rfl⟩|⟨⟨x,g⟩,rfl⟩)
  · obtain ⟨v,l,e⟩ := hΦ.ge x.2
    change q (x.1*x.1)=1
    rw [←e,Έ]
    exact a ⟨v,l⟩
  · obtain ⟨v,l,e⟩ := hΦ.ge x.2
    have j := i g v l
    change q (g*v.1*g⁻¹)=q v.1 at j
    rw [Έ,Έ,map_inv] at j
    have c := mul_inv_eq_iff_eq_mul.mp j
    change q ⁅x.1,g⁆=1
    rw [←e,ῠ]
    exact Ὶ.mpr c.symm
lemma ě {G : Type} [ᾟ G] [ᾞ G] {m } (c : card G=2^m)
    (H : ᾛ G) (b : Ἂ G ≤ H)
    (a : Ἂ G≤(Ἂ H).map H.subtype ⊔ ζ G) :
    (Ἂ H).map H.subtype=Ἂ G ∧
      (ζ H).map H.subtype=ζ G := by
  let h := Ο c H b a
  exact ⟨h,Ἑ H b h⟩
def τ {E G : Type*} [ᾟ E] [ᾟ G] (f : E→*G) (H : ᾛ G) :
    H.comap f →* H := (f.comp (H.comap f).subtype).codRestrict H (λ x=>x.2)
lemma ê {E G : Type*} [ᾟ E] [ᾟ G]
    (f : E→*G) (b : ᾥ f) (H : ᾛ G) :
    ᾥ (τ f H) := by
  intro x
  obtain ⟨y,a⟩ := b x.1
  exact ⟨⟨y,show f y∈H from a ▸ x.2⟩,ᾨ a⟩
lemma Ľ {E G : Type} [ᾟ E] [ᾞ E] [ᾟ G] {m }
    (h : card E=2^m) (f : E→*G) (i : ᾥ f)
    (j : f.ker ≤ ζ E) (H : ᾛ G) (k : Ἂ G ≤ H)
    (hΦ : (Ἂ H).map H.subtype=Ἂ G) :
    (ζ (H.comap f)).map (H.comap f).subtype=ζ E := by
  let M := H.comap f
  let p := τ f H
  have b := ê f i H
  have c : Ἂ E ≤ M :=
    λ x a=>k ((ὑ f) (show f x ∈ (Ἂ E).map f from ⟨x,a,rfl⟩))
  apply (ě h M c _).2
  intro x a
  obtain ⟨v,l,n⟩ := hΦ.ge ((ὑ f) (show f x∈(Ἂ E).map f from ⟨x,a,rfl⟩))
  obtain ⟨w,o,d⟩ := (ţ p b).ge l
  have ew' : f w.1=f x := (ι ᾩ d).trans n
  have z : x*w.1⁻¹∈f.ker := by rw [MonoidHom.mem_ker,Έ,map_inv,ew',mul_inv_cancel]
  have e : x*w.1⁻¹∈(Ἂ M).map M.subtype ⊔ ζ E := (show ζ E ≤ (Ἂ M).map M.subtype ⊔ ζ E from le_sup_right) (j z)
  have g : w.1∈(Ἂ M).map M.subtype ⊔ ζ E := (show (Ἂ M).map M.subtype ≤ (Ἂ M).map M.subtype ⊔ ζ E from le_sup_left) (show w.1∈(Ἂ M).map M.subtype from ⟨w,o,rfl⟩)
  simpa [ῢ] using Subgroup.mul_mem _ e g
def ſ {G : Type*} [ᾟ G] (c : ὔ G) (H : ᾛ G) : ὔ H :=
  Ὓ (Ἡ H.subtype c.Ὑ)
def Ĝ {G : Type*} [ᾟ G] (c : ὔ G) (H : ᾛ G) :
    (ſ c H).ί ≃* H.comap c.ἥ where
  toFun z := ⟨(z.1.1,z.2),z.1.2⟩
  invFun z := (⟨z.1.1,z.2⟩,z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
lemma Ἒ {G : Type*} [ᾟ G] (c : ὔ G) (S : ᾛ c.ί)
    (h : ώ∈S) : c.ἥ.ker ≤ S := by
  rintro ⟨x,t⟩ (a : x=1)
  subst x
  rcases ἠ t with rfl|rfl
  · exact S.one_mem
  · exact h
lemma õ {G : Type} [ᾟ G] [ᾞ G] {m }
    (g : card G=2^m) (H : ᾛ G) (i : Ἂ G ≤ H)
    (hΦ : (Ἂ H).map H.subtype=Ἂ G) (c : ὔ G) :
    ώ∈ζ (ſ c H).ί ↔ ώ∈ζ c.ί := by
  let e := Ĝ c H
  let M := H.comap c.ἥ
  have b : card c.ί=2^(m+1) := by rw [c.ἃ,g,pow_succ,Ᾰ]
  constructor
  · intro a
    have d : e (ώ:(ſ c H).ί)∈ζ M :=
      ς e.toMonoidHom ⟨_,a,rfl⟩
    exact ς M.subtype ⟨_,d,rfl⟩
  · intro h
    have f := Ľ b c.ἥ c.ŕ (Ἒ c _ h) H i hΦ
    obtain ⟨x,a,j⟩ := f.ge h
    have eq' : x=e (ώ:(ſ c H).ί) := ᾨ j
    rw [eq'] at a
    obtain ⟨y,k,l⟩ := (Ę e.toMonoidHom e.surjective).ge a
    exact e.injective l ▸ k
lemma ë {I G : Type} [Fintype I] [ᾟ G] [ᾞ G] (f : I→G)
    (o : closure (Set.range f)=⊤) :
    ∃S : ᾝ I, closure (f '' (S : Set I))=⊤ ∧ 2^S.card ≤ card G := by
  let H (S : ᾝ I) := closure (f '' (S : Set I))
  let C := univ.filter (λ S : ᾝ I=>2^S.card ≤ card (H S))
  have r : C.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [H]⟩⟩
  obtain ⟨S,w,d⟩ := C.exists_max_image (λ S=>card (H S)) r
  have a := (mem_filter.mp w).2
  have e : H S=⊤ := by
    by_contra h
    have b : ∃i,f i∉H S := by
      by_contra! hall
      exact h (top_unique (o ▸ (ῑ (H S)).mpr (by rintro _ ⟨i,rfl⟩;exact hall i)))
    obtain ⟨i,q⟩ := b
    let T := insert i S
    have s : i∉S := λ m=>q (ῐ ⟨i,m,rfl⟩)
    have g : H S ≤ H T := Subgroup.closure_mono (Set.image_mono (by intro x v;exact Finset.mem_insert_of_mem v))
    have k : ¬H T ≤ H S := λ n=>q (n (ῐ ⟨i,Finset.mem_insert_self ..,rfl⟩))
    let j := (H S).relIndex (H T)
    have p : 0 < j := card_pos
    have y : j≠1 := λ n=> k (Subgroup.relIndex_eq_one.mp n)
    have t : j*card (H S)=card (H T) := by
      rw [←ᾴ (subgroupOfEquivOfLe g).toEquiv]
      exact ((H S).subgroupOf (H T)).index_mul_card
    have l : 2*card (H S) ≤ card (H T) := t ▸ ᾮ _ (show 2 ≤ j by omega)
    have u : T∈C := mem_filter.mpr ⟨mem_univ _,by
      rw [Finset.card_insert_of_notMem s,pow_succ',Ᾰ 2]
      exact (ᾮ 2 a).trans ((Ᾰ ..).le.trans l)⟩
    have z := d T u
    have c := card_pos (α:=H S)
    omega
  refine ⟨S,e,a.trans (H S).card_le_card_group⟩
lemma Ø {d p } (g : 0 < p) {G : Type*} [ᾟ G] (z : Fin d → G)
    (k : ∀ i, z i^p=1) (l : Pairwise λ i j => Commute (z i) (z j)) :
    ᾞ (closure (Set.range z)) ∧ card (closure (Set.range z)) ≤ p^d := by
  let S (i : Fin d) := zpowers (z i)
  have a : Pairwise (λ i j : Fin d => ∀ (x:S i) (y:S j), Commute ((S i).subtype x) ((S j).subtype y)) := by
    change Pairwise (λ i j : Fin d => ∀ (x:S i) (y:S j), Commute (x:G) (y:G))
    intro i j h x y
    obtain ⟨u,m⟩ := x.2
    obtain ⟨v,n⟩ := y.2
    rw [←m,←n]
    exact ((l h).zpow_left _).zpow_right _
  let f := MonoidHom.noncommPiCoprod (λ i => (S i).subtype) a
  let _ (i : Fin d) : ᾞ (S i) := Nat.finite_of_card_ne_zero (by
    rw [card_zpowers]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,g,k i⟩).orderOf_pos.ne')
  have b (i : Fin d) : card (S i) ≤ p := by
    rw [card_zpowers]
    exact Nat.le_of_dvd g (orderOf_dvd_of_pow_eq_one (k i))
  have c : closure (Set.range z) ≤ f.range := by
    apply (ῑ _).mpr
    rintro _ ⟨i,rfl⟩
    change z i ∈ (MonoidHom.noncommPiCoprod (λ i => (S i).subtype) a).range
    rw [MonoidHom.noncommPiCoprod_range (λ i => (S i).subtype) (hcomm := a)]
    apply (le_iSup (λ i : Fin d => (S i).subtype.range) i)
    exact ⟨⟨z i,Subgroup.mem_zpowers _⟩,rfl⟩
  let _ : ᾞ f.range := ᾫ f.rangeRestrict f.rangeRestrict_surjective
  have e : ᾞ (closure (Set.range z)) := Finite.of_injective
    (Subgroup.inclusion c) (Subgroup.inclusion_injective c)
  refine ⟨e, ?_⟩
  calc
    _ ≤ card f.range := ᾳ _ (Subgroup.inclusion_injective c)
    _ ≤ card ((i:Fin d) → S i) := Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
    _ = ∏ i : Fin d, card (S i) := Nat.card_pi
    _ ≤ ∏ _ : Fin d, p := Finset.prod_le_prod' (λ i _ => b i)
    _ = _ := by simp
lemma ľ {Y : Type} [ᾟ Y] (x y : Y ⧸ Ἂ Y) : Commute x y := by
  have h (a : Y ⧸ Ἂ Y) : a*a=1 := by
    obtain ⟨w,rfl⟩ := ῗ (Ἂ Y) a
    rw [←Έ]
    exact (Ῑ _).mpr (ῐ ⟨w,rfl⟩)
  have b (a : Y ⧸ Ἂ Y) : a⁻¹=a := inv_eq_of_mul_eq_one_left (h a)
  exact calc x*y = (x*y)⁻¹ := (b _).symm
             _ = y*x := by rw [mul_inv_rev,b,b]
lemma ö (Y : Type) [ᾟ Y] [ᾞ Y] {s }
    (r : card (Ἂ (Y ⧸ ζ Y))=2^s) :
    ∃ H : ᾛ Y, Ἂ Y ≤ H ∧
      Ἂ Y ≤ (Ἂ H).map H.subtype ⊔ ζ Y ∧
      (Ἂ Y).relIndex H ≤ 2^s := by
  let _ := ᾬ Y
  let Q := Y ⧸ ζ Y
  let π := mk' (ζ Y)
  let c (y:Y) : Ἂ Q := ⟨π y*π y,ῐ ⟨π y,rfl⟩⟩
  have l : closure (Set.range c)=⊤ := by
    let D := closure (Set.range c)
    have b : Ἂ Q ≤ D.map (Ἂ Q).subtype := by
      apply (ῑ _).mpr
      rintro _ ⟨w,rfl⟩
      obtain ⟨y,rfl⟩ := ῗ (ζ Y) w
      exact ⟨c y,ῐ ⟨y,rfl⟩,rfl⟩
    apply top_unique
    intro z _
    obtain ⟨v,t,h⟩ := b z.2
    exact (ᾨ h : v=z) ▸ t
  obtain ⟨T,g,k⟩ := ë c l
  let p := mk' (Ἂ Y)
  let e := (Fintype.equivFin T).symm
  let z (i : Fin (Fintype.card T)) := p (e i).1
  let R := closure (Set.range z)
  let H := R.comap p
  have a (y:Y) (m:y∈T) : y∈H := by
    apply ῐ
    exact ⟨e.symm ⟨y,m⟩,by simp [z]⟩
  have n : p.ker=Ἂ Y := Ῐ _
  refine ⟨H,n ▸ Subgroup.ker_le_comap _ _,?_,?_⟩
  · let D := (Ἂ H).map H.subtype
    let L := D.map π
    have b : (Ἂ Q) ≤ L := by
      have d : closure (c '' (T:Set Y)) ≤ L.comap (Ἂ Q).subtype := by
        apply (ῑ _).mpr
        rintro _ ⟨y,m,rfl⟩
        let w : H := ⟨y,a y m⟩
        exact ⟨y*y,⟨w*w,ῐ ⟨w,rfl⟩,rfl⟩,Έ π y y⟩
      rw [g] at d
      exact λ x q=>d (Subgroup.mem_top (⟨x,q⟩:Ἂ Q))
    have f : (Ἂ Y).map π ≤ D.map π := (ţ π (ῗ _)).le.trans b
    have h := (Subgroup.map_le_iff_le_comap).mp f
    rwa [Subgroup.comap_map_eq,Ῐ] at h
  · have order (i) : (z i)^2=1 := by
      rw [pow_two,←show p ((e i).1*(e i).1)=z i*z i from Έ ..]
      exact (Ῑ _).mpr (ῐ ⟨(e i).1,rfl⟩)
    have o := (Ø (by decide) z order
      (λ i j _=>ľ ..)).2
    rw [←n,relIndex_ker,Subgroup.map_comap_eq_self_of_surjective (ῗ _) _]
    exact o.trans ((Fintype.card_coe T) ▸ r ▸ k)
lemma į {X Y : Type*} [ᾠ X] [ᾠ Y]
    [ᾡ ᾇ X] [ᾡ ᾇ Y] [ᾞ X] [ᾞ Y]
    (L : ᾜ ᾇ X) (M : ᾜ ᾇ Y) (f : X→ₗ[ᾇ]Y)
    (c : M.comap f=L) : finrank ᾇ (X ⧸ L) ≤ finrank ᾇ (Y ⧸ M) := by
  let g := L.mapQ M f c.ge
  have a : ker g=⊥ := by
    apply eq_bot_iff.mpr
    intro t
    induction t using induction_on with
    | _ t =>
      intro b
      change ᾧ (M) (f t)=0 at b
      apply (ῤ L).mpr
      exact c.le ((ῤ M).mp b)
  exact LinearMap.finrank_le_finrank_of_injective (f:=g) (ῧ.mp a)
def ὲ {G : Type} [ᾟ G] {d : ℕ} (f : G→*Ὕ d) :=
  ∀c : ὔ G,ώ∈ζ c.ί ↔ Ἆ c∉range (ὃ f)
lemma İ {G : Type} [ᾟ G] [ᾞ G] {m d k } (e : card G=2^m)
    (H : ᾛ G) (g : Ἂ G ≤ H) (hΦ : (Ἂ H).map H.subtype=Ἂ G)
    (f : G→*Ὕ d) (p : H→*Ὕ k) (a : ὲ f) (b : ὲ p) :
    finrank ᾇ (ᾕ G ⧸ range (ὃ f)) ≤
      finrank ᾇ (ᾕ H ⧸ range (ὃ p)) := by
  apply į _ _ (ὃ H.subtype)
  ext x
  induction x using induction_on with
  | _ u =>
    let c := Ὓ u
    exact not_iff_not.mp (((b _).symm.trans (õ e H g hΦ c)).trans (a c))
lemma Ŀ (G : Type) [ᾟ G] :
    card (Ἂ (G ⧸ ζ G))=(ζ G).relIndex (Ἂ G) := by
  let q := mk' (ζ G)
  rw [←ţ q (ῗ _),←relIndex_ker,Ῐ]
lemma ø {G : Type} [ᾟ G] [ᾞ G] {k }
    (c : (Ἂ G).index=2^k) : ∃p : G→*Ὕ k,ᾥ p ∧ p.ker=Ἂ G := by
  let q := mk' (Ἂ G)
  have a := ῗ (Ἂ G)
  have b (z : G ⧸ Ἂ G) : z*z=1 := by
    obtain ⟨x,rfl⟩ := a z
    rw [←Έ]
    exact (Ῑ _).mpr (ῐ ⟨x,rfl⟩)
  obtain ⟨i⟩ := Ü b c
  refine ⟨i.toMonoidHom.comp q,i.surjective.comp a,?_⟩
  rw [←MonoidHom.comap_ker,MonoidHom.ker_eq_bot _ i.injective,MonoidHom.comap_bot,Ῐ]
lemma ù {G : Type} [ᾟ G] [ᾞ G] {m d s j }
    (B : card G=2^m) (q : card (Ἂ (G ⧸ ζ G))=2^s)
    (M : card (ζ G)=2^j) (f : G→*Ὕ d) (D : ᾥ f)
    (l : f.ker=Ἂ G)
    (c : ∀ {A : Type} [ᾟ A] [ᾞ A] {v } (p : A→*Ὕ v),
      ᾥ p → p.ker=Ἂ A → ὲ p) :
    ᾖ G+s ≤ d*(d+1)/2+(s*(s+1)+s*j) := by
  obtain ⟨H,E,n,i⟩ := ö G q
  obtain ⟨r,N⟩ := ě B H E n
  have u : card (Ἂ (H ⧸ ζ H))=2^s := by
    rw [Ŀ,←Subgroup.relIndex_map_map_of_injective _ _ H.subtype_injective,N,r,←Ŀ,q]
  have cardΦ : card (Ἂ G)=2^(s+j) := by
    rw [Ŀ] at q
    have w : (ζ G).relIndex (Ἂ G)*card (ζ G)=card (Ἂ G) := by
      rw [←ᾴ (subgroupOfEquivOfLe (ç G)).toEquiv]
      exact ((ζ G).subgroupOf (Ἂ G)).index_mul_card
    rw [←w,q,M,Ή]
  have hΦH : card (Ἂ H)=2^(s+j) := by
    rw [←Subgroup.card_map_of_injective H.subtype_injective,r,cardΦ]
  have x :=  by
    have e := Subgroup.relIndex_map_map_of_injective (Ἂ H) ⊤ H.subtype_injective
    rw [r,←MonoidHom.range_eq_map,H.range_subtype,Subgroup.relIndex_top_right] at e
    exact e.ge.trans i
  obtain ⟨k,t⟩ := (((IsPGroup.of_card B).to_subgroup H).to_quotient (Ἂ H)).exists_card_eq
  change (Ἂ H).index=2^k at t
  have y := (Nat.pow_le_pow_iff_right (by decide)).mp (t ▸ x)
  obtain ⟨p,C,o⟩ := ø t
  have b : card H=2^(k+(s+j)) := by rw [←(Ἂ H).index_mul_card,t,hΦH,←Ή]
  have z := İ B H E r f p (c f D l) (c p C o)
  have g := Submodule.finrank_quotient_add_finrank (range (ὃ f))
  have h := Submodule.finrank_quotient_add_finrank (range (ὃ p))
  have F := ĉ f D l q
  have I := ĉ p C o u
  have a := (ŉ (Κ k) (s+j) b p C (o.le.trans (ă b))).1
  rw [ĩ,ű] at a
  have w := ś k
  rw [w] at a
  change _=ᾖ G at g
  change _=ᾖ H at h
  have J := ᾯ (s+j) y
  nlinarith only [z,g,h,F,I,a,J]
lemma ı {G : Type} [ᾟ G] [ᾞ G] {m d s j }
    (c : card G=2^m) (e : card (Ἂ (G ⧸ ζ G))=2^s)
    (g : card (ζ G)=2^j) (f : G→*Ὕ d) (h : ᾥ f)
    (a : f.ker=Ἂ G) :
    ᾖ G+s ≤ d*(d+1)/2+(s*(s+1)+s*j) :=
  ù c e g f h a (λ p b a=>Į p b a)
lemma Č {G : Type} [ᾟ G] [ᾞ G] {m d s j }
    (e : card G=2^m) (a : card (Ἂ (G ⧸ ζ G))=2^s)
    (i : card (ζ G)=2^j) (f : G→*Ὕ d) (b : ᾥ f)
    (c : f.ker=Ἂ G) :
    ᾖ G - (d*(d+1)/2-s) ≤ (2*s+1)*s+2*s*j := by
  have h := ı e a i f b c
  have g := ĉ f b c a
  have k : s ≤ d*(d+1)/2 := by omega
  have l : s*(s+1)+s*j≤(2*s+1)*s+2*s*j := by nlinarith only [Ᾱ (s*s),Ᾱ (s*j)]
  omega
section
variable {d s : ℕ} (R : ᾅ d s)
lemma Α (i : ℕ) (x : ὺ R) : ά (ᾙ d s) i x ≤ (2*s+1)*s+2*s*i := by
  by_cases f : i=x.È
  · subst i
    have b : ζ x.Î ≤ x.Ã.ker := by
      intro u e
      have h : x.Ã u∈ζ R.Î := ŋ x.Ã x.Í ⟨u,e,rfl⟩
      rwa [R.Ä] at h
    have c : x.Ã.ker=ζ x.Î := Ὲ x.Ë b
    have a := ň prime_two x.Ì R.Ì x.Ã x.Í
    rw [c] at a
    simpa [ά,if_true] using Č x.Ì (ἓ x R.Ä R.Ê)
      a (Ἦ R.Æ x) (R.Í.comp x.Í) (ż R.Æ R.Å x)
  · simp [ά,f]
lemma υ (i : ℕ) (x : ὺ R) : (Ὃ i x).card ≤ 2^(ᾙ d s+ά (ᾙ d s) i x) := by
  by_cases a : i=x.È
  · subst i;rw [ť];exact ἔ _ _
  · classical
    simp [Ὃ,a]
lemma ἰ (i : ℕ) {x y : ὺ R} (c : y∈Ὃ i x) :
    ά (ᾙ d s) (i+1) y ≤ ά (ᾙ d s) i x+y.É ∧
    (y.Ç=false → ά (ᾙ d s) (i+1) y+1 ≤ ά (ᾙ d s) i x) ∧
    0 < ά (ᾙ d s) i x := by
  obtain ⟨f,z,g⟩ := Μ.mp c
  have b := Ξ R x z
  have h := ο c b (λ a e=>Ő R x a (e ▸ Submodule.zero_mem _))
  exact ⟨h.1,h.2,by simpa [ά,f] using Nat.sub_pos_of_lt b⟩
end
lemma Ĳ {X : Type*} (d : ℕ → X → ᾝ X) (g : ℕ → X → ℕ) (a : ℕ → X → X → Bool)
    {t J L b B A K : ℕ} (W : J ≤ t) (E : ∀ i < t, ∀ x, (d i x).card ≤ 2 ^ (b + B + A * i))
    (o : ∀ i < t, ∀ x, ∀ y ∈ d i x, 0 < g i x)
    (C : ∀ i < J, ∀ x, ∀ y ∈ d i x, a i x y = false → g (i + 1) y + 1 ≤ g i x)
    (l : ∀ i ≤ t, ∀ x, g i x ≤ B + A * i)
    (D : ∀ i < J, ∀ x, ((d i x).filter (λ y => a i x y)).card * 2 ^ L ≤ 2 ^ (b + B + A * i))
    (N : ∀ j < K, ((λ x => (A + 1) * x + B)^[j]) B < J) (r : X) :
    2 ^ (K * L) * Ὦ d t 0 r ≤ 2 ^ (J + t * (b + B) + A * ∑ j ∈ ᾭ t, j) := by
  let f (x : ℕ) := (A + 1) * x + B
  have u : Monotone f := λ _ _ h => Nat.add_le_add_right (ᾯ _ h) _
  let e (k i : ℕ) := 2 ^ (k * (b + B + A * i) + A * ∑ j ∈ ᾭ k, j)
  have m (k i : ℕ) : e (k + 1) i = 2 ^ (b + B + A * i) * e k (i + 1) := by
    dsimp [e]; rw [← Ή, Finset.sum_range_succ]; congr 1; ring
  have v (k i : ℕ) (O : i + k = t) (x : X) (c : ℕ) (s : ∀ j < c, (f^[j]) (i + g i x) < J) :
      2 ^ (c * L) * Ὦ d k i x ≤ 2 ^ (J - i) * e k i := by
    induction k generalizing i x c with
    | zero =>
      have n : c = 0 := by by_contra! h; have := s 0 (by omega); simp at this; omega
      simp [n, Ὦ, e]; exact Nat.two_pow_pos _
    | succ k ih =>
      have w : i < t := by omega
      let R := 2 ^ (J - (i + 1)) * e k (i + 1)
      let M := 2 ^ (b + B + A * i)
      let S := d i x
      by_cases G : i < J
      · have z (y : X) (F : y ∈ S) : 2 ^ (c * L) * Ὦ d k (i + 1) y ≤ (if a i x y then 2 ^ L else 1) * R := by
          cases Q : a i x y with
          | false =>
            simp only [Bool.false_eq_true, if_false, one_mul]
            exact ih (i + 1) (by omega) y c λ j q =>
              ((u.iterate j) (by have := C i G x y F Q; omega)).trans_lt (s j q)
          | true =>
            simp only [if_true]
            have H : i + 1 + g (i + 1) y ≤ f (i + g i x) := by
              have := o i w x y F; have := l (i + 1) (by omega) y
              have p := ᾯ (A + 1) (show i + 1 ≤ i + g i x by omega)
              dsimp [f]; nlinarith only [p, this]
            cases c with
            | zero => exact (ih (i + 1) (by omega) y 0 (by simp)).trans (Nat.le_mul_of_pos_left _ (by positivity))
            | succ c =>
              have p := ih (i + 1) (by omega) y c λ j q => ((u.iterate j) H).trans_lt (by simpa [Function.iterate_succ_apply] using s (j + 1) (by omega))
              rw [Nat.succ_mul, Ή, Ᾰ _ (2 ^ L), Nat.mul_assoc]; exact ᾯ _ p
        have I : (∑ y ∈ S, if a i x y then 2 ^ L else 1) ≤ 2 * M := by
          rw [Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
          have p : (S.filter (λ y => a i x y = true)).card * 2 ^ L ≤ M := D i G x; have T : S.card ≤ M := E i w x; have U := Finset.card_filter_le S (λ y => ¬a i x y = true); omega
        calc 2 ^ (c * L) * Ὦ d (k + 1) i x = ∑ y ∈ S, 2 ^ (c * L) * Ὦ d k (i + 1) y := Finset.mul_sum ..
          _ ≤ ∑ y ∈ S, (if a i x y then 2 ^ L else 1) * R := sum_le_sum z
          _ = (∑ y ∈ S, if a i x y then 2 ^ L else 1) * R := (sum_mul ..).symm
          _ ≤ 2 * M * R := ᾮ _ I
          _ = _ := by dsimp [M, R]; rw [m, show J - i = J - (i + 1) + 1 by omega, pow_succ]; ring
      · have n : c = 0 := by by_contra! h; have := s 0 (by omega); simp at this; omega
        rw [n, zero_mul, pow_zero, one_mul, Nat.sub_eq_zero_of_le (by omega : J ≤ i), pow_zero, one_mul, m]
        have z (y : X) (_ : y ∈ S) : Ὦ d k (i + 1) y ≤ e k (i + 1) := by
          simpa [Nat.sub_eq_zero_of_le (show J ≤ i + 1 by omega)] using ih (i + 1) (by omega) y 0 (by simp)
        exact (sum_le_sum z).trans ((by simp : (∑ _ ∈ S, e k (i + 1)) = S.card * e k (i + 1)).le.trans (ᾮ _ (E i w x)))
  have n : g 0 r ≤ B := by simpa using l 0 (Ᾱ _) r
  simpa [e, ← Ή, Nat.add_assoc] using v t 0 (by simp) r K λ j q => by simpa using ((u.iterate j) n).trans_lt (N j q)
lemma ἱ (S C : ℕ) : ∃ M : ℕ, ∀ m d s t : ℕ, M ≤ m → d + s + t = m → s ≤ S → ∀ R : ᾅ d s,
    (η R.Î (d + s) t).ncard ^ 27 * 2 ^ (27 * C * m ^ 2) ≤ 2 ^ (2 * m ^ 3) := by
  let B := (2 * S + 1) * S
  let A := 2 * S
  let f (x : ℕ) := (A + 1) * x + B
  let K := 32 * (B + A + C + 2)
  refine ⟨max (100 * ((f^[K]) B + 1) + 1000) (200 * (B + A + C + 4)), λ m d s t I he W R => ?_⟩
  let D := d * (d + 1) / 2
  have hM : 100 * ((f^[K]) B + 1) + 1000 ≤ m := (le_max_left ..).trans I
  have p : 200 * (B + A + C + 4) ≤ m := (le_max_right ..).trans I
  have cap (i : ℕ) (x : ὺ R) : ά (ᾙ d s) i x ≤ B + A * i :=
    (Α R i x).trans (Nat.add_le_add (ᾰ (by omega) W) (ᾮ i (by omega)))
  have G (i : ℕ) (x : ὺ R) : ᾙ d s + ά (ᾙ d s) i x ≤ D + B + A * i := by have := cap i x; have : ᾙ d s ≤ D := Nat.sub_le ..; omega
  have g (i : ℕ) (_ : i < t) (x : ὺ R) : (Ὃ i x).card ≤ 2 ^ (D + B + A * i) :=
    (υ R i x).trans (ᾱ (by decide) (G i x))
  have H (J : ℕ) (E : J ≤ m) : 2 * (J + t * (D + B) + A * ∑ j ∈ ᾭ t, j) ≤ (s + t) * d ^ 2 + (2 * B + 2 * A + 4) * m ^ 2 := by
    have k : m ≤ m ^ 2 := by simpa [pow_two] using ᾯ m (show 1 ≤ m by omega)
    have l : (∑ j ∈ ᾭ t, j) ≤ m ^ 2 :=
      ((sum_le_sum λ i F => (Finset.mem_range.mp F).le.trans (show t ≤ m by omega)).trans (by simp : (∑ _ ∈ ᾭ t, m) = t * m).le).trans (by simpa [pow_two] using ᾮ m (show t ≤ m by omega))
    have r := ᾯ t (Nat.div_mul_le_self (d * (d + 1)) 2)
    have u := ᾰ (show t ≤ m by omega) (show d ≤ m by omega)
    have v := ᾮ B ((show t ≤ m by omega).trans k)
    have N := ᾯ A l
    have O : t * d ^ 2 ≤ (s + t) * d ^ 2 := ᾮ _ (by omega)
    dsimp [D]; nlinarith only [r, u, v, N, O, E, k]
  have a {q P : ℕ} (Y : 2 ^ q * Ὦ Ὃ t 0 (ὤ R.Ì) ≤ 2 ^ P)
      (Z : 27 * (P + C * m ^ 2) ≤ 2 * m ^ 3 + 27 * q) :
      (η R.Î (d + s) t).ncard ^ 27 * 2 ^ (27 * C * m ^ 2) ≤ 2 ^ (2 * m ^ 3) := by
    apply (ᾮ _ (ᾲ (ō R.Ì t) 27)).trans
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ (q * 27)) _ (by positivity)
    calc Ὦ Ὃ t 0 (ὤ R.Ì) ^ 27 * 2 ^ (27 * C * m ^ 2) * 2 ^ (q * 27)
        = (2 ^ q * Ὦ Ὃ t 0 (ὤ R.Ì)) ^ 27 * 2 ^ (27 * C * m ^ 2) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (2 ^ P) ^ 27 * 2 ^ (27 * C * m ^ 2) := ᾮ _ (ᾲ Y 27)
      _ = 2 ^ (P * 27 + 27 * C * m ^ 2) := by rw [← pow_mul, ← Ή]
      _ ≤ 2 ^ (2 * m ^ 3 + q * 27) := ᾱ (by decide) (by linarith only [Z])
      _ = _ := Ή ..
  by_cases o : 2 * d ≤ m ∨ 100 * t ≤ m
  · have b := Ĳ Ὃ (ά (ᾙ d s)) (λ _ _ y => y.Ç) (J := 0) (L := 0) (K := 0)
      (Ᾱ _) g (λ i _ x y hy => (ἰ R i hy).2.2) (by simp) (λ i _ x => cap i x) (by simp) (by simp) (ὤ R.Ì)
    have z : 8 * (s + t) * d ^ 2 ≤ m ^ 3 := by
      rcases o with h | h
      · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show d ≤ s + t by omega)
        have hm' : m = d + (d + w) := by omega
        rw [hm']; nlinarith only [hw, Ᾱ (w ^ 3), Ᾱ (w ^ 2 * d), Ᾱ (w * d ^ 2)]
      · have := ᾰ (show 8 * (s + t) ≤ m by dsimp [A] at p; omega) (ᾲ (show d ≤ m by omega) 2)
        nlinarith only [this]
    have n := ᾮ (m ^ 2) p
    have e := H 0 (Ᾱ _)
    exact a b (by nlinarith only [e, z, n, Ᾱ (m ^ 2)])
  · let J := m / 100
    have E : J ≤ t := by omega
    have Q : ∀ j < K, (f^[j]) B < J := λ j X =>
      (Function.monotone_iterate_of_id_le (λ x => by dsimp [f]; nlinarith only [Ᾱ (A * x), Ᾱ B]) X.le B).trans_lt (by dsimp [J]; omega)
    have b := Ĳ Ὃ (ά (ᾙ d s)) (λ _ _ y => y.Ç) (J := J) (L := d ^ 2 / 4) (K := K)
      E g (λ i _ x y hy => (ἰ R i hy).2.2) (λ i _ x y hy => (ἰ R i hy).2.1) (λ i _ x => cap i x)
      (λ i F x => (Ἐ R x (by dsimp [A] at p; omega) (by dsimp [A] at p; omega) (by dsimp [J] at F; omega)).trans
        (ᾱ (by decide) (G i x))) Q (ὤ R.Ì)
    have z : 27 * (s + t) * d ^ 2 ≤ 4 * m ^ 3 := by
      have hm' : m = d + (s + t) := by omega
      rw [hm']; zify
      nlinarith only [mul_nonneg (sq_nonneg ((d : ℤ) - 2 * ((s : ℤ) + t))) (show 0 ≤ 4 * (d : ℤ) + ((s : ℤ) + t) by positivity)]
    have T : m ^ 2 ≤ 32 * (d ^ 2 / 4) := by
      have r := ᾰ (show m ≤ 2 * d by omega) (show m ≤ 2 * d by omega)
      have u := ᾰ (show 4 ≤ d by omega) (show 4 ≤ d by omega)
      have v : d ^ 2 ≤ 4 * (d ^ 2 / 4) + 3 := by omega
      nlinarith only [r, u, v]
    have U := ᾯ (B + A + C + 2) T
    have e := H J (by omega)
    exact a b (by dsimp [K, D] at *; nlinarith only [e, z, U])
def Ἓ (d s : ℕ) : Set Ὄ := Set.range (λ R : ᾅ d s => ῇ _ R.Î)
lemma ú (d s : ℕ) :
    Ἓ d s ⊆ Set.range (λ u : P d s => ῇ (ᾤ ᾚ) (ῃ (Ἠ u))) := by
  rintro _ ⟨R, rfl⟩
  have b (x : R.Æ.ker) : x * x = 1 := ᾨ (by
    have h : x.1 * x.1 ∈ ζ R.Î := ῐ (Or.inl ⟨⟨x.1, R.Å ▸ x.2⟩, rfl⟩)
    rwa [R.Ä] at h)
  have a : R.Æ.ker ≤ center R.Î := λ u f => ῖ λ y => by
    have h : ⁅u, y⁆ ∈ ζ R.Î := ῐ (Or.inr ⟨(⟨u, R.Å ▸ f⟩, y), rfl⟩)
    rw [R.Ä] at h; exact (Ὶ.mp h).symm
  obtain ⟨e⟩ := Ü b (R.Å ▸ R.Ê)
  obtain ⟨u, ⟨c⟩⟩ := ŭ R.Æ R.Í a e
  exact ⟨u, Quotient.sound ⟨(inducedFunctor FiniteGrp.toGrp).preimageIso c.toGrpIso⟩⟩
lemma ĳ (d s : ℕ) : (Ἓ d s).Finite := (Set.finite_range _).subset (ú d s)
lemma ŀ (d s : ℕ) : (Ἓ d s).ncard ≤ 2 ^ (s * (d * (d + 1) / 2)) := by
  have a : (Ἓ d s).ncard ≤ card (P d s) :=
    (Set.ncard_le_ncard (ú d s) (Set.finite_range _)).trans
      (by rw [← Set.image_univ]; exact (Set.ncard_image_le (s := Set.univ)).trans (by rw [Set.ncard_univ]))
  rw [Nat.card_fun, Nat.card_fun, ᾶ, ᾷ, ← pow_mul] at a
  rwa [show card (ᾂ d) = d * (d + 1) / 2 by simp only [ᾂ, Nat.card_sum, Ņ, ᾷ, ś]] at a
lemma ĝ (Q : Type) [ᾟ Q] [ᾞ Q] {m } (a : card Q = 2 ^ m) (t : ℕ) :
    (η Q m t).Finite := by
  exact (Ἥ ό Ὃ t 0 (ὤ a)).finite_toSet.subset (by rintro _ ⟨G, hG, ⟨f, hf, hk⟩, rfl⟩; exact ὦ t (ὤ a) hG f hf hk)
lemma ὒ {Q Q' : ᾚ} (h : ῇ (ᾤ ᾚ) Q = ῇ _ Q')
    (m t : ℕ) : η Q m t ⊆ η Q' m t := by
  obtain ⟨e⟩ := Quotient.exact h
  let i := ((inducedFunctor FiniteGrp.toGrp).mapIso e).groupIsoToMulEquiv
  rintro _ ⟨G, hG, ⟨f, hf, hk⟩, rfl⟩
  exact ⟨G, hG, ⟨i.toMonoidHom.comp f, i.surjective.comp hf, λ x a => hk (i.injective ((a).trans i.map_one.symm))⟩, rfl⟩
def ὓ {d s : ℕ} (z : Ἓ d s) : ᾅ d s := z.2.choose
def ὧ (d s t : ℕ) : Set Ὄ := ⋃ z : Ἓ d s, η (ὓ z).Î (d + s) t
lemma Ŧ (d s t : ℕ) : (ὧ d s t).Finite := by
  let := (ĳ d s).to_subtype
  exact Set.finite_iUnion λ z => ĝ _ (ὓ z).Ì t
def Ρ (m S : ℕ) : Set Ὄ :=
  {z | ∃ G : ᾚ, card G = 2 ^ m ∧ card (Ἂ (G ⧸ ζ G)) ≤ 2 ^ S ∧ ῇ _ G = z}
abbrev Ἔ (m S : ℕ) := {z : Fin (m + 1) × Fin (m + 1) // z.1.1 + z.2.1 ≤ m ∧ z.2.1 ≤ S}
lemma ő (m S : ℕ) :
    Ρ m S ⊆ ⋃ k : Ἔ m S, ὧ k.1.1.1 k.1.2.1 (m - (k.1.1.1 + k.1.2.1)) := by
  rintro _ ⟨G, hG, hS, rfl⟩
  let K := ζ G; let Q := G ⧸ K; let q := mk' K; let π := mk' (Ἂ Q)
  have i := ῗ K; have sπ := ῗ (Ἂ Q)
  have j := IsPGroup.of_card hG; obtain ⟨t, r⟩ := (j.to_subgroup K).exists_card_eq
  have l := j.to_quotient K
  obtain ⟨s, g⟩ := (l.to_subgroup (Ἂ Q)).exists_card_eq
  obtain ⟨d, n⟩ := (l.to_quotient (Ἂ Q)).exists_card_eq
  have a : card Q = 2 ^ (d + s) := by have h := (Ἂ Q).card_eq_card_quotient_mul_card_subgroup; rw [n, g, ← Ή] at h; exact h
  have sum : d + s + t = m := by
    have h := K.card_eq_card_quotient_mul_card_subgroup; change card G = card Q * card K at h
    rw [hG, a, r, ← Ή] at h; exact (Ὰ (by decide) h).symm
  have b (u : Q ⧸ Ἂ Q) : u * u = 1 := by
    obtain ⟨v, rfl⟩ := sπ u; change π v * π v = 1; rw [← Έ]; exact (Ῑ _).mpr (ῐ ⟨v, rfl⟩)
  obtain ⟨e⟩ := Ü b n
  let p := e.toMonoidHom.comp π
  have o : p.ker = Ἂ Q := by
    rw [← Ῐ (Ἂ Q)]; ext x; change e (π x) = 1 ↔ π x = 1; rw [← e.map_one, e.injective.eq_iff]
  have c : ζ Q = ⊥ := (Ę q i).symm.trans ((ῒ _).mpr (Ῐ _).ge)
  let R : ᾅ d s := ⟨ῃ Q, a, p, e.surjective.comp sπ, o, c, g⟩
  have f := (Nat.pow_le_pow_iff_right (by decide)).mp (g ▸ hS)
  let k : Ἔ m S := ⟨(⟨d, by omega⟩, ⟨s, by omega⟩), by dsimp; omega, f⟩
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  change _ ∈ ὧ d s (m - (d + s)); rw [show m - (d + s) = t by omega]
  let z : Ἓ d s := ⟨ῇ _ R.Î, ⟨R, rfl⟩⟩
  exact Set.mem_iUnion.mpr ⟨z, ὒ z.2.choose_spec.symm (d + s) t ⟨G, sum ▸ hG, ⟨q, i, (Ῐ _).le⟩, rfl⟩⟩
lemma ã (G : Type) [ᾟ G] :
    card (Ἂ G) = card (Ἂ (G ⧸ ζ G)) * card (ζ G) := by
  let q := mk' (ζ G)
  rw [← ţ q (ῗ _), ← relIndex_ker, Ῐ,
    ← ᾴ (subgroupOfEquivOfLe (ç G)).toEquiv]
  exact ((ζ G).subgroupOf (Ἂ G)).index_mul_card.symm
def Ἕ (m S : ℕ) :=
  let A : Set (Quotient (ᾤ ᾚ)) := ῇ _ '' {G : ᾚ | card G = 2 ^ m}
  {c : A | let G := c.2.choose; card (Ἂ G) ≤ 2 ^ S * card (ζ G)}
lemma Ł (S : ℕ) : ∀ᶠ m : ℕ in Filter.atTop,
    (4 * (Ἕ m S).ncard) ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3) := by
  obtain ⟨M, w⟩ := ἱ S (S + 2)
  refine Filter.eventually_atTop.mpr ⟨max M 2, λ m y => ?_⟩
  have B := (le_max_left ..).trans y
  have o := (le_max_right ..).trans y
  have e : (Ρ m S).Finite := (Set.finite_iUnion λ _ : Ἔ m S => Ŧ ..).subset (ő m S)
  let := e.to_subtype
  have a : (Ἕ m S).ncard ≤ (Ρ m S).ncard := by
    let inj (c : Ἕ m S) : Ρ m S := by
      let G := c.1.2.choose; have x := c.1.2.choose_spec; have h : card (Ἂ G) ≤ 2 ^ S * card (ζ G) := c.2; rw [ã] at h
      exact ⟨c.1.1, G, x.1, Nat.le_of_mul_le_mul_right h card_pos, x.2⟩
    simpa only [ᾼ] using ᾳ inj (λ _ _ he => ᾨ (ᾨ (Subtype.mk.inj he)))
  let I := Ἔ m S
  let f (k : I) := (ὧ k.1.1.1 k.1.2.1 (m - (k.1.1.1 + k.1.2.1))).ncard
  obtain ⟨k, _, l⟩ := Finset.exists_max_image (univ : ᾝ I) f ⟨⟨(0, 0), by simp⟩, mem_univ _⟩
  let d := k.1.1.1; let s := k.1.2.1; let t := m - (d + s)
  have p : card I ≤ 2 ^ (m ^ 2) := by
    have q := ᾳ (ᾩ : I → Fin (m + 1) × Fin (m + 1)) val_injective
    rw [Ά, ᾷ] at q
    have r := ᾰ (Nat.lt_two_pow_self (n := m)) (Nat.lt_two_pow_self (n := m))
    rw [← Ή] at r
    exact (q.trans r).trans (ᾱ (by decide) (by nlinarith only [ᾮ m o]))
  have g : (Ρ m S).ncard ≤ 2 ^ (m ^ 2) * f k := by
    have ᾐ := Finset.sum_le_card_nsmul (univ : ᾝ I) f _ l
    rw [card_univ, ← card_eq_fintype_card, smul_eq_mul] at ᾐ
    exact (((Set.ncard_le_ncard (ő m S) (Set.finite_iUnion λ _ => Ŧ ..)).trans
      (Set.ncard_iUnion_le_of_fintype _)).trans ᾐ).trans (ᾮ _ p)
  let := (ĳ d s).fintype
  by_cases A : Nonempty (Ἓ d s)
  · let b (z : Ἓ d s) := (η (ὓ z).Î (d + s) t).ncard
    obtain ⟨z, _, F⟩ := Finset.exists_max_image (univ : ᾝ (Ἓ d s)) b ⟨A.some, mem_univ _⟩
    have u : f k ≤ 2 ^ (S * m ^ 2) * b z := by
      have ᾐ := Finset.sum_le_card_nsmul (univ : ᾝ (Ἓ d s)) b _ F
      rw [card_univ, Set.fintypeCard_eq_ncard, smul_eq_mul] at ᾐ
      have C : d * (d + 1) / 2 ≤ m ^ 2 := by
        have q := ᾰ (show d ≤ m by have := k.2.1; omega) (show d + 1 ≤ m + 1 by have := k.2.1; omega)
        have r : m * (m + 1) ≤ 2 * m ^ 2 := by nlinarith only [ᾯ m (show 1 ≤ m by omega)]
        omega
      exact ((Set.ncard_iUnion_le_of_fintype _).trans ᾐ).trans
        (ᾮ _ ((ŀ d s).trans (ᾱ (by decide) (ᾰ k.2.2 C))))
    have i : (Ἕ m S).ncard ≤ 2 ^ ((S + 1) * m ^ 2) * b z :=
      (a.trans (g.trans (ᾯ _ u))).trans
        (by rw [← Nat.mul_assoc, ← Ή, show m ^ 2 + S * m ^ 2 = (S + 1) * m ^ 2 by ring])
    have D := w m d s t B (by have := k.2.1; omega) k.2.2 (ὓ z)
    have j : 54 + 9 * m ^ 2 + 27 * (S + 1) * m ^ 2 ≤ 27 * (S + 2) * m ^ 2 := by nlinarith only [ᾰ o o]
    apply (ᾮ _ (ᾲ (ᾯ 4 i) 27)).trans
    calc (4 * (2 ^ ((S + 1) * m ^ 2) * b z)) ^ 27 * 2 ^ (9 * m ^ 2)
        = b z ^ 27 * 2 ^ (54 + 9 * m ^ 2 + 27 * (S + 1) * m ^ 2) := by
          rw [mul_pow, mul_pow, show 4 ^ 27 = 2 ^ 54 by decide, ← pow_mul]
          have : 2 ^ 54 * (2 ^ ((S + 1) * m ^ 2 * 27) * b z ^ 27) * 2 ^ (9 * m ^ 2) =
            b z ^ 27 * (2 ^ 54 * 2 ^ (9 * m ^ 2) * 2 ^ ((S + 1) * m ^ 2 * 27)) := by ring
          rw [this, ← Ή, ← Ή]; congr 2; ring
      _ ≤ b z ^ 27 * 2 ^ (27 * (S + 2) * m ^ 2) := ᾯ _ (ᾱ (by decide) j)
      _ ≤ _ := D
  · have E : f k = 0 := by
      change (ὧ d s t).ncard = 0
      rw [show ὧ d s t = ∅ from Set.iUnion_eq_empty.mpr λ z => False.elim (A ⟨z⟩), Set.ncard_empty]
    have v : (Ἕ m S).ncard = 0 := Nat.eq_zero_of_le_zero (by simpa [E] using a.trans g)
    rw [v]; simp
end
end Z

theorem OMA_E1160_CL1.sol : ∀ᶠ m : ℕ in Filter.atTop,
  let A : Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = 2^m}
  let C : Set A := {c | let G := c.property.choose
    let F := Subgroup.closure (Set.range (fun x : G => x*x))
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    Nat.card F ≤ 2^192000*Nat.card K}
  (4*C.ncard)^27*2^(9*m^2) ≤ 2^(2*m^3) :=
  Z.Ł 192000

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA_E1160_CL1.sol
