import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
-- Credit: @sabinad2016
/-! Choose the leftmost complete viewpoint column and move it to infinity. The remaining
viewpoints are all strictly right of the witnesses, regardless of their original side.
The three removed viewpoints become rich parallel pencils, and radial multiplicities at
all remaining viewpoints are preserved. The two residual statements concern simultaneous
color selection and a one-sided incidence bound with a monochromatic parallel frame. -/

namespace ExteriorChart101
open Finset
open scoped Classical

theorem exact_fiber {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (S : Finset α) (f : α → β) (g : γ → δ) (φ : α → γ) (τ : β → δ)
    (φ_inj : Set.InjOn φ (S : Set α)) (τ_inj : Function.Injective τ)
    (compat : ∀ x ∈ S, g (φ x) = τ (f x)) (t : β) :
    ((S.image φ).filter (fun z => g z = τ t)).card = (S.filter (fun z => f z = t)).card := by
  classical
  have u : (S.image φ).filter (fun z => g z = τ t) = (S.filter (fun z => f z = t)).image φ := by
    ext z
    constructor
    · intro hz
      obtain ⟨hi,eq⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem φ (mem_filter.mpr ⟨hx,τ_inj ((compat x hx).symm.trans eq)⟩)
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem φ hi,by rw [compat x hi,eq]⟩
  rw [u,card_image_of_injOn (φ_inj.mono (filter_subset _ _))]

/-- Multiplicities of all observed values are unchanged by simultaneous injections of observations
and of their labels. Only injectivity on the observed points is needed. -/
theorem histogram {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (S : Finset α) (f : α → β) (g : γ → δ) (φ : α → γ) (τ : β → δ)
    (φ_inj : Set.InjOn φ (S : Set α)) (τ_inj : Function.Injective τ)
    (compat : ∀ x ∈ S, g (φ x) = τ (f x)) (k : ℕ) :
    (((S.image φ).image g).filter (fun t => k ≤ ((S.image φ).filter (fun z => g z = t)).card)).card =
      ((S.image f).filter (fun t => k ≤ (S.filter (fun z => f z = t)).card)).card := by
  classical
  have support : (S.image φ).image g = (S.image f).image τ := by
    ext t
    constructor
    · rintro ht
      obtain ⟨_,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rw [compat x hx]
      exact mem_image_of_mem τ (mem_image_of_mem f hx)
    · rintro ht
      obtain ⟨_,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rw [← compat x hx]
      exact mem_image_of_mem g (mem_image_of_mem φ hx)
  have count := exact_fiber S f g φ τ φ_inj τ_inj compat
  rw [support]
  have u : ((S.image f).image τ).filter (fun t => k ≤ ((S.image φ).filter (fun z => g z = t)).card) =
      ((S.image f).filter (fun t => k ≤ (S.filter (fun z => f z = t)).card)).image τ := by
    ext t
    constructor
    · intro ht
      obtain ⟨hi,le⟩ := mem_filter.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem τ (mem_filter.mpr ⟨hx,by rwa [count x] at le⟩)
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hi,le⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem τ hi,by rwa [count x]⟩
  rw [u,card_image_of_injective _ τ_inj]

theorem fiber_le {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (φ : α → β)
    (P : β → Prop) (Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ S, P (φ a) → Q a) : ((S.image φ).filter P).card ≤ (S.filter Q).card := by
  classical
  apply (card_le_card (t := (S.filter Q).image φ) _).trans card_image_le
  intro y hy
  obtain ⟨hi,py⟩ := mem_filter.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem φ (mem_filter.mpr ⟨ha,h a ha py⟩)

theorem x_injective (h : ℝ) : Function.Injective (fun x : ℝ => 1/(x-h)) := by
  intro x y eq
  simp only [one_div,inv_inj] at eq
  linarith

theorem chart_injective (h : ℝ) {S : Finset (ℝ × ℝ)} (finite : ∀ p ∈ S, p.1 ≠ h) :
    Set.InjOn (fun p : ℝ × ℝ => (1/(p.1-h),p.2/(p.1-h))) (S : Set _) := by
  intro p hp q hq eq
  have x := x_injective h (congrArg Prod.fst eq)
  have ep := congrArg Prod.snd eq
  change p.2/(p.1-h) = q.2/(q.1-h) at ep
  rw [← x] at ep
  exact Prod.ext x ((div_left_inj' (sub_ne_zero.mpr (finite p hp))).mp ep)

/-- From a surviving viewpoint, transforming the observations acts on the slope values
by an invertible affine map which depends only on the viewpoint. -/
theorem radial_identity (px py qx qy h : ℝ) (pp : px ≠ h) (qq : qx ≠ h) (ne : px ≠ qx) :
    (py/(px-h) - qy/(qx-h)) / (1/(px-h)-1/(qx-h)) = qy-(qx-h)*((py-qy)/(px-qx)) := by
  have d : 1/(px-h)-1/(qx-h) ≠ 0 := sub_ne_zero.mpr ((x_injective h).ne ne)
  apply (div_eq_iff d).mpr
  field_simp [sub_ne_zero.mpr pp,sub_ne_zero.mpr qq,sub_ne_zero.mpr ne]
  ring

/-- At the base column the radial slope becomes the intercept in a fixed parallel pencil. -/
theorem parallel_identity (x y h s : ℝ) : y/(x-h) - s*(1/(x-h)) = (y-s)/(x-h) := by
  simp only [div_eq_mul_inv,one_mul]; ring

/-- Choosing the leftmost marked column places every remaining viewpoint strictly to the
right of every exterior witness, including witnesses on the opposite side before the chart. -/
theorem one_sided (x q h a b : ℝ) (ah : a ≤ h) (hq : h < q) (qb : q ≤ b)
    (out : x ∉ Set.Icc a b) : 1/(x-h) < 1/(q-h) := by
  by_cases left : x < h
  · exact (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr left)).trans
      (div_pos zero_lt_one (sub_pos.mpr hq))
  · have bx : b < x := lt_of_not_ge (fun hxb => out ⟨ah.trans (le_of_not_gt left),hxb⟩)
    have qp := sub_pos.mpr hq
    have xp : 0 < x-h := by linarith
    apply (div_lt_div_iff₀ xp qp).mpr
    linarith

end ExteriorChart101
namespace ExteriorChart101
open Finset
open scoped Classical

/-- In an extremal counterexample, send the leftmost full column to infinity. All three
of its points become rich parallel directions. Every other triple column, the radial
multiplicities at its members, both line caps, and strict one-sidedness are retained. -/
theorem normalize (A B : Finset (ℝ × ℝ)) (a b h : ℝ)
    (ins : ∀ q ∈ A, q.1 ∈ Set.Icc a b) (out : ∀ p ∈ B, p.1 ∉ Set.Icc a b)
    (triple : ∀ x ∈ A.image Prod.fst, (A.filter (fun q => q.1=x)).card=3)
    (vertical : ∀ x : ℝ, ((A ∪ B).filter (fun q => q.1=x)).card ≤ 3)
    (graphs : ∀ m t : ℝ, ((A ∪ B).filter (fun p => p.2=m*p.1+t)).card ≤ 4)
    (base : h ∈ A.image Prod.fst) (smallest : ∀ x ∈ A.image Prod.fst, h ≤ x) (d : ℝ)
    (rich : ∀ q ∈ A, let f := fun p : ℝ × ℝ => (p.2-q.2)/(p.1-q.1)
      d < (((B.image f).filter (fun z => 3 ≤ (B.filter (fun p => f p=z)).card)).card : ℝ)) :
    let r := fun (W : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) => ((W.image f).filter
      (fun z => 3 ≤ (W.filter (fun p => f p=z)).card)).card
    ∃ C D : Finset (ℝ × ℝ), ∃ t : Fin 3 → ℝ, Function.Injective t ∧
      (C ∪ D).card ≤ (A ∪ B).card ∧ (C.image Prod.fst).card+1=(A.image Prod.fst).card ∧
      (∀ x ∈ C.image Prod.fst, (C.filter (fun q => q.1=x)).card=3) ∧
      (∀ p ∈ D, ∀ q ∈ C, p.1 < q.1) ∧
      (∀ x : ℝ, ((C ∪ D).filter (fun q => q.1=x)).card ≤ 3) ∧
      (∀ m t : ℝ, ((C ∪ D).filter (fun p => p.2=m*p.1+t)).card ≤ 4) ∧
      (∀ i b, ((C ∪ D).filter (fun p => p.2=t i*p.1+b)).card ≤ 3) ∧
      (∀ q ∈ C, d < r D (fun p => (p.2-q.2)/(p.1-q.1))) ∧
      ∀ i, d < r D (fun p => p.2 - t i*p.1) := by
  classical
  intro r
  let ψ (x : ℝ) := 1/(x-h)
  let φ (p : ℝ × ℝ) : ℝ × ℝ := (ψ p.1,p.2/(p.1-h))
  let A₀ := A.filter (fun p => p.1 ≠ h)
  let C := A₀.image φ
  let D := B.image φ
  let S := A₀ ∪ B
  have subset : S ⊆ A ∪ B := union_subset (fun x hx => mem_union_left _ (mem_filter.mp hx).1)
    (subset_union_right (s₁:=A) (s₂:=B))
  obtain ⟨w,wa,wx⟩ := mem_image.mp base
  have hi : h ∈ Set.Icc a b := wx ▸ ins w wa
  have finiteB (p) (hp : p ∈ B) : p.1 ≠ h := fun eq => out p hp (eq.symm ▸ hi)
  have finiteS (p) (hp : p ∈ S) : p.1 ≠ h := (mem_union.mp hp).elim
    (fun h => (mem_filter.mp h).2) (finiteB p)
  have φB : Set.InjOn φ (B : Set _) := chart_injective h finiteB
  have φA : Set.InjOn φ (A₀ : Set _) := chart_injective h (fun p hp => (mem_filter.mp hp).2)
  have ψj : Function.Injective ψ := x_injective h
  have unions : C ∪ D = S.image φ := (image_union ..).symm
  let T := A.filter (fun p => p.1=h)
  have tc : T.card=3 := triple h base
  let e : Fin 3 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using tc)).symm
  let t (i : Fin 3) := (e i).val.2
  have et (i : Fin 3) := mem_filter.mp (e i).property
  have tj : Function.Injective t := by
    intro i j eq
    exact e.injective (Subtype.ext (Prod.ext ((et i).2.trans (et j).2.symm) eq))
  have ccols : C.image Prod.fst = ((A.image Prod.fst).erase h).image ψ := by
    ext x
    constructor
    · intro hx
      obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      obtain ⟨ha,ne⟩ := mem_filter.mp hp
      exact mem_image_of_mem ψ (mem_erase.mpr ⟨ne,mem_image_of_mem Prod.fst ha⟩)
    · intro hx
      obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨ne,inA⟩ := mem_erase.mp hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp inA
      exact mem_image_of_mem Prod.fst (mem_image_of_mem φ (mem_filter.mpr ⟨hp,ne⟩))
  have pull (m v : ℝ) : ((S.image φ).filter (fun p => p.2=m*p.1+v)).card ≤
      (S.filter (fun p => p.2=v*p.1+(m-v*h))).card := by
    apply fiber_le S φ
    intro p hp eq
    change p.2/(p.1-h)=m*(1/(p.1-h))+v at eq
    field_simp [sub_ne_zero.mpr (finiteS p hp)] at eq
    linarith
  refine ⟨C,D,t,tj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [unions]
    exact card_image_le.trans (card_le_card subset)
  · rw [ccols,card_image_of_injective _ ψj,card_erase_add_one base]
  · intro z hz
    rw [ccols] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,xc⟩ := mem_erase.mp hx
    rw [show C = A₀.image φ from rfl,exact_fiber A₀ Prod.fst Prod.fst φ ψ φA ψj (fun _ _ => rfl)]
    have eq : A₀.filter (fun p => p.1=x) = A.filter (fun p => p.1=x) := by
      ext p
      simp only [A₀,mem_filter]
      constructor
      · exact fun z => ⟨z.1.1,z.2⟩
      · exact fun z => ⟨⟨z.1,z.2.symm ▸ ne⟩,z.2⟩
    rw [eq]; exact triple x xc
  · intro p hp q hq
    obtain ⟨p,pb,rfl⟩ := mem_image.mp hp
    obtain ⟨q,qa,rfl⟩ := mem_image.mp hq
    obtain ⟨inA,ne⟩ := mem_filter.mp qa
    exact one_sided _ _ _ _ _ hi.1 ((smallest _ (mem_image_of_mem Prod.fst inA)).lt_of_ne ne.symm)
      (ins q inA).2 (out p pb)
  · intro x
    rw [unions]
    let z := 1/x+h
    have zx : ψ z = x := by simp [ψ,z,one_div]
    refine (fiber_le S φ (fun p => p.1=x) (fun p => p.1=z) (fun p _ e => ψj (e.trans zx.symm))).trans ?_
    exact (card_le_card (filter_subset_filter _ subset)).trans (vertical z)
  · intro m v
    rw [unions]
    exact (pull m v).trans ((card_le_card (filter_subset_filter _ subset)).trans (graphs _ _))
  · intro i v
    rw [unions]
    apply (pull (t i) v).trans
    let q := (e i).val
    let L := (A ∪ B).filter (fun p => p.2=v*p.1+(t i-v*h))
    have qi : q ∈ L := by
      refine mem_filter.mpr ⟨mem_union_left _ (et i).1,?_⟩
      change q.2 = v*q.1+(q.2-v*h)
      rw [show q.1=h from (et i).2]
      ring
    have inc : S.filter (fun p => p.2=v*p.1+(t i-v*h)) ⊆ L.erase q := by
      intro p hp
      obtain ⟨ps,eq⟩ := mem_filter.mp hp
      refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨subset ps,eq⟩⟩
      intro same
      exact finiteS p ps ((congrArg Prod.fst same).trans (et i).2)
    have c := card_le_card inc
    have ecard := card_erase_add_one qi
    have four : L.card ≤ 4 := graphs _ _
    omega
  · intro q hq
    obtain ⟨q,qa,rfl⟩ := mem_image.mp hq
    obtain ⟨aq,qn⟩ := mem_filter.mp qa
    let f (p : ℝ × ℝ) := (p.2-q.2)/(p.1-q.1)
    let g (p : ℝ × ℝ) := (p.2-(φ q).2)/(p.1-(φ q).1)
    let τ (m : ℝ) := q.2-(q.1-h)*m
    have τj : Function.Injective τ := by
      intro x y e
      apply (mul_right_inj' (sub_ne_zero.mpr qn)).mp
      change q.2-(q.1-h)*x=q.2-(q.1-h)*y at e
      linarith
    have compat (p) (pb : p ∈ B) : g (φ p) = τ (f p) :=
      radial_identity _ _ _ _ _ (finiteB p pb) qn (fun he => out p pb (he.symm ▸ ins q aq))
    change d < (((((B.image φ).image g).filter (fun z => 3 ≤ ((B.image φ).filter (fun p => g p=z)).card)).card : ℕ) : ℝ)
    rw [histogram B f g φ τ φB τj compat]
    exact rich q aq
  · intro i
    let q := (e i).val
    let f (p : ℝ × ℝ) := (p.2-q.2)/(p.1-q.1)
    let g (p : ℝ × ℝ) := p.2 - t i*p.1
    have compat (p) (_ : p ∈ B) : g (φ p) = id (f p) := by
      change p.2/(p.1-h)-q.2*(1/(p.1-h))=(p.2-q.2)/(p.1-q.1)
      rw [show q.1=h from (et i).2]
      exact parallel_identity ..
    change d < (((((B.image φ).image g).filter (fun z => 3 ≤ ((B.image φ).filter (fun p => g p=z)).card)).card : ℕ) : ℝ)
    rw [histogram B f g φ id φB Function.injective_id compat]
    exact rich q (et i).1
end ExteriorChart101
namespace OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R2
open scoped Classical
/-- Color the witnesses in three colors. Preserve many whole viewpoint columns whose three
members see many rainbow triples, while a distinct prescribed color has many monochromatic
triple fibers in each of the three parallel directions. -/
def H1 : Prop :=
  let r := fun (B : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) => ((B.image f).filter
    (fun x => 3 ≤ (B.filter (fun p => f p=x)).card)).card
  let w := fun (B : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → Fin 3) => ((B.image f).filter
    (fun x => ∀ i, ∃ p ∈ B, f p=x ∧ χ p=i)).card
  let slope := fun (q p : ℝ × ℝ) => (p.2-q.2)/(p.1-q.1)
  let proj := fun (t : ℝ) (p : ℝ × ℝ) => p.2-t*p.1
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (A B : Finset (ℝ × ℝ)) (t : Fin 3 → ℝ), (A ∪ B).card ≤ n →
    (∀ x ∈ A.image Prod.fst, (A.filter (fun p => p.1=x)).card=3) → ε*n < (A.image Prod.fst).card →
    (∀ q ∈ A, ε*n < r B (slope q)) → (∀ i, ε*n < r B (proj (t i))) →
    ∃ E ⊆ A, ∃ χ : ℝ × ℝ → Fin 3, δ*n < (E.image Prod.fst).card ∧
      (∀ x ∈ E.image Prod.fst, (E.filter (fun p => p.1=x)).card=3) ∧
      (∀ q ∈ E, δ*n < w B (slope q) χ) ∧ ∀ i, δ*n < r (B.filter (fun p => χ p=i)) (proj (t i))

/-- A one-sided visibility estimate with a colored frame at infinity. All witnesses are
strictly left of all viewpoints. Three distinct directions each have many monochromatic
triple fibers of their assigned color, whereas the finite viewpoints require rainbow triples. -/
def H2 : Prop :=
  let r := fun (B : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) => ((B.image f).filter
    (fun x => 3 ≤ (B.filter (fun p => f p=x)).card)).card
  let w := fun (B : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → Fin 3) => ((B.image f).filter
    (fun x => ∀ i, ∃ p ∈ B, f p=x ∧ χ p=i)).card
  let slope := fun (q p : ℝ × ℝ) => (p.2-q.2)/(p.1-q.1)
  let proj := fun (t : ℝ) (p : ℝ × ℝ) => p.2-t*p.1
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (E B : Finset (ℝ × ℝ))
    (t : Fin 3 → ℝ) (χ : ℝ × ℝ → Fin 3), Function.Injective t → (E ∪ B).card ≤ n →
    (∀ p ∈ B, ∀ q ∈ E, p.1 < q.1) → (∀ x ∈ E.image Prod.fst, (E.filter (fun p => p.1=x)).card=3) →
    (∀ x : ℝ, ((E ∪ B).filter (fun p => p.1=x)).card ≤ 3) →
    (∀ m b : ℝ, ((E ∪ B).filter (fun p => p.2=m*p.1+b)).card ≤ 4) →
    (∀ i b, ((E ∪ B).filter (fun p => p.2=t i*p.1+b)).card ≤ 3) →
    (∀ i, δ*n < r (B.filter (fun p => χ p=i)) (proj (t i))) →
    (∀ q ∈ E, δ*n < w B (slope q) χ) → ((E.image Prod.fst).card : ℝ) ≤ δ*n

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2.H2 := by
  classical
  intro coloring sparse ε ep
  obtain ⟨δ,dp,N,colors⟩ := coloring (ε/2) (half_pos ep)
  obtain ⟨M,bound⟩ := sparse δ dp
  obtain ⟨K,large⟩ := exists_nat_gt (2/ε)
  refine ⟨max K (max N M),?_⟩
  intro n nbig A B a b ab size inside outside triples vertical graphs many
  by_contra! rich
  have hk : K ≤ n := (le_max_left _ _).trans nbig
  have hn : N ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans nbig)
  have hm : M ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans nbig)
  have nreal : (K : ℝ) ≤ n := by exact_mod_cast hk
  have two := (div_lt_iff₀ ep).mp (large.trans_le nreal)
  have nonneg : 0 ≤ ε*(n:ℝ) := mul_nonneg ep.le (Nat.cast_nonneg _)
  have positive : 0 < (A.image Prod.fst).card := by exact_mod_cast nonneg.trans_lt many
  let h := (A.image Prod.fst).min' (Finset.card_pos.mp positive)
  obtain ⟨C,D,t,tj,cd,cols,tr,separated,vc,gc,framecap,rad,par⟩ := ExteriorChart101.normalize A B a b h
    inside outside triples vertical graphs (Finset.min'_mem _ _) (fun x hx => Finset.min'_le _ x hx)
    (ε*n) (fun q hq => lt_of_not_ge (rich q hq))
  have colsr : ((C.image Prod.fst).card : ℝ)+1=(A.image Prod.fst).card := by exact_mod_cast cols
  have half : ε/2*n < ε*n := by linarith
  obtain ⟨E,es,χ,ec,et,er,ef⟩ := colors n hn C D t (cd.trans size) tr (by linarith)
    (fun q hq => half.trans (rad q hq)) (fun i => half.trans (par i))
  have sub : E ∪ D ⊆ C ∪ D := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (fun h => Finset.mem_union_left _ (es h))
      (fun h => Finset.mem_union_right _ h)
  have contradiction := bound n hm E D t χ tj ((Finset.card_le_card sub).trans (cd.trans size))
    (fun p hp q hq => separated p hp q (es hq)) et
    (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (vc x))
    (fun m b => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (gc m b))
    (fun i b => (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (framecap i b)) ef er
  exact (not_lt_of_ge contradiction) ec

end OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R2_H2_R2
