import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# From repeated rectangle defects to a dense balanced marking

The first hypothesis counts genuine four-cycles in a dense bipartite graph.
The geometric hypothesis asks for collisions of their barycentric defects.
A pair of averaging arguments first chooses a common defect and then a pivot.
The closing edges of that pivot share vertex potentials, which give the required
path consistency along walks of any length.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

/-- Supersaturation of ordered, nondegenerate bipartite four-cycles.
The two parts can be copies of the same finite set. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X],
    N ≤ Fintype.card X → ∀ E : Finset (X × X),
    μ*(Fintype.card X : ℝ)^2 ≤ E.card →
    κ*(Fintype.card X : ℝ)^4 ≤ (((E ×ˢ E).filter (fun p ↦
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card : ℝ)

/-- A positive proportion of pairs of genuine endpoint rectangles have the
same multiplicative defect. The pair may overlap. This is an incidence
condition on at most eight marked lines. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T : Finset (S × S × S)) (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ),
    ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e∈T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e∈T, c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2) →
    (∀ e∈T, (g (e.1,e.2.2) : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : ℝ²)=(g (e.1,e.2.2) : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²)) →
    μ*(S.card : ℝ)^2 ≤ T.card →
    let E := T.image (fun e ↦ (e.1,e.2.2))
    let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
    let d := fun p : (S × S) × (S × S) ↦ g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
    η*(B.card : ℝ)^2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1=d p.2)).card : ℝ)


theorem row_count {X Y : Type*} (U : Finset X) (V : Finset Y) (P : X → Y → Prop) :
    ((U ×ˢ V).filter (fun p ↦ P p.1 p.2)).card =
      ∑ x ∈ U, (V.filter (P x)).card := by
  classical
  calc
    _ = ∑ p ∈ U ×ˢ V, if P p.1 p.2 then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ U, ∑ y ∈ V, if P x y then 1 else 0 := Finset.sum_product ..
    _ = _ := by simp_rw [← Finset.sum_filter]; simp

theorem large_row {X Y : Type*} (U : Finset X) (V : Finset Y) (P : X → Y → Prop)
    (ne : U.Nonempty) : ∃ x ∈ U,
    ((U ×ˢ V).filter (fun p ↦ P p.1 p.2)).card ≤ U.card*(V.filter (P x)).card := by
  classical
  obtain ⟨x,hx,hm⟩ := U.exists_max_image (fun x ↦ (V.filter (P x)).card) ne
  refine ⟨x,hx,?_⟩
  rw [row_count]
  simpa using (Finset.sum_le_sum (fun y hy ↦ hm y hy))

/-- A large collision probability forces a single large fiber. -/
theorem collision_fiber {X G : Type*} (B : Finset X) (g : X → G) (η : ℝ) (ne : B.Nonempty)
    (count : η*(B.card:ℝ)^2 ≤ (((B ×ˢ B).filter (fun p ↦ g p.1=g p.2)).card:ℝ)) :
    ∃ t, η*(B.card:ℝ) ≤ ((B.filter (fun q ↦ t=g q)).card:ℝ) := by
  classical
  obtain ⟨x,_,ht⟩ := large_row B B (fun x y ↦ g x=g y) ne
  refine ⟨g x,?_⟩
  have h : η*(B.card:ℝ)^2 ≤ (B.card:ℝ)*(B.filter (fun q ↦ g x=g q)).card :=
    count.trans (by exact_mod_cast ht)
  have pos : (0:ℝ)<B.card := by exact_mod_cast Finset.card_pos.mpr ne
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [h, mul_comm (B.card:ℝ) ((B.filter (fun q ↦ g x=g q)).card:ℝ),
    (show η*(B.card:ℝ)^2=η*B.card*B.card by ring)]

/-- Select the most frequent first coordinate of any collection of pairs
in a specified relation. -/
theorem pick_row {X : Type*} (E : Finset X) (P : X → X → Prop) (C : Finset (X × X))
    (sub : ∀ q∈C, q∈E ×ˢ E ∧ P q.1 q.2) (ne : E.Nonempty) :
    ∃ p ∈ E, ∃ A ⊆ E, C.card ≤ E.card*A.card ∧ ∀ e∈A, P p e := by
  classical
  obtain ⟨v,hv,hm⟩ := large_row E E P ne
  refine ⟨v,hv,E.filter (P v),Finset.filter_subset ..,?_,fun _ he ↦ (Finset.mem_filter.mp he).2⟩
  apply le_trans _ hm
  exact Finset.card_le_card (fun q hq ↦ Finset.mem_filter.mpr (sub q hq))


/-- The size of a filtered finite set is independent of its decision procedure. -/
theorem filter_size {X : Type*} (S : Finset X) (P : X → Prop) (d e : DecidablePred P) :
    ((@Finset.filter X P d S).card:ℝ) ≤ (@Finset.filter X P e S).card := by
  have eq : d=e := Subsingleton.elim _ _
  rw [eq]

theorem walk_of_factors {X G I : Type*} [CommGroup G] (T : Finset I) (f z : I → X)
    (a : I → G) (h : X → G) (fac : ∀ e∈T, a e=h (f e)/h (z e))
    (x : X) (i j : G)
    (walk : Relation.EqvGen (fun p q : X × G ↦
      ∃ e∈T, z e=p.1 ∧ f e=q.1 ∧ a e=q.2/p.2) (x,i) (x,j)) : i=j := by
  let R := fun p q : X × G ↦ ∃ e∈T, z e=p.1 ∧ f e=q.1 ∧ a e=q.2/p.2
  have step (p q : X × G) : R p q → p.2/h p.1=q.2/h q.1 := by
    rintro ⟨e,he,hz,hf,ha⟩
    rw [← hz,← hf]
    apply div_eq_div_iff_mul_eq_mul.mpr
    simpa [mul_comm] using div_eq_div_iff_mul_eq_mul.mp ((fac e he).symm.trans ha)
  have inv {p q : X × G} (w : Relation.EqvGen R p q) : p.2/h p.1=q.2/h q.1 := by
    induction w with
    | rel x y e => exact step x y e
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ i j => exact i.trans j
  simpa only [div_left_inj] using inv walk

theorem factor_at {X G : Type*} [CommGroup G] (g : X × X → G) (p e : X × X) (t : G)
    (common : t=g p*g e/(g (p.1,e.2)*g (e.1,p.2))) :
    g e=(t*g (e.1,p.2))/(g p/g (p.1,e.2)) := by
  have prod := eq_div_iff_mul_eq'.mp common
  have h : g e*g p=t*g (e.1,p.2)*g (p.1,e.2) := by
    rw [mul_comm (g e),← prod]
    ac_rfl
  calc
    g e=g e*g p/g p := by simp
    _=_ := by rw [h,div_div_eq_mul_div]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  intro hbox hgeom μ hμ
  obtain ⟨κ,hκ,N₁,boxes⟩ := hbox μ hμ
  obtain ⟨η,hη,N₂,geom⟩ := hgeom μ hμ
  refine ⟨η*κ,mul_pos hη hκ,max 1 (max N₁ N₂),?_⟩
  intro S hN hcap T a b hmark hdense
  obtain ⟨hed,hinj,hpoints,⟨color,hcolor⟩,hbary⟩ := hmark
  let f : S × S × S → S × S := fun e ↦ (e.1,e.2.2)
  have inject : (T:Set (S × S × S)).InjOn f := by
    rintro ⟨x,y,z⟩ he ⟨u,v,w⟩ hf eq
    change (x,z)=(u,w) at eq
    cases eq
    rw [hed.inj₁ he hf]
  let E := T.image f
  have sizeE : E.card=T.card := Finset.card_image_of_injOn inject
  let g (p : S × S) : ℝˣ :=
    if hp : ∃ e∈T, f e=p then a hp.choose else 1
  have agree (e) (he : e∈T) : g (f e)=a e := by
    have hp : ∃ q∈T, f q=f e := ⟨e,he,rfl⟩
    unfold g
    rw [dif_pos hp,inject hp.choose_spec.1 he hp.choose_spec.2]
  let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
  let d := fun p : (S × S) × (S × S) ↦ g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
  have hs₁ : N₁ ≤ S.card := by omega
  have hs₂ : N₂ ≤ S.card := by omega
  have npos : (0:ℝ)<S.card := by exact_mod_cast (show 0<S.card by omega)
  have raw : κ*(S.card:ℝ)^4 ≤ B.card := by
    have lower := boxes S (by simpa using hs₁) E (by simpa [sizeE] using hdense)
    rw [Fintype.card_coe] at lower
    apply lower.trans
    exact_mod_cast Finset.card_le_card (fun q hq ↦ Finset.mem_filter.mpr (Finset.mem_filter.mp hq))
  have positive : 0 < (B.card:ℝ) := lt_of_lt_of_le (mul_pos hκ (pow_pos npos 4)) raw
  have col : η*(B.card:ℝ)^2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1=d p.2)).card:ℝ) :=
    geom S hs₂ hcap T g b hed hinj hpoints ⟨color,hcolor⟩ (by
      intro e he
      change (g (f e):ℝ)+(b e:ℝ)=1 ∧ _
      simpa only [show g (e.1,e.2.2)=a e from agree e he,agree e he] using hbary e he) hdense
  obtain ⟨t,ht⟩ := collision_fiber B d η (Finset.card_pos.mp (by exact_mod_cast positive)) (col.trans (filter_size _ _ _ _))
  let C := B.filter (fun q ↦ t=d q)
  have inEC : C ⊆ E ×ˢ E := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have neE : E.Nonempty := by
    apply Finset.card_pos.mp
    rw [sizeE]
    exact_mod_cast (lt_of_lt_of_le (mul_pos hμ (pow_pos npos 2)) hdense)
  obtain ⟨p,_,A,sub,many,closed⟩ := pick_row E (fun p e ↦ (p,e)∈C) C (fun _ h ↦ ⟨inEC h,h⟩) neE
  have upper : (E.card:ℝ) ≤ (S.card:ℝ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod,sq] using Finset.card_le_univ E :
      E.card ≤ S.card^2)
  have large : η*κ*(S.card:ℝ)^2 ≤ A.card := by
    apply (mul_le_mul_iff_right₀ (pow_pos npos 2)).mp
    calc
      (S.card:ℝ)^2*(η*κ*S.card^2) = η*(κ*S.card^4) := by ring
      _ ≤ η*(B.card:ℝ) := mul_le_mul_of_nonneg_left raw hη.le
      _ ≤ (C.card:ℝ) := ht.trans (filter_size _ _ _ _)
      _ ≤ (E.card:ℝ)*A.card := by exact_mod_cast many
      _ ≤ _ := mul_le_mul_of_nonneg_right upper (by positivity)
  let T' := T.filter (fun e ↦ f e∈A)
  have imageEq : T'.image f=A := by
    ext q
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp he).2
    · intro h
      obtain ⟨e,he,qeq⟩ := Finset.mem_image.mp (sub h)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,qeq ▸ h⟩,qeq⟩
  have sizeT : A.card ≤ T'.card := imageEq ▸ Finset.card_image_le
  refine ⟨T',Finset.filter_subset ..,large.trans (by exact_mod_cast sizeT),?_⟩
  let l (x : S) := t*g (x,p.2)
  let r (z : S) := g p/g (p.1,z)
  let h (x : ℝ²) : ℝˣ := if hx : x∈S then
    if color x=0 then l ⟨x,hx⟩ else r ⟨x,hx⟩ else 1
  apply walk_of_factors T' (fun e ↦ (e.1:ℝ²)) (fun e ↦ (e.2.2:ℝ²)) a h
  intro e he
  obtain ⟨heT,heA⟩ := Finset.mem_filter.mp he
  have val := factor_at g p (f e) t (Finset.mem_filter.mp (closed _ heA)).2
  rw [← agree e heT]
  simpa [h,l,r,(hcolor e heT).1,(hcolor e heT).2.2,f] using val

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
