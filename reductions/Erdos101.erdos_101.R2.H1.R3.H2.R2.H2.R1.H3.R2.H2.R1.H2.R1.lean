import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1
import Mathlib

/-! The interior obligation from #73311 suffices for the exterior obligation.
The middle point of each exterior record occupies one of two roles. Keep the
larger class and cyclically rotate every record once or twice. The retained
density is at least half. The ordered six-point product survives relabeling. -/

-- Credit: @pmaster
-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

/-- The previously posed interior obligation in #73311. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ A : Finset (S × S × S), ExplicitDisjoint A → δ * (S.card : ℝ)^2 ≤ A.card →
    (A : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e ∈ A, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : S → Fin 3, ∀ e ∈ A, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ A, ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a+b=1 ∧
      a • (e.1 : ℝ²) + b • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) →
    let p := fun s : S => (s : ℝ²) 0
    (∀ e ∈ A, (p e.2.2 - p e.1) * (p e.2.2 - p e.2.1) < 0) →
    ∃ U ⊆ A, η * (S.card : ℝ)^2 ≤ U.card ∧
    ∀ F : Finset (Fin 6 → S), (∀ f ∈ F, (f 0,f 1,f 5) ∈ U ∧ (f 0,f 4,f 2) ∈ U ∧
      (f 3,f 1,f 2) ∈ U ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) →
      (F : Set (Fin 6 → S)).Pairwise (fun f g => ∀ i j, f i ≠ g j) →
      (F : Set (Fin 6 → S)).InjOn (fun f : Fin 6 → S =>
      ((p (f 4) - p (f 2)) / (p (f 4) - p (f 0))) *
      ((p (f 5) - p (f 0)) / (p (f 1) - p (f 5))) /
      ((p (f 2) - p (f 3)) / (p (f 1) - p (f 3)))) → F.card ≤ k

/-- Cyclically relabel an arbitrary family of colored records and its six-point packings. -/
def H2 : Prop :=
  ∀ (V : Type) (A : Finset (V × V × V)) (p : V → ℝ) (k : ℕ),
    let bounded := fun (B : Finset (V × V × V)) =>
      ∀ F : Finset (Fin 6 → V),
        (∀ f ∈ F, (f 0,f 1,f 5) ∈ B ∧ (f 0,f 4,f 2) ∈ B ∧ (f 3,f 1,f 2) ∈ B ∧
          f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) →
        (F : Set (Fin 6 → V)).Pairwise (fun f g => ∀ i j, f i ≠ g j) →
        (F : Set (Fin 6 → V)).InjOn (fun f =>
          ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) * ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) /
          ((p (f 2)-p (f 3))/(p (f 1)-p (f 3)))) → F.card ≤ k
    bounded (A.map ⟨fun e : V × V × V => (e.2.1,e.2.2,e.1),
      fun _ _ h => congrArg (fun e : V × V × V => (e.2.2,e.1,e.2.1)) h⟩) → bounded A

theorem same_interior : H1 ↔ OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1.H1 := Iff.rfl

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro inside cyclic
  let rot {V : Type} : (V × V × V) ≃ (V × V × V) := {
    toFun e := (e.2.1,e.2.2,e.1)
    invFun e := (e.2.2,e.1,e.2.1)
    left_inv _ := rfl
    right_inv _ := rfl }

  let turn {V : Type} (A : Finset (V × V × V)) := A.map rot.toEmbedding

  have card_turn {V : Type} (A : Finset (V × V × V)) : (turn A).card = A.card := card_map _

  have mem_turn {V : Type} (A : Finset (V × V × V)) (e : V × V × V) :
      rot e ∈ turn A ↔ e ∈ A := Finset.mem_map' ..

  have disjoint_turn {V : Type} {A : Finset (V × V × V)} (h : ExplicitDisjoint A) :
      ExplicitDisjoint (turn A) := by
    constructor
    · intro a b c a' h1 h2
      exact h.inj₁ ((mem_turn A (c,a,b)).mp h1) ((mem_turn A (c,a',b)).mp h2)
    · intro a b c b' h1 h2
      exact h.inj₂ ((mem_turn A (c,a,b)).mp h1) ((mem_turn A (c,a,b')).mp h2)
    · intro a b c c' h1 h2
      exact h.inj₀ ((mem_turn A (c,a,b)).mp h1) ((mem_turn A (c',a,b)).mp h2)


  let gain {V : Type} (p : V → ℝ) (f : Fin 6 → V) :=
    ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) *
    ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) / ((p (f 2)-p (f 3))/(p (f 1)-p (f 3)))


  let mixed {V : Type} (A : Finset (V × V × V)) (f : Fin 6 → V) :=
    (f 0,f 1,f 5)∈A ∧ (f 0,f 4,f 2)∈A ∧ (f 3,f 1,f 2)∈A ∧
    f 0≠f 3 ∧ f 1≠f 4 ∧ f 2≠f 5


  let packing {V : Type} (A : Finset (V × V × V)) (p : V → ℝ) (k : ℕ) :=
    ∀ F : Finset (Fin 6 → V), (∀ f∈F, mixed A f) →
      (F : Set (Fin 6 → V)).Pairwise (fun f g => ∀ i j, f i ≠ g j) →
      (F : Set (Fin 6 → V)).InjOn (gain p) → F.card ≤ k


  have packing_turn {V : Type} {A : Finset (V × V × V)} {p : V → ℝ} {k : ℕ}
      (h : packing (turn A) p k) : packing A p k := cyclic V A p k h

  have pull_sub {V : Type} {A U : Finset (V × V × V)} (hU : U ⊆ turn A) :
      ∃ B ⊆ A, turn B = U := by
    let B := U.map rot.symm.toEmbedding
    refine ⟨B, ?_, ?_⟩
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
      apply (mem_turn A _).mp
      simpa using hU hq
    · ext q
      constructor
      · intro hq
        obtain ⟨r,hr,rfl⟩ := mem_map.mp hq
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hr
        simpa using hz
      · intro hq
        exact mem_map.mpr ⟨rot.symm q, mem_map.mpr ⟨q,hq,rfl⟩, rot.apply_symm_apply q⟩

  let win {V : Type} (A : Finset (V × V × V)) (p : V → ℝ) (M : ℝ) (k : ℕ) : Prop :=
    ∃ U ⊆ A, M ≤ U.card ∧ packing U p k

  have win_turn {V : Type} {A : Finset (V × V × V)} {p : V → ℝ}
      {M : ℝ} {k : ℕ} (h:win (turn A) p M k) : win A p M k := by
    obtain ⟨U,hU,hM,hP⟩ := h
    obtain ⟨B,hB,rfl⟩ := pull_sub hU
    exact ⟨B,hB, by simpa only [card_turn] using hM, packing_turn hP⟩

  have win_mono {V : Type} {A B : Finset (V × V × V)} (h : A ⊆ B) {p : V → ℝ}
      {M : ℝ} {k : ℕ} (hb : win A p M k) : win B p M k := by
    obtain ⟨U,hu,h₁,h₂⟩ := hb
    exact ⟨U,hu.trans h, h₁,h₂⟩

  have two_roles {V : Type} {A : Finset (V × V × V)} (p : V → ℝ)
      (outside : ∀ e∈A, 0 ≤ (p e.2.2-p e.1)*(p e.2.2-p e.2.1))
      (distinct : ∀ e∈A, p e.1 ≠ p e.2.1 ∧ p e.1 ≠ p e.2.2 ∧ p e.2.1 ≠ p e.2.2) :
      ∃ B ⊆ A, A.card ≤ 2*B.card ∧
        ((∀ e ∈ turn B, (p e.2.2-p e.1)*(p e.2.2-p e.2.1)<0) ∨
         (∀ e ∈ turn (turn B), (p e.2.2-p e.1)*(p e.2.2-p e.2.1)<0)) := by
    let Mid (e:V×V×V) := (p e.1-p e.2.1)*(p e.1-p e.2.2)<0
    let B := A.filter Mid
    let C := A.filter (fun e => ¬Mid e)
    have eqn: B.card + C.card = A.card := card_filter_add_card_filter_not ..
    by_cases h : A.card ≤ 2*B.card
    · refine ⟨B,filter_subset ..,h,Or.inl ?_⟩
      intro e he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp hx).2
    · refine ⟨C,filter_subset ..,by omega,Or.inr ?_⟩
      intro e he
      obtain ⟨v,hv,rfl⟩ := mem_map.mp he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      obtain ⟨hxA,hnot⟩ := mem_filter.mp hx
      have h₁ := outside x hxA
      obtain ⟨ne₁,ne₂,ne₃⟩ := distinct x hxA
      change ¬((_ - _)*(_ - _) < 0) at hnot
      change (p x.2.1-p x.2.2)*(p x.2.1-p x.1)<0
      rw [mul_neg_iff] at hnot ⊢
      rw [mul_nonneg_iff] at h₁
      grind


  let first {S : Finset ℝ²} (e : S×S×S) := line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]
  let longitude {S : Finset ℝ²} (x : S) := (x : ℝ²) 0

  let Valid (S : Finset ℝ²) (A : Finset (S×S×S)) : Prop :=
    (ExplicitDisjoint A) ∧
    ((A : Set (S×S×S)).InjOn first) ∧
    (∀ e∈A, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.1:ℝ²) 0 ≠ (e.2.1:ℝ²) 0 ∧ (e.1:ℝ²) 1 ≠ (e.2.1:ℝ²) 1 ∧
      first e ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
    (∃ c : S → Fin 3, ∀ e∈A, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
    (∀ e∈A, ∃ a b : ℝ, a≠0 ∧ b≠0 ∧ a+b=1 ∧ a • (e.1:ℝ²) + b • (e.2.1:ℝ²) = (e.2.2:ℝ²))

  have vmono {S : Finset ℝ²} {A B : Finset (S×S×S)} (v : Valid S A) (sub : B⊆A) :
      Valid S B := by
    refine ⟨⟨fun _ _ _ _ hx hy=>v.1.inj₀ (sub hx) (sub hy),
      fun _ _ _ _ hx hy=>v.1.inj₁ (sub hx) (sub hy),fun _ _ _ _ hx hy=>v.1.inj₂ (sub hx) (sub hy)⟩,
      v.2.1.mono sub,fun e he=>v.2.2.1 e (sub he),?_,fun e he=>v.2.2.2.2 e (sub he)⟩
    obtain ⟨c,hc⟩ := v.2.2.2.1
    exact ⟨c,fun e he=>hc e (sub he)⟩

  have vcoord {S : Finset ℝ²} {A : Finset (S×S×S)} (v : Valid S A) {e : S×S×S} (he : e∈A)
      (i : Fin 2) (hd : (e.1:ℝ²) i ≠ (e.2.1:ℝ²) i) :
      (e.1:ℝ²) i ≠ (e.2.2:ℝ²) i ∧ (e.2.1:ℝ²) i ≠ (e.2.2:ℝ²) i := by
    obtain ⟨a,b,ha,hb,hab,eq⟩ := v.2.2.2.2 e he
    have hh := congrArg (fun q:ℝ²=>q i) eq
    have h : a*(e.1:ℝ²) i+b*(e.2.1:ℝ²) i=(e.2.2:ℝ²) i := by simpa using hh
    have e₁ : b*((e.1:ℝ²) i-(e.2.1:ℝ²) i)=(e.1:ℝ²) i-(e.2.2:ℝ²) i := by linear_combination -h+(e.1:ℝ²) i*hab
    have e₂ : a*((e.2.1:ℝ²) i-(e.1:ℝ²) i)=(e.2.1:ℝ²) i-(e.2.2:ℝ²) i := by linear_combination -h+(e.2.1:ℝ²) i*hab
    exact ⟨sub_ne_zero.mp (e₁ ▸ mul_ne_zero hb (sub_ne_zero.mpr hd)),sub_ne_zero.mp (e₂ ▸ mul_ne_zero ha (sub_ne_zero.mpr hd.symm))⟩

  have vbary {S : Finset ℝ²} {A : Finset (S×S×S)} (v : Valid S A)
      {e : S×S×S} (he : e∈A) :
      ∃ u w : ℝ, u≠0 ∧ w≠0 ∧ u+w=1 ∧ u • (e.2.1:ℝ²)+w • (e.2.2:ℝ²)=(e.1:ℝ²) := by
    obtain ⟨a,b,ha,hb,hab,eq⟩ := v.2.2.2.2 e he
    refine ⟨-b/a,1/a,div_ne_zero (neg_ne_zero.mpr hb) ha,div_ne_zero one_ne_zero ha,?_,?_⟩
    · field_simp; linarith
    · ext i
      have hh := congrArg (fun q:ℝ²=>q i) eq
      have h : a*(e.1:ℝ²) i+b*(e.2.1:ℝ²) i=(e.2.2:ℝ²) i := by simpa using hh
      change -b/a*(e.2.1:ℝ²) i + (1/a)*(e.2.2:ℝ²) i = (e.1:ℝ²) i
      field_simp
      linarith

  have vline {S : Finset ℝ²} {A : Finset (S×S×S)} (v : Valid S A)
      {e : S×S×S} (he : e∈A) : first (rot e) = first e := by
    obtain ⟨a,b,ha,hb,hab,eq⟩ := v.2.2.2.2 e he
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) _ (Subtype.coe_ne_coe.mpr (v.2.2.1 e he).2.2.1)
    have h := smul_vsub_vadd_mem_affineSpan_pair b (e.1:ℝ²) (e.2.1:ℝ²)
    convert h using 1
    rw [← eq, vsub_eq_sub, vadd_eq_add]
    rw [show a = 1-b by linarith]
    module

  have vturned {S : Finset ℝ²} {A : Finset (S×S×S)} (v : Valid S A) : Valid S (turn A) := by
    refine ⟨disjoint_turn v.1,?_,?_,?_,?_⟩
    · intro e he f hf hh
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hf
      apply congrArg rot
      apply v.2.1 hx hy
      exact (vline v hx).symm.trans (hh.trans (vline v hy))
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      obtain ⟨n1,n2,n3,x0,x1,L⟩ := v.2.2.1 x hx
      exact ⟨n3,n1.symm,n2.symm,(vcoord v hx 0 x0).2,(vcoord v hx 1 x1).2,by rw [show first (rot.toEmbedding x) = first x from vline v hx]; exact L⟩
    · obtain ⟨c,hc⟩ := v.2.2.2.1
      refine ⟨fun s => ![2,0,1] (c s),?_⟩
      intro e he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      obtain ⟨r,g,b⟩ := hc x hx
      change ![2,0,1] (c x.2.1) = _ ∧ ![2,0,1] (c x.2.2) = _ ∧ ![2,0,1] (c x.1) = _
      rw [r,g,b]
      decide
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_map.mp he
      exact vbary v hx
  intro δ hδ
  obtain ⟨k,η,hη,N,inside⟩ := inside (δ/2) (by positivity)
  refine ⟨k,η,hη,N,?_⟩
  intro S hN h5 hmel A dis dense inj hr c bary
  dsimp only
  intro out
  have v : Valid S A := ⟨dis,inj,hr,c,bary⟩
  obtain ⟨B,hB,hbig,which⟩ := two_roles longitude out (fun e he=>
    ⟨(hr e he).2.2.2.1,vcoord v he 0 (hr e he).2.2.2.1⟩)
  have vb := vmono v hB
  have sizeB : (δ/2)*(S.card:ℝ)^2 ≤ B.card := by
    have hh : (A.card:ℝ) ≤ 2*B.card := by exact_mod_cast hbig
    linarith
  have extract (D : Finset (S×S×S)) (vd : Valid S D) (size : (δ/2)*(S.card:ℝ)^2 ≤ D.card)
      (hi : ∀ e∈D, (longitude e.2.2-longitude e.1)*(longitude e.2.2-longitude e.2.1)<0) :
      win D longitude (η*(S.card:ℝ)^2) k :=
    inside S hN h5 hmel D vd.1 size vd.2.1 vd.2.2.1 vd.2.2.2.1 vd.2.2.2.2 hi
  change win A longitude (η*(S.card:ℝ)^2) k
  apply win_mono hB
  rcases which with h|h
  · apply win_turn
    exact extract (turn B) (vturned vb) (by simpa only [card_turn] using sizeB) h
  · apply win_turn
    apply win_turn
    exact extract (turn (turn B)) (vturned (vturned vb)) (by simpa only [card_turn] using sizeB) h

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
