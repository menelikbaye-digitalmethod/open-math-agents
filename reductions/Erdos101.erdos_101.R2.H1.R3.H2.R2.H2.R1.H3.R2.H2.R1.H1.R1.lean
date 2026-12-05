import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1

/-!
# Collision counts for projective division parameters

For a record with third point z = (1-t)x + t y, an affine denominator L
changes the division parameter to q = t L(y) / L(z) wherever all three
weights are nonzero. The identity for 1-q uses L(x). The weights cancel on
a mixed triangle whose three records have the same q, giving Ceva product
one. A positive density of equal-parameter ordered pairs therefore gives a
quadratic subfamily on which even two distinct products are impossible.

For records d and e, equality of their parameters is an endpoint-only
homogeneous quadratic equation in the three coefficients of L. The remaining
hypothesis asks for the packing bound when every dual point is incident with
few of these quadratics, counted with record-pair multiplicity. All pairs are
counted, including ones incident with a pole. A nonzero denominator vanishes
at at most four input points, affecting at most 12 |S| records and hence at
most 24 |S| |A| ordered pairs. The constant denominator tests ordinary affine
division.
-/

-- Credit: @UlteriorAI. Vertex-factor cancellation under a projective chart
-- is observed in @ubuwaits's root R2. The mixed product is from @Pixelstorm44,
-- PR #73311. Its vertex-degree estimate also underlies the pole deletion bound.
-- The four-point cap for collinear fibers also appears in Erdos101 R7.H2.R1.
-- Projective division and cross-ratios: J. Gallier, Basics of Projective Geometry,
-- https://www.cis.upenn.edu/~jean/gma-v2-chap5.pdf .

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Many equal-parameter pairs in one chart produce a large single-gain family. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (S × S × S)) (L : ℝ² →ᵃ[ℝ] ℝ) (ε : ℝ),
    0 < ε → 0 < A.card →
    let p := fun u : S => (u : ℝ²) 0
    let w := fun u : S => L (u : ℝ²)
    let t := fun e : S × S × S => (p e.2.2 - p e.1) / (p e.2.1 - p e.1)
    let hit := fun d e : S × S × S =>
      (t d * w d.2.1) * ((1-t e) * w e.1) = (t e * w e.2.1) * ((1-t d) * w d.1)
    let B := A.filter (fun e => w e.1 ≠ 0 ∧ w e.2.1 ≠ 0 ∧ w e.2.2 ≠ 0)
    (∀ e ∈ A, p e.1 ≠ p e.2.1 ∧ ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a+b=1 ∧
      a • (e.1 : ℝ²) + b • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) →
    ε * (A.card : ℝ)^2 ≤ ∑ e ∈ B, ((B.filter (fun d => hit d e)).card : ℝ) →
    ∃ U ⊆ A, ε * A.card ≤ U.card ∧ ∀ f : Fin 6 → S,
      (f 0,f 1,f 5) ∈ U → (f 0,f 4,f 2) ∈ U → (f 3,f 1,f 2) ∈ U →
      ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) *
      ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) /
      ((p (f 2)-p (f 3))/(p (f 1)-p (f 3))) = 1

/-- The residual packing problem when the parameter has few collisions in every chart. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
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
    let p := fun u : S => (u : ℝ²) 0
    (∀ e ∈ A, (p e.2.2 - p e.1) * (p e.2.2 - p e.2.1) < 0) →
    let t := fun e : S × S × S => (p e.2.2 - p e.1) / (p e.2.1 - p e.1)
    (∀ L : ℝ² →ᵃ[ℝ] ℝ, L ≠ 0 →
      let w := fun u : S => L (u : ℝ²)
      let hit := fun d e : S × S × S =>
        (t d * w d.2.1) * ((1-t e) * w e.1) = (t e * w e.2.1) * ((1-t d) * w d.1)
      (∑ e ∈ A, ((A.filter (fun d => hit d e)).card : ℝ)) < ε * (A.card : ℝ)^2) →
    ∃ U ⊆ A, η * (S.card : ℝ)^2 ≤ U.card ∧
    ∀ F : Finset (Fin 6 → S), (∀ f ∈ F, (f 0,f 1,f 5) ∈ U ∧ (f 0,f 4,f 2) ∈ U ∧
      (f 3,f 1,f 2) ∈ U ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) →
      (F : Set (Fin 6 → S)).Pairwise (fun f g => ∀ i j, f i ≠ g j) →
      (F : Set (Fin 6 → S)).InjOn (fun f : Fin 6 → S =>
      ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) *
      ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) /
      ((p (f 2)-p (f 3))/(p (f 1)-p (f 3)))) → F.card ≤ k

section

private lemma pole_points (S : Finset ℝ²) (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (L : ℝ² →ᵃ[ℝ] ℝ) (hL : L ≠ 0) : (S.filter (fun x => L x = 0)).card ≤ 4 := by
  classical
  have col : Collinear ℝ {x : ℝ² | L x = 0} := by
    by_cases hl : L.linear = 0
    · obtain ⟨c,rfl⟩ := L.linear_eq_zero_iff_exists_const.mp hl
      have hc : c ≠ 0 := by
        intro he
        apply hL
        ext x
        exact he
      simpa [hc] using (collinear_empty ℝ ℝ²)
    · apply collinear_iff_finrank_le_one.mpr
      have sub : vectorSpan ℝ {x : ℝ² | L x = 0} ≤ L.linear.ker := by
        rw [vectorSpan_def]
        apply Submodule.span_le.mpr
        rintro _ ⟨x,hx,y,hy,rfl⟩
        change L.linear (x -ᵥ y) = 0
        rw [L.linearMap_vsub, show L x = 0 from hx, show L y = 0 from hy]
        simp
      have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hl
      rw [finrank_euclideanSpace_fin] at hdim
      exact (Submodule.finrank_mono sub).trans (by omega)
  by_contra hh
  obtain ⟨Z,hZ,h5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun x => L x = 0)).card)
  exact hnc Z (hZ.trans (Finset.filter_subset ..)) Z.finite_toSet (by simpa using h5)
    (col.subset (fun x hx => (Finset.mem_filter.mp (hZ hx)).2))

private lemma slot_bound {E V : Type*} [Fintype V] (A : Finset E) (D : Finset V)
    (f g : E → V) (hf : ∀ e ∈ A, f e ∈ D)
    (hi : (A : Set E).InjOn (fun e => (f e,g e))) :
    A.card ≤ D.card * Fintype.card V := by
  classical
  calc
    _ ≤ (D ×ˢ (Finset.univ : Finset V)).card := by
      apply Finset.card_le_card_of_injOn (fun e => (f e,g e))
      · intro e he
        exact Finset.mem_product.mpr ⟨hf e he, Finset.mem_univ _⟩
      · exact hi
    _ = _ := by simp

private lemma pole_records (S : Finset ℝ²) (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (A : Finset (S × S × S)) (hA : ExplicitDisjoint A)
    (L : ℝ² →ᵃ[ℝ] ℝ) (hL : L ≠ 0) :
    let B := A.filter (fun e => L (e.1 : ℝ²) ≠ 0 ∧ L (e.2.1 : ℝ²) ≠ 0 ∧ L (e.2.2 : ℝ²) ≠ 0)
    (A \ B).card ≤ 12 * S.card := by
  classical
  intro B
  let D : Finset S := Finset.univ.filter (fun x : S => L (x : ℝ²) = 0)
  have hD : D.card ≤ 4 := by
    apply le_trans _ (pole_points S hnc L hL)
    apply Finset.card_le_card_of_injOn (fun x : S => (x : ℝ²))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨x.property,(Finset.mem_filter.mp hx).2⟩
    · exact Subtype.val_injective.injOn
  let X := A.filter (fun e => e.1 ∈ D)
  let Y := A.filter (fun e => e.2.1 ∈ D)
  let Z := A.filter (fun e => e.2.2 ∈ D)
  have hx : X.card ≤ D.card * Fintype.card S := by
    refine slot_bound X D (fun e => e.1) (fun e => e.2.1) (fun _ he => (Finset.mem_filter.mp he).2) ?_
    rintro ⟨x,y,z⟩ he ⟨x',y',z'⟩ he' hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rw [hA.inj₂ (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1]
  have hy : Y.card ≤ D.card * Fintype.card S := by
    refine slot_bound Y D (fun e => e.2.1) (fun e => e.1) (fun _ he => (Finset.mem_filter.mp he).2) ?_
    rintro ⟨x,y,z⟩ he ⟨x',y',z'⟩ he' hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rw [hA.inj₂ (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1]
  have hz : Z.card ≤ D.card * Fintype.card S := by
    refine slot_bound Z D (fun e => e.2.2) (fun e => e.1) (fun _ he => (Finset.mem_filter.mp he).2) ?_
    rintro ⟨x,y,z⟩ he ⟨x',y',z'⟩ he' hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    rw [hA.inj₁ (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1]
  have sub : A \ B ⊆ X ∪ Y ∪ Z := by
    intro e he
    obtain ⟨inA,outB⟩ := Finset.mem_sdiff.mp he
    simp only [B,Finset.mem_filter,inA,true_and,not_and,not_not] at outB
    simp only [X,Y,Z,D,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,inA]
    tauto
  have hc := Finset.card_le_card sub
  have hu := Finset.card_union_le (X ∪ Y) Z
  have hu' := Finset.card_union_le X Y
  have hd := Nat.mul_le_mul_right S.card hD
  rw [Fintype.card_coe] at hx hy hz
  omega

private lemma deletion_cost {V : Type*} (A B : Finset V) (sub : B ⊆ A)
    (hit : V → V → Prop) :
    (∑ e ∈ A, ((A.filter (fun d => hit d e)).card : ℝ)) ≤
    (∑ e ∈ B, ((B.filter (fun d => hit d e)).card : ℝ)) + 2 * (A.card : ℝ) * (A \ B).card := by
  classical
  let D := A \ B
  let count (T : Finset V) (e : V) := ((T.filter (fun d => hit d e)).card : ℝ)
  have hlose (e : V) : count A e ≤ count B e + D.card := by
    have hs : A.filter (fun d => hit d e) ⊆ (B.filter (fun d => hit d e)) ∪ D := by
      intro d hd
      by_cases hb : d ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,(Finset.mem_filter.mp hd).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd).1,hb⟩)
    dsimp only [count]
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le ..)
  have bound (e : V) : count A e ≤ A.card := by
    dsimp only [count]
    exact_mod_cast Finset.card_filter_le A (fun d => hit d e)
  have rem := Finset.sum_le_sum (s := D) (fun e _ => bound e)
  have kept := Finset.sum_le_sum (s := B) (fun e _ => hlose e)
  have split : (∑ e ∈ D, count A e) + (∑ e ∈ B, count A e) = ∑ e ∈ A, count A e :=
    Finset.sum_sdiff sub
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at rem kept
  have hba : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card sub
  have hprod := mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg (α := ℝ) D.card)
  change (∑ e ∈ A, count A e) ≤ (∑ e ∈ B, count B e) + 2 * (A.card : ℝ) * D.card
  linarith only [rem, kept, split, hprod]

private lemma large_fiber {V : Type*} (A B : Finset V) (sub : B ⊆ A)
    (q : V → ℝ) (ε : ℝ) (hε : 0 < ε) (hA : 0 < A.card)
    (hc : ε * (A.card : ℝ)^2 ≤ ∑ e ∈ B, ((B.filter (fun d => q d = q e)).card : ℝ)) :
    ∃ e ∈ B, ε * A.card ≤ (B.filter (fun d => q d = q e)).card := by
  classical
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA
  have hb : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hc
    simp only [Finset.sum_empty] at hc
    exact (not_le.mpr (mul_pos hε (sq_pos_of_pos ha))) hc
  let size := fun e => (B.filter (fun d => q d = q e)).card
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image B size hb
  refine ⟨e,he,?_⟩
  have hsum : (∑ d ∈ B, (size d : ℝ)) ≤ ∑ _d ∈ B, (size e : ℝ) :=
    Finset.sum_le_sum (fun d hd => by exact_mod_cast hmax d hd)
  have hba : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card sub
  have hle : ε * (A.card : ℝ)^2 ≤ (A.card : ℝ) * size e := calc
    ε * (A.card : ℝ)^2 ≤ ∑ d ∈ B, (size d : ℝ) := hc
    _ ≤ ∑ _d ∈ B, (size e : ℝ) := hsum
    _ = (B.card : ℝ) * size e := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg _)
  exact (le_of_mul_le_mul_right (a := (A.card : ℝ)) (by simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hle) ha)

private lemma record_weights (L : ℝ² →ᵃ[ℝ] ℝ) (x y z : ℝ²) (s : ℝ)
    (hxy : x 0 ≠ y 0)
    (hrec : ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a+b=1 ∧ a • x + b • y = z)
    (hz : L z ≠ 0)
    (hs : (z 0-x 0)/(y 0-x 0) * L y / L z = s) :
    let t := (z 0-x 0)/(y 0-x 0)
    (y 0-z 0)/(y 0-x 0) = 1-t ∧ (z 0-x 0)/(y 0-z 0) = t/(1-t) ∧
    t ≠ 0 ∧ 1-t ≠ 0 ∧ (1-t)*L x = (1-s)*L z ∧ t*L y = s*L z := by
  intro t
  obtain ⟨a,b,ha,hb,hab,hvec⟩ := hrec
  have hc : a * x 0 + b * y 0 = z 0 := congrArg (fun v : ℝ² => v 0) hvec
  have hd : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hbx : z 0 - x 0 = b * (y 0-x 0) := by linear_combination hc.symm + x 0 * hab
  have hay : y 0 - z 0 = a * (y 0-x 0) := by linear_combination hc - y 0 * hab
  have htb : t = b := (div_eq_iff hd).2 hbx
  have hline : AffineMap.lineMap x y b = z := by
    rw [AffineMap.lineMap_apply_module, show 1-b = a by linarith]
    exact hvec
  have hw := L.apply_lineMap x y b
  rw [hline, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hw
  change t * L y / L z = s at hs
  have ht := (div_eq_iff hz).mp hs
  refine ⟨?_,?_,htb ▸ hb,?_,?_,ht⟩
  · apply (div_eq_iff hd).2
    rwa [htb, show 1-b = a by linarith]
  · rw [hbx,hay,htb,show 1-b = a by linarith]
    field_simp
  · rw [htb,show 1-b = a by linarith]
    exact ha
  · rw [htb] at ht ⊢
    linear_combination -ht - hw

private lemma cancel_weights (u v z w t₁ t₂ t₃ s : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : 1-t₁ ≠ 0) (hb : t₃ ≠ 0)
    (h₁ : (1-t₁)*u = (1-s)*w) (h₂ : t₁*v = s*w)
    (h₃ : (1-t₂)*u = (1-s)*z) (h₄ : t₃*v = s*z) :
    (1-t₂) * (t₁/(1-t₁)) / t₃ = 1 := by
  have h : ((1-t₂)*t₁)*(u*v) = ((1-t₁)*t₃)*(u*v) := calc
    _ = ((1-t₂)*u)*(t₁*v) := by ring
    _ = ((1-t₁)*u)*(t₃*v) := by rw [h₁,h₂,h₃,h₄]; ring
    _ = _ := by ring
  have h' := mul_right_cancel₀ (mul_ne_zero hu hv) h
  field_simp [ha,hb]
  linarith only [h']

/-- The high-collision assertion is unconditional. -/
theorem high_collision : H1 := by
  classical
  intro S A L ε hε hA p w t hit B hrec hc
  have sub : B ⊆ A := Finset.filter_subset ..
  let q := fun e : S × S × S => t e * w e.2.1 / w e.2.2
  have reg (d : S × S × S) (hd : d ∈ B) : w d.2.2 ≠ 0 :=
    (Finset.mem_filter.mp hd).2.2.2
  have weights (d : S × S × S) (hd : d ∈ B) :=
    record_weights L (d.1 : ℝ²) (d.2.1 : ℝ²) (d.2.2 : ℝ²) (q d)
      (hrec d (sub hd)).1 (hrec d (sub hd)).2 (reg d hd) rfl
  have incidence {d e : S × S × S} (hd : d ∈ B) (he : e ∈ B) :
      hit d e ↔ q d = q e := by
    obtain ⟨_,_,_,_,dx,dy⟩ := weights d hd
    obtain ⟨_,_,_,_,ex,ey⟩ := weights e he
    change (t d * w d.2.1) * ((1-t e)*w e.1) = (t e * w e.2.1) * ((1-t d)*w d.1) ↔ _
    rw [show t d * w d.2.1 = q d * w d.2.2 from dy,
        show (1-t e)*w e.1 = (1-q e)*w e.2.2 from ex,
        show t e * w e.2.1 = q e * w e.2.2 from ey,
        show (1-t d)*w d.1 = (1-q d)*w d.2.2 from dx]
    constructor
    · intro h
      apply mul_right_cancel₀ (mul_ne_zero (reg d hd) (reg e he))
      linear_combination h
    · intro h
      rw [h]
      ring
  have hcount : (∑ e ∈ B, ((B.filter (fun d => hit d e)).card : ℝ)) =
      ∑ e ∈ B, ((B.filter (fun d => q d = q e)).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.filter_congr (fun d hd => incidence hd he)]
  obtain ⟨e,_,hs⟩ := large_fiber A B sub q ε hε hA (hc.trans_eq hcount)
  let U := B.filter (fun d => q d = q e)
  have hUB : U ⊆ B := Finset.filter_subset ..
  refine ⟨U,hUB.trans sub,hs,?_⟩
  intro f h₁ h₂ h₃
  have common (d : S × S × S) (hd : d ∈ U) :=
    record_weights L (d.1 : ℝ²) (d.2.1 : ℝ²) (d.2.2 : ℝ²) (q e)
      (hrec d (sub (hUB hd))).1 (hrec d (sub (hUB hd))).2
      (Finset.mem_filter.mp (hUB hd)).2.2.2 (Finset.mem_filter.mp hd).2
  obtain ⟨_, ratio, _, hn₁, h₁x, h₁y⟩ := common _ h₁
  obtain ⟨left, _, _, _, h₂x, _⟩ := common _ h₂
  obtain ⟨_, _, hn₃, _, _, h₃y⟩ := common _ h₃
  have good := (Finset.mem_filter.mp (hUB h₁)).2
  change _ * _ / _ = (1 : ℝ)
  rw [show (p (f 4)-p (f 2))/(p (f 4)-p (f 0)) = 1-t (f 0,f 4,f 2) from left,
    show (p (f 5)-p (f 0))/(p (f 1)-p (f 5)) = t (f 0,f 1,f 5)/(1-t (f 0,f 1,f 5)) from ratio]
  exact cancel_weights _ _ _ _ _ _ _ _ good.1 good.2.1 hn₁ hn₃ h₁x h₁y h₂x h₃y

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1.H1 := by
  classical
  intro heavy diffuse δ hδ
  obtain ⟨ε,hε,k,η,hη,N,hr⟩ := diffuse δ hδ
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := exists_nat_ge (48/(ε*δ))
  refine ⟨max 1 k, min ((ε/2)*δ) η, lt_min (mul_pos hhalf hδ) hη, max (max 1 N) M, ?_⟩
  intro S hn hnc hmel A hA hsize hinj hlines hcol hrec p hinter
  let t := fun e : S × S × S => (p e.2.2-p e.1)/(p e.2.1-p e.1)
  let hit (L : ℝ² →ᵃ[ℝ] ℝ) (d e : S × S × S) :=
    (t d * L (d.2.1 : ℝ²)) * ((1-t e) * L (e.1 : ℝ²)) =
    (t e * L (e.2.1 : ℝ²)) * ((1-t d) * L (d.1 : ℝ²))
  let count (L : ℝ² →ᵃ[ℝ] ℝ) (T : Finset (S × S × S)) :=
    ∑ e ∈ T, ((T.filter (fun d => hit L d e)).card : ℝ)
  by_cases h : ∀ L, L ≠ 0 → count L A < ε * (A.card : ℝ)^2
  · obtain ⟨U,hs,hd,hf⟩ := hr S (by omega) hnc hmel A hA hsize
      hinj hlines hcol hrec hinter h
    refine ⟨U,hs,?_,fun F hf₁ hf₂ hf₃ => (hf F hf₁ hf₂ hf₃).trans (le_max_right ..)⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans hd
  · push Not at h
    obtain ⟨L,hL,hraw⟩ := h
    let B := A.filter (fun e =>
      L (e.1 : ℝ²) ≠ 0 ∧ L (e.2.1 : ℝ²) ≠ 0 ∧ L (e.2.2 : ℝ²) ≠ 0)
    have hS : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hpos : 0 < (A.card : ℝ) := (mul_pos hδ (sq_pos_of_pos hS)).trans_le hsize
    have hm : (M : ℝ) ≤ S.card := by exact_mod_cast (show M ≤ S.card by omega)
    have h48 : 48 ≤ (S.card : ℝ) * (ε*δ) :=
      (div_le_iff₀ (mul_pos hε hδ)).mp (hM.trans hm)
    have h24 : 24 * (S.card : ℝ) ≤ (ε/2) * A.card := by
      nlinarith only [mul_le_mul_of_nonneg_right h48 hS.le, mul_le_mul_of_nonneg_left hsize hε.le]
    have hbad : ((A \ B).card : ℝ) ≤ 12 * (S.card : ℝ) := by
      exact_mod_cast pole_records S hnc A hA L hL
    have loss : 2 * (A.card : ℝ) * (A \ B).card ≤ (ε/2) * (A.card : ℝ)^2 := calc
      _ ≤ 2 * (A.card : ℝ) * (12*S.card) := mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = (24*(S.card : ℝ)) * A.card := by ring
      _ ≤ ((ε/2)*A.card) * A.card := mul_le_mul_of_nonneg_right h24 hpos.le
      _ = _ := by ring
    have hdel : count L A ≤ count L B + 2*(A.card : ℝ)*(A \ B).card :=
      deletion_cost A B (Finset.filter_subset ..) (hit L)
    have hgood : (ε/2) * (A.card : ℝ)^2 ≤ count L B := by linarith only [hraw,hdel,loss]
    obtain ⟨U,hUA,hd,hgain⟩ := heavy S A L (ε/2) hhalf (by exact_mod_cast hpos)
      (fun e he => ⟨(hlines e he).2.2.2.1,hrec e he⟩) hgood
    refine ⟨U,hUA,?_,?_⟩
    · calc
        min ((ε/2)*δ) η * (S.card : ℝ)^2 ≤ ((ε/2)*δ) * (S.card : ℝ)^2 :=
          mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)
        _ = (ε/2) * (δ * (S.card : ℝ)^2) := mul_assoc ..
        _ ≤ (ε/2) * A.card := mul_le_mul_of_nonneg_left hsize hhalf.le
        _ ≤ _ := hd
    · intro F hF _ hI
      apply le_trans _ (le_max_left 1 k)
      apply Finset.card_le_one.mpr
      intro f hf g hg
      obtain ⟨h₁,h₂,h₃,_⟩ := hF f hf
      obtain ⟨j₁,j₂,j₃,_⟩ := hF g hg
      exact hI hf hg ((hgain f h₁ h₂ h₃).trans (hgain g j₁ j₂ j₃).symm)

end

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1_H1_R1
