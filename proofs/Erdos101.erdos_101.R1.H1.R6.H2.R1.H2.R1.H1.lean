import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1
/-! Pullback of a polynomial under the two-pencil projective coordinate chart.
Uses the two-centre construction of @bennybuoy (#73058, #67278),
the affine frame of @Dolcruz (R4.H2.R2), and the private H2/H4 and #76474 chart proofs. -/
open EuclideanGeometry MvPolynomial
open scoped Classical
noncomputable section
namespace Chart
abbrev Poly := MvPolynomial (Fin 2) ℝ

lemma affine_forms (g : ℝ² ≃ᵃ[ℝ] ℝ²) (i : Fin 2) :
    ∃ A : Poly, A.totalDegree ≤ 1 ∧ ∀ p : ℝ², eval (fun j => p j) A = g p i := by
  let e : ℝ² := WithLp.toLp 2 ![1,0]
  let f : ℝ² := WithLp.toLp 2 ![0,1]
  let A : Poly := C (g 0 i) + C (g.linear e i) * X 0 + C (g.linear f i) * X 1
  refine ⟨A,?_,?_⟩
  · apply (totalDegree_add ..).trans
    apply max_le
    · apply (totalDegree_add ..).trans
      exact max_le (by simp) ((totalDegree_mul ..).trans (by simp))
    · exact (totalDegree_mul ..).trans (by simp)
  · intro p
    have hp : p 0 • e + p 1 • f = p := by
      ext j
      fin_cases j <;> simp [e,f]
    have h := g.map_vadd (0 : ℝ²) (p 0 • e + p 1 • f)
    rw [show (p 0 • e + p 1 • f) +ᵥ (0:ℝ²) = p by simpa using hp] at h
    rw [map_add, map_smul, map_smul] at h
    rw [h]
    simp [A, add_comm, add_assoc, mul_comm]

/-- The denominator-cleared bilinear polynomial also vanishes at both
exceptional anchors. Uses the affine coordinate forms from the H4 package. -/
theorem bilinear (B : Finset ℝ²) (g : ℝ² ≃ᵃ[ℝ] ℝ²)
    (exc : ∀ p ∈ B, g p 1 = 0 → g p 0 = 0 ∨ g p 0 = 1)
    (unisol : ∀ F : Poly, F.totalDegree ≤ 2 →
      (∀ p ∈ B, eval (fun i => p i) F = 0) → F = 0)
    (r s t u : ℝ)
    (h : ∀ p ∈ B, g p 1 ≠ 0 →
      r + s * (g p 0 / g p 1) + t * ((g p 0 - 1) / g p 1) +
        u * (g p 0 / g p 1) * ((g p 0 - 1) / g p 1) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  obtain ⟨A,hA,eA⟩ := affine_forms g 0
  obtain ⟨D,hD,eD⟩ := affine_forms g 1
  let E := A - 1
  have hE : E.totalDegree ≤ 1 := (totalDegree_sub ..).trans (max_le hA (by simp))
  let F : Poly := C r * (D*D) + C s * (A*D) + C t * (E*D) + C u * (A*E)
  have term (v : ℝ) (P Q : Poly) (hp : P.totalDegree ≤ 1) (hq : Q.totalDegree ≤ 1) :
      (C v * (P*Q)).totalDegree ≤ 2 := by
    apply (totalDegree_mul ..).trans
    simp only [totalDegree_C,zero_add]
    exact (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
  have hz : F = 0 := by
    apply unisol
    · exact (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans
        (max_le ((totalDegree_add ..).trans (max_le (term r D D hD hD) (term s A D hA hD)))
          (term t E D hE hD))) (term u A E hA hE))
    · intro p hp
      simp only [F,E,map_add,map_mul,eval_C,map_sub,map_one,eA,eD]
      by_cases hd : g p 1 = 0
      · rcases exc p hp hd with h0 | h0 <;> simp [hd, h0]
      · have hv := h p hp hd
        field_simp [hd] at hv
        linear_combination hv
  have ident (x y : ℝ) :
      r*(y*y) + s*(x*y) + t*((x-1)*y) + u*(x*(x-1)) = 0 := by
    let p := g.symm (WithLp.toLp 2 ![x,y] : ℝ²)
    have hv := congrArg (eval (fun i => p i)) hz
    simpa [F,E,eA,eD,p] using hv
  have h0 := ident 2 0
  have h1 := ident 0 1
  have h2 := ident 0 (-1)
  have h3 := ident 1 1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end Chart

namespace MarkedPencil
noncomputable section
lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma chart_injective (g : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Set.InjOn (fun p : ℝ² =>
      (WithLp.toLp 2 ![g p 0 / g p 1, (g p 0 - 1) / g p 1] : ℝ²))
      {p | g p 1 ≠ 0} := by
  intro p hp q hq he
  change g p 1 ≠ 0 at hp
  change g q 1 ≠ 0 at hq
  have hx := congrArg (fun v : ℝ² => v 0) he
  have hy := congrArg (fun v : ℝ² => v 1) he
  change g p 0 / g p 1 = g q 0 / g q 1 at hx
  change (g p 0 - 1) / g p 1 = (g q 0 - 1) / g q 1 at hy
  rw [div_eq_div_iff hp hq] at hx hy
  have hd : g p 1 = g q 1 := by linarith only [hx, hy]
  apply g.injective
  ext i
  fin_cases i
  · rw [hd] at hx
    exact mul_right_cancel₀ hq hx
  · exact hd

def det (a b x : ℝ²) : ℝ := (b 0-a 0)*(x 1-a 1)-(b 1-a 1)*(x 0-a 0)

lemma mem_iff (a b x : ℝ²) (hne : a ≠ b) : x ∈ line[ℝ,a,b] ↔ det a b x = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [det,AffineMap.lineMap_apply_module]
    ring
  · intro h
    unfold det at h
    by_cases hx : b 0-a 0 = 0
    · have hy : b 1-a 1 ≠ 0 := by
        intro hz
        apply hne
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp hx).symm
        · exact (sub_eq_zero.mp hz).symm
      refine ⟨(x 1-a 1)/(b 1-a 1),?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> field_simp <;> nlinarith
    · refine ⟨(x 0-a 0)/(b 0-a 0),?_⟩
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> field_simp <;> nlinarith

def f (g : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) : ℝ² := WithLp.toLp 2 ![g p 0 / g p 1,(g p 0-1)/g p 1]

lemma map_mem (g : ℝ² ≃ᵃ[ℝ] ℝ²) {a b x : ℝ²} (ha : g a 1 ≠ 0) (hb : g b 1 ≠ 0)
    (hx : g x 1 ≠ 0) (hab : a ≠ b) :
    f g x ∈ line[ℝ,f g a,f g b] ↔ x ∈ line[ℝ,a,b] := by
  have hi := chart_injective g
  have hne : f g a ≠ f g b := fun h => hab (hi ha hb h)
  have hd : det (f g a) (f g b) (f g x) = det (g a) (g b) (g x) / (g a 1*g b 1*g x 1) := by
    simp [f,det]
    field_simp
    <;> ring
  rw [mem_iff _ _ _ hne,hd,div_eq_zero_iff,or_iff_left (mul_ne_zero (mul_ne_zero ha hb) hx),
    ← mem_iff _ _ _ (g.injective.ne hab)]
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,g.injective (by simpa using ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp⟩
theorem collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

/-- Under `NonCollinearFor 5 S`, any line `line[R, a, b]` contains at most four points of `S`. -/
theorem line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hTcard)
  exact collinear_finset_of_subset_line fun p hp => (Finset.mem_filter.mp (hTsub hp)).2


set_option maxHeartbeats 1000000 in
lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma exists_frame_affineEquiv {q1 q2 q3 : ℝ²}
    (hnc : det q1 q2 q3 ≠ 0) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
      e q1 = (0 : ℝ²) ∧
      e q2 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      e q3 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let u : ℝ² := q2 - q1
  let v : ℝ² := q3 - q1
  let D : ℝ := u 0 * v 1 - u 1 * v 0
  have hD : D ≠ 0 := by simpa [D,u,v,det] using hnc
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun p =>
        WithLp.toLp 2 ![(v 1 * p 0 - v 0 * p 1) / D, (-u 1 * p 0 + u 0 * p 1) / D]
      invFun := fun p => p 0 • u + p 1 • v
      map_add' := fun x y => by
        apply coords_eq <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        apply coords_eq <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
      left_inv := fun x => by
        apply coords_eq
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
      right_inv := fun x => by
        apply coords_eq
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring }
  let e : ℝ² ≃ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (-q1)).trans L.toAffineEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · have hsub : (-q1) +ᵥ q1 = (0 : ℝ²) := by simp [vadd_eq_add]
    change L ((-q1) +ᵥ q1) = 0
    rw [hsub, map_zero]
  · have hsub : (-q1) +ᵥ q2 = u := by
      simp [u, vadd_eq_add, sub_eq_add_neg, add_comm]
    change L ((-q1) +ᵥ q2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    rw [hsub]
    apply coords_eq
    · simp [L]
      have : D = u 0 * v 1 - u 1 * v 0 := rfl
      field_simp [hD]
      rw [this]
      ring
    · simp [L]
      exact Or.inl (by ring)
  · have hsub : (-q1) +ᵥ q3 = v := by
      simp [v, vadd_eq_add, sub_eq_add_neg, add_comm]
    change L ((-q1) +ᵥ q3) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    rw [hsub]
    apply coords_eq
    · simp [L]
      exact Or.inl (by ring)
    · simp [L]
      have : D = u 0 * v 1 - u 1 * v 0 := rfl
      field_simp [hD]
      rw [this]
      ring


lemma equiv_line (g : ℝ² ≃ᵃ[ℝ] ℝ²) (a b x : ℝ²) :
    g x ∈ line[ℝ,g a,g b] ↔ x ∈ line[ℝ,a,b] := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,g.injective (by simpa using ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp⟩

set_option maxHeartbeats 1800000 in
lemma ordinary (B : Finset ℝ²) (hc : B.card = 6) (hn : NonCollinearFor 4 (B : Set ℝ²)) :
    ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ B.filter (· ∈ line[ℝ,u,v]) = {u,v} := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let D := B.erase u
  let l (x : ℝ²) := line[ℝ,u,x]
  have hd : D.card = 5 := by simp [D, Finset.card_erase_of_mem hu,hc]
  have cap (v : ℝ²) : (B.filter (· ∈ l v)).card ≤ 3 := by
    by_contra! h
    obtain ⟨T,ht,ht4⟩ := Finset.exists_subset_card_eq (show 4 ≤ (B.filter (· ∈ l v)).card by omega)
    exact hn _ (Finset.coe_subset.mpr (ht.trans (Finset.filter_subset ..))) T.finite_toSet
      (by simpa using ht4) (collinear_finset_of_subset_line fun x hx => (Finset.mem_filter.mp (ht hx)).2)
  have fiber (v) (hv : v ∈ D) :
      (D.filter fun x => l x = l v) = (B.filter (· ∈ l v)).erase u := by
    ext x
    simp only [D,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨h,hm⟩,he⟩
      exact ⟨h,hm,he ▸ right_mem_affineSpan_pair ℝ u x⟩
    · rintro ⟨h,hm,hl⟩
      exact ⟨⟨h,hm⟩,affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hl h.symm⟩
  by_contra! hf
  have cnt (L) (hL : L ∈ D.image l) : (D.filter fun x => l x = L).card = 2 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hL
    have hv' := Finset.mem_erase.mp hv
    have hu' : u ∈ B.filter (· ∈ l v) := Finset.mem_filter.mpr ⟨hu,left_mem_affineSpan_pair ..⟩
    have hsub : ({u,v} : Finset _) ⊆ B.filter (· ∈ l v) := by
      simp [Finset.insert_subset_iff,hu',hv'.2,l,right_mem_affineSpan_pair]
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, Ne.symm (hf u hu v hv'.2 hv'.1.symm)⟩)
    rw [Finset.card_pair hv'.1.symm] at hlt
    rw [fiber v hv, Finset.card_erase_of_mem hu']
    have := cap v
    omega
  have sum := Finset.card_eq_sum_card_image l D
  rw [Finset.sum_congr rfl cnt] at sum
  simp at sum
  omega

theorem result : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H1 := by
  classical
  intro T B W hBT hWT h6 hcap hB4 hquad hline
  obtain ⟨u,hu,v,hv,huv,hpair⟩ := ordinary B h6 hB4
  have off : ∃ z ∈ B, z ∉ line[ℝ,u,v] := by
    by_contra! h
    rw [Finset.filter_true_of_mem h] at hpair
    rw [hpair,Finset.card_pair huv] at h6
    omega
  obtain ⟨z,_,hz⟩ := off
  obtain ⟨g,gu,gv,_⟩ := exists_frame_affineEquiv (fun h => hz ((mem_iff u v z huv).mpr h))
  have zero_iff (x : ℝ²) : g x 1 = 0 ↔ x ∈ line[ℝ,u,v] := by
    rw [← equiv_line g,mem_iff _ _ _ (g.injective.ne huv),gu,gv]
    simp [det,EuclideanSpace.single_apply]
  let K := T.filter fun x => g x 1 ≠ 0
  let S := K.image (f g)
  let E := T.filter fun x => g x 1 = 0
  let M := B.filter fun x => g x 1 ≠ 0
  have hexc : (B.filter fun x => g x 1 = 0) = {u,v} := by simpa only [zero_iff] using hpair
  have hm4 : M.card = 4 := by
    have hh := B.card_filter_add_card_filter_not (fun x => g x 1 = 0)
    rw [hexc,Finset.card_pair huv,h6] at hh
    change 2 + M.card = 6 at hh
    omega
  have hex : E.card ≤ 4 := by simpa only [E,zero_iff] using line_card_le_four hcap u v
  have den {x} (hx : x ∈ K) : g x 1 ≠ 0 := (Finset.mem_filter.mp hx).2
  have mk : M ⊆ K := Finset.filter_subset_filter _ hBT
  have hij : Set.InjOn (f g) (K : Set ℝ²) := fun _ ha _ hb h =>
    chart_injective g (den ha) (den hb) h
  let c (i : Fin 2) := if i = 0 then u else v
  have cb (i : Fin 2) : c i ∈ B := by fin_cases i <;> simp [c,hu,hv]
  have cmem (i : Fin 2) : c i ∈ T := hBT (cb i)
  have cz (i : Fin 2) : g (c i) 1 = 0 := by
    fin_cases i <;> simp [c,gu,gv,EuclideanSpace.single_apply]
  have sep {p : ℝ²} (hp : p ∈ K) (i : Fin 2) : c i ≠ p :=
    fun h => den hp (h ▸ cz i)
  have fiber {x p : ℝ²} (hx : x ∈ K) (hp : p ∈ K) (i : Fin 2) :
      f g x i = f g p i ↔ x ∈ line[ℝ,c i,p] := by
    rw [← equiv_line g,mem_iff _ _ _ (g.injective.ne (sep hp i))]
    fin_cases i <;> simp [c,f,gu,gv,det,EuclideanSpace.single_apply,
      div_eq_div_iff (den hx) (den hp)] <;> constructor <;> intro h <;> linarith
  have fc {p} (hp : p ∈ K) (i : Fin 2) :
      (S.filter fun q => q i = f g p i).card =
      (T.filter fun x => x ∈ line[ℝ,c i,p]).card - 1 := by
    let J := T.filter fun x => x ∈ line[ℝ,c i,p]
    have hcJ : c i ∈ J := Finset.mem_filter.mpr ⟨cmem i,left_mem_affineSpan_pair ..⟩
    have good {x} (hx : x ∈ J.erase (c i)) : x ∈ K := by
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hx
      obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨ht,?_⟩
      intro hzero
      have cc : c i ∈ line[ℝ,u,v] := (zero_iff _).mp (cz i)
      have h1 : line[ℝ,c i,x] = line[ℝ,u,v] := affineSpan_pair_eq_of_mem_of_mem_of_ne cc
        ((zero_iff _).mp hzero) (Ne.symm hne)
      have h2 : line[ℝ,c i,x] = line[ℝ,c i,p] := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ..) hl (Ne.symm hne)
      apply den hp
      apply (zero_iff _).mpr
      rw [← h1,h2]
      exact right_mem_affineSpan_pair ..
    have eq : (S.filter fun q => q i = f g p i) = (J.erase (c i)).image (f g) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hs,he⟩ := Finset.mem_filter.mp hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨(sep hx i).symm,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(fiber hx hp i).mp he⟩⟩,rfl⟩
      · intro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (good hx),
          (fiber (good hx) hp i).mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2⟩
    rw [eq,Finset.card_image_of_injOn (hij.mono (fun _ h => good h)),
      Finset.card_erase_of_mem hcJ]
  let bad := E ∪ (M ×ˢ E).biUnion (fun ax => T.filter (· ∈ line[ℝ,ax.1,ax.2]))
  let X := W \ bad
  have xw : X ⊆ W := Finset.sdiff_subset
  have xk : X ⊆ K := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    refine Finset.mem_filter.mpr ⟨hWT hh.1,fun h => hh.2 (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hWT hh.1,h⟩))⟩
  have hb : bad.card ≤ 68 := by
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add hex Finset.card_biUnion_le).trans
    have hsum := Finset.sum_le_sum (s := M ×ˢ E) (fun (ax : ℝ² × ℝ²) _ => line_card_le_four hcap ax.1 ax.2)
    simp only [Finset.sum_const,Finset.card_product,hm4,smul_eq_mul] at hsum
    omega
  refine ⟨g,hex,(Finset.card_image_of_injOn (hij.mono mk)).trans hm4,?_,?_,
    X.image (f g),Finset.image_subset_image (fun x hx => Finset.mem_filter.mpr ⟨xw hx,den (xk hx)⟩),?_,?_,?_⟩
  · intro r s t u' hh
    apply Chart.bilinear B g _ hquad r s t u'
    · intro x hx hd
      exact hh _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hd⟩))
    · intro x hx hd
      have hx' : x ∈ ({u,v} : Finset _) := hexc ▸ Finset.mem_filter.mpr ⟨hx,hd⟩
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · simp [gu]
      · obtain rfl := Finset.mem_singleton.mp hx'
        simp [gv,EuclideanSpace.single_apply]
  · intro i t
    by_cases hh : (S.filter fun q => q i = t).Nonempty
    · obtain ⟨q,hq⟩ := hh
      obtain ⟨hS,ht⟩ := Finset.mem_filter.mp hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hS
      subst t
      change (S.filter fun q => q i = f g p i).card ≤ 3
      rw [fc hp i]
      have := line_card_le_four hcap (c i) p
      omega
    · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hh)).le.trans (by decide)
  · rw [Finset.card_image_of_injOn (hij.mono xk)]
    have h := Finset.card_le_card (show W ⊆ X ∪ bad from by
      intro x hx
      by_cases hh : x ∈ bad
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hh⟩))
    have := Finset.card_union_le X bad
    omega
  · intro w hw i
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    change (S.filter fun q => q i = f g p i).card = 3
    rw [fc (xk hp) i,
      four_points (hline _ (cb i) _ (xw hp)).2]
  · intro a ha w hw
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    have hbp := hline b (Finset.mem_filter.mp hb').1 p (xw hp)
    have ne' := fun h => hbp.1 (hij (mk hb') (xk hp) h)
    let L := line[ℝ,b,p]
    let I := T.filter (· ∈ L)
    have ik : I ⊆ K := by
      intro q hq
      obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨ht,fun hz => ?_⟩
      have he : q ∈ E := Finset.mem_filter.mpr ⟨ht,hz⟩
      have hne : b ≠ q := fun h => den (mk hb') (h ▸ hz)
      have eq : line[ℝ,b,q] = L := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ..) hl hne
      apply (Finset.mem_sdiff.mp hp).2
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨(b,q),Finset.mem_product.mpr ⟨hb',he⟩,Finset.mem_filter.mpr ⟨hWT (xw hp),?_⟩⟩
      rw [eq]
      exact right_mem_affineSpan_pair ..
    let L' := line[ℝ,f g b,f g p]
    have link {q} (hq : q ∈ K) : f g q ∈ L' ↔ q ∈ L :=
      map_mem g (den (mk hb')) (den (xk hp)) (den hq) hbp.1
    have eq : (S.filter (· ∈ L')) = I.image (f g) := by
      ext q
      constructor
      · intro hq
        obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hq
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(link hx).mp hl⟩,rfl⟩
      · intro hq
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (ik hx),(link (ik hx)).mpr (Finset.mem_filter.mp hx).2⟩
    refine ⟨ne',⟨⟨_,Finset.mem_image_of_mem _ (mk hb'),_,Finset.mem_image_of_mem _ (xk hp),ne',rfl⟩,?_⟩⟩
    have he : (L' : Set ℝ²) ∩ S = ↑(S.filter (· ∈ L')) := by ext q; simp [and_comm]
    change ((L' : Set ℝ²) ∩ S).ncard = 4
    rw [he,Set.ncard_coe_finset,eq,Finset.card_image_of_injOn (hij.mono ik)]
    exact four_points hbp.2
end
end MarkedPencil

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R1.H1 := MarkedPencil.result
