import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1
import Mathlib

/-!
Three collinear intersections of anchor secants yield a nonzero rational
polynomial relation on their twelve anchors. Witness-set collisions account
for at most 16 |B| |T| lines. A maximal disjoint family of dependent tuples
controls the remaining lines. Any subbase avoiding the determinant
relation bounds those lines by the number of omitted anchors. This
includes generic plane points and generic parameters of rational plane
curves with three noncollinear rational sample points. The unit circle
uses its stereographic parametrization.

The shared-anchor count uses @bennybuoy's argument in R3.H2.R11.H2.R1.
-/

-- Credit: @kumagi

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1_H2_R1

open EuclideanGeometry

private def cross {R : Type*} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

private def lift {R : Type*} [CommRing R] (p : Fin 2 → R) : Fin 3 → R :=
  ![p 0, p 1, 1]

private def dot {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private def det {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R := dot a (cross b c)

private def intersection {R : Type*} [CommRing R] (a b c d : Fin 2 → R) : Fin 3 → R :=
  cross (cross (lift a) (lift b)) (cross (lift c) (lift d))

private def witnessDet {R : Type*} [CommRing R] (x : Fin 12 → Fin 2 → R) : R :=
  det
    (intersection (x 0) (x 1) (x 2) (x 3))
    (intersection (x 4) (x 5) (x 6) (x 7))
    (intersection (x 8) (x 9) (x 10) (x 11))

private theorem line_coordinate {p a b : ℝ²} (h : p ∈ line[ℝ,a,b]) :
    ∃ t : ℝ, ∀ i : Fin 2, p i = a i + t*(b i-a i) := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  refine ⟨t,fun i => ?_⟩
  rw [← ht,AffineMap.lineMap_apply]
  change t*(b i-a i)+a i = _
  ring

private theorem line_dot_zero {p a b : ℝ²} (h : p ∈ line[ℝ,a,b]) :
    dot (cross (lift (fun i => a i)) (lift (fun i => b i))) (lift (fun i => p i)) = 0 := by
  obtain ⟨t,ht⟩ := line_coordinate h
  simp [dot,cross,lift,ht]
  ring

private theorem collinear_det_zero {p q r : ℝ²} (hr : r ∈ line[ℝ,p,q]) :
    det (lift (fun i => p i)) (lift (fun i => q i)) (lift (fun i => r i)) = 0 := by
  obtain ⟨t,ht⟩ := line_coordinate hr
  simp [det,dot,cross,lift,ht]
  ring

private theorem cross_at_common_point (l m : Fin 3 → ℝ) (p : Fin 2 → ℝ)
    (hl : dot l (lift p)=0) (hm : dot m (lift p)=0) :
    cross l m = fun i => cross l m 2 * lift p i := by
  funext i
  change l 0*p 0+l 1*p 1+l 2*1=0 at hl
  change m 0*p 0+m 1*p 1+m 2*1=0 at hm
  simp only [mul_one] at hl hm
  fin_cases i
  · simp [cross,lift]
    linear_combination l 1 * hm - m 1 * hl
  · simp [cross,lift]
    linear_combination m 0 * hl - l 0 * hm
  · simp [lift]

private theorem intersection_scale {p a b c d : ℝ²}
    (ab : p ∈ line[ℝ,a,b]) (cd : p ∈ line[ℝ,c,d]) :
    ∃ t : ℝ, intersection (fun i => a i) (fun i => b i)
      (fun i => c i) (fun i => d i) = fun i => t * lift (fun j => p j) i := by
  exact ⟨_, cross_at_common_point _ _ _ (line_dot_zero ab) (line_dot_zero cd)⟩

private theorem overlap_det_zero (x : Fin 12 → ℝ²) {p q r : ℝ²}
    (hp : p∈line[ℝ,x 0,x 1] ∧ p∈line[ℝ,x 2,x 3])
    (hq : q∈line[ℝ,x 4,x 5] ∧ q∈line[ℝ,x 6,x 7])
    (hr : r∈line[ℝ,x 8,x 9] ∧ r∈line[ℝ,x 10,x 11])
    (line : r ∈ line[ℝ,p,q]) :
    witnessDet (fun j i => x j i) = 0 := by
  obtain ⟨a,ha⟩ := intersection_scale hp.1 hp.2
  obtain ⟨b,hb⟩ := intersection_scale hq.1 hq.2
  obtain ⟨c,hc⟩ := intersection_scale hr.1 hr.2
  have hzero := collinear_det_zero line
  unfold witnessDet
  simp only [intersection] at ha hb hc ⊢
  rw [ha,hb,hc]
  calc
    _ = a*b*c*(det (lift (fun i => p i)) (lift (fun i => q i)) (lift (fun i => r i))) := by
      simp [det,dot,cross]
      ring
    _ = 0 := by rw [hzero,mul_zero]

private noncomputable def poly : MvPolynomial (Fin 12 × Fin 2) ℚ :=
  witnessDet (fun j i => MvPolynomial.X (j,i))

private theorem evaluation (x : Fin 12 → ℝ²) :
    MvPolynomial.aeval (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2) poly =
      witnessDet (fun j i => x j i) := by
  simp [poly,witnessDet,intersection,det,dot,cross,lift]

private theorem poly_nonzero : poly ≠ 0 := by
  let coords : Fin 12 → Fin 2 → ℚ := fun j i =>
    if i=0 then
      if j=5 then 2 else if j=1 ∨ j=4 ∨ j=6 ∨ j=7 ∨ j=9 then 1 else 0
    else
      if j=11 then 2 else if j=3 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 then 1 else 0
  let eval := MvPolynomial.eval (fun ij : Fin 12 × Fin 2 => coords ij.1 ij.2)
  have value : eval poly = witnessDet coords := by
    dsimp only [eval]
    simp [poly,witnessDet,intersection,det,dot,cross,lift]
  have one : witnessDet coords = 1 := by decide +kernel
  intro zero
  have eq := congrArg eval zero
  rw [value,one,map_zero] at eq
  exact one_ne_zero eq

/-- Three collinear intersections with twelve proposed anchors cannot
have algebraically independent anchor coordinates. -/
theorem collinear_intersections_dependent (x : Fin 12 → ℝ²) {p q r : ℝ²}
    (hp : p∈line[ℝ,x 0,x 1] ∧ p∈line[ℝ,x 2,x 3])
    (hq : q∈line[ℝ,x 4,x 5] ∧ q∈line[ℝ,x 6,x 7])
    (hr : r∈line[ℝ,x 8,x 9] ∧ r∈line[ℝ,x 10,x 11])
    (line : r ∈ line[ℝ,p,q]) :
    ¬ AlgebraicIndependent ℚ (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2) := by
  intro independent
  have zero : MvPolynomial.aeval (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2) poly = 0 :=
    (evaluation x).trans (overlap_det_zero x hp hq hr line)
  exact poly_nonzero (independent (zero.trans (map_zero _).symm))


open Finset
open scoped Classical

private theorem append_injective {α : Type*} {m n : ℕ}
    {f : Fin m → α} {g : Fin n → α} (hf : Function.Injective f) (hg : Function.Injective g)
    (dis : Disjoint (Set.range f) (Set.range g)) : Function.Injective (Fin.append f g) :=
  Fin.append_injective_iff.mpr ⟨hf,hg,fun i j eq =>
    Set.disjoint_left.mp dis (Set.mem_range_self i) ⟨j,eq.symm⟩⟩

private theorem append_range {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (motive := fun i => Fin.append f g i ∈ Set.range f ∪ Set.range g) ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact Or.inl (Set.mem_range_self _)
    · intro j
      simp only [Fin.append_right]
      exact Or.inr (Set.mem_range_self _)
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Fin.castAdd n i,Fin.append_left f g i⟩
    · exact ⟨Fin.natAdd m i,Fin.append_right f g i⟩

private theorem pairwise_witnesses_depend (B : Finset ℝ²)
    (f g h : Fin 4 → ℝ²)
    (fi : Function.Injective f) (gi : Function.Injective g) (hi : Function.Injective h)
    (fB : ∀ i, f i ∈ B) (gB : ∀ i, g i ∈ B) (hB : ∀ i, h i ∈ B)
    (fg : Disjoint (Set.range f) (Set.range g)) (fh : Disjoint (Set.range f) (Set.range h))
    (gh : Disjoint (Set.range g) (Set.range h))
    {p q r : ℝ²} (hp : p∈line[ℝ,f 0,f 1] ∧ p∈line[ℝ,f 2,f 3])
    (hq : q∈line[ℝ,g 0,g 1] ∧ q∈line[ℝ,g 2,g 3])
    (hr : r∈line[ℝ,h 0,h 1] ∧ r∈line[ℝ,h 2,h 3]) (col : r∈line[ℝ,p,q]) :
    ∃ x : Fin 12 → ℝ², Function.Injective x ∧ (∀ i, x i ∈ B) ∧
      (¬ AlgebraicIndependent ℚ (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2)) ∧
      witnessDet (fun j i => x j i) = 0 ∧ Set.range x = Set.range f ∪ (Set.range g ∪ Set.range h) := by
  let x : Fin 12 → ℝ² := Fin.append f (Fin.append g h)
  have d : Disjoint (Set.range f) (Set.range (Fin.append g h)) := by
    rw [append_range]
    apply Set.disjoint_left.mpr
    intro y yf oth
    rcases oth with yg | yh
    · exact Set.disjoint_left.mp fg yf yg
    · exact Set.disjoint_left.mp fh yf yh
  have inj : Function.Injective x := append_injective fi (append_injective gi hi gh) d
  have xB : ∀ i, x i ∈ B := by
    intro i
    have hmem : x i ∈ Set.range x := Set.mem_range_self _
    change x i ∈ Set.range (Fin.append f (Fin.append g h)) at hmem
    rw [append_range,append_range] at hmem
    rcases hmem with ⟨i,e⟩ | (⟨i,e⟩ | ⟨i,e⟩)
    · exact e ▸ fB i
    · exact e ▸ gB i
    · exact e ▸ hB i
  exact ⟨x,inj,xB,collinear_intersections_dependent x hp hq hr col,
    overlap_det_zero x hp hq hr col,by
    change Set.range (Fin.append f (Fin.append g h)) = _
    rw [append_range,append_range]⟩

private theorem shared_anchor {p a b c d : ℝ²}
    (out : p ≠ a) (outb : p ≠ b)
    (in1 : p∈line[ℝ,a,b]) (in2 : p∈line[ℝ,c,d])
    (apart : line[ℝ,a,b] ≠ line[ℝ,c,d]) :
    a≠c ∧ a≠d ∧ b≠c ∧ b≠d := by
  have common {x : ℝ²} (h1 : x ∈ line[ℝ,a,b]) (h2 : x ∈ line[ℝ,c,d]) (ne : p≠x) : False :=
    apart ((affineSpan_pair_eq_of_mem_of_mem_of_ne in1 h1 ne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne in2 h2 ne))
  exact ⟨(fun e => common (left_mem_affineSpan_pair ℝ a b) (by simpa only [e] using left_mem_affineSpan_pair ℝ c d) out),
    (fun e => common (left_mem_affineSpan_pair ℝ a b) (by simpa only [e] using right_mem_affineSpan_pair ℝ c d) out),
    (fun e => common (right_mem_affineSpan_pair ℝ a b) (by simpa only [e] using left_mem_affineSpan_pair ℝ c d) outb),
    (fun e => common (right_mem_affineSpan_pair ℝ a b) (by simpa only [e] using right_mem_affineSpan_pair ℝ c d) outb)⟩


private lemma union_bound {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (f : ι → Finset α) (k : ℕ) (h : ∀ i ∈ I, (f i).card ≤ k) :
    (I.biUnion f).card ≤ I.card * k := calc
  _ ≤ ∑ i ∈ I, (f i).card := card_biUnion_le
  _ ≤ ∑ _i ∈ I, k := sum_le_sum h
  _ = _ := by simp

private lemma secant_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! large
  obtain ⟨S,hS,hfive⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (S : Set ℝ²) (fun p hp => (mem_filter.mp (hS hp)).1) S.finite_toSet
    (by simpa using hfive)
  have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a,fun p hp => ?_⟩
    obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    exact ⟨r,by rw [← hr,AffineMap.lineMap_apply]⟩
  exact col.subset fun p hp => (mem_filter.mp (hS hp)).2

/-- A largest disjoint family hits all members of the original family. -/
private theorem packing_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (W : ι → Finset α) (k d : ℕ)
    (width : ∀ i∈I, (W i).card ≤ k) (nonempty : ∀ i∈I,(W i).Nonempty)
    (degree : ∀ a : α, (I.filter (fun i => a∈W i)).card ≤ d) :
    ∃ J ⊆ I, (J : Set ι).PairwiseDisjoint W ∧ I.card ≤ J.card*(k*d) := by
  classical
  let options : Finset (Finset ι) := I.powerset.filter (fun J : Finset ι => (J:Set ι).PairwiseDisjoint W)
  have has : options.Nonempty := ⟨∅,mem_filter.mpr ⟨by simp,by simp⟩⟩
  obtain ⟨J,hJ,largest⟩ := Finset.exists_max_image options (fun J : Finset ι => J.card) has
  have Jsub : J ⊆ I := mem_powerset.mp (mem_filter.mp hJ).1
  have sep := (mem_filter.mp hJ).2
  let near := fun a : α => I.filter (fun i => a∈W i)
  let touching := fun j : ι => (W j).biUnion near
  have sweep : I ⊆ J.biUnion touching := by
    intro i hi
    by_contra no
    have notJ : i∉J := by
      intro ij
      obtain ⟨a,ha⟩ := nonempty i hi
      exact no (mem_biUnion.mpr ⟨i,ij,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hi,ha⟩⟩⟩)
    have ds : ∀ j∈J, Disjoint (W i) (W j) := by
      intro j hj
      apply Finset.disjoint_left.mpr
      intro a ai aj
      exact no (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨a,aj,mem_filter.mpr ⟨hi,ai⟩⟩⟩)
    have fits : insert i J ∈ options := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hi,Jsub⟩),?_⟩
      rw [coe_insert]
      exact sep.insert_of_notMem notJ ds
    have hmax := largest (insert i J) fits
    rw [card_insert_of_notMem notJ] at hmax
    omega
  refine ⟨J,Jsub,sep,?_⟩
  calc
    _ ≤ (J.biUnion touching).card := card_le_card sweep
    _ ≤ J.card*(k*d) := by
      apply union_bound
      intro j hj
      exact (union_bound (W j) near d (fun a _ => degree a)).trans
        (Nat.mul_le_mul_right d (width j (Jsub hj)))


private def independent (B : Finset ℝ²) : Prop :=
  ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
    AlgebraicIndependent ℚ (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2)

private def determinantFree (B : Finset ℝ²) : Prop :=
  ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
    witnessDet (fun j i => x j i) ≠ 0

theorem determinantFree_of_independent {B : Finset ℝ²} (algebra : independent B) :
    determinantFree B := by
  intro x inj inside zero
  have v : MvPolynomial.aeval (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2) poly = 0 :=
    (evaluation x).trans zero
  exact poly_nonzero (algebra x inj inside (v.trans (map_zero _).symm))

private theorem vertex_cross {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    cross (cross a b) (cross a c) = fun i => det a b c * a i := by
  funext i
  fin_cases i <;> simp [cross,det,dot] <;> ring

private def homogeneousDet {R : Type*} [CommRing R] (x : Fin 12 → Fin 3 → R) : R :=
  det
    (cross (cross (x 0) (x 1)) (cross (x 2) (x 3)))
    (cross (cross (x 4) (x 5)) (cross (x 6) (x 7)))
    (cross (cross (x 8) (x 9)) (cross (x 10) (x 11)))

private theorem triple_homogeneous {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    homogeneousDet (![a,b,a,c,b,c,b,a,c,a,c,b] : Fin 12 → Fin 3 → R) =
      (det a b c)^4 := by
  change det
    (cross (cross a b) (cross a c))
    (cross (cross b c) (cross b a))
    (cross (cross c a) (cross c b)) = _
  rw [vertex_cross, vertex_cross, vertex_cross]
  have turn : det b c a = det a b c := by
    simp [det, dot, cross]
    ring
  have turn' : det c a b = det a b c := by
    simp [det, dot, cross]
    ring
  rw [turn, turn']
  set d := det a b c with hd
  calc
    _ = d^3 * det a b c := by
      simp [det, dot, cross]
      ring
    _ = d^4 := by rw [← hd]; ring

private theorem three_specialization {R : Type*} [CommRing R] (a b c : Fin 2 → R) :
    witnessDet (![a,b,a,c,b,c,b,a,c,a,c,b] : Fin 12 → Fin 2 → R) =
      (det (lift a) (lift b) (lift c))^4 :=
  triple_homogeneous (lift a) (lift b) (lift c)

private theorem cross_scale {R : Type*} [CommRing R] (s t : R) (a b : Fin 3 → R) :
    cross (fun i => s * a i) (fun i => t * b i) =
      fun i => (s * t) * cross a b i := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

private theorem det_scale {R : Type*} [CommRing R] (s t u : R) (a b c : Fin 3 → R) :
    det (fun i => s * a i) (fun i => t * b i) (fun i => u * c i) =
      (s * (t * u)) * det a b c := by
  simp [det, dot, cross_scale]
  ring

private theorem homogeneous_zero {R : Type*} [CommRing R]
    (x : Fin 12 → Fin 2 → R) (s : Fin 12 → R) (hx : witnessDet x = 0) :
    homogeneousDet (fun j i => s j * lift (x j) i) = 0 := by
  simp only [homogeneousDet, cross_scale, det_scale]
  change _ * witnessDet x = 0
  rw [hx, mul_zero]

private noncomputable def paramCoords {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : Fin 3 → Polynomial ℚ) (t : R) : Fin 3 → R :=
  fun i => (F i).eval₂ (algebraMap ℚ R) t

private noncomputable def paramPoly (F : Fin 3 → Polynomial ℚ) : MvPolynomial (Fin 12) ℚ :=
  homogeneousDet (fun j => paramCoords F (MvPolynomial.X j))

private theorem param_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : Fin 3 → Polynomial ℚ) (t : Fin 12 → R) :
    MvPolynomial.aeval t (paramPoly F) = homogeneousDet (fun j => paramCoords F (t j)) := by
  let e : MvPolynomial (Fin 12) ℚ →+* R := (MvPolynomial.aeval t).toRingHom
  have map_det (x : Fin 12 → Fin 3 → MvPolynomial (Fin 12) ℚ) :
      e (homogeneousDet x) = homogeneousDet (fun j i => e (x j i)) := by
    simp [homogeneousDet, det, dot, cross]
  change e (homogeneousDet _) = _
  rw [map_det]
  congr 1
  funext j i
  unfold paramCoords
  rw [Polynomial.hom_eval₂]
  have coeff : e.comp (algebraMap ℚ (MvPolynomial (Fin 12) ℚ)) = algebraMap ℚ R := by
    ext q
    exact (MvPolynomial.aeval t).commutes q
  rw [coeff]
  simp [e]

private theorem paramPoly_ne_zero (F : Fin 3 → Polynomial ℚ) (a b c : ℚ)
    (noncol : det (paramCoords F a) (paramCoords F b) (paramCoords F c) ≠ 0) :
    paramPoly F ≠ 0 := by
  let t : Fin 12 → ℚ := ![a,b,a,c,b,c,b,a,c,a,c,b]
  have coords : (fun j => paramCoords F (t j)) =
      ![paramCoords F a,paramCoords F b,paramCoords F a,paramCoords F c,
        paramCoords F b,paramCoords F c,paramCoords F b,paramCoords F a,
        paramCoords F c,paramCoords F a,paramCoords F c,paramCoords F b] := by
    funext j
    fin_cases j <;> rfl
  intro h
  have he := congrArg (MvPolynomial.aeval t) h
  rw [param_eval, coords, triple_homogeneous, map_zero] at he
  exact pow_ne_zero 4 noncol he

/-- Independent parameters on a rationally parametrized plane curve satisfy
the anchor determinant condition when three rational samples are noncollinear.
Polynomial numerators and the common denominator are used in homogeneous
coordinates. -/
theorem determinantFree_of_rational_param (B : Finset ℝ²) (F : Fin 3 → Polynomial ℚ)
    (t : ℝ² → ℝ) (a b c : ℚ)
    (noncol : det (paramCoords F a) (paramCoords F b) (paramCoords F c) ≠ 0)
    (curve : ∀ p∈B, ∀ i : Fin 2,
      (F i.castSucc).eval₂ (algebraMap ℚ ℝ) (t p) =
        (F 2).eval₂ (algebraMap ℚ ℝ) (t p) * p i)
    (params : ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
      AlgebraicIndependent ℚ (fun j => t (x j))) : determinantFree B := by
  intro x inj inside zero
  let s : Fin 12 → ℝ := fun j => (F 2).eval₂ (algebraMap ℚ ℝ) (t (x j))
  have coords : (fun j => paramCoords F (t (x j))) = fun j i => s j * lift (fun k => x j k) i := by
    funext j i
    fin_cases i
    · exact curve (x j) (inside j) 0
    · exact curve (x j) (inside j) 1
    · simp [paramCoords, lift, s]
  have he : MvPolynomial.aeval (fun j => t (x j)) (paramPoly F) = 0 := by
    rw [param_eval, coords, homogeneous_zero _ _ zero]
  exact paramPoly_ne_zero F a b c noncol (params x inj inside (he.trans (map_zero _).symm))

/-- The unit circle, away from the stereographic pole, has the determinant
condition for algebraically independent stereographic parameters. -/
theorem determinantFree_of_unitCircle (B : Finset ℝ²)
    (circle : ∀ p∈B, p 0 ^ 2 + p 1 ^ 2 = 1)
    (pole : ∀ p∈B, p 0 ≠ -1)
    (params : ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
      AlgebraicIndependent ℚ (fun j => x j 1 / (1 + x j 0))) : determinantFree B := by
  let F : Fin 3 → Polynomial ℚ :=
    ![1 - Polynomial.X ^ 2, 2 * Polynomial.X, 1 + Polynomial.X ^ 2]
  let t : ℝ² → ℝ := fun p => p 1 / (1 + p 0)
  apply determinantFree_of_rational_param B F t 0 1 (-1) _ _ params
  · have p₀ : paramCoords F (0 : ℚ) = ![1, 0, 1] := by
      funext i
      fin_cases i <;> norm_num [F, paramCoords]
    have p₁ : paramCoords F (1 : ℚ) = ![0, 2, 2] := by
      funext i
      fin_cases i <;> norm_num [F, paramCoords]
    have p₂ : paramCoords F (-1 : ℚ) = ![0, -2, 2] := by
      funext i
      fin_cases i <;> norm_num [F, paramCoords]
    rw [p₀, p₁, p₂]
    norm_num [det, dot, cross, Matrix.cons_val_two]
  · intro p hp i
    have hc := circle p hp
    have hd : 1 + p 0 ≠ 0 := by
      intro he
      apply pole p hp
      linarith
    fin_cases i
    · simp [F, t]
      field_simp
      nlinarith [congrArg (fun z : ℝ => p 0 * z) hc]
    · simp [F, t]
      field_simp
      nlinarith [congrArg (fun z : ℝ => p 1 * z) hc]

private noncomputable def graphCoords {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial ℚ) (t : R) : Fin 2 → R :=
  ![t,f.eval₂ (algebraMap ℚ R) t]

private noncomputable def graphPoly (f : Polynomial ℚ) : MvPolynomial (Fin 12) ℚ :=
  witnessDet (fun j => graphCoords f (MvPolynomial.X j))

private theorem map_witnessDet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Fin 12 → Fin 2 → R) :
    f (witnessDet x) = witnessDet (fun j i => f (x j i)) := by
  simp [witnessDet,intersection,det,dot,cross,lift]

private theorem graph_eval {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Polynomial ℚ) (t : Fin 12 → R) :
    MvPolynomial.aeval t (graphPoly f) = witnessDet (fun j => graphCoords f (t j)) := by
  have map_poly (j : Fin 12) :
      MvPolynomial.aeval t (f.eval₂ (algebraMap ℚ (MvPolynomial (Fin 12) ℚ)) (MvPolynomial.X j)) =
        f.eval₂ (algebraMap ℚ R) (t j) := by
    change (MvPolynomial.aeval t).toRingHom
      (f.eval₂ (algebraMap ℚ (MvPolynomial (Fin 12) ℚ)) (MvPolynomial.X j)) = _
    rw [Polynomial.hom_eval₂]
    have coefficient : (MvPolynomial.aeval t).toRingHom.comp
        (algebraMap ℚ (MvPolynomial (Fin 12) ℚ)) = algebraMap ℚ R := by
      apply RingHom.ext
      intro a
      exact (MvPolynomial.aeval t).commutes a
    rw [coefficient]
    simp
  unfold graphPoly
  change (MvPolynomial.aeval t).toRingHom (witnessDet _) = _
  rw [map_witnessDet]
  congr 1
  funext j i
  fin_cases i
  · simp [graphCoords]
  · exact map_poly j

private theorem graphPoly_nonzero (f : Polynomial ℚ) (u v w : ℚ)
    (noncol : det (lift (graphCoords f u)) (lift (graphCoords f v)) (lift (graphCoords f w)) ≠ 0) :
    graphPoly f ≠ 0 := by
  let t : Fin 12 → ℚ := ![u,v,u,w,v,w,v,u,w,u,w,v]
  let a := graphCoords f u
  let b := graphCoords f v
  let c := graphCoords f w
  have coords : (fun j => graphCoords f (t j)) = ![a,b,a,c,b,c,b,a,c,a,c,b] := by
    funext j
    fin_cases j <;> rfl
  intro zero
  have h := congrArg (MvPolynomial.aeval t) zero
  rw [graph_eval,coords,three_specialization,map_zero] at h
  exact (pow_ne_zero 4 noncol) h

/-- Any rational polynomial graph with three noncollinear rational sample
points satisfies the determinant condition at independent parameters. -/
theorem determinantFree_of_graph (B : Finset ℝ²) (f : Polynomial ℚ) (u v w : ℚ)
    (noncol : det (lift (graphCoords f u)) (lift (graphCoords f v)) (lift (graphCoords f w)) ≠ 0)
    (curve : ∀ p∈B, p 1=f.eval₂ (algebraMap ℚ ℝ) (p 0))
    (params : ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
      AlgebraicIndependent ℚ (fun j => x j 0)) : determinantFree B := by
  intro x inj inside zero
  have coords : (fun j i => x j i) = fun j => graphCoords f (x j 0) := by
    funext j i
    fin_cases i
    · rfl
    · exact curve (x j) (inside j)
  have ev : MvPolynomial.aeval (fun j => x j 0) (graphPoly f) = 0 := by
    rw [graph_eval,← coords,zero]
  exact graphPoly_nonzero f u v w noncol (params x inj inside (ev.trans (map_zero _).symm))

/-- For a nonlinear rational polynomial, three noncollinear rational
sample points exist. -/
theorem determinantFree_of_nonaffine_graph (B : Finset ℝ²) (f : Polynomial ℚ)
    (nonaffine : ∀ b a : ℚ, f ≠ Polynomial.C b + Polynomial.C a * Polynomial.X)
    (curve : ∀ p∈B, p 1=f.eval₂ (algebraMap ℚ ℝ) (p 0))
    (params : ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
      AlgebraicIndependent ℚ (fun j => x j 0)) : determinantFree B := by
  let g : Polynomial ℚ := Polynomial.C (f.eval 0) +
    Polynomial.C (f.eval 1-f.eval 0) * Polynomial.X
  obtain ⟨w, hw⟩ : ∃ w : ℚ, f.eval w ≠ g.eval w := by
    by_contra! all
    exact nonaffine _ _ (Polynomial.funext all)
  apply determinantFree_of_graph B f 0 1 w _ curve params
  have point (z : ℚ) : lift (graphCoords f z) = ![z,f.eval z,1] := by
    funext i
    fin_cases i <;> simp [lift,graphCoords,Algebra.algebraMap_self,Polynomial.eval₂_id]
  have detValue : det (lift (graphCoords f (0:ℚ))) (lift (graphCoords f (1:ℚ)))
      (lift (graphCoords f w)) = f.eval w-g.eval w := by
    rw [point,point,point]
    simp [det,dot,cross,g,Matrix.cons_val_one,Matrix.cons_val_two]
    ring
  rw [detValue]
  exact sub_ne_zero.mpr hw

/-- In particular, a parabola with independent anchor parameters satisfies
the determinant condition. -/
theorem determinantFree_of_parabola (B : Finset ℝ²)
    (curve : ∀ p∈B, p 1=(p 0)^2)
    (params : ∀ x : Fin 12 → ℝ², Function.Injective x → (∀ i, x i∈B) →
      AlgebraicIndependent ℚ (fun j => x j 0)) : determinantFree B := by
  apply determinantFree_of_graph B (Polynomial.X^2) 0 1 2 _ _ params
  · norm_num [graphCoords,det,dot,cross,lift]
    decide +kernel
  · intro p hp
    simpa using curve p hp

/-- A family of disjoint dependent anchor tuples of the given size. -/
private def blocks (B : Finset ℝ²) (m : ℕ) : Prop :=
  ∃ x : Fin m → Fin 12 → ℝ²,
    (∀ j, Function.Injective (x j) ∧ (∀ i, x j i ∈ B) ∧
      (¬ AlgebraicIndependent ℚ (fun ij : Fin 12 × Fin 2 => x j ij.1 ij.2)) ∧
      witnessDet (fun k i => x j k i) = 0) ∧
    (Set.univ : Set (Fin m)).PairwiseDisjoint (fun j => Set.range (x j))

/-- The four-point lines are counted by collisions and by the maximum number
of disjoint dependent anchor tuples. -/
theorem anchor_packing_bound (T B : Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : ∀ p ∈ T, p∈B ∨ ∃ a∈B, ∃ b∈B, ∃ c∈B, ∃ d∈B,
      a≠b ∧ c≠d ∧ line[ℝ,a,b]≠line[ℝ,c,d] ∧ p∈line[ℝ,a,b] ∧ p∈line[ℝ,c,d])
    (rich : ∀ L∈A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)) :
    ∃ m, blocks B m ∧ (A.card ≤ 16*B.card*T.card + 48*B.card*T.card*m) ∧
      ∀ D, determinantFree D → A.card ≤ 16*B.card*T.card + 4*B.card*T.card*(B \ D).card := by
  classical
  let U := T \ B
  have pick (p : ℝ²) (hp : p∈U) :
      ∃ w : Fin 4 → ℝ², Function.Injective w ∧ (∀ i, w i∈B) ∧
        (p∈line[ℝ,w 0,w 1] ∧ p∈line[ℝ,w 2,w 3]) ∧
        ∀ i, ∃ z∈B, p∈line[ℝ,w i,z] := by
    obtain ⟨ht,out⟩ := mem_sdiff.mp hp
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,distinct,haLine,hcLine⟩ :=
      (gen p ht).resolve_left out
    have hpa : p≠a := fun eq => out (eq.symm ▸ ha)
    have hpb : p≠b := fun eq => out (eq.symm ▸ hb)
    obtain ⟨ac,ad,bc,bd⟩ := shared_anchor hpa hpb haLine hcLine distinct
    let w : Fin 4 → ℝ² := ![a,b,c,d]
    refine ⟨w,?_ , ?_,⟨haLine,hcLine⟩,?_⟩
    · intro i j same
      fin_cases i <;> fin_cases j <;>
        simp [w,hab,hcd,ac,ad,bc,bd,Ne.symm hab,Ne.symm hcd,
          Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd] at same ⊢
    · intro i
      fin_cases i
      exacts [ha,hb,hc,hd]
    · intro i
      fin_cases i
      · exact ⟨b,hb,haLine⟩
      · refine ⟨a,ha,?_⟩
        change p∈line[ℝ,b,a]
        simpa only [Set.pair_comm b a] using haLine
      · exact ⟨d,hd,hcLine⟩
      · refine ⟨c,hc,?_⟩
        change p∈line[ℝ,d,c]
        simpa only [Set.pair_comm d c] using hcLine
  choose! witness inject anchor lines partner using pick
  let W (p : ℝ²) := (univ : Finset (Fin 4)).image (witness p)
  have wsize (p : ℝ²) : (W p).card ≤ 4 := by
    exact card_image_le.trans_eq (by simp)
  let near (a : ℝ²) := B.biUnion (fun b => T.filter (fun p => p ∈ line[ℝ,a,b]))
  let nbr (p : ℝ²) := (W p).biUnion near
  have nsize (p : ℝ²) : (nbr p).card ≤ 16*B.card := calc
    _ ≤ (W p).card*(B.card*4) := by
      apply union_bound
      intro b _
      exact union_bound B _ 4 (fun r _ => secant_bound T cap b r)
    _ ≤ 4*(B.card*4) := Nat.mul_le_mul_right _ (wsize p)
    _ = _ := by ring
  let collisions := U.biUnion (fun p => (nbr p).image (fun r => line[ℝ,p,r]))
  have count : collisions.card ≤ U.card*(16*B.card) :=
    union_bound _ _ _ (fun p _ => card_image_le.trans (nsize p))
  let I := A \ collisions
  have witnessOfLine (L : AffineSubspace ℝ ℝ²) (hL : L∈I) :
      ∃ x : Fin 12 → ℝ², Function.Injective x ∧ (∀ i, x i ∈ B) ∧
        (¬ AlgebraicIndependent ℚ (fun ij : Fin 12 × Fin 2 => x ij.1 ij.2)) ∧
        witnessDet (fun j i => x j i) = 0 ∧ (∀ a ∈ Set.range x, ∃ p∈U, p∈L ∧ a∈Set.range (witness p)) := by
    obtain ⟨hL,good⟩ := mem_sdiff.mp hL
    obtain ⟨⟨p,hpu,q,hqu,pq,eqL⟩,cnt⟩ := rich L hL
    have pL : p∈L := eqL ▸ left_mem_affineSpan_pair ℝ p q
    have qL : q∈L := eqL ▸ right_mem_affineSpan_pair ℝ p q
    let V := U.filter (fun x => x∈L)
    have cv : V.card=4 := by
      rw [← Set.ncard_coe_finset, show (V:Set ℝ²) = (L:Set ℝ²) ∩ (U:Set ℝ²) by
        ext a; simp [V,and_comm]]
      exact cnt
    have third : ∃ r∈V, r∉({p,q}:Finset ℝ²) := by
      by_contra! no
      have sub : V⊆({p,q}:Finset ℝ²) := fun r hr => no r hr
      have low := card_le_card sub
      rw [cv,Finset.card_pair pq] at low
      omega
    obtain ⟨r,hr,houtside⟩ := third
    obtain ⟨hru,rL⟩ := mem_filter.mp hr
    have rP : r≠p := fun e => houtside (by simp [e])
    have rQ : r≠q := fun e => houtside (by simp [e])
    have sep {x y : ℝ²} (xu : x∈U) (yu : y∈U) (xL : x∈L) (yL : y∈L) (ne : x≠y) :
        Disjoint (Set.range (witness x)) (Set.range (witness y)) := by
      apply Set.disjoint_left.mpr
      rintro a ⟨i,ai⟩ ⟨j,aj⟩
      have aw : a∈W x := mem_image.mpr ⟨i,mem_univ _,ai⟩
      obtain ⟨b,bB,yline⟩ := partner y yu j
      have yn : y∈nbr x := mem_biUnion.mpr ⟨a,aw,mem_biUnion.mpr
        ⟨b,bB,mem_filter.mpr ⟨(mem_sdiff.mp yu).1,by rwa [← aj]⟩⟩⟩
      apply good
      apply mem_biUnion.mpr
      refine ⟨x,xu,mem_image.mpr ⟨y,yn,?_⟩⟩
      rw [← eqL] at xL yL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne xL yL ne
    obtain ⟨x,xi,xB,dep,zero,hx⟩ := pairwise_witnesses_depend B (witness p) (witness q) (witness r)
      (inject p hpu) (inject q hqu) (inject r hru) (anchor p hpu) (anchor q hqu) (anchor r hru)
      (sep hpu hqu pL qL pq) (sep hpu hru pL rL rP.symm) (sep hqu hru qL rL rQ.symm)
      (lines p hpu) (lines q hqu) (lines r hru) (eqL.symm ▸ rL)
    refine ⟨x,xi,xB,dep,zero,?_⟩
    intro a ha
    rw [hx] at ha
    rcases ha with ap | (aq | ar)
    · exact ⟨p,hpu,pL,ap⟩
    · exact ⟨q,hqu,qL,aq⟩
    · exact ⟨r,hru,rL,ar⟩
  choose! x xi xB dep zero source using witnessOfLine
  let F (L : AffineSubspace ℝ ℝ²) := (univ : Finset (Fin 12)).image (x L)
  have fwidth : ∀ L∈I, (F L).card ≤ 12 := fun L _ => card_image_le.trans_eq (by simp)
  have fne : ∀ L∈I, (F L).Nonempty := fun L _ => ⟨x L 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  have degree (a : ℝ²) : (I.filter (fun L => a∈F L)).card ≤ B.card*4*T.card := by
    let nearby := (near a).biUnion (fun p => T.image (fun q => line[ℝ,p,q]))
    have incl : I.filter (fun L => a∈F L) ⊆ nearby := by
      intro L hL
      obtain ⟨LI,fa⟩ := mem_filter.mp hL
      obtain ⟨i,_,eq⟩ := mem_image.mp fa
      obtain ⟨p,pu,pL,hp⟩ := source L LI a ⟨i,eq⟩
      obtain ⟨j,hj⟩ := hp
      obtain ⟨b,bB,hpb⟩ := partner p pu j
      have pnear : p∈near a := mem_biUnion.mpr
        ⟨b,bB,mem_filter.mpr ⟨(mem_sdiff.mp pu).1,by rwa [← hj]⟩⟩
      obtain ⟨⟨q,qu,r,ru,qr,eqL⟩,_⟩ := rich L (mem_sdiff.mp LI).1
      have qL : q∈L := eqL ▸ left_mem_affineSpan_pair ℝ q r
      have rL : r∈L := eqL ▸ right_mem_affineSpan_pair ℝ q r
      have contained {w : ℝ²} (wu : w∈U) (wL : w∈L) (ne : p≠w) : L∈nearby := by
        refine mem_biUnion.mpr ⟨p,pnear,mem_image.mpr ⟨w,(mem_sdiff.mp wu).1,?_⟩⟩
        rw [← eqL] at pL wL ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne pL wL ne
      by_cases pq : p=q
      · exact contained ru rL (pq ▸ qr)
      · exact contained qu qL pq
    calc
      _ ≤ nearby.card := card_le_card incl
      _ ≤ (near a).card*T.card := union_bound _ _ _ (fun _ _ => card_image_le)
      _ ≤ B.card*4*T.card := Nat.mul_le_mul_right _ (union_bound B _ 4 (fun b _ => secant_bound T cap a b))
  obtain ⟨J,JI,sep,Jcount⟩ := packing_bound I F 12 (B.card*4*T.card) fwidth fne degree
  let e : J ≃ Fin J.card := (Fintype.equivFin J).trans (finCongr (Fintype.card_coe J))
  have pack : blocks B J.card := by
    refine ⟨fun j => x (e.symm j),?_,?_⟩
    · intro j
      have inI := JI (e.symm j).property
      exact ⟨xi _ inI,xB _ inI,dep _ inI,zero _ inI⟩
    · intro i hi j hj ij
      apply Set.disjoint_left.mpr
      rintro a ⟨u,hu⟩ ⟨v,hv⟩
      have ne : (e.symm i).val ≠ (e.symm j).val :=
        fun eq => ij (e.symm.injective (Subtype.ext eq))
      exact Finset.disjoint_left.mp (sep (e.symm i).property (e.symm j).property ne)
        (mem_image.mpr ⟨u,mem_univ _,hu⟩) (mem_image.mpr ⟨v,mem_univ _,hv⟩)
  have cover : A ⊆ I ∪ collisions := by
    intro L hL
    by_cases bad : L∈collisions
    · exact mem_union_right _ bad
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hL,bad⟩)
  have collBound : collisions.card ≤ T.card*(16*B.card) :=
    count.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
  have countPieces : A.card ≤ I.card+collisions.card :=
    (card_le_card cover).trans (card_union_le _ _)
  refine ⟨J.card,pack,?_,?_⟩
  · calc
      _ ≤ I.card+collisions.card := countPieces
      _ ≤ J.card*(12*(B.card*4*T.card)) + T.card*(16*B.card) := Nat.add_le_add Jcount collBound
      _ = _ := by ring
  · intro D algebra
    let through (a : ℝ²) := I.filter (fun L => a∈F L)
    have allNear : I ⊆ (B \ D).biUnion through := by
      intro L LI
      have outside : ∃ a∈F L, a∉D := by
        by_contra! all
        exact algebra (x L) (xi L LI) (fun i =>
          all (x L i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)) (zero L LI)
      obtain ⟨a,aF,aD⟩ := outside
      obtain ⟨i,_,eq⟩ := mem_image.mp aF
      have aB : a∈B := eq ▸ xB L LI i
      exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨aB,aD⟩,mem_filter.mpr ⟨LI,aF⟩⟩
    have small : I.card ≤ (B \ D).card*(B.card*4*T.card) :=
      (card_le_card allNear).trans (union_bound _ _ _ (fun a _ => degree a))
    calc
      _ ≤ I.card+collisions.card := countPieces
      _ ≤ (B \ D).card*(B.card*4*T.card) + T.card*(16*B.card) := Nat.add_le_add small collBound
      _ = _ := by ring

private def problemFor (extra : ℕ → ℕ → Finset ℝ² → Prop) : Prop :=
  ∀ s C : ℕ, 4 ≤ s → 5 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 4 * T.card < B.card ^ 2 → B.card ^ 2 ≤ C * T.card → extra s C B →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
      3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) →
      4 * s * A.card < T.card ^ 2

/-- Disjoint dependent tuples account for the lines left after witness collisions. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, p∈B ∨ ∃ a∈B, ∃ b∈B, ∃ c∈B, ∃ d∈B,
      a≠b ∧ c≠d ∧ line[ℝ,a,b]≠line[ℝ,c,d] ∧ p∈line[ℝ,a,b] ∧ p∈line[ℝ,c,d]) →
    (∀ L∈A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)) →
    ∃ m, blocks B m ∧ (A.card ≤ 16*B.card*T.card + 48*B.card*T.card*m) ∧
      ∀ D, determinantFree D → A.card ≤ 16*B.card*T.card + 4*B.card*T.card*(B \ D).card

theorem packing_case : H1 := anchor_packing_bound

private theorem density_forces_count {s C t b a m k : ℕ} (large : (128*s)^2*C < t)
    (bpos : 0 < b) (budget : b^2 ≤ C*t) (dense : t^2 ≤ 4*s*a)
    (count : a ≤ 16*b*t + k*b*t*m) : b ≤ 8*k*s*C*m := by
  let K : ℕ := 128*s
  have ht : 0<t := by omega
  have sq : (K*b)^2 < t^2 := calc
    _ = K^2*b^2 := by ring
    _ ≤ K^2*(C*t) := Nat.mul_le_mul_left _ budget
    _ = (K^2*C)*t := by ring
    _ < t*t := Nat.mul_lt_mul_of_pos_right large ht
    _ = _ := by ring
  have scale : K*b < t := by nlinarith only [sq]
  have small : 2*((4*s)*(16*b*t)) ≤ t*t := calc
    _ = (K*b)*t := by dsimp [K]; ring
    _ ≤ t*t := Nat.mul_le_mul_right _ scale.le
  have twice := Nat.mul_le_mul_left 2 (dense.trans (Nat.mul_le_mul_left (4*s) count))
  have force : t*t ≤ (8*k*s*b*m)*t := by nlinarith only [twice,small]
  have bound : t ≤ 8*k*s*b*m := Nat.le_of_mul_le_mul_right force ht
  have forced : b*b ≤ (8*k*s*C*m)*b := calc
    _ = b^2 := by ring
    _ ≤ C*t := budget
    _ ≤ C*(8*k*s*b*m) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right forced bpos

/-- The remaining case has linearly many disjoint dependent anchor tuples. -/
def H2 : Prop := problemFor (fun s C B =>
  (∃ m, blocks B m ∧ B.card ≤ 384*s*C*m) ∧
  ∀ D, determinantFree D → B.card ≤ 32*s*C*(B \ D).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1.H2 := by
  intro packing residual s C hs hC
  obtain ⟨N,res⟩ := residual s C hs hC
  refine ⟨max N ((128*s)^2*C+1),?_⟩
  intro T B big cap sub low budget gen expansion A rich doubles pairs
  by_contra! dense
  obtain ⟨m,pack,count,robust⟩ := packing T B A cap gen (fun L hL => (rich L hL).1)
  have huge : (128*s)^2*C < T.card := by
    have le := (le_max_right N ((128*s)^2*C+1)).trans big
    omega
  have bpos : 0<B.card := by
    by_contra! zero
    have e : B.card=0 := by omega
    simp [e] at low
  have mlarge : B.card ≤ 384*s*C*m :=
    density_forces_count huge bpos budget dense count
  have robustLarge (D : Finset ℝ²) (algebra : determinantFree D) : B.card ≤ 32*s*C*(B \ D).card :=
    density_forces_count huge bpos budget dense (robust D algebra)
  exact (Nat.not_lt_of_ge dense)
    (res T B ((le_max_left ..).trans big) cap sub low budget ⟨⟨m,pack,mlarge⟩,robustLarge⟩
      gen expansion A rich doubles pairs)

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1_H2_R1
