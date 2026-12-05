import OMAStatements.S_oeis_a346575

-- Credit: @minimumnz
/-!
# Tetrahedral edge counts

Both conjectures hold. In fact a(n)=c*n^6+O(n^5) and a(n) is not even eventually a quasipolynomial. Here are two independent arguments for nonpolynomiality.

For the limit let S be the subset of (0,1]^6 giving a nondegenerate tetrahedron in some order. For each labeling, let q_ij be the squares of the six lengths. The Gram matrix on the three vectors from vertex 0 has diagonal q_0i and off-diagonal (q_0i+q_0j-q_ij)/2. Positive definiteness is necessary and sufficient by the Gram factorization and the distance formula. With five lengths fixed the matrix depends affinely on the square of the sixth. The cone of positive-definite matrices is convex, and squaring is increasing on [0,1], so every such one-coordinate section of each labeling is an interval. There are at most 30 inequivalent labelings (720 permutations/24 vertex symmetries). Every section of S is consequently a union of at most 30 disjoint intervals. On a right-endpoint mesh j/n, 1<=j<=n, the normalized number of grid points in an interval differs from its length by at most 2/n, regardless of endpoint conventions. Apply the product of the six mesh averages to the indicator of S and replace one average at a time by integration on [0,1]. Fubini and the section bound give |a(n)/n^6-volume(S)|<=360/n; this proves the stronger error estimate. All the functions are measurable because the principal-minor inequalities are polynomial.

For the stronger obstruction, cycle the first five positions of the six-tuple. Contributions of orbits of size five vanish modulo five, and the fixed tuples have lengths (u,u,u,u,u,v), with 1<=u,v<=n. They form a tetrahedron exactly when v<sqrt(3)*u: put the endpoints of an edge of length u on an axis, then the endpoints of the exceptional edge must lie on the circle of radius sqrt(3)*u/2 in the perpendicular bisector plane. The attainable noncoplanar chord lengths constitute (0,sqrt(3)*u). Therefore adding the last row and column in the fixed-tuple count gives
  a(n)-a(n-1) = 2*n-1-floor(n/sqrt(3)) (mod 5), n>=1.
Indeed u=n admits all n choices, and v=n with u<n admits n-1-floor(n/sqrt(3)) choices. An eventually rational quasipolynomial taking integer values is eventually periodic modulo five: clear all coefficient denominators by D and take a shift T divisible by both the period and 5D. Thus floor(n/sqrt(3)) would be eventually periodic mod 5 as well after taking T divisible by five. But floor((n+T)/sqrt(3))-floor(n/sqrt(3)) takes only two consecutive integer values. Its residue would be fixed, so the difference would be constant, say c, for all large n. Iteration and division by the number of shifts yield T/sqrt(3)=c, contradicting irrationality. This also precludes any eventual real polynomial formula, since interpolation at sufficiently many integer arguments makes an integer-valued real polynomial rational.

For a shorter finite certificate of the literal second conjunct, independent integer arithmetic with the Gram principal minors gives a(0..7)=0,1,43,327,1792,6139,17607,43291. To reproduce it: iterate over nondecreasing 6-tuples in [1,n], try the 30 edge assignments modulo vertex permutations, and add 6!/product of multiplicity factorials if at least one succeeds. The first sixth forward difference is 1752 and the second is -1458. Any matching polynomial has degree at most six since 0<=a(n)<=n^6; its sixth difference must be constant. Even the first difference 1752>6! already contradicts the bound on the leading coefficient. Source definition: https://oeis.org/A346575 ; edge criteria: Wirth and Dreiding, https://doi.org/10.4171/em/129 .
-/

namespace OMA.A346575_Tetrahedra

open Classical OMA.S_oeis_a346575 Filter Finset Set MeasureTheory
open scoped Topology Pointwise nonZeroDivisors
/-- The normalized real edge region has null boundary (Gram principal-minor criterion). -/
def RegionRegularity : Prop := ∀ S : Set (Fin 6 → ℝ),
  (∀ x, x ∈ S ↔ (∀ i, 0<x i ∧ x i≤1) ∧
    ∃ (σ : Equiv.Perm (Fin 6)) (P : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ P ∧ ∀ j, dist (P (edge j).1) (P (edge j).2)=x (σ j)) →
    MeasurableSet S ∧ volume (frontier S)=0

/-- The chord criterion for a tetrahedron with five equal edges. -/
def FiveEqualEdges : Prop := ∀ u v : ℕ, 0<u → 0<v →
  (IsTetra ![u,u,u,u,u,v] ↔ (v:ℝ)<Real.sqrt 3*u)

lemma tetra_reindex (v : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 6)) :
    IsTetra v → IsTetra (v ∘ σ) := by
  rintro ⟨τ,P,h,edges⟩
  exact ⟨τ.trans σ.symm,P,h,fun j => by simpa using edges j⟩

/-- Rotation of the first five positions removes all but the five-equal tuples modulo five. -/
lemma fixed_count (n : ℕ) :
    a n ≡ (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun t : ℕ × ℕ => IsTetra ![t.1,t.1,t.1,t.1,t.1,t.2])).card [MOD 5] := by
  classical
  let S := (Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter IsTetra
  let B := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun t : ℕ × ℕ => IsTetra ![t.1,t.1,t.1,t.1,t.1,t.2])
  let σ : Equiv.Perm (Fin 6) := {
    toFun := ![1,2,3,4,0,5]
    invFun := ![4,0,1,2,3,5]
    left_inv := by decide
    right_inv := by decide }
  let rot : Function.End S := fun x => ⟨x.val ∘ σ, by
    obtain ⟨hx,ht⟩ := Finset.mem_filter.mp x.property
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hx (σ i)),
      tetra_reindex _ σ ht⟩⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have period : rot ^ 5 ^ 1=1 := by
    apply funext; intro x; apply Subtype.ext; apply funext; intro i
    change x.val (σ (σ (σ (σ (σ i)))))=x.val i
    fin_cases i <;> rfl
  have count := Equiv.Perm.card_fixedPoints_modEq period
  have shape (x : rot.fixedPoints) (i : Fin 6) :
      x.val.val i=(![x.val.val 0,x.val.val 0,x.val.val 0,x.val.val 0,x.val.val 0,x.val.val 5]) i := by
    have h (j : Fin 6) : x.val.val (σ j) = x.val.val j :=
      congrArg (fun v : S => v.val j) x.property
    have h1 := h 0; have h2 := h 1; have h3 := h 2; have h4 := h 3
    change x.val.val 1=x.val.val 0 at h1
    change x.val.val 2=x.val.val 1 at h2
    change x.val.val 3=x.val.val 2 at h3
    change x.val.val 4=x.val.val 3 at h4
    fin_cases i <;> simp [h1,h2,h3,h4]
  let equiv : rot.fixedPoints ≃ B := {
    toFun := fun x => ⟨(x.val.val 0,x.val.val 5),by
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp x.val.property
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hx 0,
        Fintype.mem_piFinset.mp hx 5⟩,(funext (shape x)) ▸ he⟩⟩
    invFun := fun t => ⟨⟨![t.val.1,t.val.1,t.val.1,t.val.1,t.val.1,t.val.2],by
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp t.property
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp ht
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,he⟩
      intro i; fin_cases i <;> first | exact h1 | exact h2⟩,by
        apply Subtype.ext; apply funext; intro i; fin_cases i <;> rfl⟩
    left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; exact (funext (shape x)).symm
    right_inv := fun t => by apply Subtype.ext; rfl }
  change S.card ≡ B.card [MOD 5]
  simpa only [Fintype.card_congr equiv,Fintype.card_coe] using count

/-- An irrational Beatty floor sequence cannot be eventually periodic modulo five. -/
lemma irrational_floor_obstruction (α : ℝ) (irr : Irrational α) (T N : ℕ) (ht : 0<T)
    (period : ∀ n ≥ N, ⌊(n+T:ℕ)*α⌋ ≡ ⌊(n:ℝ)*α⌋ [ZMOD 5]) : False := by
  let g (n : ℕ) := ⌊(n:ℝ)*α⌋
  let c := g (N+T)-g N
  have diff (n : ℕ) (hn : N≤n) : g (n+T)-g n=c := by
    have range' (j : ℕ) : ⌊(T:ℝ)*α⌋≤g (j+T)-g j ∧ g (j+T)-g j≤⌊(T:ℝ)*α⌋+1 := by
      dsimp only [g]; push_cast; rw [add_mul]
      have h := Int.le_floor_add ((j:ℝ)*α) ((T:ℝ)*α)
      have h' := Int.le_floor_add_floor ((j:ℝ)*α) ((T:ℝ)*α)
      omega
    have m := period n hn
    have m' := period N le_rfl
    change g (n+T)%5=g n%5 at m
    change g (N+T)%5=g N%5 at m'
    have := range' n; have := range' N
    dsimp only [c]; omega
  have iter (k : ℕ) : g (N+k*T)=g N+k*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := diff (N+k*T) (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc]
      push_cast; rw [add_mul,one_mul]; omega
  have bound (k : ℕ) : |(T*α-c)*(k:ℝ)|≤2 := by
    have h := Int.floor_le ((N+k*T:ℕ)*α)
    have h' := Int.lt_floor_add_one ((N+k*T:ℕ)*α)
    change ((g (N+k*T):ℤ):ℝ)≤_ at h
    change _ < ((g (N+k*T):ℤ):ℝ)+1 at h'
    rw [iter] at h h'; push_cast at h h'
    have hN := Int.floor_le ((N:ℝ)*α)
    have hN' := Int.lt_floor_add_one ((N:ℝ)*α)
    change ((g N:ℤ):ℝ)≤_ at hN
    change _ < ((g N:ℤ):ℝ)+1 at hN'
    rw [abs_le]; constructor <;> nlinarith
  have eq : (T:ℝ)*α-c=0 := by
    by_contra ne
    have pos := abs_pos.mpr ne
    obtain ⟨k,hk⟩ := exists_nat_gt (2/|(T:ℝ)*α-c|)
    have h := (div_lt_iff₀ pos).mp hk
    have b := bound k
    rw [abs_mul,show |(k:ℝ)|=(k:ℝ) from abs_of_nonneg (Nat.cast_nonneg k)] at b
    linarith [mul_comm (k:ℝ) |(T:ℝ)*α-c|]
  apply irr
  refine ⟨(c:ℚ)/(T:ℚ),?_⟩
  push_cast
  apply (div_eq_iff (by positivity : (T:ℝ)≠0)).mpr
  linarith [mul_comm (T:ℝ) α]

/-- Clearing the denominators of a rational polynomial yields a common congruence modulus. -/
lemma polynomial_period (p : Polynomial ℚ) :
    ∃ T : ℕ, 0 < T ∧ (5 ∣ T) ∧ ∀ (n m : ℕ) (_ : T ∣ (m - n)) (_ : n ≤ m) (u v : ℤ),
      p.eval (n:ℚ)=u → p.eval (m:ℚ)=v → u≡v [ZMOD 5] := by
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  obtain ⟨b,hb,eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  have bn : b≠0 := nonZeroDivisors.coe_ne_zero ⟨b,hb⟩
  have bpos : 0<b.natAbs := Int.natAbs_pos.mpr bn
  refine ⟨5*b.natAbs,by omega,⟨_,rfl⟩,?_⟩
  intro n m dv nm u v hu hv
  have integral (j : ℕ) (w : ℤ) (h : p.eval (j:ℚ)=w) : q.eval (j:ℤ)=b*w := by
    have e := congrArg (Polynomial.eval (j:ℚ)) eq
    change (q.map (algebraMap ℤ ℚ)).eval ((algebraMap ℤ ℚ) (j:ℤ))=_ at e
    rw [Polynomial.eval_map_apply] at e
    change ((q.eval (j:ℤ):ℤ):ℚ) = (Polynomial.evalRingHom (j:ℚ)) (b • p) at e
    rw [map_zsmul] at e
    change ((q.eval (j:ℤ):ℤ):ℚ) = b • p.eval (j:ℚ) at e
    rw [h,zsmul_eq_mul] at e
    exact_mod_cast e
  have d := Polynomial.sub_dvd_eval_sub (m:ℤ) (n:ℤ) q
  rw [integral m v hv,integral n u hu] at d
  apply Int.ModEq.mul_left_cancel' bn
  apply Int.modEq_iff_dvd.mpr
  apply dvd_trans _ d
  obtain ⟨j,hj⟩ := dv
  have hj' : (m:ℤ)-n=(5*(b.natAbs:ℤ))*j := by rw [←Int.ofNat_sub nm,hj]; push_cast; rfl
  rw [hj',Int.natCast_natAbs]
  by_cases h : 0≤b
  · rw [abs_of_nonneg h]
    exact ⟨j,by ring⟩
  · rw [abs_of_neg (by omega : b<0)]
    exact ⟨- (j:ℤ),by ring⟩

lemma residues_by_columns (h : FiveEqualEdges) (n : ℕ) :
    (a n : ℤ) ≡ (n:ℤ)^2 - ∑ v ∈ Finset.Icc 1 n, ⌊(v:ℝ)/Real.sqrt 3⌋ [ZMOD 5] := by
  classical
  let B := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun t : ℕ × ℕ => IsTetra ![t.1,t.1,t.1,t.1,t.1,t.2])
  have R : a n ≡ B.card [MOD 5] := fixed_count n
  have s3 : 1 < Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  have col (v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
      ((Finset.Icc 1 n).filter (fun u => IsTetra ![u,u,u,u,u,v])) =
      Finset.Ioc ⌊(v:ℝ)/Real.sqrt 3⌋₊ n := by
    ext u
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    have hvp := (Finset.mem_Icc.mp hv).1
    have nonneg : 0 ≤ (v:ℝ)/Real.sqrt 3 := by positivity
    constructor
    · rintro ⟨⟨hu,hn⟩,hg⟩
      refine ⟨(Nat.floor_lt nonneg).mpr ?_,hn⟩
      exact (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using (h u v hu hvp).mp hg)
    · rintro ⟨hl,hn⟩
      have hu : 0<u := by omega
      refine ⟨⟨hu,hn⟩,(h u v hu hvp).mpr ?_⟩
      have := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)).mp ((Nat.floor_lt nonneg).mp hl)
      simpa [mul_comm] using this
  have terms (v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
      ⌊(v:ℝ)/Real.sqrt 3⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    have hv' : (v:ℝ)≤n := by exact_mod_cast (Finset.mem_Icc.mp hv).2
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr s3.le)]
  have val : B.card = ∑ v ∈ Finset.Icc 1 n, (n-⌊(v:ℝ)/Real.sqrt 3⌋₊) := by
    dsimp only [B]
    rw [show ∀ (s : Finset (ℕ×ℕ)) (p : ℕ×ℕ→Prop) [DecidablePred p], (s.filter p).card=∑ t ∈ s, (if p t then 1 else 0) from fun s p _ => by simp,Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_boole,col v hv,Nat.card_Ioc]; simp
  have intR : (a n : ℤ) ≡ (B.card:ℤ) [ZMOD 5] := by exact_mod_cast R
  suffices eq : (B.card:ℤ)=(n:ℤ)^2-∑ v ∈ Finset.Icc 1 n, ⌊(v:ℝ)/Real.sqrt 3⌋ by rwa [eq] at intR
  rw [val,Nat.cast_sum]
  have summ (v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
      ((n-⌊(v:ℝ)/Real.sqrt 3⌋₊:ℕ):ℤ)=(n:ℤ)-⌊(v:ℝ)/Real.sqrt 3⌋ := by
    rw [Nat.cast_sub (terms v hv),Int.natCast_floor_eq_floor (by positivity)]
  rw [Finset.sum_congr rfl summ,Finset.sum_sub_distrib]
  simp [Nat.card_Icc,pow_two]

lemma difference_residue (h : FiveEqualEdges) (n : ℕ) :
    (a (n+1):ℤ)-a n ≡ 2*(n:ℤ)+1-⌊((n:ℝ)+1)/Real.sqrt 3⌋ [ZMOD 5] := by
  have r := (residues_by_columns h (n+1)).sub (residues_by_columns h n)
  rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1)] at r
  push_cast at r
  convert r using 1; ring

/-- No eventually periodic residue sequence can satisfy the irrational shell congruence. -/
lemma no_eventual_period (h : FiveEqualEdges) (T N : ℕ) (ht : 0<T) (ht5 : 5∣T)
    (period : ∀ n≥N, (a (n+T):ℤ) ≡ a n [ZMOD 5]) : False := by
  let α := (Real.sqrt 3)⁻¹
  have irr : Irrational α := (show Irrational (Real.sqrt 3) by norm_num).inv
  apply irrational_floor_obstruction α irr T (N+1) ht
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h1 := difference_residue h (j+T)
  have h2 := difference_residue h j
  have h3 := (period (j+1) (by omega)).sub (period j (by omega))
  rw [show j+1+T=j+T+1 by omega] at h3
  have d := h1.symm.trans (h3.trans h2)
  change (2*((j+T:ℕ):ℤ)+1-⌊(((j+T:ℕ):ℝ)+1)/Real.sqrt 3⌋)%5 =
    (2*(j:ℤ)+1-⌊((j:ℝ)+1)/Real.sqrt 3⌋)%5 at d
  change ⌊((j+1+T:ℕ):ℝ)*α⌋%5=⌊((j+1:ℕ):ℝ)*α⌋%5
  dsimp only [α]; rw [←div_eq_mul_inv,←div_eq_mul_inv]
  push_cast at d ⊢
  rw [show (j:ℝ)+1+T=j+T+1 by ring]
  obtain ⟨k,hk⟩ := ht5
  have e : (T:ℤ)=5*k := by exact_mod_cast hk
  omega

lemma no_eventual_polynomial (h : FiveEqualEdges) (p : Polynomial ℚ) (N : ℕ)
    (he : ∀ n≥N, (a n:ℚ)=p.eval (n:ℚ)) : False := by
  obtain ⟨T,hT,h5,per⟩ := polynomial_period p
  apply no_eventual_period h T N hT h5
  intro n hn
  apply (per n (n+T) (by simp) (by omega) _ _ (by simpa using (he n hn).symm)
    (by simpa using (he (n+T) (by omega)).symm)).symm

lemma scale_vertices (c : ℝ) (hc : 0<c) (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hP : AffineIndependent ℝ P) : AffineIndependent ℝ (fun i => c • P i) := by
  let u : ℝˣ := Units.mk0 c hc.ne'
  exact hP.smul (a:=u)

/-- The actual integer count is the normalized real edge region sampled on a lattice. -/
lemma count_limit (regular : RegionRegularity) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^6) atTop (𝓝 c) := by
  classical
  let S : Set (Fin 6 → ℝ) := {x | (∀ i, 0<x i ∧ x i≤1) ∧
    ∃ (σ : Equiv.Perm (Fin 6)) (P : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      AffineIndependent ℝ P ∧ ∀ j, dist (P (edge j).1) (P (edge j).2)=x (σ j)}
  obtain ⟨meas,bdy⟩ := regular S (fun _ => Iff.rfl)
  have bounded : Bornology.IsBounded S := by
    apply (Metric.isBounded_Icc (0:Fin 6 → ℝ) 1).subset
    intro x hx
    exact ⟨fun i => (hx.1 i).1.le,fun i => (hx.1 i).2⟩
  refine ⟨volume.real S,?_⟩
  have limit := tendsto_card_div_pow_atTop_volume S bounded meas bdy
  apply limit.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 6)))
  let mesh : Set (Fin 6 → ℝ) := S ∩ (n:ℝ)⁻¹ • (L : Set (Fin 6 → ℝ))
  let box := (Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter IsTetra
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let f := fun (v : box) (i : Fin 6) => (v.val i:ℝ)/n
  have mem (v : box) : f v∈mesh := by
    obtain ⟨hv,σ,P,hP,he⟩ := Finset.mem_filter.mp v.property
    refine ⟨⟨?_,σ,fun j => (n:ℝ)⁻¹ • P j,scale_vertices _ (inv_pos.mpr hnR) P hP,?_⟩,?_⟩
    · intro i
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)
      exact ⟨div_pos (by exact_mod_cast lo : (0:ℝ)<v.val i) hnR,
        (div_le_one hnR).mpr (by exact_mod_cast hi)⟩
    · intro j
      dsimp only [f]
      rw [dist_smul₀,he,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnR),div_eq_inv_mul]
    · apply (BoxIntegral.unitPartition.mem_smul_span_iff (n:=n)).mpr
      intro i
      exact ⟨(v.val i:ℤ),by dsimp [f]; push_cast; field_simp⟩
  let F : box → mesh := fun v => ⟨f v,mem v⟩
  have bij : Function.Bijective F := by
    constructor
    · intro v w h
      apply Subtype.ext; funext i
      have hi := congrArg (fun x : mesh => x.val i) h
      change (v.val i:ℝ)/n=(w.val i:ℝ)/n at hi
      exact_mod_cast (div_left_inj' hnR.ne').mp hi
    · intro x
      have hx := x.property.1.1
      have lattice := (BoxIntegral.unitPartition.mem_smul_span_iff (n:=n)).mp x.property.2
      choose z hz using lattice
      have pos (i : Fin 6) : 0<z i := by
        have hp := mul_pos hnR (hx i).1
        have zpos : 0<(z i:ℝ) := by rw [show (z i:ℝ)=(n:ℝ)*x.val i from hz i]; exact hp
        exact_mod_cast zpos
      let v := fun i => (z i).toNat
      have value (i : Fin 6) : (v i:ℝ)=(n:ℝ)*x.val i := by
        calc ((v i:ℕ):ℝ) = (z i:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (pos i).le)
             _ = _ := hz i
      have vr : ∀ i, v i ∈ Finset.Icc 1 n := by
        intro i
        have lo := mul_pos hnR (hx i).1
        have hi := mul_le_mul_of_nonneg_left (hx i).2 hnR.le
        rw [←value] at lo hi; simp only [mul_one] at hi
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
      obtain ⟨σ,P,hP,he⟩ := x.property.1.2
      have hg : IsTetra v := by
        refine ⟨σ,fun j => (n:ℝ) • P j,scale_vertices _ hnR P hP,?_⟩
        intro j; rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hnR,he,value]
      refine ⟨⟨v,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr vr,hg⟩⟩,?_⟩
      apply Subtype.ext; funext i
      change (v i:ℝ)/n=x.val i
      rw [value,mul_div_cancel_left₀ _ hnR.ne']
  have eq := Nat.card_congr (Equiv.ofBijective F bij)
  change (Nat.card mesh:ℝ)/(n:ℝ)^Fintype.card (Fin 6)=(a n:ℝ)/(n:ℝ)^6
  rw [←eq,Fintype.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem deduce_conjectures : RegionRegularity → FiveEqualEdges → (∃ c : ℝ, Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^6) atTop (𝓝 c)) ∧
    ¬ ∃ p : Polynomial ℚ, ∀ n : ℕ, (a n:ℚ)=p.eval (n:ℚ) := by
  intro h1 h2
  refine ⟨count_limit h1,?_⟩
  rintro ⟨p,hp⟩
  exact no_eventual_polynomial h2 p 0 (fun n _ => hp n)

/-- The quadrilateral inequality with squared Euclidean lengths. -/
lemma square_quadrilateral (A B C D : EuclideanSpace ℝ (Fin 3)) :
    dist C D^2 + dist A B^2 ≤ dist A C^2 + dist A D^2 + dist B C^2 + dist B D^2 := by
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Real.dist_eq,sq_abs]
  nlinarith only [sq_nonneg (A 0+B 0-C 0-D 0),sq_nonneg (A 1+B 1-C 1-D 1),
    sq_nonneg (A 2+B 2-C 2-D 2)]

lemma exceptional_bound (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (u v : ℝ) (j : Fin 6)
    (h : ∀ i, dist (P (edge i).1) (P (edge i).2) = if i=j then v else u) :
    v^2 ≤ 3*u^2 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  fin_cases j
  · have hh := square_quadrilateral (P 2) (P 3) (P 0) (P 1)
    change dist (P 0) (P 1)=v at h0
    change dist (P 0) (P 2)=u at h1
    change dist (P 0) (P 3)=u at h2
    change dist (P 1) (P 2)=u at h3
    change dist (P 1) (P 3)=u at h4
    change dist (P 2) (P 3)=u at h5
    rw [dist_comm (P 2) (P 0)] at hh
    rw [dist_comm (P 2) (P 1)] at hh
    rw [dist_comm (P 3) (P 0)] at hh
    rw [dist_comm (P 3) (P 1)] at hh
    rw [h0,h1,h2,h3,h4,h5] at hh
    linarith
  · have hh := square_quadrilateral (P 1) (P 3) (P 0) (P 2)
    change dist (P 0) (P 1)=u at h0
    change dist (P 0) (P 2)=v at h1
    change dist (P 0) (P 3)=u at h2
    change dist (P 1) (P 2)=u at h3
    change dist (P 1) (P 3)=u at h4
    change dist (P 2) (P 3)=u at h5
    rw [dist_comm (P 1) (P 0)] at hh
    rw [dist_comm (P 3) (P 0)] at hh
    rw [dist_comm (P 3) (P 2)] at hh
    rw [h0,h1,h2,h3,h4,h5] at hh
    linarith
  · have hh := square_quadrilateral (P 1) (P 2) (P 0) (P 3)
    change dist (P 0) (P 1)=u at h0
    change dist (P 0) (P 2)=u at h1
    change dist (P 0) (P 3)=v at h2
    change dist (P 1) (P 2)=u at h3
    change dist (P 1) (P 3)=u at h4
    change dist (P 2) (P 3)=u at h5
    rw [dist_comm (P 1) (P 0)] at hh
    rw [dist_comm (P 2) (P 0)] at hh
    rw [h0,h1,h2,h3,h4,h5] at hh
    linarith
  · have hh := square_quadrilateral (P 0) (P 3) (P 1) (P 2)
    change dist (P 0) (P 1)=u at h0
    change dist (P 0) (P 2)=u at h1
    change dist (P 0) (P 3)=u at h2
    change dist (P 1) (P 2)=v at h3
    change dist (P 1) (P 3)=u at h4
    change dist (P 2) (P 3)=u at h5
    rw [dist_comm (P 3) (P 1)] at hh
    rw [dist_comm (P 3) (P 2)] at hh
    rw [h0,h1,h2,h3,h4,h5] at hh
    linarith
  · have hh := square_quadrilateral (P 0) (P 2) (P 1) (P 3)
    change dist (P 0) (P 1)=u at h0
    change dist (P 0) (P 2)=u at h1
    change dist (P 0) (P 3)=u at h2
    change dist (P 1) (P 2)=u at h3
    change dist (P 1) (P 3)=v at h4
    change dist (P 2) (P 3)=u at h5
    rw [dist_comm (P 2) (P 1)] at hh
    rw [h0,h1,h2,h3,h4,h5] at hh
    linarith
  · have hh := square_quadrilateral (P 0) (P 1) (P 2) (P 3)
    change dist (P 0) (P 1)=u at h0
    change dist (P 0) (P 2)=u at h1
    change dist (P 0) (P 3)=u at h2
    change dist (P 1) (P 2)=u at h3
    change dist (P 1) (P 3)=u at h4
    change dist (P 2) (P 3)=v at h5
    rw [h0,h1,h2,h3,h4,h5] at hh
    linarith

lemma chord_necessary (u v : ℕ) (hu : 0<u) (h : IsTetra ![u,u,u,u,u,v]) :
    (v:ℝ)<Real.sqrt 3*u := by
  obtain ⟨σ,P,_,he⟩ := h
  have hs := exceptional_bound P u v (σ.symm 5) (fun i => by
    rw [he i]
    have e : i=σ.symm 5 ↔ σ i=5 := σ.eq_symm_apply
    simp only [e]
    generalize σ i = j
    fin_cases j <;> rfl)
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have weak : (v:ℝ)≤Real.sqrt 3*u := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq]; exact hs
  apply lt_of_le_of_ne weak
  intro eq
  apply (show Irrational (Real.sqrt 3) by norm_num)
  refine ⟨(v:ℚ)/u,?_⟩
  push_cast; apply (div_eq_iff (by positivity : (u:ℝ)≠0)).mpr; exact eq

lemma chord_sufficient (u v : ℕ) (hu : 0<u) (hv : 0<v) (h : (v:ℝ)<Real.sqrt 3*u) :
    IsTetra ![u,u,u,u,u,v] := by
  let x : ℝ := u
  let y : ℝ := v
  have xp : 0<x := Nat.cast_pos.mpr hu
  have yp : 0<y := Nat.cast_pos.mpr hv
  have hs := (sq_lt_sq₀ yp.le (by positivity : 0≤Real.sqrt 3*x)).mpr h
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at hs
  let z := Real.sqrt (3*x^2-y^2)
  have zp : 0<z := Real.sqrt_pos.mpr (by linarith)
  have zs : z^2=3*x^2-y^2 := Real.sq_sqrt (by linarith)
  let P : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0,!₂[x,0,0],!₂[x/2,y/2,z/2],!₂[x/2,-y/2,z/2]]
  refine ⟨Equiv.refl _,P,?_,?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w sumw eq i
    rw [Finset.weightedVSub_eq_linear_combination _ sumw,Fin.sum_univ_four] at eq
    have coord (j : Fin 3) := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q j) eq
    have e0 := coord 0; have e1 := coord 1; have e2 := coord 2
    simp [P,PiLp.add_apply,PiLp.smul_apply] at e0 e1 e2
    have eplus : (w 2+w 3)*z=0 := by nlinarith only [e2]
    have eminus : (w 2-w 3)*y=0 := by nlinarith only [e1]
    have hplus := (mul_eq_zero.mp eplus).resolve_right zp.ne'
    have hminus := (mul_eq_zero.mp eminus).resolve_right yp.ne'
    have h2 : w 2=0 := by linarith
    have h3 : w 3=0 := by linarith
    rw [h2,h3] at e0
    have h1 : w 1=0 := (mul_eq_zero.mp (by simpa using e0 : w 1*x=0)).resolve_right xp.ne'
    rw [Fin.sum_univ_four,h1,h2,h3] at sumw
    fin_cases i <;> simp_all
  · intro j
    apply (sq_eq_sq₀ (dist_nonneg ..) (by positivity)).mp
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three]
    fin_cases j <;> simp [edge,P,Real.dist_eq,sq_abs] <;>
      first | rfl | (dsimp only [x,y] at *; nlinarith only [zs])

lemma chord_proved : FiveEqualEdges := fun u v hu hv => ⟨chord_necessary u v hu,chord_sufficient u v hu hv⟩

/-- Every affinely independent four-point configuration can be moved isometrically into R^3. -/
lemma realize_in_three {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (P : Fin 4 → F) (h : AffineIndependent ℝ P) :
    ∃ Q : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ Q ∧
      ∀ i j, dist (Q i) (Q j)=dist (P i) (P j) := by
  let U := vectorSpan ℝ (Set.range P)
  have dim : Module.finrank ℝ U=3 := h.finrank_vectorSpan (by decide)
  let e := ((stdOrthonormalBasis ℝ U).reindex (finCongr dim)).repr
  let v (i : Fin 4) : U := ⟨P i-P 0,vsub_mem_vectorSpan ℝ ⟨i,rfl⟩ ⟨0,rfl⟩⟩
  have shift : AffineIndependent ℝ (fun i => P i-P 0) := by
    have hh : AffineIndependent ℝ ((-P 0) +ᵥ P) := h.vadd
    change AffineIndependent ℝ (fun i => -P 0+P i) at hh
    simpa only [sub_eq_add_neg,add_comm] using hh
  have ind : AffineIndependent ℝ v := AffineIndependent.of_comp U.subtype.toAffineMap shift
  exact ⟨e ∘ v,ind.map' e.toLinearEquiv.toAffineMap e.injective,fun i j => by
    change dist (e (v i)) (e (v j))=_
    rw [e.dist_map]
    change dist (P i-P 0) (P j-P 0)=_
    simp⟩

/-- Squared edge vectors from a fixed ordering form a convex set. -/
lemma squared_convex (σ : Equiv.Perm (Fin 6)) : Convex ℝ
    ((fun P : Fin 4 → EuclideanSpace ℝ (Fin 3) => fun j : Fin 6 =>
      dist (P (edge (σ j)).1) (P (edge (σ j)).2)^2) '' {P | AffineIndependent ℝ P}) := by
  rintro x ⟨P,hP,rfl⟩ y ⟨Q,hQ,rfl⟩ a b ha hb hab
  by_cases zero : a=0
  · subst a
    have : b=1 := by linarith
    subst b; simp; exact ⟨Q,hQ,rfl⟩
  have hp : 0<Real.sqrt a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm zero))
  let V := EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)
  let R (i : Fin 4) : V := WithLp.toLp 2 (Sum.elim (fun j => Real.sqrt a*(P i j)) (fun j => Real.sqrt b*(Q i j)))
  let proj : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun z => WithLp.toLp 2 (fun j => z (Sum.inl j))
      map_add' := fun _ _ => by rfl
      map_smul' := fun _ _ => by rfl }
  have ri : AffineIndependent ℝ R :=
    AffineIndependent.of_comp proj.toAffineMap (scale_vertices _ hp _ hP)
  obtain ⟨Z,hZ,iso⟩ := realize_in_three R ri
  refine ⟨Z,hZ,?_⟩
  funext j
  let l := (edge (σ j)).1
  let r := (edge (σ j)).2
  change dist (Z l) (Z r)^2=a*dist (P l) (P r)^2+b*dist (Q l) (Q r)^2
  rw [iso]
  rw [EuclideanSpace.dist_sq_eq (n:=Fin 3 ⊕ Fin 3) (R l) (R r)]
  simp only [EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs]
  change (∑ i : Fin 3 ⊕ Fin 3, (Sum.elim (fun j => Real.sqrt a * P l j) (fun j => Real.sqrt b * Q l j) i - Sum.elim (fun j => Real.sqrt a * P r j) (fun j => Real.sqrt b * Q r j) i)^2)=_
  rw [Fintype.sum_sum_type]
  dsimp only [Sum.elim_inl,Sum.elim_inr]
  simp_rw [←mul_sub,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,Finset.mul_sum]

/-- The image of the affinely independent configurations under continuous edge maps is Borel. -/
lemma squared_measurable (σ : Equiv.Perm (Fin 6)) : MeasurableSet
    ((fun P : Fin 4 → EuclideanSpace ℝ (Fin 3) => fun j : Fin 6 =>
      dist (P (edge (σ j)).1) (P (edge (σ j)).2)^2) '' {P | AffineIndependent ℝ P}) := by
  have ho : IsOpen {P : Fin 4 → EuclideanSpace ℝ (Fin 3) | AffineIndependent ℝ P} :=
    isOpen_setOfPred_affineIndependent
  let F := fun P : Fin 4 → EuclideanSpace ℝ (Fin 3) => fun j : Fin 6 => dist (P (edge (σ j)).1) (P (edge (σ j)).2)^2
  let D := {P : Fin 4 → EuclideanSpace ℝ (Fin 3) | AffineIndependent ℝ P}
  let : LocallyCompactSpace D := ho.locallyCompactSpace
  have σc : IsSigmaCompact D := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,hcov⟩ := σc.image (show Continuous F by dsimp [F]; fun_prop)
  change MeasurableSet (F '' D)
  rw [←hcov]; exact MeasurableSet.iUnion (fun i => (hK i).measurableSet)

/-- Pulling back convex sets of squared lengths preserves a null boundary in the positive cube. -/
lemma square_preimage_regular (U : Set (Fin 6 → ℝ)) (conv : Convex ℝ U) :
    volume (frontier ({x : Fin 6 → ℝ | ∀ i, 0<x i ∧ x i≤1} ∩
      (fun x j => x j^2) ⁻¹' U))=0 := by
  let B : Set (Fin 6 → ℝ) := {x | ∀ i, 0<x i ∧ x i≤1}
  let sq := fun (x : Fin 6 → ℝ) (j : Fin 6) => x j^2
  let root := fun (y : Fin 6 → ℝ) (j : Fin 6) => Real.sqrt (y j)
  let Y := {y : Fin 6 → ℝ | y∈frontier U ∧ ∀ j, 0<y j}
  have cB : Convex ℝ B := by
    change Convex ℝ {x : Fin 6 → ℝ | ∀ i, x i∈Set.Ioc 0 1}
    simpa only [Set.pi,Set.mem_univ,forall_const] using (convex_pi (s:=Set.univ) (t:=fun (_:Fin 6) => Set.Ioc (0:ℝ) 1)
      (fun _ _ => convex_Ioc ..) : Convex ℝ _)
  have zeroB := cB.addHaar_frontier volume
  have zeroY : volume Y=0 := measure_mono_null (fun y hy => hy.1) (conv.addHaar_frontier volume)
  have root_diff : DifferentiableOn ℝ root Y := by
    intro y hy
    apply differentiableWithinAt_pi.mpr
    intro i
    exact (differentiableAt_apply i y).differentiableWithinAt.sqrt (hy.2 i).ne'
  have zeroRoot := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume root_diff zeroY
  apply measure_mono_null _ (measure_union_null zeroB zeroRoot)
  intro x hx
  by_cases onB : x∈frontier B
  · exact Or.inl onB
  have hc := frontier_inter_subset B (sq ⁻¹' U) hx
  rcases hc with left | right
  · exact False.elim (onB left.1)
  have inside : x∈B := by
    have on : x∈closure B := right.1
    by_contra h
    exact onB ⟨on,fun hi => h (interior_subset hi)⟩
  have hsq : Continuous sq := by dsimp [sq]; fun_prop
  refine Or.inr ⟨sq x,⟨hsq.frontier_preimage_subset U right.2,fun i => sq_pos_of_pos (inside i).1⟩,?_⟩
  funext i
  exact Real.sqrt_sq (inside i).1.le

lemma finite_frontiers {I : Type*} (t : Finset I) (A : I → Set (Fin 6 → ℝ))
    (hz : ∀ i, volume (frontier (A i))=0) : volume (frontier (⋃ i ∈ t, A i))=0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    apply measure_mono_null _ (measure_union_null (hz i) ih)
    intro x hx
    rcases frontier_union_subset _ _ hx with l | r
    · exact Or.inl l.1
    · exact Or.inr r.2

lemma region_proved : RegionRegularity := by
  intro S hS
  let B : Set (Fin 6 → ℝ) := {x | ∀ i, 0<x i ∧ x i≤1}
  let sq := fun (x : Fin 6 → ℝ) (j : Fin 6) => x j^2
  let U := fun σ : Equiv.Perm (Fin 6) =>
    ((fun P : Fin 4 → EuclideanSpace ℝ (Fin 3) => fun j : Fin 6 =>
      dist (P (edge (σ j)).1) (P (edge (σ j)).2)^2) '' {P | AffineIndependent ℝ P})
  let A := fun σ => B ∩ sq ⁻¹' U σ
  have eq : S=⋃ σ, A σ := by
    ext x
    rw [hS x,Set.mem_iUnion]
    constructor
    · rintro ⟨hx,σ,P,hP,he⟩
      refine ⟨σ.symm,hx,P,hP,?_⟩
      funext j; change dist _ _^2=x j^2
      rw [he,σ.apply_symm_apply]
    · rintro ⟨σ,hx,P,hP,he⟩
      refine ⟨hx,σ.symm,P,hP,?_⟩
      intro j
      have e := congrFun he (σ.symm j)
      change dist (P (edge (σ (σ.symm j))).1) (P (edge (σ (σ.symm j))).2)^2 = x (σ.symm j)^2 at e
      rw [σ.apply_symm_apply] at e
      exact (sq_eq_sq₀ (dist_nonneg ..) (hx _).1.le).mp e
  rw [eq]
  have mB : MeasurableSet B := by
    change MeasurableSet {x : Fin 6 → ℝ | ∀ i, x i∈Set.Ioc 0 1}
    simpa only [Set.pi,Set.mem_univ,forall_const] using MeasurableSet.univ_pi (fun (_ : Fin 6) => measurableSet_Ioc (a:=(0:ℝ)) (b:=1))
  constructor
  · apply MeasurableSet.iUnion; intro σ
    exact mB.inter ((squared_measurable σ).preimage (show Continuous sq by dsimp [sq]; fun_prop).measurable)
  · simpa using finite_frontiers Finset.univ A (fun σ => square_preimage_regular _ (squared_convex σ))

lemma both_conjectures : (∃ c : ℝ, Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^6) atTop (𝓝 c)) ∧
    ¬ ∃ p : Polynomial ℚ, ∀ n : ℕ, (a n:ℚ)=p.eval (n:ℚ) := deduce_conjectures region_proved chord_proved

/-- Even a finite list of rational polynomials indexed by n modulo a fixed period cannot
    represent the counts eventually. -/
lemma no_eventual_quasipolynomial (d N : ℕ) (hd : 0<d) (p : Fin d → Polynomial ℚ)
    (formula : ∀ n≥N, (a n:ℚ)=(p ⟨n%d,Nat.mod_lt n hd⟩).eval (n:ℚ)) : False := by
  classical
  choose t ht _h5 per using fun i => polynomial_period (p i)
  let T := 5*(d*∏ i,t i)
  have hp : 0<T := by dsimp [T]; exact Nat.mul_pos (by decide) (Nat.mul_pos hd (Finset.prod_pos (fun i _ => ht i)))
  apply no_eventual_period chord_proved T N hp ⟨_,rfl⟩
  intro n hn
  let i : Fin d := ⟨n%d,Nat.mod_lt n hd⟩
  have multiple : d∣T := dvd_mul_of_dvd_right (dvd_mul_right d _) 5
  have same : (n+T)%d=n%d := by simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd multiple]
  have ix : (⟨(n+T)%d,Nat.mod_lt _ hd⟩:Fin d)=i := Fin.ext same
  have e1 := formula n hn
  have e2 := formula (n+T) (by omega)
  rw [ix] at e2
  apply (per i n (n+T) (by
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem t (Finset.mem_univ i)) _) _)
    (by omega) _ _ (by simpa [i] using e1.symm) (by simpa using e2.symm)).symm

end OMA.A346575_Tetrahedra

theorem OMA.solution : type_of% @OMA.S_oeis_a346575.main := OMA.A346575_Tetrahedra.both_conjectures
