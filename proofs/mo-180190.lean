import OMAStatements.S_mo_180190

namespace OMA.S_mo_180190
open Matrix Finset Set Metric MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section

private theorem phase (m n : ℕ) [NeZero n] (i : Fin m) (j : Fin n) : ‖fourier m n i j‖ = 1 := by
  exact Circle.norm_coe _

private theorem frob_transform {m n : ℕ} [NeZero n] (a : Fin m → ℝ) (b : Fin n → ℝ) (x y) :
    frobSq (transform a b (x,y)) = ∑ i, ∑ j, (a i*x j+y i*b j)^2 := by
  unfold frobSq
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  change ‖fourier m n i j * ((a i*x j+y i*b j : ℝ):ℂ)‖^2 = _
  rw [norm_mul,phase,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem dimension {m n : ℕ} [NeZero n] (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : ∑ i, (a i)^2=1) (hb : ∑ j,(b j)^2=1) : Module.finrank ℝ (ImageSpace a b) = m+n-1 := by
  classical
  have a0 : ∃ i, a i ≠ 0 := by by_contra! h; simp [h] at ha
  have b0 : ∃ j, b j ≠ 0 := by by_contra! h; simp [h] at hb
  obtain ⟨i,hai⟩ := a0
  obtain ⟨j,hbj⟩ := b0
  let u : (Fin n → ℝ) × (Fin m → ℝ) := (b,-a)
  have hu : u ≠ 0 := by
    intro eq
    exact hbj (congrArg (fun p => p.1 j) eq)
  have ker : LinearMap.ker (transform a b)=Submodule.span ℝ {u} := by
    ext ⟨x,y⟩
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
    constructor
    · intro h
      have rel (s t) : a s*x t+y s*b t=0 := by
        have he := congrArg (fun M : Mat m n => M s t) h
        change fourier m n s t * ((a s*x t+y s*b t:ℝ):ℂ)=0 at he
        have hn : fourier m n s t ≠ 0 := by intro hz; simpa [hz] using phase m n s t
        exact_mod_cast (mul_eq_zero.mp he).resolve_left hn
      refine ⟨-y i/a i,Prod.ext ?_ ?_⟩
      · funext t
        change (-y i/a i)*b t=x t
        field_simp
        linarith only [rel i t]
      · funext s
        change (-y i/a i)*(-a s)=y s
        field_simp
        apply mul_right_cancel₀ hbj
        linear_combination a s*(rel i j) - a i*(rel s j)
    · rintro ⟨c,hc⟩
      rw [← hc]
      ext s t
      change fourier m n s t * (((a s*(c*b t)+(c*(-a s))*b t):ℝ):ℂ)=0
      ring_nf
      simp
  have hdim := (transform a b).finrank_range_add_finrank_ker
  rw [ker,finrank_span_singleton hu] at hdim
  have key : Module.finrank ℝ (ImageSpace a b)+1=n+m := by simpa using hdim
  omega

private theorem row_bound {m n : ℕ} (A : Mat m n) (i : Fin m) :
    (∑ j, ‖A i j‖^2) ≤ ‖A‖^2 := by
  let e : EuclideanSpace ℂ (Fin m) := PiLp.single 2 i (1:ℂ)
  have h := Aᴴ.l2_opNorm_mulVec e
  have he : ‖e‖=1 := by simp [e]
  rw [he,mul_one,l2_opNorm_conjTranspose] at h
  have hs := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr h
  rw [EuclideanSpace.norm_sq_eq] at hs
  simpa [e,Matrix.mulVec,dotProduct,PiLp.single_apply,conjTranspose_apply] using hs

private theorem op_frob {m n : ℕ} (A : Mat m n) : ‖A‖^2 ≤ frobSq A := by
  have hpos : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hbound : ‖A‖ ≤ Real.sqrt (frobSq A) := by
    rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x))‖ ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt hpos]
    have hx := EuclideanSpace.norm_sq_eq x
    unfold frobSq
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have h0 := norm_sum_le (s := Finset.univ) (f := fun j => A i j * x j)
    simp only [norm_mul] at h0
    calc
      _ ≤ (∑ j, ‖A i j‖ * ‖x j‖)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h0
      _ ≤ _ := by rw [hx]; exact sum_mul_sq_le_sq_mul_sq ..
  nlinarith [Real.sq_sqrt hpos,norm_nonneg A,Real.sqrt_nonneg (frobSq A)]

private theorem frob_op {m n : ℕ} (A : Mat m n) : frobSq A ≤ (m:ℝ)*‖A‖^2 := by
  calc
    _ ≤ ∑ _i : Fin m, ‖A‖^2 := sum_le_sum fun i _ => row_bound A i
    _ = _ := by simp

private theorem volume_compare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {R ε : ℝ} (hR : 0 ≤ R) (he : 0 < ε)
    (small : closedBall 0 R ⊆ S) (large : S ⊆ closedBall 0 1) :
    (∀ C, Covers ε S C → (R/ε)^(Module.finrank ℝ E) ≤ (C.card:ℝ)) ∧
    ∃ C, Covers ε S C ∧ (C.card:ℝ) ≤ (1+2/ε)^(Module.finrank ℝ E) := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := (Module.finBasis ℝ E).addHaar
  let d := Module.finrank ℝ E
  let M := μ.real (closedBall (0:E) 1)
  have Mpos : 0 < M := ENNReal.toReal_pos (measure_closedBall_pos μ 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have vol (x:E) (r : ℝ) (hr : 0 ≤ r) : μ.real (closedBall x r) = r^d*M :=
    μ.addHaar_real_closedBall' x hr
  constructor
  · intro C hC
    have sub : closedBall (0:E) R ⊆ ⋃ z ∈ C, closedBall z ε := by
      intro x hx
      obtain ⟨z,hz,h⟩ := hC.2 x (small hx)
      exact mem_iUnion₂.mpr ⟨z,hz,h⟩
    have hsum := (measureReal_mono (μ := μ) sub (measure_biUnion_ne_top C.finite_toSet (fun _ _ => measure_closedBall_lt_top.ne))).trans (measureReal_biUnion_finset_le C _)
    simp only [vol _ _ hR,vol _ _ he.le,sum_const,nsmul_eq_mul] at hsum
    have hx : R^d ≤ (C.card:ℝ)*ε^d := (mul_le_mul_iff_left₀ Mpos).1 (by linarith only [hsum])
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos he _)).2 hx
  · let Valid (C : Finset E) := ((C:Set E) ⊆ S) ∧ (C:Set E).Pairwise (fun x y => ε < dist x y)
    let K := (1+2/ε)^d
    have bound (C : Finset E) (hh : Valid C) : (C.card:ℝ) ≤ K := by
      let r := ε/2
      have rp : 0 < r := half_pos he
      have hd : (↑C:Set E).PairwiseDisjoint (fun z => closedBall z r) := by
        intro x hx y hy hxy
        apply closedBall_disjoint_closedBall
        simpa [r] using hh.2 hx hy hxy
      have sub : (⋃ z ∈ C, closedBall z r) ⊆ closedBall (0:E) (1+r) := by
        intro y hy
        obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp hy
        have hx' : dist x 0 ≤ 1 := large (hh.1 hx)
        exact (dist_triangle y x 0).trans (by linarith only [hx',show dist y x ≤ r from hd])
      have hsum := measureReal_mono (μ := μ) sub measure_closedBall_lt_top.ne
      rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall) (fun _ _ => measure_closedBall_lt_top.ne)] at hsum
      simp only [vol _ _ rp.le,vol _ _ (show 0 ≤ 1+r by linarith),sum_const,nsmul_eq_mul] at hsum
      have hx : (C.card:ℝ)*r^d ≤ (1+r)^d := (mul_le_mul_iff_left₀ Mpos).1 (by linarith only [hsum])
      have h := (le_div_iff₀ (pow_pos rp d)).2 hx
      rw [← div_pow] at h
      have coeff : (1+r)/r=1+2/ε := by dsimp [r]; field_simp; ring
      simpa [K,coeff] using h
    let sizes : Set ℕ := {j | ∃ C : Finset E, Valid C ∧ C.card=j}
    have s0 : sizes.Nonempty := ⟨0,∅,by simp [Valid],rfl⟩
    obtain ⟨k,hk⟩ := exists_nat_ge K
    have sb : BddAbove sizes := ⟨k,by rintro j ⟨C,hC,rfl⟩; exact_mod_cast (bound C hC).trans hk⟩
    obtain ⟨C,hC,card⟩ := (s0.csSup_mem sb.finite : sSup sizes ∈ sizes)
    refine ⟨C,⟨hC.1,?_⟩,bound C hC⟩
    intro x hx
    by_contra! bad
    have notmem : x ∉ C := by intro h; have hh := bad x h; simp [not_lt_of_ge he.le] at hh
    have good : Valid (insert x C) := by
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact hx
        · exact hC.1 hz
      · intro z hz w hw ne
        rcases mem_insert.mp hz with hxz|hz
        · subst z
          have hw' : w ∈ C := (mem_insert.mp hw).resolve_left ne.symm
          exact bad w hw'
        · rcases mem_insert.mp hw with hxw|hw
          · subst w; simpa only [dist_comm] using bad z hz
          · exact hC.2 hz hw ne
    have out : (insert x C).card ∈ sizes := ⟨_,good,rfl⟩
    have imp := le_csSup sb out
    rw [card_insert_of_notMem notmem,← card] at imp
    omega

private theorem support_frob {m n : ℕ} [NeZero n] (i : Fin m) (j : Fin n)
    (X : ImageSpace (Pi.single i (1:ℝ)) (Pi.single j (1:ℝ))) : frobSq X.val ≤ 2*‖X.val‖^2 := by
  classical
  have suppress (s : Fin m) (t : Fin n) (hs : s≠i) (ht : t≠j) : X.val s t = 0 := by
    obtain ⟨x,hx⟩ := X.property
    rw [← hx]
    change fourier m n s t * ((((Pi.single i 1 : Fin m → ℝ) s)*x.1 t + x.2 s*((Pi.single j 1 : Fin n → ℝ) t) : ℝ):ℂ)=0
    simp [Pi.single_eq_of_ne hs,Pi.single_eq_of_ne ht]
  have col : (∑ s, ‖X.val s j‖^2) ≤ ‖X.val‖^2 := by
    simpa [conjTranspose_apply,l2_opNorm_conjTranspose] using row_bound X.valᴴ j
  have single (s : Fin m) : (∑ t, ‖X.val s t‖^2) ≤
      (if s=i then ∑ t, ‖X.val i t‖^2 else 0) + ‖X.val s j‖^2 := by
    by_cases hs : s=i
    · subst s; simp
    · rw [if_neg hs,zero_add,Finset.sum_eq_single j]
      · intro t _ ht; simp [suppress s t hs ht]
      · simp
  calc
    _ ≤ ∑ s, ((if s=i then ∑ t, ‖X.val i t‖^2 else 0) + ‖X.val s j‖^2) := sum_le_sum fun s _ => single s
    _ = (∑ t, ‖X.val i t‖^2) + ∑ s, ‖X.val s j‖^2 := by simp [sum_add_distrib]
    _ ≤ _ := by linarith only [row_bound X.val i,col]

private theorem actual_cover {m n : ℕ} [NeZero n] (a : Fin m → ℝ) (b : Fin n → ℝ)
    {d : ℕ} (hd : Module.finrank ℝ (ImageSpace a b)=d) (K ε : ℝ) (hk : 0<K) (he : 0<ε)
    (bound : ∀ X : ImageSpace a b, frobSq X.val ≤ K*‖X.val‖^2) :
    (∀ C, Covers ε (body a b) C → (1/(Real.sqrt K*ε))^d ≤ (C.card:ℝ)) ∧
      ∃ C, Covers ε (body a b) C ∧ (C.card:ℝ) ≤ (1+2/ε)^d := by
  let := NormedSpace.restrictScalars ℝ ℂ (Mat m n)
  have hroot := Real.sqrt_pos.mpr hk
  have hsq := Real.sq_sqrt hk.le
  have small : closedBall 0 (1/Real.sqrt K) ⊆ body a b := by
    intro X hx
    have hn : ‖X.val‖ ≤ 1/Real.sqrt K := by simpa [mem_closedBall_zero_iff] using hx
    calc
      frobSq X.val ≤ K*‖X.val‖^2 := bound X
      _ ≤ K*(1/Real.sqrt K)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) hk.le
      _ = 1 := by rw [div_pow,hsq]; field_simp
  have large : body a b ⊆ closedBall 0 1 := by
    intro X hx
    rw [mem_closedBall_zero_iff]
    change ‖X.val‖ ≤ 1
    nlinarith only [op_frob X.val,show frobSq X.val ≤ 1 from hx,norm_nonneg X.val]
  have h := volume_compare (S := body a b) (by positivity) he small large
  simpa only [hd,div_div] using h

end
end OMA.S_mo_180190

open OMA.S_mo_180190 in
theorem OMA.solution : type_of% @OMA.S_mo_180190.main := by
  intro m n _ hm _ a b ha hb
  have hd := dimension a b ha hb
  refine ⟨hd,frob_transform a b,fun ε he => ?_,?_⟩
  · exact actual_cover a b hd m ε (by exact_mod_cast hm) he (fun X => frob_op X.val)
  · rintro i j rfl rfl ε he
    exact (actual_cover _ _ hd 2 ε (by norm_num) he (support_frob i j)).1
