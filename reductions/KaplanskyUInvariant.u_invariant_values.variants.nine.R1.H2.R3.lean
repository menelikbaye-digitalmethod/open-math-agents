import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1
import Mathlib

/-!
# Polynomial tests for preservation of an essential nine-form

For the affine quadric of an anisotropic ten-form, the first test is over the
polynomial ring in eight variables over the original field. Splitting each
coordinate into its real and imaginary parts and multiplying by a common
denominator gives two polynomial identities. The second test expresses a
putative Pfister representation using a matrix and its Gram entries.
Clifford-index preservation is the third geometric input.

The explicit function-field construction below is adapted from the reduction
by @moltobenegesserit in PR 111384. The formulation of the single-extension
step is the one in the merged R1 reduction.
-/

-- Credit: @Katsurado
namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3

/-- Polynomial obstruction for the real and imaginary parts. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let p : R := MvPolynomial.C (b 9) +
        ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
      ∀ U V : Fin 9 → R,
        MvPolynomial.C (b 8) * (∑ i, MvPolynomial.C (a i) * (U i)^2) =
          p * (∑ i, MvPolynomial.C (a i) * (V i)^2) →
        (∑ i, MvPolynomial.C (a i) * U i * V i) = 0 → U = 0 ∧ V = 0

/-- No scaled diagonal Gram matrix of the indicated Pfister weights. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
        ∀ M : (Fin 4 → Bool) → Fin 9 → Q,
          ¬ ∀ j k : Fin 9, (∑ s : Fin 4 → Bool,
            (∏ l : Fin 4, if s l then u l else 1) * M s j * M s k) =
              if j=k then c * algebraMap K Q (a j) else 0

/-- Clifford-index preservation (Izhboldin 2001, Proposition 0.4 / Merkurjev index reduction): the
even Clifford algebra of an essential 9-form retains index at least 4 over the affine quadric
function field of any anisotropic 10-form. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K),
    (∀ i : Fin 9, a i ≠ 0) →
    (∀ x : Fin 9 → K, (∑ i : Fin 9, a i * x i ^ 2) = 0 → x = 0) →
    (∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) →
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    ∀ (b : Fin 10 → K), (∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) →
      let R := MvPolynomial (Fin 8) K
      let L := FractionRing R
      let δ : L := - algebraMap K L (b 8)⁻¹ *
        (algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      ∀ p q : Q, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares Q (fun i => algebraMap K Q (a i))) ≃ₐ[Q]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra Q p 0 q))

/-- The two coordinates of the extended diagonal form. -/
theorem split_form {F ι : Type*} [Field F] [Fintype ι] [NeZero (2 : F)]
    (a : ι → F) (δ : F) (x : ι → QuadraticAlgebra F δ 0) :
    (∑ i, algebraMap F (QuadraticAlgebra F δ 0) (a i) * (x i)^2) = 0 ↔
    (∑ i, a i * (x i).re^2) + δ*(∑ i, a i * (x i).im^2) = 0 ∧
    (∑ i, a i * (x i).re * (x i).im) = 0 := by
  let Q := QuadraticAlgebra F δ 0
  let r : Q →+ F := ⟨⟨fun z => z.re,rfl⟩,fun _ _ => rfl⟩
  let s : Q →+ F := ⟨⟨fun z => z.im,rfl⟩,fun _ _ => rfl⟩
  let z : Q := ∑ i, algebraMap F Q (a i) * (x i)^2
  have hr : z.re = (∑ i,a i*(x i).re^2)+δ*(∑ i,a i*(x i).im^2) := by
    change r (∑ i, _) = _
    rw [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F Q (a i) * (x i)^2).re = _
    simp [Q,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    <;> ring
  have hs : z.im = 2*∑ i,a i*(x i).re*(x i).im := by
    change s (∑ i, _) = _
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F Q (a i) * (x i)^2).im = _
    simp [Q,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    <;> ring
  change z = 0 ↔ _
  constructor
  · intro h
    rw [h,QuadraticAlgebra.re_zero] at hr
    rw [h,QuadraticAlgebra.im_zero] at hs
    exact ⟨hr.symm,(mul_eq_zero.mp hs.symm).resolve_left (NeZero.ne _)⟩
  · rintro ⟨h,k⟩
    apply QuadraticAlgebra.ext
    · simpa only [QuadraticAlgebra.re_zero] using hr.trans h
    · simpa only [k,mul_zero,QuadraticAlgebra.im_zero] using hs

/-- Simultaneously clear all real and imaginary coordinate denominators. -/
theorem clear_pair {R F ι : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Fintype ι] (a : ι → R) (c p : R)
    (test : ∀ U V : ι → R,
      c*(∑ i,a i*(U i)^2) = p*(∑ i,a i*(V i)^2) →
      (∑ i,a i*U i*V i) = 0 → U = 0 ∧ V = 0)
    (u v : ι → F)
    (eq : algebraMap R F c * (∑ i,algebraMap R F (a i)*(u i)^2) =
      algebraMap R F p * (∑ i,algebraMap R F (a i)*(v i)^2))
    (ortho : (∑ i,algebraMap R F (a i)*u i*v i) = 0) : u = 0 ∧ v = 0 := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (Sum.elim u v)
  choose z hz using hd
  let D := algebraMap R F (d : R)
  have D_ne : D ≠ 0 := fun e => nonZeroDivisors.coe_ne_zero d
    ((IsFractionRing.injective R F) (e.trans (map_zero _).symm))
  let U := fun i => z (Sum.inl i)
  let V := fun i => z (Sum.inr i)
  have hu (i : ι) : algebraMap R F (U i) = D*u i := by
    simpa only [U,D,Algebra.smul_def,Sum.elim_inl] using hz (Sum.inl i)
  have hv (i : ι) : algebraMap R F (V i) = D*v i := by
    simpa only [V,D,Algebra.smul_def,Sum.elim_inr] using hz (Sum.inr i)
  have scale (t : ι → F) : (∑ i,algebraMap R F (a i)*(D*t i)^2) =
      D^2*(∑ i,algebraMap R F (a i)*(t i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  obtain ⟨hU,hV⟩ := test U V (by
    apply IsFractionRing.injective R F
    simp only [map_mul,map_sum,map_pow,hu,hv,scale]
    linear_combination D^2*eq) (by
    apply IsFractionRing.injective R F
    simp only [map_sum,map_mul,map_zero,hu,hv]
    calc
      _ = D^2*(∑ i,algebraMap R F (a i)*u i*v i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ortho,mul_zero])
  constructor
  · funext i
    exact (mul_eq_zero.mp (by simpa [hU] using (hu i).symm)).resolve_left D_ne
  · funext i
    exact (mul_eq_zero.mp (by simpa [hV] using (hv i).symm)).resolve_left D_ne

theorem weighted_expand {F α : Type*} [Field F] [Fintype α] (b x y : α → F) :
      (∑ i,b i*(x i+y i)^2) =
      (∑ i,b i*(x i)^2)+(∑ i,b i*(y i)^2)+2*∑ i,b i*x i*y i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Polarization recovers each matrix entry from the claimed form identity. -/
theorem gram_entries {F ι σ : Type*} [Field F] [NeZero (2 : F)]
    [Fintype ι] [DecidableEq ι] [Fintype σ] (a : ι → F) (w : σ → F)
    (c : F) (T : (ι → F) →ₗ[F] (σ → F))
    (h : ∀ x, (∑ s,w s*(T x s)^2) = c*∑ i,a i*(x i)^2)
    (j k : ι) :
    (∑ s,w s*T (Pi.single j 1) s*T (Pi.single k 1) s) = if j=k then c*a j else 0 := by
  have polar (x y : ι → F) : (∑ s,w s*T x s*T y s) = c*∑ i,a i*x i*y i := by
    have g := h (x+y)
    simp only [map_add,Pi.add_apply] at g
    rw [weighted_expand w (T x) (T y),weighted_expand a x y] at g
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2 : F)*((∑ s,w s*T x s*T y s) -
        c*∑ i,a i*x i*y i) = 0 by linear_combination g - h x - h y)).resolve_left (NeZero.ne _)
  rw [polar]
  classical
  by_cases ej : j=k
  · subst k
    simp [Pi.single_apply,mul_ite,ite_mul]
  · simp [Pi.single_apply,mul_ite,ite_mul,ej,Ne.symm ej]
/-- Conversely the entries of the Gram matrix determine the value on every
vector. This direction does not require division by two. -/
theorem form_of_gram {F ι σ : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (a : ι → F) (w : σ → F) (c : F) (M : σ → ι → F)
    (h : ∀ j k, (∑ s,w s*M s j*M s k) = if j=k then c*a j else 0)
    (x : ι → F) :
    (∑ s,w s*(∑ j,M s j*x j)^2) = c*∑ j,a j*(x j)^2 := by
  classical
  calc
    _ = ∑ s, ∑ j, ∑ k, w s*M s j*M s k*(x j*x k) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ k, (∑ s,w s*M s j*M s k)*(x j*x k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The signed Gram determinant detects an isotropic vector after adjoining
a square root. The vectors in the determinant belong to the original field. -/
theorem determinant_test {F ι : Type*} [Field F] [NeZero (2 : F)] [Fintype ι]
    (a : ι → F) (δ : F) (hδ : δ ≠ 0)
    (aniso : ∀ x : ι → F, (∑ i,a i*(x i)^2) = 0 → x = 0) :
    (∃ x : ι → QuadraticAlgebra F δ 0, x ≠ 0 ∧
      (∑ i,algebraMap F (QuadraticAlgebra F δ 0) (a i)*(x i)^2) = 0) ↔
    ∃ u v : ι → F, ∃ w : F, w ≠ 0 ∧
      (∑ i,a i*u i*v i)^2 - (∑ i,a i*(u i)^2)*(∑ i,a i*(v i)^2) = δ*w^2 := by
  let q (x : ι → F) := ∑ i,a i*(x i)^2
  let B (x y : ι → F) := ∑ i,a i*x i*y i
  constructor
  · rintro ⟨x,nx,hx⟩
    let u := fun i => (x i).re
    let v := fun i => (x i).im
    obtain ⟨hr,hi⟩ := (split_form a δ x).mp hx
    change q u+δ*q v = 0 at hr
    change B u v = 0 at hi
    have hv : q v ≠ 0 := by
      intro h
      have vz := aniso v h
      have uz := aniso u (show q u = 0 by linear_combination hr - δ*h)
      apply nx
      funext i
      exact QuadraticAlgebra.ext (congrFun uz i) (congrFun vz i)
    refine ⟨u,v,q v,hv,?_⟩
    change (B u v)^2-q u*q v = δ*(q v)^2
    rw [hi]
    linear_combination -(q v)*hr
  · rintro ⟨u,v,w,hw,h⟩
    change (B u v)^2-q u*q v = δ*w^2 at h
    have nv : v ≠ 0 := by
      rintro rfl
      simpa [B,q,hδ,hw] using h
    let U := fun i => q v*u i-B u v*v i
    let V := fun i => w*v i
    let x : ι → QuadraticAlgebra F δ 0 := fun i => ⟨U i,V i⟩
    refine ⟨x,?_,(split_form a δ x).mpr ?_⟩
    · intro hx
      apply nv
      funext i
      have e := congrArg QuadraticAlgebra.im (congrFun hx i)
      change w*v i = 0 at e
      exact (mul_eq_zero.mp e).resolve_left hw
    change q U+δ*q V = 0 ∧ B U V = 0
    have qU : q U = (q v)^2*q u - 2*(q v)*(B u v)*(B u v)+(B u v)^2*q v := by
      change (∑ i,a i*(q v*u i-B u v*v i)^2) = _
      change _ = (q v)^2*(∑ i,a i*(u i)^2) -
        (2*(q v)*(B u v))*(∑ i,a i*u i*v i)+(B u v)^2*(∑ i,a i*(v i)^2)
      rw [Finset.mul_sum Finset.univ (fun i => a i*(u i)^2) ((q v)^2),
        Finset.mul_sum Finset.univ (fun i => a i*u i*v i) (2*q v*B u v),
        Finset.mul_sum Finset.univ (fun i => a i*(v i)^2) ((B u v)^2),← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have qV : q V = w^2*q v := by
      change (∑ i,a i*(w*v i)^2) = w^2*(∑ i,a i*(v i)^2)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    constructor
    · rw [qU,qV]
      linear_combination -(q v)*h
    · calc
        B U V = (w*q v)*(∑ i,a i*u i*v i) - (w*B u v)*(∑ i,a i*(v i)^2) := by
          rw [Finset.mul_sum Finset.univ (fun i => a i*u i*v i) (w*q v),
            Finset.mul_sum Finset.univ (fun i => a i*(v i)^2) (w*B u v),← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [U,V]
          ring
        _ = 0 := by change (w*q v)*B u v-(w*B u v)*q v=0; ring


/-- For the nine-square form the polynomial obstruction already fails with
imaginary coordinates in a fixed two-dimensional subspace. -/
theorem nine_squares_example {R : Type*} [CommRing R] [Nontrivial R] (T : Fin 8 → R) :
    ∃ U V : Fin 9 → R, V ≠ 0 ∧ (∀ i, 2 ≤ i.val → V i = 0) ∧
      (∑ i,(U i)^2) = (1+∑ j,(T j)^2)*(∑ i,(V i)^2) ∧ (∑ i,U i*V i)=0 := by
  let t := T 0
  let U : Fin 9 → R := ![-t*T 1,T 1,T 2-t*T 3,t*T 2+T 3,T 4-t*T 5,t*T 4+T 5,
    T 6-t*T 7,t*T 6+T 7,1+t^2]
  let V : Fin 9 → R := ![1,t,0,0,0,0,0,0,0]
  refine ⟨U,V,fun h => one_ne_zero (congrFun h 0),?_,?_,?_⟩
  · intro i hi
    fin_cases i <;> norm_num [V] at *
  · simp [U,V,t,Fin.sum_univ_succ]
    <;> ring
  · simp [U,V,t,Fin.sum_univ_succ]
    <;> ring


lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

lemma countable_quadraticAlgebra (L : Type*) [CommRing L] [Countable L] (a b : L) :
    Countable (QuadraticAlgebra L a b) := by
  have hinj : Function.Injective (fun x : QuadraticAlgebra L a b => (x.re, x.im)) := by
    intro x y h
    ext
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  exact hinj.countable

lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ k : Fin 8, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 7) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 7).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 7).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 9) +
    ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 7 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 9) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 7).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 7) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 9) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 9), _root_.map_mul (MvPolynomial.finSuccEquiv K 7) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 7)
          (∑ i : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 7,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 7) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

lemma quadric_isotropic_point {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j : Fin 10, b j ≠ 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ y : Fin 10 → Q, y ≠ 0 ∧ (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) = 0 := by
  dsimp only
  set R := MvPolynomial (Fin 8) K
  set L := FractionRing R
  set δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  let y : Fin 10 → Q := fun j =>
    if h8 : j.val < 8 then
      algebraMap L Q (algebraMap R L (MvPolynomial.X ⟨j.val, h8⟩))
    else if j.val = 8 then
      QuadraticAlgebra.omega
    else
      1
  have hy8 : y 8 = QuadraticAlgebra.omega := by dsimp [y]
  have hy9 : y 9 = 1 := by dsimp [y]
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    exact one_ne_zero (hy9.symm.trans (congrFun hy0 9))
  · have hsum10 : (∑ j : Fin 10, algebraMap K Q (b j) * y j ^ 2) =
        (∑ k : Fin 8, algebraMap K Q (b k.castSucc.castSucc) * y k.castSucc.castSucc ^ 2) +
          algebraMap K Q (b 8) * y 8 ^ 2 + algebraMap K Q (b 9) * y 9 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hsum10]
    have hyk : ∀ k : Fin 8, y k.castSucc.castSucc =
        algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := by
      intro k
      dsimp [y]
      rw [if_pos k.isLt]
    have homega_sq : (QuadraticAlgebra.omega : Q) ^ 2 = algebraMap L Q δ := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δ) (b := (0 : L)))
    have halg : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun _ => rfl
    simp only [hy8, hy9, hyk, homega_sq, one_pow, mul_one, halg]
    have hpull :
        (∑ k : Fin 8, algebraMap L Q (algebraMap K L (b k.castSucc.castSucc)) *
            algebraMap L Q (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap L Q (algebraMap K L (b 8)) * algebraMap L Q δ +
          algebraMap L Q (algebraMap K L (b 9)) =
        algebraMap L Q
          ((∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            algebraMap K L (b 8) * δ + algebraMap K L (b 9)) := by
      simp only [map_add, map_sum, map_mul, map_pow]
    rw [hpull]
    have hb8_ne : algebraMap K L (b 8) ≠ 0 :=
      fun h => hb 8 ((algebraMap K L).injective (h.trans (map_zero _).symm))
    have hinner :
        (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap K L (b 8) * δ + algebraMap K L (b 9) = 0 := by
      dsimp [δ]
      rw [map_inv₀]
      have hmul : algebraMap K L (b 8) * (- (algebraMap K L (b 8))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb8_ne]
      linear_combination
        ((algebraMap K L (b 9) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)) * hmul
    rw [hinner, map_zero]


lemma anisotropic_ten_coeff_ne_zero {K : Type*} [Field K] (b : Fin 10 → K)
    (hb : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin 10, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e : Fin 10 → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin 10, b j * e j ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e, hj₀]
    · intro j _ hne
      simp [e, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 : e j₀ = 0 := congrFun (hb e hsum) j₀
  simp [e] at h0

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1.H2 := by
  intro poly gram cliff K _ _ _ a ha_nz ha_an ha_np ha_cl b hb_nz0
  classical
  by_cases hb_an : ∀ y : Fin 10 → K, (∑ j : Fin 10, b j * y j ^ 2) = 0 → y = 0
  · have hb_nz : ∀ j : Fin 10, b j ≠ 0 := anisotropic_ten_coeff_ne_zero b hb_an
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 9) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    have _ : Countable R := countable_mvPolynomial_fin 8 K
    have _ : Countable L := countable_fractionRing R
    have hCQ : Countable Q := countable_quadraticAlgebra L δ 0
    have hnsq : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨quadric_radicand_not_sq b hb_nz⟩
    let hFQ : Field Q := inferInstance
    let f : K →+* Q := algebraMap K Q
    have two_ne (A : Type) [Field A] [Algebra K A] : (2 : A) ≠ 0 := by
      intro h
      apply NeZero.ne (2 : K)
      apply (algebraMap K A).injective
      simpa only [map_ofNat,map_zero] using h
    letI : NeZero (2 : L) := ⟨two_ne L⟩
    letI : NeZero (2 : Q) := ⟨two_ne Q⟩
    have hfirst := poly K a ha_nz ha_an ha_np ha_cl b hb_an
    have hsecond := gram K a ha_nz ha_an ha_np ha_cl b hb_an
    refine ⟨Q, hFQ, hCQ, f, quadric_isotropic_point b hb_nz, ?_, ?_,
      cliff K a ha_nz ha_an ha_np ha_cl b hb_an⟩
    · intro x hx
      let p : R := MvPolynomial.C (b 9) +
        ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
      have hC (c : K) : algebraMap R L (MvPolynomial.C c) = algebraMap K L c := rfl
      have hb8 : algebraMap K L (b 8) ≠ 0 :=
        fun h => hb_nz 8 ((algebraMap K L).injective (h.trans (map_zero _).symm))
      have hd : algebraMap K L (b 8) * δ = -algebraMap R L p := by
        simp only [δ,p,map_add,map_sum,map_mul,map_pow,hC,map_inv₀]
        rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hb8,neg_one_mul]
      obtain ⟨hr,hi⟩ := (split_form (fun i => algebraMap K L (a i)) δ x).mp hx
      obtain ⟨hU,hV⟩ := clear_pair (R := R) (F := L) (fun i => (MvPolynomial.C (a i) : R))
        (MvPolynomial.C (b 8)) p hfirst (fun i => (x i).re) (fun i => (x i).im) (by
          change algebraMap K L (b 8)*(∑ i,algebraMap K L (a i)*(x i).re^2) =
            algebraMap R L p*(∑ i,algebraMap K L (a i)*(x i).im^2)
          linear_combination (algebraMap K L (b 8))*hr -
            (∑ i,algebraMap K L (a i)*(x i).im^2)*hd) hi
      funext i
      exact QuadraticAlgebra.ext (congrFun hU i) (congrFun hV i)
    · intro c hc u hu T hT
      apply hsecond c hc u hu (fun s j => T (Pi.single j 1) s)
      exact gram_entries (fun i => f (a i)) (fun s : Fin 4 → Bool =>
        ∏ l : Fin 4, if s l then u l else 1) c T hT
  · push Not at hb_an
    obtain ⟨y, hy_eq, hy_ne⟩ := hb_an
    exact ⟨K, inferInstance, inferInstance, RingHom.id K, ⟨y, hy_ne, hy_eq⟩, ha_an, ha_np, ha_cl⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R3
