import OMAStatements.S_mo_266531

-- Credit: @UlteriorAI

/-!
# Triangle-free matrix rank via even permutations

The Schur power of a matrix is its tensor power restricted to permutations.
See R. B. Bapat, “Recent developments and open problems in the theory of
permanents”, Section 5, https://www.isid.ac.in/~rbb/imsperm.pdf.
The finite-group support inequality is Theorem 1(a) of R. Meshulam,
“An uncertainty inequality for groups of order pq” (1992).
The solvable permutation-group estimate follows from Theorem 3 of
J. D. Dixon, “The Fitting subgroup of a linear solvable group” (1967),
https://doi.org/10.1017/S1446788700004353.
-/

namespace OMA.R_mo_266531_R1

open Matrix

private theorem word_diagonal {I D X : Type*} [Fintype D] {A : Matrix I I ℝ}
    (hd : ∀ i, A i i ≠ 0) (word : X → D → I) (x : X) :
    (∏ i, A (word x i) (word x i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => hd (word x i)

private theorem word_triangleFree {I D X : Type*} [Fintype D] {A : Matrix I I ℝ}
    (ht : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k) {word : X → D → I} (hinj : Function.Injective word) :
    ∀ x y z, (∏ i, A (word x i) (word y i)) ≠ 0 →
      (∏ i, A (word y i) (word z i)) ≠ 0 → (∏ i, A (word z i) (word x i)) ≠ 0 →
      x = y ∧ y = z := by
  intro x y z hxy hyz hzx
  have pointwise (i : D) := ht (word x i) (word y i) (word z i)
    (Finset.prod_ne_zero_iff.mp hxy i (Finset.mem_univ i))
    (Finset.prod_ne_zero_iff.mp hyz i (Finset.mem_univ i))
    (Finset.prod_ne_zero_iff.mp hzx i (Finset.mem_univ i))
  exact ⟨hinj (funext fun i => (pointwise i).1), hinj (funext fun i => (pointwise i).2)⟩

private theorem rank_factors {I : Type*} [Fintype I] (A : Matrix I I ℝ) :
    ∃ (U : Matrix I (Fin A.rank) ℝ) (V : Matrix (Fin A.rank) I ℝ), A = U * V := by
  classical
  let S := Submodule.span ℝ (Set.range A.col)
  let col (j : I) : S := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  let b := Module.finBasisOfFinrankEq ℝ S A.rank_eq_finrank_span_cols.symm
  refine ⟨fun i k => (b k : I → ℝ) i, fun k j => b.repr (col j) k, ?_⟩
  ext i j
  have he := congrArg (fun v : S => (v : I → ℝ) i) (b.sum_repr (col j))
  have hv : ((col j : S) : I → ℝ) i = A i j := rfl
  change A i j = ∑ k, (b k : I → ℝ) i * b.repr (col j) k
  simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm, hv] using he.symm

private theorem word_rank {I D X : Type*} [Fintype I] [Fintype D] [Fintype X]
    (A : Matrix I I ℝ) (word : X → D → I) :
    (Matrix.of fun x y => ∏ i, A (word x i) (word y i)).rank ≤ A.rank ^ Fintype.card D := by
  classical
  obtain ⟨U, V, hUV⟩ := rank_factors A
  let L : Matrix X (D → Fin A.rank) ℝ := fun x s => ∏ i, U (word x i) (s i)
  let R : Matrix (D → Fin A.rank) X ℝ := fun s y => ∏ i, V (s i) (word y i)
  have factor : (Matrix.of fun x y => ∏ i, A (word x i) (word y i)) = L * R := by
    ext x y
    change (∏ i, A (word x i) (word y i)) = ∑ s, L x s * R s y
    calc
      _ = ∏ i, ∑ j, U (word x i) j * V j (word y i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact congrFun (congrFun hUV (word x i)) (word y i)
      _ = _ := by rw [Fintype.prod_sum]; simp [L, R, Finset.prod_mul_distrib]
  rw [factor]
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

/-- In each coset record the two subgroup coordinates and the inverse of their product.
Their tensor-cube submatrix is diagonal for every choice of weights on a
subset of the allowed arrows with nonzero diagonal. -/
theorem commuting_support_bound {G : Type*} [Group G] [Fintype G] {f : G → ℝ}
    (ht : ∀ a b, f a ≠ 0 → f b ≠ 0 → f ((a * b)⁻¹) ≠ 0 → a = 1 ∧ b = 1)
    (hc : IsMulCommutative (Subgroup.closure (Function.support f)))
    (A : Matrix G G ℝ) (hd : ∀ x, A x x ≠ 0)
    (hs : ∀ x y, A x y ≠ 0 → f (x⁻¹ * y) ≠ 0) :
    Fintype.card G ^ 2 ≤ A.rank ^ 3 := by
  classical
  let H := Subgroup.closure (Function.support f)
  let _ : IsMulCommutative H := hc
  let q (x : G) : G ⧸ H := x
  let p (x : G) : H :=
    ⟨(q x).out⁻¹ * x, QuotientGroup.eq.mp (QuotientGroup.out_eq' (q x))⟩
  have move (x y : G) (h : f (x⁻¹ * y) ≠ 0) : ↑((p x)⁻¹ * p y) = x⁻¹ * y := by
    have eqcoset : q x = q y := QuotientGroup.eq.mpr (Subgroup.subset_closure h)
    change ((q x).out⁻¹ * x)⁻¹ * ((q y).out⁻¹ * y) = x⁻¹ * y
    rw [eqcoset]
    group
  let c (u : G × G) : H := (p u.1 * p u.2)⁻¹
  let w (u : G × G) : Fin 3 → G := ![u.1, u.2, ↑(c u)]
  let B : Matrix (G × G) (G × G) ℝ := Matrix.of fun u v => ∏ i, A (w u i) (w v i)
  have diag (u : G × G) : B u u ≠ 0 :=
    word_diagonal hd w u
  have only_diag (u v : G × G) (h : B u v ≠ 0) : u = v := by
    change (∏ i, A (w u i) (w v i)) ≠ 0 at h
    have atPos := Finset.prod_ne_zero_iff.mp h
    have h₁ : f (u.1⁻¹ * v.1) ≠ 0 := hs (w u 0) (w v 0) (atPos 0 (Finset.mem_univ _))
    have h₂ : f (u.2⁻¹ * v.2) ≠ 0 := hs (w u 1) (w v 1) (atPos 1 (Finset.mem_univ _))
    have h₃ : f (↑((c u)⁻¹ * c v)) ≠ 0 := hs (w u 2) (w v 2) (atPos 2 (Finset.mem_univ _))
    have comm : (c u)⁻¹ * c v =
        (((p u.1)⁻¹ * p v.1) * ((p u.2)⁻¹ * p v.2))⁻¹ := by
      simp only [c, inv_inv, _root_.mul_inv_rev]
      ac_rfl
    rw [comm, Subgroup.coe_inv, Subgroup.coe_mul, move _ _ h₁, move _ _ h₂] at h₃
    obtain ⟨e₁, e₂⟩ := ht _ _ h₁ h₂ h₃
    exact Prod.ext (inv_mul_eq_one.mp e₁) (inv_mul_eq_one.mp e₂)
  have hB : B = Matrix.diagonal (fun u => B u u) := by
    ext u v
    by_cases e : u = v
    · simp [e]
    · rw [Matrix.diagonal_apply_ne _ e]
      exact not_ne_iff.mp fun h => e (only_diag u v h)
  have hr : B.rank = Fintype.card (G × G) := by
    calc
      B.rank = (Matrix.diagonal (fun u => B u u)).rank := congrArg Matrix.rank hB
      _ = _ := by
        rw [Matrix.rank_diagonal]
        exact Fintype.card_congr (Equiv.subtypeUnivEquiv diag)
  calc
    Fintype.card G ^ 2 = B.rank := by simp [hr, pow_two]
    _ ≤ _ := by simpa [B] using word_rank A w

/-- The finite-group support uncertainty inequality. A column basis covers all
rows, and each column is supported on a translate of the inverse support. -/
private theorem support_rank {G : Type*} [Group G] [Fintype G] {f : G → ℝ} (hf : f 1 ≠ 0) :
    Fintype.card G ≤ Nat.card (Function.support f) * (Matrix.of fun x y => f (x⁻¹ * y)).rank := by
  classical
  let A : Matrix G G ℝ := Matrix.of fun x y => f (x⁻¹ * y)
  obtain ⟨K, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℝ A.col
  let _ : Fintype K := Fintype.ofInjective a ha
  have cardK : Fintype.card K = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hlin]
  have cover (x : G) : ∃ k, A x (a k) ≠ 0 := by
    by_contra! hz
    have vanish : Submodule.span ℝ (Set.range (A.col ∘ a)) ≤
        LinearMap.ker (LinearMap.proj x : (G → ℝ) →ₗ[ℝ] ℝ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hz k
    rw [hspan] at vanish
    have hx : A.col x ∈ Submodule.span ℝ (Set.range A.col) := Submodule.subset_span ⟨x, rfl⟩
    have he := vanish hx
    change A x x = 0 at he
    exact hf (by simpa [A] using he)
  let hit (v : K × Function.support f) : G := a v.1 * v.2.1⁻¹
  have onto : Function.Surjective hit := by
    intro x
    obtain ⟨k, hk⟩ := cover x
    refine ⟨(k, ⟨x⁻¹ * a k, hk⟩), ?_⟩
    simp [hit]
  simpa only [Fintype.card_prod, cardK, Nat.card_eq_fintype_card, Nat.mul_comm] using
    Fintype.card_le_of_surjective hit onto

private theorem uniqueTriple_of_fixedPoints {m : ℕ} {f : alternatingGroup (Fin m) → ℝ}
    (hp : ∀ a b c, f a ≠ 0 → f b ≠ 0 → f c ≠ 0 → ∀ i,
      a.1 (b.1 (c.1 i)) = i → a.1 i = i ∧ b.1 i = i ∧ c.1 i = i) :
    ∀ a b, f a ≠ 0 → f b ≠ 0 → f ((a * b)⁻¹) ≠ 0 → a = 1 ∧ b = 1 := by
  intro a b ha hb hc
  have point (i : Fin m) := hp a b (a * b)⁻¹ ha hb hc i (by
    change (((a * b) * (a * b)⁻¹).1 i) = i
    simp)
  exact ⟨Subtype.ext (Equiv.ext fun i => (point i).1),
    Subtype.ext (Equiv.ext fun i => (point i).2.1)⟩

/-- A weak form of Dixon's bound for solvable permutation groups (Theorem 3, 1967). -/
def H1 : Prop := ∀ (m : ℕ) (H : Subgroup (alternatingGroup (Fin m))), Group.IsSolvable H →
  ¬ IsMulCommutative H → Nat.card H ≤ 3 ^ m

/-- The remaining group kernels have a large nonsolvable group of supported steps. -/
def H2 : Prop := ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (f : alternatingGroup (Fin m) → ℝ),
  f 1 ≠ 0 →
    (∀ a b c, f a ≠ 0 → f b ≠ 0 → f c ≠ 0 → ∀ i,
      a.1 (b.1 (c.1 i)) = i → a.1 i = i ∧ b.1 i = i ∧ c.1 i = i) →
    (∀ a b c d, (∀ i, (a.1 i = c.1 i ∧ b.1 i = d.1 i) ∨
      (a.1 i = d.1 i ∧ b.1 i = c.1 i)) → f a * f b = f c * f d) →
  ¬ Group.IsSolvable (Subgroup.closure (Function.support f)) →
  Fintype.card (alternatingGroup (Fin m)) < Nat.card (Function.support f) ^ 3 →
  Fintype.card (alternatingGroup (Fin m)) ^ 2 ≤ C ^ m * (Matrix.of fun x y => f (x⁻¹ * y)).rank ^ 3

theorem group_estimate (h₁ : H1) (h₂ : H2) :
    ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (f : alternatingGroup (Fin m) → ℝ), f 1 ≠ 0 →
    (∀ a b c, f a ≠ 0 → f b ≠ 0 → f c ≠ 0 → ∀ i,
      a.1 (b.1 (c.1 i)) = i → a.1 i = i ∧ b.1 i = i ∧ c.1 i = i) →
    (∀ a b c d, (∀ i, (a.1 i = c.1 i ∧ b.1 i = d.1 i) ∨
      (a.1 i = d.1 i ∧ b.1 i = c.1 i)) → f a * f b = f c * f d) →
      Fintype.card (alternatingGroup (Fin m)) ^ 2 ≤ C ^ m * (Matrix.of fun x y => f (x⁻¹ * y)).rank ^ 3 := by
  obtain ⟨C, hC, bound⟩ := h₂
  let D := max 9 C
  have hD : 0 < D := hC.trans_le (le_max_right ..)
  refine ⟨D, hD, fun m f hf hp hswt => ?_⟩
  let g := Fintype.card (alternatingGroup (Fin m))
  let s := Nat.card (Function.support f)
  let r := (Matrix.of fun x y => f (x⁻¹ * y)).rank
  change g ^ 2 ≤ D ^ m * r ^ 3
  have covered : g ≤ s * r := support_rank hf
  have hg : 0 < g := Fintype.card_pos
  have hr : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    simp [this, hg.not_ge] at covered
  have loss : r ^ 3 ≤ D ^ m * r ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos hD m)
  by_cases comm : IsMulCommutative (Subgroup.closure (Function.support f))
  · apply le_trans _ loss
    exact commuting_support_bound (uniqueTriple_of_fixedPoints hp) comm (Matrix.of fun x y => f (x⁻¹ * y))
      (fun x => by simpa [Matrix.of_apply] using hf) (fun _ _ h => h)
  by_cases small : s ^ 3 ≤ g
  · apply le_trans _ loss
    apply Nat.le_of_mul_le_mul_left (c := g) ?_ hg
    calc
      g * g ^ 2 = g ^ 3 := by ring
      _ ≤ (s * r) ^ 3 := Nat.pow_le_pow_left covered 3
      _ = s ^ 3 * r ^ 3 := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_right _ small
  by_cases sol : Group.IsSolvable (Subgroup.closure (Function.support f))
  · have incl : Function.support f ↪ Subgroup.closure (Function.support f) :=
      ⟨fun x => ⟨x.1, Subgroup.subset_closure x.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun y : Subgroup.closure (Function.support f) => y.val) h)⟩
    have hs : s ≤ 3 ^ m := (Nat.card_le_card_of_injective _ incl.injective).trans (h₁ m _ sol comm)
    calc
      g ^ 2 ≤ (s * r) ^ 2 := Nat.pow_le_pow_left covered 2
      _ = s ^ 2 * r ^ 2 := mul_pow ..
      _ ≤ (3 ^ m) ^ 2 * r ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hs 2) (pow_le_pow_right₀ hr (by decide))
      _ ≤ _ := by
        rw [pow_right_comm 3 m 2]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_left 9 C) m)
  · exact (bound m f hf hp hswt sol (lt_of_not_ge small)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right 9 C) m))

/-- The even-permutation principal submatrix of the Schur power. -/
private theorem schur_restriction {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hd : ∀ i, A i i ≠ 0) (ht : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k) :
    ∃ f : alternatingGroup (Fin m) → ℝ, f 1 ≠ 0 ∧ (∀ a b c, f a ≠ 0 → f b ≠ 0 → f c ≠ 0 → ∀ i,
      a.1 (b.1 (c.1 i)) = i → a.1 i = i ∧ b.1 i = i ∧ c.1 i = i) ∧
      (∀ a b c d, (∀ i, (a.1 i = c.1 i ∧ b.1 i = d.1 i) ∨
      (a.1 i = d.1 i ∧ b.1 i = c.1 i)) → f a * f b = f c * f d) ∧
      (Matrix.of fun x y => f (x⁻¹ * y)).rank ≤ A.rank ^ m := by
  classical
  let f (g : alternatingGroup (Fin m)) := ∏ i, A (g.1 i) i
  let word (g : alternatingGroup (Fin m)) : Fin m → Fin m := g.1.symm
  have he : (Matrix.of fun x y => f (x⁻¹ * y)) = (Matrix.of fun x y => ∏ i, A (word x i) (word y i)) := by
    ext x y
    simpa [word, f, Equiv.Perm.mul_apply] using
      Equiv.prod_comp y.1 (fun i => A (x.1.symm i) (y.1.symm i))
  have nonzero : f 1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  refine ⟨f, nonzero, ?_, ?_, ?_⟩
  · intro a b c ha hb hc i hfix
    have edge (g : alternatingGroup (Fin m)) (hg : f g ≠ 0) (j : Fin m) : A (g.1 j) j ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hg j (Finset.mem_univ j)
    obtain ⟨ec, ebc⟩ := ht (c.1 i) i (b.1 (c.1 i)) (edge c hc i)
      (by simpa [hfix] using edge a ha (b.1 (c.1 i))) (edge b hb (c.1 i))
    have eb : b.1 i = i := by simpa [ec] using ebc.symm
    exact ⟨by simpa [ec, eb] using hfix, eb, ec⟩
  · intro a b c d h
    simp only [f, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rcases h i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, mul_comm]
  · rw [he]
    simpa using word_rank A word

private theorem cardinal_loss (m : ℕ) (hm : 0 < m) :
    m ^ m ≤ 6 ^ m * Fintype.card (alternatingGroup (Fin m)) := by
  have factorial_bound : m ^ m ≤ 3 ^ m * m.factorial := by
    have h := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
    have e : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
      simpa using (Real.exp_nat_mul 1 m).trans_le
        (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m)
    have in_real := (div_le_iff₀ (show (0 : ℝ) < m.factorial by positivity)).mp (h.trans e)
    exact_mod_cast in_real
  have factor_two : m.factorial ≤ 2 * Fintype.card (alternatingGroup (Fin m)) := by
    by_cases h : 2 ≤ m
    · have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr h
      exact (by simpa [Fintype.card_perm] using
        (two_mul_card_alternatingGroup (α := Fin m)).ge)
    · obtain rfl : m = 1 := by omega
      have := Fintype.card_pos (α := alternatingGroup (Fin 1))
      simpa using (show 1 ≤ 2 * Fintype.card (alternatingGroup (Fin 1)) by omega)
  calc
    m ^ m ≤ 3 ^ m * (2 * Fintype.card (alternatingGroup (Fin m))) :=
      factorial_bound.trans (Nat.mul_le_mul_left _ factor_two)
    _ ≤ 3 ^ m * (2 ^ m * Fintype.card (alternatingGroup (Fin m))) := by
      gcongr
      exact Nat.le_self_pow (by omega) 2
    _ = _ := by rw [← mul_assoc, ← mul_pow]; rfl

private theorem weak_estimate (h₁ : H1) (h₂ : H2) :
    ∃ K : ℕ, ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ), (∀ i, A i i ≠ 0) →
      (∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k) →
      m ^ 2 ≤ K * A.rank ^ 3 := by
  obtain ⟨C, _, bound⟩ := group_estimate h₁ h₂
  refine ⟨36 * C, fun m A hd ht => ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨f, htr, hp, hswt, hr⟩ := schur_restriction A hd ht
  have hh := (bound m f htr hp hswt).trans (Nat.mul_le_mul_left (C ^ m) (Nat.pow_le_pow_left hr 3))
  apply le_of_pow_le_pow_left₀ hm (Nat.zero_le _) (n := m)
  calc
    (m ^ 2) ^ m = (m ^ m) ^ 2 := pow_right_comm ..
    _ ≤ (6 ^ m * Fintype.card (alternatingGroup (Fin m))) ^ 2 :=
      Nat.pow_le_pow_left (cardinal_loss m (Nat.pos_of_ne_zero hm)) 2
    _ = (6 ^ m) ^ 2 * Fintype.card (alternatingGroup (Fin m)) ^ 2 := mul_pow ..
    _ ≤ (6 ^ m) ^ 2 * (C ^ m * (A.rank ^ m) ^ 3) := Nat.mul_le_mul_left _ hh
    _ = ((36 * C) * A.rank ^ 3) ^ m := by
      rw [pow_right_comm 6 m 2, pow_right_comm A.rank m 3, mul_pow, mul_pow]
      exact (mul_assoc ..).symm

/-- A fixed multiplicative loss disappears when the inequality holds on every tensor power. -/
private theorem remove_loss {a b K : ℕ} (h : ∀ k : ℕ, a ^ k ≤ K * b ^ k) : a ≤ b := by
  by_contra! hab
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.zero_lt_of_lt hab
  have hratio : (b : ℝ) / a < 1 := (div_lt_one ha).mpr (by exact_mod_cast hab)
  have hK : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hK) hratio
  rw [div_pow, div_lt_div_iff₀ (pow_pos ha k) hK] at hk
  have hle : (a : ℝ) ^ k ≤ (K : ℝ) * (b : ℝ) ^ k := by exact_mod_cast h k
  nlinarith [pow_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) k]

theorem main : H1 → H2 → type_of% @OMA.S_mo_266531.main := by
  intro h₁ h₂ n A hd hcycle
  classical
  have ht : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i = j ∧ j = k := fun i j k h₁ h₂ h₃ =>
    hcycle i j k (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  obtain ⟨K, bound⟩ := weak_estimate h₁ h₂
  apply remove_loss (K := K)
  intro k
  let words : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  let B : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ :=
    Matrix.of fun u v => ∏ i, A (words.symm u i) (words.symm v i)
  have hB := bound _ B (word_diagonal hd words.symm)
    (word_triangleFree ht words.symm.injective)
  have hr : B.rank ≤ A.rank ^ k := by simpa [B] using word_rank A words.symm
  simpa only [pow_right_comm n 2 k, pow_right_comm A.rank 3 k] using
    hB.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hr 3))

end OMA.R_mo_266531_R1
