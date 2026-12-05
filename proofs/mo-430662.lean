import OMAStatements.S_mo_430662

-- Problem: Commutative Banach algebras with zero-dimensional maximal ideal space and disjoint supports of Gelfand transforms
-- Upstream: formal-conjectures statements/mo-430662.lean:0 (declaration OMA.S_mo_430662.main)
-- Credit: @ogaarden (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology WeakDual
open scoped ENNReal

namespace MO430662

noncomputable abbrev Seq := lp (fun _ : ℕ => ℂ) ∞

def Alg : Type := WithLp 1 (ℂ × Seq)

def ofPair (c : ℂ) (v : Seq) : Alg :=
  WithLp.toLp 1 (c, v)

def scalar (x : Alg) : ℂ :=
  (WithLp.ofLp x).1

def tail (x : Alg) : Seq :=
  (WithLp.ofLp x).2

lemma scalar_ofPair (c : ℂ) (v : Seq) : scalar (ofPair c v) = c := rfl

lemma tail_ofPair (c : ℂ) (v : Seq) : tail (ofPair c v) = v := rfl

lemma alg_ext {x y : Alg} (hc : scalar x = scalar y) (hv : tail x = tail y) : x = y := by
  apply WithLp.ofLp_injective 1
  exact Prod.ext hc hv

noncomputable def weight (n : ℕ) : ℂ := ((2 : ℂ) ^ n)⁻¹

lemma weight_ne_zero (n : ℕ) : weight n ≠ 0 := by
  unfold weight
  exact inv_ne_zero (pow_ne_zero n (by norm_num))

lemma norm_weight (n : ℕ) : ‖weight n‖ = (1 / 2 : ℝ) ^ n := by
  unfold weight
  rw [norm_inv, norm_pow, Complex.norm_ofNat, one_div, inv_pow]

lemma norm_weight_le_one (n : ℕ) : ‖weight n‖ ≤ 1 := by
  rw [norm_weight]
  exact pow_le_one₀ (by norm_num) (by norm_num)

noncomputable def eval (n : ℕ) (x : Alg) : ℂ :=
  scalar x + weight n * tail x n

lemma alg_ext_eval {x y : Alg} (hc : scalar x = scalar y)
    (he : ∀ n, eval n x = eval n y) : x = y := by
  apply alg_ext hc
  ext n
  have h := he n
  unfold eval at h
  rw [hc] at h
  exact mul_left_cancel₀ (weight_ne_zero n) (add_left_cancel h)

lemma norm_tail_apply_le (v : Seq) (n : ℕ) : ‖v n‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm (by simp) v n

noncomputable def mulSeq (x y : Alg) : Seq :=
  ⟨fun n => scalar x * tail y n + scalar y * tail x n + weight n * tail x n * tail y n, by
    refine memℓp_infty ?_
    refine ⟨‖scalar x‖ * ‖tail y‖ + ‖scalar y‖ * ‖tail x‖ + ‖tail x‖ * ‖tail y‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hx := norm_tail_apply_le (tail x) n
    have hy := norm_tail_apply_le (tail y) n
    have hw := norm_weight_le_one n
    have h1 : ‖scalar x * tail y n‖ ≤ ‖scalar x‖ * ‖tail y‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    have h2 : ‖scalar y * tail x n‖ ≤ ‖scalar y‖ * ‖tail x‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have h3 : ‖weight n * tail x n * tail y n‖ ≤ ‖tail x‖ * ‖tail y‖ := by
      rw [norm_mul, norm_mul]
      have hw1 : ‖weight n‖ * ‖tail x n‖ ≤ 1 * ‖tail x‖ :=
        mul_le_mul hw hx (norm_nonneg _) zero_le_one
      rw [one_mul] at hw1
      exact mul_le_mul hw1 hy (norm_nonneg _) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)⟩

noncomputable def algMul (x y : Alg) : Alg :=
  ofPair (scalar x * scalar y) (mulSeq x y)

noncomputable def algOne : Alg := ofPair 1 0

lemma scalar_algMul (x y : Alg) : scalar (algMul x y) = scalar x * scalar y := rfl

lemma eval_algMul (n : ℕ) (x y : Alg) : eval n (algMul x y) = eval n x * eval n y := by
  unfold eval algMul mulSeq
  simp only [scalar_ofPair, tail_ofPair]
  change scalar x * scalar y + weight n *
      (scalar x * tail y n + scalar y * tail x n + weight n * tail x n * tail y n) =
    (scalar x + weight n * tail x n) * (scalar y + weight n * tail y n)
  ring

lemma scalar_algOne : scalar algOne = 1 := rfl

lemma eval_algOne (n : ℕ) : eval n algOne = 1 := by
  unfold eval algOne
  simp [scalar_ofPair, tail_ofPair]

lemma norm_mulSeq_le (x y : Alg) :
    ‖mulSeq x y‖ ≤ ‖scalar x‖ * ‖tail y‖ + ‖scalar y‖ * ‖tail x‖ + ‖tail x‖ * ‖tail y‖ := by
  refine lp.norm_le_of_forall_le (by positivity) fun n => ?_
  have hx := norm_tail_apply_le (tail x) n
  have hy := norm_tail_apply_le (tail y) n
  have hw := norm_weight_le_one n
  change ‖scalar x * tail y n + scalar y * tail x n + weight n * tail x n * tail y n‖ ≤ _
  have h1 : ‖scalar x * tail y n‖ ≤ ‖scalar x‖ * ‖tail y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have h2 : ‖scalar y * tail x n‖ ≤ ‖scalar y‖ * ‖tail x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have h3 : ‖weight n * tail x n * tail y n‖ ≤ ‖tail x‖ * ‖tail y‖ := by
    rw [norm_mul, norm_mul]
    have hw1 : ‖weight n‖ * ‖tail x n‖ ≤ 1 * ‖tail x‖ :=
      mul_le_mul hw hx (norm_nonneg _) zero_le_one
    rw [one_mul] at hw1
    exact mul_le_mul hw1 hy (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

noncomputable def baseNACG : NormedAddCommGroup Alg :=
  inferInstanceAs (NormedAddCommGroup (WithLp 1 (ℂ × Seq)))

noncomputable instance : NormedCommRing Alg :=
  letI : NormedAddCommGroup Alg := baseNACG
  { baseNACG with
    mul := algMul
    one := algOne
    mul_assoc := fun a b c => by
      apply alg_ext_eval
      · change scalar (algMul (algMul a b) c) = scalar (algMul a (algMul b c))
        simp only [scalar_algMul]; ring
      · intro n
        change eval n (algMul (algMul a b) c) = eval n (algMul a (algMul b c))
        simp only [eval_algMul]; ring
    one_mul := fun a => by
      apply alg_ext_eval
      · change scalar (algMul algOne a) = scalar a
        simp only [scalar_algMul, scalar_algOne, one_mul]
      · intro n
        change eval n (algMul algOne a) = eval n a
        simp only [eval_algMul, eval_algOne, one_mul]
    mul_one := fun a => by
      apply alg_ext_eval
      · change scalar (algMul a algOne) = scalar a
        simp only [scalar_algMul, scalar_algOne, mul_one]
      · intro n
        change eval n (algMul a algOne) = eval n a
        simp only [eval_algMul, eval_algOne, mul_one]
    left_distrib := fun a b c => by
      apply alg_ext_eval
      · change scalar (algMul a (b + c)) = scalar (algMul a b) + scalar (algMul a c)
        have hadd : scalar (b + c) = scalar b + scalar c := rfl
        rw [scalar_algMul, scalar_algMul, scalar_algMul, hadd]; ring
      · intro n
        have hadd : ∀ u v : Alg, eval n (u + v) = eval n u + eval n v := fun u v => by
          unfold eval
          change (scalar u + scalar v) + weight n * (tail u n + tail v n) = _
          ring
        change eval n (algMul a (b + c)) = eval n (algMul a b + algMul a c)
        rw [hadd, eval_algMul, eval_algMul, eval_algMul, hadd]; ring
    right_distrib := fun a b c => by
      apply alg_ext_eval
      · change scalar (algMul (a + b) c) = scalar (algMul a c) + scalar (algMul b c)
        have hadd : scalar (a + b) = scalar a + scalar b := rfl
        rw [scalar_algMul, scalar_algMul, scalar_algMul, hadd]; ring
      · intro n
        have hadd : ∀ u v : Alg, eval n (u + v) = eval n u + eval n v := fun u v => by
          unfold eval
          change (scalar u + scalar v) + weight n * (tail u n + tail v n) = _
          ring
        change eval n (algMul (a + b) c) = eval n (algMul a c + algMul b c)
        rw [hadd, eval_algMul, eval_algMul, eval_algMul, hadd]; ring
    zero_mul := fun a => by
      apply alg_ext_eval
      · change scalar (algMul 0 a) = 0
        rw [scalar_algMul]; change (0 : ℂ) * scalar a = 0; ring
      · intro n
        change eval n (algMul 0 a) = eval n 0
        have h0 : eval n (0 : Alg) = 0 := by
          unfold eval; change (0 : ℂ) + weight n * (0 : ℂ) = 0; ring
        rw [eval_algMul, h0, zero_mul]
    mul_zero := fun a => by
      apply alg_ext_eval
      · change scalar (algMul a 0) = 0
        rw [scalar_algMul]; change scalar a * (0 : ℂ) = 0; ring
      · intro n
        change eval n (algMul a 0) = eval n 0
        have h0 : eval n (0 : Alg) = 0 := by
          unfold eval; change (0 : ℂ) + weight n * (0 : ℂ) = 0; ring
        rw [eval_algMul, h0, mul_zero]
    mul_comm := fun a b => by
      apply alg_ext_eval
      · change scalar (algMul a b) = scalar (algMul b a)
        simp only [scalar_algMul]; ring
      · intro n
        change eval n (algMul a b) = eval n (algMul b a)
        simp only [eval_algMul]; ring
    norm_mul_le := fun x y => by
      change ‖algMul x y‖ ≤ ‖x‖ * ‖y‖
      have hx : ‖x‖ = ‖scalar x‖ + ‖tail x‖ := WithLp.prod_norm_eq_of_L1 x
      have hy : ‖y‖ = ‖scalar y‖ + ‖tail y‖ := WithLp.prod_norm_eq_of_L1 y
      have hxy : ‖algMul x y‖ = ‖scalar x * scalar y‖ + ‖mulSeq x y‖ :=
        WithLp.prod_norm_eq_of_L1 (algMul x y)
      rw [hxy, hx, hy, norm_mul]
      linarith [norm_mulSeq_le x y] }

instance : CompleteSpace Alg :=
  inferInstanceAs (CompleteSpace (WithLp 1 (ℂ × Seq)))

lemma norm_eq_add (x : Alg) : ‖x‖ = ‖scalar x‖ + ‖tail x‖ :=
  WithLp.prod_norm_eq_of_L1 x

lemma scalar_add (x y : Alg) : scalar (x + y) = scalar x + scalar y := rfl

lemma tail_add (x y : Alg) : tail (x + y) = tail x + tail y := rfl

lemma scalar_sub (x y : Alg) : scalar (x - y) = scalar x - scalar y := rfl

lemma tail_sub (x y : Alg) : tail (x - y) = tail x - tail y := rfl

lemma scalar_zero : scalar (0 : Alg) = 0 := rfl

lemma tail_zero : tail (0 : Alg) = 0 := rfl

lemma scalar_one : scalar (1 : Alg) = 1 := rfl

lemma scalar_mul (x y : Alg) : scalar (x * y) = scalar x * scalar y := rfl

lemma tail_mul_apply (x y : Alg) (m : ℕ) :
    tail (x * y) m = scalar x * tail y m + scalar y * tail x m + weight m * tail x m * tail y m := rfl

lemma eval_mul (n : ℕ) (x y : Alg) : eval n (x * y) = eval n x * eval n y :=
  eval_algMul n x y

lemma eval_one (n : ℕ) : eval n (1 : Alg) = 1 := eval_algOne n

lemma eval_add (n : ℕ) (x y : Alg) : eval n (x + y) = eval n x + eval n y := by
  unfold eval
  rw [scalar_add, tail_add, lp.coeFn_add, Pi.add_apply]
  ring

lemma eval_sub (n : ℕ) (x y : Alg) : eval n (x - y) = eval n x - eval n y := by
  unfold eval
  rw [scalar_sub, tail_sub, lp.coeFn_sub, Pi.sub_apply]
  ring

lemma eval_zero (n : ℕ) : eval n (0 : Alg) = 0 := by
  unfold eval
  simp [scalar_zero, tail_zero]

lemma norm_eval_le (n : ℕ) (x : Alg) : ‖eval n x‖ ≤ ‖x‖ := by
  unfold eval
  rw [norm_eq_add]
  have h1 : ‖weight n * tail x n‖ ≤ ‖tail x‖ := by
    rw [norm_mul]
    calc
      ‖weight n‖ * ‖tail x n‖ ≤ 1 * ‖tail x‖ :=
        mul_le_mul (norm_weight_le_one n) (norm_tail_apply_le (tail x) n)
          (norm_nonneg _) zero_le_one
      _ = ‖tail x‖ := one_mul _
  exact (norm_add_le _ _).trans (add_le_add le_rfl h1)

noncomputable instance : Algebra ℂ Alg :=
  RingHom.toAlgebra
    { toFun := fun c => ofPair c 0
      map_one' := rfl
      map_mul' := fun a b => by
        apply alg_ext_eval
        · simp only [scalar_mul, scalar_ofPair]
        · intro n
          rw [eval_mul]
          simp [eval, scalar_ofPair, tail_ofPair]
      map_zero' := rfl
      map_add' := fun a b => by
        apply alg_ext
        · rfl
        · simp [tail_ofPair, tail_add] }

lemma scalar_smul (r : ℂ) (x : Alg) : scalar (r • x) = r * scalar x := by
  rw [Algebra.smul_def]
  change scalar (ofPair r 0 * x) = r * scalar x
  rw [scalar_mul, scalar_ofPair]

lemma tail_smul (r : ℂ) (x : Alg) : tail (r • x) = r • tail x := by
  rw [Algebra.smul_def]
  ext m
  change tail (ofPair r 0 * x) m = (r • tail x) m
  rw [tail_mul_apply, scalar_ofPair, tail_ofPair, lp.coeFn_zero, Pi.zero_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma eval_smul (n : ℕ) (r : ℂ) (x : Alg) : eval n (r • x) = r * eval n x := by
  unfold eval
  rw [scalar_smul, tail_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

noncomputable instance : NormedAlgebra ℂ Alg where
  norm_smul_le r x := by
    rw [norm_eq_add (r • x), norm_eq_add x, scalar_smul, tail_smul, norm_mul, norm_smul]
    linarith

noncomputable def scalarCLM : Alg →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := scalar
      map_add' := scalar_add
      map_smul' := fun r x => by simp [scalar_smul] }
    1
    (fun x => by
      change ‖scalar x‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_eq_add]
      linarith [norm_nonneg (tail x)])

noncomputable def evalCLM (n : ℕ) : Alg →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := eval n
      map_add' := eval_add n
      map_smul' := fun r x => by simp [eval_smul] }
    1
    (fun x => by
      rw [one_mul]
      exact norm_eval_le n x)

noncomputable def charInf : characterSpace ℂ Alg :=
  ⟨(StrongDual.toWeakDual scalarCLM), by
    refine ⟨?_, fun x y => scalar_mul x y⟩
    intro h0
    have h1 : (StrongDual.toWeakDual scalarCLM) (1 : Alg) = 0 := by rw [h0]; rfl
    have h2 : (StrongDual.toWeakDual scalarCLM) (1 : Alg) = 1 := scalar_one
    exact one_ne_zero (h2.symm.trans h1)⟩

noncomputable def charAt (n : ℕ) : characterSpace ℂ Alg :=
  ⟨(StrongDual.toWeakDual (evalCLM n)), by
    refine ⟨?_, fun x y => eval_mul n x y⟩
    intro h0
    have h1 : (StrongDual.toWeakDual (evalCLM n)) (1 : Alg) = 0 := by rw [h0]; rfl
    have h2 : (StrongDual.toWeakDual (evalCLM n)) (1 : Alg) = 1 := eval_one n
    exact one_ne_zero (h2.symm.trans h1)⟩

lemma charInf_apply (x : Alg) : charInf x = scalar x := rfl

lemma charAt_apply (n : ℕ) (x : Alg) : charAt n x = eval n x := rfl

noncomputable def idemp (n : ℕ) : Alg :=
  ofPair 0 (lp.single ∞ n ((2 : ℂ) ^ n))

lemma scalar_idemp (n : ℕ) : scalar (idemp n) = 0 := rfl

lemma eval_idemp (m n : ℕ) : eval m (idemp n) = if m = n then 1 else 0 := by
  unfold eval idemp
  simp only [scalar_ofPair, tail_ofPair, zero_add]
  by_cases h : m = n
  · subst h
    simp [lp.single_apply, weight]
  · simp [lp.single_apply, h]

lemma idemp_mul_self (n : ℕ) : idemp n * idemp n = idemp n := by
  apply alg_ext_eval
  · simp [scalar_mul, scalar_idemp]
  · intro m
    rw [eval_mul, eval_idemp]
    split_ifs <;> simp

lemma mul_idemp_eq (x : Alg) (n : ℕ) :
    x * idemp n = algebraMap ℂ Alg (eval n x) * idemp n := by
  apply alg_ext_eval
  · simp [scalar_mul, scalar_idemp]
  · intro m
    rw [eval_mul, eval_mul, eval_idemp]
    by_cases h : m = n
    · subst h
      simp only [↓reduceIte, mul_one]
      change eval m x = eval m (ofPair (eval m x) 0)
      simp [eval, scalar_ofPair, tail_ofPair]
    · simp [h]

lemma character_idemp_eq_zero_or_one (χ : characterSpace ℂ Alg) (n : ℕ) :
    χ (idemp n) = 0 ∨ χ (idemp n) = 1 := by
  have h : χ (idemp n) * χ (idemp n) = χ (idemp n) := by
    rw [← map_mul, idemp_mul_self]
  have h0 : χ (idemp n) * (χ (idemp n) - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.mp h2)

lemma character_eq_charAt_of_idemp_eq_one (χ : characterSpace ℂ Alg) (n : ℕ)
    (hn : χ (idemp n) = 1) : χ = charAt n := by
  ext x
  have h := congr_arg χ (mul_idemp_eq x n)
  rw [map_mul, map_mul, AlgHomClass.commutes, hn, mul_one, mul_one] at h
  exact h

lemma character_classification (χ : characterSpace ℂ Alg) :
    χ = charInf ∨ ∃ n : ℕ, χ = charAt n := by
  by_cases h : ∃ n : ℕ, χ (idemp n) = 1
  · rcases h with ⟨n, hn⟩
    exact Or.inr ⟨n, character_eq_charAt_of_idemp_eq_one χ n hn⟩
  · left
    push Not at h
    have hzero : ∀ n : ℕ, χ (idemp n) = 0 := fun n =>
      (character_idemp_eq_zero_or_one χ n).resolve_right (h n)
    ext x
    rw [charInf_apply]
    let y : Alg := x - algebraMap ℂ Alg (scalar x)
    have hsy : scalar y = 0 := by
      change scalar (x - ofPair (scalar x) 0) = 0
      rw [scalar_sub, scalar_ofPair, sub_self]
    have hxy : χ x - scalar x = χ y := by
      dsimp only [y]
      rw [map_sub, AlgHomClass.commutes]
      simp
    suffices hy0 : χ y = 0 by
      exact sub_eq_zero.mp (hxy.trans hy0)
    have hbound : ∀ N : ℕ, ‖χ y‖ ^ 2 ≤ ‖CharacterSpace.toCLM χ‖ * ((1 / 2 : ℝ) ^ N * ‖tail y‖ ^ 2) := by
      intro N
      let y_lt : Alg := ∑ k ∈ Finset.range N, algebraMap ℂ Alg (eval k y) * idemp k
      let y_ge : Alg := y - y_lt
      have hχ_lt : χ y_lt = 0 := by
        dsimp only [y_lt]
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_mul, hzero k, mul_zero]
      have hχ_ge : χ y_ge = χ y := by
        dsimp only [y_ge]
        rw [map_sub, hχ_lt, sub_zero]
      have hsq : ‖χ y‖ ^ 2 = ‖χ (y_ge * y_ge)‖ := by
        rw [map_mul, hχ_ge, norm_mul, sq]
      rw [hsq]
      have hclm : ‖χ (y_ge * y_ge)‖ ≤ ‖CharacterSpace.toCLM χ‖ * ‖y_ge * y_ge‖ :=
        (CharacterSpace.toCLM χ).le_opNorm (y_ge * y_ge)
      refine hclm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hs_lt : scalar y_lt = 0 := by
        dsimp only [y_lt]
        have hlin : scalar (∑ k ∈ Finset.range N, algebraMap ℂ Alg (eval k y) * idemp k) =
            ∑ k ∈ Finset.range N, scalar (algebraMap ℂ Alg (eval k y) * idemp k) :=
          map_sum scalarCLM _ _
        rw [hlin]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [scalar_mul, scalar_idemp, mul_zero]
      have hs_ge : scalar y_ge = 0 := by
        dsimp only [y_ge]
        rw [scalar_sub, hsy, hs_lt, sub_zero]
      have heval_lt : ∀ m : ℕ, eval m y_lt = if m < N then eval m y else 0 := by
        intro m
        dsimp only [y_lt]
        have hlin : eval m (∑ k ∈ Finset.range N, algebraMap ℂ Alg (eval k y) * idemp k) =
            ∑ k ∈ Finset.range N, eval m (algebraMap ℂ Alg (eval k y) * idemp k) :=
          map_sum (evalCLM m) _ _
        rw [hlin]
        have hterm : ∀ k, eval m (algebraMap ℂ Alg (eval k y) * idemp k) =
            if m = k then eval m y else 0 := by
          intro k
          rw [eval_mul, eval_idemp]
          by_cases hmk : m = k
          · subst hmk
            simp only [↓reduceIte, mul_one]
            change eval m (ofPair (eval m y) 0) = eval m y
            simp [eval, scalar_ofPair, tail_ofPair]
          · simp [hmk]
        simp_rw [hterm]
        by_cases hm : m < N
        · rw [if_pos hm, Finset.sum_eq_single m]
          · simp
          · intro k _ hkm
            simp [Ne.symm hkm]
          · intro hmem
            exact absurd (Finset.mem_range.mpr hm) hmem
        · rw [if_neg hm]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hmk : m ≠ k := by
            have := Finset.mem_range.mp hk
            omega
          simp [hmk]
      have htail_ge : ∀ m : ℕ, tail y_ge m = if m < N then 0 else tail y m := by
        intro m
        have h1 : eval m y_ge = weight m * tail y_ge m := by
          unfold eval
          rw [hs_ge, zero_add]
        have h2 : eval m y_ge = eval m y - eval m y_lt := eval_sub m y y_lt
        rw [heval_lt m] at h2
        have h3 : eval m y = weight m * tail y m := by
          unfold eval
          rw [hsy, zero_add]
        by_cases hm : m < N
        · rw [if_pos hm] at h2 ⊢
          rw [sub_self] at h2
          exact mul_left_cancel₀ (weight_ne_zero m) (h1.symm.trans (h2.trans (mul_zero _).symm))
        · rw [if_neg hm] at h2 ⊢
          rw [sub_zero, h3] at h2
          exact mul_left_cancel₀ (weight_ne_zero m) (h1.symm.trans h2)
      rw [norm_eq_add (y_ge * y_ge)]
      have hs_sq : scalar (y_ge * y_ge) = 0 := by
        rw [scalar_mul, hs_ge, mul_zero]
      rw [hs_sq, norm_zero, zero_add]
      refine lp.norm_le_of_forall_le (by positivity) fun m => ?_
      rw [tail_mul_apply, hs_ge, zero_mul, zero_add, zero_add, htail_ge m]
      by_cases hm : m < N
      · rw [if_pos hm]
        simp only [mul_zero, norm_zero]
        positivity
      · rw [if_neg hm, norm_mul, norm_mul, norm_weight]
        have hNm : N ≤ m := not_lt.mp hm
        have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hNm
        have hty : ‖tail y m‖ ≤ ‖tail y‖ := norm_tail_apply_le (tail y) m
        have hsq_ty : ‖tail y m‖ * ‖tail y m‖ ≤ ‖tail y‖ ^ 2 := by
          rw [sq]
          exact mul_le_mul hty hty (norm_nonneg _) (norm_nonneg _)
        calc
          (1 / 2 : ℝ) ^ m * ‖tail y m‖ * ‖tail y m‖
            = (1 / 2 : ℝ) ^ m * (‖tail y m‖ * ‖tail y m‖) := by ring
          _ ≤ (1 / 2 : ℝ) ^ N * ‖tail y‖ ^ 2 :=
            mul_le_mul hpow hsq_ty (by positivity) (by positivity)
    have htend : Tendsto (fun N : ℕ => ‖CharacterSpace.toCLM χ‖ * ((1 / 2 : ℝ) ^ N * ‖tail y‖ ^ 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := (h1.mul_const (‖tail y‖ ^ 2)).const_mul ‖CharacterSpace.toCLM χ‖
      simpa using h2
    have hle0 : ‖χ y‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)
    have hnorm0 : ‖χ y‖ = 0 := by nlinarith [norm_nonneg (χ y)]
    exact norm_eq_zero.mp hnorm0

lemma semisimple : ∀ x : Alg, (∀ χ : characterSpace ℂ Alg, χ x = 0) → x = 0 := by
  intro x hx
  apply alg_ext_eval
  · exact (hx charInf).trans scalar_zero.symm
  · intro n
    exact (hx (charAt n)).trans (eval_zero n).symm

lemma isClopen_singleton_charAt (n : ℕ) :
    IsClopen ({charAt n} : Set (characterSpace ℂ Alg)) := by
  have hcont : Continuous (fun ψ : characterSpace ℂ Alg => ψ (idemp n)) :=
    (WeakDual.eval_continuous (idemp n)).comp continuous_subtype_val
  have heq_closed : ({charAt n} : Set (characterSpace ℂ Alg)) =
      (fun ψ : characterSpace ℂ Alg => ψ (idemp n)) ⁻¹' {1} := by
    ext ψ
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl
      rw [charAt_apply, eval_idemp, if_pos rfl]
    · intro h1
      exact character_eq_charAt_of_idemp_eq_one ψ n h1
  have heq_open : ({charAt n} : Set (characterSpace ℂ Alg)) =
      (fun ψ : characterSpace ℂ Alg => ψ (idemp n)) ⁻¹' ({0}ᶜ) := by
    ext ψ
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · rintro rfl
      rw [charAt_apply, eval_idemp, if_pos rfl]
      exact one_ne_zero
    · intro hne
      have h1 : ψ (idemp n) = 1 :=
        (character_idemp_eq_zero_or_one ψ n).resolve_left hne
      exact character_eq_charAt_of_idemp_eq_one ψ n h1
  exact ⟨heq_closed ▸ isClosed_singleton.preimage hcont,
    heq_open ▸ isClosed_singleton.isOpen_compl.preimage hcont⟩

lemma tendsto_eval_scalar (x : Alg) :
    Tendsto (fun n : ℕ => eval n x) atTop (𝓝 (scalar x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖tail x‖)
    (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · unfold eval
    rw [add_sub_cancel_left, norm_mul, norm_weight]
    exact mul_le_mul_of_nonneg_left (norm_tail_apply_le (tail x) n) (by positivity)
  · have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.mul_const ‖tail x‖

lemma tendsto_charAt_charInf :
    Tendsto charAt atTop (𝓝 charInf) := by
  rw [tendsto_subtype_rng]
  exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℂ Alg)
    ContinuousLinearMap.coe_injective).mpr tendsto_eval_scalar

lemma zero_dim :
    TopologicalSpace.IsTopologicalBasis {V : Set (characterSpace ℂ Alg) | IsClopen V} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.2) ?_
  intro χ U hχ hU
  rcases character_classification χ with rfl | ⟨n, rfl⟩
  · have hev : ∀ᶠ n : ℕ in atTop, charAt n ∈ U :=
      tendsto_charAt_charInf.eventually (hU.mem_nhds hχ)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    let V : Set (characterSpace ℂ Alg) := (⋃ n ∈ Finset.range N, {charAt n})ᶜ
    have hVclopen : IsClopen V := by
      refine IsClopen.compl ?_
      exact Set.Finite.isClopen_biUnion (Finset.finite_toSet (Finset.range N))
        fun n _ => isClopen_singleton_charAt n
    refine ⟨V, hVclopen, ?_, ?_⟩
    · simp only [V, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff, not_exists]
      intro n _ heq
      have h1 := congr_arg (fun ψ : characterSpace ℂ Alg => ψ (idemp n)) heq
      rw [charInf_apply, scalar_idemp, charAt_apply, eval_idemp, if_pos rfl] at h1
      exact zero_ne_one h1
    · intro ψ hψ
      rcases character_classification ψ with rfl | ⟨m, rfl⟩
      · exact hχ
      · apply hN m
        by_contra hlt
        have hm : m < N := not_le.mp hlt
        apply hψ
        exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
  · refine ⟨{charAt n}, isClopen_singleton_charAt n, rfl, Set.singleton_subset_iff.mpr hχ⟩

noncomputable def elemA : Alg :=
  ofPair 0 ⟨fun n => if Even n then (1 : ℂ) else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> simp⟩

noncomputable def elemB : Alg :=
  ofPair 0 ⟨fun n => if Even n then (0 : ℂ) else 1, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs <;> simp⟩

lemma elemA_mul_elemB : elemA * elemB = 0 := by
  apply alg_ext_eval
  · rw [scalar_mul, scalar_zero]
    simp [elemA, elemB, scalar_ofPair]
  · intro n
    rw [eval_mul, eval_zero]
    unfold eval elemA elemB
    simp only [scalar_ofPair, tail_ofPair, zero_add]
    change (weight n * (if Even n then (1 : ℂ) else 0)) *
        (weight n * (if Even n then (0 : ℂ) else 1)) = 0
    split_ifs <;> ring

end MO430662

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430662.main) := by
  intro hmain
  have hres := hmain MO430662.Alg MO430662.semisimple MO430662.zero_dim
    MO430662.elemA MO430662.elemB (1 / 2 : ℝ) (by norm_num)
  rcases hres with ⟨a', b', ha', hb', hmul, hdisj⟩
  have hprod0 : a' * b' = 0 := hmul.symm.trans MO430662.elemA_mul_elemB
  rcases hdisj MO430662.charInf with ha_inf | hb_inf
  · rw [MO430662.charInf_apply] at ha_inf
    have hev : ∀ᶠ n : ℕ in atTop, MO430662.eval n a' ≠ 0 :=
      (MO430662.tendsto_eval_scalar a').eventually_ne ha_inf
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    have hb_eval0 : ∀ n ≥ N, MO430662.eval n b' = 0 := by
      intro n hn
      have h0 : MO430662.eval n a' * MO430662.eval n b' = 0 := by
        rw [← MO430662.eval_mul, hprod0, MO430662.eval_zero]
      exact (mul_eq_zero.mp h0).resolve_left (hN n hn)
    have hb_scalar0 : MO430662.scalar b' = 0 := by
      have h1 : Tendsto (fun n : ℕ => MO430662.eval n b') atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => (hb_eval0 n hn).symm⟩)
      exact tendsto_nhds_unique (MO430662.tendsto_eval_scalar b') h1
    let n := 2 * N + 1
    have hnN : N ≤ n := by omega
    have hneven : ¬ Even n := by
      intro ⟨k, hk⟩
      omega
    have htb0 : MO430662.tail b' n = 0 := by
      have h0 := hb_eval0 n hnN
      unfold MO430662.eval at h0
      rw [hb_scalar0, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (MO430662.weight_ne_zero n)
    have hdiff : 1 ≤ ‖MO430662.elemB - b'‖ := by
      have h1 : (1 : ℝ) = ‖MO430662.tail (MO430662.elemB - b') n‖ := by
        rw [MO430662.tail_sub, lp.coeFn_sub, Pi.sub_apply, htb0, sub_zero]
        change (1 : ℝ) = ‖if Even n then (0 : ℂ) else 1‖
        simp [hneven]
      calc
        (1 : ℝ) = ‖MO430662.tail (MO430662.elemB - b') n‖ := h1
        _ ≤ ‖MO430662.tail (MO430662.elemB - b')‖ := MO430662.norm_tail_apply_le _ n
        _ ≤ ‖MO430662.elemB - b'‖ := by
          rw [MO430662.norm_eq_add]
          linarith [norm_nonneg (MO430662.scalar (MO430662.elemB - b'))]
    linarith
  · rw [MO430662.charInf_apply] at hb_inf
    have hev : ∀ᶠ n : ℕ in atTop, MO430662.eval n b' ≠ 0 :=
      (MO430662.tendsto_eval_scalar b').eventually_ne hb_inf
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    have ha_eval0 : ∀ n ≥ N, MO430662.eval n a' = 0 := by
      intro n hn
      have h0 : MO430662.eval n a' * MO430662.eval n b' = 0 := by
        rw [← MO430662.eval_mul, hprod0, MO430662.eval_zero]
      exact (mul_eq_zero.mp h0).resolve_right (hN n hn)
    have ha_scalar0 : MO430662.scalar a' = 0 := by
      have h1 : Tendsto (fun n : ℕ => MO430662.eval n a') atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn => (ha_eval0 n hn).symm⟩)
      exact tendsto_nhds_unique (MO430662.tendsto_eval_scalar a') h1
    let n := 2 * N
    have hnN : N ≤ n := by omega
    have heven : Even n := ⟨N, by omega⟩
    have hta0 : MO430662.tail a' n = 0 := by
      have h0 := ha_eval0 n hnN
      unfold MO430662.eval at h0
      rw [ha_scalar0, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (MO430662.weight_ne_zero n)
    have hdiff : 1 ≤ ‖MO430662.elemA - a'‖ := by
      have h1 : (1 : ℝ) = ‖MO430662.tail (MO430662.elemA - a') n‖ := by
        rw [MO430662.tail_sub, lp.coeFn_sub, Pi.sub_apply, hta0, sub_zero]
        change (1 : ℝ) = ‖if Even n then (1 : ℂ) else 0‖
        simp [heven]
      calc
        (1 : ℝ) = ‖MO430662.tail (MO430662.elemA - a') n‖ := h1
        _ ≤ ‖MO430662.tail (MO430662.elemA - a')‖ := MO430662.norm_tail_apply_le _ n
        _ ≤ ‖MO430662.elemA - a'‖ := by
          rw [MO430662.norm_eq_add]
          linarith [norm_nonneg (MO430662.scalar (MO430662.elemA - a'))]
    linarith
