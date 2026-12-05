import OMAStatements.S_mo_294239

/-!
# Counterexample to MO #294239

We refute the statement using `A = ℚ[t, u, v, {u * z_n, v * z_n}_{n ∈ ℕ}] ⊆ ℚ[t, u, v, {z_n}]`,
`f = t`, and `I = Ideal.span {u, v}`. The element
`ξ = (-∑_{n≥0} v z_n t^n) ⊗ u + (∑_{n≥0} u z_n t^n) ⊗ v ∈ Â ⊗[A] I`
lies in the kernel of `AdicCompletion.ofTensorProduct (Ideal.span {f}) I`, yet `ξ ≠ 0`.
-/

noncomputable section

namespace MO294239

abbrev V : Type := Fin 3 ⊕ ℕ

abbrev P : Type := MvPolynomial V ℚ

abbrev tP : P := MvPolynomial.X (Sum.inl 0)
abbrev uP : P := MvPolynomial.X (Sum.inl 1)
abbrev vP : P := MvPolynomial.X (Sum.inl 2)
abbrev zP (n : ℕ) : P := MvPolynomial.X (Sum.inr n)

def A : Subring P :=
  Subring.closure ({tP, uP, vP} ∪ Set.range (fun n : ℕ => uP * zP n) ∪
    Set.range (fun n : ℕ => vP * zP n))

def fA : A := ⟨tP, Subring.subset_closure (by simp)⟩
def uA : A := ⟨uP, Subring.subset_closure (by simp)⟩
def vA : A := ⟨vP, Subring.subset_closure (by simp)⟩
def aA (n : ℕ) : A := ⟨uP * zP n, Subring.subset_closure (by simp)⟩
def bA (n : ℕ) : A := ⟨vP * zP n, Subring.subset_closure (by simp)⟩

lemma fA_ne_zero : fA ≠ 0 := by
  intro h
  have h1 : tP = 0 := congrArg Subtype.val h
  exact MvPolynomial.X_ne_zero (Sum.inl 0) h1

lemma neg_b_u_add_a_v (n : ℕ) : (-bA n) * uA + aA n * vA = 0 := by
  ext
  simp [aA, bA, uA, vA]
  ring

abbrev J : Ideal A := Ideal.span {fA}

def I : Ideal A := Ideal.span {uA, vA}

lemma I_fg : I.FG := ⟨{uA, vA}, by simp [I]⟩

def uI : I := ⟨uA, Ideal.subset_span (by simp)⟩
def vI : I := ⟨vA, Ideal.subset_span (by simp)⟩

def s₁ (m : ℕ) : A := - ∑ n ∈ Finset.range m, bA n * fA ^ n
def s₂ (m : ℕ) : A := ∑ n ∈ Finset.range m, aA n * fA ^ n

lemma pow_mem_J_pow {m n : ℕ} (hmn : m ≤ n) : fA ^ n ∈ (J ^ m • ⊤ : Ideal A) := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨fA ^ (n - m), by rw [← pow_add, Nat.add_sub_of_le hmn]⟩

lemma s₁_compat {m k : ℕ} (hmk : m ≤ k) :
    AdicCompletion.transitionMap J A hmk (Submodule.Quotient.mk (s₁ k)) =
      Submodule.Quotient.mk (s₁ m) := by
  change Submodule.Quotient.mk (s₁ k) = Submodule.Quotient.mk (s₁ m)
  rw [Submodule.Quotient.eq]
  have hdiff : s₁ k - s₁ m = - ∑ n ∈ Finset.Ico m k, bA n * fA ^ n := by
    simp only [s₁]
    rw [← Finset.sum_range_add_sum_Ico _ hmk]
    ring
  rw [hdiff]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun n hn => ?_)
  have hmn : m ≤ n := (Finset.mem_Ico.mp hn).1
  simpa only [smul_eq_mul] using Ideal.mul_mem_left _ (bA n) (pow_mem_J_pow hmn)

lemma s₂_compat {m k : ℕ} (hmk : m ≤ k) :
    AdicCompletion.transitionMap J A hmk (Submodule.Quotient.mk (s₂ k)) =
      Submodule.Quotient.mk (s₂ m) := by
  change Submodule.Quotient.mk (s₂ k) = Submodule.Quotient.mk (s₂ m)
  rw [Submodule.Quotient.eq]
  have hdiff : s₂ k - s₂ m = ∑ n ∈ Finset.Ico m k, aA n * fA ^ n := by
    simp only [s₂]
    rw [← Finset.sum_range_add_sum_Ico _ hmk, add_sub_cancel_left]
  rw [hdiff]
  refine Submodule.sum_mem _ fun n hn => ?_
  have hmn : m ≤ n := (Finset.mem_Ico.mp hn).1
  simpa only [smul_eq_mul] using Ideal.mul_mem_left _ (aA n) (pow_mem_J_pow hmn)

def α₁ : AdicCompletion J A := ⟨fun m => Submodule.Quotient.mk (s₁ m), s₁_compat⟩
def α₂ : AdicCompletion J A := ⟨fun m => Submodule.Quotient.mk (s₂ m), s₂_compat⟩

open TensorProduct

def ξ : AdicCompletion J A ⊗[A] I := α₁ ⊗ₜ[A] uI + α₂ ⊗ₜ[A] vI

lemma ofTensorProduct_ξ : AdicCompletion.ofTensorProduct J I ξ = 0 := by
  ext m
  simp only [ξ, map_add, AdicCompletion.ofTensorProduct_tmul, AdicCompletion.val_add_apply,
    AdicCompletion.smul_eval, AdicCompletion.of_apply, AdicCompletion.val_zero_apply]
  change (Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) (s₁ m)) •
      (Submodule.Quotient.mk (p := (J ^ m • ⊤ : Submodule A I)) uI) +
    (Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) (s₂ m)) •
      (Submodule.Quotient.mk (p := (J ^ m • ⊤ : Submodule A I)) vI) = 0
  have hmk : ∀ (r : A) (x : I),
      (Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) r) •
        (Submodule.Quotient.mk (p := (J ^ m • ⊤ : Submodule A I)) x) =
      Submodule.Quotient.mk (p := (J ^ m • ⊤ : Submodule A I)) (r • x) := fun _ _ => rfl
  rw [hmk, hmk, ← Submodule.Quotient.mk_add]
  suffices hzero : s₁ m • uI + s₂ m • vI = 0 by rw [hzero, Submodule.Quotient.mk_zero]
  refine Subtype.ext ?_
  simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul, ZeroMemClass.coe_zero, uI, vI, s₁, s₂]
  rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun n _ => ?_
  calc -(bA n * fA ^ n * uA) + aA n * fA ^ n * vA
      = fA ^ n * ((-bA n) * uA + aA n * vA) := by ring
    _ = 0 := by rw [neg_b_u_add_a_v n, mul_zero]

lemma coeff_mul_fA_pow (r : A) (m : ℕ) (μ : V →₀ ℕ) (hμ : μ (Sum.inl 0) < m) :
    MvPolynomial.coeff μ (r.1 * fA.1 ^ m) = 0 := by
  have hf : fA.1 ^ m = MvPolynomial.monomial (Finsupp.single (Sum.inl 0) m) (1 : ℚ) := by
    simp [fA, tP, MvPolynomial.X_pow_eq_monomial]
  rw [hf, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hp2
  · have hsum : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hle : p.2 (Sum.inl 0) ≤ μ (Sum.inl 0) := by
      rw [← hsum, Finsupp.add_apply]
      exact Nat.le_add_left _ _
    rw [← hp2, Finsupp.single_eq_same] at hle
    omega
  · simp

lemma coeff_eq_of_smod {x y : A} {m : ℕ} (hxy : x - y ∈ (J ^ m • ⊤ : Ideal A))
    {μ : V →₀ ℕ} (hμ : μ (Sum.inl 0) < m) :
    MvPolynomial.coeff μ x.1 = MvPolynomial.coeff μ y.1 := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxy
  obtain ⟨r, hr⟩ := hxy
  have h1 : x.1 - y.1 = r.1 * fA.1 ^ m := by
    rw [← AddSubgroupClass.coe_sub, hr, Subring.coe_mul, SubmonoidClass.coe_pow, mul_comm]
  have h2 : MvPolynomial.coeff μ (x.1 - y.1) = 0 := by
    rw [h1]
    exact coeff_mul_fA_pow r m μ hμ
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at h2
  exact h2

def hatCoeff (μ : V →₀ ℕ) (γ : AdicCompletion J A) : ℚ :=
  MvPolynomial.coeff μ (Quotient.out (γ.val (μ (Sum.inl 0) + 1))).1

lemma hatCoeff_eq_of_mk {γ : AdicCompletion J A} {μ : V →₀ ℕ} {m : ℕ}
    (hm : μ (Sum.inl 0) < m) {g : A}
    (hg : γ.val m = Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) g) :
    hatCoeff μ γ = MvPolynomial.coeff μ g.1 := by
  let m₀ := μ (Sum.inl 0) + 1
  let g₀ : A := Quotient.out (γ.val m₀)
  change MvPolynomial.coeff μ g₀.1 = MvPolynomial.coeff μ g.1
  have hmk₀ : γ.val m₀ = Submodule.Quotient.mk g₀ := (Quotient.out_eq (γ.val m₀)).symm
  have hcompat : AdicCompletion.transitionMap J A hm (γ.val m) = γ.val m₀ := γ.property hm
  rw [hg, hmk₀] at hcompat
  change Submodule.Quotient.mk (p := (J ^ m₀ • ⊤ : Ideal A)) g = Submodule.Quotient.mk g₀ at hcompat
  rw [Submodule.Quotient.eq] at hcompat
  exact (coeff_eq_of_smod hcompat (Nat.lt_succ_self _)).symm

lemma hatCoeff_add (μ : V →₀ ℕ) (γ₁ γ₂ : AdicCompletion J A) :
    hatCoeff μ (γ₁ + γ₂) = hatCoeff μ γ₁ + hatCoeff μ γ₂ := by
  let m := μ (Sum.inl 0) + 1
  let g₁ : A := Quotient.out (γ₁.val m)
  let g₂ : A := Quotient.out (γ₂.val m)
  have h1 : γ₁.val m = Submodule.Quotient.mk g₁ := (Quotient.out_eq _).symm
  have h2 : γ₂.val m = Submodule.Quotient.mk g₂ := (Quotient.out_eq _).symm
  have h12 : (γ₁ + γ₂).val m = Submodule.Quotient.mk (g₁ + g₂) := by
    rw [AdicCompletion.val_add_apply, h1, h2, Submodule.Quotient.mk_add]
  rw [hatCoeff_eq_of_mk (Nat.lt_succ_self _) h12,
    hatCoeff_eq_of_mk (Nat.lt_succ_self _) h1,
    hatCoeff_eq_of_mk (Nat.lt_succ_self _) h2]
  simp [MvPolynomial.coeff_add]

lemma hatCoeff_sum {ι : Type*} (s : Finset ι) (μ : V →₀ ℕ) (F : ι → AdicCompletion J A) :
    hatCoeff μ (∑ j ∈ s, F j) = ∑ j ∈ s, hatCoeff μ (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : AdicCompletion J A).val (μ (Sum.inl 0) + 1) = Submodule.Quotient.mk (0 : A) := rfl
    rw [hatCoeff_eq_of_mk (Nat.lt_succ_self _) h0]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hatCoeff_add, ih]

lemma A_support_zn_le (N : ℕ) (x : A) :
    ∀ ν ∈ x.1.support, ν (Sum.inr N) ≤ ν (Sum.inl 1) + ν (Sum.inl 2) := by
  obtain ⟨p, hp⟩ := x
  change ∀ ν ∈ p.support, ν (Sum.inr N) ≤ ν (Sum.inl 1) + ν (Sum.inl 2)
  induction hp using Subring.closure_induction with
  | mem y hy =>
    rcases hy with (hy | ⟨n, rfl⟩) | ⟨n, rfl⟩
    · rcases hy with rfl | rfl | rfl
      · intro ν hν
        rw [tP, MvPolynomial.support_X, Finset.mem_singleton] at hν
        subst hν
        simp
      · intro ν hν
        rw [uP, MvPolynomial.support_X, Finset.mem_singleton] at hν
        subst hν
        simp
      · intro ν hν
        rw [vP, MvPolynomial.support_X, Finset.mem_singleton] at hν
        subst hν
        simp
    · intro ν hν
      have hmul := MvPolynomial.support_mul uP (zP n) hν
      rw [uP, zP, MvPolynomial.support_X, MvPolynomial.support_X] at hmul
      obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp hmul
      simp only [Finset.mem_singleton] at hν₁ hν₂
      subst hν₁; subst hν₂
      by_cases hn : n = N <;> simp [hn]
    · intro ν hν
      have hmul := MvPolynomial.support_mul vP (zP n) hν
      rw [vP, zP, MvPolynomial.support_X, MvPolynomial.support_X] at hmul
      obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp hmul
      simp only [Finset.mem_singleton] at hν₁ hν₂
      subst hν₁; subst hν₂
      by_cases hn : n = N <;> simp [hn]
  | zero => intro ν hν; simp at hν
  | one =>
    intro ν hν
    simp [MvPolynomial.support_one] at hν
    subst hν
    simp
  | neg y _ ih =>
    intro ν hν
    rw [MvPolynomial.support_neg] at hν
    exact ih ν hν
  | add x y _ _ ihx ihy =>
    intro ν hν
    rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h | h
    · exact ihx ν h
    · exact ihy ν h
  | mul x y _ _ ihx ihy =>
    intro ν hν
    have hmul := MvPolynomial.support_mul x y hν
    obtain ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩ := Finset.mem_add.mp hmul
    have h1 := ihx ν₁ hν₁
    have h2 := ihy ν₂ hν₂
    simp only [Finsupp.add_apply]
    omega

lemma u_deg_pos_of_syzygy {p q : A} (hpq : p * uA + q * vA = 0)
    {ν : V →₀ ℕ} (hν : ν ∈ q.1.support) : 1 ≤ ν (Sum.inl 1) := by
  by_contra hlt
  have hzero : ν (Sum.inl 1) = 0 := by omega
  have hP : p.1 * uP + q.1 * vP = 0 := by
    have := congrArg Subtype.val hpq
    simpa [uA, vA] using this
  let μ' : V →₀ ℕ := ν + Finsupp.single (Sum.inl 2) 1
  have hcoeff : MvPolynomial.coeff μ' (p.1 * uP + q.1 * vP) = 0 := by
    rw [hP, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_add] at hcoeff
  have hpu : MvPolynomial.coeff μ' (p.1 * uP) = 0 := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pair hpair => ?_
    rw [uP, MvPolynomial.coeff_X]
    split_ifs with hpair2
    · exfalso
      have hsum : pair.1 + pair.2 = μ' := Finset.HasAntidiagonal.mem_antidiagonal.mp hpair
      have h1 : pair.2 (Sum.inl 1) ≤ μ' (Sum.inl 1) := by
        rw [← hsum, Finsupp.add_apply]
        exact Nat.le_add_left _ _
      rw [← hpair2, Finsupp.single_eq_same] at h1
      have hμ'1 : μ' (Sum.inl 1) = 0 := by simp [μ', hzero]
      omega
    · simp
  have hqv : MvPolynomial.coeff μ' (q.1 * vP) = MvPolynomial.coeff ν q.1 := by
    rw [vP, MvPolynomial.coeff_mul_X]
  rw [hpu, zero_add, hqv] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hν) hcoeff

lemma ξ_ne_zero : ξ ≠ 0 := by
  intro hξ
  let g : (A × A) →ₗ[A] I :=
    { toFun := fun pq => pq.1 • uI + pq.2 • vI
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun r x => by simp [smul_add, smul_smul] }
  have hg_surj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rw [I, Ideal.mem_span_pair] at hx
    obtain ⟨p, q, hpq⟩ := hx
    refine ⟨(p, q), Subtype.ext ?_⟩
    simpa [g, uI, vI, smul_eq_mul] using hpq
  let K := LinearMap.ker g
  have hexact : Function.Exact K.subtype g := LinearMap.exact_iff.mpr (Submodule.range_subtype K).symm
  have hltensor := lTensor_exact (AdicCompletion J A) hexact hg_surj
  let ξ₀ : AdicCompletion J A ⊗[A] (A × A) := α₁ ⊗ₜ[A] (1, 0) + α₂ ⊗ₜ[A] (0, 1)
  have hξ₀_ker : ξ₀ ∈ LinearMap.ker (LinearMap.lTensor (AdicCompletion J A) g) := by
    rw [LinearMap.mem_ker, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have hg1 : g (1, 0) = uI := by simp [g]
    have hg2 : g (0, 1) = vI := by simp [g]
    rw [hg1, hg2]
    exact hξ
  rw [hltensor.linearMap_ker_eq] at hξ₀_ker
  obtain ⟨w, hw⟩ := hξ₀_ker
  let π₂ : AdicCompletion J A ⊗[A] (A × A) →ₗ[A] AdicCompletion J A :=
    TensorProduct.lift
      { toFun := fun α =>
          { toFun := fun pq => α * algebraMap A (AdicCompletion J A) pq.2
            map_add' := fun x y => by simp [mul_add]
            map_smul' := fun r x => by simp [Algebra.smul_def, mul_left_comm] }
        map_add' := fun x y => LinearMap.ext fun pq => by simp [add_mul]
        map_smul' := fun r x => LinearMap.ext fun pq => by simp [Algebra.smul_def, mul_assoc] }
  let S : Submodule (AdicCompletion J A) (AdicCompletion J A) :=
    Submodule.span (AdicCompletion J A) (Set.range fun k : K => algebraMap A (AdicCompletion J A) k.1.2)
  have hw_mem : ∀ z : AdicCompletion J A ⊗[A] K,
      π₂ (LinearMap.lTensor (AdicCompletion J A) K.subtype z) ∈ S := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul γ k =>
      change γ * algebraMap A (AdicCompletion J A) k.1.2 ∈ S
      rw [← smul_eq_mul]
      exact Submodule.smul_mem _ γ (Submodule.subset_span ⟨k, rfl⟩)
    | add x y hx hy =>
      rw [map_add, map_add]
      exact S.add_mem hx hy
  have hmem := hw_mem w
  have hπ₂ξ₀ : π₂ ξ₀ = α₂ := by
    simp [ξ₀, π₂]
  rw [hw, hπ₂ξ₀] at hmem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  let s : Finset K := γ.support
  let fvar : V → ℕ := fun v => match v with | Sum.inl _ => 0 | Sum.inr n => n
  let N : ℕ := 1 + s.sup fun k => k.1.2.1.vars.sup fvar
  have hN_not_mem : ∀ k ∈ s, Sum.inr N ∉ k.1.2.1.vars := by
    intro k hk hmem
    have h1 : fvar (Sum.inr N) ≤ k.1.2.1.vars.sup fvar := Finset.le_sup hmem
    have h2 : k.1.2.1.vars.sup fvar ≤ s.sup fun k => k.1.2.1.vars.sup fvar :=
      Finset.le_sup (f := fun k : K => k.1.2.1.vars.sup fvar) hk
    dsimp [fvar, N] at h1 h2
    omega
  let μ₀ : V →₀ ℕ :=
    Finsupp.single (Sum.inl 0) N + Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inr N) 1
  have hLHS : hatCoeff μ₀ α₂ = 1 := by
    have hval : α₂.val (N + 1) = Submodule.Quotient.mk (s₂ (N + 1)) := rfl
    have hμ₀0 : μ₀ (Sum.inl 0) = N := by simp [μ₀]
    rw [hatCoeff_eq_of_mk (by omega) hval]
    simp only [s₂]
    rw [AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum, Finset.sum_eq_single N]
    · have hterm : (aA N * fA ^ N).1 = MvPolynomial.monomial μ₀ (1 : ℚ) := by
        have hx : ∀ i : V, MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℚ) :=
          fun _ => rfl
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, aA, fA, uP, zP, tP, μ₀, hx,
          MvPolynomial.monomial_pow, MvPolynomial.monomial_mul, Finsupp.smul_single, smul_eq_mul,
          one_pow, mul_one]
        congr 1
        abel
      rw [hterm, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro n hn hne
      have hterm : (aA n * fA ^ n).1 = MvPolynomial.monomial
          (Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inr n) 1 +
            Finsupp.single (Sum.inl 0) n) (1 : ℚ) := by
        have hx : ∀ i : V, MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℚ) :=
          fun _ => rfl
        simp [aA, fA, uP, zP, tP, hx, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul]
      rw [hterm, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have := congrArg (fun ν : V →₀ ℕ => ν (Sum.inl 0)) heq
        simp [μ₀] at this
        exact hne this
      · rfl
    · intro hN; simp at hN
  have hRHS : hatCoeff μ₀ (γ.sum fun k c => c • algebraMap A (AdicCompletion J A) k.1.2) = 0 := by
    change hatCoeff μ₀ (∑ k ∈ s, γ k • algebraMap A (AdicCompletion J A) k.1.2) = 0
    rw [hatCoeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    let qk : A := k.1.2
    let pk : A := k.1.1
    have hsyz : pk * uA + qk * vA = 0 := by
      have hmem : k.1 ∈ K := k.2
      rw [LinearMap.mem_ker] at hmem
      have := congrArg Subtype.val hmem
      simpa [g, uI, vI, smul_eq_mul, pk, qk] using this
    let m := μ₀ (Sum.inl 0) + 1
    let g_k : A := Quotient.out ((γ k).val m)
    have hgk : (γ k).val m = Submodule.Quotient.mk g_k := (Quotient.out_eq _).symm
    have hprod : (γ k • algebraMap A (AdicCompletion J A) qk).val m =
        Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) (g_k * qk) := by
      change (γ k * algebraMap A (AdicCompletion J A) qk).val m =
        Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) (g_k * qk)
      have hqkm : (algebraMap A (AdicCompletion J A) qk).val m =
          Submodule.Quotient.mk (p := (J ^ m • ⊤ : Ideal A)) qk := rfl
      rw [AdicCompletion.val_mul, hgk, hqkm]
      rfl
    rw [hatCoeff_eq_of_mk (Nat.lt_succ_self _) hprod, Subring.coe_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun pair hpair => ?_
    by_cases h1 : pair.1 ∈ g_k.1.support
    · by_cases h2 : pair.2 ∈ qk.1.support
      · exfalso
        have hsum : pair.1 + pair.2 = μ₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hpair
        have hp2_zn : pair.2 (Sum.inr N) = 0 := by
          by_contra hnz
          have hmem : Sum.inr N ∈ pair.2.support := Finsupp.mem_support_iff.mpr hnz
          exact hN_not_mem k hk
            ((MvPolynomial.mem_vars_iff_mem_support (Sum.inr N)).mpr ⟨pair.2, h2, hmem⟩)
        have hp1_zn : 1 ≤ pair.1 (Sum.inr N) := by
          have := congrArg (fun ν : V →₀ ℕ => ν (Sum.inr N)) hsum
          simp [hp2_zn, μ₀] at this
          omega
        have hwt1 : 1 ≤ pair.1 (Sum.inl 1) + pair.1 (Sum.inl 2) :=
          hp1_zn.trans (A_support_zn_le N g_k pair.1 h1)
        have hwt2 : 1 ≤ pair.2 (Sum.inl 1) := u_deg_pos_of_syzygy hsyz h2
        have htot := congrArg (fun ν : V →₀ ℕ => ν (Sum.inl 1) + ν (Sum.inl 2)) hsum
        simp [μ₀] at htot
        omega
      · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
  rw [hγ] at hRHS
  linarith

end MO294239

theorem OMA.solution : type_of% @OMA.S_mo_294239.main := by
  intro hall
  have hbij := hall MO294239.A MO294239.fA MO294239.I MO294239.fA_ne_zero MO294239.I_fg
  have hξ := hbij.1 (MO294239.ofTensorProduct_ξ.trans (map_zero _).symm)
  exact MO294239.ξ_ne_zero hξ
