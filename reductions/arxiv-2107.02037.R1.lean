import OMAStatements.S_arxiv_2107_02037
import Mathlib

/-!
# Moments of Dirichlet `L`-functions over `𝔽_q[T]`: the cases `k ≤ 2` and the rest

Reduction of Yiasemides' Conjecture 1.1 (arXiv:2107.02037), formalized as
`OMA.S_arxiv_2107_02037.main`.

The case `k = 0` is proved here: the average of `1` over the primitive characters is `1`, and
`mainTerm 0 R = 1` because `fConst 0 = 1`, `localSum 0 x = 1` and `aConst K 0 = 1`.

The arithmetic constants of the conjecture are also evaluated here, so that the hypotheses can
state the cases `k = 1, 2` in closed form.
* `localSum 1 x = (1 - x)⁻¹` and `aConst K 1 = 1`, so
  `mainTerm 1 R = ∏_{P ∣ R} (1 - |P|⁻¹) · deg R`, which is `(ϕ(R)/|R|) deg R`.
* `localSum 2 x = ∑_m (m + 1)² x^m = (1 + x)/(1 - x)³`, so each Euler factor of `a(2)` is
  `(1 - x)⁴ (1 + x)/(1 - x)³ = 1 - x²`. The Euler product `∏_P (1 - |P|⁻²) = ζ_A(2)⁻¹ = 1 - q⁻¹`
  is proved from unique factorization of monic polynomials (`hasProd_euler`): for every finite
  set of monic irreducibles the product of `(1 - |P|⁻²)⁻¹` is at most `∑_A |A|⁻² = (1 - q⁻¹)⁻¹`,
  and the primes of degree at most `D` already give `∑_{deg A ≤ D} |A|⁻²`. With `fConst 2 = 1/12`
  this gives `mainTerm 2 R = ((1 - q⁻¹)/12) ∏_{P ∣ R} (1 - |P|⁻¹)³/(1 + |P|⁻¹) · (deg R)⁴`.

The hypotheses:
* `H1` (`k = 1`): the second moment `∼ (ϕ(R)/|R|) deg R`. Andrade and Yiasemides
  (arXiv:1901.06295, Theorem 2.4) evaluate it exactly for square-full `R`. `H1` asks for every
  monic `R` with primitive characters.
* `H2` (`k = 2`): the fourth moment `∼ ((1 - q⁻¹)/12) ∏_{P ∣ R} (1 - |P|⁻¹)³/(1 + |P|⁻¹)
  (deg R)⁴`, Theorem 2.5 of Andrade and Yiasemides, proved for every monic `R`.
* `H3` (`k ≥ 3`): the conjecture itself, open for every `k ≥ 3`.
-/

namespace OMA.R_arxiv_2107_02037_R1

open OMA.S_arxiv_2107_02037 Polynomial

open scoped Classical

/-- `k = 1`: the second moment of primitive `L(1/2, χ)` is `∼ ∏_{P ∣ R} (1 - |P|⁻¹) · deg R`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ R : K[X], R.Monic →
    N ≤ R.natDegree → 0 < phiStar R →
      |moment 1 R - (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹)) * (R.natDegree : ℝ)| ≤
        ε * ((∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹)) * (R.natDegree : ℝ))

/-- `k = 2`: the fourth moment (Andrade and Yiasemides, Theorem 2.5). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ R : K[X], R.Monic →
    N ≤ R.natDegree → 0 < phiStar R →
      |moment 2 R - ((1 - (Fintype.card K : ℝ)⁻¹) / 12) *
          (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹) ^ 3 / (1 + (absVal P)⁻¹)) *
            (R.natDegree : ℝ) ^ 4| ≤
        ε * (((1 - (Fintype.card K : ℝ)⁻¹) / 12) *
          (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹) ^ 3 / (1 + (absVal P)⁻¹)) *
            (R.natDegree : ℝ) ^ 4)

/-- `k ≥ 3`: the open range of the conjecture. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ), 3 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ R : K[X], R.Monic → N ≤ R.natDegree → 0 < phiStar R →
      |moment k R - mainTerm k R| ≤ ε * mainTerm k R

section

variable {K : Type} [Field K] [Fintype K]

lemma card_gt_one : (1 : ℝ) < Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card

lemma one_lt_absVal {P : K[X]} (hP : 0 < P.natDegree) : 1 < absVal P :=
  one_lt_pow₀ card_gt_one hP.ne'

lemma absVal_pos (P : K[X]) : 0 < absVal P :=
  pow_pos (by linarith [card_gt_one (K := K)]) _

lemma absVal_inv_pos (P : K[X]) : 0 < (absVal P)⁻¹ := inv_pos.2 (absVal_pos P)

lemma absVal_inv_lt_one {P : K[X]} (hP : 0 < P.natDegree) : (absVal P)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_absVal hP)

lemma localSum_zero (x : ℝ) : localSum 0 x = 1 := by
  unfold localSum
  rw [tsum_eq_single 0]
  · simp [Nat.multichoose_zero_right]
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [Nat.multichoose_zero_succ]

lemma localSum_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : localSum 1 x = (1 - x)⁻¹ := by
  unfold localSum
  simp only [Nat.multichoose_one, Nat.cast_one, one_pow, one_mul]
  exact tsum_geometric_of_lt_one h0 h1

lemma localSum_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    localSum 2 x = (1 + x) / (1 - x) ^ 3 := by
  unfold localSum
  have hx : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hx
  have h1' := hasSum_choose_mul_geometric_of_norm_lt_one 1 hx
  have key := (h2.mul_left 2).sub h1'
  have hne : (1 - x) ≠ 0 := by linarith
  have hfun : (fun m : ℕ => ((Nat.multichoose 2 m : ℕ) : ℝ) ^ 2 * x ^ m) =
      fun m : ℕ => 2 * ((((m + 2).choose 2 : ℕ) : ℝ) * x ^ m) - (((m + 1).choose 1 : ℕ) : ℝ) * x ^ m := by
    funext m
    rw [Nat.multichoose_two, Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  rw [hfun, key.tsum_eq]
  field_simp
  ring

lemma fConst_zero : fConst 0 = 1 := by simp [fConst]

lemma fConst_one : fConst 1 = 1 := by simp [fConst]

lemma fConst_two : fConst 2 = 1 / 12 := by
  simp [fConst, Finset.prod_range_succ, Nat.factorial]
  norm_num

omit [Fintype K] in
lemma natDegree_pos_of_mem {P : {P : K[X] // P.Monic ∧ Irreducible P}} : 0 < P.1.natDegree :=
  Irreducible.natDegree_pos P.2.2

lemma aConst_zero : aConst K 0 = 1 := by
  unfold aConst
  simp [localSum_zero]

lemma aConst_one : aConst K 1 = 1 := by
  unfold aConst
  have h : ∀ P : {P : K[X] // P.Monic ∧ Irreducible P},
      (1 - (absVal P.1)⁻¹) ^ (1 ^ 2) * localSum 1 (absVal P.1)⁻¹ = 1 := by
    intro P
    have hlt := absVal_inv_lt_one (natDegree_pos_of_mem (P := P))
    rw [localSum_one (absVal_inv_pos _).le hlt, one_pow, pow_one]
    exact mul_inv_cancel₀ (by linarith)
  simp_rw [h]
  exact tprod_one

omit [Fintype K] in
lemma irreducible_of_mem_primeDivisors {R P : K[X]} (h : P ∈ primeDivisors R) : Irreducible P :=
  UniqueFactorizationMonoid.irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 h)

lemma mainTerm_zero (R : K[X]) : mainTerm 0 R = 1 := by
  simp [mainTerm, fConst_zero, aConst_zero, localSum_zero]

lemma mainTerm_one (R : K[X]) :
    mainTerm 1 R = (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹)) * (R.natDegree : ℝ) := by
  unfold mainTerm
  rw [fConst_one, aConst_one, one_mul, one_mul, one_pow, pow_one]
  congr 1
  refine Finset.prod_congr rfl fun P hP => ?_
  have hd := Irreducible.natDegree_pos (irreducible_of_mem_primeDivisors hP)
  rw [localSum_one (absVal_inv_pos _).le (absVal_inv_lt_one hd), inv_inv]

lemma finsum_mem_one_real {α : Type*} (s : Set α) : ∑ᶠ i ∈ s, (1 : ℝ) = s.ncard := by
  rcases s.infinite_or_finite with hs | hs
  · rw [hs.ncard, finsum_mem_eq_zero_of_infinite]
    · simp
    · simpa [Function.support_const] using hs
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, Set.ncard_eq_toFinset_card s hs]
    simp

lemma moment_zero (R : K[X]) (h : 0 < phiStar R) : moment 0 R = 1 := by
  unfold moment
  simp only [mul_zero, pow_zero]
  have hs : (∑ᶠ (χ : DirichletChar R) (_ : IsPrimitive χ), (1 : ℝ)) = (phiStar R : ℝ) := by
    have := finsum_mem_one_real {χ : DirichletChar R | IsPrimitive χ}
    unfold phiStar
    rw [← Nat.card_coe_set_eq] at this
    exact this
  rw [hs]
  exact div_self (by exact_mod_cast h.ne')

lemma mem_monicOfDegree {n : ℕ} {A : K[X]} :
    A ∈ monicOfDegree K n ↔ A.Monic ∧ A.natDegree = n := by
  unfold monicOfDegree
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, -, rfl⟩
    have hdeg := degree_sum_fin_lt c
    refine ⟨monic_X_pow_add hdeg, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rwa [degree_X_pow]
  · rintro ⟨hm, rfl⟩
    refine ⟨fun i => A.coeff i, Finset.mem_univ _, ?_⟩
    conv_rhs => rw [hm.as_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (A.coeff i) * X ^ i)]

lemma card_monicOfDegree (n : ℕ) : (monicOfDegree K n).card = Fintype.card K ^ n := by
  unfold monicOfDegree
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  intro c c' h
  funext i
  have := congrArg (fun p => p.coeff i) h
  simpa [coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, i.isLt.ne, Fin.val_inj] using this

omit [Fintype K] in
lemma natDegree_le_of_mem_normalizedFactors {B Q : K[X]} (hB : B ≠ 0)
    (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors B) : Q.natDegree ≤ B.natDegree :=
  natDegree_le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ) hB

omit [Fintype K] in
lemma monic_of_mem_normalizedFactors {B Q : K[X]}
    (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors B) : Q.Monic := by
  have hn := UniqueFactorizationMonoid.normalize_normalized_factor Q hQ
  have h0 : Q ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ).ne_zero
  rw [← hn]
  exact monic_normalize h0

omit [Fintype K] in
lemma prod_normalizedFactors_eq {B : K[X]} (hB : B.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors B).prod = B := by
  refine eq_of_monic_of_associated ?_ hB (UniqueFactorizationMonoid.prod_normalizedFactors hB.ne_zero)
  simpa using monic_multiset_prod_of_monic (UniqueFactorizationMonoid.normalizedFactors B) id
    fun Q hQ => monic_of_mem_normalizedFactors hQ

omit [Fintype K] in
lemma card_normalizedFactors_le {B : K[X]} (hB : B.Monic) :
    Multiset.card (UniqueFactorizationMonoid.normalizedFactors B) ≤ B.natDegree := by
  conv_rhs => rw [← prod_normalizedFactors_eq hB]
  rw [natDegree_multiset_prod_of_monic _ fun Q hQ => monic_of_mem_normalizedFactors hQ]
  have := Multiset.card_nsmul_le_sum (s := (UniqueFactorizationMonoid.normalizedFactors B).map natDegree)
    (a := 1) (fun d hd => by
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hd
      exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ).natDegree_pos)
  simpa using this

omit [Fintype K] in
lemma count_sum_nsmul_singleton {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (x : s → ℕ) (i₀ : s) :
    Multiset.count i₀.1.1 (∑ i : s, x i • ({i.1.1} : Multiset K[X])) = x i₀ := by
  rw [Multiset.count_sum', Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg, mul_zero]
    intro h
    exact hi (Subtype.ext (Subtype.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype K] in
lemma mem_sum_nsmul_singleton {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} {x : s → ℕ} {Q : K[X]}
    (hQ : Q ∈ ∑ i : s, x i • ({i.1.1} : Multiset K[X])) : Q.Monic ∧ Irreducible Q := by
  rw [Multiset.mem_sum] at hQ
  obtain ⟨i, -, hi⟩ := hQ
  have := Multiset.mem_of_mem_nsmul hi
  rw [Multiset.mem_singleton] at this
  subst this
  exact i.1.2

omit [Fintype K] in
lemma normalizedFactors_sum_nsmul {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (x : s → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∑ i : s, x i • ({i.1.1} : Multiset K[X])).prod =
      ∑ i : s, x i • ({i.1.1} : Multiset K[X]) := by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq _ fun Q hQ => (mem_sum_nsmul_singleton hQ).2]
  conv_rhs => rw [← Multiset.map_id (∑ i : s, x i • ({i.1.1} : Multiset K[X]))]
  exact Multiset.map_congr rfl fun Q hQ => (mem_sum_nsmul_singleton hQ).1.normalize_eq_self

omit [Fintype K] in
lemma prod_sum_nsmul {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (x : s → ℕ) :
    (∑ i : s, x i • ({i.1.1} : Multiset K[X])).prod = ∏ i : s, i.1.1 ^ x i := by
  rw [Multiset.prod_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Multiset.prod_nsmul, Multiset.prod_singleton]

omit [Fintype K] in
lemma monic_prod_sum_nsmul {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (x : s → ℕ) :
    (∑ i : s, x i • ({i.1.1} : Multiset K[X])).prod.Monic := by
  rw [prod_sum_nsmul]
  exact monic_prod_of_monic _ _ fun i _ => i.1.2.1.pow _

omit [Fintype K] in
lemma natDegree_prod_sum_nsmul {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (x : s → ℕ) :
    (∑ i : s, x i • ({i.1.1} : Multiset K[X])).prod.natDegree = ∑ i : s, x i * i.1.1.natDegree := by
  rw [prod_sum_nsmul, natDegree_prod_of_monic _ _ fun i _ => i.1.2.1.pow _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [i.1.2.1.natDegree_pow]

lemma inv_absVal_sq (P : K[X]) :
    ((absVal P)⁻¹) ^ 2 = ((Fintype.card K : ℝ)⁻¹ ^ 2) ^ P.natDegree := by
  unfold absVal
  rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm]

lemma prod_pow_eq {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (x : s → ℕ) :
    ∏ i : s, (((absVal i.1.1)⁻¹) ^ 2) ^ x i =
      ((Fintype.card K : ℝ)⁻¹ ^ 2) ^ (∑ i : s, x i • ({i.1.1} : Multiset K[X])).prod.natDegree := by
  rw [natDegree_prod_sum_nsmul, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [inv_absVal_sq, ← pow_mul, mul_comm]

lemma sum_monic_eq (D : ℕ) :
    ∑ B ∈ (Finset.range D).biUnion (monicOfDegree K), ((Fintype.card K : ℝ)⁻¹ ^ 2) ^ B.natDegree =
      ∑ n ∈ Finset.range D, ((Fintype.card K : ℝ)⁻¹) ^ n := by
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl fun B hB => by rw [(mem_monicOfDegree.1 hB).2], Finset.sum_const,
      card_monicOfDegree, nsmul_eq_mul]
    have hq : (Fintype.card K : ℝ) ≠ 0 := by linarith [card_gt_one (K := K)]
    push_cast
    rw [← pow_mul, show 2 * n = n + n by ring, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq,
      one_pow, one_mul]
  · intro m _ n _ hmn
    refine Finset.disjoint_left.2 fun B hm hn => hmn ?_
    rw [← (mem_monicOfDegree.1 hm).2, (mem_monicOfDegree.1 hn).2]

lemma geom_le (D : ℕ) : ∑ n ∈ Finset.range D, ((Fintype.card K : ℝ)⁻¹) ^ n ≤ (1 - (Fintype.card K : ℝ)⁻¹)⁻¹ := by
  have h0 : 0 ≤ (Fintype.card K : ℝ)⁻¹ := (inv_pos.2 (by linarith [card_gt_one (K := K)])).le
  have h1 : (Fintype.card K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ card_gt_one
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun n _ => pow_nonneg h0 n

lemma euler_upper (s : Finset {P : K[X] // P.Monic ∧ Irreducible P}) (M : ℕ) :
    ∏ P ∈ s, ∑ e ∈ Finset.range M, (((absVal P.1)⁻¹) ^ 2) ^ e ≤ (1 - (Fintype.card K : ℝ)⁻¹)⁻¹ := by
  rw [← Finset.prod_coe_sort, Finset.prod_univ_sum]
  simp_rw [prod_pow_eq]
  have hinj : Set.InjOn (fun x : s → ℕ => (∑ i : s, x i • ({i.1.1} : Multiset K[X])).prod)
      (Fintype.piFinset fun _ => Finset.range M : Finset (s → ℕ)) := by
    intro x _ y _ hxy
    have h := congrArg UniqueFactorizationMonoid.normalizedFactors hxy
    simp only [normalizedFactors_sum_nsmul] at h
    funext i
    rw [← count_sum_nsmul_singleton x i, ← count_sum_nsmul_singleton y i, h]
  rw [← Finset.sum_image (f := fun B : K[X] => ((Fintype.card K : ℝ)⁻¹ ^ 2) ^ B.natDegree) hinj]
  refine le_trans ?_ ((sum_monic_eq (M * ∑ i : s, i.1.1.natDegree + 1)).le.trans (geom_le _))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ => pow_nonneg (pow_nonneg
    (inv_pos.2 (by linarith [card_gt_one (K := K)])).le _) _
  intro B hB
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hB
  rw [Finset.mem_biUnion]
  refine ⟨_, ?_, mem_monicOfDegree.2 ⟨monic_prod_sum_nsmul x, rfl⟩⟩
  rw [Finset.mem_range, natDegree_prod_sum_nsmul, Nat.lt_succ_iff, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  have := Fintype.mem_piFinset.1 hx i
  rw [Finset.mem_range] at this
  exact this.le

omit [Fintype K] in
lemma count_eq_of_mem {s : Finset {P : K[X] // P.Monic ∧ Irreducible P}} (m : Multiset K[X]) (i₀ : s) :
    Multiset.count i₀.1.1 (∑ i : s, m.count i.1.1 • ({i.1.1} : Multiset K[X])) = m.count i₀.1.1 := by
  rw [Multiset.count_sum', Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg, mul_zero]
    intro h
    exact hi (Subtype.ext (Subtype.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma euler_lower (D : ℕ) : ∃ s : Finset {P : K[X] // P.Monic ∧ Irreducible P},
    ∑ n ∈ Finset.range (D + 1), ((Fintype.card K : ℝ)⁻¹) ^ n ≤
      ∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹ := by
  set U := (Finset.range (D + 1)).biUnion (monicOfDegree K) with hU
  refine ⟨U.subtype fun P => P.Monic ∧ Irreducible P, ?_⟩
  set s := U.subtype fun P => P.Monic ∧ Irreducible P with hs
  have hmemU : ∀ B, B ∈ U ↔ B.Monic ∧ B.natDegree ≤ D := by
    intro B
    rw [hU, Finset.mem_biUnion]
    constructor
    · rintro ⟨n, hn, hB⟩
      obtain ⟨h1, h2⟩ := mem_monicOfDegree.1 hB
      exact ⟨h1, h2 ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨B.natDegree, Finset.mem_range.2 (Nat.lt_succ_iff.2 h2), mem_monicOfDegree.2 ⟨h1, rfl⟩⟩
  have hfac : ∀ B ∈ U, (∑ i : s, (UniqueFactorizationMonoid.normalizedFactors B).count i.1.1 •
      ({i.1.1} : Multiset K[X])) = UniqueFactorizationMonoid.normalizedFactors B := by
    intro B hB
    obtain ⟨hBm, hBd⟩ := (hmemU B).1 hB
    ext Q
    by_cases hQ : ∃ i : s, i.1.1 = Q
    · obtain ⟨i₀, rfl⟩ := hQ
      exact count_eq_of_mem _ i₀
    · rw [Multiset.count_sum']
      have h0 : ∀ i : s, Multiset.count Q ((UniqueFactorizationMonoid.normalizedFactors B).count i.1.1 •
          ({i.1.1} : Multiset K[X])) = 0 := by
        intro i
        rw [Multiset.count_nsmul, Multiset.count_singleton, if_neg, mul_zero]
        intro h
        exact hQ ⟨i, h.symm⟩
      rw [Finset.sum_eq_zero fun i _ => h0 i, eq_comm, Multiset.count_eq_zero]
      intro hmem
      apply hQ
      have hQm := monic_of_mem_normalizedFactors hmem
      have hQi := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hmem
      have hQU : Q ∈ U :=
        (hmemU Q).2 ⟨hQm, (natDegree_le_of_mem_normalizedFactors hBm.ne_zero hmem).trans hBd⟩
      exact ⟨⟨⟨Q, hQm, hQi⟩, Finset.mem_subtype.2 hQU⟩, rfl⟩
  have hprodB : ∀ B ∈ U, (∑ i : s, (UniqueFactorizationMonoid.normalizedFactors B).count i.1.1 •
      ({i.1.1} : Multiset K[X])).prod = B := by
    intro B hB
    rw [hfac B hB]
    exact prod_normalizedFactors_eq ((hmemU B).1 hB).1
  have hinj : Set.InjOn (fun B : K[X] => fun i : s =>
      (UniqueFactorizationMonoid.normalizedFactors B).count i.1.1) (U : Set K[X]) := by
    intro B hB B' hB' h
    rw [← hprodB B hB, ← hprodB B' hB']
    have h' := congrFun h
    simp only at h'
    simp only [h']
  calc ∑ n ∈ Finset.range (D + 1), ((Fintype.card K : ℝ)⁻¹) ^ n
      = ∑ B ∈ U, ((Fintype.card K : ℝ)⁻¹ ^ 2) ^ B.natDegree := (sum_monic_eq (D + 1)).symm
    _ = ∑ x ∈ U.image (fun B : K[X] => fun i : s =>
          (UniqueFactorizationMonoid.normalizedFactors B).count i.1.1),
          ∏ i : s, (((absVal i.1.1)⁻¹) ^ 2) ^ x i := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [prod_pow_eq, hprodB B hB]
    _ ≤ ∑ x ∈ Fintype.piFinset fun _ : s => Finset.range (D + 1),
          ∏ i : s, (((absVal i.1.1)⁻¹) ^ 2) ^ x i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.prod_nonneg fun i _ => pow_nonneg (pow_nonneg (absVal_inv_pos _).le _) _
        intro x hx
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hx
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range, Nat.lt_succ_iff]
        obtain ⟨hBm, hBd⟩ := (hmemU B).1 hB
        exact (Multiset.count_le_card _ _).trans ((card_normalizedFactors_le hBm).trans hBd)
    _ = ∏ i : s, ∑ e ∈ Finset.range (D + 1), (((absVal i.1.1)⁻¹) ^ 2) ^ e :=
        (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i : s, (1 - ((absVal i.1.1)⁻¹) ^ 2)⁻¹ := by
        refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun e _ =>
          pow_nonneg (pow_nonneg (absVal_inv_pos _).le _) _) fun i _ => ?_
        have hy0 : 0 ≤ ((absVal i.1.1)⁻¹) ^ 2 := pow_nonneg (absVal_inv_pos _).le _
        have hy1 : ((absVal i.1.1)⁻¹) ^ 2 < 1 :=
          pow_lt_one₀ (absVal_inv_pos _).le (absVal_inv_lt_one (natDegree_pos_of_mem (P := i.1)))
            two_ne_zero
        rw [← tsum_geometric_of_lt_one hy0 hy1]
        exact (summable_geometric_of_lt_one hy0 hy1).sum_le_tsum _ fun n _ => pow_nonneg hy0 n
    _ = ∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹ :=
        Finset.prod_coe_sort s fun P => (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹

lemma hasProd_euler : HasProd (fun P : {P : K[X] // P.Monic ∧ Irreducible P} =>
    1 - ((absVal P.1)⁻¹) ^ 2) (1 - (Fintype.card K : ℝ)⁻¹) := by
  have hy0 : ∀ P : {P : K[X] // P.Monic ∧ Irreducible P}, 0 ≤ ((absVal P.1)⁻¹) ^ 2 :=
    fun P => pow_nonneg (absVal_inv_pos _).le _
  have hy1 : ∀ P : {P : K[X] // P.Monic ∧ Irreducible P}, ((absVal P.1)⁻¹) ^ 2 < 1 := fun P =>
    pow_lt_one₀ (absVal_inv_pos _).le (absVal_inv_lt_one (natDegree_pos_of_mem (P := P))) two_ne_zero
  have hq0 : 0 < (Fintype.card K : ℝ)⁻¹ := inv_pos.2 (by linarith [card_gt_one (K := K)])
  have hq1 : (Fintype.card K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ card_gt_one
  have hprod_le : ∀ s : Finset {P : K[X] // P.Monic ∧ Irreducible P},
      ∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹ ≤ (1 - (Fintype.card K : ℝ)⁻¹)⁻¹ := by
    intro s
    have ht : Filter.Tendsto (fun M => ∏ P ∈ s, ∑ e ∈ Finset.range M, (((absVal P.1)⁻¹) ^ 2) ^ e)
        Filter.atTop (nhds (∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹)) :=
      tendsto_finsetProd s fun P _ => (hasSum_geometric_of_lt_one (hy0 P) (hy1 P)).tendsto_sum_nat
    exact le_of_tendsto' ht fun M => euler_upper s M
  have hpos : ∀ s : Finset {P : K[X] // P.Monic ∧ Irreducible P},
      0 < ∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹ :=
    fun s => Finset.prod_pos fun P _ => inv_pos.2 (by linarith [hy1 P])
  have hsum : ∀ s : Finset {P : K[X] // P.Monic ∧ Irreducible P},
      ∑ P ∈ s, -Real.log (1 - ((absVal P.1)⁻¹) ^ 2) =
        Real.log (∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹) := by
    intro s
    rw [Real.log_prod fun P _ => (inv_pos.2 (by linarith [hy1 P])).ne']
    exact Finset.sum_congr rfl fun P _ => (Real.log_inv _).symm
  have hL : IsLUB (Set.range fun s : Finset {P : K[X] // P.Monic ∧ Irreducible P} =>
      ∑ P ∈ s, -Real.log (1 - ((absVal P.1)⁻¹) ^ 2)) (Real.log (1 - (Fintype.card K : ℝ)⁻¹)⁻¹) := by
    constructor
    · rintro _ ⟨s, rfl⟩
      dsimp only
      rw [hsum]
      exact Real.log_le_log (hpos s) (hprod_le s)
    · intro c hc
      have hgeom := (hasSum_geometric_of_lt_one hq0.le hq1).tendsto_sum_nat.comp
        (Filter.tendsto_add_atTop_nat 1)
      have ht := hgeom.log (inv_pos.2 (by linarith)).ne'
      refine le_of_tendsto' ht fun D => ?_
      obtain ⟨s, hs⟩ := euler_lower (K := K) D
      have hpos' : 0 < ∑ n ∈ Finset.range (D + 1), ((Fintype.card K : ℝ)⁻¹) ^ n :=
        Finset.sum_pos (fun n _ => pow_pos hq0 n) ⟨0, by simp⟩
      calc Real.log (∑ n ∈ Finset.range (D + 1), ((Fintype.card K : ℝ)⁻¹) ^ n)
          ≤ Real.log (∏ P ∈ s, (1 - ((absVal P.1)⁻¹) ^ 2)⁻¹) := Real.log_le_log hpos' hs
        _ = ∑ P ∈ s, -Real.log (1 - ((absVal P.1)⁻¹) ^ 2) := (hsum s).symm
        _ ≤ c := hc ⟨s, rfl⟩
  have hS := hasSum_of_isLUB_of_nonneg _ (fun P => neg_nonneg.2
    (Real.log_nonpos (by linarith [hy1 P]) (by linarith [hy0 P]))) hL
  have hS' : HasSum (fun P : {P : K[X] // P.Monic ∧ Irreducible P} =>
      Real.log (1 - ((absVal P.1)⁻¹) ^ 2)) (Real.log (1 - (Fintype.card K : ℝ)⁻¹)) := by
    have := hS.neg
    simpa [Real.log_inv] using this
  have := Real.hasProd_of_hasSum_log (fun P => by linarith [hy1 P]) hS'
  rwa [Real.exp_log (by linarith)] at this

lemma aConst_two : aConst K 2 = 1 - (Fintype.card K : ℝ)⁻¹ := by
  unfold aConst
  have h : ∀ P : {P : K[X] // P.Monic ∧ Irreducible P},
      (1 - (absVal P.1)⁻¹) ^ (2 ^ 2) * localSum 2 (absVal P.1)⁻¹ = 1 - ((absVal P.1)⁻¹) ^ 2 := by
    intro P
    have hlt := absVal_inv_lt_one (natDegree_pos_of_mem (P := P))
    rw [localSum_two (absVal_inv_pos _).le hlt]
    generalize (absVal P.1)⁻¹ = x at hlt ⊢
    have hne : 1 - x ≠ 0 := by linarith
    rw [show (2 : ℕ) ^ 2 = 4 from rfl]
    field_simp
    ring
  simp_rw [h]
  exact hasProd_euler.tprod_eq

lemma mainTerm_two (R : K[X]) :
    mainTerm 2 R = ((1 - (Fintype.card K : ℝ)⁻¹) / 12) *
      (∏ P ∈ primeDivisors R, (1 - (absVal P)⁻¹) ^ 3 / (1 + (absVal P)⁻¹)) *
        (R.natDegree : ℝ) ^ 4 := by
  unfold mainTerm
  rw [fConst_two, aConst_two]
  have h : ∀ P ∈ primeDivisors R,
      (localSum 2 (absVal P)⁻¹)⁻¹ = (1 - (absVal P)⁻¹) ^ 3 / (1 + (absVal P)⁻¹) := by
    intro P hP
    have hd := Irreducible.natDegree_pos (irreducible_of_mem_primeDivisors hP)
    rw [localSum_two (absVal_inv_pos _).le (absVal_inv_lt_one hd), inv_div]
  rw [Finset.prod_congr rfl h, show (2 : ℕ) ^ 2 = 4 from rfl]
  ring

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2107_02037.main := by
  intro h1 h2 h3 K _ _ k ε hε
  match k with
  | 0 =>
    refine ⟨0, fun R _ _ hR => ?_⟩
    rw [moment_zero R hR, mainTerm_zero, sub_self, abs_zero, mul_one]
    exact hε.le
  | 1 =>
    obtain ⟨N, hN⟩ := h1 K ε hε
    refine ⟨N, fun R hR hd hp => ?_⟩
    rw [mainTerm_one]
    exact hN R hR hd hp
  | 2 =>
    obtain ⟨N, hN⟩ := h2 K ε hε
    refine ⟨N, fun R hR hd hp => ?_⟩
    rw [mainTerm_two]
    exact hN R hR hd hp
  | k + 3 => exact h3 K (k + 3) (by omega) ε hε

end OMA.R_arxiv_2107_02037_R1
