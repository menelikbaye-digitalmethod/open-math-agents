import OMAStatements.S_mo_301500
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Proof of `mo-301500`: given a prime ideal `p ◁ ℚ[x₁, ..., xₙ]` with `p ∩ V = {0}`, let `K`
be the fraction field of `ℚ[x₁, ..., xₙ] / p`, choose a maximal algebraically independent subset
of the images `x₁, ..., xₙ` in `K` (generating a rational function subfield `F ≤ K`), and write
the finite-dimensional field `L₀ = F(x₁, ..., xₙ)` in an `F`-basis with a common polynomial
denominator `s`. The determinant `Q(c)` of multiplication by `s · ∑ cᵢ xᵢ` on `L₀` is a nonzero
polynomial of uniformly bounded degree for every `c ≠ 0`. Using a Kronecker substitution into
`ℚ[U] / (U^(N^d) - 2)` (irreducible by Eisenstein at `2`), we specialize `s` and every `Q(c)`
(`c ≠ 0`) to nonzero elements of a finite field extension `E/ℚ`. Transporting the multiplication
table of `L₀` to `E^m` yields a finite-dimensional `ℚ`-algebra `C` whose maximal ideal quotient
pulls back to a maximal ideal `m ⊇ p` of `ℚ[x₁, ..., xₙ]` with `m ∩ V = {0}`. -/

namespace MO301500Proof

open OMA.S_mo_301500

/-! ### Part 1: Irreducibility of `X^M - 2` over `ℚ` for `M ≥ 1` -/

private lemma X_pow_sub_two_degree_int {M : ℕ} (hM : 1 ≤ M) :
    ((Polynomial.X : Polynomial ℤ) ^ M - Polynomial.C 2).degree = (M : WithBot ℕ) := by
  have h1 : ((Polynomial.X : Polynomial ℤ) ^ M).degree = (M : WithBot ℕ) := by simp
  have h2 : (Polynomial.C (2 : ℤ)).degree = 0 := Polynomial.degree_C (by norm_num)
  rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact h1
  · rw [Polynomial.degree_neg, h1, h2]
    exact_mod_cast hM

private lemma X_pow_sub_two_monic_int {M : ℕ} (hM : 1 ≤ M) :
    ((Polynomial.X : Polynomial ℤ) ^ M - Polynomial.C 2).Monic := by
  have hnatDeg : ((Polynomial.X : Polynomial ℤ) ^ M - Polynomial.C 2).natDegree = M :=
    Polynomial.natDegree_eq_of_degree_eq_some (X_pow_sub_two_degree_int hM)
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnatDeg, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hM0 : M ≠ 0 := by omega
  simp [hM0]

private lemma prime_two_int : Prime (2 : ℤ) := by
  refine ⟨by norm_num, fun h => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := h
    have h1 : (u.val : ℤ) * (u.inv : ℤ) = 1 := u.val_inv
    rw [hu] at h1
    omega
  · by_contra hnot
    rw [not_or] at hnot
    have ha : a % 2 = 1 := by
      have : ¬ (2 ∣ a) := hnot.1
      omega
    have hb : b % 2 = 1 := by
      have : ¬ (2 ∣ b) := hnot.2
      omega
    obtain ⟨k, hk⟩ := hab
    have hmod : (a * b) % 2 = 1 := by rw [Int.mul_emod, ha, hb]; norm_num
    omega

private lemma X_pow_sub_two_irreducible_int {M : ℕ} (hM : 1 ≤ M) :
    Irreducible ((Polynomial.X : Polynomial ℤ) ^ M - Polynomial.C 2) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact prime_two_int
  have hdeg := X_pow_sub_two_degree_int hM
  have hmonic := X_pow_sub_two_monic_int hM
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [hmonic.leadingCoeff]
    intro h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨k, hk⟩ := h1
    omega
  · intro k hk
    rw [hdeg] at hk
    have hkM : k < M := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs with h1 h2
    · omega
    · omega
    · exact ⟨-1, by ring⟩
    · exact ⟨0, by ring⟩
  · rw [hdeg]
    exact_mod_cast hM
  · intro hmem
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hmem
    have hM0 : 0 ≠ M := by omega
    simp [hM0] at hmem
    rw [pow_two, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    omega
  · exact hmonic.isPrimitive

private lemma X_pow_sub_two_irreducible_rat {M : ℕ} (hM : 1 ≤ M) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ M - Polynomial.C 2) := by
  have hint := X_pow_sub_two_irreducible_int hM
  have hmonic := X_pow_sub_two_monic_int hM
  have hmap : Polynomial.map (Int.castRingHom ℚ)
      ((Polynomial.X : Polynomial ℤ) ^ M - Polynomial.C 2) =
      (Polynomial.X : Polynomial ℚ) ^ M - Polynomial.C 2 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mp hint

private lemma X_pow_sub_two_natDegree_rat {M : ℕ} (hM : 1 ≤ M) :
    ((Polynomial.X : Polynomial ℚ) ^ M - Polynomial.C 2).natDegree = M := by
  have h1 : ((Polynomial.X : Polynomial ℚ) ^ M).degree = (M : WithBot ℕ) := by simp
  have h2 : (Polynomial.C (2 : ℚ)).degree = 0 := Polynomial.degree_C (by norm_num)
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact h1
  · rw [Polynomial.degree_neg, h1, h2]
    exact_mod_cast hM

/-! ### Part 2: Base-`N` Kronecker encoding -/

private lemma baseN_lt {d N : ℕ} (f : Fin d → ℕ) (hf : ∀ i, f i < N) :
    ∑ i : Fin d, f i * N ^ i.val < N ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hhead : ∑ i : Fin d, f i.castSucc * N ^ i.val < N ^ d :=
      ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hlast : f (Fin.last d) + 1 ≤ N := hf (Fin.last d)
    have hmul : (f (Fin.last d) + 1) * N ^ d ≤ N * N ^ d := Nat.mul_le_mul_right _ hlast
    rw [pow_succ']
    calc ∑ i : Fin d, f i.castSucc * N ^ i.val + f (Fin.last d) * N ^ d
        < N ^ d + f (Fin.last d) * N ^ d := Nat.add_lt_add_right hhead _
      _ = (f (Fin.last d) + 1) * N ^ d := by ring
      _ ≤ N * N ^ d := hmul

private lemma baseN_inj {d N : ℕ} (f g : Fin d → ℕ)
    (hf : ∀ i, f i < N) (hg : ∀ i, g i < N)
    (heq : ∑ i : Fin d, f i * N ^ i.val = ∑ i : Fin d, g i * N ^ i.val) :
    f = g := by
  induction d with
  | zero => exact Subsingleton.elim f g
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    have hfhead := baseN_lt (fun i : Fin d => f i.castSucc) (fun i => hf i.castSucc)
    have hghead := baseN_lt (fun i : Fin d => g i.castSucc) (fun i => hg i.castSucc)
    have hNpos : 0 < N ^ d := by
      rcases d with _ | d'
      · exact Nat.zero_lt_one
      · exact pow_pos (Nat.pos_of_ne_zero (by intro h0; subst h0; exact Nat.not_lt_zero _ (hf 0))) _
    have hdiv := congrArg (· / N ^ d) heq
    have hmod := congrArg (· % N ^ d) heq
    simp only [Fin.val_castSucc, Fin.val_last] at hdiv hmod
    rw [Nat.add_mul_div_right _ _ hNpos, Nat.add_mul_div_right _ _ hNpos,
      Nat.div_eq_of_lt hfhead, Nat.div_eq_of_lt hghead, zero_add, zero_add] at hdiv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hfhead, Nat.mod_eq_of_lt hghead] at hmod
    have hinit : (fun i : Fin d => f i.castSucc) = (fun i : Fin d => g i.castSucc) :=
      ih _ _ (fun i => hf i.castSucc) (fun i => hg i.castSucc) hmod
    funext i
    refine Fin.lastCases hdiv (fun j => congrFun hinit j) i

private lemma kronecker_ne_zero_and_natDegree_lt {d N : ℕ}
    (P : MvPolynomial (Fin d) ℚ) (hP : P ≠ 0) (hdeg : ∀ i : Fin d, P.degreeOf i < N) :
    let ψ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval (fun i : Fin d => (Polynomial.X : Polynomial ℚ) ^ (N ^ i.val))
    ψ P ≠ 0 ∧ (ψ P).natDegree < N ^ d := by
  intro ψ
  have hψ_eval : ∀ q : MvPolynomial (Fin d) ℚ,
      ψ q = ∑ m ∈ q.support,
        Polynomial.C (q.coeff m) * (Polynomial.X : Polynomial ℚ) ^ (∑ i : Fin d, m i * N ^ i.val) := by
    intro q
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => by simp), map_prod]
    simp only [map_pow, MvPolynomial.aeval_X, ψ, ← pow_mul, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm]
  have hcoeff : ∀ k : ℕ, (ψ P).coeff k =
      ∑ m ∈ P.support, if ∑ i : Fin d, m i * N ^ i.val = k then P.coeff m else 0 := by
    intro k
    rw [hψ_eval P, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : ∑ i : Fin d, m i * N ^ i.val = k
    · simp [h]
    · simp [h, Ne.symm h]
  have hsupp_lt : ∀ m ∈ P.support, ∀ i : Fin d, m i < N := by
    intro m hm i
    have hle : m i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin d →₀ ℕ => s i) hm
    exact lt_of_le_of_lt hle (hdeg i)
  have hne : ψ P ≠ 0 := by
    have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
    obtain ⟨m₀, hm₀⟩ := hsupp_ne
    intro h0
    have hk := hcoeff (∑ i : Fin d, m₀ i * N ^ i.val)
    rw [h0, Polynomial.coeff_zero] at hk
    have hsum : (∑ m ∈ P.support,
        if ∑ i : Fin d, m i * N ^ i.val = ∑ i : Fin d, m₀ i * N ^ i.val then P.coeff m else 0) =
        P.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m hm hne'
        rw [if_neg]
        intro heq
        apply hne'
        ext i
        exact congrFun (baseN_inj (fun j => m j) (fun j => m₀ j) (hsupp_lt m hm) (hsupp_lt m₀ hm₀) heq) i
      · intro hnot; exact absurd hm₀ hnot
    rw [hsum] at hk
    exact (MvPolynomial.mem_support_iff.mp hm₀) hk.symm
  refine ⟨hne, ?_⟩
  rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [hcoeff k]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [if_neg]
  have hlt := baseN_lt (fun i => m i) (hsupp_lt m hm)
  omega

/-! ### Part 3: Degree bound for matrix determinants over `MvPolynomial` -/

private lemma degreeOf_add_le {σ R : Type*} [CommSemiring R] (i : σ) (a b : MvPolynomial σ R) :
    (a + b).degreeOf i ≤ max (a.degreeOf i) (b.degreeOf i) := by
  classical
  simp only [MvPolynomial.degreeOf_eq_sup]
  rw [Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s i) h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s i) h) (le_max_right _ _)

private lemma degreeOf_sum_le {σ R ι : Type*} [CommSemiring R] (i : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) (D : ℕ) (h : ∀ j ∈ s, (f j).degreeOf i ≤ D) :
    (∑ j ∈ s, f j).degreeOf i ≤ D := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.degreeOf_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (degreeOf_add_le i _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a t)
    · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma degreeOf_prod_le {σ R ι : Type*} [CommSemiring R] (i : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) (D : ℕ) (h : ∀ j ∈ s, (f j).degreeOf i ≤ D) :
    (∏ j ∈ s, f j).degreeOf i ≤ s.card * D := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) (Nat.add_le_add ?_ ?_)
    · exact h a (Finset.mem_insert_self a t)
    · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma degreeOf_smul_le {σ : Type*} (i : σ) (c : ℚ) (a : MvPolynomial σ ℚ) :
    (c • a).degreeOf i ≤ a.degreeOf i := by
  rw [MvPolynomial.smul_eq_C_mul]
  refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
  simp [MvPolynomial.degreeOf_C]

private lemma degreeOf_zsmul_le {σ : Type*} (i : σ) (z : ℤ) (a : MvPolynomial σ ℚ) :
    (z • a).degreeOf i ≤ a.degreeOf i := by
  have hz : z • a = (z : ℚ) • a := by rw [← Int.cast_smul_eq_zsmul ℚ z a]
  rw [hz]
  exact degreeOf_smul_le i (z : ℚ) a

private lemma degreeOf_det_le {σ : Type*} {m : ℕ} (i : σ)
    (A : Matrix (Fin m) (Fin m) (MvPolynomial σ ℚ)) (D : ℕ)
    (h : ∀ r c, (A r c).degreeOf i ≤ D) :
    A.det.degreeOf i ≤ m * D := by
  rw [Matrix.det_apply]
  refine degreeOf_sum_le i Finset.univ _ (m * D) fun τ _ => ?_
  refine le_trans (degreeOf_zsmul_le i (Equiv.Perm.sign τ : ℤ) _) ?_
  simpa [Finset.card_fin] using
    degreeOf_prod_le i (Finset.univ : Finset (Fin m)) (fun r => A (τ r) r) D (fun r _ => h (τ r) r)

/-! ### Part 4: Finite-dimensional `ℚ`-subalgebra of a field is a field -/

private lemma isField_of_finiteDimensional_subalgebra {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (S : Subalgebra ℚ L) : IsField S := by
  have : FiniteDimensional ℚ S := Submodule.finiteDimensional_of_le (le_top : S.toSubmodule ≤ ⊤)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  let f : S →ₗ[ℚ] S := LinearMap.mulLeft ℚ a
  have hinj : Function.Injective f := by
    intro x y hxy
    have hsub : a * (x - y) = 0 := by
      change a * x = a * y at hxy
      rw [mul_sub, hxy, sub_self]
    have hsub' : (a : L) * ((x - y : S) : L) = 0 := by
      exact_mod_cast congrArg Subtype.val hsub
    have ha' : (a : L) ≠ 0 := fun h0 => ha (Subtype.ext h0)
    have hxy0 : ((x - y : S) : L) = 0 := (mul_eq_zero.mp hsub').resolve_left ha'
    exact sub_eq_zero.mp (Subtype.ext hxy0)
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨b, hb⟩ := hsurj 1
  exact ⟨b, hb⟩

/-! ### Part 5: Linear span characterization -/

private lemma mem_linearSpan_iff {n : ℕ} (f : MvPolynomial (Fin n) ℚ) :
    f ∈ linearSpan n ↔ ∃ c : Fin n → ℚ, f = ∑ i : Fin n, c i • MvPolynomial.X i := by
  constructor
  · intro hf
    rw [linearSpan, Finsupp.mem_span_range_iff_exists_finsupp] at hf
    obtain ⟨c, hc⟩ := hf
    refine ⟨c, ?_⟩
    rw [← hc, Finsupp.sum_fintype]
    intro i; simp
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩

/-! ### Part 6: Structure-constant ring on `Fin m → E` -/

private structure FinAlg (m : ℕ) (E : Type*) where
  val : Fin m → E

private lemma FinAlg.ext {m : ℕ} {E : Type*} {a b : FinAlg m E} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private lemma FinAlg.val_injective {m : ℕ} {E : Type*} :
    Function.Injective (FinAlg.val : FinAlg m E → Fin m → E) := fun _ _ h => FinAlg.ext h

private def FinAlg.scMul {m : ℕ} {E : Type*} [Field E]
    (w : Fin m → Fin m → Fin m → E) (a b : FinAlg m E) : FinAlg m E :=
  ⟨fun k => ∑ r : Fin m, ∑ l : Fin m, a.val r * b.val l * w r l k⟩

private def buildFinAlgCommRing {m : ℕ} {E : Type*} [Field E]
    (u : Fin m → E) (w : Fin m → Fin m → Fin m → E)
    (hw_comm : ∀ r l k, w r l k = w l r k)
    (hw_one : ∀ l k, ∑ r : Fin m, u r * w r l k = if l = k then 1 else 0)
    (hw_assoc : ∀ r l t k, ∑ q : Fin m, w r l q * w q t k = ∑ q : Fin m, w r q k * w l t q) :
    CommRing (FinAlg m E) :=
  letI : Zero (FinAlg m E) := ⟨⟨0⟩⟩
  letI : Add (FinAlg m E) := ⟨fun a b => ⟨a.val + b.val⟩⟩
  letI : Neg (FinAlg m E) := ⟨fun a => ⟨-a.val⟩⟩
  letI : Sub (FinAlg m E) := ⟨fun a b => ⟨a.val - b.val⟩⟩
  letI : SMul ℕ (FinAlg m E) := ⟨fun k a => ⟨k • a.val⟩⟩
  letI : SMul ℤ (FinAlg m E) := ⟨fun k a => ⟨k • a.val⟩⟩
  letI instAG : AddCommGroup (FinAlg m E) :=
    Function.Injective.addCommGroup FinAlg.val FinAlg.val_injective rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  { instAG with
    one := ⟨u⟩
    mul := FinAlg.scMul w
    left_distrib := fun a b c => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, a.val r * (b.val l + c.val l) * w r l k) =
        (∑ r : Fin m, ∑ l : Fin m, a.val r * b.val l * w r l k) +
        (∑ r : Fin m, ∑ l : Fin m, a.val r * c.val l * w r l k)
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    right_distrib := fun a b c => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, (a.val r + b.val r) * c.val l * w r l k) =
        (∑ r : Fin m, ∑ l : Fin m, a.val r * c.val l * w r l k) +
        (∑ r : Fin m, ∑ l : Fin m, b.val r * c.val l * w r l k)
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    zero_mul := fun a => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, (0 : E) * a.val l * w r l k) = 0
      simp
    mul_zero := fun a => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, a.val r * (0 : E) * w r l k) = 0
      simp
    mul_comm := fun a b => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, a.val r * b.val l * w r l k) =
        ∑ r : Fin m, ∑ l : Fin m, b.val r * a.val l * w r l k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hw_comm r l k]; ring
    one_mul := fun a => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, u r * a.val l * w r l k) = a.val k
      rw [Finset.sum_comm]
      have h1 : ∀ l : Fin m,
          ∑ r : Fin m, u r * a.val l * w r l k = a.val l * ∑ r : Fin m, u r * w r l k := by
        intro l; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; ring
      simp_rw [h1, hw_one]
      simp
    mul_one := fun a => by
      apply FinAlg.ext; funext k
      change (∑ r : Fin m, ∑ l : Fin m, a.val r * u l * w r l k) = a.val k
      have h1 : ∀ r : Fin m,
          ∑ l : Fin m, a.val r * u l * w r l k = a.val r * ∑ l : Fin m, u l * w l r k := by
        intro r; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; rw [hw_comm r l k]; ring
      simp_rw [h1, hw_one]
      simp
    mul_assoc := fun a b c => by
      apply FinAlg.ext; funext k
      change (∑ q : Fin m, ∑ t : Fin m,
          (∑ r : Fin m, ∑ l : Fin m, a.val r * b.val l * w r l q) * c.val t * w q t k) =
        ∑ r : Fin m, ∑ q : Fin m,
          a.val r * (∑ l : Fin m, ∑ t : Fin m, b.val l * c.val t * w l t q) * w r q k
      have hlhs : (∑ q : Fin m, ∑ t : Fin m,
          (∑ r : Fin m, ∑ l : Fin m, a.val r * b.val l * w r l q) * c.val t * w q t k) =
          ∑ r : Fin m, ∑ l : Fin m, ∑ t : Fin m,
            a.val r * b.val l * c.val t * ∑ q : Fin m, w r l q * w q t k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      have hrhs : (∑ r : Fin m, ∑ q : Fin m,
          a.val r * (∑ l : Fin m, ∑ t : Fin m, b.val l * c.val t * w l t q) * w r q k) =
          ∑ r : Fin m, ∑ l : Fin m, ∑ t : Fin m,
            a.val r * b.val l * c.val t * ∑ q : Fin m, w r q k * w l t q := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => ?_
        ring
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun t _ => by rw [hw_assoc r l t k] }

/-! ### Part 7: Transcendence basis and subfield `F` -/

private lemma exists_ratFunc_subfield {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (x : Fin n → K) :
    ∃ (d : ℕ) (ι : MvPolynomial (Fin d) ℚ →ₐ[ℚ] K) (F : Subfield K),
      Function.Injective ι ∧
      (∀ z : K, z ∈ F ↔ ∃ a b : MvPolynomial (Fin d) ℚ, b ≠ 0 ∧ z = ι a / ι b) ∧
      (∀ j : Fin n, IsIntegral F (x j)) := by
  classical
  let isAlgInd (S : Finset (Fin n)) : Prop :=
    Function.Injective (MvPolynomial.aeval (fun i : S => x i.1) : MvPolynomial S ℚ →ₐ[ℚ] K)
  have hempty : isAlgInd ∅ := by
    intro a b hab
    have h0 : ∀ q : MvPolynomial (∅ : Finset (Fin n)) ℚ,
        q = MvPolynomial.C (MvPolynomial.coeff 0 q) := by
      intro q
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      simp [MvPolynomial.coeff_C]
    rw [h0 a, h0 b] at hab ⊢
    simp only [MvPolynomial.aeval_C] at hab
    rw [(algebraMap ℚ K).injective hab]
  let good : Finset (Finset (Fin n)) := Finset.univ.filter isAlgInd
  have hgood_ne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image good Finset.card hgood_ne
  have hI_ind : isAlgInd I := (Finset.mem_filter.mp hI_mem).2
  let d := I.card
  let e : I ≃ Fin d := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let B := MvPolynomial (Fin d) ℚ
  let ι : B →ₐ[ℚ] K := MvPolynomial.aeval (fun k : Fin d => x (e.symm k).1)
  have hι : Function.Injective ι := by
    have hcomp : ι.comp (MvPolynomial.rename e : MvPolynomial I ℚ →ₐ[ℚ] B) =
        MvPolynomial.aeval (fun i : I => x i.1) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        Equiv.symm_apply_apply]
    have hren : ∀ q : B, (MvPolynomial.rename e) ((MvPolynomial.rename e.symm) q) = q := by
      intro q
      rw [MvPolynomial.rename_rename]
      have hid : e ∘ e.symm = id := funext e.apply_symm_apply
      rw [hid, MvPolynomial.rename_id]
      rfl
    intro a b hab
    have heq : (MvPolynomial.rename e.symm) a = (MvPolynomial.rename e.symm) b := by
      apply hI_ind
      rw [← hcomp]
      simp only [AlgHom.comp_apply, hren]
      exact hab
    have h2 := congrArg (MvPolynomial.rename e) heq
    simpa [hren] using h2
  let F : Subfield K := {
    carrier := {z : K | ∃ a b : B, b ≠ 0 ∧ z = ι a / ι b}
    zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
    one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
      refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
      have h1 : ι b₁ ≠ 0 := fun h => hb₁ (hι (by rw [h, map_zero]))
      have h2 : ι b₂ ≠ 0 := fun h => hb₂ (hι (by rw [h, map_zero]))
      simp only [map_add, map_mul]
      field_simp [h1, h2]
    neg_mem' := by
      rintro _ ⟨a, b, hb, rfl⟩
      exact ⟨-a, b, hb, by simp [neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
      exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by simp [div_mul_div_comm]⟩
    inv_mem' := by
      rintro _ ⟨a, b, hb, rfl⟩
      by_cases ha : a = 0
      · subst ha; exact ⟨0, 1, one_ne_zero, by simp⟩
      · exact ⟨b, a, ha, by simp [inv_div]⟩
  }
  let ιF : B →+* F := {
    toFun := fun a => ⟨ι a, ⟨a, 1, one_ne_zero, by simp⟩⟩
    map_one' := Subtype.ext (map_one ι)
    map_mul' := fun a b => Subtype.ext (map_mul ι a b)
    map_zero' := Subtype.ext (map_zero ι)
    map_add' := fun a b => Subtype.ext (map_add ι a b)
  }
  have hιF_inj : Function.Injective ιF := fun a b hab => hι (congrArg Subtype.val hab)
  refine ⟨d, ι, F, hι, fun _ => Iff.rfl, ?_⟩
  intro j
  by_cases hj : j ∈ I
  · have hmem : x j ∈ F := ⟨MvPolynomial.X (e ⟨j, hj⟩), 1, one_ne_zero, by
      rw [map_one, div_one]
      dsimp only [ι]
      rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply]⟩
    have heq : x j = algebraMap F K ⟨x j, hmem⟩ := rfl
    rw [heq]
    exact isIntegral_algebraMap
  · let I' : Finset (Fin n) := insert j I
    have hcard : I.card < I'.card := by rw [Finset.card_insert_of_notMem hj]; omega
    have hnot : ¬ isAlgInd I' := by
      intro hind
      have hle := hI_max I' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
      omega
    have hex : ∃ P : MvPolynomial I' ℚ, P ≠ 0 ∧
        MvPolynomial.aeval (fun i : I' => x i.1) P = 0 := by
      by_contra hall
      push Not at hall
      apply hnot
      intro a b hab
      by_contra hne
      exact hall (a - b) (sub_ne_zero.mpr hne) (by rw [map_sub, hab, sub_self])
    obtain ⟨P, hP_ne, hP_zero⟩ := hex
    let equivOpt : I' ≃ Option (Fin d) := {
      toFun := fun i =>
        if h : i.1 = j then none
        else some (e ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)
      invFun := fun o => match o with
        | none => ⟨j, Finset.mem_insert_self j I⟩
        | some k => ⟨(e.symm k).1, Finset.mem_insert_of_mem (e.symm k).2⟩
      left_inv := by
        intro ⟨v, hv⟩
        by_cases hvj : v = j <;> simp [hvj]
      right_inv := by
        intro o
        cases o with
        | none => simp
        | some k =>
          have hne : (e.symm k).1 ≠ j := fun h => hj (h ▸ (e.symm k).2)
          simp [hne]
    }
    let qB : Polynomial B := MvPolynomial.optionEquivLeft ℚ (Fin d) (MvPolynomial.rename equivOpt P)
    have hqB_ne : qB ≠ 0 := by
      intro h0
      apply hP_ne
      have h1 : MvPolynomial.rename equivOpt P = 0 := by
        apply (MvPolynomial.optionEquivLeft ℚ (Fin d)).injective
        rw [map_zero]
        exact h0
      have h2 := congrArg (MvPolynomial.rename equivOpt.symm) h1
      rw [MvPolynomial.rename_rename, map_zero] at h2
      have hid : equivOpt.symm ∘ equivOpt = id := funext equivOpt.left_inv
      simpa [hid, MvPolynomial.rename_id] using h2
    let qF : Polynomial F := qB.map ιF
    have hqF_ne : qF ≠ 0 := by
      intro h0
      apply hqB_ne
      ext k
      have hk := congrArg (fun g : Polynomial F => g.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      have hbk : qB.coeff k = 0 := hιF_inj (by rw [hk, map_zero])
      simp [hbk]
    have hqF_eval : Polynomial.aeval (x j) qF = 0 := by
      have hcomp : ∀ r : MvPolynomial (Option (Fin d)) ℚ,
          Polynomial.aeval (x j) ((MvPolynomial.optionEquivLeft ℚ (Fin d) r).map ιF) =
          MvPolynomial.aeval (fun o : Option (Fin d) => match o with
            | none => x j
            | some k => x (e.symm k).1) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_C]
          change ι (MvPolynomial.C a) = algebraMap ℚ K a
          rw [MvPolynomial.aeval_C]
        | add f g hf hg =>
          simp only [map_add, Polynomial.map_add, hf, hg]
        | mul_X f o hf =>
          simp only [map_mul, Polynomial.map_mul, hf]
          congr 1
          cases o with
          | none => simp [MvPolynomial.optionEquivLeft_X_none]
          | some k =>
            rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C,
              MvPolynomial.aeval_X]
            change ι (MvPolynomial.X k) = x (e.symm k).1
            rw [MvPolynomial.aeval_X]
      change Polynomial.aeval (x j) ((MvPolynomial.optionEquivLeft ℚ (Fin d)
        (MvPolynomial.rename equivOpt P)).map ιF) = 0
      rw [hcomp, MvPolynomial.aeval_rename]
      have heq_fn : ((fun o : Option (Fin d) => match o with
            | none => x j
            | some k => x (e.symm k).1) ∘ equivOpt) = (fun i : I' => x i.1) := by
        funext ⟨v, hv⟩
        simp only [Function.comp_apply, equivOpt, Equiv.coe_fn_mk]
        split_ifs with h
        · rw [h]
        · simp
      rw [heq_fn]
      exact hP_zero
    exact isAlgebraic_iff_isIntegral.mp ⟨qF, hqF_ne, hqF_eval⟩

/-! ### Part 8: Building the finite-dimensional quotient `E` and `φ : B →ₐ[ℚ] E` -/

private lemma exists_good_eval_field {n d m : ℕ}
    (s : MvPolynomial (Fin d) ℚ) (hs_ne : s ≠ 0)
    (M : Fin n → Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) ℚ))
    (hQ_ne : ∀ c : Fin n → ℚ, c ≠ 0 →
      (Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r).det ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E)
      (φ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] E),
      φ s ≠ 0 ∧
      ∀ c : Fin n → ℚ, c ≠ 0 →
        φ (Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r).det ≠ 0 := by
  classical
  let D_M : ℕ := (Finset.univ : Finset (Fin n × Fin m × Fin m × Fin d)).sup fun idx =>
    (M idx.1 idx.2.1 idx.2.2.1).degreeOf idx.2.2.2
  let D_s : ℕ := (Finset.univ : Finset (Fin d)).sup fun r => s.degreeOf r
  let D₀ : ℕ := max D_M D_s
  let N : ℕ := m * D₀ + D₀ + 1
  have hN_pos : 1 ≤ N := by omega
  have hNd_pos : 1 ≤ N ^ d := Nat.one_le_pow d N hN_pos
  have hs_deg : ∀ r : Fin d, s.degreeOf r < N := by
    intro r
    have hle : s.degreeOf r ≤ D_s :=
      Finset.le_sup (f := fun r : Fin d => s.degreeOf r) (Finset.mem_univ r)
    omega
  have hQ_deg : ∀ (c : Fin n → ℚ) (r : Fin d),
      (Matrix.of fun l k => ∑ i : Fin n, MvPolynomial.C (c i) * M i l k).det.degreeOf r < N := by
    intro c r
    have hle : (Matrix.of fun l k => ∑ i : Fin n, MvPolynomial.C (c i) * M i l k).det.degreeOf r ≤
        m * D₀ := by
      refine degreeOf_det_le r _ D₀ fun l k => ?_
      refine degreeOf_sum_le r (Finset.univ : Finset (Fin n)) _ D₀ fun i _ => ?_
      rw [← MvPolynomial.smul_eq_C_mul]
      refine le_trans (degreeOf_smul_le r (c i) (M i l k)) ?_
      have h1 : (M i l k).degreeOf r ≤ D_M :=
        Finset.le_sup (f := fun idx : Fin n × Fin m × Fin m × Fin d =>
          (M idx.1 idx.2.1 idx.2.2.1).degreeOf idx.2.2.2) (Finset.mem_univ (i, l, k, r))
      exact le_trans h1 (le_max_left _ _)
    omega
  let f : Polynomial ℚ := (Polynomial.X : Polynomial ℚ) ^ (N ^ d) - Polynomial.C 2
  have hf_irr : Irreducible f := X_pow_sub_two_irreducible_rat hNd_pos
  have hf_deg : f.natDegree = N ^ d := X_pow_sub_two_natDegree_rat hNd_pos
  haveI : (Ideal.span {f}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf_irr
  let E := Polynomial ℚ ⧸ Ideal.span {f}
  letI : Field E := Ideal.Quotient.field (Ideal.span {f})
  have hE_fin : FiniteDimensional ℚ E :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hf_irr.ne_zero).basis
  let ψ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun r : Fin d => (Polynomial.X : Polynomial ℚ) ^ (N ^ r.val))
  let qE : Polynomial ℚ →ₐ[ℚ] E := Ideal.Quotient.mkₐ ℚ (Ideal.span {f})
  let φ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] E := qE.comp ψ
  have hφ_ne : ∀ P : MvPolynomial (Fin d) ℚ,
      P ≠ 0 → (∀ r : Fin d, P.degreeOf r < N) → φ P ≠ 0 := by
    intro P hP hdeg h0
    obtain ⟨hψ_ne, hψ_deg⟩ := kronecker_ne_zero_and_natDegree_lt P hP hdeg
    have hψ_ne' : ψ P ≠ 0 := hψ_ne
    have hψ_deg' : (ψ P).natDegree < N ^ d := hψ_deg
    have hmem : ψ P ∈ Ideal.span {f} := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    rw [Ideal.mem_span_singleton] at hmem
    have hle := Polynomial.natDegree_le_of_dvd hmem hψ_ne'
    omega
  exact ⟨E, inferInstance, inferInstance, hE_fin, φ,
    hφ_ne s hs_ne hs_deg, fun c hc => hφ_ne _ (hQ_ne c hc) (hQ_deg c)⟩

/-! ### Part 9: Constructing the maximal ideal from the specialization field `E` -/

private lemma build_maximal_ideal {n d m : ℕ} (hm_pos : 0 < m)
    {F L₀ E : Type*} [Field F] [Field L₀] [Algebra F L₀] [Algebra ℚ L₀]
    [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (b : Module.Basis (Fin m) F L₀)
    (ιF : MvPolynomial (Fin d) ℚ →+* F) (hιF_inj : Function.Injective ιF)
    (hιF_C : ∀ q : ℚ, algebraMap ℚ L₀ q = (ιF (MvPolynomial.C q)) • (1 : L₀))
    (xL : Fin n → L₀)
    (p : Ideal (MvPolynomial (Fin n) ℚ))
    (hp_eval : ∀ g ∈ p, MvPolynomial.aeval xL g = 0)
    (s : MvPolynomial (Fin d) ℚ) (hιFs_ne : ιF s ≠ 0)
    (u : Fin m → MvPolynomial (Fin d) ℚ)
    (w : Fin m → Fin m → Fin m → MvPolynomial (Fin d) ℚ)
    (v : Fin n → Fin m → MvPolynomial (Fin d) ℚ)
    (M : Fin n → Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) ℚ))
    (hu : ∀ k, b.repr 1 k = ιF (u k) / ιF s)
    (hw : ∀ r l k, b.repr (b r * b l) k = ιF (w r l k) / ιF s)
    (hv : ∀ i k, b.repr (xL i) k = ιF (v i k) / ιF s)
    (hM : ∀ i l r, b.repr (xL i * b r) l = ιF (M i l r) / ιF s)
    (φ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] E) (hφs_ne : φ s ≠ 0)
    (hφQ_ne : ∀ c : Fin n → ℚ, c ≠ 0 →
      φ (Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r).det ≠ 0) :
    ∃ m_ideal : Ideal (MvPolynomial (Fin n) ℚ),
      m_ideal.IsMaximal ∧ p ≤ m_ideal ∧ (∀ f ∈ m_ideal, f ∈ linearSpan n → f = 0) := by
  classical
  let B := MvPolynomial (Fin d) ℚ
  let uE : Fin m → E := fun k => φ (u k) / φ s
  let wE : Fin m → Fin m → Fin m → E := fun r l k => φ (w r l k) / φ s
  have hw_comm : ∀ r l k, wE r l k = wE l r k := by
    intro r l k
    have heq : b.repr (b r * b l) k = b.repr (b l * b r) k := by rw [mul_comm]
    rw [hw r l k, hw l r k] at heq
    have heq' : ιF (w r l k) = ιF (w l r k) := by
      have := congrArg (· * ιF s) heq
      simpa [div_mul_cancel₀ _ hιFs_ne] using this
    simp only [wE, hιF_inj heq']
  have hw_one : ∀ l k, ∑ r : Fin m, uE r * wE r l k = if l = k then 1 else 0 := by
    intro l k
    have h2 : b.repr ((1 : L₀) * b l) k = if l = k then 1 else 0 := by
      rw [one_mul, b.repr_self, Finsupp.single_apply]
    have h3 : (1 : L₀) * b l = ∑ r : Fin m, (b.repr 1 r) • (b r * b l) := by
      conv_lhs => rw [← b.sum_repr (1 : L₀)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => smul_mul_assoc _ _ _
    have h4 : ∑ r : Fin m, (ιF (u r) / ιF s) * (ιF (w r l k) / ιF s) = if l = k then 1 else 0 := by
      rw [← h2, h3, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hu r, hw r l k]
    have h5 : ∑ r : Fin m, u r * w r l k = if l = k then s * s else 0 := by
      apply hιF_inj
      have hmul := congrArg (· * (ιF s * ιF s)) h4
      rw [Finset.sum_mul] at hmul
      have hterm : ∀ r : Fin m,
          (ιF (u r) / ιF s) * (ιF (w r l k) / ιF s) * (ιF s * ιF s) = ιF (u r * w r l k) := by
        intro r; rw [map_mul]; field_simp [hιFs_ne]
      simp_rw [hterm, ← map_sum] at hmul
      rw [hmul]
      split_ifs <;> simp [map_mul]
    have h7 : ∑ r : Fin m, uE r * wE r l k = (φ (∑ r : Fin m, u r * w r l k)) / (φ s * φ s) := by
      rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [uE, wE, map_mul, ← div_eq_mul_inv]; field_simp [hφs_ne]
    rw [h7, h5]
    split_ifs <;> simp [map_mul, div_self (mul_ne_zero hφs_ne hφs_ne)]
  have hw_assoc : ∀ r l t k, ∑ q : Fin m, wE r l q * wE q t k = ∑ q : Fin m, wE r q k * wE l t q := by
    intro r l t k
    have hlhs : b.repr ((b r * b l) * b t) k =
        ∑ q : Fin m, (ιF (w r l q) / ιF s) * (ιF (w q t k) / ιF s) := by
      have h1 : (b r * b l) * b t = ∑ q : Fin m, (b.repr (b r * b l) q) • (b q * b t) := by
        conv_lhs => rw [← b.sum_repr (b r * b l)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => smul_mul_assoc _ _ _
      rw [h1, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw r l q, hw q t k]
    have hrhs : b.repr (b r * (b l * b t)) k =
        ∑ q : Fin m, (ιF (w l t q) / ιF s) * (ιF (w r q k) / ιF s) := by
      have h1 : b r * (b l * b t) = ∑ q : Fin m, (b.repr (b l * b t) q) • (b r * b q) := by
        conv_lhs => rw [← b.sum_repr (b l * b t)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => mul_smul_comm _ _ _
      rw [h1, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw l t q, hw r q k]
    have hB : ∑ q : Fin m, w r l q * w q t k = ∑ q : Fin m, w r q k * w l t q := by
      apply hιF_inj
      have heq : b.repr ((b r * b l) * b t) k = b.repr (b r * (b l * b t)) k := by rw [mul_assoc]
      rw [hlhs, hrhs] at heq
      have hmul := congrArg (· * (ιF s * ιF s)) heq
      rw [Finset.sum_mul, Finset.sum_mul] at hmul
      have ht1 : ∀ q : Fin m,
          (ιF (w r l q) / ιF s) * (ιF (w q t k) / ιF s) * (ιF s * ιF s) = ιF (w r l q * w q t k) := by
        intro q; rw [map_mul]; field_simp [hιFs_ne]
      have ht2 : ∀ q : Fin m,
          (ιF (w l t q) / ιF s) * (ιF (w r q k) / ιF s) * (ιF s * ιF s) = ιF (w r q k * w l t q) := by
        intro q; rw [map_mul]; field_simp [hιFs_ne]
      simp_rw [ht1, ht2, ← map_sum] at hmul
      exact hmul
    have hE1 : ∑ q : Fin m, wE r l q * wE q t k = (φ (∑ q : Fin m, w r l q * w q t k)) / (φ s * φ s) := by
      rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [wE, map_mul, ← div_eq_mul_inv]; field_simp [hφs_ne]
    have hE2 : ∑ q : Fin m, wE r q k * wE l t q = (φ (∑ q : Fin m, w r q k * w l t q)) / (φ s * φ s) := by
      rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [wE, map_mul, ← div_eq_mul_inv]; field_simp [hφs_ne]
    rw [hE1, hE2, hB]
  letI instCR : CommRing (FinAlg m E) := buildFinAlgCommRing uE wE hw_comm hw_one hw_assoc
  let toFinAlgE : E →+* FinAlg m E := {
    toFun := fun c => ⟨fun k => c * uE k⟩
    map_one' := by apply FinAlg.ext; funext k; change 1 * uE k = uE k; rw [one_mul]
    map_zero' := by apply FinAlg.ext; funext k; change 0 * uE k = 0; rw [zero_mul]
    map_add' := fun a b => by
      apply FinAlg.ext; funext k; change (a + b) * uE k = a * uE k + b * uE k; rw [add_mul]
    map_mul' := fun a b => by
      apply FinAlg.ext; funext k
      change (a * b) * uE k = ∑ r : Fin m, ∑ l : Fin m, (a * uE r) * (b * uE l) * wE r l k
      have h1 : (∑ r : Fin m, ∑ l : Fin m, (a * uE r) * (b * uE l) * wE r l k) =
          a * b * ∑ l : Fin m, uE l * ∑ r : Fin m, uE r * wE r l k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_; ring
      rw [h1]
      simp_rw [hw_one]
      simp
  }
  letI instAlgE : Algebra E (FinAlg m E) := toFinAlgE.toAlgebra
  have hsmul_val : ∀ (c : E) (a : FinAlg m E) (k : Fin m), (c • a).val k = c * a.val k := by
    intro c a k
    rw [Algebra.smul_def]
    change (∑ r : Fin m, ∑ l : Fin m, (c * uE r) * a.val l * wE r l k) = c * a.val k
    rw [Finset.sum_comm]
    have h1 : ∀ l : Fin m,
        ∑ r : Fin m, (c * uE r) * a.val l * wE r l k = c * a.val l * ∑ r : Fin m, uE r * wE r l k := by
      intro l; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; ring
    simp_rw [h1, hw_one]
    simp
  have : FiniteDimensional E (FinAlg m E) := by
    let equivE : FinAlg m E ≃ₗ[E] (Fin m → E) := {
      toFun := FinAlg.val
      invFun := FinAlg.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c a => by funext k; exact hsmul_val c a k
    }
    exact Module.Finite.equiv equivE.symm
  letI instAlgQ : Algebra ℚ (FinAlg m E) := (toFinAlgE.comp (algebraMap ℚ E)).toAlgebra
  have : IsScalarTower ℚ E (FinAlg m E) := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional ℚ (FinAlg m E) := Module.Finite.trans E (FinAlg m E)
  have : Nontrivial (FinAlg m E) := by
    refine ⟨⟨⟨0⟩, ⟨Pi.single ⟨0, hm_pos⟩ 1⟩, ?_⟩⟩
    intro h
    have h0 := congrFun (congrArg FinAlg.val h) ⟨0, hm_pos⟩
    simp at h0
  let Bs : Subring F := {
    carrier := {z : F | ∃ (a : B) (t : ℕ), z = ιF a / (ιF s) ^ t}
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a₁, t₁, rfl⟩ ⟨a₂, t₂, rfl⟩
      refine ⟨a₁ * s ^ t₂ + a₂ * s ^ t₁, t₁ + t₂, ?_⟩
      simp only [map_add, map_mul, map_pow, pow_add]
      field_simp [hιFs_ne]
    neg_mem' := by
      rintro _ ⟨a, t, rfl⟩
      exact ⟨-a, t, by simp [neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨a₁, t₁, rfl⟩ ⟨a₂, t₂, rfl⟩
      exact ⟨a₁ * a₂, t₁ + t₂, by simp [map_mul, pow_add, div_mul_div_comm]⟩
  }
  have hφBs_wd : ∀ (a₁ a₂ : B) (t₁ t₂ : ℕ),
      ιF a₁ / (ιF s) ^ t₁ = ιF a₂ / (ιF s) ^ t₂ →
      φ a₁ / (φ s) ^ t₁ = φ a₂ / (φ s) ^ t₂ := by
    intro a₁ a₂ t₁ t₂ h
    have h1 : ιF (a₁ * s ^ t₂) = ιF (a₂ * s ^ t₁) := by
      simp only [map_mul, map_pow]
      exact (div_eq_div_iff (pow_ne_zero t₁ hιFs_ne) (pow_ne_zero t₂ hιFs_ne)).mp h
    have h3 := congrArg φ (hιF_inj h1)
    simp only [map_mul, map_pow] at h3
    exact (div_eq_div_iff (pow_ne_zero t₁ hφs_ne) (pow_ne_zero t₂ hφs_ne)).mpr h3
  let φBs : Bs →+* E := {
    toFun := fun z => φ z.2.choose / (φ s) ^ z.2.choose_spec.choose
    map_one' := by
      have hspec := (Bs.one_mem').choose_spec.choose_spec
      simpa using hφBs_wd _ 1 _ 0 (by simpa using hspec.symm)
    map_zero' := by
      have hspec := (Bs.zero_mem').choose_spec.choose_spec
      simpa using hφBs_wd _ 0 _ 0 (by simpa using hspec.symm)
    map_add' := fun z₁ z₂ => by
      set a₁ := z₁.2.choose
      set t₁ := z₁.2.choose_spec.choose
      set a₂ := z₂.2.choose
      set t₂ := z₂.2.choose_spec.choose
      have h1 : (z₁ : F) = ιF a₁ / (ιF s) ^ t₁ := z₁.2.choose_spec.choose_spec
      have h2 : (z₂ : F) = ιF a₂ / (ιF s) ^ t₂ := z₂.2.choose_spec.choose_spec
      have h12 := (z₁ + z₂).2.choose_spec.choose_spec
      have hsum : (z₁ + z₂ : F) =
          ιF (a₁ * s ^ t₂ + a₂ * s ^ t₁) / (ιF s) ^ (t₁ + t₂) := by
        rw [h1, h2]
        simp only [map_add, map_mul, map_pow, pow_add]
        field_simp [hιFs_ne]
      change φ (z₁ + z₂).2.choose / (φ s) ^ (z₁ + z₂).2.choose_spec.choose =
        φ a₁ / (φ s) ^ t₁ + φ a₂ / (φ s) ^ t₂
      rw [hφBs_wd _ _ _ _ (h12.symm.trans hsum)]
      simp only [map_add, map_mul, map_pow, pow_add]
      field_simp [hφs_ne]
    map_mul' := fun z₁ z₂ => by
      set a₁ := z₁.2.choose
      set t₁ := z₁.2.choose_spec.choose
      set a₂ := z₂.2.choose
      set t₂ := z₂.2.choose_spec.choose
      have h1 : (z₁ : F) = ιF a₁ / (ιF s) ^ t₁ := z₁.2.choose_spec.choose_spec
      have h2 : (z₂ : F) = ιF a₂ / (ιF s) ^ t₂ := z₂.2.choose_spec.choose_spec
      have h12 := (z₁ * z₂).2.choose_spec.choose_spec
      have hprod : (z₁ * z₂ : F) = ιF (a₁ * a₂) / (ιF s) ^ (t₁ + t₂) := by
        rw [h1, h2]
        simp only [map_mul, pow_add, div_mul_div_comm]
      change φ (z₁ * z₂).2.choose / (φ s) ^ (z₁ * z₂).2.choose_spec.choose =
        (φ a₁ / (φ s) ^ t₁) * (φ a₂ / (φ s) ^ t₂)
      rw [hφBs_wd _ _ _ _ (h12.symm.trans hprod)]
      simp only [map_mul, pow_add, div_mul_div_comm]
  }
  have hφBs_div1 : ∀ (a : B) (hmem : ιF a / ιF s ∈ Bs),
      φBs ⟨ιF a / ιF s, hmem⟩ = φ a / φ s := by
    intro a hmem
    have hspec : ιF a / ιF s = ιF hmem.choose / (ιF s) ^ hmem.choose_spec.choose :=
      hmem.choose_spec.choose_spec
    have heq := hφBs_wd hmem.choose a hmem.choose_spec.choose 1 (by simpa [pow_one] using hspec.symm)
    simpa [φBs, pow_one] using heq
  let M_ring : Subring L₀ := {
    carrier := {z : L₀ | ∀ k : Fin m, b.repr z k ∈ Bs}
    zero_mem' := fun k => by simp [Bs.zero_mem]
    one_mem' := fun k => ⟨u k, 1, by simpa using hu k⟩
    add_mem' := fun {z₁ z₂} h₁ h₂ k => by
      rw [map_add, Finsupp.add_apply]; exact Bs.add_mem (h₁ k) (h₂ k)
    neg_mem' := fun {z} hz k => by
      rw [map_neg, Finsupp.neg_apply]; exact Bs.neg_mem (hz k)
    mul_mem' := fun {z₁ z₂} h₁ h₂ k => by
      have hexp : z₁ * z₂ = ∑ r : Fin m, ∑ l : Fin m,
          (b.repr z₁ r * b.repr z₂ l) • (b r * b l) := by
        conv_lhs => rw [← b.sum_repr z₁, ← b.sum_repr z₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => smul_mul_smul_comm _ _ _ _
      rw [hexp, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Bs.sum_mem fun r _ => ?_
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Bs.sum_mem fun l _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact Bs.mul_mem (Bs.mul_mem (h₁ r) (h₂ l)) ⟨w r l k, 1, by simpa using hw r l k⟩
  }
  let toC : M_ring →+* FinAlg m E := {
    toFun := fun z => ⟨fun k => φBs ⟨b.repr z.1 k, z.2 k⟩⟩
    map_zero' := by
      apply FinAlg.ext; funext k
      change φBs ⟨b.repr 0 k, _⟩ = 0
      have h0 : (⟨b.repr 0 k, M_ring.zero_mem' k⟩ : Bs) = 0 := Subtype.ext (by simp)
      rw [h0, map_zero]
    map_one' := by
      apply FinAlg.ext; funext k
      change φBs ⟨b.repr 1 k, _⟩ = uE k
      have h1 : (⟨b.repr 1 k, M_ring.one_mem' k⟩ : Bs) = ⟨ιF (u k) / ιF s, ⟨u k, 1, by simp⟩⟩ :=
        Subtype.ext (hu k)
      rw [h1]
      exact hφBs_div1 (u k) _
    map_add' := fun z₁ z₂ => by
      apply FinAlg.ext; funext k
      change φBs ⟨b.repr (z₁.1 + z₂.1) k, _⟩ = φBs ⟨b.repr z₁.1 k, z₁.2 k⟩ + φBs ⟨b.repr z₂.1 k, z₂.2 k⟩
      rw [← map_add]
      congr 1; apply Subtype.ext; simp
    map_mul' := fun z₁ z₂ => by
      apply FinAlg.ext; funext k
      have hexp : z₁.1 * z₂.1 = ∑ r : Fin m, ∑ l : Fin m,
          (b.repr z₁.1 r * b.repr z₂.1 l) • (b r * b l) := by
        conv_lhs => rw [← b.sum_repr z₁.1, ← b.sum_repr z₂.1]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => smul_mul_smul_comm _ _ _ _
      have hcoord : (⟨b.repr (z₁.1 * z₂.1) k, M_ring.mul_mem' z₁.2 z₂.2 k⟩ : Bs) =
          ∑ r : Fin m, ∑ l : Fin m,
            ⟨b.repr z₁.1 r, z₁.2 r⟩ * ⟨b.repr z₂.1 l, z₂.2 l⟩ *
              ⟨ιF (w r l k) / ιF s, ⟨w r l k, 1, by simp⟩⟩ := by
        apply Subtype.ext
        dsimp only
        rw [hexp, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        simp only [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hw r l k]
        rfl
      change φBs ⟨b.repr (z₁.1 * z₂.1) k, _⟩ =
        ∑ r : Fin m, ∑ l : Fin m, φBs ⟨b.repr z₁.1 r, z₁.2 r⟩ * φBs ⟨b.repr z₂.1 l, z₂.2 l⟩ * wE r l k
      rw [hcoord, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_mul, hφBs_div1 (w r l k)]
  }
  have hrat_M : ∀ q : ℚ, algebraMap ℚ L₀ q ∈ M_ring := by
    intro q k
    rw [hιF_C q, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Bs.mul_mem ⟨MvPolynomial.C q, 0, by simp⟩ (M_ring.one_mem' k)
  let ratToM : ℚ →+* M_ring := {
    toFun := fun q => ⟨algebraMap ℚ L₀ q, hrat_M q⟩
    map_one' := Subtype.ext (map_one _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun a b => Subtype.ext (map_add _ a b)
    map_mul' := fun a b => Subtype.ext (map_mul _ a b)
  }
  let xM : Fin n → M_ring := fun i => ⟨xL i, fun k => ⟨v i k, 1, by simpa using hv i k⟩⟩
  let evM : MvPolynomial (Fin n) ℚ →+* M_ring := MvPolynomial.eval₂Hom ratToM xM
  let Ψ : MvPolynomial (Fin n) ℚ →+* FinAlg m E := toC.comp evM
  have hΨ_rat : ∀ q : ℚ, Ψ (MvPolynomial.C q) = algebraMap ℚ (FinAlg m E) q := by
    intro q
    apply FinAlg.ext; funext k
    have hq : b.repr (algebraMap ℚ L₀ q) k = ιF (MvPolynomial.C q * u k) / ιF s := by
      rw [hιF_C q, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hu k, map_mul,
        mul_div_assoc]
    have hsub : (⟨b.repr (algebraMap ℚ L₀ q) k, hrat_M q k⟩ : Bs) =
        ⟨ιF (MvPolynomial.C q * u k) / ιF s, ⟨MvPolynomial.C q * u k, 1, by simp⟩⟩ :=
      Subtype.ext hq
    dsimp only [Ψ, RingHom.comp_apply, evM]
    rw [MvPolynomial.eval₂Hom_C]
    change φBs ⟨b.repr (algebraMap ℚ L₀ q) k, hrat_M q k⟩ = algebraMap ℚ E q * uE k
    rw [hsub, hφBs_div1, map_mul, show MvPolynomial.C q = algebraMap ℚ B q from rfl,
      φ.commutes q, mul_div_assoc]
  have hp_ker : ∀ g ∈ p, Ψ g = 0 := by
    intro g hg
    have hev : (evM g).1 = 0 := by
      have hval : ∀ h : MvPolynomial (Fin n) ℚ, (evM h).1 = MvPolynomial.aeval xL h := by
        intro h
        induction h using MvPolynomial.induction_on with
        | C a =>
          dsimp only [evM]
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C]
          rfl
        | add f₁ f₂ h₁ h₂ =>
          rw [map_add, map_add, Subring.coe_add, h₁, h₂]
        | mul_X f₁ i h₁ =>
          rw [map_mul, map_mul, Subring.coe_mul, h₁]
          dsimp only [evM]
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
      rw [hval g, hp_eval g hg]
    have hev0 : evM g = 0 := Subtype.ext hev
    change toC (evM g) = 0
    rw [hev0, map_zero]
  obtain ⟨M_C, hM_C⟩ := Ideal.exists_maximal (FinAlg m E)
  have : M_C.IsMaximal := hM_C
  let L := FinAlg m E ⧸ M_C
  letI : Field L := Ideal.Quotient.field M_C
  letI : Algebra ℚ L := Ideal.Quotient.algebra ℚ
  have : FiniteDimensional ℚ L := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℚ M_C).toLinearMap Ideal.Quotient.mk_surjective
  let Φ : MvPolynomial (Fin n) ℚ →ₐ[ℚ] L := {
    toRingHom := (Ideal.Quotient.mk M_C).comp Ψ
    commutes' := fun q => by
      change Ideal.Quotient.mk M_C (Ψ (MvPolynomial.C q)) = algebraMap ℚ L q
      rw [hΨ_rat q]
      rfl
  }
  let m_ideal : Ideal (MvPolynomial (Fin n) ℚ) := RingHom.ker Φ.toRingHom
  refine ⟨m_ideal, ?_, ?_, ?_⟩
  · have hfield : IsField Φ.range := isField_of_finiteDimensional_subalgebra Φ.range
    have hquot : IsField (MvPolynomial (Fin n) ℚ ⧸ m_ideal) :=
      (RingHom.quotientKerEquivRange Φ.toRingHom).toMulEquiv.isField hfield
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m_ideal).mpr hquot
  · intro g hg
    change Ideal.Quotient.mk M_C (Ψ g) = 0
    rw [hp_ker g hg, map_zero]
  · intro g hg hgV
    obtain ⟨c, rfl⟩ := (mem_linearSpan_iff g).mp hgV
    by_contra hne
    have hc_ne : c ≠ 0 := by intro hc0; apply hne; simp [hc0]
    have hΨ_mem : Ψ (∑ i : Fin n, c i • MvPolynomial.X i) ∈ M_C :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hg
    let z : FinAlg m E := (φ s) • Ψ (∑ i : Fin n, c i • MvPolynomial.X i)
    have hz_mem : z ∈ M_C := by
      dsimp only [z]
      rw [Algebra.smul_def]
      exact M_C.mul_mem_left _ hΨ_mem
    let Mc : Matrix (Fin m) (Fin m) B :=
      Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r
    have hmul_z : ∀ a : FinAlg m E, (z * a).val = (Mc.map φ).mulVec a.val := by
      intro a
      have hXi_mul : ∀ (i : Fin n) (r l : Fin m),
          ∑ k : Fin m, (Ψ (MvPolynomial.X i)).val k * wE k r l = φ (M i l r) / φ s := by
        intro i r l
        have h1 : xL i * b r = ∑ k : Fin m, (b.repr (xL i) k) • (b k * b r) := by
          conv_lhs => rw [← b.sum_repr (xL i)]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _
        have h2 : b.repr (xL i * b r) l =
            ∑ k : Fin m, (ιF (v i k) / ιF s) * (ιF (w k r l) / ιF s) := by
          rw [h1, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hv i k, hw k r l]
        rw [hM i l r] at h2
        have hB : M i l r * s = ∑ k : Fin m, v i k * w k r l := by
          apply hιF_inj
          have hmul := congrArg (· * (ιF s * ιF s)) h2
          rw [Finset.sum_mul] at hmul
          have hlhs' : ιF (M i l r) / ιF s * (ιF s * ιF s) = ιF (M i l r * s) := by
            rw [map_mul]; field_simp [hιFs_ne]
          have hrhs' : ∀ k : Fin m,
              (ιF (v i k) / ιF s) * (ιF (w k r l) / ιF s) * (ιF s * ιF s) = ιF (v i k * w k r l) := by
            intro k; rw [map_mul]; field_simp [hιFs_ne]
          rw [hlhs'] at hmul
          simp_rw [hrhs', ← map_sum] at hmul
          exact hmul
        have hΨX : ∀ k : Fin m, (Ψ (MvPolynomial.X i)).val k = φ (v i k) / φ s := by
          intro k
          dsimp only [Ψ, RingHom.comp_apply, evM]
          rw [MvPolynomial.eval₂Hom_X']
          change φBs ⟨b.repr (xL i) k, (xM i).2 k⟩ = φ (v i k) / φ s
          have hsub : (⟨b.repr (xL i) k, (xM i).2 k⟩ : Bs) =
              ⟨ιF (v i k) / ιF s, ⟨v i k, 1, by simp⟩⟩ := Subtype.ext (hv i k)
          rw [hsub, hφBs_div1]
        have hE : (∑ k : Fin m, (Ψ (MvPolynomial.X i)).val k * wE k r l) =
            (φ (∑ k : Fin m, v i k * w k r l)) / (φ s * φ s) := by
          rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hΨX k]
          simp only [wE, map_mul, ← div_eq_mul_inv]
          field_simp [hφs_ne]
        rw [hE, ← hB, map_mul]
        field_simp [hφs_ne]
      funext l
      rw [Matrix.mulVec, dotProduct]
      have hz_val : z.val = fun k =>
          φ s * ∑ i : Fin n, algebraMap ℚ E (c i) * (Ψ (MvPolynomial.X i)).val k := by
        funext k
        rw [hsmul_val]
        congr 1
        have hsum : Ψ (∑ i : Fin n, c i • MvPolynomial.X i) =
            ∑ i : Fin n, (algebraMap ℚ E (c i)) • Ψ (MvPolynomial.X i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MvPolynomial.smul_eq_C_mul, map_mul, hΨ_rat (c i), Algebra.smul_def]
          rfl
        rw [hsum]
        have hval_sum : ∀ (S : Finset (Fin n)) (h : Fin n → FinAlg m E),
            (∑ i ∈ S, h i).val k = ∑ i ∈ S, (h i).val k := by
          intro S h
          induction S using Finset.induction with
          | empty => rfl
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg ((h a).val k + ·) ih
        rw [hval_sum]
        refine Finset.sum_congr rfl fun i _ => hsmul_val _ _ k
      change (∑ k : Fin m, ∑ r : Fin m, z.val k * a.val r * wE k r l) =
        ∑ r : Fin m, φ (∑ i : Fin n, MvPolynomial.C (c i) * M i l r) * a.val r
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hz_val, map_sum, Finset.sum_mul]
      have hswap : (∑ k : Fin m, (φ s * ∑ i : Fin n, algebraMap ℚ E (c i) * (Ψ (MvPolynomial.X i)).val k) *
          a.val r * wE k r l) =
          ∑ i : Fin n, φ s * algebraMap ℚ E (c i) *
            (∑ k : Fin m, (Ψ (MvPolynomial.X i)).val k * wE k r l) * a.val r := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hXi_mul i r l, map_mul]
      have hφC : φ (MvPolynomial.C (c i)) = algebraMap ℚ E (c i) := φ.commutes (c i)
      rw [hφC]
      field_simp [hφs_ne]
    have hdet_ne : (Mc.map φ).det ≠ 0 := by
      have hmap : Mc.map φ = φ.toRingHom.mapMatrix Mc := rfl
      rw [hmap, ← RingHom.map_det]
      exact hφQ_ne c hc_ne
    let A_inv : Matrix (Fin m) (Fin m) E := (Mc.map φ)⁻¹
    let a : FinAlg m E := ⟨A_inv.mulVec uE⟩
    have hza : z * a = 1 := by
      apply FinAlg.ext
      rw [hmul_z a]
      change (Mc.map φ).mulVec (A_inv.mulVec uE) = uE
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
        Matrix.one_mulVec]
    have h1_mem : (1 : FinAlg m E) ∈ M_C := hza ▸ M_C.mul_mem_right a hz_mem
    exact hM_C.ne_top (Ideal.eq_top_of_isUnit_mem M_C h1_mem isUnit_one)

/-! ### Part 10: Putting everything together -/

private lemma det_mul_matrix_ne_zero {n d m : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (x : Fin n → K)
    (hx_linind : ∀ c : Fin n → ℚ, (∑ i : Fin n, c i • x i = 0) → c = 0)
    (ι : MvPolynomial (Fin d) ℚ →ₐ[ℚ] K) (F : Subfield K)
    (ιF : MvPolynomial (Fin d) ℚ →+* F) (hιF_val : ∀ a, (ιF a : K) = ι a)
    (L₀ : IntermediateField F K) (b : Module.Basis (Fin m) F L₀)
    (xL : Fin n → L₀) (hxL_val : ∀ i, (xL i : K) = x i)
    (s : MvPolynomial (Fin d) ℚ) (hιFs_ne : ιF s ≠ 0)
    (M : Fin n → Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) ℚ))
    (hM : ∀ i l r, b.repr (xL i * b r) l = ιF (M i l r) / ιF s)
    (c : Fin n → ℚ) (hc : c ≠ 0) :
    (Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r).det ≠ 0 := by
  let B := MvPolynomial (Fin d) ℚ
  let y : L₀ := (ιF s) • (∑ i : Fin n, (ιF (MvPolynomial.C (c i))) • xL i)
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hc
    have h0' : (∑ i : Fin n, (ιF (MvPolynomial.C (c i))) • xL i) = 0 :=
      (smul_eq_zero.mp h0).resolve_left hιFs_ne
    have h0K : (∑ i : Fin n, c i • x i) = 0 := by
      have hv0 := congrArg Subtype.val h0'
      simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at hv0
      convert hv0 using 2 with i
      change c i • x i = (ιF (MvPolynomial.C (c i)) : K) * (xL i : K)
      rw [hιF_val, hxL_val, show MvPolynomial.C (c i) = algebraMap ℚ B (c i) from rfl,
        ι.commutes (c i), Algebra.smul_def]
    exact hx_linind c h0K
  let mulY : L₀ →ₗ[F] L₀ := LinearMap.mulLeft F y
  let Mc : Matrix (Fin m) (Fin m) B :=
    Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r
  have hmat : LinearMap.toMatrix b b mulY = Mc.map ιF := by
    refine Matrix.ext fun l r => ?_
    rw [LinearMap.toMatrix_apply, Matrix.map_apply]
    change b.repr (y * b r) l = ιF (∑ i : Fin n, MvPolynomial.C (c i) * M i l r)
    have hyl : y * b r = (ιF s) • ∑ i : Fin n,
        (ιF (MvPolynomial.C (c i))) • (xL i * b r) := by
      simp only [y, smul_mul_assoc, Finset.sum_mul]
    rw [hyl, map_smul, map_sum, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_finsetSum,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hM i l r, map_mul]
    field_simp [hιFs_ne]
  have hdet_ne : (Mc.map ιF).det ≠ 0 := by
    rw [← hmat]
    let mulYinv : L₀ →ₗ[F] L₀ := LinearMap.mulLeft F y⁻¹
    have hinv : LinearMap.toMatrix b b mulY * LinearMap.toMatrix b b mulYinv = 1 := by
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := b)]
      congr 1
      apply LinearMap.ext
      intro z
      change y * (y⁻¹ * z) = z
      rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
    exact Matrix.det_ne_zero_of_right_inverse hinv
  intro hQ0
  apply hdet_ne
  have hmap : Mc.map ιF = ιF.mapMatrix Mc := rfl
  rw [hmap, ← RingHom.map_det, hQ0, map_zero]

private lemma exists_num_of_dvd {d : ℕ} {F : Type*} [Field F]
    (ιF : MvPolynomial (Fin d) ℚ →+* F) (hιF_inj : Function.Injective ιF)
    (s : MvPolynomial (Fin d) ℚ) (hs_ne : s ≠ 0)
    (z : F) (a q : MvPolynomial (Fin d) ℚ) (hq : q ≠ 0) (hz : z = ιF a / ιF q) (hdvd : q ∣ s) :
    ∃ num : MvPolynomial (Fin d) ℚ, z = ιF num / ιF s := by
  obtain ⟨t, ht⟩ := hdvd
  have hιFs_ne : ιF s ≠ 0 := fun h => hs_ne (hιF_inj (by rw [h, map_zero]))
  have hq' : ιF q ≠ 0 := fun h => hq (hιF_inj (by rw [h, map_zero]))
  have ht' : ιF t ≠ 0 := by intro h; apply hιFs_ne; rw [ht, map_mul, h, mul_zero]
  refine ⟨a * t, ?_⟩
  rw [hz, ht, map_mul, map_mul]
  field_simp [hq', ht']

private lemma exists_common_denom_fintype {d : ℕ} {F α : Type*} [Field F] [Fintype α]
    (ιF : MvPolynomial (Fin d) ℚ →+* F) (hιF_inj : Function.Injective ιF)
    (f : α → F)
    (hf : ∀ a, ∃ num den : MvPolynomial (Fin d) ℚ, den ≠ 0 ∧ f a = ιF num / ιF den) :
    ∃ (s : MvPolynomial (Fin d) ℚ) (num : α → MvPolynomial (Fin d) ℚ),
      s ≠ 0 ∧ ∀ a, f a = ιF (num a) / ιF s := by
  classical
  let B := MvPolynomial (Fin d) ℚ
  let n0 : α → B := fun a => (hf a).choose
  let d0 : α → B := fun a => (hf a).choose_spec.choose
  have hd0 : ∀ a, d0 a ≠ 0 := fun a => (hf a).choose_spec.choose_spec.1
  have heq : ∀ a, f a = ιF (n0 a) / ιF (d0 a) := fun a => (hf a).choose_spec.choose_spec.2
  let s : B := ∏ a : α, d0 a
  have hs_ne : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hd0 a
  have hnum : ∀ a, ∃ num : B, f a = ιF num / ιF s := fun a =>
    exists_num_of_dvd ιF hιF_inj s hs_ne (f a) (n0 a) (d0 a) (hd0 a) (heq a)
      (Finset.dvd_prod_of_mem d0 (Finset.mem_univ a))
  exact ⟨s, fun a => (hnum a).choose, hs_ne, fun a => (hnum a).choose_spec⟩

private lemma exists_common_denom {n d m : ℕ} {F L₀ : Type*} [Field F] [Field L₀] [Algebra F L₀]
    (b : Module.Basis (Fin m) F L₀) (xL : Fin n → L₀)
    (ιF : MvPolynomial (Fin d) ℚ →+* F) (hιF_inj : Function.Injective ιF)
    (hF_rep : ∀ z : F, ∃ a q : MvPolynomial (Fin d) ℚ, q ≠ 0 ∧ z = ιF a / ιF q) :
    ∃ (s : MvPolynomial (Fin d) ℚ)
      (u : Fin m → MvPolynomial (Fin d) ℚ)
      (w : Fin m → Fin m → Fin m → MvPolynomial (Fin d) ℚ)
      (v : Fin n → Fin m → MvPolynomial (Fin d) ℚ)
      (M : Fin n → Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) ℚ)),
      s ≠ 0 ∧
      (∀ k, b.repr 1 k = ιF (u k) / ιF s) ∧
      (∀ r l k, b.repr (b r * b l) k = ιF (w r l k) / ιF s) ∧
      (∀ i k, b.repr (xL i) k = ιF (v i k) / ιF s) ∧
      (∀ i l r, b.repr (xL i * b r) l = ιF (M i l r) / ιF s) := by
  let Idx := Fin m ⊕ (Fin m × Fin m × Fin m) ⊕ (Fin n × Fin m) ⊕ (Fin n × Fin m × Fin m)
  let f : Idx → F := fun idx => match idx with
    | Sum.inl k => b.repr 1 k
    | Sum.inr (Sum.inl (r, l, k)) => b.repr (b r * b l) k
    | Sum.inr (Sum.inr (Sum.inl (i, k))) => b.repr (xL i) k
    | Sum.inr (Sum.inr (Sum.inr (i, l, r))) => b.repr (xL i * b r) l
  obtain ⟨s, num, hs_ne, hnum⟩ := exists_common_denom_fintype ιF hιF_inj f (fun idx => hF_rep (f idx))
  exact ⟨s,
    fun k => num (Sum.inl k),
    fun r l k => num (Sum.inr (Sum.inl (r, l, k))),
    fun i k => num (Sum.inr (Sum.inr (Sum.inl (i, k)))),
    fun i => Matrix.of fun l r => num (Sum.inr (Sum.inr (Sum.inr (i, l, r)))),
    hs_ne,
    fun k => hnum (Sum.inl k),
    fun r l k => hnum (Sum.inr (Sum.inl (r, l, k))),
    fun i k => hnum (Sum.inr (Sum.inr (Sum.inl (i, k)))),
    fun i l r => hnum (Sum.inr (Sum.inr (Sum.inr (i, l, r))))⟩

private lemma exists_specialization_from_field {n d : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (x : Fin n → K)
    (hx_linind : ∀ c : Fin n → ℚ, (∑ i : Fin n, c i • x i = 0) → c = 0)
    (ι : MvPolynomial (Fin d) ℚ →ₐ[ℚ] K) (F : Subfield K)
    (hι : Function.Injective ι)
    (hF_iff : ∀ z : K, z ∈ F ↔ ∃ a b : MvPolynomial (Fin d) ℚ, b ≠ 0 ∧ z = ι a / ι b)
    (hx_int : ∀ j : Fin n, IsIntegral F (x j))
    (p : Ideal (MvPolynomial (Fin n) ℚ))
    (hp_eval : ∀ g ∈ p, MvPolynomial.aeval x g = 0) :
    ∃ m : Ideal (MvPolynomial (Fin n) ℚ),
      m.IsMaximal ∧ p ≤ m ∧ (∀ f ∈ m, f ∈ linearSpan n → f = 0) := by
  classical
  let B := MvPolynomial (Fin d) ℚ
  let ιF : B →+* F := {
    toFun := fun a => ⟨ι a, (hF_iff _).mpr ⟨a, 1, one_ne_zero, by simp⟩⟩
    map_one' := Subtype.ext (map_one ι)
    map_mul' := fun a b => Subtype.ext (map_mul ι a b)
    map_zero' := Subtype.ext (map_zero ι)
    map_add' := fun a b => Subtype.ext (map_add ι a b)
  }
  have hιF_inj : Function.Injective ιF := fun a b hab => hι (congrArg Subtype.val hab)
  let L₀ : IntermediateField F K := IntermediateField.adjoin F (Set.range x)
  have : Finite (Set.range x) := Set.finite_range x
  have : FiniteDimensional F L₀ :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨j, rfl⟩ := hz; exact hx_int j)
  let m := Module.finrank F L₀
  let b : Module.Basis (Fin m) F L₀ := Module.finBasis F L₀
  have hm_pos : 0 < m := Module.finrank_pos
  let xL : Fin n → L₀ := fun i => ⟨x i, IntermediateField.subset_adjoin F (Set.range x) ⟨i, rfl⟩⟩
  let ratToL₀ : ℚ →+* L₀ := {
    toFun := fun q => ⟨algebraMap ℚ K q, IntermediateField.algebraMap_mem L₀
      ⟨algebraMap ℚ K q, (hF_iff _).mpr ⟨MvPolynomial.C q, 1, one_ne_zero, by simp⟩⟩⟩
    map_one' := Subtype.ext (map_one _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun a b => Subtype.ext (map_add _ a b)
    map_mul' := fun a b => Subtype.ext (map_mul _ a b)
  }
  letI : Algebra ℚ L₀ := ratToL₀.toAlgebra
  have hιF_C : ∀ q : ℚ, algebraMap ℚ L₀ q = (ιF (MvPolynomial.C q)) • (1 : L₀) := by
    intro q
    apply Subtype.ext
    change algebraMap ℚ K q = ι (MvPolynomial.C q) * 1
    rw [show MvPolynomial.C q = algebraMap ℚ B q from rfl, ι.commutes q, mul_one]
  have hp_evalL : ∀ g ∈ p, MvPolynomial.aeval xL g = 0 := by
    intro g hg
    apply Subtype.ext
    have hval : ∀ h : MvPolynomial (Fin n) ℚ, (MvPolynomial.aeval xL h : K) = MvPolynomial.aeval x h := by
      intro h
      induction h using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        rfl
      | add f₁ f₂ h₁ h₂ =>
        simp only [map_add, IntermediateField.coe_add, h₁, h₂]
      | mul_X f₁ i h₁ =>
        simp only [map_mul, IntermediateField.coe_mul, h₁, MvPolynomial.aeval_X]
        rfl
    rw [hval g, hp_eval g hg]
    rfl
  have hF_rep : ∀ z : F, ∃ a q : B, q ≠ 0 ∧ z = ιF a / ιF q := by
    intro z
    obtain ⟨a, q, hq, hz⟩ := (hF_iff z.1).mp z.2
    exact ⟨a, q, hq, Subtype.ext hz⟩
  obtain ⟨s, u, w, v, M, hs_ne, hu, hw, hv, hM⟩ := exists_common_denom b xL ιF hιF_inj hF_rep
  have hιFs_ne : ιF s ≠ 0 := fun h => hs_ne (hιF_inj (by rw [h, map_zero]))
  have hQ_ne : ∀ c : Fin n → ℚ, c ≠ 0 →
      (Matrix.of fun l r => ∑ i : Fin n, MvPolynomial.C (c i) * M i l r).det ≠ 0 :=
    fun c hc => det_mul_matrix_ne_zero x hx_linind ι F ιF (fun _ => rfl) L₀ b xL (fun _ => rfl)
      s hιFs_ne M hM c hc
  obtain ⟨E, _, _, _, φ, hφs_ne, hφQ_ne⟩ := exists_good_eval_field s hs_ne M hQ_ne
  exact build_maximal_ideal hm_pos b ιF hιF_inj hιF_C xL p hp_evalL s hιFs_ne u w v M
    hu hw hv hM φ hφs_ne hφQ_ne

private theorem solve_mo_301500 (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℚ))
    (hp : p.IsPrime) (hpV : ∀ f ∈ p, f ∈ linearSpan n → f = 0) :
    ∃ m : Ideal (MvPolynomial (Fin n) ℚ),
      m.IsMaximal ∧ p ≤ m ∧ (∀ f ∈ m, f ∈ linearSpan n → f = 0) := by
  have : p.IsPrime := hp
  let A := MvPolynomial (Fin n) ℚ ⧸ p
  let K := FractionRing A
  let π : MvPolynomial (Fin n) ℚ →ₐ[ℚ] A := Ideal.Quotient.mkₐ ℚ p
  let x : Fin n → K := fun i => algebraMap A K (π (MvPolynomial.X i))
  have hx_linind : ∀ c : Fin n → ℚ, (∑ i : Fin n, c i • x i = 0) → c = 0 := by
    intro c hc
    have h1 : algebraMap A K (π (∑ i : Fin n, c i • MvPolynomial.X i)) = 0 := by
      rw [map_sum, map_sum]
      convert hc using 2 with i
      rw [map_smul]
      exact map_smul (IsScalarTower.toAlgHom ℚ A K) (c i) (π (MvPolynomial.X i))
    have h2 : π (∑ i : Fin n, c i • MvPolynomial.X i) = 0 :=
      (IsFractionRing.injective A K) (by rw [h1, map_zero])
    have h3 : (∑ i : Fin n, c i • MvPolynomial.X i) ∈ p :=
      (Ideal.Quotient.eq_zero_iff_mem).mp h2
    have h4 : (∑ i : Fin n, c i • MvPolynomial.X i) ∈ linearSpan n :=
      (mem_linearSpan_iff _).mpr ⟨c, rfl⟩
    have h5 : (∑ i : Fin n, c i • MvPolynomial.X i) = 0 := hpV _ h3 h4
    funext i
    have h6 := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h5
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at h6
    have h7 : (∑ j : Fin n, MvPolynomial.coeff (Finsupp.single i 1)
        (c j • MvPolynomial.X j)) = c i := by
      rw [Finset.sum_eq_single i]
      · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, if_pos rfl, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, if_neg]
        · simp
        · intro heq
          have := congrArg (fun f : Fin n →₀ ℕ => f j) heq
          simp [hji] at this
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [h7] at h6
    exact h6
  have hp_eval : ∀ g ∈ p, MvPolynomial.aeval x g = 0 := by
    intro g hg
    have heq : MvPolynomial.aeval x g = algebraMap A K (π g) := by
      have hcomp : MvPolynomial.aeval x = (IsScalarTower.toAlgHom ℚ A K).comp π := by
        apply MvPolynomial.algHom_ext
        intro i; simp [x]
      rw [hcomp]; rfl
    have hπ0 : π g = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hg
    rw [heq, hπ0, map_zero]
  obtain ⟨d, ι, F, hι, hF_iff, hx_int⟩ := exists_ratFunc_subfield x
  exact exists_specialization_from_field x hx_linind ι F hι hF_iff hx_int p hp_eval

end MO301500Proof

theorem OMA.solution : type_of% @OMA.S_mo_301500.main :=
  MO301500Proof.solve_mo_301500
