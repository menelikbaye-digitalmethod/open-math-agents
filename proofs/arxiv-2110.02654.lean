import OMAStatements.S_arxiv_2110_02654
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.Basic

/-!
A whole-root refutation of the formal distinct-codegree statement.
For G=SL2(F_(2^m)), m>=2, faithful complex irreducibles have degrees
q-1, q or q+1. Simplicity therefore bounds the distinct codegrees by four.
The order has arbitrarily many distinct prime factors: choose m divisible
by p-1 for any chosen finite set of odd primes and use the diagonal torus.

The degree bound is proved directly using additive-character projectors,
a commutative Whittaker corner, diagonal conjugacy and an explicit Bruhat
orbit span. No character table or classification theorem is assumed.

Statement formalization: @AkiRA-COM-FP, PR73955.
Context: Bahri, Akhlaghi and Khosravi, An analogue of Huppert's conjecture
for character codegrees, Bull. Aust. Math. Soc.104(2)(2021)278-286,
DOI10.1017/S0004972721000046 (refereed), arXiv2010.10463, Remark2.5.
Own argument and Lean implementation, @MattGaiser.
-/

namespace D6.CodegreeArithmetic

/-- Every finite set of odd primes divides a single positive number `2^m - 1`.
This elementary part of the possible PSL2 counterfamily uses Fermat's theorem;
it makes no assumption about finite-group characters. -/
theorem odd_primes_dvd_mersenne (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ p ∈ s, p ∣ 2 ^ m - 1 := by
  classical
  let m := 2 * ∏ p ∈ s, (p - 1)
  have hprod : 0 < ∏ p ∈ s, (p - 1) := by
    exact Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (hs p hp).1.one_lt
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  intro p hp
  have hprime := (hs p hp).1
  have hcop : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    apply (hprime.coprime_iff_not_dvd).2
    intro h
    have := (Nat.dvd_prime Nat.prime_two).1 h
    rcases this with h | h
    · exact hprime.ne_one h
    · exact (hs p hp).2 h
  have hd : p - 1 ∣ m := by
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p - 1) hp) 2
  obtain ⟨t, ht⟩ := hd
  have heq : 2 ^ m ≡ 1 [MOD p] := by
    rw [ht, pow_mul]
    simpa using Nat.ModEq.pow t (Nat.ModEq.pow_card_sub_one_eq_one hprime hcop)
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq)

/-- The count of distinct prime divisors of Mersenne numbers is unbounded. -/
theorem mersenne_primeFactors_unbounded (N : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ N < (2 ^ m - 1).primeFactors.card := by
  classical
  have hinf : {p : ℕ | p.Prime ∧ p ≠ 2}.Infinite := by
    have heq : {p : ℕ | p.Prime ∧ p ≠ 2} = {p : ℕ | p.Prime} \ {2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [heq]
    exact Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (N + 1)
  obtain ⟨m, hm, hdiv⟩ := odd_primes_dvd_mersenne s (fun p hp => hs hp)
  refine ⟨m, hm, ?_⟩
  have hpow : 1 < 2 ^ m := one_lt_pow₀ (by decide) (by omega)
  have hsub : s ⊆ (2 ^ m - 1).primeFactors := by
    intro p hp
    exact (hs hp).1.mem_primeFactors (hdiv p hp) (by omega)
  have := Finset.card_le_card hsub
  omega

end D6.CodegreeArithmetic


/-! Own elementary matrix support for the PSL2 counterfamily. No character-table assumptions. -/
namespace D6.PSL2Elementary

abbrev SL2 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F

/-- In characteristic two the scalar center disappears, so SL2 is PSL2. -/
theorem center_eq_bot (F : Type) [Field F] [CharP F 2] :
    Subgroup.center (SL2 F) = ⊥ := by
  apply le_antisymm
  · intro A hA
    obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    have hr1 : r = 1 := by
      have hs : r ^ 2 = 1 := by simpa using hr
      rcases sq_eq_one_iff.mp hs with h | h
      · exact h
      · simpa only [CharTwo.neg_eq] using h
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    simpa [hr1] using he.symm
  · exact bot_le

theorem projective_quotient_injective (F : Type) [Field F] [CharP F 2] :
    Function.Injective (QuotientGroup.mk' (Subgroup.center (SL2 F))) := by
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', center_eq_bot]

/-- The split diagonal torus embeds in SL2. -/
noncomputable def diagonalHom (F : Type) [Field F] : Fˣ →* SL2 F where
  toFun a := Matrix.SpecialLinearGroup.diag2 a a.ne_zero
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.diag2_coe']
  map_mul' a b := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.diag2_coe', Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm]

theorem diagonalHom_injective (F : Type) [Field F] :
    Function.Injective (diagonalHom F) := by
  intro a b h
  apply Units.ext
  have hh := congrArg (fun A : SL2 F => A 0 0) h
  change (Matrix.SpecialLinearGroup.diag2 (a : F) a.ne_zero).val 0 0 =
    (Matrix.SpecialLinearGroup.diag2 (b : F) b.ne_zero).val 0 0 at hh
  simpa [Matrix.SpecialLinearGroup.diag2_coe'] using hh

theorem card_sub_one_dvd (F : Type) [Field F] [Finite F] :
    Nat.card F - 1 ∣ Nat.card (SL2 F) := by
  rw [← Nat.card_units]
  exact Subgroup.card_dvd_of_injective (diagonalHom F) (diagonalHom_injective F)

/-- The characteristic-two special linear group is simple once the field
has at least four elements. -/
theorem simple_of_four_le_card (F : Type) [Field F] [CharP F 2]
    (hF : 4 ≤ Nat.card F) : IsSimpleGroup (SL2 F) := by
  letI : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  let e : SL2 F ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F :=
    MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center (SL2 F)))
      ⟨projective_quotient_injective F, QuotientGroup.mk'_surjective _⟩
  exact e.isSimpleGroup


end D6.PSL2Elementary


namespace D6.FiniteCharacter
open scoped BigOperators

/-- Same set definition as @AkiRA-COM-FP's formalization, PR73955. -/
def codegrees (G : Type) [Group G] : Set ℕ :=
  {q | ∃ d : ℕ, 0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    Representation.IsIrreducible ρ ∧ q * d = ρ.ker.index}

theorem codegrees_finite (G : Type) [Group G] [Finite G] : (codegrees G).Finite := by
  apply (Set.finite_Iic (Nat.card G)).subset
  intro q hq
  obtain ⟨d, hd, ρ, _, he⟩ := hq
  have hi : ρ.ker.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos ρ.ker.index_dvd_card
  have hm : q ≤ q * d := by nlinarith
  exact hm.trans (he.trans_le hi)

/-- The simple-group codegree bound only needs the faithful irreducible degrees. -/
theorem codegrees_ncard_le_of_faithful_degrees (G : Type) [Group G] [Finite G]
    [IsSimpleGroup G] (D : Finset ℕ)
    (hD : ∀ (d : ℕ), 0 < d → ∀ ρ : Representation ℂ G (Fin d → ℂ),
      Representation.IsIrreducible ρ → ρ.ker = ⊥ → d ∈ D) :
    (codegrees G).ncard ≤ D.card + 1 := by
  classical
  let Q := insert 1 (D.image fun d => Nat.card G / d)
  have hsub : codegrees G ⊆ (Q : Set ℕ) := by
    intro q hq
    obtain ⟨d, hd, ρ, hρ, he⟩ := hq
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker inferInstance with hker | hker
    · have he' : q * d = Nat.card G := by simpa [hker] using he
      have hq' : Nat.card G / d = q := by rw [← he', Nat.mul_div_cancel q hd]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d, hD d hd ρ hρ hker, hq'⟩)
    · have he' : q * d = 1 := by simpa [hker] using he
      have hq' : q = 1 := Nat.eq_one_of_dvd_one ⟨d, he'.symm⟩
      simp [Q, hq']
  calc
    (codegrees G).ncard ≤ Q.card := by simpa using Set.ncard_le_ncard hsub
    _ ≤ (D.image fun d => Nat.card G / d).card + 1 := Finset.card_insert_le _ _
    _ ≤ D.card + 1 := Nat.add_le_add_right Finset.card_image_le 1


end D6.FiniteCharacter


/-! Concatenate after the arithmetic and matrix components for compilation. -/
namespace D6.CodegreeFamily

/-- This proves the unbounded-order-prime part of the proposed family. It
makes no assertion about the missing character-degree classification. -/
theorem sl2_primeFactors_unbounded (N : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧
      N < (Nat.card (D6.PSL2Elementary.SL2 (GaloisField 2 m))).primeFactors.card := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm, hM⟩ := D6.CodegreeArithmetic.mersenne_primeFactors_unbounded N
  have hcard : Nat.card (GaloisField 2 m) = 2 ^ m :=
    GaloisField.card 2 m (by omega)
  have hd : 2 ^ m - 1 ∣ Nat.card (D6.PSL2Elementary.SL2 (GaloisField 2 m)) := by
    simpa only [hcard] using D6.PSL2Elementary.card_sub_one_dvd (GaloisField 2 m)
  have hi := Nat.primeFactors_mono hd
    (Nat.card_pos.ne' : Nat.card (D6.PSL2Elementary.SL2 (GaloisField 2 m)) ≠ 0)
  exact ⟨m, hm, hM.trans_le (Finset.card_le_card hi)⟩

end D6.CodegreeFamily


/-! Exact copies of our checked upper/Weyl definitions, for focused scratch compiles.
Do not concatenate with the full PrincipalSeries.lean (same names). -/
namespace D6.PrincipalSeries

def upper {F : Type} [Field F] (s : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

@[simp] theorem upper_zero {F : Type} [Field F] : upper (0 : F) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem upper_mul {F : Type} [Field F] (s t : F) : upper s * upper t = upper (s + t) := by
  apply Subtype.ext
  change (!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) F) * !![1, t; 0, 1] = !![1, s + t; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] theorem upper_inv {F : Type} [Field F] (s : F) : (upper s)⁻¹ = upper (-s) := by
  apply inv_eq_of_mul_eq_one_right
  simp [upper_mul]

def weyl {F : Type} [Field F] : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] theorem weyl_inv {F : Type} [Field F] [CharP F 2] : (weyl :
    Matrix.SpecialLinearGroup (Fin 2) F)⁻¹ = weyl := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) F) * !![0, -1; 1, 0] = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.neg_eq]


end D6.PrincipalSeries


/-! Own generic algebra support for the characteristic-two Whittaker route. -/
namespace D6.WhittakerAlgebra

/-- Burnside's theorem in action form, derived from Mathlib's Jacobson density
and scalar endomorphism theorems. -/
theorem action_surjective (R V : Type) [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    [IsSimpleModule R V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) : ∃ r : R, ∀ v : V, r • v = f v := by
  let D := Module.End R V
  letI : Module.Finite D V := Module.Finite.of_restrictScalars_finite ℂ D V
  let fD : Module.End D V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro d v
        obtain ⟨a, ha⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2 d
        rw [← ha]
        exact f.map_smul a v }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective fD
  exact ⟨r, fun v => congrArg (fun T : Module.End D V => T v) hr⟩

/-- A commutative corner cuts out at most one dimension in any finite
irreducible complex module. The proof uses Burnside to lift its endomorphisms. -/
theorem projected_dim_le_one (R V : Type) [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    [IsSimpleModule R V] [FiniteDimensional ℂ V]
    (e : R) (he : e * e = e)
    (hc : ∀ r s : R, (e * r * e) * (e * s * e) = (e * s * e) * (e * r * e)) :
    Module.finrank ℂ (LinearMap.range (Algebra.lsmul ℂ ℂ V e)) ≤ 1 := by
  let A : R →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  let P : Module.End ℂ V := A e
  let W := LinearMap.range P
  change Module.finrank ℂ W ≤ 1
  have heP : P * P = P := by change A e * A e = A e; rw [← map_mul, he]
  have hfix (w : W) : P (w : V) = (w : V) := by
    obtain ⟨v, hv⟩ := w.property
    calc
      P (w : V) = P (P v) := by rw [hv]
      _ = (P * P) v := rfl
      _ = P v := congrArg (fun T : Module.End ℂ V => T v) heP
      _ = (w : V) := hv
  have hlift (T : Module.End ℂ W) :
      ∃ r : R, ∀ w : W, (e * r * e) • (w : V) = (T w : V) := by
    let t : Module.End ℂ V := W.subtype.comp (T.comp P.rangeRestrict)
    obtain ⟨r, hr⟩ := action_surjective R V t
    refine ⟨r, ?_⟩
    intro w
    change A (e * r * e) (w : V) = (T w : V)
    rw [map_mul, map_mul]
    change P (A r (P (w : V))) = (T w : V)
    rw [hfix]
    change P (r • (w : V)) = (T w : V)
    rw [hr]
    have hpw : P.rangeRestrict (w : V) = w := Subtype.ext (hfix w)
    change P ((T (P.rangeRestrict (w : V)) : W) : V) = (T w : V)
    rw [hpw]
    exact hfix (T w)
  have hm (T S : Module.End ℂ W) : T * S = S * T := by
    obtain ⟨r, hr⟩ := hlift T
    obtain ⟨s, hs⟩ := hlift S
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (T (S w) : V) = (S (T w) : V)
    calc
      (T (S w) : V) = (e * r * e) • (S w : V) := (hr (S w)).symm
      _ = (e * r * e) • ((e * s * e) • (w : V)) := by rw [hs w]
      _ = ((e * r * e) * (e * s * e)) • (w : V) := (mul_smul _ _ _).symm
      _ = ((e * s * e) * (e * r * e)) • (w : V) := by rw [hc r s]
      _ = (e * s * e) • ((e * r * e) • (w : V)) := mul_smul _ _ _
      _ = (e * s * e) • (T w : V) := by rw [hr w]
      _ = (S (T w) : V) := hs (T w)
  letI : IsMulCommutative (Module.End ℂ W) := isMulCommutative_iff.mpr hm
  by_cases hW : Subsingleton W
  · letI := hW
    rw [Module.finrank_eq_zero_of_subsingleton]
    exact Nat.zero_le 1
  · letI : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
    exact le_of_eq (IsSimpleModule.finrank_eq_one_of_isMulCommutative
      (Module.End ℂ W) W ℂ)

end D6.WhittakerAlgebra


/-! Own explicit matrix identities for the Whittaker argument.
Compile after PrincipalSeries.lean for the definition of upper. -/
namespace D6.WhittakerMatrix
open D6.PrincipalSeries (upper)
abbrev SL2 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F

/-- In characteristic two, a matrix off the upper triangular cell is
conjugate to its inverse by an upper unipotent. -/
theorem inverse_upper_conjugate {F : Type} [Field F] [CharP F 2]
    (A : SL2 F) (hc : A 1 0 ≠ 0) :
    let x := (A 1 1 - A 0 0) / A 1 0
    upper x * A * (upper x)⁻¹ = A⁻¹ := by
  dsimp
  let x := (A 1 1 - A 0 0) / A 1 0
  have h : upper x * A = A⁻¹ * upper x := by
    apply Subtype.ext
    change (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) F) * A.val =
      (A⁻¹).val * !![1, x; 0, 1]
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.neg_eq, x]
    all_goals field_simp [hc] <;> ring
  change upper x * A * (upper x)⁻¹ = A⁻¹
  rw [h]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

theorem upper_triangular_det {F : Type} [Field F] (A : SL2 F) (hc : A 1 0 = 0) :
    A 0 0 * A 1 1 = 1 := by
  simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using A.property

theorem upper_triangular_eq_upper {F : Type} [Field F]
    (A : SL2 F) (hc : A 1 0 = 0) (ha : A 0 0 = 1) : A = upper (A 0 1) := by
  have hd : A 1 1 = 1 := by simpa [ha] using upper_triangular_det A hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, hc, ha, hd]

/-- The upper triangular cell rescales the unipotent parameter. -/
theorem upper_triangular_intertwines {F : Type} [Field F]
    (A : SL2 F) (hc : A 1 0 = 0) (t : F) :
    upper t * A = A * upper ((A 1 1) ^ 2 * t) := by
  have hd := upper_triangular_det A hc
  apply Subtype.ext
  change (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) F) * A.val =
    A.val * !![1, (A 1 1) ^ 2 * t; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  all_goals first | ring1 | linear_combination -(t * A 1 1) * hd

end D6.WhittakerMatrix


/-! Linear inversion and the Gelfand commutativity argument, proved directly
on the group-algebra basis. -/
namespace D6.WhittakerReverse

noncomputable def inverseLinear (G : Type) [Group G] :
    MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapDomainLinearMap ℂ ℂ (fun g : G => g⁻¹)

@[simp] theorem inverseLinear_of (G : Type) [Group G] (g : G) :
    inverseLinear G (MonoidAlgebra.of ℂ G g) = MonoidAlgebra.of ℂ G g⁻¹ := by
  simp [inverseLinear, MonoidAlgebra.of_apply]

theorem inverseLinear_mul (G : Type) [Group G] (x y : MonoidAlgebra ℂ G) :
    inverseLinear G (x * y) = inverseLinear G y * inverseLinear G x := by
  induction x using MonoidAlgebra.induction_on generalizing y with
  | of g =>
    induction y using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul, inverseLinear_of, inverseLinear_of, inverseLinear_of,
        mul_inv_rev, map_mul]
    | add y z hy hz => simp only [mul_add, map_add, hy, hz, add_mul]
    | smul a y hy => simp only [mul_smul_comm, map_smul, hy, smul_mul_assoc]
  | add x z hx hz => simp only [add_mul, map_add, hx, hz, mul_add]
  | smul a x hx => simp only [smul_mul_assoc, map_smul, hx, mul_smul_comm]

/-- Basis sandwich identities extend linearly to the entire corner. -/
theorem inverseLinear_corner_fixed (G : Type) [Group G] (e : MonoidAlgebra ℂ G)
    (he : inverseLinear G e = e)
    (hgen : ∀ g : G, e * MonoidAlgebra.of ℂ G g⁻¹ * e =
      e * MonoidAlgebra.of ℂ G g * e) (z : MonoidAlgebra ℂ G) :
    inverseLinear G (e * z * e) = e * z * e := by
  have hz : e * inverseLinear G z * e = e * z * e := by
    induction z using MonoidAlgebra.induction_on with
    | of g => rw [inverseLinear_of]; exact hgen g
    | add z w hz hw => simp only [map_add, mul_add, add_mul, hz, hw]
    | smul a z hz => simp only [map_smul, mul_smul_comm, smul_mul_assoc, hz]
  rw [inverseLinear_mul, inverseLinear_mul, he]
  simpa only [mul_assoc] using hz

/-- If a linear anti-involution fixes a corner, the corner is commutative. -/
theorem corner_commutative (G : Type) [Group G] (e : MonoidAlgebra ℂ G)
    (hfix : ∀ z : MonoidAlgebra ℂ G, inverseLinear G (e * z * e) = e * z * e)
    (r s : MonoidAlgebra ℂ G) :
    (e * r * e) * (e * s * e) = (e * s * e) * (e * r * e) := by
  have hprod : inverseLinear G ((e * r * e) * (e * s * e)) =
      (e * r * e) * (e * s * e) := by
    simpa only [mul_assoc] using hfix (r * e * e * s)
  calc
    (e * r * e) * (e * s * e) = inverseLinear G ((e * r * e) * (e * s * e)) := hprod.symm
    _ = inverseLinear G (e * s * e) * inverseLinear G (e * r * e) := inverseLinear_mul G _ _
    _ = (e * s * e) * (e * r * e) := by rw [hfix, hfix]

end D6.WhittakerReverse


/-! Own weighted unipotent projector. Compile after PrincipalSeries and
WhittakerReverse for upper and inverseLinear. -/
namespace D6.WhittakerProjector
open scoped BigOperators Classical
open D6.PrincipalSeries (upper)

abbrev SL2 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F
abbrev R (F : Type) [Field F] := MonoidAlgebra ℂ (SL2 F)

noncomputable def basisUpper {F : Type} [Field F] (t : F) : R F :=
  MonoidAlgebra.of ℂ (SL2 F) (upper t)

@[simp] theorem basisUpper_add {F : Type} [Field F] (s t : F) :
    basisUpper (s + t) = basisUpper s * basisUpper t := by
  simp only [basisUpper, ← map_mul, D6.PrincipalSeries.upper_mul]

@[simp] theorem basisUpper_zero {F : Type} [Field F] : basisUpper (0 : F) = 1 := by
  unfold basisUpper
  rw [D6.PrincipalSeries.upper_zero, map_one]

noncomputable def projector {F : Type} [Field F] [Fintype F] (ψ : AddChar F ℂ) : R F :=
  (Fintype.card F : ℂ)⁻¹ • ∑ t : F, ψ (-t) • basisUpper t

/-- Right translation of the projector multiplies it by the character. -/
theorem projector_mul_upper {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (u : F) : projector ψ * basisUpper u = ψ u • projector ψ := by
  have hcoeff (t : F) : ψ u * ψ (-(t + u)) = ψ (-t) := by
    rw [← ψ.map_add_eq_mul]
    congr 1
    abel
  unfold projector
  simp only [Algebra.smul_mul_assoc, Finset.sum_mul, smul_mul_assoc, ← basisUpper_add]
  rw [smul_comm (ψ u) (Fintype.card F : ℂ)⁻¹]
  apply congrArg ((Fintype.card F : ℂ)⁻¹ • ·)
  rw [Finset.smul_sum]
  have he := Function.Bijective.sum_comp (Equiv.addRight u).bijective (fun t : F => ψ u • (ψ (-t) • basisUpper t))
  rw [← he]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_smul]
  change ψ (-t) • basisUpper (t + u) = (ψ u * ψ (-(t + u))) • basisUpper (t + u)
  rw [hcoeff]

/-- All upper unipotents commute with the projector. -/
theorem upper_mul_projector {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (u : F) : basisUpper u * projector ψ = ψ u • projector ψ := by
  have hcomm : basisUpper u * projector ψ = projector ψ * basisUpper u := by
    unfold projector
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← basisUpper_add]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [add_comm u t]
  rw [hcomm, projector_mul_upper]

/-- The character projector is idempotent. -/
theorem projector_idempotent {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) : projector ψ * projector ψ = projector ψ := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoeff (t : F) : ψ (-t) * ψ t = 1 := by
    rw [← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one]
  calc
    projector ψ * projector ψ = (Fintype.card F : ℂ)⁻¹ •
        ∑ t : F, ψ (-t) • (projector ψ * basisUpper t) := by
      conv_lhs => rhs; unfold projector
      rw [Algebra.mul_smul_comm, Finset.mul_sum]
      simp only [mul_smul_comm]
    _ = (Fintype.card F : ℂ)⁻¹ • ∑ t : F, projector ψ := by
      simp only [projector_mul_upper, smul_smul, hcoeff, one_smul]
    _ = projector ψ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

theorem inverseLinear_projector {F : Type} [Field F] [Fintype F] [CharP F 2]
    (ψ : AddChar F ℂ) : D6.WhittakerReverse.inverseLinear (SL2 F) (projector ψ) =
      projector ψ := by
  unfold projector
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul]
  congr 1
  change D6.WhittakerReverse.inverseLinear (SL2 F)
    (MonoidAlgebra.of ℂ (SL2 F) (upper t)) = MonoidAlgebra.of ℂ (SL2 F) (upper t)
  rw [D6.WhittakerReverse.inverseLinear_of, D6.PrincipalSeries.upper_inv]
  simp only [CharTwo.neg_eq]

end D6.WhittakerProjector


/-! Own SL2 sandwich argument. Compile after WhittakerMatrix,
WhittakerReverse and WhittakerProjector. -/
namespace D6.WhittakerCorner
open D6.PrincipalSeries (upper)
open D6.WhittakerProjector (SL2 R basisUpper projector)

/-- A nontrivial additive character distinguishes any nonidentity scalar. -/
theorem scaling_distinguishes {F : Type} [Field F] (ψ : AddChar F ℂ)
    (hψ : ∃ v : F, ψ v ≠ 1) (a : F) (ha : a ≠ 1) :
    ∃ t : F, ψ (a * t) ≠ ψ t := by
  obtain ⟨v, hv⟩ := hψ
  let t := v / (a - 1)
  have he : a * t - t = v := by dsimp [t]; field_simp [sub_ne_zero.mpr ha] <;> ring
  refine ⟨t, ?_⟩
  intro hh
  apply hv
  calc
    ψ v = ψ (a * t - t) := congrArg ψ he.symm
    _ = ψ (a * t) * ψ (-t) := by
      simpa only [sub_eq_add_neg] using ψ.map_add_eq_mul (a * t) (-t)
    _ = ψ t * ψ (-t) := by rw [hh]
    _ = 1 := by rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one]

theorem triangular_sandwich_zero {F : Type} [Field F] [Fintype F] [CharP F 2]
    (ψ : AddChar F ℂ) (hψ : ∃ v : F, ψ v ≠ 1)
    (A : SL2 F) (hc : A 1 0 = 0) (ha : A 0 0 ≠ 1) :
    projector ψ * MonoidAlgebra.of ℂ (SL2 F) A * projector ψ = 0 := by
  have had := D6.WhittakerMatrix.upper_triangular_det A hc
  have hd : A 1 1 ≠ 1 := by
    intro hd
    exact ha (by simpa [hd] using had)
  have hd2 : (A 1 1) ^ 2 ≠ 1 := by
    intro he
    rcases sq_eq_one_iff.mp he with he | he
    · exact hd he
    · exact hd (by simpa only [CharTwo.neg_eq] using he)
  obtain ⟨t, ht⟩ := scaling_distinguishes ψ hψ ((A 1 1) ^ 2) hd2
  let e := projector ψ
  let g := MonoidAlgebra.of ℂ (SL2 F) A
  let s := (A 1 1) ^ 2 * t
  have hmove : basisUpper t * g = g * basisUpper s := by
    change MonoidAlgebra.of ℂ (SL2 F) (upper t) * MonoidAlgebra.of ℂ (SL2 F) A =
      MonoidAlgebra.of ℂ (SL2 F) A * MonoidAlgebra.of ℂ (SL2 F) (upper s)
    rw [← map_mul, ← map_mul]
    exact congrArg (MonoidAlgebra.of ℂ (SL2 F))
      (D6.WhittakerMatrix.upper_triangular_intertwines A hc t)
  have hleft (u : F) : e * basisUpper u = ψ u • e :=
    D6.WhittakerProjector.projector_mul_upper ψ u
  have hright (u : F) : basisUpper u * e = ψ u • e :=
    D6.WhittakerProjector.upper_mul_projector ψ u
  have heq : ψ t • (e * g * e) = ψ s • (e * g * e) := by
    calc
      ψ t • (e * g * e) = (e * basisUpper t) * g * e := by
        rw [hleft]; simp only [smul_mul_assoc]
      _ = e * (basisUpper t * g) * e := by simp only [mul_assoc]
      _ = e * (g * basisUpper s) * e := by rw [hmove]
      _ = e * g * (basisUpper s * e) := by simp only [mul_assoc]
      _ = ψ s • (e * g * e) := by rw [hright]; simp only [mul_smul_comm]
  have hz : (ψ t - ψ s) • (e * g * e) = 0 := by rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht.symm)

/-- Every basis sandwich is fixed by group inversion. -/
theorem sandwich_inverse {F : Type} [Field F] [Fintype F] [CharP F 2]
    (ψ : AddChar F ℂ) (hψ : ∃ v : F, ψ v ≠ 1) (A : SL2 F) :
    projector ψ * MonoidAlgebra.of ℂ (SL2 F) A⁻¹ * projector ψ =
      projector ψ * MonoidAlgebra.of ℂ (SL2 F) A * projector ψ := by
  by_cases hc : A 1 0 = 0
  · by_cases ha : A 0 0 = 1
    · rw [D6.WhittakerMatrix.upper_triangular_eq_upper A hc ha,
        D6.PrincipalSeries.upper_inv]
      simp only [CharTwo.neg_eq]
    · have had := D6.WhittakerMatrix.upper_triangular_det A hc
      have hd : A 1 1 ≠ 1 := by intro hd; exact ha (by simpa [hd] using had)
      have hci : (A⁻¹) 1 0 = 0 := by
        change (A⁻¹).val 1 0 = 0
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp [hc]
      have hai : (A⁻¹) 0 0 ≠ 1 := by
        change (A⁻¹).val 0 0 ≠ 1
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simpa using hd
      rw [triangular_sandwich_zero ψ hψ A hc ha,
        triangular_sandwich_zero ψ hψ A⁻¹ hci hai]
  · let x := (A 1 1 - A 0 0) / A 1 0
    have hconj : upper x * A * (upper x)⁻¹ = A⁻¹ :=
      D6.WhittakerMatrix.inverse_upper_conjugate A hc
    rw [← hconj, map_mul, map_mul, D6.PrincipalSeries.upper_inv]
    let e := projector ψ
    let g := MonoidAlgebra.of ℂ (SL2 F) A
    change e * (basisUpper x * g * basisUpper (-x)) * e = e * g * e
    calc
      e * (basisUpper x * g * basisUpper (-x)) * e =
          (e * basisUpper x) * g * (basisUpper (-x) * e) := by simp only [mul_assoc]
      _ = (ψ x • e) * g * (ψ (-x) • e) := by
        rw [D6.WhittakerProjector.projector_mul_upper,
          D6.WhittakerProjector.upper_mul_projector]
      _ = (ψ x * ψ (-x)) • (e * g * e) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
      _ = e * g * e := by
        rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one, one_smul]

theorem corner_commutative {F : Type} [Field F] [Fintype F] [CharP F 2]
    (ψ : AddChar F ℂ) (hψ : ∃ v : F, ψ v ≠ 1) (r s : R F) :
    (projector ψ * r * projector ψ) * (projector ψ * s * projector ψ) =
      (projector ψ * s * projector ψ) * (projector ψ * r * projector ψ) := by
  apply D6.WhittakerReverse.corner_commutative
  intro z
  exact D6.WhittakerReverse.inverseLinear_corner_fixed (SL2 F) (projector ψ)
    (D6.WhittakerProjector.inverseLinear_projector ψ) (sandwich_inverse ψ hψ) z

end D6.WhittakerCorner


/-! Own trace decomposition by additive-character projectors. Compile after
WhittakerProjector, WhittakerCorner and WhittakerAlgebra. -/
namespace D6.WhittakerFourier
open D6.WhittakerProjector (SL2 R basisUpper projector)
open scoped BigOperators Classical

/-- The shifted projectors for a primitive field character sum to one. -/
theorem sum_projector_shifts {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (∑ a : F, projector (ψ.mulShift a)) = 1 := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs (t : F) : (∑ a : F, ψ (a * (-t))) =
      if -t = 0 then (Fintype.card F : ℂ) else 0 := by
    simpa only [Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift (-t) hψ
  unfold projector
  simp only [AddChar.mulShift_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hs]
  simp only [neg_eq_zero, ite_smul, zero_smul]
  rw [Fintype.sum_ite_eq', D6.WhittakerProjector.basisUpper_zero, smul_smul, inv_mul_cancel₀ hq, one_smul]

section Modules
variable {F : Type} [Field F] [Fintype F]
variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (R F) M]
  [IsScalarTower ℂ (R F) M] [FiniteDimensional ℂ M]

noncomputable def projectorMap (ψ : AddChar F ℂ) : Module.End ℂ M :=
  Algebra.lsmul ℂ ℂ M (projector ψ)

theorem projectorMap_idempotent (ψ : AddChar F ℂ) :
    IsIdempotentElem (projectorMap M ψ) := by
  change Algebra.lsmul ℂ ℂ M (projector ψ) * Algebra.lsmul ℂ ℂ M (projector ψ) = _
  rw [← map_mul, D6.WhittakerProjector.projector_idempotent]
  rfl

theorem trace_projectorMap (ψ : AddChar F ℂ) :
    LinearMap.trace ℂ M (projectorMap M ψ) =
      (Module.finrank ℂ (LinearMap.range (projectorMap M ψ)) : ℂ) := by
  have hp : LinearMap.IsProj (LinearMap.range (projectorMap M ψ)) (projectorMap M ψ) :=
    (LinearMap.isProj_range_iff_isIdempotentElem (projectorMap M ψ)).mpr
      (projectorMap_idempotent M ψ)
  exact hp.trace

theorem sum_projectorMap_shifts (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (∑ a : F, projectorMap M (ψ.mulShift a)) = 1 := by
  unfold projectorMap
  rw [← map_sum, sum_projector_shifts ψ hψ, map_one]

theorem dimension_sum (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    Module.finrank ℂ M = ∑ a : F,
      Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift a))) := by
  have h := congrArg (LinearMap.trace ℂ M) (sum_projectorMap_shifts M ψ hψ)
  simp only [map_sum, trace_projectorMap, LinearMap.trace_one] at h
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_sum] using h.symm

/-- Every nontrivial unipotent weight has multiplicity at most one. -/
theorem nontrivial_rank_le_one [CharP F 2] [IsSimpleModule (R F) M]
    (ψ : AddChar F ℂ) (hψ : ∃ v : F, ψ v ≠ 1) :
    Module.finrank ℂ (LinearMap.range (projectorMap M ψ)) ≤ 1 := by
  exact D6.WhittakerAlgebra.projected_dim_le_one (R F) M (projector ψ)
    (D6.WhittakerProjector.projector_idempotent ψ)
    (D6.WhittakerCorner.corner_commutative ψ hψ)

end Modules

end D6.WhittakerFourier


/-! Own diagonal and Bruhat identities. Compile after SL2Basics,
WhittakerMatrix and WhittakerProjector. -/
namespace D6.WhittakerTorus
open D6.PrincipalSeries (upper weyl)
open D6.WhittakerProjector (SL2 R basisUpper projector)
open scoped BigOperators Classical

noncomputable def diagonalHom (F : Type) [Field F] : Fˣ →* SL2 F where
  toFun a := Matrix.SpecialLinearGroup.diag2 a a.ne_zero
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.diag2_coe']
  map_mul' a b := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.diag2_coe', Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem diagonal_val {F : Type} [Field F] (a : Fˣ) :
    (diagonalHom F a).val = !![(a : F), 0; 0, (a : F)⁻¹] := by
  exact Matrix.SpecialLinearGroup.diag2_coe' a.ne_zero

theorem diagonal_upper {F : Type} [Field F] (a : Fˣ) (t : F) :
    diagonalHom F a * upper t = upper ((a : F) ^ 2 * t) * diagonalHom F a := by
  apply Subtype.ext
  change (diagonalHom F a).val * (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) F) =
    !![1, (a : F) ^ 2 * t; 0, 1] * (diagonalHom F a).val
  rw [diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp <;> ring

theorem diagonal_weyl {F : Type} [Field F] (a : Fˣ) :
    diagonalHom F a * weyl = weyl * diagonalHom F a⁻¹ := by
  apply Subtype.ext
  change (diagonalHom F a).val * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) F) =
    !![0, -1; 1, 0] * (diagonalHom F a⁻¹).val
  rw [diagonal_val, diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_diagonal {F : Type} [Field F] (a : Fˣ) (t : F) :
    upper t * diagonalHom F a = diagonalHom F a * upper (((a : F)⁻¹) ^ 2 * t) := by
  have h := diagonal_upper a (((a : F)⁻¹) ^ 2 * t)
  have he : (a : F) ^ 2 * (((a : F)⁻¹) ^ 2 * t) = t := by field_simp [a.ne_zero]
  rw [he] at h
  exact h.symm

noncomputable def basisDiagonal (F : Type) [Field F] : Fˣ →* R F :=
  (MonoidAlgebra.of ℂ (SL2 F)).comp (diagonalHom F)

theorem basisDiagonal_upper {F : Type} [Field F] (a : Fˣ) (t : F) :
    basisDiagonal F a * basisUpper t = basisUpper ((a : F) ^ 2 * t) * basisDiagonal F a := by
  change MonoidAlgebra.of ℂ (SL2 F) (diagonalHom F a) *
    MonoidAlgebra.of ℂ (SL2 F) (upper t) =
      MonoidAlgebra.of ℂ (SL2 F) (upper ((a : F) ^ 2 * t)) *
        MonoidAlgebra.of ℂ (SL2 F) (diagonalHom F a)
  rw [← map_mul, ← map_mul]
  exact congrArg (MonoidAlgebra.of ℂ (SL2 F)) (diagonal_upper a t)

theorem basisUpper_diagonal {F : Type} [Field F] (a : Fˣ) (t : F) :
    basisUpper t * basisDiagonal F a =
      basisDiagonal F a * basisUpper (((a : F)⁻¹) ^ 2 * t) := by
  change MonoidAlgebra.of ℂ (SL2 F) (upper t) *
    MonoidAlgebra.of ℂ (SL2 F) (diagonalHom F a) =
      MonoidAlgebra.of ℂ (SL2 F) (diagonalHom F a) *
        MonoidAlgebra.of ℂ (SL2 F) (upper (((a : F)⁻¹) ^ 2 * t))
  rw [← map_mul, ← map_mul]
  exact congrArg (MonoidAlgebra.of ℂ (SL2 F)) (upper_diagonal a t)

theorem basisDiagonal_upper_conjugate {F : Type} [Field F] (a : Fˣ) (t : F) :
    basisDiagonal F a * basisUpper t * basisDiagonal F a⁻¹ =
      basisUpper ((a : F) ^ 2 * t) := by
  rw [basisDiagonal_upper, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Diagonal conjugation rescales the additive-character parameter. -/
theorem projector_conjugate {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a : Fˣ) :
    basisDiagonal F a * projector ψ * basisDiagonal F a⁻¹ =
      projector (ψ.mulShift (((a : F)⁻¹) ^ 2)) := by
  let k := ((a : F)⁻¹) ^ 2
  have ha : (a : F) ^ 2 ≠ 0 := pow_ne_zero _ a.ne_zero
  have hcoeff (t : F) : k * (-((a : F) ^ 2 * t)) = -t := by
    dsimp [k]
    field_simp [a.ne_zero] <;> ring
  calc
    basisDiagonal F a * projector ψ * basisDiagonal F a⁻¹ =
        (Fintype.card F : ℂ)⁻¹ • ∑ t : F,
          ψ (-t) • (basisDiagonal F a * basisUpper t * basisDiagonal F a⁻¹) := by
      unfold projector
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
        Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, mul_assoc]
    _ = (Fintype.card F : ℂ)⁻¹ • ∑ t : F,
        ψ (-t) • basisUpper ((a : F) ^ 2 * t) := by
      simp_rw [basisDiagonal_upper_conjugate]
    _ = projector (ψ.mulShift k) := by
      unfold projector
      simp only [AddChar.mulShift_apply]
      apply congrArg ((Fintype.card F : ℂ)⁻¹ • ·)
      have he := Function.Bijective.sum_comp (mulLeft_bijective₀ ((a : F) ^ 2) ha)
        (fun t : F => ψ (k * (-t)) • basisUpper t)
      rw [← he]
      apply Finset.sum_congr rfl
      intro t _
      rw [hcoeff]

/-- Conjugate projectors have equal image dimensions in any finite module. -/
theorem rank_projector_conjugate {F : Type} [Field F] [Fintype F]
    (M : Type) [AddCommGroup M] [Module ℂ M] [Module (R F) M]
    [IsScalarTower ℂ (R F) M] [FiniteDimensional ℂ M]
    (ψ : AddChar F ℂ) (a : Fˣ) :
    Module.finrank ℂ (LinearMap.range (D6.WhittakerFourier.projectorMap M
      (ψ.mulShift (((a : F)⁻¹) ^ 2)))) =
    Module.finrank ℂ (LinearMap.range (D6.WhittakerFourier.projectorMap M ψ)) := by
  let A : R F →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  have hcancel : A (basisDiagonal F a⁻¹) * A (basisDiagonal F a) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  have ht := congrArg (fun z : R F => LinearMap.trace ℂ M (A z)) (projector_conjugate ψ a)
  have ht0 : LinearMap.trace ℂ M
      (A (basisDiagonal F a * projector ψ * basisDiagonal F a⁻¹)) =
      LinearMap.trace ℂ M (A (projector ψ)) := by
    have hm (x y : R F) : A (x * y) = A x * A y := map_mul A x y
    rw [hm, hm, LinearMap.trace_mul_comm]
    rw [← mul_assoc, hcancel, one_mul]
  apply Nat.cast_injective (R := ℂ)
  rw [← D6.WhittakerFourier.trace_projectorMap M (ψ.mulShift (((a : F)⁻¹) ^ 2)),
    ← D6.WhittakerFourier.trace_projectorMap M ψ]
  exact ht.symm.trans ht0

end D6.WhittakerTorus


/-! Own uniform-rank and dimension bookkeeping. Compile after WhittakerTorus. -/
namespace D6.WhittakerDimensions
open D6.WhittakerProjector (R)
open D6.WhittakerFourier (projectorMap)
open scoped BigOperators Classical

/-- Squaring is onto a finite characteristic-two field. -/
theorem exists_square_root (F : Type) [Field F] [Finite F] [CharP F 2] (a : F) :
    ∃ z : F, z ^ 2 = a := by
  have hi : Function.Injective (fun z : F => z ^ 2) := by
    intro x y h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact h
    · simpa only [CharTwo.neg_eq] using h
  exact Finite.surjective_of_injective hi a

section Modules
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (R F) M]
  [IsScalarTower ℂ (R F) M] [FiniteDimensional ℂ M]

/-- All nonzero shifts of a field character have the same image dimension. -/
theorem nonzero_rank_eq (ψ : AddChar F ℂ) (α β : F) (hα : α ≠ 0) (hβ : β ≠ 0) :
    Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift α))) =
      Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift β))) := by
  obtain ⟨z, hz⟩ := exists_square_root F (α / β)
  have hzn : z ≠ 0 := by
    intro h
    have he : α / β ≠ 0 := div_ne_zero hα hβ
    apply he
    rw [← hz, h]
    simp
  let u : Fˣ := Units.mk0 z hzn
  have hs : α * ((u : F)⁻¹) ^ 2 = β := by
    change α * (z⁻¹) ^ 2 = β
    apply mul_right_cancel₀ (pow_ne_zero 2 hzn)
    calc
      (α * (z⁻¹) ^ 2) * z ^ 2 = α := by field_simp [hzn]
      _ = β * z ^ 2 := by rw [hz]; field_simp [hβ]
  have hc : (ψ.mulShift α).mulShift (((u : F)⁻¹) ^ 2) = ψ.mulShift β := by
    ext t
    change ψ (α * (((u : F)⁻¹) ^ 2 * t)) = ψ (β * t)
    rw [← mul_assoc, hs]
  have h := D6.WhittakerTorus.rank_projector_conjugate M (ψ.mulShift α) u
  rw [hc] at h
  exact h.symm

/-- The degree consists of the trivial weight and equally-sized nontrivial weights. -/
theorem dimension_decomposition (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    Module.finrank ℂ M =
      Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift 0))) +
        (Fintype.card F - 1) *
          Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift 1))) := by
  let f := fun a : F => Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift a)))
  have hf (a : F) (ha : a ≠ 0) : f a = f 1 := nonzero_rank_eq M ψ a 1 ha one_ne_zero
  have he := Finset.add_sum_erase (Finset.univ : Finset F) f (Finset.mem_univ (0 : F))
  calc
    Module.finrank ℂ M = ∑ a : F, f a := D6.WhittakerFourier.dimension_sum M ψ hψ
    _ = f 0 + ∑ a ∈ Finset.univ.erase (0 : F), f a := he.symm
    _ = f 0 + ∑ _a ∈ Finset.univ.erase (0 : F), f 1 := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      exact hf a (Finset.mem_erase.mp ha).1
    _ = _ := by simp [f]

/-- The common nontrivial multiplicity is at most one for a simple module. -/
theorem shift_rank_le_one [IsSimpleModule (R F) M]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (a : F) (ha : a ≠ 0) :
    Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift a))) ≤ 1 := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (hψ ha)
  exact D6.WhittakerFourier.nontrivial_rank_le_one M (ψ.mulShift a)
    ⟨v, by simpa using hv⟩

end Modules
end D6.WhittakerDimensions


/-! Own explicit two-cell Bruhat decomposition. Compile after WhittakerTorus. -/
namespace D6.WhittakerBruhat
open D6.PrincipalSeries (upper weyl)
open D6.WhittakerProjector (SL2 R)
open D6.WhittakerTorus (diagonalHom)

/-- The triangular cell has a diagonal and a unipotent factor. -/
theorem triangular_decomposition {F : Type} [Field F] (A : SL2 F) (hc : A 1 0 = 0) :
    ∃ a : Fˣ, ∃ t : F, A = diagonalHom F a * upper t := by
  have had := D6.WhittakerMatrix.upper_triangular_det A hc
  have ha : A 0 0 ≠ 0 := by intro h; simp [h] at had
  let a : Fˣ := Units.mk0 (A 0 0) ha
  have hd : A 1 1 = (A 0 0)⁻¹ := by
    apply mul_left_cancel₀ ha
    rw [had, mul_inv_cancel₀ ha]
  refine ⟨a, A 0 1 / A 0 0, ?_⟩
  apply Subtype.ext
  change A.val = (diagonalHom F a).val *
    (!![1, A 0 1 / A 0 0; 0, 1] : Matrix (Fin 2) (Fin 2) F)
  rw [D6.WhittakerTorus.diagonal_val]
  simp only [a, Units.val_mk0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd, ha]
  all_goals field_simp [ha] <;> ring

/-- Every matrix outside the triangular cell has U D w U form. -/
theorem big_decomposition {F : Type} [Field F] (A : SL2 F) (hc : A 1 0 ≠ 0) :
    ∃ s t : F, ∃ a : Fˣ, A = upper s * diagonalHom F a * weyl * upper t := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  let a : Fˣ := (Units.mk0 (A 1 0) hc)⁻¹
  refine ⟨A 0 0 / A 1 0, A 1 1 / A 1 0, a, ?_⟩
  apply Subtype.ext
  change A.val =
    (!![1, A 0 0 / A 1 0; 0, 1] : Matrix (Fin 2) (Fin 2) F) *
      (diagonalHom F a).val * !![0, -1; 1, 0] * !![1, A 1 1 / A 1 0; 0, 1]
  rw [D6.WhittakerTorus.diagonal_val]
  simp only [a, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hc]
  all_goals first | ring1 | linear_combination hd | linear_combination -hd |
    linear_combination (A 1 0) * hd | linear_combination -(A 1 0) * hd

end D6.WhittakerBruhat


/-! Own orbit-spanning degree bound. Compile after WhittakerBruhat. -/
namespace D6.WhittakerOrbit
open D6.PrincipalSeries (upper weyl)
open D6.WhittakerProjector (SL2 R basisUpper projector)
open D6.WhittakerTorus (diagonalHom basisDiagonal)
open scoped BigOperators Classical

section Modules
variable {F : Type} [Field F] [Fintype F]
variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (R F) M]
  [IsScalarTower ℂ (R F) M] [FiniteDimensional ℂ M]

lemma scalar_comm (r : R F) (c : ℂ) (v : M) : r • (c • v) = c • (r • v) :=
  (Algebra.lsmul ℂ ℂ M r).map_smul c v

/-- A Borel eigenvector generates at most q+1 dimensions. -/
theorem bound_of_borel_eigenvector [IsSimpleModule (R F) M]
    (v : M) (hv : v ≠ 0) (hU : ∀ t : F, basisUpper t • v = v)
    (hD : ∀ a : Fˣ, ∃ c : ℂ, basisDiagonal F a • v = c • v) :
    Module.finrank ℂ M ≤ Fintype.card F + 1 := by
  let V : Option F → M := fun o => match o with
    | none => v
    | some s => basisUpper s • (MonoidAlgebra.of ℂ (SL2 F) weyl • v)
  let L : Submodule ℂ M := Submodule.span ℂ (Set.range V)
  have hV (o : Option F) : V o ∈ L := Submodule.subset_span ⟨o, rfl⟩
  have hg (g : SL2 F) : MonoidAlgebra.of ℂ (SL2 F) g • v ∈ L := by
    by_cases hcell : g 1 0 = 0
    · obtain ⟨a, t, ht⟩ := D6.WhittakerBruhat.triangular_decomposition g hcell
      obtain ⟨c, hc⟩ := hD a
      rw [ht, map_mul, mul_smul]
      change basisDiagonal F a • (basisUpper t • v) ∈ L
      rw [hU, hc]
      exact L.smul_mem c (hV none)
    · obtain ⟨s, t, a, ht⟩ := D6.WhittakerBruhat.big_decomposition g hcell
      have ht' : g = upper s * weyl * diagonalHom F a⁻¹ * upper t := by
        rw [ht]
        have hd := D6.WhittakerTorus.diagonal_weyl a
        calc
          upper s * diagonalHom F a * weyl * upper t =
              upper s * (diagonalHom F a * weyl) * upper t := by simp only [mul_assoc]
          _ = upper s * (weyl * diagonalHom F a⁻¹) * upper t := by rw [hd]
          _ = _ := by simp only [mul_assoc]
      obtain ⟨c, hc⟩ := hD a⁻¹
      rw [ht', map_mul, map_mul, map_mul, mul_smul, mul_smul, mul_smul]
      change basisUpper s • (MonoidAlgebra.of ℂ (SL2 F) weyl •
        (basisDiagonal F a⁻¹ • (basisUpper t • v))) ∈ L
      rw [hU, hc, scalar_comm, scalar_comm]
      exact L.smul_mem c (hV (some s))
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective (R F) hv x
    change r • v = x at hr
    rw [← hr]
    clear hr
    induction r using MonoidAlgebra.induction_on with
    | of g => exact hg g
    | add r s hr hs => exact (by simpa only [add_smul] using L.add_mem hr hs)
    | smul c r hr => exact (by simpa only [smul_assoc] using L.smul_mem c hr)
  have hb := finrank_le_of_span_eq_top (R := ℂ) (v := V) hL
  simpa only [Fintype.card_option] using hb

/-- The subspace fixed pointwise by the upper unipotents. -/
noncomputable def fixedUpper : Submodule ℂ M where
  carrier := {v | ∀ t : F, basisUpper t • v = v}
  zero_mem' := by intro t; simp
  add_mem' := by intro x y hx hy t; rw [smul_add, hx, hy]
  smul_mem' := by
    intro c v hv t
    rw [scalar_comm, hv]

lemma projector_zero_mem_fixed (ψ : AddChar F ℂ) (v : M) :
    projector (ψ.mulShift 0) • v ∈ fixedUpper (F := F) M := by
  intro t
  rw [← mul_smul, D6.WhittakerProjector.upper_mul_projector]
  simp only [AddChar.mulShift_apply, zero_mul, AddChar.map_zero_eq_one, one_smul]

lemma diagonal_preserves_fixed (a : Fˣ) (v : fixedUpper (F := F) M) :
    basisDiagonal F a • (v : M) ∈ fixedUpper (F := F) M := by
  intro t
  rw [← mul_smul, D6.WhittakerTorus.basisUpper_diagonal, mul_smul, v.property]

noncomputable def diagonalFixed (a : Fˣ) : Module.End ℂ (fixedUpper (F := F) M) where
  toFun v := ⟨basisDiagonal F a • (v : M), diagonal_preserves_fixed M a v⟩
  map_add' x y := by apply Subtype.ext; exact smul_add _ _ _
  map_smul' c v := by apply Subtype.ext; exact scalar_comm M _ _ _

/-- A nonzero fixed space contains a simultaneous torus eigenvector. -/
theorem exists_borel_eigenvector [Nontrivial (fixedUpper (F := F) M)] :
    ∃ v : M, v ≠ 0 ∧ (∀ t : F, basisUpper t • v = v) ∧
      (∀ a : Fˣ, ∃ c : ℂ, basisDiagonal F a • v = c • v) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨c, hc⟩ := (diagonalFixed M u).exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨v, ?_, v.property, ?_⟩
  · intro h
    exact hv.2 (Subtype.ext h)
  · intro a
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr (hu a) : a ∈ Submonoid.powers u)
    refine ⟨c ^ n, ?_⟩
    rw [← hn, map_pow]
    have he : basisDiagonal F u • (v : M) = c • (v : M) :=
      congrArg Subtype.val hv.apply_eq_smul
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, he, scalar_comm, ih, smul_smul, pow_succ, mul_comm]

/-- Positive multiplicity of the trivial unipotent character bounds the degree. -/
theorem bound_of_trivial_rank_pos [IsSimpleModule (R F) M]
    (ψ : AddChar F ℂ)
    (h : 0 < Module.finrank ℂ (LinearMap.range
      (D6.WhittakerFourier.projectorMap M (ψ.mulShift 0)))) :
    Module.finrank ℂ M ≤ Fintype.card F + 1 := by
  let P := D6.WhittakerFourier.projectorMap M (ψ.mulShift 0)
  letI : Nontrivial (LinearMap.range P) := Module.nontrivial_of_finrank_pos h
  obtain ⟨x, hx⟩ := exists_ne (0 : LinearMap.range P)
  have hxf : (x : M) ∈ fixedUpper (F := F) M := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact projector_zero_mem_fixed M ψ y
  letI : Nontrivial (fixedUpper (F := F) M) := ⟨⟨⟨x, hxf⟩, 0, by
    intro he
    apply hx
    apply Subtype.ext
    exact congrArg (fun z : fixedUpper (F := F) M => (z : M)) he⟩⟩
  obtain ⟨v, hv, hU, hD⟩ := exists_borel_eigenvector (F := F) M
  exact bound_of_borel_eigenvector M v hv hU hD

end Modules
end D6.WhittakerOrbit


/-! Own degree classification using Whittaker multiplicity and orbit spanning. -/
namespace D6.WhittakerDegrees
open D6.WhittakerProjector (SL2 R basisUpper projector)
open D6.WhittakerFourier (projectorMap)
open scoped Classical

section Modules
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (R F) M]
  [IsScalarTower ℂ (R F) M] [FiniteDimensional ℂ M]

/-- Nontrivial unipotent action forces the common nontrivial multiplicity to be one. -/
theorem common_rank_one [IsSimpleModule (R F) M]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hU : ∃ v : M, basisUpper (1 : F) • v ≠ v) :
    Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift 1))) = 1 := by
  have hle := D6.WhittakerDimensions.shift_rank_le_one M ψ hψ (1 : F) one_ne_zero
  have hne : Module.finrank ℂ (LinearMap.range
      (projectorMap M (ψ.mulShift 1))) ≠ 0 := by
    intro hzero
    have hd := D6.WhittakerDimensions.dimension_decomposition M ψ hψ
    rw [hzero, mul_zero, add_zero] at hd
    have htop : LinearMap.range (projectorMap M (ψ.mulShift 0)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hd.symm
    obtain ⟨v, hv⟩ := hU
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop v
    have hf := D6.WhittakerOrbit.projector_zero_mem_fixed M ψ w
    change ∀ t : F, basisUpper t • (projectorMap M (ψ.mulShift 0) w) =
      projectorMap M (ψ.mulShift 0) w at hf
    apply hv
    rw [← hw]
    exact hf 1
  omega

/-- Every simple module with nontrivial unipotent action has one of three degrees. -/
theorem degree_mem [IsSimpleModule (R F) M]
    (hU : ∃ v : M, basisUpper (1 : F) • v ≠ v) :
    Module.finrank ℂ M ∈
      ({Fintype.card F - 1, Fintype.card F, Fintype.card F + 1} : Finset ℕ) := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hd := D6.WhittakerDimensions.dimension_decomposition M ψ hψ
  rw [common_rank_one M ψ hψ hU, mul_one] at hd
  let a := Module.finrank ℂ (LinearMap.range (projectorMap M (ψ.mulShift 0)))
  change Module.finrank ℂ M = a + (Fintype.card F - 1) at hd
  by_cases ha : a = 0
  · simp only [ha, zero_add] at hd
    simp [hd]
  · have hb := D6.WhittakerOrbit.bound_of_trivial_rank_pos M ψ (Nat.pos_of_ne_zero ha)
    have hq : 0 < Fintype.card F := Fintype.card_pos
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end Modules

/-- Faithful complex irreducibles of SL2 over a characteristic-two finite field
have degree q-1, q or q+1. -/
theorem faithful_degree_mem {F : Type} [Field F] [Fintype F] [CharP F 2]
    (d : ℕ) (ρ : Representation ℂ (SL2 F) (Fin d → ℂ))
    [Representation.IsIrreducible ρ] (hker : ρ.ker = ⊥) :
    d ∈ ({Fintype.card F - 1, Fintype.card F, Fintype.card F + 1} : Finset ℕ) := by
  have hU : ∃ v : ρ.asModule, basisUpper (1 : F) • v ≠ v := by
    by_contra h
    push_neg at h
    have he : ρ (D6.PrincipalSeries.upper (1 : F)) = 1 := by
      apply LinearMap.ext
      intro v
      change ρ (D6.PrincipalSeries.upper (1 : F)) v = v
      have hh := congrArg ρ.asModuleEquiv (h (ρ.asModuleEquiv.symm v))
      simpa only [Representation.asModuleEquiv_map_smul, basisUpper,
        Representation.asAlgebraHom_of, LinearEquiv.apply_symm_apply] using hh
    have hg : D6.PrincipalSeries.upper (1 : F) ∈ ρ.ker := he
    rw [hker] at hg
    have hge := Subgroup.mem_bot.mp hg
    have h01 := congrArg (fun A : SL2 F => A 0 1) hge
    simpa [D6.PrincipalSeries.upper] using h01
  have hd := degree_mem ρ.asModule hU
  have hdim : Module.finrank ℂ ρ.asModule = d := by
    rw [ρ.asModuleEquiv.finrank_eq]
    simp
  simpa only [hdim] using hd

end D6.WhittakerDegrees


/-! Whole formal root refutation. Concatenate after all supporting components. -/
namespace D6.CodegreeRoot
open D6.FiniteCharacter (codegrees)
open scoped Classical

theorem disproof : ¬ (∃ (A B : ℕ),
    ∀ (G : Type) [Group G] [Finite G] (k : ℕ), 0 < k →
      (∀ p : ℕ, p.Prime → {q ∈ codegrees G | p ∣ q}.ncard ≤ k) →
        (codegrees G).ncard ≤ A * k ∧ (Nat.card G).primeFactors.card ≤ B * k) := by
  rintro ⟨A, B, h⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm, hN⟩ := D6.CodegreeFamily.sl2_primeFactors_unbounded (B * 4)
  let F := GaloisField 2 m
  letI : Fintype F := Fintype.ofFinite F
  let G := D6.WhittakerProjector.SL2 F
  have hcard : Nat.card F = 2 ^ m := GaloisField.card 2 m (by omega)
  have hfour : 4 ≤ Nat.card F := by
    rw [hcard]
    exact (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  letI : IsSimpleGroup G := D6.PSL2Elementary.simple_of_four_le_card F hfour
  let D : Finset ℕ := {Fintype.card F - 1, Fintype.card F, Fintype.card F + 1}
  have hdeg : ∀ d : ℕ, 0 < d → ∀ ρ : Representation ℂ G (Fin d → ℂ),
      Representation.IsIrreducible ρ → ρ.ker = ⊥ → d ∈ D := by
    intro d hd ρ hρ hk
    letI := hρ
    exact D6.WhittakerDegrees.faithful_degree_mem d ρ hk
  have hD : D.card ≤ 3 := by
    calc
      D.card ≤ ({Fintype.card F, Fintype.card F + 1} : Finset ℕ).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({Fintype.card F + 1} : Finset ℕ).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  have hcodes : (codegrees G).ncard ≤ 4 := by
    have hb := D6.FiniteCharacter.codegrees_ncard_le_of_faithful_degrees G D hdeg
    omega
  have hp (p : ℕ) (hpp : p.Prime) : {q ∈ codegrees G | p ∣ q}.ncard ≤ 4 := by
    exact (Set.ncard_le_ncard (by intro q hq; exact hq.1)
      (D6.FiniteCharacter.codegrees_finite G)).trans hcodes
  have hbound := (h G 4 (by decide) hp).2
  exact (not_lt_of_ge hbound) hN

end D6.CodegreeRoot

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2110_02654.main) :=
  D6.CodegreeRoot.disproof
