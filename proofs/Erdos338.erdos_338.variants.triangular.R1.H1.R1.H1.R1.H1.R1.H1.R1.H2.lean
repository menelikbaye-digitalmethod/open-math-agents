import OMAReductions.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Erdős Problem 338 triangular variant reduction step H2

Proof of `OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2` combining
coefficients, discriminant, averages, and class number steps.
-/


/- The ideal asymptotic for an imaginary quadratic field, the coefficients
of its Dedekind zeta function, and Dirichlet's hyperbola method.
The regulator is one and the unit torsion has order at least two. -/

namespace OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Finset Polynomial NumberField NumberField.InfinitePlace NumberField.Units Real Filter
open scoped NumberField Topology

theorem quad_irred {s:ℕ} (hs:0<s) : Irreducible (X^2+C (s:ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_pow_add_C]; decide)
  intro x hx
  simp only [IsRoot.def,eval_add,eval_pow,eval_X,eval_C] at hx
  have := Nat.cast_pos (α:=ℚ).mpr hs
  nlinarith [sq_nonneg x]

private theorem abs_det_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (M : Matrix ι ι ℝ) :
    |M.det|=1 := by rw [Matrix.det_isEmpty,abs_one]

private theorem factors (s:ℕ) (hs:0<s) [Fact (Irreducible (X^2+C (s:ℚ)))] :
    let K := AdjoinRoot (X^2+C (s:ℚ))
    nrRealPlaces K=0 ∧ nrComplexPlaces K=1 ∧ regulator K=1 ∧ 2≤torsionOrder K := by
  classical
  intro K
  let δ := AdjoinRoot.root (X^2+C (s:ℚ))
  have ds : δ^2=-(s:K) := by
    have h := AdjoinRoot.eval₂_root (X^2+C (s:ℚ))
    rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at h
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [δ,map_natCast] using h
  have nr : nrRealPlaces K=0 := by
    apply nrRealPlaces_eq_zero_iff.mpr
    constructor
    intro v
    apply not_isReal_iff_isComplex.mp
    intro hv
    let e := embedding_of_isReal hv
    have hh : (e δ)^2 = -(s:ℝ) := calc
      _ = e (δ^2) := (map_pow e δ 2).symm
      _ = e (-(s:K)) := congrArg e ds
      _ = _ := by rw [map_neg,map_natCast]
    have := (Nat.cast_pos (α:=ℝ)).mpr hs
    nlinarith [sq_nonneg (e δ)]
  have rank : Module.finrank ℚ K=2 := by
    let f : ℚ[X] := X^2+C (s:ℚ)
    have nz : f ≠ 0 := (quad_irred hs).ne_zero
    change Module.finrank ℚ (AdjoinRoot f)=2
    rw [(AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_add_C
  have card := card_add_two_mul_card_eq_rank (K:=K)
  have nc : nrComplexPlaces K=1 := by omega
  have one : Units.rank K=0 := by
    rw [Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,nr,nc]
  haveI : IsEmpty (Fin (Units.rank K)) := by rw [one]; infer_instance
  letI := (equivFinRank K).symm.isEmpty
  have reg : regulator K=1 := by rw [regulator_eq_det']; apply abs_det_empty
  have two := torsionOrder_pos K
  obtain ⟨j,hj⟩ := even_torsionOrder K
  exact ⟨nr,nc,reg,by omega⟩

-- Count ideals by norm via the quadratic Euler factors.
def H1 : Prop := ∀ s : ℕ, ∀ hs : 0<s, Squarefree s → s%8=3 →
  letI : Fact (Irreducible (X^2+C (s:ℚ))) := ⟨quad_irred hs⟩
  let K := AdjoinRoot (X^2+C (s:ℚ))
  ∀ n : ℕ, 0<n → (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I=n}:ℤ) =
    ∑ a∈n.divisors,jacobiSym a s

-- The integral basis of the maximal quadratic order has discriminant minus s.
def H2 : Prop := ∀ s : ℕ, ∀ hs : 0<s, Squarefree s → s%8=3 →
  letI : Fact (Irreducible (X^2+C (s:ℚ))) := ⟨quad_irred hs⟩
  let K := AdjoinRoot (X^2+C (s:ℚ))
  NumberField.discr K=-(s:ℤ)

-- Averaging the divisor convolution recovers L(1) by Dirichlet's hyperbola method.
def H3 : Prop := ∀ s:ℕ, 0<s → s%8=3 → ∀ L:ℝ,
  Tendsto (fun n:ℕ => ∑ a∈Icc 1 n,(jacobiSym a s:ℝ)/(a:ℝ)) atTop (𝓝 L) →
  Tendsto (fun n:ℕ => (∑ k∈Icc 1 n,∑ a∈k.divisors,(jacobiSym a s:ℝ))/(n:ℝ)) atTop (𝓝 L)

-- Gauss reduction counts ideal classes by reduced forms.
def H4 : Prop := ∀ s : ℕ, ∀ hs : 0<s, Squarefree s → s%8=3 →
  letI : Fact (Irreducible (X^2+C (s:ℚ))) := ⟨quad_irred hs⟩
  let K := AdjoinRoot (X^2+C (s:ℚ))
  classNumber K ≤ {v : ℤ×ℤ×ℤ | v.1>0 ∧ |v.2.1|≤v.1 ∧ v.1≤v.2.2 ∧ 4*v.1*v.2.2=(s:ℤ)+v.2.1^2}.ncard

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro coefficients discriminant averages classes s hs hsq hm L hlim
  letI : Fact (Irreducible (X^2+C (s:ℚ))) := ⟨quad_irred hs⟩
  let K := AdjoinRoot (X^2+C (s:ℚ))
  let a (n:ℕ) := (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I=n}:ℝ)
  have lim : Tendsto (fun n:ℕ => (∑ k∈Icc 1 n,a k)/(n:ℝ)) atTop (𝓝 L) := by
    refine (averages s hs hm L hlim).congr (fun n => ?_)
    congr 1
    apply sum_congr rfl
    intro k hk
    have eq := coefficients s hs hsq hm k (mem_Icc.mp hk).1
    dsimp only [a]
    exact_mod_cast eq.symm
  have hl := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg a lim
    (fun n => Nat.cast_nonneg _)
  have hr := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hfun : (fun s:ℝ => (s-1)*LSeries (fun n => (a n:ℂ)) s) =
      (fun s:ℝ => (s-1)*dedekindZeta K s) := by
    funext x
    simp only [dedekindZeta,a,Complex.ofReal_natCast]
  rw [hfun] at hl
  have eq : L=dedekindZeta_residue K := Complex.ofReal_injective (tendsto_nhds_unique hl hr)
  obtain ⟨r,c,reg,u⟩ := factors s hs
  have disc := discriminant s hs hsq hm
  have cl := classes s hs hsq hm
  change NumberField.discr K=-(s:ℤ) at disc
  change classNumber K ≤ {v : ℤ×ℤ×ℤ | v.1>0 ∧ |v.2.1|≤v.1 ∧ v.1≤v.2.2 ∧ 4*v.1*v.2.2=(s:ℤ)+v.2.1^2}.ncard at cl
  rw [eq,dedekindZeta_residue_def,r,c,reg,disc]
  have pos : 0 < (s:ℝ) := by exact_mod_cast hs
  have un : (2:ℝ)≤torsionOrder K := by exact_mod_cast u
  have sr := sqrt_pos.mpr pos
  simp only [pow_zero,pow_one,one_mul,mul_one,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_pos pos]
  have sqp := Real.sqrt_pos.mpr pos
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos (by positivity) sqp)]
  have v : ((classNumber K):ℝ) ≤ _ := Nat.cast_le.mpr cl
  calc _ = (π*(classNumber K))*2*sqrt (s:ℝ) := by ring
       _ ≤ _ := by rw [←mul_assoc]; gcongr

end OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

section Child1

/- Ideals of each norm in `ℚ(√-s)`, `s ≡ 3 (mod 8)` squarefree, counted by `∑_{d ∣ n} (d | s)`.
Each rational prime `p` splits (two primes of norm `p`, `(p | s) = 1`), is inert (one prime of
norm `p²`, `(p | s) = -1`) or ramifies (one prime of norm `p`, `p ∣ s`), read off from the
Kummer–Dedekind factorisation of the minimal polynomial of `(1 + √-s)/2` modulo `p`. The ideal
count and the divisor sum then obey the same recurrence in each prime power, and agree by strong
induction on `n`. -/

/- The `CN1.Foundations` block (integral basis, Kronecker character, Kummer–Dedekind splitting) is
taken from OeisA38552.starkHeegner_classNumberOne in this repository, adapted from
github.com/DrMurphyIsIn/tenth-discriminant (commit 9078b2bbf205e494b659035465b73e3451738463), vendored
CN1.* modules, (c) the tenth-discriminant authors (DrMurphyIsIn and contributors), Apache-2.0.
The ramified case, the prime shapes and the counting are new. -/

section
namespace CN1.Foundations
open NumberField Module Polynomial
def disc (m : ℕ) : ℕ := if m % 4 = 3 then m else 4 * m
variable {K : Type*} [Field K] [NumberField K]
noncomputable def omega (m : ℕ) (α : K) : K := if m % 4 = 3 then (1 + α) / 2 else α
lemma disc_of_three_mod_four {m : ℕ} (h : m % 4 = 3) : disc m = m := by simp [disc, h]
lemma disc_of_not_three_mod_four {m : ℕ} (h : m % 4 ≠ 3) : disc m = 4 * m := by simp [disc, h]
lemma squarefree_not_four_dvd {m : ℕ} (hm : Squarefree m) : ¬ 4 ∣ m := fun h ↦ by
  have := Nat.isUnit_iff.mp (hm 2 (by simpa using h))
  omega
lemma squarefree_mod_four_ne_zero {m : ℕ} (hm : Squarefree m) : m % 4 ≠ 0 :=
  fun h ↦ squarefree_not_four_dvd hm (Nat.dvd_of_mod_eq_zero h)
section FieldModel
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
include hα in
lemma alpha_ne_zero (hm : m ≠ 0) : α ≠ 0 := by
  rintro rfl
  have h : (m : K) = 0 := by rw [← neg_eq_zero, ← hα]; simp
  exact hm (by exact_mod_cast h)
include hα in
lemma linearIndependent_one_alpha (hm : m ≠ 0) : LinearIndependent ℚ ![(1 : K), α] := by
  rw [linearIndependent_fin2]
  refine ⟨by simpa using alpha_ne_zero hα hm, fun a ha ↦ ?_⟩
  change a • α = 1 at ha
  have h2 : ((a : K)) ^ 2 * α ^ 2 = 1 := by rw [← mul_pow, ← Rat.smul_def, ha, one_pow]
  rw [hα] at h2
  have h3 : ((a ^ 2 * (-(m : ℚ)) : ℚ) : K) = ((1 : ℚ) : K) := by push_cast; exact h2
  have h4 : a ^ 2 * (-(m : ℚ)) = 1 := Rat.cast_injective h3
  have h5 : (0 : ℚ) ≤ a ^ 2 := sq_nonneg a
  have h6 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  nlinarith
variable (hK : finrank ℚ K = 2) (hm : m ≠ 0)
include hα hK hm
noncomputable def qBasis : Basis (Fin 2) ℚ K :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_one_alpha hα hm) (by simp [hK])
lemma qBasis_zero : qBasis hα hK hm 0 = 1 := by simp [qBasis]
lemma qBasis_one : qBasis hα hK hm 1 = α := by simp [qBasis]
lemma qBasis_repr (x : K) (c : Fin 2 → ℚ) (h : x = (c 0 : K) + (c 1 : K) * α) :
    (qBasis hα hK hm).repr x = c := by
  conv_rhs => rw [← (qBasis hα hK hm).repr_sum_self c]
  congr 1
  rw [h, Fin.sum_univ_two, qBasis_zero, qBasis_one, Rat.smul_def, Rat.smul_def, mul_one]
theorem exists_rat_add_rat_mul_alpha (x : K) : ∃ a b : ℚ, x = (a : K) + (b : K) * α := by
  refine ⟨(qBasis hα hK hm).repr x 0, (qBasis hα hK hm).repr x 1, ?_⟩
  conv_lhs => rw [← (qBasis hα hK hm).sum_repr x]
  rw [Fin.sum_univ_two, qBasis_zero, qBasis_one, Rat.smul_def, Rat.smul_def, mul_one]
lemma leftMulMatrix_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.leftMulMatrix (qBasis hα hK hm) ((a : K) + (b : K) * α) =
      !![a, -(m : ℚ) * b; b, a] := by
  set B := qBasis hα hK hm with hB
  have h0 : B.repr (((a : K) + (b : K) * α) * B 0) = ![a, b] := by
    rw [hB, qBasis_zero, mul_one]
    exact qBasis_repr hα hK hm _ _ (by simp)
  have h1 : B.repr (((a : K) + (b : K) * α) * B 1) = ![-(m : ℚ) * b, a] := by
    rw [hB, qBasis_one]
    refine qBasis_repr hα hK hm _ _ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    linear_combination (b : K) * hα
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Algebra.leftMulMatrix_eq_repr_mul, h0, h1]
theorem trace_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.trace ℚ K ((a : K) + (b : K) * α) = 2 * a := by
  rw [Algebra.trace_eq_matrix_trace (qBasis hα hK hm),
    leftMulMatrix_rat_add_rat_mul_alpha hα hK hm, Matrix.trace_fin_two_of]
  ring
theorem norm_rat_add_rat_mul_alpha (a b : ℚ) :
    Algebra.norm ℚ ((a : K) + (b : K) * α) = a ^ 2 + m * b ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (qBasis hα hK hm),
    leftMulMatrix_rat_add_rat_mul_alpha hα hK hm, Matrix.det_fin_two_of]
  ring
end FieldModel
section RingOfIntegers
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
include hα in
theorem omega_isIntegral : IsIntegral ℤ (omega m α) := by
  unfold omega
  split_ifs with h3
  · obtain ⟨c, hc⟩ : (4 : ℤ) ∣ (m : ℤ) + 1 := by omega
    refine ⟨X ^ 2 - X + C c, by monicity!, ?_⟩
    have hcK : (c : K) * 4 = (m : K) + 1 := by exact_mod_cast (by linarith : (c : ℤ) * 4 = m + 1)
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, algebraMap_int_eq,
      Int.coe_castRingHom]
    linear_combination (1 / 4 : K) * hα + (1 / 4 : K) * hcK
  · exact IsIntegral.of_pow two_pos (hα ▸ (isIntegral_natCast m).neg)
lemma exists_int_eq_two_mul_of_sq {m : ℕ} (hm : Squarefree m) {b : ℚ} {k : ℤ}
    (h : (m : ℚ) * (2 * b) ^ 2 = k) : ∃ v : ℤ, (v : ℚ) = 2 * b := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne_zero
  have hint : IsIntegral ℤ ((m : ℚ) * (2 * b)) := by
    refine IsIntegral.of_pow two_pos ?_
    have : ((m : ℚ) * (2 * b)) ^ 2 = ((m * k : ℤ) : ℚ) := by
      push_cast; rw [← h]; ring
    rw [this]; exact isIntegral_intCast _
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  simp only [algebraMap_int_eq, Int.coe_castRingHom] at hw
  have hw2 : w ^ 2 = m * k := by
    have : ((w ^ 2 : ℤ) : ℚ) = ((m * k : ℤ) : ℚ) := by
      push_cast; rw [hw]; linear_combination (m : ℚ) * h
    exact_mod_cast this
  have hdvd : (m : ℤ) ∣ w :=
    ((Int.squarefree_natCast.mpr hm).dvd_pow_iff_dvd two_ne_zero).mp ⟨k, hw2⟩
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨v, mul_left_cancel₀ hm0 ?_⟩
  rw [← hw, hv]; push_cast; ring
lemma zmod_four_three (t v : ZMod 4) (h : t ^ 2 + 3 * v ^ 2 = 0) : 2 * (t - v) = 0 := by
  revert t v; decide
lemma zmod_four_one (t v : ZMod 4) (h : t ^ 2 + v ^ 2 = 0) : 2 * t = 0 ∧ 2 * v = 0 := by
  revert t v; decide
lemma zmod_four_two (t v : ZMod 4) (h : t ^ 2 + 2 * v ^ 2 = 0) : 2 * t = 0 ∧ 2 * v = 0 := by
  revert t v; decide
variable (hK : finrank ℚ K = 2) (hm : Squarefree m)
include hα hK hm in
theorem exists_int_add_int_mul_omega_of_isIntegral {x : K} (hx : IsIntegral ℤ x) :
    ∃ u v : ℤ, x = (u : K) + (v : K) * omega m α := by
  have hm0 := hm.ne_zero
  obtain ⟨a, b, rfl⟩ := exists_rat_add_rat_mul_alpha hα hK hm0 x
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm (K := ℚ) hx)
  rw [trace_rat_add_rat_mul_alpha hα hK hm0] at ht
  rw [norm_rat_add_rat_mul_alpha hα hK hm0] at hn
  simp only [algebraMap_int_eq, Int.coe_castRingHom] at ht hn
  obtain ⟨v, hv⟩ := exists_int_eq_two_mul_of_sq hm (b := b) (k := 4 * n - t ^ 2)
    (by push_cast; rw [hn, ht]; ring)
  have h4 : (4 : ℤ) ∣ t ^ 2 + m * v ^ 2 := by
    refine ⟨n, ?_⟩
    have : ((t ^ 2 + m * v ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast; rw [hv, ht, hn]; ring
    exact_mod_cast this
  have h4' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
  push_cast at h4'
  have ht' : (t : K) = 2 * (a : K) := by exact_mod_cast congrArg (Rat.cast (K := K)) ht
  have hv' : (v : K) = 2 * (b : K) := by exact_mod_cast congrArg (Rat.cast (K := K)) hv
  unfold omega
  split_ifs with h3
  · have hm4 : ((m : ℕ) : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, h3]; rfl
    rw [hm4] at h4'
    have key := zmod_four_three _ _ h4'
    have h2 : (2 : ℤ) ∣ t - v := by
      have : ((2 * (t - v) : ℤ) : ZMod 4) = 0 := by push_cast; exact key
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
      omega
    obtain ⟨u, hu⟩ := h2
    refine ⟨u, v, ?_⟩
    have hu' : (t : K) - (v : K) = 2 * (u : K) := by exact_mod_cast hu
    linear_combination (-1 / 2 : K) * ht' + (-α / 2) * hv' + (1 / 2 : K) * hu'
  · have h12 : m % 4 = 1 ∨ m % 4 = 2 := by have := squarefree_mod_four_ne_zero hm; omega
    have h2 : (2 : ℤ) ∣ t ∧ (2 : ℤ) ∣ v := by
      have key : 2 * (t : ZMod 4) = 0 ∧ 2 * (v : ZMod 4) = 0 := by
        rcases h12 with h1 | h1
        · have hm4 : ((m : ℕ) : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
          rw [hm4, one_mul] at h4'
          exact zmod_four_one _ _ h4'
        · have hm4 : ((m : ℕ) : ZMod 4) = 2 := by rw [← ZMod.natCast_mod, h1]; rfl
          rw [hm4] at h4'
          exact zmod_four_two _ _ h4'
      constructor
      · have : ((2 * t : ℤ) : ZMod 4) = 0 := by push_cast; exact key.1
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
        omega
      · have : ((2 * v : ℤ) : ZMod 4) = 0 := by push_cast; exact key.2
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp this
        omega
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := h2
    refine ⟨u, w, ?_⟩
    have hu' : (t : K) = 2 * (u : K) := by exact_mod_cast hu
    have hw' : (v : K) = 2 * (w : K) := by exact_mod_cast hw
    linear_combination (-1 / 2 : K) * ht' + (-α / 2) * hv' + (1 / 2 : K) * hu' + (α / 2) * hw'
noncomputable def omegaInt : 𝓞 K := ⟨omega m α, omega_isIntegral hα⟩
lemma coe_omegaInt : (omegaInt hα : K) = omega m α := rfl
lemma coe_int_add_int_mul_omegaInt (u v : ℤ) :
    (((u : 𝓞 K) + (v : 𝓞 K) * omegaInt hα : 𝓞 K) : K) = (u : K) + (v : K) * omega m α := by
  rw [RingOfIntegers.coe_eq_algebraMap]; simp [coe_omegaInt]
include hα hK hm in
theorem exists_int_add_int_mul_omegaInt (z : 𝓞 K) :
    ∃ u v : ℤ, z = (u : 𝓞 K) + (v : 𝓞 K) * omegaInt hα := by
  obtain ⟨u, v, h⟩ := exists_int_add_int_mul_omega_of_isIntegral hα hK hm z.isIntegral_coe
  exact ⟨u, v, RingOfIntegers.ext (by rw [coe_int_add_int_mul_omegaInt]; exact h)⟩
end RingOfIntegers
section NormForm
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K)) (hK : finrank ℚ K = 2) (hm0 : m ≠ 0)
end NormForm
section Units
variable {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K)) (hK : finrank ℚ K = 2) (hm : Squarefree m)
end Units
end CN1.Foundations
end

section
namespace CN1.Foundations
open ZMod
open DirichletCharacter (changeLevel changeLevel_eq_cast_of_dvd changeLevel_eq_cast_of_dvd')
section JacobiChar
lemma jacobiSym_val_eq (n : ℕ) [NeZero n] (a : ZMod n) (k : ℤ) (hk : (k : ZMod n) = a) :
    jacobiSym a.val n = jacobiSym k n := by
  apply jacobiSym.mod_left'
  rw [← ZMod.intCast_eq_intCast_iff']
  simp [hk]
noncomputable def jacobiChar (n : ℕ) [NeZero n] : DirichletCharacter ℂ n where
  toFun a := (jacobiSym a.val n : ℂ)
  map_one' := by
    show (jacobiSym (1 : ZMod n).val n : ℂ) = 1
    rw [jacobiSym_val_eq n 1 1 (by simp), jacobiSym.one_left]; simp
  map_mul' a b := by
    show (jacobiSym (a * b).val n : ℂ) = (jacobiSym a.val n : ℂ) * (jacobiSym b.val n : ℂ)
    rw [jacobiSym_val_eq n (a * b) (a.val * b.val) (by simp), jacobiSym.mul_left]
    push_cast; rfl
  map_nonunit' a ha := by
    show (jacobiSym a.val n : ℂ) = 0
    have hc : ¬ Nat.Coprime a.val n := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have : jacobiSym a.val n = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      exact hc
    rw [this]; simp
lemma jacobiChar_apply (n : ℕ) [NeZero n] (a : ZMod n) :
    jacobiChar n a = (jacobiSym a.val n : ℂ) := rfl
theorem jacobiChar_intCast (n : ℕ) [NeZero n] (k : ℤ) :
    jacobiChar n (k : ZMod n) = (jacobiSym k n : ℂ) := by
  rw [jacobiChar_apply, jacobiSym_val_eq n _ k rfl]
theorem jacobiChar_isQuadratic (n : ℕ) [NeZero n] : (jacobiChar n).IsQuadratic := by
  intro a
  rw [jacobiChar_apply]
  rcases jacobiSym.trichotomy a.val n with h | h | h <;> rw [h] <;> norm_num
end JacobiChar
noncomputable def chi4 : DirichletCharacter ℂ 4 := χ₄.ringHomComp (Int.castRingHom ℂ)
noncomputable def chi8 : DirichletCharacter ℂ 8 := χ₈.ringHomComp (Int.castRingHom ℂ)
noncomputable def chi8' : DirichletCharacter ℂ 8 := χ₈'.ringHomComp (Int.castRingHom ℂ)
lemma chi4_apply (a : ZMod 4) : chi4 a = (χ₄ a : ℂ) := rfl
lemma chi4_isQuadratic : chi4.IsQuadratic := isQuadratic_χ₄.comp _
lemma chi8_isQuadratic : chi8.IsQuadratic := isQuadratic_χ₈.comp _
lemma chi8'_isQuadratic : chi8'.IsQuadratic := isQuadratic_χ₈'.comp _
section Quadratic
variable {R : Type*} [CommRing R]
lemma isQuadratic_changeLevel {n N : ℕ} (h : n ∣ N) {ψ : DirichletCharacter R n}
    (hψ : ψ.IsQuadratic) : (changeLevel h ψ).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [changeLevel_eq_cast_of_dvd]
    exact hψ _
  · left; exact MulChar.map_nonunit _ ha
lemma isQuadratic_mul {M : Type*} [CommMonoid M] {χ ψ : MulChar M R}
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) : (χ * ψ).IsQuadratic := by
  intro a
  rw [MulChar.mul_apply]
  rcases hχ a with h | h | h <;> rcases hψ a with h' | h' | h' <;> simp [h, h']
lemma isQuadratic_one {M : Type*} [CommMonoid M] [Nontrivial R] :
    (1 : MulChar M R).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · right; left; exact MulChar.one_apply ha
  · left; exact MulChar.map_nonunit _ ha
end Quadratic
section Kronecker
variable {m : ℕ}
lemma four_dvd_disc (h3 : m % 4 ≠ 3) : 4 ∣ disc m := by
  rw [disc_of_not_three_mod_four h3]; exact dvd_mul_right 4 m
lemma dvd_disc (h3 : m % 4 ≠ 3) : m ∣ disc m := by
  rw [disc_of_not_three_mod_four h3]; exact dvd_mul_left m 4
lemma eight_dvd_disc (h3 : m % 4 ≠ 3) (h2 : m % 2 = 0) : 8 ∣ disc m := by
  rw [disc_of_not_three_mod_four h3]; exact ⟨m / 2, by omega⟩
lemma half_dvd_disc (h3 : m % 4 ≠ 3) (h2 : m % 2 = 0) : m / 2 ∣ disc m := by
  rw [disc_of_not_three_mod_four h3]; exact ⟨8, by omega⟩
noncomputable def kroneckerChar (m : ℕ) : DirichletCharacter ℂ (disc m) :=
  if h0 : m = 0 then 1
  else if h3 : m % 4 = 3 then
    changeLevel (dvd_of_eq (disc_of_three_mod_four h3).symm) (@jacobiChar m ⟨h0⟩)
  else if h2 : m % 2 = 1 then
    changeLevel (four_dvd_disc h3) chi4 * changeLevel (dvd_disc h3) (@jacobiChar m ⟨h0⟩)
  else
    changeLevel (eight_dvd_disc h3 (by omega)) (if m / 2 % 4 = 1 then chi8' else chi8) *
      changeLevel (half_dvd_disc h3 (by omega)) (@jacobiChar (m / 2) ⟨by omega⟩)
theorem kroneckerChar_apply_of_three_mod_four (h3 : m % 4 = 3) {a : ℤ}
    (ha : IsCoprime a (disc m)) : kroneckerChar m (a : ZMod (disc m)) = (jacobiSym a m : ℂ) := by
  have h0 : m ≠ 0 := by omega
  simp only [kroneckerChar, h0, h3, ↓reduceDIte]
  rw [changeLevel_eq_cast_of_dvd' _ _ ha, jacobiChar_intCast]
theorem kroneckerChar_apply_of_one_mod_four (h1 : m % 4 = 1) {a : ℤ}
    (ha : IsCoprime a (disc m)) :
    kroneckerChar m (a : ZMod (disc m)) = (χ₄ a : ℂ) * (jacobiSym a m : ℂ) := by
  have h0 : m ≠ 0 := by omega
  have h3 : m % 4 ≠ 3 := by omega
  have h2 : m % 2 = 1 := by omega
  simp only [kroneckerChar, h0, h3, h2, ↓reduceDIte]
  rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ ha, changeLevel_eq_cast_of_dvd' _ _ ha,
    jacobiChar_intCast, chi4_apply]
theorem kroneckerChar_apply_of_two_mod_four (h2 : m % 4 = 2) {a : ℤ}
    (ha : IsCoprime a (disc m)) :
    kroneckerChar m (a : ZMod (disc m)) =
      (if m / 2 % 4 = 1 then (χ₈' a : ℂ) else (χ₈ a : ℂ)) * (jacobiSym a (m / 2) : ℂ) := by
  have h0 : m ≠ 0 := by omega
  have h3 : m % 4 ≠ 3 := by omega
  have h2' : ¬ m % 2 = 1 := by omega
  simp only [kroneckerChar, h0, h3, h2', ↓reduceDIte]
  rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ ha, changeLevel_eq_cast_of_dvd' _ _ ha,
    jacobiChar_intCast]
  split_ifs <;> rfl
theorem kroneckerChar_isQuadratic (m : ℕ) : (kroneckerChar m).IsQuadratic := by
  by_cases h0 : m = 0
  · simp only [kroneckerChar, h0, ↓reduceDIte]
    exact isQuadratic_one
  have : NeZero m := ⟨h0⟩
  by_cases h3 : m % 4 = 3
  · simp only [kroneckerChar, h0, h3, ↓reduceDIte]
    exact isQuadratic_changeLevel _ (jacobiChar_isQuadratic m)
  by_cases h2 : m % 2 = 1
  · simp only [kroneckerChar, h0, h3, h2, ↓reduceDIte]
    exact isQuadratic_mul (isQuadratic_changeLevel _ chi4_isQuadratic)
      (isQuadratic_changeLevel _ (jacobiChar_isQuadratic m))
  · have : NeZero (m / 2) := ⟨by omega⟩
    simp only [kroneckerChar, h0, h3, h2, ↓reduceDIte]
    refine isQuadratic_mul (isQuadratic_changeLevel _ ?_)
      (isQuadratic_changeLevel _ (jacobiChar_isQuadratic (m / 2)))
    split_ifs
    · exact chi8'_isQuadratic
    · exact chi8_isQuadratic
lemma squarefree_mod_four_cases (hm : Squarefree m) : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
  have := squarefree_mod_four_ne_zero hm; omega
section Values
variable {p : ℕ} [hp : Fact p.Prime]
lemma jacobiSym_eq_legendreSym_neg_of_three_mod_four (h3 : m % 4 = 3) (hp2 : p ≠ 2) :
    jacobiSym p m = legendreSym p (-(m : ℤ)) := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  rw [legendreSym.at_neg hp2, jacobiSym.legendreSym.to_jacobiSym]
  rcases Nat.odd_mod_four_iff.mp hpodd with h1 | h1
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 (Nat.odd_iff.mpr (by omega)),
      χ₄_nat_one_mod_four h1, one_mul]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h1 h3, χ₄_nat_three_mod_four h1,
      neg_one_mul]
lemma chi4_mul_jacobiSym_eq_legendreSym_neg_of_one_mod_four (h1 : m % 4 = 1) (hp2 : p ≠ 2) :
    χ₄ p * jacobiSym p m = legendreSym p (-(m : ℤ)) := by
  have hpodd : _root_.Odd p := hp.out.odd_of_ne_two hp2
  rw [legendreSym.at_neg hp2, jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four' hpodd h1]
lemma chi8_mul_jacobiSym_eq_legendreSym_neg_of_two_mod_four (h2 : m % 4 = 2) (hp2 : p ≠ 2) :
    (if m / 2 % 4 = 1 then χ₈' p else χ₈ p) * jacobiSym p (m / 2) = legendreSym p (-(m : ℤ)) := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hm : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by push_cast; omega
  have hm'odd : _root_.Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  rw [hm, neg_mul_eq_neg_mul, legendreSym.mul, legendreSym.at_neg_two hp2,
    jacobiSym.legendreSym.to_jacobiSym]
  have hm' : m / 2 % 4 = 1 ∨ m / 2 % 4 = 3 := by omega
  rcases hm' with h | h
  · rw [if_pos h, jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hpodd) h]
  · rw [if_neg (by omega)]
    have h8 : χ₈' (p : ZMod 8) = χ₄ (p : ZMod 4) * χ₈ (p : ZMod 8) := by
      have := χ₈'_int_eq_χ₄_mul_χ₈ (p : ℤ)
      simpa using this
    rw [h8]
    rcases Nat.odd_mod_four_iff.mp hpodd with h1 | h1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hm'odd, χ₄_nat_one_mod_four h1, one_mul]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h1 h, χ₄_nat_three_mod_four h1]
      ring
theorem kroneckerChar_apply_prime_of_ne_two (hm : Squarefree m) (hp2 : p ≠ 2)
    (hpd : ¬ p ∣ disc m) :
    kroneckerChar m (p : ZMod (disc m)) = (legendreSym p (-(m : ℤ)) : ℂ) := by
  have hcop : IsCoprime (p : ℤ) (disc m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpd)
  rw [← Int.cast_natCast (R := ZMod (disc m))]
  rcases squarefree_mod_four_cases hm with h1 | h2 | h3
  · rw [kroneckerChar_apply_of_one_mod_four h1 hcop,
      ← chi4_mul_jacobiSym_eq_legendreSym_neg_of_one_mod_four h1 hp2]
    push_cast
    try rfl
  · rw [kroneckerChar_apply_of_two_mod_four h2 hcop,
      ← chi8_mul_jacobiSym_eq_legendreSym_neg_of_two_mod_four h2 hp2]
    split_ifs <;> push_cast <;> try rfl
  · rw [kroneckerChar_apply_of_three_mod_four h3 hcop,
      ← jacobiSym_eq_legendreSym_neg_of_three_mod_four h3 hp2]
theorem kroneckerChar_apply_two (h3 : m % 4 = 3) :
    kroneckerChar m (2 : ZMod (disc m)) = (χ₈ (m : ZMod 8) : ℂ) := by
  have hodd : _root_.Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : IsCoprime (2 : ℤ) (disc m : ℤ) := by
    rw [disc_of_three_mod_four h3]
    have : IsCoprime ((2 : ℕ) : ℤ) (m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hodd)
    exact_mod_cast this
  have hcast : (2 : ZMod (disc m)) = ((2 : ℤ) : ZMod (disc m)) := by simp
  rw [hcast, kroneckerChar_apply_of_three_mod_four h3 hcop, jacobiSym.at_two hodd]
lemma neg_natCast_ne_zero_of_not_dvd_disc (hpd : ¬ p ∣ disc m) : (-(m : ZMod p)) ≠ 0 := by
  rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  refine hpd (h.trans ?_)
  unfold disc; split_ifs
  · exact dvd_rfl
  · exact dvd_mul_left m 4
theorem kroneckerChar_apply_prime_eq_one_iff (hm : Squarefree m) (hp2 : p ≠ 2)
    (hpd : ¬ p ∣ disc m) :
    kroneckerChar m (p : ZMod (disc m)) = 1 ↔ IsSquare (-(m : ZMod p)) := by
  rw [kroneckerChar_apply_prime_of_ne_two hm hp2 hpd]
  have hne : ((-(m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast; exact neg_natCast_ne_zero_of_not_dvd_disc hpd
  have := legendreSym.eq_one_iff p hne
  push_cast at this
  rw [← this]
  norm_cast
end Values
end Kronecker
end CN1.Foundations
end

section
namespace CN1.Foundations
open NumberField Polynomial Ideal
def bInt (m : ℕ) : ℤ := if m % 4 = 3 then -1 else 0
def cInt (m : ℕ) : ℤ := if m % 4 = 3 then ((m + 1) / 4 : ℕ) else m
theorem bInt_sq_sub_four_mul_cInt (m : ℕ) : bInt m ^ 2 - 4 * cInt m = -(disc m : ℤ) := by
  unfold bInt cInt disc
  split_ifs with h3
  · obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
    have hc' : ((m + 1) / 4 : ℕ) = c := by omega
    rw [hc']
    have : (m : ℤ) + 1 = 4 * c := by exact_mod_cast hc
    linear_combination this
  · push_cast; ring
section Setup
variable {K : Type*} [Field K] [NumberField K] {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
  (hK : Module.finrank ℚ K = 2) (hm : Squarefree m)
include hα hK hm in
theorem adjoin_omegaInt_eq_top : Algebra.adjoin ℤ {omegaInt hα} = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨u, v, rfl⟩ := exists_int_add_int_mul_omegaInt hα hK hm z
  exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ u)
    (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ v) (Algebra.self_mem_adjoin_singleton ℤ _))
include hα hK hm in
theorem exponent_omegaInt_eq_one : RingOfIntegers.exponent (omegaInt hα) = 1 :=
  RingOfIntegers.exponent_eq_one_iff.mpr (adjoin_omegaInt_eq_top hα hK hm)
include hα hK hm in
theorem not_dvd_exponent_omegaInt (p : ℕ) [hp : Fact p.Prime] :
    ¬ p ∣ RingOfIntegers.exponent (omegaInt hα) := by
  rw [exponent_omegaInt_eq_one hα hK hm]; exact hp.out.not_dvd_one
include hα in
theorem minpoly_rat_omega (hm0 : m ≠ 0) :
    minpoly ℚ (omega m α) = X ^ 2 + C (bInt m : ℚ) * X + C (cInt m : ℚ) := by
  have hmpos : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X ^ 2 + C (bInt m : ℚ) * X + C (cInt m : ℚ)).natDegree = 2 := by
        compute_degree!
      rw [hdeg]; decide
    · intro x hx
      rw [IsRoot.def, eval_add, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C] at hx
      unfold bInt cInt at hx
      split_ifs at hx with h3
      · obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
        have hc' : ((m + 1) / 4 : ℕ) = c := by omega
        rw [hc'] at hx
        push_cast at hx
        have hcq : (m : ℚ) + 1 = 4 * c := by exact_mod_cast hc
        nlinarith [sq_nonneg (2 * x - 1)]
      · push_cast at hx
        nlinarith [sq_nonneg x]
  · rw [map_add, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C, eq_ratCast, eq_ratCast]
    unfold omega bInt cInt
    split_ifs with h3
    · obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
      have hc' : ((m + 1) / 4 : ℕ) = c := by omega
      rw [hc']
      push_cast
      have hcK : (m : K) + 1 = 4 * c := by exact_mod_cast hc
      linear_combination (1 / 4 : K) * hα + (-1 / 4 : K) * hcK
    · push_cast
      linear_combination hα
  · monicity!
include hα in
theorem minpoly_int_omegaInt (hm0 : m ≠ 0) :
    minpoly ℤ (omegaInt hα) = X ^ 2 + C (bInt m) * X + C (cInt m) := by
  rw [← RingOfIntegers.minpoly_coe, coe_omegaInt]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← algebraMap_int_eq, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (omega_isIntegral hα),
    minpoly_rat_omega hα hm0]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
section Prime
variable (p : ℕ) [hp : Fact p.Prime]
include hα in
theorem minpoly_omegaInt_map (hm0 : m ≠ 0) :
    (minpoly ℤ (omegaInt hα)).map (Int.castRingHom (ZMod p)) =
      X ^ 2 + C (bInt m : ZMod p) * X + C (cInt m : ZMod p) := by
  rw [minpoly_int_omegaInt hα hm0]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
lemma quad_eq_mul_of_root (b c r : ZMod p) (hr : r ^ 2 + b * r + c = 0) :
    X ^ 2 + C b * X + C c = (X - C r) * (X - C (-b - r)) := by
  have hc : c = -(r ^ 2) - b * r := by linear_combination hr
  rw [hc]
  simp only [map_sub, map_neg, map_mul, map_pow]
  ring
lemma natDegree_quad (b c : ZMod p) : (X ^ 2 + C b * X + C c).natDegree = 2 := by
  compute_degree!
lemma monic_quad (b c : ZMod p) : (X ^ 2 + C b * X + C c).Monic := by
  monicity!
lemma irreducible_quad_of_no_root (b c : ZMod p) (h : ∀ x : ZMod p, x ^ 2 + b * x + c ≠ 0) :
    Irreducible (X ^ 2 + C b * X + C c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quad]; decide
  · intro x hx
    apply h x
    rw [IsRoot.def, eval_add, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C] at hx
    exact hx
include hα hK hm in
theorem monicFactorsMod_of_root {r : ZMod p} (hr : r ^ 2 + (bInt m : ZMod p) * r + cInt m = 0) :
    RingOfIntegers.monicFactorsMod (omegaInt hα) p =
      {X - C r, X - C (-(bInt m : ZMod p) - r)} := by
  unfold RingOfIntegers.monicFactorsMod
  rw [minpoly_omegaInt_map hα p hm.ne_zero, quad_eq_mul_of_root p _ _ r hr,
    UniqueFactorizationMonoid.normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self, (monic_X_sub_C _).normalize_eq_self,
    Multiset.singleton_add, Multiset.toFinset_cons, Multiset.toFinset_singleton]
include hα hK hm in
theorem monicFactorsMod_of_no_root
    (h : ∀ x : ZMod p, x ^ 2 + (bInt m : ZMod p) * x + cInt m ≠ 0) :
    RingOfIntegers.monicFactorsMod (omegaInt hα) p =
      {X ^ 2 + C (bInt m : ZMod p) * X + C (cInt m : ZMod p)} := by
  unfold RingOfIntegers.monicFactorsMod
  rw [minpoly_omegaInt_map hα p hm.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_quad_of_no_root p _ _ h),
    (monic_quad p _ _).normalize_eq_self, Multiset.toFinset_singleton]
include hα hK hm in
theorem ncard_primesOver_eq_card_monicFactorsMod :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard =
      (RingOfIntegers.monicFactorsMod (omegaInt hα) p).card := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_omegaInt hα hK hm p)),
    Nat.card_eq_finsetCard]
include hα hK hm in
theorem inertiaDeg_eq_natDegree {P : Ideal (𝓞 K)} (hP : P ∈ primesOver (span {(p : ℤ)}) (𝓞 K)) :
    P.inertiaDeg ℤ =
      ((Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_omegaInt hα hK hm p) ⟨P, hP⟩ :
        (ZMod p)[X])).natDegree := by
  set e := Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_omegaInt hα hK hm p)
  have := Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (not_dvd_exponent_omegaInt hα hK hm p) (e ⟨P, hP⟩).2
  rwa [Subtype.coe_eta, e.symm_apply_apply] at this
lemma root_ne_other_root (hpd : ¬ p ∣ disc m) {r : ZMod p}
    (hr : r ^ 2 + (bInt m : ZMod p) * r + cInt m = 0) : r ≠ -(bInt m : ZMod p) - r := by
  intro heq
  apply hpd
  rw [← ZMod.natCast_eq_zero_iff]
  have hdisc : (bInt m : ZMod p) ^ 2 - 4 * (cInt m : ZMod p) = -(disc m : ZMod p) := by
    exact_mod_cast congrArg (Int.cast (R := ZMod p)) (bInt_sq_sub_four_mul_cInt m)
  linear_combination hdisc + (-(2 * r + (bInt m : ZMod p))) * heq + 4 * hr
lemma two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
theorem exists_root_iff_isSquare (hp2 : p ≠ 2) :
    (∃ x : ZMod p, x ^ 2 + (bInt m : ZMod p) * x + cInt m = 0) ↔ IsSquare (-(m : ZMod p)) := by
  have h2 := two_ne_zero_of_ne_two p hp2
  unfold bInt cInt
  split_ifs with h3
  · obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
    have hc' : ((m + 1) / 4 : ℕ) = c := by omega
    rw [hc']
    push_cast
    have hc4 : (m : ZMod p) + 1 = 4 * c := by
      have := congrArg (Nat.cast (R := ZMod p)) hc
      push_cast at this
      exact this
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨2 * x - 1, by linear_combination (-4 : ZMod p) * hx + (-1 : ZMod p) * hc4⟩
    · rintro ⟨y, hy⟩
      refine ⟨(y + 1) * 2⁻¹, ?_⟩
      have hi : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      have h4 : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      have key : (4 : ZMod p) * (((y + 1) * 2⁻¹) ^ 2 + -1 * ((y + 1) * 2⁻¹) + c) = 0 := by
        linear_combination ((y + 1) ^ 2 * (2 * 2⁻¹ + 1)) * hi + (-2 * (y + 1)) * hi
          + (-1 : ZMod p) * hy + (-1 : ZMod p) * hc4
      exact (mul_eq_zero.mp key).resolve_left h4
  · push_cast
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by linear_combination -hx⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by linear_combination -hy⟩
theorem exists_root_two_iff (h3 : m % 4 = 3) :
    (∃ x : ZMod 2, x ^ 2 + (bInt m : ZMod 2) * x + cInt m = 0) ↔ m % 8 = 7 := by
  unfold bInt cInt
  rw [if_pos h3, if_pos h3]
  obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
  have hc' : ((m + 1) / 4 : ℕ) = c := by omega
  rw [hc']
  have key : ∀ c' : ZMod 2, (∃ x : ZMod 2, x ^ 2 + ((-1 : ℤ) : ZMod 2) * x + ((c' : ZMod 2)) = 0) ↔
      c' = 0 := by decide
  rw [show ((c : ℤ) : ZMod 2) = ((c : ℕ) : ZMod 2) from Int.cast_natCast c, key,
    ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
  omega
include hm in
theorem kroneckerChar_eq_one_iff_exists_root (hpd : ¬ p ∣ disc m) :
    kroneckerChar m (p : ZMod (disc m)) = 1 ↔
      ∃ x : ZMod p, x ^ 2 + (bInt m : ZMod p) * x + cInt m = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have h3 : m % 4 = 3 := by
      by_contra h3
      exact hpd (by rw [disc_of_not_three_mod_four h3]; exact ⟨2 * m, by ring⟩)
    rw [exists_root_two_iff h3, show ((2 : ℕ) : ZMod (disc m)) = 2 from Nat.cast_ofNat,
      kroneckerChar_apply_two h3, ZMod.χ₈_nat_eq_if_mod_eight]
    have h8 : m % 8 = 3 ∨ m % 8 = 7 := by omega
    rcases h8 with h | h
    · rw [if_neg (by omega), if_neg (by omega)]
      norm_num
      omega
    · rw [if_neg (by omega), if_pos (by omega)]
      norm_num
      exact h
  · rw [kroneckerChar_apply_prime_eq_one_iff hm hp2 hpd, exists_root_iff_isSquare p hp2]
theorem kroneckerChar_eq_one_or_neg_one (hpd : ¬ p ∣ disc m) :
    kroneckerChar m (p : ZMod (disc m)) = 1 ∨ kroneckerChar m (p : ZMod (disc m)) = -1 := by
  have hcop : IsCoprime (p : ℤ) (disc m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpd)
  have hne : kroneckerChar m (p : ZMod (disc m)) ≠ 0 := by
    rw [← Int.cast_natCast (R := ZMod (disc m))]
    exact (DirichletCharacter.apply_ne_zero_iff _ _).mpr hcop
  rcases kroneckerChar_isQuadratic m (p : ZMod (disc m)) with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h
include hα hK hm in
theorem ncard_primesOver_eq_two_of_kroneckerChar_eq_one (hpd : ¬ p ∣ disc m)
    (h1 : kroneckerChar m (p : ZMod (disc m)) = 1) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 2 ∧
      ∀ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), P.inertiaDeg ℤ = 1 := by
  obtain ⟨r, hr⟩ := (kroneckerChar_eq_one_iff_exists_root hm p hpd).mp h1
  have hF := monicFactorsMod_of_root hα hK hm p hr
  have hne : X - C r ≠ X - C (-(bInt m : ZMod p) - r) := by
    intro h
    exact root_ne_other_root p hpd hr (C_inj.mp (sub_right_injective h))
  constructor
  · rw [ncard_primesOver_eq_card_monicFactorsMod hα hK hm p, hF]
    exact Finset.card_pair_eq_two_iff.mpr hne
  · intro P hP
    rw [inertiaDeg_eq_natDegree hα hK hm p hP]
    have hmem := (Finset.ext_iff.mp hF _).mp
      (Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_omegaInt hα hK hm p) ⟨P, hP⟩).2
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> rw [h, natDegree_X_sub_C]
include hα hK hm in
theorem ncard_primesOver_eq_one_of_kroneckerChar_eq_neg_one (hpd : ¬ p ∣ disc m)
    (h1 : kroneckerChar m (p : ZMod (disc m)) = -1) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 1 ∧
      ∀ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), P.inertiaDeg ℤ = 2 := by
  have hno : ∀ x : ZMod p, x ^ 2 + (bInt m : ZMod p) * x + cInt m ≠ 0 := by
    intro x hx
    have := (kroneckerChar_eq_one_iff_exists_root hm p hpd).mpr ⟨x, hx⟩
    rw [h1] at this
    norm_num at this
  have hF := monicFactorsMod_of_no_root hα hK hm p hno
  constructor
  · rw [ncard_primesOver_eq_card_monicFactorsMod hα hK hm p, hF, Finset.card_singleton]
  · intro P hP
    rw [inertiaDeg_eq_natDegree hα hK hm p hP]
    have hmem := (Finset.ext_iff.mp hF _).mp
      (Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_omegaInt hα hK hm p) ⟨P, hP⟩).2
    rw [Finset.mem_singleton] at hmem
    rw [hmem, natDegree_quad]
end Prime
end Setup
end CN1.Foundations
end

/- Counting ideals by norm from the shape of the primes above each rational prime: a split prime
gives `a(n) = 2 a(n/p) - a(n/p²)`, an inert one `a(n) = a(n/p²)`, a ramified one `a(n) = a(n/p)`,
and `∑_{d ∣ n} χ d` obeys the same recurrences. -/

namespace H1Work
open NumberField Ideal

variable (K : Type*) [Field K] [NumberField K]

noncomputable def cnt (n : ℕ) : ℕ := {I : Ideal (𝓞 K) | absNorm I = n}.ncard

/-- Two distinct primes of norm `p` above `p`. -/
def Split (p : ℕ) : Prop := ∃ P Q : Ideal (𝓞 K), P ≠ ⊥ ∧ Q ≠ ⊥ ∧ absNorm P = p ∧ absNorm Q = p ∧
  (∀ I : Ideal (𝓞 K), P ∣ I → Q ∣ I → P * Q ∣ I) ∧
  (∀ I : Ideal (𝓞 K), I ≠ ⊥ → p ∣ absNorm I → P ∣ I ∨ Q ∣ I)

/-- A single prime above `p`, of norm `q`. -/
def One (p q : ℕ) : Prop := ∃ P : Ideal (𝓞 K), P ≠ ⊥ ∧ absNorm P = q ∧
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → p ∣ absNorm I → P ∣ I

variable {K}

theorem fin (n : ℕ) : {I : Ideal (𝓞 K) | absNorm I = n}.Finite := finite_setOfPred_absNorm_eq n

theorem cnt_eq (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // absNorm I = n} = cnt K n := by
  rw [cnt, ← Nat.card_coe_set_eq]; rfl

theorem cnt_one : cnt K 1 = 1 := by
  have : {I : Ideal (𝓞 K) | absNorm I = 1} = {⊤} := by
    ext I; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, absNorm_eq_one_iff]
  rw [cnt, this, Set.ncard_singleton]

theorem ne_bot_of_norm {I : Ideal (𝓞 K)} {n : ℕ} (hn : 0 < n) (h : absNorm I = n) : I ≠ ⊥ := by
  intro hI; rw [hI, absNorm_bot] at h; omega

theorem cnt_dvd (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (n : ℕ) (hd : absNorm J ∣ n) :
    {I : Ideal (𝓞 K) | absNorm I = n ∧ J ∣ I}.ncard = cnt K (n / absNorm J) := by
  have hJn : 0 < absNorm J := Nat.pos_of_ne_zero (by rwa [Ne, absNorm_eq_zero_iff])
  have himg : {I : Ideal (𝓞 K) | absNorm I = n ∧ J ∣ I} =
      (J * ·) '' {I | absNorm I = n / absNorm J} := by
    ext I
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hI, ⟨I', rfl⟩⟩
      refine ⟨I', ?_, rfl⟩
      rw [map_mul] at hI
      rw [← hI, Nat.mul_div_cancel_left _ hJn]
    · rintro ⟨I', hI', rfl⟩
      refine ⟨?_, dvd_mul_right J I'⟩
      rw [map_mul, hI', Nat.mul_div_cancel' hd]
  rw [himg, Set.ncard_image_of_injective _ (fun a b h => mul_left_cancel₀ hJ h), cnt]

theorem cnt_not_dvd (J : Ideal (𝓞 K)) (n : ℕ) (hd : ¬ absNorm J ∣ n) :
    {I : Ideal (𝓞 K) | absNorm I = n ∧ J ∣ I} = ∅ := by
  ext I
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl ⟨I', rfl⟩
  exact hd (by rw [map_mul]; exact dvd_mul_right _ _)

theorem cnt_dvd' (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (n : ℕ) :
    {I : Ideal (𝓞 K) | absNorm I = n ∧ J ∣ I}.ncard =
      if absNorm J ∣ n then cnt K (n / absNorm J) else 0 := by
  split_ifs with hd
  · exact cnt_dvd J hJ n hd
  · rw [cnt_not_dvd J n hd, Set.ncard_empty]

theorem one_rec {p q : ℕ} (h : One K p q) (n : ℕ) (hn : 0 < n) (hp : p ∣ n) :
    cnt K n = if q ∣ n then cnt K (n / q) else 0 := by
  obtain ⟨P, hP, hPq, hdiv⟩ := h
  have : {I : Ideal (𝓞 K) | absNorm I = n} = {I : Ideal (𝓞 K) | absNorm I = n ∧ P ∣ I} := by
    ext I
    simp only [Set.mem_setOf_eq]
    exact ⟨fun hI => ⟨hI, hdiv I (ne_bot_of_norm hn hI) (hI ▸ hp)⟩, fun h => h.1⟩
  rw [cnt, this, cnt_dvd' P hP, hPq]

theorem split_rec {p : ℕ} (h : Split K p) (n : ℕ) (hn : 0 < n) (hp : p ∣ n) :
    cnt K n + (if p * p ∣ n then cnt K (n / (p * p)) else 0) = 2 * cnt K (n / p) := by
  obtain ⟨P, Q, hP, hQ, hPn, hQn, hPQ, hdiv⟩ := h
  have hPQ0 : P * Q ≠ ⊥ := mul_ne_zero hP hQ
  set A := {I : Ideal (𝓞 K) | absNorm I = n ∧ P ∣ I}
  set B := {I : Ideal (𝓞 K) | absNorm I = n ∧ Q ∣ I}
  have hU : A ∪ B = {I : Ideal (𝓞 K) | absNorm I = n} := by
    ext I
    simp only [A, B, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hI
      rcases hdiv I (ne_bot_of_norm hn hI) (hI ▸ hp) with h | h
      · exact Or.inl ⟨hI, h⟩
      · exact Or.inr ⟨hI, h⟩
  have hI : A ∩ B = {I : Ideal (𝓞 K) | absNorm I = n ∧ P * Q ∣ I} := by
    ext I
    simp only [A, B, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩; exact ⟨h1, hPQ I h2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, (dvd_mul_right P Q).trans h2⟩, ⟨h1, (dvd_mul_left Q P).trans h2⟩⟩
  have key := Set.ncard_union_add_ncard_inter A B ((fin n).subset fun I h => h.1)
    ((fin n).subset fun I h => h.1)
  rw [hU, hI] at key
  have hA : A.ncard = cnt K (n / p) := by rw [cnt_dvd P hP n (hPn ▸ hp), hPn]
  have hB : B.ncard = cnt K (n / p) := by rw [cnt_dvd Q hQ n (hQn ▸ hp), hQn]
  rw [cnt_dvd' _ hPQ0, map_mul, hPn, hQn, hA, hB] at key
  rw [cnt]; omega

/- The divisor sums. -/

section Sums
variable (χ : ℕ → ℤ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (h1 : χ 1 = 1)
include hmul h1

theorem chi_pow (p j : ℕ) : χ (p ^ j) = χ p ^ j := by
  induction j with
  | zero => simp [h1]
  | succ j ih => rw [pow_succ, hmul, ih, pow_succ]

theorem sum_pow_mul (p : ℕ) (hp : p.Prime) (e m : ℕ) (hpm : ¬ p ∣ m) :
    ∑ d ∈ (p ^ e * m).divisors, χ d = (∑ j ∈ Finset.range (e + 1), χ p ^ j) * ∑ d ∈ m.divisors, χ d := by
  let χA : ArithmeticFunction ℤ := ⟨fun d => if d = 0 then 0 else χ d, by simp⟩
  have hχA : χA.IsMultiplicative := by
    refine ⟨by simp [χA, h1], fun {a b} _ => ?_⟩
    by_cases ha : a = 0
    · simp [χA, ha]
    by_cases hb : b = 0
    · simp [χA, hb]
    simp [χA, ha, hb, hmul]
  have hf := ArithmeticFunction.isMultiplicative_zeta.natCast.mul hχA
  have hval : ∀ x, ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * χA) x = ∑ d ∈ x.divisors, χ d := by
    intro x
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [χA, this]
  have hcop : (p ^ e).Coprime m := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  rw [← hval, hf.map_mul_of_coprime hcop, hval, hval, Nat.sum_divisors_prime_pow hp]
  congr 1
  exact Finset.sum_congr rfl fun j _ => chi_pow χ hmul h1 p j

end Sums

/- The count. -/

theorem count (χ : ℕ → ℤ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (h1 : χ 1 = 1)
    (hdata : ∀ p, p.Prime →
      (χ p = 1 ∧ Split K p) ∨ (χ p = -1 ∧ One K p (p * p)) ∨ (χ p = 0 ∧ One K p p)) :
    ∀ n, 0 < n → (cnt K n : ℤ) = ∑ d ∈ n.divisors, χ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases hn1 : n = 1
  · subst hn1; simp [cnt_one, h1]
  obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p ∣ n := ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hp0 := hp.pos
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    rcases e with _ | k
    · simp at hpn; exact absurd hpn hpm
    · exact ⟨k, rfl⟩
  have hS := sum_pow_mul χ hmul h1 p hp
  have hd1 : p ^ (k + 1) * m / p = p ^ k * m :=
    Nat.div_eq_of_eq_mul_left hp0 (by ring)
  have hpos1 : 0 < p ^ k * m := Nat.mul_pos (Nat.pow_pos (n := k) hp0) hm
  have hlt1 : p ^ k * m < p ^ (k + 1) * m := by
    have h := Nat.mul_lt_mul_of_pos_left hp.one_lt hpos1
    calc _ = p ^ k * m * 1 := by ring
      _ < _ := h
      _ = _ := by ring
  have ih1 := ih _ hlt1 hpos1
  rw [hS k m hpm] at ih1
  rw [hS (k + 1) m hpm]
  -- whether p² divides n
  have hpp : p * p ∣ p ^ (k + 1) * m ↔ 1 ≤ k := by
    constructor
    · intro h
      by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [zero_add, pow_one] at h
      exact hpm ((Nat.mul_dvd_mul_iff_left hp0).1 h)
    · intro hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨p ^ j * m, by ring⟩
  rcases hdata p hp with ⟨hχ, hsp⟩ | ⟨hχ, hin⟩ | ⟨hχ, hra⟩
  · have hr := split_rec hsp _ hn (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)
    rw [hd1] at hr
    rw [hχ] at ih1 ⊢
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at ih1 ⊢
    rcases k with _ | j
    · have : ¬ p * p ∣ p ^ (0 + 1) * m := fun h => absurd ((hpp).1 h) (by omega)
      rw [if_neg this] at hr
      simp only [zero_add, pow_zero, one_mul] at ih1 hr ⊢
      have := congrArg (fun x : ℕ => (x : ℤ)) hr
      push_cast at this
      push_cast at ih1 ⊢

      linarith
    · rw [if_pos ((hpp).2 (by omega))] at hr
      have hd2 : p ^ (j + 1 + 1) * m / (p * p) = p ^ j * m :=
        Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp0 hp0) (by ring)
      rw [hd2] at hr
      have hlt2 : p ^ j * m < p ^ (j + 1 + 1) * m := by
        have : p ^ j * m < p ^ (j + 1) * m := by
          have h := Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos (Nat.pow_pos (n := j) hp0) hm)
          calc _ = p ^ j * m * 1 := by ring
            _ < _ := h
            _ = _ := by ring
        exact this.trans hlt1
      have ih2 := ih _ hlt2 (Nat.mul_pos (Nat.pow_pos (n := j) hp0) hm)
      rw [hS j m hpm, hχ] at ih2
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at ih2
      have := congrArg (fun x : ℕ => (x : ℤ)) hr
      push_cast at this ih1 ih2 ⊢
      linear_combination this - ih2 + 2 * ih1
  · have hr := one_rec hin _ hn (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)
    rw [hχ] at ih1 ⊢
    rcases k with _ | j
    · have : ¬ p * p ∣ p ^ (0 + 1) * m := fun h => absurd ((hpp).1 h) (by omega)
      rw [if_neg this] at hr
      rw [hr]; simp [Finset.sum_range_succ]
    · rw [if_pos ((hpp).2 (by omega))] at hr
      have hd2 : p ^ (j + 1 + 1) * m / (p * p) = p ^ j * m :=
        Nat.div_eq_of_eq_mul_left (Nat.mul_pos hp0 hp0) (by ring)
      rw [hd2] at hr
      have hlt2 : p ^ j * m < p ^ (j + 1 + 1) * m := by
        have : p ^ j * m < p ^ (j + 1) * m := by
          have h := Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos (Nat.pow_pos (n := j) hp0) hm)
          calc _ = p ^ j * m * 1 := by ring
            _ < _ := h
            _ = _ := by ring
        exact this.trans hlt1
      have ih2 := ih _ hlt2 (Nat.mul_pos (Nat.pow_pos (n := j) hp0) hm)
      rw [hS j m hpm, hχ] at ih2
      rw [hr, ih2, Finset.sum_range_succ _ (j + 1 + 1), Finset.sum_range_succ _ (j + 1)]
      ring_nf
  · have hr := one_rec hra _ hn (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)
    rw [if_pos (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m), hd1] at hr
    rw [hχ] at ih1 ⊢
    rw [hr, ih1, Finset.sum_range_succ _ (k + 1)]
    simp

/- The shapes from the primes over `p`. -/

section Primes

theorem exists_over (p : ℕ) [hp : Fact p.Prime] (I : Ideal (𝓞 K)) (hI : p ∣ absNorm I) :
    ∃ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), P ∣ I := by
  obtain ⟨P, hPm, hPu, hPI⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp.out I hI
  exact ⟨P, ⟨hPm.isPrime, ⟨hPu.symm⟩⟩, hPI⟩

theorem norm_over (p : ℕ) [hp : Fact p.Prime] {P : Ideal (𝓞 K)}
    (hP : P ∈ primesOver (span {(p : ℤ)}) (𝓞 K)) : absNorm P = p ^ P.inertiaDeg ℤ := by
  haveI := hP.1; haveI := hP.2
  exact (pow_inertiaDeg p P).symm

theorem one_of (p : ℕ) [hp : Fact p.Prime] (f : ℕ)
    (h1 : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 1)
    (hf : ∀ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), P.inertiaDeg ℤ = f) : One K p (p ^ f) := by
  obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp h1
  have hPm : P ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by rw [hP]; rfl
  have hn : absNorm P = p ^ f := by rw [norm_over p hPm, hf P hPm]
  refine ⟨P, ne_bot_of_norm (pow_pos hp.out.pos f) hn, hn, fun I _ hpI => ?_⟩
  obtain ⟨Q, hQ, hQI⟩ := exists_over p I hpI
  rw [hP, Set.mem_singleton_iff] at hQ
  exact hQ ▸ hQI

theorem split_of (p : ℕ) [hp : Fact p.Prime]
    (h2 : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 2)
    (hf : ∀ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), P.inertiaDeg ℤ = 1) : Split K p := by
  obtain ⟨P, Q, hPQ, hS⟩ := Set.ncard_eq_two.mp h2
  have hPm : P ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by rw [hS]; simp
  have hQm : Q ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := by rw [hS]; simp
  have nP : absNorm P = p := by rw [norm_over p hPm, hf P hPm, pow_one]
  have nQ : absNorm Q = p := by rw [norm_over p hQm, hf Q hQm, pow_one]
  have hPb := ne_bot_of_norm hp.out.pos nP
  have hQb := ne_bot_of_norm hp.out.pos nQ
  refine ⟨P, Q, hPb, hQb, nP, nQ, fun I hPI hQI => ?_, fun I _ hpI => ?_⟩
  · haveI : P.IsMaximal := hPm.1.isMaximal hPb
    haveI : Q.IsMaximal := hQm.1.isMaximal hQb
    have hcop : P ⊔ Q = ⊤ := Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› hPQ
    rw [Ideal.dvd_iff_le] at hPI hQI ⊢
    rw [Ideal.mul_eq_inf_of_coprime hcop]
    exact le_inf hPI hQI
  · obtain ⟨R, hR, hRI⟩ := exists_over p I hpI
    rw [hS] at hR
    rcases hR with rfl | hR
    · exact Or.inl hRI
    · rw [Set.mem_singleton_iff] at hR; subst hR; exact Or.inr hRI

end Primes

end H1Work


section
namespace CN1.Foundations
open NumberField Polynomial Ideal
section Setup
variable {K : Type*} [Field K] [NumberField K] {m : ℕ} {α : K} (hα : α ^ 2 = -(m : K))
  (hK : Module.finrank ℚ K = 2) (hm : Squarefree m)
section Prime
variable (p : ℕ) [hp : Fact p.Prime]
include hα hK hm in
theorem monicFactorsMod_of_double {r : ZMod p}
    (hr : r ^ 2 + (bInt m : ZMod p) * r + cInt m = 0) (hrr : -(bInt m : ZMod p) - r = r) :
    RingOfIntegers.monicFactorsMod (omegaInt hα) p = {X - C r} := by
  unfold RingOfIntegers.monicFactorsMod
  rw [minpoly_omegaInt_map hα p hm.ne_zero, quad_eq_mul_of_root p _ _ r hr, hrr,
    UniqueFactorizationMonoid.normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self, Multiset.singleton_add, Multiset.toFinset_cons,
    Multiset.toFinset_singleton, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
include hα hK hm in
/-- A prime dividing `m ≡ 3 (mod 4)` has one prime above it, of inertia degree one. -/
theorem ram_data (h3 : m % 4 = 3) (hpm : p ∣ m) :
    (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 1 ∧
      ∀ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K), P.inertiaDeg ℤ = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_ne_zero_of_ne_two p hp2
  have hi : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
  obtain ⟨c, hc⟩ : (4 : ℕ) ∣ m + 1 := by omega
  have hc' : ((m + 1) / 4 : ℕ) = c := by omega
  have hc4 : (m : ZMod p) + 1 = 4 * c := by
    have := congrArg (Nat.cast (R := ZMod p)) hc
    push_cast at this
    exact this
  have hb : (bInt m : ZMod p) = -1 := by simp [bInt, h3]
  have hcc : (cInt m : ZMod p) = c := by simp [cInt, h3, hc']
  set r : ZMod p := 2⁻¹
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hr : r ^ 2 + (bInt m : ZMod p) * r + cInt m = 0 := by
    rw [hb, hcc]
    have key : (4 : ZMod p) * (r ^ 2 + -1 * r + c) = 0 := by
      linear_combination (2 * r - 1) * hi - hc4 + hm0
    exact (mul_eq_zero.mp key).resolve_left h4
  have hrr : -(bInt m : ZMod p) - r = r := by
    rw [hb]; linear_combination -hi
  have hF := monicFactorsMod_of_double hα hK hm p hr hrr
  constructor
  · rw [ncard_primesOver_eq_card_monicFactorsMod hα hK hm p, hF, Finset.card_singleton]
  · intro P hP
    rw [inertiaDeg_eq_natDegree hα hK hm p hP]
    have hmem := (Finset.ext_iff.mp hF _).mp
      (Ideal.primesOverSpanEquivMonicFactorsMod (not_dvd_exponent_omegaInt hα hK hm p) ⟨P, hP⟩).2
    rw [Finset.mem_singleton] at hmem
    rw [hmem, natDegree_X_sub_C]
end Prime

include hα hK hm in
/-- The prime data for the Jacobi character `d ↦ (d | m)`, `m ≡ 3 (mod 4)` squarefree. -/
theorem jacobi_data (h3 : m % 4 = 3) (p : ℕ) (hpp : p.Prime) :
    (jacobiSym (p : ℤ) m = 1 ∧ H1Work.Split K p) ∨
      (jacobiSym (p : ℤ) m = -1 ∧ H1Work.One K p (p * p)) ∨
      (jacobiSym (p : ℤ) m = 0 ∧ H1Work.One K p p) := by
  haveI : Fact p.Prime := ⟨hpp⟩
  by_cases hpm : p ∣ m
  · right; right
    refine ⟨jacobiSym.eq_zero_iff.mpr ⟨hm.ne_zero, ?_⟩, ?_⟩
    · rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left hpm]; exact hpp.ne_one
    · obtain ⟨h1, hf⟩ := ram_data hα hK hm p h3 hpm
      simpa using H1Work.one_of p 1 h1 hf
  · have hpd : ¬ p ∣ disc m := by rwa [disc_of_three_mod_four h3]
    have hcop : IsCoprime (p : ℤ) (disc m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpd)
    have hk := kroneckerChar_apply_of_three_mod_four h3 hcop
    rw [Int.cast_natCast] at hk
    rcases kroneckerChar_eq_one_or_neg_one p hpd with h | h
    · left
      refine ⟨by rw [h] at hk; exact_mod_cast hk.symm, ?_⟩
      obtain ⟨h2, hf⟩ := ncard_primesOver_eq_two_of_kroneckerChar_eq_one hα hK hm p hpd h
      exact H1Work.split_of p h2 hf
    · right; left
      refine ⟨by rw [h] at hk; exact_mod_cast hk.symm, ?_⟩
      obtain ⟨h2, hf⟩ := ncard_primesOver_eq_one_of_kroneckerChar_eq_neg_one hα hK hm p hpd h
      simpa [sq] using H1Work.one_of p 2 h2 hf

include hα hK hm in
theorem ideal_count (h3 : m % 4 = 3) (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℤ) = ∑ a ∈ n.divisors, jacobiSym a m := by
  rw [H1Work.cnt_eq]
  exact H1Work.count (fun d : ℕ => jacobiSym (d : ℤ) m)
    (fun a b => by push_cast; exact jacobiSym.mul_left _ _ _)
    (by simpa using jacobiSym.one_left m)
    (fun p hp => jacobi_data hα hK hm h3 p hp) n hn
end Setup
end CN1.Foundations
end

open Polynomial NumberField Module in
lemma step_H1 :
    OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro s hs hsq h8
  letI : Fact (Irreducible (X^2+C (s:ℚ))) :=
    ⟨OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.quad_irred hs⟩
  let K := AdjoinRoot (X^2+C (s:ℚ))
  let δ : K := AdjoinRoot.root (X^2+C (s:ℚ))
  have ds : δ^2=-(s:K) := by
    have h := AdjoinRoot.eval₂_root (X^2+C (s:ℚ))
    rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at h
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [δ,map_natCast] using h
  have rank : finrank ℚ K=2 := by
    let f : ℚ[X] := X^2+C (s:ℚ)
    have nz : f ≠ 0 :=
      (OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.quad_irred hs).ne_zero
    change finrank ℚ (AdjoinRoot f)=2
    rw [(AdjoinRoot.powerBasis nz).finrank,AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_add_C
  exact CN1.Foundations.ideal_count ds rank hsq (by omega)
end Child1

section Child2

-- Step Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @JamesSlash
-- The ring of integers of Q(sqrt(-s)) for squarefree s = 3 mod 4 is Z[(1+sqrt(-s))/2], of discriminant -s.
-- Ported (Apache-2.0) from CBirkbeck/AINTLIB, BernoulliRegular/ImaginaryQuadratic/Foundations.lean
-- (discr_Kminus_natAbs_eq, stated there for primes p = 3 mod 4), generalized here to squarefree s.

open Polynomial NumberField

namespace Disc338

variable (s : ℕ) [Fact (Irreducible (X ^ 2 + C (s : ℚ)))]

theorem poly_monic : (X ^ 2 + C (s : ℚ)).Monic := monic_X_pow_add_C _ (by norm_num)

theorem poly_natDegree : (X ^ 2 + C (s : ℚ)).natDegree = 2 := natDegree_X_pow_add_C

abbrev Kq : Type := AdjoinRoot (X ^ 2 + C (s : ℚ))

theorem finrank_K : Module.finrank ℚ (Kq s) = 2 := by
  rw [(AdjoinRoot.powerBasis (poly_monic s).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    poly_natDegree]

noncomputable abbrev rt : Kq s := AdjoinRoot.root (X ^ 2 + C (s : ℚ))

theorem rt_sq : rt s ^ 2 = -(s : Kq s) := by
  have h1 : (X ^ 2 + C (s : ℚ)).eval₂ (AdjoinRoot.of (X ^ 2 + C (s : ℚ))) (rt s) = 0 :=
    AdjoinRoot.eval₂_root _
  rw [eval₂_add, eval₂_X_pow, eval₂_C] at h1
  have h2 : (AdjoinRoot.of (X ^ 2 + C (s : ℚ))) (s : ℚ) = (s : Kq s) := map_natCast _ s
  linear_combination h1 - h2

noncomputable def al : Kq s := (1 + rt s) / 2

theorem two_al_sub_one : 2 * al s - 1 = rt s := by
  unfold al
  rw [mul_div_cancel₀ _ two_ne_zero]
  ring

theorem al_rel (h3 : s % 4 = 3) : al s ^ 2 - al s + (((s + 1) / 4 : ℕ) : Kq s) = 0 := by
  have h1 : (2 * al s - 1) ^ 2 = rt s ^ 2 := by rw [two_al_sub_one]
  rw [rt_sq] at h1
  have hc : ((((s + 1) / 4 : ℕ) : Kq s)) * 4 = (s : Kq s) + 1 := by
    have : ((s + 1) / 4) * 4 = s + 1 := Nat.div_mul_cancel (by omega)
    exact_mod_cast this
  have h4 : (4 : Kq s) ≠ 0 := by
    have : (4 : ℚ) ≠ 0 := by norm_num
    exact_mod_cast this
  have key : 4 * (al s ^ 2 - al s + (((s + 1) / 4 : ℕ) : Kq s)) = 0 := by
    linear_combination h1 + hc
  exact (mul_eq_zero.mp key).resolve_left h4

theorem al_int (h3 : s % 4 = 3) : IsIntegral ℤ (al s) := by
  refine ⟨X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℤ), ?_, ?_⟩
  · have heq : (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℤ) : ℤ[X]) =
        X ^ 2 - (X - C (((s + 1) / 4 : ℕ) : ℤ)) := by ring
    rw [heq]
    exact monic_X_pow_sub (by rw [degree_X_sub_C]; decide)
  · change aeval (al s) (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℤ)) = 0
    rw [map_add, map_sub, map_pow, aeval_X, aeval_C]
    have h := al_rel s h3
    convert h using 3
    rw [map_natCast]

theorem al_int_rat (h3 : s % 4 = 3) : IsIntegral ℚ (al s) := (al_int s h3).tower_top

theorem adjoin_al : Algebra.adjoin ℚ ({al s} : Set (Kq s)) = ⊤ := by
  apply top_le_iff.mp
  calc (⊤ : Subalgebra ℚ (Kq s))
      = Algebra.adjoin ℚ ({rt s} : Set (Kq s)) := AdjoinRoot.adjoinRoot_eq_top.symm
    _ ≤ Algebra.adjoin ℚ ({al s} : Set (Kq s)) := by
        refine Algebra.adjoin_le ?_
        rintro _ rfl
        have hα := Algebra.self_mem_adjoin_singleton ℚ (al s)
        rw [show rt s = 2 * al s - 1 from (two_al_sub_one s).symm]
        exact sub_mem (mul_mem (Subalgebra.natCast_mem _ 2) hα) (one_mem _)

noncomputable def apb (h3 : s % 4 = 3) : PowerBasis ℚ (Kq s) :=
  PowerBasis.ofAdjoinEqTop (al_int_rat s h3) (adjoin_al s)

theorem apb_gen (h3 : s % 4 = 3) : (apb s h3).gen = al s := rfl

theorem apb_dim (h3 : s % 4 = 3) : (apb s h3).dim = 2 := by
  have h1 : Module.finrank ℚ (Kq s) = (apb s h3).dim := (apb s h3).finrank
  rw [finrank_K] at h1
  exact h1.symm

theorem al_minpoly (h3 : s % 4 = 3) :
    minpoly ℚ (al s) = X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) := by
  have hq_eq : (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) : ℚ[X]) =
      X ^ 2 - (X - C (((s + 1) / 4 : ℕ) : ℚ)) := by ring
  have hq_monic : (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) : ℚ[X]).Monic := by
    rw [hq_eq]; exact monic_X_pow_sub (by rw [degree_X_sub_C]; decide)
  have hq_aeval : aeval (al s) (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) : ℚ[X]) = 0 := by
    rw [map_add, map_sub, map_pow, aeval_X, aeval_C]
    have h := al_rel s h3
    simpa using h
  have hq_natDeg : (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) : ℚ[X]).natDegree = 2 := by
    rw [hq_eq, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_X_sub_C_le _) (by decide)
  have hmp_natDeg : (minpoly ℚ (al s)).natDegree = 2 := by
    have h1 : (apb s h3).dim = (minpoly ℚ (al s)).natDegree :=
      PowerBasis.ofAdjoinEqTop_dim _ _
    rw [apb_dim] at h1
    exact h1.symm
  have hmp_monic : (minpoly ℚ (al s)).Monic := minpoly.monic (al_int_rat s h3)
  obtain ⟨c, hc⟩ := minpoly.dvd ℚ (al s) hq_aeval
  have hc_monic : c.Monic := Monic.of_mul_monic_left hmp_monic (hc ▸ hq_monic)
  have hsum : (minpoly ℚ (al s)).natDegree + c.natDegree = 2 := by
    rw [← natDegree_mul hmp_monic.ne_zero hc_monic.ne_zero, ← hc, hq_natDeg]
  have hc_deg : c.natDegree = 0 := by omega
  have hc_eq : c = 1 := hc_monic.natDegree_eq_zero.mp hc_deg
  rw [hc, hc_eq, mul_one]

theorem rt_minpoly : minpoly ℚ (rt s) = X ^ 2 + C (s : ℚ) := by
  have h := AdjoinRoot.minpoly_root (f := X ^ 2 + C (s : ℚ)) (poly_monic s).ne_zero
  rw [(poly_monic s).leadingCoeff, inv_one, C_1, mul_one] at h
  exact h

theorem norm_rt : Algebra.norm ℚ (rt s) = (s : ℚ) := by
  have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (AdjoinRoot.powerBasis (poly_monic s).ne_zero)
  have h2 := AdjoinRoot.minpoly_root (f := X ^ 2 + C (s : ℚ)) (poly_monic s).ne_zero
  rw [(poly_monic s).leadingCoeff, inv_one, C_1, mul_one] at h2
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim, poly_natDegree] at h1
  erw [h2] at h1
  have h3 : ((-1 : ℚ) ^ 2 * (X ^ 2 + C (s : ℚ)).coeff 0) = (s : ℚ) := by
    simp [coeff_add, coeff_X_pow]
  exact h1.trans h3

theorem discr_apb (h3 : s % 4 = 3) : Algebra.discr ℚ (apb s h3).basis = -(s : ℚ) := by
  rw [Algebra.discr_powerBasis_eq_norm ℚ (apb s h3), finrank_K]
  have hmp : minpoly ℚ (apb s h3).gen = X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) := by
    rw [apb_gen]; exact al_minpoly s h3
  rw [hmp]
  have hderiv : derivative (X ^ 2 - X + C (((s + 1) / 4 : ℕ) : ℚ) : ℚ[X]) = 2 * X - 1 := by
    simp [derivative_add, derivative_sub, derivative_X]
    ring
  rw [hderiv, map_sub, map_mul, map_ofNat, aeval_X, map_one, apb_gen,
    two_al_sub_one, norm_rt]
  norm_num

theorem discr_K (hsq : Squarefree s) (h3 : s % 4 = 3) :
    NumberField.discr (Kq s) = -(s : ℤ) := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 (Kq s))) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 (Kq s)),
      NumberField.RingOfIntegers.rank, finrank_K]
  let pb := apb s h3
  have hdim : pb.dim = 2 := apb_dim s h3
  let e : Fin 2 ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 (Kq s)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let pbBas : Module.Basis (Fin 2) ℚ (Kq s) := pb.basis.reindex (finCongr hdim)
  let iB : Module.Basis (Fin 2) ℚ (Kq s) := (NumberField.integralBasis (Kq s)).reindex e.symm
  have h_pbBas_disc : Algebra.discr ℚ pbBas = -(s : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
    exact discr_apb s h3
  have h_iB_disc : Algebra.discr ℚ iB = (NumberField.discr (Kq s) : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have h_pbBas_int : ∀ j : Fin 2, IsIntegral ℤ (pbBas j) := fun j ↦ by
    have : pbBas j = pb.basis ((finCongr hdim).symm j) := by simp [pbBas]
    rw [this, pb.basis_eq_pow]
    exact (al_int s h3).pow _
  let pbLift : Fin 2 → 𝓞 (Kq s) := fun j ↦ ⟨pbBas j, h_pbBas_int j⟩
  let P_int : Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦
    (NumberField.RingOfIntegers.basis (Kq s)).repr (pbLift j) (e i)
  have h_toMatrix_eq : iB.toMatrix pbBas = P_int.map (algebraMap ℤ ℚ) := by
    ext i j
    change iB.repr (pbBas j) i = _
    rw [show iB = (NumberField.integralBasis (Kq s)).reindex e.symm from rfl,
      Module.Basis.repr_reindex_apply, Equiv.symm_symm]
    have h : (pbBas j : Kq s) = (algebraMap (𝓞 (Kq s)) (Kq s)) (pbLift j) := rfl
    rw [h, NumberField.integralBasis_repr_apply]
    rfl
  have h_vecMul : Matrix.vecMul (iB : Fin 2 → Kq s)
      ((P_int.map (algebraMap ℤ ℚ)).map (algebraMap ℚ (Kq s))) =
      (pbBas : Fin 2 → Kq s) := by
    funext j
    change ∑ i, (iB i : Kq s) * (algebraMap ℚ (Kq s)) ((P_int.map (algebraMap ℤ ℚ)) i j) =
      pbBas j
    have h_entry : ∀ i, (P_int.map (algebraMap ℤ ℚ)) i j = iB.repr (pbBas j) i := by
      intro i
      have := congrFun (congrFun h_toMatrix_eq.symm i) j
      change _ = iB.toMatrix pbBas i j
      exact this
    conv_lhs => rw [show (fun i ↦ (iB i : Kq s) *
      (algebraMap ℚ (Kq s)) ((P_int.map (algebraMap ℤ ℚ)) i j)) =
      (fun i ↦ (iB i : Kq s) * (algebraMap ℚ (Kq s)) (iB.repr (pbBas j) i)) from by
      funext i; rw [h_entry]]
    conv_rhs => rw [← iB.sum_repr (pbBas j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, mul_comm]
    all_goals rfl
  have h_discr_eq : Algebra.discr ℚ pbBas =
      (P_int.map (algebraMap ℤ ℚ)).det ^ 2 * Algebra.discr ℚ iB := by
    rw [← h_vecMul]
    exact Algebra.discr_of_matrix_vecMul _ _
  have h_det_map : (P_int.map (algebraMap ℤ ℚ)).det = (P_int.det : ℚ) := by
    have := RingHom.map_det (Int.castRingHom ℚ) P_int
    change _ = (Int.castRingHom ℚ) P_int.det
    rw [this]
    rfl
  rw [h_pbBas_disc, h_iB_disc, h_det_map] at h_discr_eq
  have h_cast_eq : -(s : ℤ) = P_int.det ^ 2 * NumberField.discr (Kq s) := by
    exact_mod_cast h_discr_eq
  have h_abs : P_int.det.natAbs ^ 2 * (NumberField.discr (Kq s)).natAbs = s := by
    have h_prod_na : (P_int.det ^ 2 * NumberField.discr (Kq s)).natAbs = s := by
      rw [← h_cast_eq]; simp
    rw [Int.natAbs_mul, Int.natAbs_pow] at h_prod_na
    exact h_prod_na
  have h_unit : IsUnit P_int.det.natAbs := hsq _ ⟨(NumberField.discr (Kq s)).natAbs, by
    rw [← sq]; exact h_abs.symm⟩
  have h1 : P_int.det.natAbs = 1 := Nat.isUnit_iff.mp h_unit
  have h2 : P_int.det ^ 2 = 1 := by
    rw [← Int.natAbs_sq, h1]; norm_num
  rw [h2, one_mul] at h_cast_eq
  exact h_cast_eq.symm

end Disc338

lemma step_H2 : OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro s hs hsq hm
  letI : Fact (Irreducible (X ^ 2 + C (s : ℚ))) := ⟨OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.quad_irred hs⟩
  exact Disc338.discr_K s hsq (by omega)
end Child2

section Child3

/-
# Step H3 of the reduction Erdos338.erdos_338.variants.triangular.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1

For s with s mod 8 = 3 the Jacobi symbol a to (a | s) is periodic with period s and its sum over a
full period vanishes (multiplication by 2 permutes the residues and (2 | s) = -1). Hence its running
sums are bounded by s. Writing the divisor sum up to n as the sum over a of (a | s) times n / a,
we split at a cutoff Y: the terms with a at most Y differ from n times (a | s) / a by at most Y in
total, and the tail is bounded by Abel summation by 4 s n / (Y + 1). So the average of the divisor
sums minus the sum of (a | s) / a for a up to n tends to zero, which gives the claimed limit.
Only Mathlib and the definition of the step are used.
-/
namespace OMA.Helpers
open Finset Filter
open scoped Topology

theorem jac_two (s : ℕ) (h8 : s % 8 = 3) : jacobiSym 2 s = -1 := by
  have hodd : Odd s := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : s % 2 = 1 := by omega
  simp [h2, h8]

theorem period_sum (s : ℕ) (hs : 0 < s) (h8 : s % 8 = 3) :
    ∑ i ∈ range s, jacobiSym (i:ℤ) s = 0 := by
  set k := (s+1)/2 with hk
  have hk2 : 2 * k = s + 1 := by omega
  have perm : ∑ i ∈ range s, jacobiSym ((2*i : ℕ):ℤ) s = ∑ i ∈ range s, jacobiSym (i:ℤ) s := by
    apply Finset.sum_nbij' (fun i => 2*i % s) (fun i => k*i % s)
    · intro a _; exact mem_range.mpr (Nat.mod_lt _ hs)
    · intro a _; exact mem_range.mpr (Nat.mod_lt _ hs)
    · intro a ha
      replace ha := mem_range.mp ha
      have h1 : k * (2 * a % s) ≡ k * (2 * a) [MOD s] := Nat.ModEq.mul_left k (Nat.mod_modEq _ _)
      have h2 : k * (2 * a) = s * a + a := by rw [← mul_assoc, mul_comm k 2, hk2]; ring
      have h3 : k * (2 * a % s) % s = a % s := by
        rw [h1, h2]; simp
      rw [h3, Nat.mod_eq_of_lt ha]
    · intro a ha
      replace ha := mem_range.mp ha
      have h1 : 2 * (k * a % s) ≡ 2 * (k * a) [MOD s] := Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
      have h2 : 2 * (k * a) = s * a + a := by rw [← mul_assoc, hk2]; ring
      have h3 : 2 * (k * a % s) % s = a % s := by
        rw [h1, h2]; simp
      rw [h3, Nat.mod_eq_of_lt ha]
    · intro a _
      apply jacobiSym.mod_left'
      push_cast
      rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  have neg : ∑ i ∈ range s, jacobiSym ((2*i : ℕ):ℤ) s = - ∑ i ∈ range s, jacobiSym (i:ℤ) s := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    rw [jacobiSym.mul_left, jac_two s h8]
    ring
  rw [perm] at neg
  linarith

theorem seg_bound (s : ℕ) (hs : 0 < s) (h8 : s % 8 = 3) (t : ℕ) :
    |∑ i ∈ range t, (jacobiSym (i:ℤ) s : ℝ)| ≤ s := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < s
    · calc |∑ i ∈ range t, (jacobiSym (i:ℤ) s : ℝ)|
          ≤ ∑ i ∈ range t, |(jacobiSym (i:ℤ) s : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range t, (1:ℝ) := by
          apply sum_le_sum
          intro i _
          rcases jacobiSym.trichotomy (i:ℤ) s with h | h | h <;> simp [h]
        _ = t := by simp
        _ ≤ s := by exact_mod_cast ht.le
    · have e : t = s + (t - s) := by omega
      rw [e, sum_range_add]
      have h0 : ∑ i ∈ range s, (jacobiSym (i:ℤ) s : ℝ) = 0 := by
        exact_mod_cast period_sum s hs h8
      have hsh : ∑ i ∈ range (t-s), (jacobiSym ((s+i : ℕ):ℤ) s : ℝ)
          = ∑ i ∈ range (t-s), (jacobiSym (i:ℤ) s : ℝ) := by
        apply sum_congr rfl
        intro i _
        congr 1
        apply jacobiSym.mod_left'
        push_cast
        simp
      rw [h0, zero_add, hsh]
      exact ih _ (by omega)

theorem divsum (c : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, ∑ a ∈ k.divisors, c a = ∑ a ∈ Icc 1 n, c a * ((n / a : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega) (fun a => c a * (((n+1) / a : ℕ) : ℝ))]
    have hd : ∑ a ∈ (n+1).divisors, c a
        = ∑ a ∈ Icc 1 n, (if a ∣ n+1 then c a else 0) + c (n+1) := by
      have e : (n+1).divisors = (Icc 1 (n+1)).filter (fun a => a ∣ n+1) := by
        ext a
        simp only [Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h, -⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
        · rintro ⟨-, h⟩
          exact ⟨h, by omega⟩
      rw [e, sum_filter, sum_Icc_succ_top (by omega), if_pos (dvd_refl _)]
    have hs : ∀ a ∈ Icc 1 n, c a * (((n+1)/a : ℕ) : ℝ)
        = c a * ((n/a : ℕ):ℝ) + (if a ∣ n+1 then c a else 0) := by
      intro a _
      by_cases h : a ∣ n + 1
      · rw [Nat.succ_div_of_dvd h, if_pos h]; push_cast; ring
      · rw [Nat.succ_div_of_not_dvd h, if_neg h]; ring
    rw [hd, sum_congr rfl hs, sum_add_distrib, Nat.div_self (by omega)]
    push_cast
    ring

theorem abel_bound (g w : ℕ → ℝ) (B : ℝ) (hB : ∀ k, |∑ i ∈ range k, g i| ≤ B) (m : ℕ)
    (hw0 : ∀ i, m ≤ i → 0 ≤ w i) (hw1 : ∀ i, m ≤ i → w (i+1) ≤ w i) (n : ℕ) (hmn : m ≤ n) :
    |∑ i ∈ Ico m n, w i * g i| ≤ 2 * B * w m := by
  set G : ℕ → ℝ := fun k => ∑ i ∈ range k, g i with hG
  have key : ∀ n, m ≤ n →
      |∑ i ∈ Ico m n, w i * g i - w n * G n + w m * G m| ≤ B * (w m - w n) := by
    intro n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn]
      have hg : g n = G (n+1) - G n := by simp [G, sum_range_succ]
      have e : ∑ i ∈ Ico m n, w i * g i + w n * g n - w (n+1) * G (n+1) + w m * G m
          = (∑ i ∈ Ico m n, w i * g i - w n * G n + w m * G m) + (w n - w (n+1)) * G (n+1) := by
        rw [hg]; ring
      rw [e]
      have d0 : 0 ≤ w n - w (n+1) := by linarith [hw1 n hmn]
      calc _ ≤ |∑ i ∈ Ico m n, w i * g i - w n * G n + w m * G m| + |(w n - w (n+1)) * G (n+1)| :=
            abs_add_le _ _
        _ ≤ B * (w m - w n) + (w n - w (n+1)) * B := by
          gcongr
          rw [abs_mul, abs_of_nonneg d0]
          gcongr
          exact hB _
        _ = _ := by ring
  have h1 := abs_le.mp (key n hmn)
  have wn := hw0 n hmn
  have wm := hw0 m le_rfl
  have hn := abs_le.mp (hB n)
  have hm := abs_le.mp (hB m)
  have a1 : |w n * G n| ≤ w n * B := by
    rw [abs_mul, abs_of_nonneg wn]; exact mul_le_mul_of_nonneg_left (hB n) wn
  have a2 : |w m * G m| ≤ w m * B := by
    rw [abs_mul, abs_of_nonneg wm]; exact mul_le_mul_of_nonneg_left (hB m) wm
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  rw [abs_le]
  constructor <;> nlinarith

theorem term_bound (n a : ℕ) (ha : 0 < a) (hn : 0 < n) (x : ℝ) (hx : |x| ≤ 1) :
    |x * ((n/a : ℕ) : ℝ) / n - x / a| ≤ 1 / n := by
  have han : (0:ℝ) < a := by exact_mod_cast ha
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have q1 : (a:ℝ) * ((n/a : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n a
  have q2 : (n:ℝ) < a * (((n/a : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n ha
  have e : x * ((n/a : ℕ) : ℝ) / n - x / a = x * ((a * ((n/a : ℕ) : ℝ) - n) / (a * n)) := by
    field_simp
  rw [e, abs_mul]
  have hy : |(a * ((n/a : ℕ) : ℝ) - n) / (a * n)| ≤ 1 / n := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < a * n), div_le_div_iff₀ (by positivity) hnn]
    have hab : |(a:ℝ) * ((n/a : ℕ) : ℝ) - n| ≤ a := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have := mul_le_mul_of_nonneg_right hab hnn.le
    linarith
  calc |x| * |(a * ((n/a : ℕ) : ℝ) - n) / (a * n)| ≤ 1 * (1 / n) := by
        apply mul_le_mul hx hy (abs_nonneg _) zero_le_one
    _ = 1 / n := one_mul _

theorem err_bound (c : ℕ → ℝ) (s : ℝ) (hc : ∀ a, |c a| ≤ 1)
    (hB : ∀ k, |∑ i ∈ range k, c i| ≤ s) (Y n : ℕ) (hYn : Y ≤ n) (hn : 0 < n) :
    |(∑ a ∈ Icc 1 n, c a * ((n / a : ℕ) : ℝ)) / n - ∑ a ∈ Icc 1 n, c a / a|
      ≤ Y / n + 4 * s / (Y + 1) := by
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have hY1 : (0:ℝ) < (Y:ℝ) + 1 := by positivity
  have s0 : 0 ≤ s := le_trans (abs_nonneg _) (hB 0)
  rw [sum_div, ← sum_sub_distrib]
  have e1 : Icc 1 n = Ico 1 (n+1) := rfl
  rw [e1, ← sum_Ico_consecutive _ (by omega : 1 ≤ Y + 1) (by omega : Y + 1 ≤ n + 1)]
  have A1 : |∑ a ∈ Ico 1 (Y+1), (c a * ((n / a : ℕ) : ℝ) / n - c a / a)| ≤ Y / n := by
    calc _ ≤ ∑ a ∈ Ico 1 (Y+1), |c a * ((n / a : ℕ) : ℝ) / n - c a / a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Ico 1 (Y+1), (1 / (n:ℝ)) := by
        apply sum_le_sum
        intro a ha
        exact term_bound n a (mem_Ico.mp ha).1 hn (c a) (hc a)
      _ = Y / n := by simp [div_eq_mul_inv]
  have e2 : ∑ a ∈ Ico (Y+1) (n+1), (c a * ((n / a : ℕ) : ℝ) / n - c a / a)
      = ∑ a ∈ Ico (Y+1) (n+1), (((n / a : ℕ) : ℝ) / n) * c a
        - ∑ a ∈ Ico (Y+1) (n+1), (1 / (a:ℝ)) * c a := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have A2 : |∑ a ∈ Ico (Y+1) (n+1), (((n / a : ℕ) : ℝ) / n) * c a| ≤ 2 * s / (Y + 1) := by
    have h := abel_bound c (fun a => ((n / a : ℕ) : ℝ) / n) s hB (Y+1)
      (fun i _ => by positivity)
      (fun i hi => by
        apply div_le_div_of_nonneg_right _ hnn.le
        exact_mod_cast Nat.div_le_div_left (by omega) (by omega))
      (n+1) (by omega)
    refine h.trans ?_
    have w1 : ((n / (Y+1) : ℕ) : ℝ) / n ≤ 1 / (Y + 1) := by
      calc ((n / (Y+1) : ℕ) : ℝ) / n ≤ ((n:ℝ) / ((Y+1 : ℕ) : ℝ)) / n := by
            gcongr
            exact Nat.cast_div_le
        _ = 1 / (Y + 1) := by push_cast; field_simp
    calc 2 * s * (((n / (Y+1) : ℕ) : ℝ) / n) ≤ 2 * s * (1 / (Y + 1)) := by gcongr
      _ = 2 * s / (Y + 1) := by ring
  have A3 : |∑ a ∈ Ico (Y+1) (n+1), (1 / (a:ℝ)) * c a| ≤ 2 * s / (Y + 1) := by
    have h := abel_bound c (fun a => 1 / (a:ℝ)) s hB (Y+1)
      (fun i _ => by positivity)
      (fun i hi => by
        apply one_div_le_one_div_of_le
        · have : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
          linarith
        · push_cast; linarith)
      (n+1) (by omega)
    refine h.trans ?_
    push_cast
    rw [mul_one_div]
  rw [e2]
  calc _ ≤ |∑ a ∈ Ico 1 (Y+1), (c a * ((n / a : ℕ) : ℝ) / n - c a / a)|
        + (|∑ a ∈ Ico (Y+1) (n+1), (((n / a : ℕ) : ℝ) / n) * c a|
        + |∑ a ∈ Ico (Y+1) (n+1), (1 / (a:ℝ)) * c a|) := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ Y / n + (2 * s / (Y + 1) + 2 * s / (Y + 1)) := by gcongr
    _ = Y / n + 4 * s / (Y + 1) := by ring

theorem h3_main (s : ℕ) (hs : 0 < s) (h8 : s % 8 = 3) (L : ℝ)
    (hL : Tendsto (fun n:ℕ => ∑ a∈Icc 1 n,(jacobiSym a s:ℝ)/(a:ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n:ℕ => (∑ k∈Icc 1 n,∑ a∈k.divisors,(jacobiSym a s:ℝ))/(n:ℝ)) atTop (𝓝 L) := by
  set c : ℕ → ℝ := fun a => (jacobiSym a s : ℝ) with hcdef
  have hc : ∀ a, |c a| ≤ 1 := by
    intro a
    rcases jacobiSym.trichotomy (a:ℤ) s with h | h | h <;> simp [c, h]
  have hB : ∀ k, |∑ i ∈ range k, c i| ≤ (s:ℝ) := seg_bound s hs h8
  have hE : Tendsto (fun n:ℕ => (∑ a ∈ Icc 1 n, c a * ((n / a : ℕ) : ℝ)) / n
      - ∑ a ∈ Icc 1 n, c a / a) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Y, hY⟩ := exists_nat_gt (8 * s / ε)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * Y / ε)
    refine ⟨N + Y + 1, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hn0 : 0 < n := by omega
    have hnn : (0:ℝ) < n := by exact_mod_cast hn0
    refine (err_bound c s hc hB Y n (by omega) hn0).trans_lt ?_
    have hY1 : (0:ℝ) < (Y:ℝ) + 1 := by positivity
    have t1 : (Y:ℝ) / n < ε / 2 := by
      rw [div_lt_iff₀ hnn]
      have : (N:ℝ) + Y + 1 ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have t2 : 4 * (s:ℝ) / (Y + 1) < ε / 2 := by
      rw [div_lt_iff₀ hY1]
      rw [div_lt_iff₀ hε] at hY
      nlinarith
    linarith
  have h := hE.add hL
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  rw [divsum c n]
  ring

end OMA.Helpers

lemma step_H3 : OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro s hs h8 L hL
  exact OMA.Helpers.h3_main s hs h8 L hL
end Child3

section Child4

/- Gauss reduction and the ideals-to-forms equivalence are adapted from
@ItsNotTheGabs, PartitionParity.classNumber_eq_ncard_reducedForms,
in the merged Open Math Agents repository. The bound on the enlarged
finite box and the comparison with its signed forms are supplied here. -/

namespace MortensonPartition
def IsReducedForm (D : ℕ) (a b c : ℤ) : Prop :=
  b^2-4*a*c=-(D:ℤ) ∧ |b|≤a ∧ a≤c ∧ Int.gcd (Int.gcd a b) c=1 ∧
  (|b|=a ∨ a=c → 0≤b)
end MortensonPartition
namespace PartitionParityProof

structure QuadInt (k : ℤ) where
  x : ℤ
  y : ℤ
deriving DecidableEq, Repr

namespace QuadInt

theorem ext {k : ℤ} {z w : QuadInt k} (hx : z.x = w.x) (hy : z.y = w.y) : z = w := by
  cases z; cases w; simp_all

variable {k : ℤ}

/-- The canonical identification of `QuadInt k` with the standard model `ℤ[ω]`, `ω² = ω - k`. -/
def equiv (k : ℤ) : QuadInt k ≃ QuadraticAlgebra ℤ (-k) 1 where
  toFun z := ⟨z.x, z.y⟩
  invFun q := ⟨q.re, q.im⟩
  left_inv z := by cases z; rfl
  right_inv q := by cases q; rfl

instance commRing : CommRing (QuadInt k) := (equiv k).commRing

instance nontrivial : Nontrivial (QuadInt k) := (equiv k).nontrivial

@[simp] theorem equiv_re (z : QuadInt k) : (equiv k z).re = z.x := rfl
@[simp] theorem equiv_im (z : QuadInt k) : (equiv k z).im = z.y := rfl

theorem equiv_add (z w : QuadInt k) : equiv k (z + w) = equiv k z + equiv k w := rfl
theorem equiv_mul (z w : QuadInt k) : equiv k (z * w) = equiv k z * equiv k w := rfl
theorem equiv_zero : equiv k (0 : QuadInt k) = 0 := rfl
theorem equiv_one : equiv k (1 : QuadInt k) = 1 := rfl
theorem equiv_neg (z : QuadInt k) : equiv k (-z) = -equiv k z := rfl
theorem equiv_sub (z w : QuadInt k) : equiv k (z - w) = equiv k z - equiv k w := rfl

@[simp] theorem add_x (z w : QuadInt k) : (z + w).x = z.x + w.x := rfl
@[simp] theorem add_y (z w : QuadInt k) : (z + w).y = z.y + w.y := rfl
@[simp] theorem neg_x (z : QuadInt k) : (-z).x = -z.x := rfl
@[simp] theorem neg_y (z : QuadInt k) : (-z).y = -z.y := rfl
@[simp] theorem sub_x (z w : QuadInt k) : (z - w).x = z.x - w.x := rfl
@[simp] theorem sub_y (z w : QuadInt k) : (z - w).y = z.y - w.y := rfl
@[simp] theorem zero_x : (0 : QuadInt k).x = 0 := rfl
@[simp] theorem zero_y : (0 : QuadInt k).y = 0 := rfl
@[simp] theorem one_x : (1 : QuadInt k).x = 1 := rfl
@[simp] theorem one_y : (1 : QuadInt k).y = 0 := rfl
@[simp] theorem natCast_x (n : ℕ) : ((n : QuadInt k)).x = n := rfl
@[simp] theorem natCast_y (n : ℕ) : ((n : QuadInt k)).y = 0 := rfl
@[simp] theorem intCast_x (n : ℤ) : ((n : QuadInt k)).x = n := rfl
@[simp] theorem intCast_y (n : ℤ) : ((n : QuadInt k)).y = 0 := rfl

@[simp] theorem mul_x (z w : QuadInt k) :
    (z * w).x = z.x * w.x - k * z.y * w.y := by
  have h := congrArg QuadraticAlgebra.re (equiv_mul (k := k) z w)
  simp only [QuadraticAlgebra.re_mul, equiv_re, equiv_im] at h
  rw [h]; ring

@[simp] theorem mul_y (z w : QuadInt k) :
    (z * w).y = z.x * w.y + z.y * w.x + z.y * w.y := by
  have h := congrArg QuadraticAlgebra.im (equiv_mul (k := k) z w)
  simp only [QuadraticAlgebra.im_mul, equiv_re, equiv_im] at h
  rw [h]; ring

/-- The norm form `N(x + yω) = x² + xy + ky²`. -/
def norm (z : QuadInt k) : ℤ := z.x ^ 2 + z.x * z.y + k * z.y ^ 2

/-- The conjugate of `x + yω` is `x + y(1-ω) = (x+y) - yω`. -/
def conj (z : QuadInt k) : QuadInt k := ⟨z.x + z.y, -z.y⟩

/-- The determinant form. -/
def det (z w : QuadInt k) : ℤ := z.x * w.y - z.y * w.x

@[simp] theorem norm_x (z : QuadInt k) : z.norm = z.x ^ 2 + z.x * z.y + k * z.y ^ 2 := rfl
@[simp] theorem conj_x (z : QuadInt k) : z.conj.x = z.x + z.y := rfl
@[simp] theorem conj_y (z : QuadInt k) : z.conj.y = -z.y := rfl
@[simp] theorem det_apply (z w : QuadInt k) : det z w = z.x * w.y - z.y * w.x := rfl

@[simp] theorem norm_zero : (0 : QuadInt k).norm = 0 := by simp [norm]
@[simp] theorem norm_one : (1 : QuadInt k).norm = 1 := by simp [norm]

theorem conj_mul (z w : QuadInt k) : (z * w).conj = z.conj * w.conj := by
  apply QuadInt.ext <;> simp [conj] <;> ring

@[simp] theorem conj_zero : (0 : QuadInt k).conj = 0 := by apply QuadInt.ext <;> simp [conj]
@[simp] theorem conj_one : (1 : QuadInt k).conj = 1 := by apply QuadInt.ext <;> simp [conj]

/-- `z * conj z = (norm z, 0)`. -/
theorem mul_conj (z : QuadInt k) : z * z.conj = ⟨z.norm, 0⟩ := by
  apply QuadInt.ext <;> simp [conj, norm] <;> ring

theorem conj_mul_conj (z : QuadInt k) : z.conj * z = ⟨z.norm, 0⟩ := by
  apply QuadInt.ext <;> simp [conj, norm] <;> ring

theorem norm_mul (z w : QuadInt k) : (z * w).norm = z.norm * w.norm := by
  have h : (z * w) * (z * w).conj = (z * z.conj) * (w * w.conj) := by
    rw [conj_mul]; ring
  simp only [mul_conj] at h
  have hx := congrArg QuadInt.x h
  simpa [mul_x] using hx

/-- The key numerical identity `4 * N(z) = (2x+y)² + (4k-1) y²`. -/
theorem four_mul_norm (z : QuadInt k) :
    4 * z.norm = (2 * z.x + z.y) ^ 2 + (4 * k - 1) * z.y ^ 2 := by
  simp only [norm]; ring

/-- With `D = 4k-1 > 0`, the norm is positive on nonzero elements. -/
theorem norm_pos {D : ℕ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D) {z : QuadInt k}
    (hz : z ≠ 0) : 0 < z.norm := by
  have h4 : (4 : ℤ) * z.norm = (2 * z.x + z.y) ^ 2 + (D : ℤ) * z.y ^ 2 := by
    rw [four_mul_norm, hk]
  have hsq : 0 < (2 * z.x + z.y) ^ 2 + (D : ℤ) * z.y ^ 2 := by
    rcases eq_or_ne z.y 0 with hy | hy
    · have hx : z.x ≠ 0 := by
        intro hx; apply hz; apply QuadInt.ext <;> simp [hx, hy]
      have : (2 * z.x + z.y) ^ 2 = (2 * z.x) ^ 2 := by rw [hy]; ring
      rw [this, hy]; nlinarith [sq_nonneg (2 * z.x), sq_pos_of_ne_zero (by exact mul_ne_zero two_ne_zero hx : 2 * z.x ≠ 0)]
    · have hDy : 0 < (D : ℤ) * z.y ^ 2 :=
        mul_pos (by exact_mod_cast hD) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2 * z.x + z.y)]
  nlinarith [h4, hsq]

/-- `norm_mul` and positivity make `QuadInt k` a domain. -/
theorem noZeroDivisors {D : ℕ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D) :
    NoZeroDivisors (QuadInt k) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro z w hzw
    by_contra h
    rw [not_or] at h
    have hz := norm_pos hk hD h.1
    have hw := norm_pos hk hD h.2
    have : (z * w).norm = 0 := by rw [hzw]; simp [norm]
    rw [norm_mul] at this
    nlinarith [mul_pos hz hw]

theorem isDomain {D : ℕ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D) :
    IsDomain (QuadInt k) := by
  have := noZeroDivisors hk hD
  exact NoZeroDivisors.to_isDomain (QuadInt k)

/- ## The determinant identities -/

@[simp] theorem zsmul_x (u : ℤ) (z : QuadInt k) : (u • z).x = u * z.x := by
  rw [zsmul_eq_mul]; simp [mul_x]

@[simp] theorem zsmul_y (u : ℤ) (z : QuadInt k) : (u • z).y = u * z.y := by
  rw [zsmul_eq_mul]; simp [mul_y]

theorem det_antisymm (z w : QuadInt k) : det z w = - det w z := by
  simp [det]; ring

theorem det_self (z : QuadInt k) : det z z = 0 := by simp [det]; ring

theorem det_add_left (α β γ : QuadInt k) : det (α + β) γ = det α γ + det β γ := by
  simp [det]; ring

theorem det_add_right (α β γ : QuadInt k) : det α (β + γ) = det α β + det α γ := by
  simp [det]; ring

/-- `det (λ*α) (λ*β) = N λ * det α β`. -/
theorem det_mul_left (l α β : QuadInt k) :
    det (l * α) (l * β) = l.norm * det α β := by
  simp [det, norm]; ring

/-- The determinant is `ℤ`-bilinear with the stated expansion. -/
theorem det_linear_comb (u v w t : ℤ) (α β : QuadInt k) :
    det (u • α + w • β) (v • α + t • β) = (u * t - v * w) * det α β := by
  simp only [det, zsmul_x, zsmul_y, add_x, add_y]
  ring

/-- The `y`-coordinate of `β * conj α` is the determinant. -/
theorem mul_conj_y (α β : QuadInt k) : (β * α.conj).y = det α β := by
  simp [conj, det]; ring

/-- The trace-type identity `2*(β conj α).x + (β conj α).y = N(α+β) - Nα - Nβ`. -/
theorem two_mul_mul_conj_x_add_y (α β : QuadInt k) :
    2 * (β * α.conj).x + (β * α.conj).y = (α + β).norm - α.norm - β.norm := by
  simp [conj, norm]; ring

end QuadInt

namespace QuadFormReduction

abbrev Form (D : ℕ) := {f : ℤ × ℤ × ℤ // 0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(D : ℤ) ∧ Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1}

def evaluate {D : ℕ} (f : Form D) (x y : ℤ) : ℤ := f.val.1 * x ^ 2 + f.val.2.1 * x * y + f.val.2.2 * y ^ 2

def proper {D : ℕ} (f g : Form D) : Prop := ∃ u v w z : ℤ, u * z - v * w = 1 ∧ ∀ x y : ℤ, evaluate f x y = evaluate g (u * x + v * y) (w * x + z * y)

/-- The reduced forms of discriminant `-D`. -/
abbrev Reduced (D : ℕ) := {f : ℤ × ℤ × ℤ // MortensonPartition.IsReducedForm D f.1 f.2.1 f.2.2}

/- ### `c` is positive -/

theorem c_pos {D : ℕ} (hD : 0 < D) (f : Form D) : 0 < f.val.2.2 := by
  have hb2 : 0 ≤ f.val.2.1 ^ 2 := sq_nonneg _
  have hd : (0:ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have hdisc := f.property.2.1
  have ha := f.property.1
  nlinarith [hdisc, hb2, ha, hd]

/- ### `proper` is an equivalence relation -/

theorem proper_refl {D : ℕ} (f : Form D) : proper f f := by
  refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
  intro x y
  simp [evaluate]

theorem proper_symm {D : ℕ} {f g : Form D} (h : proper f g) : proper g f := by
  obtain ⟨u, v, w, z, hdet, hval⟩ := h
  refine ⟨z, -v, -w, u, ?_, ?_⟩
  · linear_combination hdet
  · intro x y
    have key := hval (z * x + (-v) * y) ((-w) * x + u * y)
    have e1 : u * (z * x + (-v) * y) + v * ((-w) * x + u * y) = (u * z - v * w) * x := by ring
    have e2 : w * (z * x + (-v) * y) + z * ((-w) * x + u * y) = (z * u - w * v) * y := by ring
    have hzu : z * u - w * v = 1 := by linear_combination hdet
    rw [e1, hdet, one_mul, e2, hzu, one_mul] at key
    exact key.symm

theorem proper_trans {D : ℕ} {f g h : Form D} (hfg : proper f g) (hgh : proper g h) :
    proper f h := by
  obtain ⟨u, v, w, z, h1, H1⟩ := hfg
  obtain ⟨u2, v2, w2, z2, h2, H2⟩ := hgh
  refine ⟨u2 * u + v2 * w, u2 * v + v2 * z, w2 * u + z2 * w, w2 * v + z2 * z, ?_, ?_⟩
  · have : (u2 * u + v2 * w) * (w2 * v + z2 * z) - (u2 * v + v2 * z) * (w2 * u + z2 * w)
        = (u2 * z2 - v2 * w2) * (u * z - v * w) := by ring
    rw [this, h2, h1, one_mul]
  · intro x y
    rw [H1 x y, H2 (u * x + v * y) (w * x + z * y)]
    have e1 : u2 * (u * x + v * y) + v2 * (w * x + z * y)
        = (u2 * u + v2 * w) * x + (u2 * v + v2 * z) * y := by ring
    have e2 : w2 * (u * x + v * y) + z2 * (w * x + z * y)
        = (w2 * u + z2 * w) * x + (w2 * v + z2 * z) * y := by ring
    rw [e1, e2]


/- ### The three-term gcd is symmetric -/

lemma g3_swap12 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = Int.gcd (Int.gcd b a) c := by
  rw [Int.gcd_comm a b]

lemma g3_swap23 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = Int.gcd (Int.gcd a c) b := by
  rw [Int.gcd_assoc a b c, Int.gcd_assoc a c b, Int.gcd_comm b c]

lemma g3_swap13 (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = Int.gcd (Int.gcd c b) a := by
  rw [g3_swap12 a b c, g3_swap23 b a c, g3_swap12 b c a]

/-- The `T`-move (`b ↦ b - 2am`) preserves the three-term gcd. -/
lemma gcd_shift (a b c m : ℤ) :
    Int.gcd (Int.gcd a (b - 2 * a * m)) (a * m ^ 2 - b * m + c) = Int.gcd (Int.gcd a b) c := by
  have h1 : Int.gcd a (b - 2 * a * m) = Int.gcd a b := by
    rw [show b - 2 * a * m = b + (-2 * m) * a by ring, Int.gcd_add_mul_right_right]
  rw [h1]
  have hdvd : (Int.gcd a b : ℤ) ∣ a * m ^ 2 - b * m := by
    have hA : (Int.gcd a b : ℤ) ∣ a * m ^ 2 := dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) (m ^ 2)
    have hB : (Int.gcd a b : ℤ) ∣ b * m := dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) m
    exact dvd_sub hA hB
  obtain ⟨k, hk⟩ := hdvd
  rw [show a * m ^ 2 - b * m + c = c + k * (Int.gcd a b : ℤ) by rw [hk]; ring]
  exact Int.gcd_add_mul_right_right (Int.gcd a b : ℤ) c k

/-- The `S`-move (`(a,b,c) ↦ (c,-b,a)`) preserves the three-term gcd. -/
lemma gcd_swap (a b c : ℤ) :
    Int.gcd (Int.gcd c (-b)) a = Int.gcd (Int.gcd a b) c := by
  rw [Int.gcd_neg]
  exact (g3_swap13 a b c).symm

/-- The `T`-move on forms: `(a,b,c) ↦ (a, b - 2am, am² - bm + c)`. -/
def shiftForm {D : ℕ} (_hD : 0 < D) (f : Form D) (m : ℤ) : Form D :=
  ⟨(f.val.1, f.val.2.1 - 2 * f.val.1 * m, f.val.1 * m ^ 2 - f.val.2.1 * m + f.val.2.2),
   f.property.1,
   by linear_combination f.property.2.1,
   (gcd_shift f.val.1 f.val.2.1 f.val.2.2 m).trans f.property.2.2⟩

/-- The `S`-move on forms: `(a,b,c) ↦ (c,-b,a)`. -/
def swapForm {D : ℕ} (hD : 0 < D) (f : Form D) : Form D :=
  ⟨(f.val.2.2, -f.val.2.1, f.val.1),
   c_pos hD f,
   by linear_combination f.property.2.1,
   (gcd_swap f.val.1 f.val.2.1 f.val.2.2).trans f.property.2.2⟩

theorem proper_shift {D : ℕ} (hD : 0 < D) (f : Form D) (m : ℤ) :
    proper f (shiftForm hD f m) := by
  refine ⟨1, m, 0, 1, by ring, ?_⟩
  intro x y
  simp only [shiftForm, evaluate]
  ring_nf

theorem proper_swap {D : ℕ} (hD : 0 < D) (f : Form D) : proper f (swapForm hD f) := by
  refine ⟨0, -1, 1, 0, by ring, ?_⟩
  intro x y
  simp only [swapForm, evaluate]
  ring


/- ### Sharp lower bounds for reduced forms -/

lemma one_le_abs_of_ne {p : ℤ} (hp : p ≠ 0) : 1 ≤ |p| := by
  have := abs_pos.mpr hp; omega

lemma abs_sub_le_abs_add (a b : ℤ) : |a - b| ≤ |a| + |b| := by
  have := abs_sub_le a 0 b
  rwa [sub_zero, zero_sub, abs_neg] at this

/-- Sharp lower bound: for a reduced form `(A,B,C)` and `p, q` both nonzero, the value is `≥ C`. -/
lemma quad_ge_C {A B C p q : ℤ} (hB : |B| ≤ A) (hAC : A ≤ C) (hApos : 0 < A)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    C ≤ A * p ^ 2 + B * p * q + C * q ^ 2 := by
  have hP : 1 ≤ |p| := one_le_abs_of_ne hp
  have hQ : 1 ≤ |q| := one_le_abs_of_ne hq
  have hPQ : 1 ≤ |p| * |q| := by
    have := mul_le_mul hP hQ (by norm_num : (0:ℤ) ≤ 1) (by linarith [hP] : (0:ℤ) ≤ |p|)
    simpa using this
  have hBpq : -(A * |p| * |q|) ≤ B * p * q := by
    have h1 : -(|B| * |p| * |q|) ≤ B * p * q := by
      have h := neg_abs_le (B * p * q)
      rw [abs_mul, abs_mul] at h
      linarith [h]
    have h2 : |B| * |p| * |q| ≤ A * |p| * |q| := by
      have h3 := mul_le_mul_of_nonneg_right hB (mul_nonneg (abs_nonneg p) (abs_nonneg q))
      linarith [h3]
    linarith [h1, h2]
  suffices h : C ≤ A * p ^ 2 - A * |p| * |q| + C * q ^ 2 by linarith [h, hBpq]
  have hkey : A * p ^ 2 - A * |p| * |q| + C * q ^ 2
      = A * (|p| - |q|) ^ 2 + A * |p| * |q| + (C - A) * |q| ^ 2 := by
    rw [← sq_abs p, ← sq_abs q]; ring
  have h0 : 0 ≤ A * (|p| - |q|) ^ 2 := mul_nonneg (le_of_lt hApos) (sq_nonneg _)
  have hAPQ : A ≤ A * |p| * |q| := by
    have h3 := mul_le_mul_of_nonneg_left hPQ (le_of_lt hApos)
    linarith [h3]
  have hq2 : (1:ℤ) ≤ |q| ^ 2 := by nlinarith [hQ, sq_nonneg (|q| - 1)]
  have hCAQ : C - A ≤ (C - A) * |q| ^ 2 := by
    have hc : 0 ≤ C - A := by linarith
    have h3 := mul_le_mul_of_nonneg_left hq2 hc
    linarith [h3]
  rw [hkey]
  linarith [h0, hAPQ, hCAQ]

/-- For a reduced form, if `q ≠ 0` then the value is `≥ C` (for any `p`). -/
lemma reduced_ge_C_q {A B C p q : ℤ} (hB : |B| ≤ A) (hAC : A ≤ C) (hApos : 0 < A)
    (hq : q ≠ 0) : C ≤ A * p ^ 2 + B * p * q + C * q ^ 2 := by
  rcases eq_or_ne p 0 with hp | hp
  · subst hp
    have hq2 : (1:ℤ) ≤ q ^ 2 := by have := sq_pos_of_ne_zero hq; omega
    have hC : 0 < C := lt_of_lt_of_le hApos hAC
    have h4 := mul_le_mul_of_nonneg_left hq2 (le_of_lt hC)
    simpa using h4
  · exact quad_ge_C hB hAC hApos hp hq

/-- For a reduced form, the value at any nonzero vector is `≥ A`. -/
lemma reduced_ge_A {A B C p q : ℤ} (hB : |B| ≤ A) (hAC : A ≤ C) (hApos : 0 < A)
    (hpq : p ≠ 0 ∨ q ≠ 0) : A ≤ A * p ^ 2 + B * p * q + C * q ^ 2 := by
  rcases hpq with hp | hq
  · rcases eq_or_ne q 0 with hq0 | hq
    · subst hq0
      have hp2 : (1:ℤ) ≤ p ^ 2 := by have := sq_pos_of_ne_zero hp; omega
      have h3 := mul_le_mul_of_nonneg_left hp2 (le_of_lt hApos)
      simpa using h3
    · exact le_trans hAC (quad_ge_C hB hAC hApos hp hq)
  · exact le_trans hAC (reduced_ge_C_q hB hAC hApos hq)

end QuadFormReduction

namespace QuadFormReduction

/- ### Shifting to bound `b` -/

/-- For `a > 0` and any `b`, some shift `b ↦ b - 2am` lands in `(-a, a]`. -/
lemma exists_shift_abs_le {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ m : ℤ, -a < b - 2 * a * m ∧ b - 2 * a * m ≤ a := by
  have h2a0 : (2 * a) ≠ 0 := by positivity
  have h2apos : (0 : ℤ) < 2 * a := by linarith
  set q : ℤ := (b + a - 1) / (2 * a) with hq
  set r : ℤ := (b + a - 1) % (2 * a) with hr
  have hdecomp : 2 * a * q + r = b + a - 1 := by
    rw [hq, hr, Int.mul_comm (2 * a) ((b + a - 1) / (2 * a))]
    exact Int.ediv_mul_add_emod (b + a - 1) (2 * a)
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ h2a0
  have hrlt : r < 2 * a := by rw [hr]; exact Int.emod_lt_of_pos _ h2apos
  have hkey : b - 2 * a * q = r - a + 1 := by linarith [hdecomp]
  exact ⟨q, by rw [hkey]; linarith, by rw [hkey]; linarith⟩

/-- Every form is properly equivalent to a reduced form. -/
theorem exists_reduced_proper {D : ℕ} (hD : 0 < D) (f : Form D) :
    ∃ g : Form D, MortensonPartition.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2 ∧ proper f g := by
  have hmain : ∀ n : ℕ, ∀ f : Form D, f.val.1.toNat = n →
      ∃ g : Form D, MortensonPartition.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2 ∧
        proper f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hn
      obtain ⟨m, hm1, hm2⟩ := exists_shift_abs_le f.property.1 f.val.2.1
      let f₁ : Form D := shiftForm hD f m
      have hb1 : f₁.val.2.1 = f.val.2.1 - 2 * f.val.1 * m := rfl
      have hb1' : f₁.val.1 = f.val.1 := rfl
      have hm1' : -f₁.val.1 < f₁.val.2.1 := by rw [hb1', hb1]; exact hm1
      have hm2' : f₁.val.2.1 ≤ f₁.val.1 := by rw [hb1', hb1]; exact hm2
      have hb_le : |f₁.val.2.1| ≤ f₁.val.1 := abs_le.mpr ⟨le_of_lt hm1', hm2'⟩
      have hproper₁ : proper f f₁ := proper_shift hD f m
      rcases lt_trichotomy f₁.val.2.2 f₁.val.1 with hlt | heq | hgt
      · -- `c₁ < a`: swap and apply the induction hypothesis
        have hc1pos : 0 < f₁.val.2.2 := c_pos hD f₁
        have hltn : f₁.val.2.2.toNat < n := by
          rw [← hn]
          exact (Int.toNat_lt_toNat f.property.1).2 (by rw [← hb1']; exact hlt)
        obtain ⟨g, hgred, hgprop⟩ := ih f₁.val.2.2.toNat hltn (swapForm hD f₁) rfl
        exact ⟨g, hgred,
          proper_trans hproper₁ (proper_trans (proper_swap hD f₁) hgprop)⟩
      · -- `c₁ = a`
        by_cases hb1nn : 0 ≤ f₁.val.2.1
        · refine ⟨f₁, ?_, hproper₁⟩
          exact ⟨f₁.property.2.1, hb_le, le_of_eq heq.symm, f₁.property.2.2, fun _ => hb1nn⟩
        · push Not at hb1nn
          let f₂ : Form D := swapForm hD f₁
          have hb2 : |f₂.val.2.1| ≤ f₂.val.1 := by
            show |(-f₁.val.2.1)| ≤ f₁.val.2.2
            rw [abs_neg, heq]
            exact hb_le
          have hle2 : f₂.val.1 ≤ f₂.val.2.2 := by
            show f₁.val.2.2 ≤ f₁.val.1
            rw [heq]
          have hcond2 : (|f₂.val.2.1| = f₂.val.1 ∨ f₂.val.1 = f₂.val.2.2) → 0 ≤ f₂.val.2.1 := by
            intro _
            show 0 ≤ -f₁.val.2.1
            linarith
          refine ⟨f₂, ⟨f₂.property.2.1, hb2, hle2, f₂.property.2.2, hcond2⟩, ?_⟩
          exact proper_trans hproper₁ (proper_swap hD f₁)
      · -- `a < c₁`: already reduced
        have hcond1 : (|f₁.val.2.1| = f₁.val.1 ∨ f₁.val.1 = f₁.val.2.2) → 0 ≤ f₁.val.2.1 := by
          intro h
          rcases h with hb | hc
          · by_contra hneg
            push Not at hneg
            have habs : |f₁.val.2.1| = -f₁.val.2.1 := abs_of_neg hneg
            linarith [hb, habs, hm1']
          · linarith
        exact ⟨f₁, ⟨f₁.property.2.1, hb_le, le_of_lt hgt, f₁.property.2.2, hcond1⟩, hproper₁⟩
  exact hmain f.val.1.toNat f rfl

/-- Two reduced forms that are properly equivalent are equal. -/
theorem reduced_eq_of_proper {D : ℕ} (_hD : 0 < D) {f g : Form D}
    (hf : MortensonPartition.IsReducedForm D f.val.1 f.val.2.1 f.val.2.2)
    (hg : MortensonPartition.IsReducedForm D g.val.1 g.val.2.1 g.val.2.2)
    (hfg : proper f g) : f = g := by
  obtain ⟨⟨a, b, c⟩, ha_pos, _hdisc, _hgcd⟩ := f
  obtain ⟨⟨a', b', c'⟩, ha'_pos, _hdisc', _hgcd'⟩ := g
  obtain ⟨u, v, w, z, hdet, hval⟩ := hfg
  have hfg' : proper (⟨(a, b, c), ⟨ha_pos, _hdisc, _hgcd⟩⟩ : Form D)
      (⟨(a', b', c'), ⟨ha'_pos, _hdisc', _hgcd'⟩⟩ : Form D) :=
    ⟨u, v, w, z, hdet, hval⟩
  have hb : |b| ≤ a := hf.2.1
  have hac : a ≤ c := hf.2.2.1
  have hcondf : (|b| = a ∨ a = c) → 0 ≤ b := hf.2.2.2.2
  have hbd : b ^ 2 - 4 * a * c = -(D : ℤ) := hf.1
  have hb' : |b'| ≤ a' := hg.2.1
  have ha'c' : a' ≤ c' := hg.2.2.1
  have hcondg : (|b'| = a' ∨ a' = c') → 0 ≤ b' := hg.2.2.2.2
  have hbd' : b' ^ 2 - 4 * a' * c' = -(D : ℤ) := hg.1
  have e1 : a = a' * u ^ 2 + b' * u * w + c' * w ^ 2 := by
    have h := hval 1 0
    simpa [evaluate] using h
  have e2 : c = a' * v ^ 2 + b' * v * z + c' * z ^ 2 := by
    have h := hval 0 1
    simpa [evaluate] using h
  have e3 : a + b + c = a' * (u + v) ^ 2 + b' * (u + v) * (w + z) + c' * (w + z) ^ 2 := by
    have h := hval 1 1
    simpa [evaluate] using h
  have hua : u ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨hu, hw⟩ := h
    rw [hu, hw] at hdet
    norm_num at hdet
  have ha'_le_a : a' ≤ a := by
    have h := reduced_ge_A hb' ha'c' ha'_pos hua
    rw [e1]
    exact h
  have ha_le_a' : a ≤ a' := by
    obtain ⟨u2, v2, w2, z2, hdet2, hval2⟩ := proper_symm hfg'
    have hua2 : u2 ≠ 0 ∨ w2 ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨hu, hw⟩ := h
      rw [hu, hw] at hdet2
      norm_num at hdet2
    have e1' : a' = a * u2 ^ 2 + b * u2 * w2 + c * w2 ^ 2 := by
      have h := hval2 1 0
      simpa [evaluate] using h
    have h := reduced_ge_A hb hac ha_pos hua2
    rw [e1']
    exact h
  have haa' : a = a' := le_antisymm ha_le_a' ha'_le_a
  by_cases hw0 : w = 0
  · have huz : u * z = 1 := by rw [hw0] at hdet; linarith
    have hbrel : b = b' + 2 * a * (u * v) := by
      obtain (⟨hu1, hz1⟩ | ⟨hu1, hz1⟩) := Int.eq_one_or_neg_one_of_mul_eq_one' huz
      · have h2 := e2
        rw [hz1] at h2
        have h3 := e3
        rw [hu1, hz1, hw0] at h3
        ring_nf at h2 h3
        rw [hu1]
        ring_nf
        rw [haa']
        linarith [h2, h3]
      · have h2 := e2
        rw [hz1] at h2
        have h3 := e3
        rw [hu1, hz1, hw0] at h3
        ring_nf at h2 h3
        rw [hu1]
        ring_nf
        rw [haa']
        linarith [h2, h3]
    have hdiff : b - b' = 2 * a * (u * v) := by linarith [hbrel]
    have hk_le : |u * v| ≤ 1 := by
      have h1 : |b - b'| ≤ |b| + |b'| := abs_sub_le_abs_add b b'
      have h2 : |b - b'| ≤ 2 * a := by linarith [h1, hb, hb', haa']
      have h3 : |b - b'| = 2 * a * |u * v| := by
        rw [hdiff, abs_mul, abs_mul]
        rw [abs_of_pos ha_pos, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      have h2a : (0 : ℤ) < 2 * a := by linarith
      have h4 : 2 * a * |u * v| ≤ 2 * a * 1 := by linarith [h2, h3]
      exact le_of_mul_le_mul_left h4 h2a
    have hk0 : u * v = -1 ∨ u * v = 0 ∨ u * v = 1 := by
      have := abs_le.mp hk_le
      omega
    rcases hk0 with hk | hk | hk
    · exfalso
      rw [hk] at hbrel
      have hbneg : b = -a := by
        have hA := abs_le.mp hb
        have hB := abs_le.mp hb'
        linarith
      have hge : 0 ≤ b := hcondf (Or.inl (by rw [hbneg, abs_neg, abs_of_pos ha_pos]))
      linarith
    · have hbb' : b = b' := by rw [hk] at hbrel; linarith
      have hcc' : c = c' := by
        have h1 : 4 * a * c = b ^ 2 + (D : ℤ) := by linarith [hbd]
        have h2 : 4 * a' * c' = b' ^ 2 + (D : ℤ) := by linarith [hbd']
        rw [haa', hbb'] at h1
        have h4 : 4 * a' * c = 4 * a' * c' := by linarith [h1, h2]
        exact mul_left_cancel₀ (by positivity : (4 * a' : ℤ) ≠ 0) h4
      have hval_eq : ((a, b, c) : ℤ × ℤ × ℤ) = (a', b', c') := by rw [haa', hbb', hcc']
      exact Subtype.ext hval_eq
    · exfalso
      rw [hk] at hbrel
      have hb'neg : b' = -a := by
        have hA := abs_le.mp hb
        have hB := abs_le.mp hb'
        linarith
      have hge : 0 ≤ b' :=
        hcondg (Or.inl (by rw [hb'neg, abs_neg, abs_of_pos ha_pos]; exact haa'))
      linarith
  · have hnegw : -w ≠ 0 := neg_ne_zero.mpr hw0
    have hc'_le_a : c' ≤ a := by
      have h := reduced_ge_C_q (p := u) hb' ha'c' ha'_pos hw0
      rw [← e1] at h
      exact h
    have hc'_eq : c' = a := le_antisymm hc'_le_a (by rw [haa']; exact ha'c')
    have hval_z : a * z ^ 2 + b * z * (-w) + c * (-w) ^ 2 = a' := by
      have h := hval z (-w)
      have h1 : u * z + v * (-w) = 1 := by linear_combination hdet
      have h2 : w * z + z * (-w) = 0 := by ring
      rw [h1, h2] at h
      simpa [evaluate] using h
    have hle_ca : c ≤ a := by
      have h := reduced_ge_C_q (p := z) hb hac ha_pos hnegw
      rw [hval_z, ← haa'] at h
      exact h
    have hc_eq_a : c = a := le_antisymm hle_ca hac
    have hc'c : c' = c := by rw [hc'_eq, hc_eq_a]
    have hb_nonneg : 0 ≤ b := hcondf (Or.inr hc_eq_a.symm)
    have ha'c'_eq : a' = c' := by rw [hc'_eq, haa']
    have hb'_nonneg : 0 ≤ b' := hcondg (Or.inr ha'c'_eq)
    have hbsq : b ^ 2 = b' ^ 2 := by nlinarith [hbd, hbd', haa', hc'c]
    have hbb' : b = b' := by
      have hmul : (b - b') * (b + b') = 0 := by linear_combination hbsq
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · linarith
    have hcc' : c = c' := by rw [hc_eq_a, hc'_eq]
    have hval_eq : ((a, b, c) : ℤ × ℤ × ℤ) = (a', b', c') := by rw [haa', hbb', hcc']
    exact Subtype.ext hval_eq

/- ### The bijection -/

lemma reduced_a_pos {D : ℕ} {a b c : ℤ} (hD : 0 < D)
    (h : MortensonPartition.IsReducedForm D a b c) : 0 < a := by
  have hd : b ^ 2 - 4 * a * c = -(D : ℤ) := h.1
  have hb : |b| ≤ a := h.2.1
  have hDz : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  rcases lt_or_eq_of_le (le_trans (abs_nonneg b) hb) with h0 | h0
  · exact h0
  · exfalso
    have hb0 : b = 0 := by
      have hle : |b| ≤ 0 := by rw [← h0] at hb; exact hb
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg b))
    rw [hb0, ← h0] at hd
    norm_num at hd
    linarith

/-- View a reduced form as a general form. -/
def reducedToForm {D : ℕ} (hD : 0 < D) (r : Reduced D) : Form D :=
  ⟨r.val, reduced_a_pos hD r.property, r.property.1, r.property.2.2.2.1⟩

/-- A canonical reduced representative of a form. -/
noncomputable def redRep {D : ℕ} (hD : 0 < D) (f : Form D) : Reduced D :=
  ⟨(exists_reduced_proper hD f).choose.val, (exists_reduced_proper hD f).choose_spec.1⟩

lemma redRep_wd {D : ℕ} (hD : 0 < D) {f g : Form D} (hfg : proper f g) :
    redRep hD f = redRep hD g := by
  have h1 := (exists_reduced_proper hD f).choose_spec
  have h2 := (exists_reduced_proper hD g).choose_spec
  have heq : (exists_reduced_proper hD f).choose = (exists_reduced_proper hD g).choose :=
    reduced_eq_of_proper hD h1.1 h2.1
      (proper_trans (proper_symm h1.2) (proper_trans hfg h2.2))
  exact Subtype.ext (show (exists_reduced_proper hD f).choose.val =
    (exists_reduced_proper hD g).choose.val from congrArg Subtype.val heq)

/-- The map from proper-equivalence classes to reduced forms. -/
noncomputable def toReduced {D : ℕ} (hD : 0 < D) : Quot (@proper D) → Reduced D :=
  Quot.lift (redRep hD) (fun _ _ h => redRep_wd hD h)

/-- The map from reduced forms to proper-equivalence classes. -/
def toQuot {D : ℕ} (hD : 0 < D) : Reduced D → Quot (@proper D) :=
  fun r => Quot.mk _ (reducedToForm hD r)

lemma toReduced_toQuot {D : ℕ} (hD : 0 < D) (r : Reduced D) :
    toReduced hD (toQuot hD r) = r := by
  apply Subtype.ext
  show (exists_reduced_proper hD (reducedToForm hD r)).choose.val = r.val
  have h1 := (exists_reduced_proper hD (reducedToForm hD r)).choose_spec
  have heq : (exists_reduced_proper hD (reducedToForm hD r)).choose = reducedToForm hD r :=
    reduced_eq_of_proper hD h1.1 r.property (proper_symm h1.2)
  exact congrArg Subtype.val heq

lemma toQuot_toReduced {D : ℕ} (hD : 0 < D) (x : Quot (@proper D)) :
    toQuot hD (toReduced hD x) = x := by
  induction x using Quot.ind with
  | _ f =>
    show Quot.mk (@proper D) (reducedToForm hD (redRep hD f)) = Quot.mk (@proper D) f
    refine Quot.sound ?_
    have h1 := (exists_reduced_proper hD f).choose_spec
    have heq : reducedToForm hD (redRep hD f) = (exists_reduced_proper hD f).choose :=
      Subtype.ext rfl
    rw [heq]
    exact proper_symm h1.2

/-- Gauss reduction: proper-equivalence classes of forms of discriminant `-D` are in bijection
with reduced forms. -/
theorem gauss_reduction (D : ℕ) (hD : 0 < D) :
    Nonempty (Quot (@proper D) ≃ Reduced D) :=
  ⟨{ toFun := toReduced hD
     invFun := toQuot hD
     left_inv := toQuot_toReduced hD
     right_inv := toReduced_toQuot hD }⟩

end QuadFormReduction

namespace QuadFormReduction

theorem auto_primitive {D : ℕ} (hsq : Squarefree D) {a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) : Int.gcd (Int.gcd a b) c = 1 := by
  set g : ℕ := Int.gcd (Int.gcd a b) c with hgdef
  have hgab : (g : ℤ) ∣ (Int.gcd a b : ℤ) := by
    rw [hgdef]; exact Int.gcd_dvd_left _ _
  have hga : (g : ℤ) ∣ a := hgab.trans (Int.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ b := hgab.trans (Int.gcd_dvd_right a b)
  have hgc : (g : ℤ) ∣ c := by rw [hgdef]; exact Int.gcd_dvd_right _ _
  have hdvd : (g : ℤ) * g ∣ (D : ℤ) := by
    have h1 : (g : ℤ) * g ∣ b ^ 2 := by
      obtain ⟨m, hm⟩ := hgb
      exact ⟨m ^ 2, by rw [hm]; ring⟩
    have h2 : (g : ℤ) * g ∣ 4 * a * c := by
      obtain ⟨m, hm⟩ := hga
      obtain ⟨n, hn⟩ := hgc
      exact ⟨4 * m * n, by rw [hm, hn]; ring⟩
    have h3 : (g : ℤ) * g ∣ b ^ 2 - 4 * a * c := dvd_sub h1 h2
    rw [hdisc] at h3
    exact (Int.dvd_neg).mp h3
  have hgg : g * g ∣ D := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact hdvd
  exact Nat.isUnit_iff.mp (hsq g hgg)

/- ### 4. The middle coefficient is odd -/

theorem b_odd_of_disc {D : ℕ} (h3 : D % 4 = 3) {k a b c : ℤ} (hk : 4 * k - 1 = (D : ℤ))
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) :
    ∃ t : ℤ, b = 2 * t + 1 ∧ a * c = t ^ 2 + t + k := by
  have hbmod : b % 2 = 1 := by
    have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by norm_num)
    have hb1 : b % 2 < 2 := Int.emod_lt_of_pos b (by norm_num)
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h | h
    · exfalso
      have h2dvd : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero h
      have h4dvd : (4 : ℤ) ∣ b ^ 2 := by
        obtain ⟨m, hm⟩ := h2dvd
        exact ⟨m ^ 2, by rw [hm]; ring⟩
      have h4D : (4 : ℤ) ∣ (D : ℤ) := by
        have hD : (D : ℤ) = 4 * a * c - b ^ 2 := by linarith [hdisc]
        rw [hD]
        exact dvd_sub ⟨a * c, by ring⟩ h4dvd
      have hDm : (D : ℤ) % 4 = 0 := Int.emod_eq_zero_of_dvd h4D
      have hcast' : ((D : ℤ) % 4) = 3 := by
        have h2 : ((D : ℤ) % 4) = ((D % 4 : ℕ) : ℤ) := by simp
        rw [h2, h3]; norm_num
      rw [hDm] at hcast'
      norm_num at hcast'
    · exact h
  refine ⟨b / 2, ?_, ?_⟩
  · have := Int.ediv_mul_add_emod b 2
    rw [hbmod] at this
    linarith
  · have hb : b = 2 * (b / 2) + 1 := by
      have := Int.ediv_mul_add_emod b 2
      rw [hbmod] at this
      linarith
    have h1 : 4 * (a * c) = 4 * ((b / 2) ^ 2 + (b / 2) + k) := by
      nlinarith [hdisc, hk, hb]
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h1


end QuadFormReduction

/- ## 5. Hermite normal form for ideals of `QuadInt k` -/

def IdealHasHNF (k : ℤ) (I : Ideal (QuadInt k)) : Prop :=
  ∃ (d a t : ℤ), 0 < d ∧ 0 < a ∧ a ∣ t ^ 2 + t + k ∧
    ∀ z : QuadInt k, z ∈ I ↔ ∃ x y : ℤ, z = ⟨d * (a * x + t * y), d * y⟩

theorem ideal_has_hnf {D : ℕ} {k : ℤ} (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) : IdealHasHNF k I := by
  classical
  obtain ⟨z0, hz0I, hz0ne⟩ := (Submodule.ne_bot_iff I).mp hI
  -- ### Step 1: the least positive `x` with `(x,0) ∈ I`
  have hex1 : ∃ n : ℕ, 0 < n ∧ ((n : ℤ) : QuadInt k) ∈ I := by
    have hnorm : 0 < z0.norm := QuadInt.norm_pos hk hD hz0ne
    have hmem : ((z0.norm : ℤ) : QuadInt k) ∈ I := by
      have h := I.mul_mem_left z0.conj hz0I
      rwa [QuadInt.conj_mul_conj] at h
    refine ⟨z0.norm.toNat, ?_, ?_⟩
    · omega
    · have hc : ((z0.norm.toNat : ℕ) : ℤ) = z0.norm := Int.toNat_of_nonneg (le_of_lt hnorm)
      rw [hc]; exact hmem
  set d1 : ℕ := Nat.find hex1 with hd1def
  have hd1pos : 0 < d1 := (Nat.find_spec hex1).1
  have hd1mem : ((d1 : ℤ) : QuadInt k) ∈ I := (Nat.find_spec hex1).2
  have hd1min : ∀ m : ℕ, 0 < m → ((m : ℤ) : QuadInt k) ∈ I → d1 ≤ m := by
    intro m hm hmem
    exact Nat.find_min' hex1 ⟨hm, hmem⟩
  have hd1Z : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1pos
  -- `(x,0) ∈ I ↔ d1 ∣ x`
  have hS1 : ∀ x : ℤ, ((x : QuadInt k) ∈ I) ↔ (d1 : ℤ) ∣ x := by
    intro x
    constructor
    · intro hx
      have hdiv := Int.mul_ediv_add_emod x (d1 : ℤ)
      set r : ℤ := x % (d1 : ℤ) with hr
      have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hd1Z)
      have hrlt : r < (d1 : ℤ) := Int.emod_lt_of_pos x hd1Z
      have hqmem : (((x / (d1 : ℤ) : ℤ) : QuadInt k) * ((d1 : ℤ) : QuadInt k)) ∈ I :=
        I.mul_mem_left _ hd1mem
      have hrmem : (r : QuadInt k) ∈ I := by
        have hsub := I.sub_mem hx hqmem
        have heq : (x : QuadInt k) - (((x / (d1 : ℤ) : ℤ) : QuadInt k) * ((d1 : ℤ) : QuadInt k))
            = (r : QuadInt k) := by
          apply QuadInt.ext
          · simp only [QuadInt.sub_x, QuadInt.mul_x, QuadInt.intCast_x, QuadInt.intCast_y, hr]
            linear_combination -hdiv
          · simp only [QuadInt.sub_y, QuadInt.mul_y, QuadInt.intCast_y, hr]
            ring
        rwa [heq] at hsub
      have hr_eq : r = 0 := by
        by_contra hne
        have hpos : 0 < r := by omega
        have hnat : 0 < r.natAbs := by omega
        have hmemNat : ((r.natAbs : ℤ) : QuadInt k) ∈ I := by
          have hc : ((r.natAbs : ℕ) : ℤ) = r := Int.natAbs_of_nonneg hr0
          rw [hc]; exact hrmem
        have := hd1min r.natAbs hnat hmemNat
        omega
      rw [hr_eq] at hdiv
      exact ⟨x / (d1 : ℤ), by linarith⟩
    · intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      have heq : ((x : ℤ) : QuadInt k) = ((m : ℤ) : QuadInt k) * ((d1 : ℤ) : QuadInt k) := by
        rw [hm, Int.cast_mul, mul_comm]
      rw [heq]
      exact I.mul_mem_left _ hd1mem
  -- ### Step 2: the least positive `y` with `(x,y) ∈ I`
  have hex2 : ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ, (⟨x, (n : ℤ)⟩ : QuadInt k) ∈ I := by
    refine ⟨d1, hd1pos, 0, ?_⟩
    have heq : (⟨0, (d1 : ℤ)⟩ : QuadInt k) = ((d1 : ℤ) : QuadInt k) * ⟨0, 1⟩ := by
      apply QuadInt.ext <;> simp [QuadInt.mul_x, QuadInt.mul_y]
    rw [heq]
    exact I.mul_mem_right _ hd1mem
  set d2 : ℕ := Nat.find hex2 with hd2def
  have hd2pos : 0 < d2 := (Nat.find_spec hex2).1
  obtain ⟨r, hrmem⟩ := (Nat.find_spec hex2).2
  have hd2min : ∀ m : ℕ, 0 < m → (∃ x : ℤ, (⟨x, (m : ℤ)⟩ : QuadInt k) ∈ I) → d2 ≤ m := by
    intro m hm hmem
    exact Nat.find_min' hex2 ⟨hm, hmem⟩
  have hd2Z : (0 : ℤ) < (d2 : ℤ) := by exact_mod_cast hd2pos
  -- `(∃ x, (x,y) ∈ I) ↔ d2 ∣ y`
  have hS2 : ∀ y : ℤ, (∃ x : ℤ, (⟨x, y⟩ : QuadInt k) ∈ I) ↔ (d2 : ℤ) ∣ y := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      have hdiv := Int.mul_ediv_add_emod y (d2 : ℤ)
      set s : ℤ := y % (d2 : ℤ) with hs
      have hs0 : 0 ≤ s := Int.emod_nonneg y (ne_of_gt hd2Z)
      have hslt : s < (d2 : ℤ) := Int.emod_lt_of_pos y hd2Z
      have hqmem : (((y / (d2 : ℤ) : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hs_mem : (⟨x - (y / (d2 : ℤ)) * r, s⟩ : QuadInt k) ∈ I := by
        have hsub := I.sub_mem hx hqmem
        have heq : (⟨x, y⟩ : QuadInt k) - (((y / (d2 : ℤ) : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k))
            = (⟨x - (y / (d2 : ℤ)) * r, s⟩ : QuadInt k) := by
          apply QuadInt.ext
          · simp only [QuadInt.sub_x, QuadInt.mul_x, QuadInt.intCast_x, QuadInt.intCast_y]
            ring
          · simp only [QuadInt.sub_y, QuadInt.mul_y, QuadInt.intCast_x, QuadInt.intCast_y, hs]
            linear_combination -hdiv
        rwa [heq] at hsub
      have hs_eq : s = 0 := by
        by_contra hne
        have hpos : 0 < s := by omega
        have hnat : 0 < s.natAbs := by omega
        have hmemNat : (⟨x - (y / (d2 : ℤ)) * r, (s.natAbs : ℤ)⟩ : QuadInt k) ∈ I := by
          have hc : ((s.natAbs : ℕ) : ℤ) = s := Int.natAbs_of_nonneg hs0
          rw [hc]; exact hs_mem
        have := hd2min s.natAbs hnat ⟨_, hmemNat⟩
        omega
      rw [hs_eq] at hdiv
      exact ⟨y / (d2 : ℤ), by linarith⟩
    · intro hdvd
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨m * r, ?_⟩
      have heq : (⟨m * r, y⟩ : QuadInt k) = ((m : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k) := by
        apply QuadInt.ext
        · simp [QuadInt.mul_x, QuadInt.mul_y]
        · simp [QuadInt.mul_x, QuadInt.mul_y, hm, mul_comm]
      rw [heq]
      exact I.mul_mem_left _ hrmem
  -- ### Step 3: `d2 ∣ d1`, write `d1 = d2 * a`
  have hd2dvd1 : (d2 : ℤ) ∣ (d1 : ℤ) := by
    have hmem : (⟨0, (d1 : ℤ)⟩ : QuadInt k) ∈ I := by
      have heq : (⟨0, (d1 : ℤ)⟩ : QuadInt k) = ((d1 : ℤ) : QuadInt k) * ⟨0, 1⟩ := by
        apply QuadInt.ext <;> simp [QuadInt.mul_x, QuadInt.mul_y]
      rw [heq]
      exact I.mul_mem_right _ hd1mem
    exact (hS2 (d1 : ℤ)).mp ⟨0, hmem⟩
  set a : ℤ := (d1 : ℤ) / (d2 : ℤ) with hadef
  have hd1eq : (d2 : ℤ) * a = (d1 : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod (d1 : ℤ) (d2 : ℤ)
    have hrem : (d1 : ℤ) % (d2 : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd2dvd1
    rw [hrem] at hdiv
    rw [hadef]
    linarith
  have hapos : 0 < a := by nlinarith [hd1Z, hd2Z, hd1eq]
  -- ### Step 4: `d2 ∣ r`, write `r = d2 * t`
  have hd2r : (d2 : ℤ) ∣ r := by
    have hmem : (⟨-(k * (d2 : ℤ)), r + (d2 : ℤ)⟩ : QuadInt k) ∈ I := by
      have heq : (⟨-(k * (d2 : ℤ)), r + (d2 : ℤ)⟩ : QuadInt k)
          = (⟨r, (d2 : ℤ)⟩ : QuadInt k) * ⟨0, 1⟩ := by
        apply QuadInt.ext <;> simp [QuadInt.mul_x, QuadInt.mul_y]
      rw [heq]
      exact I.mul_mem_right _ hrmem
    have hdvd : (d2 : ℤ) ∣ r + (d2 : ℤ) := (hS2 _).mp ⟨_, hmem⟩
    have hdvd' : (d2 : ℤ) ∣ (d2 : ℤ) + r := by rw [add_comm]; exact hdvd
    exact (dvd_add_right (dvd_refl (d2 : ℤ))).mp hdvd'
  set t : ℤ := r / (d2 : ℤ) with htdef
  have hreq : r = (d2 : ℤ) * t := by
    have hdiv := Int.mul_ediv_add_emod r (d2 : ℤ)
    have hrem : r % (d2 : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd2r
    rw [hrem] at hdiv
    rw [htdef]
    linarith
  -- ### Step 5: the classification of the elements of `I`
  have hclass : ∀ z : QuadInt k, z ∈ I ↔ ∃ x y : ℤ, z = ⟨(d2 : ℤ) * (a * x + t * y), (d2 : ℤ) * y⟩ := by
    intro z
    constructor
    · intro hz
      have hy : (d2 : ℤ) ∣ z.y := (hS2 z.y).mp ⟨z.x, by simpa using hz⟩
      obtain ⟨y, hyeq⟩ := hy
      have hmem1 : (((y : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hsub := I.sub_mem hz hmem1
      have hz1 : z - (((y : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k))
          = (⟨z.x - y * r, 0⟩ : QuadInt k) := by
        apply QuadInt.ext
        · simp [QuadInt.mul_x, QuadInt.mul_y]
        · simp [QuadInt.mul_x, QuadInt.mul_y, hyeq]
          ring
      have hd1dvd : (d1 : ℤ) ∣ z.x - y * r := by
        have hcast : ((z.x - y * r : ℤ) : QuadInt k) = ⟨z.x - y * r, 0⟩ := by apply QuadInt.ext <;> simp
        have hmem2 : ((z.x - y * r : ℤ) : QuadInt k) ∈ I := by
          rw [hcast, ← hz1]; exact hsub
        exact (hS1 _).mp hmem2
      obtain ⟨x, hxeq⟩ := hd1dvd
      refine ⟨x, y, ?_⟩
      apply QuadInt.ext
      · linear_combination hxeq + y * hreq - x * hd1eq
      · exact hyeq
    · rintro ⟨x, y, rfl⟩
      have hmem1 : (((x : ℤ) : QuadInt k) * ((d1 : ℤ) : QuadInt k)) ∈ I :=
        I.mul_mem_left _ hd1mem
      have hmem2 : (((y : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hsum := I.add_mem hmem1 hmem2
      have heq : (((x : ℤ) : QuadInt k) * ((d1 : ℤ) : QuadInt k)
            + ((y : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k))
          = (⟨(d2 : ℤ) * (a * x + t * y), (d2 : ℤ) * y⟩ : QuadInt k) := by
        apply QuadInt.ext
        · simp only [QuadInt.add_x, QuadInt.mul_x, QuadInt.intCast_x, QuadInt.intCast_y]
          linear_combination -x * hd1eq + y * hreq
        · simp only [QuadInt.add_y, QuadInt.mul_y, QuadInt.intCast_x, QuadInt.intCast_y]
          ring
      rwa [heq] at hsum
  -- ### Step 6: `a ∣ t^2 + t + k`
  have hadvd : a ∣ t ^ 2 + t + k := by
    have hmem : (⟨-(d2 : ℤ) * (t ^ 2 + t + k), 0⟩ : QuadInt k) ∈ I := by
      have hb1 : ((⟨r, (d2 : ℤ)⟩ : QuadInt k) * ⟨0, 1⟩) ∈ I :=
        I.mul_mem_right _ hrmem
      have hb2 : (((t + 1 : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k)) ∈ I :=
        I.mul_mem_left _ hrmem
      have hsub := I.sub_mem hb1 hb2
      have heq : ((⟨r, (d2 : ℤ)⟩ : QuadInt k) * ⟨0, 1⟩
            - ((t + 1 : ℤ) : QuadInt k) * (⟨r, (d2 : ℤ)⟩ : QuadInt k))
          = (⟨-(d2 : ℤ) * (t ^ 2 + t + k), 0⟩ : QuadInt k) := by
        apply QuadInt.ext
        · simp only [QuadInt.sub_x, QuadInt.mul_x, QuadInt.intCast_x, QuadInt.intCast_y, hreq]
          ring
        · simp only [QuadInt.sub_y, QuadInt.mul_y, QuadInt.intCast_x, QuadInt.intCast_y, hreq]
          ring
      rwa [heq] at hsub
    have hcast2 : ((-(d2 : ℤ) * (t ^ 2 + t + k) : ℤ) : QuadInt k) =
        ⟨-(d2 : ℤ) * (t ^ 2 + t + k), 0⟩ := by
      apply QuadInt.ext <;> simp only [QuadInt.intCast_x, QuadInt.intCast_y]
    have hd1dvd : (d1 : ℤ) ∣ -(d2 : ℤ) * (t ^ 2 + t + k) := (hS1 _).mp (by rwa [hcast2])
    have h1 : (d2 : ℤ) * a ∣ (d2 : ℤ) * (-(t ^ 2 + t + k)) := by
      rw [hd1eq]
      have heq : -(d2 : ℤ) * (t ^ 2 + t + k) = (d2 : ℤ) * (-(t ^ 2 + t + k)) := by ring
      rw [heq] at hd1dvd
      exact hd1dvd
    have h2 : a ∣ -(t ^ 2 + t + k) := (Int.mul_dvd_mul_iff_left (ne_of_gt hd2Z)).mp h1
    exact Int.dvd_neg.mp h2
  exact ⟨(d2 : ℤ), a, t, hd2Z, hapos, hadvd, hclass⟩

/-- Membership in the product `span {c} * I` of a principal ideal with `I`. -/
theorem mem_span_singleton_mul_iff {R : Type*} [CommRing R] (c : R) (I : Ideal R) (z : R) :
    z ∈ Ideal.span {c} * I ↔ ∃ w ∈ I, c * w = z := by
  constructor
  · intro hz
    let S : Submodule R R :=
      { carrier := {z : R | ∃ w ∈ I, c * w = z}
        zero_mem' := ⟨0, I.zero_mem, by rw [mul_zero]⟩
        add_mem' := by
          rintro p q ⟨wp, hwp, rfl⟩ ⟨wq, hwq, rfl⟩
          exact ⟨wp + wq, I.add_mem hwp hwq, by rw [mul_add]⟩
        smul_mem' := by
          rintro r p ⟨wp, hwp, rfl⟩
          exact ⟨r * wp, I.mul_mem_left r hwp, by rw [smul_eq_mul]; ring⟩ }
    have hle : Ideal.span {c} * I ≤ S := by
      rw [Ideal.mul_le]
      intro p hp q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hp
      exact ⟨r * q, I.mul_mem_left r hq, by ring⟩
    exact hle hz
  · rintro ⟨w, hw, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton c)) hw

/-- The middle coefficient of a form of discriminant `-D` in terms of its half. -/
theorem coeff_eq {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : QuadFormReduction.Form D) :
    f.val.2.1 = 2 * ((f.val.2.1 - 1) / 2) + 1 ∧
    f.val.1 * f.val.2.2 = ((f.val.2.1 - 1) / 2) ^ 2 + ((f.val.2.1 - 1) / 2) + k := by
  obtain ⟨t, hbt, hac⟩ := QuadFormReduction.b_odd_of_disc h3 hk f.property.2.1
  have ht : (f.val.2.1 - 1) / 2 = t := by
    rw [hbt]
    rw [show (2 * t + 1 - 1 : ℤ) = 2 * t by ring]
    exact Int.mul_ediv_cancel_left t (by norm_num : (2 : ℤ) ≠ 0)
  exact ⟨by rw [ht, hbt], by rw [ht, hac]⟩

/-- The ideal attached to a primitive positive-definite form of discriminant `-D`. -/
def formToIdeal {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : QuadFormReduction.Form D) : Ideal (QuadInt k) where
  carrier := {z : QuadInt k | ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩}
  zero_mem' := ⟨0, 0, by apply QuadInt.ext <;> simp⟩
  add_mem' := by
    rintro p q ⟨xp, yp, rfl⟩ ⟨xq, yq, rfl⟩
    exact ⟨xp + xq, yp + yq, by apply QuadInt.ext <;> simp <;> ring⟩
  smul_mem' := by
    intro r z hz
    obtain ⟨x, y, rfl⟩ := hz
    obtain ⟨p, s⟩ := r
    obtain ⟨hbt, hac⟩ := coeff_eq h3 hk f
    refine ⟨p * x - s * ((f.val.2.1 - 1) / 2) * x - s * f.val.2.2 * y,
            p * y + s * f.val.1 * x + s * ((f.val.2.1 - 1) / 2) * y + s * y, ?_⟩
    apply QuadInt.ext
    · simp only [smul_eq_mul, QuadInt.mul_x, QuadInt.mul_y]
      linear_combination s * y * hac
    · simp only [smul_eq_mul, QuadInt.mul_x, QuadInt.mul_y]
      ring

theorem formToIdeal_mem_iff {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : QuadFormReduction.Form D) (z : QuadInt k) :
    z ∈ formToIdeal h3 hk f ↔
      ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩ :=
  Iff.rfl

theorem formToIdeal_ne_bot {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    (f : QuadFormReduction.Form D) : formToIdeal h3 hk f ≠ ⊥ := by
  intro hbot
  have hmem : (⟨f.val.1, 0⟩ : QuadInt k) ∈ formToIdeal h3 hk f := by
    rw [formToIdeal_mem_iff]
    exact ⟨1, 0, by apply QuadInt.ext <;> simp⟩
  rw [hbot] at hmem
  simp only [Submodule.mem_bot] at hmem
  have hx : f.val.1 = 0 := by
    have := congrArg QuadInt.x hmem
    simpa using this
  linarith [f.property.1]

theorem formToIdeal_proper_equiv {D : ℕ} {k : ℤ} (h3 : D % 4 = 3) (hk : 4 * k - 1 = (D : ℤ))
    {f g : QuadFormReduction.Form D} (hfg : QuadFormReduction.proper f g) :
    ∃ l m : QuadInt k, l ≠ 0 ∧ m ≠ 0 ∧
      Ideal.span {l} * formToIdeal h3 hk f = Ideal.span {m} * formToIdeal h3 hk g := by
  classical
  obtain ⟨u, v, w, zz, hdet, heval⟩ := hfg
  obtain ⟨hbtf, hacf⟩ := coeff_eq h3 hk f
  obtain ⟨hbtg, hacg⟩ := coeff_eq h3 hk g
  set tf : ℤ := (f.val.2.1 - 1) / 2 with htf
  set tg : ℤ := (g.val.2.1 - 1) / 2 with htg
  set α : QuadInt k := ⟨f.val.1, 0⟩ with hα
  set β : QuadInt k := ⟨tf, 1⟩ with hβ
  set α' : QuadInt k := ⟨g.val.1, 0⟩ with hα'
  set β' : QuadInt k := ⟨tg, 1⟩ with hβ'
  set α₁ : QuadInt k := u • α' + w • β' with hα₁
  set β₁ : QuadInt k := v • α' + zz • β' with hβ₁
  -- basic combination identities
  have hfcomb : ∀ x y : ℤ, x • α + y • β = (⟨f.val.1 * x + tf * y, y⟩ : QuadInt k) := by
    intro x y
    apply QuadInt.ext <;>
      simp only [hα, hβ, QuadInt.zsmul_x, QuadInt.zsmul_y, QuadInt.add_x, QuadInt.add_y] <;> ring
  have hα'β' : ∀ X Y : ℤ, X • α' + Y • β' = (⟨g.val.1 * X + tg * Y, Y⟩ : QuadInt k) := by
    intro X Y
    apply QuadInt.ext <;>
      simp only [hα', hβ', QuadInt.zsmul_x, QuadInt.zsmul_y, QuadInt.add_x, QuadInt.add_y] <;> ring
  have hα₁β₁ : ∀ x y : ℤ, x • α₁ + y • β₁ =
      (u * x + v * y) • α' + (w * x + zz * y) • β' := by
    intro x y
    rw [hα₁, hβ₁]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  -- membership descriptions
  have hfcar : ∀ z : QuadInt k, z ∈ formToIdeal h3 hk f ↔ ∃ x y : ℤ, z = x • α + y • β := by
    intro z
    rw [formToIdeal_mem_iff]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, y, ?_⟩
      rw [hxy, hfcomb x y, ← htf]
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, y, ?_⟩
      rw [hxy, hfcomb x y, ← htf]
  have hgcar : ∀ z : QuadInt k, z ∈ formToIdeal h3 hk g ↔ ∃ x y : ℤ, z = x • α₁ + y • β₁ := by
    intro z
    rw [formToIdeal_mem_iff]
    constructor
    · rintro ⟨X, Y, hXY⟩
      refine ⟨zz * X - v * Y, -w * X + u * Y, ?_⟩
      have hXu : u * (zz * X - v * Y) + v * (-w * X + u * Y) = X := by
        linear_combination X * hdet
      have hYw : w * (zz * X - v * Y) + zz * (-w * X + u * Y) = Y := by
        linear_combination Y * hdet
      rw [hXY, hα₁β₁, hXu, hYw, hα'β' X Y, ← htg]
    · rintro ⟨x, y, hxy⟩
      refine ⟨u * x + v * y, w * x + zz * y, ?_⟩
      rw [hxy, hα₁β₁ x y, hα'β' (u * x + v * y) (w * x + zz * y), ← htg]
  -- norm computations
  have hnorm : ∀ X Y : ℤ, (X • α' + Y • β').norm = g.val.1 * QuadFormReduction.evaluate g X Y := by
    intro X Y
    rw [hα'β' X Y]
    simp only [QuadInt.norm_x, QuadFormReduction.evaluate]
    linear_combination -g.val.1 * X * Y * hbtg - Y ^ 2 * hacg
  have hnorm2 : ∀ x y : ℤ, (x • α₁ + y • β₁).norm = g.val.1 * QuadFormReduction.evaluate f x y := by
    intro x y
    rw [hα₁β₁ x y, hnorm (u * x + v * y) (w * x + zz * y), ← heval x y]
  have hα₁norm : α₁.norm = g.val.1 * f.val.1 := by
    have h : (1 : ℤ) • α₁ + (0 : ℤ) • β₁ = α₁ := by simp
    rw [← h, hnorm2 1 0]
    simp only [QuadFormReduction.evaluate]
    ring
  have hβ₁norm : β₁.norm = g.val.1 * f.val.2.2 := by
    have h : (0 : ℤ) • α₁ + (1 : ℤ) • β₁ = β₁ := by simp
    rw [← h, hnorm2 0 1]
    simp only [QuadFormReduction.evaluate]
    ring
  have hsum_norm : (α₁ + β₁).norm = g.val.1 * QuadFormReduction.evaluate f 1 1 := by
    have h : (1 : ℤ) • α₁ + (1 : ℤ) • β₁ = α₁ + β₁ := by simp
    rw [← h, hnorm2 1 1]
  -- (iii)
  have hiii : α₁ * α₁.conj = α' * α := by
    rw [QuadInt.mul_conj, hα₁norm, hα', hα]
    apply QuadInt.ext <;> simp [QuadInt.mul_x, QuadInt.mul_y]
  -- (iv)
  have hdet_y : (β₁ * α₁.conj).y = g.val.1 := by
    rw [QuadInt.mul_conj_y, hα₁, hβ₁, QuadInt.det_linear_comb u v w zz α' β', hdet, one_mul]
    simp [QuadInt.det_apply, hα', hβ']
  have hiv : β₁ * α₁.conj = α' * β := by
    apply QuadInt.ext
    · rw [show (α' * β).x = g.val.1 * tf from by
            rw [hα', hβ]; simp only [QuadInt.mul_x, QuadInt.mul_y]; ring]
      have hxy := QuadInt.two_mul_mul_conj_x_add_y α₁ β₁
      rw [hdet_y, hsum_norm, hα₁norm, hβ₁norm] at hxy
      have hE : QuadFormReduction.evaluate f 1 1 = f.val.1 + f.val.2.1 + f.val.2.2 := by
        simp only [QuadFormReduction.evaluate]; ring
      rw [hE, hbtf] at hxy
      linarith
    · rw [hdet_y, hα', hβ]; simp only [QuadInt.mul_x, QuadInt.mul_y]; ring
  -- (v)
  refine ⟨α', α₁.conj, ?_, ?_, ?_⟩
  · intro h
    have : g.val.1 = 0 := by simpa [hα'] using congrArg QuadInt.x h
    linarith [g.property.1]
  · intro hconj
    have hα₁0 : α₁ = 0 := by
      have h1 : α₁.x + α₁.y = 0 := by
        have := congrArg QuadInt.x hconj
        simpa [QuadInt.conj] using this
      have h2 : α₁.y = 0 := by
        have := congrArg QuadInt.y hconj
        simpa [QuadInt.conj] using this
      apply QuadInt.ext <;> simp only [QuadInt.zero_x, QuadInt.zero_y]
      · linarith [h1, h2]
      · exact h2
    have hnorm0 : α₁.norm = 0 := by rw [hα₁0]; simp [QuadInt.norm]
    rw [hα₁norm] at hnorm0
    nlinarith [f.property.1, g.property.1, hnorm0]
  · have hkey : ∀ x y : ℤ, α₁.conj * (x • α₁ + y • β₁) = α' * (x • α + y • β) := by
      intro x y
      have h1 : α₁.conj * α₁ = α' * α := by rw [mul_comm α₁.conj α₁]; exact hiii
      have h2 : α₁.conj * β₁ = α' * β := by rw [mul_comm α₁.conj β₁]; exact hiv
      simp only [zsmul_eq_mul]
      linear_combination (x : QuadInt k) * h1 + (y : QuadInt k) * h2
    ext q
    rw [mem_span_singleton_mul_iff, mem_span_singleton_mul_iff]
    constructor
    · rintro ⟨wf, hwf, hwfq⟩
      rw [hfcar] at hwf
      obtain ⟨x, y, rfl⟩ := hwf
      refine ⟨x • α₁ + y • β₁, ?_, ?_⟩
      · rw [hgcar]; exact ⟨x, y, rfl⟩
      · rw [hkey x y]; exact hwfq
    · rintro ⟨wg, hwg, hwgq⟩
      rw [hgcar] at hwg
      obtain ⟨x, y, rfl⟩ := hwg
      refine ⟨x • α + y • β, ?_, ?_⟩
      · rw [hfcar]; exact ⟨x, y, rfl⟩
      · rw [← hkey x y]; exact hwgq

section ClassGroupEquiv
open QuadFormReduction

/-- For `D ≡ 3 (mod 4)` a form of discriminant `-D` has `b = 2 t + 1` with `t = (b-1)/2`
and `a * c = t² + t + k`. -/
theorem b_odd_of_disc_half {D : ℕ} (h3 : D % 4 = 3) {k a b c : ℤ} (hk : 4 * k - 1 = (D : ℤ))
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) :
    b = 2 * ((b - 1) / 2) + 1 ∧ a * c = ((b - 1) / 2) ^ 2 + ((b - 1) / 2) + k := by
  have hodd : Odd b := by
    rw [Int.not_even_iff_odd.symm]
    intro hev
    obtain ⟨m, rfl⟩ := hev
    have h4 : (4 : ℤ) ∣ (D : ℤ) := by
      have : (D : ℤ) = 4 * (a * c - m ^ 2) := by nlinarith [hdisc]
      exact ⟨a * c - m ^ 2, by rw [this]⟩
    have h0 : D % 4 = 0 := by
      have := Int.emod_eq_zero_of_dvd h4
      omega
    omega
  obtain ⟨m, hm⟩ := hodd
  have hb2 : (2 : ℤ) ∣ (b - 1) := ⟨m, by omega⟩
  have hbt : b = 2 * ((b - 1) / 2) + 1 := by
    have := Int.ediv_mul_cancel hb2
    omega
  refine ⟨hbt, ?_⟩
  nlinarith [hdisc, hk, hbt]

/- ## Hermite normal forms of ideals -/

/-- The data of a Hermite normal form of an ideal. -/
structure HNFData (k : ℤ) (I : Ideal (QuadInt k)) where
  d : ℤ
  a : ℤ
  t : ℤ
  hd : 0 < d
  ha : 0 < a
  hdiv : a ∣ t ^ 2 + t + k
  hmem : ∀ z : QuadInt k, z ∈ I ↔ ∃ x y : ℤ, z = ⟨d * (a * x + t * y), d * y⟩

noncomputable def HNFData.of {k : ℤ} {I : Ideal (QuadInt k)} (h : IdealHasHNF k I) :
    HNFData k I :=
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨Classical.choose h,
   Classical.choose (Classical.choose_spec h),
   Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
   hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

variable {D : ℕ} {k : ℤ}

/-- The `c` coefficient attached to the HNF of an ideal. -/
noncomputable def hnfC (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) : ℤ :=
  ((HNFData.of (hHNF I hI)).t ^ 2 + (HNFData.of (hHNF I hI)).t + k) / (HNFData.of (hHNF I hI)).a

theorem hnfC_mul (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (HNFData.of (hHNF I hI)).a * hnfC hHNF I hI =
      (HNFData.of (hHNF I hI)).t ^ 2 + (HNFData.of (hHNF I hI)).t + k := by
  rw [hnfC, mul_comm]
  exact Int.ediv_mul_cancel (HNFData.of (hHNF I hI)).hdiv

/-- The positive definite binary quadratic form attached to the HNF of an ideal. -/
noncomputable def hnfForm
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) : Form D :=
  ⟨((HNFData.of (hHNF I hI)).a, 2 * (HNFData.of (hHNF I hI)).t + 1, hnfC hHNF I hI), by
    have hc := hnfC_mul hHNF I hI
    have hdisc : (2 * (HNFData.of (hHNF I hI)).t + 1) ^ 2 -
        4 * (HNFData.of (hHNF I hI)).a * hnfC hHNF I hI = -(D : ℤ) := by
      nlinarith [hc, hk]
    exact ⟨(HNFData.of (hHNF I hI)).ha, hdisc, hAutoPrim _ _ _ hdisc⟩⟩

@[simp] theorem hnfForm_val₁ {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfForm hAutoPrim hk hHNF I hI).val.1 = (HNFData.of (hHNF I hI)).a := rfl

@[simp] theorem hnfForm_val₂₁ {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfForm hAutoPrim hk hHNF I hI).val.2.1 = 2 * (HNFData.of (hHNF I hI)).t + 1 := rfl

@[simp] theorem hnfForm_val₂₂ {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfForm hAutoPrim hk hHNF I hI).val.2.2 = hnfC hHNF I hI := rfl

/- ## The ideal–form correspondence -/


noncomputable def hnfAlpha
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) : QuadInt k :=
  ⟨(HNFData.of (hHNF I hI)).d * (HNFData.of (hHNF I hI)).a, 0⟩

noncomputable def hnfBeta
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) : QuadInt k :=
  ⟨(HNFData.of (hHNF I hI)).d * (HNFData.of (hHNF I hI)).t, (HNFData.of (hHNF I hI)).d⟩

@[simp] theorem hnfAlpha_x
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfAlpha hHNF I hI).x = (HNFData.of (hHNF I hI)).d * (HNFData.of (hHNF I hI)).a := rfl

@[simp] theorem hnfAlpha_y
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfAlpha hHNF I hI).y = 0 := rfl

@[simp] theorem hnfBeta_x
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfBeta hHNF I hI).x = (HNFData.of (hHNF I hI)).d * (HNFData.of (hHNF I hI)).t := rfl

@[simp] theorem hnfBeta_y
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    (hnfBeta hHNF I hI).y = (HNFData.of (hHNF I hI)).d := rfl

theorem two_mul_add_one_sub_one_div_two (t : ℤ) : (2 * t + 1 - 1) / 2 = t := by
  have h : (2 : ℤ) * t + 1 - 1 = 2 * t := by ring
  rw [h, Int.mul_ediv_cancel_left t (show (2 : ℤ) ≠ 0 by norm_num)]

theorem hnf_det_pos
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    0 < QuadInt.det (hnfAlpha hHNF I hI) (hnfBeta hHNF I hI) := by
  have hd : 0 < (HNFData.of (hHNF I hI)).d := (HNFData.of (hHNF I hI)).hd
  have ha : 0 < (HNFData.of (hHNF I hI)).a := (HNFData.of (hHNF I hI)).ha
  have hdet : QuadInt.det (hnfAlpha hHNF I hI) (hnfBeta hHNF I hI)
      = (HNFData.of (hHNF I hI)).d * (HNFData.of (hHNF I hI)).a
        * (HNFData.of (hHNF I hI)).d := by
    simp [QuadInt.det_apply]
  rw [hdet]
  exact mul_pos (mul_pos hd ha) hd

theorem hnf_mem
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) (z : QuadInt k) :
    z ∈ I ↔ ∃ x y : ℤ, z = x • hnfAlpha hHNF I hI + y • hnfBeta hHNF I hI := by
  rw [(HNFData.of (hHNF I hI)).hmem z]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by apply QuadInt.ext <;> simp <;> ring⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by apply QuadInt.ext <;> simp <;> ring⟩

theorem hnf_norm
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) (x y : ℤ) :
    (x • hnfAlpha hHNF I hI + y • hnfBeta hHNF I hI).norm
      = QuadInt.det (hnfAlpha hHNF I hI) (hnfBeta hHNF I hI)
        * evaluate (hnfForm hAutoPrim hk hHNF I hI) x y := by
  have hc := hnfC_mul hHNF I hI
  simp only [QuadInt.norm_x, QuadInt.det_apply, QuadInt.zsmul_x, QuadInt.zsmul_y,
    QuadInt.add_x, QuadInt.add_y, hnfAlpha_x, hnfAlpha_y, hnfBeta_x, hnfBeta_y,
    hnfForm_val₁, hnfForm_val₂₁, hnfForm_val₂₂, evaluate]
  linear_combination -((HNFData.of (hHNF I hI)).d ^ 2 * y ^ 2) * hc

theorem proper_of_same_lattice {D : ℕ} {k : ℤ}
    (α₁ β₁ α₂ β₂ : QuadInt k) (f₁ f₂ : Form D)
    (hd1 : 0 < QuadInt.det α₁ β₁) (hd2 : 0 < QuadInt.det α₂ β₂)
    (hn1 : ∀ x y : ℤ, (x • α₁ + y • β₁).norm = QuadInt.det α₁ β₁ * evaluate f₁ x y)
    (hn2 : ∀ x y : ℤ, (x • α₂ + y • β₂).norm = QuadInt.det α₂ β₂ * evaluate f₂ x y)
    (h12 : ∀ x y : ℤ, ∃ X Y : ℤ, x • α₁ + y • β₁ = X • α₂ + Y • β₂)
    (h21 : ∀ X Y : ℤ, ∃ x y : ℤ, X • α₂ + Y • β₂ = x • α₁ + y • β₁) :
    proper f₁ f₂ := by
  obtain ⟨u, w, huw⟩ := h12 1 0
  obtain ⟨v, z, hvz⟩ := h12 0 1
  obtain ⟨u', w', hu'w'⟩ := h21 1 0
  obtain ⟨v', z', hv'z'⟩ := h21 0 1
  have hα₁ : α₁ = u • α₂ + w • β₂ := by simpa using huw
  have hβ₁ : β₁ = v • α₂ + z • β₂ := by simpa using hvz
  have hα₂ : α₂ = u' • α₁ + w' • β₁ := by simpa using hu'w'
  have hβ₂ : β₂ = v' • α₁ + z' • β₁ := by simpa using hv'z'
  have e1 : QuadInt.det α₁ β₁ = (u * z - v * w) * QuadInt.det α₂ β₂ := by
    rw [hα₁, hβ₁]
    exact QuadInt.det_linear_comb u v w z α₂ β₂
  have e2 : QuadInt.det α₂ β₂ = (u' * z' - v' * w') * QuadInt.det α₁ β₁ := by
    rw [hα₂, hβ₂]
    exact QuadInt.det_linear_comb u' v' w' z' α₁ β₁
  have hs : u * z - v * w = 1 := by
    have hpos : 0 < u * z - v * w :=
      pos_of_mul_pos_left (e1 ▸ hd1) (le_of_lt hd2)
    have hprod : (u * z - v * w) * (u' * z' - v' * w') = 1 := by
      have h12' : ((u * z - v * w) * (u' * z' - v' * w')) * QuadInt.det α₁ β₁ =
          1 * QuadInt.det α₁ β₁ := by
        linear_combination -e1 - (u * z - v * w) * e2
      exact mul_right_cancel₀ (ne_of_gt hd1) h12'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h <;> omega
  have hdet : QuadInt.det α₁ β₁ = QuadInt.det α₂ β₂ := by
    rw [hs] at e1
    simpa using e1
  refine ⟨u, v, w, z, hs, ?_⟩
  intro x y
  have hlin : x • α₁ + y • β₁ = (x * u + y * v) • α₂ + (x * w + y * z) • β₂ := by
    rw [hα₁, hβ₁]
    apply QuadInt.ext <;> simp <;> ring
  have h1 := hn1 x y
  have h2 := hn2 (x * u + y * v) (x * w + y * z)
  rw [hlin] at h1
  rw [hdet] at h1
  have heq : QuadInt.det α₂ β₂ * evaluate f₁ x y
      = QuadInt.det α₂ β₂ * evaluate f₂ (x * u + y * v) (x * w + y * z) := by
    rw [← h1, h2]
  have hc := mul_left_cancel₀ (ne_of_gt hd2) heq
  rw [show x * u + y * v = u * x + v * y by ring,
      show x * w + y * z = w * x + z * y by ring] at hc
  exact hc

theorem hnfForm_proper_of_mk0_eq {D : ℕ} {k : ℤ} [IsDedekindDomain (QuadInt k)]
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ)) (hD : 0 < D)
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (I J : nonZeroDivisors (Ideal (QuadInt k)))
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    proper (hnfForm hAutoPrim hk hHNF (I : Ideal (QuadInt k)) (mem_nonZeroDivisors_iff_ne_zero.mp I.2))
      (hnfForm hAutoPrim hk hHNF (J : Ideal (QuadInt k)) (mem_nonZeroDivisors_iff_ne_zero.mp J.2)) := by
  have hI : (I : Ideal (QuadInt k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have hJ : (J : Ideal (QuadInt k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.2
  obtain ⟨l, m, hl, hm, hspan⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have hLn : 0 < l.norm := QuadInt.norm_pos hk hD hl
  have hMn : 0 < m.norm := QuadInt.norm_pos hk hD hm
  have hd1 : 0 < QuadInt.det (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI)
      (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI) := by
    rw [QuadInt.det_mul_left]
    exact mul_pos hLn (hnf_det_pos hHNF (I : Ideal (QuadInt k)) hI)
  have hd2 : 0 < QuadInt.det (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ)
      (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ) := by
    rw [QuadInt.det_mul_left]
    exact mul_pos hMn (hnf_det_pos hHNF (J : Ideal (QuadInt k)) hJ)
  have hL : ∀ x y : ℤ, x • (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI)
      + y • (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI)
      = l * (x • hnfAlpha hHNF (I : Ideal (QuadInt k)) hI
        + y • hnfBeta hHNF (I : Ideal (QuadInt k)) hI) := by
    intro x y; apply QuadInt.ext <;> simp <;> ring
  have hM : ∀ x y : ℤ, x • (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ)
      + y • (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ)
      = m * (x • hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ
        + y • hnfBeta hHNF (J : Ideal (QuadInt k)) hJ) := by
    intro x y; apply QuadInt.ext <;> simp <;> ring
  have hn1 : ∀ x y : ℤ,
      (x • (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI)
        + y • (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI)).norm
      = QuadInt.det (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI)
          (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI)
        * evaluate (hnfForm hAutoPrim hk hHNF (I : Ideal (QuadInt k)) hI) x y := by
    intro x y
    rw [hL x y, QuadInt.norm_mul, hnf_norm hAutoPrim hk hHNF (I : Ideal (QuadInt k)) hI x y,
      QuadInt.det_mul_left]
    ring
  have hn2 : ∀ x y : ℤ,
      (x • (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ)
        + y • (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ)).norm
      = QuadInt.det (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ)
          (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ)
        * evaluate (hnfForm hAutoPrim hk hHNF (J : Ideal (QuadInt k)) hJ) x y := by
    intro x y
    rw [hM x y, QuadInt.norm_mul, hnf_norm hAutoPrim hk hHNF (J : Ideal (QuadInt k)) hJ x y,
      QuadInt.det_mul_left]
    ring
  have h12 : ∀ x y : ℤ, ∃ X Y : ℤ,
      x • (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI)
        + y • (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI)
      = X • (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ)
        + Y • (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ) := by
    intro x y
    have hwI : x • hnfAlpha hHNF (I : Ideal (QuadInt k)) hI
        + y • hnfBeta hHNF (I : Ideal (QuadInt k)) hI ∈ (I : Ideal (QuadInt k)) :=
      (hnf_mem hHNF (I : Ideal (QuadInt k)) hI _).mpr ⟨x, y, rfl⟩
    have hmem1 : l * (x • hnfAlpha hHNF (I : Ideal (QuadInt k)) hI
        + y • hnfBeta hHNF (I : Ideal (QuadInt k)) hI) ∈
        Ideal.span {l} * (I : Ideal (QuadInt k)) :=
      (mem_span_singleton_mul_iff l (I : Ideal (QuadInt k)) _).mpr ⟨_, hwI, rfl⟩
    rw [hspan] at hmem1
    obtain ⟨w, hwJ, hweq⟩ := (mem_span_singleton_mul_iff m (J : Ideal (QuadInt k)) _).mp hmem1
    obtain ⟨X, Y, hXY⟩ := (hnf_mem hHNF (J : Ideal (QuadInt k)) hJ w).mp hwJ
    refine ⟨X, Y, ?_⟩
    rw [hL x y, ← hweq, hXY]
    apply QuadInt.ext <;> simp <;> ring
  have h21 : ∀ X Y : ℤ, ∃ x y : ℤ,
      X • (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ)
        + Y • (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ)
      = x • (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI)
        + y • (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI) := by
    intro X Y
    have hwJ : X • hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ
        + Y • hnfBeta hHNF (J : Ideal (QuadInt k)) hJ ∈ (J : Ideal (QuadInt k)) :=
      (hnf_mem hHNF (J : Ideal (QuadInt k)) hJ _).mpr ⟨X, Y, rfl⟩
    have hmem2 : m * (X • hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ
        + Y • hnfBeta hHNF (J : Ideal (QuadInt k)) hJ) ∈
        Ideal.span {m} * (J : Ideal (QuadInt k)) :=
      (mem_span_singleton_mul_iff m (J : Ideal (QuadInt k)) _).mpr ⟨_, hwJ, rfl⟩
    rw [← hspan] at hmem2
    obtain ⟨w, hwI, hweq⟩ := (mem_span_singleton_mul_iff l (I : Ideal (QuadInt k)) _).mp hmem2
    obtain ⟨x, y, hxy⟩ := (hnf_mem hHNF (I : Ideal (QuadInt k)) hI w).mp hwI
    refine ⟨x, y, ?_⟩
    rw [hM X Y, ← hweq, hxy]
    apply QuadInt.ext <;> simp <;> ring
  exact proper_of_same_lattice
    (l * hnfAlpha hHNF (I : Ideal (QuadInt k)) hI) (l * hnfBeta hHNF (I : Ideal (QuadInt k)) hI)
    (m * hnfAlpha hHNF (J : Ideal (QuadInt k)) hJ) (m * hnfBeta hHNF (J : Ideal (QuadInt k)) hJ)
    (hnfForm hAutoPrim hk hHNF (I : Ideal (QuadInt k)) hI)
    (hnfForm hAutoPrim hk hHNF (J : Ideal (QuadInt k)) hJ)
    hd1 hd2 hn1 hn2 h12 h21

theorem hnf_span_formToIdeal {D : ℕ} {k : ℤ}
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hk : 4 * k - 1 = (D : ℤ))
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (formToIdeal : Form D → Ideal (QuadInt k))
    (hFormMem : ∀ (f : Form D) (z : QuadInt k),
      z ∈ formToIdeal f ↔ ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩)
    (I : Ideal (QuadInt k)) (hI : I ≠ ⊥) :
    Ideal.span {(⟨(HNFData.of (hHNF I hI)).d, 0⟩ : QuadInt k)}
      * formToIdeal (hnfForm hAutoPrim hk hHNF I hI) = I := by
  ext z
  rw [mem_span_singleton_mul_iff, (HNFData.of (hHNF I hI)).hmem z]
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨x, y, hxy⟩ := (hFormMem _ w).mp hw
    refine ⟨x, y, ?_⟩
    rw [← hzw, hxy]
    apply QuadInt.ext <;> simp only [QuadInt.mul_x, QuadInt.mul_y, hnfForm_val₁, hnfForm_val₂₁,
      two_mul_add_one_sub_one_div_two] <;> ring
  · rintro ⟨x, y, hxy⟩
    refine ⟨(⟨(HNFData.of (hHNF I hI)).a * x + (HNFData.of (hHNF I hI)).t * y, y⟩ : QuadInt k),
      (hFormMem _ _).mpr ⟨x, y, ?_⟩, ?_⟩
    · apply QuadInt.ext <;> simp only [hnfForm_val₁, hnfForm_val₂₁,
        two_mul_add_one_sub_one_div_two]
    · rw [hxy]
      apply QuadInt.ext <;> simp only [QuadInt.mul_x, QuadInt.mul_y] <;> ring

theorem classGroup_equiv_quot_proper_of_parts
    (D : ℕ) (_hsq : Squarefree D) (h3 : D % 4 = 3) (k : ℤ) (hk : 4 * k - 1 = (D : ℤ))
    [IsDedekindDomain (QuadInt k)]
    (hAutoPrim : ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(D : ℤ) → Int.gcd (Int.gcd a b) c = 1)
    (hHNF : ∀ I : Ideal (QuadInt k), I ≠ ⊥ → IdealHasHNF k I)
    (formToIdeal : Form D → Ideal (QuadInt k))
    (hFormMem : ∀ (f : Form D) (z : QuadInt k), z ∈ formToIdeal f ↔ ∃ x y : ℤ, z = ⟨f.val.1 * x + ((f.val.2.1 - 1) / 2) * y, y⟩)
    (hFormNeBot : ∀ f : Form D, formToIdeal f ≠ ⊥)
    (hProperFwd : ∀ f g : Form D, proper f g → ∃ l m : QuadInt k, l ≠ 0 ∧ m ≠ 0 ∧ Ideal.span {l} * formToIdeal f = Ideal.span {m} * formToIdeal g) :
    Nonempty (ClassGroup (QuadInt k) ≃ Quot (@proper D)) := by
  have hD : 0 < D := by omega
  have hsurj : Function.Surjective (ClassGroup.mk0 : nonZeroDivisors (Ideal (QuadInt k)) → ClassGroup (QuadInt k)) :=
    ClassGroup.mk0_surjective
  let toFun : ClassGroup (QuadInt k) → Quot (@proper D) := fun C =>
    Quot.mk (@proper D)
      (hnfForm hAutoPrim hk hHNF (Classical.choose (hsurj C)).1
        (mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (hsurj C)).2))
  let invFun : Quot (@proper D) → ClassGroup (QuadInt k) :=
    Quot.lift
      (fun f : Form D => ClassGroup.mk0 ⟨formToIdeal f, mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩)
      (by
        intro f g hfg
        obtain ⟨l, m, hl, hm, hspan⟩ := hProperFwd f g hfg
        exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨l, m, hl, hm, hspan⟩)
  have invFun_mk : ∀ f : Form D, invFun (Quot.mk (@proper D) f) =
      ClassGroup.mk0 ⟨formToIdeal f, mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩ := fun f => rfl
  have toFun_mk0 : ∀ I : nonZeroDivisors (Ideal (QuadInt k)), toFun (ClassGroup.mk0 I) =
      Quot.mk (@proper D)
        (hnfForm hAutoPrim hk hHNF (I : Ideal (QuadInt k)) (mem_nonZeroDivisors_iff_ne_zero.mp I.2)) := by
    intro I
    have hspec := Classical.choose_spec (hsurj (ClassGroup.mk0 I))
    exact Quot.sound (hnfForm_proper_of_mk0_eq hAutoPrim hk hD hHNF
      (Classical.choose (hsurj (ClassGroup.mk0 I))) I hspec)
  have left_inv : Function.LeftInverse invFun toFun := by
    intro C
    obtain ⟨I, hImk⟩ := hsurj C
    rw [← hImk, toFun_mk0 I, invFun_mk]
    have hI : (I : Ideal (QuadInt k)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
    refine ClassGroup.mk0_eq_mk0_iff.mpr
      ⟨(⟨(HNFData.of (hHNF (I : Ideal (QuadInt k)) hI)).d, 0⟩ : QuadInt k), 1, ?_, one_ne_zero, ?_⟩
    · intro hzero
      have hx : (HNFData.of (hHNF (I : Ideal (QuadInt k)) hI)).d = 0 := by
        have hxc := congrArg QuadInt.x hzero
        simpa using hxc
      exact absurd hx (ne_of_gt (HNFData.of (hHNF (I : Ideal (QuadInt k)) hI)).hd)
    · rw [hnf_span_formToIdeal hAutoPrim hk hHNF formToIdeal hFormMem (I : Ideal (QuadInt k)) hI,
          Ideal.span_singleton_one, Ideal.top_mul]
  have right_inv : Function.RightInverse invFun toFun := by
    intro q
    induction q using Quot.ind with
    | _ f =>
      rw [invFun_mk f, toFun_mk0 ⟨formToIdeal f, mem_nonZeroDivisors_of_ne_zero (hFormNeBot f)⟩]
      apply Quot.sound
      have hIf : (formToIdeal f) ≠ ⊥ :=
        mem_nonZeroDivisors_iff_ne_zero.mp (mem_nonZeroDivisors_of_ne_zero (hFormNeBot f))
      show proper (hnfForm hAutoPrim hk hHNF (formToIdeal f) hIf) f
      have hb := b_odd_of_disc_half h3 hk f.property.2.1
      have hd1 : 0 < QuadInt.det (hnfAlpha hHNF (formToIdeal f) hIf)
          (hnfBeta hHNF (formToIdeal f) hIf) := hnf_det_pos hHNF (formToIdeal f) hIf
      have hd2 : 0 < QuadInt.det (⟨f.val.1, 0⟩ : QuadInt k)
          (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k) := by
        simpa [QuadInt.det_apply] using f.property.1
      have hn1 : ∀ x y : ℤ,
          (x • hnfAlpha hHNF (formToIdeal f) hIf + y • hnfBeta hHNF (formToIdeal f) hIf).norm
          = QuadInt.det (hnfAlpha hHNF (formToIdeal f) hIf) (hnfBeta hHNF (formToIdeal f) hIf)
            * evaluate (hnfForm hAutoPrim hk hHNF (formToIdeal f) hIf) x y := fun x y =>
        hnf_norm hAutoPrim hk hHNF (formToIdeal f) hIf x y
      have hn2 : ∀ x y : ℤ,
          (x • (⟨f.val.1, 0⟩ : QuadInt k) + y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k)).norm
          = QuadInt.det (⟨f.val.1, 0⟩ : QuadInt k) (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k)
            * evaluate f x y := by
        intro x y
        simp only [QuadInt.norm_x, QuadInt.det_apply, QuadInt.zsmul_x, QuadInt.zsmul_y,
          QuadInt.add_x, QuadInt.add_y, evaluate]
        linear_combination -(f.val.1 * x * y) * hb.1 - y ^ 2 * hb.2
      have h12 : ∀ x y : ℤ, ∃ X Y : ℤ,
          x • hnfAlpha hHNF (formToIdeal f) hIf + y • hnfBeta hHNF (formToIdeal f) hIf
          = X • (⟨f.val.1, 0⟩ : QuadInt k) + Y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k) := by
        intro x y
        have hmem : x • hnfAlpha hHNF (formToIdeal f) hIf
            + y • hnfBeta hHNF (formToIdeal f) hIf ∈ formToIdeal f :=
          (hnf_mem hHNF (formToIdeal f) hIf _).mpr ⟨x, y, rfl⟩
        obtain ⟨X, Y, hXY⟩ := (hFormMem f _).mp hmem
        refine ⟨X, Y, ?_⟩
        rw [hXY]
        apply QuadInt.ext <;> simp <;> ring
      have h21 : ∀ X Y : ℤ, ∃ x y : ℤ,
          X • (⟨f.val.1, 0⟩ : QuadInt k) + Y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k)
          = x • hnfAlpha hHNF (formToIdeal f) hIf + y • hnfBeta hHNF (formToIdeal f) hIf := by
        intro X Y
        have hmem : X • (⟨f.val.1, 0⟩ : QuadInt k)
            + Y • (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k) ∈ formToIdeal f :=
          (hFormMem f _).mpr ⟨X, Y, by apply QuadInt.ext <;> simp <;> ring⟩
        obtain ⟨x, y, hxy⟩ := (hnf_mem hHNF (formToIdeal f) hIf _).mp hmem
        exact ⟨x, y, hxy⟩
      exact proper_of_same_lattice
        (hnfAlpha hHNF (formToIdeal f) hIf) (hnfBeta hHNF (formToIdeal f) hIf)
        (⟨f.val.1, 0⟩ : QuadInt k) (⟨(f.val.2.1 - 1) / 2, 1⟩ : QuadInt k)
        (hnfForm hAutoPrim hk hHNF (formToIdeal f) hIf) f
        hd1 hd2 hn1 hn2 h12 h21
  exact ⟨{ toFun := toFun, invFun := invFun, left_inv := left_inv, right_inv := right_inv }⟩

end ClassGroupEquiv

open Polynomial
open scoped NumberField

section Aux

variable (D : ℕ) (hsq : Squarefree D) (h3 : D % 4 = 3)
  [Fact (Irreducible (X ^ 2 + C (D : ℚ)))]

noncomputable abbrev QuadK : Type := AdjoinRoot (X ^ 2 + C (D : ℚ))

noncomputable abbrev QuadDelta : QuadK D := AdjoinRoot.root (X ^ 2 + C (D : ℚ))

theorem quadDelta_sq : QuadDelta D ^ 2 = -(D : QuadK D) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C (D : ℚ) : ℚ[X])
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [eq_neg_iff_add_eq_zero]
  simpa [map_natCast] using h

noncomputable abbrev QuadOmega : QuadK D := (1 + QuadDelta D) / 2

theorem two_mul_quadOmega : (2 : QuadK D) * QuadOmega D = 1 + QuadDelta D := by
  rw [QuadOmega]; field_simp

theorem quadOmega_sq (k : ℤ) (hk : 4 * k = (D : ℤ) + 1) :
    QuadOmega D ^ 2 = QuadOmega D - (k : QuadK D) := by
  have hδ := quadDelta_sq D
  have h2ω := two_mul_quadOmega D
  have h4k : (4 : QuadK D) * (k : QuadK D) = (D : QuadK D) + 1 := by
    have h : ((4 * k : ℤ) : QuadK D) = (((D : ℤ) + 1 : ℤ) : QuadK D) := by rw [hk]
    push_cast at h ⊢
    exact h
  have key : (4 : QuadK D) * (QuadOmega D ^ 2 - QuadOmega D + (k : QuadK D)) = 0 := by
    have e1 : (4 : QuadK D) * QuadOmega D ^ 2 = (1 + QuadDelta D) ^ 2 := by
      rw [← h2ω]; ring
    have e2 : (4 : QuadK D) * QuadOmega D = 2 * (1 + QuadDelta D) := by
      rw [← h2ω]; ring
    linear_combination e1 - e2 + h4k + hδ
  have hzero : QuadOmega D ^ 2 - QuadOmega D + (k : QuadK D) = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (by norm_num)
    · exact h
  linear_combination hzero

theorem quadOmega_isIntegral (k : ℤ) (hk : 4 * k = (D : ℤ) + 1) :
    IsIntegral ℤ (QuadOmega D) := by
  refine ⟨X ^ 2 - X + C k, ?_, ?_⟩
  · monicity!
  · have h := quadOmega_sq D k hk
    simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    have hg : (algebraMap ℤ (QuadK D)) k = (k : QuadK D) :=
      map_intCast (algebraMap ℤ (QuadK D)) k
    rw [hg]
    linear_combination h

noncomputable def quadHom (k : ℤ) (hk : 4 * k = (D : ℤ) + 1) :
    QuadInt k →+* 𝓞 (QuadK D) where
  toFun z :=
    ⟨(z.x : QuadK D) + (z.y : QuadK D) * QuadOmega D,
      IsIntegral.add (isIntegral_intCast z.x)
        (IsIntegral.mul (isIntegral_intCast z.y) (quadOmega_isIntegral D k hk))⟩
  map_one' := by
    apply Subtype.ext
    change ((1 : QuadInt k).x : QuadK D) + ((1 : QuadInt k).y : QuadK D) * QuadOmega D = 1
    simp
  map_mul' z w := by
    apply Subtype.ext
    change ((z * w).x : QuadK D) + ((z * w).y : QuadK D) * QuadOmega D =
      ((z.x : QuadK D) + (z.y : QuadK D) * QuadOmega D) *
      ((w.x : QuadK D) + (w.y : QuadK D) * QuadOmega D)
    simp only [QuadInt.mul_x, QuadInt.mul_y]
    push_cast
    linear_combination -(z.y : QuadK D) * (w.y : QuadK D) * quadOmega_sq D k hk
  map_zero' := by
    apply Subtype.ext
    change ((0 : QuadInt k).x : QuadK D) + ((0 : QuadInt k).y : QuadK D) * QuadOmega D = 0
    simp
  map_add' z w := by
    apply Subtype.ext
    change ((z + w).x : QuadK D) + ((z + w).y : QuadK D) * QuadOmega D =
      ((z.x : QuadK D) + (z.y : QuadK D) * QuadOmega D) +
      ((w.x : QuadK D) + (w.y : QuadK D) * QuadOmega D)
    simp only [QuadInt.add_x, QuadInt.add_y]
    push_cast
    ring

theorem exists_rat_coords (α : QuadK D) :
    ∃ r s : ℚ, α = algebraMap ℚ (QuadK D) r + algebraMap ℚ (QuadK D) s * QuadDelta D := by
  let P : ℚ[X] := X ^ 2 + C (D : ℚ)
  have hPm : P.Monic := Polynomial.monic_X_pow_add_C (D : ℚ) (by norm_num)
  have hPdeg : P.degree = 2 := by
    have h1 : (X ^ 2 : ℚ[X]).degree = 2 := Polynomial.degree_X_pow 2
    have h2 : (C (D : ℚ) : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
      rw [h1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt h2, h1]
  induction α using AdjoinRoot.induction_on with
  | ih p =>
    let q : ℚ[X] := p %ₘ P
    have hqlt : q.degree < 2 := by
      rw [← hPdeg]
      exact Polynomial.degree_modByMonic_lt p hPm
    have hqeq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp
      · have hci : q.coeff (i + 2) = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          exact lt_of_lt_of_le hqlt (by norm_cast; omega)
        rw [hci]
        simp
    have hmk : AdjoinRoot.mk P p = AdjoinRoot.mk P q := by
      have hdiv := Polynomial.modByMonic_add_div p P
      have h1 := congrArg (AdjoinRoot.mk P) hdiv
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at h1
      exact h1.symm
    refine ⟨q.coeff 0, q.coeff 1, ?_⟩
    change AdjoinRoot.mk P p = AdjoinRoot.of P (q.coeff 0) + AdjoinRoot.of P (q.coeff 1) * AdjoinRoot.root P
    rw [hmk]
    conv_lhs => rw [hqeq]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem rat_coords_inj (hD : 0 < D) {r s : ℚ}
    (h : algebraMap ℚ (QuadK D) r + algebraMap ℚ (QuadK D) s * QuadDelta D = 0) :
    r = 0 ∧ s = 0 := by
  have hs : s = 0 := by
    by_contra hs0
    have hδ : QuadDelta D = algebraMap ℚ (QuadK D) (-r / s) := by
      have hsK : algebraMap ℚ (QuadK D) s ≠ 0 := by
        intro h0
        exact hs0 ((algebraMap ℚ (QuadK D)).injective (by rwa [map_zero]))
      have h1 : algebraMap ℚ (QuadK D) s * QuadDelta D = algebraMap ℚ (QuadK D) (-r) := by
        rw [map_neg]
        linear_combination h
      have h2 : algebraMap ℚ (QuadK D) s * algebraMap ℚ (QuadK D) (-r / s) =
          algebraMap ℚ (QuadK D) (-r) := by
        rw [← map_mul, mul_div_cancel₀ (-r) hs0]
      exact mul_left_cancel₀ hsK (h1.trans h2.symm)
    have hsqK : algebraMap ℚ (QuadK D) ((-r / s) ^ 2) = algebraMap ℚ (QuadK D) (-(D : ℚ)) := by
      simp only [map_pow, ← hδ, quadDelta_sq D, map_neg, map_natCast]
    have hsqQ : (-r / s) ^ 2 = -(D : ℚ) := (algebraMap ℚ (QuadK D)).injective hsqK
    have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
    nlinarith [sq_nonneg (-r / s), hsqQ, hDpos]
  subst hs
  simp only [map_zero, zero_mul, add_zero] at h
  have hr : r = 0 := (algebraMap ℚ (QuadK D)).injective (by rwa [map_zero])
  exact ⟨hr, rfl⟩

noncomputable def quadConj : QuadK D →+* QuadK D :=
  AdjoinRoot.lift (algebraMap ℚ (QuadK D)) (-QuadDelta D) (by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, neg_sq, quadDelta_sq]
    simp [map_natCast])

theorem quadConj_algebraMap (r : ℚ) :
    quadConj D (algebraMap ℚ (QuadK D) r) = algebraMap ℚ (QuadK D) r :=
  AdjoinRoot.lift_of _

theorem quadConj_delta : quadConj D (QuadDelta D) = -QuadDelta D :=
  AdjoinRoot.lift_root _

theorem quadConj_isIntegral {x : QuadK D} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (quadConj D x) := by
  obtain ⟨p, hp, hev⟩ := hx
  refine ⟨p, hp, ?_⟩
  have h1 := congrArg (quadConj D) hev
  rw [map_zero, Polynomial.hom_eval₂] at h1
  have hcomp : (quadConj D).comp (algebraMap ℤ (QuadK D)) = algebraMap ℤ (QuadK D) :=
    RingHom.ext_int _ _
  rwa [hcomp] at h1

theorem rat_of_isIntegral_quadK {q : ℚ} (hq : IsIntegral ℤ (algebraMap ℚ (QuadK D) q)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨p, hp, hev⟩ := hq
  have hqint : IsIntegral ℤ q := by
    refine ⟨p, hp, ?_⟩
    apply (algebraMap ℚ (QuadK D)).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap ℚ (QuadK D)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (QuadK D) :=
      RingHom.ext_int _ _
    rwa [hcomp]
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hqint
  exact ⟨z, hz⟩

end Aux

noncomputable def quadIntEquivRingOfIntegers (D : ℕ) (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] :
    QuadInt (((D + 1) / 4 : ℕ) : ℤ) ≃+* 𝓞 (AdjoinRoot (X ^ 2 + C (D : ℚ))) := by
  have hD : 0 < D := by omega
  let k : ℤ := (((D + 1) / 4 : ℕ) : ℤ)
  have hk : 4 * k = (D : ℤ) + 1 := by omega
  refine RingEquiv.ofBijective (quadHom D k hk) ⟨?_, ?_⟩
  · -- Injectivity
    intro z w hzw
    have hval := congrArg Subtype.val hzw
    change (z.x : QuadK D) + (z.y : QuadK D) * QuadOmega D =
      (w.x : QuadK D) + (w.y : QuadK D) * QuadOmega D at hval
    have h2 : algebraMap ℚ (QuadK D) (2 * (z.x - w.x : ℚ) + (z.y - w.y : ℚ)) +
        algebraMap ℚ (QuadK D) (z.y - w.y : ℚ) * QuadDelta D = 0 := by
      have hω := two_mul_quadOmega D
      have hmul : (2 : QuadK D) * (((z.x : QuadK D) + (z.y : QuadK D) * QuadOmega D) -
          ((w.x : QuadK D) + (w.y : QuadK D) * QuadOmega D)) = 0 := by
        rw [hval, sub_self, mul_zero]
      simp only [map_add, map_sub, map_mul, map_intCast, map_ofNat]
      linear_combination hmul - ((z.y : QuadK D) - (w.y : QuadK D)) * hω
    obtain ⟨h1, h2'⟩ := rat_coords_inj D hD h2
    have hy : z.y = w.y := by exact_mod_cast sub_eq_zero.mp h2'
    have hx : z.x = w.x := by
      have : (z.x : ℚ) = (w.x : ℚ) := by linarith [h1, h2']
      exact_mod_cast this
    apply QuadInt.ext <;> assumption
  · -- Surjectivity
    rintro ⟨α, hα⟩
    obtain ⟨r, s, hrseq⟩ := exists_rat_coords D α
    have hσα : IsIntegral ℤ (quadConj D α) := quadConj_isIntegral D hα
    have hσα_eq : quadConj D α = algebraMap ℚ (QuadK D) r - algebraMap ℚ (QuadK D) s * QuadDelta D := by
      rw [hrseq, map_add, map_mul, quadConj_algebraMap, quadConj_algebraMap, quadConj_delta]
      ring
    have htr_int : IsIntegral ℤ (algebraMap ℚ (QuadK D) (2 * r)) := by
      have hsum : α + quadConj D α = algebraMap ℚ (QuadK D) (2 * r) := by
        rw [hσα_eq, hrseq, map_mul, map_ofNat]
        ring
      rw [← hsum]
      exact hα.add hσα
    have hnm_int : IsIntegral ℤ (algebraMap ℚ (QuadK D) (r ^ 2 + (D : ℚ) * s ^ 2)) := by
      have hprod : α * quadConj D α = algebraMap ℚ (QuadK D) (r ^ 2 + (D : ℚ) * s ^ 2) := by
        rw [hσα_eq, hrseq]
        simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination -(algebraMap ℚ (QuadK D) s) ^ 2 * quadDelta_sq D
      rw [← hprod]
      exact hα.mul hσα
    obtain ⟨t, ht⟩ := rat_of_isIntegral_quadK D htr_int
    obtain ⟨n, hn⟩ := rat_of_isIntegral_quadK D hnm_int
    let q : ℚ := 2 * s
    have hDq2 : (D : ℚ) * q ^ 2 = 4 * (n : ℚ) - (t : ℚ) ^ 2 := by
      rw [ht, hn]
      change (D : ℚ) * (2 * s) ^ 2 = 4 * (r ^ 2 + (D : ℚ) * s ^ 2) - (2 * r) ^ 2
      ring
    have hqden_eq : (q.den : ℤ) ^ 2 * (4 * n - t ^ 2) = (D : ℤ) * q.num ^ 2 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hqrat : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden0).mp (Rat.num_div_den q)
      have hQ : ((q.den : ℤ) ^ 2 * (4 * n - t ^ 2) : ℚ) = ((D : ℤ) * q.num ^ 2 : ℚ) := by
        push_cast
        rw [← hDq2, hqrat]
        ring
      exact_mod_cast hQ
    have hden_sq_dvd : q.den * q.den ∣ D := by
      have h1 : (q.den : ℤ) ^ 2 ∣ (D : ℤ) * q.num ^ 2 := ⟨4 * n - t ^ 2, hqden_eq.symm⟩
      have h2 : q.den * q.den ∣ D * q.num.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rw [sq_abs]
        simpa [sq] using h1
      have hcop : Nat.Coprime (q.den * q.den) (q.num.natAbs ^ 2) := by
        have hc := q.reduced.symm
        simpa [sq] using hc.pow 2 2
      exact hcop.dvd_of_dvd_mul_right h2
    have hden1 : q.den = 1 := Nat.isUnit_iff.mp (hsq q.den hden_sq_dvd)
    let u : ℤ := q.num
    have hu : (u : ℚ) = 2 * s := by
      have hnd := Rat.num_div_den q
      rw [hden1] at hnd
      simpa [u, q] using hnd
    have h4n : t ^ 2 + (D : ℤ) * u ^ 2 = 4 * n := by
      have hQ : ((t ^ 2 + (D : ℤ) * u ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
        push_cast
        rw [ht, hu, hn]
        ring
      exact_mod_cast hQ
    have hpar : (t - u) % 2 = 0 := by
      have ht2 : t % 2 = 0 ∨ t % 2 = 1 := Int.emod_two_eq_zero_or_one t
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := Int.emod_two_eq_zero_or_one u
      rcases ht2 with ht0 | ht1 <;> rcases hu2 with hu0 | hu1
      · omega
      · exfalso
        obtain ⟨a, ha⟩ : ∃ a, t = 2 * a := ⟨t / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, u = 2 * b + 1 := ⟨u / 2, by omega⟩
        rw [ha, hb] at h4n
        have hdiv4 : (4 : ℤ) ∣ (D : ℤ) :=
          ⟨n - a ^ 2 - (D : ℤ) * (b ^ 2 + b), by linarith⟩
        have hmod0 : (D : ℤ) % 4 = 0 := Int.emod_eq_zero_of_dvd hdiv4
        omega
      · exfalso
        obtain ⟨a, ha⟩ : ∃ a, t = 2 * a + 1 := ⟨t / 2, by omega⟩
        obtain ⟨b, hb⟩ : ∃ b, u = 2 * b := ⟨u / 2, by omega⟩
        rw [ha, hb] at h4n
        have hdiv4 : (4 : ℤ) ∣ (1 : ℤ) :=
          ⟨n - a ^ 2 - a - (D : ℤ) * b ^ 2, by linarith⟩
        have hmod0 : (1 : ℤ) % 4 = 0 := Int.emod_eq_zero_of_dvd hdiv4
        omega
      · omega
    let x : ℤ := (t - u) / 2
    have h2x : 2 * x = t - u := by omega
    refine ⟨⟨x, u⟩, ?_⟩
    apply Subtype.ext
    change (x : QuadK D) + (u : QuadK D) * QuadOmega D = α
    have h2eq : (2 : QuadK D) * ((x : QuadK D) + (u : QuadK D) * QuadOmega D) =
        (2 : QuadK D) * α := by
      have hω := two_mul_quadOmega D
      have htrK : (t : QuadK D) = algebraMap ℚ (QuadK D) (2 * r) := by
        rw [← ht]; simp
      have huK : (u : QuadK D) = algebraMap ℚ (QuadK D) (2 * s) := by
        rw [← hu]; simp
      have h2xK : (2 : QuadK D) * (x : QuadK D) = (t : QuadK D) - (u : QuadK D) := by
        exact_mod_cast h2x
      rw [hrseq]
      simp only [map_mul, map_ofNat] at htrK huK
      linear_combination h2xK + (u : QuadK D) * hω + htrK + huK * QuadDelta D
    exact mul_left_cancel₀ (by norm_num : (2 : QuadK D) ≠ 0) h2eq


section Glue

open Polynomial
open scoped NumberField

theorem isDedekindRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDedekindRing R]
    (e : R ≃+* S) : IsDedekindRing S := by
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  have : Ring.DimensionLEOne S := Ring.DimensionLEOne.of_ringEquiv e.symm
  have : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e
  refine (isDedekindRing_iff S (FractionRing S)).mpr
    ⟨inferInstance, inferInstance, fun {x} hx =>
      (IsIntegrallyClosed.isIntegral_iff (R := S) (K := FractionRing S)).mp hx⟩

theorem isDedekindDomain_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R]
    (e : R ≃+* S) : IsDedekindDomain S := by
  have : IsDedekindRing S := isDedekindRing_of_ringEquiv e
  have : IsDomain S := MulEquiv.isDomain R e.symm.toMulEquiv
  exact inferInstance

theorem classNumber_eq_of_equivs {K : Type*} [Field K] [NumberField K] (D : ℕ) (k : ℤ)
    [IsDomain (QuadInt k)] (e1 : QuadInt k ≃+* 𝓞 K)
    (e2 : ClassGroup (QuadInt k) ≃ Quot (@QuadFormReduction.proper D))
    (e3 : Quot (@QuadFormReduction.proper D) ≃
      {f : ℤ × ℤ × ℤ // MortensonPartition.IsReducedForm D f.1 f.2.1 f.2.2}) :
    NumberField.classNumber K = {⟨a, b, c⟩ : ℤ × ℤ × ℤ | MortensonPartition.IsReducedForm D a b c}.ncard := by
  have h1 : NumberField.classNumber K = Nat.card (ClassGroup (QuadInt k)) := by
    rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (ClassGroup.mulEquiv e1).toEquiv).symm
  rw [h1, Nat.card_congr e2, Nat.card_congr e3, ← Nat.card_coe_set_eq]
  rfl

end Glue

end PartitionParityProof

theorem classNumber_count (D : ℕ) (hsq : Squarefree D) (h3 : D%4=3) :
    letI : Fact (Irreducible (Polynomial.X^2+Polynomial.C (D:ℚ))) :=
      ⟨OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.quad_irred (by omega)⟩
    NumberField.classNumber (AdjoinRoot (Polynomial.X^2+Polynomial.C (D:ℚ))) =
      {v:ℤ×ℤ×ℤ | MortensonPartition.IsReducedForm D v.1 v.2.1 v.2.2}.ncard := by
  have hD : 0 < D := by omega
  let _ : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))) :=
    ⟨OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.quad_irred hD⟩
  let k : ℤ := (((D + 1) / 4 : ℕ) : ℤ)
  have hk : 4 * k - 1 = (D : ℤ) := by omega
  let e1 := PartitionParityProof.quadIntEquivRingOfIntegers D hsq h3
  have : IsDedekindDomain (PartitionParityProof.QuadInt k) :=
    PartitionParityProof.isDedekindDomain_of_ringEquiv e1.symm
  obtain ⟨e2⟩ := PartitionParityProof.classGroup_equiv_quot_proper_of_parts
    D hsq h3 k hk
    (fun _ _ _ hd => PartitionParityProof.QuadFormReduction.auto_primitive hsq hd)
    (fun I hI => PartitionParityProof.ideal_has_hnf hk hD I hI)
    (PartitionParityProof.formToIdeal h3 hk)
    (PartitionParityProof.formToIdeal_mem_iff h3 hk)
    (PartitionParityProof.formToIdeal_ne_bot h3 hk)
    (fun _ _ hfg => PartitionParityProof.formToIdeal_proper_equiv h3 hk hfg)
  obtain ⟨e3⟩ := PartitionParityProof.QuadFormReduction.gauss_reduction D hD
  exact PartitionParityProof.classNumber_eq_of_equivs D k e1 e2 e3

lemma step_H4 : OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  classical
  intro s hs hsq hm
  letI : Fact (Irreducible (Polynomial.X^2+Polynomial.C (s:ℚ))) :=
    ⟨OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.quad_irred hs⟩
  have hf := classNumber_count s hsq (by omega)
  dsimp only at hf ⊢
  rw [hf]
  apply Set.ncard_le_ncard
  · rintro ⟨a,b,c⟩ hr
    have pp := PartitionParityProof.QuadFormReduction.reduced_a_pos hs hr
    obtain ⟨eq,ba,ac,_⟩ := hr
    refine ⟨?_,ba,ac,?_⟩
    · exact pp
    · change 4*a*c=(s:ℤ)+b^2
      change b^2-4*a*c=-(s:ℤ) at eq
      linarith
  · apply (Set.finite_Icc ((-(s:ℤ),-(s:ℤ),-(s:ℤ)):ℤ×ℤ×ℤ) ((s:ℤ),(s:ℤ),(s:ℤ))).subset
    rintro ⟨a,b,c⟩ ⟨ap,ba,ac,eq⟩
    change 0<a at ap
    change |b|≤a at ba
    change a≤c at ac
    change 4*a*c=(s:ℤ)+b^2 at eq
    have bb : b^2≤a^2 := by nlinarith [mul_self_le_mul_self (abs_nonneg b) ba,sq_abs b]
    have A : a^2≤a*c := by nlinarith [mul_nonneg ap.le (sub_nonneg.mpr ac)]
    have cS : c≤(s:ℤ) := by nlinarith [mul_nonneg (show 0≤a-1 by omega) (by omega : 0≤c)]
    rw [abs_le] at ba
    change ((-(s:ℤ)≤a) ∧ -(s:ℤ)≤b ∧ -(s:ℤ)≤c) ∧ a≤(s:ℤ) ∧ b≤(s:ℤ) ∧ c≤(s:ℤ)
    omega
end Child4

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Erdos338_erdos_338_variants_triangular_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.main step_H1 step_H2 step_H3 step_H4
