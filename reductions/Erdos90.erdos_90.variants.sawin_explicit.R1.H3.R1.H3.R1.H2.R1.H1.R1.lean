import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# The imaginary quadratic zeta estimate from a real Dirichlet character

Abel summation bounds a mean-zero, period-`q` Dirichlet series on the real half-line
`s > 1` by the harmonic sum through `q`. Applying the bound to the character
in the relative zeta factorization gives the required uniform estimate.
-/

-- Reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1 of step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1
-- Credit: @kasugan0-haruka

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1
open NumberField Filter Finset
open scoped Topology

private theorem abel_nonneg (w u : ℕ → ℝ) (hw : Antitone w)
    (hw0 : ∀ i, 0 ≤ w i) (hu : ∀ n, 0 ≤ ∑ i ∈ range n, u i) (N : ℕ) :
    0 ≤ ∑ i ∈ range N, w i * u i := by
  have h := Finset.sum_range_by_parts w u N
  simp only [smul_eq_mul] at h
  rw [h]
  apply sub_nonneg.mpr
  exact (Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hw (Nat.le_succ i))) (hu (i + 1)))).trans
    (mul_nonneg (hw0 _) (hu N))

private theorem periodic_weighted_bound {q : ℕ} (hq : 0 < q) (u w : ℕ → ℝ)
    (hp : Function.Periodic u q) (hz : ∑ i ∈ range q, u i = 0)
    (hu : ∀ i, |u i| ≤ 1) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i) (N : ℕ) :
    |∑ i ∈ range N, w i * u i| ≤ ∑ i ∈ range q, w i := by
  let S (n : ℕ) := ∑ i ∈ range n, u i
  have hs : Function.Periodic S q := by
    intro n
    change ∑ i ∈ range (n + q), u i = _
    rw [Nat.add_comm n q, sum_range_add, hz, zero_add]
    exact sum_congr rfl fun i _ => by simpa [Nat.add_comm] using hp i
  have growth (n : ℕ) : |S n| ≤ (n : ℝ) := by
    calc |S n| ≤ ∑ i ∈ range n, |u i| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => hu i
         _ = _ := by simp
  have bound (n : ℕ) : |S n| ≤ ((min n q : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min (growth n)
    rw [← hs.map_mod_nat n]
    exact (growth _).trans (by exact_mod_cast (Nat.mod_lt n hq).le)
  let b (i : ℕ) : ℝ := if i < q then 1 else 0
  have bsum (n : ℕ) : ∑ i ∈ range n, b i = ((min n q : ℕ) : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      by_cases hn : n < q
      · simp [b,hn,Nat.min_eq_left hn.le]
      · simp [b,hn,Nat.min_eq_right (Nat.le_of_not_gt hn),
          Nat.min_eq_right (show q ≤ n+1 by omega)]
  have cutoff : (∑ i ∈ range N, w i * b i) ≤ ∑ i ∈ range q, w i := by
    calc (∑ i ∈ range N, w i * b i) ≤ ∑ i ∈ range (max N q), w i * b i :=
           sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..))
             (fun i _ _ => mul_nonneg (hw0 i) (by simp [b]; split <;> norm_num))
         _ = ∑ i ∈ range q, w i := by
           symm
           apply Finset.sum_subset_zero_on_sdiff (range_mono (le_max_right N q))
           · intro i hi
             have h := (mem_sdiff.mp hi).2
             simp [b, show ¬ i < q by simpa using h]
           · intro i hi
             simp [b,mem_range.mp hi]
  have pos := fun n => (abs_le.mp (bound n)).2
  have neg := fun n => (abs_le.mp (bound n)).1
  have plus := abel_nonneg w (fun i => b i + u i) hw hw0 (fun n => by
    rw [sum_add_distrib, bsum]
    linarith [neg n]) N
  have minus := abel_nonneg w (fun i => b i - u i) hw hw0 (fun n => by
    rw [sum_sub_distrib, bsum]
    exact sub_nonneg.mpr (pos n)) N
  simp only [mul_add, sum_add_distrib] at plus
  simp only [mul_sub, sum_sub_distrib] at minus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem periodic_dirichlet_bound {q : ℕ} (hq : 3 ≤ q) (u : ℕ → ℝ)
    (hp : Function.Periodic u q) (hz : ∑ i ∈ range q, u i = 0)
    (hu : ∀ i, |u i| ≤ 1) {s t : ℝ} (hs : 1 < s)
    (ht : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (-s) * u i) t) :
    |t| ≤ Real.exp 1 * Real.log q := by
  let w (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) ^ (-s)
  have hw : Antitone w := fun i j hij => Real.rpow_le_rpow_of_nonpos
    (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) (by linarith)
  have hw0 (i : ℕ) : 0 ≤ w i := Real.rpow_nonneg (by positivity) _
  have h1 : |t| ≤ ∑ i ∈ range q, w i :=
    le_of_tendsto ht.tendsto_sum_nat.abs (Eventually.of_forall
      (periodic_weighted_bound (by omega) u w hp hz hu hw hw0))
  have h2 : (∑ i ∈ range q, w i) ≤ (harmonic q : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_le_sum
    intro i _
    dsimp [w]
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 i) (by linarith)
  have hlog : 1 ≤ Real.log q := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hq))
  exact h1.trans (h2.trans ((harmonic_le_one_add_log q).trans (by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.exp_one_gt_two.le)
      (show 0 ≤ Real.log q by linarith)])))

private theorem character_bound {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℝ q)
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    |∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s) * χ ((i : ZMod q) + 1)| ≤
      Real.exp 1 * Real.log q := by
  let _ : NeZero q := ⟨by omega⟩
  let u (i : ℕ) := χ ((i : ZMod q) + 1)
  have hp : Function.Periodic u q := fun i => by simp [u, Nat.cast_add]
  have hz : ∑ i ∈ range q, u i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc ∑ i : Fin q, u i.val = ∑ a : ZMod q, χ (a + 1) := by
           apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
           intro i
           have hi : (ZMod.finEquiv q) i = (i.val : ZMod q) := by
             cases q with
             | zero => omega
             | succ k =>
               exact (ZMod.natCast_zmod_val (n := k + 1) i).symm
           simp [u, hi]
         _ = ∑ a : ZMod q, χ a := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun a => χ a)
         _ = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hu (i : ℕ) : |u i| ≤ 1 := χ.norm_le_one _
  have hw := (summable_nat_add_iff (f := fun i : ℕ => (i : ℝ) ^ (-s)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  apply periodic_dirichlet_bound hq u hp hz hu hs
  apply Summable.hasSum
  apply hw.of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) (hu i)

/-- The quadratic character factorization on the half-line of absolute convergence. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
  Module.finrank ℚ (maximalRealSubfield K) = 1 →
  ∃ χ : DirichletCharacter ℝ (discr K).natAbs, χ ≠ 1 ∧
    ∀ s : ℝ, 1 < s →
      dedekindZeta K (s : ℂ) = dedekindZeta (maximalRealSubfield K) (s : ℂ) *
        ((∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-s) * χ ((i : ZMod (discr K).natAbs) + 1) : ℝ) : ℂ)

/-- The imaginary quadratic discriminant has magnitude at least three,
and the degree-one ground field has absolute discriminant one. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
  Module.finrank ℚ (maximalRealSubfield K) = 1 →
  3 ≤ (discr K).natAbs ∧ |(discr (maximalRealSubfield K) : ℝ)| = 1

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro hfac hdisc K _ _ _
  dsimp only
  intro hd ε hε
  obtain ⟨χ, hχ, hζ⟩ := hfac K hd
  obtain ⟨hq, hF⟩ := hdisc K hd
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : 1 < s := hs
  rw [hζ s hs1, norm_mul, Complex.norm_real, Real.norm_eq_abs, hd, hF]
  simp only [Nat.cast_one, div_one, pow_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := character_bound hq χ hχ hs1
  have he : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [he] at h
  linarith

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1

