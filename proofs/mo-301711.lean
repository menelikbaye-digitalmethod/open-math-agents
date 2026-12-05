import OMAStatements.S_mo_301711
import Mathlib

/-!
Counterexample suggested by the comments on https://mathoverflow.net/questions/301711
(the claim fails without extra hypotheses such as a(n) ≥ 0).
Take A = -1 and a(n) = ±1 periodic mod 4 with pattern (+1, -1, -1, +1).
Then ∑ a(n) e^{-ny} = q(1-q)/(1+q²) with q = e^{-y}, which is O(y) = O(y^{-A}),
but a bound ∑_{n ≤ x} a(n) = O(x^{-1}) is impossible because consecutive partial sums
differ by a unimodular term.
-/

namespace MO301711

def aa (n : ℕ) : ℂ := if n % 4 = 1 ∨ n % 4 = 0 then 1 else -1

lemma aa_norm (n : ℕ) : ‖aa n‖ = 1 := by
  unfold aa; split_ifs <;> simp

lemma aa_period (n : ℕ) : aa (n + 4) = aa n := by
  unfold aa
  have : (n + 4) % 4 = n % 4 := by omega
  rw [this]

lemma laplace_bound (y : ℝ) (hy : 0 < y) :
    ‖∑' n : ℕ, aa (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ)))‖ ≤ y := by
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = Real.exp (-y) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hqd]; exact Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqd]
    have := Real.exp_lt_exp.mpr (show -y < 0 by linarith)
    simpa using this
  have hexp : 1 - y ≤ q := by rw [hqd]; linarith [Real.add_one_le_exp (-y)]
  have hqc : (q : ℂ) = Complex.exp (-(y : ℂ)) := by
    rw [hqd, Complex.ofReal_exp, Complex.ofReal_neg]
  have hterm : ∀ n : ℕ, Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))) = (q : ℂ) ^ (n + 1) := by
    intro n
    rw [hqc, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun n => aa (n + 1) * (q : ℂ) ^ (n + 1) := ⟨_, rfl⟩
  have e : (∑' n : ℕ, aa (n + 1) * (q : ℂ) ^ (n + 1)) = ∑' n, f n := by
    subst hf; rfl
  rw [e]
  have hfn : ∀ n, f n = aa (n + 1) * (q : ℂ) ^ (n + 1) := fun n => by rw [hf]
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => q ^ n)
      (summable_geometric_of_lt_one hq0.le hq1) ?_
    intro n
    rw [hfn, norm_mul, aa_norm, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hq0.le]
    exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ n)
  have hshift : ∀ n, f (n + 4) = (q : ℂ) ^ 4 * f n := by
    intro n
    rw [hfn, hfn, show n + 4 + 1 = (n + 1) + 4 by ring, aa_period]
    ring
  have hS := hsum.sum_add_tsum_nat_add 4
  have htail : ∑' i, f (i + 4) = (q : ℂ) ^ 4 * ∑' n, f n := by
    rw [← tsum_mul_left]
    exact tsum_congr hshift
  have hP : ∑ i ∈ Finset.range 4, f i = (q : ℂ) - (q : ℂ) ^ 2 - (q : ℂ) ^ 3 + (q : ℂ) ^ 4 := by
    simp [Finset.sum_range_succ, hfn, aa] <;> ring
  have hkey : (1 - (q : ℂ) ^ 4) * ∑' n, f n = (q : ℂ) * (1 - (q : ℂ)) ^ 2 * (1 + (q : ℂ)) := by
    rw [hP, htail] at hS
    linear_combination (-1 : ℂ) * hS
  have h2 : ((1 - q ^ 4 : ℝ) : ℂ) * ∑' n, f n = ((q * (1 - q) ^ 2 * (1 + q) : ℝ) : ℂ) := by
    push_cast; exact hkey
  have hq4 : q ^ 4 ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hA : 0 ≤ 1 - q ^ 4 := sub_nonneg.mpr hq4
  have hB : 0 ≤ q * (1 - q) ^ 2 * (1 + q) :=
    mul_nonneg (mul_nonneg hq0.le (sq_nonneg (1 - q))) (by linarith)
  have h3 := congrArg norm h2
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA,
    Real.norm_of_nonneg hB] at h3
  have hs0 : 0 ≤ ‖∑' n, f n‖ := norm_nonneg _
  generalize ‖∑' n, f n‖ = s at h3 hs0 ⊢
  have hpos : 0 < (1 - q) * (1 + q) := mul_pos (by linarith) (by linarith)
  have h4 : (1 - q) * (1 + q) * ((1 + q ^ 2) * s - q * (1 - q)) = 0 := by
    linear_combination h3
  have h5 := (mul_eq_zero.mp h4).resolve_left hpos.ne'
  nlinarith [mul_nonneg (sq_nonneg q) hs0, sq_nonneg (1 - q)]

end MO301711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301711.main) := by
  intro h
  have hnorm : ∀ n : ℕ, 1 ≤ n → ‖MO301711.aa n‖ = 1 := fun n _ => MO301711.aa_norm n
  have hbig := h MO301711.aa (-1) hnorm (by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    have h1 := MO301711.laplace_bound y hy'
    show ‖∑' n : ℕ, MO301711.aa (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ)))‖
      ≤ 1 * ‖y ^ (-(-1 : ℝ))‖
    have e : ‖y ^ (-(-1 : ℝ))‖ = y := by
      rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg hy'.le]
    rw [e, one_mul]
    exact h1)
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  have small : ∀ m : ℕ, (m : ℝ) ≥ N → (1 : ℝ) ≤ m → 2 * |C| < m →
      ‖∑ k ∈ Finset.Icc 1 m, MO301711.aa k‖ < 1 / 2 := by
    intro m h1 h2 h3
    have hx0 : (0 : ℝ) < m := by linarith
    have this' := hN (m : ℝ) h1
    simp only [Nat.floor_natCast, Real.rpow_neg_one, norm_inv,
      Real.norm_of_nonneg hx0.le] at this'
    have h4 : C * (m : ℝ)⁻¹ < 1 / 2 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hx0]
      linarith [le_abs_self C]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max N 1) (2 * |C|))
  have a1 : N ≤ max (max N 1) (2 * |C|) := le_trans (le_max_left _ _) (le_max_left _ _)
  have a2 : (1 : ℝ) ≤ max (max N 1) (2 * |C|) := le_trans (le_max_right _ _) (le_max_left _ _)
  have a3 : 2 * |C| ≤ max (max N 1) (2 * |C|) := le_max_right _ _
  have s0 := small n (by linarith) (by linarith) (by linarith)
  have s1 := small (n + 1) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  have hsplit : ∑ k ∈ Finset.Icc 1 (n + 1), MO301711.aa k
      = ∑ k ∈ Finset.Icc 1 n, MO301711.aa k + MO301711.aa (n + 1) :=
    Finset.sum_Icc_succ_top (by omega) _
  have e : MO301711.aa (n + 1) = (∑ k ∈ Finset.Icc 1 (n + 1), MO301711.aa k)
      - ∑ k ∈ Finset.Icc 1 n, MO301711.aa k := by
    rw [hsplit]; ring
  have hlt : (1 : ℝ) < 1 := calc
    (1 : ℝ) = ‖MO301711.aa (n + 1)‖ := (MO301711.aa_norm _).symm
    _ = ‖(∑ k ∈ Finset.Icc 1 (n + 1), MO301711.aa k)
          - ∑ k ∈ Finset.Icc 1 n, MO301711.aa k‖ := by rw [← e]
    _ ≤ ‖∑ k ∈ Finset.Icc 1 (n + 1), MO301711.aa k‖ + ‖∑ k ∈ Finset.Icc 1 n, MO301711.aa k‖ :=
        norm_sub_le _ _
    _ < 1 := by linarith
  exact lt_irrefl _ hlt
