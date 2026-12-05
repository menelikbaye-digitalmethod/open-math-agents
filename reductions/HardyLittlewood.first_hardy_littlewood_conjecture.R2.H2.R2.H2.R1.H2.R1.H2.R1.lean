import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1: General Multilinear Discrete Fourier Identity

This reduction splits the higher-order (`|I| ≥ 4`) balanced `W`-tricked correlation
cancellation (`R2.H2.R2.H2.R1.H2.R1.H2`) into:
- `H1`: **Quartic (`|I| = 4`, 3-dimensional) discrete Fourier cancellation** on each
  surviving residue class `r : ZMod W`.
- `H2`: **Higher-order (`|I| ≥ 5`, `(|I| - 1)`-dimensional) discrete Fourier cancellation**
  on each surviving residue class `r : ZMod W`.

Inside this file we prove unconditionally:
1. The exact general `(|I| - 1)`-dimensional discrete Fourier identity for any nonempty
   finite set `I` with chosen pivot `i₀ ∈ I` (`J = I.erase i₀`):
   `∑_{n ∈ A} ∏_{i ∈ I} f i n` equals `(1 / (N + 1)^|J|) * ∑_{ξ : J → Fin (N + 1)} (∏_{j ∈ J} f̂_j(ξ_j)) * conj(f̂_{i₀}(∑_{j ∈ J} ξ_j))`.
2. Averaging over surviving residue classes `r ∈ Surv(W)` to deduce all `|I| ≥ 4` cases
   of `R2.H2.R2.H2.R1.H2.R1.H2` from `H1` (`|I| = 4`) and `H2` (`|I| ≥ 5`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- General 3-dimensional discrete Fourier cancellation for quartic (`|I| = 4`) balanced
`W`-tricked correlations on every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), I.card = 4 →
    ∀ (i₀ : Fin (k + 2)), i₀ ∈ I →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ : (I.erase i₀) → Fin (N + 1),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- General `(|I| - 1)`-dimensional discrete Fourier cancellation for higher-order (`|I| ≥ 5`)
balanced `W`-tricked correlations on every surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), 5 ≤ I.card →
    ∀ (i₀ : Fin (k + 2)), i₀ ∈ I →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ : (I.erase i₀) → Fin (N + 1),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/- ### Part 1: Exact general `(|I| - 1)`-dimensional discrete Fourier identity -/

lemma discrete_multilinear_fourier {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (hi₀ : i₀ ∈ I)
    (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N) (f : α → ℕ → ℝ) :
    ((∑ n ∈ A, ∏ i ∈ I, f i n : ℝ) : ℂ) =
      (1 / ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card) *
        ∑ ξ : (I.erase i₀) → Fin (N + 1),
          (∏ j : I.erase i₀,
            ∑ n ∈ A, (f j.1 n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ A, (f i₀ n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
  classical
  set J := I.erase i₀
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hMJ0 : ((N + 1 : ℕ) : ℂ) ^ J.card ≠ 0 := pow_ne_zero _ hM0
  have hconj : ∀ ξ : J → Fin (N + 1),
      starRingEnd ℂ
        (∑ n ∈ A, (f i₀ n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : J, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ∑ c : A, (f i₀ c.1 : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I *
          ((∑ j : J, ((ξ j).val : ℂ)) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    intro ξ
    rw [← Finset.sum_coe_sort A, map_sum]
    apply sum_congr rfl; intro c _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_I, map_ofNat]
  simp_rw [hconj]
  have hexp : ∀ ξ : J → Fin (N + 1),
      (∏ j : J,
        ∑ n ∈ A, (f j.1 n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      (∑ c : A, (f i₀ c.1 : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I *
          ((∑ j : J, ((ξ j).val : ℂ)) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
      ∑ c : A, ∑ a : J → A,
        ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
        ∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
    intro ξ
    have hprod_sum :
        (∏ j : J,
          ∑ n ∈ A, (f j.1 n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
        ∑ a : J → A, ∏ j : J, (f j.1 (a j).1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * ((a j).1 : ℂ) / ((N + 1 : ℕ) : ℂ))) := by
      have hcoe : ∀ j : J,
          ∑ n ∈ A, (f j.1 n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))) =
          ∑ x : A, (f j.1 x.1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (x.1 : ℂ) / ((N + 1 : ℕ) : ℂ))) :=
        fun j => (Finset.sum_coe_sort A _).symm
      simp_rw [hcoe]
      exact Fintype.prod_sum _
    rw [hprod_sum, Finset.mul_sum]
    apply sum_congr rfl; intro c _
    rw [Finset.sum_mul]
    apply sum_congr rfl; intro a _
    have hexp_c :
        Complex.exp (-(2 * Real.pi * Complex.I *
          ((∑ j : J, ((ξ j).val : ℂ)) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
        ∏ j : J, Complex.exp (-(2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.prod_mul_distrib, hexp_c]
    have hmul_exp :
        (∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * ((a j).1 : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        (∏ j : J, Complex.exp (-(2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
        ∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
      rw [← Finset.prod_mul_distrib]
      apply prod_congr rfl; intro j _
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      ((∏ j : J, (f j.1 (a j).1 : ℂ)) *
        ∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * ((a j).1 : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        ((f i₀ c.1 : ℂ) *
          ∏ j : J, Complex.exp (-(2 * Real.pi * Complex.I *
            (((ξ j).val : ℂ) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ)))))
          = ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
              ((∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
                (((ξ j).val : ℂ) * ((a j).1 : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
               (∏ j : J, Complex.exp (-(2 * Real.pi * Complex.I *
                (((ξ j).val : ℂ) * (c.1 : ℂ) / ((N + 1 : ℕ) : ℂ)))))) := by ring
      _ = ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
            ∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
              (((ξ j).val : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
          rw [hmul_exp]
  simp_rw [hexp]
  have hswap :
      ∑ ξ : J → Fin (N + 1), ∑ c : A, ∑ a : J → A,
        ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
        ∏ j : J, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ j).val : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
      ∑ c : A, ∑ a : J → A,
        ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
        ∏ j : J, ∑ x ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a _
    rw [← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun j (x : Fin (N + 1)) =>
      Complex.exp (2 * Real.pi * Complex.I *
        ((x.val : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))))]
    apply prod_congr rfl; intro j _
    exact Fin.sum_univ_eq_sum_range
      (fun x : ℕ => Complex.exp (2 * Real.pi * Complex.I *
        ((x : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))))
      (N + 1)
  rw [hswap]
  have horth :
      ∑ c : A, ∑ a : J → A,
        ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
        ∏ j : J, ∑ x ∈ Finset.range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
      ((N + 1 : ℕ) : ℂ) ^ J.card * ∑ c : A, ∏ i ∈ I, (f i c.1 : ℂ) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro c _
    have hcN : c.1 < N + 1 := Nat.lt_succ_of_le (mem_Ioc.mp (hA c.2)).2
    have hinner :
        ∑ a : J → A,
          ((f i₀ c.1 : ℂ) * ∏ j : J, (f j.1 (a j).1 : ℂ)) *
          ∏ j : J, ∑ x ∈ Finset.range (N + 1),
            Complex.exp (2 * Real.pi * Complex.I *
              ((x : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
        ∑ a : J → A, if a = fun _ => c then
            ((N + 1 : ℕ) : ℂ) ^ J.card * ∏ i ∈ I, (f i c.1 : ℂ)
          else 0 := by
      apply sum_congr rfl; intro a _
      have hprod_orth :
          ∏ j : J, ∑ x ∈ Finset.range (N + 1),
            Complex.exp (2 * Real.pi * Complex.I *
              ((x : ℂ) * (((a j).1 : ℂ) - (c.1 : ℂ)) / ((N + 1 : ℕ) : ℂ))) =
          ∏ j : J, if (a j).1 = c.1 then ((N + 1 : ℕ) : ℂ) else 0 := by
        apply prod_congr rfl; intro j _
        have hajN : (a j).1 < N + 1 := Nat.lt_succ_of_le (mem_Ioc.mp (hA (a j).2)).2
        exact OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.sum_exp_orthogonality
          (N + 1) (a j).1 c.1 hajN hcN
      rw [hprod_orth]
      by_cases ha : a = fun _ => c
      · subst ha
        simp only [ite_true]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, mul_comm]
        congr 1
        rw [Finset.prod_coe_sort J (fun j => (f j c.1 : ℂ)),
          Finset.mul_prod_erase I (fun i => (f i c.1 : ℂ)) hi₀]
      · rw [if_neg ha]
        have hex : ∃ j : J, a j ≠ c :=
          Classical.not_forall.mp fun hall => ha (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hjval : (a j).1 ≠ c.1 := fun h => hj (Subtype.ext h)
        have hzero : (∏ j' : J, if (a j').1 = c.1 then ((N + 1 : ℕ) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hjval)
        rw [hzero, mul_zero]
    rw [hinner, Finset.sum_ite_eq' Finset.univ (fun _ => c), if_pos (Finset.mem_univ _)]
  rw [horth, ← mul_assoc, one_div_mul_cancel hMJ0, one_mul,
    Finset.sum_coe_sort A (fun n => ∏ i ∈ I, (f i n : ℂ))]
  push_cast
  rfl

/- ### Part 2: Averaging helper and main reduction theorem -/

lemma fourier_cancellation_implies_correlation
    {k : ℕ} (m : Fin (k + 2) → ℕ) (hzero : m 0 = 0) (heven : ∀ i ≠ 0, Even (m i))
    (hlocal : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q)))
    (I : Finset (Fin (k + 2))) (i₀ : Fin (k + 2)) (hi₀ : i₀ ∈ I)
    (ε : ℝ)
    (hfour : ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
      let W := 2 * ∏ q ∈ s, (q : ℕ)
      ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
      ∀ᶠ N : ℕ in atTop,
        ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
          ∑ ξ : (I.erase i₀) → Fin (N + 1),
            (∏ j : I.erase i₀,
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            starRingEnd ℂ
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε) :
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1)| < ε := by
  classical
  filter_upwards [hfour] with s hs
  intro W
  have hWpos : 0 < W := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  have : NeZero W := ⟨hWpos.ne'⟩
  let S := (Finset.univ : Finset (ZMod W)).filter (fun r => ∀ i, IsUnit (r + (m i : ZMod W)))
  have hScard : S.card = Nat.card {r : ZMod W // ∀ i, IsUnit (r + (m i : ZMod W))} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hSurv_pos_nat : 0 < Nat.card {r : ZMod W // ∀ i, IsUnit (r + (m i : ZMod W))} := by
    rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.surviving_card_wheel
      m hzero heven s]
    exact Finset.prod_pos fun q _ => by
      have : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
      have hlt : Nat.numResidues q m < q := by
        unfold Nat.numResidues
        calc
          _ < Nat.card (ZMod (q : ℕ)) :=
            Set.ncard_lt_card (fun h => hlocal q (Set.range_eq_univ.mp h))
          _ = (q : ℕ) := Nat.card_zmod _
      omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by rw [hScard]; exact_mod_cast hSurv_pos_nat
  have hall : ∀ᶠ N : ℕ in atTop, ∀ r ∈ S,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ : (I.erase i₀) → Fin (N + 1),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro r hr
    exact hs r (mem_filter.mp hr).2
  filter_upwards [eventually_gt_atTop 0, hall] with N hN0 hNall
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod W))
      (fun r => (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)) := by
    intro r1 _ r2 _ hrne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact hrne ((mem_filter.mp hn1).2.symm.trans (mem_filter.mp hn2).2)
  have hper : ∀ r ∈ S,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1)| < ε := by
    intro r hr
    have hmult := discrete_multilinear_fourier I i₀ hi₀ N
      ((Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r))
      (Finset.filter_subset _ _)
      (fun i n => (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1)
    have hscale :
        (((W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1) : ℝ) : ℂ) =
        ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
          ∑ ξ : (I.erase i₀) → Fin (N + 1),
            (∏ j : I.erase i₀,
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            starRingEnd ℂ
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
        hmult]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hscale]
    exact hNall r hr
  have hsplit_eq :
      (W : ℝ) / ((Nat.card {r : ZMod W // ∀ i, IsUnit (r + m i)} : ℝ) * (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ∀ i, Nat.Coprime (n + m i) W),
          ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1) =
      (1 / (S.card : ℝ)) * ∑ r ∈ S,
        ((W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1)) := by
    rw [OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.filter_coprime_eq_biUnion
      m W hWpos N, Finset.sum_biUnion hdisj, ← hScard, ← Finset.mul_sum]
    ring
  rw [hsplit_eq, abs_mul, abs_of_pos (one_div_pos.mpr hSpos)]
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact hSurv_pos_nat)
  calc
    (1 / (S.card : ℝ)) * |∑ r ∈ S, _|
        ≤ (1 / (S.card : ℝ)) * ∑ r ∈ S,
            |(W : ℝ) / (N : ℝ) *
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                ∏ i ∈ I, ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ < (1 / (S.card : ℝ)) * ∑ _r ∈ S, ε :=
      mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty hSne hper) (one_div_pos.mpr hSpos)
    _ = ε := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hSpos.ne', one_mul]

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI4 ε hε
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  by_cases hI5 : 5 ≤ I.card
  · exact fourier_cancellation_implies_correlation m hzero heven hlocal I i₀ hi₀ ε
      (hH2 m hzero heven hinj hlocal I hI5 i₀ hi₀ ε hε)
  · have hIeq : I.card = 4 := by omega
    exact fourier_cancellation_implies_correlation m hzero heven hlocal I i₀ hi₀ ε
      (hH1 m hzero heven hinj hlocal I hIeq i₀ hi₀ ε hε)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1
