import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
# Higher-order Gowers derivative-spectrum Fourier extraction reduction for k = 5 and k >= 6

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R2.H1` (every sufficiently dense
subset of `ZMod p` with large Gowers `U^(k-1)` cube sum contains a nontrivial `k`-AP for
`k >= 5`) to derivative-spectrum Fourier correlation for `(k - 3)`-fold multiplicative
derivatives `Δ_h f`, split into `k = 5` (`H1`) and `k >= 6` (`H2`), by proving inside `main`:
1. Additive character orthogonality and Parseval's identity on `ZMod p` for `e(t) = exp(2πi t/p)`.
2. The `U^2` Fourier fourth-moment identity `p * U^2(g) = ∑_ξ ‖ĝ ξ‖^4` and `L^∞-L^2` extraction
   `∃ ξ, U^2(g) ≤ p * ‖ĝ ξ‖^2` for every 1-bounded real function `g : ZMod p → ℝ`.
3. Cube factorization `U^(k-1)(f) = ∑_{h : Fin (k-3) → ZMod p} U^2(Δ_h f)` via `Fin (k - 1) ≃ Fin 2 ⊕ Fin (k - 3)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1

open Filter Real Finset

/-- Super-polylogarithmic 5-AP existence in `ZMod p` from large 2-fold derivative-spectrum
Fourier correlation. -/
def H1 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ S : Finset (ZMod p),
      let α : ℝ := (S.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
      (∃ ξ : (Fin 2 → ZMod p) → ZMod p,
        (p : ℝ) ^ 4 * (α ^ 5 / (2 * (5 : ℝ))) ^ (2 ^ 4) ≤
          ∑ h : Fin 2 → ZMod p,
            ‖∑ x : ZMod p,
              ((∏ τ : Fin 2 → Bool, f (x + ∑ r : Fin 2, if τ r then h r else 0) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
      ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin 5, x + (i.val : ZMod p) * d ∈ S

/-- Super-polylogarithmic k-AP existence in `ZMod p` for `k >= 6` from large `(k - 3)`-fold
derivative-spectrum Fourier correlation. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ S : Finset (ZMod p),
      let α : ℝ := (S.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
      (∃ ξ : (Fin (k - 3) → ZMod p) → ZMod p,
        (p : ℝ) ^ (k - 1) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
          ∑ h : Fin (k - 3) → ZMod p,
            ‖∑ x : ZMod p,
              ((∏ τ : Fin (k - 3) → Bool, f (x + ∑ r : Fin (k - 3), if τ r then h r else 0) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
      ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S

private noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] : eChar p 0 = 1 := by
  unfold eChar; simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar p a) = eChar p (-a) := by
  have hconj : starRingEnd ℂ (eChar p a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : eChar p (-a) * eChar p a = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * eChar p a = 1 := by
    unfold eChar
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : eChar p a ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar p (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy
    simp [eChar_zero]
  · have hshift : eChar p y * ∑ ξ : ZMod p, eChar p (y * ξ) = ∑ ξ : ZMod p, eChar p (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_add]
      congr 1
      change y + y * ξ = y * (1 + ξ)
      ring
    have hne : eChar p y ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]
        ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn1 : 1 ≤ n := by
        have : (0 : ℤ) < n := by exact_mod_cast hn_pos
        omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar p y - 1) * ∑ ξ : ZMod p, eChar p (y * ξ) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, eChar_neg]
      have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y) * ξ) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdiag : ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) =
        (p : ℂ) * (g x : ℂ) ^ 2 := by
      rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hyx
        have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        rw [if_neg hne, mul_zero]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    exact hdiag
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_neg]
        have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
          rw [← eChar_add]; congr 1; ring
        calc
          (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ) = eChar p ((x - y + u - v) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * eChar p ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y + u - v) * ξ) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]
      ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := by
        intro h0
        apply hv
        linear_combination -h0
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma u2_le_fourier_max {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 := parseval_fourth g
  have h2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc
      ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hb := hg x
        nlinarith [sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ξ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            exact mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by
            rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by
            gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

private def splitFinEquiv (k : ℕ) (hk : 5 ≤ k) : (Fin 2 ⊕ Fin (k - 3)) ≃ Fin (k - 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def splitFunEquiv {α : Type*} (k : ℕ) (hk : 5 ≤ k) :
    ((Fin 2 → α) × (Fin (k - 3) → α)) ≃ (Fin (k - 1) → α) :=
  (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin (k - 3)) α).symm.trans
    (Equiv.arrowCongr (splitFinEquiv k hk) (Equiv.refl α))

lemma cube_factor_u2 {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k) (f : ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
      ∏ ω : Fin (k - 1) → Bool, f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) =
    ∑ h' : Fin (k - 3) → ZMod p,
      let g : ZMod p → ℝ := fun x =>
        ∏ τ : Fin (k - 3) → Bool, f (x + ∑ r : Fin (k - 3), if τ r then h' r else 0)
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hinner : ∀ x : ZMod p,
      ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool, f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) =
      ∑ h' : Fin (k - 3) → ZMod p,
        let g : ZMod p → ℝ := fun y =>
          ∏ τ : Fin (k - 3) → Bool, f (y + ∑ r : Fin (k - 3), if τ r then h' r else 0)
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
    intro x
    have hsplit_h := (Fintype.sum_equiv (splitFunEquiv (α := ZMod p) k hk)
      (fun p_h : (Fin 2 → ZMod p) × (Fin (k - 3) → ZMod p) =>
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then splitFunEquiv k hk p_h j else 0))
      (fun h : Fin (k - 1) → ZMod p =>
        ∏ ω : Fin (k - 1) → Bool, f (x + ∑ j : Fin (k - 1), if ω j then h j else 0))
      (fun _ => rfl)).symm
    rw [hsplit_h, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun h' _ => ?_
    dsimp only
    let g : ZMod p → ℝ := fun y =>
      ∏ τ : Fin (k - 3) → Bool, f (y + ∑ r : Fin (k - 3), if τ r then h' r else 0)
    have hprod_split : ∀ h₂f : Fin 2 → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then splitFunEquiv k hk (h₂f, h') j else 0) =
        g x * g (x + h₂f 0) * g (x + h₂f 1) * g (x + h₂f 0 + h₂f 1) := by
      intro h₂f
      have hp1 := (Fintype.prod_equiv (splitFunEquiv (α := Bool) k hk)
        (fun pω : (Fin 2 → Bool) × (Fin (k - 3) → Bool) =>
          f (x + ∑ j : Fin (k - 1),
            if splitFunEquiv k hk pω j then splitFunEquiv k hk (h₂f, h') j else 0))
        (fun ω : Fin (k - 1) → Bool =>
          f (x + ∑ j : Fin (k - 1), if ω j then splitFunEquiv k hk (h₂f, h') j else 0))
        (fun _ => rfl)).symm
      rw [hp1, Fintype.prod_prod_type]
      have hterm : ∀ (σ : Fin 2 → Bool) (τ : Fin (k - 3) → Bool),
          ∑ j : Fin (k - 1),
            (if splitFunEquiv k hk (σ, τ) j then splitFunEquiv k hk (h₂f, h') j else 0) =
          (if σ 0 then h₂f 0 else 0) + (if σ 1 then h₂f 1 else 0) +
            ∑ r : Fin (k - 3), if τ r then h' r else 0 := by
        intro σ τ
        have hsum_eq := (Fintype.sum_equiv (splitFinEquiv k hk)
          (fun u : Fin 2 ⊕ Fin (k - 3) =>
            if splitFunEquiv k hk (σ, τ) (splitFinEquiv k hk u)
            then splitFunEquiv k hk (h₂f, h') (splitFinEquiv k hk u) else 0)
          (fun j : Fin (k - 1) =>
            if splitFunEquiv k hk (σ, τ) j then splitFunEquiv k hk (h₂f, h') j else 0)
          (fun _ => rfl)).symm
        rw [hsum_eq, Fintype.sum_sum_type, Fin.sum_univ_two]
        have hL : ∀ i : Fin 2,
            splitFunEquiv k hk (σ, τ) (splitFinEquiv k hk (Sum.inl i)) = σ i ∧
            splitFunEquiv k hk (h₂f, h') (splitFinEquiv k hk (Sum.inl i)) = h₂f i := by
          intro i; simp [splitFunEquiv]
        have hR : ∀ r : Fin (k - 3),
            splitFunEquiv k hk (σ, τ) (splitFinEquiv k hk (Sum.inr r)) = τ r ∧
            splitFunEquiv k hk (h₂f, h') (splitFinEquiv k hk (Sum.inr r)) = h' r := by
          intro r; simp [splitFunEquiv]
        simp only [hL, hR]
      simp_rw [hterm]
      have hfin2 : ∏ σ : Fin 2 → Bool,
          ∏ τ : Fin (k - 3) → Bool,
            f (x + ((if σ 0 then h₂f 0 else 0) + (if σ 1 then h₂f 1 else 0) +
              ∑ r : Fin (k - 3), if τ r then h' r else 0)) =
          g x * g (x + h₂f 0) * g (x + h₂f 1) * g (x + h₂f 0 + h₂f 1) := by
        let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
          { toFun := fun b i => if i = 0 then b.1 else b.2
            invFun := fun σ => (σ 0, σ 1)
            left_inv := fun ⟨a, b⟩ => by simp
            right_inv := fun σ => by ext i; fin_cases i <;> simp }
        have hp2 := (Fintype.prod_equiv e2
          (fun b : Bool × Bool =>
            ∏ τ : Fin (k - 3) → Bool,
              f (x + ((if b.1 then h₂f 0 else 0) + (if b.2 then h₂f 1 else 0) +
                ∑ r : Fin (k - 3), if τ r then h' r else 0)))
          (fun σ : Fin 2 → Bool =>
            ∏ τ : Fin (k - 3) → Bool,
              f (x + ((if σ 0 then h₂f 0 else 0) + (if σ 1 then h₂f 1 else 0) +
                ∑ r : Fin (k - 3), if τ r then h' r else 0)))
          (fun ⟨a, b⟩ => by simp [e2])).symm
        rw [hp2, Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
        have heq1 : (∏ τ : Fin (k - 3) → Bool, f (x + (h₂f 0 + h₂f 1 + ∑ r, if τ r then h' r else 0))) =
            g (x + h₂f 0 + h₂f 1) := by
          dsimp [g]; refine Finset.prod_congr rfl fun τ _ => by congr 1; ring
        have heq2 : (∏ τ : Fin (k - 3) → Bool, f (x + (h₂f 0 + ∑ r, if τ r then h' r else 0))) =
            g (x + h₂f 0) := by
          dsimp [g]; refine Finset.prod_congr rfl fun τ _ => by congr 1; ring
        have heq3 : (∏ τ : Fin (k - 3) → Bool, f (x + (h₂f 1 + ∑ r, if τ r then h' r else 0))) =
            g (x + h₂f 1) := by
          dsimp [g]; refine Finset.prod_congr rfl fun τ _ => by congr 1; ring
        rw [heq1, heq2, heq3]
        dsimp [g]
        ring
      exact hfin2
    simp_rw [hprod_split]
    let e2z : (ZMod p × ZMod p) ≃ (Fin 2 → ZMod p) :=
      { toFun := fun b i => if i = 0 then b.1 else b.2
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun v => by ext i; fin_cases i <;> simp }
    have hs2 := (Fintype.sum_equiv e2z
      (fun b : ZMod p × ZMod p => g x * g (x + b.1) * g (x + b.2) * g (x + b.1 + b.2))
      (fun h₂f : Fin 2 → ZMod p => g x * g (x + h₂f 0) * g (x + h₂f 1) * g (x + h₂f 0 + h₂f 1))
      (fun ⟨a, b⟩ => by simp [e2z])).symm
    rw [hs2, Fintype.sum_prod_type]
  simp_rw [hinner]
  rw [Finset.sum_comm]

lemma derivative_spectrum_extraction {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k)
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : (Fin (k - 3) → ZMod p) → ZMod p,
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool, f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) ≤
      (p : ℝ) * ∑ h' : Fin (k - 3) → ZMod p,
        ‖∑ x : ZMod p,
          ((∏ τ : Fin (k - 3) → Bool, f (x + ∑ r : Fin (k - 3), if τ r then h' r else 0) : ℝ) : ℂ) *
            eChar p (x * ξ h')‖ ^ 2 := by
  have hper : ∀ h' : Fin (k - 3) → ZMod p, ∃ ξ₀ : ZMod p,
      let g : ZMod p → ℝ := fun x =>
        ∏ τ : Fin (k - 3) → Bool, f (x + ∑ r : Fin (k - 3), if τ r then h' r else 0)
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 := by
    intro h'
    apply u2_le_fourier_max
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun τ _ => hf _)
  choose ξ hξ using hper
  refine ⟨ξ, ?_⟩
  rw [cube_factor_u2 hk f, Finset.mul_sum]
  exact Finset.sum_le_sum fun h' _ => hξ h'

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro h5 h6 k hk
  have hcorr : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
      ∀ S : Finset (ZMod p),
        let α : ℝ := (S.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
        (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
        (∃ ξ : (Fin (k - 3) → ZMod p) → ZMod p,
          (p : ℝ) ^ (k - 1) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
            ∑ h : Fin (k - 3) → ZMod p,
              ‖∑ x : ZMod p,
                ((∏ τ : Fin (k - 3) → Bool, f (x + ∑ r : Fin (k - 3), if τ r then h r else 0) : ℝ) : ℂ) *
                  eChar p (x * ξ h)‖ ^ 2) →
        ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S := by
    rcases eq_or_lt_of_le hk with rfl | hk6
    · exact h5
    · exact h6 k hk6
  obtain ⟨A, c, hA, hc, hP⟩ := hcorr
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hP] with p hp _ S
  dsimp only
  intro hdens hcube
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let α : ℝ := (S.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one hp_pos]
    have hcard : S.card ≤ p := by
      calc S.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ S
        _ = p := by simp
    exact_mod_cast hcard
  have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
    intro x
    dsimp [f]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨ξ, hξ⟩ := derivative_spectrum_extraction hk f hf_bd
  have hmul_le : (p : ℝ) * ((p : ℝ) ^ (k - 1) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1))) ≤
      (p : ℝ) * ∑ h : Fin (k - 3) → ZMod p,
        ‖∑ x : ZMod p,
          ((∏ τ : Fin (k - 3) → Bool, f (x + ∑ r : Fin (k - 3), if τ r then h r else 0) : ℝ) : ℂ) *
            eChar p (x * ξ h)‖ ^ 2 := by
    have hpk : (p : ℝ) * (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := by
      rw [← pow_succ', show (k - 1) + 1 = k by omega]
    calc
      (p : ℝ) * ((p : ℝ) ^ (k - 1) * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)))
          = (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) := by rw [← mul_assoc, hpk]
      _ ≤ ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ ω : Fin (k - 1) → Bool, f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) := hcube
      _ ≤ _ := hξ
  exact hp S hdens ⟨ξ, le_of_mul_le_mul_left hmul_le hp_pos⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R1
