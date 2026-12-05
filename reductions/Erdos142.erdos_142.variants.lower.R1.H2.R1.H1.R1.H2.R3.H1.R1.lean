import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^4 control + Parseval 2-fold derivative-spectrum extraction for 5-AP VDW

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H1` (5-AP multicolor
van der Waerden bound at subexponential-log scale) to two analytic milestones in `ZMod p`:
1. `H1` (Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p` above `2 ≤ α ^ 4 * p`).
2. `H2` (Super-polylogarithmic 5-AP existence in `ZMod p` from 2-fold derivative-spectrum
   Fourier correlation `p ^ 4 * (α ^ 5 / 10) ^ 16 ≤ ∑ h₁ h₂, ‖(Δ_{h₁} Δ_{h₂} f)^(ξ h₁ h₂)‖ ^ 2`).

In `main`, color-class pigeonhole selects a dense monochromatic `S ⊆ [1, N]`, Bertrand's
postulate embeds `S` into `ZMod p` without wraparound 5-APs, `H1` gives a large `U^4` cube sum,
Parseval extracts `ξ : ZMod p → ZMod p → ZMod p`, and `H2` produces a 5-AP.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H1_R1

open Filter Real Finset

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p` above the `2 ≤ α^4 p` threshold. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Super-polylogarithmic 5-AP existence from 2-fold derivative-spectrum Fourier correlation. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (p : ℝ) * exp (-c * log (log (p : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p → ZMod p,
        (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E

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
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar p (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [eChar_zero]
  · have hshift : eChar p y * ∑ ξ : ZMod p, eChar p (y * ξ) = ∑ ξ : ZMod p, eChar p (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_add]; congr 1; change y + y * ξ = y * (1 + ξ); ring
    have hne : eChar p y ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]; ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn_pos_z : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have hn1 : 1 ≤ n := by omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar p y - 1) * ∑ ξ : ZMod p, eChar p (y * ξ) = 0 := by linear_combination hshift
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
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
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
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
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
      rw [hz, if_pos rfl]; ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := fun h0 => hv (by linear_combination -h0)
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
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hg x, sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos


lemma u2_le_max_fourier {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x : ZMod p, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 := by
  obtain ⟨ξ₀, hξ₀⟩ := u2_le_fourier_max g hg
  refine ⟨ξ₀, ?_⟩
  have hsum_comm : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) =
      ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
    calc ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)
        = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₄ : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := Finset.sum_comm
  rw [hsum_comm]
  exact hξ₀

lemma u4_le_deriv2_spectrum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x : ZMod p, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          eChar p (x * ξ h₁ h₂)‖ ^ 2 := by
  have hex : ∀ h₁ h₂ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        eChar p (x * ξ₀)‖ ^ 2 := by
    intro h₁ h₂
    let g : ZMod p → ℝ := fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
    have hg : ∀ x, |g x| ≤ 1 := by
      intro x; dsimp only [g]; simp only [abs_mul]
      have h12 : |f x| * |f (x + h₁)| ≤ 1 := by
        calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h34 : |f (x + h₂)| * |f (x + h₁ + h₂)| ≤ 1 := by
        calc |f (x + h₂)| * |f (x + h₁ + h₂)| ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |f x| * |f (x + h₁)| * |f (x + h₂)| * |f (x + h₁ + h₂)|
          = (|f x| * |f (x + h₁)|) * (|f (x + h₂)| * |f (x + h₁ + h₂)|) := by ring
        _ ≤ 1 * 1 := mul_le_mul h12 h34 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨ξ₀, hξ₀⟩ := u2_le_max_fourier g hg
    refine ⟨ξ₀, ?_⟩
    have heq : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) =
        ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have e1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have e2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have e3 : x + h₁ + h₃ + h₂ = x + h₁ + h₂ + h₃ := by ring
      have e4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
      have e5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
      have e6 : x + h₁ + h₄ + h₂ = x + h₁ + h₂ + h₄ := by ring
      have e7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
      have e8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
      have e9 : x + h₁ + h₃ + h₄ + h₂ = x + h₁ + h₂ + h₃ + h₄ := by ring
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
      ring
    rw [heq]
    exact hξ₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

lemma cyclic_embed_5ap_free {N p : ℕ} (hp : p.Prime) (hpN : 2 * N < p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i : ℕ, i < 5 → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < 5), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega); have h1 := hxseq 1 (by omega); rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < 5), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < 5), xs i hi = xs 0 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]; exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < 5), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < 5), xs (4 - i) (by omega) = xs 4 (by omega) + i * δ := by
      intro i; induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (4 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (4 - (i + 1) + 1) (by omega) = xs (4 - i) (by omega) := by congr 1; omega
        rw [hEq] at hs
        have : xs (4 - (i + 1)) (by omega) = xs (4 - i) (by omega) + δ := by omega
        rw [this, hprev]; ring
    refine hfree ⟨xs 4 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]; exact hxsS (4 - i) (by omega)

lemma pigeonhole_color (N q : ℕ) (hq : 0 < q) (col : ℕ → Fin q) :
    ∃ c0 : Fin q, N ≤ q * ((Finset.Icc 1 N).filter (fun x => col x = c0)).card := by
  have hsum : ∑ c0 : Fin q, ((Finset.Icc 1 N).filter (fun x => col x = c0)).card = N := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.Icc 1 N) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [Nat.card_Icc] using h.symm
  by_contra hall
  push Not at hall
  have hlt : ∑ c0 : Fin q, q * ((Finset.Icc 1 N).filter (fun x => col x = c0)).card < q * N := by
    calc
      ∑ c0 : Fin q, q * ((Finset.Icc 1 N).filter (fun x => col x = c0)).card
          < ∑ _c0 : Fin q, N := Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun c0 _ => hall c0)
      _ = q * N := by simp
  rw [← Finset.mul_sum, hsum] at hlt
  omega

lemma vdw5_bounds {p q N m : ℕ} [Fact p.Prime] {A c β : ℝ}
    (hA0 : 0 < A) (hc : 0 < c) (hβ0 : 0 < β) (hq4 : 4 ≤ q) (hN16 : 16 ≤ N)
    (hp_gt : 2 * N < p) (hp_le : p ≤ 2 * (2 * N))
    (hN_ge_exp : Real.exp (Real.exp (Real.log (q : ℝ) ^ β)) ≤ (N : ℝ))
    (hm_ge : 1 + β ≤ (m : ℝ) * β)
    (hβ_ge : max 6 (6 * (m.factorial : ℝ)) ≤ Real.log (q : ℝ) ^ β)
    (hgap_ge : 4 / c ≤ Real.log (q : ℝ) ^ (β * A - 1))
    (hlogq7 : 7 ≤ Real.log (q : ℝ))
    {E : Finset (ZMod p)} (hEcard_ge : N ≤ q * E.card) :
    (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (E.card : ℝ) ∧
    2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 4 * (p : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hp_ge_N : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hp_le_4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hE_ge : (p : ℝ) / (4 * (q : ℝ)) ≤ (E.card : ℝ) := by
    have h1 : (N : ℝ) ≤ (q : ℝ) * (E.card : ℝ) := by exact_mod_cast hEcard_ge
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlogp_ge : Real.exp (Real.log (q : ℝ) ^ β) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) (hN_ge_exp.trans hp_ge_N)
    rwa [Real.log_exp] at h1
  have hllp_ge : Real.log (q : ℝ) ^ β ≤ Real.log (Real.log (p : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hlogp_ge
    rwa [Real.log_exp] at h1
  have hlog4q : Real.log (4 * (q : ℝ)) < c * Real.log (Real.log (p : ℝ)) ^ A := by
    have hlog4 : Real.log 4 < 2 := by
      have h4e2 : (4 : ℝ) < Real.exp 2 := by
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at this
      have := Real.log_lt_log (by norm_num) h4e2; rwa [Real.log_exp] at this
    have h4q_lt : Real.log (4 * (q : ℝ)) < 4 * Real.log (q : ℝ) := by
      rw [Real.log_mul (by norm_num) hqpos.ne']; linarith
    have hpowA_ge : Real.log (q : ℝ) ^ (β * A) ≤ Real.log (Real.log (p : ℝ)) ^ A := by
      have h1 := Real.rpow_le_rpow (by positivity) hllp_ge hA0.le
      rwa [← Real.rpow_mul (by linarith)] at h1
    have hprod : 4 * Real.log (q : ℝ) ≤ c * Real.log (q : ℝ) ^ (β * A) := by
      have h1 : 4 ≤ c * Real.log (q : ℝ) ^ (β * A - 1) := by
        have := mul_le_mul_of_nonneg_left hgap_ge hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log (q : ℝ) by linarith)
      have heq : Real.log (q : ℝ) ^ (β * A - 1) * Real.log (q : ℝ) = Real.log (q : ℝ) ^ (β * A) := by
        rw [show Real.log (q : ℝ) ^ (β * A - 1) * Real.log (q : ℝ) =
            Real.log (q : ℝ) ^ (β * A - 1) * Real.log (q : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (by linarith)]
        congr 1; ring
      linarith [show c * Real.log (q : ℝ) ^ (β * A - 1) * Real.log (q : ℝ) = c * Real.log (q : ℝ) ^ (β * A) by
        rw [mul_assoc, heq]]
    have hc_mul := mul_le_mul_of_nonneg_left hpowA_ge hc.le
    linarith
  have hEgt : (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (E.card : ℝ) := by
    have h4q_lt_exp : 4 * (q : ℝ) < Real.exp (c * Real.log (Real.log (p : ℝ)) ^ A) := by
      have := Real.exp_lt_exp.mpr hlog4q; rwa [Real.exp_log (by positivity)] at this
    have hinv_lt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < 1 / (4 * (q : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left h4q_lt_exp (Real.exp_pos (-c * Real.log (Real.log (p : ℝ)) ^ A))
      have heq : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) *
          Real.exp (c * Real.log (Real.log (p : ℝ)) ^ A) = 1 := by
        rw [← Real.exp_add, show -c * Real.log (Real.log (p : ℝ)) ^ A +
          c * Real.log (Real.log (p : ℝ)) ^ A = 0 by ring, Real.exp_zero]
      linarith
    have hmul := mul_lt_mul_of_pos_left hinv_lt hppos
    have hdiv : (p : ℝ) * (1 / (4 * (q : ℝ))) = (p : ℝ) / (4 * (q : ℝ)) := by ring
    linarith
  refine ⟨hEgt, ?_⟩
  have hα_ge : 1 / (4 * (q : ℝ)) ≤ (E.card : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hppos]
    have := (div_le_iff₀ (by positivity)).mp hE_ge
    linarith
  have h512 : 512 * (q : ℝ) ^ 4 ≤ (p : ℝ) := by
    have htaylor : (Real.log (q : ℝ) ^ β) ^ m / (m.factorial : ℝ) ≤ Real.exp (Real.log (q : ℝ) ^ β) :=
      Real.pow_div_factorial_le_exp (Real.log (q : ℝ) ^ β) (by positivity) m
    have hpow_m : (Real.log (q : ℝ) ^ β) ^ m = Real.log (q : ℝ) ^ ((m : ℝ) * β) := by
      rw [← Real.rpow_natCast (Real.log (q : ℝ) ^ β) m, ← Real.rpow_mul (by linarith), mul_comm]
    have hlogq_ge1β : Real.log (q : ℝ) * Real.log (q : ℝ) ^ β ≤ Real.log (q : ℝ) ^ ((m : ℝ) * β) := by
      calc Real.log (q : ℝ) * Real.log (q : ℝ) ^ β
          = Real.log (q : ℝ) ^ (1 : ℝ) * Real.log (q : ℝ) ^ β := by rw [Real.rpow_one]
        _ = Real.log (q : ℝ) ^ (1 + β) := (Real.rpow_add (by linarith) 1 β).symm
        _ ≤ Real.log (q : ℝ) ^ ((m : ℝ) * β) := Real.rpow_le_rpow_of_exponent_le (by linarith) hm_ge
    have h6m : 6 * (m.factorial : ℝ) ≤ Real.log (q : ℝ) ^ β := le_trans (le_max_right _ _) hβ_ge
    have h6logq : 6 * Real.log (q : ℝ) ≤ Real.log (p : ℝ) := by
      have h1 : 6 * Real.log (q : ℝ) ≤ Real.log (q : ℝ) * Real.log (q : ℝ) ^ β / (m.factorial : ℝ) := by
        rw [le_div_iff₀ hmfac_pos]; nlinarith
      have h2 : Real.log (q : ℝ) * Real.log (q : ℝ) ^ β / (m.factorial : ℝ) ≤
          (Real.log (q : ℝ) ^ β) ^ m / (m.factorial : ℝ) := by
        rw [hpow_m]; exact div_le_div_of_nonneg_right hlogq_ge1β hmfac_pos.le
      linarith
    have hlog512 : Real.log 512 ≤ 7 := by
      have h512e7 : (512 : ℝ) ≤ Real.exp 7 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h7 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
        rw [← Real.exp_nat_mul] at h7; norm_num at h7 ⊢; linarith
      have := Real.log_le_log (by norm_num) h512e7; rwa [Real.log_exp] at this
    have hlog_bd : Real.log (512 * (q : ℝ) ^ 4) ≤ Real.log (p : ℝ) := by
      calc Real.log (512 * (q : ℝ) ^ 4)
          = Real.log 512 + 4 * Real.log (q : ℝ) := by
              rw [Real.log_mul (by norm_num) (pow_pos hqpos 4).ne', Real.log_pow]; push_cast; ring
        _ ≤ 7 + 4 * Real.log (q : ℝ) := by linarith [hlog512]
        _ ≤ 6 * Real.log (q : ℝ) := by linarith [hlogq7]
        _ ≤ Real.log (p : ℝ) := h6logq
    exact (Real.log_le_log_iff (by positivity) hppos).mp hlog_bd
  have hpow4 : (1 / (4 * (q : ℝ))) ^ 4 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hα_ge 4
  have hmul := mul_le_mul hpow4 h512 (by positivity) (by positivity)
  have hsimp : (1 / (4 * (q : ℝ))) ^ 4 * (512 * (q : ℝ) ^ 4) = 2 := by
    field_simp [hqpos.ne']; ring
  linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3.H1 := by
  intro hvn hinv
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  let β : ℝ := (1 + 1 / A) / 2
  have hA0 : 0 < A := by linarith
  have h1A : 1 / A < 1 := (div_lt_one hA0).mpr hA1
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hβA : 1 < β * A := by
    have : β * A = (A + 1) / 2 := by dsimp [β]; field_simp [hA0.ne']
    linarith
  refine ⟨1, β, zero_lt_one, hβ0, hβ1, ?_⟩
  have hlogq : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowβ : Tendsto (fun t : ℝ => t ^ β) atTop atTop := tendsto_rpow_atTop hβ0
  have hpow_gap : Tendsto (fun t : ℝ => t ^ (β * A - 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  have hexp_pow : Tendsto (fun q : ℕ => Real.exp (Real.exp (1 * Real.log (q : ℝ) ^ β))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp (by
      simpa only [Function.comp_def, one_mul] using hpowβ.comp hlogq))
  let m : ℕ := ⌈1 / β⌉₊ + 1
  have hm_ge : 1 + β ≤ (m : ℝ) * β := by
    have hceil : 1 / β ≤ (⌈1 / β⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : 1 ≤ (⌈1 / β⌉₊ : ℝ) * β := by
      have := mul_le_mul_of_nonneg_right hceil hβ0.le
      rwa [one_div_mul_cancel hβ0.ne'] at this
    dsimp [m]; push_cast; nlinarith
  filter_upwards [eventually_ge_atTop 4, hexp_pow.eventually_ge_atTop (max (P₀ : ℝ) 16),
    (hpowβ.comp hlogq).eventually_ge_atTop (max 6 (6 * (m.factorial : ℝ))),
    (hpow_gap.comp hlogq).eventually_ge_atTop (4 / c),
    hlogq.eventually_ge_atTop 7] with q hq4 hN_ge hβ_ge hgap_ge hlogq7 col
  simp only [Function.comp_apply] at hβ_ge hgap_ge
  set N : ℕ := ⌈Real.exp (Real.exp (1 * Real.log (q : ℝ) ^ β))⌉₊
  have hN_ge_exp : Real.exp (Real.exp (Real.log (q : ℝ) ^ β)) ≤ (N : ℝ) := by
    dsimp [N]; simpa only [one_mul] using Nat.le_ceil (Real.exp (Real.exp (1 * Real.log (q : ℝ) ^ β)))
  have hN_ge_P0 : P₀ ≤ N := by
    have h1 : (P₀ : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) (le_trans hN_ge (Nat.le_ceil _))
    exact_mod_cast h1
  have hN_ge_16 : 16 ≤ N := by
    have h1 : (16 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) (le_trans hN_ge (Nat.le_ceil _))
    exact_mod_cast h1
  obtain ⟨c0, hc0⟩ := pigeonhole_color N q (by omega) col
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun x => col x = c0)
  by_contra hno
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hmem⟩
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    have hm := Finset.mem_filter.mp (hmem i hi)
    have h0 := Finset.mem_filter.mp (hmem 0 (by omega))
    simp only [zero_mul, add_zero] at h0
    exact ⟨hm.1, hm.2.trans h0.2.symm⟩
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨hEcard, hEfree⟩ := cyclic_embed_5ap_free hp_prime hp_gt (Finset.filter_subset _ _) hSfree
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hEcard_ge : N ≤ q * E.card := by rwa [hEcard]
  obtain ⟨hEgt, hdense⟩ := vdw5_bounds hA0 hc hβ0 hq4 hN_ge_16 hp_gt hp_le hN_ge_exp hm_ge hβ_ge hgap_ge hlogq7 hEcard_ge
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hU4 := hvn p E hEfree hdense
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp [α]; rw [div_le_one hppos]
    have hle : E.card ≤ p := by
      calc E.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ E
        _ = p := by simp
    exact_mod_cast hle
  have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
    intro x; dsimp [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨ξ, hξ⟩ := u4_le_deriv2_spectrum f hf_bd
  have hmul_le : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          eChar p (x * ξ h₁ h₂)‖ ^ 2 := by
    calc (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
      _ ≤ _ := hU4
      _ ≤ _ := hξ
  have hcorr : (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          eChar p (x * ξ h₁ h₂)‖ ^ 2 :=
    le_of_mul_le_mul_left hmul_le hppos
  exact hEfree (hP₀ p (by omega) E hEgt ⟨ξ, hcorr⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H1_R1
