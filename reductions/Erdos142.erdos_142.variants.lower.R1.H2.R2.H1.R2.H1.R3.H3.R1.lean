import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R2.H1.R3.H3.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R2.H1.R3.H3
-- Credit: @agentcarlosian

/-!
# Gowers U^4 + 2-fold Parseval derivative-spectrum reduction for k >= 5 sublinear density increment

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3.H3` (the `k >= 5` sublinear
density increment step under `C * p ^ β + R <= log (log N)`) to three milestones:
1. `H1`: Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` above `2 <= α ^ 4 * q`.
2. `H2`: Super-polylogarithmic 5-AP existence in `ZMod q` from 2-fold derivative-spectrum
   Fourier correlation.
3. `H3`: Super-polylogarithmic `k`-AP existence in `Finset.Icc 1 N` for `k >= 6`.

Inside `main`, we prove unconditionally:
- Bertrand prime cyclic embedding `S ⊆ [1, N] -> ZMod q` (`5 * N < q <= 10 * N`) preserving
  cardinality and 5-AP-freeness without wraparound progressions (`cyclic_embed_5ap_free`).
- Discrete additive-character orthogonality and Parseval second and fourth moment identities
  (`parseval_sq`, `parseval_fourth`, `u2_le_fourier_max`, `u4_le_deriv2_spectrum`) extracting the
  2-fold derivative-spectrum map `ξ : ZMod q -> ZMod q -> ZMod q` from the `U^4` cube sum.
- Asymptotic super-polylogarithmic vs stretched-exponential dominance (`superpolylog_beats_rpow`)
  eliminating the high-budget progression-free regime for both `k = 5` and `k >= 6`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3_H3_R1

open Filter Real Finset

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod q` above the `2 ≤ α^4 q` threshold. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Finset (ZMod q)),
    (¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (q : ℝ) →
    (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Super-polylogarithmic 5-AP existence in `ZMod q` from 2-fold derivative-spectrum Fourier correlation. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in Filter.atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E

/-- Super-polylogarithmic `k`-AP existence in `Finset.Icc 1 N` for `k ≥ 6`. -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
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
          = (2 * Real.pi * Complex.I / (p : ℂ)) *
              ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] :
    Complex.exp (2 * Real.pi * Complex.I * (((0 : ZMod p).val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
  simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change starRingEnd ℂ (ep a) = ep (-a)
  have hconj : starRingEnd ℂ (ep a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    dsimp only [ep]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : ep (-a) * ep a = 1 := by
    dsimp only [ep]
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * ep a = 1 := by
    dsimp only [ep]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((y * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
      if y = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ ξ : ZMod p, ep (y * ξ) = if y = 0 then (p : ℂ) else 0
  split_ifs with hy
  · subst hy
    simp [ep, ZMod.card]
  · have hshift : ep y * ∑ ξ : ZMod p, ep (y * ξ) = ∑ ξ : ZMod p, ep (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      dsimp only [ep]
      rw [← eChar_add]
      have : y + y * ξ = y * (Equiv.addLeft (1 : ZMod p) ξ) := by
        change y + y * ξ = y * (1 + ξ)
        ring
      rw [this]
    have hne : ep y ≠ 1 := by
      intro h1
      dsimp only [ep] at h1
      rw [Complex.exp_eq_one_iff] at h1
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
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by
        nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn_pos_z : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (ep y - 1) * ∑ ξ : ZMod p, ep (y * ξ) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 =
    (p : ℝ) * ∑ x : ZMod p, g x ^ 2
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hneg : starRingEnd ℂ (ep (y * ξ)) = ep (-(y * ξ)) := eChar_neg (y * ξ)
      rw [hneg]
      have hmul : ep (x * ξ) * ep (-(y * ξ)) = ep ((x - y) * ξ) := by
        dsimp only [ep]
        rw [← eChar_add]
        have : x * ξ + -(y * ξ) = (x - y) * ξ := by ring
        rw [this]
      calc
        (g x : ℂ) * ep (x * ξ) * ((g y : ℂ) * ep (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (ep (x * ξ) * ep (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, ep ((x - y) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hsum : ∀ d : ZMod p, ∑ ξ : ZMod p, ep (d * ξ) = if d = 0 then (p : ℂ) else 0 :=
      fun d => sum_eChar_mul d
    simp_rw [hswap, hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 =
    (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ep ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hneg : starRingEnd ℂ (ep (y * ξ)) = ep (-(y * ξ)) := eChar_neg (y * ξ)
        rw [hneg]
        have hmul : ep (x * ξ) * ep (-(y * ξ)) = ep ((x - y) * ξ) := by
          dsimp only [ep]
          rw [← eChar_add]
          have : x * ξ + -(y * ξ) = (x - y) * ξ := by ring
          rw [this]
        calc
          (g x : ℂ) * ep (x * ξ) * ((g y : ℂ) * ep (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (ep (x * ξ) * ep (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : ep ((x - y) * ξ) * ep ((u - v) * ξ) = ep ((x - y + u - v) * ξ) := by
        dsimp only [ep]
        rw [← eChar_add]
        have : (x - y) * ξ + (u - v) * ξ = (x - y + u - v) * ξ := by ring
        rw [this]
      calc
        (g x : ℂ) * (g y : ℂ) * ep ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * ep ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (ep ((x - y) * ξ) * ep ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ep ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ep ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, ep ((x - y + u - v) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    have hsum : ∀ d : ZMod p, ∑ ξ : ZMod p, ep (d * ξ) = if d = 0 then (p : ℂ) else 0 :=
      fun d => sum_eChar_mul d
    simp_rw [hpull, hsum]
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
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let ep : ZMod p → ℂ := fun t =>
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := parseval_fourth g
  have h2 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hg x, sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp [ZMod.card]
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ =>
              mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by
            rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos

lemma u2_le_max_fourier {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x : ZMod p, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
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
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hex : ∀ h₁ h₂ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ₀).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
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

lemma superpolylog_beats_rpow {A c β C_add K L : ℝ} (hA : 1 < A) (hc : 0 < c)
    (hβ0 : 0 < β) (hAβ : 1 < A * β) (hK : 0 < K) (_hCadd : 0 ≤ C_add) (hL : 0 ≤ L) (Q₀ : ℕ) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      t ^ (1 / β) + C_add < c * t ^ A ∧
      K * t ^ (1 / β) + L ≤ Real.exp t ∧
      (Q₀ : ℝ) ≤ Real.exp (Real.exp t) := by
  have hlt : 1 / β < A := (div_lt_iff₀ hβ0).mpr (by linarith)
  have hdiff : 0 < A - 1 / β := by linarith
  have h1 : ∀ᶠ t : ℝ in atTop, 2 / c ≤ t ^ (A - 1 / β) :=
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (2 / c)
  have h2 : ∀ᶠ t : ℝ in atTop, (C_add + 1) / (c / 2) ≤ t ^ A :=
    (tendsto_rpow_atTop (by linarith : 0 < A)).eventually_ge_atTop ((C_add + 1) / (c / 2))
  let m : ℕ := ⌈1 / β⌉₊ + 1
  have hm_ge : 1 / β ≤ ((m - 1 : ℕ) : ℝ) := by
    have : m - 1 = ⌈1 / β⌉₊ := by omega
    rw [this]; exact Nat.le_ceil _
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp h1
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp h2
  let T₀ : ℝ := max (max (max 2 T1) (max T2 (2 * K * (Nat.factorial m : ℝ) + 2 * L + 2)))
    (Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) + 2)
  refine ⟨T₀, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT1t : 2 / c ≤ t ^ (A - 1 / β) :=
    hT1 t (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) ht)
  have hT2t : (C_add + 1) / (c / 2) ≤ t ^ A :=
    hT2 t (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) ht)
  have hT3t : 2 * K * (Nat.factorial m : ℝ) + 2 * L + 2 ≤ t :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) ht
  have hT4t : Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) + 2 ≤ t :=
    le_trans (le_max_right _ _) ht
  refine ⟨?_, ?_, ?_⟩
  · have hmul_A : t ^ A = t ^ (1 / β) * t ^ (A - 1 / β) := by
      rw [← Real.rpow_add htpos]; congr 1; ring
    have hpart1 : t ^ (1 / β) ≤ (c / 2) * t ^ A := by
      rw [hmul_A]
      have hrp : 0 ≤ t ^ (1 / β) := Real.rpow_nonneg htpos.le _
      have hmul := mul_le_mul_of_nonneg_left hT1t hrp
      have hdiv : (c / 2) * (t ^ (1 / β) * (2 / c)) = t ^ (1 / β) := by field_simp [hc.ne']
      have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ c / 2 by positivity)
      linarith
    have hpart2 : C_add + 1 ≤ (c / 2) * t ^ A := by
      rwa [div_le_iff₀ (show 0 < c / 2 by positivity), mul_comm] at hT2t
    linarith
  · have hpow_le : t ^ (1 / β) ≤ t ^ (m - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1 hm_ge
    have hm_pos : 1 ≤ m := by omega
    have htm : t ^ (m - 1) * t = t ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hfac : t ^ m / (Nat.factorial m : ℝ) ≤ Real.exp t :=
      Real.pow_div_factorial_le_exp t htpos.le m
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have htm_le : t ^ m ≤ (Nat.factorial m : ℝ) * Real.exp t := by
      rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
    have h1_le : K * t ^ (1 / β) ≤ (1 / 2) * Real.exp t := by
      have hKt : K * t ^ (1 / β) * t ≤ K * ((Nat.factorial m : ℝ) * Real.exp t) := by
        calc K * t ^ (1 / β) * t
            ≤ K * t ^ (m - 1) * t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK.le) htpos.le
          _ = K * (t ^ (m - 1) * t) := by ring
          _ = K * t ^ m := by rw [htm]
          _ ≤ K * ((Nat.factorial m : ℝ) * Real.exp t) := by nlinarith
      have h2Kt : 2 * K * (Nat.factorial m : ℝ) ≤ t := by linarith
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      have : (2 * K * (Nat.factorial m : ℝ)) * Real.exp t ≤ t * Real.exp t :=
        mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
      nlinarith
    have h2_le : L ≤ (1 / 2) * Real.exp t := by
      have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
      have hKfac : 0 ≤ 2 * K * (Nat.factorial m : ℝ) := by positivity
      linarith
    linarith
  · have hQ3 : 0 < (Q₀ : ℝ) + 3 := by positivity
    have hlogQ3_pos : 0 < Real.log ((Q₀ : ℝ) + 3) + 3 := by
      have : 0 ≤ Real.log ((Q₀ : ℝ) + 3) := Real.log_nonneg (by linarith)
      linarith
    have hexp1 : Real.log ((Q₀ : ℝ) + 3) + 3 ≤ Real.exp t := by
      have hle : Real.log (Real.log ((Q₀ : ℝ) + 3) + 3) ≤ t := by linarith
      exact (Real.log_le_iff_le_exp hlogQ3_pos).mp hle
    have hexp2 : (Q₀ : ℝ) + 3 ≤ Real.exp (Real.exp t) := by
      have hle : Real.log ((Q₀ : ℝ) + 3) ≤ Real.exp t := by linarith
      exact (Real.log_le_iff_le_exp hQ3).mp hle
    linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3.H3 := by
  intro hvn hinv hhi k hk
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨A, c, hA1, hc, hP⟩ := hinv
    obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hP
    let ν : ℝ := min (1 / 2) ((A - 1) / A)
    have hν0 : 0 < ν := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hν1 : ν < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let β : ℝ := 1 - ν / 2
    have hβ0 : 0 < β := by dsimp only [β]; linarith
    have hβ1 : β < 1 := by dsimp only [β]; linarith
    have hAβ : 1 < A * β := by
      have hνA : ν ≤ (A - 1) / A := min_le_right _ _
      have hApos : 0 < A := by linarith
      have hAν : A * ν ≤ A - 1 := by
        have := mul_le_mul_of_nonneg_left hνA hApos.le
        rwa [mul_div_cancel₀ _ hApos.ne'] at this
      dsimp only [β]; linarith
    obtain ⟨T₀, hT₀2, hT₀⟩ := superpolylog_beats_rpow hA1 hc hβ0 hAβ
      (show (0 : ℝ) < 4 by norm_num) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1250)) (max Q₀ 16)
    refine ⟨β, 1, 2, T₀, hβ0, hβ1, one_pos, ?_⟩
    intro R hR N S hN hS hScard hfree
    dsimp only
    set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with hpdef
    intro hp2 hloglog
    exfalso
    have hp_pos : 0 < p := by linarith
    have hR0 : 0 ≤ R := by linarith
    have hloglogN_ge : T₀ ≤ Real.log (Real.log (N : ℝ)) := by
      have : 0 ≤ p ^ β := Real.rpow_nonneg hp_pos.le _
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hScard
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (5 * N) (by omega)
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    have hN_lt_q : (N : ℝ) < (q : ℝ) := by exact_mod_cast (show N < q by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogN_le_logq : Real.log (N : ℝ) ≤ Real.log (q : ℝ) := Real.log_le_log hN_pos hN_lt_q.le
    have ht_ge_logN : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (q : ℝ)) :=
      Real.log_le_log hlogN_pos hlogN_le_logq
    set t : ℝ := Real.log (Real.log (q : ℝ))
    have ht_ge : T₀ ≤ t := le_trans hloglogN_ge ht_ge_logN
    obtain ⟨hbeat1, hbeat2, hbeat3⟩ := hT₀ t ht_ge
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlogN_pos hlogN_le_logq
    have hexpt : Real.exp t = Real.log (q : ℝ) := Real.exp_log hlogq_pos
    have hexpexpt : Real.exp (Real.exp t) = (q : ℝ) := by rw [hexpt, Real.exp_log hq_pos]
    have hq_ge_Q0 : Q₀ ≤ q := by
      have h1 : ((max Q₀ 16 : ℕ) : ℝ) ≤ (q : ℝ) := by rwa [hexpexpt] at hbeat3
      have h2 : max Q₀ 16 ≤ q := by exact_mod_cast h1
      omega
    have hp_le_trpow : p ≤ t ^ (1 / β) := by
      have h1 : p ^ β ≤ t := by linarith
      have h2 : (p ^ β) ^ (1 / β) ≤ t ^ (1 / β) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) h1 (by positivity)
      rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h2
      exact h2
    have hE := cyclic_embed_5ap_free hq_prime (by omega) hS hfree
    set E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
    have hEcard : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hE.1
    have hlog_le_p : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := by
      rw [hpdef]; exact le_max_right _ _
    have h2N_le : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp p :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog_le_p
    have hS_ge : 2 * (N : ℝ) * Real.exp (-p) ≤ (S.card : ℝ) := by
      rw [Real.exp_neg]
      have h1 : 2 * (N : ℝ) ≤ Real.exp p * (S.card : ℝ) := by
        rwa [div_le_iff₀ hScard_pos] at h2N_le
      rw [mul_inv_le_iff₀ (Real.exp_pos p)]; linarith
    have hq_le10N : (q : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast (show q ≤ 10 * N by omega)
    set α : ℝ := (E.card : ℝ) / (q : ℝ)
    have hα_ge : Real.exp (-p) / 5 ≤ α := by
      dsimp only [α]
      rw [hEcard, div_le_div_iff₀ (by norm_num) hq_pos]
      have : (q : ℝ) * Real.exp (-p) ≤ 10 * (N : ℝ) * Real.exp (-p) :=
        mul_le_mul_of_nonneg_right hq_le10N (Real.exp_pos _).le
      linarith
    have hα_exp : Real.exp (-(p + Real.log 5)) ≤ α := by
      have heq : Real.exp (-(p + Real.log 5)) = Real.exp (-p) / 5 := by
        rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 5),
          Real.exp_log (by norm_num : (0 : ℝ) < 5), div_eq_mul_inv]
      rwa [heq]
    have hEgt : (q : ℝ) * Real.exp (-c * t ^ A) < (E.card : ℝ) := by
      have hexp_lt : Real.exp (-c * t ^ A) < Real.exp (-(p + Real.log 5)) := by
        apply Real.exp_lt_exp.mpr; linarith
      have h1 : (q : ℝ) * Real.exp (-c * t ^ A) < (q : ℝ) * α :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hexp_lt hα_exp) hq_pos
      have hqα : (q : ℝ) * α = (E.card : ℝ) := by dsimp only [α]; field_simp [hq_pos.ne']
      rwa [hqα] at h1
    have hdense : 2 ≤ α ^ 4 * (q : ℝ) := by
      have h4p : 4 * p + Real.log 1250 ≤ Real.log (q : ℝ) := by rw [← hexpt]; linarith
      have hexp_le_q : Real.exp (4 * p + Real.log 1250) ≤ (q : ℝ) :=
        (Real.le_log_iff_exp_le hq_pos).mp h4p
      have h1250 : Real.exp (4 * p + Real.log 1250) = 1250 * Real.exp (4 * p) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1250), mul_comm]
      rw [h1250] at hexp_le_q
      have hα4 : (Real.exp (-p) / 5) ^ 4 ≤ α ^ 4 :=
        pow_le_pow_left₀ (by positivity) hα_ge 4
      have hexp_prod : Real.exp (-p) ^ 4 * Real.exp (4 * p) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc (2 : ℝ) = (Real.exp (-p) / 5) ^ 4 * (1250 * Real.exp (4 * p)) := by
            have : (Real.exp (-p) / 5) ^ 4 * (1250 * Real.exp (4 * p)) =
                2 * (Real.exp (-p) ^ 4 * Real.exp (4 * p)) := by ring
            rw [this, hexp_prod, mul_one]
        _ ≤ α ^ 4 * (1250 * Real.exp (4 * p)) :=
            mul_le_mul_of_nonneg_right hα4 (by positivity)
        _ ≤ α ^ 4 * (q : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_le_q (by positivity)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hu4 := hvn q E hE.2 hdense
    have hf_bd : ∀ x, |f x| ≤ 1 := by
      intro x
      have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
      have hα_le1 : α ≤ 1 := by
        dsimp only [α]; rw [div_le_one hq_pos]
        exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
      dsimp only [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    obtain ⟨ξ, hξ⟩ := u4_le_deriv2_spectrum f hf_bd
    have hmul_le : (q : ℝ) * ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) ≤
        (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      calc (q : ℝ) * ((q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16)
          = (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
        _ ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
              (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
              (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
              ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
              (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := hu4
        _ ≤ (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := hξ
    have hcorr : (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 :=
      le_of_mul_le_mul_left hmul_le hq_pos
    exact hE.2 (hQ₀ q hq_ge_Q0 E hEgt ⟨ξ, hcorr⟩)
  · obtain ⟨A, c, hA1, hc, hN_ev⟩ := hhi k (by omega)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
    let ν : ℝ := min (1 / 2) ((A - 1) / A)
    have hν0 : 0 < ν := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hν1 : ν < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let β : ℝ := 1 - ν / 2
    have hβ0 : 0 < β := by dsimp only [β]; linarith
    have hβ1 : β < 1 := by dsimp only [β]; linarith
    have hAβ : 1 < A * β := by
      have hνA : ν ≤ (A - 1) / A := min_le_right _ _
      have hApos : 0 < A := by linarith
      have hAν : A * ν ≤ A - 1 := by
        have := mul_le_mul_of_nonneg_left hνA hApos.le
        rwa [mul_div_cancel₀ _ hApos.ne'] at this
      dsimp only [β]; linarith
    obtain ⟨T₀, hT₀2, hT₀⟩ := superpolylog_beats_rpow hA1 hc hβ0 hAβ
      (show (0 : ℝ) < 1 by norm_num) (le_refl 0) (le_refl 0) (max N₀ 16)
    refine ⟨β, 1, 2, T₀, hβ0, hβ1, one_pos, ?_⟩
    intro R hR N S hN hS hScard hfree
    dsimp only
    set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with hpdef
    intro hp2 hloglog
    exfalso
    have hp_pos : 0 < p := by linarith
    have hR0 : 0 ≤ R := by linarith
    set t : ℝ := Real.log (Real.log (N : ℝ))
    have ht_ge : T₀ ≤ t := by
      have : 0 ≤ p ^ β := Real.rpow_nonneg hp_pos.le _
      linarith
    obtain ⟨hbeat1, _, hbeat3⟩ := hT₀ t ht_ge
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hexpexpt : Real.exp (Real.exp t) = (N : ℝ) := by
      dsimp only [t]; rw [Real.exp_log hlogN_pos, Real.exp_log hN_pos]
    have hN_ge_N0 : N₀ ≤ N := by
      have h1 : ((max N₀ 16 : ℕ) : ℝ) ≤ (N : ℝ) := by rwa [hexpexpt] at hbeat3
      have h2 : max N₀ 16 ≤ N := by exact_mod_cast h1
      omega
    have hp_le_trpow : p ≤ t ^ (1 / β) := by
      have h1 : p ^ β ≤ t := by linarith
      have h2 : (p ^ β) ^ (1 / β) ≤ t ^ (1 / β) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) h1 (by positivity)
      rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h2
      exact h2
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hScard
    have hlog_le_p : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := by
      rw [hpdef]; exact le_max_right _ _
    have h2N_le : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp p :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog_le_p
    have hS_ge : 2 * (N : ℝ) * Real.exp (-p) ≤ (S.card : ℝ) := by
      rw [Real.exp_neg]
      have h1 : 2 * (N : ℝ) ≤ Real.exp p * (S.card : ℝ) := by
        rwa [div_le_iff₀ hScard_pos] at h2N_le
      rw [mul_inv_le_iff₀ (Real.exp_pos p)]; linarith
    have hSgt : (N : ℝ) * Real.exp (-c * t ^ A) < (S.card : ℝ) := by
      have hexp_lt : Real.exp (-c * t ^ A) < Real.exp (-p) := by
        apply Real.exp_lt_exp.mpr; linarith
      have h1 : (N : ℝ) * Real.exp (-c * t ^ A) < (N : ℝ) * Real.exp (-p) :=
        mul_lt_mul_of_pos_left hexp_lt hN_pos
      have h2 : (N : ℝ) * Real.exp (-p) ≤ 2 * (N : ℝ) * Real.exp (-p) := by
        have := mul_pos hN_pos (Real.exp_pos (-p)); linarith
      linarith
    exact hfree (hN₀ N hN_ge_N0 S hS hSgt)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R3_H3_R1
