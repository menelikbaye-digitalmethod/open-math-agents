import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3
import Mathlib

/-!
# Gowers U^3 control + Parseval derivative-spectrum extraction for prime-cyclic 4-AP-free sets

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1` (stretched-exponential upper bound
for 4-AP-free subsets of `ZMod p`) to:
1. `H1`: Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` above `2 ≤ α ^ 3 * p`.
2. `H2`: Derivative-spectrum Fourier correlation at stretched-exponential density (`0 < ε < 1`)
   forces a nontrivial 4-AP in `ZMod p`.

Inside `main`, we prove additive character orthogonality, Parseval's identity, the `U^2` Fourier
fourth-moment identity, and the derivative-spectrum extraction `U^3(f) ≤ p * ∑_h ‖(Δ_h f)^(ξ h)‖^2`,
and verify `2 ≤ α ^ 3 * p` for all sufficiently large primes `p` at stretched-exponential density.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1

open Filter Real Finset

/-- Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p` above `2 ≤ α ^ 3 * p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A) →
    let α : ℝ := (A.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Stretched-exponential 4-AP existence in `ZMod p` from large derivative-spectrum Fourier correlation. -/
def H2 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ A : Finset (ZMod p),
      let α : ℝ := (A.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
      (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (A.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A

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
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      rw [if_neg hne, mul_zero]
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

lemma u3_le_deriv_spectrum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 := by
  have hper : ∀ h : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ₀)‖ ^ 2 := by
    intro h
    apply u2_le_fourier_max (fun x => f x * f (x + h))
    intro x
    rw [abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
  choose ξ hξ using hper
  refine ⟨ξ, ?_⟩
  have hswap :
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h)) * (f (x + h₁) * f (x + h₁ + h)) *
        (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := by
    have h1 : ∀ x : ZMod p,
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
      intro x
      calc
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
            f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
            = ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
                f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
                f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
              f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
              f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₁ _ =>
                Finset.sum_congr rfl fun h₂ _ => by ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_le_sum fun h _ => hξ h

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H1 := by
  intro hvn hinv
  obtain ⟨c, ε, hc, hε0, hε1, hP⟩ := hinv
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp hP
  have hlog_tend : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_neg : Tendsto (fun t : ℝ => t ^ (-(1 - ε))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hsmall_t : ∀ᶠ t : ℝ in atTop, 3 * c * t ^ (-(1 - ε)) ≤ 1 / 2 := by
    have h1 : Tendsto (fun t : ℝ => 3 * c * t ^ (-(1 - ε))) atTop (nhds (3 * c * 0)) :=
      hpow_neg.const_mul (3 * c)
    rw [mul_zero] at h1
    exact (h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hev_p : ∀ᶠ p : ℕ in atTop,
      P₁ ≤ p ∧ 4 ≤ p ∧ 2 * Real.log 2 ≤ Real.log (p : ℝ) ∧
        3 * c * (Real.log (p : ℝ)) ^ (-(1 - ε)) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop P₁, eventually_ge_atTop 4,
      hlog_tend.eventually_ge_atTop (2 * Real.log 2), hlog_tend.eventually hsmall_t]
      with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev_p
  let C : ℝ := max 1 (Real.exp (c * Real.log ((max P₀ 2 : ℕ) : ℝ) ^ ε))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, c, ε, hC_pos, hc, hε0, ?_⟩
  intro p hp_prime A hAfree
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  by_cases hlt : p < P₀
  · have hp_le_P0 : (p : ℝ) ≤ ((max P₀ 2 : ℕ) : ℝ) := by exact_mod_cast (show p ≤ max P₀ 2 by omega)
    have hlog_le : Real.log (p : ℝ) ≤ Real.log ((max P₀ 2 : ℕ) : ℝ) :=
      Real.log_le_log hp_pos hp_le_P0
    have hpow_le : Real.log (p : ℝ) ^ ε ≤ Real.log ((max P₀ 2 : ℕ) : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogp_pos.le hlog_le hε0.le
    have hexp_le : Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ C := by
      have h1 : Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (c * Real.log ((max P₀ 2 : ℕ) : ℝ) ^ ε) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le hc.le)
      exact h1.trans (le_max_right _ _)
    have hCexp : 1 ≤ C * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-c * Real.log (p : ℝ) ^ ε)).le
      have hprod : Real.exp (c * Real.log (p : ℝ) ^ ε) * Real.exp (-c * Real.log (p : ℝ) ^ ε) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith
    have hAcard : (A.card : ℝ) ≤ (p : ℝ) := by
      have hle : A.card ≤ p := by
        calc A.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ A
          _ = p := by simp
      exact_mod_cast hle
    calc
      (A.card : ℝ) ≤ (p : ℝ) := hAcard
      _ = (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) * (C * Real.exp (-c * Real.log (p : ℝ) ^ ε)) := mul_le_mul_of_nonneg_left hCexp hp_pos.le
      _ = C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by ring
  · have hpP0 : P₀ ≤ p := not_lt.mp hlt
    obtain ⟨hpP1, hp4, hlog2_le, hsmall⟩ := hP₀ p hpP0
    have : Fact p.Prime := ⟨hp_prime⟩
    by_contra hgt
    have hAgtC : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (A.card : ℝ) := lt_of_not_ge hgt
    have hAgt : (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (A.card : ℝ) := by
      have h1 : (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
        have hpe : 0 ≤ (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by positivity
        nlinarith
      linarith
    let α : ℝ := (A.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
    have hα_gt : Real.exp (-c * Real.log (p : ℝ) ^ ε) < α := by
      dsimp [α]
      rw [lt_div_iff₀ hp_pos]
      linarith
    have hdense : 2 ≤ α ^ 3 * (p : ℝ) := by
      have h3c : 3 * c * Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsmall hlogp_pos.le
        have hlhs : Real.log (p : ℝ) * (3 * c * Real.log (p : ℝ) ^ (-(1 - ε))) = 3 * c * Real.log (p : ℝ) ^ ε := by
          have hexp : Real.log (p : ℝ) * Real.log (p : ℝ) ^ (-(1 - ε)) = Real.log (p : ℝ) ^ ε := by
            rw [show Real.log (p : ℝ) * Real.log (p : ℝ) ^ (-(1 - ε)) =
                Real.log (p : ℝ) ^ (1 : ℝ) * Real.log (p : ℝ) ^ (-(1 - ε)) by rw [Real.rpow_one],
              ← Real.rpow_add hlogp_pos]
            congr 1; ring
          calc
            Real.log (p : ℝ) * (3 * c * Real.log (p : ℝ) ^ (-(1 - ε)))
                = 3 * c * (Real.log (p : ℝ) * Real.log (p : ℝ) ^ (-(1 - ε))) := by ring
            _ = 3 * c * Real.log (p : ℝ) ^ ε := by rw [hexp]
        linarith
      have hlog_ge : Real.log 2 + 3 * c * Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) := by linarith
      have hexp_le : 2 * Real.exp (3 * c * Real.log (p : ℝ) ^ ε) ≤ (p : ℝ) := by
        have h1 : Real.log (2 * Real.exp (3 * c * Real.log (p : ℝ) ^ ε)) ≤ Real.log (p : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          exact hlog_ge
        exact (Real.log_le_log_iff (by positivity) hp_pos).mp h1
      have hα3 : Real.exp (-(3 * c * Real.log (p : ℝ) ^ ε)) ≤ α ^ 3 := by
        have h := pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
        rw [← Real.exp_nat_mul] at h
        have heq : (3 : ℕ) * (-c * Real.log (p : ℝ) ^ ε) = -(3 * c * Real.log (p : ℝ) ^ ε) := by
          push_cast; ring
        rwa [heq] at h
      have hprod : Real.exp (-(3 * c * Real.log (p : ℝ) ^ ε)) * (2 * Real.exp (3 * c * Real.log (p : ℝ) ^ ε)) = 2 := by
        calc
          Real.exp (-(3 * c * Real.log (p : ℝ) ^ ε)) * (2 * Real.exp (3 * c * Real.log (p : ℝ) ^ ε))
              = 2 * (Real.exp (-(3 * c * Real.log (p : ℝ) ^ ε)) * Real.exp (3 * c * Real.log (p : ℝ) ^ ε)) := by ring
          _ = 2 * Real.exp (-(3 * c * Real.log (p : ℝ) ^ ε) + 3 * c * Real.log (p : ℝ) ^ ε) := by rw [← Real.exp_add]
          _ = 2 := by rw [neg_add_cancel, Real.exp_zero, mul_one]
      have hmul := mul_le_mul hα3 hexp_le (by positivity) (by positivity)
      linarith
    have hU3 := hvn p A hAfree hdense
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by
      dsimp [α]
      rw [div_le_one hp_pos]
      have hle : A.card ≤ p := by
        calc A.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ A
          _ = p := by simp
      exact_mod_cast hle
    have hf_bd : ∀ x : ZMod p, |f x| ≤ 1 := by
      intro x; dsimp [f]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    obtain ⟨ξ, hξ⟩ := u3_le_deriv_spectrum f hf_bd
    have hmul_le : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤
        (p : ℝ) * ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 := by
      calc
        (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8)
            = (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
        _ ≤ _ := hU3
        _ ≤ _ := hξ
    have hcorr : (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
        ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * eChar p (x * ξ h)‖ ^ 2 :=
      le_of_mul_le_mul_left hmul_le hp_pos
    exact hAfree (hP₁ p hpP1 A hAgt ⟨ξ, hcorr⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1
