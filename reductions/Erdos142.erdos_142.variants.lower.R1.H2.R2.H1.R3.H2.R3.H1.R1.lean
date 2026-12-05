import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3.H1.

/-!
# Gowers U^{k-1} popular iterated-derivative additive energy and Bogolyubov-Bohr reduction

This reduction splits `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3.H1`
(the local polynomial-phase inverse theorem for `U^{k-1}` on `ZMod p`, `k >= 5`) into three
clean components while proving the unconditional general Gowers `U^s -> popular (s-3)-fold
iterated-derivative additive energy` engine internally:

1. Internal unconditional engine: from `eta * p^k <= U^{k-1}(f)` for a 1-bounded `f : ZMod p -> R`,
   we slice off `k - 4` outer difference parameters into a popular set `H_out` of density `>= eta / 2`,
   and for each `h' in H_out` extract a large derivative-spectrum set `Gamma subset ZMod p x ZMod p`
   with bounded fibers `<= 4 / eta`, cardinality `>= (eta / 4) * p`, additive energy
   `>= ((eta / 2)^4 / 16) * p^3`, and hence shift projection `H = Gamma.image Prod.fst` of size
   `|H| >= (eta^2 / 16) * p`.
2. `H2` (Bogolyubov's lemma on `ZMod p`): for any nonempty `H subset ZMod p`, `2H - 2H` contains
   a Bohr set `B(Lambda, 1/4)` of rank `|Lambda| <= p^2 / |H|^2`.
3. `H3` (Dirichlet simultaneous approximation / Bohr-set AP lemma): any Bohr set `B(Lambda, 1/4)`
   contains a nontrivial arithmetic progression `{j * q : 0 <= j <= M}` whenever `(4M)^|Lambda| < p`.
4. `H1`: deducing local degree `<= k - 2` polynomial-phase correlation from the resulting popular
   `(k - 4)`-fold derivatives equipped with high-energy derivative spectra `Gamma` whose projection
   iterated difference sets `2H - 2H` contain long nontrivial progressions.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        let η : ℝ := δ ^ 2 ^ (k - 1)
        (∃ H_out : Finset (Fin (k - 4) → ZMod p),
          (η / 2) * (p : ℝ) ^ (k - 4) ≤ (H_out.card : ℝ) ∧
          ∀ h' ∈ H_out,
            let F : ZMod p → ℝ := fun x =>
              ∏ ω : Fin (k - 4) → Bool, f (x + ∑ r : Fin (k - 4), if ω r then h' r else 0)
            ∃ (Γ : Finset (ZMod p × ZMod p)) (Λ : Finset (ZMod p)),
              (∀ u ∈ Γ, (η / 4) * (p : ℝ) ^ 2 ≤
                ‖∑ x : ZMod p, ((F x * F (x + u.1) : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
              (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 4 / η) ∧
              ((η / 2) ^ 4 / 16) * (p : ℝ) ^ 3 ≤
                ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
                  (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) ∧
              (Λ.card : ℝ) ≤ 256 / η ^ 4 ∧
              ∀ M : ℕ, 1 ≤ M → ((4 * M : ℕ) : ℝ) ^ Λ.card < (p : ℝ) →
                ∃ q : ZMod p, q ≠ 0 ∧ ∀ j : ℕ, j ≤ M →
                  ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ c ∈ Γ, ∃ d ∈ Γ,
                    a.1 + b.1 - c.1 - d.1 = (j : ZMod p) * q) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)),
    H.Nonempty →
    ∃ Λ : Finset (ZMod p),
      (Λ.card : ℝ) ≤ (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ∧
      ∀ x : ZMod p,
        (∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ))) →
        ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, ∃ d ∈ H, a + b - c - d = x

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : Finset (ZMod p)) (M : ℕ),
    1 ≤ M → ((4 * M : ℕ) : ℝ) ^ Λ.card < (p : ℝ) →
    ∃ q : ZMod p, q ≠ 0 ∧
      ∀ j : ℕ, j ≤ M → ∀ γ ∈ Λ,
        0 ≤ Real.cos (2 * Real.pi * ((((j : ZMod p) * q * γ).val : ℕ) : ℝ) / (p : ℝ))

section Helpers

lemma ep_zero (p : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((0 : ZMod p).val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
  simp

lemma ep_eq_exp_ofReal_mul_I (p : ℕ) (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp ((((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

lemma norm_ep (p : ℕ) (a : ZMod p) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))‖ = 1 := by
  rw [ep_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ep_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let q : ℕ := (a.val + b.val) / p
  have hdiv : p * q + (a + b).val = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.div_add_mod (a.val + b.val) p
  have hdivC : (p : ℂ) * (q : ℂ) + (((a + b).val : ℕ) : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have harg :
      2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
        (q : ℕ) * (2 * Real.pi * Complex.I) := by
    have h1 :
        2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
        2 * Real.pi * Complex.I * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (p : ℂ) := by ring
    rw [h1, ← hdivC]
    field_simp
    ring
  have hq1 : Complex.exp ((q : ℕ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [← Complex.exp_add, harg, Complex.exp_add, hq1, mul_one]

lemma ep_conj {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) := by
  have h1 :
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((-a).val : ℕ) : ℂ) / (p : ℂ)) = 1 := by
    rw [← ep_add, add_neg_cancel, ep_zero]
  have h2 :
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep]
    simp
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h2.trans h1.symm)

lemma ep_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) ≠ 1 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hdiv : ((a.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * Real.pi * Complex.I * (((a.val : ℕ) : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
  have hmul : ((a.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hdiv
  have hZ : (a.val : ℤ) = n * (p : ℤ) := by exact_mod_cast hmul
  have hdvd : p ∣ a.val := by
    have hdvdZ : (p : ℤ) ∣ (a.val : ℤ) := ⟨n, by linarith⟩
    exact Int.ofNat_dvd.mp hdvdZ
  have hlt : a.val < p := ZMod.val_lt a
  have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact ha ((ZMod.val_eq_zero a).mp h0)

lemma sum_ep_mul {p : ℕ} [Fact p.Prime] (ξ : ZMod p) :
    ∑ x : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ)) =
      if ξ = 0 then (p : ℂ) else 0 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let ep : ZMod p → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
  change ∑ x : ZMod p, ep (x * ξ) = if ξ = 0 then (p : ℂ) else 0
  by_cases hξ : ξ = 0
  · subst hξ
    simp [ep, ZMod.card]
  · rw [if_neg hξ]
    have hshift : ep ξ * ∑ x : ZMod p, ep (x * ξ) = ∑ x : ZMod p, ep (x * ξ) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod p, ep ξ * ep (x * ξ)
          = ∑ x : ZMod p, ep ((x + 1) * ξ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [ep]
            rw [← ep_add]
            have harg : ξ + x * ξ = (x + 1) * ξ := by ring
            rw [harg]
        _ = ∑ x : ZMod p, ep (x * ξ) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun _ => rfl
    have hzero : (ep ξ - 1) * ∑ x : ZMod p, ep (x * ξ) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (ep_ne_one hξ))

lemma norm_fhat_sq_le {p : ℕ} [Fact p.Prime] {g : ZMod p → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (ξ : ZMod p) :
    ‖∑ x : ZMod p, (g x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ≤
      (p : ℝ) ^ 2 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hnorm :
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ≤ (p : ℝ) := by
    calc ‖∑ x : ZMod p, (g x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖
        ≤ ∑ x : ZMod p, ‖(g x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ep, mul_one]
          exact hg x
      _ = (p : ℝ) := by simp [ZMod.card]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma norm_fhat_sq_as_sum_sub {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((-(d * ξ)).val : ℕ) : ℂ) / (p : ℂ)) := by
  let ep : ZMod p → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
  let fh : ℂ := ∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)
  change ((‖fh‖ ^ 2 : ℝ) : ℂ) = ∑ x : ZMod p, ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * ep (-(d * ξ))
  have h1 : ((‖fh‖ ^ 2 : ℝ) : ℂ) = fh * starRingEnd ℂ fh := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  dsimp only [fh]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  calc ∑ y : ZMod p, (g x : ℂ) * ep (x * ξ) * starRingEnd ℂ ((g y : ℂ) * ep (y * ξ))
      = ∑ d : ZMod p, (g x : ℂ) * ep (x * ξ) * starRingEnd ℂ ((g (x + d) : ℂ) * ep ((x + d) * ξ)) :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
    _ = ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * ep (-(d * ξ)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hconj : starRingEnd ℂ (ep ((x + d) * ξ)) = ep (-((x + d) * ξ)) := ep_conj _
        rw [hconj]
        have heq : ep (x * ξ) * ep (-((x + d) * ξ)) = ep (-(d * ξ)) := by
          dsimp only [ep]
          rw [← ep_add]
          have harg : x * ξ + -((x + d) * ξ) = -(d * ξ) := by ring
          rw [harg]
        calc (g x : ℂ) * ep (x * ξ) * ((g (x + d) : ℂ) * ep (-((x + d) * ξ)))
            = ((g x : ℂ) * (g (x + d) : ℂ)) * (ep (x * ξ) * ep (-((x + d) * ξ))) := by ring
          _ = ((g x * g (x + d) : ℝ) : ℂ) * ep (-(d * ξ)) := by rw [heq]; push_cast; rfl

lemma norm_fhat_sq_as_sum_add {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((d * ξ).val : ℕ) : ℂ) / (p : ℂ)) := by
  let ep : ZMod p → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
  let fh : ℂ := ∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)
  change ((‖fh‖ ^ 2 : ℝ) : ℂ) = ∑ x : ZMod p, ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * ep (d * ξ)
  have h1 : ((‖fh‖ ^ 2 : ℝ) : ℂ) = fh * starRingEnd ℂ fh := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  dsimp only [fh]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  calc ∑ y : ZMod p, (g y : ℂ) * ep (y * ξ) * starRingEnd ℂ ((g x : ℂ) * ep (x * ξ))
      = ∑ d : ZMod p, (g (x + d) : ℂ) * ep ((x + d) * ξ) * starRingEnd ℂ ((g x : ℂ) * ep (x * ξ)) :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
    _ = ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * ep (d * ξ) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hconj : starRingEnd ℂ (ep (x * ξ)) = ep (-(x * ξ)) := ep_conj _
        rw [hconj]
        have heq : ep ((x + d) * ξ) * ep (-(x * ξ)) = ep (d * ξ) := by
          dsimp only [ep]
          rw [← ep_add]
          have harg : (x + d) * ξ + -(x * ξ) = d * ξ := by ring
          rw [harg]
        calc (g (x + d) : ℂ) * ep ((x + d) * ξ) * ((g x : ℂ) * ep (-(x * ξ)))
            = ((g x : ℂ) * (g (x + d) : ℂ)) * (ep ((x + d) * ξ) * ep (-(x * ξ))) := by ring
          _ = ((g x * g (x + d) : ℝ) : ℂ) * ep (d * ξ) := by rw [heq]; push_cast; rfl

lemma sum_norm_fhat_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 := by
  let ep : ZMod p → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    calc ∑ ξ : ZMod p, ((‖∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * ep (d * ξ) := by
          refine Finset.sum_congr rfl fun ξ _ => norm_fhat_sq_as_sum_add g ξ
      _ = ∑ x : ZMod p, ∑ ξ : ZMod p, ∑ d : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * ep (d * ξ) := Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ ξ : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * ep (d * ξ) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * (if d = 0 then (p : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          have : ∑ ξ : ZMod p, ep (d * ξ) = ∑ ξ : ZMod p, ep (ξ * d) :=
            Finset.sum_congr rfl fun ξ _ => by rw [mul_comm]
          rw [this]
          exact sum_ep_mul d
      _ = ∑ x : ZMod p, ((g x * g x : ℝ) : ℂ) * (p : ℂ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp
      _ = (p : ℂ) * ∑ x : ZMod p, (((g x) ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          push_cast; ring
  exact Complex.ofReal_injective hC

lemma sum_norm_fhat_sq_le {p : ℕ} [Fact p.Prime] {g : ZMod p → ℝ}
    (hg : ∀ x, |g x| ≤ 1) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ≤
      (p : ℝ) ^ 2 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [sum_norm_fhat_sq]
  have hsum : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (g x) ^ 2
        ≤ ∑ _x : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [← sq_abs]
          nlinarith only [hg x, abs_nonneg (g x)]
      _ = (p : ℝ) := by simp [ZMod.card]
  calc (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2
      ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (p : ℝ) ^ 2 := by ring

lemma sum_norm_fhat_pow_four {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p,
      ‖∑ x : ZMod p, (g x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  let ep : ZMod p → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
  let fh : ZMod p → ℂ := fun ξ => ∑ x : ZMod p, (g x : ℂ) * ep (x * ξ)
  have hC : ((∑ ξ : ZMod p, ‖fh ξ‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    have h4 : ∀ ξ : ZMod p, ((‖fh ξ‖ ^ 4 : ℝ) : ℂ) =
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
          ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂)) := by
      intro ξ
      have hsq : ((‖fh ξ‖ ^ 4 : ℝ) : ℂ) =
          ((‖fh ξ‖ ^ 2 : ℝ) : ℂ) * ((‖fh ξ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      have hprod_eq : ((‖fh ξ‖ ^ 4 : ℝ) : ℂ) =
          (∑ x : ZMod p, ∑ h₁ : ZMod p, ((g x * g (x + h₁) : ℝ) : ℂ) * ep (h₁ * ξ)) *
          (∑ y : ZMod p, ∑ h₂ : ZMod p, ((g y * g (y + h₂) : ℝ) : ℂ) * ep (-(h₂ * ξ))) := by
        rw [hsq]
        exact congr_arg₂ (· * ·) (norm_fhat_sq_as_sum_add g ξ) (norm_fhat_sq_as_sum_sub g ξ)
      rw [hprod_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      have heq : ep (h₁ * ξ) * ep (-(h₂ * ξ)) = ep (ξ * (h₁ - h₂)) := by
        dsimp only [ep]
        rw [← ep_add]
        have harg : h₁ * ξ + -(h₂ * ξ) = ξ * (h₁ - h₂) := by ring
        rw [harg]
      calc ((g x * g (x + h₁) : ℝ) : ℂ) * ep (h₁ * ξ) *
            (((g y * g (y + h₂) : ℝ) : ℂ) * ep (-(h₂ * ξ)))
          = (((g x * g (x + h₁) : ℝ) : ℂ) * ((g y * g (y + h₂) : ℝ) : ℂ)) *
              (ep (h₁ * ξ) * ep (-(h₂ * ξ))) := by ring
        _ = ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂)) := by
            rw [heq]; push_cast; ring
    have hswap :
        ∑ ξ : ZMod p, ((‖fh ξ‖ ^ 4 : ℝ) : ℂ) =
          ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
            ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) *
              ∑ ξ : ZMod p, ep (ξ * (h₁ - h₂)) := by
      simp_rw [h4]
      calc ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂))
          = ∑ x : ZMod p, ∑ ξ : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂)) :=
            Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ ξ : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p, ∑ ξ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * ep (ξ * (h₁ - h₂)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) *
                ∑ ξ : ZMod p, ep (ξ * (h₁ - h₂)) := by
            simp_rw [← Finset.mul_sum]
    rw [Complex.ofReal_sum, hswap]
    have hsum_ep : ∀ d : ZMod p, ∑ ξ : ZMod p, ep (ξ * d) = if d = 0 then (p : ℂ) else 0 :=
      fun d => sum_ep_mul d
    simp_rw [hsum_ep]
    have hinner : ∀ x h₁ y : ZMod p,
        ∑ h₂ : ZMod p, ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) *
          (if h₁ - h₂ = 0 then (p : ℂ) else 0) =
        (p : ℂ) * ((g x * g (x + h₁) * g y * g (y + h₁) : ℝ) : ℂ) := by
      intro x h₁ y
      rw [Finset.sum_eq_single h₁]
      · simp [mul_comm]
      · intro h₂ _ hne
        have : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hne.symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ h₁)).elim
    simp_rw [hinner, ← Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
    calc ∑ y : ZMod p, ((g x : ℂ) * (g (x + h₁) : ℂ) * (g y : ℂ) * (g (y + h₁) : ℂ))
        = ∑ h₂ : ZMod p, ((g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₂ + h₁) : ℂ)) :=
          (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
      _ = ∑ h₂ : ZMod p, ((g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₁ + h₂) : ℂ)) := by
          refine Finset.sum_congr rfl fun h₂ _ => ?_
          rw [add_right_comm x h₂ h₁]
  exact Complex.ofReal_injective hC

lemma sum_u3_fourth_moment {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    ∑ u : ZMod p × ZMod p,
      (‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hpow : ∀ u : ZMod p × ZMod p,
      (‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ^ 2 =
        ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 4 :=
    fun _ => by ring
  simp_rw [hpow]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_norm_fhat_pow_four, ← Finset.mul_sum]
  congr 1
  calc ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃))
      = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) :=
        Finset.sum_comm
    _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma gowers_cs1 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ u ∈ Γ,
      ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ,
        ‖∑ x : ZMod p, ((f x * f (x + (u₂ - u₁).1) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * (u₂ - u₁).2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let ep : ZMod p → ℂ := fun a =>
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))
  let W : ZMod p × ZMod p → ℝ := fun u =>
    ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) * ep (x * u.2)‖ ^ 2
  let B : ZMod p → ZMod p → ℂ := fun x d =>
    ∑ u ∈ Γ, ((f (x + u.1) * f (x + u.1 + d) : ℝ) : ℂ) * ep (-(d * u.2))
  set S : ℝ := ∑ u ∈ Γ, W u
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSC : (S : ℂ) = ∑ x : ZMod p, ∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d := by
    calc (S : ℂ)
        = ∑ u ∈ Γ, ((W u : ℝ) : ℂ) := by simp [S]
      _ = ∑ u ∈ Γ, ∑ x : ZMod p, ∑ d : ZMod p,
            ((f x * f (x + u.1) * (f (x + d) * f (x + d + u.1)) : ℝ) : ℂ) * ep (-(d * u.2)) := by
          refine Finset.sum_congr rfl fun u _ => norm_fhat_sq_as_sum_sub _ u.2
      _ = ∑ x : ZMod p, ∑ u ∈ Γ, ∑ d : ZMod p,
            ((f x * f (x + u.1) * (f (x + d) * f (x + d + u.1)) : ℝ) : ℂ) * ep (-(d * u.2)) :=
          Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ u ∈ Γ,
            ((f x * f (x + u.1) * (f (x + d) * f (x + d + u.1)) : ℝ) : ℂ) * ep (-(d * u.2)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
          dsimp only [B]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [add_right_comm x d u.1]
          push_cast; ring
  have hS_le : S ≤ ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ := by
    have hnormS : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nonneg]
    rw [hnormS, hSC]
    calc ‖∑ x : ZMod p, ∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d‖
        ≤ ∑ x : ZMod p, ‖∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d‖ := norm_sum_le _ _
      _ ≤ ∑ x : ZMod p, ∑ d : ZMod p, ‖((f x * f (x + d) : ℝ) : ℂ) * B x d‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |f x| * |f (x + d)| ≤ 1 := by
            nlinarith only [hf x, hf (x + d), abs_nonneg (f x), abs_nonneg (f (x + d))]
          nlinarith only [h1, norm_nonneg (B x d)]
  have hcs : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun _ => (1 : ℝ)) (fun q => ‖B q.1 q.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hprod
    have hsq := pow_le_pow_left₀ hS_nonneg hS_le 2
    calc S ^ 2 ≤ (∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖) ^ 2 := hsq
      _ ≤ ((p * p : ℕ) : ℝ) * ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 := hprod
      _ = (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 := by push_cast; ring
  have hB_eq : ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 = ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) := by
    have hC : ((∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 : ℝ) : ℂ) =
        ((∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) : ℝ) : ℂ) := by
      have hexp : ∀ x d : ZMod p, ((‖B x d‖ ^ 2 : ℝ) : ℂ) =
          ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ,
            ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
              ep (d * (u₂.2 - u₁.2)) := by
        intro x d
        have hmul : ((‖B x d‖ ^ 2 : ℝ) : ℂ) = B x d * starRingEnd ℂ (B x d) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hmul]
        dsimp only [B]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hconj : starRingEnd ℂ (ep (-(d * u₂.2))) = ep (-(-(d * u₂.2))) := ep_conj _
        rw [hconj]
        have heq : ep (-(d * u₁.2)) * ep (-(-(d * u₂.2))) = ep (d * (u₂.2 - u₁.2)) := by
          dsimp only [ep]
          rw [← ep_add]
          have harg : -(d * u₁.2) + -(-(d * u₂.2)) = d * (u₂.2 - u₁.2) := by ring
          rw [harg]
        calc ((f (x + u₁.1) * f (x + u₁.1 + d) : ℝ) : ℂ) * ep (-(d * u₁.2)) *
              (((f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) * ep (-(-(d * u₂.2))))
            = (((f (x + u₁.1) * f (x + u₁.1 + d) : ℝ) : ℂ) *
                ((f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ)) *
                (ep (-(d * u₁.2)) * ep (-(-(d * u₂.2)))) := by ring
          _ = ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                ep (d * (u₂.2 - u₁.2)) := by rw [heq]; push_cast; ring
      simp_rw [Complex.ofReal_sum, hexp]
      calc ∑ x : ZMod p, ∑ d : ZMod p, ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                ep (d * (u₂.2 - u₁.2))
          = ∑ x : ZMod p, ∑ u₁ ∈ Γ, ∑ d : ZMod p, ∑ u₂ ∈ Γ,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                ep (d * (u₂.2 - u₁.2)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ x : ZMod p, ∑ d : ZMod p, ∑ u₂ ∈ Γ,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                ep (d * (u₂.2 - u₁.2)) := Finset.sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ x : ZMod p, ∑ u₂ ∈ Γ, ∑ d : ZMod p,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                ep (d * (u₂.2 - u₁.2)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, ∑ x : ZMod p, ∑ d : ZMod p,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                ep (d * (u₂.2 - u₁.2)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, ((W (u₂ - u₁) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
            rw [norm_fhat_sq_as_sum_add]
            calc ∑ x : ZMod p, ∑ d : ZMod p,
                    ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                      ep (d * (u₂.2 - u₁.2))
                = ∑ y : ZMod p, ∑ d : ZMod p,
                    ((f (y - u₁.1 + u₁.1) * f (y - u₁.1 + u₁.1 + d) *
                      f (y - u₁.1 + u₂.1) * f (y - u₁.1 + u₂.1 + d) : ℝ) : ℂ) *
                      ep (d * (u₂.2 - u₁.2)) :=
                  (Fintype.sum_equiv (Equiv.subRight u₁.1) _ _ fun _ => rfl).symm
              _ = ∑ y : ZMod p, ∑ d : ZMod p,
                    ((f y * f (y + (u₂ - u₁).1) * (f (y + d) * f (y + d + (u₂ - u₁).1)) : ℝ) : ℂ) *
                      ep (d * (u₂ - u₁).2) := by
                  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
                  have k1 : y - u₁.1 + u₁.1 = y := by ring
                  have k2 : y - u₁.1 + u₂.1 = y + (u₂ - u₁).1 := by simp [Prod.fst_sub]; ring
                  rw [k1, k2, add_right_comm y (u₂ - u₁).1 d]
                  have k4 : (u₂ - u₁).2 = u₂.2 - u₁.2 := rfl
                  rw [k4]
                  congr 1; push_cast; ring
    exact_mod_cast hC
  rw [hB_eq] at hcs
  exact hcs

lemma sum_sq_rep_eq_energy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset G) :
    ∑ v : G, (((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card : ℕ) ^ 2 =
      (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  let Esub : Finset ((G × G) × (G × G)) :=
    ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.2 - q.1.1 = q.2.2 - q.2.1)
  have hfib : Esub.card = ∑ v : G, (Esub.filter (fun q => q.1.2 - q.1.1 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun q => q.1.2 - q.1.1) (s := Esub)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hfib_eq : ∀ v : G,
      (Esub.filter (fun q => q.1.2 - q.1.1 = v)).card =
        (((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card) ^ 2 := by
    intro v
    have hset : Esub.filter (fun q => q.1.2 - q.1.1 = v) =
        ((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)) ×ˢ
          ((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)) := by
      ext ⟨a, b⟩
      simp only [Esub, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hav⟩
        exact ⟨⟨ha, hav⟩, ⟨hb, hab.symm.trans hav⟩⟩
      · rintro ⟨⟨ha, hav⟩, ⟨hb, hbv⟩⟩
        exact ⟨⟨⟨ha, hb⟩, hav.trans hbv.symm⟩, hav⟩
    rw [hset, Finset.card_product, sq]
  have hsum_eq : ∑ v : G, (((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card : ℕ) ^ 2 = Esub.card := by
    rw [hfib]
    exact Finset.sum_congr rfl fun v _ => (hfib_eq v).symm
  rw [hsum_eq]
  refine Finset.card_bij (fun q _ => ((q.1.2, q.2.1), (q.1.1, q.2.2))) ?_ ?_ ?_
  · intro q hq
    simp only [Esub, Finset.mem_filter, Finset.mem_product] at hq ⊢
    rcases hq with ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hsub⟩
    refine ⟨⟨⟨h12, h21⟩, ⟨h11, h22⟩⟩, ?_⟩
    have := congrArg (fun z => z + q.1.1 + q.2.1) hsub
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro r hr
    rcases r with ⟨⟨b, c⟩, ⟨a, d⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hr
    rcases hr with ⟨⟨⟨hb, hc⟩, ⟨ha, hd⟩⟩, hadd⟩
    refine ⟨((a, b), (c, d)), ?_, rfl⟩
    simp only [Esub, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
    have := congrArg (fun z => z - a - c) hadd
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this

lemma fiber_bound_of_popular {p : ℕ} [Fact p.Prime]
    (W : ZMod p × ZMod p → ℝ)
    (hW_nonneg : ∀ u, 0 ≤ W u)
    (hW_slice : ∀ h : ZMod p, ∑ ξ : ZMod p, W (h, ξ) ≤ (p : ℝ) ^ 2)
    (Γ : Finset (ZMod p × ZMod p)) {η : ℝ} (hη : 0 < η)
    (hspec : ∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤ W u) (h : ZMod p) :
    ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η := by
  have hp : Fact p.Prime := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let Fh : Finset (ZMod p × ZMod p) := Γ.filter (fun u => u.1 = h)
  have hFh_sub : Fh ⊆ (Finset.univ : Finset (ZMod p)).image (fun ξ => (h, ξ)) := by
    intro u hu
    have hu1 : u.1 = h := (Finset.mem_filter.mp hu).2
    exact Finset.mem_image.mpr ⟨u.2, Finset.mem_univ _, by ext <;> simp [hu1]⟩
  have hsum_img : ∑ u ∈ (Finset.univ : Finset (ZMod p)).image (fun ξ => (h, ξ)), W u =
      ∑ ξ : ZMod p, W (h, ξ) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact (Prod.mk.inj hab).2
  have hlow : (Fh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 := by
    calc (Fh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2)
        = ∑ _u ∈ Fh, ((η / 2) * (p : ℝ) ^ 2) := by simp
      _ ≤ ∑ u ∈ Fh, W u := Finset.sum_le_sum fun u hu => hspec u (Finset.mem_filter.mp hu).1
      _ ≤ ∑ u ∈ (Finset.univ : Finset (ZMod p)).image (fun ξ => (h, ξ)), W u :=
          Finset.sum_le_sum_of_subset_of_nonneg hFh_sub fun _ _ _ => hW_nonneg _
      _ = ∑ ξ : ZMod p, W (h, ξ) := hsum_img
      _ ≤ (p : ℝ) ^ 2 := hW_slice h
  rw [le_div_iff₀ hη]
  have hmul := mul_le_mul_of_nonneg_right hlow (show (0 : ℝ) ≤ 2 / (p : ℝ) ^ 2 by positivity)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hlhs : (Fh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) * (2 / (p : ℝ) ^ 2) = (Fh.card : ℝ) * η := by
    field_simp
  have hrhs : (p : ℝ) ^ 2 * (2 / (p : ℝ) ^ 2) = 2 := by field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul

lemma popular_set_mass_bounds {p : ℕ} [Fact p.Prime]
    (W : ZMod p × ZMod p → ℝ)
    (hW_nonneg : ∀ u, 0 ≤ W u)
    (hW_le : ∀ u, W u ≤ (p : ℝ) ^ 2)
    (hW_sum : ∑ u : ZMod p × ZMod p, W u ≤ (p : ℝ) ^ 3)
    {η : ℝ} (hη : 0 < η)
    (hW2_ge : η * (p : ℝ) ^ 5 ≤ ∑ u : ZMod p × ZMod p, (W u) ^ 2)
    (Γ : Finset (ZMod p × ZMod p))
    (hΓ_compl : ∀ u ∈ Γᶜ, W u ≤ (η / 2) * (p : ℝ) ^ 2) :
    (η / 2) * (p : ℝ) ^ 3 ≤ ∑ u ∈ Γ, W u ∧ (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) := by
  have hp : Fact p.Prime := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have htail : ∑ u ∈ Γᶜ, (W u) ^ 2 ≤ (η / 2) * (p : ℝ) ^ 5 := by
    calc ∑ u ∈ Γᶜ, (W u) ^ 2
        ≤ ∑ u ∈ Γᶜ, ((η / 2) * (p : ℝ) ^ 2) * W u :=
          Finset.sum_le_sum fun u hu => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hΓ_compl u hu) (hW_nonneg u)
      _ = ((η / 2) * (p : ℝ) ^ 2) * ∑ u ∈ Γᶜ, W u := (Finset.mul_sum _ _ _).symm
      _ ≤ ((η / 2) * (p : ℝ) ^ 2) * ∑ u : ZMod p × ZMod p, W u := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hW_nonneg _
      _ ≤ ((η / 2) * (p : ℝ) ^ 2) * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hW_sum (by positivity)
      _ = (η / 2) * (p : ℝ) ^ 5 := by ring
  have hΓ_W2 : (η / 2) * (p : ℝ) ^ 5 ≤ ∑ u ∈ Γ, (W u) ^ 2 := by
    have hsplit : ∑ u ∈ Γ, (W u) ^ 2 + ∑ u ∈ Γᶜ, (W u) ^ 2 = ∑ u : ZMod p × ZMod p, (W u) ^ 2 :=
      Finset.sum_add_sum_compl Γ (fun u => (W u) ^ 2)
    linarith
  set S : ℝ := ∑ u ∈ Γ, W u
  have hS_lo : (η / 2) * (p : ℝ) ^ 3 ≤ S := by
    have h1 : ∑ u ∈ Γ, (W u) ^ 2 ≤ (p : ℝ) ^ 2 * S := by
      calc ∑ u ∈ Γ, (W u) ^ 2
          ≤ ∑ u ∈ Γ, (p : ℝ) ^ 2 * W u :=
            Finset.sum_le_sum fun u _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hW_le u) (hW_nonneg u)
        _ = (p : ℝ) ^ 2 * S := (Finset.mul_sum _ _ _).symm
    have h2 : (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 2 * S := by
      calc (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ) ^ 3) = (η / 2) * (p : ℝ) ^ 5 := by ring
        _ ≤ ∑ u ∈ Γ, (W u) ^ 2 := hΓ_W2
        _ ≤ (p : ℝ) ^ 2 * S := h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcard_lo : (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : S ≤ (p : ℝ) ^ 2 * (Γ.card : ℝ) := by
      calc S ≤ ∑ _u ∈ Γ, (p : ℝ) ^ 2 := Finset.sum_le_sum fun u _ => hW_le u
        _ = (p : ℝ) ^ 2 * (Γ.card : ℝ) := by simp [mul_comm]
    have h2 : (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ)) ≤ (p : ℝ) ^ 2 * (Γ.card : ℝ) := by
      calc (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ)) = (η / 2) * (p : ℝ) ^ 3 := by ring
        _ ≤ S := hS_lo
        _ ≤ (p : ℝ) ^ 2 * (Γ.card : ℝ) := h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  exact ⟨hS_lo, hcard_lo⟩

lemma energy_of_popular_set {p : ℕ} [Fact p.Prime]
    (W : ZMod p × ZMod p → ℝ)
    (Γ : Finset (ZMod p × ZMod p)) {η : ℝ} (hη : 0 < η)
    (hS_lo : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ u ∈ Γ, W u)
    (hcs1_in : (∑ u ∈ Γ, W u) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁))
    (hW2_le : ∑ u : ZMod p × ZMod p, (W u) ^ 2 ≤ (p : ℝ) ^ 5) :
    (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have hp : Fact p.Prime := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set S : ℝ := ∑ u ∈ Γ, W u
  let r : ZMod p × ZMod p → ℕ := fun v => ((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card
  have hgroup : ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) = ∑ v : ZMod p × ZMod p, (r v : ℝ) * W v := by
    rw [← Finset.sum_product']
    have hfib_sum := Finset.sum_fiberwise_of_maps_to
      (s := Γ ×ˢ Γ) (t := (Finset.univ : Finset (ZMod p × ZMod p)))
      (g := fun q => q.2 - q.1) (f := fun q => W (q.2 - q.1))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcongr : ∑ q ∈ (Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v), W (q.2 - q.1) =
        ∑ _q ∈ (Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v), W v :=
      Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr]
    simp [r]
  have hcs1 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ v : ZMod p × ZMod p, (r v : ℝ) * W v := by
    rw [← hgroup]
    exact hcs1_in
  have hcs2 : S ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    have hsq := pow_le_pow_left₀ (sq_nonneg S) hcs1 2
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun v => (r v : ℝ)) W
    have hE_eq : ∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2 =
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
      exact_mod_cast sum_sq_rep_eq_energy Γ
    have hr2_nonneg : 0 ≤ ∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * ∑ v : ZMod p × ZMod p, (r v : ℝ) * W v) ^ 2 := hsq
      _ = (p : ℝ) ^ 4 * (∑ v : ZMod p × ZMod p, (r v : ℝ) * W v) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * ((∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2) *
            (∑ v : ZMod p × ZMod p, (W v) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (p : ℝ) ^ 4 * ((∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2) * (p : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2_le hr2_nonneg) (by positivity)
      _ = (p : ℝ) ^ 9 * (∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2) := by ring
      _ = (p : ℝ) ^ 9 *
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
          rw [hE_eq]
  have hlow : ((η / 2) * (p : ℝ) ^ 3) ^ 4 ≤ S ^ 4 :=
    pow_le_pow_left₀ (by positivity) hS_lo 4
  have h9 : (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) ≤
      (p : ℝ) ^ 9 *
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    calc (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3)
        = ((η / 2) * (p : ℝ) ^ 3) ^ 4 := by ring
      _ ≤ S ^ 4 := hlow
      _ ≤ _ := hcs2
  exact le_of_mul_le_mul_left h9 (by positivity)

lemma gowers_u3_additive_energy :
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ),
      (∀ x, |f x| ≤ 1) → 0 < η →
      η * (p : ℝ) ^ 4 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
      ∃ Γ : Finset (ZMod p × ZMod p),
        (∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η) ∧
        (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
        (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
          ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
            (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  intro p hp f η hf hη hU3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let W : ZMod p × ZMod p → ℝ := fun u =>
    ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
  have hΔ_bdd : ∀ h x : ZMod p, |f x * f (x + h)| ≤ 1 := fun h x => by
    rw [abs_mul]; nlinarith only [hf x, hf (x + h), abs_nonneg (f x), abs_nonneg (f (x + h))]
  have hW_nonneg : ∀ u, 0 ≤ W u := fun _ => sq_nonneg _
  have hW_le : ∀ u, W u ≤ (p : ℝ) ^ 2 := fun u => by
    dsimp only [W]
    exact norm_fhat_sq_le (hΔ_bdd u.1) u.2
  have hW_slice : ∀ h : ZMod p, ∑ ξ : ZMod p, W (h, ξ) ≤ (p : ℝ) ^ 2 := fun h => by
    dsimp only [W]
    exact sum_norm_fhat_sq_le (hΔ_bdd h)
  have hW_sum : ∑ u : ZMod p × ZMod p, W u ≤ (p : ℝ) ^ 3 := by
    rw [Fintype.sum_prod_type]
    calc ∑ h : ZMod p, ∑ ξ : ZMod p, W (h, ξ)
        ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 := Finset.sum_le_sum fun h _ => hW_slice h
      _ = (p : ℝ) ^ 3 := by simp [ZMod.card]; ring
  have hW2_sum_le : ∑ u : ZMod p × ZMod p, (W u) ^ 2 ≤ (p : ℝ) ^ 5 := by
    calc ∑ u : ZMod p × ZMod p, (W u) ^ 2
        ≤ ∑ u : ZMod p × ZMod p, (p : ℝ) ^ 2 * W u :=
          Finset.sum_le_sum fun u _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hW_le u) (hW_nonneg u)
      _ = (p : ℝ) ^ 2 * ∑ u : ZMod p × ZMod p, W u := (Finset.mul_sum _ _ _).symm
      _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hW_sum (sq_nonneg _)
      _ = (p : ℝ) ^ 5 := by ring
  have hW2_sum_ge : η * (p : ℝ) ^ 5 ≤ ∑ u : ZMod p × ZMod p, (W u) ^ 2 := by
    dsimp only [W]
    rw [sum_u3_fourth_moment f]
    calc η * (p : ℝ) ^ 5 = (p : ℝ) * (η * (p : ℝ) ^ 4) := by ring
      _ ≤ (p : ℝ) * _ := mul_le_mul_of_nonneg_left hU3 hp_pos.le
  let Γ : Finset (ZMod p × ZMod p) :=
    @Finset.filter _ (fun u => (η / 2) * (p : ℝ) ^ 2 ≤ W u) (Classical.decPred _) Finset.univ
  have hspec : ∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤ W u := fun u hu => (Finset.mem_filter.mp hu).2
  have hcompl : ∀ u ∈ Γᶜ, W u ≤ (η / 2) * (p : ℝ) ^ 2 := by
    intro u hu
    apply le_of_not_ge
    intro hle
    exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  have hfib : ∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η :=
    fiber_bound_of_popular W hW_nonneg hW_slice Γ hη hspec
  obtain ⟨hS_lo, hcard_lo⟩ :=
    popular_set_mass_bounds W hW_nonneg hW_le hW_sum hη hW2_sum_ge Γ hcompl
  have hcs1_W : (∑ u ∈ Γ, W u) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) := by
    dsimp only [W]
    exact gowers_cs1 f hf Γ
  have hE_lo := energy_of_popular_set W Γ hη hS_lo hcs1_W hW2_sum_le
  exact ⟨Γ, hspec, hfib, hcard_lo, hE_lo⟩

lemma prod_fin3_bool_cube {p : ℕ} (G : ZMod p → ℝ) (x : ZMod p) (h : Fin 3 → ZMod p) :
    (∏ ω : Fin 3 → Bool, G (x + ∑ j : Fin 3, if ω j then h j else 0)) =
      G x * G (x + h 0) * G (x + h 1) * G (x + h 0 + h 1) *
      G (x + h 2) * G (x + h 0 + h 2) * G (x + h 1 + h 2) * G (x + h 0 + h 1 + h 2) := by
  let fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun g => (g 0, g 1, g 2)
      invFun := fun t i => if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2
      left_inv := fun g => by
        funext i
        fin_cases i <;> simp
      right_inv := fun ⟨a, b, c⟩ => by simp }
  have h1 :
      (∏ ω : Fin 3 → Bool, G (x + ∑ j : Fin 3, if ω j then h j else 0)) =
      ∏ b : Bool × Bool × Bool,
        G (x + (if b.1 then h 0 else 0) + (if b.2.1 then h 1 else 0) + (if b.2.2 then h 2 else 0)) := by
    refine Fintype.prod_equiv fin3BoolEquiv _ _ fun ω => ?_
    rw [Fin.sum_univ_three]
    congr 1
    dsimp [fin3BoolEquiv]
    abel
  rw [h1]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, Bool.false_eq_true, ite_true, ite_false,
    add_zero]
  ring

lemma gowers_us_split {s : ℕ} (hs : 3 ≤ s) {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (∑ x : ZMod p, ∑ h : Fin s → ZMod p,
      ∏ ω : Fin s → Bool, f (x + ∑ r : Fin s, if ω r then h r else 0)) =
    ∑ h' : Fin (s - 3) → ZMod p,
      let F : ZMod p → ℝ := fun x =>
        ∏ ω : Fin (s - 3) → Bool, f (x + ∑ r : Fin (s - 3), if ω r then h' r else 0)
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
        F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃) := by
  let eIdx : Fin (s - 3) ⊕ Fin 3 ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hs))
  let splitBool : (Fin s → Bool) ≃ (Fin (s - 3) → Bool) × (Fin 3 → Bool) :=
    { toFun := fun g => (fun a => g (eIdx (Sum.inl a)), fun b => g (eIdx (Sum.inr b)))
      invFun := fun fg c => match eIdx.symm c with
        | Sum.inl a => fg.1 a
        | Sum.inr b => fg.2 b
      left_inv := fun g => by
        funext c
        dsimp only
        split
        · rename_i a ha
          rw [← ha, eIdx.apply_symm_apply]
        · rename_i b hb
          rw [← hb, eIdx.apply_symm_apply]
      right_inv := fun ⟨f1, f2⟩ => by
        refine Prod.ext ?_ ?_
        · funext a; simp
        · funext b; simp }
  let splitZMod : (Fin s → ZMod p) ≃ (Fin (s - 3) → ZMod p) × (Fin 3 → ZMod p) :=
    { toFun := fun g => (fun a => g (eIdx (Sum.inl a)), fun b => g (eIdx (Sum.inr b)))
      invFun := fun fg c => match eIdx.symm c with
        | Sum.inl a => fg.1 a
        | Sum.inr b => fg.2 b
      left_inv := fun g => by
        funext c
        dsimp only
        split
        · rename_i a ha
          rw [← ha, eIdx.apply_symm_apply]
        · rename_i b hb
          rw [← hb, eIdx.apply_symm_apply]
      right_inv := fun ⟨f1, f2⟩ => by
        refine Prod.ext ?_ ?_
        · funext a; simp
        · funext b; simp }
  let fin3ZModEquiv : (Fin 3 → ZMod p) ≃ ZMod p × ZMod p × ZMod p :=
    { toFun := fun g => (g 0, g 1, g 2)
      invFun := fun t i => if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2
      left_inv := fun g => by
        funext i
        fin_cases i <;> simp
      right_inv := fun ⟨a, b, c⟩ => by simp }
  have hterm : ∀ (x : ZMod p) (h : Fin s → ZMod p),
      (∏ ω : Fin s → Bool, f (x + ∑ r : Fin s, if ω r then h r else 0)) =
      let h' := (splitZMod h).1
      let h3 := (splitZMod h).2
      let F : ZMod p → ℝ := fun y =>
        ∏ ω : Fin (s - 3) → Bool, f (y + ∑ r : Fin (s - 3), if ω r then h' r else 0)
      F x * F (x + h3 0) * F (x + h3 1) * F (x + h3 0 + h3 1) *
      F (x + h3 2) * F (x + h3 0 + h3 2) * F (x + h3 1 + h3 2) * F (x + h3 0 + h3 1 + h3 2) := by
    intro x h
    dsimp only
    refine Eq.trans ?_ (prod_fin3_bool_cube
      (fun y => ∏ ω : Fin (s - 3) → Bool, f (y + ∑ r : Fin (s - 3), if ω r then (splitZMod h).1 r else 0))
      x (splitZMod h).2)
    calc (∏ ω : Fin s → Bool, f (x + ∑ r : Fin s, if ω r then h r else 0))
        = ∏ pω : (Fin (s - 3) → Bool) × (Fin 3 → Bool),
            f ((x + ∑ j : Fin 3, if pω.2 j then (splitZMod h).2 j else 0) +
               ∑ r : Fin (s - 3), if pω.1 r then (splitZMod h).1 r else 0) := by
          refine Fintype.prod_equiv splitBool _ _ fun ω => ?_
          congr 1
          have hsum : (∑ r : Fin s, if ω r then h r else 0) =
              (∑ r : Fin (s - 3), if (splitBool ω).1 r then (splitZMod h).1 r else 0) +
              (∑ j : Fin 3, if (splitBool ω).2 j then (splitZMod h).2 j else 0) := by
            rw [← Fintype.sum_equiv eIdx
              (fun u => if ω (eIdx u) then h (eIdx u) else 0)
              (fun r => if ω r then h r else 0)
              (fun _ => rfl)]
            rw [Fintype.sum_sum_type]
            rfl
          rw [hsum]
          abel
      _ = ∏ ω' : Fin (s - 3) → Bool, ∏ ω3 : Fin 3 → Bool,
            f ((x + ∑ j : Fin 3, if ω3 j then (splitZMod h).2 j else 0) +
               ∑ r : Fin (s - 3), if ω' r then (splitZMod h).1 r else 0) :=
          Fintype.prod_prod_type _
      _ = ∏ ω3 : Fin 3 → Bool, ∏ ω' : Fin (s - 3) → Bool,
            f ((x + ∑ j : Fin 3, if ω3 j then (splitZMod h).2 j else 0) +
               ∑ r : Fin (s - 3), if ω' r then (splitZMod h).1 r else 0) :=
          Finset.prod_comm
  calc (∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool, f (x + ∑ r : Fin s, if ω r then h r else 0))
      = ∑ x : ZMod p, ∑ ph : (Fin (s - 3) → ZMod p) × (Fin 3 → ZMod p),
          let F : ZMod p → ℝ := fun y =>
            ∏ ω : Fin (s - 3) → Bool, f (y + ∑ r : Fin (s - 3), if ω r then ph.1 r else 0)
          F x * F (x + ph.2 0) * F (x + ph.2 1) * F (x + ph.2 0 + ph.2 1) *
          F (x + ph.2 2) * F (x + ph.2 0 + ph.2 2) * F (x + ph.2 1 + ph.2 2) *
          F (x + ph.2 0 + ph.2 1 + ph.2 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Fintype.sum_equiv splitZMod _ _ fun h => hterm x h
    _ = ∑ x : ZMod p, ∑ h' : Fin (s - 3) → ZMod p, ∑ h3 : Fin 3 → ZMod p,
          let F : ZMod p → ℝ := fun y =>
            ∏ ω : Fin (s - 3) → Bool, f (y + ∑ r : Fin (s - 3), if ω r then h' r else 0)
          F x * F (x + h3 0) * F (x + h3 1) * F (x + h3 0 + h3 1) *
          F (x + h3 2) * F (x + h3 0 + h3 2) * F (x + h3 1 + h3 2) *
          F (x + h3 0 + h3 1 + h3 2) := by
        refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
    _ = ∑ h' : Fin (s - 3) → ZMod p, ∑ x : ZMod p, ∑ h3 : Fin 3 → ZMod p,
          let F : ZMod p → ℝ := fun y =>
            ∏ ω : Fin (s - 3) → Bool, f (y + ∑ r : Fin (s - 3), if ω r then h' r else 0)
          F x * F (x + h3 0) * F (x + h3 1) * F (x + h3 0 + h3 1) *
          F (x + h3 2) * F (x + h3 0 + h3 2) * F (x + h3 1 + h3 2) *
          F (x + h3 0 + h3 1 + h3 2) := Finset.sum_comm
    _ = ∑ h' : Fin (s - 3) → ZMod p,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (s - 3) → Bool, f (x + ∑ r : Fin (s - 3), if ω r then h' r else 0)
          ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
            F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃) := by
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun x _ => ?_
        let F : ZMod p → ℝ := fun y =>
          ∏ ω : Fin (s - 3) → Bool, f (y + ∑ r : Fin (s - 3), if ω r then h' r else 0)
        refine Eq.trans
          (Fintype.sum_equiv fin3ZModEquiv
            (fun h3 => F x * F (x + h3 0) * F (x + h3 1) * F (x + h3 0 + h3 1) *
              F (x + h3 2) * F (x + h3 0 + h3 2) * F (x + h3 1 + h3 2) *
              F (x + h3 0 + h3 1 + h3 2))
            (fun t => F x * F (x + t.1) * F (x + t.2.1) * F (x + t.1 + t.2.1) *
              F (x + t.2.2) * F (x + t.1 + t.2.2) * F (x + t.2.1 + t.2.2) *
              F (x + t.1 + t.2.1 + t.2.2))
            (fun _ => rfl)) ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

lemma u3_sum_le {p : ℕ} [Fact p.Prime] {g : ZMod p → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
      g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) ^ 4 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hterm : ∀ x h₁ h₂ h₃ : ZMod p,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
      g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃) ≤ 1 := by
    intro x h₁ h₂ h₃
    have hm : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
      rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg b) hb
    refine le_trans (le_abs_self _) ?_
    exact hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hg _) (hg _))
      (hg _)) (hg _)) (hg _)) (hg _)) (hg _)) (hg _)
  calc ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
          g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃)
      ≤ ∑ _x : ZMod p, ∑ _h₁ : ZMod p, ∑ _h₂ : ZMod p, ∑ _h₃ : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h₁ _ =>
          Finset.sum_le_sum fun h₂ _ => Finset.sum_le_sum fun h₃ _ => hterm x h₁ h₂ h₃
    _ = (p : ℝ) ^ 4 := by simp [ZMod.card]; ring

lemma gowers_us_popular_additive_energy :
    ∀ (s : ℕ), 3 ≤ s → ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ),
      (∀ x, |f x| ≤ 1) → 0 < η →
      η * (p : ℝ) ^ (s + 1) ≤
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool, f (x + ∑ r : Fin s, if ω r then h r else 0) →
      ∃ H_out : Finset (Fin (s - 3) → ZMod p),
        (η / 2) * (p : ℝ) ^ (s - 3) ≤ (H_out.card : ℝ) ∧
        ∀ h' ∈ H_out,
          let F : ZMod p → ℝ := fun x =>
            ∏ ω : Fin (s - 3) → Bool, f (x + ∑ r : Fin (s - 3), if ω r then h' r else 0)
          ∃ Γ : Finset (ZMod p × ZMod p),
            (∀ u ∈ Γ, (η / 4) * (p : ℝ) ^ 2 ≤
              ‖∑ x : ZMod p, ((F x * F (x + u.1) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
            (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 4 / η) ∧
            (η / 4) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
            ((η / 2) ^ 4 / 16) * (p : ℝ) ^ 3 ≤
              ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
                (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  intro s hs p hp f η hf hη hUs
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let F_of : (Fin (s - 3) → ZMod p) → ZMod p → ℝ := fun h' x =>
    ∏ ω : Fin (s - 3) → Bool, f (x + ∑ r : Fin (s - 3), if ω r then h' r else 0)
  have hF_bdd : ∀ (h' : Fin (s - 3) → ZMod p) (x : ZMod p), |F_of h' x| ≤ 1 := by
    intro h' x
    dsimp only [F_of]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
  let U3 : (Fin (s - 3) → ZMod p) → ℝ := fun h' =>
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      F_of h' x * F_of h' (x + h₁) * F_of h' (x + h₂) * F_of h' (x + h₁ + h₂) *
      F_of h' (x + h₃) * F_of h' (x + h₁ + h₃) * F_of h' (x + h₂ + h₃) *
      F_of h' (x + h₁ + h₂ + h₃)
  have hU3_le : ∀ h', U3 h' ≤ (p : ℝ) ^ 4 := fun h' => u3_sum_le (hF_bdd h')
  have hsum_ge : η * (p : ℝ) ^ (s + 1) ≤ ∑ h' : Fin (s - 3) → ZMod p, U3 h' := by
    rw [gowers_us_split hs f] at hUs
    exact hUs
  let H_out : Finset (Fin (s - 3) → ZMod p) :=
    @Finset.filter _ (fun h' => (η / 2) * (p : ℝ) ^ 4 ≤ U3 h') (Classical.decPred _) Finset.univ
  have hpow_split : (p : ℝ) ^ (s - 3) * (p : ℝ) ^ 4 = (p : ℝ) ^ (s + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hcompl_card : (H_outᶜ.card : ℝ) ≤ (p : ℝ) ^ (s - 3) := by
    have hle : H_outᶜ.card ≤ Fintype.card (Fin (s - 3) → ZMod p) := Finset.card_le_univ _
    have hcard : Fintype.card (Fin (s - 3) → ZMod p) = p ^ (s - 3) := by
      simp [ZMod.card]
    rw [hcard] at hle
    exact_mod_cast hle
  have hcompl_sum : ∑ h' ∈ H_outᶜ, U3 h' ≤ (η / 2) * (p : ℝ) ^ (s + 1) := by
    calc ∑ h' ∈ H_outᶜ, U3 h'
        ≤ ∑ _h' ∈ H_outᶜ, ((η / 2) * (p : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun h' hh' => ?_
          apply le_of_not_ge
          intro hge
          exact (Finset.mem_compl.mp hh') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      _ = (H_outᶜ.card : ℝ) * ((η / 2) * (p : ℝ) ^ 4) := by simp
      _ ≤ (p : ℝ) ^ (s - 3) * ((η / 2) * (p : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hcompl_card (by positivity)
      _ = (η / 2) * ((p : ℝ) ^ (s - 3) * (p : ℝ) ^ 4) := by ring
      _ = (η / 2) * (p : ℝ) ^ (s + 1) := by rw [hpow_split]
  have hH_sum : ∑ h' ∈ H_out, U3 h' ≤ (H_out.card : ℝ) * (p : ℝ) ^ 4 := by
    calc ∑ h' ∈ H_out, U3 h'
        ≤ ∑ _h' ∈ H_out, (p : ℝ) ^ 4 := Finset.sum_le_sum fun h' _ => hU3_le h'
      _ = (H_out.card : ℝ) * (p : ℝ) ^ 4 := by simp
  have hcard_ge : (η / 2) * (p : ℝ) ^ (s - 3) ≤ (H_out.card : ℝ) := by
    have hsplit : ∑ h' ∈ H_out, U3 h' + ∑ h' ∈ H_outᶜ, U3 h' =
        ∑ h' : Fin (s - 3) → ZMod p, U3 h' :=
      Finset.sum_add_sum_compl H_out U3
    have hmul : ((η / 2) * (p : ℝ) ^ (s - 3)) * (p : ℝ) ^ 4 ≤ (H_out.card : ℝ) * (p : ℝ) ^ 4 := by
      have h1 : (η / 2) * (p : ℝ) ^ (s + 1) ≤ (H_out.card : ℝ) * (p : ℝ) ^ 4 := by linarith
      calc ((η / 2) * (p : ℝ) ^ (s - 3)) * (p : ℝ) ^ 4
          = (η / 2) * ((p : ℝ) ^ (s - 3) * (p : ℝ) ^ 4) := by ring
        _ = (η / 2) * (p : ℝ) ^ (s + 1) := by rw [hpow_split]
        _ ≤ (H_out.card : ℝ) * (p : ℝ) ^ 4 := h1
    exact le_of_mul_le_mul_right hmul (by positivity)
  refine ⟨H_out, hcard_ge, ?_⟩
  intro h' hh'
  have hU3_h' : (η / 2) * (p : ℝ) ^ 4 ≤ U3 h' := (Finset.mem_filter.mp hh').2
  obtain ⟨Γ, hspec, hfib, hcard, hE⟩ :=
    gowers_u3_additive_energy p (F_of h') (η / 2) (hF_bdd h') (by positivity) hU3_h'
  have hq1 : (η / 2) / 2 = η / 4 := by ring
  have hq2 : 2 / (η / 2) = 4 / η := by
    have hη_ne : η ≠ 0 := hη.ne'
    field_simp
    ring
  rw [hq1] at hspec hcard
  rw [hq2] at hfib
  exact ⟨Γ, hspec, hfib, hcard, hE⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3.H1 := by
  intro h1 h2 h3 k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, h1k⟩ := h1 (m + 4) hk
  refine ⟨C₁, C₂, hC₁, hC₂, fun p hp hkp f hf δ hδ0 hδ1 hUk => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set η : ℝ := δ ^ 2 ^ (m + 3)
  have hη : 0 < η := pow_pos hδ0 _
  obtain ⟨H_out, hH_out_card, hH_out_mem⟩ :=
    gowers_us_popular_additive_energy (m + 3) (by omega) p f η hf hη hUk
  refine h1k p hkp f hf δ hδ0 hδ1 ⟨H_out, hH_out_card, fun h' hh' => ?_⟩
  obtain ⟨Γ, hspec, hfib, hcard, hE⟩ := hH_out_mem h' hh'
  let H : Finset (ZMod p) := Γ.image Prod.fst
  have hΓ_le : (Γ.card : ℝ) ≤ (H.card : ℝ) * (4 / η) := by
    have hfib_sum : Γ.card = ∑ h ∈ H, (Γ.filter (fun u => u.1 = h)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Γ) (t := H)
        (fun u hu => Finset.mem_image_of_mem Prod.fst hu)
    calc (Γ.card : ℝ)
        = ∑ h ∈ H, ((Γ.filter (fun u => u.1 = h)).card : ℝ) := by exact_mod_cast hfib_sum
      _ ≤ ∑ _h ∈ H, (4 / η) := Finset.sum_le_sum fun h _ => hfib h
      _ = (H.card : ℝ) * (4 / η) := by simp
  have hH_lo : (η ^ 2 / 16) * (p : ℝ) ≤ (H.card : ℝ) := by
    have h1 : (η / 4) * (p : ℝ) ≤ (H.card : ℝ) * (4 / η) := hcard.trans hΓ_le
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ η / 4 by positivity)
    have hη_ne : η ≠ 0 := hη.ne'
    have hlhs : (η / 4) * (p : ℝ) * (η / 4) = (η ^ 2 / 16) * (p : ℝ) := by ring
    have hrhs : (H.card : ℝ) * (4 / η) * (η / 4) = (H.card : ℝ) := by field_simp
    rw [hlhs, hrhs] at h2
    exact h2
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (by positivity) hH_lo
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hH_pos)
  obtain ⟨Λ, hΛ_card, hΛ_bog⟩ := h2 p H hH_ne
  have hΛ_bound : (Λ.card : ℝ) ≤ 256 / η ^ 4 := by
    have hsq : ((η ^ 2 / 16) * (p : ℝ)) ^ 2 ≤ (H.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hH_lo 2
    have hdiv : (p : ℝ) ^ 2 / (H.card : ℝ) ^ 2 ≤ 256 / η ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (p : ℝ) ^ 2 * η ^ 4 = 256 * ((η ^ 2 / 16) * (p : ℝ)) ^ 2 := by ring
        _ ≤ 256 * (H.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    exact hΛ_card.trans hdiv
  refine ⟨Γ, Λ, hspec, hfib, hE, hΛ_bound, fun M hM1 hMp => ?_⟩
  obtain ⟨q, hq_ne, hq_cos⟩ := h3 p Λ M hM1 hMp
  refine ⟨q, hq_ne, fun j hj => ?_⟩
  obtain ⟨a', ha', b', hb', c', hc', d', hd', habcd⟩ := hΛ_bog ((j : ZMod p) * q) (hq_cos j hj)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨a, ha, b, hb, c, hc, d, hd, habcd⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1
