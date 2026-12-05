import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R1.H2.R1
-- Credit: telescoping U^m cube-sum bound and midpoint wraparound-free embedding adapted from
--   Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R4 (@yhay81);
--   concave_drop adapted from Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3;
--   eliminate_descent and eventually_budget adapted from Erdos142.erdos_142.variants.lower.R1.H2.R1 (@NicholasWierenga).

/-!
# Gowers U^m Generalized von Neumann, Prime-to-Prime Subprogression Re-embedding, and Potential Descent

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.H2` (the inductive
`m → m + 1` prime-cyclic `(log p) ^ 5` transfer for `5 ≤ m`) into:
- `H1`: prime-cyclic Gowers `U^m` super-constant subprogression density increment inside the
  sublinear double-logarithmic budget `K₀ * u ^ (1 - (ν - γ) / 2) + C₀ ≤ log (log p)`;
- `H2`: qualitative prime-cyclic Szemeredi terminal bound at fixed inverse log-density `u ≤ T`.

Unconditionally proved below:
1. Full general Gowers `U^s` generalized von Neumann inequality on `ZMod p` for all `s ≥ 1`
   (`generalized_von_neumann`), proved by induction on `s` via Cauchy-Schwarz, power-mean
   inequality, and field bijections in `ZMod p`.
2. Telescoping `(m + 1)`-AP-free `U^m` cube-sum lower bound (`apFree_cube_sum_lower_bound`).
3. Bertrand prime-to-prime subprogression re-embedding (`prime_subprogression_reembed`),
   restoring `0 ∈ E'`, homogeneous `m`-ray-freeness, and `(m + 1)`-AP-freeness via parent
   translation lemmas.
4. Concavity-driven sublinear potential descent with inductive `m`-AP super-threshold
   preservation (`main`).
-/

open Filter Real
open scoped BigOperators Topology

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R1

/-- Prime-cyclic Gowers U^m super-constant subprogression density increment for (m + 1)-AP-free
sets (m ≥ 5): given zero-anchoring, homogeneous m-ray-freeness, a nontrivial m-AP, and the
Gowers U^m cube-sum lower bound, a sparse set inside the sublinear log-log budget admits an
arithmetic progression of length 2 ≤ M ≤ p in ZMod p with multiplicative density gain
exp(c * u^ν) and double-logarithmic length loss at most B * u^γ (0 ≤ γ < ν < 1). -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∃ ν γ c B K₀ C₀ T : ℝ,
      0 ≤ γ ∧ γ < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < B ∧ 0 < K₀ ∧ 0 ≤ C₀ ∧ 2 ≤ T ∧
      ∀ (p : ℕ) [Fact p.Prime], m < p →
        ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
          (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
          (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E) →
          (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m → a + (i : ZMod p) * d ∈ E) →
          let α : ℝ := (E.card : ℝ) / (p : ℝ)
          let u : ℝ := max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
          T < u →
          K₀ * u ^ (1 - (ν - γ) / 2) + C₀ ≤ Real.log (Real.log (p : ℝ)) →
          (p : ℝ) ^ (m + 1) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (2 ^ m) ≤
            ∑ x : ZMod p, ∑ h : Fin m → ZMod p,
              ∏ ω : Fin m → Bool,
                ((if x + ∑ r : Fin m, (if ω r then h r else 0) ∈ E then (1 : ℝ) else 0) - α) →
          ∃ (a q : ZMod p) (M : ℕ), q ≠ 0 ∧ 2 ≤ M ∧ M ≤ p ∧
            Real.log (Real.log (p : ℝ)) - B * u ^ γ ≤ Real.log (Real.log ((2 * M : ℕ) : ℝ)) ∧
            Real.exp (c * u ^ ν) * α ≤
              (((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * q ∈ E)).card : ℝ) / (M : ℝ)

/-- Fixed-density prime-cyclic Szemeredi terminal step for (m + 1)-AP-free sets (m ≥ 5):
any zero-anchored, homogeneous m-ray-free, (m + 1)-AP-free subset E ⊆ ZMod p with
max 2 (log (2 * p / |E|)) ≤ T has double-logarithmic modulus bounded by a constant Q. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ T : ℝ, ∃ Q : ℝ,
    ∀ (p : ℕ) [Fact p.Prime], ∀ E : Finset (ZMod p),
      (0 : ZMod p) ∈ E →
      (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E) →
      max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ))) ≤ T →
      Real.log (Real.log (p : ℝ)) < Q

lemma gvn_cauchy_step (n : ℕ) (p : ℕ) [hp : Fact p.Prime]
    (c : Fin (n + 2) → ZMod p)
    (f : Fin (n + 2) → ZMod p → ℝ)
    (hf0 : ∀ x : ZMod p, |f 0 x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 2), f i (x + c i * d)) ^ 2 ≤
      (p : ℝ) * ∑ h₀ : ZMod p, ∑ y : ZMod p, ∑ d₁ : ZMod p,
        ∏ i : Fin (n + 1),
          (f i.succ (y + (c i.succ - c 0) * d₁) *
           f i.succ ((y + (c i.succ - c 0) * d₁) + (c i.succ - c 0) * h₀)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let c' : Fin (n + 1) → ZMod p := fun i => c i.succ - c 0
  let A : ZMod p → ZMod p → ℝ := fun y d => ∏ i : Fin (n + 1), f i.succ (y + c' i * d)
  have hL : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 2), f i (x + c i * d) =
      ∑ y : ZMod p, f 0 y * ∑ d : ZMod p, A y d := by
    rw [Finset.sum_comm]
    have hshift : ∀ d : ZMod p,
        ∑ x : ZMod p, ∏ i : Fin (n + 2), f i (x + c i * d) =
        ∑ y : ZMod p, f 0 y * A y d := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ fun x => ?_
      rw [Fin.prod_univ_succ]
      congr 1
      change ∏ i : Fin (n + 1), f i.succ (x + c i.succ * d) =
        ∏ i : Fin (n + 1), f i.succ ((x + c 0 * d) + (c i.succ - c 0) * d)
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      ring
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hL]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
    (fun y => f 0 y) (fun y => ∑ d : ZMod p, A y d)
  have hf0_sum : ∑ y : ZMod p, (f 0 y) ^ 2 ≤ (p : ℝ) := by
    calc ∑ y : ZMod p, (f 0 y) ^ 2
        ≤ ∑ _y : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 := hf0 y
          nlinarith [sq_abs (f 0 y), abs_nonneg (f 0 y)]
      _ = (p : ℝ) := by simp [ZMod.card]
  have hsq_nonneg : 0 ≤ ∑ y : ZMod p, (∑ d : ZMod p, A y d) ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexpand : ∑ y : ZMod p, (∑ d : ZMod p, A y d) ^ 2 =
      ∑ h₀ : ZMod p, ∑ y : ZMod p, ∑ d₁ : ZMod p,
        ∏ i : Fin (n + 1), (f i.succ (y + c' i * d₁) *
          f i.succ ((y + c' i * d₁) + c' i * h₀)) := by
    have hpt : ∀ y : ZMod p, (∑ d : ZMod p, A y d) ^ 2 =
        ∑ h₀ : ZMod p, ∑ d₁ : ZMod p,
          ∏ i : Fin (n + 1), (f i.succ (y + c' i * d₁) *
            f i.succ ((y + c' i * d₁) + c' i * h₀)) := by
      intro y
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hre : ∀ d₁ : ZMod p,
          ∑ d₂ : ZMod p, A y d₁ * A y d₂ =
          ∑ h₀ : ZMod p, ∏ i : Fin (n + 1),
            (f i.succ (y + c' i * d₁) * f i.succ ((y + c' i * d₁) + c' i * h₀)) := by
        intro d₁
        refine (Fintype.sum_equiv (Equiv.addLeft d₁) _ _ fun h₀ => ?_).symm
        change (∏ i : Fin (n + 1), f i.succ (y + c' i * d₁) *
            f i.succ (y + c' i * d₁ + c' i * h₀)) =
          (∏ i : Fin (n + 1), f i.succ (y + c' i * d₁)) *
          (∏ i : Fin (n + 1), f i.succ (y + c' i * (d₁ + h₀)))
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 2
        ring
      simp_rw [hre]
      exact Finset.sum_comm
    simp_rw [hpt]
    exact Finset.sum_comm
  calc (∑ y : ZMod p, f 0 y * ∑ d : ZMod p, A y d) ^ 2
      ≤ (∑ y : ZMod p, (f 0 y) ^ 2) * ∑ y : ZMod p, (∑ d : ZMod p, A y d) ^ 2 := hcs
    _ ≤ (p : ℝ) * ∑ y : ZMod p, (∑ d : ZMod p, A y d) ^ 2 :=
        mul_le_mul_of_nonneg_right hf0_sum hsq_nonneg
    _ = (p : ℝ) * ∑ h₀ : ZMod p, ∑ y : ZMod p, ∑ d₁ : ZMod p,
          ∏ i : Fin (n + 1), (f i.succ (y + c' i * d₁) *
            f i.succ ((y + c' i * d₁) + c' i * h₀)) := by rw [hexpand]

lemma generalized_von_neumann_aux (n : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (c : Fin (n + 2) → ZMod p), Function.Injective c →
    ∀ (f : Fin (n + 2) → ZMod p → ℝ),
      (∀ i : Fin (n + 2), i.1 < n + 1 → ∀ x : ZMod p, |f i x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 2), f i (x + c i * d)) ^ (2 ^ (n + 1)) ≤
        (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
          ∑ x : ZMod p, ∑ h : Fin (n + 1) → ZMod p,
            ∏ ω : Fin (n + 1) → Bool,
              f (Fin.last (n + 1)) (x + ∑ j : Fin (n + 1), if ω j then h j else 0) := by
  induction n with
  | zero =>
    intro p hp c hc f hf
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have hcs := gvn_cauchy_step 0 p c f (hf 0 (by simp))
    have hc01 : c 1 - c 0 ≠ 0 := sub_ne_zero.mpr (fun h => by
      have := hc h; exact absurd this (by decide))
    have hinner : ∑ h₀ : ZMod p, ∑ y : ZMod p, ∑ d₁ : ZMod p,
        ∏ i : Fin 1, (f i.succ (y + (c i.succ - c 0) * d₁) *
          f i.succ ((y + (c i.succ - c 0) * d₁) + (c i.succ - c 0) * h₀)) =
        (p : ℝ) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
          ∏ ω : Fin 1 → Bool,
            f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0) := by
      have h1 : ∀ h₀ : ZMod p,
          ∑ y : ZMod p, ∑ d₁ : ZMod p,
            ∏ i : Fin 1, (f i.succ (y + (c i.succ - c 0) * d₁) *
              f i.succ ((y + (c i.succ - c 0) * d₁) + (c i.succ - c 0) * h₀)) =
          (p : ℝ) * ∑ x : ZMod p, f (Fin.last 1) x *
            f (Fin.last 1) (x + (c 1 - c 0) * h₀) := by
        intro h₀
        rw [Finset.sum_comm]
        have hshift : ∀ d₁ : ZMod p,
            ∑ y : ZMod p, ∏ i : Fin 1,
              (f i.succ (y + (c i.succ - c 0) * d₁) *
               f i.succ ((y + (c i.succ - c 0) * d₁) + (c i.succ - c 0) * h₀)) =
            ∑ x : ZMod p, f (Fin.last 1) x * f (Fin.last 1) (x + (c 1 - c 0) * h₀) := by
          intro d₁
          refine Fintype.sum_equiv (Equiv.addRight ((c 1 - c 0) * d₁)) _ _ fun y => ?_
          simp
        simp_rw [hshift]
        simp [ZMod.card]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hscale : ∑ h₀ : ZMod p, f (Fin.last 1) x * f (Fin.last 1) (x + (c 1 - c 0) * h₀) =
          ∑ t : ZMod p, f (Fin.last 1) x * f (Fin.last 1) (x + t) :=
        Fintype.sum_equiv (Equiv.mulLeft₀ (c 1 - c 0) hc01) _ _ fun _ => rfl
      rw [hscale]
      refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod p)) _ _ fun h => ?_).symm
      have hprod : ∏ ω : Fin 1 → Bool,
            f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0) =
          ∏ b : Bool, f (Fin.last 1) (x + if b then h 0 else 0) :=
        Fintype.prod_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun ω => by
          simp [Equiv.funUnique]
      rw [hprod, Fintype.prod_bool]
      simp [mul_comm]
    rw [hinner] at hcs
    calc (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i (x + c i * d)) ^ (2 ^ 1)
        = (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin 2, f i (x + c i * d)) ^ 2 := by norm_num
      _ ≤ (p : ℝ) * ((p : ℝ) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
            ∏ ω : Fin 1 → Bool,
              f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0)) := hcs
      _ = (p : ℝ) ^ (2 ^ 2 - 2) * ∑ x : ZMod p, ∑ h : Fin 1 → ZMod p,
            ∏ ω : Fin 1 → Bool,
              f (Fin.last 1) (x + ∑ j : Fin 1, if ω j then h j else 0) := by norm_num; ring
  | succ n ih =>
    intro p hp c hc f hf
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    let c' : Fin (n + 2) → ZMod p := fun i => c i.succ - c 0
    have hc'_inj : Function.Injective c' := fun i j hij =>
      Fin.succ_injective _ (hc (sub_left_injective hij))
    let g : ZMod p → Fin (n + 2) → ZMod p → ℝ := fun h₀ i z =>
      f i.succ z * f i.succ (z + c' i * h₀)
    let S : ZMod p → ℝ := fun h₀ =>
      ∑ y : ZMod p, ∑ d₁ : ZMod p, ∏ i : Fin (n + 2), g h₀ i (y + c' i * d₁)
    have hcs : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 3), f i (x + c i * d)) ^ 2 ≤
        (p : ℝ) * ∑ h₀ : ZMod p, |S h₀| := by
      have h0 := gvn_cauchy_step (n + 1) p c f (hf 0 (by simp))
      refine h0.trans (mul_le_mul_of_nonneg_left ?_ hp_pos.le)
      exact Finset.sum_le_sum fun h₀ _ => le_abs_self (S h₀)
    have hpow2 : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 3), f i (x + c i * d)) ^ (2 ^ (n + 2)) ≤
        (p : ℝ) ^ (2 ^ (n + 1)) * (∑ h₀ : ZMod p, |S h₀|) ^ (2 ^ (n + 1)) := by
      have hexp : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
      rw [hexp, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ (n + 1))
    have hpm : (∑ h₀ : ZMod p, |S h₀|) ^ (2 ^ (n + 1)) ≤
        (p : ℝ) ^ (2 ^ (n + 1) - 1) * ∑ h₀ : ZMod p, (S h₀) ^ (2 ^ (n + 1)) := by
      have h1 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (ZMod p)))
        (f := fun h₀ => |S h₀|) (fun h₀ _ => abs_nonneg (S h₀)) (2 ^ (n + 1) - 1)
      have hsub : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
      have heven : Even (2 ^ (n + 1)) := ⟨2 ^ n, by rw [pow_succ]; ring⟩
      rw [hsub] at h1
      simp only [Finset.card_univ, ZMod.card, heven.pow_abs] at h1
      exact h1
    have hih_step : ∀ h₀ : ZMod p, (S h₀) ^ (2 ^ (n + 1)) ≤
        (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
          ∑ x : ZMod p, ∑ h' : Fin (n + 1) → ZMod p,
            ∏ ω' : Fin (n + 1) → Bool,
              g h₀ (Fin.last (n + 1)) (x + ∑ j : Fin (n + 1), if ω' j then h' j else 0) := by
      intro h₀
      refine ih p c' hc'_inj (g h₀) fun i hi z => ?_
      have hi' : i.succ.1 < n + 2 := by simp; omega
      have h1 := hf i.succ hi' z
      have h2 := hf i.succ hi' (z + c' i * h₀)
      rw [abs_mul]
      calc |f i.succ z| * |f i.succ (z + c' i * h₀)|
          ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hc_last_ne : c' (Fin.last (n + 1)) ≠ 0 := by
      dsimp only [c']
      refine sub_ne_zero.mpr fun h => ?_
      have h0 := congrArg Fin.val (hc h)
      simp at h0
    have hcube_eq : ∑ h₀ : ZMod p, ∑ x : ZMod p, ∑ h' : Fin (n + 1) → ZMod p,
          ∏ ω' : Fin (n + 1) → Bool,
            g h₀ (Fin.last (n + 1)) (x + ∑ j : Fin (n + 1), if ω' j then h' j else 0) =
        ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
          ∏ ω : Fin (n + 2) → Bool,
            f (Fin.last (n + 2)) (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hscale : ∑ h₀ : ZMod p, ∑ h' : Fin (n + 1) → ZMod p,
            ∏ ω' : Fin (n + 1) → Bool,
              g h₀ (Fin.last (n + 1)) (x + ∑ j : Fin (n + 1), if ω' j then h' j else 0) =
          ∑ t : ZMod p, ∑ h' : Fin (n + 1) → ZMod p,
            ∏ ω' : Fin (n + 1) → Bool,
              (f (Fin.last (n + 2)) (x + ∑ j : Fin (n + 1), if ω' j then h' j else 0) *
               f (Fin.last (n + 2)) ((x + ∑ j : Fin (n + 1), if ω' j then h' j else 0) + t)) :=
        Fintype.sum_equiv (Equiv.mulLeft₀ (c' (Fin.last (n + 1))) hc_last_ne) _ _ fun h₀ => rfl
      rw [hscale, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => ZMod p)) _ _ fun th => ?_
      rcases th with ⟨t, h'⟩
      simp only [Fin.consEquiv_apply]
      have hprod : ∏ ω : Fin (n + 2) → Bool,
            f (Fin.last (n + 2)) (x + ∑ j : Fin (n + 2), if ω j then Fin.cons t h' j else 0) =
          ∏ b : Bool, ∏ ω' : Fin (n + 1) → Bool,
            f (Fin.last (n + 2))
              (x + ((if b then t else 0) + ∑ j : Fin (n + 1), if ω' j then h' j else 0)) := by
        rw [← Fintype.prod_prod_type']
        refine (Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => Bool)) _ _ fun bω => ?_).symm
        rcases bω with ⟨b, ω'⟩
        simp only [Fin.consEquiv_apply]
        congr 2
        conv_rhs => rw [Fin.sum_univ_succ]
        simp
      rw [hprod, Fintype.prod_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, zero_add]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω' _ => ?_
      rw [mul_comm]
      congr 2
      ring
    have hexp_p : (p : ℝ) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (2 ^ (n + 1) - 1) *
        (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) = (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have h2 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
      have h3 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
      have h4 : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by rw [pow_succ]; ring
      omega
    calc (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (n + 3), f i (x + c i * d)) ^ (2 ^ (n + 2))
        ≤ (p : ℝ) ^ (2 ^ (n + 1)) * (∑ h₀ : ZMod p, |S h₀|) ^ (2 ^ (n + 1)) := hpow2
      _ ≤ (p : ℝ) ^ (2 ^ (n + 1)) *
            ((p : ℝ) ^ (2 ^ (n + 1) - 1) * ∑ h₀ : ZMod p, (S h₀) ^ (2 ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hpm (by positivity)
      _ ≤ (p : ℝ) ^ (2 ^ (n + 1)) *
            ((p : ℝ) ^ (2 ^ (n + 1) - 1) *
              ∑ h₀ : ZMod p, (p : ℝ) ^ (2 ^ (n + 2) - (n + 2)) *
                ∑ x : ZMod p, ∑ h' : Fin (n + 1) → ZMod p,
                  ∏ ω' : Fin (n + 1) → Bool,
                    g h₀ (Fin.last (n + 1))
                      (x + ∑ j : Fin (n + 1), if ω' j then h' j else 0)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact Finset.sum_le_sum fun h₀ _ => hih_step h₀
      _ = ((p : ℝ) ^ (2 ^ (n + 1)) * (p : ℝ) ^ (2 ^ (n + 1) - 1) *
            (p : ℝ) ^ (2 ^ (n + 2) - (n + 2))) *
            ∑ h₀ : ZMod p, ∑ x : ZMod p, ∑ h' : Fin (n + 1) → ZMod p,
              ∏ ω' : Fin (n + 1) → Bool,
                g h₀ (Fin.last (n + 1))
                  (x + ∑ j : Fin (n + 1), if ω' j then h' j else 0) := by
          rw [← Finset.mul_sum]; ring
      _ = (p : ℝ) ^ (2 ^ (n + 3) - (n + 3)) *
            ∑ x : ZMod p, ∑ h : Fin (n + 2) → ZMod p,
              ∏ ω : Fin (n + 2) → Bool,
                f (Fin.last (n + 2)) (x + ∑ j : Fin (n + 2), if ω j then h j else 0) := by
          rw [hexp_p, hcube_eq]

lemma generalized_von_neumann (s : ℕ) (hs : 1 ≤ s) (p : ℕ) [Fact p.Prime]
    (c : Fin (s + 1) → ZMod p) (hc : Function.Injective c)
    (f : Fin (s + 1) → ZMod p → ℝ)
    (hf : ∀ i : Fin (s + 1), i.1 < s → ∀ x : ZMod p, |f i x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact generalized_von_neumann_aux n p c hc f hf

lemma prod_sub_prod_fin {k : ℕ} (u v : Fin k → ℝ) :
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
      ∑ r : Fin k, ∏ i : Fin k,
        if i.1 < r.1 then u i else if i = r then u i - v i else v i := by
  let P : ℕ → ℝ := fun m => ∏ i : Fin k, if i.1 < m then u i else v i
  have hP0 : P 0 = ∏ i : Fin k, v i := by simp [P]
  have hPk : P k = ∏ i : Fin k, u i := Finset.prod_congr rfl fun i _ => if_pos i.2
  have hdiff : ∀ r : Fin k, P (r.1 + 1) - P r.1 =
      ∏ i : Fin k, if i.1 < r.1 then u i else if i = r then u i - v i else v i := by
    intro r
    have h1 : P (r.1 + 1) = u r * ∏ i ∈ Finset.univ.erase r,
        (if i.1 < r.1 then u i else v i) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_pos (Nat.lt_succ_self r.1)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : i.1 < r.1 + 1 ↔ i.1 < r.1 := by omega
      simp only [hiff]
    have h2 : P r.1 = v r * ∏ i ∈ Finset.univ.erase r,
        (if i.1 < r.1 then u i else v i) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_neg (lt_irrefl r.1)]
    have h3 : (∏ i : Fin k, if i.1 < r.1 then u i else if i = r then u i - v i else v i) =
        (u r - v r) * ∏ i ∈ Finset.univ.erase r, (if i.1 < r.1 then u i else v i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      rw [if_neg (lt_irrefl r.1), if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ r := (Finset.mem_erase.mp hi).1
      simp only [if_neg hne]
    rw [h1, h2, h3]
    ring
  calc (∏ i : Fin k, u i) - (∏ i : Fin k, v i)
      = P k - P 0 := by rw [hPk, hP0]
    _ = ∑ m ∈ Finset.range k, (P (m + 1) - P m) := (Finset.sum_range_sub P k).symm
    _ = ∑ r : Fin k, (P (r.1 + 1) - P r.1) := (Fin.sum_univ_eq_sum_range _ k).symm
    _ = ∑ r : Fin k, ∏ i : Fin k,
          if i.1 < r.1 then u i else if i = r then u i - v i else v i :=
        Finset.sum_congr rfl fun r _ => hdiff r

lemma apFree_cube_sum_lower_bound {m p : ℕ} [hp : Fact p.Prime]
    (hm : 5 ≤ m) (hmp : m < p) (E : Finset (ZMod p))
    (hnoAP : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E)
    (hbig : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ m) :
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    (p : ℝ) ^ (m + 1) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (2 ^ m) ≤
      ∑ x : ZMod p, ∑ h : Fin m → ZMod p,
        ∏ ω : Fin m → Bool,
          ((if x + ∑ r : Fin m, (if ω r then h r else 0) ∈ E then (1 : ℝ) else 0) - α) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  let α : ℝ := (E.card : ℝ) / (p : ℝ)
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let f : ZMod p → ℝ := fun x => g x - α
  let U : ℝ := ∑ x : ZMod p, ∑ h : Fin m → ZMod p,
    ∏ ω : Fin m → Bool, f (x + ∑ r : Fin m, if ω r then h r else 0)
  change (p : ℝ) ^ (m + 1) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (2 ^ m) ≤ U
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := by
    rw [div_le_one hp_pos]
    have hcard : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    rw [ZMod.card] at hcard
    exact_mod_cast hcard
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]
    split_ifs <;> norm_num
  have hα_bdd : |α| ≤ 1 := abs_le.mpr ⟨by linarith, hα_le_one⟩
  have hcount : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (m + 1), g (x + (i.1 : ZMod p) * d) =
      (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, ∏ i : Fin (m + 1), g (x + (i.1 : ZMod p) * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [g]
        split_ifs
        · simp
        · exact zero_pow (by omega)
      · intro d _ hd0
        have hnot : ¬ ∀ i : Fin (m + 1), x + (i.1 : ZMod p) * d ∈ E :=
          fun hall => hnoAP ⟨x, d, hd0, fun i hi => hall ⟨i, hi⟩⟩
        push Not at hnot
        rcases hnot with ⟨i₀, hi₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [g, hi₀]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner]
    have hsumg : ∑ x : ZMod p, g x = (E.card : ℝ) := by simp [g]
    rw [hsumg]
    dsimp only [α]
    field_simp
  have hconst : ∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin (m + 1), α =
      (p : ℝ) ^ 2 * α ^ (m + 1) := by
    simp [ZMod.card]
    ring
  let Fslot : Fin (m + 1) → Fin (m + 1) → ZMod p → ℝ := fun r i =>
    if i.1 < r.1 then g else if i = r then f else fun _ => α
  let T : Fin (m + 1) → ℝ := fun r =>
    ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (m + 1), Fslot r i (x + (i.1 : ZMod p) * d)
  have htelescope : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ (m + 1) = ∑ r : Fin (m + 1), T r := by
    rw [← hcount, ← hconst, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x d : ZMod p,
        (∏ i : Fin (m + 1), g (x + (i.1 : ZMod p) * d)) - (∏ _i : Fin (m + 1), α) =
        ∑ r : Fin (m + 1), ∏ i : Fin (m + 1), Fslot r i (x + (i.1 : ZMod p) * d) := by
      intro x d
      have h := prod_sub_prod_fin (fun i : Fin (m + 1) => g (x + (i.1 : ZMod p) * d)) (fun _ => α)
      refine h.trans (Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_)
      dsimp only [Fslot, f]
      split_ifs <;> rfl
    simp_rw [hpt]
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∑ r : Fin (m + 1),
            ∏ i : Fin (m + 1), Fslot r i (x + (i.1 : ZMod p) * d)
        = ∑ x : ZMod p, ∑ r : Fin (m + 1), ∑ d : ZMod p,
            ∏ i : Fin (m + 1), Fslot r i (x + (i.1 : ZMod p) * d) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin (m + 1), ∑ x : ZMod p, ∑ d : ZMod p,
            ∏ i : Fin (m + 1), Fslot r i (x + (i.1 : ZMod p) * d) := Finset.sum_comm
  have hT_bound : ∀ r : Fin (m + 1), (T r) ^ (2 ^ m) ≤ (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) * U := by
    intro r
    let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap r (Fin.last m)
    let c' : Fin (m + 1) → ZMod p := fun j => ((σ j).1 : ZMod p)
    let f' : Fin (m + 1) → ZMod p → ℝ := fun j => Fslot r (σ j)
    have hc'_inj : Function.Injective c' := by
      intro j₁ j₂ hj
      have hval := congrArg ZMod.val hj
      have hlt1 : (σ j₁).1 < p := by have := (σ j₁).2; omega
      have hlt2 : (σ j₂).1 < p := by have := (σ j₂).2; omega
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact σ.injective (Fin.ext hval)
    have hσ_last : σ (Fin.last m) = r := Equiv.swap_apply_right r (Fin.last m)
    have hf'_bdd : ∀ (j : Fin (m + 1)), j.1 < m → ∀ x, |f' j x| ≤ 1 := by
      intro j hj x
      have hjne : j ≠ Fin.last m := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      have hσne : σ j ≠ r := by
        rw [← hσ_last]
        exact fun h => hjne (σ.injective h)
      simp only [f', Fslot, if_neg hσne]
      split_ifs
      · exact hg_bdd x
      · exact hα_bdd
    have hf'_last : f' (Fin.last m) = f := by
      dsimp only [f']
      rw [hσ_last]
      dsimp only [Fslot]
      rw [if_neg (lt_irrefl r.1), if_pos rfl]
    have hsum_eq : ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (m + 1), f' j (x + c' j * d) = T r := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      exact Fintype.prod_equiv σ _ _ fun _ => rfl
    have hgv := generalized_von_neumann m (by omega) p c' hc'_inj f' hf'_bdd
    rw [hsum_eq, hf'_last] at hgv
    exact hgv
  have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hr₀max⟩ := Finset.exists_max_image Finset.univ (fun r : Fin (m + 1) => |T r|) hne
  have heven : Even (2 ^ m) := by
    refine ⟨2 ^ (m - 1), ?_⟩
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    ring
  have habs_D : (p : ℝ) ^ 2 * α ^ (m + 1) / 2 ≤ |∑ r : Fin (m + 1), T r| := by
    have hneg : -(∑ r : Fin (m + 1), T r) = (p : ℝ) ^ 2 * α ^ (m + 1) - (p : ℝ) * α := by
      linarith [htelescope]
    have hle : (p : ℝ) ^ 2 * α ^ (m + 1) / 2 ≤ (p : ℝ) ^ 2 * α ^ (m + 1) - (p : ℝ) * α := by
      have hmul : 2 * ((p : ℝ) * α) ≤ (p : ℝ) * α ^ m * ((p : ℝ) * α) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      have hpow : (p : ℝ) * α ^ m * ((p : ℝ) * α) = (p : ℝ) ^ 2 * α ^ (m + 1) := by
        rw [pow_succ]
        ring
      linarith
    calc (p : ℝ) ^ 2 * α ^ (m + 1) / 2
        ≤ -(∑ r : Fin (m + 1), T r) := by linarith
      _ ≤ |∑ r : Fin (m + 1), T r| := neg_le_abs _
  have hsum_le : |∑ r : Fin (m + 1), T r| ≤ ((m + 1 : ℕ) : ℝ) * |T r₀| := by
    calc |∑ r : Fin (m + 1), T r|
        ≤ ∑ r : Fin (m + 1), |T r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (m + 1), |T r₀| := Finset.sum_le_sum fun r _ => hr₀max r (Finset.mem_univ r)
      _ = ((m + 1 : ℕ) : ℝ) * |T r₀| := by simp
  have hpow_bound : ((p : ℝ) ^ 2 * α ^ (m + 1) / 2) ^ (2 ^ m) ≤
      ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * ((p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) * U) := by
    have hstep := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2 * α ^ (m + 1) / 2)
      (habs_D.trans hsum_le) (2 ^ m)
    calc ((p : ℝ) ^ 2 * α ^ (m + 1) / 2) ^ (2 ^ m)
        ≤ (((m + 1 : ℕ) : ℝ) * |T r₀|) ^ (2 ^ m) := hstep
      _ = ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * |T r₀| ^ (2 ^ m) := mul_pow _ _ _
      _ = ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * (T r₀) ^ (2 ^ m) := by rw [heven.pow_abs]
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * ((p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) * U) :=
          mul_le_mul_of_nonneg_left (hT_bound r₀) (by positivity)
  have hfac_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) := by
    positivity
  have hp_pow : (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) * (p : ℝ) ^ (m + 1) =
      ((p : ℝ) ^ 2) ^ (2 ^ m) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    have hle : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
    have h2k : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
    omega
  have hlhs_eq : ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) *
      ((p : ℝ) ^ (m + 1) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (2 ^ m)) =
      ((p : ℝ) ^ 2 * α ^ (m + 1) / 2) ^ (2 ^ m) := by
    calc ((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) *
            ((p : ℝ) ^ (m + 1) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (2 ^ m))
        = ((p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) * (p : ℝ) ^ (m + 1)) *
            (((m + 1 : ℕ) : ℝ) ^ (2 ^ m) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) ^ (2 ^ m)) := by
          ring
      _ = ((p : ℝ) ^ 2) ^ (2 ^ m) *
            (((m + 1 : ℕ) : ℝ) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ)))) ^ (2 ^ m) := by
          rw [hp_pow, ← mul_pow]
      _ = ((p : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) * (α ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))))) ^ (2 ^ m) := by
          rw [← mul_pow]
      _ = ((p : ℝ) ^ 2 * α ^ (m + 1) / 2) ^ (2 ^ m) := by
          congr 1
          field_simp
  refine le_of_mul_le_mul_left ?_ hfac_pos
  rw [hlhs_eq]
  linarith [hpow_bound]

lemma prime_subprogression_reembed {p m M : ℕ} [hp : Fact p.Prime]
    (hm : 5 ≤ m) (hM2 : 2 ≤ M) (hMp : M ≤ p)
    {E : Finset (ZMod p)}
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E)
    {a q : ZMod p} (hq : q ≠ 0)
    (hne : ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * q ∈ E)).Nonempty) :
    ∃ p' : ℕ, p'.Prime ∧ 2 * M < p' ∧ p' ≤ 4 * M ∧
      ∃ E' : Finset (ZMod p'),
        E'.card = ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * q ∈ E)).card ∧
        (0 : ZMod p') ∈ E' ∧
        (¬ ∃ d : ZMod p', d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p') * d ∈ E') ∧
        (¬ ∃ a' d' : ZMod p', d' ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a' + (i : ZMod p') * d' ∈ E') := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let U : Finset ℕ := (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * q ∈ E)
  obtain ⟨p', hp'prime, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  have : NeZero p' := ⟨hp'prime.ne_zero⟩
  let F : Finset (ZMod p') := U.image (Nat.cast : ℕ → ZMod p')
  have hFcard : F.card = U.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxM : x < M := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hyM : y < M := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have hFne : F.Nonempty := hne.image _
  have hFfree : ¬ ∃ a' d' : ZMod p', d' ≠ 0 ∧
      ∀ i : ℕ, i < m + 1 → a' + (i : ZMod p') * d' ∈ F := by
    rintro ⟨a', d', hd', hmem⟩
    choose u huU huZ using fun i : Fin (m + 1) => Finset.mem_image.mp (hmem i.1 i.2)
    have huM : ∀ i : Fin (m + 1), u i < M := fun i =>
      Finset.mem_range.mp (Finset.mem_filter.mp (huU i)).1
    have huE : ∀ i : Fin (m + 1), a + (u i : ZMod p) * q ∈ E := fun i =>
      (Finset.mem_filter.mp (huU i)).2
    have hmid : ∀ (t : ℕ) (ht : t + 2 < m + 1),
        u ⟨t, by omega⟩ + u ⟨t + 2, ht⟩ = 2 * u ⟨t + 1, by omega⟩ := by
      intro t ht
      have hZ : ((u ⟨t, by omega⟩ + u ⟨t + 2, ht⟩ : ℕ) : ZMod p') =
          ((2 * u ⟨t + 1, by omega⟩ : ℕ) : ZMod p') := by
        push_cast
        rw [huZ, huZ, huZ]
        push_cast
        ring
      have h1 : u ⟨t, by omega⟩ + u ⟨t + 2, ht⟩ < p' := by
        have := huM ⟨t, by omega⟩
        have := huM ⟨t + 2, ht⟩
        omega
      have h2 : 2 * u ⟨t + 1, by omega⟩ < p' := by
        have := huM ⟨t + 1, by omega⟩
        omega
      have hval := congrArg ZMod.val hZ
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    have hu01 : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ := by
      intro heq
      have hZ : (u ⟨0, by omega⟩ : ZMod p') = (u ⟨1, by omega⟩ : ZMod p') :=
        congrArg Nat.cast heq
      rw [huZ, huZ] at hZ
      apply hd'
      have hZ' : a' + 0 * d' = a' + 1 * d' := by simpa using hZ
      linear_combination -hZ'
    rcases lt_or_gt_of_ne hu01 with hlt01 | hgt01
    · set δ : ℕ := u ⟨1, by omega⟩ - u ⟨0, by omega⟩
      have hδpos : 0 < δ := by dsimp only [δ]; omega
      have hδltp : δ < p := by
        have := huM ⟨1, by omega⟩
        dsimp only [δ]; omega
      have hδne : (δ : ZMod p) ≠ 0 := by
        intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hδltp, ZMod.val_zero] at hval
        omega
      have hprog : ∀ t (ht : t < m + 1), u ⟨t, ht⟩ = u ⟨0, by omega⟩ + t * δ := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro ht
          match t with
          | 0 => simp
          | 1 => omega
          | t' + 2 =>
            have h0 := ih t' (by omega) (by omega)
            have h1 := ih (t' + 1) (by omega) (by omega)
            have h2 := hmid t' ht
            have hm1 : (t' + 1) * δ = t' * δ + δ := by ring
            have hm2 : (t' + 2) * δ = t' * δ + 2 * δ := by ring
            omega
      refine hfree ⟨a + (u ⟨0, by omega⟩ : ZMod p) * q, (δ : ZMod p) * q,
        mul_ne_zero hδne hq, fun i hi => ?_⟩
      have heq : a + (u ⟨0, by omega⟩ : ZMod p) * q + (i : ZMod p) * ((δ : ZMod p) * q) =
          a + (u ⟨i, hi⟩ : ZMod p) * q := by
        rw [hprog i hi]
        push_cast
        ring
      rw [heq]
      exact huE ⟨i, hi⟩
    · set δ : ℕ := u ⟨0, by omega⟩ - u ⟨1, by omega⟩
      have hδpos : 0 < δ := by dsimp only [δ]; omega
      have hδltp : δ < p := by
        have := huM ⟨0, by omega⟩
        dsimp only [δ]; omega
      have hδne : -(δ : ZMod p) ≠ 0 := by
        rw [neg_ne_zero]
        intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hδltp, ZMod.val_zero] at hval
        omega
      have hprog : ∀ t (ht : t < m + 1), u ⟨t, ht⟩ + t * δ = u ⟨0, by omega⟩ := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro ht
          match t with
          | 0 => simp
          | 1 => omega
          | t' + 2 =>
            have h0 := ih t' (by omega) (by omega)
            have h1 := ih (t' + 1) (by omega) (by omega)
            have h2 := hmid t' ht
            have hm1 : (t' + 1) * δ = t' * δ + δ := by ring
            have hm2 : (t' + 2) * δ = t' * δ + 2 * δ := by ring
            omega
      refine hfree ⟨a + (u ⟨0, by omega⟩ : ZMod p) * q, (-(δ : ZMod p)) * q,
        mul_ne_zero hδne hq, fun i hi => ?_⟩
      have hcast : (u ⟨i, hi⟩ : ZMod p) + (i : ZMod p) * (δ : ZMod p) =
          (u ⟨0, by omega⟩ : ZMod p) := by
        have h := congrArg (Nat.cast : ℕ → ZMod p) (hprog i hi)
        simpa [Nat.cast_add, Nat.cast_mul] using h
      have heq : a + (u ⟨0, by omega⟩ : ZMod p) * q + (i : ZMod p) * ((-(δ : ZMod p)) * q) =
          a + (u ⟨i, hi⟩ : ZMod p) * q := by
        rw [← hcast]
        ring
      rw [heq]
      exact huE ⟨i, hi⟩
  obtain ⟨x₀, hx₀⟩ := hFne
  let E' : Finset (ZMod p') := F.image (fun x => x - x₀)
  have hE'card : E'.card = U.card := by
    rw [OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.translate_card_eq, hFcard]
  have h0' : (0 : ZMod p') ∈ E' :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.zero_mem_translate hx₀
  have hE'free :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.apFree_translate x₀ hFfree
  have hE'ray :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.homog_ray_free_of_zero_mem h0' hE'free
  exact ⟨p', hp'prime, hlt, by omega, E', hE'card, h0', hE'ray, hE'free⟩

lemma concave_drop {p δ β : ℝ} (hp : 0 < p) (_hδ0 : 0 ≤ δ) (hδp : δ ≤ p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : (p - δ) ^ β ≤ p ^ β - β * p ^ (β - 1) * δ := by
  have hs : -1 ≤ -δ / p := by
    rw [neg_div, neg_le_neg_iff, div_le_one hp]
    exact hδp
  have h := rpow_one_add_le_one_add_mul_self hs hβ0 hβ1
  have h1 : 0 ≤ 1 + -δ / p := by linarith
  have e1 : p - δ = p * (1 + -δ / p) := by
    field_simp
    ring
  have e2 : p ^ (β - 1) = p ^ β / p := Real.rpow_sub_one hp.ne' β
  have hpβ : 0 ≤ p ^ β := Real.rpow_nonneg hp.le β
  calc (p - δ) ^ β = p ^ β * (1 + -δ / p) ^ β := by rw [e1, Real.mul_rpow hp.le h1]
    _ ≤ p ^ β * (1 + β * (-δ / p)) := mul_le_mul_of_nonneg_left h hpβ
    _ = p ^ β - β * p ^ (β - 1) * δ := by
      rw [e2]
      field_simp
      ring

lemma exp_rpow_dominates_linear (m : ℕ) {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in atTop, (m : ℝ) * u + 2 ≤ Real.exp (K * u ^ β) := by
  let n : ℕ := ⌈2 / β⌉₊ + 1
  have hnβ : (2 : ℝ) ≤ (n : ℝ) * β := by
    have hceil : 2 / β ≤ (⌈2 / β⌉₊ : ℝ) := Nat.le_ceil (2 / β)
    have h1 : (2 : ℝ) ≤ (⌈2 / β⌉₊ : ℝ) * β := (div_le_iff₀ hβ).mp hceil
    have h2 : (⌈2 / β⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_succ _
    nlinarith
  have hKn_pos : 0 < K ^ n / (n.factorial : ℝ) := by positivity
  let U₀ : ℝ := max 1 (((m : ℝ) + 2) / (K ^ n / (n.factorial : ℝ)))
  filter_upwards [eventually_ge_atTop U₀] with u hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have hu0 : 0 < u := by linarith
  have hx : 0 ≤ K * u ^ β := by positivity
  have hexp : (K * u ^ β) ^ n / (n.factorial : ℝ) ≤ Real.exp (K * u ^ β) := by
    have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hterm := Finset.single_le_sum (f := fun i => (K * u ^ β) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    exact hterm.trans hsum
  have hpow : (K * u ^ β) ^ n = K ^ n * u ^ ((n : ℝ) * β) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ β) n, ← Real.rpow_mul hu0.le, mul_comm β (n : ℝ)]
  have hu2 : u ^ (2 : ℝ) ≤ u ^ ((n : ℝ) * β) :=
    Real.rpow_le_rpow_of_exponent_le hu1 hnβ
  have hfac : (m : ℝ) + 2 ≤ (K ^ n / (n.factorial : ℝ)) * u := by
    have h2 : ((m : ℝ) + 2) / (K ^ n / (n.factorial : ℝ)) ≤ u := le_trans (le_max_right _ _) hu
    have h3 := (div_le_iff₀ hKn_pos).mp h2
    linarith
  calc (m : ℝ) * u + 2
      ≤ ((m : ℝ) + 2) * u := by nlinarith
    _ ≤ ((K ^ n / (n.factorial : ℝ)) * u) * u := mul_le_mul_of_nonneg_right hfac hu0.le
    _ = (K ^ n / (n.factorial : ℝ)) * u ^ (2 : ℝ) := by
        rw [Real.rpow_two]; ring
    _ ≤ (K ^ n / (n.factorial : ℝ)) * u ^ ((n : ℝ) * β) :=
        mul_le_mul_of_nonneg_left hu2 hKn_pos.le
    _ = (K * u ^ β) ^ n / (n.factorial : ℝ) := by rw [hpow]; ring
    _ ≤ Real.exp (K * u ^ β) := hexp

lemma eliminate_descent {X : Type*} (u : X → ℝ) (P : X → Prop)
    (hu : ∀ x, 0 ≤ u x)
    (decrease : ∀ x, P x → ∃ y, P y ∧ u y + 1 ≤ u x) :
    ∀ x, ¬ P x := by
  suffices H : ∀ n : ℕ, ∀ x, P x → ⌊u x⌋₊ = n → False from
    fun x hx => H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx he
    obtain ⟨y, hy, hdrop⟩ := decrease x hx
    have hlt : ⌊u y⌋₊ < ⌊u x⌋₊ := (Nat.floor_lt (hu y)).mpr (by
      linarith [Nat.lt_floor_add_one (u x)])
    exact ih _ (by simpa only [he] using hlt) y hy rfl

lemma eventually_budget_six (β K R : ℝ) (hβ : β < 1) :
    ∀ᶠ t : ℝ in atTop, 2 ≤ t ∧ K * (6 * t) ^ β + R ≤ t := by
  have hlim : Tendsto (fun t : ℝ => (K * (6 : ℝ) ^ β) * t ^ (β - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).const_mul (K * (6 : ℝ) ^ β)
  filter_upwards [eventually_ge_atTop (max 2 (2 * R)),
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht hs
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hR : R ≤ t / 2 := by linarith [(le_max_right 2 (2 * R)).trans ht]
  refine ⟨ht2, ?_⟩
  have he : t ^ (β - 1) * t = t ^ β := by
    calc t ^ (β - 1) * t = t ^ (β - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ β := by rw [← Real.rpow_add ht0]; congr 1; ring
  have hm : K * (6 * t) ^ β = ((K * (6 : ℝ) ^ β) * t ^ (β - 1)) * t := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) ht0.le]
    rw [mul_assoc (K * (6 : ℝ) ^ β), he, ← mul_assoc]
  rw [hm]
  linarith [mul_le_mul_of_nonneg_right hs.le ht0.le]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2 m hm ⟨C, hC, hP_ih⟩
  obtain ⟨ν, γ, c, B, K₀, C₀, T, hγ0, hγν, hν1, hc, hB, hK₀, hC₀, hT2, hstep⟩ := h1 m hm
  set β : ℝ := 1 - (ν - γ) / 2 with hβdef
  have hβ0 : 0 < β := by rw [hβdef]; linarith
  have hβ1 : β < 1 := by rw [hβdef]; linarith
  set K : ℝ := max K₀ 1 with hKdef
  have hK₀_le : K₀ ≤ K := le_max_left _ _
  have hK1_le : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  have hν0 : 0 < ν := by linarith
  have hE1 : ∀ᶠ u : ℝ in atTop, c * u ^ ν + 2 ≤ u := by
    filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ν)).eventually_ge_atTop (2 * c),
      eventually_ge_atTop (4 : ℝ)] with u hu1 hu4
    have hu0 : 0 < u := by linarith
    have he : u ^ ν * u ^ (1 - ν) = u := by
      rw [← Real.rpow_add hu0, show ν + (1 - ν) = 1 by ring, Real.rpow_one]
    have h2c : c * u ^ ν * 2 ≤ u := by
      calc c * u ^ ν * 2 = u ^ ν * (2 * c) := by ring
        _ ≤ u ^ ν * u ^ (1 - ν) := mul_le_mul_of_nonneg_left hu1 (Real.rpow_nonneg hu0.le ν)
        _ = u := he
    linarith
  have hE2 : ∀ᶠ u : ℝ in atTop, 2 * Real.log 4 + 2 ≤ c * u ^ ν := by
    filter_upwards [(tendsto_rpow_atTop hν0).eventually_ge_atTop ((2 * Real.log 4 + 2) / c)] with u hu
    have := (div_le_iff₀ hc).mp hu
    linarith
  have hE3 : ∀ᶠ u : ℝ in atTop, 5 * B * u ^ γ + Real.log 4 ≤ c * u ^ ν := by
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < ν - γ)).eventually_ge_atTop
      ((5 * B + Real.log 4) / c), eventually_ge_atTop (1 : ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have h1 : 1 ≤ u ^ γ := Real.one_le_rpow hu1 hγ0
    have h2 : 5 * B + Real.log 4 ≤ c * u ^ (ν - γ) := by
      have := (div_le_iff₀ hc).mp hu
      linarith
    have he : u ^ (ν - γ) * u ^ γ = u ^ ν := by
      rw [← Real.rpow_add hu0, sub_add_cancel]
    calc 5 * B * u ^ γ + Real.log 4
        ≤ 5 * B * u ^ γ + Real.log 4 * u ^ γ := by nlinarith
      _ = (5 * B + Real.log 4) * u ^ γ := by ring
      _ ≤ (c * u ^ (ν - γ)) * u ^ γ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = c * u ^ ν := by rw [mul_assoc, he]
  have hE4 : ∀ᶠ u : ℝ in atTop, B * u ^ γ ≤ K * β * (c / 2) * u ^ ((ν + γ) / 2) := by
    have hcoef : 0 < K * β * (c / 2) := by positivity
    filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (ν - γ) / 2)).eventually_ge_atTop
      (B / (K * β * (c / 2))), eventually_ge_atTop (1 : ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have h1 : B ≤ K * β * (c / 2) * u ^ ((ν - γ) / 2) := by
      have := (div_le_iff₀ hcoef).mp hu
      linarith
    have he : u ^ ((ν - γ) / 2) * u ^ γ = u ^ ((ν + γ) / 2) := by
      rw [← Real.rpow_add hu0]
      congr 1
      ring
    calc B * u ^ γ
        ≤ (K * β * (c / 2) * u ^ ((ν - γ) / 2)) * u ^ γ :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu0.le γ)
      _ = K * β * (c / 2) * u ^ ((ν + γ) / 2) := by rw [mul_assoc, he]
  have hE5 := exp_rpow_dominates_linear m hK_pos hβ0
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max T 3)).and (hE1.and (hE2.and (hE3.and (hE4.and hE5)))))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP_ih
  obtain ⟨Q, hQ⟩ := h2 m hm T₁
  let N₀ : ℕ := max P₀ (m + 20)
  let R : ℝ := max (max (max C₀ Q) 1) (Real.log (Real.log (N₀ : ℝ)) + 1)
  have hC₀_le_R : C₀ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hQ_le_R : Q ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have h1_le_R : 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN₀_le_R : Real.log (Real.log (N₀ : ℝ)) + 1 ≤ R := le_max_right _ _
  let X := Σ p : ℕ, Finset (ZMod p)
  let uVal : X → ℝ := fun x => max 2 (Real.log (2 * (x.1 : ℝ) / (x.2.card : ℝ)))
  let Admissible : X → Prop := fun x =>
    x.1.Prime ∧ (0 : ZMod x.1) ∈ x.2 ∧
    (¬ ∃ d : ZMod x.1, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod x.1) * d ∈ x.2) ∧
    (¬ ∃ a d : ZMod x.1, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod x.1) * d ∈ x.2) ∧
    2 * C * (x.1 : ℝ) / Real.log (x.1 : ℝ) ^ 5 < (x.2.card : ℝ) ∧
    K * (uVal x) ^ β + R ≤ Real.log (Real.log (x.1 : ℝ))
  have hu_nonneg : ∀ x : X, 0 ≤ uVal x := fun x =>
    le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_left _ _)
  have hdecrease : ∀ x : X, Admissible x → ∃ y : X, Admissible y ∧ uVal y + 1 ≤ uVal x := by
    rintro ⟨p, E⟩ ⟨hprime, h0, hray, hfree, hcard_big, hbudget⟩
    have : Fact p.Prime := ⟨hprime⟩
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let u : ℝ := uVal ⟨p, E⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.one_lt
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
    have hE_pos : 0 < E.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hE_posR : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE_pos
    have hα_pos : 0 < α := div_pos hE_posR hp_pos
    have hu2 : 2 ≤ u := le_max_left _ _
    have hu0 : 0 < u := by linarith
    have hKuβ_pos : 0 < K * u ^ β := mul_pos hK_pos (Real.rpow_pos_of_pos hu0 β)
    have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := by
      have : 25 ≤ N₀ := le_trans (by omega) (le_max_right P₀ (m + 20))
      exact_mod_cast (show 1 < N₀ by omega)
    have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
    have hll_N₀_lt : Real.log (Real.log (N₀ : ℝ)) < Real.log (Real.log (p : ℝ)) := by linarith
    have hlog_N₀_lt : Real.log (N₀ : ℝ) < Real.log (p : ℝ) :=
      (Real.log_lt_log_iff hlogN₀_pos hlogp_pos).mp hll_N₀_lt
    have hN₀_lt_pR : (N₀ : ℝ) < (p : ℝ) :=
      (Real.log_lt_log_iff (by linarith) hp_pos).mp hlog_N₀_lt
    have hN₀_lt_p : N₀ < p := by exact_mod_cast hN₀_lt_pR
    have hP₀_le_p : P₀ ≤ p := le_trans (le_max_left P₀ (m + 20)) hN₀_lt_p.le
    have hm_lt_p : m < p := by
      have : m + 20 ≤ N₀ := le_max_right P₀ (m + 20)
      omega
    have hT₁_lt_u : T₁ < u := by
      by_contra! hu_le
      have hlt := hQ p E h0 hray hfree hu_le
      linarith
    obtain ⟨hu_maxT, hc1, hc2, hc3, hc4, hc5⟩ := hT₁ u hT₁_lt_u.le
    have hT_lt_u : T < u := by
      have h3 : T ≤ T₁ := le_trans (le_max_left T 3) (hT₁ T₁ le_rfl).1
      linarith
    have hmAP : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m → a + (i : ZMod p) * d ∈ E := by
      by_contra hno_m
      have hle := hP₀ p hP₀_le_p hprime E hno_m
      have hpos : 0 < C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by positivity
      have : 2 * C * (p : ℝ) / Real.log (p : ℝ) ^ 5 =
          2 * (C * (p : ℝ) / Real.log (p : ℝ) ^ 5) := by ring
      linarith
    have hbig : 2 ≤ (p : ℝ) * α ^ m := by
      have hlog_le_u : Real.log (2 * (p : ℝ) / (E.card : ℝ)) ≤ u := le_max_right _ _
      have hratio_le : 2 * (p : ℝ) / (E.card : ℝ) ≤ Real.exp u :=
        (Real.log_le_iff_le_exp (div_pos (by positivity) hE_posR)).mp hlog_le_u
      have hα_ge : Real.exp (-u) ≤ α := by
        rw [Real.exp_neg]
        have h1 : 1 / α ≤ Real.exp u := by
          have : 1 / α ≤ 2 * (p : ℝ) / (E.card : ℝ) := by
            dsimp only [α]
            rw [one_div_div]
            have : (p : ℝ) / (E.card : ℝ) ≤ 2 * (p : ℝ) / (E.card : ℝ) := by
              rw [div_le_div_iff_of_pos_right hE_posR]
              linarith
            exact this
          exact this.trans hratio_le
        have h2 := (inv_le_comm₀ hα_pos (Real.exp_pos u)).mp (by simpa [one_div] using h1)
        exact h2
      have hαm_ge : Real.exp (-((m : ℝ) * u)) ≤ α ^ m := by
        have h1 : (Real.exp (-u)) ^ m ≤ α ^ m :=
          pow_le_pow_left₀ (Real.exp_pos _).le hα_ge m
        rw [← Real.exp_nat_mul] at h1
        simpa [mul_neg] using h1
      have hKuβ_le_ll : K * u ^ β ≤ Real.log (Real.log (p : ℝ)) := by linarith
      have hexp_le_logp : Real.exp (K * u ^ β) ≤ Real.log (p : ℝ) :=
        (Real.le_log_iff_exp_le hlogp_pos).mp hKuβ_le_ll
      have hlin_le_logp : (m : ℝ) * u + 2 ≤ Real.log (p : ℝ) := hc5.trans hexp_le_logp
      have hexp_le_p : Real.exp ((m : ℝ) * u + 2) ≤ (p : ℝ) :=
        (Real.le_log_iff_exp_le hp_pos).mp hlin_le_logp
      have h2_le_exp2 : (2 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ)
        linarith
      have h2exp_le_p : 2 * Real.exp ((m : ℝ) * u) ≤ (p : ℝ) := by
        calc 2 * Real.exp ((m : ℝ) * u)
            ≤ Real.exp 2 * Real.exp ((m : ℝ) * u) :=
              mul_le_mul_of_nonneg_right h2_le_exp2 (Real.exp_pos _).le
          _ = Real.exp ((m : ℝ) * u + 2) := by rw [← Real.exp_add]; ring_nf
          _ ≤ (p : ℝ) := hexp_le_p
      calc (2 : ℝ) = (2 * Real.exp ((m : ℝ) * u)) * Real.exp (-((m : ℝ) * u)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (p : ℝ) * α ^ m :=
            mul_le_mul h2exp_le_p hαm_ge (Real.exp_pos _).le hp_pos.le
    have hcube := apFree_cube_sum_lower_bound hm hm_lt_p E hfree hbig
    have hbudget₀ : K₀ * u ^ β + C₀ ≤ Real.log (Real.log (p : ℝ)) := by
      have h1 : K₀ * u ^ β ≤ K * u ^ β :=
        mul_le_mul_of_nonneg_right hK₀_le (Real.rpow_nonneg hu0.le β)
      linarith
    obtain ⟨a, q, M, hq, hM2, hMp, hll_M, hdens_M⟩ :=
      hstep p hm_lt_p E h0 hray hfree hmAP hT_lt_u hbudget₀ hcube
    let U : Finset ℕ := (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * q ∈ E)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hU_posR : (0 : ℝ) < (U.card : ℝ) := by
      have h1 : 0 < Real.exp (c * u ^ ν) * α := mul_pos (Real.exp_pos _) hα_pos
      have h2 : 0 < (U.card : ℝ) / (M : ℝ) := lt_of_lt_of_le h1 hdens_M
      exact (div_pos_iff_of_pos_right hM_pos).mp h2
    have hUne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hU_posR)
    obtain ⟨p', hp'prime, h2M_lt_p', hp'_le_4M, E', hE'card, h0', hray', hfree'⟩ :=
      prime_subprogression_reembed hm hM2 hMp hfree hq hUne
    have hp'_pos : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'prime.pos
    have hp'_gt1 : (1 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'prime.one_lt
    have hlogp'_pos : 0 < Real.log (p' : ℝ) := Real.log_pos hp'_gt1
    have hE'_posR : (0 : ℝ) < (E'.card : ℝ) := by rw [hE'card]; exact hU_posR
    let α' : ℝ := (E'.card : ℝ) / (p' : ℝ)
    let u' : ℝ := uVal ⟨p', E'⟩
    have hα'_ge : Real.exp (c * u ^ ν) / 4 * α ≤ α' := by
      have hp'4M : (p' : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hp'_le_4M
      have hdiv : (U.card : ℝ) / (4 * (M : ℝ)) ≤ (E'.card : ℝ) / (p' : ℝ) := by
        rw [hE'card]
        exact div_le_div_of_nonneg_left hU_posR.le hp'_pos hp'4M
      calc Real.exp (c * u ^ ν) / 4 * α
          = (Real.exp (c * u ^ ν) * α) / 4 := by ring
        _ ≤ ((U.card : ℝ) / (M : ℝ)) / 4 := div_le_div_of_nonneg_right hdens_M (by norm_num)
        _ = (U.card : ℝ) / (4 * (M : ℝ)) := by rw [div_div, mul_comm (M : ℝ) 4]
        _ ≤ α' := hdiv
    have hll_p' : Real.log (Real.log (p : ℝ)) - B * u ^ γ ≤ Real.log (Real.log (p' : ℝ)) := by
      have h2M_gt1 : (1 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * M)
      have hlog2M_pos : 0 < Real.log ((2 * M : ℕ) : ℝ) := Real.log_pos h2M_gt1
      have hlog_le : Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log (p' : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2M_lt_p'.le)
      have hll_le : Real.log (Real.log ((2 * M : ℕ) : ℝ)) ≤ Real.log (Real.log (p' : ℝ)) :=
        Real.log_le_log hlog2M_pos hlog_le
      exact hll_M.trans hll_le
    have hu'_le_drop : u' ≤ u - (c / 2) * u ^ ν := by
      have hratio' : 2 * (p' : ℝ) / (E'.card : ℝ) ≤
          4 * Real.exp (-(c * u ^ ν)) * (2 * (p : ℝ) / (E.card : ℝ)) := by
        rw [div_le_iff₀ hE'_posR]
        have hmul := mul_le_mul_of_nonneg_right hα'_ge hp'_pos.le
        have hR : α' * (p' : ℝ) = (E'.card : ℝ) := div_mul_cancel₀ _ hp'_pos.ne'
        rw [hR] at hmul
        have hfac_nonneg : 0 ≤ 4 * Real.exp (-(c * u ^ ν)) * (2 * (p : ℝ) / (E.card : ℝ)) :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
            (div_nonneg (mul_nonneg (by norm_num) hp_pos.le) hE_posR.le)
        have hmul2 := mul_le_mul_of_nonneg_left hmul hfac_nonneg
        have hcancel : 4 * Real.exp (-(c * u ^ ν)) * (2 * (p : ℝ) / (E.card : ℝ)) *
            (Real.exp (c * u ^ ν) / 4 * α * (p' : ℝ)) = 2 * (p' : ℝ) := by
          dsimp only [α]
          have he : Real.exp (-(c * u ^ ν)) * Real.exp (c * u ^ ν) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc 4 * Real.exp (-(c * u ^ ν)) * (2 * (p : ℝ) / (E.card : ℝ)) *
                (Real.exp (c * u ^ ν) / 4 * ((E.card : ℝ) / (p : ℝ)) * (p' : ℝ))
              = (Real.exp (-(c * u ^ ν)) * Real.exp (c * u ^ ν)) *
                  ((p : ℝ) / (p : ℝ)) * ((E.card : ℝ) / (E.card : ℝ)) * (2 * (p' : ℝ)) := by ring
            _ = 2 * (p' : ℝ) := by rw [he, div_self hp_pos.ne', div_self hE_posR.ne']; ring
        linarith
      have hlog' : Real.log (2 * (p' : ℝ) / (E'.card : ℝ)) ≤
          Real.log 4 - c * u ^ ν + Real.log (2 * (p : ℝ) / (E.card : ℝ)) := by
        have h1 := Real.log_le_log (div_pos (mul_pos (by norm_num) hp'_pos) hE'_posR) hratio'
        rw [Real.log_mul (ne_of_gt (mul_pos (by norm_num) (Real.exp_pos _)))
            (ne_of_gt (div_pos (mul_pos (by norm_num) hp_pos) hE_posR)),
          Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
        linarith
      have hlog_le_u : Real.log (2 * (p : ℝ) / (E.card : ℝ)) ≤ u := le_max_right _ _
      exact max_le (by linarith) (by linarith)
    have hdrop1 : u' + 1 ≤ u := by
      have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    have hbudget' : K * u' ^ β + R ≤ Real.log (Real.log (p' : ℝ)) := by
      set δ : ℝ := (c / 2) * u ^ ν with hδdef
      have hδ0 : 0 ≤ δ := by positivity
      have hδu : δ ≤ u := by linarith
      have hu'0 : 0 ≤ u' := hu_nonneg ⟨p', E'⟩
      have hconc := concave_drop hu0 hδ0 hδu hβ0.le hβ1.le
      have hrpow_le : u' ^ β ≤ (u - δ) ^ β := Real.rpow_le_rpow hu'0 hu'_le_drop hβ0.le
      have hexp_u : u ^ (β - 1) * u ^ ν = u ^ ((ν + γ) / 2) := by
        rw [← Real.rpow_add hu0]
        congr 1
        rw [hβdef]
        ring
      have hdrop_term : K * (β * u ^ (β - 1) * δ) = K * β * (c / 2) * u ^ ((ν + γ) / 2) := by
        rw [hδdef]
        calc K * (β * u ^ (β - 1) * ((c / 2) * u ^ ν))
            = K * β * (c / 2) * (u ^ (β - 1) * u ^ ν) := by ring
          _ = K * β * (c / 2) * u ^ ((ν + γ) / 2) := by rw [hexp_u]
      have hKu' : K * u' ^ β ≤ K * u ^ β - B * u ^ γ := by
        have h1 : K * u' ^ β ≤ K * (u ^ β - β * u ^ (β - 1) * δ) :=
          mul_le_mul_of_nonneg_left (hrpow_le.trans hconc) hK_pos.le
        linarith [h1, hdrop_term, hc4]
      linarith
    have hcard_big' : 2 * C * (p' : ℝ) / Real.log (p' : ℝ) ^ 5 < (E'.card : ℝ) := by
      have hlogp'_ge : Real.log (p : ℝ) * Real.exp (-(B * u ^ γ)) ≤ Real.log (p' : ℝ) := by
        have h1 : Real.log (Real.log (p : ℝ) * Real.exp (-(B * u ^ γ))) ≤
            Real.log (Real.log (p' : ℝ)) := by
          rw [Real.log_mul hlogp_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
          linarith
        exact (Real.log_le_log_iff (mul_pos hlogp_pos (Real.exp_pos _)) hlogp'_pos).mp h1
      have hlogp'5 : Real.log (p : ℝ) ^ 5 * Real.exp (-(5 * B * u ^ γ)) ≤ Real.log (p' : ℝ) ^ 5 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlogp'_ge 5
        rw [mul_pow, ← Real.exp_nat_mul] at h1
        simpa [mul_neg, mul_assoc] using h1
      have hfactor_ge1 : (1 : ℝ) ≤ (Real.exp (c * u ^ ν) / 4) * Real.exp (-(5 * B * u ^ γ)) := by
        have h4 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        rw [h4, ← Real.exp_sub, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hαlog5 : 2 * C < α * Real.log (p : ℝ) ^ 5 := by
        have h1 := (div_lt_iff₀ (pow_pos hlogp_pos 5)).mp hcard_big
        have h2 : (E.card : ℝ) * Real.log (p : ℝ) ^ 5 =
            (p : ℝ) * (α * Real.log (p : ℝ) ^ 5) := by
          dsimp only [α]
          rw [← mul_assoc, mul_div_cancel₀ _ hp_pos.ne']
        have h3 : (p : ℝ) * (2 * C) < (p : ℝ) * (α * Real.log (p : ℝ) ^ 5) := by linarith
        exact lt_of_mul_lt_mul_left h3 hp_pos.le
      have hα'log5 : 2 * C < α' * Real.log (p' : ℝ) ^ 5 := by
        calc 2 * C < α * Real.log (p : ℝ) ^ 5 := hαlog5
          _ = 1 * (α * Real.log (p : ℝ) ^ 5) := (one_mul _).symm
          _ ≤ ((Real.exp (c * u ^ ν) / 4) * Real.exp (-(5 * B * u ^ γ))) *
                (α * Real.log (p : ℝ) ^ 5) :=
              mul_le_mul_of_nonneg_right hfactor_ge1 (mul_nonneg hα_pos.le (pow_nonneg hlogp_pos.le 5))
          _ = (Real.exp (c * u ^ ν) / 4 * α) *
                (Real.log (p : ℝ) ^ 5 * Real.exp (-(5 * B * u ^ γ))) := by ring
          _ ≤ α' * Real.log (p' : ℝ) ^ 5 :=
              mul_le_mul hα'_ge hlogp'5
                (mul_nonneg (pow_nonneg hlogp_pos.le 5) (Real.exp_pos _).le)
                (div_nonneg hE'_posR.le hp'_pos.le)
      rw [div_lt_iff₀ (pow_pos hlogp'_pos 5)]
      have hmul := mul_lt_mul_of_pos_left hα'log5 hp'_pos
      have heq : (p' : ℝ) * (α' * Real.log (p' : ℝ) ^ 5) =
          (E'.card : ℝ) * Real.log (p' : ℝ) ^ 5 := by
        dsimp only [α']
        rw [← mul_assoc, mul_div_cancel₀ _ hp'_pos.ne']
      linarith
    exact ⟨⟨p', E'⟩, ⟨hp'prime, h0', hray', hfree', hcard_big', hbudget'⟩, hdrop1⟩
  have hno_adm : ∀ x : X, ¬ Admissible x := eliminate_descent uVal Admissible hu_nonneg hdecrease
  refine ⟨2 * C, by linarith, ?_⟩
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually (eventually_gt_atTop 0),
    hloglog.eventually (eventually_budget_six β K R hβ1),
    hloglog.eventually (eventually_ge_atTop (|Real.log C|))] with p hp2 hlogp hbud hlogC
  intro hprime E h0 hray hfree
  by_contra! hcard_big
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
  have hE_posR : (0 : ℝ) < (E.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hratio : 2 * (p : ℝ) / (E.card : ℝ) ≤ Real.log (p : ℝ) ^ 5 / C := by
    have h1 := (div_lt_iff₀ (pow_pos hlogp 5)).mp hcard_big
    rw [div_le_div_iff₀ hE_posR hC]
    linarith
  have hlog_u : Real.log (2 * (p : ℝ) / (E.card : ℝ)) ≤ 6 * Real.log (Real.log (p : ℝ)) := by
    have h1 := Real.log_le_log (div_pos (by positivity) hE_posR) hratio
    rw [Real.log_div (pow_ne_zero 5 hlogp.ne') hC.ne', Real.log_pow] at h1
    push_cast at h1
    have h2 : -Real.log C ≤ |Real.log C| := neg_le_abs _
    linarith
  have hu_le : uVal ⟨p, E⟩ ≤ 6 * Real.log (Real.log (p : ℝ)) :=
    max_le (by linarith [hbud.1]) hlog_u
  have hbudget : K * (uVal ⟨p, E⟩) ^ β + R ≤ Real.log (Real.log (p : ℝ)) := by
    have h1 : (uVal ⟨p, E⟩) ^ β ≤ (6 * Real.log (Real.log (p : ℝ))) ^ β :=
      Real.rpow_le_rpow (hu_nonneg _) hu_le hβ0.le
    have h2 : K * (uVal ⟨p, E⟩) ^ β ≤ K * (6 * Real.log (Real.log (p : ℝ))) ^ β :=
      mul_le_mul_of_nonneg_left h1 hK_pos.le
    linarith [hbud.2]
  exact hno_adm ⟨p, E⟩ ⟨hprime, h0, hray, hfree, hcard_big, hbudget⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R1
