import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1
-- Credit: @hambone230

/-!
# Gowers Norm Increment Reduction for Quasipolynomial Szemeredi (k >= 4)

Reduces the interval-uniform quantitative Szemeredi theorem for `k >= 4` (`H1` of
`R2.H2.R3`) to a single-step polylogarithmic Gowers `U^(k-1)` density-increment
statement on prime cyclic groups `ZMod p` with `p in (kN, 2kN]`, split into
`k = 4` (`H1`) and `k >= 5` (`H2`).

Inside `main`, we prove:
1. Bertrand-prime Freiman embedding (`no_wrap_kAP`) and disjoint `k`-block
   density upper bound (`card_le_of_ap_free`).
2. Generalized von Neumann inequality over `ZMod p` (`gvn_aux`) via iterated
   Cauchy-Schwarz (`sum_pow_two_pow_le`).
3. Telescoping progression-count lower bound (`gowers_large_of_ap_free`) showing
   every `k`-AP-free subset forces large Gowers `U^(k-1)` uniformity norm.
4. Affine pullback invariance (`pullback_ap_free`) and polylogarithmic density
   increment iteration (`iterate_increment`, `ap_of_increment_step`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2

open Finset Real

def H1 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card → 8 * A.card ≤ 7 * N →
      Nat.Prime p → 4 * N < p → p ≤ 8 * N →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (((A.card : ℝ) / (N : ℝ)) ^ 4 / (128 * (4 : ℝ) ^ 4)) ^ 8 * (p : ℝ) ^ 4 ≤
        ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ ω : Fin 3 → Bool,
          ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            ((A.card : ℝ) / (N : ℝ)) *
              (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card → 2 * k * A.card ≤ (2 * k - 1) * N →
        Nat.Prime p → k * N < p → p ≤ 2 * k * N →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (((A.card : ℝ) / (N : ℝ)) ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
          ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
            ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

lemma sum_pow_two_pow_le {ι : Type*} [Fintype ι] :
    ∀ (s : ℕ) (g : ι → ℝ),
      (∑ i : ι, g i) ^ (2 ^ s) ≤
        (Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (g i) ^ (2 ^ s)
  | 0, g => by simp
  | 1, g => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    simpa using hcs
  | s + 2, g => by
    have ih := sum_pow_two_pow_le (s + 1) g
    have hpow_nn : 0 ≤ (∑ i : ι, g i) ^ (2 ^ (s + 1)) := by
      rw [show (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s by ring, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    have hstep :
        ((∑ i : ι, g i) ^ (2 ^ (s + 1))) ^ 2 ≤
          ((Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ i : ι, (g i) ^ (2 ^ (s + 1))) ^ 2 :=
      pow_le_pow_left₀ hpow_nn ih 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ => (1 : ℝ)) (fun i => (g i) ^ (2 ^ (s + 1)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hexp_lhs : ((∑ i : ι, g i) ^ (2 ^ (s + 1))) ^ 2 = (∑ i : ι, g i) ^ (2 ^ (s + 2)) := by
      rw [← pow_mul, show 2 ^ (s + 1) * 2 = 2 ^ (s + 2) by ring]
    have hexp_term : ∀ i : ι, ((g i) ^ (2 ^ (s + 1))) ^ 2 = (g i) ^ (2 ^ (s + 2)) := fun i => by
      rw [← pow_mul, show 2 ^ (s + 1) * 2 = 2 ^ (s + 2) by ring]
    simp_rw [hexp_term] at hcs
    have hcard_nn : 0 ≤ (Fintype.card ι : ℝ) ^ (2 * (2 ^ (s + 1) - 1)) := by positivity
    have h2ge1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ 2 (by omega)
    have hexp_card : 2 * (2 ^ (s + 1) - 1) + 1 = 2 ^ (s + 2) - 1 := by
      have : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
      omega
    calc
      (∑ i : ι, g i) ^ (2 ^ (s + 2))
          = ((∑ i : ι, g i) ^ (2 ^ (s + 1))) ^ 2 := hexp_lhs.symm
      _ ≤ ((Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) *
            ∑ i : ι, (g i) ^ (2 ^ (s + 1))) ^ 2 := hstep
      _ = (Fintype.card ι : ℝ) ^ (2 * (2 ^ (s + 1) - 1)) *
            (∑ i : ι, (g i) ^ (2 ^ (s + 1))) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm _ 2]
      _ ≤ (Fintype.card ι : ℝ) ^ (2 * (2 ^ (s + 1) - 1)) *
            ((Fintype.card ι : ℝ) * ∑ i : ι, (g i) ^ (2 ^ (s + 2))) :=
          mul_le_mul_of_nonneg_left hcs hcard_nn
      _ = (Fintype.card ι : ℝ) ^ (2 * (2 ^ (s + 1) - 1) + 1) *
            ∑ i : ι, (g i) ^ (2 ^ (s + 2)) := by rw [pow_succ]; ring
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (s + 2) - 1) *
            ∑ i : ι, (g i) ^ (2 ^ (s + 2)) := by rw [hexp_card]

lemma gvn_aux {p : ℕ} [Fact p.Prime] :
    ∀ (s : ℕ) (c : Fin (s + 1) → ZMod p) (hc : Function.Injective c)
      (f : Fin (s + 1) → ZMod p → ℝ)
      (hf : ∀ j : Fin (s + 1), j ≠ 0 → ∀ x : ZMod p, |f j x| ≤ 1),
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 1), f j (x + c j * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 * 2 ^ s - (s + 1)) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool, f 0 (x + ∑ m : Fin s, if ω m then h m else 0)
  | 0, c, _, f, _ => by
    simp only [pow_zero, pow_one, mul_one, zero_add]
    have hshift :
        ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin 1, f j (x + c j * d) =
          (p : ℝ) * ∑ x : ZMod p, f 0 x := by
      rw [Finset.sum_comm]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∏ j : Fin 1, f j (x + c j * d)
            = ∑ d : ZMod p, ∑ x : ZMod p, f 0 (x + c 0 * d) := by simp
        _ = ∑ _d : ZMod p, ∑ x : ZMod p, f 0 x := by
            refine Finset.sum_congr rfl fun d _ => ?_
            exact Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ (f 0) (fun _ => rfl)
        _ = (p : ℝ) * ∑ x : ZMod p, f 0 x := by simp [ZMod.card]
    rw [hshift]
    simp [Finset.sum_const]
  | s + 1, c, hc, f, hf => by
    let cLast := c (Fin.last (s + 1))
    let c' : Fin (s + 1) → ZMod p := fun i => c i.castSucc - cLast
    have hc' : Function.Injective c' := by
      intro i₁ i₂ h
      dsimp [c'] at h
      exact Fin.castSucc_injective _ (hc (by rw [← sub_add_cancel (c i₁.castSucc) cLast, h, sub_add_cancel]))
    have hc'0 : c' 0 ≠ 0 := by
      intro h0
      have h1 : c (0 : Fin (s + 1)).castSucc = c (Fin.last (s + 1)) := sub_eq_zero.mp h0
      have h2 := congrArg Fin.val (hc h1)
      simp at h2
    have hS :
        ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 2), f j (x + c j * d) =
          ∑ u : ZMod p, f (Fin.last (s + 1)) u *
            ∑ d : ZMod p, ∏ i : Fin (s + 1), f i.castSucc (u + c' i * d) := by
      rw [Finset.sum_comm]
      have h1 :
          ∑ d : ZMod p, ∑ x : ZMod p, ∏ j : Fin (s + 2), f j (x + c j * d) =
            ∑ d : ZMod p, ∑ u : ZMod p,
              f (Fin.last (s + 1)) u *
                ∏ i : Fin (s + 1), f i.castSucc (u + c' i * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Fintype.sum_equiv (Equiv.addRight (cLast * d)) _ _ fun x => ?_
        rw [Equiv.coe_addRight, Fin.prod_univ_castSucc, mul_comm]
        refine congrArg (f (Fin.last (s + 1)) (x + cLast * d) * ·) ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        dsimp [c', cLast]
        ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
      (fun u => f (Fin.last (s + 1)) u)
      (fun u => ∑ d : ZMod p, ∏ i : Fin (s + 1), f i.castSucc (u + c' i * d))
    rw [← hS] at hcs
    have hflast : ∀ u : ZMod p, f (Fin.last (s + 1)) u ^ 2 ≤ 1 := fun u => by
      have hne : Fin.last (s + 1) ≠ (0 : Fin (s + 2)) := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have h1 := (abs_le).mp (hf _ hne u)
      nlinarith [h1.1, h1.2]
    have hsum_flast : ∑ u : ZMod p, f (Fin.last (s + 1)) u ^ 2 ≤ (p : ℝ) := by
      calc
        ∑ u : ZMod p, f (Fin.last (s + 1)) u ^ 2 ≤ ∑ _u : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => hflast u
        _ = (p : ℝ) := by simp [ZMod.card]
    let g : ZMod p → Fin (s + 1) → ZMod p → ℝ :=
      fun h₀ i y => f i.castSucc y * f i.castSucc (y + c' i * h₀)
    let T : ZMod p → ℝ :=
      fun h₀ => ∑ u : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), g h₀ i (u + c' i * d)
    have hsq_expand :
        ∑ u : ZMod p, (∑ d : ZMod p, ∏ i : Fin (s + 1), f i.castSucc (u + c' i * d)) ^ 2 =
          ∑ h₀ : ZMod p, T h₀ := by
      have hinner : ∀ u : ZMod p,
          (∑ d : ZMod p, ∏ i : Fin (s + 1), f i.castSucc (u + c' i * d)) ^ 2 =
            ∑ h₀ : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), g h₀ i (u + c' i * d) := by
        intro u
        rw [sq, Finset.sum_mul]
        have hswap :
            ∑ d : ZMod p, (∏ i : Fin (s + 1), f i.castSucc (u + c' i * d)) *
                ∑ d₂ : ZMod p, ∏ i : Fin (s + 1), f i.castSucc (u + c' i * d₂) =
              ∑ d : ZMod p, ∑ h₀ : ZMod p, ∏ i : Fin (s + 1), g h₀ i (u + c' i * d) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun h₀ => ?_).symm
          dsimp [g]
          rw [Finset.prod_mul_distrib]
          refine congrArg ((∏ i : Fin (s + 1), f i.castSucc (u + c' i * d)) * ·) ?_
          refine Finset.prod_congr rfl fun i _ => ?_
          exact congrArg (f i.castSucc) (by ring)
        rw [hswap, Finset.sum_comm]
      simp_rw [hinner]
      rw [Finset.sum_comm]
    have hT_sum_nn : 0 ≤ ∑ h₀ : ZMod p, T h₀ := by
      rw [← hsq_expand]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2 :
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 2), f j (x + c j * d)) ^ 2 ≤
          (p : ℝ) * ∑ h₀ : ZMod p, T h₀ := by
      rw [hsq_expand] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hsum_flast hT_sum_nn)
    have hpow_S2 :
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 2), f j (x + c j * d)) ^ (2 ^ (s + 1)) ≤
          (p : ℝ) ^ (2 ^ s) * (∑ h₀ : ZMod p, T h₀) ^ (2 ^ s) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg _) hS2 (2 ^ s)
      rw [← pow_mul, show 2 * 2 ^ s = 2 ^ (s + 1) by ring, mul_pow] at h1
      exact h1
    have hcs_T :
        (∑ h₀ : ZMod p, T h₀) ^ (2 ^ s) ≤
          (p : ℝ) ^ (2 ^ s - 1) * ∑ h₀ : ZMod p, T h₀ ^ (2 ^ s) := by
      have h := sum_pow_two_pow_le s T
      simpa [ZMod.card] using h
    have hih_T : ∀ h₀ : ZMod p,
        T h₀ ^ (2 ^ s) ≤
          (p : ℝ) ^ (2 * 2 ^ s - (s + 1)) *
            ∑ u : ZMod p, ∑ h : Fin s → ZMod p,
              ∏ ω : Fin s → Bool, g h₀ 0 (u + ∑ m : Fin s, if ω m then h m else 0) := by
      intro h₀
      refine gvn_aux s c' hc' (g h₀) ?_
      intro j hj y
      have hj' : j.castSucc ≠ (0 : Fin (s + 2)) := by
        intro heq
        apply hj
        ext
        simpa using congrArg Fin.val heq
      dsimp [g]
      rw [abs_mul]
      exact mul_le_one₀ (hf _ hj' _) (abs_nonneg _) (hf _ hj' _)
    let rhsInner : ZMod p → ZMod p → ℝ := fun u h_last =>
      ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
        f 0 (u + ∑ m : Fin s, if ω m then h m else 0) *
          f 0 (u + ∑ m : Fin s, if ω m then h m else 0 + h_last)
    have hsum_h0 :
        ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool, g h₀ 0 (u + ∑ m : Fin s, if ω m then h m else 0) =
          ∑ u : ZMod p, ∑ h_last : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f 0 (u + ∑ m : Fin s, if ω m then h m else 0) *
                f 0 (u + (∑ m : Fin s, if ω m then h m else 0) + h_last) := by
      have hmulLeft :
          ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ h : Fin s → ZMod p,
              ∏ ω : Fin s → Bool, g h₀ 0 (u + ∑ m : Fin s, if ω m then h m else 0) =
            ∑ h_last : ZMod p, ∑ u : ZMod p, ∑ h : Fin s → ZMod p,
              ∏ ω : Fin s → Bool,
                f 0 (u + ∑ m : Fin s, if ω m then h m else 0) *
                  f 0 (u + (∑ m : Fin s, if ω m then h m else 0) + h_last) := by
        refine Fintype.sum_equiv (Equiv.mulLeft₀ (c' 0) hc'0) _ _ fun h₀ => ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun h _ => ?_
        refine Finset.prod_congr rfl fun ω _ => ?_
        simp [g]
      rw [hmulLeft, Finset.sum_comm]
    let eZ : ZMod p × (Fin s → ZMod p) ≃ (Fin (s + 1) → ZMod p) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun h => (h 0, Fin.tail h)
        left_inv := fun ⟨a, b⟩ => by
          ext i
          · simp
          · simp [Fin.tail]
        right_inv := fun h => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [Fin.tail] }
    let eB : Bool × (Fin s → Bool) ≃ (Fin (s + 1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun ω => (ω 0, Fin.tail ω)
        left_inv := fun ⟨a, b⟩ => by
          ext i
          · simp
          · simp [Fin.tail]
        right_inv := fun ω => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [Fin.tail] }
    have hmerge :
        ∑ u : ZMod p, ∑ h_last : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f 0 (u + ∑ m : Fin s, if ω m then h m else 0) *
                f 0 (u + (∑ m : Fin s, if ω m then h m else 0) + h_last) =
          ∑ u : ZMod p, ∑ h' : Fin (s + 1) → ZMod p,
            ∏ ω' : Fin (s + 1) → Bool, f 0 (u + ∑ m : Fin (s + 1), if ω' m then h' m else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Fintype.sum_prod_type (f := fun q : ZMod p × (Fin s → ZMod p) =>
        ∏ ω : Fin s → Bool,
          f 0 (u + ∑ m : Fin s, if ω m then q.2 m else 0) *
            f 0 (u + (∑ m : Fin s, if ω m then q.2 m else 0) + q.1))]
      refine Fintype.sum_equiv eZ _ _ fun q => ?_
      have hprodB :
          ∏ ω' : Fin (s + 1) → Bool,
              f 0 (u + ∑ m : Fin (s + 1), if ω' m then Fin.cons q.1 q.2 m else 0) =
            ∏ bω : Bool × (Fin s → Bool),
              f 0 (u + ((if bω.1 then q.1 else 0) +
                ∑ m : Fin s, if bω.2 m then q.2 m else 0)) := by
        refine (Fintype.prod_equiv eB _ _ fun bω => ?_).symm
        congr 2
        rw [Fin.sum_univ_succ]
        simp [eB]
      have heZ : eZ q = Fin.cons q.1 q.2 := rfl
      rw [heZ, hprodB, Fintype.prod_prod_type, Fintype.prod_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      symm
      rw [mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      refine congrArg (f 0 (u + ∑ m : Fin s, if ω m then q.2 m else 0) * ·) ?_
      exact congrArg (f 0) (by ring)
    have hp_nn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hexp_s : s + 1 ≤ 2 * 2 ^ s := by
      clear * -
      induction s with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        omega
    have h1_le_2s : 1 ≤ 2 ^ s := Nat.one_le_pow _ 2 (by omega)
    have hexp_eq : 2 ^ s + (2 ^ s - 1) + (2 * 2 ^ s - (s + 1)) = 2 * 2 ^ (s + 1) - (s + 2) := by
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      omega
    calc
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin (s + 2), f j (x + c j * d)) ^ (2 ^ (s + 1))
          ≤ (p : ℝ) ^ (2 ^ s) * (∑ h₀ : ZMod p, T h₀) ^ (2 ^ s) := hpow_S2
      _ ≤ (p : ℝ) ^ (2 ^ s) * ((p : ℝ) ^ (2 ^ s - 1) * ∑ h₀ : ZMod p, T h₀ ^ (2 ^ s)) :=
          mul_le_mul_of_nonneg_left hcs_T (pow_nonneg hp_nn _)
      _ ≤ (p : ℝ) ^ (2 ^ s) * ((p : ℝ) ^ (2 ^ s - 1) *
            ∑ h₀ : ZMod p, (p : ℝ) ^ (2 * 2 ^ s - (s + 1)) *
              ∑ u : ZMod p, ∑ h : Fin s → ZMod p,
                ∏ ω : Fin s → Bool, g h₀ 0 (u + ∑ m : Fin s, if ω m then h m else 0)) := by
          gcongr with h₀
          exact hih_T h₀
      _ = (p : ℝ) ^ (2 ^ s + (2 ^ s - 1) + (2 * 2 ^ s - (s + 1))) *
            ∑ h₀ : ZMod p, ∑ u : ZMod p, ∑ h : Fin s → ZMod p,
              ∏ ω : Fin s → Bool, g h₀ 0 (u + ∑ m : Fin s, if ω m then h m else 0) := by
          rw [← Finset.mul_sum, pow_add, pow_add]
          ring
      _ = (p : ℝ) ^ (2 * 2 ^ (s + 1) - (s + 2)) *
            ∑ u : ZMod p, ∑ h' : Fin (s + 1) → ZMod p,
              ∏ ω' : Fin (s + 1) → Bool,
                f 0 (u + ∑ m : Fin (s + 1), if ω' m then h' m else 0) := by
          rw [hexp_eq, hsum_h0, hmerge]

lemma prod_sub_prod_eq_sum {α : Type*} [CommRing α] :
    ∀ (n : ℕ) (a b : Fin n → α),
      ∏ j : Fin n, a j - ∏ j : Fin n, b j =
        ∑ m : Fin n, ∏ j : Fin n, if j = m then a j - b j else if j < m then b j else a j
  | 0, _, _ => by simp
  | n + 1, a, b => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := prod_sub_prod_eq_sum n (fun i => a i.castSucc) (fun i => b i.castSucc)
    have hlast :
        ∏ j : Fin (n + 1),
            (if j = Fin.last n then a j - b j else if j < Fin.last n then b j else a j) =
          (∏ i : Fin n, b i.castSucc) * (a (Fin.last n) - b (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      simp [hne, Fin.castSucc_lt_last i]
    have hhead :
        ∑ m : Fin n, ∏ j : Fin (n + 1),
            (if j = m.castSucc then a j - b j else if j < m.castSucc then b j else a j) =
          (∏ i : Fin n, a i.castSucc - ∏ i : Fin n, b i.castSucc) * a (Fin.last n) := by
      rw [ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_castSucc]
      have hne : Fin.last n ≠ m.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last m)).symm
      have hnlt : ¬ Fin.last n < m.castSucc := not_lt_of_gt (Fin.castSucc_lt_last m)
      simp only [hne, hnlt, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases him : i = m
      · subst him; simp
      · have hne2 : i.castSucc ≠ m.castSucc := fun h => him (Fin.castSucc_injective _ h)
        simp [him, hne2]
    rw [hhead, hlast]
    ring

lemma no_wrap_kAP {k N p : ℕ} [NeZero p] (hp_gt : k * N < p) (hk : 2 ≤ k)
    {A : Finset ℕ} (hA : A ⊆ Finset.range N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) :
    ∀ x d : ZMod p, (∀ i : Fin k, (x + (i.val : ZMod p) * d).val ∈ A) → d = 0 := by
  intro x d hmem
  let v : Fin k → ℕ := fun i => (x + (i.val : ZMod p) * d).val
  have hv_lt : ∀ i : Fin k, v i < N := fun i => Finset.mem_range.mp (hA (hmem i))
  have hv_cast : ∀ i : Fin k, (v i : ZMod p) = x + (i.val : ZMod p) * d :=
    fun i => ZMod.natCast_zmod_val _
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hx0 : (v i0 : ZMod p) = x := by
    simpa [i0] using hv_cast i0
  have hx1 : (v i1 : ZMod p) = x + d := by
    simpa [i1] using hv_cast i1
  rcases lt_trichotomy (v i0) (v i1) with hlt | heq | hgt
  · exfalso
    let δ := v i1 - v i0
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have := hv_lt i1; omega
    have hδ_cast : (δ : ZMod p) = d := by
      dsimp [δ]
      rw [Nat.cast_sub (le_of_lt hlt), hx1, hx0]
      ring
    refine hfree ⟨v i0, δ, hδ_pos, fun i => ?_⟩
    have hbound : v i0 + i.val * δ < p := by
      have h0 := hv_lt i0
      have hi : i.val ≤ k - 1 := by omega
      have hmul : i.val * δ ≤ (k - 1) * N := Nat.mul_le_mul hi (le_of_lt hδ_lt)
      have hkN : N + (k - 1) * N = k * N := by
        calc
          N + (k - 1) * N = 1 * N + (k - 1) * N := by ring
          _ = (1 + (k - 1)) * N := by rw [← add_mul]
          _ = k * N := by congr 1; omega
      omega
    have heq_val : v i0 + i.val * δ = v i := by
      have hmod := ZMod.val_natCast_of_lt hbound
      have hz : ((v i0 + i.val * δ : ℕ) : ZMod p) = x + (i.val : ZMod p) * d := by
        push_cast
        rw [hx0, hδ_cast]
      rw [hz] at hmod
      exact hmod.symm
    rw [heq_val]
    exact hmem i
  · have hcast_eq : (v i0 : ZMod p) = (v i1 : ZMod p) := congrArg Nat.cast heq
    rw [hx0, hx1] at hcast_eq
    exact left_eq_add.mp hcast_eq
  · exfalso
    let δ := v i0 - v i1
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by have := hv_lt i0; omega
    have hδ_cast : (δ : ZMod p) = -d := by
      dsimp [δ]
      rw [Nat.cast_sub (le_of_lt hgt), hx0, hx1]
      ring
    let ilast : Fin k := ⟨k - 1, by omega⟩
    let a := v ilast
    refine hfree ⟨a, δ, hδ_pos, fun j => ?_⟩
    have ha_lt : a < N := hv_lt ilast
    have hbound : a + j.val * δ < p := by
      have hj : j.val ≤ k - 1 := by omega
      have hmul : j.val * δ ≤ (k - 1) * N := Nat.mul_le_mul hj (le_of_lt hδ_lt)
      have hkN : N + (k - 1) * N = k * N := by
        calc
          N + (k - 1) * N = 1 * N + (k - 1) * N := by ring
          _ = (1 + (k - 1)) * N := by rw [← add_mul]
          _ = k * N := by congr 1; omega
      omega
    let i : Fin k := ⟨k - 1 - j.val, by omega⟩
    have heq_val : a + j.val * δ = v i := by
      have hmod := ZMod.val_natCast_of_lt hbound
      have ha_cast : (a : ZMod p) = x + ((k - 1 : ℕ) : ZMod p) * d := by
        simpa [a, ilast] using hv_cast ilast
      have hi_cast : ((k - 1 - j.val : ℕ) : ZMod p) = ((k - 1 : ℕ) : ZMod p) - (j.val : ZMod p) :=
        Nat.cast_sub (by omega : j.val ≤ k - 1)
      have hz : ((a + j.val * δ : ℕ) : ZMod p) = x + (i.val : ZMod p) * d := by
        push_cast
        rw [ha_cast, hδ_cast]
        change x + ((k - 1 : ℕ) : ZMod p) * d + (j.val : ZMod p) * (-d) =
          x + ((k - 1 - j.val : ℕ) : ZMod p) * d
        rw [hi_cast]
        ring
      rw [hz] at hmod
      exact hmod.symm
    rw [heq_val]
    exact hmem i

lemma card_le_of_ap_free {k N : ℕ} (hk : 4 ≤ k) (hN : 2 * k ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.range N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) :
    2 * k * A.card ≤ (2 * k - 1) * N := by
  have hex : ∀ b : ℕ, b < N / k → ∃ x ∈ Finset.range N \ A, b * k ≤ x ∧ x < b * k + k := by
    intro b hb
    by_contra! hnone
    apply hfree
    refine ⟨b * k, 1, zero_lt_one, fun i => ?_⟩
    have hmemN : b * k + i.val < N := by
      have hmul : (b + 1) * k ≤ (N / k) * k := Nat.mul_le_mul_right k hb
      have hdiv : (N / k) * k ≤ N := Nat.div_mul_le_self N k
      calc
        b * k + i.val < b * k + k := Nat.add_lt_add_left i.isLt _
        _ = (b + 1) * k := by ring
        _ ≤ N := hmul.trans hdiv
    by_contra hnotA
    have hnotA' : b * k + i.val ∉ A := by simpa only [mul_one] using hnotA
    have hsdiff : b * k + i.val ∈ Finset.range N \ A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hmemN, hnotA'⟩
    have hlt := hnone (b * k + i.val) hsdiff (by omega)
    omega
  choose g hg using fun b : Fin (N / k) => hex b.val b.isLt
  have hinj : Function.Injective g := by
    intro b₁ b₂ h
    have h1 := (hg b₁).2
    have h2 := (hg b₂).2
    rw [h] at h1
    have hmul1 : b₁.val * k < b₂.val * k + k := by omega
    have hmul2 : b₂.val * k < b₁.val * k + k := by omega
    have hle1 : b₁.val < b₂.val + 1 := by
      by_contra hcon
      have : b₂.val + 1 ≤ b₁.val := by omega
      have := Nat.mul_le_mul_right k this
      nlinarith
    have hle2 : b₂.val < b₁.val + 1 := by
      by_contra hcon
      have : b₁.val + 1 ≤ b₂.val := by omega
      have := Nat.mul_le_mul_right k this
      nlinarith
    exact Fin.ext (by omega)
  have hcard_sdiff : N / k ≤ (Finset.range N \ A).card := by
    calc
      N / k = (Finset.univ : Finset (Fin (N / k))).card := by simp
      _ = ((Finset.univ : Finset (Fin (N / k))).image g).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.range N \ A).card := by
          refine Finset.card_le_card ?_
          intro x hx
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
          exact (hg b).1
  have hsum_card : A.card + (Finset.range N \ A).card = N := by
    have h := Finset.card_sdiff_add_card_eq_card hA
    rw [Finset.card_range, add_comm] at h
    exact h
  have hdiv_ge : N ≤ 2 * k * (N / k) := by
    have h1 : 1 ≤ N / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [one_mul]; omega)
    have h2 : k ≤ k * (N / k) := Nat.le_mul_of_pos_right k h1
    have h3 : N % k < k := Nat.mod_lt N (by omega)
    have h4 : k * (N / k) + N % k = N := Nat.div_add_mod N k
    have h5 : 2 * k * (N / k) = k * (N / k) + k * (N / k) := by ring
    omega
  have hdiff : N ≤ 2 * k * (Finset.range N \ A).card :=
    hdiv_ge.trans (Nat.mul_le_mul_left (2 * k) hcard_sdiff)
  have h2k_sub : (2 * k - 1) * N + N = 2 * k * N := by
    calc
      (2 * k - 1) * N + N = (2 * k - 1) * N + 1 * N := by ring
      _ = (2 * k - 1 + 1) * N := by rw [← add_mul]
      _ = 2 * k * N := by congr 1; omega
  have htot : 2 * k * A.card + 2 * k * (Finset.range N \ A).card = 2 * k * N := by
    rw [← Nat.mul_add, hsum_card]
  omega

lemma interval_kAP_count_ge {k N p : ℕ} [NeZero p] (hk : 4 ≤ k) (hN : 4 * k ≤ N)
    (hp1 : k * N < p) (hp2 : p ≤ 2 * k * N) :
    (p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3) ≤
      ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, (if (x + (i.val : ZMod p) * d).val < N then (1 : ℝ) else 0) := by
  let S := Finset.range (N / 2) ×ˢ Finset.Ico 1 (N / (2 * k) + 1)
  let ι : ℕ × ℕ → ZMod p × ZMod p := fun q => ((q.1 : ZMod p), (q.2 : ZMod p))
  have hinj : Set.InjOn ι (S : Set (ℕ × ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := Finset.mem_product.mp hq₁
    have h2 := Finset.mem_product.mp hq₂
    have hq₁1 : q₁.1 < p := by
      have := Finset.mem_range.mp h1.1
      have : N / 2 ≤ N := Nat.div_le_self N 2
      have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    have hq₂1 : q₂.1 < p := by
      have := Finset.mem_range.mp h2.1
      have : N / 2 ≤ N := Nat.div_le_self N 2
      have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    have hq₁2 : q₁.2 < p := by
      have := (Finset.mem_Ico.mp h1.2).2
      have : N / (2 * k) ≤ N := Nat.div_le_self N (2 * k)
      have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    have hq₂2 : q₂.2 < p := by
      have := (Finset.mem_Ico.mp h2.2).2
      have : N / (2 * k) ≤ N := Nat.div_le_self N (2 * k)
      have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    have hv1 := congrArg (fun z : ZMod p × ZMod p => z.1.val) heq
    have hv2 := congrArg (fun z : ZMod p × ZMod p => z.2.val) heq
    dsimp [ι] at hv1 hv2
    rw [ZMod.val_natCast_of_lt hq₁1, ZMod.val_natCast_of_lt hq₂1] at hv1
    rw [ZMod.val_natCast_of_lt hq₁2, ZMod.val_natCast_of_lt hq₂2] at hv2
    exact Prod.ext hv1 hv2
  have hone : ∀ q ∈ S,
      ∏ i : Fin k, (if ((ι q).1 + (i.val : ZMod p) * (ι q).2).val < N then (1 : ℝ) else 0) = 1 := by
    intro q hq
    refine Finset.prod_eq_one fun i _ => ?_
    have hmem := Finset.mem_product.mp hq
    have hq1 : q.1 < N / 2 := Finset.mem_range.mp hmem.1
    have hq2 : q.2 ≤ N / (2 * k) := by
      have := (Finset.mem_Ico.mp hmem.2).2
      omega
    have hk_q2 : k * q.2 ≤ N / 2 := by
      have hmul := Nat.mul_le_mul_left k hq2
      have hdiv : 2 * (k * (N / (2 * k))) ≤ N := by
        rw [← mul_assoc]
        exact Nat.mul_div_le N (2 * k)
      omega
    have hbound : q.1 + i.val * q.2 < N := by
      have hi : i.val ≤ k - 1 := by omega
      have hmul : i.val * q.2 ≤ k * q.2 := Nat.mul_le_mul_right q.2 (by omega)
      omega
    have hbound_p : q.1 + i.val * q.2 < p := by
      have : N ≤ k * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    have hval : ((ι q).1 + (i.val : ZMod p) * (ι q).2).val = q.1 + i.val * q.2 := by
      have hz : (ι q).1 + (i.val : ZMod p) * (ι q).2 = ((q.1 + i.val * q.2 : ℕ) : ZMod p) := by
        dsimp [ι]; push_cast; ring
      rw [hz, ZMod.val_natCast_of_lt hbound_p]
    rw [hval, if_pos hbound]
  have hnonneg : ∀ z : ZMod p × ZMod p,
      0 ≤ ∏ i : Fin k, (if (z.1 + (i.val : ZMod p) * z.2).val < N then (1 : ℝ) else 0) :=
    fun _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum_le :
      (S.card : ℝ) ≤
        ∑ x : ZMod p, ∑ d : ZMod p,
          ∏ i : Fin k, (if (x + (i.val : ZMod p) * d).val < N then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_prod_type (f := fun z : ZMod p × ZMod p =>
      ∏ i : Fin k, (if (z.1 + (i.val : ZMod p) * z.2).val < N then (1 : ℝ) else 0))]
    calc
      (S.card : ℝ) = ((S.image ι).card : ℝ) := by
        rw [Finset.card_image_of_injOn hinj]
      _ = ∑ z ∈ S.image ι,
            ∏ i : Fin k, (if (z.1 + (i.val : ZMod p) * z.2).val < N then (1 : ℝ) else 0) := by
          rw [Finset.sum_image hinj]
          trans ∑ _q ∈ S, (1 : ℝ)
          · rw [Finset.card_image_of_injOn hinj]; simp
          · refine Finset.sum_congr rfl fun q hq => (hone q hq).symm
      _ ≤ ∑ z : ZMod p × ZMod p,
            ∏ i : Fin k, (if (z.1 + (i.val : ZMod p) * z.2).val < N then (1 : ℝ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hN2 : N ≤ 4 * (N / 2) := by omega
  have hN2k : N ≤ 4 * k * (N / (2 * k)) := by
    have h1 : 1 ≤ N / (2 * k) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by rw [one_mul]; omega)
    have h2 : 2 * k ≤ 2 * k * (N / (2 * k)) := Nat.le_mul_of_pos_right (2 * k) h1
    have h3 : N % (2 * k) < 2 * k := Nat.mod_lt N (by omega)
    have h4 : 2 * k * (N / (2 * k)) + N % (2 * k) = N := Nat.div_add_mod N (2 * k)
    have h5 : 4 * k * (N / (2 * k)) = 2 * k * (N / (2 * k)) + 2 * k * (N / (2 * k)) := by ring
    omega
  have hS_card : S.card = (N / 2) * (N / (2 * k)) := by
    simp [S, Finset.card_product, Finset.card_range, Nat.card_Ico]
  have hR_bound : (p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3) ≤ (S.card : ℝ) := by
    rw [hS_card]
    have hN2R : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hN2
    have hN2kR : (N : ℝ) ≤ 4 * (k : ℝ) * ((N / (2 * k) : ℕ) : ℝ) := by exact_mod_cast hN2k
    have hpR : (p : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by exact_mod_cast hp2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hp_sq : (p : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
      have : (p : ℝ) ^ 2 ≤ (2 * (k : ℝ) * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hpR 2
      linarith
    have hN_sq : (N : ℝ) ^ 2 ≤ 16 * (k : ℝ) * (((N / 2 : ℕ) : ℝ) * ((N / (2 * k) : ℕ) : ℝ)) := by
      have hA_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hmul := mul_le_mul hN2R hN2kR hA_nn (by positivity)
      linarith
    have hcomb : (p : ℝ) ^ 2 ≤ 64 * (k : ℝ) ^ 3 * (((N / 2 : ℕ) : ℝ) * ((N / (2 * k) : ℕ) : ℝ)) := by
      have hk2_nn : (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by positivity
      calc
        (p : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (N : ℝ) ^ 2 := hp_sq
        _ ≤ 4 * (k : ℝ) ^ 2 * (16 * (k : ℝ) * (((N / 2 : ℕ) : ℝ) * ((N / (2 * k) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hN_sq hk2_nn
        _ = 64 * (k : ℝ) ^ 3 * (((N / 2 : ℕ) : ℝ) * ((N / (2 * k) : ℕ) : ℝ)) := by ring
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  exact hR_bound.trans hsum_le

theorem gowers_large_of_ap_free {s N p : ℕ} [NeZero p] (hs : 3 ≤ s)
    (hN : 4 * (s + 1) ≤ N) (hp_prime : Nat.Prime p)
    (hp1 : (s + 1) * N < p) (hp2 : p ≤ 2 * (s + 1) * N)
    {A : Finset ℕ} (hA : A ⊆ Finset.range N) (hApos : 0 < A.card)
    (hthresh : 128 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (A.card : ℝ)) ^ s ≤ (N : ℝ))
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (s + 1), a + i.val * d ∈ A) :
    (((A.card : ℝ) / (N : ℝ)) ^ (s + 1) / (128 * ((s + 1 : ℕ) : ℝ) ^ 4)) ^ (2 ^ s) *
      (p : ℝ) ^ (s + 1) ≤
      ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
        ((if (x + ∑ j : Fin s, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
          ((A.card : ℝ) / (N : ℝ)) *
            (if (x + ∑ j : Fin s, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  let k := s + 1
  have hk4 : 4 ≤ k := by omega
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hAR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let δ : ℝ := (A.card : ℝ) / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos hAR hNR
  have hA_le_N : A.card ≤ N := by simpa [Finset.card_range] using Finset.card_le_card hA
  have hδ_le1 : δ ≤ 1 := (div_le_one hNR).mpr (by exact_mod_cast hA_le_N)
  let u₁ : ZMod p → ℝ := fun x => if x.val ∈ A then 1 else 0
  let u₂ : ZMod p → ℝ := fun x => if x.val < N then 1 else 0
  let f : ZMod p → ℝ := fun x => u₁ x - δ * u₂ x
  have hf_bdd : ∀ x : ZMod p, |f x| ≤ 1 := fun x => by
    dsimp [f, u₁, u₂]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hu1_bdd : ∀ x : ZMod p, |u₁ x| ≤ 1 := fun x => by
    dsimp [u₁]; split_ifs <;> norm_num
  have hu2_bdd : ∀ x : ZMod p, |δ * u₂ x| ≤ 1 := fun x => by
    dsimp [u₂]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hnowrap := no_wrap_kAP hp1 (by omega : 2 ≤ k) hA hfree
  have hcount1 : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, u₁ (x + (i.val : ZMod p) * d) ≤
      (A.card : ℝ) := by
    have hcollapse : ∀ x d : ZMod p,
        ∏ i : Fin k, u₁ (x + (i.val : ZMod p) * d) =
          if d = 0 ∧ x.val ∈ A then (1 : ℝ) else 0 := by
      intro x d
      by_cases hd0 : d = 0
      · subst hd0
        simp only [mul_zero, add_zero, true_and]
        by_cases hxA : x.val ∈ A
        · simp [u₁, hxA]
        · have h0mem : (0 : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
          rw [Finset.prod_eq_zero h0mem (by simp [u₁, hxA]), if_neg hxA]
      · rw [if_neg (fun h => hd0 h.1)]
        by_contra hne
        have hnotall : ¬ ∀ i : Fin k, (x + (i.val : ZMod p) * d).val ∈ A :=
          fun hall => hd0 (hnowrap x d hall)
        push Not at hnotall
        obtain ⟨i₀, hi₀⟩ := hnotall
        exact hne (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [u₁, hi₀]))
    simp_rw [hcollapse]
    have hsum_d :
        ∑ x : ZMod p, ∑ d : ZMod p, (if d = 0 ∧ x.val ∈ A then (1 : ℝ) else 0) =
          ∑ x : ZMod p, (if x.val ∈ A then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.val ∈ A <;> simp [hx]
    rw [hsum_d]
    have hle_card :
        ((Finset.univ.filter fun x : ZMod p => x.val ∈ A).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn ZMod.val
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x _ y _ h => ZMod.val_injective p h)
    simpa [Finset.sum_boole] using hle_card
  have hcount2 :
      (p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3) ≤
        ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, u₂ (x + (i.val : ZMod p) * d) :=
    interval_kAP_count_ge hk4 hN hp1 hp2
  let S₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, u₁ (x + (i.val : ZMod p) * d)
  let S₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, u₂ (x + (i.val : ZMod p) * d)
  have hS2_prod :
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, (δ * u₂ (x + (i.val : ZMod p) * d)) =
        δ ^ k * S₂ := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, S₂]
  have hp_sq_ge : (k : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hp_gt : (k : ℝ) * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1.le
    have := pow_le_pow_left₀ (by positivity) hp_gt 2
    linarith
  have hp2_ge_N2 : (N : ℝ) ^ 2 / (64 * (k : ℝ)) ≤ (p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (N : ℝ) ^ 2 * (64 * (k : ℝ) ^ 3) =
        64 * (k : ℝ) * ((k : ℝ) ^ 2 * (N : ℝ) ^ 2) := by ring
    rw [hmul]
    calc
      64 * (k : ℝ) * ((k : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤ 64 * (k : ℝ) * (p : ℝ) ^ 2 := by gcongr
      _ = (p : ℝ) ^ 2 * (64 * (k : ℝ)) := by ring
  have hδsN : 128 * (k : ℝ) ^ 3 ≤ δ ^ s * (N : ℝ) := by
    have hinv : ((N : ℝ) / (A.card : ℝ)) ^ s = (δ ^ s)⁻¹ := by
      dsimp [δ]; rw [← inv_div (A.card : ℝ) (N : ℝ), inv_pow]
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hδ_pos s)] at hthresh
    linarith [hthresh]
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    nlinarith
  have hcount1_half : S₁ ≤ (1 / 2) * (δ ^ k * ((p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3))) := by
    have hδN : (A.card : ℝ) = δ * (N : ℝ) := by dsimp [δ]; field_simp
    have hS1_δN : S₁ ≤ δ * (N : ℝ) := hcount1.trans hδN.le
    have hlow : 128 * (k : ℝ) ≤ δ ^ s * (N : ℝ) := by linarith [hδsN, hk_le_k3]
    have hmul : δ * (N : ℝ) * (128 * (k : ℝ)) ≤ δ * (N : ℝ) * (δ ^ s * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlow (mul_pos hδ_pos hNR).le
    have hstep : δ * (N : ℝ) ≤ (1 / 2) * (δ ^ k * ((N : ℝ) ^ 2 / (64 * (k : ℝ)))) := by
      have hpowk : δ ^ k = δ * δ ^ s := by dsimp [k]; rw [pow_succ']
      rw [hpowk]
      have hd1 : (1 / 2 : ℝ) * (δ * δ ^ s * ((N : ℝ) ^ 2 / (64 * (k : ℝ)))) =
          (δ * (N : ℝ) * (δ ^ s * (N : ℝ))) / (128 * (k : ℝ)) := by ring
      rw [hd1, le_div_iff₀ (mul_pos (by norm_num) hkR)]
      exact hmul
    have hmid : (1 / 2) * (δ ^ k * ((N : ℝ) ^ 2 / (64 * (k : ℝ)))) ≤
        (1 / 2) * (δ ^ k * ((p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp2_ge_N2 (pow_nonneg hδ_pos.le k))
        (by norm_num)
    exact hS1_δN.trans (hstep.trans hmid)
  have hdiff_ge :
      (δ ^ k / (128 * (k : ℝ) ^ 3)) * (p : ℝ) ^ 2 ≤ δ ^ k * S₂ - S₁ := by
    have hmul2 : (δ ^ k / (128 * (k : ℝ) ^ 3)) * (p : ℝ) ^ 2 =
        (1 / 2) * (δ ^ k * ((p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3))) := by ring
    rw [hmul2]
    have h2 : (1 / 2) * (δ ^ k * ((p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3))) ≤
        (1 / 2) * (δ ^ k * S₂) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcount2 (pow_nonneg hδ_pos.le k))
        (by norm_num)
    have hsum : (1 / 2) * (δ ^ k * ((p : ℝ) ^ 2 / (64 * (k : ℝ) ^ 3))) + S₁ ≤ δ ^ k * S₂ := by
      have hadd := add_le_add h2 (hcount1_half.trans h2)
      have hhalf : (1 / 2 : ℝ) * (δ ^ k * S₂) + (1 / 2) * (δ ^ k * S₂) = δ ^ k * S₂ := by ring
      exact hadd.trans_eq hhalf
    exact le_sub_iff_add_le.mpr hsum
  let Tm : Fin k → ℝ := fun m =>
    ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin k,
      (if j = m then f (x + (j.val : ZMod p) * d)
       else if j < m then δ * u₂ (x + (j.val : ZMod p) * d)
       else u₁ (x + (j.val : ZMod p) * d))
  have htele : S₁ - δ ^ k * S₂ = ∑ m : Fin k, Tm m := by
    dsimp [S₁]
    rw [← hS2_prod]
    calc
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, u₁ (x + (i.val : ZMod p) * d) -
          ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, (δ * u₂ (x + (i.val : ZMod p) * d))
          = ∑ x : ZMod p, ∑ d : ZMod p,
              (∏ i : Fin k, u₁ (x + (i.val : ZMod p) * d) -
                ∏ i : Fin k, (δ * u₂ (x + (i.val : ZMod p) * d))) := by
            simp only [← Finset.sum_sub_distrib]
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ m : Fin k,
            ∏ j : Fin k,
              (if j = m then f (x + (j.val : ZMod p) * d)
               else if j < m then δ * u₂ (x + (j.val : ZMod p) * d)
               else u₁ (x + (j.val : ZMod p) * d)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
            exact prod_sub_prod_eq_sum k
              (fun i => u₁ (x + (i.val : ZMod p) * d))
              (fun i => δ * u₂ (x + (i.val : ZMod p) * d))
      _ = ∑ x : ZMod p, ∑ m : Fin k, ∑ d : ZMod p,
            ∏ j : Fin k,
              (if j = m then f (x + (j.val : ZMod p) * d)
               else if j < m then δ * u₂ (x + (j.val : ZMod p) * d)
               else u₁ (x + (j.val : ZMod p) * d)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m : Fin k, Tm m := Finset.sum_comm
  have hsum_abs : (δ ^ k / (128 * (k : ℝ) ^ 3)) * (p : ℝ) ^ 2 ≤ ∑ m : Fin k, |Tm m| := by
    have h1 : δ ^ k * S₂ - S₁ = - ∑ m : Fin k, Tm m := by rw [← htele]; ring
    have h2 : - ∑ m : Fin k, Tm m ≤ |∑ m : Fin k, Tm m| := neg_le_abs _
    exact hdiff_ge.trans (h1 ▸ h2.trans (Finset.abs_sum_le_sum_abs _ _))
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun m => |Tm m|) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax_bd : (δ ^ k / (128 * (k : ℝ) ^ 4)) * (p : ℝ) ^ 2 ≤ |Tm m₀| := by
    have hsum_le : ∑ m : Fin k, |Tm m| ≤ (k : ℝ) * |Tm m₀| := by
      calc
        ∑ m : Fin k, |Tm m| ≤ ∑ _m : Fin k, |Tm m₀| :=
            Finset.sum_le_sum fun m _ => hm₀ m (Finset.mem_univ m)
        _ = (k : ℝ) * |Tm m₀| := by simp
    have hmul : (δ ^ k / (128 * (k : ℝ) ^ 3)) * (p : ℝ) ^ 2 ≤ (k : ℝ) * |Tm m₀| :=
      hsum_abs.trans hsum_le
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) (pow_pos hkR 3))] at hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) (pow_pos hkR 4))]
    calc
      δ ^ k * (p : ℝ) ^ 2 ≤ (k : ℝ) * |Tm m₀| * (128 * (k : ℝ) ^ 3) := hmul
      _ = |Tm m₀| * (128 * (k : ℝ) ^ 4) := by ring
  let e : Fin k ≃ Fin k := Equiv.swap (0 : Fin k) m₀
  let c : Fin k → ZMod p := fun j => (((e j).val : ℕ) : ZMod p)
  have hc : Function.Injective c := by
    intro j₁ j₂ h
    have hv1 : (e j₁).val < p :=
      calc
        (e j₁).val < k := (e j₁).isLt
        _ ≤ k * N := Nat.le_mul_of_pos_right k hNpos
        _ = (s + 1) * N := rfl
        _ < p := hp1
    have hv2 : (e j₂).val < p :=
      calc
        (e j₂).val < k := (e j₂).isLt
        _ ≤ k * N := Nat.le_mul_of_pos_right k hNpos
        _ = (s + 1) * N := rfl
        _ < p := hp1
    have hv := congrArg ZMod.val h
    dsimp [c] at hv
    rw [ZMod.val_natCast_of_lt hv1, ZMod.val_natCast_of_lt hv2] at hv
    exact e.injective (Fin.ext hv)
  let fm : Fin k → ZMod p → ℝ := fun j y =>
    if j = 0 then f y else if e j < m₀ then δ * u₂ y else u₁ y
  have hfm_bdd : ∀ j : Fin k, j ≠ 0 → ∀ y : ZMod p, |fm j y| ≤ 1 := by
    intro j hj y
    dsimp [fm]
    rw [if_neg hj]
    split_ifs
    · exact hu2_bdd y
    · exact hu1_bdd y
  have hTm_eq : Tm m₀ = ∑ x : ZMod p, ∑ d : ZMod p, ∏ j : Fin k, fm j (x + c j * d) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
    by_cases hj0 : j = 0
    · subst hj0
      have he0 : e 0 = m₀ := by simp [e]
      simp [fm, c, he0]
    · have hej : e j ≠ m₀ := by
        intro heq
        apply hj0
        apply e.injective
        simpa [e] using heq
      simp [fm, c, hj0, hej]
  have hgvn := gvn_aux s c hc fm hfm_bdd
  have hpow_even : |Tm m₀| ^ (2 ^ s) = Tm m₀ ^ (2 ^ s) := by
    have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ s)
      conv_lhs => rw [← this, pow_succ']
    rw [h2s, pow_mul, pow_mul, sq_abs]
  have hLHS_pow :
      (((δ ^ k / (128 * (k : ℝ) ^ 4)) * (p : ℝ) ^ 2) ^ (2 ^ s)) ≤ Tm m₀ ^ (2 ^ s) := by
    rw [← hpow_even]
    exact pow_le_pow_left₀
      (mul_nonneg (div_nonneg (pow_nonneg hδ_pos.le k)
        (mul_nonneg (by norm_num) (pow_nonneg hkR.le 4))) (sq_nonneg _))
      hmax_bd (2 ^ s)
  have hRHS_eq :
      ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool, fm 0 (x + ∑ m : Fin s, if ω m then h m else 0) =
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
          ((if (x + ∑ j : Fin s, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            δ * (if (x + ∑ j : Fin s, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) := by
    rfl
  rw [← hTm_eq, hRHS_eq] at hgvn
  have hcomb := hLHS_pow.trans hgvn
  rw [mul_pow, ← pow_mul] at hcomb
  have hexp_k : k ≤ 2 * 2 ^ s := by
    dsimp [k]
    clear * -
    induction s with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hp_pow_sub : (p : ℝ) ^ (2 * 2 ^ s) = (p : ℝ) ^ k * (p : ℝ) ^ (2 * 2 ^ s - k) := by
    rw [← pow_add, Nat.add_sub_of_le hexp_k]
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ (2 * 2 ^ s - k) := pow_pos hpR _
  have hp_pow_nn : (0 : ℝ) ≤ (p : ℝ) ^ (2 * 2 ^ s - k) := hp_pow_pos.le
  rw [hp_pow_sub] at hcomb
  have hfinal :
      (δ ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ s) * (p : ℝ) ^ k ≤
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
          ((if (x + ∑ j : Fin s, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            δ * (if (x + ∑ j : Fin s, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) := by
    have hcomb' :
        (p : ℝ) ^ (2 * 2 ^ s - k) * ((δ ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ s) * (p : ℝ) ^ k) ≤
          (p : ℝ) ^ (2 * 2 ^ s - k) *
            ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
              ((if (x + ∑ j : Fin s, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
                δ * (if (x + ∑ j : Fin s, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) := by
      calc
        (p : ℝ) ^ (2 * 2 ^ s - k) * ((δ ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ s) * (p : ℝ) ^ k)
            = (δ ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ s) * ((p : ℝ) ^ k * (p : ℝ) ^ (2 * 2 ^ s - k)) := by ring
        _ ≤ _ := hcomb
    exact le_of_mul_le_mul_left hcomb' hp_pow_pos
  simpa [k, δ] using hfinal

lemma pullback_ap_free {k a d N' : ℕ} {A : Finset ℕ} (hd : 0 < d)
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : Fin k, x + i.val * y ∈ A) :
    ¬ ∃ x y : ℕ, 0 < y ∧
      ∀ i : Fin k, x + i.val * y ∈ (Finset.range N').filter (fun j => a + j * d ∈ A) := by
  rintro ⟨x, y, hy, hmem⟩
  apply hfree
  refine ⟨a + x * d, y * d, Nat.mul_pos hy hd, fun i => ?_⟩
  have hi := (Finset.mem_filter.mp (hmem i)).2
  have heq : a + x * d + i.val * (y * d) = a + (x + i.val * y) * d := by ring
  rwa [heq]

lemma iterate_increment {s : ℕ} {C c : ℝ} {B q : ℕ}
    (hC : 1 ≤ C) (hc : 0 < c)
    (hstep : ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      128 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (A.card : ℝ)) ^ s ≤ (N : ℝ) →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (s + 1), a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {r N₀ : ℕ} (hr : 2 ≤ r) (hN₀ : 0 < N₀) {A₀ : Finset ℕ}
    (hsub₀ : A₀ ⊆ Finset.range N₀)
    (hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (s + 1), a + i.val * d ∈ A₀)
    (hdens₀ : (1 : ℝ) / (r : ℝ) ≤ (A₀.card : ℝ) / (N₀ : ℝ))
    (t : ℕ)
    (htC : ((t : ℝ) + 1) * C * (2 + Real.log (r : ℝ)) ^ B ≤ Real.log (N₀ : ℝ))
    (htN : (t : ℝ) * C * (2 + Real.log (r : ℝ)) ^ B +
        Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s) ≤ Real.log (N₀ : ℝ)) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.range N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (s + 1), a + i.val * d ∈ A) ∧
      Real.log (N₀ : ℝ) - (t : ℝ) * C * (2 + Real.log (r : ℝ)) ^ B ≤ Real.log (N : ℝ) ∧
      (1 + c / (2 + Real.log (r : ℝ)) ^ q) ^ t / (r : ℝ) ≤ (A.card : ℝ) / (N : ℝ) := by
  let L : ℝ := 2 + Real.log (r : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hL2 : 2 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  have hCLB_nn : 0 ≤ C * L ^ B := by positivity
  induction t with
  | zero =>
    refine ⟨N₀, A₀, hN₀, hsub₀, hfree₀, ?_, ?_⟩
    · simp
    · simpa using hdens₀
  | succ t ih =>
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    have htC_prev : ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
      rw [hcast] at htC
      change (((t : ℝ) + 1) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) at htC
      nlinarith
    have htN_prev : (t : ℝ) * C * L ^ B +
        Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s) ≤ Real.log (N₀ : ℝ) := by
      rw [hcast] at htN
      change ((t : ℝ) + 1) * C * L ^ B +
        Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s) ≤ Real.log (N₀ : ℝ) at htN
      linarith
    obtain ⟨N, A, hNpos, hsub, hfree, hlogN, hdens⟩ := ih htC_prev htN_prev
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hpow_ge1 : (1 : ℝ) ≤ (1 + c / L ^ q) ^ t := by
      apply one_le_pow₀
      have := div_nonneg hc.le (pow_nonneg hLpos.le q)
      linarith
    have hdens_ge_inv : (1 : ℝ) / (r : ℝ) ≤ (A.card : ℝ) / (N : ℝ) := by
      calc
        (1 : ℝ) / (r : ℝ) ≤ (1 + c / L ^ q) ^ t / (r : ℝ) :=
            div_le_div_of_nonneg_right hpow_ge1 hrpos.le
        _ ≤ (A.card : ℝ) / (N : ℝ) := hdens
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (A.card : ℝ) / (N : ℝ) := lt_of_lt_of_le (by positivity) hdens_ge_inv
      exact (div_pos_iff_of_pos_right hNposR).mp hpos
    have hApos : 0 < A.card := by exact_mod_cast hAposR
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
    have hratio_le : (N : ℝ) / (A.card : ℝ) ≤ (r : ℝ) := by
      rw [div_le_iff₀ hAposR]
      have h2 := (div_le_div_iff₀ hrpos hNposR).mp hdens_ge_inv
      linarith
    let LA : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ))
    have hLA_ge2 : 2 ≤ LA := by dsimp [LA]; linarith [Real.log_nonneg hratio_ge1]
    have hLA_le : LA ≤ L := by dsimp [LA, L]; linarith [Real.log_le_log (by positivity) hratio_le]
    have hLA_pos : 0 < LA := by linarith
    have hCLA_le : C * LA ^ B ≤ C * L ^ B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLA_pos.le hLA_le B) hCpos.le
    have hlogN_ge_CLB : C * L ^ B ≤ Real.log (N : ℝ) := by
      rw [hcast] at htC
      change (((t : ℝ) + 1) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) at htC
      change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      nlinarith
    have hthresh_N : 128 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (A.card : ℝ)) ^ s ≤ (N : ℝ) := by
      have hr_pow : ((N : ℝ) / (A.card : ℝ)) ^ s ≤ (r : ℝ) ^ s :=
        pow_le_pow_left₀ (by positivity) hratio_le s
      have hmul_r : 128 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (A.card : ℝ)) ^ s ≤
          128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s := by gcongr
      have hlog_bd : Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s) ≤ Real.log (N : ℝ) := by
        change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
        linarith [htN_prev]
      have hexp := Real.exp_le_exp.mpr hlog_bd
      rw [Real.exp_log (by positivity), Real.exp_log hNposR] at hexp
      exact hmul_r.trans hexp
    obtain ⟨a, d, N', hd, hN'pos, hlogN', hdens'⟩ :=
      hstep N A hsub hApos hthresh_N (hCLA_le.trans hlogN_ge_CLB) hfree
    let A' := (Finset.range N').filter (fun i => a + i * d ∈ A)
    refine ⟨N', A', hN'pos, Finset.filter_subset _ _, pullback_ap_free hd hfree, ?_, ?_⟩
    · rw [hcast]
      change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      change Real.log (N : ℝ) - C * LA ^ B ≤ Real.log (N' : ℝ) at hlogN'
      change Real.log (N₀ : ℝ) - ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N' : ℝ)
      linarith
    · have hpow_LA : LA ^ q ≤ L ^ q := pow_le_pow_left₀ hLA_pos.le hLA_le q
      have hdiv_ge : c / L ^ q ≤ c / LA ^ q :=
        div_le_div_of_nonneg_left hc.le (pow_pos hLA_pos q) hpow_LA
      have hstep_ge : 1 + c / L ^ q ≤ 1 + c / LA ^ q := by linarith
      change (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤ (A'.card : ℝ) / (N' : ℝ) at hdens'
      calc
        (1 + c / L ^ q) ^ (t + 1) / (r : ℝ)
            = (1 + c / L ^ q) * ((1 + c / L ^ q) ^ t / (r : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) :=
            mul_le_mul hstep_ge hdens (by positivity) (by positivity)
        _ ≤ (A'.card : ℝ) / (N' : ℝ) := hdens'

lemma ap_of_increment_step {s : ℕ} (hs : 3 ≤ s) {C c : ℝ} {B q : ℕ}
    (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1) (hB : 0 < B)
    (hstep_raw : ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card → 2 * (s + 1) * A.card ≤ (2 * (s + 1) - 1) * N →
      Nat.Prime p → (s + 1) * N < p → p ≤ 2 * (s + 1) * N →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (((A.card : ℝ) / (N : ℝ)) ^ (s + 1) / (128 * ((s + 1 : ℕ) : ℝ) ^ 4)) ^ (2 ^ s) *
        (p : ℝ) ^ (s + 1) ≤
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
          ((if (x + ∑ j : Fin s, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
            ((A.card : ℝ) / (N : ℝ)) *
              (if (x + ∑ j : Fin s, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)) :
    ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
      ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
        ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
          ∃ a d : ℕ, 0 < d ∧ a + ((s + 1) - 1) * d < N ∧
            ∀ i : Fin (s + 1), a + i.val * d ∈ A := by
  have hstep : ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      128 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (A.card : ℝ)) ^ s ≤ (N : ℝ) →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (s + 1), a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ) := by
    intro N A hA hApos hthresh hlogN hfree
    have hA_le_N : A.card ≤ N := by simpa [Finset.card_range] using Finset.card_le_card hA
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) :=
      (one_le_div (by exact_mod_cast hApos)).mpr (by exact_mod_cast hA_le_N)
    have hN_ge : 4 * (s + 1) ≤ N := by
      have h1 : (4 * (s + 1 : ℕ) : ℝ) ≤ 128 * ((s + 1 : ℕ) : ℝ) ^ 3 * ((N : ℝ) / (A.card : ℝ)) ^ s := by
        have hpow : 1 ≤ ((N : ℝ) / (A.card : ℝ)) ^ s := one_le_pow₀ hratio_ge1
        have hk4 : (4 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ s + 1 by omega)
        have hk2 : (16 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have h128 : 4 * ((s + 1 : ℕ) : ℝ) ≤ 128 * ((s + 1 : ℕ) : ℝ) ^ 3 := by nlinarith [hk4, hk2]
        have hmul := mul_le_mul h128 hpow zero_le_one (by positivity)
        linarith
      exact_mod_cast h1.trans hthresh
    have hcard_cap : 2 * (s + 1) * A.card ≤ (2 * (s + 1) - 1) * N :=
      card_le_of_ap_free (by omega) (by omega) hA hfree
    have hNpos : 0 < N := by omega
    obtain ⟨p, hp_prime, hp1, hp2⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((s + 1) * N) (Nat.mul_ne_zero (by omega) hNpos.ne')
    have hp2' : p ≤ 2 * (s + 1) * N := by rw [mul_assoc]; exact hp2
    let : NeZero p := ⟨by omega⟩
    have hgowers := gowers_large_of_ap_free hs hN_ge hp_prime hp1 hp2' hA hApos hthresh hfree
    obtain ⟨a, d, N', hd, hN'pos, _, hlogN', hdens'⟩ :=
      hstep_raw N p A hA hApos hcard_cap hp_prime hp1 hp2' hlogN hgowers
    exact ⟨a, d, N', hd, hN'pos, hlogN', hdens'⟩
  let D : ℕ := B + q + 2
  let K : ℝ := max 1 (4 * C / c + C + Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) + (s : ℝ) + 1)
  refine ⟨K, D, le_max_left _ _, by dsimp [D]; omega, ?_⟩
  intro N₀ r hr hlogN₀ A₀ hsub₀ hcard₀
  let L : ℝ := 2 + Real.log (r : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hL2 : 2 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := by
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact lt_of_lt_of_le (mul_pos hKpos (pow_pos hLpos D)) hlogN₀
  have hN₀pos : 0 < N₀ := by
    by_contra! hN0
    have hN1 : N₀ ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN1 with rfl | rfl <;> simp at hlogN₀_pos
  have hN₀posR : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀pos
  have hdens₀ : (1 : ℝ) / (r : ℝ) ≤ (A₀.card : ℝ) / (N₀ : ℝ) := by
    rw [div_le_div_iff₀ hrpos hN₀posR, one_mul]
    exact_mod_cast (show N₀ ≤ A₀.card * r by rw [Nat.mul_comm]; exact hcard₀)
  let m : ℕ := Nat.ceil (L ^ q / c)
  let d : ℕ := Nat.log 2 r + 1
  let T : ℕ := m * d
  have hm_ge : L ^ q / c ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 2 / c * L ^ q := by
    have h1 : (m : ℝ) < L ^ q / c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLq : 1 ≤ L ^ q := one_le_pow₀ (by linarith)
    have hle : 1 ≤ L ^ q / c := (one_le_div hc).mpr (hc1.trans hLq)
    have hsplit : 2 / c * L ^ q = L ^ q / c + L ^ q / c := by ring
    linarith [h1, hle, hsplit]
  have hd_le : (d : ℝ) ≤ 2 * L := by
    have hpow2 : ((2 : ℕ) ^ Nat.log 2 r : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog2 : (Nat.log 2 r : ℝ) * Real.log 2 ≤ Real.log (r : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow2
      simpa [Real.log_pow] using h
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogr_bd : (Nat.log 2 r : ℝ) ≤ 2 * Real.log (r : ℝ) := by
      have hlnn : 0 ≤ (Nat.log 2 r : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp [d, L]
    push_cast
    linarith
  have hT_le : (T : ℝ) ≤ (4 / c) * L ^ (q + 1) := by
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    calc
      (T : ℝ) = (m : ℝ) * (d : ℝ) := by dsimp [T]; push_cast; ring
      _ ≤ (2 / c * L ^ q) * (2 * L) := mul_le_mul hm_le hd_le (by positivity) (by positivity)
      _ = (4 / c) * L ^ (q + 1) := by rw [pow_succ]; ring
  have hT_cost : ((T : ℝ) + 1) * C * L ^ B ≤ (4 * C / c + C) * L ^ D := by
    have hLD1 : L ^ (B + q + 1) ≤ L ^ D := pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
    have hLBD : L ^ B ≤ L ^ D := pow_le_pow_right₀ (by linarith) (by dsimp [D]; omega)
    have h1 : (T : ℝ) * C * L ^ B ≤ (4 * C / c) * L ^ D := calc
      (T : ℝ) * C * L ^ B ≤ ((4 / c) * L ^ (q + 1)) * C * L ^ B := by gcongr
      _ = (4 * C / c) * L ^ (B + q + 1) := by rw [pow_add, pow_add]; ring
      _ ≤ (4 * C / c) * L ^ D := by gcongr
    have h2 : 1 * C * L ^ B ≤ C * L ^ D := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hLBD (by linarith)
    linarith
  have hlog_const_nn : 0 ≤ Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) := by
    apply Real.log_nonneg
    have hk4 : (4 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ s + 1 by omega)
    have h3 : (64 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 3 := by
      calc
        (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
        _ ≤ ((s + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk4 3
    linarith
  have hlog_r_pow : Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s) ≤
      (Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) + (s : ℝ) + 1) * L ^ D := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1LD : 1 ≤ L ^ D := one_le_pow₀ (by linarith)
    have hLr : Real.log (r : ℝ) ≤ L ^ D := by
      have hLLD : L ≤ L ^ D := le_self_pow₀ (by linarith) (by dsimp [D]; omega)
      dsimp [L] at hLLD ⊢
      linarith
    have hA : Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) ≤
        Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) * L ^ D :=
      le_mul_of_one_le_right hlog_const_nn h1LD
    have hB : (s : ℝ) * Real.log (r : ℝ) ≤ (s : ℝ) * L ^ D :=
      mul_le_mul_of_nonneg_left hLr (Nat.cast_nonneg s)
    have hC' : (0 : ℝ) ≤ 1 * L ^ D := by positivity
    linarith
  have hK_bd : (4 * C / c + C + Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) + (s : ℝ) + 1) * L ^ D ≤
      Real.log (N₀ : ℝ) := by
    have hKle : 4 * C / c + C + Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) + (s : ℝ) + 1 ≤ K :=
      le_max_right _ _
    exact (mul_le_mul_of_nonneg_right hKle (by positivity)).trans hlogN₀
  have hTC_le : ((T : ℝ) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
    have hnn : 0 ≤ (Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3) + (s : ℝ) + 1) * L ^ D := by
      have := hlog_const_nn
      positivity
    linarith
  have hTN_le : (T : ℝ) * C * L ^ B +
      Real.log (128 * ((s + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ s) ≤ Real.log (N₀ : ℝ) := by
    have h1 : (T : ℝ) * C * L ^ B ≤ (4 * C / c + C) * L ^ D := by
      have : 0 ≤ C * L ^ B := by positivity
      linarith
    linarith
  by_contra! hno
  have hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (s + 1), a + i.val * d ∈ A₀ := by
    rintro ⟨a, d, hd, hall⟩
    have hlast : a + ((s + 1) - 1) * d < N₀ := by
      have hi : (⟨(s + 1) - 1, by omega⟩ : Fin (s + 1)).val = (s + 1) - 1 := rfl
      have hmem := hall ⟨(s + 1) - 1, by omega⟩
      rw [hi] at hmem
      exact Finset.mem_range.mp (hsub₀ hmem)
    obtain ⟨i, hi⟩ := hno a d hd hlast
    exact hi (hall i)
  obtain ⟨N, A, hNpos, hsub, _, _, hdens⟩ :=
    iterate_increment hC hc hstep hr hN₀pos hsub₀ hfree₀ hdens₀ T hTC_le hTN_le
  have hbern : (2 : ℝ) ≤ (1 + c / L ^ q) ^ m := by
    have hcLq_pos : 0 < c / L ^ q := div_pos hc (pow_pos hLpos q)
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ c / L ^ q by linarith) m
    have h2 : (1 : ℝ) ≤ (m : ℝ) * (c / L ^ q) := by
      rw [← div_le_iff₀ hcLq_pos, one_div_div]
      exact hm_ge
    linarith
  have hpow_gt : (r : ℝ) < (1 + c / L ^ q) ^ T := by
    have hlt_r : (r : ℝ) < (2 : ℝ) ^ d := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) r
    have hpow_d : (2 : ℝ) ^ d ≤ ((1 + c / L ^ q) ^ m) ^ d := pow_le_pow_left₀ (by norm_num) hbern d
    rw [← pow_mul] at hpow_d
    exact hlt_r.trans_le hpow_d
  have hdens_gt1 : 1 < (1 + c / L ^ q) ^ T / (r : ℝ) := (one_lt_div hrpos).mpr hpow_gt
  have hcard_le1 : (A.card : ℝ) / (N : ℝ) ≤ 1 := by
    have hA_le_N : A.card ≤ N := by simpa [Finset.card_range] using Finset.card_le_card hsub
    exact (div_le_one (by exact_mod_cast hNpos)).mpr (by exact_mod_cast hA_le_N)
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H1 := by
  intro h1 h2 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := h1
    have hstep' : ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card → 2 * (3 + 1) * A.card ≤ (2 * (3 + 1) - 1) * N →
        Nat.Prime p → (3 + 1) * N < p → p ≤ 2 * (3 + 1) * N →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (((A.card : ℝ) / (N : ℝ)) ^ (3 + 1) / (128 * ((3 + 1 : ℕ) : ℝ) ^ 4)) ^ (2 ^ 3) *
          (p : ℝ) ^ (3 + 1) ≤
          ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ ω : Fin 3 → Bool,
            ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ) := by
      intro N p _ A hA hApos hcap hp hp1 hp2 hlogN hgow
      norm_num at hcap hp1 hp2
      have hgow' :
          (((A.card : ℝ) / (N : ℝ)) ^ 4 / (128 * (4 : ℝ) ^ 4)) ^ 8 * (p : ℝ) ^ 4 ≤
            ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, ∏ ω : Fin 3 → Bool,
              ((if (x + ∑ j : Fin 3, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
                ((A.card : ℝ) / (N : ℝ)) *
                  (if (x + ∑ j : Fin 3, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) := by
        simpa [show ((3 + 1 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
          show (2 : ℕ) ^ 3 = 8 by norm_num,
          show 3 + 1 = 4 by norm_num] using hgow
      exact hstep N p A hA hApos hcap hp hp1 hp2 hlogN hgow'
    obtain ⟨K, D, hK, hD, hap⟩ := ap_of_increment_step (s := 3) (le_refl 3) hC hc hc1 hB hstep'
    refine ⟨K, D, hK, hD, fun N r hr hlogN A hA hcard _ => hap N r hr hlogN A hA hcard⟩
  · obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := h2 k hk5
    let s := k - 1
    have hs3 : 3 ≤ s := by omega
    have hsk : s + 1 = k := by omega
    have hstep' : ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card → 2 * (s + 1) * A.card ≤ (2 * (s + 1) - 1) * N →
        Nat.Prime p → (s + 1) * N < p → p ≤ 2 * (s + 1) * N →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (((A.card : ℝ) / (N : ℝ)) ^ (s + 1) / (128 * ((s + 1 : ℕ) : ℝ) ^ 4)) ^ (2 ^ s) *
          (p : ℝ) ^ (s + 1) ≤
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p, ∏ ω : Fin s → Bool,
            ((if (x + ∑ j : Fin s, if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin s, if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ) := by
      intro N p _ A hA hApos hcap hp hp1 hp2 hlogN hgow
      rw [hsk] at hcap hp1 hp2 hgow
      exact hstep N p A hA hApos hcap hp hp1 hp2 hlogN hgow
    obtain ⟨K, D, hK, hD, hap⟩ := ap_of_increment_step (s := s) hs3 hC hc hc1 hB hstep'
    refine ⟨K, D, hK, hD, fun N r hr hlogN A hA hcard _ => ?_⟩
    obtain ⟨a, d, hd, hlt, hmem⟩ := hap N r hr hlogN A hA hcard
    rw [hsk] at hlt
    refine ⟨a, d, hd, hlt, fun i => hmem ⟨i.val, by omega⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2
