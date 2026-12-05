import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2
-- Credit: @Narden91

/-!
# Generalized von Neumann and Gowers U^{k-1} local-inverse reduction for k >= 5

This reduction attacks the prime-cyclic `k`-AP-free stretched-exponential bound
(`k >= 5`) directly inside `ZMod p` via higher-order Gowers uniformity norms,
completely orthogonal to integer lifting (`R1`).

We prove unconditionally:
1. The exact unnormalized generalized von Neumann inequality over `ZMod p` for every
   uniformity order `s >= 1`, by induction on `s` via repeated Cauchy-Schwarz and
   iterated dyadic Jensen inequalities, using field invertibility of all nonzero
   distinct progression shifts in `ZMod p` when `p >= k`.
2. Exact telescoping of the `k`-AP counting operator `Lambda_k(1_A) - alpha^k` against
   the balanced function `f = 1_A - alpha` (noting the final term vanishes by zero
   mean of `f`), yielding the explicit lower bound
   `(alpha^k / (2 * (k - 1)))^(2^(k - 1)) * p^k <= ||f||_{U^{k-1}}^{2^(k-1)} * p^k`
   whenever `A` is `k`-AP-free and `alpha^(k - 1) >= 2 / p`.
3. Closed-form small-prime and polynomial-saving absorption (`alpha^(k - 1) < 2 / p`)
   via `eps' = min eps (1 / 2)` and elementary AM-GM.

The remaining work splits cleanly into `H1` (Gowers local inverse theorem for `U^{k-1}`
producing local degree `<= k - 2` polynomial-phase correlation on a power-length
progression) and `H2` (deducing the stretched-exponential bound for `k`-AP-free sets
witnessing such local polynomial-phase correlation).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2

open Erdos142 Real
open scoped BigOperators Classical

/-- Gowers local inverse theorem for `U^{k-1}` on prime cyclic groups (`k >= 5`):
any 1-bounded function on `ZMod p` whose `U^{k-1}` norm is at least `delta` in `(0, 1]`
correlates with a real polynomial phase of degree at most `k - 2` along a nontrivial
arithmetic progression of length at least `p^(delta^C1) / 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        δ ^ 2 ^ (k - 1) * (p : ℝ) ^ k ≤
          ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ w : Fin (k - 1) → Bool,
              f (x + ∑ j : Fin (k - 1), if w j then h j else 0) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

/-- Stretched-exponential density bound for `k`-AP-free subsets of `ZMod p` (`k >= 5`)
whose balanced indicator function exhibits power-length local polynomial-phase
correlation of degree at most `k - 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ p : ℕ, p.Prime → k ≤ p → ∀ A : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A) →
        0 < A.card →
        (∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ ((((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₁) / 2 ≤ (M : ℝ) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            (((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal ((if a + (j : ZMod p) * d ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (p : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖) →
        (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

section Helpers

/-- Iterated dyadic Jensen inequality via repeated Cauchy-Schwarz. -/
lemma sum_pow_two_pow_le {ι : Type*} [Fintype ι] (s : ℕ) (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ^ s ≤ (Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, (a i) ^ 2 ^ s := by
  induction s generalizing a with
  | zero =>
    simp
  | succ s ih =>
    have hcs : (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) a
    have hpow : ((∑ i : ι, a i) ^ 2) ^ 2 ^ s ≤
        ((Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2) ^ 2 ^ s :=
      pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ s)
    have ih2 := ih (fun i => (a i) ^ 2)
    have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 ^ s := by positivity
    have hstep : (Fintype.card ι : ℝ) ^ 2 ^ s * (∑ i : ι, (a i) ^ 2) ^ 2 ^ s ≤
        (Fintype.card ι : ℝ) ^ 2 ^ s *
          ((Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, ((a i) ^ 2) ^ 2 ^ s) :=
      mul_le_mul_of_nonneg_left ih2 hcard_nonneg
    have hexp : 2 ^ s + (2 ^ s - 1) = 2 ^ (s + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hpow_eq : ∀ x : ℝ, (x ^ 2) ^ 2 ^ s = x ^ 2 ^ (s + 1) := by
      intro x
      rw [← pow_mul, mul_comm, ← pow_succ]
    calc
      (∑ i : ι, a i) ^ 2 ^ (s + 1)
          = ((∑ i : ι, a i) ^ 2) ^ 2 ^ s := (hpow_eq _).symm
      _ ≤ ((Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2) ^ 2 ^ s := hpow
      _ = (Fintype.card ι : ℝ) ^ 2 ^ s * (∑ i : ι, (a i) ^ 2) ^ 2 ^ s := mul_pow _ _ _
      _ ≤ (Fintype.card ι : ℝ) ^ 2 ^ s *
            ((Fintype.card ι : ℝ) ^ (2 ^ s - 1) * ∑ i : ι, ((a i) ^ 2) ^ 2 ^ s) := hstep
      _ = (Fintype.card ι : ℝ) ^ (2 ^ (s + 1) - 1) * ∑ i : ι, (a i) ^ 2 ^ (s + 1) := by
            rw [← mul_assoc, ← pow_add, hexp]
            congr 1
            exact Finset.sum_congr rfl fun i _ => hpow_eq (a i)

/-- Reindexing a product over `Fin (s + 1) -> Bool` by splitting the head bit. -/
lemma prod_fin_succ_bool (s : ℕ) (F : (Fin (s + 1) → Bool) → ℝ) :
    (∏ w : Fin (s + 1) → Bool, F w) =
      ∏ w' : Fin s → Bool, (F (Fin.cons false w') * F (Fin.cons true w')) := by
  let e : Bool × (Fin s → Bool) ≃ (Fin (s + 1) → Bool) :=
    { toFun := fun bw => Fin.cons bw.1 bw.2
      invFun := fun w => (w 0, fun j => w j.succ)
      left_inv := fun ⟨b, w'⟩ => by
        ext
        · rfl
        · rfl
      right_inv := fun w => by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl }
  rw [← Fintype.prod_equiv e (fun bw => F (e bw)) F (fun _ => rfl)]
  rw [Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun w' _ => ?_
  simp [e, mul_comm]

/-- Reindexing a sum over `Fin (s + 1) -> ZMod p` by splitting the head shift. -/
lemma sum_fin_succ_zmod {p : ℕ} [Fact p.Prime] (s : ℕ)
    (F : (Fin (s + 1) → ZMod p) → ℝ) :
    (∑ h : Fin (s + 1) → ZMod p, F h) =
      ∑ h₀ : ZMod p, ∑ h' : Fin s → ZMod p, F (Fin.cons h₀ h') := by
  let e : ZMod p × (Fin s → ZMod p) ≃ (Fin (s + 1) → ZMod p) :=
    { toFun := fun hh => Fin.cons hh.1 hh.2
      invFun := fun h => (h 0, fun j => h j.succ)
      left_inv := fun ⟨h₀, h'⟩ => by
        ext
        · rfl
        · rfl
      right_inv := fun h => by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl }
  rw [← Fintype.sum_equiv e (fun hh => F (e hh)) F (fun _ => rfl)]
  exact Fintype.sum_prod_type _

/-- Unnormalized generalized von Neumann inequality over `ZMod p` for all orders `s >= 1`. -/
lemma gvn_unnorm {p : ℕ} [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) :
    ∀ (g : ZMod p → ℝ) (c : Fin s → ZMod p),
      (∀ i, c i ≠ 0) → Function.Injective c →
      ∀ h : Fin s → ZMod p → ℝ, (∀ i x, |h i x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin s, h i (x + c i * d)) ^ 2 ^ s ≤
        (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) *
          ∑ x : ZMod p, ∑ u : Fin s → ZMod p,
            ∏ w : Fin s → Bool,
              g (x + ∑ j : Fin s, if w j then u j else 0) := by
  induction s with
  | zero => omega
  | succ s ih =>
    intro g c hc_ne hc_inj h hh_bd
    cases s with
    | zero =>
      -- Base case: s = 1
      have hsum_factor :
          (∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin 1, h i (x + c i * d)) =
            (∑ x : ZMod p, g x) * (∑ y : ZMod p, h 0 y) := by
        calc
          (∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin 1, h i (x + c i * d))
              = ∑ x : ZMod p, g x * ∑ d : ZMod p, h 0 (x + c 0 * d) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun d _ => by simp
          _ = ∑ x : ZMod p, g x * ∑ y : ZMod p, h 0 y := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  congr 1
                  let e : ZMod p ≃ ZMod p :=
                    (Equiv.mulLeft₀ (c 0) (hc_ne 0)).trans (Equiv.addLeft x)
                  exact Fintype.sum_equiv e (fun d => h 0 (x + c 0 * d)) (fun y => h 0 y)
                    (fun d => rfl)
          _ = (∑ x : ZMod p, g x) * (∑ y : ZMod p, h 0 y) := (Finset.sum_mul _ _ _).symm
      have hh0_sq : (∑ y : ZMod p, h 0 y) ^ 2 ≤ (p : ℝ) ^ 2 := by
        have habs : |∑ y : ZMod p, h 0 y| ≤ (p : ℝ) := by
          calc
            |∑ y : ZMod p, h 0 y| ≤ ∑ y : ZMod p, |h 0 y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _y : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun y _ => hh_bd 0 y
            _ = (p : ℝ) := by simp [ZMod.card]
        have hsq : |∑ y : ZMod p, h 0 y| ^ 2 ≤ (p : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [sq_abs] using hsq
      have hbox1 :
          (∑ x : ZMod p, ∑ u : Fin 1 → ZMod p,
            ∏ w : Fin 1 → Bool, g (x + ∑ j : Fin 1, if w j then u j else 0)) =
            (∑ x : ZMod p, g x) ^ 2 := by
        have h1 : ∀ x : ZMod p,
            (∑ u : Fin 1 → ZMod p,
              ∏ w : Fin 1 → Bool, g (x + ∑ j : Fin 1, if w j then u j else 0)) =
              g x * ∑ y : ZMod p, g y := by
          intro x
          rw [sum_fin_succ_zmod 0]
          have hinner : ∀ u₀ : ZMod p,
              (∑ u' : Fin 0 → ZMod p,
                ∏ w : Fin 1 → Bool,
                  g (x + ∑ j : Fin 1, if w j then Fin.cons u₀ u' j else 0)) =
                g x * g (x + u₀) := by
            intro u₀
            rw [Fintype.sum_unique]
            rw [prod_fin_succ_bool 0]
            rw [Fintype.prod_unique]
            simp
          simp_rw [hinner]
          rw [← Finset.mul_sum]
          congr 1
          exact Fintype.sum_equiv (Equiv.addLeft x) (fun u₀ => g (x + u₀)) g (fun _ => rfl)
        simp_rw [h1]
        rw [← Finset.sum_mul, sq]
      rw [hsum_factor, hbox1]
      have hexp1 : 2 ^ (1 + 1) - (1 + 1) = 2 := by norm_num
      rw [hexp1, pow_one, mul_pow]
      have hgx : (0 : ℝ) ≤ (∑ x : ZMod p, g x) ^ 2 := sq_nonneg _
      nlinarith
    | succ s =>
      -- Inductive step: s + 2 from s + 1 (with 1 <= s + 1)
      let m := s + 1
      have hm : 1 ≤ m := Nat.succ_pos s
      let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p, g x * ∏ i : Fin (m + 1), h i (x + c i * d)
      -- Step 1: Isolate factor i = 0 via y = x + c 0 * d and apply Cauchy-Schwarz over y
      have hS_rew :
          S = ∑ y : ZMod p, h 0 y *
            (∑ d : ZMod p, g (y - c 0 * d) *
              ∏ i : Fin m, h i.succ (y + (c i.succ - c 0) * d)) := by
        dsimp only [S]
        rw [Finset.sum_comm]
        have hswap : ∀ d : ZMod p,
            (∑ x : ZMod p, g x * ∏ i : Fin (m + 1), h i (x + c i * d)) =
              ∑ y : ZMod p, h 0 y * (g (y - c 0 * d) *
                ∏ i : Fin m, h i.succ (y + (c i.succ - c 0) * d)) := by
          intro d
          refine Fintype.sum_equiv (Equiv.addRight (c 0 * d)) _ _ fun x => ?_
          rw [Fin.prod_univ_succ]
          change g x * (h 0 (x + c 0 * d) * ∏ i : Fin m, h i.succ (x + c i.succ * d)) =
            h 0 (x + c 0 * d) * (g (x + c 0 * d - c 0 * d) *
              ∏ i : Fin m, h i.succ (x + c 0 * d + (c i.succ - c 0) * d))
          have hsub1 : x + c 0 * d - c 0 * d = x := add_sub_cancel_right x (c 0 * d)
          have hsub2 : ∀ i : Fin m,
              x + c 0 * d + (c i.succ - c 0) * d = x + c i.succ * d := by
            intro i; ring
          simp only [hsub1, hsub2]
          ring
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      let B : ZMod p → ℝ := fun y =>
        ∑ d : ZMod p, g (y - c 0 * d) * ∏ i : Fin m, h i.succ (y + (c i.succ - c 0) * d)
      have hS_sq : S ^ 2 ≤ (p : ℝ) * ∑ y : ZMod p, (B y) ^ 2 := by
        rw [hS_rew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : ZMod p => h 0 y) B
        have hh0 : (∑ y : ZMod p, (h 0 y) ^ 2) ≤ (p : ℝ) := by
          calc
            ∑ y : ZMod p, (h 0 y) ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hy := hh_bd 0 y
              have hsq : |h 0 y| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
              simpa [sq_abs] using hsq
            _ = (p : ℝ) := by simp [ZMod.card]
        have hBnn : (0 : ℝ) ≤ ∑ y : ZMod p, (B y) ^ 2 :=
          Finset.sum_nonneg fun y _ => sq_nonneg _
        exact hcs.trans (mul_le_mul_of_nonneg_right hh0 hBnn)
      -- Step 2: Expand ∑ y (B y)^2 as ∑ t A_t via d' = d + t and x = y - c 0 * d
      let g_t : ZMod p → ZMod p → ℝ := fun t x => g x * g (x - c 0 * t)
      let h_t : ZMod p → Fin m → ZMod p → ℝ := fun t i z =>
        h i.succ z * h i.succ (z + (c i.succ - c 0) * t)
      let A_t : ZMod p → ℝ := fun t =>
        ∑ x : ZMod p, ∑ d : ZMod p, g_t t x * ∏ i : Fin m, h_t t i (x + c i.succ * d)
      have hB_expand : (∑ y : ZMod p, (B y) ^ 2) = ∑ t : ZMod p, A_t t := by
        have hsq_exp : ∀ y : ZMod p, (B y) ^ 2 =
            ∑ d : ZMod p, ∑ t : ZMod p,
              (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                  h i.succ (y + (c i.succ - c 0) * (d + t))) := by
          intro y
          dsimp only [B]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addLeft d).symm _ _ fun d' => ?_
          simp only [Equiv.addLeft_symm_apply, Finset.prod_mul_distrib]
          ring
        simp_rw [hsq_exp]
        calc
          ∑ y : ZMod p, ∑ d : ZMod p, ∑ t : ZMod p,
              (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                  h i.succ (y + (c i.succ - c 0) * (d + t)))
              = ∑ d : ZMod p, ∑ t : ZMod p, ∑ y : ZMod p,
                  (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                    ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                      h i.succ (y + (c i.succ - c 0) * (d + t))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ t : ZMod p, ∑ d : ZMod p, ∑ x : ZMod p,
                g_t t x * ∏ i : Fin m, h_t t i (x + c i.succ * d) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
                refine Fintype.sum_equiv (Equiv.subRight (c 0 * d)) _ _ fun y => ?_
                change (g (y - c 0 * d) * g (y - c 0 * (d + t))) *
                    ∏ i : Fin m, (h i.succ (y + (c i.succ - c 0) * d) *
                      h i.succ (y + (c i.succ - c 0) * (d + t))) =
                  (g (y - c 0 * d) * g (y - c 0 * d - c 0 * t)) *
                    ∏ i : Fin m, (h i.succ (y - c 0 * d + c i.succ * d) *
                      h i.succ (y - c 0 * d + c i.succ * d + (c i.succ - c 0) * t))
                have e1 : y - c 0 * (d + t) = y - c 0 * d - c 0 * t := by ring
                have e2 : ∀ i : Fin m,
                    y + (c i.succ - c 0) * d = y - c 0 * d + c i.succ * d := by
                  intro i; ring
                have e3 : ∀ i : Fin m,
                    y + (c i.succ - c 0) * (d + t) =
                      y - c 0 * d + c i.succ * d + (c i.succ - c 0) * t := by
                  intro i; ring
                simp_rw [e1, e2, e3]
          _ = ∑ t : ZMod p, A_t t := by
                refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
      -- Step 3: Raise S^2 <= p * ∑ t A_t to power 2^m and apply dyadic Jensen + IH
      have hS_pow : S ^ 2 ^ (m + 1) ≤ (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m := by
        have h1 : S ^ 2 ≤ (p : ℝ) * ∑ t : ZMod p, A_t t := hB_expand ▸ hS_sq
        have h2 : (S ^ 2) ^ 2 ^ m ≤ ((p : ℝ) * ∑ t : ZMod p, A_t t) ^ 2 ^ m :=
          pow_le_pow_left₀ (sq_nonneg S) h1 (2 ^ m)
        have hjen := sum_pow_two_pow_le m A_t
        rw [ZMod.card] at hjen
        have hpm : (0 : ℝ) ≤ (p : ℝ) ^ 2 ^ m := by positivity
        have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
          have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
          omega
        calc
          S ^ 2 ^ (m + 1) = (S ^ 2) ^ 2 ^ m := by rw [← pow_mul, mul_comm, ← pow_succ]
          _ ≤ ((p : ℝ) * ∑ t : ZMod p, A_t t) ^ 2 ^ m := h2
          _ = (p : ℝ) ^ 2 ^ m * (∑ t : ZMod p, A_t t) ^ 2 ^ m := mul_pow _ _ _
          _ ≤ (p : ℝ) ^ 2 ^ m * ((p : ℝ) ^ (2 ^ m - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m) :=
                mul_le_mul_of_nonneg_left hjen hpm
          _ = (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m := by
                rw [← mul_assoc, ← pow_add, hexp]
      have hIH_t : ∀ t : ZMod p,
          (A_t t) ^ 2 ^ m ≤
            (p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) *
              ∑ x : ZMod p, ∑ u' : Fin m → ZMod p,
                ∏ w' : Fin m → Bool,
                  g_t t (x + ∑ j : Fin m, if w' j then u' j else 0) := by
        intro t
        apply ih hm (g_t t) (fun i => c i.succ)
        · intro i; exact hc_ne i.succ
        · intro i j hij; exact Fin.succ_injective _ (hc_inj hij)
        · intro i z
          dsimp only [h_t]
          rw [abs_mul]
          calc
            |h i.succ z| * |h i.succ (z + (c i.succ - c 0) * t)|
                ≤ 1 * 1 := mul_le_mul (hh_bd i.succ z)
                  (hh_bd i.succ _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      -- Step 4: Recombine ∑ t Box_m(g_t) = Box_{m+1}(g) via u_0 = - c 0 * t
      have hbox_comb :
          (∑ t : ZMod p, ∑ x : ZMod p, ∑ u' : Fin m → ZMod p,
            ∏ w' : Fin m → Bool,
              g_t t (x + ∑ j : Fin m, if w' j then u' j else 0)) =
            ∑ x : ZMod p, ∑ u : Fin (m + 1) → ZMod p,
              ∏ w : Fin (m + 1) → Bool,
                g (x + ∑ j : Fin (m + 1), if w j then u j else 0) := by
        have hnegc : -(c 0) ≠ 0 := neg_ne_zero.mpr (hc_ne 0)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sum_fin_succ_zmod m]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ (-(c 0)) hnegc) _ _ fun t => ?_
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [prod_fin_succ_bool m]
        refine Finset.prod_congr rfl fun w' _ => ?_
        have hmul_eq : (Equiv.mulLeft₀ (-(c 0)) hnegc) t = -(c 0) * t := rfl
        have hf :
            x + ∑ j : Fin (m + 1),
              (if (Fin.cons false w' : Fin (m + 1) → Bool) j
               then (Fin.cons (-(c 0) * t) u' : Fin (m + 1) → ZMod p) j else 0) =
              x + ∑ j : Fin m, if w' j then u' j else 0 := by
          rw [Fin.sum_univ_succ]
          simp
        have ht :
            x + ∑ j : Fin (m + 1),
              (if (Fin.cons true w' : Fin (m + 1) → Bool) j
               then (Fin.cons (-(c 0) * t) u' : Fin (m + 1) → ZMod p) j else 0) =
              x + (∑ j : Fin m, if w' j then u' j else 0) - c 0 * t := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, ite_true]
          ring
        dsimp only [g_t]
        rw [hmul_eq, hf, ht]
      have hexp_tot : (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - (m + 1)) = 2 ^ (m + 2) - (m + 2) := by
        have hge : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        have h2m2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
        omega
      calc
        S ^ 2 ^ (m + 1)
            ≤ (p : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ t : ZMod p, (A_t t) ^ 2 ^ m := hS_pow
        _ ≤ (p : ℝ) ^ (2 ^ (m + 1) - 1) *
              ∑ t : ZMod p, ((p : ℝ) ^ (2 ^ (m + 1) - (m + 1)) *
                ∑ x : ZMod p, ∑ u' : Fin m → ZMod p,
                  ∏ w' : Fin m → Bool,
                    g_t t (x + ∑ j : Fin m, if w' j then u' j else 0)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hIH_t t) (by positivity)
        _ = (p : ℝ) ^ (2 ^ (m + 2) - (m + 2)) *
              ∑ x : ZMod p, ∑ u : Fin (m + 1) → ZMod p,
                ∏ w : Fin (m + 1) → Bool,
                  g (x + ∑ j : Fin (m + 1), if w j then u j else 0) := by
              rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, hexp_tot, hbox_comb]

/-- Exact telescoping identity for finite products indexed by `Fin n`. -/
lemma prod_sub_prod_fin (n : ℕ) (a b : Fin n → ℝ) :
    (∏ i : Fin n, b i) - (∏ i : Fin n, a i) =
      ∑ r : Fin n,
        ∏ i : Fin n, if i < r then a i else if i = r then b i - a i else b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hhead :
        (∏ i : Fin (n + 1),
          if i < 0 then a i else if i = 0 then b i - a i else b i) =
          (b 0 - a 0) * ∏ j : Fin n, b j.succ := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero]
    have htail : ∀ r : Fin n,
        (∏ i : Fin (n + 1),
          if i < r.succ then a i else if i = r.succ then b i - a i else b i) =
          a 0 * ∏ j : Fin n,
            if j < r then a j.succ else if j = r then b j.succ - a j.succ else b j.succ := by
      intro r
      rw [Fin.prod_univ_succ]
      have h0 : (0 : Fin (n + 1)) < r.succ := Fin.succ_pos r
      simp only [h0, ↓reduceIte, Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [hhead]
    simp_rw [htail]
    rw [← Finset.mul_sum, ← ih (fun j => a j.succ) (fun j => b j.succ)]
    ring

/-- Any `k`-AP-free subset `A` of `ZMod p` (`p >= k >= 5`) with `alpha^(k-1) >= 2 / p`
has a large Gowers `U^{k-1}` box sum for its balanced function `f = 1_A - alpha`. -/
lemma gowers_lower_bound_of_ap_free {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k) (hkp : k ≤ p)
    (A : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A)
    (hlarge : 2 / (p : ℝ) ≤ ((A.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (A.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
    (α ^ k / (2 * ((k : ℝ) - 1))) ^ 2 ^ (k - 1) * (p : ℝ) ^ k ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ w : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if w j then h j else 0) := by
  dsimp only
  set s := k - 1 with hs_def
  have hks : k = s + 1 := by omega
  have hs1 : 1 ≤ s := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  set α : ℝ := (A.card : ℝ) / (p : ℝ)
  set ind : ZMod p → ℝ := fun x => if x ∈ A then (1 : ℝ) else 0
  set f : ZMod p → ℝ := fun x => ind x - α
  have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
    have h1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
    rw [ZMod.card] at h1
    exact_mod_cast h1
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr hA_le_p
  have hind_bd : ∀ x, |ind x| ≤ 1 := by
    intro x; dsimp only [ind]; split_ifs <;> norm_num
  have hf_sum : ∑ x : ZMod p, f x = 0 := by
    dsimp only [f, ind]
    rw [Finset.sum_sub_distrib, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    dsimp only [α]
    field_simp
    ring
  -- Count k-APs in A: only d = 0 survives
  have hcount_A :
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), ind (x + (i.val : ZMod p) * d)) =
        (A.card : ℝ) := by
    have hterm : ∀ x d : ZMod p,
        (∏ i : Fin (s + 1), ind (x + (i.val : ZMod p) * d)) =
          if d = 0 then ind x else 0 := by
      intro x d
      by_cases hd : d = 0
      · subst hd
        simp only [mul_zero, add_zero, ↓reduceIte, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        dsimp only [ind]
        split_ifs
        · simp
        · exact zero_pow (Nat.succ_ne_zero s)
      · rw [if_neg hd]
        by_contra hne
        have hall : ∀ i : Fin (s + 1), x + (i.val : ZMod p) * d ∈ A := by
          intro i
          by_contra hnot
          apply hne
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [ind, hnot]
        exact hfree ⟨x, d, hd, fun i hi => hall ⟨i, by omega⟩⟩
    simp_rw [hterm]
    calc
      ∑ x : ZMod p, ∑ d : ZMod p, (if d = 0 then ind x else 0)
          = ∑ x : ZMod p, ind x := by
              refine Finset.sum_congr rfl fun x _ => by simp
      _ = (A.card : ℝ) := by
            dsimp only [ind]
            rw [Finset.sum_boole]
            simp
  have hcount_const :
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ _i : Fin (s + 1), α) = (p : ℝ) ^ 2 * α ^ (s + 1) := by
    simp [ZMod.card, sq, mul_assoc]
  -- Telescoping difference
  let T : Fin (s + 1) → ℝ := fun r =>
    ∑ x : ZMod p, ∑ d : ZMod p,
      ∏ i : Fin (s + 1),
        if i < r then α
        else if i = r then f (x + (i.val : ZMod p) * d)
        else ind (x + (i.val : ZMod p) * d)
  have htele : (A.card : ℝ) - (p : ℝ) ^ 2 * α ^ (s + 1) = ∑ r : Fin (s + 1), T r := by
    rw [← hcount_A, ← hcount_const, ← Finset.sum_sub_distrib]
    have hinner : ∀ x : ZMod p,
        (∑ d : ZMod p, ∏ i : Fin (s + 1), ind (x + (i.val : ZMod p) * d)) -
          (∑ d : ZMod p, ∏ _i : Fin (s + 1), α) =
          ∑ r : Fin (s + 1), ∑ d : ZMod p,
            ∏ i : Fin (s + 1),
              if i < r then α
              else if i = r then f (x + (i.val : ZMod p) * d)
              else ind (x + (i.val : ZMod p) * d) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      trans ∑ d : ZMod p, ∑ r : Fin (s + 1),
          ∏ i : Fin (s + 1),
            if i < r then α
            else if i = r then f (x + (i.val : ZMod p) * d)
            else ind (x + (i.val : ZMod p) * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        exact prod_sub_prod_fin (s + 1) (fun _ => α) (fun i => ind (x + (i.val : ZMod p) * d))
      · exact Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  -- The last telescoping term T (Fin.last s) vanishes because ∑ f = 0
  have hT_last : T (Fin.last s) = 0 := by
    dsimp only [T]
    have hprod : ∀ x d : ZMod p,
        (∏ i : Fin (s + 1),
          if i < Fin.last s then α
          else if i = Fin.last s then f (x + (i.val : ZMod p) * d)
          else ind (x + (i.val : ZMod p) * d)) =
          f (x + ((Fin.last s).val : ZMod p) * d) * α ^ s := by
      intro x d
      rw [Fin.prod_univ_castSucc]
      have hlt : ∀ j : Fin s, j.castSucc < Fin.last s := fun j => Fin.castSucc_lt_last j
      simp [hlt, mul_comm]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← Finset.sum_mul]
    have hshift :
        (∑ x : ZMod p, f (x + ((Fin.last s).val : ZMod p) * d)) = ∑ y : ZMod p, f y :=
      Fintype.sum_equiv (Equiv.addRight (((Fin.last s).val : ZMod p) * d)) _ _ fun _ => rfl
    rw [hshift, hf_sum, zero_mul]
  -- Bound each remaining term T r.castSucc via gvn_unnorm
  let Box : ℝ :=
    ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
      ∏ w : Fin s → Bool, f (x + ∑ j : Fin s, if w j then h j else 0)
  have hT_bound : ∀ r : Fin (s + 1),
      (T r) ^ 2 ^ s ≤ (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box := by
    intro r
    let c : Fin s → ZMod p := fun j =>
      ((r.succAbove j).val : ZMod p) - (r.val : ZMod p)
    have hc_ne : ∀ j : Fin s, c j ≠ 0 := by
      intro j h0
      have heq : (((r.succAbove j).val : ℕ) : ZMod p) = ((r.val : ℕ) : ZMod p) :=
        sub_eq_zero.mp h0
      have hlt1 : (r.succAbove j).val < p := by have := (r.succAbove j).isLt; omega
      have hlt2 : r.val < p := by have := r.isLt; omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Fin.succAbove_ne r j (Fin.ext hval)
    have hc_inj : Function.Injective c := by
      intro j₁ j₂ h12
      have heq : (((r.succAbove j₁).val : ℕ) : ZMod p) = (((r.succAbove j₂).val : ℕ) : ZMod p) := by
        linear_combination h12
      have hlt1 : (r.succAbove j₁).val < p := by have := (r.succAbove j₁).isLt; omega
      have hlt2 : (r.succAbove j₂).val < p := by have := (r.succAbove j₂).isLt; omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
      exact Fin.succAbove_right_injective (Fin.ext hval)
    let h : Fin s → ZMod p → ℝ := fun j z =>
      if r.succAbove j < r then α else ind z
    have hh_bd : ∀ j z, |h j z| ≤ 1 := by
      intro j z
      dsimp only [h]
      split_ifs
      · rwa [abs_of_nonneg hα0]
      · exact hind_bd z
    have hT_rew :
        T r = ∑ x : ZMod p, ∑ d : ZMod p, f x * ∏ j : Fin s, h j (x + c j * d) := by
      dsimp only [T]
      rw [Finset.sum_comm]
      trans ∑ d : ZMod p, ∑ x : ZMod p, f x * ∏ j : Fin s, h j (x + c j * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        refine Fintype.sum_equiv (Equiv.addRight ((r.val : ZMod p) * d)) _ _ fun x => ?_
        change (∏ i : Fin (s + 1),
            if i < r then α
            else if i = r then f (x + (i.val : ZMod p) * d)
            else ind (x + (i.val : ZMod p) * d)) =
          f (x + (r.val : ZMod p) * d) * ∏ j : Fin s, h j ((x + (r.val : ZMod p) * d) + c j * d)
        rw [Fin.prod_univ_succAbove _ r]
        have hr_lt : ¬ (r < r) := lt_irrefl r
        simp only [hr_lt, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : r.succAbove j ≠ r := Fin.succAbove_ne r j
        dsimp only [h, c]
        by_cases hlt : r.succAbove j < r
        · simp [hlt]
        · simp only [hlt, hne, ↓reduceIte]
          congr 1
          ring
      · exact Finset.sum_comm
    exact hT_rew ▸ gvn_unnorm s hs1 f c hc_ne hc_inj h hh_bd
  -- Combine the s remaining terms T j.castSucc via dyadic Jensen
  have hdiff_eq : (p : ℝ) ^ 2 * α ^ (s + 1) - (A.card : ℝ) = - ∑ j : Fin s, T j.castSucc := by
    have hsplit : ∑ r : Fin (s + 1), T r = (∑ j : Fin s, T j.castSucc) + T (Fin.last s) :=
      Fin.sum_univ_castSucc T
    rw [hT_last, add_zero] at hsplit
    linarith [htele, hsplit]
  have hdiff_ge : (p : ℝ) ^ 2 * α ^ (s + 1) / 2 ≤ (p : ℝ) ^ 2 * α ^ (s + 1) - (A.card : ℝ) := by
    have hAeq : (A.card : ℝ) = α * (p : ℝ) := (div_mul_cancel₀ _ hp_pos.ne').symm
    have hmul : 2 * (A.card : ℝ) ≤ (p : ℝ) ^ 2 * α ^ (s + 1) := by
      have h1 : (p : ℝ) ^ 2 * α * (2 / (p : ℝ)) ≤ (p : ℝ) ^ 2 * α * α ^ s :=
        mul_le_mul_of_nonneg_left hlarge (mul_nonneg (sq_nonneg _) hα0)
      have h2 : (p : ℝ) ^ 2 * α * (2 / (p : ℝ)) = 2 * (A.card : ℝ) := by
        rw [hAeq]; field_simp
      have h3 : (p : ℝ) ^ 2 * α * α ^ s = (p : ℝ) ^ 2 * α ^ (s + 1) := by
        rw [pow_succ']; ring
      linarith
    linarith
  have heven : Even (2 ^ s) := Even.pow_of_ne_zero even_two (by omega)
  have hmain_pow :
      ((p : ℝ) ^ 2 * α ^ (s + 1) / 2) ^ 2 ^ s ≤
        (s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box := by
    have h1 : ((p : ℝ) ^ 2 * α ^ (s + 1) / 2) ^ 2 ^ s ≤
        (- ∑ j : Fin s, T j.castSucc) ^ 2 ^ s :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hα0 _)) (by norm_num))
        (hdiff_ge.trans_eq hdiff_eq) (2 ^ s)
    rw [heven.neg_pow] at h1
    have hjen := sum_pow_two_pow_le s (fun j : Fin s => T j.castSucc)
    rw [Fintype.card_fin] at hjen
    have hsum_le :
        (∑ j : Fin s, (T j.castSucc) ^ 2 ^ s) ≤
          (s : ℝ) * ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box) := by
      calc
        ∑ j : Fin s, (T j.castSucc) ^ 2 ^ s
            ≤ ∑ _j : Fin s, ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box) :=
              Finset.sum_le_sum fun j _ => hT_bound j.castSucc
        _ = (s : ℝ) * ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box) := by simp
    have hs_exp : (s : ℝ) ^ (2 ^ s - 1) * (s : ℝ) = (s : ℝ) ^ 2 ^ s := by
      have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      rw [← pow_succ, Nat.sub_add_cancel h2s]
    calc
      ((p : ℝ) ^ 2 * α ^ (s + 1) / 2) ^ 2 ^ s
          ≤ (∑ j : Fin s, T j.castSucc) ^ 2 ^ s := h1
      _ ≤ (s : ℝ) ^ (2 ^ s - 1) * ∑ j : Fin s, (T j.castSucc) ^ 2 ^ s := hjen
      _ ≤ (s : ℝ) ^ (2 ^ s - 1) *
            ((s : ℝ) * ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * Box := by
            rw [← mul_assoc, ← mul_assoc, hs_exp]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hs_cast : ((k : ℝ) - 1) = (s : ℝ) := by
    have : (k : ℝ) = (s : ℝ) + 1 := by exact_mod_cast hks
    linarith
  have hfactor_pos : (0 : ℝ) < (s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) := by
    positivity
  have hlhs_mul :
      ((s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1))) *
        ((α ^ (s + 1) / (2 * (s : ℝ))) ^ 2 ^ s * (p : ℝ) ^ (s + 1)) =
        ((p : ℝ) ^ 2 * α ^ (s + 1) / 2) ^ 2 ^ s := by
    have hp_exp : (2 ^ (s + 1) - (s + 1)) + (s + 1) = 2 ^ (s + 1) := by
      have : s + 1 ≤ 2 ^ (s + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      omega
    have hmul_s : (s : ℝ) * (α ^ (s + 1) / (2 * (s : ℝ))) = α ^ (s + 1) / 2 := by
      field_simp
    have hp_sq : (p : ℝ) ^ 2 ^ (s + 1) = ((p : ℝ) ^ 2) ^ 2 ^ s := by
      rw [← pow_mul, mul_comm, ← pow_succ]
    calc
      ((s : ℝ) ^ 2 ^ s * (p : ℝ) ^ (2 ^ (s + 1) - (s + 1))) *
          ((α ^ (s + 1) / (2 * (s : ℝ))) ^ 2 ^ s * (p : ℝ) ^ (s + 1))
          = ((s : ℝ) ^ 2 ^ s * (α ^ (s + 1) / (2 * (s : ℝ))) ^ 2 ^ s) *
              ((p : ℝ) ^ (2 ^ (s + 1) - (s + 1)) * (p : ℝ) ^ (s + 1)) := by ring
      _ = ((s : ℝ) * (α ^ (s + 1) / (2 * (s : ℝ)))) ^ 2 ^ s *
              (p : ℝ) ^ ((2 ^ (s + 1) - (s + 1)) + (s + 1)) := by
            rw [← mul_pow, ← pow_add]
      _ = (α ^ (s + 1) / 2) ^ 2 ^ s * ((p : ℝ) ^ 2) ^ 2 ^ s := by
            rw [hmul_s, hp_exp, hp_sq]
      _ = ((p : ℝ) ^ 2 * α ^ (s + 1) / 2) ^ 2 ^ s := by
            rw [← mul_pow]; congr 1; ring
  have hgoal_s : (α ^ (s + 1) / (2 * (s : ℝ))) ^ 2 ^ s * (p : ℝ) ^ (s + 1) ≤ Box := by
    apply le_of_mul_le_mul_left _ hfactor_pos
    rw [hlhs_mul]
    exact hmain_pow
  rw [hs_cast, hks]
  exact hgoal_s

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨C₁, C₂, hC₁, hC₂, hinv⟩ := h1 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hcorr⟩ := h2 k hk C₁ C₂ hC₁ hC₂
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  let C_poly : ℝ := 2 * Real.exp (((k : ℝ) - 1) * c ^ 2 / 4)
  let C_small : ℝ := Real.exp (c * Real.log (k : ℝ) ^ ε')
  let C' : ℝ := max (max C C_poly) C_small
  have hC'_pos : 0 < C' :=
    lt_of_lt_of_le hC ((le_max_left C C_poly).trans (le_max_left _ C_small))
  refine ⟨C', c, ε', hC'_pos, hc, hε'_pos, fun p hp A hfree => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  by_cases hkp : k ≤ p
  · -- Large primes: k <= p (in particular p >= 5 > e, so log p >= 1)
    have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
      have hexp1 : Real.exp 1 < (p : ℝ) := by
        have h1 := Real.exp_one_lt_d9
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hexp1.le
    by_cases hA0 : A.card = 0
    · rw [hA0, Nat.cast_zero]
      positivity
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
      have : Fact p.Prime := ⟨hp⟩
      let α : ℝ := (A.card : ℝ) / (p : ℝ)
      have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
        have h1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
        rw [ZMod.card] at h1
        exact_mod_cast h1
      have hα_pos : 0 < α := by
        dsimp only [α]
        have : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
        positivity
      have hα_le1 : α ≤ 1 := (div_le_one hp_pos).mpr hA_le_p
      by_cases hlarge : 2 / (p : ℝ) ≤ α ^ (k - 1)
      · -- Main regime: generalized von Neumann -> H1 (Gowers local inverse) -> H2
        let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
        have hf_bd : ∀ x, |f x| ≤ 1 := by
          intro x
          dsimp only [f]
          split_ifs
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
          · exact abs_le.mpr ⟨by linarith, by linarith⟩
        let δ : ℝ := α ^ k / (2 * ((k : ℝ) - 1))
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        have hδ_le1 : δ ≤ 1 := by
          dsimp only [δ]
          rw [div_le_one (by positivity)]
          have hαk : α ^ k ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
          have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hbox := gowers_lower_bound_of_ap_free hk hkp A hfree hlarge
        have hwit := hinv p hkp f hf_bd δ hδ_pos hδ_le1 hbox
        have hbound := hcorr p hp hkp A hfree hApos hwit
        have hrpow : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) ^ ε :=
          Real.rpow_le_rpow_of_exponent_le hlogp_ge1 hε'_le
        have hexp : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤
            Real.exp (-c * Real.log (p : ℝ) ^ ε') :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hC_le : C ≤ C' := (le_max_left C C_poly).trans (le_max_left _ C_small)
        calc
          (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hbound
          _ ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hC_le hp_pos.le) hexp
                  (Real.exp_pos _).le (by positivity)
      · -- Sparse polynomial-saving regime: alpha^(k-1) < 2 / p
        have hlt : α ^ (k - 1) < 2 / (p : ℝ) := lt_of_not_ge hlarge
        have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_le : (α / 2) ^ (k - 1) ≤ (Real.exp (-Real.log (p : ℝ) / ((k : ℝ) - 1))) ^ (k - 1) := by
          have h1 : (α / 2) ^ (k - 1) ≤ 1 / (p : ℝ) := by
            rw [div_pow]
            have hnum : α ^ (k - 1) ≤ 2 / (p : ℝ) := hlt.le
            have hden : 2 / (p : ℝ) / (2 : ℝ) ^ (k - 1) ≤ 2 / (p : ℝ) / 2 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h2pow
            calc
              α ^ (k - 1) / (2 : ℝ) ^ (k - 1)
                  ≤ (2 / (p : ℝ)) / (2 : ℝ) ^ (k - 1) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ (2 / (p : ℝ)) / 2 := hden
              _ = 1 / (p : ℝ) := by field_simp
          have h2 : (Real.exp (-Real.log (p : ℝ) / ((k : ℝ) - 1))) ^ (k - 1) = 1 / (p : ℝ) := by
            rw [← Real.exp_nat_mul]
            have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [hkm]
            have hcancel : ((k : ℝ) - 1) * (-Real.log (p : ℝ) / ((k : ℝ) - 1)) = -Real.log (p : ℝ) := by
              field_simp
            rw [hcancel, Real.exp_neg, Real.exp_log hp_pos, one_div]
          exact h1.trans_eq h2.symm
        have hα_exp : α ≤ 2 * Real.exp (-Real.log (p : ℝ) / ((k : ℝ) - 1)) := by
          have hhalf := le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (Real.exp_pos _).le hpow_le
          linarith
        have hsqrt : Real.log (p : ℝ) ^ ε' ≤ Real.sqrt (Real.log (p : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hlogp_ge1 hε'_half
        have hamgm : c * Real.log (p : ℝ) ^ ε' ≤
            Real.log (p : ℝ) / ((k : ℝ) - 1) + ((k : ℝ) - 1) * c ^ 2 / 4 := by
          have hsq : 0 ≤ (2 * Real.sqrt (Real.log (p : ℝ)) - c * ((k : ℝ) - 1)) ^ 2 :=
            sq_nonneg _
          have hrt : Real.sqrt (Real.log (p : ℝ)) ^ 2 = Real.log (p : ℝ) :=
            Real.sq_sqrt hlogp_nn
          have hlin : c * ((k : ℝ) - 1) * Real.sqrt (Real.log (p : ℝ)) ≤
              Real.log (p : ℝ) + ((k : ℝ) - 1) ^ 2 * c ^ 2 / 4 := by
            nlinarith
          have hdiv : c * Real.sqrt (Real.log (p : ℝ)) ≤
              Real.log (p : ℝ) / ((k : ℝ) - 1) + ((k : ℝ) - 1) * c ^ 2 / 4 := by
            have hmul := (le_div_iff₀ hk1_pos).mpr (show c * Real.sqrt (Real.log (p : ℝ)) * ((k : ℝ) - 1) ≤
                Real.log (p : ℝ) + ((k : ℝ) - 1) ^ 2 * c ^ 2 / 4 by linarith)
            have hrhs : (Real.log (p : ℝ) + ((k : ℝ) - 1) ^ 2 * c ^ 2 / 4) / ((k : ℝ) - 1) =
                Real.log (p : ℝ) / ((k : ℝ) - 1) + ((k : ℝ) - 1) * c ^ 2 / 4 := by
              field_simp
            exact hmul.trans_eq hrhs
          nlinarith
        have hexp_le :
            Real.exp (-Real.log (p : ℝ) / ((k : ℝ) - 1)) ≤
              Real.exp (((k : ℝ) - 1) * c ^ 2 / 4) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        have hAeq : (A.card : ℝ) = α * (p : ℝ) := by dsimp only [α]; field_simp
        have hCpoly_le : C_poly ≤ C' := (le_max_right C C_poly).trans (le_max_left _ C_small)
        calc
          (A.card : ℝ) = α * (p : ℝ) := hAeq
          _ ≤ (2 * Real.exp (-Real.log (p : ℝ) / ((k : ℝ) - 1))) * (p : ℝ) :=
                mul_le_mul_of_nonneg_right hα_exp hp_pos.le
          _ ≤ (2 * (Real.exp (((k : ℝ) - 1) * c ^ 2 / 4) *
                Real.exp (-c * Real.log (p : ℝ) ^ ε'))) * (p : ℝ) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hp_pos.le
          _ = C_poly * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
                dsimp only [C_poly]; ring
          _ ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCpoly_le hp_pos.le) (Real.exp_pos _).le
  · -- Small primes: p < k
    have : NeZero p := ⟨hp.ne_zero⟩
    have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have h1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
      rw [ZMod.card] at h1
      exact_mod_cast h1
    have hpk : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show p ≤ k by omega)
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hp_pos hpk
    have hrpow_le : Real.log (p : ℝ) ^ ε' ≤ Real.log (k : ℝ) ^ ε' :=
      Real.rpow_le_rpow hlogp_nn hlog_le hε'_pos.le
    have h1_le : 1 ≤ C_small * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
      dsimp only [C_small]
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hCsmall_le : C_small ≤ C' := le_max_right _ C_small
    calc
      (A.card : ℝ) ≤ (p : ℝ) := hA_le_p
      _ = 1 * (p : ℝ) := (one_mul _).symm
      _ ≤ (C_small * Real.exp (-c * Real.log (p : ℝ) ^ ε')) * (p : ℝ) :=
            mul_le_mul_of_nonneg_right h1_le hp_pos.le
      _ = C_small * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by ring
      _ ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε') := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCsmall_le hp_pos.le) (Real.exp_pos _).le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2
