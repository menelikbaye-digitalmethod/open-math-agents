import FormalConjectures.Wikipedia.Transcendental
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Separate algebraic real values having a positive rational power from
values with a non-torsion ratio between conjugates. -/

open Polynomial

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1

private theorem common_power (s : Multiset ℂ) (a : ℂ)
    (h : ∀ z ∈ s, ∃ k : ℕ, 0 < k ∧ z^k = a^k) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ s, z^k = a^k := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | cons z s ih =>
    obtain ⟨k, hk, hz⟩ := h z (Multiset.mem_cons_self _ _)
    obtain ⟨m, hm, hs⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    refine ⟨k*m, Nat.mul_pos hk hm, ?_⟩
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · rw [pow_mul, hz, pow_mul]
    · rw [mul_comm k m, pow_mul, hs y hy, pow_mul]

private theorem multiset_prod_pow (s : Multiset ℂ) (a : ℂ) (k : ℕ)
    (h : ∀ z ∈ s, z^k = a^k) :
    s.prod^k = a^(s.card*k) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, mul_pow, h z (Multiset.mem_cons_self _ _),
      ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)), Multiset.card_cons,
      Nat.succ_mul, pow_add, mul_comm]

private theorem rational_power_of_conjugate_powers {a : ℝ} (ha : IsIntegral ℚ a)
    (h : ∀ z : ℂ, aeval z (minpoly ℚ a) = 0 →
      ∃ k : ℕ, 0 < k ∧ z^k = (a : ℂ)^k) :
    ∃ k : ℕ, 0 < k ∧ ∃ q : ℚ, a^k = (q : ℝ) := by
  classical
  let p := (minpoly ℚ a).map (algebraMap ℚ ℂ)
  have hp : p.Monic := (minpoly.monic ha).map _
  have hs : p.Splits := IsAlgClosed.splits _
  have hdeg : p.natDegree = (minpoly ℚ a).natDegree := by
    exact natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
  have hcard : 0 < p.roots.card := by
    rw [← hs.natDegree_eq_card_roots, hdeg]
    exact minpoly.natDegree_pos ha
  have hroot (z : ℂ) (hz : z ∈ p.roots) : aeval z (minpoly ℚ a) = 0 := by
    simpa only [p, eval_map_algebraMap, IsRoot.def] using (mem_roots hp.ne_zero).1 hz
  obtain ⟨k, hk, hpow⟩ := common_power p.roots (a : ℂ) fun z hz => h z (hroot z hz)
  let q : ℚ := (-1)^p.natDegree * (minpoly ℚ a).coeff 0
  have hprod : (q : ℂ) = p.roots.prod := by
    calc
      (q : ℂ) = (-1 : ℂ)^p.natDegree * p.coeff 0 := by simp [q, p]
      _ = p.roots.prod := by
        rw [hs.coeff_zero_eq_prod_roots_of_monic hp, ← mul_assoc, ← mul_pow]
        simp
  refine ⟨p.roots.card*k, Nat.mul_pos hcard hk, q^k, ?_⟩
  have heq : (a : ℂ)^(p.roots.card*k) = ((q^k : ℚ) : ℂ) := by
    rw [Rat.cast_pow, hprod, multiset_prod_pow _ _ _ hpow]
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow, Complex.ofReal_ratCast] using heq)

/-- Exclude a positive rational power of the exponential using only real logarithms
of positive rationals. -/
def H1 : Prop :=
  ∀ (k : ℕ) (q : ℚ), 0 < k → 1 < q → (k : ℝ) * Real.pi^2 ≠ Real.log (q : ℝ)

/-- Exclude a real algebraic logarithm when its conjugate exponents cannot all be
made equal by taking positive powers. -/
def H2 : Prop :=
  ∀ a : ℝ, 1 < a → IsIntegral ℚ a →
    ∀ z : ℂ, aeval z (minpoly ℚ a) = 0 →
    (∀ k : ℕ, 0 < k → z^k ≠ (a : ℂ)^k) → Real.log a ≠ Real.pi^2

theorem main : H1 → H2 → type_of% @Transcendental.exp_pow_pi_sq_transcendental := by
  intro hRat hConj hAlg
  let a := Real.exp (Real.pi^2)
  have ha : IsIntegral ℚ a := hAlg.isIntegral
  have ha1 : 1 < a := Real.one_lt_exp_iff.2 (by positivity)
  have haLog : Real.log a = Real.pi^2 := Real.log_exp _
  by_cases h : ∃ z : ℂ, aeval z (minpoly ℚ a) = 0 ∧
      ∀ k : ℕ, 0 < k → z^k ≠ (a : ℂ)^k
  · obtain ⟨z, hz, hpow⟩ := h
    exact hConj a ha1 ha z hz hpow haLog
  have hpow (z : ℂ) (hz : aeval z (minpoly ℚ a) = 0) :
      ∃ k : ℕ, 0 < k ∧ z^k = (a : ℂ)^k := by
    by_contra! hn
    exact h ⟨z, hz, hn⟩
  obtain ⟨k, hk, q, hq⟩ := rational_power_of_conjugate_powers ha hpow
  have hexp : Real.exp ((k : ℝ) * Real.pi^2) = (q : ℝ) := by
    rw [Real.exp_nat_mul, ← hq]
  have hq1 : 1 < q := by
    have hl : 1 < (q : ℝ) := hexp ▸ Real.one_lt_exp_iff.2 (by positivity)
    exact_mod_cast hl
  exact hRat k q hk hq1 (by rw [← hexp, Real.log_exp])

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1
