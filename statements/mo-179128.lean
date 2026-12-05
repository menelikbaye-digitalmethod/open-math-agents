import Mathlib

/-!
# Extension of the product formula for valuations to a simultaneous completion
Source: https://mathoverflow.net/questions/179128
Credit: @Aryan-Poonacha
I was wondering if this can be done in order to build a field where a “product formula” for valuation holds $\prod_v |x|_v=1$, and which is complete for all valuations $|\cdot|_v$.
No. The algebraic unit 1+√2 obstructs the formula. I read the question on
2026-11-29 UTC. No answers or comments were displayed. The answer and
proof are this submission's own. The motivation about algebraic dynamics
does not add a separate mathematical ask.

The norm supplies the single archimedean place, with one normalized finite place per rational prime.
For nonzero x the product formula says that the finite-place product converges to the inverse archimedean norm.
-/
namespace OMA.S_mo_179128

universe u

theorem main :
    ¬ ∃ (K : Type u) (hK : NormedField K),
      letI : NormedField K := hK
      ∃ h₀ : CharZero K,
        letI : CharZero K := h₀
        ∃ v : {p : ℕ // Nat.Prime p} → AbsoluteValue K ℝ,
          CompleteSpace K ∧
          (∀ q : ℚ, ‖(q : K)‖ = ‖(q : ℝ)‖) ∧
          (∀ (p : {p : ℕ // Nat.Prime p}) (q : ℚ),
            letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
            v p (q : K) = ‖(q : Padic p.val)‖) ∧
          (∀ p (x y : K), v p (x + y) ≤ max (v p x) (v p y)) ∧
          (∀ p (s : ℕ → K),
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
              v p (s m - s n) < ε) →
            ∃ a : K, Filter.Tendsto (fun n => v p (s n - a)) Filter.atTop (nhds 0)) ∧
          (∀ x : K, x ≠ 0 → HasProd (fun p => v p x) (‖x‖⁻¹)) := by
  sorry

end OMA.S_mo_179128
