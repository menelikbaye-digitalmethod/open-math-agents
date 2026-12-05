import OMAStatements.S_mo_13472
import Mathlib.RingTheory.Norm.Basic
import Mathlib.NumberTheory.NumberField.Basic

-- Problem: finitely many primes with small period of an algebraic integer (MathOverflow 13472)
-- Upstream: formal-conjectures statements/mo-13472.lean (declaration OMA.S_mo_13472.main)
-- Credit: @yhay81
-- If a^d ≡ 1 mod p, then p divides a^d - 1 ≠ 0 in 𝓞 K, so p divides the integer
-- N(a^d - 1) ≠ 0; for d ≤ n there are finitely many such p.

open NumberField

namespace OMA.P13472

theorem dvd_norm (K : Type) [Field K] [NumberField K] (x : 𝓞 K) (p : ℕ)
    (h : (p : 𝓞 K) ∣ x) : p ∣ (Algebra.norm ℤ x).natAbs := by
  obtain ⟨y, rfl⟩ := h
  rw [← Int.natCast_dvd, map_mul]
  apply Dvd.dvd.mul_right
  have e : ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [e, Algebra.norm_algebraMap]
  apply dvd_pow_self
  exact (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne'

end OMA.P13472

open OMA.P13472 in
theorem OMA.solution : type_of% @OMA.S_mo_13472.main := by
  intro K _ _ a ha hroot n
  classical
  let N : ℕ → ℕ := fun d => (Algebra.norm ℤ (a ^ d - 1)).natAbs
  have hN : ∀ d, 0 < d → N d ≠ 0 := by
    intro d hd
    simp only [N, ne_eq, Int.natAbs_eq_zero]
    rw [Algebra.norm_eq_zero_iff]
    exact sub_ne_zero.2 (hroot d hd)
  refine Set.Finite.subset ((Finset.Icc 1 n).finite_toSet.biUnion
    (fun d _ => (Nat.divisors (N d)).finite_toSet)) ?_
  rintro p ⟨hp, d, hd0, hdn, hpd⟩
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Nat.mem_divisors]
  refine ⟨d, ⟨hd0, hdn⟩, ?_, hN d hd0⟩
  rw [← map_pow, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton] at hpd
  exact dvd_norm K _ p hpd
