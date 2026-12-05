import OMAStatements.S_oeis_a003625

open Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a003625.main := by
  intro p hp
  have hd : (X ^ 2 + X + 2 : (ZMod p)[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  have hne : (X ^ 2 + X + 2 : (ZMod p)[X]) ≠ 0 := fun h => by simp [h] at hd
  simp [mem_roots hne]
  obtain rfl | h2 := eq_or_ne p 2
  · exact iff_of_false (by decide) fun h => h 0 rfl
  obtain rfl | h7 := eq_or_ne p 7
  · exact iff_of_false (by decide) fun h => h 3 rfl
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hc : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]))
  have q : legendreSym p 7 = (-1) ^ (7 / 2 * (p / 2)) * legendreSym 7 p :=
    legendreSym.quadratic_reciprocity' (by decide) h2
  have e : (∀ x : ZMod p, ¬ x ^ 2 + x + 2 = 0) ↔ legendreSym p (-7) = -1 := by
    rw [legendreSym.eq_neg_one_iff, ← not_exists, not_iff_not]
    push_cast
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨2 * x + 1, by linear_combination -4 * hx⟩
    · rintro ⟨y, hy⟩
      exact ⟨(y - 1) * 2⁻¹, by linear_combination (-(2 : ZMod p)⁻¹ ^ 2) * hy - (2⁻¹ * y + 3 * 2⁻¹ + 2) * hc⟩
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.2 h2
  rw [e, legendreSym.at_neg h2, ZMod.χ₄_eq_neg_one_pow hodd, q, ← mul_assoc, ← pow_add,
    show p / 2 + 7 / 2 * (p / 2) = 2 * (2 * (p / 2)) by omega, pow_mul, neg_one_sq, one_pow, one_mul,
    legendreSym.mod 7 p]
  have key : ∀ r : ℕ, r < 7 → r ≠ 0 → (r = 3 ∨ r = 5 ∨ r = 6 ↔
      (haveI := Fact.mk (by norm_num : Nat.Prime 7); legendreSym 7 ((r : ℕ) : ℤ) = -1)) := by decide +kernel
  exact_mod_cast key (p % 7) (by omega)
    fun h => h7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 (Nat.dvd_of_mod_eq_zero h)).symm
