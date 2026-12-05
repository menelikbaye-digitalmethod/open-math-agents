import OMAStatements.S_mo_195523
import Mathlib

/-!
Disproof of mo-195523: (P1) and (P2) are not equivalent for cancellative semigroups.
Take the semigroup of affine maps `x ↦ 2 ^ k * x + b` (`k : ℕ`, `b : ℤ`) under composition,
the Baumslag–Solitar-type semigroup suggested in the comments. The set
`{x ↦ 2x, x ↦ 2x + 1}` is left-cancellable in the power semigroup (the parity of the constant term
recovers the left factor), so (P1) fails. No set with two elements `a₀ ≠ a₁` is
right-cancellable: with `t = (x ↦ 2 ^ N x)`, `N = k(a₀) + k(a₁)`, every `t * a` equals
`t' * a'` for another `a' ∈ A` and `t' ≠ t`, so `S * A = (S \ {t}) * A`; hence (P2) holds.
-/

namespace OMA.P_mo_195523

open OMA.S_mo_195523

/-- The affine maps `x ↦ 2 ^ k * x + b` of `ℤ` (`k : ℕ`, `b : ℤ`) under composition. -/
structure Aff where
  k : ℕ
  b : ℤ

instance : Mul Aff := ⟨fun x y => ⟨x.k + y.k, x.b + 2 ^ x.k * y.b⟩⟩

theorem mul_def (x y : Aff) : x * y = ⟨x.k + y.k, x.b + 2 ^ x.k * y.b⟩ := rfl

theorem aff_eq {x y : Aff} : x = y ↔ x.k = y.k ∧ x.b = y.b := by
  cases x; cases y; simp

instance : Semigroup Aff where
  mul_assoc x y z := by
    rw [aff_eq]
    simp only [mul_def]
    refine ⟨by omega, ?_⟩
    rw [pow_add]; ring

instance : IsCancelMul Aff where
  mul_left_cancel x y z h := by
    have h : x * y = x * z := h
    simp only [mul_def, aff_eq] at h
    rw [aff_eq]
    refine ⟨by omega, ?_⟩
    have h2 : (2 : ℤ) ^ x.k * y.b = 2 ^ x.k * z.b := by linarith [h.2]
    exact mul_left_cancel₀ (by positivity) h2
  mul_right_cancel x y z h := by
    have h : y * x = z * x := h
    simp only [mul_def, aff_eq] at h
    rw [aff_eq]
    have hk : y.k = z.k := by omega
    refine ⟨hk, ?_⟩
    rw [hk] at h
    linarith [h.2]

/-- `A = {x ↦ 2x, x ↦ 2x + 1}` is left-cancellable in the power semigroup. -/
theorem leftCanc : IsLeftCancellableInPower ({⟨1, 0⟩, ⟨1, 1⟩} : Set Aff) := by
  refine ⟨⟨⟨1, 0⟩, by simp⟩, ?_⟩
  -- every product `a * c` with `a ∈ A` determines `a` (parity) and `c`
  have key : ∀ (C : Set Aff) (x : Aff), (⟨1, 0⟩ : Aff) * x ∈ setMul ({⟨1, 0⟩, ⟨1, 1⟩} : Set Aff) C →
      x ∈ C := by
    rintro C x ⟨a, ha, c, hc, hac⟩
    rcases ha with rfl | rfl
    · have := mul_left_cancel hac
      rw [← this]; exact hc
    · rw [mul_def, mul_def, aff_eq] at hac
      simp only at hac
      omega
  intro B C _ _ h
  ext x
  constructor
  · intro hx
    apply key C x
    rw [← h]
    exact ⟨⟨1, 0⟩, by simp, x, hx, rfl⟩
  · intro hx
    apply key B x
    rw [h]
    exact ⟨⟨1, 0⟩, by simp, x, hx, rfl⟩

theorem notP1 : ¬ P1 Aff := by
  intro h
  obtain ⟨x, hx⟩ := h _ leftCanc
  have h0 : (⟨1, 0⟩ : Aff) ∈ ({x} : Set Aff) := by rw [← hx]; simp
  have h1 : (⟨1, 1⟩ : Aff) ∈ ({x} : Set Aff) := by rw [← hx]; simp
  simp only [Set.mem_singleton_iff] at h0 h1
  have := h0.trans h1.symm
  rw [aff_eq] at this
  simp at this

/-- No subset with two elements is right-cancellable: with `t = x ↦ 2 ^ N x` for large `N`,
`S * A = (S \ {t}) * A`. -/
theorem P2Aff : P2 Aff := by
  rintro A ⟨⟨⟨a0, ha0⟩, -⟩, -, hR⟩
  by_cases hall : ∀ a ∈ A, a = a0
  · exact ⟨a0, Set.eq_singleton_iff_unique_mem.2 ⟨ha0, hall⟩⟩
  exfalso
  push Not at hall
  obtain ⟨a1, ha1, ha10⟩ := hall
  obtain ⟨N, hN⟩ : ∃ N, N = a0.k + a1.k := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Aff, t = ⟨N, 0⟩ := ⟨_, rfl⟩
  have hsub : setMul (Set.univ : Set Aff) A = setMul (Set.univ \ {t}) A := by
    ext z
    constructor
    · rintro ⟨s, -, a, ha, rfl⟩
      by_cases hs : s = t
      · rw [hs]
        -- choose another element `a'` of `A`
        obtain ⟨a', ha', hne, hk⟩ : ∃ a' ∈ A, a' ≠ a ∧ a'.k ≤ N := by
          by_cases h0 : a = a0
          · exact ⟨a1, ha1, by rw [h0]; exact ha10, by omega⟩
          · exact ⟨a0, ha0, Ne.symm h0, by omega⟩
        have key : (⟨N + a.k - a'.k, 2 ^ N * a.b - 2 ^ (N + a.k - a'.k) * a'.b⟩ : Aff) * a' =
            t * a := by
          rw [mul_def, mul_def, aff_eq, ht]
          refine ⟨by simp only; omega, ?_⟩
          simp only
          ring
        refine ⟨_, ?_, a', ha', key⟩
        refine ⟨trivial, ?_⟩
        intro heq
        simp only [Set.mem_singleton_iff] at heq
        rw [heq] at key
        exact hne (mul_left_cancel key)
      · exact ⟨s, ⟨trivial, hs⟩, a, ha, rfl⟩
    · rintro ⟨s, -, a, ha, rfl⟩
      exact ⟨s, trivial, a, ha, rfl⟩
  have := hR Set.univ (Set.univ \ {t}) ⟨⟨0, 0⟩, trivial⟩ ⟨⟨N + 1, 0⟩, by
    refine ⟨trivial, ?_⟩
    simp only [Set.mem_singleton_iff, ht, aff_eq]
    omega⟩ hsub
  have ht' : t ∈ Set.univ \ {t} := this ▸ Set.mem_univ t
  exact ht'.2 rfl

end OMA.P_mo_195523

open OMA.P_mo_195523 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195523.main) := by
  intro h
  exact notP1 ((h Aff).2 P2Aff)
