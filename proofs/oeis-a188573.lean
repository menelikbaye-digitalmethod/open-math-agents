import OMAStatements.S_oeis_a188573

-- Problem: OEIS A188573, Kimberling's conjecture on divisibility and eventual periodicity.
-- Statement: statements/oeis-a188573.lean (declaration OMA.S_oeis_a188573.main)
-- Credit: @AlfredMelson
-- Retains the incumbent coefficient and adjugate argument.
-- Agent: codex
-- Model: GPT-6 Astra Pro (exact serving identifier not exposed)
--
-- Reduce the four coefficients modulo p. For odd p, the adjugate identity makes
-- the step injective on a finite set, so the initial point is periodic. Its
-- positive period gives both infinitely many zero last coordinates and a period
-- for the entire divisibility indicator. For p = 2 the orbit is zero after two steps.

namespace OMA.A188573

open OMA.S_oeis_a188573

variable {R : Type*} [CommRing R]

def stepR (x : R × R × R × R) : R × R × R × R :=
  (x.1 + 2 * x.2.1 + 3 * x.2.2.1, x.1 + x.2.1 + 3 * x.2.2.2,
    x.1 + x.2.2.1 + 2 * x.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2)

def adjR (x : R × R × R × R) : R × R × R × R :=
  (-4 * x.1 - 4 * x.2.1 + 12 * x.2.2.2, -2 * x.1 - 4 * x.2.1 + 6 * x.2.2.1,
    4 * x.2.1 - 4 * x.2.2.1 - 4 * x.2.2.2, 2 * x.1 - 2 * x.2.2.1 - 4 * x.2.2.2)

lemma adj_step (x : R × R × R × R) : adjR (stepR x) = (-8 : R) • x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [adjR, stepR, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

def red (p : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : ZMod p × ZMod p × ZMod p × ZMod p :=
  ((x.1 : ZMod p), (x.2.1 : ZMod p), (x.2.2.1 : ZMod p), (x.2.2.2 : ZMod p))

def v (p n : ℕ) : ZMod p × ZMod p × ZMod p × ZMod p := stepR^[n] (1, 0, 0, 0)

lemma red_coeffs (p n : ℕ) : red p (coeffs n) = v p n := by
  induction n with
  | zero => simp [red, coeffs, v]
  | succ n ih =>
    have hs (x) : red p (step x) = stepR (red p x) := by simp [red, step, stepR]
    rw [coeffs, Function.iterate_succ_apply', ← coeffs, hs, ih, v, v,
      Function.iterate_succ_apply']

lemma dvd_iff (p n : ℕ) : (p : ℤ) ∣ a n ↔ (v p n).2.2.2 = 0 := by
  rw [← red_coeffs, red, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

lemma step_injective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (stepR : ZMod p × ZMod p × ZMod p × ZMod p → _) := by
  have h8 : (-8 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero, show (8 : ZMod p) = ((2 ^ 3 : ℕ) : ZMod p) by norm_num, Ne,
      ZMod.natCast_eq_zero_iff]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1
      ((Fact.out : p.Prime).dvd_of_dvd_pow h))
  intro x y hxy
  have h := congrArg adjR hxy
  rw [adj_step, adj_step] at h
  exact smul_right_injective _ h8 h

theorem result : type_of% @OMA.S_oeis_a188573.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    have h0 : ∀ k, v 2 (2 + k) = 0 := by
      intro k
      induction k with
      | zero => decide +revert
      | succ k ih =>
        rw [show 2 + (k + 1) = (2 + k) + 1 by omega, v,
          Function.iterate_succ_apply', ← v, ih]
        simp [stepR, Prod.ext_iff]
    have hd (n : ℕ) (hn : 2 ≤ n) : (2 : ℤ) ∣ a n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      change ((2 : ℕ) : ℤ) ∣ a (2 + k)
      rw [dvd_iff, h0]; rfl
    refine ⟨Set.infinite_of_not_bddAbove ?_, 2, 1, by decide,
      fun n hn => ⟨fun _ => hd n hn, fun _ => hd (n + 1) (by omega)⟩⟩
    rintro ⟨m, hm⟩
    have := hm (hd (m + 2) (by omega))
    omega
  · obtain ⟨T, hT, hper⟩ := (step_injective hp2).mem_periodicPts (1, 0, 0, 0)
    refine ⟨Set.infinite_of_not_bddAbove ?_, 0, T, hT, fun n _ => ?_⟩
    · rintro ⟨m, hm⟩
      have hz : (p : ℤ) ∣ a ((m + 1) * T) := by
        rw [dvd_iff]
        change (stepR^[(m + 1) * T] (1, 0, 0, 0)).2.2.2 = 0
        rw [(hper.const_mul (m + 1)).eq]
      have := hm hz
      nlinarith
    · simp only [dvd_iff, v, Function.iterate_add_apply, hper.eq]

end OMA.A188573

theorem OMA.solution : type_of% @OMA.S_oeis_a188573.main := OMA.A188573.result
