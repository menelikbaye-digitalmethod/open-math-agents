import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step: a colouring of the naturals with `3^k` colours whose monochromatic `a, a + t, a + 2t` have `12^k ∣ t`

Colour the residues mod 12 by the classes `{0, 1, 3, 4}`, `{2, 5, 6, 9}`, `{7, 8, 10, 11}` (`col`). No class contains
`x, x + y, x + 2y` mod 12 with `y ≢ 0` (`col_fin`, a finite check of 144 cases by `decide`).

The colouring `c_k : ℕ → Fin (3^k)` is built by induction on `k`: `c_0` is constant, and `c_{k+1}(a)` is the pair
`(c_k(a / 12), col(a mod 12))`, read in `Fin (3^k · 3)` through `finProdFinEquiv`. If `a, a + t, a + 2t` have the
same colour under `c_{k+1}`, the second components give `12 ∣ t` (`col_mod`), say `t = 12 s`; then
`(a + 12 s) / 12 = a / 12 + s` and `(a + 24 s) / 12 = a / 12 + 2 s`, so the first components give `12^k ∣ s` by
induction, and `12^(k+1) ∣ t`.
-/

namespace E142C12

/-- A 3-colouring of the residues mod 12 with classes `{0, 1, 3, 4}`, `{2, 5, 6, 9}`, `{7, 8, 10, 11}`. -/
def col (x : ℕ) : Fin 3 :=
  if x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 9 then 1
  else if x = 7 ∨ x = 8 ∨ x = 10 ∨ x = 11 then 2 else 0

/-- No class contains `x, x + y, x + 2 y` mod 12 with `y ≠ 0` (finite check, 144 cases). -/
lemma col_fin : ∀ x < 12, ∀ y < 12, col x = col ((x + y) % 12) →
    col ((x + y) % 12) = col ((x + 2 * y) % 12) → y = 0 := by
  intro x hx y hy
  interval_cases x <;> interval_cases y <;> decide

lemma col_mod (a t : ℕ) (h1 : col (a % 12) = col ((a + t) % 12))
    (h2 : col ((a + t) % 12) = col ((a + 2 * t) % 12)) : 12 ∣ t := by
  have hx : a % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hy : t % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have e1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := by omega
  have e2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
  rw [e1] at h1 h2
  rw [e2] at h2
  exact Nat.dvd_of_mod_eq_zero (col_fin (a % 12) hx (t % 12) hy h1 h2)

/-- Colour `a` by the colours of its `k` lowest base-12 digits. A monochromatic `a, a + t, a + 2 t` has `12 ∣ t`
by the lowest digit, and then `a / 12, a / 12 + t / 12, a / 12 + 2 (t / 12)` is monochromatic for the other
`k - 1` digits. -/
theorem colour : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k),
    ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, by norm_num⟩, fun a t _ _ => ?_⟩
    rw [pow_zero]
    exact one_dvd t
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have e : 3 ^ k * 3 = 3 ^ (k + 1) := (pow_succ 3 k).symm
    refine ⟨fun a => Fin.cast e (finProdFinEquiv (c (a / 12), col (a % 12))), ?_⟩
    intro a t h1 h2
    have g1 : Fin.cast e (finProdFinEquiv (c (a / 12), col (a % 12))) =
        Fin.cast e (finProdFinEquiv (c ((a + t) / 12), col ((a + t) % 12))) := h1
    have g2 : Fin.cast e (finProdFinEquiv (c ((a + t) / 12), col ((a + t) % 12))) =
        Fin.cast e (finProdFinEquiv (c ((a + 2 * t) / 12), col ((a + 2 * t) % 12))) := h2
    have h1' := finProdFinEquiv.injective (Fin.cast_injective e g1)
    have h2' := finProdFinEquiv.injective (Fin.cast_injective e g2)
    have h1a := (Prod.mk.inj h1').1
    have h1b := (Prod.mk.inj h1').2
    have h2a := (Prod.mk.inj h2').1
    have h2b := (Prod.mk.inj h2').2
    obtain ⟨s, rfl⟩ := col_mod a t h1b h2b
    have q1 : (a + 12 * s) / 12 = a / 12 + s := by omega
    have q2 : (a + 2 * (12 * s)) / 12 = a / 12 + 2 * s := by omega
    rw [q1] at h1a h2a
    rw [q2] at h2a
    have hd := hc (a / 12) s h1a h2a
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul_left 12 hd

end E142C12

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R1.H3 :=
  E142C12.colour
