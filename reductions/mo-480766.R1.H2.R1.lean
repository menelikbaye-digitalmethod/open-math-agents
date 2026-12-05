import OMAReductions.R_mo_480766_R1
import Mathlib

-- Credit: @csjune

/-!
Write `u = -y` and relax the requirement that the first coordinate of
`a² + b² + 1 = u³` be a square by testing it modulo a positive integer.
The first step constructs solutions to every finite congruence test above
any prescribed height. The second asks for a descent in the cube height
with a cutoff independent of the modulus.

Uniformity is essential. Up to height `U`, one modulus detects every square
coordinate exactly. If `t² ≡ a (mod a²)` and `a > 1`, then
`t² = a (1 + a k)`. The two factors are coprime, so `a` is a square.
-/

namespace OMA.R_mo_480766_R1_H2_R1

/-- Every positive modulus has passing representations of arbitrarily large cube height. -/
def H1 : Prop :=
  ∀ L q : ℕ, 0 < q → ∃ u : ℕ, L < u ∧
    ∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = u ^ 3 ∧ t ^ 2 ≡ a [MOD q]

/-- A passing height above a uniform cutoff can be decreased while respecting the floor. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ U : ℕ, ∀ q u : ℕ, 0 < q → L < u → U < u →
    (∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = u ^ 3 ∧ t ^ 2 ≡ a [MOD q]) →
    ∃ v : ℕ, L < v ∧ v < u ∧
      ∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = v ^ 3 ∧ t ^ 2 ≡ a [MOD q]

lemma square_at_factorial_modulus {a t K : ℕ} (ha : a ≤ K)
    (h : t ^ 2 ≡ a [MOD (K.factorial) ^ 2]) : ∃ x : ℕ, a = x ^ 2 := by
  by_cases hsmall : a ≤ 1
  · interval_cases a <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  have hlt : a < a ^ 2 := by nlinarith
  have hd : a ^ 2 ∣ K.factorial ^ 2 :=
    pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) ha) 2
  have hr : t ^ 2 % (a ^ 2) = a := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt] using h.of_dvd hd
  let k := t ^ 2 / a ^ 2
  have hprod : a * (1 + a * k) = t ^ 2 := calc
    a * (1 + a * k) = a + a ^ 2 * k := by ring
    _ = t ^ 2 := (congrArg (fun n : ℕ => n + a ^ 2 * k) hr.symm).trans
      (Nat.mod_add_div (t ^ 2) (a ^ 2))
  have hc : Nat.Coprime a (1 + a * k) := by simp
  have hu : IsUnit (gcd a (1 + a * k)) := by
    change IsUnit (Nat.gcd a (1 + a * k))
    rw [hc.gcd_eq_one]
    exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hu hprod

lemma large_solution (h₁ : H1) (h₂ : H2) (L : ℕ) :
    ∃ u x b : ℕ, L < u ∧ x ^ 4 + b ^ 2 + 1 = u ^ 3 := by
  classical
  obtain ⟨U, descend⟩ := h₂ L
  let q := (U ^ 3).factorial ^ 2
  have hq : 0 < q := pow_pos (Nat.factorial_pos _) _
  have hex := h₁ L q hq
  let u := Nat.find hex
  obtain ⟨hLu, pass⟩ := Nat.find_spec hex
  have hu : u ≤ U := by
    by_contra! h
    obtain ⟨v, hLv, hvu, hv⟩ := descend q u hq hLu h pass
    exact Nat.find_min hex hvu ⟨hLv, hv⟩
  obtain ⟨a, b, t, heq, hmod⟩ := pass
  change a ^ 2 + b ^ 2 + 1 = u ^ 3 at heq
  have ha : a ≤ a ^ 2 := by
    by_cases h : a = 0
    · simp [h]
    · simpa [pow_two] using Nat.mul_le_mul_left a (show 1 ≤ a by omega)
  have hK : a ≤ U ^ 3 := le_trans (by omega : a ≤ u ^ 3) (Nat.pow_le_pow_left hu 3)
  obtain ⟨x, hx⟩ := square_at_factorial_modulus hK hmod
  refine ⟨u, x, b, hLu, ?_⟩
  simpa [hx, ← pow_mul] using heq

/-- Conversely, an actual solution above each floor supplies a uniform descent for every modulus. -/
theorem descent_of_large_solutions
    (solutions : ∀ L : ℕ, ∃ u x b : ℕ, L < u ∧ x ^ 4 + b ^ 2 + 1 = u ^ 3) : H2 := by
  intro L
  obtain ⟨u, x, b, hLu, heq⟩ := solutions L
  refine ⟨u, fun q v _ _ huv _ => ⟨u, hLu, huv, x ^ 2, b, x, ?_, Nat.ModEq.rfl⟩⟩
  simpa [← pow_mul] using heq

theorem main : H1 → H2 → OMA.R_mo_480766_R1.H2 := by
  intro h₁ h₂ _ hfin
  let height := fun t : ℤ × ℤ × ℤ => t.2.1.natAbs
  obtain ⟨L, hL⟩ := (hfin.image height).bddAbove
  obtain ⟨u, x, b, hLu, heq⟩ := large_solution h₁ h₂ L
  let point : ℤ × ℤ × ℤ := (x, -(u : ℤ), b)
  have hp : point ∈ {t : ℤ × ℤ × ℤ | t.1 ^ 4 + t.2.1 ^ 3 + t.2.2 ^ 2 + 1 = 0} := by
    have hz : (x : ℤ) ^ 4 + (b : ℤ) ^ 2 + 1 = (u : ℤ) ^ 3 := by exact_mod_cast heq
    change (x : ℤ) ^ 4 + (-(u : ℤ)) ^ 3 + (b : ℤ) ^ 2 + 1 = 0
    linarith [show (-(u : ℤ)) ^ 3 = -(u : ℤ) ^ 3 by ring]
  exact (not_lt_of_ge (hL ⟨point, hp, by simp [point, height]⟩)) hLu

end OMA.R_mo_480766_R1_H2_R1
