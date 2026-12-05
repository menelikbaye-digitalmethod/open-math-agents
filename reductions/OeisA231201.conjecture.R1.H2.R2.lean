import OMAReductions.R_OeisA231201_conjecture_R1
import Mathlib

-- Credit: @csjune

/-!
For a residue class of target integers, keep the exponent x and allow the
summand y to vary. Dirichlet's theorem supplies prime candidates for at least
one exponent in every class. The remaining descent asks to replace a candidate
with a smaller positive exponent while its current exponent is at least n.

The single modulus (2^n + n)! separates the target from all spurious lifts
once the exponent drops below n. The candidate at n then divides the modulus,
so it divides the prime at the lift and hence equals that prime.
-/

namespace OMA.R_OeisA231201_conjecture_R1_H2_R2

/-- Every class has one positive exponent giving arbitrarily large prime-sum representations. -/
def H1 : Prop :=
  ∀ a q : ℕ, 0 < q → ∃ x : ℕ, 0 < x ∧ ∀ L : ℕ, ∃ y : ℕ,
    0 < y ∧ L < x + y ∧ x + y ≡ a [MOD q] ∧ (2 ^ x + y).Prime

/-- At the separating modulus, an exponent at least n can be decreased inside the class. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → ∀ x y : ℕ, n ≤ x → 0 < y →
    x + y ≡ n [MOD (2 ^ n + n).factorial] → (2 ^ x + y).Prime →
    ∃ u v : ℕ, 0 < u ∧ u < x ∧ 0 < v ∧
      u + v ≡ n [MOD (2 ^ n + n).factorial] ∧ (2 ^ u + v).Prime

theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1.H2 := by
  classical
  intro locals descend n hn
  let q := (2 ^ n + n).factorial
  let good := fun x : ℕ => 0 < x ∧ ∃ y : ℕ,
    0 < y ∧ x + y ≡ n [MOD q] ∧ (2 ^ x + y).Prime
  have existsGood : ∃ x, good x := by
    obtain ⟨x, hx, reps⟩ := locals n q (Nat.factorial_pos _)
    obtain ⟨y, hy, _, hm, hp⟩ := reps n
    exact ⟨x, hx, y, hy, hm, hp⟩
  let x := Nat.find existsGood
  obtain ⟨hx, y, hy, hm, hp⟩ := Nat.find_spec existsGood
  have hsmall : x < n := by
    by_contra! hlarge
    obtain ⟨u, v, hu, hux, hv, hm', hp'⟩ := descend n hn x y hlarge hy hm hp
    exact Nat.find_min existsGood hux ⟨hu, v, hv, hm', hp'⟩
  let b := 2 ^ x + (n - x)
  have hb : b = 2 ^ x + (n - x) := rfl
  have hpow : 2 ^ x ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hsmall.le
  have hpowpos : 0 < 2 ^ x := by positivity
  have hbtwo : 2 ≤ b := by omega
  have hdiv : b ∣ q :=
    Nat.dvd_factorial (by omega) (by omega : b ≤ 2 ^ n + n)
  have hyclass : y ≡ n - x [MOD q] := by
    apply Nat.ModEq.add_left_cancel' x
    simpa only [Nat.add_sub_of_le hsmall.le] using hm
  have hmod : 2 ^ x + y ≡ b [MOD b] := (hyclass.add_left (2 ^ x)).of_dvd hdiv
  have hbp : b ∣ 2 ^ x + y := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  have heq : b = 2 ^ x + y := (hp.eq_one_or_self_of_dvd b hbp).resolve_left (by omega)
  exact ⟨x, n - x, hx, by omega, by omega, show b.Prime from heq.symm ▸ hp⟩

end OMA.R_OeisA231201_conjecture_R1_H2_R2
