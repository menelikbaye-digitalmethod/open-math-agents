import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# A two-digit range for obstructions on the factorial progression

When p³ > 2n the cofactor of a failure has precisely two base-p digits a,b.
Writing j=i+1 gives n+1=p(ap+b)+j. A positive discriminant at most y
is a genuine square, and a negative one of small magnitude is impossible.
H1 asks for a surviving fraction after excluding these quadratic patterns.
H2 counts only primes p³ ≤ 2n among those survivors. The fractions can
depend on k and their product gives a uniform fraction for the original step.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2

open Finset
open scoped Classical

/-- Retain a positive fraction after the two-digit quadratic obstructions. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C Y : ℕ, ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let quadratic := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p i a b : ℕ, p.Prime ∧ y < p ∧ i ≤ k ∧ 2 * n < p ^ 3 ∧
        n - i = p * (a * p + b) ∧ 0 < a ∧ 2 * a < p ∧ 2 * b < p ∧
        ((∃ c : ℕ, b ^ 2 = 4 * a * (i + 1) + c ^ 2) ∨
          y < b ^ 2 - 4 * a * (i + 1) ∨ y < 4 * (4 * a * (i + 1) - b ^ 2) - 1)
    let kept := smooth.filter fun t => ¬ quadratic t
    smooth.card ≤ C * kept.card

/-- Retain a positive fraction of those windows after the smaller-prime test. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ C Y : ℕ, ∀ y ≥ Y, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
    let quadratic := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p i a b : ℕ, p.Prime ∧ y < p ∧ i ≤ k ∧ 2 * n < p ^ 3 ∧
        n - i = p * (a * p + b) ∧ 0 < a ∧ 2 * a < p ∧ 2 * b < p ∧
        ((∃ c : ℕ, b ^ 2 = 4 * a * (i + 1) + c ^ 2) ∨
          y < b ^ 2 - 4 * a * (i + 1) ∨ y < 4 * (4 * a * (i + 1) - b ^ 2) - 1)
    let kept := smooth.filter fun t => ¬ quadratic t
    let lowerPrime := fun (t : ℕ) =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 3 ≤ 2 * n ∧
        (∃ i ≤ k, p ∣ n - i) ∧ ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e
    kept.card ≤ C * (kept.filter fun t => ¬ lowerPrime t).card

theorem cofactor_discriminant_gap {y t p a b j D : ℕ}
    (prog : y.factorial ^ 2 * (t + 1) = p * (a * p + b) + j)
    (disc : b ^ 2 + D = 4 * a * j) (pos : 0 < D) : y < 4 * D - 1 := by
  by_contra! hy
  let L := 4 * D - 1
  have idL : L + 1 = 4 * D := by dsimp [L]; omega
  have fac : L ∣ y.factorial := Nat.dvd_factorial (by omega) hy
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr fac
  have hz : (p : ZMod L) * (a * p + b) + j = 0 := by
    have eqn := congrArg (fun n : ℕ => (n : ZMod L)) prog
    push_cast at eqn
    simpa [hf] using eqn.symm
  have hD : (b : ZMod L) ^ 2 + D = 4 * a * j := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod L)) disc
  have h1 : (1 : ZMod L) = 4 * D := by
    have e := congrArg (fun n : ℕ => (n : ZMod L)) idL
    simpa using e
  have he : (2 * (2 * (a : ZMod L) * p + b)) ^ 2 = -1 := by
    linear_combination 16 * (a : ZMod L) * hz + 4 * hD + h1
  have hs : IsSquare (-1 : ZMod L) :=
    ⟨_, by simpa only [pow_two] using he.symm⟩
  obtain ⟨x, z, heq⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have forbid : ∀ u v : ZMod 4, u ^ 2 + v ^ 2 + 1 ≠ 0 := by decide
  apply forbid x z
  have natEq : x ^ 2 + z ^ 2 + 1 = 4 * D := heq ▸ idL
  simpa [show (4 : ZMod 4) = 0 by decide] using congrArg (fun n : ℕ => (n : ZMod 4)) natEq

theorem cofactor_discriminant_square {y t p a b j D : ℕ}
    (prog : y.factorial ^ 2 * (t + 1) = p * (a * p + b) + j)
    (disc : b ^ 2 = 4 * a * j + D) (bound : D ≤ y) : IsSquare D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := Nat.dvd_factorial hD bound
  let v := 4 * a * u ^ 2 * (t + 1)
  have eqn : D * (D * v + 1) = (2 * a * p + b) ^ 2 := by
    calc
      _ = 4 * a * (y.factorial ^ 2 * (t + 1)) + D := by rw [hu]; dsimp [v]; ring
      _ = _ := by rw [prog]; nlinarith only [disc]
  have cop : D.Coprime (D * v + 1) :=
    (Nat.coprime_mul_left_add_right D 1 v).mpr (Nat.coprime_one_right _)
  have unit : IsUnit (GCDMonoid.gcd D (D * v + 1)) := by
    change IsUnit (Nat.gcd D (D * v + 1))
    rw [cop.gcd_eq_one]
    exact isUnit_one
  obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow unit eqn
  exact ⟨c, by simpa only [pow_two] using hc⟩

theorem bad_prime_cofactor {y t n i p : ℕ} (hp : 0 < p) (hi : 2*i < p)
    (prog : n + 1 = y.factorial ^ 2 * (t + 1)) (hin : i ≤ n)
    (div : p ∣ n - i) (size : p ^ 2 ≤ 2*n)
    (digits : ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e) :
    ∃ a b : ℕ, 0 < a ∧ 2*b < p ∧ n-i = p*(a*p+b) ∧
      ((∃ c : ℕ, b^2 = 4*a*(i+1) + c^2) ∨
        y < b^2 - 4*a*(i+1) ∨ y < 4*(4*a*(i+1)-b^2)-1) := by
  obtain ⟨m, hm⟩ := div
  have nform : n = p*m+i := by omega
  have he : n/p = m := by
    rw [nform, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have digit : 2 * (m % p) < p := by simpa [he] using digits 1
  let a := m/p
  let b := m%p
  have split : m = a*p+b := (Nat.div_add_mod' m p).symm
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro zero
    have eq : m = b := by simpa only [zero, zero_mul, zero_add] using split
    have low : 2*m+1 ≤ p := by simpa [← eq] using (show 2*b+1 ≤ p from digit)
    have ord := Nat.mul_le_mul_left p low
    nlinarith only [ord, size, nform, hi]
  have progression : y.factorial ^ 2 * (t+1) = p*(a*p+b)+(i+1) := by
    rw [← prog, nform, ← split]; omega
  refine ⟨a,b,ha,digit,by rw [hm, ← split], ?_⟩
  by_cases neg : b^2 < 4*a*(i+1)
  · exact Or.inr (Or.inr (cofactor_discriminant_gap progression (by omega) (by omega)))
  by_cases big : y < b^2 - 4*a*(i+1)
  · exact Or.inr (Or.inl big)
  have eqn : b^2 = 4*a*(i+1) + (b^2-4*a*(i+1)) := by omega
  obtain ⟨c, hc⟩ := cofactor_discriminant_square progression eqn (by omega)
  rw [hc] at eqn
  exact Or.inl ⟨c, by simpa only [pow_two c] using eqn⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1.H2 := by
  intro first second k hk
  obtain ⟨C,Y,upper⟩ := first k hk
  obtain ⟨D,Z,lower⟩ := second k hk
  refine ⟨C*D, max (2*k+1) (max Y Z), ?_⟩
  intro y hy
  obtain ⟨X₁,u⟩ := upper y (by omega)
  obtain ⟨X₂,l⟩ := lower y (by omega)
  refine ⟨max X₁ X₂, ?_⟩
  intro X hX
  let smooth := (range X).filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → p ∣ n - i → p ^ 2 ≤ 2 * n
  let quadratic := fun (t : ℕ) =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p i a b : ℕ, p.Prime ∧ y < p ∧ i ≤ k ∧ 2 * n < p ^ 3 ∧
      n - i = p * (a * p + b) ∧ 0 < a ∧ 2 * a < p ∧ 2 * b < p ∧
      ((∃ c : ℕ, b ^ 2 = 4 * a * (i + 1) + c ^ 2) ∨
        y < b ^ 2 - 4 * a * (i + 1) ∨ y < 4 * (4 * a * (i + 1) - b ^ 2) - 1)
  let kept := smooth.filter fun t => ¬ quadratic t
  let lowerPrime := fun (t : ℕ) =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 3 ≤ 2 * n ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e
  let bad := smooth.filter fun t =>
    let n := y.factorial ^ 2 * (t + 1) - 1
    ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ≤ 2 * n ∧
      (∃ i ≤ k, p ∣ n - i) ∧ ∀ e : ℕ, 2 * ((n / p) % p ^ e) < p ^ e
  let good := kept.filter fun t => ¬ lowerPrime t
  change (C*D+1)*bad.card ≤ C*D*smooth.card
  have h₁ : smooth.card ≤ C*kept.card := u X (by omega)
  have h₂ : kept.card ≤ D*good.card := l X (by omega)
  have sub : good ⊆ smooth \ bad := by
    intro t ht
    obtain ⟨hkeep,hsmall⟩ := mem_filter.mp ht
    obtain ⟨hs,hquad⟩ := mem_filter.mp hkeep
    refine mem_sdiff.mpr ⟨hs, ?_⟩
    intro hbad
    obtain ⟨p,prime,py,size,⟨i,ik,div⟩,digits⟩ := (mem_filter.mp hbad).2
    let n := y.factorial^2*(t+1)-1
    by_cases large : 2*n < p^3
    · have yfac : y ≤ y.factorial^2 := (Nat.self_le_factorial _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      have np : y ≤ y.factorial^2*(t+1) := yfac.trans (Nat.le_mul_of_pos_right _ (by omega))
      have eqn : n + 1 = y.factorial^2*(t+1) := by dsimp [n]; omega
      obtain ⟨a,b,ha,hb,form,disc⟩ := bad_prime_cofactor (n := n) (i := i) prime.pos
        (by omega) eqn (by omega) div size digits
      have aSmall : 2*a < p := by
        by_contra! h
        have ord := Nat.mul_le_mul_left (p^2) h
        have low : n-i ≤ n := Nat.sub_le _ _
        rw [form] at low
        nlinarith only [ord, low, large, Nat.zero_le (p*b)]
      exact hquad ⟨p,i,a,b,prime,py,ik,large,form,ha,aSmall,hb,disc⟩
    · exact hsmall ⟨p,prime,py,by omega,⟨i,ik,div⟩,digits⟩
  have hb : bad ⊆ smooth := filter_subset _ _
  have budget : smooth.card ≤ (C*D)*(smooth \ bad).card := calc
    smooth.card ≤ C*kept.card := h₁
    _ ≤ C*(D*good.card) := Nat.mul_le_mul_left C h₂
    _ = (C*D)*good.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)
  have card := card_sdiff_add_card_eq_card hb
  have le := (card_le_card hb).trans budget
  rw [← card, Nat.mul_add, Nat.add_mul, one_mul]
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H2_R2
