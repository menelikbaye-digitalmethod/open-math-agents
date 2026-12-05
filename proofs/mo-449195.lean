import OMAStatements.S_mo_449195
import Mathlib

open OMA.S_mo_449195

namespace OMA.P_mo_449195

theorem inv2 {E : Type} [DecidableEq E] (bar : E → E) (hb : Function.Involutive bar) (a b : E) :
    tau bar (tau bar a b).1 (tau bar a b).2 = (a, b) := by
  unfold tau
  by_cases h1 : a = b
  · simp [h1]
  · by_cases h2 : b = bar a
    · subst h2
      simp [h1, Ne.symm h1, hb a]
    · have h3 : bar b ≠ bar a := fun h => h1 (hb.injective h).symm
      have h4 : bar a ≠ bar (bar b) := by rw [hb b]; exact fun h => h2 h.symm
      simp only [h1, h2, h3, h4, hb a, hb b, if_false]
      rw [if_neg (fun h => h2 h.symm)]

set_option maxHeartbeats 2000000 in
theorem yb {E : Type} [DecidableEq E] (bar : E → E) (hb : Function.Involutive bar) (a b c : E) :
    (tau bar (tau bar a b).1 (tau bar (tau bar a b).2 c).1).1 = (tau bar a (tau bar b c).1).1 ∧
    (tau bar (tau bar a b).1 (tau bar (tau bar a b).2 c).1).2 =
      (tau bar (tau bar a (tau bar b c).1).2 (tau bar b c).2).1 ∧
    (tau bar (tau bar a b).2 c).2 = (tau bar (tau bar a (tau bar b c).1).2 (tau bar b c).2).2 := by
  have hbb : ∀ x, bar (bar x) = x := hb
  have ha := hbb a
  have hb' := hbb b
  have hc := hbb c
  unfold tau
  grind (splits := 60)

variable {E : Type} [DecidableEq E] (bar : E → E) {n : ℕ}

theorem sp (p q : Fin n) (x : Fin n → E) : sigma bar p q x p = (tau bar (x p) (x q)).1 := by
  simp [sigma]

theorem sq {p q : Fin n} (h : p ≠ q) (x : Fin n → E) :
    sigma bar p q x q = (tau bar (x p) (x q)).2 := by
  simp [sigma, Ne.symm h]

theorem so {p q j : Fin n} (h1 : j ≠ p) (h2 : j ≠ q) (x : Fin n → E) :
    sigma bar p q x j = x j := by
  simp [sigma, h1, h2]

end OMA.P_mo_449195

open OMA.P_mo_449195 in
theorem OMA.solution : type_of% @OMA.S_mo_449195.main := by
  intro E _ bar hb n
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq x
    have hne : p ≠ q := fun h => by rw [h] at hpq; omega
    funext j
    by_cases hjp : j = p
    · subst hjp; rw [sp, sp, sq bar hne, inv2 bar hb]
    · by_cases hjq : j = q
      · subst hjq; rw [sq bar hne, sp, sq bar hne, inv2 bar hb]
      · rw [so bar hjp hjq, so bar hjp hjq]
  · intro p q r hpq hqr x
    have hpq' : p ≠ q := fun h => by rw [h] at hpq; omega
    have hqr' : q ≠ r := fun h => by rw [h] at hqr; omega
    have hpr' : p ≠ r := fun h => by rw [h] at hpq; omega
    obtain ⟨y1, y2, y3⟩ := yb bar hb (x p) (x q) (x r)
    have L := fun y => sq bar hpq' y
    have L2 := fun y => sq bar hqr' y
    have L3 := fun y => so bar hpq' hpr' y
    have L4 := fun y => so bar hpr'.symm hqr'.symm y
    funext j
    by_cases hjp : j = p
    · rw [hjp]; simp only [sp, L, L2, L3, L4]; exact y1
    · by_cases hjq : j = q
      · rw [hjq]; simp only [sp, L, L2, L3, L4]; exact y2
      · by_cases hjr : j = r
        · rw [hjr]; simp only [sp, L, L2, L3, L4]; exact y3
        · simp only [so bar hjp hjq, so bar hjq hjr]
  · intro p q r s hpq hrs hqr x
    have h1 : p ≠ q := fun h => by rw [h] at hpq; omega
    have h2 : r ≠ s := fun h => by rw [h] at hrs; omega
    have h3 : p ≠ r := fun h => by rw [h] at hpq; omega
    have h4 : p ≠ s := fun h => by rw [h] at hpq; omega
    have h5 : q ≠ r := fun h => by rw [h] at hqr; omega
    have h6 : q ≠ s := fun h => by rw [h] at hqr; omega
    have L1 := fun y => sq bar h1 y
    have L2 := fun y => sq bar h2 y
    have L3 := fun y => so bar h3 h4 y
    have L4 := fun y => so bar h5 h6 y
    have L5 := fun y => so bar h3.symm h5.symm y
    have L6 := fun y => so bar h4.symm h6.symm y
    funext j
    by_cases hjp : j = p
    · rw [hjp]; simp only [sp, L1, L2, L3, L4, L5, L6]
    · by_cases hjq : j = q
      · rw [hjq]; simp only [sp, L1, L2, L3, L4, L5, L6]
      · by_cases hjr : j = r
        · rw [hjr]; simp only [sp, L1, L2, L3, L4, L5, L6]
        · by_cases hjs : j = s
          · rw [hjs]; simp only [sp, L1, L2, L3, L4, L5, L6]
          · simp only [so bar hjp hjq, so bar hjr hjs]
