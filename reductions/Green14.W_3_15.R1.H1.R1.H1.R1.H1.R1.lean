import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1 of the W(3,15) case with red sites 108 and 120
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Splitting the case "red 108 and 120, blue gap, red extension at 217"

Extend a colouring `r` of `0..216` to `0..217` by colouring `217` red. The hypotheses of the step say
exactly that the extension has no red three-term progression and no blue fifteen-term progression
inside `0..217`; the negated conclusion supplies the red progressions that end at `217`.
So it suffices that every colouring `c` of `0..217` with `c 108 = c 120 = c 217 = true` and
`109..119` blue contains a monochromatic forbidden progression. That statement is split on the
colours of the sites `91, 93, 95`, following the first branch points of an exhaustive
search, into four cases. The first three need roughly 42k to 67k search splits each; the fourth (about
228k splits) is meant to be split once more on the sites `97` and `99`. Each case is in the same
`Nat → Bool` form as the merged W(3,15) cases (for example `Green14.W_3_15.R1.H2.R1.H1.R1.H2`),
so the merged kernel search verifier applies to each case directly.
-/

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1

/-- Case 1: the site 91 is red. -/
def H1 : Prop :=
  ∀ c : Nat → Bool, c 108 = true → c 120 = true → c 217 = true →
    (∀ i : Nat, 108 < i → i < 120 → c i = false) →
    (c 91 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

/-- Case 2: 91 is blue and 93 is red. -/
def H2 : Prop :=
  ∀ c : Nat → Bool, c 108 = true → c 120 = true → c 217 = true →
    (∀ i : Nat, 108 < i → i < 120 → c i = false) →
    (c 91 = false ∧ c 93 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

/-- Case 3: 91 and 93 are blue and 95 is red. -/
def H3 : Prop :=
  ∀ c : Nat → Bool, c 108 = true → c 120 = true → c 217 = true →
    (∀ i : Nat, 108 < i → i < 120 → c i = false) →
    (c 91 = false ∧ c 93 = false ∧ c 95 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

/-- Case 4: 91, 93 and 95 are blue. -/
def H4 : Prop :=
  ∀ c : Nat → Bool, c 108 = true → c 120 = true → c 217 = true →
    (∀ i : Nat, 108 < i → i < 120 → c i = false) →
    (c 91 = false ∧ c 93 = false ∧ c 95 = false) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1.H1 := by
  intro c1 c2 c3 c4 r h108 h120 hgap noRed noBlue
  by_contra hcon
  obtain ⟨ext, hext⟩ : ∃ e : Nat → Bool, ∀ i, e i = if h : i < 217 then r ⟨i, h⟩ else decide (i = 217) :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, i < 217 → r (Fin.ofNat 217 i) = ext i := by
    intro i h
    have e : (Fin.ofNat 217 i : Fin 217) = ⟨i, h⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt h])
    rw [e, hext]; simp [h]
  have gap : ∀ q, 108 < q → q < 120 → ext q = false := by
    intro q h1 h2
    have := hgap ⟨q, by omega⟩ h1 h2
    rw [hext]; simpa [show q < 217 by omega] using this
  have e108 : ext 108 = true := by rw [hext]; simpa using h108
  have e120 : ext 120 = true := by rw [hext]; simpa using h120
  have e217 : ext 217 = true := by rw [hext]; simp
  have forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → ext (a + t.val * d) = b := by
    cases h91 : ext 91
    · cases h93 : ext 93
      · cases h95 : ext 95
        · exact c4 _ e108 e120 e217 gap ⟨h91, h93, h95⟩
        · exact c3 _ e108 e120 e217 gap ⟨h91, h93, h95⟩
      · exact c2 _ e108 e120 e217 gap ⟨h91, h93⟩
    · exact c1 _ e108 e120 e217 gap h91
  obtain ⟨b, a, d, hd, hb, hall⟩ := forces
  cases b
  · -- a blue progression of length fifteen
    simp only [Bool.false_eq_true, if_false] at hb hall
    by_cases hlt : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have tb : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)
      show r (Fin.ofNat 217 (a + t.val * d)) = false
      rw [hc _ (by omega)]
      exact hall t (Nat.le_of_lt_succ t.isLt)
    · have h14 := hall 14 (by decide)
      rw [show a + (14 : Fin 15).val * d = 217 by change a + 14 * d = 217; omega, e217] at h14
      exact Bool.noConfusion h14
  · -- a red progression of length three
    simp only [if_true] at hb hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    change ext (a + 0 * d) = true at h0
    change ext (a + 1 * d) = true at h1
    change ext (a + 2 * d) = true at h2
    by_cases hlt : a + 2 * d < 217
    · apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (a + 0 * d)) = true
        rw [hc _ (by omega)]; exact h0
      · show r (Fin.ofNat 217 (a + 1 * d)) = true
        rw [hc _ (by omega)]; exact h1
      · show r (Fin.ofNat 217 (a + 2 * d)) = true
        rw [hc _ (by omega)]; exact h2
    · apply hcon
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (217 - (2 - 0) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 0) * d = a + 0 * d by omega]; exact h0
      · show r (Fin.ofNat 217 (217 - (2 - 1) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 1) * d = a + 1 * d by omega]; exact h1

end OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H1_R1
