import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1

-- Reduction Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R2 of step Erdos414.erdos_414.R1.H2.R1.H2.R1.H2
-- Credit: @Alewawa

/-! Reducción por descenso sobre los inicios de órbitas de `h`. -/

namespace OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2

open Erdos414

/-- Los inicios pequeños sin predecesor positivo menor alcanzan un punto de control común. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 6000 →
    (¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ h m = n) →
    ∃ i : Fin 711, h^[i.val] n = h^[709] 1

/-- Cada inicio grande sin predecesor positivo menor confluye con algún inicio menor. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n →
    (¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ h m = n) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ∃ i j : ℕ, h^[i] n = h^[j] m

theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1.H2 := by
  intro hBase hDesc
  have hall : ∀ n : ℕ, 0 < n → ∃ i j : ℕ, h^[i] n = h^[j] 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have lift (m : ℕ) (hm : 0 < m) (hmn : m < n) (i j : ℕ)
          (hij : h^[i] n = h^[j] m) : ∃ a b : ℕ, h^[a] n = h^[b] 1 := by
        obtain ⟨k, l, hkl⟩ := ih m hmn hm
        rcases le_total j k with hjk | hkj
        · refine ⟨(k - j) + i, l, ?_⟩
          rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hjk, hkl]
        · refine ⟨i, (j - k) + l, ?_⟩
          rw [Function.iterate_add_apply, ← hkl, ← Function.iterate_add_apply,
            Nat.sub_add_cancel hkj, hij]
      by_cases hp : ∃ m : ℕ, 0 < m ∧ m < n ∧ h m = n
      · obtain ⟨m, hm, hmn, he⟩ := hp
        exact lift m hm hmn 0 1 (by simpa using he.symm)
      · rcases le_or_gt n 6000 with hsmall | hlarge
        · obtain ⟨i, hi⟩ := hBase n hn hsmall hp
          exact ⟨i.val, 709, hi⟩
        · obtain ⟨m, hm, hmn, i, j, hij⟩ := hDesc n hlarge hp
          exact lift m hm hmn i j hij
  intro n hn
  exact hall n (lt_trans (by decide : 0 < 6000) hn)

end OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2
