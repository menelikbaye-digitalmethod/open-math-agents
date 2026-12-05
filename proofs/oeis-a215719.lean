import OMAStatements.S_oeis_a215719

open OMA.S_oeis_a215719
open Finset

private theorem wheel_lower (i : ℕ) : 2 ≤ wheel i := by
  have h := Nat.mod_lt i (by decide : 0 < 8)
  unfold wheel
  generalize i % 8 = j at *
  interval_cases j <;> decide

private theorem sum_eq_two {i n : ℕ} (hn : 0 < n)
    (hs : (∑ j ∈ range n, wheel (i + j)) = 2) : n = 1 := by
  have h := sum_le_sum (s := range n) (f := fun _ => 2) (g := fun j => wheel (i + j))
    (fun j _ => wheel_lower (i + j))
  simp [hs] at h
  omega

private theorem no_double_two (i : ℕ) : wheel i = 2 → wheel (i + 1) ≠ 2 := by
  have h := Nat.mod_lt i (by decide : 0 < 8)
  have hm : (i + 1) % 8 = (i % 8 + 1) % 8 := Nat.add_mod i 1 8
  simpa only [wheel, hm] using
    (show ∀ j : Fin 8, ([4, 2, 4, 2, 4, 6, 2, 6] : List ℕ)[j.val]! = 2 →
      ([4, 2, 4, 2, 4, 6, 2, 6] : List ℕ)[(j.val + 1) % 8]! ≠ 2 from by decide)
      ⟨i % 8, h⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215719.main) := by
  intro h
  have h35 : consecutivePrimes 3 5 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro r h₁ h₂
    interval_cases r <;> decide
  have h57 : consecutivePrimes 5 7 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro r h₁ h₂
    interval_cases r <;> decide
  have h711 : consecutivePrimes 7 11 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro r h₁ h₂
    interval_cases r <;> decide
  obtain ⟨i, a, b, c, ha, hb, _, h₁, h₂, _⟩ := h 3 5 7 11 h35 h57 h711
  have e₁ := sum_eq_two ha h₁
  subst a
  have e₂ := sum_eq_two hb h₂
  subst b
  exact no_double_two i (by simpa using h₁) (by simpa using h₂)
