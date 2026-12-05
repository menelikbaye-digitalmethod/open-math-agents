import OMAReductions.R_Erdos724_erdos_724_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos724_erdos_724_R1.H1 := by
  classical
  rintro ⟨C, N₀, hC, hN⟩
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (C : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
  have hn0 : N₀ ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  obtain ⟨t, hnt, L, hrow, hcol, horth⟩ := hN n hn0
  let mk : Fin t → LatinSquare n := fun a =>
    ⟨fun i j => L a i j, fun i => hrow a i, fun j => hcol a j⟩
  have hinj : Function.Injective mk := by
    intro a b hab
    by_contra hne
    have h1 := horth a b hne
    have hL : ∀ i j, L a i j = L b i j := fun i j =>
      congrFun (congrFun (congrArg LatinSquare.mat hab) i) j
    have h2 : Function.Injective (fun p : Fin n × Fin n => L a p.1 p.2) := by
      intro p q hpq
      apply h1
      show (L a p.1 p.2, L b p.1 p.2) = (L a q.1 q.2, L b q.1 q.2)
      rw [← hL p.1 p.2, ← hL q.1 q.2]
      exact Prod.ext hpq hpq
    have := Fintype.card_le_of_injective _ h2
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    nlinarith
  have hmem : t ∈ {k : ℕ | ∃ S : Finset (LatinSquare n), S.card = k ∧
      (S : Set (LatinSquare n)).Pairwise Erdos724.IsOrthogonal} := by
    refine ⟨Finset.univ.image mk, by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    exact horth a b hab
  have hle : t ≤ Erdos724.maxMOLS n :=
    le_csSup ⟨Fintype.card (LatinSquare n), fun k ⟨S, hS, _⟩ => hS ▸ Finset.card_le_univ S⟩ hmem
  have hle' : (t : ℝ) ≤ (Erdos724.maxMOLS n : ℝ) := by exact_mod_cast hle
  have hsq : Real.sqrt n ≤ C * t := by
    have h3 : (n : ℝ) ≤ ((C : ℝ) * t) ^ 2 := by rw [mul_pow]; exact_mod_cast hnt
    calc Real.sqrt n ≤ Real.sqrt (((C : ℝ) * t) ^ 2) := Real.sqrt_le_sqrt h3
      _ = C * t := Real.sqrt_sq (by positivity)
  calc 1 / (C : ℝ) * Real.sqrt n ≤ 1 / C * (C * t) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = t := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hCpos.ne', one_mul]
    _ ≤ _ := hle'
