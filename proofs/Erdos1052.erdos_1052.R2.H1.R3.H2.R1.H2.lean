import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1
import Mathlib.Order.WellFoundedSet

-- uses note #197924
-- uses note #198522
-- uses note #198624
-- Fixed-count Dickson gap proved by futurum-dev in the original prefix-gap desk work.
namespace BoundedWeightGap

theorem tuple_gap (k : ℕ) : ∃ D : ℕ, ∀ (x : Fin k → ℕ),
    let w := ∏ i, (1 + 1 / ((x i : ℚ) + 1))
    w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
  classical
  let v (x : Fin k → ℕ) : ℚ := ∏ i, (1 + 1 / ((x i : ℚ) + 1))
  let g (x : Fin k → ℕ) : ℚᵒᵈ := OrderDual.toDual (v x)
  have mono : Monotone g := by
    intro x y hxy
    change v y ≤ v x
    apply Finset.prod_le_prod (fun i _ => by positivity)
    intro i _
    have h : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hxy i
    have h0 : (0:ℚ) < (x i : ℚ)+1 := by positivity
    linarith [one_div_le_one_div_of_le h0 (by linarith : (x i : ℚ)+1 ≤ (y i : ℚ)+1)]
  let S := {x : Fin k → ℕ | v x < 2}
  have wf := ((Set.isPWO_of_wellQuasiOrderedLE S).image_of_monotone mono).isWF
  by_cases hne : (g '' S).Nonempty
  · let z := wf.min hne
    obtain ⟨x₀, hx₀, hz⟩ := wf.min_mem hne
    have hlt : v x₀ < 2 := hx₀
    obtain ⟨D, hD⟩ := exists_nat_gt (v x₀ / (2 - v x₀))
    refine ⟨D, ?_⟩
    intro x
    dsimp only
    intro hx
    have hmin := wf.min_le hne (show g x ∈ g '' S from ⟨x, hx, rfl⟩)
    rw [← hz] at hmin
    change v x ≤ v x₀ at hmin
    have hD0 : (0:ℚ) < (D:ℚ)+1 := by positivity
    have hD' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hD
    have hd : v x₀ / ((D:ℚ)+1) ≤ 2 - v x₀ :=
      (div_le_iff₀ hD0).mpr (by nlinarith)
    change v x * (1 + 1 / ((D:ℚ)+1)) ≤ 2
    refine (mul_le_mul_of_nonneg_right hmin (by positivity)).trans ?_
    rw [mul_add, mul_one, mul_one_div]
    linarith
  · refine ⟨0, ?_⟩
    intro x
    dsimp only
    intro hx
    exact False.elim (hne ⟨g x, x, hx, rfl⟩)

theorem bounded_count (K : ℕ) : ∃ D : ℕ, ∀ (P : Finset ℕ) (f : ℕ → ℕ),
    P.card ≤ K → (∀ p ∈ P, 0 < f p) →
    let v := ∏ p ∈ P, (1 + 1 / (f p : ℚ))
    v < 2 → v * (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
  classical
  choose d hd using tuple_gap
  let D := (Finset.range (K+1)).sup d
  refine ⟨D, ?_⟩
  intro P f hk hf
  dsimp only
  intro hv
  let e : (↑P : Type) ≃ Fin P.card := Fintype.equivFinOfCardEq (by simp)
  let x (i : Fin P.card) := f (e.symm i) - 1
  have hprod : ∏ i, (1 + 1 / ((x i : ℚ)+1)) = ∏ p ∈ P, (1 + 1 / (f p : ℚ)) := by
    calc _ = ∏ p : P, (1 + 1 / (f p : ℚ)) := by
           apply Fintype.prod_equiv e.symm
           intro i
           have h := hf (e.symm i) (e.symm i).property
           dsimp [x]
           rw [Nat.cast_sub (by omega : 1 ≤ f (e.symm i)), Nat.cast_one, sub_add_cancel]
         _ = _ := Finset.prod_coe_sort P (fun p : ℕ => 1 + 1 / (f p : ℚ))
  have hh := hd P.card x (hprod ▸ hv)
  rw [hprod] at hh
  have hnat : d P.card ≤ D := Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hrat : (d P.card : ℚ) ≤ (D : ℚ) := by exact_mod_cast hnat
  have hp : 1 / ((D:ℚ)+1) ≤ 1 / ((d P.card:ℚ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hp 1)
    (Finset.prod_nonneg (fun p _ => by positivity))).trans hh

-- A fixed prefix c has at most c retained repeated bases, and the other
-- retained components are the prime 2 and at most k simple odd primes.

end BoundedWeightGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1.H2 := BoundedWeightGap.bounded_count
