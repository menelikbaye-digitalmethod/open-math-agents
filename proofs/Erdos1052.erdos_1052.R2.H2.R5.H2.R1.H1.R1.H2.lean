import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H1_R1
import Mathlib.Order.WellFoundedSet

-- Credit: @bgross0
-- The Dickson maximum argument adapts BoundedWeightGap.tuple_gap by @futurum-dev
-- from the accepted proof Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H2.
namespace ReciprocalProductBound

lemma tuple_bound (k : ℕ) (t : ℚ) : ∃ D : ℕ, ∀ (y : Fin k → ℕ) (x : ℕ),
    let w := ∏ i, (1 + 1 / ((y i : ℚ) + 1))
    w < t → w * ((x : ℚ) + 1) = x * t → x ≤ D := by
  classical
  let v (y : Fin k → ℕ) : ℚ := ∏ i, (1 + 1 / ((y i : ℚ) + 1))
  let g (y : Fin k → ℕ) : ℚᵒᵈ := OrderDual.toDual (v y)
  have mono : Monotone g := by
    intro y z hyz
    change v z ≤ v y
    apply Finset.prod_le_prod (fun i _ => by positivity)
    intro i _
    have h : (y i : ℚ) ≤ (z i : ℚ) := by exact_mod_cast hyz i
    have h0 : (0 : ℚ) < (y i : ℚ) + 1 := by positivity
    linarith [one_div_le_one_div_of_le h0 (by linarith : (y i : ℚ) + 1 ≤ (z i : ℚ) + 1)]
  let T := {y : Fin k → ℕ | v y < t}
  have wf := ((Set.isPWO_of_wellQuasiOrderedLE T).image_of_monotone mono).isWF
  by_cases hne : (g '' T).Nonempty
  · obtain ⟨y₀, hy₀, hz⟩ := wf.min_mem hne
    have hlt : v y₀ < t := hy₀
    obtain ⟨D, hD⟩ := exists_nat_gt (v y₀ / (t - v y₀))
    refine ⟨D, ?_⟩
    intro y x
    dsimp only
    intro hy hx
    have hmin := wf.min_le hne (show g y ∈ g '' T from ⟨y, hy, rfl⟩)
    rw [← hz] at hmin
    change v y ≤ v y₀ at hmin
    have hD' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hD
    have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    have hmul := mul_le_mul_of_nonneg_right hmin (by positivity : (0 : ℚ) ≤ x + 1)
    have hxD : (x : ℚ) < D := by nlinarith
    exact_mod_cast hxD.le
  · refine ⟨0, ?_⟩
    intro y x
    dsimp only
    intro hy _
    exact False.elim (hne ⟨g y, y, hy, rfl⟩)

lemma finset_bound (m : ℕ) (t : ℚ) : ∃ D : ℕ, ∀ (S : Finset ℕ) (x : ℕ),
    S.card ≤ m → (∀ p ∈ S, 0 < p) →
    let w := ∏ p ∈ S, (1 + 1 / (p : ℚ))
    w < t → w * ((x : ℚ) + 1) = x * t → x ≤ D := by
  classical
  choose d hd using fun k => tuple_bound k t
  let D := (Finset.range (m + 1)).sup d
  refine ⟨D, ?_⟩
  intro S x hm hp
  dsimp only
  intro hw hx
  let e : (↑S : Type) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let y (i : Fin S.card) := (e.symm i : ℕ) - 1
  have hprod : ∏ i, (1 + 1 / ((y i : ℚ) + 1)) = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    calc
      _ = ∏ p : S, (1 + 1 / ((p : ℕ) : ℚ)) := by
        apply Fintype.prod_equiv e.symm
        intro i
        have h := hp (e.symm i) (e.symm i).property
        dsimp [y]
        rw [Nat.cast_sub (by omega : 1 ≤ (e.symm i : ℕ)), Nat.cast_one, sub_add_cancel]
      _ = _ := Finset.prod_coe_sort S (fun p : ℕ => 1 + 1 / (p : ℚ))
  have hh := hd S.card y x (hprod ▸ hw) (by simpa only [hprod] using hx)
  have hnat : d S.card ≤ D := Finset.le_sup (Finset.mem_range.mpr (by omega : S.card < m + 1))
  exact hh.trans hnat

lemma bound (A B m : ℕ) (hA : 0 < A) : ∃ X : ℕ, ∀ (x : ℕ) (S : Finset ℕ),
    (∀ p ∈ S, 0 < p) → S.card ≤ m →
    (x + 1) * A * (∏ p ∈ S, (1 + p)) = x * B * ∏ p ∈ S, p → x ≤ X := by
  classical
  obtain ⟨X, hX⟩ := finset_bound m ((B : ℚ) / A)
  refine ⟨X, ?_⟩
  intro x S hp hm hbal
  let w : ℚ := ∏ p ∈ S, (1 + 1 / (p : ℚ))
  have hP : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
  have hw : 0 < w := Finset.prod_pos fun p _ => by positivity
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA
  have hprod : w * (∏ p ∈ S, (p : ℚ)) = ∏ p ∈ S, (1 + (p : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
    ring
  have hbalQ : ((x : ℚ) + 1) * A * (∏ p ∈ S, (1 + (p : ℚ))) = x * B * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  rw [← hprod] at hbalQ
  have heq : w * ((x : ℚ) + 1) = x * ((B : ℚ) / A) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hAq.ne').mpr
    apply mul_right_cancel₀ hP.ne'
    nlinarith only [hbalQ]
  have hlt : w < (B : ℚ) / A := by
    have hx0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    nlinarith
  exact hX S x hm hp hlt heq

end ReciprocalProductBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H1_R1.H2 := by
  intro A B K hA _
  obtain ⟨M, hM⟩ := ReciprocalProductBound.bound A B K hA
  refine ⟨M, ?_⟩
  intro m T hT hp h
  have hx := hM (4 ^ m) T hp hT (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
  exact (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 4))).trans hx
