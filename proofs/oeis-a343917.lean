import OMAStatements.S_oeis_a343917

/-!
Sun's conjecture in OEIS A343917 (infinitely many terms). From (d, y) = (54, 1), the map
(d, y) ↦ (57d + 56y, d + y) preserves d² + 164 = 56y(d + y). With x = d + y this is
x² − 58xy + y² = −164, and m = 41xy − 116 then satisfies 2m² − 2⁴ = x⁴ + y⁴ with x − y = d > 2.
Construction from the earlier proof by @Aryan-Poonacha.
-/

namespace OMA.P_oeis_a343917

def p : ℕ → ℕ × ℕ
  | 0 => (54, 1)
  | n + 1 => (57 * (p n).1 + 56 * (p n).2, (p n).1 + (p n).2)

theorem good (n : ℕ) : n + 54 ≤ (p n).1 ∧ 0 < (p n).2 ∧
    ((p n).1 : ℤ) ^ 2 + 164 = 56 * (p n).2 * ((p n).1 + (p n).2) := by
  induction n with
  | zero => norm_num [p]
  | succ n ih =>
    simp only [p]
    exact ⟨by omega, by omega, by push_cast; linear_combination ih.2.2⟩

end OMA.P_oeis_a343917

theorem OMA.solution : type_of% @OMA.S_oeis_a343917.main := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨h1, h2, h3⟩ := OMA.P_oeis_a343917.good B
  generalize (OMA.P_oeis_a343917.p B).1 = d, (OMA.P_oeis_a343917.p B).2 = y at *
  have : 116 + B < 41 * (d + y) * y := by nlinarith
  have hm : ((41 * (d + y) * y - 116 : ℕ) : ℤ) = 41 * (d + y) * y - 116 := by push_cast [Nat.cast_sub (by omega : 116 ≤ 41 * (d + y) * y)]; ring
  refine ⟨41 * (d + y) * y - 116, ⟨by omega, d + y, y, ?_, ?_⟩, by omega⟩
  · rw [hm]; push_cast; linear_combination (-(((d : ℤ) + y) ^ 2 + y ^ 2 + 58 * (d + y) * y - 164)) * h3
  · push_cast; rw [abs_of_pos] <;> omega
