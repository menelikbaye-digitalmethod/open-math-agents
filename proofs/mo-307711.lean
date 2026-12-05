import OMAStatements.S_mo_307711

-- Same counterexample as the first proof of this problem; the case analysis is done uniformly.
open OMA.S_mo_307711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307711.main) := by
  intro h
  have nc : ∀ S : Finset (ℝ × ℝ), ∀ x y z : ℝ × ℝ, x ∈ S → y ∈ S → z ∈ S →
      (x.1 - z.1) * (y.2 - z.2) ≠ (y.1 - z.1) * (x.2 - z.2) → ¬ Coll S := by
    rintro S x y z hx hy hz hne ⟨a, b, c, hab, k⟩
    have kx := k x hx
    have ky := k y hy
    have kz := k z hz
    unfold OnLine at kx ky kz
    apply hne
    rcases hab with h0 | h0
    · apply mul_left_cancel₀ h0
      linear_combination (y.2 - z.2) * (kx - kz) - (x.2 - z.2) * (ky - kz)
    · apply mul_left_cancel₀ h0
      linear_combination (x.1 - z.1) * (ky - kz) - (y.1 - z.1) * (kx - kz)
  obtain ⟨a, b, c, -, ⟨⟨p, hp, q, hq, hpq, h1, h2, hu⟩, hn⟩ | ⟨⟨p, hp, q, hq, hpq, h1, h2, hu⟩, hn⟩⟩ :=
    h {(0, 0), (4, 4), (2, 2), (3, 0)} {(12, 0), (0, -12), (6, -6), (0, 6)}
      (by simp [Finset.disjoint_left])
      (nc _ (0, 0) (4, 4) (3, 0) (by simp) (by simp) (by simp) (by norm_num))
      (nc _ (12, 0) (0, -12) (0, 6) (by simp) (by simp) (by simp) (by norm_num))
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, OnLine] at hp hq hu hn
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      (try norm_num [OnLine] at hpq h1 h2 hu hn) <;> (try grind)
