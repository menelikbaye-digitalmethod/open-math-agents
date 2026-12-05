import OMAReductions.R_Erdos70_erdos_70_variants_omega_times_two_four_R2
import Mathlib

open Cardinal

theorem OMA.solution : OMA.R_Erdos70_erdos_70_variants_omega_times_two_four_R2.H1 := by
  intro h isRed hsym
  have sortP : ∀ (P : ℝ → ℝ → ℝ → Prop),
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z → (P x y z ↔ P y x z) ∧ (P x y z ↔ P x z y)) →
      ∀ s : Set ℝ, (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z → P x y z) → s.Triplewise P := by
    intro P hP s hinc x hx y hy z hz hxy hyz hxz
    have s12 : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → P y x z → P x y z :=
      fun x y z a b c h => (hP x y z a b c).1.mpr h
    have s23 : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → P x z y → P x y z :=
      fun x y z a b c h => (hP x y z a b c).2.mpr h
    have hyx := hxy.symm
    have hzy := hyz.symm
    have hzx := hxz.symm
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hxz with h3 | h3
    · exact hinc x hx y hy z hz h1 h2
    · exfalso; linarith
    · exact s23 x y z hxy hyz hxz (hinc x hx z hz y hy h3 h2)
    · exact s23 x y z hxy hyz hxz (s12 x z y hxz hzy hxy (hinc z hz x hx y hy h3 h1))
    · exact s12 x y z hxy hyz hxz (hinc y hy x hx z hz h1 h3)
    · exact s12 x y z hxy hyz hxz (s23 y x z hyx hxz hyz (hinc y hy z hz x hx h2 h3))
    · exfalso; linarith
    · exact s12 x y z hxy hyz hxz (s23 y x z hyx hxz hyz
        (s12 y z x hyz hzx hyx (hinc z hz y hy x hx h2 h1)))
  rcases h isRed hsym with ⟨a, b, ha, hb, hab, h1, h2, h3, h4⟩ |
      ⟨x1, x2, x3, x4, h12, h23, h34, n1, n2, n3, n4⟩
  · have iso : Nonempty (((· < ·) : (Ordinal.omega0 * 2 : Ordinal.{0}).ToType → _ → Prop) ≃r
        (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : ℕ → ℕ → Prop))) := by
      apply Ordinal.type_eq.mp
      rw [Ordinal.type_toType, Ordinal.type_sum_lex, Ordinal.type_nat_lt,
        show (2 : Ordinal) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
    obtain ⟨φ⟩ := iso
    let g : ℕ ⊕ ℕ → ℝ := Sum.elim a b
    have gmono : ∀ x y : ℕ ⊕ ℕ, Sum.Lex (· < ·) (· < ·) x y → g x < g y := by
      intro x y hxy
      rcases x with i | i <;> rcases y with j | j
      · simp only [Sum.lex_inl_inl] at hxy
        exact ha hxy
      · exact hab i j
      · simp only [Sum.lex_inr_inl] at hxy
      · simp only [Sum.lex_inr_inr] at hxy
        exact hb hxy
    have key : ∀ p q r : ℕ ⊕ ℕ, Sum.Lex (· < ·) (· < ·) p q → Sum.Lex (· < ·) (· < ·) q r →
        isRed (g p) (g q) (g r) := by
      intro p q r hpq hqr
      rcases p with i | i <;> rcases q with j | j <;> rcases r with k | k <;>
        simp only [Sum.lex_inl_inl, Sum.lex_inr_inr, Sum.lex_inr_inl] at hpq hqr <;>
        simp only [g, Sum.elim_inl, Sum.elim_inr]
      · exact h1 i j k hpq hqr
      · exact h2 i j k hpq
      · exact h3 i j k hqr
      · exact h4 i j k hpq hqr
    have fmono : StrictMono (fun x : (Ordinal.omega0 * 2 : Ordinal.{0}).ToType => g (φ x)) :=
      fun x y hxy => gmono _ _ (φ.map_rel_iff.mpr hxy)
    let e : (Ordinal.omega0 * 2 : Ordinal.{0}).ToType ↪o ℝ := OrderEmbedding.ofStrictMono _ fmono
    refine Or.inl ⟨e, sortP isRed hsym _ ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ huv hvw
    change g (φ u) < g (φ v) at huv
    change g (φ v) < g (φ w) at hvw
    change isRed (g (φ u)) (g (φ v)) (g (φ w))
    exact key _ _ _ (φ.map_rel_iff.mpr (fmono.lt_iff_lt.mp huv))
      (φ.map_rel_iff.mpr (fmono.lt_iff_lt.mp hvw))
  · refine Or.inr ⟨{x1, x2, x3, x4}, ?_, sortP (fun x y z => ¬ isRed x y z) ?_ _ ?_⟩
    · rw [Cardinal.mk_insert, Cardinal.mk_insert, Cardinal.mk_insert, Cardinal.mk_singleton]
      · norm_num
      · simp only [Set.mem_singleton_iff]
        intro h; linarith
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        intro h; rcases h with h | h <;> linarith
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        intro h; rcases h with h | h | h <;> linarith
    · intro x y z a b c
      exact ⟨not_congr (hsym x y z a b c).1, not_congr (hsym x y z a b c).2⟩
    · intro x hx y hy z hz hxy hyz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;>
        first
        | (exfalso; linarith)
        | exact n1
        | exact n2
        | exact n3
        | exact n4
