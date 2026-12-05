import OMAReductions.R_Erdos70_erdos_70_R1
-- Credit: @LordMike

/-!
The cases n = 2 and n = 3. Two reals carry no triple of distinct points, so they form a blue
set. For n = 3, either some triple is blue (its three points form a blue set, by the symmetry of
the colouring) or every triple is red, and then an order embedding of the countable ordinal into
the reals (Mathlib: Order.embedding_from_countable_to_dense) gives a red set.
-/

open scoped Cardinal

namespace OMA.R1FCE70

/-- If every triple of distinct reals is red, any countable ordinal gives a red set. -/
lemma red_of_all_red (β : Ordinal.{0}) (hβ : β.card ≤ ℵ₀) (isRed : ℝ → ℝ → ℝ → Prop)
    (h : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z → isRed x y z) :
    ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise isRed := by
  have : Countable β.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]; exact hβ
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (α := β.ToType) (β := ℝ)
  exact ⟨e, fun x _ y _ z _ hxy hyz hxz => h x y z hxy hyz hxz⟩

end OMA.R1FCE70

open scoped Cardinal Topology in
theorem OMA.solution : OMA.R_Erdos70_erdos_70_R1.H1 := by
  intro β n hβ h2 h3 isRed hsym
  interval_cases n
  · -- n = 2: any two reals form a blue set, vacuously
    right
    refine ⟨{0, 1}, ?_, ?_⟩
    · rw [Cardinal.mk_insert (by norm_num), Cardinal.mk_singleton]; norm_num
    · intro x hx y hy z hz hxy hyz hxz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp_all
  · -- n = 3: a blue triple, or everything is red
    by_cases hall : ∀ x y z : ℝ, x ≠ y → y ≠ z → x ≠ z → isRed x y z
    · exact Or.inl (OMA.R1FCE70.red_of_all_red β hβ isRed hall)
    · right
      push Not at hall
      obtain ⟨x, y, z, hxy, hyz, hxz, hb⟩ := hall
      have hyx := hxy.symm
      have hzy := hyz.symm
      have hzx := hxz.symm
      have P : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → (isRed a b c ↔ isRed b a c) :=
        fun a b c hab hbc hac => (hsym a b c hab hbc hac).1
      have Q : ∀ a b c : ℝ, a ≠ b → b ≠ c → a ≠ c → (isRed a b c ↔ isRed a c b) :=
        fun a b c hab hbc hac => (hsym a b c hab hbc hac).2
      refine ⟨{x, y, z}, ?_, ?_⟩
      · rw [Cardinal.mk_insert (by simp [hxy, hxz]), Cardinal.mk_insert (by simp [hyz]),
          Cardinal.mk_singleton]
        norm_num
      · intro i hi j hj k hk hij hjk hik hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk
        apply hb
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hij
          | exact absurd rfl hjk
          | exact absurd rfl hik
          | exact hr
          | exact (P _ _ _ (by assumption) (by assumption) (by assumption)).1 hr
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr
          | exact (P _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr)
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((P _ _ _ (by assumption) (by assumption) (by assumption)).1 hr)
          | exact (Q _ _ _ (by assumption) (by assumption) (by assumption)).1
              ((P _ _ _ (by assumption) (by assumption) (by assumption)).1
                ((Q _ _ _ (by assumption) (by assumption) (by assumption)).1 hr))
