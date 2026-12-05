import OMAStatements.S_mo_301225

open NumberField

namespace OMA.P301225

lemma intCast_mul_mem {F D : Type} [Field F] [Ring D] [Algebra F D]
    (Δ : Subalgebra (𝓞 F) D) (k : ℤ) {x : D} (hx : x ∈ Δ) : (k : D) * x ∈ Δ :=
  Δ.mul_mem (Δ.intCast_mem k) hx

/-- Every element of the `F`-span of `Δ` has a nonzero integer multiple in `Δ`. -/
lemma exists_int_mul_mem {F D : Type} [Field F] [NumberField F] [Ring D] [Algebra F D]
    (Δ : Subalgebra (𝓞 F) D) {x : D}
    (hx : x ∈ Submodule.span F (Δ : Set D)) : ∃ m : ℤ, m ≠ 0 ∧ (m : D) * x ∈ Δ := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using hy⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, hay⟩ := hy
    obtain ⟨c, hc, hcz⟩ := hz
    refine ⟨a * c, mul_ne_zero ha hc, ?_⟩
    have : ((a * c : ℤ) : D) * (y + z) = (c : D) * ((a : D) * y) + (a : D) * ((c : D) * z) := by
      push_cast
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Int.cast_mul c a, mul_comm c a, Int.cast_mul]
    rw [this]
    exact Δ.add_mem (intCast_mul_mem Δ c hay) (intCast_mul_mem Δ a hcz)
  | smul r y _ hy =>
    obtain ⟨a, ha, hay⟩ := hy
    obtain ⟨⟨o, ⟨n', hn'⟩⟩, hon⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 F) (nonZeroDivisors ℤ)) r
    obtain ⟨k, hk, rfl⟩ := hn'
    refine ⟨k * a, mul_ne_zero (nonZeroDivisors.ne_zero hk) ha, ?_⟩
    have h1 : algebraMap (𝓞 F) D o = algebraMap F D r * (k : D) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F D]
      simp only at hon
      rw [← hon, map_mul]
      simp
    have e : ((k * a : ℤ) : D) * (r • y) = o • ((a : D) * y) := by
      rw [Algebra.smul_def, Algebra.smul_def, h1]
      push_cast
      set R := algebraMap F D r
      calc (k : D) * a * (R * y) = (k : D) * ((a : D) * R) * y := by simp only [mul_assoc]
        _ = (k : D) * (R * a) * y := by rw [(Int.cast_commute a R).eq]
        _ = ((k : D) * R) * (a * y) := by simp only [mul_assoc]
        _ = (R * k) * (a * y) := by rw [(Int.cast_commute k R).eq]
    rw [e]
    exact Δ.smul_mem hay o

end OMA.P301225

open OMA.P301225

theorem OMA.solution : type_of% @OMA.S_mo_301225.main := by
  intro F D _ _ _ _ _ _ Δ hΔ 𝔟 h𝔟
  obtain ⟨⟨_, hspan⟩, _⟩ := hΔ
  obtain ⟨S, hS⟩ := h𝔟.1
  have key : ∀ T : Finset D, ∃ M : ℤ, M ≠ 0 ∧ ∀ s ∈ T, (M : D) * s ∈ Δ := by
    intro T
    classical
    refine Finset.induction_on T ⟨1, one_ne_zero, by simp⟩ ?_
    intro t T _ ih
    obtain ⟨M, hM, hMT⟩ := ih
    have ht : t ∈ Submodule.span F (Δ : Set D) := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨a, ha, hat⟩ := exists_int_mul_mem Δ ht
    refine ⟨a * M, mul_ne_zero ha hM, ?_⟩
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · have : ((a * M : ℤ) : D) * s = (M : D) * ((a : D) * s) := by
        push_cast; rw [← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_comm a M]
      rw [this]; exact intCast_mul_mem Δ M hat
    · have : ((a * M : ℤ) : D) * s = (a : D) * ((M : D) * s) := by
        push_cast; rw [mul_assoc]
      rw [this]; exact intCast_mul_mem Δ a (hMT s hs)
  obtain ⟨M, hM, hMS⟩ := key S
  refine ⟨M, hM, fun y hy => ?_⟩
  have hMy : (M : D) * y ∈ Δ := by
    rw [← hS] at hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact hMS z hz
    | zero => simp
    | add z w _ _ hz hw => rw [mul_add]; exact Δ.add_mem hz hw
    | smul o z _ hz => rw [mul_smul_comm]; exact Δ.smul_mem hz o
  exact ⟨hMy, by rw [← (Int.cast_commute M y).eq]; exact hMy⟩
