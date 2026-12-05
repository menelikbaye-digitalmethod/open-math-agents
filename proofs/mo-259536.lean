import OMAStatements.S_mo_259536
import Mathlib

namespace OMA.P_mo_259536

open OMA.S_mo_259536

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable {grade : ℕ → Submodule k A}
variable {m : ℕ} {weight : Fin m → Fin 2} {generator : Fin m → A}

private theorem degree_cons (weight : Fin m → Fin 2) (i : Fin m) (word : List (Fin m)) :
    wordDegree weight (i :: word) = (weight i : ℕ) + wordDegree weight word := by
  have h : weight i = 0 ∨ weight i = 1 := by
    have hi := (weight i).isLt
    rcases show (weight i : ℕ) = 0 ∨ (weight i : ℕ) = 1 by omega with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases h with h | h <;> simp [wordDegree, h, add_comm]

private theorem word_mem [GradedAlgebra grade]
    (hg : ∀ i, generator i ∈ grade (weight i : ℕ))
    (word : List (Fin m)) : (word.map generator).prod ∈ grade (wordDegree weight word) := by
  induction word with
  | nil => exact SetLike.GradedOne.one_mem
  | cons i word ih =>
    rw [degree_cons, List.map_cons, List.prod_cons]
    exact SetLike.GradedMul.mul_mem (hg i) ih

variable [CharZero k]
variable (hcomm : ∀ (i j : ℕ) (x y : A), x ∈ grade i → y ∈ grade j →
    x * y = (-1 : k) ^ (i * j) • (y * x))

include hcomm

private theorem odd_square (hg : ∀ i, generator i ∈ grade (weight i : ℕ))
    (i : Fin m) (hi : weight i = 1) : generator i * generator i = 0 := by
  have hmem : generator i ∈ grade 1 := by simpa [hi] using hg i
  have h : generator i * generator i = -(generator i * generator i) := by
    simpa using hcomm 1 1 (generator i) (generator i) hmem hmem
  have htwo : (2 : k) • (generator i * generator i) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private theorem mul_word_eq_zero (hg : ∀ i, generator i ∈ grade (weight i : ℕ))
    (i : Fin m) (hi : weight i = 1) (word : List (Fin m)) (hm : i ∈ word) :
    generator i * (word.map generator).prod = 0 := by
  induction word with
  | nil => simp at hm
  | cons j word ih =>
    simp only [List.mem_cons] at hm
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases hm with hij | hm
    · subst j
      rw [odd_square hcomm hg i hi, zero_mul]
    · rw [hcomm _ _ _ _ (hg i) (hg j), smul_mul_assoc, mul_assoc, ih hm, mul_zero, smul_zero]

-- A nonzero word has no repeated degree-one letter.
private theorem degree_le_of_nonzero (hg : ∀ i, generator i ∈ grade (weight i : ℕ))
    (word : List (Fin m)) (hne : (word.map generator).prod ≠ 0) :
    wordDegree weight word ≤ m := by
  suffices h : (word.filter fun i => weight i == 1).Nodup by
    simpa [wordDegree] using h.length_le_card
  induction word with
  | nil => simp
  | cons i word ih =>
    have htail : (word.map generator).prod ≠ 0 := fun hz => hne (by simp [hz])
    by_cases hi : weight i = 1
    · rw [List.filter_cons_of_pos (by simp [hi]), List.nodup_cons]
      refine ⟨fun hm => hne ?_, ih htail⟩
      simpa using mul_word_eq_zero hcomm hg i hi word (List.mem_filter.mp hm).1
    · rw [List.filter_cons_of_neg (by simp [hi])]
      exact ih htail

private theorem grade_eq_bot [GradedAlgebra grade] (presentation : Presentation k grade)
    (n : ℕ) (hn : presentation.size < n) : grade n = ⊥ := by
  have hadjoin : Algebra.adjoin k (Set.range presentation.generator) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift, AlgHom.range_eq_top]
    exact presentation.surjective
  have hspan : Submodule.span k (Submonoid.closure (Set.range presentation.generator) : Set A) = ⊤ := by
    rw [← Algebra.adjoin_eq_span, hadjoin]
    rfl
  have hker : (⊤ : Submodule k A) ≤ LinearMap.ker (GradedAlgebra.proj grade n) := by
    rw [← hspan, Submodule.span_le]
    intro a ha
    change a ∈ Submonoid.closure (Set.range presentation.generator) at ha
    rw [← FreeMonoid.mrange_lift] at ha
    obtain ⟨word, rfl⟩ := ha
    change GradedAlgebra.proj grade n (FreeMonoid.lift presentation.generator word) = 0
    rw [FreeMonoid.lift_apply]
    by_cases hz : ((FreeMonoid.toList word).map presentation.generator).prod = 0
    · rw [hz, map_zero]
    · have hdegree := degree_le_of_nonzero hcomm presentation.homogeneous _ hz
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _
        (word_mem presentation.homogeneous _) (by omega)]
  refine le_antisymm (fun x hx => ?_) bot_le
  have hxker := hker (Submodule.mem_top (x := x))
  rwa [LinearMap.mem_ker, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hx] at hxker

end OMA.P_mo_259536

open OMA.S_mo_259536 OMA.P_mo_259536

theorem OMA.solution : type_of% @OMA.S_mo_259536.main := by
  intro k A _ _ _ _ grade _ _ presentation hcomm d _ _ _ _
  let series := hilbertSeries grade d
  refine ⟨PowerSeries.trunc (presentation.size + 1) series, 1, by simp, ?_⟩
  rw [Polynomial.coe_one, mul_one]
  apply PowerSeries.ext
  intro n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · have hgrade := grade_eq_bot hcomm presentation n (by omega)
    have hcycles : cycles grade d n = ⊥ := by simp [cycles, hgrade]
    let _ : Subsingleton (cycles grade d n) := Submodule.subsingleton_iff_eq_bot.mpr hcycles
    change PowerSeries.coeff n (hilbertSeries grade d) = 0
    rw [hilbertSeries, PowerSeries.coeff_mk, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
