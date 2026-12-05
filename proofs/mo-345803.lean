import OMAStatements.S_mo_345803
import Mathlib
open OMA.S_mo_345803
private noncomputable def L (n : ℕ) (t : ℝ) := 1 / (1 + (n : ℝ) * (t*(4-t))^2)
private lemma hs (n : ℕ) : ContDiff ℝ ⊤ (L n) := by
  unfold L
  fun_prop (disch := intro x; positivity)
private lemma hp (n : ℕ) (t : ℝ) : 0 < L n t := by unfold L; positivity
private lemma hb : positiveInj L 0 := by
    refine ⟨1/2, by norm_num, ?_⟩
    intro n p x hx y hy he
    simp [expAt,L] at he
    have hz : ((x-y : ℝ) : AddCircle (1:ℝ)) = 0 := by rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
    simp at hk
    rcases hx with ⟨hx,hx'⟩
    rcases hy with ⟨hy,hy'⟩
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have a : (-1 : ℤ) < k := by exact_mod_cast h1
    have b : k < 1 := by exact_mod_cast h2
    have : k = 0 := by omega
    subst k
    push_cast at hk
    linarith
private lemma bad : ¬ positiveInj L 1 := by
  rintro ⟨r,hr,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  have hl : L n 1 < r := by
    unfold L
    apply (div_lt_iff₀ (by positivity)).2
    have := (div_lt_iff₀ hr).1 hn
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]
  have eq := h n 0 (x₁ := (0 : ℝ)) (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r) r) (x₂ := L n 1) (⟨by linarith [hp n 1],hl⟩) (by simp [expAt, ne_of_gt (hp n 1),AddCircle.coe_period])
  linarith [hp n 1]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345803.main) := by
  rintro (⟨r,hr,h⟩|h)
  · apply bad
    refine ⟨r,hr,fun n => h (L n) (hs n) (hp n) ?_ ?_⟩
    · intro t
      unfold L
      ring
    · simp [L]
  · exact bad (h L hs hp hb 1 (by norm_num))
