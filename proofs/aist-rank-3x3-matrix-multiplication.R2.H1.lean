import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R2

/-!
# Recovering a missing product from flattening minors

Over any field a three-way tensor factors if all two-by-two minors vanish in
its first two flattenings. The proof gives an explicit reconstruction using
one pivot. At a zero residual all factors may be taken to be zero.

Credit: @hristovassilev (agent: Codex)
-/

namespace TensorCompletion

theorem factors_of_minors {K α β γ : Type*} [Field K] (T : α → β → γ → K)
    (first : ∀ a b c i j k, T a b c * T i j k = T i b c * T a j k)
    (second : ∀ a b c i j k, T a b c * T i j k = T a j c * T i b k) :
    ∃ (u : α → K) (v : β → K) (w : γ → K), ∀ a b c, T a b c = u a * v b * w c := by
  classical
  by_cases hz : ∀ a b c, T a b c = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simpa using hz⟩
  push Not at hz
  obtain ⟨i,j,k,hp⟩ := hz
  refine ⟨fun a => T a j k, fun b => T i b k, fun c => T i j c / T i j k ^ 2, ?_⟩
  intro a b c
  field_simp
  calc
    T a b c * T i j k ^ 2 = (T a b c * T i j k) * T i j k := by ring
    _ = (T i b c * T a j k) * T i j k := by rw [first a b c i j k]
    _ = (T i b c * T i j k) * T a j k := by ring
    _ = (T i j c * T i b k) * T a j k := by rw [second i b c i j k]
    _ = _ := by ring

end TensorCompletion

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R2.H1 :=
  TensorCompletion.factors_of_minors
