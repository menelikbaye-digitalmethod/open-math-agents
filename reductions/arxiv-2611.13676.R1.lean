import OMAStatements.S_arxiv_2611_13676
import Mathlib

/-!
# Reduction of arxiv-2611.13676: explicit substitution word construction and ≤ / ≥ split

Explicitly constructs the infinite fixed-point word `substWord (2 * d - 1)` for every `d ≥ 2`,
proves `iterateFromZero m k <+: iterateFromZero m (k + 1)` and `k + 1 ≤ (iterateFromZero m k).length`,
proves `IsSubstitutionWord (2 * d - 1) (substWord (2 * d - 1))` unconditionally, and splits
`repetitionThreshold d = asymptoticExponent u` into `≤` (`H1`) and `≥` (`H2`).
-/

namespace OMA.R_arxiv_2611_13676_R1

open OMA.S_arxiv_2611_13676

private lemma substitution_length_ge_two (m i : ℕ) : 2 ≤ (substitution m i).length := by
  unfold substitution
  split_ifs <;> simp

private lemma flatMap_length_ge_two_mul {m : ℕ} (l : List ℕ) :
    2 * l.length ≤ (l.flatMap (substitution m)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := substitution_length_ge_two m a
    omega

private lemma iterate_length_ge (m : ℕ) : ∀ k : ℕ, k + 1 ≤ (iterateFromZero m k).length
  | 0 => by simp [iterateFromZero]
  | k + 1 => by
    have hk := iterate_length_ge m k
    have hfm := flatMap_length_ge_two_mul (m := m) (iterateFromZero m k)
    simp only [iterateFromZero]
    omega

private lemma iterate_prefix_succ (m : ℕ) (hm : 2 ≤ m) :
    ∀ k : ℕ, iterateFromZero m k <+: iterateFromZero m (k + 1)
  | 0 => by
    simp only [iterateFromZero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      substitution, show 0 + 1 < m by omega, ↓reduceIte]
    exact ⟨[1], rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := iterate_prefix_succ m hm k
    refine ⟨t.flatMap (substitution m), ?_⟩
    conv_rhs => rw [iterateFromZero, ← ht, List.flatMap_append]
    rfl

private lemma iterate_prefix_of_le (m : ℕ) (hm : 2 ≤ m) :
    ∀ {a b : ℕ}, a ≤ b → iterateFromZero m a <+: iterateFromZero m b := by
  intro a b hab
  induction hab with
  | refl => exact List.prefix_refl _
  | @step b _ ih => exact ih.trans (iterate_prefix_succ m hm b)

private noncomputable def substWord (m n : ℕ) : ℕ :=
  (iterateFromZero m n)[n]'(by have := iterate_length_ge m n; omega)

private lemma substWord_eq_getElem (m : ℕ) (hm : 2 ≤ m) (k j : ℕ)
    (hj : j < (iterateFromZero m k).length) :
    substWord m j = (iterateFromZero m k)[j]'hj := by
  unfold substWord
  let M := max k j
  have h1 : iterateFromZero m j <+: iterateFromZero m M := iterate_prefix_of_le m hm (le_max_right k j)
  have h2 : iterateFromZero m k <+: iterateFromZero m M := iterate_prefix_of_le m hm (le_max_left k j)
  have hj_len : j < (iterateFromZero m j).length := by have := iterate_length_ge m j; omega
  have hM1 : (iterateFromZero m j)[j]'hj_len =
      (iterateFromZero m M)[j]'(lt_of_lt_of_le hj_len h1.length_le) :=
    List.IsPrefix.getElem h1 hj_len
  have hM2 : (iterateFromZero m k)[j]'hj =
      (iterateFromZero m M)[j]'(lt_of_lt_of_le hj h2.length_le) :=
    List.IsPrefix.getElem h2 hj
  exact hM1.trans hM2.symm

private lemma isSubstitutionWord_substWord (d : ℕ) (hd : 2 ≤ d) :
    IsSubstitutionWord (2 * d - 1) (substWord (2 * d - 1)) := by
  intro k
  have hm : 2 ≤ 2 * d - 1 := by omega
  apply List.ext_getElem
  · simp [factor]
  · intro j h1 h2
    simp only [factor, List.getElem_ofFn, zero_add]
    exact substWord_eq_getElem (2 * d - 1) hm k j h2

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : ℕ → ℕ, IsSubstitutionWord (2 * d - 1) u →
    repetitionThreshold d ≤ asymptoticExponent u

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : ℕ → ℕ, IsSubstitutionWord (2 * d - 1) u →
    asymptoticExponent u ≤ repetitionThreshold d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_13676.main := by
  intro h1 h2 d hd
  refine ⟨substWord (2 * d - 1), isSubstitutionWord_substWord d hd, ?_⟩
  exact le_antisymm (h1 d hd _ (isSubstitutionWord_substWord d hd))
    (h2 d hd _ (isSubstitutionWord_substWord d hd))

end OMA.R_arxiv_2611_13676_R1
