import OMAStatements.S_mo_306940

namespace Aux306940
open OMA.S_mo_306940

theorem R_nzd (f g : analyticRing) (h : f * g = 0) : f = 0 ∨ g = 0 := by
  have hf : AnalyticOnNhd ℝ f.val Set.univ := fun x _ => f.property x
  have hg : AnalyticOnNhd ℝ g.val Set.univ := fun x _ => g.property x
  have key := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hf hg (fun z _ => by
    have := congrArg (fun k : analyticRing => k.val z) h
    simpa using this) isPreconnected_univ
  rcases key with h1 | h1
  · left; apply Subtype.ext; funext z; exact h1 z trivial
  · right; apply Subtype.ext; funext z; exact h1 z trivial

instance : NoZeroDivisors analyticRing := ⟨fun {a b} h => R_nzd a b h⟩

def Bd (A : Op) (n : ℕ) : Prop := ∀ k, n < k → A k = 0

theorem term_apply (i j : ℕ) (a b : analyticRing) (k : ℕ) :
    term i j a b k = ∑ l ∈ Finset.range (i + 1),
      if i + j - l = k then ((i.choose l) • (a * (D ^ l) b)) else 0 := by
  simp only [term, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem term_high (i j : ℕ) (a b : analyticRing) (k : ℕ) (h : i + j < k) :
    term i j a b k = 0 := by
  rw [term_apply]
  apply Finset.sum_eq_zero
  intro l hl
  rw [if_neg (by omega)]

theorem term_top (i j : ℕ) (a b : analyticRing) : term i j a b (i + j) = a * b := by
  rw [term_apply, Finset.sum_eq_single 0]
  · simp
  · intro l hl h0
    have := Finset.mem_range.mp hl
    rw [if_neg (by omega)]
  · intro h; simp at h

theorem term_zero_left (i j : ℕ) (b : analyticRing) : term i j 0 b = 0 := by
  simp [term]

theorem term_zero_right (i j : ℕ) (a : analyticRing) : term i j a 0 = 0 := by
  simp [term]

theorem term_add_left (i j : ℕ) (a a' b : analyticRing) :
    term i j (a + a') b = term i j a b + term i j a' b := by
  simp [term, add_mul, Finset.sum_add_distrib]

theorem term_add_right (i j : ℕ) (a b b' : analyticRing) :
    term i j a (b + b') = term i j a b + term i j a b' := by
  simp [term, mul_add, Finset.sum_add_distrib]

theorem comp_apply (A B : Op) (k : ℕ) :
    comp A B k = ∑ i ∈ A.support, ∑ j ∈ B.support, term i j (A i) (B j) k := by
  simp [comp, Finsupp.sum, Finsupp.finsetSum_apply]

theorem le_of_mem {A : Op} {n : ℕ} (h : Bd A n) {i : ℕ} (hi : i ∈ A.support) : i ≤ n := by
  by_contra hc
  exact (Finsupp.mem_support_iff.mp hi) (h i (by omega))

theorem comp_high {A B : Op} {n m : ℕ} (hA : Bd A n) (hB : Bd B m) : Bd (comp A B) (n + m) := by
  intro k hk
  rw [comp_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have := le_of_mem hA hi
  have := le_of_mem hB hj
  exact term_high _ _ _ _ _ (by omega)

theorem comp_top {A B : Op} {n m : ℕ} (hA : Bd A n) (hB : Bd B m) :
    comp A B (n + m) = A n * B m := by
  rw [comp_apply, Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single m]
    · exact term_top _ _ _ _
    · intro j hj hjm
      have := le_of_mem hB hj
      exact term_high _ _ _ _ _ (by omega)
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, term_zero_right]; simp
  · intro i hi hin
    apply Finset.sum_eq_zero
    intro j hj
    have := le_of_mem hA hi
    have := le_of_mem hB hj
    exact term_high _ _ _ _ _ (by omega)
  · intro h
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finsupp.notMem_support_iff.mp h, term_zero_left]; simp

theorem comp_add_left (A C B : Op) : comp (A + C) B = comp A B + comp C B := by
  unfold comp
  rw [Finsupp.sum_add_index']
  · intro i; simp [Finsupp.sum, term_zero_left]
  · intro i a a'
    simp [Finsupp.sum, term_add_left, Finset.sum_add_distrib]

theorem comp_add_right (A B C : Op) : comp A (B + C) = comp A B + comp A C := by
  unfold comp
  rw [← Finsupp.sum_add]
  congr 1
  funext i a
  rw [Finsupp.sum_add_index']
  · intro j; exact term_zero_right _ _ _
  · intro j b b'; exact term_add_right _ _ _ _ _

theorem bd_order (A : Op) : Bd A (order A) := by
  intro k hk
  by_contra hc
  have : k ≤ order A := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hc)
  omega

theorem top_ne (A : Op) (hA : A ≠ 0) : A (order A) ≠ 0 := by
  have hne : A.support.Nonempty := Finsupp.support_nonempty_iff.mpr hA
  obtain ⟨i, hi, hi2⟩ := Finset.exists_mem_eq_sup A.support hne id
  have : order A = i := hi2
  rw [this]
  exact Finsupp.mem_support_iff.mp hi

theorem ne_zero_of_order {A : Op} (h : 1 ≤ order A) : A ≠ 0 := by
  rintro rfl
  simp [order] at h

end Aux306940

open OMA.S_mo_306940 Aux306940 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306940.main) := by
  rintro ⟨A, B, hA, hB, hne, h⟩
  have bA := bd_order A
  have bB := bd_order B
  have hα := top_ne A (ne_zero_of_order hA)
  have hβ := top_ne B (ne_zero_of_order hB)
  set n := order A with hn
  set m := order B with hm
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exfalso
      have h1 := comp_top bB (comp_high bA bB)
      rw [comp_top bA bB, ← h] at h1
      rw [comp_high bA (comp_high bB bA) _ (by omega)] at h1
      exact mul_ne_zero hβ (mul_ne_zero hα hβ) h1.symm
    · exact heq
    · exfalso
      have h1 := comp_top bA (comp_high bB bA)
      rw [comp_top bB bA, h] at h1
      rw [comp_high bB (comp_high bA bB) _ (by omega)] at h1
      exact mul_ne_zero hα (mul_ne_zero hβ hα) h1.symm
  rw [← hnm] at bB hβ
  have hαβ : A n = B n := by
    have h1 := comp_top bA (comp_high bB bA)
    have h2 := comp_top bB (comp_high bA bB)
    rw [comp_top bB bA] at h1
    rw [comp_top bA bB] at h2
    rw [h, h2] at h1
    have h3 : A n * B n * (B n - A n) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero hα hβ)
    · exact (sub_eq_zero.mp h4).symm
  obtain ⟨C, rfl⟩ : ∃ C, B = A + C := ⟨B - A, by abel⟩
  have hC : C ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have hCn : C n = 0 := by
    have := hαβ
    simp only [Finsupp.add_apply] at this
    linear_combination -this
  have bC0 : Bd C n := by
    intro k hk
    have h1 := bB k hk
    have h2 := bA k hk
    simp only [Finsupp.add_apply] at h1
    rw [h2] at h1
    simpa using h1
  have bC := bd_order C
  have hγ := top_ne C hC
  set c := order C with hc
  have hcn : c < n := by
    rcases lt_trichotomy c n with h1 | h1 | h1
    · exact h1
    · rw [h1] at hγ; exact absurd hCn hγ
    · exact absurd (bC0 c h1) hγ
  simp only [comp_add_left, comp_add_right] at h
  have key : comp A (comp C A) = comp C (comp A A) + (comp A (comp A C) + comp C (comp A C)) := by
    rw [add_assoc] at h; exact add_left_cancel h
  have k1 := comp_top bA (comp_high bC bA)
  rw [comp_top bC bA] at k1
  have k2 := comp_top bA (comp_high bA bC)
  rw [comp_top bA bC] at k2
  have k3 := comp_top bC (comp_high bA bA)
  rw [comp_top bA bA] at k3
  have k4 := comp_high bC (comp_high bA bC) (n + (c + n)) (by omega)
  have e2 : n + (n + c) = n + (c + n) := by omega
  have e3 : c + (n + n) = n + (c + n) := by omega
  rw [e2] at k2
  rw [e3] at k3
  have := congrArg (fun X : Op => X (n + (c + n))) key
  simp only [Finsupp.add_apply] at this
  rw [k1, k2, k3, k4] at this
  have h3 : A n * A n * C c = 0 := by linear_combination -this
  exact mul_ne_zero (mul_ne_zero hα hα) hγ h3
