import OMAStatements.S_oeis_a365429

namespace OMA.P_oeis_a365429
open OMA.S_oeis_a365429 Finset

lemma subset_sums (S : Finset ℕ) : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S with y < x, y) →
    ∀ m ≤ ∑ y ∈ S, y, ∃ s ⊆ S, ∑ y ∈ s, y = m := by
  induction S using Finset.induction_on_max with
  | empty => intro _ m hm; exact ⟨∅, by simp_all⟩
  | insert a T hlt ih =>
    intro hS m hm
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have hT := ih fun x hx => by simpa [filter_insert, lt_asymm (hlt x hx)] using hS x (by simp [hx])
    rw [sum_insert haT] at hm
    by_cases h : m ≤ ∑ y ∈ T, y
    · obtain ⟨s, hs, e⟩ := hT m h; exact ⟨s, hs.trans (subset_insert _ _), e⟩
    · have ha := hS a (by simp)
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem hlt] at ha
      obtain ⟨s, hs, e⟩ := hT (m - a) (by omega)
      exact ⟨insert a s, insert_subset_insert _ hs, by rw [sum_insert fun h => haT (hs h)]; omega⟩

lemma key (n : ℕ) (hd : IsDense n) : ∀ x ∈ n.divisors, x ≤ 1 + ∑ y ∈ n.divisors with y < x, y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx
  by_cases x ≤ 1
  · omega
  obtain ⟨d, hdD, hdm⟩ := exists_max_image (n.divisors.filter (· < x)) id ⟨1, by simp_all⟩
  simp only [mem_filter] at hdD
  obtain ⟨e, he, hde, he2⟩ := hd d hdD.1 (by have := Nat.divisor_le hx; omega)
  have hex : x ≤ e := by by_contra h; have := hdm e (by simp_all); simp at this; omega
  have := ih d hdD.2 hdD.1
  have := sum_le_sum_of_subset (f := id) (show insert d (n.divisors.filter (· < d)) ⊆ n.divisors.filter (· < x) by
    intro y hy; simp at hy ⊢; rcases hy with rfl | h <;> simp_all; omega)
  rw [sum_insert (by simp)] at this
  simp at *
  omega

end OMA.P_oeis_a365429

open OMA.S_oeis_a365429 OMA.P_oeis_a365429 in
theorem OMA.solution : type_of% @OMA.S_oeis_a365429.main := by
  intro n _
  unfold a b
  by_cases hd : IsDense n <;> simp [hd]
  refine (if_pos fun k hk => ?_).ge
  rw [ArithmeticFunction.sigma_one_apply] at hk
  obtain ⟨s, hs, e⟩ := subset_sums _ (key n hd) k hk
  exact ⟨s, Finset.mem_powerset.2 hs, e⟩
