import OMAReductions.R_oeis_a141406_R1

/-! Only perfect squares change the divisor sum when the cutoff becomes inclusive.
A lost record must have been overtaken by an earlier square. A new record must
itself be a square, and its increment is exactly its square root. -/
namespace OMA.R_oeis_a141406_R1_H2_R1
open OMA.S_oeis_a141406

private theorem le_sum (n : ℕ) : S1 n ≤ S2 n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hm,lt.le⟩
  · intros; omega

private theorem same_sum {n : ℕ} (h : ¬ ∃ k, k*k=n) : S2 n = S1 n := by
  unfold S1 S2
  congr 1
  ext d
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun le => lt_of_le_of_ne le (fun eq => h ⟨d,eq⟩), LT.lt.le⟩

private theorem square_sum {k : ℕ} (hk : 0 < k) : S2 (k*k) = S1 (k*k)+k := by
  let D := (k*k).divisors.filter (fun d => d*d < k*k)
  have absent : k ∉ D := by simp [D]
  have split : (k*k).divisors.filter (fun d => d*d ≤ k*k) = insert k D := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, D]
    constructor
    · rintro ⟨hm,le⟩
      rcases le.lt_or_eq with lt | eq
      · exact Or.inr ⟨hm,lt⟩
      · left; nlinarith
    · rintro (rfl | ⟨hm,lt⟩)
      · exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by positivity⟩,le_rfl⟩
      · exact ⟨hm,lt.le⟩
  unfold S2
  rw [split,Finset.sum_insert absent]
  exact Nat.add_comm _ _

/-- A preceding square whose bonus catches the current inclusive sum must
also have a witness that prevents the current strict-cutoff record. -/
def H1 : Prop := ∀ n j : ℕ, 3600 < n → 0 < j → j*j < n →
  S2 n ≤ S1 (j*j)+j → ∃ t : ℕ, 1 ≤ t ∧ t < n ∧ S1 n ≤ S1 t

/-- When the current input is square, only an earlier strict sum within
the square-root increment can witness a change in record status. -/
def H2 : Prop := ∀ k m : ℕ, 3600 < k*k → 1 ≤ m → m < k*k →
  S1 (k*k) ≤ S1 m → S1 m < S1 (k*k)+k →
  ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S1 (k*k)+k ≤ S2 t

theorem main : H1 → H2 → OMA.R_oeis_a141406_R1.H2 := by
  classical
  intro lost gained n hn
  obtain ⟨_,hx⟩ := hn
  by_contra! large
  rcases hx with ⟨hp,hnq⟩ | ⟨hq,hnp⟩
  · unfold Q at hnq
    push Not at hnq
    obtain ⟨m,hm,hmn,ge⟩ := hnq
    by_cases sq : ∃ j, j*j=m
    · obtain ⟨j,rfl⟩ := sq
      have hj : 0 < j := by by_contra! h; simp [show j=0 by omega] at hm
      rw [square_sum hj] at ge
      obtain ⟨t,ht,htn,hge⟩ := lost n j large hj hmn ge
      exact (hp t ht htn).not_ge hge
    · rw [same_sum sq] at ge
      exact (hp m hm hmn).not_ge ((le_sum n).trans ge)
  · unfold P at hnp
    push Not at hnp
    obtain ⟨m,hm,hmn,ge⟩ := hnp
    by_cases sq : ∃ k, k*k=n
    · obtain ⟨k,rfl⟩ := sq
      have hk : 0 < k := by by_contra! h; simp [show k=0 by omega] at large
      have lt := (le_sum m).trans_lt (hq m hm hmn)
      rw [square_sum hk] at lt
      obtain ⟨t,ht,htn,hge⟩ := gained k m large hm hmn ge lt
      have strict := hq t ht htn
      rw [square_sum hk] at strict
      omega
    · have lt := (le_sum m).trans_lt (hq m hm hmn)
      rw [same_sum sq] at lt
      omega

end OMA.R_oeis_a141406_R1_H2_R1
