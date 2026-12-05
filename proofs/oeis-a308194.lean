import OMAStatements.S_oeis_a308194

/-! Proof of the claim of OEIS A308194 (the argument of the comment). Write s = A063655. For n ≥ 5, s(n) ≥ 5:
s(n) = d + e with d e = n, and d + e ≤ 4 would force n ≤ 4. A composite n ≥ 5 has n = p e with p its least prime
factor and e ≥ 2, so s(n) ≤ p + e < p e = n. A prime p has s(p) = p + 1, and for p ≥ 7, s(p+1) ≤ 2 + (p+1)/2 < p.
So by strong induction every n ≥ 5 reaches 5 (in one step from a composite, two from a prime, none from 5). -/

namespace OMA.P_oeis_a308194

open OMA.S_oeis_a308194

lemma ne (n : ℕ) (hn : 0 < n) : n.divisors.Nonempty := ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩

lemma s_le (n d : ℕ) (hd : d ∣ n) (hn : 0 < n) : A063655 n ≤ d + n / d := by
  unfold A063655
  rw [dif_pos (ne n hn)]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩, rfl⟩)

lemma s_att (n : ℕ) (hn : 0 < n) : ∃ d, d ∣ n ∧ A063655 n = d + n / d := by
  unfold A063655
  rw [dif_pos (ne n hn)]
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ ((ne n hn).image (fun d => d + n / d)))
  exact ⟨d, (Nat.mem_divisors.mp hd).1, he.symm⟩

lemma s_ge5 (n : ℕ) (hn : 5 ≤ n) : 5 ≤ A063655 n := by
  obtain ⟨d, hd, he⟩ := s_att n (by omega)
  rw [he]
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  rw [Nat.mul_div_cancel_left e hd0]
  by_contra hc
  push_neg at hc
  have he4 : e ≤ 4 := by omega
  have hd4 : d ≤ 4 := by omega
  interval_cases d <;> interval_cases e <;> omega

lemma s_prime (p : ℕ) (hp : p.Prime) : A063655 p = p + 1 := by
  apply le_antisymm
  · have := s_le p 1 (one_dvd p) hp.pos
    rw [Nat.div_one] at this; omega
  · obtain ⟨d, hd, he⟩ := s_att p hp.pos
    rw [he]
    rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
    · rw [Nat.div_one]; omega
    · rw [Nat.div_self hp.pos]

lemma s_lt (n : ℕ) (hn : 5 ≤ n) (hnp : ¬ n.Prime) : A063655 n < n := by
  have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnp
  have hp2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hdvd := Nat.minFac_dvd n
  set p := n.minFac with hp_def
  obtain ⟨e, he⟩ := hdvd
  have hpos : 0 < p := by omega
  have h1 := s_le n p ⟨e, he⟩ (by omega)
  have hdiv : n / p = e := by rw [he, Nat.mul_div_cancel_left e hpos]
  rw [hdiv] at h1
  have he2 : 2 ≤ e := by
    by_contra hc
    push_neg at hc
    interval_cases e <;> omega
  nlinarith

lemma s_two (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : A063655 (A063655 p) < p := by
  rw [s_prime p hp]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h1 := s_le (p + 1) 2 (by omega) (by omega)
  omega

theorem main_proof : ∀ n : ℕ, 5 ≤ n → ∃ k : ℕ, A063655^[k] n = 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h5 : n = 5
    · exact ⟨0, by simp [h5]⟩
    by_cases hp : n.Prime
    · have h7 : 7 ≤ n := by
        by_contra hc
        push_neg at hc
        interval_cases n
        · exact h5 rfl
        · exact absurd hp (by norm_num)
      have hm5 : 5 ≤ A063655 (A063655 n) := s_ge5 _ (s_ge5 n hn)
      obtain ⟨k, hk⟩ := ih _ (s_two n hp h7) hm5
      refine ⟨k + 2, ?_⟩
      rw [Function.iterate_add_apply]
      simpa using hk
    · obtain ⟨k, hk⟩ := ih _ (s_lt n hn hp) (s_ge5 n hn)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_add_apply]
      simpa using hk

end OMA.P_oeis_a308194

theorem OMA.solution : type_of% @OMA.S_oeis_a308194.main :=
  OMA.P_oeis_a308194.main_proof
