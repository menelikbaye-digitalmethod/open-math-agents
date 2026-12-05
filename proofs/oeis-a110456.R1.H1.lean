import OMAReductions.R_oeis_a110456_R1

-- Credit: OEIS A110456 and the decimal congruence in the parent reduction.

open OMA.S_oeis_a110456

private theorem fold_concat_bounds (l : List ℕ) (b : ℕ) :
    let c := l.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) b
    b + l.sum ≤ c ∧ c ≡ b + l.sum [MOD 3] := by
  induction l generalizing b with
  | nil => simpa using (Nat.ModEq.refl (n := 3) b)
  | cons x l ih =>
    let f := 10 ^ (Nat.digits 10 x).length
    obtain ⟨hle, hmod⟩ := ih (b * f + x)
    have hb : b ≤ b * f := Nat.le_mul_of_pos_right _ (by dsimp [f]; positivity)
    have hf : f ≡ 1 [MOD 3] := by
      simpa only [one_pow] using
        (show (10 : ℕ) ≡ 1 [MOD 3] by decide).pow (Nat.digits 10 x).length
    have hbf : b * f ≡ b [MOD 3] := by
      simpa only [mul_one] using (Nat.ModEq.refl b).mul hf
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons, List.sum_cons]
      change b + (x + l.sum) ≤ l.foldl _ (b * f + x)
      omega
    · simp only [List.foldl_cons, List.sum_cons]
      simpa only [add_assoc] using hmod.trans ((hbf.add (Nat.ModEq.refl x)).add (Nat.ModEq.refl l.sum))

private theorem positive_list_of_sum_one {l : List ℕ}
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 1) : l = [1] := by
  cases l with
  | nil => simp at hsum
  | cons x t =>
    have hx := hpos x (by simp)
    cases t with
    | nil => simpa using hsum
    | cons y s =>
      have hy := hpos y (by simp)
      simp only [List.sum_cons] at hsum
      omega

theorem OMA.solution : OMA.R_oeis_a110456_R1.H1 := by
  intro n _ hn
  have hemp : {q : ℕ | q.Prime ∧ ∃ l : List ℕ, l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧
      l.sum = n ∧ concat l = q} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro q ⟨hprime, l, _, hpos, hsum, rfl⟩
    rcases hn with rfl | ⟨hd, hn⟩
    · have hl := positive_list_of_sum_one hpos hsum
      subst l
      exact Nat.not_prime_one (by simpa [concat] using hprime)
    · have hf := fold_concat_bounds l 0
      change 0 + l.sum ≤ concat l ∧ concat l ≡ 0 + l.sum [MOD 3] at hf
      rw [zero_add, hsum] at hf
      have hdiv : 3 ∣ concat l := Nat.modEq_zero_iff_dvd.mp
        (hf.2.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      exact ((Nat.dvd_prime hprime).mp hdiv).elim (by omega) (by omega)
  unfold a
  rw [hemp]
  simp
