import OMAReductions.R_oeis_a083183_R1

-- Step H2 of reduction oeis-a083183.R1 (reductions/oeis-a083183.R1.lean)
-- Credit: @julianibarz

private lemma prime377232773 : Nat.Prime 377232773 := by
  apply lucas_primality 377232773 (2 : ZMod 377232773)
  · change (2 : ZMod 377232773) ^ 377232772 = 1
    reduce_mod_char
  · intro q hq hqd
    have hfac : 377232773 - 1 = 2 ^ 2 * 7 ^ 3 * 274951 := by norm_num
    rw [hfac] at hqd
    have hcases : q = 2 ∨ q = 7 ∨ q = 274951 := by
      rcases hq.dvd_mul.mp hqd with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_seven).mp
            (hq.dvd_of_dvd_pow h)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
    rcases hcases with rfl | rfl | rfl
    · change (2 : ZMod 377232773) ^ 188616386 ≠ 1
      reduce_mod_char
      intro he
      exact (by norm_num : (377232772 : ℕ) ≠ 1) (congrArg ZMod.val he)
    · change (2 : ZMod 377232773) ^ 53890396 ≠ 1
      reduce_mod_char
      intro he
      exact (by norm_num : (258566290 : ℕ) ≠ 1) (congrArg ZMod.val he)
    · change (2 : ZMod 377232773) ^ 1372 ≠ 1
      reduce_mod_char
      intro he
      exact (by norm_num : (279154173 : ℕ) ≠ 1) (congrArg ZMod.val he)


private lemma certify (q p : ℕ) (ds : List ℕ) (hq : q.Prime)
    (hd : Nat.digits 10 q = ds) (hr : ds.reverse = ds)
    (hm : ∀ d ∈ ds, d ∈ ({2, 3, 5, 7} : Finset ℕ)) (hs : ds.sum = p) :
    q.Prime ∧ (Nat.digits 10 q).Palindrome ∧
      (∀ d ∈ Nat.digits 10 q, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 q).sum = p := by
  rw [hd]
  exact ⟨hq, List.Palindrome.of_reverse_eq hr, hm, hs⟩

theorem OMA.solution : OMA.R_oeis_a083183_R1.H2 := by
  intro p hp hle
  have hmin := hp.two_le
  interval_cases p <;> norm_num at hp
  · exact ⟨2, by simp, certify 2 2 [2]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨3, by simp, certify 3 3 [3]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨5, by simp, certify 5 5 [5]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨7, by simp, certify 7 7 [7]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨353, by simp, certify 353 11 [3, 5, 3]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨373, by simp, certify 373 13 [3, 7, 3]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨33533, by simp, certify 33533 17 [3, 3, 5, 3, 3]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨757, by simp, certify 757 19 [7, 5, 7]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨35753, by simp, certify 35753 23 [3, 5, 7, 5, 3]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨75557, by simp, certify 75557 29 [7, 5, 5, 5, 7]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨77377, by simp, certify 77377 31 [7, 7, 3, 7, 7]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨3773773, by simp, certify 3773773 37 [3, 7, 7, 3, 7, 7, 3]
      (by norm_num) rfl rfl (by simp) rfl⟩
  · exact ⟨377232773, by simp, certify 377232773 41 [3, 7, 7, 2, 3, 2, 7, 7, 3]
      prime377232773 rfl rfl (by simp) rfl⟩

