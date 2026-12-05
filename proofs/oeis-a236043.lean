import OMAStatements.S_oeis_a236043

open OMA.S_oeis_a236043

lemma lo (c N A : ℕ) (h : ∀ m < A, m*(m+1) + 2*c ≤ 2*N) :
    A ≤ {t | t + c ≤ N ∧ ∃ m, t = m*(m+1)/2}.ncard :=
  Set.le_ncard_of_inj_on_range (fun m => m*(m+1)/2) (fun m hm => ⟨by have := h m hm; omega, m, rfl⟩)
    (fun i _ j _ e => (strictMono_nat_of_lt_succ (f := fun m => m*(m+1)/2) fun m => by ring_nf; omega).injective e)
    ((Set.finite_Iic N).subset fun t h => (Nat.le_add_right t c).trans h.1)

lemma up (c N B : ℕ) (h : ∀ m, m*(m+1) + 2*c < 2*N+2 → m+1 < B) :
    {t | t + c ≤ N ∧ ∃ m, t = m*(m+1)/2}.ncard ≤ B - 1 :=
  (Set.ncard_le_ncard (t := (fun m => m*(m+1)/2) '' Set.Iio (B-1)) (by
    rintro _ ⟨h1, m, rfl⟩; exact ⟨m, Set.mem_Iio.2 (by have := h m (by omega); omega), rfl⟩)).trans
    (le_trans Set.ncard_image_le (Set.ncard_Iio_nat _).le)

lemma bw (d : ℕ) (hd : d < 9) : ∀ k x, (d+1) * 10^k ≤ x → x < (d+2) * 10^k → beginsWith x (d+1)
  | 0, x, h1, h2 => by simp at h1 h2; rw [beginsWith, Nat.digits_of_lt 10 x (by omega) (by omega)]; simp; omega
  | k+1, x, h1, h2 => by
    rw [pow_succ, ← mul_assoc] at h1 h2
    rw [beginsWith, Nat.digits_def' (by norm_num) (lt_of_lt_of_le (by positivity) h1), List.getLast?_cons,
      bw d hd k (x/10) (by omega) (by omega)]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a236043.main := by
  have e1 : 5 ≤ a 1 := lo 0 _ _ (by decide)
  have e2 : a 1 ≤ 6 - 1 := up 0 _ _ fun m h => by nlinarith
  have e3 : 4 ≤ b 1 := lo 1 _ _ (by decide)
  have e4 : b 1 ≤ 5 - 1 := up 1 _ _ fun m h => by nlinarith
  have H : ∀ n, 1 ≤ n → ∀ x, x = a n ∧ x ≠ 5 ∨ x = b n → beginsWith x 4 ∨ beginsWith x 1 := by
    rintro n hn x h
    have : b n ≤ a n := Set.ncard_le_ncard (fun t h => ⟨h.1.le, h.2⟩) ((Set.finite_Iic _).subset fun t h => h.1)
    rcases eq_or_ne n 1 with rfl | hn1
    · exact .inl (bw 3 (by norm_num) 0 x (by simp; omega) (by simp; omega))
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have := Nat.le_self_pow (by omega : k ≠ 0) 10
      have h3 : 10^k ≤ b (2*k) := lo 1 _ _ fun m hm => by rw [pow_mul']; nlinarith
      have h4 : a (2*k) ≤ 2*10^k - 1 := up 0 _ _ fun m hm => by rw [pow_mul'] at hm; nlinarith
      exact .inr (bw 0 (by norm_num) k x (by omega) (by omega))
    · have := Nat.le_self_pow (by omega : k ≠ 0) 10
      have h3 : 4*10^k ≤ b (2*k+1) := lo 1 _ _ fun m hm => by rw [pow_succ, pow_mul']; nlinarith
      have h4 : a (2*k+1) ≤ 5*10^k - 1 := up 0 _ _ fun m hm => by rw [pow_succ, pow_mul'] at hm; nlinarith
      exact .inl (bw 3 (by norm_num) k x (by omega) (by omega))
  exact ⟨fun n hn h => H n hn _ (.inl ⟨rfl, h⟩), ⟨by omega, by omega⟩, fun n hn => H n hn _ (.inr rfl)⟩
