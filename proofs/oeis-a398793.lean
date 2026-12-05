import OMAStatements.S_oeis_a398793

open OMA.S_oeis_a398793

private theorem trace_translate (c : ℤ) (n : ℕ) (x m : ℤ) :
    trace c n (x + 2^n*m) =
      ((trace c n x).1 + 3^(trace c n x).2*m, (trace c n x).2) := by
  induction n generalizing x m with
  | zero => simp [trace]
  | succ n ih =>
    have hp : (x + (2:ℤ)^(n+1)*m) % 2 = x % 2 := by
      rw [pow_succ, mul_right_comm]
      omega
    change ((trace c n (step c (x + 2^(n+1)*m))).1,
      (trace c n (step c (x + 2^(n+1)*m))).2 + odd (x + 2^(n+1)*m)) = _
    have ho : odd (x + 2^(n+1)*m) = odd x := by simp [odd, hp]
    rw [ho]
    by_cases hx : x%2 = 0
    · have hs : step c (x + 2^(n+1)*m) = step c x + 2^n*m := by
        simp only [step, hp, hx, if_true, pow_succ]
        rw [mul_right_comm]
        omega
      simp [hs, ih, trace, odd, hx]
    · have hs : step c (x + 2^(n+1)*m) = step c x + 2^n*(3*m) := by
        simp only [step, hp, hx, if_false, pow_succ]
        have he : (3 : ℤ) * (x + 2^n*2*m) + c =
            3*x+c+2*(2^n*(3*m)) := by ring
        rw [he]
        omega
      simp only [hs, ih, trace, odd, hx, if_false, Prod.mk.injEq, and_true]
      rw [pow_succ]
      ring

private theorem merged_translate (c : ℤ) (n : ℕ) (x m : ℤ) :
    merged c n (x + 2^n*m) ↔ merged c n x := by
  unfold merged
  rw [show x + 2^n*m + 1 = (x+1) + 2^n*m by ring, trace_translate, trace_translate]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h, h'⟩
    rw [h'] at h
    exact Prod.ext (add_right_cancel h) h'
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem trace_neg (c : ℤ) (hc : c%2 = 1) (n : ℕ) (x : ℤ) :
    trace (-c) n (-x) = (-(trace c n x).1, (trace c n x).2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have ho : odd (-x) = odd x := by
      unfold odd
      by_cases h : x%2 = 0
      · simp [h, show (-x)%2 = 0 by omega]
      · simp [h, show (-x)%2 ≠ 0 by omega]
    have hs : step (-c) (-x) = -step c x := by
      unfold step
      by_cases h : x%2 = 0
      · simp only [h, show (-x)%2 = 0 by omega, if_true]
        omega
      · simp only [h, show (-x)%2 ≠ 0 by omega, if_false]
        omega
    simp [trace, ho, hs, ih]

private theorem mirror (n : ℕ) (r t : ℤ) :
    merged (-1) n r ↔ merged 1 n (2^n*t - 1 - r) := by
  have hn : ∀ x : ℤ, trace (-1) n x = (-(trace 1 n (-x)).1, (trace 1 n (-x)).2) := by
    intro x
    simpa using trace_neg 1 (by decide) n (-x)
  have ht := merged_translate 1 n (-1-r) t
  rw [show -1 - r + 2^n*t = 2^n*t-1-r by ring] at ht
  rw [ht]
  simp only [merged, hn, Prod.mk.injEq, neg_inj]
  rw [show -(r+1) = -1-r by ring, show -1-r+1 = -r by ring]
  exact ⟨fun h => Prod.ext h.1.symm h.2.symm, fun h =>
    ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩

private theorem reduce_residue (c : ℤ) (n r : ℕ) :
    merged c n ((r % 2^n : ℕ) : ℤ) ↔ merged c n (r : ℤ) := by
  have h := merged_translate c n ((r % 2^n : ℕ) : ℤ) (r / 2^n : ℕ)
  have he := congrArg (fun z : ℕ => (z : ℤ)) (Nat.mod_add_div r (2^n))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [he] at h
  exact h.symm

private theorem rev_value (n : ℕ) (r : Fin (2^(n+1))) :
    (r.rev.val : ℤ) = 2^(n+1) - 1 - r.val := by
  rw [Fin.val_rev, Int.ofNat_sub (Nat.succ_le_of_lt r.isLt)]
  simp only [Nat.cast_succ, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a398793.main := by
  classical
  intro n _
  unfold newClasses
  symm
  apply Finset.card_bij (fun r _ => r.rev)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hv := rev_value n r
    rw [reduce_residue] at hr ⊢
    rw [hv]
    exact ⟨(by simpa using (mirror (n+1) r.val 1).1 hr.1),
      fun h => hr.2 ((mirror n r.val 2).2 (by simpa [pow_succ] using h))⟩
  · intro a _ b _ h
    simpa using congrArg Fin.rev h
  · intro b hb
    refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hv := rev_value n b.rev
    rw [Fin.rev_rev] at hv
    rw [reduce_residue] at hb ⊢
    rw [hv] at hb
    exact ⟨(mirror (n+1) b.rev.val 1).2 (by simpa using hb.1),
      fun h => hb.2 (by simpa [pow_succ] using (mirror n b.rev.val 2).1 h)⟩
