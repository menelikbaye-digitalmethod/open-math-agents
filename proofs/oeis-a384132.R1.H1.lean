import OMAReductions.R_oeis_a384132_R1

/-- Search for a sum of distinct positive cubes by descending through the possible largest root.
When only one summand remains, an integer cube root settles the branch. -/
private def absent : ℕ → ℕ → ℕ → Bool
  | 0, _, r => r != 0
  | k + 1, m, r =>
    if k = 0 then
      let x := Nat.nthRoot 3 r
      x == 0 || decide (m < x) || x ^ 3 != r
    else scan k (absent k) r m
where
  scan (k : ℕ) (rec : ℕ → ℕ → Bool) (r : ℕ) : ℕ → Bool
    | 0 => true
    | m + 1 =>
      let c := (m + 1) ^ 3
      if (k + 1) * c < r then true
      else (if c ≤ r then rec m (r - c) else true) && scan k rec r m

private def cubeSum (xs : List ℕ) := (xs.map (· ^ 3)).sum

private theorem cubeSum_le {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ≤ m) :
    cubeSum xs ≤ xs.length * m ^ 3 := by
  induction xs with
  | nil => simp [cubeSum]
  | cons x xs ih =>
    have hx := Nat.pow_le_pow_left (h x (by simp)) 3
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [cubeSum, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.add_mul]
    omega

private theorem absent_sound (xs : List ℕ) (m : ℕ)
    (hp : ∀ x ∈ xs, 0 < x) (hm : ∀ x ∈ xs, x ≤ m)
    (hd : xs.Pairwise (· > ·)) :
    absent xs.length m (cubeSum xs) = false := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    by_cases hz : xs.length = 0
    · have hnil := List.length_eq_zero_iff.mp hz
      subst xs
      have hxp : x ≠ 0 := Nat.ne_of_gt (hp x (by simp))
      have hxm : ¬ m < x := not_lt_of_ge (hm x (by simp))
      simp [cubeSum, absent, hxp, hxm]
    induction m with
    | zero => have := hp x (by simp); have := hm x (by simp); omega
    | succ m scanIH =>
      have hx := hm x (by simp)
      have hstop := not_lt_of_ge (cubeSum_le hm)
      change ¬ (xs.length + 1) * (m + 1) ^ 3 < cubeSum (x :: xs) at hstop
      simp only [List.length_cons, absent, absent.scan, ↓reduceIte, hstop, hz]
      by_cases he : x = m + 1
      · subst x
        have hsum : cubeSum ((m + 1) :: xs) = (m + 1) ^ 3 + cubeSum xs := rfl
        rw [hsum, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hn := List.pairwise_cons.mp hd
        rw [ih m (fun y hy => hp _ (by simp [hy]))
          (fun y hy => Nat.le_of_lt_succ (hn.1 y hy)) hn.2, Bool.false_and]
      · have hb : ∀ y ∈ x :: xs, y ≤ m := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := (List.pairwise_cons.mp hd).1 y hy
            omega
        have hs := scanIH hb
        simp only [List.length_cons, absent, hz, ↓reduceIte] at hs
        rw [hs, Bool.and_false]

private theorem certificate : absent 4 120 (121 ^ 3) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a384132_R1.H1 := by
  rintro ⟨x, y, z, w, hx, hxy, hyz, hzw, he⟩
  have hw : w ≤ 120 := by
    by_contra! hn
    have hw3 := Nat.pow_le_pow_left (show 121 ≤ w by omega) 3
    have hx3 := pow_pos hx 3
    omega
  have hc : cubeSum [w,z,y,x] = 121 ^ 3 := by simpa [cubeSum, add_comm, add_left_comm, add_assoc] using he
  have hf := absent_sound [w,z,y,x] 120 (by simp; omega) (by simp; omega) (by simp; omega)
  change absent 4 120 (cubeSum [w,z,y,x]) = false at hf
  rw [hc, certificate] at hf
  contradiction
