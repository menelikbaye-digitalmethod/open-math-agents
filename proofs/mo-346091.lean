import OMAStatements.S_mo_346091

-- Credit: @JamesSlash (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

lemma oo (N : ℕ) (hN : Odd N) (h3 : 2 ≤ N) (a b : ℤ) (ha : Odd a) (hb : Odd b) (w : ℕ)
    (h : a ^ N + b ^ N = 2 ^ (w + 2)) : False := by
  wlog l : b ≤ a generalizing a b
  · exact this b a hb ha (by rwa [add_comm]) (by omega)
  have ⟨x, _⟩ := ha
  have ⟨y, _⟩ := hb
  have ⟨z, _⟩ := hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 + 1 := ⟨N - 3, by omega⟩
  have M := hN.strictMono_pow (R := ℤ)
  have e := emultiplicity_pow_sub_pow_of_prime Int.prime_two (x := a) (y := -b) (n := n + 2 + 1)
    (by omega) (by omega) (by omega)
  rw [hN.neg_pow, sub_neg_eq_add, h] at e
  have p : (0 : ℤ) < 2 ^ w := by positivity
  have q := pow_add (2 : ℤ) w 2
  have c : -a < b := M.lt_iff_lt.1 (by simp only [hN.neg_pow]; linarith)
  have d := Int.le_of_dvd (by linarith)
    (pow_dvd_of_le_emultiplicity ((le_emultiplicity_of_pow_dvd dvd_rfl).trans_eq e))
  have g : (-(a - 1)) ^ (n + 2 + 1) ≤ b ^ (n + 2 + 1) := M.monotone (by linarith)
  rw [hN.neg_pow] at g
  have s : (a - 1) ^ (n + 2) < a ^ (n + 2) := pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have r : a ^ 2 ≤ a ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a - 1)
    (by linarith : (0 : ℤ) ≤ a ^ (n + 2) - 1 - (a - 1) ^ (n + 2)), pow_succ a (n + 2),
    pow_succ (a - 1) (n + 2)]

lemma kk (N : ℕ) (hN : 2 ≤ N) (v : ℕ) :
    ∀ a b : ℤ, a ^ N + b ^ N = 2 ^ v → ∃ k, v = N * k ∨ v = N * k + 1 := by
  induction v using Nat.strong_induction_on with | _ v ih
  intro a b h
  by_cases hv : v < 2
  · exact ⟨0, by omega⟩
  have E := congrArg Even h
  simp [Int.even_add, Int.even_pow, show N ≠ 0 by omega, show v ≠ 0 by omega] at E
  by_cases ha : Even a
  · obtain ⟨d, rfl⟩ := E.1 ha
    obtain ⟨c, rfl⟩ := ha
    have hd : (2 : ℤ) ^ N ∣ 2 ^ v := ⟨c ^ N + d ^ N, by rw [← h]; ring⟩
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le
      ((pow_le_pow_iff_right₀ one_lt_two).1 (Int.le_of_dvd (by positivity) hd))
    obtain ⟨k, hk⟩ := ih w (by omega) c d
      (mul_left_cancel₀ (pow_ne_zero N two_ne_zero) (by linear_combination h))
    exact ⟨k + 1, by grind⟩
  · have hb := E.not.1 ha
    rw [Int.not_even_iff_odd] at ha hb
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hv)
    rcases N.even_or_odd with ⟨k, rfl⟩ | hNo
    · have := Int.sq_mod_four_eq_one_of_odd (ha.pow (n := k))
      have := Int.sq_mod_four_eq_one_of_odd (hb.pow (n := k))
      rw [← two_mul, pow_mul', pow_mul', pow_add] at h
      omega
    · exact (oo N hNo hN a b ha hb w h).elim

theorem OMA.solution : type_of% @OMA.S_mo_346091.main := by
  intro m n hm hn hc
  obtain ⟨v, h0, h1⟩ := Nat.chineseRemainder hc.symm 0 1
  obtain ⟨j, rfl⟩ := Nat.modEq_zero_iff_dvd.1 h0
  have e := Nat.div_add_mod (n * j) m
  rw [Nat.mod_eq_of_modEq h1 hm] at e
  generalize n * j / m = q at e
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (2 : ℤ) ^ (m * (q + n * t) + 1))
    (fun s t h => ?_) fun t => ⟨⟨⟨2 ^ (j + m * t), 0, ?_⟩, 2 ^ (q + n * t), 2 ^ (q + n * t), ?_⟩,
      fun ⟨a, b, h⟩ => ?_⟩
  · simpa [show m ≠ 0 by omega, show n ≠ 0 by omega] using h
  · rw [zero_pow (by omega), add_zero, ← pow_mul]
    congr 1
    linarith
  · ring
  · obtain ⟨k, hk | hk⟩ := kk (m * n) (by nlinarith) _ a b h
    · rcases le_or_gt (n * k) (q + n * t) with g | g <;> nlinarith
    · rcases le_or_gt (j + m * t) (m * k) with g | g <;> nlinarith
