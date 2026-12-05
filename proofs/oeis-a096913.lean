import OMAStatements.S_oeis_a096913

open OMA.S_oeis_a096913

private def ok (d e u : ℕ) : Bool :=
  let n := d ^ e
  let t := n / u - u
  let m := t / 2
  decide (0 < u ∧ u * u < n ∧ n % u = 0 ∧ t % 2 = 0 →
    m = 62 ∨ (ds (m * m)).foldr max 0 ≠ d ∨ (ds (m * m)).foldr min 9 ≠ e)

private theorem checked (d e u : ℕ) (hd : 0 < d) (h9 : d < 10)
    (he : e ≤ d) (hu : u ∣ d ^ e) : ok d e u := by
  have table : ∀ d : Fin 10, 0 < d.val →
      ∃ p : Fin 8, ∃ a : Fin 4, ∃ b : Fin 2,
      p.val.Prime ∧ d.val = p.val ^ a.val * 3 ^ b.val ∧
      ∀ e : Fin (d.val + 1), ∀ i : Fin (a.val * e.val + 1),
      ∀ j : Fin (b.val * e.val + 1), ok d e (p.val ^ i.val * 3 ^ j.val) := by
    decide +kernel
  obtain ⟨p, a, b, hp, hf, h⟩ := table ⟨d, h9⟩ hd
  change d = _ at hf
  rw [hf, mul_pow, ← pow_mul, ← pow_mul] at hu
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hu
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hy
  exact h ⟨e, Nat.lt_succ_of_le he⟩ ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩

private theorem maxDigit (l : List ℕ) (h : ∀ x ∈ l, x < 10) : l.foldr max 0 < 10 := by
  induction l with
  | nil => decide
  | cons x xs ih => simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a096913.main := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨m, rfl⟩, s, hs⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    let l := ds (m * m)
    let d := l.foldr max 0
    let e := l.foldr min 9
    change d ^ e + m * m = s * s at hs
    have hl : l ≠ [] := by simp [l, ds, hm.ne']
    have hd : d < 10 := by
      apply maxDigit
      simp only [l, ds, mul_ne_zero hm.ne' hm.ne', if_false]
      exact fun _ hx => Nat.digits_lt_base (by decide : 1 < 10) hx
    have he : e ≤ d := by
      unfold e d
      cases h : l with
      | nil => exact (hl h).elim
      | cons x xs => exact (min_le_left ..).trans (le_max_left ..)
    have hn : 0 < d ^ e := by
      rcases Nat.eq_zero_or_pos d with hz | h
      · simp [hz, show e = 0 by omega]
      · exact Nat.pow_pos h
    have hms : m < s := by nlinarith
    obtain ⟨u, rfl⟩ : ∃ u, s = m + u := ⟨s - m, by omega⟩
    have hu : 0 < u := by omega
    have hf : d ^ e = u * (u + 2 * m) := by nlinarith
    have hlt : u * u < d ^ e := by rw [hf]; nlinarith
    have hd0 : 0 < d := by
      by_contra! hz
      simp [show d = 0 by omega, show e = 0 by omega] at hf
      nlinarith
    have h := checked d e u hd0 hd he ⟨_, hf⟩
    have hq : d ^ e / u = u + 2 * m := by simp [hf, hu.ne']
    have : m = 62 := by simpa [ok, hq, hu, hlt, Nat.mod_eq_zero_of_dvd ⟨_, hf⟩, d, e, l] using h
    subst m
    exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · exact ⟨⟨62, rfl⟩, ⟨66, by decide +kernel⟩⟩
