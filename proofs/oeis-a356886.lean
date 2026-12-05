import OMAStatements.S_oeis_a356886

namespace OMA.A356886Proof

open OMA.S_oeis_a356886

private def gap (n : ℕ) := 2 ^ Nat.clog 2 n - n

private theorem first : a 1 = 1 := by simp [a, terms]

private theorem step (j : ℕ) : a (j + 2) = next (j + 2) (terms j) := by
  simp [a, terms, show j + 2 - 1 = j + 1 by omega]

private theorem length_terms (j : ℕ) : (terms j).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

private theorem mem_terms (j x : ℕ) :
    x ∈ terms j ↔ ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ a i = x := by
  induction j with
  | zero =>
    simp only [terms, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, by omega, by omega, first⟩
    · rintro ⟨i, hi, hj, he⟩
      have : i = 1 := by omega
      subst i
      exact he.symm.trans first
  | succ j ih =>
    rw [terms, List.mem_cons, ih, ← step]
    constructor
    · rintro (rfl | ⟨i, hi, hj, rfl⟩)
      · exact ⟨j + 2, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hj, rfl⟩
      by_cases h : i = j + 2
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨i, hi, by omega, rfl⟩

private theorem get_terms (j r : ℕ) (hr : r ≤ j) :
    (terms j).reverse.getD r 0 = a (r + 1) := by
  induction j with
  | zero =>
    have : r = 0 := by omega
    subst r
    simp [terms, first]
  | succ j ih =>
    rw [terms, List.reverse_cons]
    by_cases h : r ≤ j
    · rw [List.getD_append _ _ _ _ (by simpa [length_terms] using Nat.lt_succ_of_le h)]
      exact ih h
    · have : r = j + 1 := by omega
      subst r
      rw [List.getD_append_right _ _ _ _ (by simp [length_terms])]
      simp [length_terms, step]

private theorem gap_lt {n : ℕ} (hn : 1 < n) : gap n < n := by
  have h : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have he : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
  have he' : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
    conv_lhs => rw [← he, pow_succ]
  unfold gap
  omega

private theorem at_gap_zero (j : ℕ) (h : gap (j + 2) = 0) :
    a (j + 2) = j + 2 := by
  rw [step, next, if_pos (show 2 ^ Nat.clog 2 (j + 2) - (j + 2) = 0 from h)]

private theorem at_gap_pos (j : ℕ) (h : gap (j + 2) ≠ 0) :
    a (j + 2) =
      sInf {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
        v = p * a (gap (j + 2))} := by
  have hg := gap_lt (n := j + 2) (by omega)
  have he : gap (j + 2) - 1 + 1 = gap (j + 2) := by omega
  rw [step, next, if_neg (show 2 ^ Nat.clog 2 (j + 2) - (j + 2) ≠ 0 from h)]
  change sInf {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    v = p * (terms j).reverse.getD (gap (j + 2) - 1) 0} = _
  rw [get_terms _ _ (by omega), he]

private theorem candidate_exists (j x : ℕ) (hx : 0 < x) :
    Set.Nonempty {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ v = p * x} := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes ((terms j).sum + 3)
  refine ⟨p * x, ?_, p, hp', by omega, rfl⟩
  intro hm
  have hs := List.le_sum_of_mem hm
  have hl : p ≤ p * x := by simpa using Nat.mul_le_mul_left p (show 1 ≤ x by omega)
  omega

private theorem positive (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | ⟨j, rfl⟩ : n = 1 ∨ ∃ j, n = j + 2 := by
      by_cases h : n = 1
      · exact Or.inl h
      · exact Or.inr ⟨n - 2, by omega⟩
    · simp [first]
    by_cases h : gap (j + 2) = 0
    · rw [at_gap_zero j h]
      omega
    · have hp := ih _ (gap_lt (by omega)) (by omega : 1 ≤ gap (j + 2))
      rw [at_gap_pos j h]
      obtain ⟨_, p, pp, _, he⟩ := Nat.sInf_mem (candidate_exists j _ hp)
      rw [he]
      exact Nat.mul_pos pp.pos hp

private theorem chosen (j : ℕ) (h : gap (j + 2) ≠ 0) :
    a (j + 2) ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      a (j + 2) = p * a (gap (j + 2)) := by
  rw [at_gap_pos j h]
  exact Nat.sInf_mem (candidate_exists j _ (positive _ (by omega)))

private theorem chosen_le (j : ℕ) (h : gap (j + 2) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : p * a (gap (j + 2)) ∉ terms j) :
    a (j + 2) ≤ p * a (gap (j + 2)) := by
  rw [at_gap_pos j h]
  exact Nat.sInf_le ⟨hm, p, hp, hp2, rfl⟩

private theorem no_odd_prime_dvd_pow {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ 2 ^ m := by
  intro hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))

private theorem fresh (j : ℕ) : a (j + 2) ∉ terms j := by
  by_cases h : gap (j + 2) = 0
  · intro hm
    obtain ⟨i, hi, hj, he⟩ := (mem_terms j _).mp hm
    rw [at_gap_zero j h] at he
    have hpw : 2 ^ Nat.clog 2 (j + 2) = j + 2 := by
      have := Nat.le_pow_clog (by decide : 1 < 2) (j + 2)
      unfold gap at h
      omega
    obtain rfl | ⟨k, rfl⟩ : i = 1 ∨ ∃ k, i = k + 2 := by
      by_cases h1 : i = 1
      · exact Or.inl h1
      · exact Or.inr ⟨i - 2, by omega⟩
    · rw [first] at he
      omega
    · by_cases hk : gap (k + 2) = 0
      · rw [at_gap_zero k hk] at he
        omega
      · obtain ⟨_, p, pp, p2, he'⟩ := chosen k hk
        exact no_odd_prime_dvd_pow pp p2 ⟨_, by rw [hpw, ← he, he']⟩
  · exact (chosen j h).1

private theorem distinct_of_lt {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) : a i ≠ a n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  intro h
  exact fresh j ((mem_terms j _).mpr ⟨i, hi, by omega, h⟩)

private theorem at_pow (m : ℕ) : a (2 ^ m) = 2 ^ m := by
  cases m with
  | zero => simpa using first
  | succ m =>
    have h : 2 ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := m)
      omega
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ (m + 1) = j + 2 := ⟨2 ^ (m + 1) - 2, by omega⟩
    rw [hj]
    apply at_gap_zero
    rw [← hj]
    simp [gap, Nat.clog_pow _ _ (by decide : 1 < 2)]

/-- Each positive gap occurs at arbitrarily large indices. -/
private theorem recurring_gap (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    ∃ j, N ≤ j ∧ gap (j + 2) = k := by
  let m := max (N + 1) k
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hk' : k ≤ m := le_max_right _ _
  have hN : N + 1 ≤ m := le_max_left _ _
  let n := 2 ^ (m + 1) - k
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have hn : 2 ^ m < n := by
    dsimp [n]
    omega
  have hn' : n ≤ 2 ^ (m + 1) := Nat.sub_le _ _
  have hc : Nat.clog 2 n = m + 1 := by
    have hl := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn
    have hu := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn'
    omega
  have hj : n - 2 + 2 = n := by omega
  refine ⟨n - 2, by omega, ?_⟩
  rw [hj, gap, hc]
  dsimp [n]
  omega

private def occurs (x : ℕ) : Prop := ∃ i, 1 ≤ i ∧ a i = x

private theorem mem_terms_mono {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  obtain ⟨k, hk, hki, he⟩ := (mem_terms i x).mp hx
  exact (mem_terms j x).mpr ⟨k, hk, by omega, he⟩

/-- All values up to a fixed bound that ever occur are present in some finite prefix. -/
private theorem bounded_occurrences (B : ℕ) :
    ∃ j, ∀ x ≤ B, occurs x → x ∈ terms j := by
  induction B with
  | zero =>
    refine ⟨0, ?_⟩
    rintro x hx ⟨i, hi, he⟩
    have := positive i hi
    omega
  | succ B ih =>
    obtain ⟨j, hj⟩ := ih
    by_cases h : occurs (B + 1)
    · obtain ⟨i, hi, he⟩ := h
      refine ⟨max j i, fun x hx ho => ?_⟩
      by_cases h' : x ≤ B
      · exact mem_terms_mono (le_max_left _ _) (hj x h' ho)
      · have : x = B + 1 := by omega
        exact (mem_terms _ _).mpr ⟨i, hi, by omega, he.trans this.symm⟩
    · exact ⟨j, fun x hx ho => hj x (by
        by_contra! h'
        have : x = B + 1 := by omega
        exact h (this ▸ ho)) ho⟩

private theorem occurs_mul {x p : ℕ} (hx : occurs x) (hp : p.Prime) (hp2 : p ≠ 2) :
    occurs (p * x) := by
  obtain ⟨k, hk, he⟩ := hx
  by_contra h
  obtain ⟨N, hN⟩ := bounded_occurrences (p * x)
  obtain ⟨j, hj, hg⟩ := recurring_gap k hk N
  have hpos : gap (j + 2) ≠ 0 := by omega
  have he' : a (gap (j + 2)) = x := hg ▸ he
  have hm : p * x ∉ terms j := by
    intro hm
    obtain ⟨i, hi, _, hi'⟩ := (mem_terms j _).mp hm
    exact h ⟨i, hi, hi'⟩
  have hl := chosen_le j hpos hp hp2 (by simpa only [he'] using hm)
  rw [he'] at hl
  exact fresh j (mem_terms_mono hj (hN _ hl ⟨j + 2, by omega, rfl⟩))

private theorem pow_or_odd_prime (n : ℕ) (hn : 0 < n) :
    (∃ m, n = 2 ^ m) ∨ ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact Or.inl ⟨0, h1⟩
    by_cases h2 : 2 ∣ n
    · obtain ⟨x, hx⟩ := h2
      rcases ih x (by omega) (by omega) with ⟨m, hm⟩ | ⟨p, hp, hp2, hd⟩
      · exact Or.inl ⟨m + 1, by rw [hx, hm, pow_succ, Nat.mul_comm]⟩
      · exact Or.inr ⟨p, hp, hp2, hx ▸ dvd_mul_of_dvd_right hd 2⟩
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      exact Or.inr ⟨p, hp, fun he => h2 (he ▸ hd), hd⟩

private theorem occurs_all (n : ℕ) (hn : 0 < n) : occurs n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases pow_or_odd_prime n hn with ⟨m, rfl⟩ | ⟨p, hp, hp2, x, he⟩
    · exact ⟨2 ^ m, Nat.one_le_two_pow, at_pow m⟩
    · have hx : 0 < x := by
        by_contra! hz
        have : x = 0 := by omega
        simp [this] at he
        omega
      have hlt : x < n := by
        rw [he]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hx
      rw [he]
      exact occurs_mul (ih x hlt hx) hp hp2

private theorem primes_in_order {i n : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (hpi : (a i).Prime) (hpn : (a n).Prime) : a i < a n := by
  have hi2 : 2 ≤ i := by
    by_contra! h
    have : i = 1 := by omega
    subst i
    exact hpi.ne_one first
  have ha2 : a 2 = 2 := by simpa using at_pow 1
  have hn2 : a n ≠ 2 := by
    intro he
    exact distinct_of_lt (i := 2) (by omega) (by omega) (ha2.trans he.symm)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  by_cases h : gap (j + 2) = 0
  · have hpw : 2 ^ Nat.clog 2 (j + 2) = j + 2 := by
      have := Nat.le_pow_clog (by decide : 1 < 2) (j + 2)
      unfold gap at h
      omega
    have hd : a (j + 2) ∣ 2 ^ Nat.clog 2 (j + 2) := by
      rw [hpw, at_gap_zero j h]
    have he := (Nat.prime_dvd_prime_iff_eq hpi Nat.prime_two).mp (hpi.dvd_of_dvd_pow hd)
    have := hpn.two_le
    omega
  · obtain ⟨_, p, hp, _, he⟩ := chosen j h
    rw [he] at hpi
    have hparent : a (gap (j + 2)) = 1 := by
      rcases Nat.prime_mul_iff.mp hpi with h' | h'
      · exact h'.2
      · exact (hp.ne_one h'.2).elim
    have hm : a n ∉ terms j := by
      intro hm
      obtain ⟨k, hk, hkj, he'⟩ := (mem_terms j _).mp hm
      exact distinct_of_lt hk (by omega) he'
    have hle := chosen_le j h hpn hn2 (by simpa [hparent] using hm)
    rw [hparent, mul_one] at hle
    exact lt_of_le_of_ne hle (distinct_of_lt hi hin)

end OMA.A356886Proof

open OMA.A356886Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a356886.main := by
  refine ⟨⟨?_, ?_, ?_⟩, fun i j hi hij hpi hpj => primes_in_order hi hij hpi hpj⟩
  · intro n hn
    exact positive n hn
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct_of_lt hi h he).elim
    · exact h
    · exact (distinct_of_lt hj h he.symm).elim
  · intro n hn
    exact occurs_all n hn
