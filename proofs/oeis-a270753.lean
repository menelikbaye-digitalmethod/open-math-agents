import OMAStatements.S_oeis_a270753

open OMA.S_oeis_a270753

private theorem totient_prime_multiple {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (p*x).totient ≤ (p-1)*x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    by_cases hd : p ∣ x
    · obtain ⟨y, hy⟩ := hd
      have hyx : y < x := by
        have h2 := hp.two_le
        have hy0 : 0 < y := by
          by_contra hn
          have : y = 0 := Nat.eq_zero_of_not_pos hn
          simp [this] at hy
          exact hx hy
        nlinarith
      rw [Nat.totient_mul_of_prime_of_dvd hp ⟨y,hy⟩]
      have h := Nat.mul_le_mul_left p (ih y hyx)
      rw [← hy] at h
      simpa [hy, Nat.mul_left_comm] using h
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul_left _ (Nat.totient_le x)

private theorem small_totient_before {l w : ℕ} (hl : 70 < l)
    (hm : l % 210 = 209) (hw : w < l) : w.totient < l-8 := by
  by_cases hsmall : w ≤ l-8
  · by_cases hw1 : 1 < w
    · exact (Nat.totient_lt w hw1).trans_le hsmall
    · have := Nat.totient_le w
      omega
  have ev (hd : 2 ∣ w) : w.totient < l-8 := by
    obtain ⟨k, hk⟩ := hd
    have h := totient_prime_multiple Nat.prime_two k
    rw [← hk] at h
    omega
  by_cases hEven : 2 ∣ w
  · exact ev hEven
  have cases : w = l-2 ∨ w = l-4 ∨ w = l-6 := by omega
  rcases cases with h | h | h
  · have hd : 3 ∣ w := by omega
    obtain ⟨k,hk⟩ := hd
    have ht := totient_prime_multiple Nat.prime_three k
    rw [← hk] at ht
    omega
  · have hd : 5 ∣ w := by omega
    obtain ⟨k,hk⟩ := hd
    have ht := totient_prime_multiple (by decide : Nat.Prime 5) k
    rw [← hk] at ht
    omega
  · have hd : 7 ∣ w := by omega
    obtain ⟨k,hk⟩ := hd
    have ht := totient_prime_multiple (by decide : Nat.Prime 7) k
    rw [← hk] at ht
    omega

private theorem witness90 : admissible 90 2 101 := by
  exact ⟨by decide, by decide, by decide, 13, by decide, by decide⟩

private theorem first90 : firstPrime 90 = 2 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨101,witness90⟩, ?_⟩
  rintro p ⟨q,hq⟩
  exact hq.1.two_le

private theorem a90 : a 90 = 101 := by
  unfold a
  rw [first90]
  apply IsLeast.csInf_eq
  refine ⟨witness90, ?_⟩
  intro q hq
  by_contra hn
  have hbound : q < 101 := Nat.lt_of_not_ge hn
  obtain ⟨_, hprime, hlt, r, hp, he⟩ := hq
  have checked : ∀ q : Fin 101, q.val.Prime → 2 < q.val →
      ¬ (2+q.val-90).Prime := by decide +kernel
  have hr : 2+q-90 = r := by omega
  exact checked ⟨q,hbound⟩ hprime hlt (hr ▸ hp)

private theorem inverse89 : inverseTotient 89 = 97 := by
  apply IsLeast.csInf_eq
  refine ⟨by decide +kernel, ?_⟩
  intro w hw
  by_contra hn
  have checked : ∀ w : Fin 97, w.val.totient < 89 := by decide +kernel
  exact (Nat.not_lt_of_ge hw) (checked ⟨w, Nat.lt_of_not_ge hn⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a270753.main := by
  refine ⟨?_, first90, witness90, a90, inverse89, ?_⟩
  · intro h
    have h90 := h 90 (by decide)
    change a 90 = inverseTotient 89 at h90
    rw [a90, inverse89] at h90
    contradiction
  · intro B
    obtain ⟨l, hlarge, hl, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (B+80)
        (by decide : 210 ≠ 0) (by decide : Nat.Coprime 209 210)
    let n := l-7
    have hinv : inverseTotient (n-1) = l := by
      apply IsLeast.csInf_eq
      constructor
      · change n-1 ≤ l.totient
        rw [Nat.totient_prime hl]
        dsimp [n]
        omega
      · intro w hw
        change n-1 ≤ w.totient at hw
        by_contra h
        have ht := small_totient_before (by omega : 70 < l) hmod (Nat.lt_of_not_ge h)
        dsimp [n] at hw
        omega
    refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, hinv ▸ hl, ?_, ?_⟩
    · rw [hinv]
      dsimp [n]
      omega
    · intro p hp
      rw [hinv] at hp
      obtain ⟨hpp, _, _, r, hpr, he⟩ := hp
      change l-7+r = p+l at he
      rcases hpp.eq_two_or_odd with h | h <;> rcases hpr.eq_two_or_odd with h' | h'
      · omega
      · have : r = 9 := by omega
        exact (by decide : ¬ Nat.Prime 9) (this ▸ hpr)
      · omega
      · omega