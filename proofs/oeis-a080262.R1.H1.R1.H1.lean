import OMAReductions.R_oeis_a080262_R1_H1_R1
import Mathlib

/-! Catalan's equation with a power of two: parity of geometric sums and a mod-`4` argument. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.A080262.geom_mod2 (x : ℤ) (hx : x % 2 = 1) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, x ^ i) % 2 = (n : ℤ) % 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp : x ^ n % 2 = 1 := Int.odd_iff.1 ((Int.odd_iff.2 hx).pow)
    generalize ∑ i ∈ Finset.range n, x ^ i = S at ih ⊢
    generalize x ^ n = T at hp ⊢
    push_cast
    omega

theorem OMA.A080262.odd_dvd (Q : ℤ) (k : ℕ) (hQ : Q % 2 = 1) (h : Q ∣ 2 ^ k) :
    Q = 1 ∨ Q = -1 := by
  have h1 : Q.natAbs ∣ 2 ^ k := by
    have := Int.natAbs_dvd_natAbs.2 h
    simpa [Int.natAbs_pow] using this
  have hc : Nat.Coprime 2 Q.natAbs := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_
    intro h2
    have : (2 : ℤ) ∣ Q := Int.ofNat_dvd_left.2 h2
    omega
  have h3 : Q.natAbs = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left k hc).symm h1
  have h4 : (Q.natAbs : ℤ) = 1 := by exact_mod_cast h3
  rcases Int.natAbs_eq Q with h5 | h5
  · left; linarith
  · right; linarith

theorem OMA.A080262.two_pow_mod4 (t : ℕ) (ht : 2 ^ t % 4 = 2) : t = 1 := by
  rcases t with _ | _ | t
  · simp at ht
  · rfl
  · rw [pow_succ, pow_succ] at ht
    generalize 2 ^ t = M at ht
    omega

theorem OMA.A080262.sq_mod4 (s : ℕ) (hs : s % 2 = 1) : s * s % 4 = 1 := by
  have h := Nat.mul_mod s s 4
  have h4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 <;> rw [h4] at h <;> norm_num at h <;> exact h

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1.H1 := by
  rintro x ⟨a, b, ha, hb, hab⟩ ⟨c, d, hc, hd, hcd⟩ h2
  rcases h2 with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `x = 2^k`, `c^d = 2^k + 1`
    have hcd' : c ^ d = 2 ^ k + 1 := by rw [hcd, hk]
    have hc2 : 2 ≤ c := by
      by_contra hc2
      have : c = 1 := by omega
      subst this
      simp at hcd'
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      have : c ^ 2 ≤ c ^ d := Nat.pow_le_pow_right (by omega) hd
      norm_num at hcd'
      nlinarith
    have hcodd : c % 2 = 1 := by
      by_contra hc'
      have h2c : 2 ∣ c ^ d := dvd_pow (by omega) (by omega)
      rw [hcd'] at h2c
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have := (Nat.dvd_add_right h2k).1 h2c
      omega
    rcases Nat.even_or_odd d with ⟨d', hd'⟩ | hdo
    · subst hd'
      have he : c ^ d' * c ^ d' = 2 ^ k + 1 := by rw [← pow_add, hcd']
      generalize c ^ d' = e at he
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · subst h; simp at he
        · exact h
      have hdv : (e - 1) * (e + 1) = 2 ^ k := by
        zify [he1] at he ⊢
        linear_combination he
      obtain ⟨i, -, hie⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hdv)
      obtain ⟨j, -, hje⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hdv)
      have heodd : e % 2 = 1 := by
        by_contra h
        have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have : 2 ∣ e * e := Dvd.dvd.mul_right (by omega) e
        rw [he] at this
        have := (Nat.dvd_add_right h2k).1 this
        omega
      have he3 : 3 ≤ e := by
        by_contra h
        have : e = 1 := by omega
        subst this
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have h4 : e % 4 = 1 ∨ e % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · have : 2 ^ j % 4 = 2 := by rw [← hje]; omega
        have := OMA.A080262.two_pow_mod4 j this
        subst this
        omega
      · have : 2 ^ i % 4 = 2 := by rw [← hie]; omega
        have := OMA.A080262.two_pow_mod4 i this
        subst this
        have : e = 3 := by omega
        subst this
        rw [hk]
        omega
    · have hg := geom_sum_mul (c : ℤ) d
      have hz : (c : ℤ) ^ d - 1 = 2 ^ k := by
        have := congrArg (Nat.cast : ℕ → ℤ) hcd'
        push_cast at this
        linarith
      have hQ : (∑ i ∈ Finset.range d, (c : ℤ) ^ i) % 2 = 1 := by
        rw [OMA.A080262.geom_mod2 (c : ℤ) (by omega) d]
        have := Nat.odd_iff.1 hdo
        omega
      have hdvd : (∑ i ∈ Finset.range d, (c : ℤ) ^ i) ∣ 2 ^ k :=
        ⟨(c : ℤ) - 1, by rw [← hz, ← hg]⟩
      have hc2' : (2 : ℤ) ≤ c := by exact_mod_cast hc2
      rcases OMA.A080262.odd_dvd _ k hQ hdvd with h | h
      · rw [h, one_mul] at hg
        have hcc : (c : ℤ) ^ d = c := by linarith
        have hcc' : c ^ d = c := by exact_mod_cast hcc
        have : c ^ 2 ≤ c ^ d := Nat.pow_le_pow_right (by omega) hd
        nlinarith
      · rw [h] at hg
        have : (0 : ℤ) < 2 ^ k := by positivity
        linarith
  · -- `x + 1 = 2^k`, `x = a^b`
    have hab' : a ^ b + 1 = 2 ^ k := by rw [hab, hk]
    have hk2 : 2 ≤ k := by
      by_contra hk2
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h | h
      · subst h
        have : 0 < a ^ b := pow_pos (by omega) b
        omega
      · subst h
        have hx1 : x = 1 := by omega
        rw [hx1] at hcd
        have hc2 : 2 ≤ c := by
          by_contra hc2
          have : c = 1 := by omega
          subst this
          simp at hcd
        have : c ^ 2 ≤ c ^ d := Nat.pow_le_pow_right (by omega) hd
        nlinarith
    have h4k : 2 ^ k % 4 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [pow_add]
      generalize 2 ^ j = M
      omega
    have haodd : a % 2 = 1 := by
      by_contra h
      have h2a : 2 ∣ a ^ b := dvd_pow (by omega) (by omega)
      omega
    rcases Nat.even_or_odd b with ⟨b', hb'⟩ | hbo
    · subst hb'
      have hs : a ^ b' * a ^ b' + 1 = 2 ^ k := by rw [← pow_add, hab']
      have hso : (a ^ b') % 2 = 1 := Nat.odd_iff.1 ((Nat.odd_iff.2 haodd).pow)
      have := OMA.A080262.sq_mod4 _ hso
      omega
    · have hg := geom_sum_mul (-(a : ℤ)) b
      rw [Odd.neg_pow hbo] at hg
      have hz : (a : ℤ) ^ b + 1 = 2 ^ k := by exact_mod_cast hab'
      have hQ : (∑ i ∈ Finset.range b, (-(a : ℤ)) ^ i) % 2 = 1 := by
        rw [OMA.A080262.geom_mod2 (-(a : ℤ)) (by omega) b]
        have := Nat.odd_iff.1 hbo
        omega
      have hdvd : (∑ i ∈ Finset.range b, (-(a : ℤ)) ^ i) ∣ 2 ^ k :=
        ⟨(a : ℤ) + 1, by rw [← hz]; linear_combination hg⟩
      rcases OMA.A080262.odd_dvd _ k hQ hdvd with h | h
      · rw [h] at hg
        have haa : (a : ℤ) ^ b = a := by linarith
        have haa' : a ^ b = a := by exact_mod_cast haa
        have ha3 : 3 ≤ a := by
          by_contra h3
          have : a = 1 := by omega
          subst this
          simp at hab'
          have : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        have : a ^ 2 ≤ a ^ b := Nat.pow_le_pow_right (by omega) hb
        nlinarith
      · rw [h] at hg
        have : (0 : ℤ) < 2 ^ k := by positivity
        have : (0 : ℤ) ≤ a := by positivity
        linarith
