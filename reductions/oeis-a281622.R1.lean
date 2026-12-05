import OMAStatements.S_oeis_a281622
import Mathlib

/-! Reduction oeis-a281622.R1 of the two conjectures in A281622 (sigma(k-1) a Mersenne prime).

Proved here: everything about even arguments. (a) Suryanarayana's theorem: an even `n` with
`sigma(sigma(n)) = 2n` is a power of two `2^a` and `sigma(n) = 2^(a+1) - 1` is a Mersenne prime.
(b) An even `n` with `sigma(n)` prime is a power of two, and then `sigma(sigma(n)) = 2n`.
(c) Two distinct even numbers never share a prime value of sigma. Together with the explicit
values `sigma(16) = sigma(25) = 31` this settles both conjectures whenever the arguments are even.

Left over, all about odd arguments: H1, there is no odd superperfect number; H2, the only odd `n`
with `sigma(n)` a Mersenne prime is 25; H3, a prime value of sigma taken at an odd number and at
another number is 31. -/

namespace OMA.R_oeis_a281622_R1

open ArithmeticFunction

/-- There is no odd superperfect number. -/
def H1 : Prop := ∀ n : ℕ, Odd n → sigma 1 (sigma 1 n) ≠ 2 * n

/-- The only odd `n` with `sigma(n)` a Mersenne prime is 25. -/
def H2 : Prop := ∀ n q : ℕ, Odd n → sigma 1 n = 2 ^ q - 1 → (sigma 1 n).Prime → n = 25

/-- A prime value of sigma taken at an odd number and at a second number is 31. -/
def H3 : Prop :=
  ∀ p u v : ℕ, p.Prime → Odd u → u ≠ v → sigma 1 u = p → sigma 1 v = p → p = 31

lemma sigma_ge (m d : ℕ) (hm : m ≠ 0) (hd : d ∣ m) (hne : d ≠ m) : m + d ≤ sigma 1 m := by
  rw [sigma_one_apply]
  have hsub : ({m, d} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors_self _ hm
    · exact Nat.mem_divisors.mpr ⟨hd, hm⟩
  have h := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [Finset.sum_pair (Ne.symm hne)] at h
  exact h

lemma geom2 (a : ℕ) : ∑ k ∈ Finset.range (a + 1), 2 ^ k + 1 = 2 ^ (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (a + 1)]
    omega

lemma sigma_two_pow (a : ℕ) : sigma 1 (2 ^ a) + 1 = 2 ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  exact geom2 a

lemma sigma_prime (p : ℕ) (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (p := p) (i := 1) hp
  rw [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

lemma sigma_split (a u : ℕ) (hu : Odd u) :
    sigma 1 (2 ^ a * u) = sigma 1 (2 ^ a) * sigma 1 u := by
  apply isMultiplicative_sigma.map_mul_of_coprime
  exact Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hu)

/-- An even number with prime sigma is a power of two. -/
lemma even_sigma_prime (n : ℕ) (hn : n ≠ 0) (he : Even n) (hp : (sigma 1 n).Prime) :
    ∃ a : ℕ, n = 2 ^ a := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have ha : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hu) he
  rw [sigma_split a u hu] at hp
  have h2 := sigma_two_pow a
  have h4 : 4 ≤ 2 ^ (a + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdvd : sigma 1 u ∣ sigma 1 (2 ^ a) * sigma 1 u := Dvd.intro_left _ rfl
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · rw [sigma_eq_one_iff] at h
    exact ⟨a, by rw [h, mul_one]⟩
  · exfalso
    have hpos : 0 < sigma 1 u := by
      rcases Nat.eq_zero_or_pos (sigma 1 u) with h0 | h0
      · rw [h0, mul_zero] at hp; exact absurd hp Nat.not_prime_zero
      · exact h0
    have : sigma 1 (2 ^ a) * sigma 1 u = 1 * sigma 1 u := by rw [one_mul]; exact h.symm
    have := Nat.eq_of_mul_eq_mul_right hpos this
    omega

/-- Suryanarayana: an even superperfect number is `2^a` with `2^(a+1) - 1` prime. -/
lemma even_superperfect (n : ℕ) (hn : n ≠ 0) (he : Even n)
    (hs : sigma 1 (sigma 1 n) = 2 * n) :
    (∃ q : ℕ, sigma 1 n = 2 ^ q - 1) ∧ (sigma 1 n).Prime := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have h2 := sigma_two_pow a
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hu (by decide)
  have hpos : 0 < sigma 1 u := sigma_pos 1 u hu0
  have h2a : 2 ≤ 2 ^ (a + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ha : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hu) he
  have h4 : 4 ≤ 2 ^ (a + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [sigma_split a u hu] at hs ⊢
  generalize hc : sigma 1 (2 ^ a) = c at hs h2 ⊢
  generalize ht : sigma 1 u = t at hs hpos ⊢
  -- `t` is a proper divisor of `c * t`
  have hne : t ≠ c * t := by
    intro h
    have h' : 1 * t = c * t := by rw [one_mul]; exact h
    have := Nat.eq_of_mul_eq_mul_right hpos h'
    omega
  have hge := sigma_ge (c * t) t (Nat.mul_ne_zero (by omega) (by omega))
    (Dvd.intro_left _ rfl) hne
  rw [hs] at hge
  -- so `2^(a+1) * t ≤ 2^(a+1) * u`
  have e1 : c * t + t = 2 ^ (a + 1) * t := by rw [← h2]; ring
  have e2 : 2 * (2 ^ a * u) = 2 ^ (a + 1) * u := by rw [pow_succ]; ring
  rw [e1, e2] at hge
  have htu : t ≤ u := Nat.le_of_mul_le_mul_left hge (by omega)
  have hu1 : u = 1 := by
    by_contra hne1
    have := sigma_ge u 1 hu0 (one_dvd _) (Ne.symm hne1)
    omega
  subst hu1
  have ht1 : t = 1 := by rw [← ht]; simp
  subst ht1
  rw [mul_one] at hs ⊢
  rw [mul_one] at hs
  refine ⟨⟨a + 1, by omega⟩, ?_⟩
  by_contra hnp
  have hc2 : 2 ≤ c := by omega
  have hmf : c.minFac ≠ c := by
    intro h
    exact hnp (Nat.prime_def_minFac.mpr ⟨hc2, h⟩)
  have hge2 := sigma_ge c c.minFac (by omega) (Nat.minFac_dvd c) hmf
  have hmf2 : 2 ≤ c.minFac := (Nat.minFac_prime (by omega)).two_le
  rw [pow_succ] at h2
  omega

lemma s25 : sigma 1 25 = 31 := by
  rw [sigma_one_apply]; decide +kernel

lemma s16 : sigma 1 16 = 31 := by
  rw [sigma_one_apply]; decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a281622.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hn : n ≠ 0 := by omega
    constructor
    · rintro ⟨⟨q, hq⟩, hp⟩
      rcases Nat.even_or_odd n with he | ho
      · right
        obtain ⟨a, rfl⟩ := even_sigma_prime n hn he hp
        have h2a := sigma_two_pow a
        rw [sigma_prime _ hp, h2a, pow_succ]
        ring
      · left
        have := h2 n q ho hq hp
        omega
    · rintro (h26 | hs)
      · have hn25 : n = 25 := by omega
        subst hn25
        rw [s25]
        exact ⟨⟨5, by norm_num⟩, by norm_num⟩
      · rcases Nat.even_or_odd n with he | ho
        · exact even_superperfect n hn he hs
        · exact absurd hs (h1 n ho)
  · intro p hp
    constructor
    · rintro ⟨x, y, hx, hy, hxy, hsx, hsy⟩
      obtain ⟨u, rfl⟩ : ∃ u, x = u + 1 := ⟨x - 1, by omega⟩
      obtain ⟨v, rfl⟩ : ∃ v, y = v + 1 := ⟨y - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hsx hsy
      have huv : u ≠ v := by omega
      rcases Nat.even_or_odd u with heu | hou
      · rcases Nat.even_or_odd v with hev | hov
        · exfalso
          obtain ⟨a, rfl⟩ := even_sigma_prime u (by omega) heu (by rw [hsx]; exact hp)
          obtain ⟨b, rfl⟩ := even_sigma_prime v (by omega) hev (by rw [hsy]; exact hp)
          have ha := sigma_two_pow a
          have hb := sigma_two_pow b
          have hab : 2 ^ (a + 1) = 2 ^ (b + 1) := by omega
          have := Nat.pow_right_injective (le_refl 2) hab
          have hab' : a = b := by omega
          exact huv (by rw [hab'])
        · exact h3 p v u hp hov (Ne.symm huv) hsy hsx
      · exact h3 p u v hp hou huv hsx hsy
    · rintro rfl
      exact ⟨17, 26, by norm_num, by norm_num, by norm_num, s16, s25⟩

end OMA.R_oeis_a281622_R1
