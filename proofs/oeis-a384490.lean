import OMAStatements.S_oeis_a384490
import Mathlib

/-!
Proof of Somos' conjecture for A384490: every prime p for which both roots of x^2 - x - 1
modulo p are primitive roots is of the form 4x^2 + 5y^2.

Outline. Let a be a root, r = 2a - 1 (so r^2 = 5). Both roots a and 1 - a are non-squares, and
a(1 - a) = -1, so -1 is a square and p = 1 mod 4. Then -5 is a square, and a Thue pigeonhole
argument with congruences mod 8 gives p = X^2 + 5Y^2. If X is even we are done. If X is odd,
p = X^2 + 20y^2; Jacobi reciprocity gives (y/p) = 1 and (X/p) = 1 iff p = 1 mod 5, and
r 2y = +-iX together with (2i/p) = 1 (2i = (1+i)^2) gives (r/p) = (X/p). Since r a = a + 2 and
a + 2 is a square iff p = 1 mod 5 (via a fifth root of unity z with z + 1/z = a - 1), the root a
would be a square, contradicting that it is a primitive root.
-/

namespace OMA.P384490


/-- Thue-type lemma: a prime p = 1 mod 4 for which -5 is a square is of the form X^2 + 5 Y^2. -/
theorem thue (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) (s : ZMod p) (hs : s ^ 2 = -5) :
    ∃ X Y : ℤ, (p : ℤ) = X ^ 2 + 5 * Y ^ 2 := by
  set m := Nat.sqrt p with hm
  have hcard : (Finset.univ : Finset (ZMod p)).card < ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨u1, v1⟩, h1, ⟨u2, v2⟩, h2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun q : ℕ × ℕ => ((q.1 : ZMod p) - s * q.2)) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_product, Finset.mem_range] at h1 h2
  simp only at heq
  set x : ℤ := (u1 : ℤ) - u2 with hx
  set y : ℤ := (v1 : ℤ) - v2 with hy
  have hxy : ((x : ℤ) : ZMod p) = s * (y : ℤ) := by
    simp only [hx, hy, Int.cast_sub, Int.cast_natCast]
    linear_combination heq
  have hdvd : (p : ℤ) ∣ x ^ 2 + 5 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod p) ^ 2 * hs
  obtain ⟨k, hk⟩ := hdvd
  have hmsq : m * m ≤ p := Nat.sqrt_le p
  have hmne : m * m ≠ p := by
    intro h
    have := hp.out
    rw [← h] at this
    rcases Nat.prime_mul_iff.mp this with ⟨h3, h5⟩ | ⟨h3, h5⟩ <;> rw [h5] at h3 <;> exact Nat.not_prime_one h3
  have hmlt : ((m : ℤ) * m) < p := by exact_mod_cast lt_of_le_of_ne hmsq hmne
  have hxb : x ^ 2 ≤ (m : ℤ) * m := by
    have a1 : x ≤ m := by omega
    have a2 : -(m : ℤ) ≤ x := by omega
    nlinarith
  have hyb : y ^ 2 ≤ (m : ℤ) * m := by
    have a1 : y ≤ m := by omega
    have a2 : -(m : ℤ) ≤ y := by omega
    nlinarith
  have hpos : 0 < x ^ 2 + 5 * y ^ 2 := by
    rcases eq_or_ne x 0 with h | h
    · have : y ≠ 0 := by
        intro h'
        apply hne
        simp only [Prod.mk.injEq]
        omega
      positivity
    · positivity
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hk0 : 0 < k := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hk6 : k < 6 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hp4 : (p : ℤ) % 4 = 1 := by exact_mod_cast h4
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have hp8 : (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 5 := by omega
    have e : (x ^ 2 + 5 * y ^ 2) % 8 = (2 * p) % 8 := by rw [hk, mul_comm]
    have hx8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    have hy8 : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
    have e2 : (2 * (p : ℤ)) % 8 = 2 := by omega
    rw [e2] at e
    rcases hx8 with h | h | h | h | h | h | h | h <;>
    rcases hy8 with h' | h' | h' | h' | h' | h' | h' | h' <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h, h'] at e
  · exfalso
    have e : (x ^ 2 + 5 * y ^ 2) % 4 = (3 * p) % 4 := by rw [hk, mul_comm]
    have e2 : (3 * (p : ℤ)) % 4 = 3 := by omega
    rw [e2] at e
    have hx8 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have hy8 : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases hx8 with h | h | h | h <;>
    rcases hy8 with h' | h' | h' | h' <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h, h'] at e
  · have e : (x ^ 2 + 5 * y ^ 2) % 8 = (4 * p) % 8 := by rw [hk, mul_comm]
    have e2 : (4 * (p : ℤ)) % 8 = 4 := by omega
    rw [e2] at e
    have hx8 : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    have hy8 : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨ y % 8 = 7 := by omega
    have hev : x % 2 = 0 ∧ y % 2 = 0 := by
      rcases hx8 with h | h | h | h | h | h | h | h <;>
      rcases hy8 with h' | h' | h' | h' | h' | h' | h' | h' <;>
      simp [pow_two, Int.add_emod, Int.mul_emod, h, h'] at e <;> omega
    obtain ⟨x', hx'⟩ : 2 ∣ x := Int.dvd_of_emod_eq_zero hev.1
    obtain ⟨y', hy'⟩ : 2 ∣ y := Int.dvd_of_emod_eq_zero hev.2
    rw [hx', hy'] at hk
    exact ⟨x', y', by linarith⟩
  · have e : x ^ 2 % 5 = 0 := by
      have : x ^ 2 = 5 * (p - y ^ 2) := by linarith
      rw [this]; simp
    have hx5 : x % 5 = 0 := by
      have hx8 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
      rcases hx8 with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h] at e <;> omega
    obtain ⟨x', hx'⟩ : 5 ∣ x := Int.dvd_of_emod_eq_zero hx5
    rw [hx'] at hk
    exact ⟨y, x', by linarith⟩



theorem cop (p a b : ℕ) (hp : p.Prime) (h : p = a ^ 2 + 20 * b ^ 2) : Nat.Coprime a b := by
  set g := Nat.gcd a b
  have h1 : g * g ∣ p := by
    rw [h]
    apply dvd_add
    · rw [pow_two]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a b)
    · apply Dvd.dvd.mul_left
      rw [pow_two]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right a b)
  rcases hp.eq_one_or_self_of_dvd _ h1 with h2 | h2
  · exact Nat.eq_one_of_mul_eq_one_right h2
  · exfalso
    rw [← h2] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨h3, h5⟩ | ⟨h3, h5⟩ <;> rw [h5] at h3 <;>
      exact Nat.not_prime_one h3

theorem jy (p a b : ℕ) [hp : Fact p.Prime] (h : p = a ^ 2 + 20 * b ^ 2) (h4 : p % 4 = 1)
    (hb : b ≠ 0) : jacobiSym (b : ℤ) p = 1 := by
  obtain ⟨k, m, hm, hbm⟩ := Nat.exists_eq_two_pow_mul_odd hb
  have hc := cop p a b hp.out h
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have e1 : ((b : ℕ) : ℤ) = 2 ^ k * (m : ℤ) := by rw [hbm]; push_cast; ring
  rw [e1, jacobiSym.mul_left, jacobiSym.pow_left]
  have hA : jacobiSym 2 p ^ k = 1 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero]
    · have h8 : p % 8 = 1 := by
        have hb2 : 2 ∣ b := by
          rw [hbm]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hk.ne') m
        obtain ⟨c, hc2⟩ := hb2
        have hp' : p = a ^ 2 + 80 * c ^ 2 := by rw [h, hc2]; ring
        have ha : a % 2 = 1 := by
          rcases Nat.even_or_odd a with ⟨d, hd⟩ | ⟨d, hd⟩
          · exfalso
            have : 2 ∣ p := by rw [hp', hd]; exact ⟨2 * d ^ 2 + 40 * c ^ 2, by ring⟩
            have := Nat.odd_iff.mp hpodd
            omega
          · omega
        have hsq : a ^ 2 % 8 = 1 := by
          rcases (by omega : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7) with h' | h' | h' | h' <;>
            simp [Nat.pow_mod, h']
        generalize a ^ 2 = A at *
        generalize c ^ 2 = C at *
        omega
      have h2 : jacobiSym 2 p = 1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        rw [legendreSym.eq_one_iff]
        · exact_mod_cast (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
        · intro h0
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
          have : p ≤ 2 := Nat.le_of_dvd (by norm_num) (by exact_mod_cast this)
          have := hp.out.two_le
          omega
      rw [h2, one_pow]
  rw [hA, one_mul]
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four h4 hm]
  have e2 : ((p : ℕ) : ℤ) % (m : ℕ) = ((a : ℤ) ^ 2) % (m : ℕ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨20 * 2 ^ (2 * k) * m, ?_⟩
    rw [h, hbm]; push_cast; ring
  rw [jacobiSym.mod_left' e2]
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  exact Nat.Coprime.coprime_dvd_right (by rw [hbm]; exact Dvd.intro_left _ rfl) hc

theorem jx (p a b : ℕ) [hp : Fact p.Prime] (h : p = a ^ 2 + 20 * b ^ 2) (h4 : p % 4 = 1)
    (ha : Odd a) (hp5 : p ≠ 5) :
    jacobiSym (a : ℤ) p = if p % 5 = 1 then 1 else -1 := by
  have hc := cop p a b hp.out h
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four h4 ha]
  have e2 : ((p : ℕ) : ℤ) % (a : ℕ) = (5 * (2 * (b : ℤ)) ^ 2) % (a : ℕ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨a, ?_⟩
    rw [h]; push_cast; ring
  rw [jacobiSym.mod_left' e2, jacobiSym.mul_left]
  have e3 : jacobiSym ((2 * (b : ℤ)) ^ 2) a = 1 := by
    apply jacobiSym.sq_one'
    have : (2 * (b : ℤ)) = ((2 * b : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.gcd_natCast_natCast]
    apply Nat.Coprime.symm
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.mpr ha
    · exact hc
  rw [e3, mul_one]
  have e4 : jacobiSym ((5 : ℕ) : ℤ) a = jacobiSym (a : ℤ) 5 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) ha
  push_cast at e4
  rw [e4, jacobiSym.mod_left]
  have h5 : p % 5 = (a ^ 2) % 5 := by
    rw [h]; omega
  have hm : (a : ℤ) % ((5 : ℕ) : ℤ) = ((a % 5 : ℕ) : ℤ) := by push_cast; rfl
  rw [hm]
  rcases (by omega : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with h' | h' | h' | h' | h' <;>
    rw [Nat.pow_mod, h'] at h5 <;> rw [h'] <;> norm_num at h5 ⊢
  · exfalso
    have : 5 ∣ p := Nat.dvd_of_mod_eq_zero h5
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).mp this).symm
  all_goals omega



theorem fiveA (p : ℕ) [hp : Fact p.Prime] (hp5 : (5 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (α d : ZMod p) (hα : α ^ 2 - α - 1 = 0) (hd : d ^ 2 = (α - 1) ^ 2 - 4) : p % 5 = 1 := by
  set t : ZMod p := 2⁻¹ with ht
  have h2t : 2 * t = 1 := mul_inv_cancel₀ h2
  set ζ : ZMod p := ((α - 1) + d) * t with hζdef
  have hζ : ζ ^ 2 - (α - 1) * ζ + 1 = 0 := by
    rw [hζdef]
    linear_combination t ^ 2 * hd + ((α - 1) ^ 2 * t + (α - 1) * d * t - 1 - 2 * t) * h2t
  have hz5 : ζ ^ 5 = 1 := by
    linear_combination (ζ - 1) * (ζ ^ 2 + α * ζ + 1) * hζ + (ζ - 1) * ζ ^ 2 * hα
  have hz1 : ζ ≠ 1 := by
    intro h
    rw [h] at hζ
    have : α = 3 := by linear_combination -hζ
    rw [this] at hα
    apply hp5
    linear_combination hα
  have hz0 : ζ ≠ 0 := by
    intro h
    rw [h] at hz5
    simp at hz5
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : orderOf ζ = 5 := orderOf_eq_prime hz5 hz1
  have hdv := ZMod.orderOf_dvd_card_sub_one hz0
  rw [ho] at hdv
  have := hp.out.two_le
  omega

theorem fiveB (p : ℕ) [hp : Fact p.Prime] (h5 : p % 5 = 1)
    (α : ZMod p) (hα : α ^ 2 - α - 1 = 0) : ∃ d : ZMod p, d ^ 2 = (α - 1) ^ 2 - 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hdvd : 5 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    have := hp.out.two_le
    omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 5 hdvd
  set ζ : ZMod p := (z : ZMod p)
  set ζ' : ZMod p := ((z⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hinv : ζ * ζ' = 1 := Units.mul_inv z
  have hz5 : ζ ^ 5 = 1 := by
    have := pow_orderOf_eq_one z
    rw [hz] at this
    have := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) this
    simpa using this
  have hz1 : ζ - 1 ≠ 0 := by
    intro h
    have : z = 1 := by
      ext
      simp only [Units.val_one]
      linear_combination h
    rw [this, orderOf_one] at hz
    norm_num at hz
  have hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by linear_combination hz5
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hz1
    · exact h
  have hu : (ζ + ζ') ^ 2 + (ζ + ζ') - 1 = 0 := by
    linear_combination ζ' ^ 2 * hΦ + (2 - (ζ ^ 2 + ζ + 1) * (ζ * ζ' + 1) - ζ') * hinv
  have hprod : (ζ + ζ' - (α - 1)) * (ζ + ζ' + α) = 0 := by
    linear_combination hu - hα
  rcases mul_eq_zero.mp hprod with h | h
  · refine ⟨ζ - ζ', ?_⟩
    linear_combination (ζ + ζ' + α - 1) * h - 4 * hinv
  · have hu' : ζ + ζ' = -α := by linear_combination h
    have e : ζ ^ 2 + ζ' ^ 2 = α - 1 := by
      linear_combination (ζ + ζ' - α) * hu' - 2 * hinv + hα
    refine ⟨ζ ^ 2 - ζ' ^ 2, ?_⟩
    have : (ζ ^ 2 - ζ' ^ 2) ^ 2 = (ζ ^ 2 + ζ' ^ 2) ^ 2 - 4 * (ζ * ζ') ^ 2 := by ring
    rw [this, e, hinv]
    ring


theorem nonsq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (x : ZMod p) (hx : orderOf x = p - 1) :
    ¬ IsSquare x := by
  rintro ⟨w, rfl⟩
  have h3 := hp.out.two_le
  have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  have hw : w ≠ 0 := by
    rintro rfl
    rw [mul_zero, orderOf_eq_zero_iff'.mpr] at hx
    · omega
    · intro n hn h
      rw [zero_pow hn.ne'] at h
      exact zero_ne_one h
  have hpow : (w * w) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_two, ← pow_mul]
    have : 2 * ((p - 1) / 2) = p - 1 := by omega
    rw [this]
    exact ZMod.pow_card_sub_one_eq_one hw
  have := orderOf_dvd_of_pow_eq_one hpow
  rw [hx] at this
  have := Nat.le_of_dvd (by omega) this
  omega

theorem chi_cast (p : ℕ) [Fact p.Prime] (n : ℕ) :
    quadraticChar (ZMod p) (n : ZMod p) = jacobiSym (n : ℤ) p := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  unfold legendreSym
  rw [Int.cast_natCast]

theorem key (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (h5 : (5 : ZMod p) ≠ 0)
    (α : ZMod p) (hα : α ^ 2 - α - 1 = 0) (hall : ∀ r : ZMod p, r ^ 2 - r - 1 = 0 → orderOf r = p - 1) :
    ∃ x y : ℕ, p = 4 * x ^ 2 + 5 * y ^ 2 := by
  set χ := quadraticChar (ZMod p) with hχ
  have hp3 := hp.out.two_le
  have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 rfl
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp this)
    omega
  have hβ : (1 - α) ^ 2 - (1 - α) - 1 = 0 := by linear_combination hα
  have hχα : χ α = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr (nonsq p hp2 α (hall α hα))
  have hχβ : χ (1 - α) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (nonsq p hp2 _ (hall _ hβ))
  have hab : α * (1 - α) = -1 := by linear_combination (-1 : ZMod p) * hα
  have hχm1 : χ (-1) = 1 := by
    rw [← hab, map_mul, hχα, hχβ]; norm_num
  have hsqm1 : IsSquare (-1 : ZMod p) := (quadraticChar_one_iff_isSquare (by simp)).mp hχm1
  have h4 : p % 4 = 1 := by
    have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsqm1
    omega
  obtain ⟨i, hi⟩ := hsqm1
  set r : ZMod p := 2 * α - 1 with hr
  have hr2 : r ^ 2 = 5 := by rw [hr]; linear_combination 4 * hα
  obtain ⟨X, Y, hXY⟩ := thue p h4 (r * i) (by linear_combination i ^ 2 * hr2 - 5 * hi)
  rcases Int.emod_two_eq_zero_or_one X with hX | hX
  · obtain ⟨x, hx⟩ := Int.dvd_of_emod_eq_zero hX
    refine ⟨x.natAbs, Y.natAbs, ?_⟩
    have : (p : ℤ) = 4 * (x.natAbs : ℤ) ^ 2 + 5 * (Y.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq, hXY, hx]; ring
    exact_mod_cast this
  · exfalso
    have hY : Y % 2 = 0 := by
      have hp2' : (p : ℤ) % 2 = 1 := by exact_mod_cast hodd
      rw [hXY] at hp2'
      rcases Int.emod_two_eq_zero_or_one Y with h | h
      · exact h
      · simp [pow_two, Int.add_emod, Int.mul_emod, h, hX] at hp2'
    obtain ⟨y, hy⟩ := Int.dvd_of_emod_eq_zero hY
    set a := X.natAbs with ha
    set b := y.natAbs with hb
    have hpab : p = a ^ 2 + 20 * b ^ 2 := by
      have : (p : ℤ) = (a : ℤ) ^ 2 + 20 * (b : ℤ) ^ 2 := by
        rw [ha, hb, Int.natAbs_sq, Int.natAbs_sq, hXY, hy]; ring
      exact_mod_cast this
    have haodd : Odd a := by
      rw [ha, Int.natAbs_odd]
      exact Int.odd_iff.mpr hX
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0] at hpab
      have hpp := hp.out
      have : p = a * a := by rw [hpab]; ring
      rw [this] at hpp
      rcases Nat.prime_mul_iff.mp hpp with ⟨h3, h5⟩ | ⟨h3, h5⟩ <;> rw [h5] at h3 <;>
        exact Nat.not_prime_one h3
    have hbZ : (b : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) ((ZMod.natCast_eq_zero_iff b p).mp h0)
      have : b ^ 2 ≤ a ^ 2 + 20 * b ^ 2 := by omega
      nlinarith
    have hmod : (a : ZMod p) ^ 2 + 20 * (b : ZMod p) ^ 2 = 0 := by
      have : ((p : ℕ) : ZMod p) = ((a ^ 2 + 20 * b ^ 2 : ℕ) : ZMod p) := by rw [← hpab]
      rw [ZMod.natCast_self] at this
      push_cast at this
      exact this.symm
    have hsq : (r * (2 * (b : ZMod p))) ^ 2 = (i * a) ^ 2 := by
      linear_combination (4 * (b : ZMod p) ^ 2) * hr2 + (a : ZMod p) ^ 2 * hi + hmod
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    have h1i : (1 + i) ^ 2 = 2 * i := by linear_combination -hi
    have h2i : χ 2 * χ i = 1 := by
      rw [← map_mul, ← h1i]
      apply quadraticChar_sq_one'
      intro h0
      rw [h0, zero_pow two_ne_zero] at h1i
      exact mul_ne_zero h2 hi0 h1i.symm
    have hχ2 : χ 2 = 1 ∨ χ 2 = -1 := quadraticChar_dichotomy h2
    have hχi : χ i = χ 2 := by
      rcases hχ2 with h | h <;> rw [h] at h2i ⊢ <;> linarith
    have hχb : χ b = 1 := by rw [hχ, chi_cast]; exact jy p a b hpab h4 hb0
    have hχa : χ a = if p % 5 = 1 then 1 else -1 := by
      rw [hχ, chi_cast]; exact jx p a b hpab h4 haodd hp5
    have hrel : χ r * χ 2 * χ b = χ i * χ a := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_assoc]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · rw [h]
      · rw [h, neg_eq_neg_one_mul, map_mul, hχm1, one_mul]
    rw [hχb, mul_one, hχi] at hrel
    have hχr : χ r = χ a := by
      rcases hχ2 with h | h <;> rw [h] at hrel <;> linarith
    have hra : r * α = α + 2 := by rw [hr]; linear_combination 2 * hα
    have hα2 : χ (α + 2) = - χ r := by rw [← hra, map_mul, hχα]; ring
    have hα20 : α + 2 ≠ 0 := by
      intro h0
      have : α = -2 := by linear_combination h0
      rw [this] at hα
      exact h5 (by linear_combination hα)
    by_cases h51 : p % 5 = 1
    · rw [hχr, hχa, if_pos h51] at hα2
      obtain ⟨d, hd⟩ := fiveB p h51 α hα
      have hsq2 : IsSquare (α + 2) := ⟨i * d, by linear_combination d ^ 2 * hi + hd + hα⟩
      rw [(quadraticChar_one_iff_isSquare hα20).mpr hsq2] at hα2
      norm_num at hα2
    · rw [hχr, hχa, if_neg h51] at hα2
      norm_num at hα2
      obtain ⟨e, he⟩ := (quadraticChar_one_iff_isSquare hα20).mp hα2
      exact h51 (fiveA p h5 h2 α (i * e) hα (by linear_combination (-(e ^ 2)) * hi + he - hα))

theorem sol (p : ℕ) (hT : OMA.S_oeis_a384490.IsTerm p) : OMA.S_oeis_a384490.InA106963 p := by
  obtain ⟨hpp, ⟨r0, s0, hne, hr0, hs0⟩, hall⟩ := hT
  haveI := Fact.mk hpp
  refine ⟨hpp, ?_⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    revert hr0
    generalize r0 = x
    revert x
    decide
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp this)
    have := hpp.two_le
    omega
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have e1 : (2 * r0 - 1) ^ 2 = 0 := by linear_combination 4 * hr0 + h
    have e2 : (2 * s0 - 1) ^ 2 = 0 := by linear_combination 4 * hs0 + h
    have f1 := pow_eq_zero_iff (two_ne_zero) |>.mp e1
    have f2 := pow_eq_zero_iff (two_ne_zero) |>.mp e2
    apply hne
    apply mul_left_cancel₀ h2
    linear_combination f1 - f2
  exact key p hp2 h5 r0 hr0 hall

end OMA.P384490

theorem OMA.solution : type_of% @OMA.S_oeis_a384490.main := OMA.P384490.sol
