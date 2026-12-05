import OMAStatements.S_mo_302465

/-!
Reduction mo-302465.R1: every positive integer is `w² + x²(1 + 2y² + 2z²)` with `x ≠ 0`.

Since `2y² + 2z² = (y + z)² + (y - z)²`, the target is `n = w² + x² + (xc)² + (xd)²` with `x ≠ 0` and
`c ≡ d (mod 2)`.

* `H1` is Legendre's three-square theorem (a positive integer not of the form `4^a(8b+7)` is a sum of three squares).
* `H2` is the residual case `n = 4^a(8b+7) + 1` with `a ≥ 2` (so `n ≡ 1 (mod 16)`), not settled here. In this class
  neither `x = ±1` (`n - 1` is not a sum of three squares) nor `x = ±2` (it would need `w² ≡ 5 (mod 8)`) works.

`main` derives the statement from `H1` and `H2`:
1. If `4 ∣ n`, scale a representation of `n / 4` by `2` (strong induction).
2. If `n - 1` is not of the form `4^a(8b+7)`, write `n - 1 = a² + b² + c²` by `H1`; two of `a, b, c` have the
   same parity, so `x = 1` works.
3. If `n - 1 = 4(8b+7)`, then `n - 4 = 32b + 25 ≡ 1 (mod 8)` is not of the excluded form; in `n - 4 = a² + b² + c²`
   one square is odd and the two even ones are congruent mod 4, so `x = 2` works.
4. `n - 1 = 8b + 7` would give `4 ∣ n`; the remaining case `a ≥ 2` is `H2`.

-/

namespace OMA.R_mo_302465_R1

/-- The representation asked for in the statement. -/
private def Rep (n : ℕ) : Prop :=
  ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2)

/-- Two integers of the same parity: `b² + c² = 2y² + 2z²`. -/
private lemma two_sq (b c : ℤ) (h : b % 2 = c % 2) : ∃ y z : ℤ, b ^ 2 + c ^ 2 = 2 * y ^ 2 + 2 * z ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, b + c = 2 * y := ⟨(b + c) / 2, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, b - c = 2 * z := ⟨(b - c) / 2, by omega⟩
  have hb : b = y + z := by omega
  have hc : c = y - z := by omega
  subst hb hc
  exact ⟨y, z, by ring⟩

/-- Squares modulo 8. -/
private lemma sq_mod8 (t : ℤ) :
    (t ^ 2 % 8 = 0 ∧ t % 4 = 0) ∨ (t ^ 2 % 8 = 4 ∧ t % 4 = 2) ∨ (t ^ 2 % 8 = 1 ∧ t % 2 = 1) := by
  have h1 : t ^ 2 % 8 = (t % 8) * (t % 8) % 8 := by rw [sq, Int.mul_emod]
  have h4 : t % 4 = t % 8 % 4 := (Int.emod_emod_of_dvd t (by norm_num)).symm
  have h2 : t % 2 = t % 8 % 2 := (Int.emod_emod_of_dvd t (by norm_num)).symm
  have h0 : 0 ≤ t % 8 := Int.emod_nonneg t (by norm_num)
  have h8 : t % 8 < 8 := Int.emod_lt_of_pos t (by norm_num)
  rw [h1, h4, h2]
  generalize t % 8 = r at h0 h8 ⊢
  interval_cases r <;> omega

/-- `x = 1`: from `n = 1 + a² + b² + c²`. -/
private lemma rep_one (n : ℕ) (a b c : ℤ) (h : (n : ℤ) = 1 + a ^ 2 + b ^ 2 + c ^ 2) : Rep n := by
  by_cases hbc : b % 2 = c % 2
  · obtain ⟨y, z, hyz⟩ := two_sq b c hbc
    exact ⟨a, 1, y, z, one_ne_zero, by rw [h]; linear_combination hyz⟩
  · by_cases hac : a % 2 = c % 2
    · obtain ⟨y, z, hyz⟩ := two_sq a c hac
      exact ⟨b, 1, y, z, one_ne_zero, by rw [h]; linear_combination hyz⟩
    · have hab : a % 2 = b % 2 := by omega
      obtain ⟨y, z, hyz⟩ := two_sq a b hab
      exact ⟨c, 1, y, z, one_ne_zero, by rw [h]; linear_combination hyz⟩

/-- `x = 2`: from `n = 4 + p² + q² + r²` with `q, r` even and `q ≡ r (mod 4)`. -/
private lemma rep_two_core (n : ℕ) (p q r : ℤ) (hq : q % 2 = 0) (hqr : q % 4 = r % 4)
    (h : (n : ℤ) = 4 + p ^ 2 + q ^ 2 + r ^ 2) : Rep n := by
  obtain ⟨q', hq'⟩ : ∃ q' : ℤ, q = 2 * q' := ⟨q / 2, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ℤ, r = 2 * r' := ⟨r / 2, by omega⟩
  have hpar : q' % 2 = r' % 2 := by omega
  obtain ⟨y, z, hyz⟩ := two_sq q' r' hpar
  refine ⟨p, 2, y, z, two_ne_zero, ?_⟩
  rw [h, hq', hr']
  linear_combination 4 * hyz

/-- `x = 2`: from `n = 4 + a² + b² + c²` with `a² + b² + c² ≡ 1 (mod 8)`. -/
private lemma rep_two (n : ℕ) (a b c : ℤ) (h : (n : ℤ) = 4 + a ^ 2 + b ^ 2 + c ^ 2)
    (h8 : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 1) : Rep n := by
  have ha := sq_mod8 a
  have hb := sq_mod8 b
  have hc := sq_mod8 c
  have key : (b % 2 = 0 ∧ b % 4 = c % 4) ∨ (a % 2 = 0 ∧ a % 4 = c % 4) ∨ (a % 2 = 0 ∧ a % 4 = b % 4) := by
    generalize a ^ 2 = A at ha h8
    generalize b ^ 2 = B at hb h8
    generalize c ^ 2 = C at hc h8
    omega
  rcases key with ⟨h2, h4⟩ | ⟨h2, h4⟩ | ⟨h2, h4⟩
  · exact rep_two_core n a b c h2 h4 h
  · exact rep_two_core n b a c h2 h4 (by rw [h]; ring)
  · exact rep_two_core n c a b h2 h4 (by rw [h]; ring)

/-- Scaling by `2`. -/
private lemma rep_four (m : ℕ) (h : Rep m) : Rep (4 * m) := by
  obtain ⟨w, x, y, z, hx, hm⟩ := h
  refine ⟨2 * w, 2 * x, y, z, mul_ne_zero two_ne_zero hx, ?_⟩
  push_cast
  rw [hm]
  ring

/-- `32b + 25` is not of the form `4^a(8b'+7)`. -/
private lemma not_excluded (b : ℕ) : ¬ ∃ a b' : ℕ, 32 * b + 25 = 4 ^ a * (8 * b' + 7) := by
  rintro ⟨a, b', h⟩
  cases a with
  | zero => simp at h; omega
  | succ k =>
    have hd : 4 ∣ 4 ^ (k + 1) * (8 * b' + 7) := Dvd.dvd.mul_right (dvd_pow_self 4 (Nat.succ_ne_zero k)) _
    obtain ⟨e, he⟩ := hd
    rw [he] at h
    omega

/-- Legendre's three-square theorem. -/
def H1 : Prop :=
  ∀ m : ℕ, (¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)) → ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2

/-- The residual class `n = 4^a(8b+7) + 1` with `a ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, (∃ a b : ℕ, 2 ≤ a ∧ n = 4 ^ a * (8 * b + 7) + 1) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_302465.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  show Rep n
  by_cases h4 : n % 4 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    exact rep_four m (ih m (by omega) (by omega))
  by_cases hex : ∃ a b : ℕ, n - 1 = 4 ^ a * (8 * b + 7)
  · obtain ⟨a, b, hab⟩ := hex
    match a, hab with
    | 0, hab =>
      simp at hab
      omega
    | 1, hab =>
      have hn' : n - 4 = 32 * b + 25 := by simp at hab; omega
      obtain ⟨x, y, z, hxyz⟩ := h1 (n - 4) (by rw [hn']; exact not_excluded b)
      have hz : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
      have hcast : ((n - 4 : ℕ) : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by simp [hxyz]
      refine rep_two n x y z (by linarith) ?_
      have h32 : ((n - 4 : ℕ) : ℤ) = 32 * (b : ℤ) + 25 := by simp [hn']
      rw [← hcast, h32]
      omega
    | k + 2, hab =>
      have hX : n = 4 ^ (k + 2) * (8 * b + 7) + 1 := by
        generalize 4 ^ (k + 2) * (8 * b + 7) = X at hab ⊢
        omega
      exact h2 n ⟨k + 2, b, by omega, hX⟩
  · obtain ⟨x, y, z, hxyz⟩ := h1 (n - 1) hex
    refine rep_one n x y z ?_
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hcast : ((n - 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by simp [hxyz]
    linarith

end OMA.R_mo_302465_R1
