import OMAStatements.S_oeis_a279522

/-!
# Reduction of A279522 (descent by 4, and the numbers `16^k * 28`)

A sum of four squares that is `0 mod 8` has all four terms even. So a representation of
`16 N` with `N` even halves twice to a representation of `N` (the linear form drops by a factor
`4`, and `4L` is a square only if `L` is). Conversely a representation of `m` scales by `4` to
one of `16 m`. With the finite check that `28` has no representation, this proves that no
`16^k * 28` is represented, and reduces the rest to `16 ∤ n`, `n ≠ 28`, split by parity.
-/

namespace OMA.R_oeis_a279522_R1

open OMA.S_oeis_a279522

/-- Odd `n` have a representation. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ∃ w x y z : ℕ, P n w x y z

/-- Even `n` with `16 ∤ n` and `n ≠ 28` have a representation. -/
def H2 : Prop := ∀ n : ℕ, Even n → ¬ 16 ∣ n → n ≠ 28 → ∃ w x y z : ℕ, P n w x y z

theorem chk28 : ∀ w < 6, ∀ x < 6, ∀ y < 6, ∀ z < 6, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 28 →
    ¬ IsSquare (w + 2 * x + 3 * y + 5 * z) := by decide +kernel

theorem mod8 : ∀ a b c d : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
    4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0 ∧ 4 * d = 0 := by decide +kernel

theorem even_of_four (v : ℕ) (h : (4 : ZMod 8) * (v : ZMod 8) = 0) : 2 ∣ v := by
  have : ((4 * v : ℕ) : ZMod 8) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at this
  omega

theorem all_even (w x y z : ℕ) (h : 8 ∣ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ w ∧ 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have h0 : ((w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod 8) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  obtain ⟨h1, h2, h3, h4⟩ := mod8 _ _ _ _ h0
  exact ⟨even_of_four _ h1, even_of_four _ h2, even_of_four _ h3, even_of_four _ h4⟩

theorem sq_of_four (L : ℕ) (h : IsSquare (4 * L)) : IsSquare L := by
  obtain ⟨s, hs⟩ := h
  have h2 : 2 ∣ s * s := ⟨2 * L, by omega⟩
  obtain ⟨t, rfl⟩ := (Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.elim id id
  exact ⟨t, by nlinarith⟩

theorem down (N w x y z : ℕ) (hN : 2 ∣ N) (hP : P (16 * N) w x y z) :
    ∃ w x y z : ℕ, P N w x y z := by
  obtain ⟨he, hs⟩ := hP
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := all_even w x y z (by omega)
  have he2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * N := by nlinarith
  obtain ⟨⟨e, rfl⟩, ⟨f, rfl⟩, ⟨g, rfl⟩, ⟨k, rfl⟩⟩ := all_even a b c d (by omega)
  refine ⟨e, f, g, k, by nlinarith, sq_of_four _ ?_⟩
  have : 2 * (2 * e) + 2 * (2 * (2 * f)) + 3 * (2 * (2 * g)) + 5 * (2 * (2 * k)) =
      4 * (e + 2 * f + 3 * g + 5 * k) := by ring
  rw [← this]; exact hs

theorem up (m w x y z : ℕ) (hP : P m w x y z) : P (16 * m) (4 * w) (4 * x) (4 * y) (4 * z) := by
  obtain ⟨he, r, hr⟩ := hP
  refine ⟨by rw [← he]; ring, 2 * r, ?_⟩
  have : 4 * w + 2 * (4 * x) + 3 * (4 * y) + 5 * (4 * z) = 4 * (w + 2 * x + 3 * y + 5 * z) := by
    ring
  rw [this, hr]; ring

theorem lt_of_sq (n B v : ℕ) (hB : n < B ^ 2) (hv : v ^ 2 ≤ n) : v < B := by
  by_contra h; push Not at h
  have : B ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h 2
  omega

theorem none_28 (w x y z : ℕ) (hP : P 28 w x y z) : False := by
  obtain ⟨he, hs⟩ := hP
  exact chk28 w (lt_of_sq 28 6 w (by norm_num) (by omega)) x (lt_of_sq 28 6 x (by norm_num) (by omega))
    y (lt_of_sq 28 6 y (by norm_num) (by omega)) z (lt_of_sq 28 6 z (by norm_num) (by omega)) he hs

theorem none_pow (k : ℕ) : ∀ w x y z : ℕ, ¬ P (16 ^ k * 28) w x y z := by
  induction k with
  | zero => intro w x y z hP; simp at hP; exact none_28 w x y z hP
  | succ k ih =>
    intro w x y z hP
    rw [pow_succ, show 16 ^ k * 16 * 28 = 16 * (16 ^ k * 28) by ring] at hP
    obtain ⟨a, b, c, d, h⟩ := down _ w x y z ⟨16 ^ k * 14, by ring⟩ hP
    exact ih a b c d h

theorem pos_iff (n : ℕ) : a n = 0 ↔ ¬ ∃ w x y z : ℕ, P n w x y z := by
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    refine Set.Finite.subset (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1) ×ˢ Finset.range (n + 1) : Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet ?_
    rintro ⟨w, x, y, z⟩ ⟨he, -⟩
    dsimp only at he
    have hw := Nat.le_self_pow two_ne_zero w
    have hx := Nat.le_self_pow two_ne_zero x
    have hy := Nat.le_self_pow two_ne_zero y
    have hz := Nat.le_self_pow two_ne_zero z
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  unfold a
  rw [Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h ⟨w, x, y, z, hP⟩; exact h ⟨w, x, y, z⟩ hP
  · rintro h ⟨w, x, y, z⟩ hP; exact h ⟨w, x, y, z, hP⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279522.main := by
  intro h1 h2 n
  rw [pos_iff]
  constructor
  · intro hno
    by_contra hk
    apply hno
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h16 : 16 ∣ n
      · obtain ⟨m, rfl⟩ := h16
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨0, 0, 0, 0, by norm_num, ⟨0, rfl⟩⟩
        have hk' : ¬ ∃ k : ℕ, m = 16 ^ k * 28 := by
          rintro ⟨k, rfl⟩; exact hk ⟨k + 1, by ring⟩
        obtain ⟨w, x, y, z, hP⟩ := ih m (by omega) (fun h => by
          obtain ⟨w, x, y, z, hP⟩ := h
          exact hno ⟨_, _, _, _, up m w x y z hP⟩) hk'
        exact ⟨_, _, _, _, up m w x y z hP⟩
      · have h28 : n ≠ 28 := fun h => hk ⟨0, by simp [h]⟩
        rcases Nat.even_or_odd n with he | ho
        · exact h2 n he h16 h28
        · exact h1 n ho
  · rintro ⟨k, rfl⟩ ⟨w, x, y, z, hP⟩
    exact none_pow k w x y z hP

end OMA.R_oeis_a279522_R1
