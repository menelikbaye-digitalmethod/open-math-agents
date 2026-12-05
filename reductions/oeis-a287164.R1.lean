import OMAStatements.S_oeis_a287164

/-!
# Reduction oeis-a287164.R1 of A287164 (primes with a unique partition into three squares)

Lehmer's claim: the primes with exactly one partition `p = a^2 + b^2 + c^2`, `0 ≤ a ≤ b ≤ c`,
are `2, 3, 5, 11, 13, 19, 37, 43, 67, 163`.

The classical mechanism (Gauss): a partition of `p` is produced by every representation of `p`
by a binary form `x^2 + m y^2` with `m = s^2 + t^2` (it gives `(s y, t y, x)`), and by
`2 x^2 + 3 y^2 = (x + y)^2 + (x - y)^2 + y^2`. Two such partitions of different shapes force a
second partition. This file proves, unconditionally:

* the ten listed primes have exactly one partition (kernel computation, `card_listed`);
* `p ≡ 7 (mod 8)`: no partition at all (squares mod 8);
* `p ≡ 1 (mod 8)`: two partitions, from Fermat's `p = a^2 + b^2` (Mathlib) and from
  `p = c^2 + 2 d^2`, which is proved here (`rep_two`) by Thue's lemma (`thue`, pigeonhole);
* `p ≡ 3 (mod 8)`: the partition `(d, d, c)` from `p = c^2 + 2 d^2` and a second one with three
  distinct parts from `2 x^2 + 3 y^2` (`H3`, `p ≡ 11 mod 24`) or `x^2 + 10 y^2`
  (`H2`, `p ≡ 11, 19 mod 40`); the exceptions are exactly `3, 11, 19`;
* `p ≡ 5 (mod 8)`: the partition `(0, a, b)` and a second one with positive parts from
  `2 x^2 + 3 y^2` (`H3`, `p ≡ 5 mod 24`) or `x^2 + 5 y^2` (`H1`, `p ≡ 21, 29 mod 40`);
  the exception is exactly `5`.

What is left is `H4`: the primes `p ≡ 13, 37, 43, 67 (mod 120)` above `163` (one eighth of all
primes) are sums of three distinct positive squares. By Gauss's formula `r_3(p) = 24 h(-p)` for
`p ≡ 3 (mod 8)` and `r_3(p) = 12 h(-4p)` for `p ≡ 1 (mod 4)`, `H4` is equivalent on these
classes to `h(-p) > 1` (Heegner, Baker, Stark: class number one) and `h(-4p) > 2`
(Baker, Stark: class number two); it is not expected to be formalized soon.

`H1`, `H2`, `H3` are the classical theorems of Euler and Lagrange on the primes represented by
`x^2 + 5 y^2`, `x^2 + 10 y^2` and `2 x^2 + 3 y^2` (discriminants `-20`, `-40`, `-24`, one class
per genus); each follows from `thue` and a short descent.
-/

namespace OMA.R_oeis_a287164_R1

open OMA.S_oeis_a287164

/-- Euler: a prime `p ≡ 1, 9 (mod 20)` has the form `x^2 + 5 y^2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 20 = 1 ∨ p % 20 = 9) → ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = p

/-- A prime `p ≡ 1, 9, 11, 19 (mod 40)` has the form `x^2 + 10 y^2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 19) →
    ∃ x y : ℕ, x ^ 2 + 10 * y ^ 2 = p

/-- A prime `p ≡ 5, 11 (mod 24)` has the form `2 x^2 + 3 y^2`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 24 = 5 ∨ p % 24 = 11) → ∃ x y : ℕ, 2 * x ^ 2 + 3 * y ^ 2 = p

/-- The residual classes: a prime `p > 163` with `p ≡ 13, 37, 43, 67 (mod 120)` is a sum of
three distinct positive squares (class number one and two problems on these classes). -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 120 = 13 ∨ p % 120 = 37 ∨ p % 120 = 43 ∨ p % 120 = 67) → 163 < p →
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = p

/-! ## Thue's lemma and `x^2 + 2 y^2` -/

/-- Thue's lemma: if `p ∣ r^2 + d` then `p ∣ x^2 + d y^2` for some `(x, y) ≠ (0, 0)` with
`x^2 < p` and `y^2 < p`. -/
theorem thue {p d r : ℕ} (hp : p.Prime) (hr : p ∣ r ^ 2 + d) :
    ∃ x y : ℕ, (0 < x ∨ 0 < y) ∧ x ^ 2 < p ∧ y ^ 2 < p ∧ p ∣ x ^ 2 + d * y ^ 2 := by
  have hsq : ∀ z : ℕ, z ≤ Nat.sqrt p → z ^ 2 < p := by
    intro z hz
    have h1 : z ^ 2 ≤ p := le_trans (Nat.pow_le_pow_left hz 2) (Nat.sqrt_le' p)
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso
      have hz1 : z ∣ p := ⟨z, by rw [← h]; ring⟩
      rcases hp.eq_one_or_self_of_dvd z hz1 with h2 | h2
      · subst h2; simp at h; exact hp.one_lt.ne' h.symm
      · have := hp.two_le
        rw [h2] at h
        nlinarith
  have hcard : (Finset.range p).card <
      ((Finset.range (Nat.sqrt p + 1)) ×ˢ (Finset.range (Nat.sqrt p + 1))).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, ← pow_two]
    exact Nat.lt_succ_sqrt' p
  have hmaps : Set.MapsTo (fun q : ℕ × ℕ => (q.1 + r * q.2) % p)
      ↑((Finset.range (Nat.sqrt p + 1)) ×ˢ (Finset.range (Nat.sqrt p + 1)))
      ↑(Finset.range p) := by
    intro q _
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hp.pos))
  obtain ⟨⟨u1, v1⟩, h1, ⟨u2, v2⟩, h2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_product, Finset.mem_range] at h1 h2
  have hmod : (p : ℤ) ∣ ((u2 + r * v2 : ℕ) : ℤ) - ((u1 + r * v1 : ℕ) : ℤ) := Nat.ModEq.dvd heq
  push_cast at hmod
  set X : ℤ := (u1 : ℤ) - u2 with hX
  set Y : ℤ := (v1 : ℤ) - v2 with hY
  have hlin : (p : ℤ) ∣ X + r * Y := by
    have e : X + r * Y = -(((u2 : ℤ) + r * v2) - ((u1 : ℤ) + r * v1)) := by rw [hX, hY]; ring
    rw [e, dvd_neg]
    exact hmod
  have hr' : (p : ℤ) ∣ (r : ℤ) ^ 2 + d := by exact_mod_cast hr
  have hq : (p : ℤ) ∣ X ^ 2 + d * Y ^ 2 := by
    have e : X ^ 2 + d * Y ^ 2 = (X + r * Y) * (X - r * Y) + ((r : ℤ) ^ 2 + d) * Y ^ 2 := by
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hlin _) (dvd_mul_of_dvd_left hr' _)
  refine ⟨X.natAbs, Y.natAbs, ?_, hsq _ (by omega), hsq _ (by omega), ?_⟩
  · by_contra hz
    apply hne
    simp only [Prod.mk.injEq]
    omega
  · have e : ((X.natAbs ^ 2 + d * Y.natAbs ^ 2 : ℕ) : ℤ) = X ^ 2 + d * Y ^ 2 := by
      push_cast
      rw [sq_abs, sq_abs]
    rw [← e] at hq
    exact Int.natCast_dvd_natCast.1 hq

/-- A prime is not a square. -/
theorem sq_ne_prime {p x : ℕ} (hp : p.Prime) : x ^ 2 ≠ p := by
  intro h
  have hz1 : x ∣ p := ⟨x, by rw [← h]; ring⟩
  rcases hp.eq_one_or_self_of_dvd x hz1 with h2 | h2
  · subst h2; simp at h; exact hp.one_lt.ne' h.symm
  · have := hp.two_le
    rw [h2] at h
    nlinarith

/-- A multiple `k * m` of a fixed `k > 1` is prime only if it equals `k`. -/
theorem eq_of_prime_mul {p k m : ℕ} (hp : p.Prime) (hk : 1 < k) (h : k * m = p) : p = k := by
  rcases hp.eq_one_or_self_of_dvd k ⟨m, h.symm⟩ with h2 | h2
  · omega
  · exact h2.symm

/-- Fermat and Euler: a prime `p ≡ 1, 3 (mod 8)` has the form `x^2 + 2 y^2`. -/
theorem rep_two {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = p := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 h8
  have hr : p ∣ c.val ^ 2 + 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := thue hp hr
  have hpos : 0 < x ^ 2 + 2 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk3 : k < 3 := by nlinarith
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x ^ 2 by omega)
    obtain ⟨x', rfl⟩ := hx2
    exact ⟨y, x', by nlinarith⟩

/-! ## Partitions -/

theorem mem_reps {n a b c : ℕ} :
    (a, b, c) ∈ threeSquareReps n ↔ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n := by
  simp only [threeSquareReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨h1, h2, h3⟩
    have hb : ∀ z, z ^ 2 ≤ n → z < n + 1 := by
      intro z hz
      have := Nat.le_self_pow (two_ne_zero) z
      omega
    exact ⟨⟨hb a (by omega), hb b (by omega), hb c (by omega)⟩, h1, h2, h3⟩

/-- Every way of writing `n` as a sum of three squares, sorted, is a partition. -/
theorem sort3 {n a b c : ℕ} (h : a ^ 2 + b ^ 2 + c ^ 2 = n) :
    ∃ x y z : ℕ, (x, y, z) ∈ threeSquareReps n ∧
      ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨ (x = b ∧ y = a ∧ z = c) ∨
        (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  all_goals first
    | exact ⟨a, b, c, mem_reps.2 ⟨by omega, by omega, by rw [← h]⟩, by simp⟩
    | exact ⟨a, c, b, mem_reps.2 ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨b, a, c, mem_reps.2 ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨b, c, a, mem_reps.2 ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨c, a, b, mem_reps.2 ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩
    | exact ⟨c, b, a, mem_reps.2 ⟨by omega, by omega, by rw [← h]; ring⟩, by simp⟩

theorem card_ne_one_of_two {n : ℕ} {s t : ℕ × ℕ × ℕ} (hs : s ∈ threeSquareReps n)
    (ht : t ∈ threeSquareReps n) (hst : s ≠ t) : (threeSquareReps n).card ≠ 1 := by
  intro h1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
  rw [hu, Finset.mem_singleton] at hs ht
  exact hst (hs.trans ht.symm)

/-- A partition with a zero part and a partition with three positive parts. -/
theorem card_ne_one_zero_pos {n a b u v w : ℕ} (h0 : a ^ 2 + b ^ 2 = n) (hu : 0 < u)
    (hv : 0 < v) (hw : 0 < w) (h : u ^ 2 + v ^ 2 + w ^ 2 = n) :
    (threeSquareReps n).card ≠ 1 := by
  obtain ⟨x, y, z, hm, hper⟩ := sort3 (n := n) (a := 0) (b := a) (c := b) (by rw [← h0]; ring)
  obtain ⟨x', y', z', hm', hper'⟩ := sort3 h
  refine card_ne_one_of_two hm hm' ?_
  have hs := (mem_reps.1 hm)
  have hs' := (mem_reps.1 hm')
  simp only [ne_eq, Prod.mk.injEq]
  omega

/-- A partition with two equal parts and a partition with three distinct parts. -/
theorem card_ne_one_eq_distinct {n c d u v w : ℕ} (h0 : c ^ 2 + 2 * d ^ 2 = n) (huv : u ≠ v)
    (hvw : v ≠ w) (huw : u ≠ w) (h : u ^ 2 + v ^ 2 + w ^ 2 = n) :
    (threeSquareReps n).card ≠ 1 := by
  obtain ⟨x, y, z, hm, hper⟩ := sort3 (n := n) (a := d) (b := d) (c := c) (by rw [← h0]; ring)
  obtain ⟨x', y', z', hm', hper'⟩ := sort3 h
  refine card_ne_one_of_two hm hm' ?_
  have hs := (mem_reps.1 hm)
  have hs' := (mem_reps.1 hm')
  simp only [ne_eq, Prod.mk.injEq]
  omega

theorem sq_mod_eight (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have h := Nat.mod_lt a (show 8 > 0 by norm_num)
  have e : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := Nat.pow_mod a 2 8
  rw [e]
  interval_cases (a % 8) <;> simp

/-- Legendre: no sum of three squares is `7 (mod 8)`. -/
theorem card_ne_one_seven {n : ℕ} (h7 : n % 8 = 7) : (threeSquareReps n).card ≠ 1 := by
  intro h1
  obtain ⟨⟨a, b, c⟩, hu⟩ := Finset.card_eq_one.1 h1
  have hm : (a, b, c) ∈ threeSquareReps n := by rw [hu]; exact Finset.mem_singleton_self _
  obtain ⟨-, -, hs⟩ := mem_reps.1 hm
  have := sq_mod_eight a
  have := sq_mod_eight b
  have := sq_mod_eight c
  omega

/-! ## The second partitions given by the binary forms -/

/-- `2 x^2 + 3 y^2 = (x + y)^2 + (x - y)^2 + y^2`, with three distinct positive parts. -/
theorem parts_of_23 {p x y : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (h11 : p ≠ 11) (h : 2 * x ^ 2 + 3 * y ^ 2 = p) :
    ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ u ^ 2 + v ^ 2 + w ^ 2 = p := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h2 (eq_of_prime_mul hp (m := x ^ 2) (by norm_num) (by rw [← h]; ring))
  have hx : x ≠ 0 := by
    rintro rfl
    exact h3 (eq_of_prime_mul hp (m := y ^ 2) (by norm_num) (by rw [← h]; ring))
  rcases le_total x y with hxy | hxy
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have he : e ≠ 0 := by
      rintro rfl
      exact h5 (eq_of_prime_mul hp (m := x ^ 2) (by norm_num) (by rw [← h]; ring))
    refine ⟨2 * x + e, e, x + e, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [← h]; ring
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have he : e ≠ 0 := by
      rintro rfl
      exact h5 (eq_of_prime_mul hp (m := y ^ 2) (by norm_num) (by rw [← h]; ring))
    have hey : e ≠ y := by
      rintro rfl
      exact h11 (eq_of_prime_mul hp (m := e ^ 2) (by norm_num) (by rw [← h]; ring))
    refine ⟨2 * y + e, e, y, by omega, by omega, by omega, by omega, hey, by omega, ?_⟩
    rw [← h]; ring

/-! ## The finite part -/

theorem reps_bound {n k : ℕ} (hk : n < k ^ 2) : threeSquareReps n =
    (Finset.range k ×ˢ Finset.range k ×ˢ Finset.range k).filter
      (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n) := by
  ext ⟨a, b, c⟩
  rw [mem_reps]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hb : ∀ z, z ^ 2 ≤ n → z < k := by
      intro z hz
      by_contra hc
      have := Nat.pow_le_pow_left (not_lt.1 hc) 2
      omega
    exact ⟨⟨hb a (by omega), hb b (by omega), hb c (by omega)⟩, h1, h2, h3⟩
  · rintro ⟨-, h⟩
    exact h

/-- The ten listed primes have exactly one partition. -/
theorem card_listed {p : ℕ}
    (hl : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 19 ∨ p = 37 ∨ p = 43 ∨ p = 67 ∨
      p = 163) : (threeSquareReps p).card = 1 := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [reps_bound (k := 2) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 2) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 3) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 4) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 4) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 5) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 7) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 7) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 9) (by norm_num)]; decide +kernel
  · rw [reps_bound (k := 13) (by norm_num)]; decide +kernel

/-! ## Every other prime has no partition or at least two -/

theorem mod120 (p k : ℕ) (hk : k ∣ 120) : p % 120 % k = p % k := Nat.mod_mod_of_dvd p hk

theorem cls3 : ∀ q ∈ Finset.range 120, q % 8 = 3 → q % 3 = 1 → q % 5 ≠ 0 →
    q % 40 = 11 ∨ q % 40 = 19 ∨ q = 43 ∨ q = 67 := by
  decide +kernel

theorem cls5 : ∀ q ∈ Finset.range 120, q % 8 = 5 → q % 3 = 1 → q % 5 ≠ 0 →
    q % 20 = 1 ∨ q % 20 = 9 ∨ q = 13 ∨ q = 37 := by
  decide +kernel

theorem card_ne_one (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {p : ℕ} (hp : p.Prime)
    (hl : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 19 ∧ p ≠ 37 ∧ p ≠ 43 ∧ p ≠ 67 ∧
      p ≠ 163) : (threeSquareReps p).card ≠ 1 := by
  obtain ⟨n2, n3, n5, n11, n13, n19, n37, n43, n67, n163⟩ := hl
  have := Fact.mk hp
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two n2)
  have hm3 : p % 3 ≠ 0 := by
    intro h
    exact n3 (eq_of_prime_mul hp (by norm_num) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)))
  have hm5 : p % 5 ≠ 0 := by
    intro h
    exact n5 (eq_of_prime_mul hp (by norm_num) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)))
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h8 | h8 | h8 | h8
  · -- `p ≡ 1 (mod 8)`: `(0, a, b)` and `(d, d, c)`
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    obtain ⟨c, d, hcd⟩ := rep_two hp (Or.inl h8)
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · exact absurd (by simpa using hcd) (sq_ne_prime (x := c) hp)
      · exact h
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · exact absurd (eq_of_prime_mul hp (m := d ^ 2) (by norm_num) (by rw [← hcd]; ring)) n2
      · exact h
    exact card_ne_one_zero_pos hab hd hd hc (by rw [← hcd]; ring)
  · -- `p ≡ 3 (mod 8)`: `(d, d, c)` and three distinct parts
    obtain ⟨c, d, hcd⟩ := rep_two hp (Or.inr h8)
    have key : ∃ u v w : ℕ, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ u ^ 2 + v ^ 2 + w ^ 2 = p := by
      by_cases h24 : p % 3 = 2
      · obtain ⟨x, y, hxy⟩ := h3 p hp (by omega)
        obtain ⟨u, v, w, -, -, -, huv, hvw, huw, hs⟩ := parts_of_23 hp n2 n3 n5 n11 hxy
        exact ⟨u, v, w, huv, hvw, huw, hs⟩
      · have h40 : p % 40 = 11 ∨ p % 40 = 19 ∨ p % 120 = 43 ∨ p % 120 = 67 := by
          have := cls3 (p % 120) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (by rw [mod120 p 8 (by norm_num)]; exact h8)
            (by rw [mod120 p 3 (by norm_num)]; omega) (by rw [mod120 p 5 (by norm_num)]; exact hm5)
          rw [mod120 p 40 (by norm_num)] at this
          exact this
        rcases h40 with h40 | h40 | h40 | h40
        · obtain ⟨x, y, hxy⟩ := h2 p hp (by omega)
          have hy : y ≠ 0 := by
            rintro rfl
            exact sq_ne_prime (x := x) hp (by simpa using hxy)
          have hxy1 : x ≠ y := by
            rintro rfl
            exact n11 (eq_of_prime_mul hp (m := x ^ 2) (by norm_num) (by rw [← hxy]; ring))
          have hxy3 : x ≠ 3 * y := by
            rintro rfl
            exact n19 (eq_of_prime_mul hp (m := y ^ 2) (by norm_num) (by rw [← hxy]; ring))
          exact ⟨y, 3 * y, x, by omega, by omega, fun h => hxy1 h.symm, by rw [← hxy]; ring⟩
        · obtain ⟨x, y, hxy⟩ := h2 p hp (by omega)
          have hy : y ≠ 0 := by
            rintro rfl
            exact sq_ne_prime (x := x) hp (by simpa using hxy)
          have hxy1 : x ≠ y := by
            rintro rfl
            exact n11 (eq_of_prime_mul hp (m := x ^ 2) (by norm_num) (by rw [← hxy]; ring))
          have hxy3 : x ≠ 3 * y := by
            rintro rfl
            exact n19 (eq_of_prime_mul hp (m := y ^ 2) (by norm_num) (by rw [← hxy]; ring))
          exact ⟨y, 3 * y, x, by omega, by omega, fun h => hxy1 h.symm, by rw [← hxy]; ring⟩
        all_goals
          by_cases hbig : 163 < p
          · obtain ⟨a, b, c, ha, hab, hbc, hs⟩ := h4 p hp (by omega) hbig
            exact ⟨a, b, c, by omega, by omega, by omega, hs⟩
          · exfalso
            omega
    obtain ⟨u, v, w, huv, hvw, huw, hs⟩ := key
    exact card_ne_one_eq_distinct hcd huv hvw huw hs
  · -- `p ≡ 5 (mod 8)`: `(0, a, b)` and three positive parts
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have key : ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u ^ 2 + v ^ 2 + w ^ 2 = p := by
      by_cases h24 : p % 3 = 2
      · obtain ⟨x, y, hxy⟩ := h3 p hp (by omega)
        obtain ⟨u, v, w, hu, hv, hw, -, -, -, hs⟩ := parts_of_23 hp n2 n3 n5 n11 hxy
        exact ⟨u, v, w, hu, hv, hw, hs⟩
      · have h40 : p % 20 = 1 ∨ p % 20 = 9 ∨ p % 120 = 13 ∨ p % 120 = 37 := by
          have := cls5 (p % 120) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (by rw [mod120 p 8 (by norm_num)]; exact h8)
            (by rw [mod120 p 3 (by norm_num)]; omega) (by rw [mod120 p 5 (by norm_num)]; exact hm5)
          rw [mod120 p 20 (by norm_num)] at this
          exact this
        rcases h40 with h40 | h40 | h40 | h40
        · obtain ⟨x, y, hxy⟩ := h1 p hp (Or.inl h40)
          have hy : y ≠ 0 := by
            rintro rfl
            exact sq_ne_prime (x := x) hp (by simpa using hxy)
          have hx : x ≠ 0 := by
            rintro rfl
            exact n5 (eq_of_prime_mul hp (m := y ^ 2) (by norm_num) (by rw [← hxy]; ring))
          exact ⟨y, 2 * y, x, by omega, by omega, by omega, by rw [← hxy]; ring⟩
        · obtain ⟨x, y, hxy⟩ := h1 p hp (Or.inr h40)
          have hy : y ≠ 0 := by
            rintro rfl
            exact sq_ne_prime (x := x) hp (by simpa using hxy)
          have hx : x ≠ 0 := by
            rintro rfl
            exact n5 (eq_of_prime_mul hp (m := y ^ 2) (by norm_num) (by rw [← hxy]; ring))
          exact ⟨y, 2 * y, x, by omega, by omega, by omega, by rw [← hxy]; ring⟩
        all_goals
          by_cases hbig : 163 < p
          · obtain ⟨a, b, c, ha, hab, hbc, hs⟩ := h4 p hp (by omega) hbig
            exact ⟨a, b, c, ha, by omega, by omega, hs⟩
          · -- the primes `13, 37, 157` below the bound (`133 = 7 * 19`)
            have hsmall : p = 133 ∨ p = 157 := by omega
            rcases hsmall with rfl | rfl
            · exact absurd hp (by norm_num)
            · exact ⟨2, 3, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
    obtain ⟨u, v, w, hu, hv, hw, hs⟩ := key
    exact card_ne_one_zero_pos hab hu hv hw hs
  · exact card_ne_one_seven h8

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a287164.main := by
  intro h1 h2 h3 h4
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hcard⟩
    by_contra hne
    simp only [not_or] at hne
    exact card_ne_one h1 h2 h3 h4 hp hne hcard
  · intro hl
    refine ⟨?_, card_listed hl⟩
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a287164_R1
