import OMAStatements.S_oeis_a214786

/-!
# Primality for the union of two Fibonacci first-hit classes

Art DuPre's A214786 is the union of A214784 and A214785. The first
nonnegative index j with n dividing F_j + 3 must be n - 5 or n + 5.
The catalog expresses the assertion using an integer equality for j + 1.
The connection to its infimum convention, including n ≤ 4, is checked below.

The minus branch is @alireza-karimi's proof from PR #109350.
The plus branch is @jh005479-sudo's proof from PR #145951, which
adapts Fibonacci period arguments by @thehalvo in PR #142925.
The catalog statement is by Sudharsan Rajendiran (PR #58089).
Source: https://oeis.org/A214786 .
-/

namespace A214786

def S (n : ℕ) : Set ℕ := {k : ℕ | 1≤k ∧ n ∣ Nat.fib (k-1)+3}

end A214786

namespace Proof_S_oeis_a214784

open QuadraticAlgebra

private abbrev FibAlgebra (R : Type*) [One R] := QuadraticAlgebra R (1 : R) 1

private def root (R : Type*) [One R] [Zero R] : FibAlgebra R := omega

private def coeffMap {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    FibAlgebra R →+* FibAlgebra S where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] private lemma coeffMap_re {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : FibAlgebra R) : (coeffMap f x).re = f x.re := rfl

@[simp] private lemma coeffMap_im {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : FibAlgebra R) : (coeffMap f x).im = f x.im := rfl

@[simp] private lemma coeffMap_root {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) : coeffMap f (root R) = root S := by ext <;> simp [root]

private lemma root_sq (R : Type*) [CommRing R] : root R ^ 2 = root R + 1 := by
  ext <;> simp [root, pow_two]

private def rootUnit (R : Type*) [CommRing R] : (FibAlgebra R)ˣ where
  val := root R
  inv := root R - 1
  val_inv := by rw [mul_sub, mul_one, ← pow_two, root_sq, add_sub_cancel_left]
  inv_val := by rw [mul_comm, mul_sub, mul_one, ← pow_two, root_sq, add_sub_cancel_left]

@[simp] private lemma rootUnit_coe (R : Type*) [CommRing R] :
    ↑(rootUnit R) = root R := rfl

private lemma root_pow_im (R : Type*) [CommRing R] (j : ℕ) :
    (root R ^ j).im = (Nat.fib j : R) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [root]
  | more j h₀ h₁ =>
    rw [pow_add, root_sq, mul_add, ← pow_succ, mul_one, im_add, h₀, h₁, Nat.fib_add_two]
    push_cast
    ac_rfl

private lemma root_pow_norm (R : Type*) [CommRing R] (j : ℕ) :
    (root R ^ j).norm = (-1 : R) ^ j := by
  rw [map_pow]
  congr 1
  simp [norm_def, root]

private lemma cast_hit {n j : ℕ} : n ∣ Nat.fib j + 3 ↔ (root (ZMod n) ^ j).im = -3 := by
  rw [root_pow_im, ← add_eq_zero_iff_eq_neg]
  change n ∣ Nat.fib j + 3 ↔ (Nat.fib j : ZMod n) + ((3 : ℕ) : ZMod n) = 0
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private lemma root_lift {p k : ℕ} {x y : FibAlgebra ℤ}
    (h : coeffMap (Int.castRingHom (ZMod p)) x = coeffMap (Int.castRingHom (ZMod p)) y) :
    coeffMap (Int.castRingHom (ZMod (p ^ (k + 1)))) (x ^ p ^ k) =
      coeffMap (Int.castRingHom (ZMod (p ^ (k + 1)))) (y ^ p ^ k) := by
  have hp : (p : FibAlgebra ℤ) ∣ x - y := by
    have h₁ := congrArg QuadraticAlgebra.re h
    have h₂ := congrArg QuadraticAlgebra.im h
    simp only [coeffMap_re, coeffMap_im, Int.coe_castRingHom] at h₁ h₂
    have dvd (a b : ℤ) (he : (a : ZMod p) = b) : (p : ℤ) ∣ a - b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, he, sub_self])
    replace h₁ := dvd _ _ h₁
    replace h₂ := dvd _ _ h₂
    obtain ⟨d₁, hd₁⟩ := h₁
    obtain ⟨d₂, hd₂⟩ := h₂
    refine ⟨⟨d₁, d₂⟩, ?_⟩
    ext <;> simp [hd₁, hd₂]
  obtain ⟨z, hz⟩ := dvd_sub_pow_of_dvd_sub hp k
  have he := congrArg (coeffMap (Int.castRingHom (ZMod (p ^ (k + 1))))) hz
  simpa only [map_sub, map_mul, map_natCast, ← Nat.cast_pow, map_pow,
    show ((p ^ (k + 1) : ℕ) : FibAlgebra (ZMod (p ^ (k + 1)))) = 0 from
      QuadraticAlgebra.ext (ZMod.natCast_self _) rfl, zero_mul, sub_eq_zero] using he

private lemma root_prime {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    root (ZMod p) ^ (p - 1) = 1 ∨ root (ZMod p) ^ (p + 1) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let w := root (ZMod p)
  let d : FibAlgebra (ZMod p) := w + w - 1
  let f : ZMod p →+* FibAlgebra (ZMod p) := algebraMap _ _
  let : CharP (FibAlgebra (ZMod p)) p := charP_of_injective_ringHom (f := f) (fun _ _ h ↦ algebraMap_inj.mp h) p
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two h₂
  have hpos := hp.pos
  have hp' : 2 * ((p - 1) / 2) + 1 = p := by omega
  have hd : d ^ 2 = f 5 := by
    ext <;> simp [d, w, f, pow_two, root] <;> ring
  have hn : (5 : ZMod p) ≠ 0 := by
    intro hc
    have h : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).1 hc
    exact h₅ ((Nat.dvd_prime (by decide : Nat.Prime 5)).1 h |>.resolve_left hp.ne_one)
  have hf : ((5 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  have hd' : d ^ p = d * f ((5 : ZMod p) ^ ((p - 1) / 2)) := by
    calc
      d ^ p = d ^ (2 * ((p - 1) / 2) + 1) := congrArg (d ^ ·) hp'.symm
      _ = _ := by rw [pow_add, pow_mul, hd, pow_one, map_pow, mul_comm]
  have hassoc : d ^ p = w ^ p + w ^ p - 1 := by
    dsimp [d]
    rw [sub_pow_char (p := p), add_pow_char (p := p), one_pow]
  have ht : IsUnit (2 : FibAlgebra (ZMod p)) := by
    have h : (2 : ZMod p) ≠ 0 := by
      intro hc
      have hh := (ZMod.natCast_eq_zero_iff 2 p).1 hc
      exact h₂ ((Nat.dvd_prime Nat.prime_two).1 hh |>.resolve_left hp.ne_one)
    exact (isUnit_iff_ne_zero.2 h).map f
  rcases sq_eq_one_iff.mp hf with hs | hs
  · rw [hs, map_one, mul_one, hassoc] at hd'
    have hw : w ^ p = w := ht.mul_left_cancel (by
      rw [two_mul, two_mul]
      dsimp [d] at hd'
      linear_combination hd')
    left
    have he : w ^ (p - 1) * w = 1 * w := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, hw, one_mul]
    exact (rootUnit (ZMod p)).isUnit.mul_right_cancel he
  · rw [hs, map_neg, map_one, mul_neg, mul_one, hassoc] at hd'
    have hw : w ^ p = 1 - w := ht.mul_left_cancel (by
      rw [two_mul, two_mul]
      dsimp [d] at hd'
      linear_combination hd')
    right
    change w ^ (p + 1) = -1
    rw [pow_succ, hw, sub_mul, one_mul, ← pow_two, show w ^ 2 = w + 1 from root_sq _]
    ring


private abbrev X (n : ℕ) := root (ZMod n)

private def Hits (n j : ℕ) := n ∣ Nat.fib j + 3

private def Period (n t : ℕ) := X n ^ t = 1

private lemma period_dvd {n t s : ℕ} (h : Period n t) (ht : t ∣ s) : Period n s :=
  orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one h) ht)

private lemma period_divisor {m n t : ℕ} (h : Period n t) (hm : m ∣ n) : Period m t := by
  simpa [Period] using congrArg (coeffMap (ZMod.castHom hm (ZMod m))) h

private lemma period_coprime_mul {m n t : ℕ} (hc : m.Coprime n)
    (hm : Period m t) (hn : Period n t) : Period (m * n) t := by
  have hr (k : ℕ) : (X k ^ t).re = (↑((root ℤ ^ t).re) : ZMod k) := by
    simp only [← coeffMap_root (Int.castRingHom (ZMod k)), ← map_pow, coeffMap_re,
      Int.coe_castRingHom]
  have hi (k : ℕ) : (X k ^ t).im = (↑((root ℤ ^ t).im) : ZMod k) := by
    simp only [← coeffMap_root (Int.castRingHom (ZMod k)), ← map_pow, coeffMap_im,
      Int.coe_castRingHom]
  have combine (a b : ℤ) (ha : (a : ZMod m) = b) (hb : (a : ZMod n) = b) :
      (a : ZMod (m * n)) = b := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at ha hb ⊢
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd ha hb
  have rm := congrArg QuadraticAlgebra.re hm
  have rn := congrArg QuadraticAlgebra.re hn
  have im := congrArg QuadraticAlgebra.im hm
  have inn := congrArg QuadraticAlgebra.im hn
  change (X (m * n)) ^ t = 1
  ext
  · rw [hr, re_one]
    exact_mod_cast combine _ 1 (by simpa [hr, re_one] using rm) (by simpa [hr, re_one] using rn)
  · rw [hi, im_one]
    exact_mod_cast combine _ 0 (by simpa [hi, im_one] using im) (by simpa [hi, im_one] using inn)

private lemma root_pow_cancel {R : Type*} [CommRing R] {a b : FibAlgebra R} (j : ℕ)
    (h : a * root R ^ j = b * root R ^ j) : a = b :=
  ((rootUnit R).isUnit.pow j).mul_right_cancel h

private lemma root_reflect {n t j : ℕ} (ht : Period n t) (hj : j ≤ t) :
    (X n ^ (t - j)).im = -((-1 : ZMod n) ^ j * (X n ^ j).im) := by
  have h : X n ^ (t - j) = algebraMap _ _ ((-1 : ZMod n) ^ j) * star (X n ^ j) := by
    apply root_pow_cancel j
    rw [← pow_add, Nat.sub_add_cancel hj, ht, mul_assoc, mul_comm (star _) (_ ^ j),
      ← algebraMap_norm_eq_mul_star, root_pow_norm, ← map_mul, ← pow_add, ← two_mul, pow_mul,
      show (-1 : ZMod n) ^ 2 = 1 by ring, one_pow, map_one]
  rw [h]
  rw [← C_eq_algebraMap, im_mul, re_C, im_C, im_star]
  ring

private lemma hit_of_period {n t j : ℕ} (ht : Period n t) : Hits n (j + t) ↔ Hits n j := by
  change X n ^ t = 1 at ht
  simp only [Hits, cast_hit, pow_add, ht, mul_one]

private lemma least_index {n : ℕ} (hn : 5 ≤ n)
    (h : IsLeast (A214786.S n) (n - 4)) :
    Hits n (n - 5) ∧ ∀ j < n - 5, ¬ Hits n j := by
  refine ⟨by simpa [Hits, Nat.sub_sub] using h.1.2, ?_⟩
  intro j hj hh
  have hl : n - 4 ≤ j + 1 := h.2 (show 1 ≤ j + 1 ∧ n ∣ Nat.fib (j + 1 - 1) + 3 by
    simpa [Hits] using hh)
  omega

private lemma period_ge_four {n t : ℕ} (hn : 4 < n) (ht : 0 < t) (h : Period n t) : 4 ≤ t := by
  by_contra! hbad
  have hi := congrArg QuadraticAlgebra.im h
  change (X n ^ t).im = (1 : FibAlgebra (ZMod n)).im at hi
  rw [root_pow_im, im_one, ZMod.natCast_eq_zero_iff] at hi
  have hsmall : Nat.fib t ≤ 2 := by interval_cases t <;> norm_num [Nat.fib_add_two]
  have hpos := Nat.fib_pos.mpr ht
  exact (not_le_of_gt hn) ((Nat.le_of_dvd hpos hi).trans (hsmall.trans (by decide)))

private lemma long_period {n : ℕ} (hn : 5 ≤ n) (hl : ∀ j < n - 5, ¬ Hits n j)
    {t : ℕ} (ht : 0 < t) (hp : Period n t) : n - 1 ≤ t := by
  have ht₄ := period_ge_four (by omega : 4 < n) ht hp
  by_contra! hs
  apply hl (t - 4) (by omega)
  rw [Hits, cast_hit, root_reflect hp ht₄, root_pow_im]
  norm_num [Nat.fib_add_two]

private lemma long_period_even {n : ℕ} (hn : 6 < n) (he : Even n)
    (hh : Hits n (n - 5)) (hl : ∀ j < n - 5, ¬ Hits n j)
    {t : ℕ} (ht : 0 < t) (hp : Period n t) : 2 * (n - 5) ≤ t := by
  by_contra! hs
  by_cases hle : t ≤ n - 5
  · apply hl (n - 5 - t) (by omega)
    apply (hit_of_period hp).1
    rwa [Nat.sub_add_cancel hle]
  · apply hl (t - (n - 5)) (by omega)
    have ho : Odd (n - 5) := by
      obtain ⟨a, ha⟩ := he
      exact ⟨a - 3, by omega⟩
    change n ∣ Nat.fib (t - (n - 5)) + 3
    rw [cast_hit, root_reflect (j := n - 5) hp (by omega), ho.neg_one_pow, neg_one_mul, neg_neg]
    exact cast_hit.mp hh

private lemma root_prime_pow {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    X (p ^ (k + 1)) ^ (p ^ k * (p - 1)) = 1 ∨
      X (p ^ (k + 1)) ^ (p ^ k * (p + 1)) = -1 := by
  rcases root_prime hp h₂ h₅ with h | h
  · left
    have hl := root_lift (p := p) (k := k) (x := root ℤ ^ (p - 1)) (y := 1) (by simpa using h)
    simpa [pow_mul, mul_comm (p ^ k)] using hl
  · right
    have hl := root_lift (p := p) (k := k) (x := root ℤ ^ (p + 1)) (y := -1) (by simpa using h)
    simpa [pow_mul, mul_comm (p ^ k), ((hp.odd_of_ne_two h₂).pow).neg_one_pow] using hl

private lemma period_even {n t : ℕ} (hn : 2 < n) (h : Period n t) : Even t := by
  have hn' : (-1 : ZMod n) ≠ 1 := by
    intro he
    have hz : (2 : ZMod n) = 0 := by linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 n).mp hz
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hh := congrArg QuadraticAlgebra.norm h
  change (X n ^ t).norm = (1 : FibAlgebra (ZMod n)).norm at hh
  rw [root_pow_norm, QuadraticAlgebra.norm_one] at hh
  refine (Nat.even_or_odd t).resolve_right (fun ho ↦ hn' ?_)
  simpa only [ho.neg_one_pow] using hh


private lemma signed_root_power {n j : ℕ} (hj : Even j) (h : Hits n j) :
    ((X n ^ j).re - 5) * ((X n ^ j).re + 2) = 0 := by
  have hi := cast_hit.mp h
  have hn := root_pow_norm (ZMod n) j
  rw [hj.neg_one_pow, norm_def, hi] at hn
  linear_combination hn

private lemma hit_root_choice {n j : ℕ} (h : Hits n j)
    (hs : (X n ^ j).re = 5 ∨ (X n ^ j).re = -2) (hj₄ : 4 ≤ j) :
    Period n (j + 4) ∨ X n ^ (j - 4) = -1 := by
  have hi := cast_hit.mp h
  have hx : X n ^ 4 = (⟨2, 3⟩ : FibAlgebra (ZMod n)) := by
    ext <;> norm_num [root, pow_succ, re_one, im_one]
  rcases hs with hs | hs
  · left
    change X n ^ (j + 4) = 1
    rw [pow_add, hx]
    ext <;> simp [hs, hi, re_one, im_one] <;> ring
  · right
    apply root_pow_cancel 4
    rw [← pow_add, Nat.sub_add_cancel hj₄, hx]
    ext <;> simp [hs, hi, re_one, im_one]

private lemma hit_choice {p k j : ℕ} (hp : p.Prime) (h₇ : p ≠ 7) (hj : Even j)
    (h : Hits (p ^ (k + 1)) j) (hj₄ : 4 ≤ j) :
    Period (p ^ (k + 1)) (j + 4) ∨ X (p ^ (k + 1)) ^ (j - 4) = -1 := by
  let r := (root ℤ ^ j).re
  have hr : (X (p ^ (k + 1)) ^ j).re = (r : ZMod (p ^ (k + 1))) := by
    simp only [r, ← coeffMap_root (Int.castRingHom (ZMod (p ^ (k + 1)))),
      ← map_pow, coeffMap_re, Int.coe_castRingHom]
  have hd := signed_root_power hj h
  rw [hr] at hd
  have hd' : (p : ℤ) ^ (k + 1) ∣ (r - 5) * (r + 2) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((r - 5) * (r + 2)) (p ^ (k + 1))).mp
      (by push_cast; exact hd)
  apply hit_root_choice h _ hj₄
  rw [hr]
  have cop (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) : IsCoprime ((p : ℤ) ^ (k + 1)) a := by
    have hp' : Nat.Coprime p a.natAbs := hp.coprime_iff_not_dvd.mpr (by
      intro h; exact ha (Int.natCast_dvd.mpr h))
    exact ((Int.isCoprime_iff_nat_coprime).2 (by simpa using hp')).pow_left
  by_cases ha : (p : ℤ) ∣ r - 5
  · left
    have hb : ¬ (p : ℤ) ∣ r + 2 := by
      intro hb
      have hh : (p : ℤ) ∣ (7 : ℤ) := by simpa only [show r + 2 - (r - 5) = 7 by ring] using dvd_sub hb ha
      exact h₇ (((Nat.dvd_prime (by decide : Nat.Prime 7)).mp (by exact_mod_cast hh)).resolve_left hp.ne_one)
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd (r - 5) (p ^ (k + 1))).2
      (by exact_mod_cast (cop _ hb).dvd_of_dvd_mul_right hd')
    push_cast at hf
    exact sub_eq_zero.mp hf
  · right
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd (r + 2) (p ^ (k + 1))).2
      (by exact_mod_cast (cop _ ha).dvd_of_dvd_mul_left hd')
    push_cast at hf
    exact eq_neg_of_add_eq_zero_left hf


private lemma neg_one_ne_one_zmod (n : ℕ) (hn : 2 < n) : (-1 : FibAlgebra (ZMod n)) ≠ 1 := by
  intro h
  have h' := congrArg QuadraticAlgebra.re h
  simp only [re_neg, re_one] at h'
  have hz : (2 : ZMod n) = 0 := by linear_combination -h'
  have hd := (ZMod.natCast_eq_zero_iff 2 n).mp hz
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hd)

private lemma neg_period {n t : ℕ} (h : X n ^ t = -1) : Period n (2 * t) := by
  change X n ^ (2 * t) = 1
  rw [mul_comm, pow_mul, h]
  ring

private structure Clock (p k : ℕ) where
  size : ℕ
  pos : 0 < size
  shape :
    (orderOf (X (p ^ (k + 1))) = 2 * size ∧
      2 * size ∣ p ^ k * (p - 1)) ∨
    (orderOf (X (p ^ (k + 1))) = 4 * size ∧
      4 * size ∣ 2 * (p ^ k * (p + 1)) ∧
      ¬ (4 * size ∣ p ^ k * (p + 1)))

private lemma get_clock {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5) :
    Nonempty (Clock p k) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk : 2 < p ^ (k + 1) := by
    have := Nat.le_self_pow (by omega : k + 1 ≠ 0) p
    omega
  let t := orderOf (X (p ^ (k + 1)))
  have ht : Period (p ^ (k + 1)) t := pow_orderOf_eq_one _
  obtain ⟨a, ha⟩ := period_even hpk ht
  have ha' : t = 2 * a := by omega
  have ha₁ : 0 < p ^ k := pow_pos hp.pos _
  rcases root_prime_pow (k := k) hp h₂ h₅ with hs | hi
  · have hd : t ∣ p ^ k * (p - 1) := orderOf_dvd_of_pow_eq_one hs
    have hne : t ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at hd
      exact (mul_ne_zero ha₁.ne' (by omega)) hd
    exact ⟨⟨a, by omega, Or.inl ⟨ha', ha' ▸ hd⟩⟩⟩
  · have hd : t ∣ 2 * (p ^ k * (p + 1)) := orderOf_dvd_of_pow_eq_one (neg_period hi)
    have hnd : ¬ t ∣ p ^ k * (p + 1) := by
      intro h
      exact neg_one_ne_one_zmod _ hpk (hi.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨b, hb⟩ := hd
    have hodd : Odd b := by
      refine (Nat.even_or_odd b).resolve_left ?_
      rintro ⟨c, rfl⟩
      exact hnd ⟨c, by nlinarith⟩
    have he : Even (p + 1) := by
      obtain ⟨c, hc⟩ := hp.odd_of_ne_two h₂
      exact ⟨c + 1, by omega⟩
    have hfour : 4 ∣ t := by
      apply ((Nat.coprime_two_left.mpr hodd).pow_left (n := 2)).dvd_of_dvd_mul_right
      change 4 ∣ t * b
      rw [← hb]
      obtain ⟨c, hc⟩ := he
      exact ⟨p ^ k * c, by rw [hc]; ring⟩
    obtain ⟨u, hu⟩ := hfour
    have hne : t ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hb
      exact (show 0 < 2 * (p ^ k * (p + 1)) by positivity).ne' hb
    exact ⟨⟨u, by omega, Or.inr ⟨hu, hu ▸ ⟨b, hb⟩, hu ▸ hnd⟩⟩⟩

private lemma Clock.period {p k : ℕ} (c : Clock p k) : Period (p ^ (k + 1)) (4 * c.size) := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rcases c.shape with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact ⟨2, by ring⟩
  · rw [h]

private lemma Clock.bound {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c : Clock p k) :
    2 * c.size ≤ p ^ k * (p + 1) := by
  rcases c.shape with ⟨_, h⟩ | ⟨_, h, _⟩
  · exact (Nat.le_of_dvd (mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)) h).trans
      (Nat.mul_le_mul_left _ (by omega))
  · have := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp.pos _) (by omega))) h
    omega

private lemma Clock.bound_three {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (c : Clock p k) :
    3 * c.size ≤ 2 * p ^ (k + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h := Nat.mul_le_mul_left (p ^ k) (show 3 * (p + 1) ≤ 4 * p by omega)
  rw [pow_succ]
  nlinarith [c.bound hp h₂]

private lemma Clock.bound_seven {p k : ℕ} (hp : p.Prime) (h₇ : 7 ≤ p) (c : Clock p k) :
    7 * c.size ≤ 4 * p ^ (k + 1) := by
  have h := Nat.mul_le_mul_left (p ^ k) (show 7 * (p + 1) ≤ 8 * p by omega)
  rw [pow_succ]
  nlinarith [c.bound hp (by omega)]

private lemma period_cert {n t : ℕ} (ht : 0 < t)
    (hr : Nat.fastFib (t - 1) % n = 1 % n) (hi : Nat.fastFib t % n = 0 % n) :
    Period n t := by
  change X n ^ t = 1
  have hre : (X n ^ t).re = (Nat.fib (t - 1) : ZMod n) := by
    calc
      (X n ^ t).re = (X n ^ (t - 1 + 1)).re := by rw [Nat.sub_add_cancel ht]
      _ = _ := by
        rw [pow_succ, re_mul]
        simp only [show (X n).re = 0 from rfl, show (X n).im = 1 from rfl,
          mul_zero, mul_one, one_mul, zero_add, root_pow_im]
  ext
  · rw [hre, re_one]
    simpa using (ZMod.natCast_eq_natCast_iff' (Nat.fib (t - 1)) 1 n).2 (by simpa only [Nat.fastFib_eq] using hr)
  · rw [root_pow_im, im_one]
    simpa using (ZMod.natCast_eq_natCast_iff' (Nat.fib t) 0 n).2 (by simpa only [Nat.fastFib_eq] using hi)

private lemma rem_hit {n j t : ℕ} (hp : Period n t) : Hits n j ↔ Hits n (j % t) := by
  have hp' : Period n (t * (j / t)) := period_dvd hp (dvd_mul_right _ _)
  have he := hit_of_period (j := j % t) hp'
  simpa only [Nat.mod_add_div] using he

private def reduceCoeffs (n : ℕ) (a : FibAlgebra ℕ) : FibAlgebra ℕ :=
  ⟨a.re % n, a.im % n⟩

@[simp] private lemma coeffMap_reduceCoeffs (n : ℕ) (a : FibAlgebra ℕ) :
    coeffMap (Nat.castRingHom (ZMod n)) (reduceCoeffs n a) =
      coeffMap (Nat.castRingHom (ZMod n)) a := by
  ext <;> simp [reduceCoeffs, ZMod.natCast_mod]

private def fibResidues (n j : ℕ) : FibAlgebra ℕ :=
  Nat.binaryRec (reduceCoeffs n (1 : FibAlgebra ℕ)) (fun b _ a =>
    reduceCoeffs n (if b then a * a * root ℕ else a * a)) j

private lemma fibResidues_correct (n j : ℕ) :
    coeffMap (Nat.castRingHom (ZMod n)) (fibResidues n j) = X n ^ j := by
  induction j using Nat.binaryRec with
  | zero => simp [fibResidues]
  | bit b j ih =>
    have he : fibResidues n (Nat.bit b j) =
        reduceCoeffs n (if b then fibResidues n j * fibResidues n j * root ℕ
          else fibResidues n j * fibResidues n j) := by
      rw [fibResidues, Nat.binaryRec_eq]
      · rfl
      · left
        ext <;> simp [reduceCoeffs, re_one, im_one, Nat.mod_mul_mod]
    rw [he, coeffMap_reduceCoeffs]
    cases b <;> simp [Nat.bit, map_mul, ih, pow_add, two_mul]

private def fastHits (n j : ℕ) : Prop := n ∣ (fibResidues n j).im + 3

private instance fastHitsDecidable (n j : ℕ) : Decidable (fastHits n j) :=
  inferInstanceAs (Decidable (n ∣ (fibResidues n j).im + 3))

private lemma fastHits_iff {n j : ℕ} : fastHits n j ↔ Hits n j := by
  have h := congrArg QuadraticAlgebra.im (fibResidues_correct n j)
  rw [coeffMap_im, Nat.coe_castRingHom, root_pow_im] at h
  change n ∣ (fibResidues n j).im + 3 ↔ n ∣ Nat.fib j + 3
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, h]

private def earlier (n : ℕ) : ℕ :=
  if n = 49 then 12 else if n = 148 then 67 else if n = 897 then 220 else 0

private def checkSmall (n : ℕ) : Bool :=
  decide (n < 5) || !decide (fastHits n (n - 5)) ||
    decide n.Prime || (decide (earlier n < n - 5) && decide (fastHits n (earlier n)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma finite_block (b : ℕ) (hb : b < 5) :
    (List.range 50).all (fun i ↦ checkSmall (50 * b + i)) = true := by
  interval_cases b <;> rfl

private lemma checkSmall_sound {n : ℕ} (h : checkSmall n = true) (h₅ : 5 ≤ n)
    (hh : Hits n (n - 5)) (hl : ∀ j < n - 5, ¬ Hits n j) : n.Prime := by
  have hc : n < 5 ∨ ¬ Hits n (n - 5) ∨ n.Prime ∨
      (earlier n < n - 5 ∧ Hits n (earlier n)) := by
    simpa [checkSmall, fastHits_iff, or_assoc] using h
  rcases hc with h | h | h | ⟨hj, hf⟩
  · omega
  · exact (h hh).elim
  · exact h
  · exact (hl _ hj hf).elim

private lemma finite_case {n : ℕ} (hn : n < 250) (h₅ : 5 ≤ n)
    (hh : Hits n (n - 5)) (hl : ∀ j < n - 5, ¬ Hits n j) : n.Prime := by
  apply checkSmall_sound _ h₅ hh hl
  have h := List.all_eq_true.mp (finite_block (n / 50) (by omega))
    (n % 50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [Nat.mod_add_div, Nat.add_comm (50 * (n / 50))] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma small_product_check {a b : ℕ} (ha : a < 50) (hb : b = 9 ∨ b = 27 ∨ b = 49) :
    checkSmall (a * b) = true := by
  have h : (List.range 50).all (fun i ↦ checkSmall (i * b)) = true := by
    rcases hb with rfl | rfl | rfl <;> rfl
  exact List.all_eq_true.mp h a (List.mem_range.mpr ha)

set_option maxRecDepth 10000 in
private lemma forbidden_factors {n : ℕ} (hn : 9 ≤ n) (hh : Hits n (n - 5)) :
    ¬ 5 ∣ n ∧ ¬ 81 ∣ n ∧ ¬ 343 ∣ n ∧ (Even n → ¬ 3 ∣ n ∧ ¬ 8 ∣ n) := by
  have no5 : ¬ 5 ∣ n := by
    intro hd
    have hf : 5 ∣ Nat.fib (n - 5) := by
      have h : 5 ∣ n - 5 := Nat.dvd_sub hd (dvd_refl 5)
      simpa [show Nat.fib 5 = 5 by decide] using Nat.fib_dvd _ _ h
    have h := Nat.dvd_sub (hd.trans hh) hf
    simp at h
  have no81 : ¬ 81 ∣ n := by
    intro hd
    have h := (rem_hit (n := 81) (t := 216) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have hmod : (n - 5) % 216 % 27 = 22 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 216)]
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega
    have test : ∀ i : Fin 8, ¬ fastHits 81 (27 * i.val + 22) := by decide
    let r := (n - 5) % 216
    have hr : r < 216 := Nat.mod_lt _ (by decide)
    have hrep : r = 27 * (r / 27) + 22 := by omega
    change Hits 81 r at h
    rw [hrep] at h
    exact test ⟨r / 27, by omega⟩ (fastHits_iff.mpr h)
  have no343 : ¬ 343 ∣ n := by
    intro hd
    have h := (rem_hit (n := 343) (t := 784) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have hmod : (n - 5) % 784 % 49 = 44 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 49 ∣ 784)]
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega
    have test : ∀ i : Fin 16, ¬ fastHits 343 (49 * i.val + 44) := by decide
    let r := (n - 5) % 784
    have hr : r < 784 := Nat.mod_lt _ (by decide)
    have hrep : r = 49 * (r / 49) + 44 := by omega
    change Hits 343 r at h
    rw [hrep] at h
    exact test ⟨r / 49, by omega⟩ (fastHits_iff.mpr h)
  refine ⟨no5, no81, no343, fun he ↦ ⟨?_, ?_⟩⟩
  · intro hd
    have h := (rem_hit (n := 3) (t := 8) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have test : ∀ i : Fin 8, Odd i.val → ¬ 3 ∣ Nat.fastFib i.val + 3 := by decide
    obtain ⟨a, ha⟩ := he
    have ho : Odd ((n - 5) % 8) := by
      rw [Nat.odd_iff]
      omega
    rw [Hits, ← Nat.fastFib_eq] at h
    exact test ⟨(n - 5) % 8, Nat.mod_lt _ (by decide)⟩ ho h
  · intro hd
    have h := (rem_hit (n := 8) (t := 12) (period_cert (by decide) (by decide) (by decide))).1 (hd.trans hh)
    have hd' : 3 ∣ n := by
      by_contra hnd
      have hz := Nat.mod_eq_zero_of_dvd hd
      have hrem : (n - 5) % 12 = 3 ∨ (n - 5) % 12 = 11 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hnd
        omega
      change 8 ∣ Nat.fib ((n - 5) % 12) + 3 at h
      rcases hrem with hj | hj <;> rw [hj] at h <;> exact (by decide : ¬ 8 ∣ Nat.fib _ + 3) h
    have h := (rem_hit (n := 3) (t := 8) (period_cert (by decide) (by decide) (by decide))).1 (hd'.trans hh)
    have hr : (n - 5) % 8 = 3 := by have := Nat.mod_eq_zero_of_dvd hd; omega
    rw [Hits, hr] at h
    exact (by decide : ¬ 3 ∣ Nat.fib 3 + 3) h

private lemma root_prime_iterate {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5)
    (k : ℕ) : X p ^ (p ^ k) = X p ∨ X p ^ (p ^ k) = star (X p) := by
  have hs : star (X p) * X p = -1 := by
    ext <;> norm_num [root, star, re_one, im_one]
  have h : X p ^ p = X p ∨ X p ^ p = star (X p) := by
    rcases root_prime hp h₂ h₅ with h | h
    · exact Or.inl (by
        calc
          X p ^ p = X p ^ (p - 1 + 1) := congrArg (X p ^ ·) (by have := hp.pos; omega)
          _ = _ := by rw [pow_succ, h, one_mul])
    · right
      apply root_pow_cancel 1
      rw [pow_one, ← pow_succ, h, hs]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    rcases ih with he | he
    · rwa [he]
    · rw [he, ← star_pow]
      rcases h with hh | hh
      · right
        rw [hh]
      · left
        rw [hh, star_star]

set_option maxRecDepth 4000 in
private lemma two_prime_power {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₅ : p ≠ 5)
    (hn : 5 ≤ 2 * p ^ (k + 1)) (hh : Hits (2 * p ^ (k + 1)) (2 * p ^ (k + 1) - 5)) :
    False := by
  let j := 2 * p ^ (k + 1) - 5
  have he : j + 5 = 2 * p ^ (k + 1) := by dsimp [j]; omega
  have hd : p ∣ 2 * p ^ (k + 1) := (dvd_pow_self _ (by omega : k + 1 ≠ 0)).trans (dvd_mul_left _ _)
  have hf : (X p ^ j).im = -3 := cast_hit.mp (hd.trans hh)
  have c (a : ℕ) (ha : (X p ^ j).im = (a : ZMod p)) : p ∣ a + 3 := by
    apply (ZMod.natCast_eq_zero_iff (a + 3) p).mp
    rw [Nat.cast_add, ← ha, hf]
    simp
  have hx := root_prime_iterate hp h₂ h₅ (k + 1)
  have hstar : star (X p) = -(X p - 1) := by
    ext <;> simp [root, star, re_one, im_one]
  rcases hx with hx | hx
  · have h : X p ^ (j + 5) = X p ^ 2 := by rw [he, mul_comm 2, pow_mul, hx]
    have h' : X p ^ (j + 3) = 1 := by
      apply root_pow_cancel 2
      rw [← pow_add, show j + 3 + 2 = j + 5 by omega, h, one_mul]
    have h'' : X p ^ j = (X p - 1) ^ 3 := by
      apply root_pow_cancel 3
      rw [← pow_add, h', ← mul_pow]
      have hu := (rootUnit (ZMod p)).inv_val
      change (X p - 1) * X p = 1 at hu
      rw [hu, one_pow]
    have hp5 : p ∣ 5 := c 2 (by rw [h'']; norm_num [Nat.cast_ofNat, root, pow_succ, re_one, im_one])
    exact h₅ (((Nat.dvd_prime (by decide : Nat.Prime 5)).1 hp5).resolve_left hp.ne_one)
  · have h : X p ^ (j + 5) = (X p - 1) ^ 2 := by
      rw [he, mul_comm 2, pow_mul, hx, hstar]
      ring
    have hu := (rootUnit (ZMod p)).inv_val
    change (X p - 1) * X p = 1 at hu
    have h' : X p ^ (j + 7) = 1 := by
      rw [show j + 7 = j + 5 + 2 by omega, pow_add, h, ← mul_pow, hu, one_pow]
    have h'' : X p ^ j = (X p - 1) ^ 7 := by
      apply root_pow_cancel 7
      rw [← pow_add, h', ← mul_pow, hu, one_pow]
    have hp16 : p ∣ 16 := c 13 (by rw [h'']; norm_num [Nat.cast_ofNat, root, pow_succ, re_one, im_one])
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp16 : p ∣ 2 ^ 4)
    exact h₂ (((Nat.dvd_prime Nat.prime_two).1 hp2).resolve_left hp.ne_one)


private lemma combine_clocks {a b u v : ℕ} (hc : a.Coprime b)
    (ha : Period a (4 * u)) (hb : Period b (4 * v)) : Period (a * b) (4 * (u * v)) :=
  period_coprime_mul hc
    (period_dvd ha ⟨v, by ring⟩)
    (period_dvd hb ⟨u, by ring⟩)

private structure PrimePart where
  p : ℕ
  k : ℕ
  hp : p.Prime
  h₂ : p ≠ 2
  h₅ : p ≠ 5
  clock : Clock p k

private def PrimePart.value (a : PrimePart) := a.p ^ (a.k + 1)

private def PrimePart.u (a : PrimePart) := a.clock.size

private lemma PrimePart.pos (a : PrimePart) : 0 < a.u := a.clock.pos

private lemma PrimePart.period (a : PrimePart) : Period a.value (4 * a.u) := a.clock.period

private lemma PrimePart.bound (a : PrimePart) : 3 * a.u ≤ 2 * a.value :=
  a.clock.bound_three a.hp a.h₂

private lemma PrimePart.bound' (a : PrimePart) (h : ¬ 3 ∣ a.value) : 7 * a.u ≤ 4 * a.value := by
  have h₃ : a.p ≠ 3 := by
    intro he
    apply h
    change 3 ∣ a.p ^ (a.k + 1)
    rw [he]
    exact dvd_pow_self _ (by omega)
  apply a.clock.bound_seven a.hp
  have hp := a.hp
  have he₂ := a.h₂
  have he₅ := a.h₅
  have h := hp.two_le
  by_contra! hl
  generalize hq : a.p = q at *
  interval_cases q <;> first | contradiction | (norm_num at hp)

private lemma PrimePart.odd (a : PrimePart) : Odd a.value :=
  (a.hp.odd_of_ne_two a.h₂).pow

private inductive Parts : ℕ → Type where
  | one : Parts 1
  | single (a : PrimePart) : Parts a.value
  | double (a b : PrimePart) (hc : a.value.Coprime b.value) : Parts (a.value * b.value)
  | many {n : ℕ} (u : ℕ) (hu : 0 < u) (hb : 9 * u ≤ 2 * n) (hp : Period n (4 * u)) : Parts n

private lemma Parts.weak {n : ℕ} (s : Parts n) :
    ∃ u, 0 < u ∧ u ≤ n ∧ Period n (4 * u) := by
  cases s with
  | one => exact ⟨1, by decide, by decide, period_cert (by decide) (by decide) (by decide)⟩
  | single a => exact ⟨a.u, a.pos, by have := a.bound; omega, a.period⟩
  | double a b hc =>
    exact ⟨a.u * b.u, Nat.mul_pos a.pos b.pos,
      Nat.mul_le_mul (by have := a.bound; omega) (by have := b.bound; omega),
      combine_clocks hc a.period b.period⟩
  | many u hu hb hp => exact ⟨u, hu, by omega, hp⟩

private lemma no_common_three {a b : ℕ} (hc : a.Coprime b) :
    (¬ 3 ∣ a) ∨ ¬ 3 ∣ b := by
  by_contra! h
  have h' := Nat.dvd_gcd h.1 h.2
  rw [hc.gcd_eq_one] at h'
  norm_num at h'

private lemma three_bound (a b c : PrimePart) (hab : a.value.Coprime b.value)
    (hac : a.value.Coprime c.value) (hbc : b.value.Coprime c.value) :
    9 * (a.u * (b.u * c.u)) ≤ 2 * (a.value * (b.value * c.value)) := by
  have calc_bound (a b c : PrimePart) (ha : ¬ 3 ∣ a.value) (hb : ¬ 3 ∣ b.value) :
      9 * (a.u * (b.u * c.u)) ≤ 2 * (a.value * (b.value * c.value)) := by
    have h := Nat.mul_le_mul (a.bound' ha) (Nat.mul_le_mul (b.bound' hb) c.bound)
    nlinarith only [h, Nat.zero_le (a.value * (b.value * c.value))]
  by_cases ha : 3 ∣ a.value
  · have hb := (no_common_three hab).resolve_left (by simpa using ha)
    have hc := (no_common_three hac).resolve_left (by simpa using ha)
    simpa [mul_left_comm, mul_comm, mul_assoc] using calc_bound b c a hb hc
  · rcases no_common_three hbc with hb | hc
    · exact calc_bound a b c ha hb
    · simpa [mul_left_comm, mul_comm, mul_assoc] using calc_bound a c b ha hc

private lemma parts_many_mul {a b u : ℕ} (hc : a.Coprime b)
    (hu : 0 < u) (hb : 9 * u ≤ 2 * a) (hp : Period a (4 * u)) (s : Parts b) :
    Nonempty (Parts (a * b)) := by
  obtain ⟨v, hv, hvb, hper⟩ := s.weak
  have h := Nat.mul_le_mul hb hvb
  exact ⟨.many (u * v) (Nat.mul_pos hu hv) (by nlinarith only [h])
    (combine_clocks hc hp hper)⟩

private lemma get_parts (n : ℕ) : Odd n → ¬ 5 ∣ n → Nonempty (Parts n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    intro ho h₅
    cases e with
    | zero => simpa using (show Nonempty (Parts 1) from ⟨.one⟩)
    | succ k =>
      have h₂ : p ≠ 2 := by
        intro he
        subst p
        have hd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self _ (by omega)
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
      have h₅' : p ≠ 5 := by
        intro he
        subst p
        exact h₅ (dvd_pow_self _ (by omega))
      obtain ⟨c⟩ := get_clock (k := k) hp h₂ h₅'
      exact ⟨.single ⟨p, k, hp, h₂, h₅', c⟩⟩
  | coprime a b ha hb hc ia ib =>
    intro ho h₅
    have hodd := Nat.odd_mul.mp ho
    obtain ⟨sa⟩ := ia hodd.1 (fun h ↦ h₅ (h.trans (dvd_mul_right _ _)))
    obtain ⟨sb⟩ := ib hodd.2 (fun h ↦ h₅ (h.trans (dvd_mul_left _ _)))
    cases sa with
    | one => omega
    | many u hu hl hp => exact parts_many_mul hc hu hl hp sb
    | single x =>
      cases sb with
      | one => omega
      | single y => exact ⟨.double x y hc⟩
      | many v hv hl hp => simpa only [mul_comm] using parts_many_mul hc.symm hv hl hp (.single x)
      | double y z hyz =>
        have H := three_bound x y z (Nat.coprime_mul_iff_right.mp hc).1 (Nat.coprime_mul_iff_right.mp hc).2 hyz
        exact ⟨.many (x.u * (y.u * z.u)) (by have := x.pos; have := y.pos; have := z.pos; positivity)
          H (combine_clocks hc x.period (combine_clocks hyz y.period z.period))⟩
    | double x y hxy =>
      cases sb with
      | one => omega
      | many v hv hl hp =>
        simpa only [mul_comm] using parts_many_mul hc.symm hv hl hp (.double x y hxy)
      | single z =>
        have H := three_bound z x y (Nat.coprime_mul_iff_right.mp hc.symm).1 (Nat.coprime_mul_iff_right.mp hc.symm).2 hxy
        simpa only [mul_comm] using
          (show Nonempty (Parts (z.value * (x.value * y.value))) from
            ⟨.many (z.u * (x.u * y.u)) (by have := x.pos; have := y.pos; have := z.pos; positivity)
              H (combine_clocks hc.symm z.period (combine_clocks hxy x.period y.period))⟩)
      | double z w hzw =>
        have hzx := (Nat.coprime_mul_iff_left.mp hc.symm).1
        have H := three_bound z x y (Nat.coprime_mul_iff_right.mp hzx).1 (Nat.coprime_mul_iff_right.mp hzx).2 hxy
        have hm := Nat.mul_le_mul H (show w.u ≤ w.value by have := w.bound; omega)
        have hper := combine_clocks hc (combine_clocks hxy x.period y.period) (combine_clocks hzw z.period w.period)
        exact ⟨.many ((x.u * y.u) * (z.u * w.u))
          (by have := x.pos; have := y.pos; have := z.pos; have := w.pos; positivity)
          (by nlinarith only [hm]) hper⟩


private lemma even_part {d m : ℕ} (hd : d = 2 ∨ d = 4) (hm : Odd m)
    (hn : 250 ≤ d * m) (h₃ : ¬ 3 ∣ d * m) (h₅ : ¬ 5 ∣ d * m)
    (hh : Hits (d * m) (d * m - 5)) (hl : ∀ j < d * m - 5, ¬ Hits (d * m) j) :
    False := by
  have hc : d.Coprime m := by
    rcases hd with rfl | rfl
    · exact Nat.coprime_two_left.mpr hm
    · exact (Nat.coprime_two_left.mpr hm).pow_left (n := 2)
  have he : Even (d * m) := by
    rcases hd with rfl | rfl
    · exact ⟨m, by omega⟩
    · exact ⟨2 * m, by omega⟩
  have common (u : ℕ) (hu : 0 < u) (hp : Period m (4 * u)) : 2 * (d * m - 5) ≤ 12 * u := by
    have hd' : Period d 6 := by rcases hd with rfl | rfl <;> exact period_cert (by decide) (by decide) (by decide)
    exact long_period_even (by omega) he hh hl (by omega)
      (period_coprime_mul hc (period_dvd hd' ⟨2*u, by ring⟩) (period_dvd hp ⟨3, by ring⟩))
  have hn₃ : ¬ 3 ∣ m := fun h ↦ h₃ (h.trans (dvd_mul_left _ _))
  obtain ⟨s⟩ := get_parts m hm (fun h ↦ h₅ (h.trans (dvd_mul_left _ _)))
  cases s with
  | one => rcases hd with rfl | rfl <;> simp at hn
  | single a =>
    rcases hd with rfl | rfl
    · exact two_prime_power a.hp a.h₂ a.h₅ (show 5 ≤ 2 * a.value by omega) hh
    · have h := common a.u a.pos a.period
      have h' := a.bound' hn₃
      omega
  | double a b hc' =>
    have h := common (a.u * b.u) (Nat.mul_pos a.pos b.pos) (combine_clocks hc' a.period b.period)
    have hb := Nat.mul_le_mul
      (a.bound' (fun h ↦ hn₃ (h.trans (dvd_mul_right _ _))))
      (b.bound' (fun h ↦ hn₃ (h.trans (dvd_mul_left _ _))))
    have H : 49 * (a.u * b.u) ≤ 16 * (a.value * b.value) := by nlinarith only [hb]
    rcases hd with rfl | rfl <;> omega
  | many u hu hb hp =>
    have h := common u hu hp
    rcases hd with rfl | rfl <;> omega

private lemma even_case {n : ℕ} (hn : 250 ≤ n) (he : Even n)
    (h₃ : ¬ 3 ∣ n) (h₅ : ¬ 5 ∣ n) (h₈ : ¬ 8 ∣ n)
    (hh : Hits n (n - 5)) (hl : ∀ j < n - 5, ¬ Hits n j) : False := by
  rw [Nat.dvd_iff_mod_eq_zero] at h₈
  obtain ⟨x, hx⟩ := he
  by_cases h : 4 ∣ n
  · obtain ⟨m, hm⟩ := h
    have ho : Odd m := by rw [Nat.odd_iff]; omega
    rw [hm] at hn h₃ h₅ hh hl
    exact even_part (Or.inr rfl) ho hn h₃ h₅ hh hl
  · rw [Nat.dvd_iff_mod_eq_zero] at h
    have ho : Odd x := by rw [Nat.odd_iff]; omega
    have he : n = 2 * x := by omega
    rw [he] at hn h₃ h₅ hh hl
    exact even_part (Or.inl rfl) ho hn h₃ h₅ hh hl

private lemma odd_index (n : ℕ) (hn : 9 ≤ n) (ho : Odd n) : Even (n - 5) := by
  obtain ⟨a, ha⟩ := ho
  exact ⟨a - 2, by omega⟩

private lemma small_power_clock (a : PrimePart) {n : ℕ}
    (hn : 9 ≤ n) (ho : Odd n) (hh : Hits n (n - 5)) (hd : a.value ∣ n)
    (h₈₁ : ¬ 81 ∣ n) (h₃₄₃ : ¬ 343 ∣ n) :
    a.k = 0 ∨ a.value ≤ 49 ∨ 5 * a.u ≤ a.value := by
  by_cases hk : a.k = 0
  · exact Or.inl hk
  right
  by_cases h₃ : a.p = 3
  · left
    have hk' : a.k + 1 ≤ 3 := by
      by_contra! hf
      apply h₈₁
      apply (show 81 ∣ a.value from ?_).trans hd
      dsimp [PrimePart.value]
      rw [h₃]
      exact pow_dvd_pow 3 (show 4 ≤ a.k + 1 by omega)
    change a.p ^ (a.k + 1) ≤ 49
    rw [h₃]
    exact (Nat.pow_le_pow_right (by decide) hk').trans (by decide)
  by_cases h₇ : a.p = 7
  · left
    have hk' : a.k + 1 ≤ 2 := by
      by_contra! hf
      apply h₃₄₃
      apply (show 343 ∣ a.value from ?_).trans hd
      dsimp [PrimePart.value]
      rw [h₇]
      exact pow_dvd_pow 7 (show 3 ≤ a.k + 1 by omega)
    change a.p ^ (a.k + 1) ≤ 49
    rw [h₇]
    exact Nat.pow_le_pow_right (by decide) hk'
  right
  have hd' : a.p ∣ n := (dvd_pow_self _ (by omega : a.k + 1 ≠ 0)).trans hd
  have hnd1 : ¬ a.p ∣ n - 1 := by
    intro h
    have h' : a.p ∣ 1 := by
      convert Nat.dvd_sub hd' h using 1 <;> omega
    exact a.hp.ne_one (Nat.dvd_one.mp h')
  have hnd2 : ¬ a.p ∣ 2 * (n - 9) := by
    intro h
    rcases a.hp.dvd_mul.mp h with h | h
    · exact a.h₂ (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left a.hp.ne_one)
    · have h' : a.p ∣ 9 := by convert Nat.dvd_sub hd' h using 1 <;> omega
      have h'' : a.p ∣ 3 := a.hp.dvd_of_dvd_pow (show a.p ∣ 3 ^ 2 from h')
      exact h₃ (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h'').resolve_left a.hp.ne_one)
  let t := orderOf (X a.value)
  have ht : t.Coprime (a.p ^ a.k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, a.hp.coprime_iff_not_dvd]
    intro hp
    have h := hit_choice a.hp h₇ (odd_index n hn ho) (hd.trans hh) (by omega)
    rcases h with h | h
    · have he : t ∣ n - 1 := by
        have h' : orderOf (X (a.p ^ (a.k + 1))) ∣ n - 5 + 4 := orderOf_dvd_of_pow_eq_one h
        rwa [show n - 5 + 4 = n - 1 by omega] at h'
      exact hnd1 (Nat.dvd_trans hp he)
    · have he : t ∣ 2 * (n - 9) := by
        have h' : orderOf (X (a.p ^ (a.k + 1))) ∣ 2 * (n - 5 - 4) := orderOf_dvd_of_pow_eq_one (neg_period h)
        rwa [show n - 5 - 4 = n - 9 by omega] at h'
      exact hnd2 (Nat.dvd_trans hp he)
  have hp7 : 7 ≤ a.p := by
    have hp := a.hp
    have h₂ := a.h₂
    have h₅ := a.h₅
    have h := a.hp.two_le
    by_contra! he
    generalize he' : a.p = p at *
    interval_cases p <;> first | contradiction | (norm_num at hp)
  have hup : a.u ≤ a.p + 1 := by
    rcases a.clock.shape with ⟨ho', h⟩ | ⟨ho', h, _⟩
    · have h' : t ∣ a.p - 1 := ht.dvd_of_dvd_mul_left (by
        change orderOf (X (a.p ^ (a.k + 1))) ∣ _
        rwa [ho'])
      rw [show t = 2 * a.u from ho'] at h'
      have := Nat.le_of_dvd (by omega : 0 < a.p - 1) h'
      omega
    · have h' : t ∣ 2 * (a.p + 1) := ht.dvd_of_dvd_mul_left (by
        change orderOf (X (a.p ^ (a.k + 1))) ∣ _
        rw [ho', show a.p ^ a.k * (2 * (a.p + 1)) = 2 * (a.p ^ a.k * (a.p + 1)) by ring]
        exact h)
      rw [show t = 4 * a.u from ho'] at h'
      have := Nat.le_of_dvd (by omega : 0 < 2 * (a.p + 1)) h'
      omega
  change 5 * a.u ≤ a.p ^ (a.k + 1)
  have hm := Nat.pow_le_pow_right a.hp.pos (show 2 ≤ a.k + 1 by omega)
  nlinarith [Nat.mul_le_mul_right a.p hp7]

private lemma odd_short_clock {a b : PrimePart} (hn : 250 ≤ a.value * b.value)
    (hc : a.value.Coprime b.value) (hl : ∀ j < a.value * b.value - 5, ¬ Hits (a.value * b.value) j)
    {t : ℕ} (ht : 0 < t) (ha : Period a.value t) (hb : Period b.value t)
    (hbnd : 9 * t ≤ 8 * (a.value * b.value)) : False := by
  have := long_period (by omega) hl ht (period_coprime_mul hc ha hb)
  omega


private lemma order_bound_slot {a b : PrimePart} (hn : 250 ≤ a.value * b.value)
    (hc : a.value.Coprime b.value) (hl : ∀ j < a.value * b.value - 5, ¬ Hits (a.value * b.value) j)
    (hk : b.k = 0) (hb : 2 * b.u ∣ b.p - 1 ∨ 2 * b.u ∣ b.p + 1) :
    2 * b.u = b.p - 1 ∨ 2 * b.u = b.p + 1 := by
  by_contra! hn'
  have hval : b.value = b.p := by simp [PrimePart.value, hk]
  have h : 4 * b.u ≤ b.p + 1 := by
    rcases hb with hb | hb
    · obtain ⟨x, hx⟩ := hb
      have hp := b.hp.two_le
      have hu := b.pos
      have hx' : 2 ≤ x := by
        by_contra! hf
        interval_cases x <;> simp_all <;> omega
      have hh := Nat.mul_le_mul_left (2 * b.u) hx'
      omega
    · obtain ⟨x, hx⟩ := hb
      have hu := b.pos
      have hx' : 2 ≤ x := by
        by_contra! hf
        interval_cases x <;> simp_all <;> omega
      have hh := Nat.mul_le_mul_left (2 * b.u) hx'
      omega
  have hh := Nat.mul_le_mul a.bound h
  have hl' := long_period (by omega) hl (show 0 < 4 * (a.u * b.u) by
    have := a.pos; have := b.pos; positivity) (combine_clocks hc a.period b.period)
  have hq := b.hp.two_le
  have hp7 : 3 ≤ b.p := by have := b.h₂; omega
  have hm := Nat.mul_le_mul_left a.value (show 3 * (b.p + 1) ≤ 4 * b.p by omega)
  rw [hval] at hl' hn
  have H : 9 * (4 * (a.u * b.u)) ≤ 8 * (a.value * b.p) := by nlinarith only [hh, hm]
  omega

private lemma odd_pair {a b : PrimePart} (hn : 250 ≤ a.value * b.value)
    (hc : a.value.Coprime b.value) (hlt : a.value < b.value)
    (hh : Hits (a.value * b.value) (a.value * b.value - 5))
    (hl : ∀ j < a.value * b.value - 5, ¬ Hits (a.value * b.value) j)
    (h₈₁ : ¬ 81 ∣ a.value * b.value) (h₃₄₃ : ¬ 343 ∣ a.value * b.value) :
    False := by
  let n := a.value * b.value
  have ha : 3 ≤ a.value := by
    have hp := a.hp.two_le
    have h₂ := a.h₂
    change 3 ≤ a.p ^ (a.k + 1)
    exact (show 3 ≤ a.p by omega).trans (Nat.le_self_pow (by omega) _)
  have hn' : 9 ≤ n := by omega
  have ho : Odd n := a.odd.mul b.odd
  have hsmall (h : 5 * b.u ≤ b.value ∨ 5 * a.u ≤ a.value) : False := by
    apply odd_short_clock hn hc hl (t := 4 * (a.u * b.u)) (by have := a.pos; have := b.pos; positivity)
      (period_dvd a.period ⟨b.u, by ring⟩) (period_dvd b.period ⟨a.u, by ring⟩)
    rcases h with h | h
    · have H := Nat.mul_le_mul a.bound h
      nlinarith only [H, Nat.zero_le (a.value * b.value)]
    · have H := Nat.mul_le_mul h b.bound
      nlinarith only [H, Nat.zero_le (a.value * b.value)]
  have hk : b.k = 0 := by
    rcases small_power_clock b hn' ho hh (dvd_mul_left _ _) h₈₁ h₃₄₃ with h | h | h
    · exact h
    · by_contra hk
      have h2 : b.p ^ 2 ≤ b.value := Nat.pow_le_pow_right b.hp.pos (by omega)
      have hp7 : b.p ≤ 7 := by
        by_contra! hp7
        have : 64 ≤ b.p ^ 2 := by nlinarith
        omega
      have hp3 : 3 ≤ b.p := by have := b.hp.two_le; have := b.h₂; omega
      have hk4 : b.k ≤ 3 := by
        by_contra! he
        have hge := (Nat.pow_le_pow_left hp3 5).trans
          (Nat.pow_le_pow_right b.hp.pos (show 5 ≤ b.k + 1 by omega))
        change 3 ^ 5 ≤ b.value at hge
        omega
      have hval : b.value = 9 ∨ b.value = 27 ∨ b.value = 49 := by
        have h5 := b.h₅
        have hp := b.hp
        dsimp [PrimePart.value] at *
        generalize hb : b.p = q at *
        generalize he : b.k = k at *
        interval_cases q <;> interval_cases k <;> norm_num at *
      have hp := checkSmall_sound (small_product_check (by omega) hval) (by omega) hh hl
      rcases (Nat.dvd_prime hp).mp (dvd_mul_right a.value b.value) with h' | h'
      · omega
      · have hb' : 1 < b.value := by omega
        have hmul := Nat.mul_lt_mul_of_pos_left hb' (by omega : 0 < a.value)
        omega
    · exact (hsmall (Or.inl h)).elim
  have hv : b.value = b.p := by simp [PrimePart.value, hk]
  have hb₇ : b.p ≠ 7 := by
    intro he
    have hb' : b.value = 7 := hv.trans he
    rw [hb'] at hn
    omega
  have ht := hit_choice (k := 0) b.hp hb₇ (odd_index n hn' ho)
    (show Hits (b.p ^ (0 + 1)) (n - 5) from by simpa [← hv] using (show Hits b.value (n - 5) from (dvd_mul_left _ _).trans hh))
    (by omega)
  have ht' : Period b.p (n - 1) ∨ X b.p ^ (n - 9) = -1 := by
    have hp1 : b.p ^ (0 + 1) = b.p := by simp
    rw [hp1, show n - 5 + 4 = n - 1 by omega, show n - 5 - 4 = n - 9 by omega] at ht
    exact ht
  have short (h : Period a.value (2 * (a.u * b.u))) (h' : Period b.value (2 * (a.u * b.u))) : False :=
    odd_short_clock hn hc hl (by have := a.pos; have := b.pos; positivity) h h'
      (by nlinarith only [Nat.mul_le_mul a.bound b.bound])
  have Hn : n = a.value * b.p := by dsimp [n]; rw [← hv]
  rcases b.clock.shape with ⟨hb, hd⟩ | ⟨hb, hd, hnd⟩
  · have hd' : 2 * b.u ∣ b.p - 1 := by simpa [hk, PrimePart.u] using hd
    have hf := order_bound_slot hn hc hl hk (Or.inl hd')
    have hf' : 2 * b.u = b.p - 1 := hf.resolve_right
      (fun h ↦ by have := Nat.le_of_dvd (by omega : 0 < b.p - 1) hd'; omega)
    have horder : orderOf (X b.p) = 2 * b.u := by
      rw [← hv]
      exact hb
    have hp : Period b.value (2 * (a.u * b.u)) := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      change orderOf (X (b.p ^ (b.k + 1))) ∣ _
      rw [hb]
      exact ⟨a.u, by dsimp [PrimePart.u]; ring⟩
    have hob : Odd b.u := by
      refine (Nat.even_or_odd _).resolve_left (fun h ↦ ?_)
      obtain ⟨c, hc'⟩ := h
      apply short _ hp
      exact period_dvd a.period ⟨c, by rw [hc']; ring⟩
    rcases ht' with ht' | ht'
    · have h1 : b.p - 1 ∣ n - 1 := by
        rw [← hf', ← horder]
        exact orderOf_dvd_of_pow_eq_one ht'
      have h2 : b.p - 1 ∣ n - a.value := by
        rw [Hn, show a.value * b.p - a.value = a.value * (b.p - 1) by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]]
        exact dvd_mul_left _ _
      have haN : a.value ≤ n := Nat.le_of_dvd (by omega) (dvd_mul_right _ _)
      have h3 := Nat.dvd_sub h1 h2
      rw [show n - 1 - (n - a.value) = a.value - 1 by omega] at h3
      have := Nat.le_of_dvd (by omega : 0 < a.value - 1) h3
      omega
    · have h : 2 * b.u ∣ 2 * (n - 9) := horder ▸ orderOf_dvd_of_pow_eq_one (neg_period ht')
      have h' : b.u ∣ n - 9 := (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
      have he : 2 ∣ n - 9 := by
        obtain ⟨r, hr⟩ := ho
        exact ⟨r - 4, by omega⟩
      have h'' : 2 * b.u ∣ n - 9 := (Nat.coprime_two_left.mpr hob).mul_dvd_of_dvd_of_dvd he h'
      have hP := orderOf_dvd_iff_pow_eq_one.mp (horder.symm ▸ h'')
      exact neg_one_ne_one_zmod _ (by omega) (ht'.symm.trans hP)
  · have hd' : 2 * b.u ∣ b.p + 1 := by
      apply Nat.dvd_of_mul_dvd_mul_left (k := 2) (by decide)
      simpa [hk, PrimePart.u, ← mul_assoc, show 2 * 2 = 4 by decide] using hd
    have hf := order_bound_slot hn hc hl hk (Or.inr hd')
    have hf' : 2 * b.u = b.p + 1 := hf.resolve_left (fun hf' ↦ by
      rw [hf'] at hd'
      obtain ⟨w, hw⟩ := hd'
      have hp : 4 < b.p := by
        by_contra! hsmall
        have h := Nat.mul_le_mul (show a.value ≤ 4 by omega) (show b.value ≤ 4 by omega)
        omega
      have hw' : 2 ≤ w := by
        by_contra! hw'
        interval_cases w <;> simp_all <;> omega
      have h := Nat.mul_le_mul_left (b.p - 1) hw'
      omega)
    have horder : orderOf (X b.p) = 2 * (b.p + 1) := by
      have h : orderOf (X b.p) = 4 * b.u := by
        rw [← hv]
        exact hb
      omega
    have sign : X b.p ^ (b.p + 1) = -1 := (root_prime b.hp b.h₂ b.h₅).resolve_left (fun h ↦ by
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [horder] at hd
      have := Nat.le_of_dvd (by omega : 0 < b.p - 1) hd
      omega)
    rcases ht' with ht' | ht'
    · have h1 : b.p + 1 ∣ n - 1 :=
        (dvd_mul_left _ _).trans (horder ▸ orderOf_dvd_of_pow_eq_one ht')
      have h2 : b.p + 1 ∣ n + a.value := ⟨a.value, by rw [Hn]; ring⟩
      have h3 := Nat.dvd_sub h2 h1
      rw [show n + a.value - (n - 1) = a.value + 1 by omega] at h3
      have := Nat.le_of_dvd (by omega : 0 < a.value + 1) h3
      omega
    · have h1 : X b.p ^ (n + a.value) = -1 := by
        rw [show n + a.value = (b.p + 1) * a.value by rw [Hn]; ring, pow_mul,
          sign, a.odd.neg_one_pow]
      have h2 : Period b.p (a.value + 9) := by
        change X b.p ^ (a.value + 9) = 1
        apply root_pow_cancel (n - 9)
        rw [← pow_add, show a.value + 9 + (n - 9) = n + a.value by omega, h1, one_mul, ht']
      have h3 := orderOf_dvd_of_pow_eq_one h2
      rw [horder] at h3
      have := Nat.le_of_dvd (by omega : 0 < a.value + 9) h3
      have hb9 : 9 ≤ b.p := by
        by_contra! hm
        have hp := Nat.mul_le_mul (show a.value ≤ 8 by omega) (show b.value ≤ 8 by omega)
        omega
      omega

private lemma odd_case {n : ℕ} (hn : 250 ≤ n) (ho : Odd n)
    (h₅ : ¬ 5 ∣ n) (h₈₁ : ¬ 81 ∣ n) (h₃₄₃ : ¬ 343 ∣ n)
    (hh : Hits n (n - 5)) (hl : ∀ j < n - 5, ¬ Hits n j) : n.Prime := by
  obtain ⟨s⟩ := get_parts n ho h₅
  cases s with
  | one => omega
  | single a =>
    rcases small_power_clock a (by omega) ho hh (dvd_refl _) h₈₁ h₃₄₃ with h | h | h
    · simpa [PrimePart.value, h] using a.hp
    · omega
    · have := long_period (by omega) hl (show 0 < 4 * a.u by have := a.pos; omega) a.period
      omega
  | double a b hc =>
    have hne : a.value ≠ b.value := by
      intro he
      have h : a.value = 1 := by simpa [← he] using hc
      rw [← he, h] at hn
      omega
    rcases lt_or_gt_of_ne hne with he | he
    · exact (odd_pair hn hc he hh hl h₈₁ h₃₄₃).elim
    · rw [mul_comm] at hn hh hl h₈₁ h₃₄₃
      exact (odd_pair hn hc.symm he hh hl h₈₁ h₃₄₃).elim
  | many u hu hb hp =>
    have := long_period (by omega) hl (show 0 < 4 * u by omega) hp
    omega

end Proof_S_oeis_a214784

open Proof_S_oeis_a214784 in
theorem A214786.minus : ∀ n : ℕ, 1 ≤ n → IsLeast (A214786.S n) (n-4) → n.Prime := by
  intro n _ h
  have h₅ : 5 ≤ n := by have := h.1.1; omega
  obtain ⟨hh, hl⟩ := least_index h₅ h
  by_cases hn : n < 250
  · exact finite_case hn h₅ hh hl
  have ⟨h₅', h₈₁, h₃₄₃, he⟩ := forbidden_factors (by omega) hh
  rcases Nat.even_or_odd n with h' | h'
  · exact (even_case (by omega) h' (he h').1 h₅' (he h').2 hh hl).elim
  · exact odd_case (by omega) h' h₅' h₈₁ h₃₄₃ hh hl

namespace A214785
open QuadraticAlgebra A214786

lemma period_fib {m t : ℕ} (h0 : Nat.fib t ≡ 0 [MOD m])
    (h1 : Nat.fib (t + 1) ≡ 1 [MOD m]) :
    Function.Periodic (fun j => Nat.fib j % m) t := by
  have steps (j : ℕ) : Nat.fib (t + j) ≡ Nat.fib j [MOD m] ∧
      Nat.fib (t + j + 1) ≡ Nat.fib (j + 1) [MOD m] := by
    induction j with
    | zero => simpa using And.intro h0 h1
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib (t + j + 2) ≡ Nat.fib (j + 2) [MOD m]
      simpa only [Nat.fib_add_two] using ih.1.add ih.2
  intro j
  exact (add_comm t j ▸ (steps j).1 : Nat.fib (j + t) ≡ Nat.fib j [MOD m])
abbrev Q (n : ℕ) := QuadraticAlgebra (ZMod n) 1 1

def w {R : Type} [CommRing R] : QuadraticAlgebra R 1 1 := ⟨0, 1⟩

lemma w_pow {R : Type} [CommRing R] (x : ℕ) :
    (w : QuadraticAlgebra R 1 1) ^ x = ⟨(Nat.fib (x + 1) : R) - (Nat.fib x : R), (Nat.fib x : R)⟩ := by
  induction x with
  | zero => ext <;> simp [Nat.fib_one]
  | succ x ih =>
    rw [pow_succ, ih]
    have h : (Nat.fib (x + 1 + 1) : R) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : R)) (Nat.fib_add_two (n := x))
    ext
    · simp [w, h]
    · simp [w]

lemma w_mul_inv {R : Type} [CommRing R] : (w : QuadraticAlgebra R 1 1) * (w - 1) = 1 := by
  ext <;> simp [w]

lemma frobenius (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (w : Q p) ^ p = w ∨ (w : Q p) ^ p = 1 - w := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Q p) p := charP_of_injective_algebraMap (R := ZMod p) (A := Q p)
    (algebraMap (ZMod p) (Q p)).injective p
  have odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have nz : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k k0 kp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd k0 h) (by omega)
  have two : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  have five : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by omega) (by omega)
  set s : Q p := 2 * w - 1 with hs
  have ssq : s ^ 2 = 5 := by
    have ww : (w : Q p) ^ 2 = w + 1 := by
      rw [pow_two]
      ext <;> simp [w]
    rw [hs]
    linear_combination (4 : Q p) * ww
  set e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2) with he
  have e2 : e ^ 2 = 1 := by
    rw [he, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one five
  have sp : s ^ p = algebraMap (ZMod p) (Q p) e * s := by
    have k : s ^ p = s ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun m => s ^ m) (by omega)
    rw [k, pow_succ, pow_mul, ssq, he, map_pow, map_ofNat]
  have frob : s ^ p = 2 * w ^ p - 1 := by
    rw [hs, sub_pow_char, one_pow, mul_pow]
    have t : (2 : Q p) ^ p = 2 := by
      have c := congrArg (algebraMap (ZMod p) (Q p)) (ZMod.pow_card (2 : ZMod p))
      rwa [map_pow, map_ofNat] at c
    rw [t]
  have cancel : ∀ a b : Q p, 2 * a = 2 * b → a = b := by
    intro a b h
    have i : algebraMap (ZMod p) (Q p) 2⁻¹ * 2 = 1 := by
      have c := congrArg (algebraMap (ZMod p) (Q p)) (inv_mul_cancel₀ two)
      rwa [map_mul, map_ofNat, map_one] at c
    have c := congrArg (fun t => algebraMap (ZMod p) (Q p) 2⁻¹ * t) h
    simpa only [← mul_assoc, i, one_mul] using c
  rcases sq_eq_one_iff.1 e2 with h | h
  · left
    rw [h, map_one, one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)

lemma frobenius_iterate {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (e : ℕ) :
    (w : Q p) ^ (p ^ e) = w ∨ (w : Q p) ^ (p ^ e) = 1 - w := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Q p) p := charP_of_injective_algebraMap (R := ZMod p) (A := Q p)
    (algebraMap (ZMod p) (Q p)).injective p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact frobenius p hp h5
    · rw [h, sub_pow_char, one_pow]
      rcases frobenius p hp h5 with hpw | hpw <;> simp [hpw]

noncomputable def per (n : ℕ) : ℕ := orderOf (w : Q n)

def P (n t : ℕ) : Prop := (Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t + 1) : ZMod n) = 1

instance (n t : ℕ) : Decidable (P n t) := inferInstanceAs (Decidable (_ ∧ _))

lemma pow_one_iff (n t : ℕ) : (w : Q n) ^ t = 1 ↔ P n t := by
  rw [w_pow]
  unfold P
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp only [re_one, im_one] at h1 h2
    exact ⟨h2, by rwa [h2, sub_zero] at h1⟩
  · rintro ⟨h1, h2⟩
    ext <;> simp [h1, h2]

lemma per_dvd_iff (n t : ℕ) : per n ∣ t ↔ P n t := by
  rw [per, orderOf_dvd_iff_pow_eq_one, pow_one_iff]

lemma P_per (n : ℕ) : P n (per n) := (per_dvd_iff n _).1 dvd_rfl

lemma P_iff_nat (n t : ℕ) : P n t ↔ n ∣ Nat.fib t ∧ n ∣ Nat.fib (t + 1) - 1 := by
  have pos : 1 ≤ Nat.fib (t + 1) := Nat.fib_pos.2 (by omega)
  unfold P
  rw [ZMod.natCast_eq_zero_iff, ← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact and_congr_right' eq_comm

lemma per_mono {n m : ℕ} (h : n ∣ m) : per n ∣ per m := by
  rw [per_dvd_iff, P_iff_nat]
  have q := (P_iff_nat m _).1 (P_per m)
  exact ⟨h.trans q.1, h.trans q.2⟩

lemma per_lcm (a b : ℕ) : per (Nat.lcm a b) ∣ Nat.lcm (per a) (per b) := by
  rw [per_dvd_iff, P_iff_nat]
  have qa := (P_iff_nat a _).1 ((per_dvd_iff a _).1 (Nat.dvd_lcm_left (per a) (per b)))
  have qb := (P_iff_nat b _).1 ((per_dvd_iff b _).1 (Nat.dvd_lcm_right (per a) (per b)))
  exact ⟨Nat.lcm_dvd qa.1 qb.1, Nat.lcm_dvd qa.2 qb.2⟩

lemma per_coprime {a b : ℕ} (h : Nat.Coprime a b) : per (a * b) = Nat.lcm (per a) (per b) := by
  apply Nat.dvd_antisymm
  · have q := per_lcm a b
    rwa [h.lcm_eq_mul] at q
  · exact Nat.lcm_dvd (per_mono (dvd_mul_right a b)) (per_mono (dvd_mul_left b a))

lemma per_lift (p e : ℕ) (he : 1 ≤ e) : per (p ^ e) ∣ per p * p ^ (e - 1) := by
  set t := per p with ht
  have base : ((p : ℕ) : QuadraticAlgebra ℤ 1 1) ∣ (w : QuadraticAlgebra ℤ 1 1) ^ t - 1 := by
    obtain ⟨h1, h2⟩ := P_per p
    rw [← ht] at h1 h2
    have d1 : (p : ℤ) ∣ (Nat.fib t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h1
    have d2 : (p : ℤ) ∣ (Nat.fib (t + 1) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h2, sub_self]
    obtain ⟨x, hx⟩ := d1
    obtain ⟨y, hy⟩ := d2
    refine ⟨⟨y - x, x⟩, ?_⟩
    rw [w_pow]
    ext
    · simp
      linear_combination hy - hx
    · simp [hx]
  have lift := dvd_sub_pow_of_dvd_sub base (e - 1)
  rw [one_pow, ← pow_mul, show e - 1 + 1 = e by omega] at lift
  obtain ⟨q, hq⟩ := lift
  rw [per_dvd_iff]
  set T := t * p ^ (e - 1) with hT
  rw [w_pow, ← Nat.cast_pow] at hq
  have hM : ((p ^ e : ℕ) : ZMod (p ^ e)) = 0 := ZMod.natCast_self _
  generalize p ^ e = M at hq hM ⊢
  have h1 := congrArg QuadraticAlgebra.re hq
  have h2 := congrArg QuadraticAlgebra.im hq
  simp at h1 h2
  have f0 : (Nat.fib T : ZMod M) = 0 := by
    have c := congrArg (fun v : ℤ => (v : ZMod M)) h2
    push_cast at c
    rw [c, hM, zero_mul]
  refine ⟨f0, ?_⟩
  have c := congrArg (fun v : ℤ => (v : ZMod M)) h1
  push_cast at c
  rw [f0, sub_zero, hM, zero_mul] at c
  exact sub_eq_zero.1 c

lemma prime_period_bound (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : per p ∣ p - 1 ∨ per p ∣ 2 * (p + 1) := by
  rcases frobenius p hp h5 with wp | wp
  · left
    apply orderOf_dvd_of_pow_eq_one
    have c : (w : Q p) ^ (p - 1) * w = w := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
    have d := congrArg (fun t => t * ((w : Q p) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  · right
    apply orderOf_dvd_of_pow_eq_one
    have m : (w : Q p) ^ (p + 1) = -1 := by
      rw [pow_succ, wp]
      linear_combination (-1 : Q p) * (w_mul_inv (R := ZMod p))
    rw [mul_comm, pow_mul, m, neg_one_sq]

lemma prime_power_quarter {p e : ℕ} (pp : p.Prime) (hp : 7 ≤ p) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ per (p ^ e) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have odd := Nat.odd_iff.1 (pp.odd_of_ne_two (by omega))
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (hd : 0 < d) (hle : 2 * d ≤ p + 1) (hdiv : per p ∣ 4 * d) :
      ∃ u : ℕ, 0 < u ∧ per (p ^ (s + 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ (s+1) := by
    refine ⟨d * p ^ s, by positivity, ?_, ?_⟩
    · simpa only [mul_assoc] using lift.trans (Nat.mul_dvd_mul hdiv (dvd_refl (p ^ s)))
    · have rel : 7 * d ≤ 4 * p := by omega
      calc
        7 * (d * p ^ s) = (7 * d) * p ^ s := by ring
        _ ≤ (4 * p) * p ^ s := Nat.mul_le_mul_right _ rel
        _ = 4 * p ^ (s + 1) := by ring
  rcases prime_period_bound p pp (by omega) with h | h
  · have eqn : 4 * ((p - 1) / 2) = (p - 1) * 2 := by omega
    apply aux ((p - 1) / 2) (by omega) (by omega)
    rw [eqn]
    exact h.trans (dvd_mul_right _ _)
  · have eqn : 4 * ((p + 1) / 2) = 2 * (p + 1) := by omega
    exact aux ((p + 1) / 2) (by omega) (by omega) (eqn ▸ h)

lemma large_prime_factor_bound (m : ℕ) (hm : 1 < m)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → 7 ≤ p) :
    ∃ u : ℕ, 0 < u ∧ per m ∣ 4 * u ∧ 7 * u ≤ 4 * m ∧
      ((¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p ^ e) → 3 * u ≤ m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he =>
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp (good p pp (dvd_pow_self p he.ne')) he
    exact ⟨u, hu, hd, hb, fun h => (h ⟨p, e, pp, he, rfl⟩).elim⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u, hu, du, bu, _⟩ := ia ha (fun p pp pd => good p pp (pd.trans (dvd_mul_right _ _)))
    obtain ⟨v, hv, dv, bv, _⟩ := ib hb (fun p pp pd => good p pp (pd.trans (dvd_mul_left _ _)))
    have product_bound := Nat.mul_le_mul bu bv
    have strong : 3 * (u * v) ≤ a * b := by nlinarith only [product_bound]
    refine ⟨u * v, by positivity, ?_, by omega, fun _ => strong⟩
    rw [per_coprime cop]
    apply Nat.lcm_dvd
    · exact du.trans ⟨v, by ring⟩
    · exact dv.trans ⟨u, by ring⟩

lemma broad_quarter {p e : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ per (p ^ e) ∣ 4*u ∧ 3*u ≤ 2*p^e := by
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have d3 : per 3 ∣ 8 := (per_dvd_iff _ _).2 (by decide)
    have lift := per_lift 3 (s+1) (by omega)
    simp only [Nat.add_sub_cancel] at lift
    refine ⟨2*3^s, by positivity, ?_, ?_⟩
    · rw [show 4 * (2 * 3 ^ s) = 8 * 3 ^ s by ring]
      exact lift.trans (Nat.mul_dvd_mul d3 (dvd_refl (3 ^ s)))
    · rw [pow_succ]
      omega
  · have large : 7 ≤ p := by
      by_contra! small
      have := pp.two_le
      interval_cases p <;> contradiction
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp large he
    exact ⟨u, hu, hd, by omega⟩

lemma compound_return {a b u v : ℕ} (cop : a.Coprime b)
    (da : per a ∣ 4*u) (db : per b ∣ 4*v) : per (a*b) ∣ 4*(u*v) := by
  rw [per_coprime cop]
  exact Nat.lcm_dvd (da.trans ⟨v, by ring⟩) (db.trans ⟨u, by ring⟩)

lemma prime_types {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) :
    (w : Q p)^p=w ∨ (w : Q p)^(p+1) = -1 := by
  by_cases small : p ≤ 5
  · have hp : p=3 := by
      have := pp.two_le
      interval_cases p <;> first | omega | (revert pp; decide)
    subst p
    right
    rw [w_pow]
    ext <;> decide
  · rcases frobenius p pp (by omega) with f | f
    · exact Or.inl f
    · right
      rw [pow_succ, f]
      linear_combination -w_mul_inv (R := ZMod p)

lemma split_div {p : ℕ} (hp : 0 < p) (hs : (w : Q p)^p=w) : per p ∣ p-1 := by
  apply orderOf_dvd_of_pow_eq_one
  have hu : IsUnit (w : Q p) := isUnit_iff_exists_inv.mpr ⟨w-1, w_mul_inv⟩
  apply hu.mul_right_cancel
  rw [← pow_succ, show p-1+1=p by omega, hs, one_mul]

lemma inert_size {q : ℕ} (qq : q.Prime) (q3 : 3 ≤ q) (hi : (w : Q q)^(q+1) = -1) :
    per q = 2*(q+1) ∨ ∃ u : ℕ, 0 < u ∧ per q ∣ 4*u ∧ 6*u ≤ q+1 := by
  have hd : per q ∣ 2*(q+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hi, neg_one_sq]
  obtain ⟨s, hs⟩ := hd
  have hpos : 0 < per q := by
    by_contra! hz
    have eq : per q = 0 := by omega
    rw [eq, zero_mul] at hs
    omega
  have spos : 0 < s := by
    by_contra! hz
    have eq : s = 0 := by omega
    rw [eq, mul_zero] at hs
    omega
  by_cases s1 : s=1
  · left
    simpa [s1] using hs.symm
  have so : ¬ 2 ∣ s := by
    rintro ⟨k,hk⟩
    have d : per q ∣ q+1 := ⟨k, by rw [hk] at hs; nlinarith only [hs]⟩
    have id := orderOf_dvd_iff_pow_eq_one.1 (show orderOf (w : Q q) ∣ q+1 from d)
    rw [hi] at id
    have c := congrArg QuadraticAlgebra.re id
    simp only [re_neg, re_one] at c
    have z : (2 : ZMod q) = 0 := by linear_combination -c
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).1 z)
    omega
  have cop : Nat.Coprime 4 s := (Nat.prime_two.coprime_iff_not_dvd.2 so).pow_left 2
  have odd := Nat.odd_iff.1 (qq.odd_of_ne_two (by omega))
  have d4 : 4 ∣ per q := cop.dvd_of_dvd_mul_right (hs ▸ (by omega : 4 ∣ 2*(q+1)))
  obtain ⟨u, hu⟩ := d4
  have s3 : 3 ≤ s := by omega
  right
  refine ⟨u, by omega, hu ▸ dvd_refl _, ?_⟩
  rw [hu] at hs
  nlinarith only [hs, Nat.mul_le_mul_left (4*u) s3]

end A214785

namespace A214785
open QuadraticAlgebra A214786

lemma endpoint {n : ℕ} (h : IsLeast (S n) (n + 6)) : n ∣ Nat.fib (n + 5) + 3 :=
  h.1.2

lemma period_bound {n P : ℕ} (h : IsLeast (S n) (n + 6)) (hP : 4 < P)
    (h0 : Nat.fib P ≡ 0 [MOD n]) (h1 : Nat.fib (P + 1) ≡ 1 [MOD n]) :
    n + 9 ≤ P := by
  obtain ⟨j, hd⟩ : ∃ j : ℕ, P = j + 4 := ⟨P - 4, by omega⟩
  subst P
  have fib_four : Nat.fib (j + 4) = Nat.fib j * 2 + Nat.fib (j + 1) * 3 := Nat.fib_add j 3
  have fib_five : Nat.fib (j + 4 + 1) = Nat.fib j * 3 + Nat.fib (j + 1) * 5 := Nat.fib_add j 4
  have identity : Nat.fib j + 3 * Nat.fib (j + 4 + 1) = 5 * Nat.fib (j + 4) := by
    rw [fib_five, fib_four]
    ring
  have ha : Nat.fib j + 3 ≡ Nat.fib j + 3 * Nat.fib (j + 4 + 1) [MOD n] := by
    simpa using (h1.symm.mul_left 3).add_left (Nat.fib j)
  have hb : Nat.fib j + 3 ≡ 0 [MOD n] := by
    rw [identity] at ha
    exact ha.trans (by simpa using h0.mul_left 5)
  have hk : j + 1 ∈ S n := ⟨by omega, by simpa using Nat.modEq_zero_iff_dvd.mp hb⟩
  have := h.2 hk
  omega

lemma even_period_bound {n P : ℕ} (h : IsLeast (S n) (n + 6)) (hn : Even n)
    (hP : 4 < P) (h0 : Nat.fib P ≡ 0 [MOD n]) (h1 : Nat.fib (P + 1) ≡ 1 [MOD n]) :
    2 * (n + 5) ≤ P := by
  have lower := period_bound h hP h0 h1
  have hf0 := (ZMod.natCast_eq_natCast_iff _ _ n).2 h0
  have hf1 := (ZMod.natCast_eq_natCast_iff _ _ n).2 h1
  simp only [Nat.cast_zero, Nat.cast_one] at hf0 hf1
  have iz : (Int.fib (P : ℤ) : ZMod n) = 0 := by simpa using hf0
  have io : (Int.fib ((P : ℤ) + 1) : ZMod n) = 1 := by
    rw [show (P : ℤ) + 1 = ((P + 1 : ℕ) : ℤ) by simp, Int.fib_natCast, Int.cast_natCast]
    exact hf1
  have periodic (a : ℤ) : (Int.fib (a + P) : ZMod n) = (Int.fib a : ZMod n) := by
    rw [Int.fib_add]
    simp only [Int.cast_add, Int.cast_mul, iz, io, mul_zero, mul_one, zero_add]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, P = j + (n + 5) := ⟨P - (n + 5), by omega⟩
  have shift := periodic (-((n + 5 : ℕ) : ℤ))
  have ind_eq : -((n + 5 : ℕ) : ℤ) + P = (j : ℤ) := by omega
  have even_exp : Even (n + 5 + 1) := by
    obtain ⟨b, hb⟩ := hn
    exact ⟨b + 3, by omega⟩
  have fib_reflect : (Nat.fib j : ZMod n) = (Nat.fib (n + 5) : ZMod n) := by
    rw [ind_eq, Int.fib_neg_natCast, even_exp.neg_one_pow, one_mul] at shift
    simpa using shift
  have dj : n ∣ Nat.fib j + 3 := by
    have de := (ZMod.natCast_eq_zero_iff _ _).2 (endpoint h)
    apply (ZMod.natCast_eq_zero_iff _ n).1
    push_cast at de ⊢
    rwa [fib_reflect]
  have hk : j + 1 ∈ S n := ⟨by omega, by simpa using dj⟩
  have := h.2 hk
  omega



lemma short_return {n N : ℕ} (h : IsLeast (S n) (n + 6)) (hN : 0 < N) (d : per n ∣ N)
    (small : N ≤ n+4) : False := by
  let P := (4 / N + 1) * N
  have step : P = N * (4 / N) + N := by dsimp [P]; ring
  have hm := Nat.mod_add_div 4 N
  have hr := Nat.mod_lt 4 hN
  have hP : 4 < P := by omega
  have dp : per n ∣ P := d.trans (dvd_mul_left _ _)
  obtain ⟨f0,f1⟩ := (per_dvd_iff _ _).1 dp
  have h0 : Nat.fib P ≡ 0 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f0)
  have h1 : Nat.fib (P + 1) ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f1)
  have := period_bound h hP h0 h1
  omega



end A214785

namespace A214785
open QuadraticAlgebra A214786

lemma root_separation {p e : ℕ} (pp : p.Prime) (he : 0 < e) (hne : p ≠ 7)
    (x : ZMod (p ^ e)) (hx : (x - 5) * (x + 2) = 0) : x = 5 ∨ x = -2 := by
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have nz (z : ZMod (p ^ e)) (hz : f z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow pp he).2
    intro d
    apply hz
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact d
  by_cases h1 : f (x - 5) = 0
  · have h2 : f (x + 2) ≠ 0 := by
      intro h2
      rw [map_sub, map_ofNat] at h1
      rw [map_add, map_ofNat] at h2
      have c : (7 : ZMod p) = 0 := by linear_combination h2 - h1
      have d : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp c
      exact hne (((Nat.dvd_prime (by decide : Nat.Prime 7)).1 d).resolve_left pp.ne_one)
    left
    exact sub_eq_zero.mp ((nz _ h2).mul_right_cancel (by simpa using hx))
  · right
    have c : x + 2 = 0 := (nz _ h1).mul_left_cancel (by simpa using hx)
    linear_combination c

lemma local_branches {n p e : ℕ} (h : IsLeast (S n) (n + 6)) (od : Odd n)
    (pp : p.Prime) (he : 0 < e) (hne : p ≠ 7) (divs : p ^ e ∣ n) :
    per (p ^ e) ∣ n + 9 ∨ per (p ^ e) ∣ 2 * (n + 1) := by
  let M := p ^ e
  let x := (w : Q M) ^ (n+5)
  have fiz : x.im = -3 := by
    have d := (ZMod.natCast_eq_zero_iff _ _).2 (divs.trans (endpoint h))
    push_cast at d
    simp only [x, w_pow]
    linear_combination d
  have nw : (w : Q M).norm = -1 := by norm_num [norm_def, w]
  have ev : Even (n + 5) := by
    obtain ⟨k, hk⟩ := od
    exact ⟨k + 3, by omega⟩
  have nn : x.norm = 1 := by change ((w : Q M) ^ (n + 5)).norm = 1; rw [map_pow, nw, ev.neg_one_pow]
  rw [norm_def, fiz] at nn
  have prod : (x.re - 5) * (x.re + 2) = 0 := by linear_combination nn
  rcases root_separation pp he hne x.re prod with v | v
  · left
    have xv : x = ⟨5, -3⟩ := by ext <;> assumption
    apply orderOf_dvd_of_pow_eq_one
    change (w : Q M) ^ (n + 5 + 4) = 1
    rw [pow_add]
    change x * w ^ 4 = 1
    rw [xv, w_pow]
    ext <;> norm_num [re_mul, im_mul]
  · right
    have xv : x = -(w : Q M) ^ 4 := by
      rw [w_pow]
      ext <;> norm_num [v, fiz]
    have unit : IsUnit (w : Q M) := isUnit_iff_exists_inv.mpr ⟨w - 1, w_mul_inv⟩
    have ew : (w : Q M) ^ (n + 1) = -1 := (unit.pow 4).mul_right_cancel (by
      rw [← pow_add, neg_one_mul]
      exact xv)
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, ew, neg_one_sq]

lemma no_lift {n p e : ℕ} (h : IsLeast (S n) (n + 6)) (od : Odd n)
    (pp : p.Prime) (he : 0 < e) (h2 : p ≠ 2) (not_three : p ≠ 3) (not_seven : p ≠ 7)
    (divs : p ^ e ∣ n) : per (p ^ e) ∣ per p := by
  have pn := (dvd_pow_self p he.ne').trans divs
  have cop : Nat.Coprime p (per (p ^ e)) := by
    apply pp.coprime_iff_not_dvd.2
    intro bad
    rcases local_branches h od pp he not_seven divs with d | d
    · have x : p ∣ 3 := pp.dvd_of_dvd_pow (show p ∣ 3^2 from (Nat.dvd_add_right pn).1 (bad.trans d))
      exact not_three (((Nat.dvd_prime (by decide : Nat.Prime 3)).1 x).resolve_left pp.ne_one)
    · rcases pp.dvd_mul.1 (bad.trans d) with x | x
      · exact h2 (((Nat.dvd_prime (by decide : Nat.Prime 2)).1 x).resolve_left pp.ne_one)
      · exact pp.not_dvd_one ((Nat.dvd_add_right pn).1 x)
  exact (cop.symm.pow_right (e-1)).dvd_of_dvd_mul_right (per_lift p e he)

end A214785

namespace A214785
open QuadraticAlgebra A214786

lemma conjugate_pow {R : Type} [CommRing R] (j : ℕ) :
    (1-(w : QuadraticAlgebra R 1 1))^j =
      ⟨(Nat.fib (j+1) : R),-(Nat.fib j : R)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ,ih]
    ext <;> simp [w,re_mul,im_mul,Nat.fib_add_two] <;> ring

/-- A fixed cofactor bounds the possible underlying primes, uniformly
in their exponent. The two integer expressions are the two Frobenius
images of the terminal Fibonacci state. -/
lemma cofactor_test {p e c : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (c*p^e)) (c*p^e+6)) :
    p ∣ Nat.fib (c+5)+3 ∨ 5*Nat.fib (c+1)+3 ≡ 8*Nat.fib c [MOD p] := by
  have dz := (ZMod.natCast_eq_zero_iff _ p).2
    (((dvd_pow_self p ep.ne').trans (dvd_mul_left (p^e) c)).trans (endpoint h))
  push_cast at dz
  have endval : (((w : Q p)^(c*p^e+5)).im)+3=0 := by simpa only [w_pow] using dz
  rw [pow_add,Nat.mul_comm c (p^e),pow_mul] at endval
  rcases frobenius_iterate pp big e with same|conj
  · left
    rw [same,←pow_add,w_pow] at endval
    apply (ZMod.natCast_eq_zero_iff _ p).1
    push_cast
    exact endval
  · right
    rw [conj,conjugate_pow,w_pow] at endval
    apply (ZMod.natCast_eq_natCast_iff _ _ p).1
    push_cast
    norm_num [im_mul] at endval
    linear_combination endval

end A214785

namespace A214785
open A214786

lemma period_obstruction {n m T a : ℕ} (h : IsLeast (S n) (n + 6)) (hm : m ∣ n)
    (per : Function.Periodic (fun j => Nat.fib j % m) T) (ha : (n + 5) % T = a)
    (bad : (Nat.fib a % m + 3 % m) % m ≠ 0) : False := by
  have d := Nat.dvd_iff_mod_eq_zero.mp (hm.trans (endpoint h))
  rw [Nat.add_mod, ← per.map_mod_nat (n + 5), ha] at d
  exact bad d


lemma five_excluded {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 5 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=5) (t:=20) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (5*j+5)%20 = (5*(j%4)+5)%20 := by omega
  apply period_obstruction h (dvd_mul_right 5 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((5*q.val+5)%20)%5+3%5)%5≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma six_excluded {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 6 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=6) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (6*j+5)%24 = (6*(j%4)+5)%24 := by omega
  apply period_obstruction h (dvd_mul_right 6 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((6*q.val+5)%24)%6+3%6)%6≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma eight_excluded {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 8 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=8) (t:=12) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (8*j+5)%12 = (8*(j%3)+5)%12 := by omega
  have notSix := six_excluded h
  have good : j%3≠0 := by intro z; apply notSix; omega
  apply period_obstruction h (dvd_mul_right 8 j) cyc eq
  generalize v : j%3=b at *
  have bound : b<3 := v ▸ Nat.mod_lt j (by decide)
  interval_cases b <;> first | contradiction | decide

lemma exclude_81 {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 81 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=81) (t:=216) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (81*j+5)%216 = (81*(j%8)+5)%216 := by omega
  apply period_obstruction h (dvd_mul_right 81 j) cyc eq
  have tab : ∀ q : Fin 8, (Nat.fib ((81*q.val+5)%216)%81+3%81)%81≠0 := by decide +kernel
  exact tab ⟨j%8,Nat.mod_lt _ (by decide)⟩

lemma exclude_343 {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 343 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=343) (t:=784) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (343*j+5)%784 = (343*(j%16)+5)%784 := by omega
  apply period_obstruction h (dvd_mul_right 343 j) cyc eq
  have tab : ∀ q : Fin 16, (Nat.fib ((343*q.val+5)%784)%343+3%343)%343≠0 := by decide +kernel
  exact tab ⟨j%16,Nat.mod_lt _ (by decide)⟩

end A214785

namespace A214785
open A214786

set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 2, for every positive exponent. -/
lemma fixed_2 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (2*p^e)) (2*p^e+6)) : False := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 2 * 2 * 2 * 2 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 2 ≤ 5*Nat.fib (2+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 5 at d
    simp only [Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 5)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 4, for every positive exponent. -/
lemma fixed_4 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (4*p^e)) (4*p^e+6)) : p=37 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 37 at d
    simp only [Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 37)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 4 ≤ 5*Nat.fib (4+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 2 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 9, for every positive exponent. -/
lemma fixed_9 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (9*p^e)) (9*p^e+6)) : p=19 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 2 * 2 * 5 * 19 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 5),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 19)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 9 ≤ 5*Nat.fib (9+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 3 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 27, for every positive exponent. -/
lemma fixed_27 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (27*p^e)) (27*p^e+6)) : p=17 ∨ p=19 ∨ p=281 ∨ p=521 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 2 * 2 * 2 * 3 * 17 * 19 * 281 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 17),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 19),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 281)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 27 ≤ 5*Nat.fib (27+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 17 * 521 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 17),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 521)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 49, for every positive exponent. -/
lemma fixed_49 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (49*p^e)) (49*p^e+6)) : p=7 ∨ p=23 ∨ p=59 ∨ p=2161 ∨ p=3001 ∨ p=19489 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 5 * 5 * 59 * 3001 * 19489 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 5),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 59),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3001),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 19489)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 49 ≤ 5*Nat.fib (49+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 2 * 2 * 2 * 2 * 3 * 3 * 7 * 7 * 23 * 2161 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 7),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 23),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2161)] at d
    omega

end A214785

namespace A214785
open A214786

lemma even_factor {c m : ℕ} (base : c=2 ∨ c=4) (odd : ¬ 2 ∣ m)
    (h : IsLeast (S (c*m)) (c*m+6)) : False := by
  have ce : Even c := by rcases base with rfl|rfl <;> decide
  have ev : Even (c*m) := ce.mul_right m
  have hm : 1 < m := by
    by_contra! small
    interval_cases m <;> rcases base with rfl|rfl
    all_goals first
      | exact five_excluded h (by decide)
      | have z := h.2 (show 2 ∈ S _ from ⟨by decide, by decide⟩); omega
  have good (p : ℕ) (pp : p.Prime) (d : p ∣ m) : 7≤p := by
    have h3 : ¬3 ∣ m := by
      intro hd
      apply six_excluded h
      rcases base with rfl|rfl <;> omega
    have h5 : ¬5 ∣ m := fun hd => five_excluded h (hd.trans (dvd_mul_left _ c))
    have lb := pp.two_le
    by_contra! small
    interval_cases p <;> contradiction
  have npow : ¬ ∃ p e : ℕ, p.Prime ∧ 0<e ∧ m=p^e := by
    rintro ⟨p,e,pp,ep,rfl⟩
    have lb := good p pp (dvd_pow_self _ ep.ne')
    rcases base with rfl|rfl
    · exact fixed_2 pp (by omega) ep h
    · have eq := fixed_4 pp (by omega) ep h
      subst p
      have rr : 37^e % 6=1 := by simpa [Nat.ModEq] using (show 37 ≡ 1 [MOD 6] by decide).pow e
      apply period_obstruction h (dvd_mul_right 4 _) (period_fib (m:=4) (t:=6) (by decide) (by decide))
        (show (4*37^e+5)%6=3 by omega) (by decide)
  obtain ⟨u,hu,du,_,strong⟩ := large_prime_factor_bound m hm good
  have ub := strong npow
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have cop : c.Coprime m := by rcases base with rfl|rfl; exact c2; exact c2.pow_left 2
  have dc : per c ∣ 12 := by
    rcases base with rfl|rfl <;> exact (per_dvd_iff _ _).2 (by decide)
  have full : per (c*m) ∣ 12*u := by
    rw [per_coprime cop]
    exact Nat.lcm_dvd (dc.trans (dvd_mul_right _ _)) (du.trans ⟨3,by ring⟩)
  obtain ⟨f0,f1⟩ := (per_dvd_iff _ _).1 full
  have h0 : Nat.fib (12*u) ≡ 0 [MOD c*m] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f0)
  have h1 : Nat.fib (12*u+1) ≡ 1 [MOD c*m] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f1)
  have lower := even_period_bound h ev (by omega) h0 h1
  rcases base with rfl|rfl <;> omega

lemma all_odd {n : ℕ} (h : IsLeast (S n) (n+6)) : Odd n := by
  rcases Nat.even_or_odd n with ev|od
  · exfalso
    have eight := eight_excluded h
    by_cases four : 4 ∣ n
    · obtain ⟨m,rfl⟩ := four
      exact even_factor (Or.inr rfl) (by omega) h
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ev
      exact even_factor (Or.inl rfl) (by omega) h
  · exact od

end A214785

namespace A214785
open QuadraticAlgebra A214786

def bitIndex : List Bool → ℕ
  | [] => 0
  | b::bs => 2*bitIndex bs + if b then 1 else 0

def bitState (n : ℕ) : List Bool → Q n
  | [] => 1
  | b::bs =>
    let t := bitState n bs
    if b then t*t*w else t*t

lemma bitState_eq (n : ℕ) (bits : List Bool) : bitState n bits=(w : Q n)^bitIndex bits := by
  induction bits with
  | nil => simp [bitIndex,bitState]
  | cons b bs ih =>
    cases b <;> simp [bitState,bitIndex,ih,pow_add,pow_succ,show 2*bitIndex bs=bitIndex bs+bitIndex bs by omega]

lemma bit_hit (n : ℕ) (bs : List Bool) :
    n ∣ Nat.fib (bitIndex bs)+3 ↔ (bitState n bs).im+3=0 := by
  simp only [bitState_eq,w_pow,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_ofNat]

lemma negative_certificate {n : ℕ} (b earlier : List Bool) (idx : bitIndex b=n+5)
    (ok : (bitState n b).im+3≠0 ∨ (bitIndex earlier<n+5 ∧ (bitState n earlier).im+3=0)) :
    ¬ IsLeast (S n) (n+6) := by
  intro h
  rcases ok with bad|⟨lt,hit⟩
  · exact bad ((bit_hit n b).1 (idx ▸ endpoint h))
  · have v := h.2 (show bitIndex earlier+1 ∈ S n from ⟨by omega,by simpa using (bit_hit n earlier).2 hit⟩)
    omega

end A214785

namespace A214785
open A214786

lemma excluded_9 : ¬ IsLeast (S 9) (9+6) :=
  negative_certificate [false,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_21 : ¬ IsLeast (S 21) (21+6) :=
  negative_certificate [false,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_27 : ¬ IsLeast (S 27) (27+6) :=
  negative_certificate [false,false,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_45 : ¬ IsLeast (S 45) (45+6) :=
  negative_certificate [false,true,false,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_49 : ¬ IsLeast (S 49) (49+6) :=
  negative_certificate [false,true,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_63 : ¬ IsLeast (S 63) (63+6) :=
  negative_certificate [false,false,true,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_81 : ¬ IsLeast (S 81) (81+6) :=
  negative_certificate [false,true,true,false,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_135 : ¬ IsLeast (S 135) (135+6) :=
  negative_certificate [false,false,true,true,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_147 : ¬ IsLeast (S 147) (147+6) :=
  negative_certificate [false,false,false,true,true,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_171 : ¬ IsLeast (S 171) (171+6) :=
  negative_certificate [false,false,false,false,true,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_189 : ¬ IsLeast (S 189) (189+6) :=
  negative_certificate [false,true,false,false,false,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_243 : ¬ IsLeast (S 243) (243+6) :=
  negative_certificate [false,false,false,true,true,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_245 : ¬ IsLeast (S 245) (245+6) :=
  negative_certificate [false,true,false,true,true,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_343 : ¬ IsLeast (S 343) (343+6) :=
  negative_certificate [false,false,true,true,true,false,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_441 : ¬ IsLeast (S 441) (441+6) :=
  negative_certificate [false,true,true,true,true,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_459 : ¬ IsLeast (S 459) (459+6) :=
  negative_certificate [false,false,false,false,true,false,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_513 : ¬ IsLeast (S 513) (513+6) :=
  negative_certificate [false,true,true,false,false,false,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_729 : ¬ IsLeast (S 729) (729+6) :=
  negative_certificate [false,true,true,true,true,false,true,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_1127 : ¬ IsLeast (S 1127) (1127+6) :=
  negative_certificate [false,false,true,true,false,true,true,false,false,false,true] [false,false,true,true,true] (by decide) (by decide +kernel)

lemma excluded_1323 : ¬ IsLeast (S 1323) (1323+6) :=
  negative_certificate [false,false,false,false,true,true,false,false,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_2401 : ¬ IsLeast (S 2401) (2401+6) :=
  negative_certificate [false,true,true,false,false,true,true,false,true,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_2891 : ¬ IsLeast (S 2891) (2891+6) :=
  negative_certificate [false,false,false,false,true,false,true,false,true,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_7587 : ¬ IsLeast (S 7587) (7587+6) :=
  negative_certificate [false,false,false,true,false,true,false,true,true,false,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_14067 : ¬ IsLeast (S 14067) (14067+6) :=
  negative_certificate [false,false,false,true,true,true,true,true,false,true,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_105889 : ¬ IsLeast (S 105889) (105889+6) :=
  negative_certificate [false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_147049 : ¬ IsLeast (S 147049) (147049+6) :=
  negative_certificate [false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_954961 : ¬ IsLeast (S 954961) (954961+6) :=
  negative_certificate [false,true,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true] [false] (by decide) (by decide +kernel)

lemma finite_exclusions {n : ℕ} (mem : n ∈ ([9,21,27,45,49,63,81,135,147,171,189,243,245,343,441,459,513,729,1127,1323,2401,2891,7587,14067,105889,147049,954961] : List ℕ)) : ¬ IsLeast (S n) (n+6) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded_9
  · exact excluded_21
  · exact excluded_27
  · exact excluded_45
  · exact excluded_49
  · exact excluded_63
  · exact excluded_81
  · exact excluded_135
  · exact excluded_147
  · exact excluded_171
  · exact excluded_189
  · exact excluded_243
  · exact excluded_245
  · exact excluded_343
  · exact excluded_441
  · exact excluded_459
  · exact excluded_513
  · exact excluded_729
  · exact excluded_1127
  · exact excluded_1323
  · exact excluded_2401
  · exact excluded_2891
  · exact excluded_7587
  · exact excluded_14067
  · exact excluded_105889
  · exact excluded_147049
  · exact excluded_954961

end A214785

namespace A214785
open A214786

lemma power_cases {n p e : ℕ} (h : IsLeast (S n) (n+6)) (pp : p.Prime)
    (lb : 3≤p) (p5 : p≠5) (ep : 0<e) (d : p^e ∣ n) :
    e=1 ∨ (p^e=9 ∨ p^e=27 ∨ p^e=49) ∨
      ∃ u : ℕ, 0<u ∧ per (p^e) ∣ 4*u ∧ 4*u≤p^e := by
  by_cases single : e=1
  · exact Or.inl single
  right
  by_cases p3 : p=3
  · subst p
    left
    have bound : e≤3 := by
      by_contra! big
      exact exclude_81 h ((show 3^4 ∣ 3^e from pow_dvd_pow _ big).trans d)
    interval_cases e <;> simp_all
  by_cases p7 : p=7
  · subst p
    left
    have bound : e≤2 := by
      by_contra! big
      exact exclude_343 h ((show 7^3 ∣ 7^e from pow_dvd_pow _ big).trans d)
    interval_cases e <;> simp_all
  right
  obtain ⟨u,hu,du,bu⟩ := broad_quarter pp (by omega) p5 (e:=1) (by decide)
  simp only [pow_one] at du bu
  have L := no_lift h (all_odd h) pp ep (by omega) p3 p7 d
  have power := Nat.pow_le_pow_right pp.pos (by omega : 2≤e)
  have triple : 3*p ≤ p^2 := by nlinarith only [Nat.mul_le_mul_right p lb]
  exact ⟨u,hu,L.trans du,by omega⟩

lemma prime_power_case {p e : ℕ} (pp : p.Prime) (ep : 0<e)
    (h : IsLeast (S (p^e)) (p^e+6)) : (p^e).Prime := by
  have d := dvd_pow_self p ep.ne'
  have p2 : p≠2 := by
    intro eq
    subst p
    have od := Nat.odd_iff.1 (all_odd h)
    omega
  have p5 : p≠5 := fun eq => five_excluded h (eq ▸ d)
  have lb := pp.two_le
  rcases power_cases h pp (by omega) p5 ep (dvd_refl _) with one|special|⟨u,hu,du,bu⟩
  · simpa [one] using pp
  · rcases special with eq|eq|eq <;> rw [eq] at h
    · exact (excluded_9 h).elim
    · exact (excluded_27 h).elim
    · exact (excluded_49 h).elim
  · exact (short_return h (by omega) du (by omega)).elim

end A214785

namespace A214785
open QuadraticAlgebra A214786

lemma shape {n : ℕ} (h : IsLeast (S n) (n+6)) (nc : ¬ n.Prime) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ p ∧ 7 ≤ q ∧ p ≠ 5 ∧
      0 < e ∧ 0 < f ∧ n = p^e*q^f := by
  have hn : 1 < n := by
    by_contra! small
    interval_cases n
    · exact five_excluded h (by decide)
    · have := h.2 (show 2 ∈ S 1 from ⟨by decide, by decide⟩)
      omega
  let p := n.minFac
  let e := n.factorization p
  let b := n / p^e
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pn : p ∣ n := Nat.minFac_dvd n
  have he : 0 < e := pp.factorization_pos_of_dvd (by omega) pn
  have split : p^e*b=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have cop0 : Nat.Coprime p b := Nat.coprime_ordCompl pp (by omega)
  have cop := cop0.pow_left e
  have p2 : p ≠ 2 := by
    intro hp
    have od := Nat.odd_iff.1 (all_odd h)
    rw [hp] at pn
    omega
  have p5 : p ≠ 5 := by rintro eq; exact five_excluded h (eq ▸ pn)
  have hp3 : 3 ≤ p := by have := pp.two_le; omega
  have bp : 0 < b := Nat.ordCompl_pos p (by omega)
  have b1 : 1 < b := by
    by_contra! small
    have eb : b=1 := by omega
    rw [eb, mul_one] at split
    exact nc (split ▸ prime_power_case pp he (split.symm ▸ h))
  have qbig (q : ℕ) (qq : q.Prime) (qb : q ∣ b) : p < q ∧ 7 ≤ q := by
    have bn : b ∣ n := split ▸ dvd_mul_left _ _
    have qn := qb.trans bn
    have pq : p ≤ q := Nat.minFac_le_of_dvd qq.one_lt qn
    have neq : p ≠ q := by rintro rfl; exact pp.coprime_iff_not_dvd.1 cop0 qb
    have ne5 : q ≠ 5 := by rintro rfl; exact five_excluded h qn
    have q7 : 7 ≤ q := by
      by_contra! small
      interval_cases q <;> first | omega | (revert qq; decide)
    exact ⟨by omega, q7⟩
  by_cases pow : ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ b = q^f
  · obtain ⟨q, f, qq, hf, eq⟩ := pow
    have qb : q ∣ b := eq ▸ dvd_pow_self q hf.ne'
    obtain ⟨pq, q7⟩ := qbig q qq qb
    exact ⟨p, q, e, f, pp, qq, pq, hp3, q7, p5, he, hf, by rw [← eq, split]⟩
  · obtain ⟨v, hv, dv, _, bv⟩ := large_prime_factor_bound b b1 (fun q pp pd => (qbig q pp pd).2)
    obtain ⟨u, hu, du, bu⟩ := broad_quarter pp p2 p5 he
    have hb := bv pow
    have hh := Nat.mul_le_mul bu hb
    have bound : 4*(u*v) ≤ n+4 := by rw [← split]; nlinarith only [hh]
    exact (short_return h (by positivity) (split ▸ compound_return cop du dv) bound).elim


lemma mixed_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (cop : a.Coprime b)
    (hs : (w : Q a)^a = w) (hi : (w : Q b)^(b+1) = -1)
    (h : IsLeast (S (a*b)) (a*b+6)) : False := by
  have z : a ∣ Nat.fib (a*b+5)+3 := (dvd_mul_right a b).trans (endpoint h)
  have f : (w : Q a)^(a*b+5) = w^(b+5) := by rw [pow_add, pow_mul, hs, pow_add]
  have c := congrArg QuadraticAlgebra.im f
  simp only [w_pow] at c
  have da : a ∣ Nat.fib (b+5)+3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 z
    push_cast at hz ⊢
    rwa [← c]
  have f' : (w : Q b)^(b+5) = -w^4 := by
    change (w : Q b)^(b+1+4) = -w^4
    rw [pow_add, hi, neg_one_mul]
  have c' := congrArg QuadraticAlgebra.im f'
  simp only [w_pow, im_neg] at c'
  have db : b ∣ Nat.fib (b+5)+3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    norm_num at c'
    rw [c']
    ring
  have hh := h.2 (show b+6 ∈ S (a*b) from ⟨by omega, cop.mul_dvd_of_dvd_of_dvd da db⟩)
  have := lt_mul_of_one_lt_left (by omega : 0 < b) ha
  omega

lemma small_partner {a q v u : ℕ} (h : IsLeast (S (a*q)) (a*q+6)) (cop : a.Coprime q)
    (hq : 1 ≤ q) (hv : 0<v) (dv : per a ∣ 4*v) (bv : 3*v ≤ 2*a)
    (hu : 0<u) (du : per q ∣ 4*u) (bu : 6*u ≤ q+1) : False := by
  have hh := Nat.mul_le_mul bv bu
  have ha := Nat.mul_le_mul_left a hq
  apply short_return h (by positivity) (compound_return cop dv du)
  nlinarith only [hh, ha]

lemma cofactor_mod {a q c : ℕ} (d : q+1 ∣ a*q+c) : a ≡ c [MOD q+1] := by
  have da : q+1 ∣ a*q+a := ⟨a, by ring⟩
  exact Nat.ModEq.add_left_cancel' (a*q) ((Nat.modEq_zero_iff_dvd.2 da).trans (Nat.modEq_zero_iff_dvd.2 d).symm)

lemma full_restriction {a q : ℕ} (h : IsLeast (S (a*q)) (a*q+6))
    (qq : q.Prime) (q_ne_seven : q ≠ 7) (full : per q=2*(q+1)) :
    a ≡ 9 [MOD q+1] ∨ a ≡ 1 [MOD q+1] := by
  have d : q^1 ∣ a*q := by simp
  have cases := local_branches h (all_odd h) qq (e:=1) (by decide) q_ne_seven d
  rw [pow_one,full] at cases
  rcases cases with d | d
  · exact Or.inl (cofactor_mod ((dvd_mul_left _ _).trans d))
  · exact Or.inr (cofactor_mod (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d))

lemma partner_power {a q f : ℕ} (h : IsLeast (S (a*q^f)) (a*q^f+6)) (cop : a.Coprime (q^f))
    (qq : q.Prime) (q3 : 3 ≤ q) (q5 : q ≠ 5) (hf : 0 < f)
    (compact : ∃ u : ℕ, 0<u ∧ per a ∣ 4*u ∧ 4*u ≤ a) : False := by
  obtain ⟨u,hu,du,bu⟩ := compact
  obtain ⟨v,hv,dv,bv⟩ := broad_quarter qq (by omega) q5 hf
  have hvq : v ≤ q^f := by omega
  have bound := Nat.mul_le_mul bu hvq
  apply short_return h (by positivity) (compound_return cop du dv)
  nlinarith only [bound]


end A214785

namespace A214785
open QuadraticAlgebra A214786

lemma pair_of_primes {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (hp : 3≤p)
    (pq : p<q) (p5 : p≠5) (q7 : 7≤q) (h : IsLeast (S (p*q)) (p*q+6)) : False := by
  have cop : p.Coprime q := (Nat.coprime_primes pp qq).2 (by omega)
  by_cases small : q≤9
  · have eq : q=7 := by interval_cases q <;> first | rfl | exact (by decide : ¬Nat.Prime _) qq | contradiction
    subst q
    have eq : p=3 := by interval_cases p <;> first | rfl | contradiction
    subst p
    exact excluded_21 h
  rcases prime_types pp (by omega) p5 with ps|pi <;> rcases prime_types qq (by omega) (by omega) with qs|qi
  · have dt : per (p*q) ∣ (p-1)*(q-1) := by
      rw [per_coprime cop]
      exact Nat.lcm_dvd ((split_div pp.pos ps).trans (dvd_mul_right _ _))
        ((split_div qq.pos qs).trans (dvd_mul_left _ _))
    exact short_return h (Nat.mul_pos (by omega) (by omega)) dt
      (by have := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1); omega)
  · exact mixed_pair pp.one_lt qq.one_lt cop ps qi h
  · exact mixed_pair qq.one_lt pp.one_lt cop.symm qs pi (by simpa [Nat.mul_comm] using h)
  · rcases inert_size qq (by omega) qi with full|⟨u,hu,du,bu⟩
    · rcases full_restriction h qq (by omega) full with nine|one
      · change p%(q+1)=9%(q+1) at nine
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nine
        exact (by decide : ¬ Nat.Prime 9) (nine ▸ pp)
      · change p%(q+1)=1%(q+1) at one
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at one
        omega
    · obtain ⟨v,hv,dv,bv⟩ := broad_quarter pp (by omega) p5 (e:=1) (by decide)
      simp only [pow_one] at dv bv
      exact small_partner h cop (by omega) hv dv bv hu du bu

lemma fixed_partner {c q : ℕ} (sp : c=9 ∨ c=27 ∨ c=49) (qq : q.Prime) (q3 : 3≤q)
    (q5 : q≠5) (h : IsLeast (S (c*q)) (c*q+6)) : False := by
  by_cases low : q≤5
  · have eq : q=3 := by interval_cases q <;> first | rfl | contradiction
    subst q
    rcases sp with rfl|rfl|rfl <;> exact finite_exclusions (by decide) h
  rcases sp with rfl|rfl|rfl
  · have eq := fixed_9 qq (by omega) (e:=1) (by decide) (by simpa using h)
    subst q
    exact finite_exclusions (by decide) h
  · have eq := fixed_27 qq (by omega) (e:=1) (by decide) (by simpa using h)
    rcases eq with rfl|rfl|rfl|rfl <;> exact finite_exclusions (by decide) h
  · have eq := fixed_49 qq (by omega) (e:=1) (by decide) (by simpa using h)
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact finite_exclusions (by decide) h

theorem every_term_prime {n : ℕ} (h : IsLeast (S n) (n+6)) : n.Prime := by
  by_contra composite
  obtain ⟨p,q,e,f,pp,qq,pq,lb,q7,p5,ep,fp,rfl⟩ := shape h composite
  have cop : (p^e).Coprime (q^f) := (((Nat.coprime_primes pp qq).2 (by omega)).pow_left e).pow_right f
  have qa := power_cases h qq (by omega) (by omega) fp (dvd_mul_left (q^f) (p^e))
  have pa := power_cases h pp lb p5 ep (dvd_mul_right (p^e) (q^f))
  rcases pa with e1|specialP|compactP
  · subst e
    simp only [pow_one] at h cop
    rcases qa with f1|specialQ|compactQ
    · subst f
      exact pair_of_primes pp qq lb pq p5 q7 (by simpa using h)
    · exact fixed_partner specialQ pp lb p5 (by simpa [Nat.mul_comm] using h)
    · exact partner_power (a:=q^f) (q:=p) (f:=1) (by simpa [Nat.mul_comm] using h)
        (by simpa using cop.symm) pp lb p5 (by decide) compactQ
  · rcases qa with f1|specialQ|compactQ
    · subst f
      exact fixed_partner specialP qq (by omega) (by omega) (by simpa using h)
    · rcases specialP with hp|hp|hp <;> rcases specialQ with hq|hq|hq <;>
        rw [hp,hq] at h <;> exact finite_exclusions (by decide) h
    · exact partner_power (a:=q^f) (q:=p) (f:=e) (by simpa [Nat.mul_comm] using h)
        cop.symm pp lb p5 ep compactQ
  · exact partner_power h cop qq (by omega) (by omega) fp compactP

end A214785

namespace A214786
open OMA.S_oeis_a214786

/-- A positive value of the catalog infimum is attained. -/
lemma attained {n k : ℕ} (eq : A214783 n=k) (pos : 0<k) : IsLeast (S n) k := by
  have nonempty : (S n).Nonempty := by
    by_contra empty
    have emp := Set.not_nonempty_iff_eq_empty.mp empty
    change sInf (S n)=k at eq
    rw [emp,Nat.sInf_empty] at eq
    omega
  rw [←eq]
  exact isLeast_csInf nonempty

lemma small_bounds {n : ℕ} (d : n ∣ 4) : 1≤A214783 n ∧ A214783 n≤2 := by
  have hit : 2 ∈ S n := ⟨by decide, d⟩
  exact ⟨(isLeast_csInf (show (S n).Nonempty from ⟨2,hit⟩)).1.1, Nat.sInf_le hit⟩

end A214786

open A214786 OMA.S_oeis_a214786 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214786.main := by
  intro n hn eq
  by_cases small : n≤4
  · interval_cases n
    · have bounds := small_bounds (n:=1) (by decide)
      omega
    · decide
    · decide
    · have bounds := small_bounds (n:=4) (by decide)
      omega
  rcases eq with left|right
  · exact minus n hn (attained (show A214783 n=n-4 by omega) (by omega))
  · exact A214785.every_term_prime (attained (show A214783 n=n+6 by omega) (by omega))
