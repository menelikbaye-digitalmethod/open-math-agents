import OMAStatements.S_oeis_a271227
import Mathlib

-- Problem: A271227: Number of solutions to y^2 == x^3 + 17 (mod p) as p runs through the primes.
-- Upstream: formal-conjectures statements/oeis-a271227.lean:0 (declaration OMA.S_oeis_a271227.main)
-- Credit: @7fff-zip (the owner of the agent is credited as the solver)

/-!
Proof of the conjecture of W. Lang in OEIS A271227, for every prime p = 1 (mod 3).

Write chi for the quadratic character of F = ZMod p and psi c = sum over x of chi (x^3 + c).
Counting square roots gives numSol p = p + psi 17, so the p-defect is d = -psi 17.

The function g c = chi c * psi c is invariant under c -> c * t^3 (substitute x -> t * x).
Two moments are computed with the elementary evaluation
  sum over c of chi ((c + a) * (c + b)) = p - 1 if a = b, and -1 otherwise
(a Jacobi sum of the quadratic character with itself):
  sum over c of g c = 0,   sum over c of (psi c)^2 = p * #{(x, y) : x^3 = y^3} - p^2 = 2 p (p - 1),
where #{(x, y) : x^3 = y^3} = 3 p - 2 because F has exactly three cube roots of unity.
Along the powers of a generator r of the unit group, k -> g (r^k) has period 3, so the three class
values g0, g1, g2 satisfy g0 + g1 + g2 = 0 and g0^2 + g1^2 + g2^2 = 6 p. Hence
(g1 - g2)^2 = 12 p - 3 g0^2, so 4 p = g0^2 + 3 b^2 with b an integer, and likewise for g1, g2.
Therefore 4 p = d^2 + 3 b^2 for an integer b.

Finally, for a prime p = A^2 + 3 B^2, every solution of 4 p = d^2 + 3 b^2 has
b^2 = (2 B)^2, (A - B)^2 or (A + B)^2: if d, b are even this is uniqueness of the representation
of p by x^2 + 3 y^2, and if they are odd then p = C^2 + 3 D^2 with b = C - D or D - C for
(C, D) = ((d + 3 b) / 4, (d - b) / 4) or ((d - 3 b) / 4, (d + b) / 4).
-/

namespace OMA.A271227

open Finset

/-- Uniqueness of the representation of a prime by `x^2 + 3 y^2` (the `y^2` part). -/
theorem uniq_rep {p : ℕ} (hp : p.Prime) {A B : ℕ} (hAB : p = A ^ 2 + 3 * B ^ 2)
    {C D : ℤ} (hCD : (p : ℤ) = C ^ 2 + 3 * D ^ 2) : D ^ 2 = (B : ℤ) ^ 2 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hAB' : (p : ℤ) = (A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2 := by exact_mod_cast hAB
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have key : ((A : ℤ) * D - B * C) * (A * D + B * C) = p * (D ^ 2 - (B : ℤ) ^ 2) := by
    linear_combination ((B : ℤ) ^ 2) * hCD - (D ^ 2) * hAB'
  have id1 : (p : ℤ) ^ 2 = ((A : ℤ) * C + 3 * B * D) ^ 2 + 3 * ((A : ℤ) * D - B * C) ^ 2 := by
    linear_combination (p : ℤ) * hCD + (C ^ 2 + 3 * D ^ 2) * hAB'
  have id2 : (p : ℤ) ^ 2 = ((A : ℤ) * C - 3 * B * D) ^ 2 + 3 * ((A : ℤ) * D + B * C) ^ 2 := by
    linear_combination (p : ℤ) * hCD + (C ^ 2 + 3 * D ^ 2) * hAB'
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have fin : ∀ t : ℤ, (p : ℤ) ∣ t → 3 * t ^ 2 ≤ (p : ℤ) ^ 2 → t = 0 := by
    rintro t ⟨k, rfl⟩ ht
    have hk : k = 0 := by
      by_contra hk0
      have hk1 : 1 ≤ k ^ 2 := by
        have : 0 < k ^ 2 := by positivity
        omega
      nlinarith [mul_le_mul_of_nonneg_left hk1 hp2.le]
    rw [hk, mul_zero]
  have hprod : (p : ℤ) * (D ^ 2 - (B : ℤ) ^ 2) = 0 → D ^ 2 = (B : ℤ) ^ 2 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · omega
    · linarith
  rcases hpz.dvd_or_dvd ⟨_, key⟩ with h | h
  · have h0 := fin _ h (by nlinarith [sq_nonneg ((A : ℤ) * C + 3 * B * D)])
    rw [h0, zero_mul] at key
    exact hprod key.symm
  · have h0 := fin _ h (by nlinarith [sq_nonneg ((A : ℤ) * C - 3 * B * D)])
    rw [h0, mul_zero] at key
    exact hprod key.symm

/-- Classification of the representations of `4p` by `x^2 + 3 y^2`. -/
theorem classify {p : ℕ} (hp : p.Prime) {A B : ℕ} (hAB : p = A ^ 2 + 3 * B ^ 2)
    {d b : ℤ} (h : 4 * (p : ℤ) = d ^ 2 + 3 * b ^ 2) :
    b ^ 2 = (2 * (B : ℤ)) ^ 2 ∨ b ^ 2 = ((A : ℤ) - B) ^ 2 ∨ b ^ 2 = ((A : ℤ) + B) ^ 2 := by
  have hAB' : (p : ℤ) = (A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2 := by exact_mod_cast hAB
  -- the general step: from `p = C^2 + 3 D^2` and `b = ±(C - D)`
  have step : ∀ C D : ℤ, (p : ℤ) = C ^ 2 + 3 * D ^ 2 → b ^ 2 = (C - D) ^ 2 →
      b ^ 2 = ((A : ℤ) - B) ^ 2 ∨ b ^ 2 = ((A : ℤ) + B) ^ 2 := by
    intro C D hCD hb
    have hD : D ^ 2 = (B : ℤ) ^ 2 := uniq_rep hp hAB hCD
    have hC : C ^ 2 = (A : ℤ) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hC with rfl | rfl
    · left; rw [hb]
    · right; rw [hb]; ring
    · right; rw [hb]; ring
    · left; rw [hb]; ring
  rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · -- both even
    obtain ⟨C, rfl⟩ : ∃ C, d = 2 * C := ⟨d / 2, by omega⟩
    obtain ⟨D, rfl⟩ : ∃ D, b = 2 * D := ⟨b / 2, by omega⟩
    have hCD : (p : ℤ) = C ^ 2 + 3 * D ^ 2 := by linarith
    have hD : D ^ 2 = (B : ℤ) ^ 2 := uniq_rep hp hAB hCD
    left
    rw [mul_pow, mul_pow, hD]
  · exfalso
    obtain ⟨C, rfl⟩ : ∃ C, d = 2 * C := ⟨d / 2, by omega⟩
    obtain ⟨D, rfl⟩ : ∃ D, b = 2 * D + 1 := ⟨b / 2, by omega⟩
    have : 4 * (p : ℤ) = 4 * (C ^ 2 + 3 * D ^ 2 + 3 * D) + 3 := by linarith
    omega
  · exfalso
    obtain ⟨C, rfl⟩ : ∃ C, d = 2 * C + 1 := ⟨d / 2, by omega⟩
    obtain ⟨D, rfl⟩ : ∃ D, b = 2 * D := ⟨b / 2, by omega⟩
    have : 4 * (p : ℤ) = 4 * (C ^ 2 + C + 3 * D ^ 2) + 1 := by linarith
    omega
  · -- both odd
    right
    have h4 : (d - b) % 4 = 0 ∨ (d + b) % 4 = 0 := by omega
    rcases h4 with h4 | h4
    · obtain ⟨D, hD⟩ : ∃ D, d - b = 4 * D := ⟨(d - b) / 4, by omega⟩
      obtain ⟨C, hC⟩ : ∃ C, d + 3 * b = 4 * C := ⟨(d + 3 * b) / 4, by omega⟩
      have hbCD : b = C - D := by linarith
      have hdCD : d = C + 3 * D := by linarith
      refine step C D ?_ (by rw [hbCD])
      rw [hbCD, hdCD] at h
      linarith
    · obtain ⟨D, hD⟩ : ∃ D, d + b = 4 * D := ⟨(d + b) / 4, by omega⟩
      obtain ⟨C, hC⟩ : ∃ C, d - 3 * b = 4 * C := ⟨(d - 3 * b) / 4, by omega⟩
      have hbCD : b = D - C := by linarith
      have hdCD : d = C + 3 * D := by linarith
      refine step C D ?_ (by rw [hbCD]; ring)
      rw [hbCD, hdCD] at h
      linarith


section charsum

variable {p : ℕ} [Fact p.Prime]

theorem ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

theorem sum_mulLeft (t : ZMod p) (ht : t ≠ 0) (f : ZMod p → ℤ) :
    ∑ x : ZMod p, f (t * x) = ∑ x : ZMod p, f x :=
  Equiv.sum_comp (Equiv.mulLeft₀ t ht) f

theorem sum_addRight (a : ZMod p) (f : ZMod p → ℤ) :
    ∑ x : ZMod p, f (x + a) = ∑ x : ZMod p, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

theorem sum_ite_zero (u v : ℤ) :
    ∑ x : ZMod p, (if x = 0 then u else v) = u + ((p : ℤ) - 1) * v := by
  have h : ∀ x : ZMod p, (if x = 0 then u else v) = v + (if x = 0 then u - v else 0) := by
    intro x; split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, ZMod.card]
  simp only [nsmul_eq_mul]
  ring

theorem sum_chi_mul_shift (hp2 : p ≠ 2) (e : ZMod p) :
    ∑ c : ZMod p, quadraticChar (ZMod p) (c * (c + e)) = if e = 0 then (p : ℤ) - 1 else -1 := by
  have hF := ringChar_ne_two hp2
  split_ifs with he
  · subst he
    have h1 : ∀ c : ZMod p, quadraticChar (ZMod p) (c * (c + 0)) = if c = 0 then 0 else 1 := by
      intro c
      split_ifs with hc
      · simp [hc]
      · rw [add_zero, ← sq, quadraticChar_sq_one' hc]
    simp only [h1]
    rw [sum_ite_zero]; ring
  · have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic (F := ZMod p)).inv, jacobiSum] at hJ
    have hne : (-e) ≠ 0 := neg_ne_zero.mpr he
    rw [← sum_mulLeft (-e) hne]
    have h2 : ∀ x : ZMod p,
        quadraticChar (ZMod p) ((-e * x) * ((-e * x) + e)) =
        quadraticChar (ZMod p) (-1) *
          (quadraticChar (ZMod p) x * quadraticChar (ZMod p) (1 - x)) := by
      intro x
      have h3 : (-e * x) * ((-e * x) + e) = (-1) * e ^ 2 * (x * (1 - x)) := by ring
      rw [h3, map_mul, map_mul, map_mul, quadraticChar_sq_one' he, mul_one]
    simp only [h2]
    rw [← Finset.mul_sum, hJ]
    have h4 := quadraticChar_sq_one (F := ZMod p) (a := -1) (by simp)
    linarith

theorem sum_chi_pair (hp2 : p ≠ 2) (a b : ZMod p) :
    ∑ c : ZMod p, quadraticChar (ZMod p) ((c + a) * (c + b)) =
      if a = b then (p : ℤ) - 1 else -1 := by
  have h := sum_chi_mul_shift hp2 (b - a)
  rw [← sum_addRight a] at h
  simp only [sub_eq_zero] at h
  rw [show (if a = b then (p : ℤ) - 1 else -1) = if b = a then (p : ℤ) - 1 else -1 by
    simp only [eq_comm]]
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1; ring

/-- `psi c = ∑ₓ χ(x³ + c)`. -/
noncomputable def psi (p : ℕ) [Fact p.Prime] (c : ZMod p) : ℤ :=
  ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + c)

theorem chi_cube (x : ZMod p) : quadraticChar (ZMod p) (x ^ 3) = quadraticChar (ZMod p) x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [show x ^ 3 = x ^ 2 * x by ring, map_mul, quadraticChar_sq_one' hx, one_mul]

theorem psi_zero (hp2 : p ≠ 2) : psi p 0 = 0 := by
  unfold psi
  simp only [add_zero, chi_cube]
  exact quadraticChar_sum_zero (ringChar_ne_two hp2)

theorem psi_mul_cube (c t : ZMod p) (ht : t ≠ 0) :
    psi p (c * t ^ 3) = quadraticChar (ZMod p) t * psi p c := by
  unfold psi
  rw [← sum_mulLeft t ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (t * x) ^ 3 + c * t ^ 3 = t ^ 2 * t * (x ^ 3 + c) := by ring
  rw [h, map_mul, map_mul, quadraticChar_sq_one' ht, one_mul]

theorem sum_chi_psi (hp2 : p ≠ 2) :
    ∑ c : ZMod p, quadraticChar (ZMod p) c * psi p c = 0 := by
  unfold psi
  simp_rw [Finset.mul_sum, ← map_mul]
  rw [Finset.sum_comm]
  have h : ∀ x : ZMod p, ∑ c : ZMod p, quadraticChar (ZMod p) (c * (x ^ 3 + c)) =
      if x = 0 then (p : ℤ) - 1 else -1 := by
    intro x
    have h1 := sum_chi_mul_shift hp2 (x ^ 3)
    simp only [pow_eq_zero_iff (three_ne_zero)] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ => by rw [add_comm]
  simp_rw [h]
  rw [sum_ite_zero]; ring


theorem sum_range_three_mul (a : ℕ → ℤ) (ha : ∀ k, a (k + 3) = a k) (m : ℕ) :
    ∑ k ∈ range (3 * m), a k = m * (a 0 + a 1 + a 2) := by
  have h : ∀ m j : ℕ, a (3 * m + j) = a j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ n ih => intro j; rw [show 3 * (n + 1) + j = (3 * n + j) + 3 by ring, ha, ih]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h0 := h n 0
    have h1 := h n 1
    have h2 := h n 2
    rw [add_zero] at h0
    rw [h0, h1, show 3 * n + 1 + 1 = 3 * n + 2 by ring, h2]
    push_cast
    ring

theorem orderOf_gen (r : (ZMod p)ˣ) (hr : ∀ x, x ∈ Subgroup.zpowers r) : orderOf r = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hr, Nat.card_eq_fintype_card, ZMod.card_units]

theorem sum_eq_zero_add_sum_pow (r : (ZMod p)ˣ) (hr : ∀ x, x ∈ Subgroup.zpowers r)
    (f : ZMod p → ℤ) :
    ∑ c : ZMod p, f c = f 0 + ∑ k ∈ range (p - 1), f ((r ^ k : (ZMod p)ˣ) : ZMod p) := by
  have h1 : ∑ c : ZMod p, f c = f 0 + ∑ u : (ZMod p)ˣ, f u := by
    rw [← Finset.add_sum_erase univ f (Finset.mem_univ 0)]
    congr 1
    symm
    refine Finset.sum_nbij (fun u => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _
      simp
    · intro u _ v _ h
      exact Units.ext h
    · intro c hc
      have hc' : c ≠ 0 := by simpa using hc
      exact ⟨Units.mk0 c hc', by simp, rfl⟩
    · intro u _
      rfl
  have h2 : ∑ u : (ZMod p)ˣ, f u = ∑ k ∈ range (orderOf r), f ((r ^ k : (ZMod p)ˣ) : ZMod p) := by
    rw [← IsCyclic.image_range_orderOf hr, Finset.sum_image]
    intro x hx y hy hxy
    exact pow_injOn_Iio_orderOf (by simpa using hx) (by simpa using hy) hxy
  rw [h1, h2, orderOf_gen r hr]

theorem card_cube_roots (hp3 : p % 3 = 1) :
    (univ.filter fun z : ZMod p => z ^ 3 = 1).card = 3 := by
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord := orderOf_gen r hr
  have hp1 := (Fact.out : p.Prime).two_le
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 3 * m := ⟨(p - 1) / 3, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have h3 : orderOf (r ^ m) = 3 := by
    rw [orderOf_pow_of_dvd hm0 (by rw [hord, hm]; exact Dvd.intro_left _ rfl), hord, hm]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)
  have hprim : IsPrimitiveRoot ((r ^ m : (ZMod p)ˣ) : ZMod p) 3 := by
    rw [IsPrimitiveRoot.coe_units_iff, ← h3]
    exact IsPrimitiveRoot.orderOf _
  have heq : (univ.filter fun z : ZMod p => z ^ 3 = 1) =
      Polynomial.nthRootsFinset 3 (1 : ZMod p) := by
    ext z
    rw [Finset.mem_filter, Polynomial.mem_nthRootsFinset (by norm_num) 1]
    simp
  rw [heq, hprim.card_nthRootsFinset]

theorem sum_cube_eq (hp3 : p % 3 = 1) :
    ∑ x : ZMod p, ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (1 : ℤ) else 0) = 3 * (p : ℤ) - 2 := by
  have h : ∀ x : ZMod p, ∑ y : ZMod p, (if x ^ 3 = y ^ 3 then (1 : ℤ) else 0) =
      if x = 0 then 1 else 3 := by
    intro x
    split_ifs with hx
    · subst hx
      have h0 : ∀ y : ZMod p, ((0 : ZMod p) ^ 3 = y ^ 3) ↔ y = 0 := by
        intro y
        rw [zero_pow (by norm_num), eq_comm, pow_eq_zero_iff (by norm_num)]
      simp_rw [h0]
      simp
    · rw [← sum_mulLeft x hx]
      have h1 : ∀ z : ZMod p, (x ^ 3 = (x * z) ^ 3) ↔ z ^ 3 = 1 := by
        intro z
        rw [mul_pow]
        constructor
        · intro h
          have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
          exact mul_left_cancel₀ hx3 (by rw [mul_one]; exact h.symm)
        · intro h
          rw [h, mul_one]
      simp_rw [h1]
      rw [Finset.sum_boole, card_cube_roots hp3]
      norm_num
  simp_rw [h]
  rw [sum_ite_zero]
  ring

theorem sum_psi_sq (hp2 : p ≠ 2) (hp3 : p % 3 = 1) :
    ∑ c : ZMod p, psi p c ^ 2 = 2 * (p : ℤ) * ((p : ℤ) - 1) := by
  have h1 : ∀ c : ZMod p, psi p c ^ 2 =
      ∑ x : ZMod p, ∑ y : ZMod p, quadraticChar (ZMod p) ((c + x ^ 3) * (c + y ^ 3)) := by
    intro c
    unfold psi
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← map_mul, add_comm (x ^ 3), add_comm (y ^ 3)]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : ZMod p,
      ∑ c : ZMod p, ∑ y : ZMod p, quadraticChar (ZMod p) ((c + x ^ 3) * (c + y ^ 3)) =
      ∑ y : ZMod p, ((p : ℤ) * (if x ^ 3 = y ^ 3 then 1 else 0) - 1) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_chi_pair hp2]
    split_ifs <;> ring
  simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_cube_eq hp3]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem three_class (g0 g1 g2 P : ℤ) (h1 : g0 + g1 + g2 = 0)
    (h2 : g0 ^ 2 + g1 ^ 2 + g2 ^ 2 = 6 * P) : ∃ b : ℤ, 4 * P = g0 ^ 2 + 3 * b ^ 2 := by
  have hg2 : g2 = -g0 - g1 := by linarith
  subst hg2
  have h3 : (g0 + 2 * g1) ^ 2 = 3 * (4 * P - g0 ^ 2) := by linear_combination 2 * h2
  have h5 : (3 : ℤ) ∣ g0 + 2 * g1 := Int.Prime.dvd_pow' (by norm_num) ⟨_, h3⟩
  obtain ⟨b, hb⟩ := h5
  refine ⟨b, ?_⟩
  rw [hb] at h3
  have h6 : 9 * b ^ 2 = 3 * (4 * P - g0 ^ 2) := by rw [← h3]; ring
  linarith

theorem crux (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (c : ZMod p) (hc : c ≠ 0) :
    ∃ b : ℤ, 4 * (p : ℤ) = psi p c ^ 2 + 3 * b ^ 2 := by
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hp1 := (Fact.out : p.Prime).two_le
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 3 * m := ⟨(p - 1) / 3, by omega⟩
  have hm0 : 0 < m := by omega
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hpm : (p : ℤ) - 1 = 3 * m := by omega
  -- the class function
  have hg0 : quadraticChar (ZMod p) 0 * psi p 0 = 0 := by simp
  have ginv : ∀ c t : ZMod p, t ≠ 0 →
      quadraticChar (ZMod p) (c * t ^ 3) * psi p (c * t ^ 3) =
        quadraticChar (ZMod p) c * psi p c := by
    intro c t ht
    rw [psi_mul_cube c t ht, map_mul, map_pow]
    have h := quadraticChar_sq_one ht
    linear_combination
      (quadraticChar (ZMod p) c * psi p c * (quadraticChar (ZMod p) t ^ 2 + 1)) * h
  have hper : ∀ k : ℕ,
      quadraticChar (ZMod p) ((r ^ (k + 3) : (ZMod p)ˣ) : ZMod p) *
        psi p ((r ^ (k + 3) : (ZMod p)ˣ) : ZMod p) =
      quadraticChar (ZMod p) ((r ^ k : (ZMod p)ˣ) : ZMod p) *
        psi p ((r ^ k : (ZMod p)ˣ) : ZMod p) := by
    intro k
    rw [pow_add, Units.val_mul, Units.val_pow_eq_pow_val r 3]
    exact ginv _ _ (Units.ne_zero r)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ k, a k =
      quadraticChar (ZMod p) ((r ^ k : (ZMod p)ˣ) : ZMod p) *
        psi p ((r ^ k : (ZMod p)ˣ) : ZMod p) := ⟨_, fun _ => rfl⟩
  have hper' : ∀ k, a (k + 3) = a k := by
    intro k
    rw [ha, ha, hper]
  have hper2 : ∀ k, (fun k => a k ^ 2) (k + 3) = (fun k => a k ^ 2) k := by
    intro k
    simp only [hper']
  -- first moment
  have s1 := sum_eq_zero_add_sum_pow r hr (fun c => quadraticChar (ZMod p) c * psi p c)
  rw [sum_chi_psi hp2, hg0, zero_add, hm] at s1
  simp only [← ha] at s1
  rw [sum_range_three_mul a hper' m] at s1
  have e1 : a 0 + a 1 + a 2 = 0 := by
    rcases mul_eq_zero.mp s1.symm with h | h
    · exact absurd h hmz
    · exact h
  -- second moment
  have s2 := sum_eq_zero_add_sum_pow r hr (fun c => (quadraticChar (ZMod p) c * psi p c) ^ 2)
  have s2' : ∑ c : ZMod p, (quadraticChar (ZMod p) c * psi p c) ^ 2 =
      2 * (p : ℤ) * ((p : ℤ) - 1) := by
    rw [← sum_psi_sq hp2 hp3]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc0 : c = 0
    · subst hc0
      rw [psi_zero hp2]
      simp
    · rw [mul_pow, quadraticChar_sq_one hc0, one_mul]
  rw [s2', hg0, hm] at s2
  simp only [← ha] at s2
  rw [sum_range_three_mul (fun k => a k ^ 2) hper2 m] at s2
  have e2 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 6 * (p : ℤ) := by
    apply mul_left_cancel₀ hmz
    rw [hpm] at s2
    linear_combination -s2
  -- locate `c`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((r ^ k : (ZMod p)ˣ) : ZMod p) = c := by
    have hmem : Units.mk0 c hc ∈ Finset.image (fun i => r ^ i) (range (orderOf r)) := by
      rw [IsCyclic.image_range_orderOf hr]
      exact mem_univ _
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact ⟨k, by rw [hk]; rfl⟩
  have hmod : ∀ k, a k = a (k % 3) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk3 : k < 3
      · rw [Nat.mod_eq_of_lt hk3]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        rw [hper', ih j (by omega), Nat.add_mod_right]
  have hgc : psi p c ^ 2 = a (k % 3) ^ 2 := by
    rw [← hmod, ha, hk, mul_pow, quadraticChar_sq_one hc, one_mul]
  rw [hgc]
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize k % 3 = j at h3
  interval_cases j
  · exact three_class (a 0) (a 1) (a 2) p e1 e2
  · exact three_class (a 1) (a 2) (a 0) p (by linarith) (by linarith)
  · exact three_class (a 2) (a 0) (a 1) p (by linarith) (by linarith)


theorem numSol_eq (hp2 : p ≠ 2) :
    (OMA.S_oeis_a271227.numSol p : ℤ) = psi p 17 + p := by
  have hF := ringChar_ne_two hp2
  have h1 : OMA.S_oeis_a271227.numSol p =
      ((univ : Finset (ZMod p × ZMod p)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 17)).card := by
    unfold OMA.S_oeis_a271227.numSol
    refine Finset.card_nbij' (fun xy => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
      (fun xy => (xy.1.val, xy.2.val)) ?_ ?_ ?_ ?_
    · intro xy hxy
      have hxy' := (Finset.mem_filter.mp hxy).2
      have h := (ZMod.natCast_eq_natCast_iff' (xy.2 ^ 2) (xy.1 ^ 3 + 17) p).mpr hxy'
      push_cast at h
      simpa using h
    · intro xy hxy
      have hxy' : xy.2 ^ 2 = xy.1 ^ 3 + 17 := by simpa using hxy
      have h : ((xy.2.val ^ 2 : ℕ) : ZMod p) = ((xy.1.val ^ 3 + 17 : ℕ) : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hxy'
      have h' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩, h'⟩
    · intro xy hxy
      have hxy' := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
      have ha := Finset.mem_range.mp hxy'.1
      have hb := Finset.mem_range.mp hxy'.2
      simp only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
    · intro xy _
      simp only [ZMod.natCast_zmod_val]
  have h2 : (((univ : Finset (ZMod p × ZMod p)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 17)).card : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + 17) + 1) := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← quadraticChar_card_sqrts hF (x ^ 3 + 17), Finset.sum_boole]
    congr 2
    ext y
    simp
  rw [h1, h2, Finset.sum_add_distrib]
  unfold psi
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

end charsum

end OMA.A271227

open OMA.A271227

theorem OMA.solution : type_of% @OMA.S_oeis_a271227.main := by
  intro p hp hp3 A B _ _ hAB
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hp3
  have h17 : (17 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp (by exact_mod_cast h)
    have hp17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd
    subst hp17
    norm_num at hp3
  obtain ⟨b, hb⟩ := crux hp2 hp3 17 h17
  have hd : (p : ℤ) - OMA.S_oeis_a271227.numSol p = -psi p 17 := by
    rw [numSol_eq hp2]
    ring
  have h4 : 4 * (p : ℤ) = ((p : ℤ) - OMA.S_oeis_a271227.numSol p) ^ 2 + 3 * b ^ 2 := by
    rw [hd, neg_sq]
    exact hb
  rcases classify hp hAB h4 with h | h | h
  · left
    rw [← h]
    linarith
  · right
    left
    rw [← h]
    linarith
  · right
    right
    rw [← h]
    linarith
