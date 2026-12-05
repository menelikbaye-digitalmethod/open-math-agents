import OMAStatements.S_oeis_a279683

/-!
# A279683 and the Wolstenholme prime congruence

Pascal's identity and absorption eliminate the recurrence for a. After
clearing factorial denominators, the remaining argument takes place in
ZMod(p^4). Pairing reciprocal terms in two ways gives 8pB = 6pH. The
paired binomial product, expanded using p^4 = 0, gives C - 1 = 2pH,
where C = choose(2p - 1, p - 1). These identities give
16a(p) = -(p - 1)! (C - 1) for primes p ≥ 5. The factors 16 and
(p - 1)! are units. The two smaller primes are checked directly.

The registered conjecture is attributed to Amiram Eldar and Thomas
Ordowski. The owner supplied the mathematical handover developed with
ChatGPT and reviewed and simplified through independent consultations
with Gemini. Codex implemented the staged Lean formalisation and
verified it locally.
-/

namespace A279683

open Finset OMA.S_oeis_a279683

private def S (n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, ((n.choose k : ℚ) - 1) / (k : ℚ)

private theorem S_succ (n : ℕ) :
    S (n + 1) = S n + 2 * ((2 : ℚ) ^ n - 1) / ((n : ℚ) + 1) := by
  have hrange : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hsum := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ, hrange, sum_insert (by simp), Nat.choose_zero_right,
    Nat.choose_self] at hsum
  have hmiddle : (∑ k ∈ Icc 1 n, ((n + 1).choose k : ℚ)) = 2 * ((2 : ℚ)^n - 1) := by
    have hcast : (1 : ℚ) + (∑ k ∈ Icc 1 n, ((n + 1).choose k : ℚ)) + 1 =
        (2 : ℚ) ^ (n + 1) := by exact_mod_cast hsum
    rw [pow_succ] at hcast
    linarith
  unfold S
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.choose_self]
  simp only [Nat.cast_one, sub_self, zero_div, add_zero]
  rw [← hmiddle, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hkpos : 0 < k := (mem_Icc.mp hk).1
  have hk' : k - 1 + 1 = k := by omega
  have hpas := Nat.choose_succ_succ' n (k - 1)
  have habs := Nat.add_one_mul_choose_eq n (k - 1)
  rw [hk'] at hpas habs
  have hpasQ : ((n + 1).choose k : ℚ) = (n.choose (k - 1) : ℚ) + (n.choose k : ℚ) := by
    exact_mod_cast hpas
  have habsQ : ((n : ℚ) + 1) * (n.choose (k - 1) : ℚ) =
      ((n + 1).choose k : ℚ) * (k : ℚ) := by exact_mod_cast habs
  have hdiv : (n.choose (k - 1) : ℚ) / (k : ℚ) =
      ((n + 1).choose k : ℚ) / ((n : ℚ) + 1) :=
    (div_eq_div_iff (by positivity) (by positivity)).2 (by linear_combination habsQ)
  nth_rw 1 [hpasQ]
  rw [show (n.choose (k - 1) : ℚ) + (n.choose k : ℚ) - 1 =
    ((n.choose k : ℚ) - 1) + (n.choose (k - 1) : ℚ) by ring, add_div, hdiv]

theorem recurrence_elimination (n : ℕ) :
    (2 : ℚ) * (a n : ℚ) =
      (n.factorial : ℚ) * ∑ k ∈ Icc 1 n, ((n.choose k : ℚ) - 1) / (k : ℚ) := by
  change (2 : ℚ) * (a n : ℚ) = (n.factorial : ℚ) * S n
  induction n with
  | zero => simp [a, S]
  | succ n ih =>
    have hpow : 1 ≤ (2 : ℕ)^n := Nat.succ_le_of_lt (by positivity)
    have ha : (a (n + 1) : ℚ) = (a n : ℚ) * ((n : ℚ) + 1) +
        (n.factorial : ℚ) * ((2 : ℚ)^n - 1) := by
      rw [a]
      push_cast [Nat.cast_sub hpow]
      rfl
    rw [ha, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, S_succ]
    field_simp
    linear_combination ((n : ℚ) + 1) * ih

end A279683

namespace A279683

open Finset OMA.S_oeis_a279683

abbrev R (p : ℕ) := ZMod (p ^ 4)

def D (p : ℕ) : ℕ := (p - 1).factorial

def H (p : ℕ) : R p := ∑ k ∈ Icc 1 (p - 1), (k : R p)⁻¹

def B (p : ℕ) : R p := ∑ k ∈ Icc 1 (p - 1), (p.choose k : R p) * (k : R p)⁻¹

theorem prime_pow_four_zero (p : ℕ) : (p : R p)^4 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self (p ^ 4)

theorem index_isUnit {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    IsUnit (k : R p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
    (fun hd => (Nat.not_le_of_gt hkp) (Nat.le_of_dvd hk hd))

theorem D_isUnit {p : ℕ} (hp : p.Prime) : IsUnit (D p : R p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
    (fun hd => (Nat.not_le_of_gt (Nat.sub_lt hp.pos (by decide : 0 < 1))) (hp.dvd_factorial.mp hd))

theorem sixteen_isUnit {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : IsUnit (16 : R p) := by
  have h2 := (index_isUnit (k := 2) hp (by decide) (by omega)).pow 4
  norm_num at h2 ⊢
  exact h2

theorem cancel_unit {p : ℕ} {u x y : R p} (hu : IsUnit u) (h : u * x = u * y) :
    x = y :=
  hu.mul_left_inj.mp (by simpa only [mul_comm u x, mul_comm u y] using h)

theorem weighted_inv_eq {p : ℕ} {x y : R p} (hx : IsUnit x) (hy : IsUnit y)
    (h : (p : R p)^3 * x = (p : R p)^3 * y) :
    (p : R p)^3 * x⁻¹ = (p : R p)^3 * y⁻¹ := by
  apply cancel_unit (hx.mul hy)
  calc
    _ = (x * x⁻¹) * ((p : R p)^3 * y) := by ring
    _ = (y * y⁻¹) * ((p : R p)^3 * x) := by
      rw [ZMod.mul_inv_of_unit x hx, ZMod.mul_inv_of_unit y hy, one_mul, one_mul, h]
    _ = _ := by ring

private def H_Z (p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 (p - 1), (D p / k : ℕ)

private def B_Z (p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 (p - 1), (p.choose k : ℤ) * (D p / k : ℕ)

private theorem denominator_cleared (p : ℕ) (hp : 0 < p) :
    2 * (a p : ℤ) = (p : ℤ) * (B_Z p - H_Z p) := by
  have hp' : (p - 1) + 1 = p := by omega
  have hfact : p.factorial = p * D p := by
    simpa only [hp', D] using Nat.factorial_succ (p - 1)
  have hremove :
      (∑ k ∈ Icc 1 p, ((p.choose k : ℚ) - 1) / (k : ℚ)) =
        ∑ k ∈ Icc 1 (p - 1), ((p.choose k : ℚ) - 1) / (k : ℚ) := by
    have h := sum_Icc_succ_top (show 1 ≤ (p - 1) + 1 by omega)
      (fun k => ((p.choose k : ℚ) - 1) / (k : ℚ))
    simpa only [hp', Nat.choose_self, Nat.cast_one, sub_self, zero_div, add_zero] using h
  apply Int.cast_injective (α := ℚ)
  simp only [B_Z, H_Z, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
  rw [recurrence_elimination, hremove, hfact, Nat.cast_mul, mul_assoc, mul_sum,
    ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkle⟩ := mem_Icc.mp hk
  have hdvd : k ∣ D p := Nat.dvd_factorial hk1 hkle
  have hexact : (D p : ℚ) / (k : ℚ) = ((D p / k : ℕ) : ℚ) := by
    apply (div_eq_iff (by positivity)).2
    rw [mul_comm]
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  calc
    _ = ((p.choose k : ℚ) - 1) * ((D p : ℚ) / (k : ℚ)) := by ring
    _ = _ := by rw [hexact]; ring

private theorem factorial_quotient_cast {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    ((D p / k : ℕ) : R p) = (D p : R p) * (k : R p)⁻¹ := by
  obtain ⟨hk1, hkle⟩ := mem_Icc.mp hk
  have hu := index_isUnit hp hk1 (by omega)
  have hdvd : k ∣ D p := Nat.dvd_factorial hk1 hkle
  have he := congrArg (fun n : ℕ => (n : R p)) (Nat.mul_div_cancel' hdvd)
  push_cast at he
  apply cancel_unit hu
  rw [he]
  calc
    _ = (D p : R p) * 1 := by simp
    _ = (D p : R p) * ((k : R p) * (k : R p)⁻¹) := by
      rw [ZMod.mul_inv_of_unit _ hu]
    _ = _ := by ring

theorem modular_identity {p : ℕ} (hp : p.Prime) :
    (2 : R p) * (a p : R p) = (p : R p) * (D p : R p) * (B p - H p) := by
  have hH : (H_Z p : R p) = (D p : R p) * H p := by
    rw [H_Z, Int.cast_sum, H, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [Int.cast_natCast, factorial_quotient_cast hp hk]
  have hB : (B_Z p : R p) = (D p : R p) * B p := by
    rw [B_Z, Int.cast_sum, B, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, factorial_quotient_cast hp hk]
    ring
  have he := congrArg (fun z : ℤ => (z : R p)) (denominator_cleared p hp.pos)
  push_cast at he
  rw [he, hB, hH]
  ring

end A279683

namespace A279683

open Finset

private def pairIndex (p : ℕ) (even : Bool) (x : ℕ × Fin 2) : ℕ :=
  let k := if even then 2 * x.1 else x.1
  if x.2 = 0 then k else p - k

private theorem pair_bij (p : ℕ) (hp : Odd p) (even : Bool) :
    Set.BijOn (pairIndex p even)
      (↑(Icc 1 ((p - 1) / 2) ×ˢ (univ : Finset (Fin 2))) : Set (ℕ × Fin 2))
      (↑(Icc 1 (p - 1)) : Set ℕ) := by
  obtain ⟨h, rfl⟩ := hp
  have hh : (2 * h + 1 - 1) / 2 = h := by omega
  rw [hh]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, tag⟩ hk
    simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true] at hk ⊢
    cases even <;> fin_cases tag <;> simp [pairIndex] <;> omega
  · rintro ⟨k, tag⟩ hk ⟨l, tag'⟩ hl heq
    simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true] at hk hl
    cases even <;> fin_cases tag <;> fin_cases tag' <;>
      simp [pairIndex] at heq <;> simp <;> omega
  · intro j hj
    simp only [mem_coe, mem_Icc] at hj
    cases even
    · by_cases hlo : j ≤ h
      · refine ⟨(j, 0), ?_, by simp [pairIndex]⟩
        simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
        omega
      · refine ⟨(2 * h + 1 - j, 1), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
          omega
        · simp [pairIndex]
          omega
    · by_cases he : j % 2 = 0
      · refine ⟨(j / 2, 0), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
          omega
        · simp [pairIndex]
          omega
      · refine ⟨((2 * h + 1 - j) / 2, 1), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_Icc, mem_univ, and_true]
          omega
        · simp [pairIndex]
          omega

private theorem sum_pair {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : Odd p)
    (even : Bool) (f : ℕ → M) :
    ∑ j ∈ Icc 1 (p - 1), f j =
      ∑ k ∈ Icc 1 ((p - 1) / 2), ∑ tag : Fin 2, f (pairIndex p even (k, tag)) := by
  rw [← sum_product (Icc 1 ((p - 1) / 2)) (univ : Finset (Fin 2))
    (fun x => f (pairIndex p even x))]
  symm
  have h := pair_bij p hp even
  exact sum_bij (fun x _ => pairIndex p even x) (fun _ hx => h.1 hx)
    (fun _ hx _ hy he => h.2.1 hx hy he) (fun _ hy => by
      obtain ⟨x, hx, he⟩ := h.2.2 hy
      exact ⟨x, hx, he⟩) (fun _ _ => rfl)

theorem sum_pair_reflection {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : Odd p)
    (f : ℕ → M) :
    ∑ j ∈ Icc 1 (p - 1), f j =
      ∑ k ∈ Icc 1 ((p - 1) / 2), (f k + f (p - k)) := by
  simpa [Fin.sum_univ_two, pairIndex] using sum_pair p hp false f

theorem sum_pair_even {M : Type*} [AddCommMonoid M] (p : ℕ) (hp : Odd p)
    (f : ℕ → M) :
    ∑ j ∈ Icc 1 (p - 1), f j =
      ∑ k ∈ Icc 1 ((p - 1) / 2), (f (2 * k) + f (p - 2 * k)) := by
  simpa [Fin.sum_univ_two, pairIndex] using sum_pair p hp true f

theorem prod_pair_reflection {M : Type*} [CommMonoid M] (p : ℕ) (hp : Odd p)
    (f : ℕ → M) :
    ∏ j ∈ Icc 1 (p - 1), f j =
      ∏ k ∈ Icc 1 ((p - 1) / 2), (f k * f (p - k)) := by
  have h := pair_bij p hp false
  have hprod : (∏ x ∈ Icc 1 ((p - 1) / 2) ×ˢ (univ : Finset (Fin 2)),
      f (pairIndex p false x)) = ∏ j ∈ Icc 1 (p - 1), f j :=
    prod_bij (fun x _ => pairIndex p false x) (fun _ hx => h.1 hx)
      (fun _ hx _ hy he => h.2.1 hx hy he) (fun _ hy => by
      obtain ⟨x, hx, he⟩ := h.2.2 hy
      exact ⟨x, hx, he⟩) (fun _ _ => rfl)
  simpa [prod_product, Fin.prod_univ_two, pairIndex] using hprod.symm

end A279683

namespace A279683

theorem weighted_binomial {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (p : R p)^3 * ((p - 1).choose (k - 1) : R p) = (-1 : R p)^(k - 1) * (p : R p)^3 := by
  have hp' : p - 1 + 1 = p := by have := hp.pos; omega
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp
    · have hk1 : 1 ≤ k := by omega
      have hlt : k < p := by omega
      have hk' : k - 1 + 1 = k := by omega
      have hpas := Nat.choose_succ_succ' (p - 1) (k - 1)
      have habs := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [hp', hk'] at hpas habs
      have hpasR : (p.choose k : R p) =
          ((p - 1).choose (k - 1) : R p) + ((p - 1).choose k : R p) := by
        simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : R p)) hpas
      have habsR : (p : R p) * ((p - 1).choose (k - 1) : R p) =
          (p.choose k : R p) * (k : R p) := by
        simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : R p)) habs
      have hzero : (k : R p) * ((p : R p)^3 * (p.choose k : R p)) = 0 := calc
        _ = (p : R p)^3 * ((p.choose k : R p) * (k : R p)) := by ring
        _ = (p : R p)^4 * ((p - 1).choose (k - 1) : R p) := by rw [← habsR]; ring
        _ = 0 := by rw [prime_pow_four_zero, zero_mul]
      have hcancel : (p : R p)^3 * (p.choose k : R p) = 0 :=
        cancel_unit (index_isUnit hp hk1 hlt) (by simpa only [mul_zero] using hzero)
      rw [hpasR, mul_add] at hcancel
      have hneg : (p : R p)^3 * ((p - 1).choose k : R p) =
          -((p : R p)^3 * ((p - 1).choose (k - 1) : R p)) := by
        linear_combination hcancel
      have hsign : (-1 : R p)^k = -((-1 : R p)^(k - 1)) := calc
        _ = (-1 : R p)^(k - 1 + 1) := congrArg (fun j : ℕ => (-1 : R p)^j) hk'.symm
        _ = _ := by rw [pow_succ, mul_neg_one]
      rw [Nat.succ_sub_one, hneg, ih hk1 hlt, hsign, neg_mul]

end A279683

namespace A279683

open Finset

def P (p k : ℕ) : R p := (k : R p)⁻¹ + ((p - k : ℕ) : R p)⁻¹

def U (p : ℕ) : R p := ∑ k ∈ Icc 1 ((p - 1) / 2), ((k : R p)⁻¹)^3

theorem half_index_bounds {p k : ℕ} (hk : k ∈ Icc 1 ((p - 1) / 2)) :
    1 ≤ k ∧ 2 * k < p := by
  have := mem_Icc.mp hk
  omega

theorem P_mul_den {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (k : R p) * ((p - k : ℕ) : R p) * P p k = (p : R p) := by
  have hku := index_isUnit hp hk hkp
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  unfold P
  calc
    _ = ((k : R p) * (k : R p)⁻¹) * ((p - k : ℕ) : R p) +
        (((p - k : ℕ) : R p) * ((p - k : ℕ) : R p)⁻¹) * (k : R p) := by ring
    _ = _ := by
      rw [ZMod.mul_inv_of_unit _ hku, ZMod.mul_inv_of_unit _ hru, one_mul, one_mul,
        Nat.cast_sub hkp.le]
      ring

private theorem pairing_difference {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hkp : 2 * k < p) :
    4 * P p (2 * k) - P p k =
      (p : R p)^2 * ((k : R p) * ((p - 2 * k : ℕ) : R p) * ((p - k : ℕ) : R p))⁻¹ := by
  have hku := index_isUnit hp hk (by omega)
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  have hsu := index_isUnit (k := p - 2 * k) hp (by omega) (by omega)
  have hu := (hku.mul hsu).mul hru
  have hP₁ := P_mul_den hp hk (by omega : k < p)
  have hP₂ := P_mul_den hp (by omega : 1 ≤ 2 * k) hkp
  apply cancel_unit hu
  calc
    _ = (p : R p)^2 := by
      push_cast [Nat.cast_sub hkp.le, Nat.cast_sub (show k ≤ p by omega)] at hP₁ hP₂ ⊢
      linear_combination 2 * ((p : R p) - (k : R p)) * hP₂ -
        ((p : R p) - 2 * (k : R p)) * hP₁
    _ = _ := by
      let d := (k : R p) * ((p - 2 * k : ℕ) : R p) * ((p - k : ℕ) : R p)
      change (p : R p)^2 = d * ((p : R p)^2 * d⁻¹)
      rw [mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one]

private theorem harmonic_summand {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 1 ≤ k) (hkp : 2 * k < p) :
    2 * (p : R p) * (4 * P p (2 * k) - P p k) = (p : R p)^3 * ((k : R p)⁻¹)^3 := by
  let d := (k : R p) * ((p - 2 * k : ℕ) : R p) * ((p - k : ℕ) : R p)
  let e := (2 : R p) * (k : R p)^3
  have hku := index_isUnit hp hk (by omega)
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  have hsu := index_isUnit (k := p - 2 * k) hp (by omega) (by omega)
  have hdu : IsUnit d := (hku.mul hsu).mul hru
  have h2 := index_isUnit (k := 2) hp (by decide) (by omega)
  have heu : IsUnit e := h2.mul (hku.pow 3)
  have hde : (p : R p)^3 * d = (p : R p)^3 * e := by
    dsimp [d, e]
    push_cast [Nat.cast_sub hkp.le, Nat.cast_sub (show k ≤ p by omega)]
    linear_combination ((k : R p) * (p : R p) - 3 * (k : R p)^2) * prime_pow_four_zero p
  have hinv := weighted_inv_eq hdu heu hde
  rw [pairing_difference hp hk hkp]
  change 2 * (p : R p) * ((p : R p)^2 * d⁻¹) = _
  calc
    _ = 2 * ((p : R p)^3 * d⁻¹) := by ring
    _ = 2 * ((p : R p)^3 * e⁻¹) := by rw [hinv]
    _ = _ := by
      apply cancel_unit heu
      calc
        _ = 2 * (p : R p)^3 * (e * e⁻¹) := by ring
        _ = 2 * (p : R p)^3 := by rw [ZMod.mul_inv_of_unit _ heu, mul_one]
        _ = 2 * (p : R p)^3 * (((k : R p) * (k : R p)⁻¹)^3) := by
          rw [ZMod.mul_inv_of_unit _ hku, one_pow, mul_one]
        _ = _ := by dsimp [e]; ring

theorem harmonic_identity {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    6 * (p : R p) * H p = (p : R p)^3 * U p := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hr : H p = ∑ k ∈ Icc 1 ((p - 1) / 2), P p k :=
    sum_pair_reflection p hodd (fun k => (k : R p)⁻¹)
  have he : H p = ∑ k ∈ Icc 1 ((p - 1) / 2), P p (2 * k) :=
    sum_pair_even p hodd (fun k => (k : R p)⁻¹)
  have hs : (∑ k ∈ Icc 1 ((p - 1) / 2), 2 * (p : R p) * (4 * P p (2 * k) - P p k)) =
      ∑ k ∈ Icc 1 ((p - 1) / 2), (p : R p)^3 * ((k : R p)⁻¹)^3 := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk1, hkp⟩ := half_index_bounds hk
    exact harmonic_summand hp hp5 hk1 hkp
  simp only [mul_sub, sum_sub_distrib, ← mul_sum, ← he, ← hr] at hs
  unfold U
  linear_combination hs

end A279683

namespace A279683

open Finset

private theorem B_paired {p : ℕ} (hp : Odd p) :
    B p = ∑ k ∈ Icc 1 ((p - 1) / 2), (p.choose (2 * k) : R p) * P p (2 * k) := by
  calc
    B p = ∑ k ∈ Icc 1 ((p - 1) / 2),
        ((p.choose (2 * k) : R p) * ((2 * k : ℕ) : R p)⁻¹ +
          (p.choose (p - 2 * k) : R p) * ((p - 2 * k : ℕ) : R p)⁻¹) :=
      sum_pair_even p hp (fun j => (p.choose j : R p) * (j : R p)⁻¹)
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [Nat.choose_symm (half_index_bounds hk).2.le, P, mul_add]

private theorem binomial_summand {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : 2 * k < p) :
    8 * (p : R p) * ((p.choose (2 * k) : R p) * P p (2 * k)) =
      (p : R p)^3 * ((k : R p)⁻¹)^3 := by
  let u := ((2 * k : ℕ) : R p)
  let v := ((p - 2 * k : ℕ) : R p)
  let d := u^2 * v
  let e := u^2 * (-u)
  let c := (p.choose (2 * k) : R p)
  let b := ((p - 1).choose (2 * k - 1) : R p)
  have hku := index_isUnit hp hk (by omega)
  have hu : IsUnit u := index_isUnit hp (by omega) hkp
  have hv : IsUnit v := index_isUnit hp (by omega) (by omega)
  have hdu : IsUnit d := (hu.pow 2).mul hv
  have heu : IsUnit e := (hu.pow 2).mul hu.neg
  have hp' : p - 1 + 1 = p := by omega
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have habs := Nat.add_one_mul_choose_eq (p - 1) (2 * k - 1)
  rw [hp', h2k] at habs
  have ha : (p : R p) * b = c * u := by
    simpa only [b, c, u, Nat.cast_mul] using congrArg (fun n : ℕ => (n : R p)) habs
  have hP : u * v * P p (2 * k) = (p : R p) :=
    P_mul_den hp (by omega) hkp
  have hterm : (p : R p) * (c * P p (2 * k)) = (p : R p)^3 * b * d⁻¹ := by
    apply cancel_unit hdu
    calc
      _ = (p : R p) * u * c * (u * v * P p (2 * k)) := by dsimp [d]; ring
      _ = (p : R p)^2 * (c * u) := by rw [hP]; ring
      _ = (p : R p)^3 * b := by rw [← ha]; ring
      _ = ((p : R p)^3 * b) * (d * d⁻¹) := by rw [ZMod.mul_inv_of_unit _ hdu, mul_one]
      _ = _ := by ring
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hw : (p : R p)^3 * b = -((p : R p)^3) := by
    simpa only [hodd.neg_one_pow, neg_one_mul] using
      weighted_binomial hp (by omega : 1 ≤ 2 * k) hkp
  have hv_eq : v = (p : R p) - u := Nat.cast_sub hkp.le
  have hde : (p : R p)^3 * d = (p : R p)^3 * e := by
    dsimp only [d, e]
    rw [hv_eq]
    linear_combination u^2 * prime_pow_four_zero p
  have hinv := weighted_inv_eq hdu heu hde
  calc
    _ = 8 * ((p : R p) * (c * P p (2 * k))) := by ring
    _ = -8 * ((p : R p)^3 * d⁻¹) := by rw [hterm, hw]; ring
    _ = -8 * ((p : R p)^3 * e⁻¹) := by rw [hinv]
    _ = _ := by
      apply cancel_unit heu
      calc
        _ = -8 * (p : R p)^3 * (e * e⁻¹) := by ring
        _ = -8 * (p : R p)^3 := by rw [ZMod.mul_inv_of_unit _ heu, mul_one]
        _ = -8 * (p : R p)^3 * (((k : R p) * (k : R p)⁻¹)^3) := by
          rw [ZMod.mul_inv_of_unit _ hku, one_pow, mul_one]
        _ = _ := by dsimp [e, u]; push_cast; ring

theorem binomial_identity {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    8 * (p : R p) * B p = (p : R p)^3 * U p := by
  rw [B_paired (hp.odd_of_ne_two (by omega)), U, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1, hkp⟩ := half_index_bounds hk
  exact binomial_summand hp hk1 hkp

end A279683

namespace A279683

theorem weighted_sums_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    8 * (p : R p) * B p = 6 * (p : R p) * H p :=
  (binomial_identity hp hp5).trans (harmonic_identity hp hp5).symm

end A279683

namespace A279683

open Finset

theorem choose_prod {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m ≤ p - 1) :
    ((p + m).choose m : R p) =
      ∏ k ∈ Icc 1 m, (1 + (p : R p) * (k : R p)⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : m + 1 < p := by omega
    have hu := index_isUnit (k := m + 1) hp (by omega) hlt
    have habs := Nat.add_one_mul_choose_eq (p + m) m
    have ha : ((m + 1 : ℕ) : R p) * ((p + (m + 1)).choose (m + 1) : R p) =
        ((p : R p) + ((m + 1 : ℕ) : R p)) * ((p + m).choose m : R p) := by
      rw [show p + (m + 1) = p + m + 1 by omega]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_assoc, mul_comm] using
        (congrArg (fun n : ℕ => (n : R p)) habs).symm
    rw [prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih (by omega)]
    apply cancel_unit hu
    rw [ha]
    linear_combination -((p : R p) * ((p + m).choose m : R p)) *
      ZMod.mul_inv_of_unit _ hu

theorem choose_top_prod {p : ℕ} (hp : p.Prime) :
    ((2 * p - 1).choose (p - 1) : R p) =
      ∏ k ∈ Icc 1 (p - 1), (1 + (p : R p) * (k : R p)⁻¹) := by
  have hp0 := hp.pos
  simpa only [show p + (p - 1) = 2 * p - 1 by omega] using
    choose_prod hp (p - 1) le_rfl

end A279683

namespace A279683

open Finset

private theorem P_eq_inv_den {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    P p k = (p : R p) * ((k : R p) * ((p - k : ℕ) : R p))⁻¹ := by
  let d := (k : R p) * ((p - k : ℕ) : R p)
  have hu : IsUnit d := (index_isUnit hp hk hkp).mul
    (index_isUnit (k := p - k) hp (by omega) (by omega))
  apply cancel_unit hu
  change d * P p k = d * ((p : R p) * d⁻¹)
  rw [show d * P p k = (p : R p) from P_mul_den hp hk hkp,
    mul_left_comm, ZMod.mul_inv_of_unit _ hu, mul_one]

theorem paired_factor {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hkp : k < p) :
    (1 + (p : R p) * (k : R p)⁻¹) * (1 + (p : R p) * ((p - k : ℕ) : R p)⁻¹) =
      1 + 2 * (p : R p) * P p k := by
  have hku := index_isUnit hp hk hkp
  have hru := index_isUnit (k := p - k) hp (by omega) (by omega)
  have hinv : ((k : R p) * ((p - k : ℕ) : R p))⁻¹ =
      (k : R p)⁻¹ * ((p - k : ℕ) : R p)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = ((k : R p) * (k : R p)⁻¹) *
          (((p - k : ℕ) : R p) * ((p - k : ℕ) : R p)⁻¹) := by ring
      _ = 1 := by rw [ZMod.mul_inv_of_unit _ hku, ZMod.mul_inv_of_unit _ hru, mul_one]
  have hP := P_eq_inv_den hp hk hkp
  rw [hinv] at hP
  calc
    _ = 1 + (p : R p) * P p k +
        (p : R p)^2 * ((k : R p)⁻¹ * ((p - k : ℕ) : R p)⁻¹) := by unfold P; ring
    _ = _ := by linear_combination -(p : R p) * hP

theorem prod_square_zero {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → R p) :
    ∏ j ∈ s, (1 + (p : R p)^2 * f j) =
      1 + (p : R p)^2 * (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih]
    linear_combination (f j * ∑ k ∈ s, f k) * prime_pow_four_zero p

theorem choose_sub_one_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((2 * p - 1).choose (p - 1) : R p) - 1 = 2 * (p : R p) * H p := by
  have hodd := hp.odd_of_ne_two (by omega)
  let f : ℕ → R p := fun k => 2 * ((k : R p) * ((p - k : ℕ) : R p))⁻¹
  have hterm (k : ℕ) (hk : k ∈ Icc 1 ((p - 1) / 2)) :
      2 * (p : R p) * P p k = (p : R p)^2 * f k := by
    obtain ⟨hk1, hkp⟩ := half_index_bounds hk
    rw [P_eq_inv_den hp hk1 (by omega : k < p)]
    dsimp [f]
    ring
  have hfactor (k : ℕ) (hk : k ∈ Icc 1 ((p - 1) / 2)) :
      (1 + (p : R p) * (k : R p)⁻¹) * (1 + (p : R p) * ((p - k : ℕ) : R p)⁻¹) =
      1 + (p : R p)^2 * f k := by
    obtain ⟨hk1, hkp⟩ := half_index_bounds hk
    rw [paired_factor hp hk1 (by omega : k < p), hterm k hk]
  have hH : H p = ∑ k ∈ Icc 1 ((p - 1) / 2), P p k :=
    sum_pair_reflection p hodd (fun k => (k : R p)⁻¹)
  have hsum : (p : R p)^2 * (∑ k ∈ Icc 1 ((p - 1) / 2), f k) = 2 * (p : R p) * H p := by
    rw [hH, mul_sum, mul_sum]
    exact sum_congr rfl (fun k hk => (hterm k hk).symm)
  rw [choose_top_prod hp, prod_pair_reflection p hodd,
    prod_congr rfl hfactor, prod_square_zero p _ f, hsum]
  ring

end A279683

namespace A279683

open OMA.S_oeis_a279683

theorem stronger_congruence {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    16 * (a p : R p) =
      -(D p : R p) * (((2 * p - 1).choose (p - 1) : R p) - 1) := by
  calc
    _ = 8 * (2 * (a p : R p)) := by ring
    _ = (D p : R p) * (8 * (p : R p) * B p - 8 * (p : R p) * H p) := by
      rw [modular_identity hp]
      ring
    _ = -(D p : R p) * (2 * (p : R p) * H p) := by
      rw [weighted_sums_eq hp hp5]
      ring
    _ = _ := by rw [choose_sub_one_eq hp hp5]

theorem cast_zero_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (a p : R p) = 0 ↔ ((2 * p - 1).choose (p - 1) : R p) = 1 := by
  have h := stronger_congruence hp hp5
  constructor
  · intro ha
    apply sub_eq_zero.mp
    apply cancel_unit (D_isUnit hp).neg
    simpa only [ha, mul_zero] using h.symm
  · intro hc
    apply cancel_unit (sixteen_isUnit hp hp5)
    simpa only [hc, sub_self, mul_zero] using h

end A279683

theorem OMA.solution : type_of% @OMA.S_oeis_a279683.main := by
  intro p hp
  by_cases hp5 : 5 ≤ p
  · rw [← ZMod.natCast_eq_zero_iff (OMA.S_oeis_a279683.a p) (p^4),
      ← ZMod.natCast_eq_natCast_iff ((2*p-1).choose (p-1)) 1 (p^4), Nat.cast_one]
    exact A279683.cast_zero_iff hp hp5
  · have h2 := hp.two_le
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl <;> decide +kernel
