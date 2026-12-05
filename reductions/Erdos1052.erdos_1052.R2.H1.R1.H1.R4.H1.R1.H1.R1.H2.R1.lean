import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1

/-!
# Suppliers of three in the even-exponent branch

Sharper bounds on the short paths in the prime-supplier forest leave only
five and eleven as suppliers of three, and force additional simple factors.

Credit: @Payday1sNTtomorr0wX
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1

private theorem twice_dvd_successor {p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2) (hd : p ∣ r + 1) :
    2 * p ∣ r + 1 :=
  ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).mul_dvd_of_dvd_of_dvd
    ((hr.odd_of_ne_two hr2).add_odd odd_one).two_dvd hd

private theorem above_four_mul_of_supplier_of_three {p r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : 5 ≤ p) (h3 : 3 ∣ p + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : p ∣ r + 1) :
    4 * p - 1 ≤ r := by
  obtain ⟨m, hm⟩ := twice_dvd_successor hp hp2 hr hr2 hd
  have hm2 : 2 ≤ m := by
    by_contra! hlt
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp at hm
    · rw [mul_one] at hm
      have h3r : 3 ∣ r := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3r
      omega
  have := Nat.mul_le_mul_left (2 * p) hm2
  omega

private theorem prime_is_one_mod_three {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (hres : r % 3 ≠ 2) : r % 3 = 1 := by
  have h3 : ¬ 3 ∣ r := fun h => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm
  omega

private theorem eleven_supplier_ge_219 {S : Finset ℕ} {r : ℕ}
    (hr : r ∈ S) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hun : ∀ p ∈ S, 3 ∣ p + 1 → p = 11) (h43 : 43 ∉ S)
    (h5mem : 5 ∣ r + 1 → 5 ∈ S) (hd : 11 ∣ r + 1) :
    219 ≤ r := by
  have hrprime := (hS r hr).1
  have hr3 : r ≠ 3 := by intro h; rw [h] at hd; norm_num at hd
  have hres : r % 3 ≠ 2 := by
    intro hm
    have heq := hun r hr (by omega)
    rw [heq] at hd
    norm_num at hd
  have hm3 := prime_is_one_mod_three hrprime hr3 hres
  have h22 : 22 ∣ r + 1 := twice_dvd_successor (by decide : Nat.Prime 11) (by decide)
    hrprime (hS r hr).2 hd
  obtain ⟨j, hj⟩ := h22
  by_contra! hlt
  rcases (show r = 43 ∨ r = 109 ∨ r = 175 by omega) with h | h | h
  · exact h43 (h ▸ hr)
  · have hf := h5mem (by rw [h]; decide)
    exact (by decide : 5 ≠ 11) (hun 5 hf (by decide))
  · have h175 : Nat.Prime 175 := h ▸ hrprime
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five h175).mp (by decide)
    omega

private theorem seven_supplier_ge_41 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : 7 ∣ r + 1) (hr13 : r ≠ 13) : 41 ≤ r := by
  have h14 : 14 ∣ r + 1 := twice_dvd_successor (by decide : Nat.Prime 7) (by decide) hr hr2 hd
  obtain ⟨j, hj⟩ := h14
  by_contra! hlt
  have heq : r = 27 := by omega
  exact (by decide : ¬ (27 : ℕ).Prime) (heq ▸ hr)

private theorem thirteen_supplier_ge_103 {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : 13 ∣ r + 1) : 103 ≤ r := by
  have h26 : 26 ∣ r + 1 := twice_dvd_successor (by decide : Nat.Prime 13) (by decide) hr hr2 hd
  obtain ⟨j, hj⟩ := h26
  by_contra! hlt
  rcases (show r = 25 ∨ r = 51 ∨ r = 77 by omega) with h | h | h
  · exact (by decide : ¬ (25 : ℕ).Prime) (h ▸ hr)
  · exact (by decide : ¬ (51 : ℕ).Prime) (h ▸ hr)
  · exact (by decide : ¬ (77 : ℕ).Prime) (h ▸ hr)

private theorem weight_le_of_bounds {p t P T : ℕ} (hP : 0 < P) (hp : P ≤ p)
    (hT : 2 ≤ T) (ht : T ≤ t) :
    (1 + 1 / (p : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤
      (1 + 1 / (P : ℚ)) * (((T : ℚ) + 1) / ((T : ℚ) - 1)) := by
  have hpQ : (P : ℚ) ≤ p := by exact_mod_cast hp
  have hPQ : (0 : ℚ) < P := by exact_mod_cast hP
  have htQ : (2 : ℚ) ≤ t := by exact_mod_cast hT.trans ht
  exact mul_le_mul (add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le hPQ hpQ)) (B_anti hT ht)
    (div_nonneg (by linarith) (by linarith)) (by positivity)

set_option maxHeartbeats 800000 in
private theorem exclude_small_three_supplier_cases {a k q p0 : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 2 ≤ k) (hbig : 10 ^ 10 ≤ q)
    (hseed : q ∣ 2 ^ a + 1)
    (E : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hp0 : p0 ∈ S) (hsmall : p0 = 5 ∨ p0 = 11 ∨ p0 = 23 ∨ p0 = 29)
    (hu : ∀ p ∈ S, 3 ∣ p + 1 ↔ p = p0)
    (hexcluded : 7 ∉ S ∨ 23 ≤ p0 ∨
      (p0 = 11 ∧ (13 ∉ S ∨ 31 ∉ S ∨ 43 ∉ S))) : False := by
  classical
  have hp05 : 5 ≤ p0 := by rcases hsmall with h | h | h | h <;> omega
  have hp0out : p0 ≠ 7 ∧ p0 ≠ 13 ∧ p0 ≠ 31 ∧ p0 ≠ 127 ∧
      p0 ≠ 8191 ∧ p0 ≠ 131071 ∧ p0 ≠ 524287 := by
    rcases hsmall with h | h | h | h <;> omega
  have h3p0 : 3 ∣ p0 + 1 := (hu p0 hp0).mpr rfl
  obtain ⟨hshift, -, -, -, -, -, -⟩ := facts_S hS hq hq2 E
  let t : ℕ := if p0 = 11 ∧ 43 ∉ S then 219 else 4 * p0 - 1
  have ht : 4 * p0 - 1 ≤ t := by
    by_cases h : p0 = 11 ∧ 43 ∉ S
    · norm_num [t, h, h.1]
    · simp [t, h]
  have ht2 : 2 ≤ t := by omega
  have hp_bound (p : ℕ) (hp : p ∈ S) (hd : p0 ∣ p + 1) : t ≤ p := by
    by_cases h : p0 = 11 ∧ 43 ∉ S
    · rw [show t = 219 by simp [t, h]]
      refine eleven_supplier_ge_219 hp (fun r hr => ⟨(hS r hr).1, (hS r hr).2.1⟩)
        (fun r hr h3 => ((hu r hr).mp h3).trans h.1) h.2
        (hshift 5 Nat.prime_five (by decide) (by omega) p hp) (h.1 ▸ hd)
    · rw [show t = 4 * p0 - 1 by simp [t, h]]
      exact above_four_mul_of_supplier_of_three (hS p0 hp0).1 (hS p0 hp0).2.1 hp05 h3p0
        (hS p hp).1 (hS p hp).2.1 hd
  let w0 : ℚ := (1 + 1 / (p0 : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1))
  let w13 : ℚ := (14 / 13) * (104 / 102)
  let w7 : ℚ := if 7 ∈ S then if 13 ∈ S then (8 / 7) * w13 else 6 / 5 else 1
  let w31 : ℚ := if 31 ∈ S then 16 / 15 else 1
  -- Sharpen the forest weights at three and at the primes feeding its short paths.
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3 * w0 else if p = p0 then w0 else if p = 7 then w7 else
    if p = 13 then w13 else if p = 31 then w31 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have h0low : 1 + 1 / (p0 : ℚ) ≤ w0 := by
    have htQ : (2 : ℚ) ≤ t := by exact_mod_cast ht2
    have hb : (1 : ℚ) ≤ ((t : ℚ) + 1) / ((t : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    simpa only [one_mul, mul_one, w0] using
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 + 1 / (p0 : ℚ))
  have h0B : w0 ≤ ((p0 : ℚ) + 1) / ((p0 : ℚ) - 1) :=
    B_step (c := p0) (p := t) (by omega) (by omega)
  have h0one : 1 ≤ w0 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (p0 : ℚ))).trans h0low
  have h0le : w0 ≤ (6 / 5 : ℚ) * (20 / 18) := by
    have hb := weight_le_of_bounds (t := t) (p := p0) (P := 5) (T := 19) (by decide) hp05
        (by decide) (by omega)
    norm_num [w0] at hb ⊢
    exact hb
  have h7one : 1 ≤ w7 := by
    by_cases h7 : 7 ∈ S <;> by_cases h13 : 13 ∈ S <;> norm_num [w7, w13, h7, h13]
  have h31one : 1 ≤ w31 := by
    by_cases h31 : 31 ∈ S <;> norm_num [w31, h31]
  have h7max : w7 ≤ (8 / 7 : ℚ) * (14 / 13) * (104 / 102) := by
    by_cases h7 : 7 ∈ S <;> by_cases h13 : 13 ∈ S <;> norm_num [w7, w13, h7, h13]
  have h31max : w31 ≤ (16 / 15 : ℚ) := by
    by_cases h31 : 31 ∈ S <;> norm_num [w31, h31]
  have b3 : β 3 = 4 / 3 * w0 := by simp [β]
  have b0 : β p0 = w0 := by simp [β, show p0 ≠ 3 by omega]
  have b7 : β 7 = w7 := by simp [β, hp0out.1.symm]
  have b13 : β 13 = w13 := by simp [β, hp0out.2.1.symm]
  have b31 : β 31 = w31 := by simp [β, hp0out.2.2.1.symm]
  have b127 : β 127 = 64 / 63 := by norm_num [β, hp0out.2.2.2.1.symm]
  have b8191 : β 8191 = 4096 / 4095 := by norm_num [β, hp0out.2.2.2.2.1.symm]
  have b131071 : β 131071 = 65536 / 65535 := by norm_num [β, hp0out.2.2.2.2.2.1.symm]
  have b524287 : β 524287 = 262144 / 262143 := by norm_num [β, hp0out.2.2.2.2.2.2.symm]
  have bd (p : ℕ) (h3 : p ≠ 3) (h0 : p ≠ p0) (h7 : p ≠ 7) (h13 : p ≠ 13)
      (h31 : p ≠ 31) : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by simp [β, h3, h0, h7, h13, h31]
  have hB : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p
      rw [b3]
      norm_num
      constructor <;> linarith
    by_cases h0 : p = p0
    · subst p
      rw [b0]
      exact ⟨h0low, h0B⟩
    by_cases h7 : p = 7
    · subst p
      rw [b7]
      by_cases h13 : 13 ∈ S <;> norm_num [w7, w13, hp, h13]
    by_cases h13 : p = 13
    · subst p
      rw [b13]
      norm_num [w13]
    by_cases h31 : p = 31
    · subst p
      rw [b31]
      norm_num [w31, hp]
    rw [bd p h3 h0 h7 h13 h31]
    exact ⟨one_add_le_B (hS p hp).1.two_le, le_rfl⟩
  refine master_q hS hq hq2 hk hbig hseed E β hB ?_ ?_ ?_
  · intro p hp c hc hd _ hne
    by_cases h3 : c = 3
    · subst c
      obtain rfl := (hu p hp).mp hd
      rw [b3, b0]
      norm_num
    by_cases h0 : c = p0
    · subst c
      rw [b0]
      exact step_ge ht2 (hp_bound p hp hd) (hB p hp).2 le_rfl (hS p0 hp0).1.pos
    by_cases h7 : c = 7
    · subst c
      rw [b7]
      by_cases hp13 : p = 13
      · subst p
        rw [b13]
        norm_num [w7, hc, hp]
      · have hp41 := seven_supplier_ge_41 (hS p hp).1 (hS p hp).2.1 hd hp13
        have hle : (1 + 1 / (7 : ℚ)) * β p ≤ 6 / 5 :=
          step_ge (c := 7) (t := 41) (by decide) hp41 (hB p hp).2 (by norm_num) (by decide)
        by_cases h13 : 13 ∈ S
        · refine hle.trans ?_
          norm_num [w7, w13, hc, h13]
        · simpa [w7, hc, h13] using hle
    by_cases h13 : c = 13
    · subst c
      rw [b13]
      exact step_ge (c := 13) (t := 103) (by decide)
        (thirteen_supplier_ge_103 (hS p hp).1 (hS p hp).2.1 hd)
        (hB p hp).2 (by norm_num [w13]) (by decide)
    by_cases h31 : c = 31
    · subst c
      exact (hne (by rw [b31]; norm_num [w31, hc])).elim
    exact (hne (bd c h3 h0 h7 h13 h31)).elim
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]
    exact ⟨by linarith, h7one, h31one, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]
    have w0nonneg : 0 ≤ w0 := by linarith
    have w7nonneg : 0 ≤ w7 := by linarith
    have w31nonneg : 0 ≤ w31 := by linarith
    have finish {x y z : ℚ} (hx : w0 ≤ x) (hy : w7 ≤ y) (hz : w31 ≤ z)
        (hnum : (1 + 1 / (2 : ℚ)^34) * (1 + 1 / (10^10 : ℚ)^2) *
          ((4 / 3 * x * y * z * (64 / 63) * (4096 / 4095) * (65536 / 65535) *
            (262144 / 262143)) * ((2 : ℚ)^31 / ((2 : ℚ)^31 - 4)) *
            ((10^10 : ℚ) / ((10^10 : ℚ) - 4))) < 2) :
        (1 + 1 / (2 : ℚ)^34) * (1 + 1 / (10^10 : ℚ)^2) *
          ((4 / 3 * w0 * w7 * w31 * (64 / 63) * (4096 / 4095) * (65536 / 65535) *
            (262144 / 262143)) * ((2 : ℚ)^31 / ((2 : ℚ)^31 - 4)) *
            ((10^10 : ℚ) / ((10^10 : ℚ) - 4))) < 2 := by
      refine lt_of_le_of_lt ?_ hnum
      have hx0 := w0nonneg.trans hx
      have hy0 := w7nonneg.trans hy
      have hz0 := w31nonneg.trans hz
      gcongr <;> positivity
    rcases hexcluded with h7 | h23 | ⟨h11, h13 | h31 | h43⟩
    · exact finish h0le (by simp [w7, h7] : w7 ≤ 1) h31max (by norm_num)
    · have hw : w0 ≤ (24 / 23 : ℚ) * (92 / 90) := by
        have hb := weight_le_of_bounds (t := t) (p := p0) (P := 23) (T := 91) (by decide) h23
            (by decide) (by omega)
        norm_num [w0] at hb ⊢
        exact hb
      exact finish hw h7max h31max (by norm_num)
    · have hw : w0 ≤ (12 / 11 : ℚ) * (44 / 42) := by
        have hb := weight_le_of_bounds (t := t) (p := p0) (P := 11) (T := 43) (by decide) (by omega)
            (by decide) (by omega)
        norm_num [w0] at hb ⊢
        exact hb
      have hw7 : w7 ≤ (6 / 5 : ℚ) := by by_cases h : 7 ∈ S <;> norm_num [w7, h13, h]
      exact finish hw hw7 h31max (by norm_num)
    · have hw : w0 ≤ (12 / 11 : ℚ) * (44 / 42) := by
        have hb := weight_le_of_bounds (t := t) (p := p0) (P := 11) (T := 43) (by decide) (by omega)
            (by decide) (by omega)
        norm_num [w0] at hb ⊢
        exact hb
      exact finish hw h7max (by simp [w31, h31] : w31 ≤ 1) (by norm_num)
    · have ht219 : 219 ≤ t := by simp [t, h11, h43]
      have hw : w0 ≤ (12 / 11 : ℚ) * (220 / 218) := by
        have hb := weight_le_of_bounds (t := t) (p := p0) (P := 11) (T := 219) (by decide) (by omega)
            (by decide) ht219
        norm_num [w0] at hb ⊢
        exact hb
      exact finish hw h7max h31max (by norm_num)

/-- When five supplies three, seven is also a simple prime factor. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    10 ^ 10 ≤ q → 3 ∈ S →
    a % 4 = 0 → Even k → q % 3 = 2 →
    7 ∈ S → 5 ∈ S →
    (∀ r ∈ S, 3 ∣ r + 1 ↔ r = 5) → q ≤ B

/-- When eleven supplies three, seven, thirteen, thirty-one and forty-three
are all simple prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    10 ^ 10 ≤ q → 3 ∈ S →
    a % 4 = 0 → Even k → q % 3 = 2 →
    7 ∈ S → 11 ∈ S → 13 ∈ S → 31 ∈ S → 43 ∈ S →
    (∀ r ∈ S, 3 ∣ r + 1 ↔ r = 11) → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max B1 B2, ?_⟩
  intro n q hn S R a k hsize hR ha hq hq2 hk hseed hsq hforced hval hbig h3 ha4 hkeven hq3 hp0
  obtain ⟨hS, E⟩ := balance_of_H1 hn hR ha hq hq2
  obtain ⟨p0, hp0, hmem, hu⟩ := hp0
  have hsmall : p0 = 5 ∨ p0 = 11 ∨ p0 = 23 ∨ p0 = 29 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have excluded := exclude_small_three_supplier_cases hS hq hq2 hk hbig hseed E hp0 hsmall hu
  have h7 : 7 ∈ S := by
    by_contra hn7
    exact excluded (Or.inl hn7)
  rcases hsmall with h5 | h11 | h23 | h29
  · subst p0
    exact (h1 n q hn hsize hR ha hq hq2 hk hseed hsq hforced hval hbig h3 ha4 hkeven hq3
      h7 hp0 hu).trans (le_max_left _ _)
  · subst p0
    have known : ¬ (13 ∉ S ∨ 31 ∉ S ∨ 43 ∉ S) :=
      fun h => excluded (Or.inr (Or.inr ⟨rfl, h⟩))
    have h13 : 13 ∈ S := by
      by_contra h
      exact known (Or.inl h)
    have h31 : 31 ∈ S := by
      by_contra h
      exact known (Or.inr (Or.inl h))
    have h43 : 43 ∈ S := by
      by_contra h
      exact known (Or.inr (Or.inr h))
    exact (h2 n q hn hsize hR ha hq hq2 hk hseed hsq hforced hval hbig h3 ha4 hkeven hq3
      h7 hp0 h13 h31 h43 hu).trans (le_max_right _ _)
  · exact (excluded (Or.inr (Or.inl (by omega)))).elim
  · exact (excluded (Or.inr (Or.inl (by omega)))).elim

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1_H1_R1_H2_R1
