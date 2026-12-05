import OMAReductions.R_Erdos242_erdos_242_R1

/-!
The two congruences in Bloom and Elsholtz's characterization of Erdős Problem 242 give explicit
unit fractions. For a prime congruent to one modulo four, repeated denominators can always be
replaced by distinct positive denominators. Divisors congruent to three modulo four in either
of the shifts `p + 1` and `p + 4` give unconditional solutions.
-/

-- uses note #476036

namespace OMA.R_Erdos242_erdos_242_R1_H1_R2

private theorem ordered_unit_sum {p x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ u v w : ℕ, 1 ≤ u ∧ u < v ∧ v < w ∧ (4 / p : ℚ) = 1 / u + 1 / v + 1 / w := by
  by_cases first : x < y
  · by_cases second : y < z
    · exact ⟨x, y, z, hx, first, second, hs⟩
    by_cases third : x < z
    · exact ⟨x, z, y, hx, third, by omega, by rw [hs]; ring⟩
    · exact ⟨z, x, y, hz, by omega, first, by rw [hs]; ring⟩
  · by_cases second : x < z
    · exact ⟨y, x, z, hy, by omega, second, by rw [hs]; ring⟩
    by_cases third : y < z
    · exact ⟨y, z, x, hy, third, by omega, by rw [hs]; ring⟩
    · exact ⟨z, y, x, hz, by omega, by omega, by rw [hs]; ring⟩

theorem distinct_unit_sum {p x y z : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ u v w : ℕ, 1 ≤ u ∧ u < v ∧ v < w ∧ (4 / p : ℚ) = 1 / u + 1 / v + 1 / w := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 := hp.two_le
  have repeated {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
      (h : (4 / p : ℚ) = 2 / u + 1 / v) :
      ∃ first second third : ℕ, 1 ≤ first ∧ first < second ∧ second < third ∧
        (4 / p : ℚ) = 1 / first + 1 / second + 1 / third := by
    have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
    have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    have hint : 4 * u * v = p * (2 * v + u) := by
      apply (Nat.cast_inj (R := ℚ)).mp
      push_cast
      field_simp [hp0, hu0, hv0] at h
      linarith only [h]
    have hv2 : 2 ≤ v := by
      by_contra! hsmall
      have hone : v = 1 := by omega
      subst v
      have hle : 5 * (2 + u) ≤ p * (2 + u) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.mul_one] at hint
      omega
    have hnext : v + 1 < v * (v + 1) := by nlinarith
    have hnotTwo : ¬ p ∣ 2 := fun hh => by have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega
    have hnotEight : ¬ p ∣ 8 := by
      intro hh
      exact hnotTwo (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hh))
    have hneqNext : u ≠ 2 * (v + 1) := by
      rintro rfl
      have hdiv : p ∣ 8 * (v * (v + 1)) := ⟨2 * v + 2 * (v + 1), by nlinarith only [hint]⟩
      rcases hp.dvd_mul.mp ((hp.dvd_mul.mp hdiv).resolve_left hnotEight) with hvp | hvp
      · obtain ⟨t, ht⟩ := hvp
        have htpos : 0 < t := by
          cases t with
          | zero => simp_all
          | succ t => omega
        have hrel : 8 * t * (v + 1) = 4 * v + 2 := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc
            p * (8 * t * (v + 1)) = 8 * (p * t) * (v + 1) := by ring
            _ = 8 * v * (v + 1) := by rw [← ht]
            _ = p * (4 * v + 2) := by nlinarith only [hint]
        have hlow := Nat.mul_le_mul_right (v + 1) (show 8 ≤ 8 * t by omega)
        omega
      · obtain ⟨t, ht⟩ := hvp
        have htpos : 0 < t := by
          cases t with
          | zero => simp_all
          | succ t => omega
        have hrel : 8 * t * v = 4 * v + 2 := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          calc
            p * (8 * t * v) = 8 * v * (p * t) := by ring
            _ = 8 * v * (v + 1) := by rw [← ht]
            _ = p * (4 * v + 2) := by nlinarith only [hint]
        have hlow := Nat.mul_le_mul_right v (show 8 ≤ 8 * t by omega)
        omega
    have hneqProd : u ≠ 2 * (v * (v + 1)) := by
      rintro rfl
      have he : p * (v + 2) = 4 * v * (v + 1) := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * v by omega)
        nlinarith only [hint]
      have hd : v + 2 ∣ 4 * v * (v + 1) := ⟨p, by nlinarith only [he]⟩
      have hrel : 4 * v * (v + 1) = (v + 2) * (4 * (v - 1)) + 8 := by
        have hsub : v = (v - 1) + 1 := by omega
        conv_lhs => rw [hsub]
        conv_rhs => lhs; lhs; rw [hsub]
        ring
      rw [hrel] at hd
      have heig := (Nat.dvd_add_right (dvd_mul_right (v + 2) (4 * (v - 1)))).mp hd
      have hle := Nat.le_of_dvd (by decide : 0 < 8) heig
      have hvle : v ≤ 6 := by omega
      have hcases : v = 2 ∨ v = 6 := by interval_cases v <;> norm_num at heig <;> norm_num
      rcases hcases with rfl | rfl
      · norm_num at he; omega
      · have hp' : p = 21 := by norm_num at he; omega
        subst p; norm_num at hp
    have split (m : ℕ) (hm : 0 < m) : (1 / m : ℚ) = 1 / (m + 1 : ℕ) + 1 / (m * (m + 1) : ℕ) := by
      have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hnext0 : (m : ℚ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hm0, hnext0]
    by_cases huEven : 2 ∣ u
    · obtain ⟨t, ht⟩ := huEven
      have ht0 : 0 < t := by omega
      apply ordered_unit_sum ht0 (by omega : 0 < v + 1) (Nat.mul_pos hv (by omega : 0 < v + 1))
        (by omega) (by omega) (by omega)
      have hquot : (2 / u : ℚ) = 1 / t := by
        rw [ht]; push_cast; field_simp
      rw [h, hquot, add_assoc, ← split v hv]
    · exfalso
      have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
      have hodd : Odd (2 * v + u) := by
        rw [Nat.odd_iff]; omega
      have hpOddProd := hpOdd.mul hodd
      rw [← hint, Nat.odd_iff] at hpOddProd
      have heven : 2 ∣ 4 * u * v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) u) v
      have := Nat.mod_eq_zero_of_dvd heven
      omega
  by_cases hxy : x = y
  · subst y; apply repeated hx hz; rw [hs]; ring
  by_cases hxz : x = z
  · subst z; apply repeated hx hy; rw [hs]; ring
  by_cases hyz : y = z
  · subst z; apply repeated hy hx; rw [hs]; ring
  exact ordered_unit_sum hx hy hz hxy hxz hyz hs

theorem of_first_factorization {p a b c d : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : c * p + a + b = 4 * a * b * c * d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  apply distinct_unit_sum hp hm (x := a * b * d) (y := a * c * d * p) (z := b * c * d * p)
    (by positivity) (by have := hp.pos; positivity) (by have := hp.pos; positivity)
  have heq : (c : ℚ) * p + a + b = 4 * a * b * c * d := by exact_mod_cast he
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp [hp0]
  linear_combination -heq

theorem of_second_factorization {p a b c d : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : p * (a + b) + c = 4 * a * b * c * d) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  apply distinct_unit_sum hp hm (x := a * c * d) (y := b * c * d) (z := a * b * d * p)
    (by positivity) (by positivity) (by have := hp.pos; positivity)
  have heq : (p : ℚ) * (a + b) + c = 4 * a * b * c * d := by exact_mod_cast he
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp [hp0]
  linear_combination -heq

theorem congruence_first {p a c d : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (witness : 4 * a * c * d - 1 ∣ c * p + a) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨b, he⟩ := witness
  have hb : 0 < b := by cases b <;> simp_all
  have hpos : 0 < 4 * a * c * d := by positivity
  have hsub : 4 * a * c * d - 1 + 1 = 4 * a * c * d := by omega
  apply of_first_factorization hp hm ha hb hc hd
  calc
    c * p + a + b = (4 * a * c * d - 1 + 1) * b := by rw [he]; ring
    _ = 4 * a * b * c * d := by rw [hsub]; ring

theorem congruence_second {p c d k s : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (hc : 0 < c) (hd : 0 < d) (hroot : k * s = 4 * c * c * d + 1)
    (witness : 4 * c * d ∣ p + s) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨a, he⟩ := witness
  have ha : 0 < a := by have := hp.pos; cases a <;> simp_all
  have hcalc : s * (k * a) = p * c + s * c + a := by
    calc
      s * (k * a) = (4 * c * c * d + 1) * a := by rw [← hroot]; ring
      _ = (4 * c * d * a) * c + a := by ring
      _ = (p + s) * c + a := by rw [← he]
      _ = p * c + s * c + a := by ring
  have hgt : c < k * a := by
    by_contra! hle
    have hbound := Nat.mul_le_mul_left s hle
    have hn : 0 < p * c := Nat.mul_pos hp.pos hc
    omega
  let b := k * a - c
  have hb : 0 < b := by dsimp [b]; omega
  have hsum : b + c = k * a := by dsimp [b]; omega
  apply of_second_factorization hp hm hc hb ha hd
  have hlinear : s * b = p * c + a := by
    rw [← hsum, Nat.mul_add] at hcalc; omega
  calc
    p * (c + b) + a = p * b + (p * c + a) := by ring
    _ = p * b + s * b := by rw [hlinear]
    _ = (p + s) * b := by ring
    _ = _ := by rw [he]; ring

theorem of_divisor_add_one {p q : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (hq : q % 4 = 3) (hd : q ∣ p + 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  let d := q / 4 + 1
  have hdpos : 0 < d := by dsimp [d]; omega
  apply congruence_first hp hm (a := 1) (c := 1) (d := d) (by decide) (by decide) hdpos
  have hden : 4 * 1 * 1 * d - 1 = q := by dsimp [d]; omega
  simpa only [hden, one_mul] using hd

theorem of_divisor_add_four {p q : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (hq : q % 4 = 3)
    (hd : q ∣ p + 4) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  let a := q / 4 + 1
  have ha : 0 < a := by dsimp [a]; omega
  have hqa : 4 * a = q + 1 := by dsimp [a]; omega
  obtain ⟨t, ht⟩ := hd
  have htpos : 0 < t := by cases t <;> simp_all
  have hp2 := hp.two_le
  have hbt : 1 < a * t := by
    have hsum : 4 * (a * t) = p + 4 + t := by
      calc 4 * (a * t) = (4 * a) * t := by ring
           _ = (q + 1) * t := by rw [hqa]
           _ = p + 4 + t := by rw [ht]; ring
    omega
  let b := a * t - 1
  have hb : 0 < b := by dsimp [b]; omega
  have hab : b + 1 = a * t := by dsimp [b]; omega
  have he : 4 * a * b = a * p + b + 1 := by
    have id₁ : 4 * a * (b + 1) = (q + 1) * (a * t) := by rw [hqa, hab]
    have id₂ : (q + 1) * (a * t) = a * (p + 4) + (b + 1) := by rw [ht, hab]; ring
    nlinarith only [id₁, id₂]
  apply distinct_unit_sum hp hm (x := b) (y := a * p) (z := a * p * b) hb
    (Nat.mul_pos ha hp.pos) (Nat.mul_pos (Nat.mul_pos ha hp.pos) hb)
  have eqR : 4 * (a : ℚ) * b = a * p + b + 1 := by exact_mod_cast he
  push_cast; field_simp; linear_combination eqR

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 1 → p % 5 = 1 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
    (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 = 1 → p % 5 ≠ 1 →
    (∀ q : ℕ, q % 4 = 3 → ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4) →
    (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
    (∃ c d k s : ℕ, 0 < c ∧ 0 < d ∧ k * s = 4 * c * c * d + 1 ∧ 4 * c * d ∣ p + s)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R1.H1 := by
  intro hfirst hother p hp hm
  have hfour : p % 4 = 1 := by omega
  by_cases hcovered : ∃ q : ℕ, q % 4 = 3 ∧ (q ∣ p + 1 ∨ q ∣ p + 4)
  · obtain ⟨q, hq, hfront | hback⟩ := hcovered
    · exact of_divisor_add_one hp hfour hq hfront
    · exact of_divisor_add_four hp hfour hq hback
  have hnone (q : ℕ) (hq : q % 4 = 3) : ¬ q ∣ p + 1 ∧ ¬ q ∣ p + 4 :=
    ⟨fun h => hcovered ⟨q, hq, Or.inl h⟩, fun h => hcovered ⟨q, hq, Or.inr h⟩⟩
  have witnesses := if h : p % 5 = 1 then hfirst p hp hm h hnone else hother p hp hm h hnone
  rcases witnesses with ⟨a, c, d, ha, hc, hd, hw⟩ | ⟨c, d, k, s, hc, hd, hr, hw⟩
  · exact congruence_first hp hfour ha hc hd hw
  · exact congruence_second hp hfour hc hd hr hw

end OMA.R_Erdos242_erdos_242_R1_H1_R2
