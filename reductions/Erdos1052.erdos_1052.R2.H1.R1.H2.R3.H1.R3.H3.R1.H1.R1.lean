import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R3.H3.R1.H1
-- Credit: @davidNbreslauer

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H1_R1

private theorem lowest_terms {A B x y : ℕ} (hA : 0 < A) (hy : 0 < y)
    (hcop : x.Coprime y) (heq : A * y = B * x) :
    A / (A.gcd B) = x ∧ B / (A.gcd B) = y := by
  have hyd : y ∣ B * x := heq ▸ dvd_mul_left y A
  obtain ⟨k, hk⟩ := hcop.symm.dvd_of_dvd_mul_right hyd
  have ha : A = k * x := Nat.eq_of_mul_eq_mul_left hy (by
    calc
      y * A = A * y := Nat.mul_comm ..
      _ = B * x := heq
      _ = y * (k * x) := by rw [hk, Nat.mul_assoc])
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h, ha] at hA)
  have hb : B = k * y := by rw [hk, Nat.mul_comm]
  have hg : A.gcd B = k := by rw [ha, hb, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]
  exact ⟨by rw [hg, ha, Nat.mul_div_cancel_left _ hkpos],
         by rw [hg, hb, Nat.mul_div_cancel_left _ hkpos]⟩

private theorem denominator_cases {A B p r : ℕ} (hA : 0 < A)
    (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hlt : p < r)
    (h : B * (p + 1) * (r + 1) = A * p * r) :
    (∃ k, 0 < k ∧ r + 1 = p * k ∧ A / (A.gcd B) = (p + 1) * k ∧ B / (A.gcd B) = r) ∨
    (A / (A.gcd B) = (p + 1) * (r + 1) ∧ B / (A.gcd B) = p * r) := by
  have hgap : p + 1 < r := by
    obtain ⟨i, hi⟩ := hp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hr.odd_of_ne_two hr2
    omega
  have hrc : r.Coprime (p + 1) := hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hgap)
  have hrr : r.Coprime (r + 1) := Nat.coprime_self_add_right.mpr (by simp)
  by_cases hd : p ∣ r + 1
  · obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hk)
    have hkd : k ∣ r + 1 := ⟨p, by rw [hk, Nat.mul_comm]⟩
    have hrk : r.Coprime k := hr.coprime_iff_not_dvd.mpr
      (fun hdiv => hr.coprime_iff_not_dvd.mp hrr (hdiv.trans hkd))
    have he : A * r = B * ((p + 1) * k) := Nat.eq_of_mul_eq_mul_left hp.pos (by
      calc
        p * (A * r) = A * p * r := by ac_rfl
        _ = B * (p + 1) * (r + 1) := h.symm
        _ = p * (B * ((p + 1) * k)) := by rw [hk]; ac_rfl)
    obtain ⟨ha, hb⟩ := lowest_terms hA hr.pos (hrc.mul_right hrk).symm he
    exact Or.inl ⟨k, hkpos, hk, ha, hb⟩
  · have hpp : p.Coprime (p + 1) := Nat.coprime_self_add_right.mpr (by simp)
    have hcop := (hpp.mul_right (hp.coprime_iff_not_dvd.mpr hd)).mul_left (hrc.mul_right hrr)
    exact Or.inr (lowest_terms hA (Nat.mul_pos hp.pos hr.pos) hcop.symm (by
      simpa only [Nat.mul_assoc] using h.symm))

/-- In the prime - denominator case the larger exterior prime is the denominator b.
The smaller is recovered from the positive gap a - b - 1 by one division. -/
def H1 : Prop := ∃ Q : ℕ, ∀ m : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun z => z ≠ 2 ∧ m.factorization z = 1)).card →
  let U := ∏ z ∈ m.primeFactors, (1 + z ^ m.factorization z)
  let g := (2 * m).gcd U
  let a := 2 * m / g
  let b := U / g
  let k := a - (b + 1)
  let s := (b + 1) / k
  b.Prime → s.Prime → s ≠ 2 → s < b → ¬s ∣ m → ¬b ∣ m →
  0 < k → k ∣ b + 1 →
  ∀ q ∈ m.primeFactors, q ≠ 2 → 2 ≤ m.factorization q → q ∣ a → q ≤ Q

/-- In the semiprime - denominator case both exterior primes can be read from a
factorization of the denominator. Their shifts determine the numerator. -/
def H2 : Prop := ∃ Q : ℕ, ∀ m : ℕ, 0 < m →
  2 ≤ (m.primeFactors.filter (fun z => z ≠ 2 ∧ m.factorization z = 1)).card →
  let U := ∏ z ∈ m.primeFactors, (1 + z ^ m.factorization z)
  let g := (2 * m).gcd U
  let a := 2 * m / g
  let b := U / g
  ∀ p r : ℕ, p.Prime → r.Prime → p ≠ 2 → p < r → ¬p ∣ m → ¬r ∣ m →
  b = p * r → a = (p + 1) * (r + 1) →
  ∀ q ∈ m.primeFactors, q ≠ 2 → 2 ≤ m.factorization q → q ∣ a → q ≤ Q


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1.H1 := by
  rintro ⟨Q₁, cut₁⟩ ⟨Q₂, cut₂⟩
  refine ⟨max Q₁ Q₂, ?_⟩
  intro m hm hcount
  let U := ∏ z ∈ m.primeFactors, (1 + z ^ m.factorization z)
  let g := (2 * m).gcd U
  dsimp only
  rintro ⟨t, ht, p, r, hp, hr, hp2, hr2, hne, hpm, hrm, htp, htr⟩ q hq hq2 he large
  have hu : 0 < U := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun z _ => by omega))
  have ha : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have balance := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1.balance_of_pair hu ht htp htr
  have bound (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hr2 : r ≠ 2)
      (hlt : p < r) (hpm : ¬p ∣ m) (hrm : ¬r ∣ m)
      (bal : U * (p + 1) * (r + 1) = 2 * m * p * r) (hd : q ∣ 2 * m / g) : q ≤ max Q₁ Q₂ := by
    rcases denominator_cases ha hp hr hp2 hr2 hlt bal with ⟨k, hk, hprod, hA, hB⟩ | ⟨hA, hB⟩
    · have hgap : 2 * m / g - (U / g + 1) = k := by
        change 2 * m / g = (p + 1) * k at hA
        change U / g = r at hB
        rw [hA, hB, hprod, Nat.add_mul, Nat.one_mul]
        omega
      have hrec : (U / g + 1) / k = p := by
        change U / g = r at hB
        rw [hB, hprod, Nat.mul_div_cancel _ hk]
      have hcut := cut₁ m hm hcount
      change (U / g).Prime → ((U / g + 1) / (2 * m / g - (U / g + 1))).Prime → _ at hcut
      rw [show 2 * m / (2 * m).gcd U - (U / (2 * m).gcd U + 1) = k from hgap] at hcut
      rw [show (U / (2 * m).gcd U + 1) / k = p from hrec, hB] at hcut
      exact le_trans (hcut hr hp hp2 hlt hpm hrm hk ⟨p, by rw [hprod, Nat.mul_comm]⟩
        q hq hq2 he hd) (le_max_left ..)
    · exact le_trans (cut₂ m hm hcount p r hp hr hp2 hlt hpm hrm hB hA q hq hq2 he hd)
        (le_max_right ..)
  have hnd : ¬q ∣ 2 * m / g := by
    intro hd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.not_le_of_gt large) (bound p r hp hr hp2 hr2 hlt hpm hrm balance hd)
    · exact (Nat.not_le_of_gt large) (bound r p hr hp hr2 hp2 hgt hrm hpm (by
        simpa only [Nat.mul_right_comm _ (r + 1) (p + 1), Nat.mul_right_comm _ r p] using balance) hd)
  have hcop := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr hnd
  have hpow : q ^ m.factorization q ∣ 2 * m := (Nat.ordProj_dvd m q).trans (dvd_mul_left m 2)
  have hscaled : q ^ m.factorization q ∣ (2 * m / g) * g := by
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  exact ((hcop.pow_left _).dvd_of_dvd_mul_left hscaled).trans (Nat.gcd_dvd_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H1_R1
