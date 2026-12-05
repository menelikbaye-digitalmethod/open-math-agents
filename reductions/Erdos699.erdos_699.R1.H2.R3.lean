import OMAReductions.R_Erdos699_erdos_699_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

-- Reduction Erdos699.erdos_699.R1.H2.R3 of step Erdos699.erdos_699.R1.H2
-- Credit: @wesleyfei1

/-!
For index three, an odd prime power `q > 3` dividing `n-r` with `r < 3`
forces `j % q ≤ r` in a counterexample. For `r=0` this implies
`C*j=n*d` with `C=3*2^v₂(n)`. Taking `r=1` implies
`n-1 ∣ 3*d*(C-d)`. When `4 ∣ n`, taking `r=2` gives another
divisor of `3*d*(C-d)*(C-2*d)`, namely `(n-2)/2`. It is coprime
to `n-1`, so their product divides that polynomial. The resulting
size bound forces the two-part of `n` to grow at least as `n^(2/3)`
on multiples of four. The midpoint is excluded separately.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3

private theorem small_pow {p a : ℕ} (hp : 3 ≤ p) (ha : 0 < a)
    (h : p ^ a ≤ 3) : p ^ a = 3 := by
  have hle : p ≤ p ^ a := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ a)
  omega

/-- In the absence of a simultaneous carry, any sufficiently large odd prime
power dividing `n-r`, with `r<3`, forces the remainder of `j` to be at most `r`. -/
private theorem residue_le {n j r p a : ℕ} (hnr : r ≤ n) (hr : r < 3)
    (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 0 < a) (hlarge : 3 < p ^ a)
    (hd : p ^ a ∣ n - r)
    (no : ¬ ∃ q b c : ℕ, q.Prime ∧ 3 ≤ q ∧ 0 < b ∧ 0 < c ∧
      n % q ^ b < 3 % q ^ b ∧ n % q ^ c < j % q ^ c) :
    j % p ^ a ≤ r := by
  have hn : n % p ^ a = r := by
    have hm := (Nat.modEq_iff_dvd' hnr).2 hd
    exact (show n % p ^ a = r % p ^ a from hm.symm).trans (Nat.mod_eq_of_lt (hr.trans hlarge))
  by_contra! h
  exact no ⟨p, a, a, hp, hp3, ha, ha,
    by rw [hn, Nat.mod_eq_of_lt hlarge]; exact hr, hn ▸ h⟩

private theorem odd_dvd_three_mul {n j u : ℕ} (hd : u ∣ n) (hu : ¬ 2 ∣ u)
    (no : ¬ ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b) :
    u ∣ 3 * j := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpu
  by_cases ha : a = 0
  · simp [ha]
  have hpdu : p ∣ u := (dvd_pow_self p ha).trans hpu
  have hp3 : 3 ≤ p := by
    by_contra! h
    have := hp.two_le
    have he : p = 2 := by omega
    exact hu (he ▸ hpdu)
  by_cases hlarge : 3 < p ^ a
  · have hj : j % p ^ a ≤ 0 :=
      residue_le (Nat.zero_le n) (by decide) hp hp3 (Nat.pos_of_ne_zero ha)
        hlarge (by simpa using hpu.trans hd) no
    exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.2 (Nat.le_zero.mp hj)) _
  · rw [small_pow hp3 (Nat.pos_of_ne_zero ha) (by omega)]
    exact dvd_mul_right _ _

private theorem predecessor_dvd {n j C d : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hd : C * j = n * d) (hdC : d ≤ C)
    (no : ¬ ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b) :
    n - 1 ∣ 3 * (d * (C - d)) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  by_cases ha : a = 0
  · simp [ha]
  have hp3 : 3 ≤ p := by
    by_contra! h
    have := hp.two_le
    have htwo : p = 2 := by omega
    have hp' : p ∣ n - 1 := (dvd_pow_self p ha).trans hpa
    rw [htwo] at hp'
    omega
  by_cases hlarge : 3 < p ^ a
  · have hn1 : 1 ≡ n [MOD p ^ a] := (Nat.modEq_iff_dvd' hn).2 hpa
    have hdj : C * j ≡ d [MOD p ^ a] := by rw [hd]; simpa using hn1.symm.mul_right d
    have hj := residue_le hn (by decide) hp hp3 (Nat.pos_of_ne_zero ha) hlarge hpa no
    have hpart : p ^ a ∣ d * (C - d) := by
      have hj0 := Nat.zero_le (j % p ^ a)
      have hcases : j % p ^ a = 0 ∨ j % p ^ a = 1 := by omega
      rcases hcases with hj0 | hj1
      · have hm : j ≡ 0 [MOD p ^ a] := by simpa [Nat.ModEq] using hj0
        have hz : C * j ≡ 0 [MOD p ^ a] := by simpa using hm.mul_left C
        exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.1 (hdj.symm.trans hz)) _
      · have hm : j ≡ 1 [MOD p ^ a] := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p ^ a)] using hj1
        have hc : C * j ≡ C [MOD p ^ a] := by simpa using hm.mul_left C
        exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' hdC).1 (hdj.symm.trans hc)) _
    exact dvd_mul_of_dvd_right hpart _
  · rw [small_pow hp3 (Nat.pos_of_ne_zero ha) (by omega)]
    exact dvd_mul_right _ _

private theorem second_predecessor_dvd {n j C d : ℕ} (hn : 2 ≤ n) (h4 : 4 ∣ n)
    (hd : C * j = n * d) (hdC : 2*d ≤ C)
    (no : ¬ ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b) :
    (n - 2) / 2 ∣ 3 * (d * (C - d) * (C - 2*d)) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  by_cases ha : a = 0
  · simp [ha]
  have hp3 : 3 ≤ p := by
    by_contra! h
    have := hp.two_le
    have htwo : p = 2 := by omega
    have hp' : p ∣ (n - 2) / 2 := (dvd_pow_self p ha).trans hpa
    rw [htwo] at hp'
    omega
  by_cases hlarge : 3 < p ^ a
  · have h2n : 2 ∣ n - 2 := by omega
    have hfull := hpa.trans (Nat.div_dvd_of_dvd h2n)
    have hn2 : 2 ≡ n [MOD p ^ a] := (Nat.modEq_iff_dvd' hn).2 hfull
    have hdj : C * j ≡ 2*d [MOD p ^ a] := by rw [hd]; exact hn2.symm.mul_right d
    have hj := residue_le hn (by decide) hp hp3 (Nat.pos_of_ne_zero ha) hlarge hfull no
    have hc2 : Nat.Coprime (p ^ a) 2 := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
    have hparts : p ^ a ∣ d ∨ p ^ a ∣ C - d ∨ p ^ a ∣ C - 2*d := by
      have hj0 := Nat.zero_le (j % p ^ a)
      have hcases : j % p ^ a = 0 ∨ j % p ^ a = 1 ∨ j % p ^ a = 2 := by omega
      rcases hcases with hj0 | hj1 | hj2
      · have hm : j ≡ 0 [MOD p ^ a] := by simpa [Nat.ModEq] using hj0
        have hz : C * j ≡ 0 [MOD p ^ a] := by simpa using hm.mul_left C
        exact Or.inl (hc2.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.1 (hdj.symm.trans hz)))
      · have hm : j ≡ 1 [MOD p ^ a] := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p ^ a)] using hj1
        have hc : C * j ≡ C [MOD p ^ a] := by simpa using hm.mul_left C
        exact Or.inr (Or.inr ((Nat.modEq_iff_dvd' hdC).1 (hdj.symm.trans hc)))
      · have hm : j ≡ 2 [MOD p ^ a] := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 < p ^ a)] using hj2
        have hc : C * j ≡ 2*C [MOD p ^ a] := by
          simpa [Nat.mul_comm C 2] using hm.mul_left C
        have hsub := (Nat.modEq_iff_dvd' (by omega : 2*d ≤ 2*C)).1 (hdj.symm.trans hc)
        rw [← Nat.mul_sub] at hsub
        exact Or.inr (Or.inl (hc2.dvd_of_dvd_mul_left hsub))
    have hpart : p ^ a ∣ d * (C - d) * (C - 2*d) := by
      rcases hparts with h | h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
      · exact dvd_mul_of_dvd_right h _
    exact dvd_mul_of_dvd_right hpart _
  · rw [small_pow hp3 (Nat.pos_of_ne_zero ha) (by omega)]
    exact dvd_mul_right _ _

private theorem odd_impossible {n j : ℕ} (hj : 0 < j) (hj2 : 2*j ≤ n) (hn : 5 < n)
    (ho : ¬ 2 ∣ n)
    (no : ¬ ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b) :
    False := by
  have hn3 := odd_dvd_three_mul (dvd_refl n) ho no
  have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega : 3*j ≠ 0) hn3 (by omega)
  have hdiv : n - 2 ∣ 3 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp hpa
    by_cases ha : a = 0
    · simp [ha]
    have hp3 : 3 ≤ p := by
      by_contra! h
      have := hp.two_le
      have htwo : p = 2 := by omega
      have hp' : p ∣ n - 2 := (dvd_pow_self p ha).trans hpa
      rw [htwo] at hp'
      omega
    by_cases hlarge : 3 < p ^ a
    · have hn2 : 2 ≡ n [MOD p ^ a] := (Nat.modEq_iff_dvd' (by omega)).2 hpa
      have hj := residue_le (by omega) (by decide) hp hp3 (Nat.pos_of_ne_zero ha) hlarge hpa no
      have hmod : (3*(j % p ^ a)) % p ^ a = 2 := by
        change 2 % p ^ a = n % p ^ a at hn2
        rw [Nat.mod_eq_of_lt (show 2 < p ^ a by omega), ← heq] at hn2
        simpa [Nat.mul_mod_mod] using hn2.symm
      have hj0 := Nat.zero_le (j % p ^ a)
      have hjcases : j % p ^ a = 0 ∨ j % p ^ a = 1 ∨ j % p ^ a = 2 := by omega
      rcases hjcases with h | h | h
      · simp [h] at hmod
      · norm_num [h, Nat.mod_eq_of_lt hlarge] at hmod
      · have hs : 6 % p ^ a = 2 := by norm_num [h] at hmod ⊢; exact hmod
        have hq4 := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 6)).1
          (show 2 ≡ 6 [MOD p ^ a] by
            unfold Nat.ModEq
            rwa [Nat.mod_eq_of_lt (by omega : 2 < p ^ a), eq_comm])
        have hh := Nat.le_of_dvd (by decide : 0 < 6 - 2) hq4
        have he4 : p ^ a = 4 := by omega
        have hd4 : p ∣ 4 := (dvd_pow_self p ha).trans (he4 ▸ dvd_refl (p ^ a))
        have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 by exact hd4)
        have := Nat.le_of_dvd (by decide : 0 < 2) hp2
        omega
    · rw [small_pow hp3 (Nat.pos_of_ne_zero ha) (by omega)]
  have := Nat.le_of_dvd (by decide : 0 < 3) hdiv
  omega

/-- Besides the bound on the odd part, a failure imposes exact divisibility
on the predecessor and a quadratic size bound on the whole row. -/
private theorem constraint {n j : ℕ} (hj : 0 < j) (hj2 : 2 * j ≤ n) (he : 2 ∣ n)
    (no : ¬ ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b) :
    let C := 3 * 2 ^ (n.factorization 2)
    ∃ d : ℕ, 0 < d ∧ 2 * d ≤ C ∧ C * j = n * d ∧
      (n - 1) ∣ 3 * (d * (C - d)) ∧ 4 * (n - 1) ≤ 3 * C ^ 2 := by
  let C := 3 * ordProj[2] n
  change ∃ d : ℕ, 0 < d ∧ 2 * d ≤ C ∧ C * j = n * d ∧
    (n - 1) ∣ 3 * (d * (C - d)) ∧ 4 * (n - 1) ≤ 3 * C ^ 2
  have hn : 0 < n := by omega
  have hC : 0 < C := Nat.mul_pos (by decide) (Nat.ordProj_pos n 2)
  have hu := odd_dvd_three_mul (Nat.ordCompl_dvd n 2)
    (Nat.not_dvd_ordCompl Nat.prime_two hn.ne') no
  have hdiv : n ∣ C * j := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n 2]
    have hm := Nat.mul_dvd_mul_left (ordProj[2] n) hu
    convert hm using 1
    dsimp [C]
    ring
  obtain ⟨d, hd⟩ := hdiv
  have hd0 : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    simp [this, (Nat.mul_pos hC hj).ne'] at hd
  have hd2 : 2 * d ≤ C := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n * (2 * d) = 2 * (C * j) := by rw [hd]; ring
      _ = C * (2 * j) := by ring
      _ ≤ C * n := Nat.mul_le_mul_left _ hj2
      _ = n * C := Nat.mul_comm _ _
  have hdC : d ≤ C := by omega
  have hpred := predecessor_dvd hn he hd hdC no
  have hprod : 0 < 3 * (d * (C - d)) :=
    Nat.mul_pos (by decide) (Nat.mul_pos hd0 (by omega))
  have hx := Nat.le_of_dvd hprod hpred
  have hbound : 4 * (d * (C - d)) ≤ C ^ 2 := by
    zify [hdC]
    nlinarith only [sq_nonneg ((C : ℤ) - 2 * d)]
  exact ⟨d, hd0, hd2, hd, hpred, by omega⟩

private theorem stronger {n j : ℕ} (hj : 4 < j) (hj2 : 2*j ≤ n)
    (no : ¬ ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b) :
    let C := 3 * 2 ^ (n.factorization 2)
    2 ∣ n ∧ ∃ d : ℕ, 0 < d ∧ 2*d < C ∧ C*j = n*d ∧
      (n - 1) ∣ 3 * (d * (C - d)) ∧ 4 * (n - 1) ≤ 3 * C^2 ∧
      (4 ∣ n → (n - 1) * ((n - 2)/2) ∣ 3 * (d * (C-d) * (C-2*d)) ∧
        4 * ((n-1) * ((n-2)/2)) ≤ 3 * C^3) := by
  have he : 2 ∣ n := by
    by_contra ho
    exact odd_impossible (by omega) hj2 (by omega) ho no
  have hstrict : 2*j < n := by
    by_contra! h
    have hmid : 2*j = n := by omega
    have h := predecessor_dvd (C := 2) (d := 1) (by omega) he
      (by simpa using hmid) (by decide) no
    have := Nat.le_of_dvd (by decide : 0 < 3 * (1 * (2 - 1))) h
    omega
  let C := 3 * 2 ^ (n.factorization 2)
  obtain ⟨d, hd0, hd2, hd, hpred, hbound⟩ := constraint (by omega) hj2 he no
  change C*j = n*d at hd
  change 2*d ≤ C at hd2
  have hstrictd : 2*d < C := by
    refine lt_of_le_of_ne hd2 ?_
    intro h
    have hc : 0 < C := by positivity
    have hlt := Nat.mul_lt_mul_of_pos_left hstrict hc
    have hz : C*(2*j) = C*n := by nth_rw 2 [← h]; linear_combination 2*hd
    exact hlt.ne hz
  refine ⟨he, d, hd0, hstrictd, hd, hpred, hbound, fun h4 => ?_⟩
  have hsecond := second_predecessor_dvd (by omega) h4 hd hd2 no
  have hcop : Nat.Coprime (n-1) ((n-2)/2) := by
    apply Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (by omega : 2 ∣ n-2))
    have heq : n-1 = (n-2)+1 := by omega
    rw [heq]
    simp [Nat.Coprime]
  have hdvd : (n-1)*((n-2)/2) ∣ 3 * (d * (C-d) * (C-2*d)) := by
    apply hcop.mul_dvd_of_dvd_of_dvd _ hsecond
    have hh := dvd_mul_of_dvd_left hpred (C-2*d)
    rwa [Nat.mul_assoc] at hh
  have hpos : 0 < 3 * (d * (C-d) * (C-2*d)) := by
    exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hd0 (by omega)) (by omega))
  have hf : 4 * (d*(C-d)) ≤ C^2 := by
    have hdC : d ≤ C := by omega
    zify [hdC]
    nlinarith only [sq_nonneg ((C : ℤ) - 2 * d)]
  refine ⟨hdvd, ?_⟩
  calc
    4*((n-1)*((n-2)/2)) ≤ 4*(3*(d*(C-d)*(C-2*d))) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hdvd)
    _ = 3*((4*(d*(C-d)))*(C-2*d)) := by ring
    _ ≤ 3*(C^2*C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hf (Nat.sub_le _ _))
    _ = 3*C^3 := by ring


/-- The cubic column with the necessary residue and size constraints. -/
def H1 : Prop := ∀ n j : ℕ, 4 < j → 2*j ≤ n → n ≤ j^2 → 2 ∣ n →
    (let C := 3 * 2 ^ (n.factorization 2)
     ∃ d : ℕ, 0 < d ∧ 2*d < C ∧ C*j = n*d ∧
      (n - 1) ∣ 3 * (d * (C - d)) ∧ 4 * (n - 1) ≤ 3 * C^2 ∧
      (4 ∣ n → (n - 1) * ((n - 2)/2) ∣ 3 * (d * (C-d) * (C-2*d)) ∧
        4 * ((n-1) * ((n-2)/2)) ≤ 3 * C^3)) →
    ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b

/-- Higher columns after testing the largest power of each relevant prime
in each of the first `i` row factors. -/
def H2 : Prop := ∀ n i j : ℕ, 4 ≤ i → i < j → j ≤ n/2 → n ≤ j^2 →
    3*i < 2*j →
    (∀ r p : ℕ, r < i → p.Prime → i ≤ p →
      let q := p ^ (n-r).factorization p
      i < q → j % q ≤ r) →
    ∃ p a b : ℕ, p.Prime ∧ i ≤ p ∧ 0 < a ∧ 0 < b ∧
      n % p ^ a < i % p ^ a ∧ n % p ^ b < j % p ^ b

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1.H2 := by
  intro three higher n i j hi hij hjn hsq hfar
  by_contra no
  by_cases h3 : i = 3
  · subst i
    obtain ⟨he, hbound⟩ := stronger (by omega) (by omega) no
    exact no (three n j (by omega) (by omega) hsq he hbound)
  · apply no
    refine higher n i j (by omega) hij hjn hsq hfar ?_
    intro r p hr hp hpi
    let a := (n-r).factorization p
    change i < p^a → j % p^a ≤ r
    intro hlarge
    have ha : 0 < a := by
      by_contra! hz
      have hzero : a = 0 := by omega
      rw [hzero, pow_zero] at hlarge
      omega
    have hm : n % p^a = r := by
      have hmod := (Nat.modEq_iff_dvd' (show r ≤ n by omega)).2 (Nat.ordProj_dvd (n-r) p)
      exact (show n % p^a = r % p^a from hmod.symm).trans
        (Nat.mod_eq_of_lt (hr.trans hlarge))
    by_contra! h
    exact no ⟨p, a, a, hp, hpi, ha, ha,
      by rw [hm, Nat.mod_eq_of_lt hlarge]; exact hr, hm ▸ h⟩

end OMA.R_Erdos699_erdos_699_R1_H2_R3
