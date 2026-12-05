import OMAReductions.R_oeis_a282290_R1_H3_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Credit: @csjune
namespace OMA.R_oeis_a282290_R1_H3_R1

open OMA.S_oeis_a282290

private theorem even_power (p j : ℕ) (h : p ≡ 3 [MOD 4]) : p ^ (2 * j) ≡ 1 [MOD 4] := by
  have hs : p ^ 2 ≡ 1 [MOD 4] := (h.pow 2).trans (by decide)
  simpa only [pow_mul, one_pow] using hs.pow j

private theorem odd_power (p j : ℕ) (h : p ≡ 3 [MOD 4]) : p ^ (2 * j + 3) ≡ 3 [MOD 4] := by
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, pow_succ]
  simpa only [one_mul] using (even_power p (j + 1) h).mul h

private theorem proper_power (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    IsProperPrimePow (p ^ e) :=
  ⟨(isPrimePow_nat_iff _).mpr ⟨p, e, hp, by omega, rfl⟩, Nat.Prime.not_prime_pow he⟩

private theorem dyadic_div (k : ℕ) : 4 ∣ 2 ^ (k + 2) :=
  pow_dvd_pow 2 (by omega : 2 ≤ k + 2)

private theorem classify_shifts : H1 := by
  intro u
  constructor
  · rintro ⟨⟨hpow, hnp⟩, hbad⟩
    obtain ⟨p, e, hp, epos, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have enot : e ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
    by_cases htwo : p = 2
    · subst p
      exact Or.inl ⟨e - 2, by rw [Nat.sub_add_cancel (by omega : 2 ≤ e)]⟩
    have oddp := hp.mod_two_eq_one_iff_ne_two.mpr htwo
    have hthree : p % 4 = 3 := by
      by_contra h
      have hone : p ≡ 1 [MOD 4] := by change p % 4 = 1; omega
      apply hbad
      change p ^ e ≡ 1 [MOD 4]
      simpa only [one_pow] using hone.pow e
    have heodd : e % 2 = 1 := by
      by_contra h
      have hshape : e = 2 * (e / 2) := by omega
      have he := even_power p (e / 2) hthree
      rw [← hshape] at he
      exact hbad he
    refine Or.inr ⟨p, (e - 3) / 2, hp, hthree, ?_⟩
    congr 1
    omega
  · rintro (⟨k, rfl⟩ | ⟨p, j, hp, hthree, rfl⟩)
    · exact ⟨proper_power 2 _ Nat.prime_two (by omega), by
        have := Nat.mod_eq_zero_of_dvd (dyadic_div k)
        omega⟩
    · refine ⟨proper_power p _ hp (by omega), ?_⟩
      have he : p ^ (2 * j + 3) % 4 = 3 := odd_power p j hthree
      omega

private theorem linear_residue {c m j : ℕ} (co : c.Coprime m) (hj : j ≤ m) :
    ∃ a : ℕ, m ∣ c * a + j := by
  let z := Nat.chineseRemainder co 0 (m - j)
  obtain ⟨a, ha⟩ := Nat.modEq_zero_iff_dvd.mp z.property.1
  have rel := z.property.2.add_right j
  rw [Nat.sub_add_cancel hj] at rel
  have shifted := Nat.modEq_zero_iff_dvd.mp (rel.trans (dvd_refl m).modEq_zero_nat)
  exact ⟨a, ha ▸ shifted⟩

/-- For any fixed multiplier and length, a multiple of an arbitrarily large
prime congruent to one modulo four can be followed by a whole block of
integers with large prime-square divisors. -/
theorem prime_before_block (c W B : ℕ) (hc : 0 < c) :
    ∃ q > B, q.Prime ∧ q % 4 = 1 ∧ ∀ j ∈ Finset.Icc 1 W,
      ∃ l > W, l.Prime ∧ l ^ 2 ∣ c * q + j := by
  classical
  let s := Finset.Icc 1 W
  let l (j : ℕ) := Nat.nth Nat.Prime (c + W + j + 3)
  have prime (j : ℕ) : (l j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have large (j : ℕ) : c + W + j + 3 ≤ l j := Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  have disjoint (i j : ℕ) (ne : i ≠ j) : (l i).Coprime (l j) := by
    apply (Nat.coprime_primes (prime i) (prime j)).mpr
    intro eq
    have he : c + W + i + 3 = c + W + j + 3 := Nat.nth_injective Nat.infinite_setOfPred_prime eq
    exact ne (by omega)
  let m (j : ℕ) := l j ^ 2
  have exists_residue (j : ℕ) : ∃ a : ℕ, m j ∣ c * a + j := by
    have hjl : j ≤ l j := by have := large j; omega
    have hcl : c.Coprime (l j) := ((prime j).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hc (by have := large j; omega))).symm
    exact linear_residue (hcl.pow_right 2) (hjl.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  choose a ha using exists_residue
  let crt := Nat.chineseRemainderOfFinset a m s
    (fun j _ => pow_ne_zero _ (prime j).ne_zero)
    (fun i _ j _ ne => (disjoint i j ne).pow 2 2)
  let D := ∏ j ∈ s, m j
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (prime j).ne_zero
  have fourCop : Nat.Coprime 4 D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j _
    have oddCop : Nat.Coprime 2 (l j) :=
      (Nat.coprime_primes Nat.prime_two (prime j)).mpr (by have := large j; omega)
    exact oddCop.pow 2 2
  let b := Nat.chineseRemainder fourCop 1 crt.val
  have shifted (j : ℕ) (hj : j ∈ s) : m j ∣ c * b.val + j := by
    have rel : b.val ≡ a j [MOD m j] :=
      (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m hj) b.property.2).trans (crt.property j hj)
    exact (((rel.mul_left c).add_right j).dvd_iff (dvd_refl (m j))).mpr (ha j)
  have cop : b.val.Coprime (4 * D) := by
    apply Nat.coprime_mul_iff_right.mpr
    constructor
    · change b.val.gcd 4 = 1
      rw [b.property.1.gcd_eq]
      decide
    · apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply (prime j).coprime_iff_not_dvd.mpr
      intro hd
      have lp : l j ∣ m j := dvd_pow_self _ (by decide : 2 ≠ 0)
      have hjl : l j ∣ j := (Nat.dvd_add_right (dvd_mul_of_dvd_right hd c)).mp (lp.trans (shifted j hj))
      exact Nat.not_dvd_of_pos_of_lt (Finset.mem_Icc.mp hj).1 (by have := large j; omega) hjl
  obtain ⟨q, hB, hq, hrel⟩ := Nat.forall_exists_prime_gt_and_modEq B (mul_ne_zero (by decide) hD) cop
  refine ⟨q, hB, hq, (Nat.ModEq.of_dvd (dvd_mul_right 4 D) hrel).trans b.property.1, ?_⟩
  intro j hj
  refine ⟨l j, by have := large j; omega, prime j, ?_⟩
  have hmD : m j ∣ D := Finset.dvd_prod_of_mem m hj
  have rel : q ≡ b.val [MOD m j] := Nat.ModEq.of_dvd (hmD.trans (dvd_mul_left D 4)) hrel
  exact (((rel.mul_left c).add_right j).dvd_iff (dvd_refl (m j))).mpr (shifted j hj)

/-- Each shift in residue zero or three is exactly the least shift leaving a
squarefree complement on arbitrarily large inputs congruent to one modulo four. -/
theorem prescribed_least_shift (w B : ℕ) (hw : w % 4 = 0 ∨ w % 4 = 3) :
    ∃ n > B, n % 4 = 1 ∧ w ≤ n ∧ IsSquarefreeGtOne (n - w) ∧
      ∀ u < w, ¬Squarefree (n - u) := by
  let c := if w % 4 = 0 then 1 else 2
  have splitResidue : (c = 1 ∧ w % 4 = 0) ∨ (c = 2 ∧ w % 4 = 3) := by
    rcases hw with h | h
    · exact Or.inl ⟨if_pos h, h⟩
    · exact Or.inr ⟨if_neg (by omega), h⟩
  have hc : 0 < c := by rcases splitResidue with h | h <;> omega
  obtain ⟨q, hB, hq, hqmod, block⟩ := prime_before_block c w B hc
  have residue : (c * q + w) % 4 = 1 := by
    rcases splitResidue with ⟨hc1, hw0⟩ | ⟨hc2, hw3⟩
    · rw [hc1, one_mul, Nat.add_mod, hqmod, hw0]
    · rw [hc2, Nat.add_mod, Nat.mul_mod, hqmod, hw3]
  have squarefree : Squarefree (c * q) := by
    rcases splitResidue with ⟨hc1, _⟩ | ⟨hc2, _⟩
    · simpa only [hc1, one_mul] using hq.squarefree
    · rw [hc2, Nat.squarefree_mul_iff]
      exact ⟨(Nat.coprime_primes Nat.prime_two hq).mpr (by omega), Nat.prime_two.squarefree, hq.squarefree⟩
  have hqle : q ≤ c * q := Nat.le_mul_of_pos_left q hc
  have hlarge := hq.one_lt
  refine ⟨c * q + w, by omega, residue, Nat.le_add_left _ _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel]
    exact ⟨by omega, squarefree⟩
  · intro u hu hs
    obtain ⟨p, _, hp, hd⟩ := block (w - u) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have heq : c * q + (w - u) = c * q + w - u := by omega
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa only [sq, heq] using hd)

/-- A proper prime power is the least shift for arbitrarily large represented
inputs in residue one precisely when it is one of the two explicit shapes. -/
theorem least_shift_iff (w : ℕ) :
    (IsProperPrimePow w ∧ ∀ B : ℕ, ∃ n > B, n % 4 = 1 ∧ w ≤ n ∧
      IsSquarefreeGtOne (n - w) ∧ ∀ u < w, ¬Squarefree (n - u)) ↔
    (∃ k : ℕ, w = 2 ^ (k + 2)) ∨
      ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ w = p ^ (2 * j + 3) := by
  constructor
  · rintro ⟨hpow, hall⟩
    obtain ⟨n, _, hn, hw, hs, _⟩ := hall 0
    apply (classify_shifts w).mp
    refine ⟨hpow, fun h => ?_⟩
    have four : 4 ∣ n - w := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.squarefree_iff_prime_squarefree.mp hs.2 2 Nat.prime_two) four
  · intro hshape
    have hpow := ((classify_shifts w).mpr hshape).1
    apply And.intro hpow
    intro B
    apply prescribed_least_shift w B
    rcases hshape with ⟨k, rfl⟩ | ⟨p, j, hp, hthree, rfl⟩
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (dyadic_div k))
    · exact Or.inr (odd_power p j hthree)

end OMA.R_oeis_a282290_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a282290_R1_H3_R1.H1 :=
  OMA.R_oeis_a282290_R1_H3_R1.classify_shifts
