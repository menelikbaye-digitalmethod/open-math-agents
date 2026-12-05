import OMAReductions.R_oeis_a241568_R1

namespace OMA.R_oeis_a241568_R1_H2_R2

/-! A prime in the remaining classes must pass seven more quadratic character tests.
The numerators 21, 55, 89, 233, 377, 987, and 1597 are Fibonacci numbers.
Tests are stated with these fixed denominators, so each is a congruence condition on p.
The signs differ between p = 1 and p = 23 modulo 24. -/

private lemma test_bounds (i : ℕ) (hi : i ∈ ([8, 10, 11, 13, 14, 16, 17] : List ℕ)) :
    0 < Nat.fib i ∧ Nat.fib i ≤ 1597 ∧ Nat.fib i % 2 = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Quadratic reciprocity transfers a square modulo p to a Jacobi symbol with fixed denominator. -/
private lemma reversed_character {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q % 2 = 1)
    (hq0 : 0 < q) (hqp : q < p) (h : IsSquare (q : ZMod p)) :
    jacobiSym p q = if p % 4 = 3 ∧ q % 4 = 3 then -1 else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (q : ZMod p) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt hq0 hqp
    ((ZMod.natCast_eq_zero_iff q p).mp hz)
  have hf : jacobiSym q p = 1 :=
    (jacobiSym.legendreSym.to_jacobiSym p q).symm.trans ((legendreSym.eq_one_iff' p hn).mpr h)
  have hr := jacobiSym.quadratic_reciprocity_if (a := p) (b := q)
    (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hq
  rw [hf] at hr
  exact hr.symm

private lemma combine_residues {p r : ℕ} (h24 : p % 24 = r % 24)
    (h5 : p % 5 = r % 5) (h13 : p % 13 = r % 13) : p % 1560 = r % 1560 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 120 13)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 24 5)).mp ⟨h24,h5⟩,h13⟩

private lemma candidate {p k : ℕ} (hp : p.Prime) (j : ℕ) (hj : Nat.fib j = k)
    (hb : 0 < k ∧ 2*k < p) (h : jacobiSym k p = -1) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = z) ∧ ¬ IsSquare (z : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨k,hb.1,by omega,⟨j,hj⟩,(legendreSym.eq_neg_one_iff' p).mp ((jacobiSym.legendreSym.to_jacobiSym p k).trans h)⟩

set_option maxHeartbeats 2000000 in
private lemma small_case {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hb : p ≤ 3194)
    (h24 : p % 24 = 1 ∨ p % 24 = 23) (h5 : p % 5 = 1 ∨ p % 5 = 4)
    (h13 : p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h13
  rcases h24 with h24|h24 <;> rcases h5 with h5|h5 <;>
    rcases h13 with h13|h13|h13|h13|h13|h13
  · have h := combine_residues (r := 1) h24 h5 h13
    change p % 1560 = 1 at h
    have hc : p = 1561 ∨ p = 3121 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 7) (b := 223) (by decide) (by decide) hp)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 601) h24 h5 h13
    change p % 1560 = 601 at h
    have hc : p = 601 ∨ p = 2161 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 121) h24 h5 h13
    change p % 1560 = 121 at h
    have hc : p = 121 ∨ p = 1681 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 11) (b := 11) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 41) (b := 41) (by decide) (by decide) hp)
  · have h := combine_residues (r := 841) h24 h5 h13
    change p % 1560 = 841 at h
    have hc : p = 841 ∨ p = 2401 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 29) (b := 29) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 7) (b := 343) (by decide) (by decide) hp)
  · have h := combine_residues (r := 361) h24 h5 h13
    change p % 1560 = 361 at h
    have hc : p = 361 ∨ p = 1921 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 19) (b := 19) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 17) (b := 113) (by decide) (by decide) hp)
  · have h := combine_residues (r := 961) h24 h5 h13
    change p % 1560 = 961 at h
    have hc : p = 961 ∨ p = 2521 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 31) (b := 31) (by decide) (by decide) hp)
    · exact candidate (k := 34) hp 9 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 1249) h24 h5 h13
    change p % 1560 = 1249 at h
    have hc : p = 1249 ∨ p = 2809 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact False.elim (Nat.not_prime_mul (a := 53) (b := 53) (by decide) (by decide) hp)
  · have h := combine_residues (r := 289) h24 h5 h13
    change p % 1560 = 289 at h
    have hc : p = 289 ∨ p = 1849 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 17) (b := 17) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 43) (b := 43) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1369) h24 h5 h13
    change p % 1560 = 1369 at h
    have hc : p = 1369 ∨ p = 2929 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 37) (b := 37) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 29) (b := 101) (by decide) (by decide) hp)
  · have h := combine_residues (r := 529) h24 h5 h13
    change p % 1560 = 529 at h
    have hc : p = 529 ∨ p = 2089 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 23) (b := 23) (by decide) (by decide) hp)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 49) h24 h5 h13
    change p % 1560 = 49 at h
    have hc : p = 49 ∨ p = 1609 ∨ p = 3169 := by omega
    rcases hc with rfl|rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 7) (b := 7) (by decide) (by decide) hp)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 649) h24 h5 h13
    change p % 1560 = 649 at h
    have hc : p = 649 ∨ p = 2209 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 11) (b := 59) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 47) (b := 47) (by decide) (by decide) hp)
  · have h := combine_residues (r := 911) h24 h5 h13
    change p % 1560 = 911 at h
    have hc : p = 911 ∨ p = 2471 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact False.elim (Nat.not_prime_mul (a := 7) (b := 353) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1511) h24 h5 h13
    change p % 1560 = 1511 at h
    have hc : p = 1511 ∨ p = 3071 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 55) hp 10 (by decide) (by decide) (by norm_num)
    · exact False.elim (Nat.not_prime_mul (a := 37) (b := 83) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1031) h24 h5 h13
    change p % 1560 = 1031 at h
    have hc : p = 1031 ∨ p = 2591 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 191) h24 h5 h13
    change p % 1560 = 191 at h
    have hc : p = 191 ∨ p = 1751 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact False.elim (Nat.not_prime_mul (a := 17) (b := 103) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1271) h24 h5 h13
    change p % 1560 = 1271 at h
    have hc : p = 1271 ∨ p = 2831 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 31) (b := 41) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 19) (b := 149) (by decide) (by decide) hp)
  · have h := combine_residues (r := 311) h24 h5 h13
    change p % 1560 = 311 at h
    have hc : p = 311 ∨ p = 1871 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 34) hp 9 (by decide) (by decide) (by norm_num)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 599) h24 h5 h13
    change p % 1560 = 599 at h
    have hc : p = 599 ∨ p = 2159 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact False.elim (Nat.not_prime_mul (a := 17) (b := 127) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1199) h24 h5 h13
    change p % 1560 = 1199 at h
    have hc : p = 1199 ∨ p = 2759 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 11) (b := 109) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 31) (b := 89) (by decide) (by decide) hp)
  · have h := combine_residues (r := 719) h24 h5 h13
    change p % 1560 = 719 at h
    have hc : p = 719 ∨ p = 2279 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 34) hp 9 (by decide) (by decide) (by norm_num)
    · exact False.elim (Nat.not_prime_mul (a := 43) (b := 53) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1439) h24 h5 h13
    change p % 1560 = 1439 at h
    have hc : p = 1439 ∨ p = 2999 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)
    · exact candidate (k := 34) hp 9 (by decide) (by decide) (by norm_num)
  · have h := combine_residues (r := 959) h24 h5 h13
    change p % 1560 = 959 at h
    have hc : p = 959 ∨ p = 2519 := by omega
    rcases hc with rfl|rfl
    · exact False.elim (Nat.not_prime_mul (a := 7) (b := 137) (by decide) (by decide) hp)
    · exact False.elim (Nat.not_prime_mul (a := 11) (b := 229) (by decide) (by decide) hp)
  · have h := combine_residues (r := 1559) h24 h5 h13
    change p % 1560 = 1559 at h
    have hc : p = 1559 ∨ p = 3119 := by omega
    rcases hc with rfl|rfl
    · exact candidate (k := 34) hp 9 (by decide) (by decide) (by norm_num)
    · exact candidate (k := 21) hp 8 (by decide) (by decide) (by norm_num)

def H1 : Prop := ∀ p : ℕ, p.Prime → 3194 < p → p % 24 = 1 →
    (p % 5 = 1 ∨ p % 5 = 4) → p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ) →
    (∀ i ∈ ([8, 10, 11, 13, 14, 16, 17] : List ℕ), jacobiSym p (Nat.fib i) = 1) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

def H2 : Prop := ∀ p : ℕ, p.Prime → 3194 < p → p % 24 = 23 →
    (p % 5 = 1 ∨ p % 5 = 4) → p % 13 ∈ ([1, 3, 4, 9, 10, 12] : List ℕ) →
    (∀ i ∈ ([8, 10, 11, 13, 14, 16, 17] : List ℕ),
      jacobiSym p (Nat.fib i) = if Nat.fib i % 4 = 3 then -1 else 1) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (p - 1) / 2 ∧ (∃ m : ℕ, Nat.fib m = k) ∧ ¬ IsSquare (k : ZMod p)

theorem main : H1 → H2 → OMA.R_oeis_a241568_R1.H2 := by
  intro plus minus p hp hp3 h24 h5 h13
  by_cases hb : p ≤ 3194
  · exact small_case hp hp3 hb h24 h5 h13
  by_cases hall : ∀ i ∈ ([8, 10, 11, 13, 14, 16, 17] : List ℕ), IsSquare (Nat.fib i : ZMod p)
  · rcases h24 with h1|h23
    · apply plus p hp (by omega) h1 h5 h13
      intro i hi
      obtain ⟨hpos,hle,hodd⟩ := test_bounds i hi
      simpa [show p % 4 ≠ 3 by omega] using reversed_character hp (by omega) hodd hpos (by omega) (hall i hi)
    · apply minus p hp (by omega) h23 h5 h13
      intro i hi
      obtain ⟨hpos,hle,hodd⟩ := test_bounds i hi
      simpa [show p % 4 = 3 by omega] using reversed_character hp (by omega) hodd hpos (by omega) (hall i hi)
  · push Not at hall
    obtain ⟨i,hi,hn⟩ := hall
    obtain ⟨hpos,hle,_⟩ := test_bounds i hi
    exact ⟨Nat.fib i,hpos,by omega,⟨i,rfl⟩,hn⟩

end OMA.R_oeis_a241568_R1_H2_R2
