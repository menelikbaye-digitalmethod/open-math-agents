import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3
-- Credit: @thematthewdunlop-cpu

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R2



theorem odd_character_factor {z M : ℕ} (hM : M ≠ 0)
    (hneg : jacobiSym (M : ℤ) z = -1) :
    ∃ q ∈ M.primeFactors, Odd (M.factorization q) ∧ jacobiSym (q : ℤ) z = -1 := by
  let χ : ℤ →* ℤ :=
    { toFun := fun x => jacobiSym x z
      map_one' := jacobiSym.one_left z
      map_mul' := fun x y => jacobiSym.mul_left x y z }
  have hprod : (∏ q ∈ M.primeFactors, (χ (q : ℤ)) ^ M.factorization q) = -1 := by
    have hf := congrArg (fun x : ℕ => χ (x : ℤ)) (Nat.prod_primeFactors_pow_factorization hM)
    simp only [Nat.cast_prod, Nat.cast_pow, map_prod, map_pow] at hf
    exact hf.symm.trans hneg
  by_contra h
  have hnon : 0 ≤ ∏ q ∈ M.primeFactors, (χ (q : ℤ)) ^ M.factorization q := by
    apply Finset.prod_nonneg
    intro q hq
    rcases jacobiSym.trichotomy (q : ℤ) z with hq0 | hq1 | hqn
    · exact pow_nonneg (show 0 ≤ χ (q : ℤ) by change 0 ≤ jacobiSym _ _; omega) _
    · exact pow_nonneg (show 0 ≤ χ (q : ℤ) by change 0 ≤ jacobiSym _ _; omega) _
    · have he : Even (M.factorization q) := Nat.not_odd_iff_even.mp (fun ho => h ⟨q,hq,ho,hqn⟩)
      exact he.pow_nonneg _
  omega

theorem successor_character {z M e : ℕ} (he : 0 < e)
    (hbal : 2*M = z^e+1) (htwo : jacobiSym 2 z = -1) : jacobiSym (M : ℤ) z = -1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hc : 2*(M : ℤ) = 1 + (z : ℤ)^k*z := by exact_mod_cast (show 2*M = 1+z^k*z by rw [hbal, pow_succ, Nat.add_comm])
  have hm : (2*(M : ℤ)) % (z : ℤ) = 1 % (z : ℤ) := by rw [hc, Int.add_mul_emod_self_right]
  have h := jacobiSym.mod_left' hm
  rw [jacobiSym.mul_left, htwo, jacobiSym.one_left] at h
  omega


theorem successor_prime {z M e : ℕ} (he : 0 < e) (hz : z % 8 = 3 ∨ z % 8 = 5)
    (hbal : 2*M = z^e+1) :
    ∃ q ∈ M.primeFactors, Odd (M.factorization q) ∧ jacobiSym (q : ℤ) z = -1 := by
  have hodd : Odd z := Nat.odd_iff.mpr (by omega)
  have htwo : jacobiSym 2 z = -1 := by
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hM : M ≠ 0 := by intro h; subst M; simp at hbal
  exact odd_character_factor hM (successor_character he hbal htwo)

theorem upper_dyadic_certificate {q z e b k : ℕ} (hq : q.Prime) (h4 : q % 4 = 1)
    (hoddz : Odd z) (hchar : jacobiSym (q : ℤ) z = -1)
    (hd : q ∣ z^e + 1) (he : e = 2^b*k) (hk : Odd k) : ¬ 2^(b+2) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hswap := jacobiSym.quadratic_reciprocity_one_mod_four h4 hoddz
  have hleg : legendreSym q (z : ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, ← hswap, hchar]
  have hpow : (z : ZMod q)^(q/2) = -1 := by
    have h := (legendreSym.eq_pow q (z : ℤ)).symm
    rw [hleg] at h
    simpa using h
  have hze : (z : ZMod q)^e = -1 := by
    have hz0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz0
    exact eq_neg_of_add_eq_zero_left hz0
  rintro ⟨t,ht⟩
  have hex : q/2 = 2^b*(2*t) := by
    rw [show b+2=b+1+1 by omega, pow_succ, pow_succ] at ht
    have hqpos := hq.pos
    have hn : 2^b*2*2*t = 2*(2^b*(2*t)) := by ring
    omega
  have hres : (-1 : ZMod q) = 1 := calc
    (-1 : ZMod q) = (-1)^k := (hk.neg_one_pow).symm
    _ = ((z : ZMod q)^(q/2))^k := by rw [hpow]
    _ = ((z : ZMod q)^e)^(2*t) := by rw [← pow_mul, ← pow_mul, hex, he]; ring_nf
    _ = 1 := by rw [hze, pow_mul]; norm_num
  have ht0 : (2 : ZMod q) = 0 := by linear_combination -hres
  have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using ht0)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have := hq.two_le
  omega

theorem witness_for_successor {z e : ℕ}
    (he : 0 < e) (heven : Even e) (hz : z % 8 = 3 ∨ z % 8 = 5)
    (hallowed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^e + 1 → 512 ∣ q-1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ z^e + 1 ∧
      Odd (((z^e+1)/2).factorization q) ∧ jacobiSym (z : ℤ) q = -1 ∧
      ∀ b k : ℕ, e = 2^b*k → Odd k → ¬ 2^(b+2) ∣ q-1 := by
  have ho : Odd z := Nat.odd_iff.mpr (by omega)
  obtain ⟨d, hd⟩ := heven
  obtain ⟨u, hu⟩ := ho.pow (n := d)
  let M := 2*(u*u+u)+1
  have hbal : 2*M = z^e+1 := by
    rw [show e = d*2 by omega, pow_mul, hu]
    dsimp [M]
    ring
  obtain ⟨q, hqM, hOdd, hNeg⟩ := successor_prime he hz hbal
  obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqM
  have hq2 : q ≠ 2 := by
    rintro rfl
    dsimp [M] at hqd
    omega
  have hdz : q ∣ z^e+1 := by rw [← hbal]; exact dvd_mul_of_dvd_right hqd 2
  obtain ⟨v, hv⟩ := hallowed q hq hq2 hdz
  have hqpos := hq.pos
  have h4 : q % 4 = 1 := by omega
  have hhalf : (z^e+1)/2 = M := by omega
  refine ⟨q, hq, hq2, hdz, hhalf.symm ▸ hOdd, ?_, ?_⟩
  · rwa [← jacobiSym.quadratic_reciprocity_one_mod_four h4 ho]
  · intro b k hdec hk
    exact upper_dyadic_certificate hq h4 ho hNeg hdz hdec hk

theorem other_residues {z : ℕ} (ho : Odd z) (hc : ¬ (z % 8 = 3 ∨ z % 8 = 5)) :
    z % 8 = 1 ∨ z % 8 = 7 := by
  have := Nat.odd_iff.mp ho
  omega

def H1 : Prop := ∀ z : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → (z % 8 = 1 ∨ z % 8 = 7) → padicValNat 2 n ≤ A

def H2 : Prop := ∀ z : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → (z % 8 = 3 ∨ z % 8 = 5) → (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ z^(n.factorization z) + 1 ∧
      Odd (((z^(n.factorization z)+1)/2).factorization q) ∧ jacobiSym (z : ℤ) q = -1 ∧
      ∀ b k : ℕ, n.factorization z = 2^b*k → Odd k → ¬ 2^(b+2) ∣ q-1) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 z
  obtain ⟨A, hA⟩ := h1 z
  obtain ⟨B, hB⟩ := h2 z
  refine ⟨max A B, ?_⟩
  intro n hnPrime hzlo hzhi hn hns S hS hfloor hprod h4 h3 h5 h7 h19 hN h16 hmod h31 hsmall h223 h991 h1783 h48 hmass h2card h128 h20 hzS hmin he256 hallowed
  have hzodd : Odd z := hnPrime.odd_of_ne_two (ne_of_gt (lt_of_lt_of_le (by decide : 2 < 2622) hzlo))
  by_cases hc : z % 8 = 3 ∨ z % 8 = 5
  · have hexp : 2 ≤ n.factorization z :=
      (hnPrime.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS z).mp hzS).2.2
    have heven : Even (n.factorization z) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 256) he256)
    have hw := witness_for_successor (lt_of_lt_of_le (by decide : 0 < 2) hexp) heven hc
      (fun q hq hq2 hd => (hallowed q hq hq2 hd).2.2)
    exact (hB n hnPrime hzlo hzhi hn hns S hS hfloor hprod h4 h3 h5 h7 h19 hN h16 hmod h31 hsmall h223 h991 h1783 h48 hmass h2card h128 h20 hzS hmin he256 hallowed hc hw).trans (le_max_right _ _)
  · exact (hA n hnPrime hzlo hzhi hn hns S hS hfloor hprod h4 h3 h5 h7 h19 hN h16 hmod h31 hsmall h223 h991 h1783 h48 hmass h2card h128 h20 hzS hmin he256 hallowed (other_residues hzodd hc)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R2
