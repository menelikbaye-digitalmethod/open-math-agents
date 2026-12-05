import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- 1783 donor-order/collision proof adapted from Pixelstorm44 PR 42807.
-- The new restriction is the source of 1783, not the source of 223.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem donor_order {p e : ℕ} (hd : 1783 ∣ p^e+1) (hsq : ¬ 1783^2 ∣ p^e+1) :
    Odd e ∧ ¬ 1783 ∣ e ∧
    (¬ 1783 ∣ p+1 → (orderOf ((p : ZMod 1783)^2) ∈ ({3,9,11,27,33,81,99,297,891} : Finset ℕ)) ∧
      orderOf ((p : ZMod 1783)^2) ∣ e) := by
  let : Fact (Nat.Prime 1783) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (p : ZMod 1783)^e = -1 := eq_neg_of_add_eq_zero_left hz
  have he : Odd e := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((p : ZMod 1783)^u)^2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have he1783 : ¬ 1783 ∣ e := by
    rintro ⟨u, rfl⟩
    let y := p^u
    have hy : 1783 ∣ y+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [y]
      push_cast
      rw [Nat.mul_comm 1783 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hy0 : ¬ 1783 ∣ y := by omega
    have hp1783 : Odd (1783 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp1783 hy hy0 hp1783
    rw [one_pow, padicValNat.self (by decide : 1 < 1783)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 1783) (Nat.succ_ne_zero y)).mp hy
    have ht2 : 2 ≤ padicValNat 1783 (y^1783+1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 1783^2 ∣ y^1783+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [y, ← pow_mul, Nat.mul_comm u 1783] using hpow
  refine ⟨he,he1783,?_⟩
  intro hlin
  have hp0 : (p : ZMod 1783) ≠ 0 := by
    intro h
    rw [h, zero_pow he.pos.ne'] at hn
    norm_num at hn
  have pe : ((p : ZMod 1783)^2)^e = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 e, pow_mul, hn]; norm_num
  have pf : ((p : ZMod 1783)^2)^891 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hp0
  have dl := orderOf_dvd_of_pow_eq_one pf
  have dm := Nat.mem_divisors.mpr ⟨dl, by decide⟩
  rw [show (891 : ℕ).divisors = {1,3,9,11,27,33,81,99,297,891} by decide] at dm
  refine ⟨?_,orderOf_dvd_of_pow_eq_one pe⟩
  rcases Finset.mem_insert.mp dm with h | h
  · have hsq' := orderOf_eq_one_iff.mp h
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 1783) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  · exact h

set_option maxHeartbeats 2000000 in
private theorem linear_min {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 1)
    (hd : 1783 ∣ p+1) : 131941 ≤ p := by
  by_contra! h
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have htwo : 2 ∣ p+1 := by clear * - ho; omega
  have hdiv : 3566 ∣ p+1 := (show Nat.Coprime 2 1783 by decide).mul_dvd_of_dvd_of_dvd htwo hd
  obtain ⟨k,hk⟩ := hdiv
  clear hd ho htwo
  have hk1 : 1 ≤ k := by clear * - hk; omega
  have hk2 : k ≤ 36 := by clear * - hk h; omega
  have hkm : k % 3 = 1 := by
    have he : (p+1)%3 = 2 := by clear * - h3; omega
    rw [hk, Nat.mul_mod] at he
    norm_num at he
    clear * - he
    omega
  have hpform : p = 3566*k-1 := by clear * - hk; omega
  have ht : k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 10 ∨ k = 13 ∨ k = 16 ∨ k = 19 ∨
      k = 22 ∨ k = 25 ∨ k = 28 ∨ k = 31 ∨ k = 34 := by clear * - hk1 hk2 hkm; omega
  have notprime : ∀ k ∈ ([1,4,7,10,13,16,19,22,25,28,31,34] : List ℕ), ¬ (3566*k-1).Prime := by
    intro j hj hP
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by decide : 5 ≠ 3566*1-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 5)).mp (by decide : 5 ∣ 3566*1-1))
    · exact (by decide : 17 ≠ 3566*4-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 17)).mp (by decide : 17 ∣ 3566*4-1))
    · exact (by decide : 109 ≠ 3566*7-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 109)).mp (by decide : 109 ∣ 3566*7-1))
    · exact (by decide : 13 ≠ 3566*10-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 13)).mp (by decide : 13 ∣ 3566*10-1))
    · exact (by decide : 151 ≠ 3566*13-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 151)).mp (by decide : 151 ∣ 3566*13-1))
    · exact (by decide : 5 ≠ 3566*16-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 5)).mp (by decide : 5 ∣ 3566*16-1))
    · exact (by decide : 7 ≠ 3566*19-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 7)).mp (by decide : 7 ∣ 3566*19-1))
    · exact (by decide : 19 ≠ 3566*22-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 19)).mp (by decide : 19 ∣ 3566*22-1))
    · exact (by decide : 59 ≠ 3566*25-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 59)).mp (by decide : 59 ∣ 3566*25-1))
    · exact (by decide : 11 ≠ 3566*28-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 11)).mp (by decide : 11 ∣ 3566*28-1))
    · exact (by decide : 5 ≠ 3566*31-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 5)).mp (by decide : 5 ∣ 3566*31-1))
    · exact (by decide : 263 ≠ 3566*34-1) ((Nat.dvd_prime_two_le hP (by decide : 2 ≤ 263)).mp (by decide : 263 ∣ 3566*34-1))
  rw [hpform] at hp
  exact notprime k (by simpa using ht) hp

private theorem donor_class {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n)
    (h4 : 4 ∣ padicValNat 2 n) (h5 : 5 ∣ n) (h1783 : 1783 ∈ n.primeFactors) :
    (∃ p ∈ n.primeFactors, 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ 1783 ∣ p+1 ∧ 131941 ≤ p) ∨
    (∃ p ∈ S, 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ ¬ 1783 ∣ p+1 ∧
      orderOf ((p : ZMod 1783)^2) ∈ ({3,9,11,27,33,81,99,297,891} : Finset ℕ) ∧
      orderOf ((p : ZMod 1783)^2) ∣ n.factorization p) := by
  have nz := hn.2.ne'
  have one {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q qp q2 ql
    rw [qp.pow_dvd_iff_le_factorization nz] at hs
    have hp := qp.factorization_pos_of_dvd nz qd
    omega
  have hprod : 1783 ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors h1783).mul_left _
  obtain ⟨p,pm,hd⟩ := (Nat.Prime.prime (show Nat.Prime 1783 by norm_num)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have pp := Nat.prime_of_mem_primeFactors pm
  have pn := Nat.dvd_of_mem_primeFactors pm
  have component : p^n.factorization p+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (p^n.factorization p) 1]
    exact Finset.dvd_prod_of_mem _ pm
  have hsq : ¬ 1783^2 ∣ p^n.factorization p+1 := fun h =>
    simple 1783 (by norm_num) (by decide) (by decide)
      ((show (1783^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  obtain ⟨odd,ne1783,nonlin⟩ := donor_order hd hsq
  have p2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at odd
    obtain ⟨u,hu⟩ := odd
    omega
  have p5 : p ≠ 5 := by
    rintro rfl
    rw [one (by decide : Nat.Prime 5) (by decide) (by decide) h5, pow_one] at hd
    norm_num at hd
  have suc : p+1 ∣ p^n.factorization p+1 := by simpa using odd.nat_add_dvd_pow_add_pow p 1
  have h3n : ¬ 3 ∣ p+1 := fun h =>
    collision hn pm (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,nz⟩) p5
      (one (by decide) (by decide) (by decide) h5) (by decide : Nat.Prime 3)
      (by decide) (simple 3 (by decide) (by decide) (by decide)) (by decide)
      (h.trans suc)
  have p3 : p ≠ 3 := by
    rintro rfl
    rw [one (by decide : Nat.Prime 3) (by decide) (by decide) pn,pow_one] at hd
    norm_num at hd
  have hpn3 : ¬ 3 ∣ p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp h).symm
  have hmod3 : p % 3 = 1 := by omega
  by_cases hlin : 1783 ∣ p+1
  · exact Or.inl ⟨p,pm,hd,odd,ne1783,hmod3,hlin,linear_min pp p2 hmod3 hlin⟩
  · have he : 2 ≤ n.factorization p := by
      have pos := pp.factorization_pos_of_dvd nz pn
      by_contra! h
      have he1 : n.factorization p = 1 := by omega
      exact hlin (by simpa [he1] using hd)
    exact Or.inr ⟨p,(hS p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr he⟩,
      hd,odd,ne1783,hmod3,hlin,(nonlin hlin).1,(nonlin hlin).2⟩

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ 1783 ∣ p+1 ∧ 131941 ≤ p) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ S, 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ ¬ 1783 ∣ p+1 ∧
      orderOf ((p : ZMod 1783)^2) ∈ ({3,9,11,27,33,81,99,297,891} : Finset ℕ) ∧
      orderOf ((p : ZMod 1783)^2) ∣ n.factorization p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,ha z hz⟩) hb
  have sim : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp,q2,qs⟩))
  rcases donor_class hn hS sim h4 h5 h1783.1 with h|h
  · exact (hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 h).trans (le_max_left _ _)
  · exact (hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 h).trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
