import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1
-- Credit: @survexman
-- Orthogonal to R1 (donor of 1783, @jaredwilder): here we classify the donor of the simple prime 31.
-- Collision / donor-order technique adapted from @jaredwilder (R1) and @Pixelstorm44 (PR 42807).
-- 31 || n, so exactly one component p^e+1 is divisible by 31; e is odd (-1 is a non-residue mod 31),
-- p = 1 mod 3.  Linear case 31 | p+1: p = 62k-1 and the primes 5, 7, 23, 37 cannot divide p+1,
-- so p = 991 (then 991 || n) or p >= 3967.  Otherwise p is a repeated prime and
-- ord_31(p^2) in {3,5,15} divides e.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2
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



private theorem donor_order {p e : ℕ} (hd : 31 ∣ p^e+1) (hsq : ¬ 31^2 ∣ p^e+1) :
    Odd e ∧ ¬ 31 ∣ e ∧
    (¬ 31 ∣ p+1 → (orderOf ((p : ZMod 31)^2) ∈ ({3,5,15} : Finset ℕ)) ∧
      orderOf ((p : ZMod 31)^2) ∣ e) := by
  let : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (p : ZMod 31)^e = -1 := eq_neg_of_add_eq_zero_left hz
  have he : Odd e := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((p : ZMod 31)^u)^2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have he31 : ¬ 31 ∣ e := by
    rintro ⟨u, rfl⟩
    let y := p^u
    have hy : 31 ∣ y+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [y]
      push_cast
      rw [Nat.mul_comm 31 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hy0 : ¬ 31 ∣ y := by omega
    have hp31 : Odd (31 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp31 hy hy0 hp31
    rw [one_pow, padicValNat.self (by decide : 1 < 31)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 31) (Nat.succ_ne_zero y)).mp hy
    have ht2 : 2 ≤ padicValNat 31 (y^31+1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 31^2 ∣ y^31+1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [y, ← pow_mul, Nat.mul_comm u 31] using hpow
  refine ⟨he,he31,?_⟩
  intro hlin
  have hp0 : (p : ZMod 31) ≠ 0 := by
    intro h
    rw [h, zero_pow he.pos.ne'] at hn
    norm_num at hn
  have pe : ((p : ZMod 31)^2)^e = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 e, pow_mul, hn]; norm_num
  have pf : ((p : ZMod 31)^2)^15 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hp0
  have dl := orderOf_dvd_of_pow_eq_one pf
  have dm := Nat.mem_divisors.mpr ⟨dl, by decide⟩
  rw [show (15 : ℕ).divisors = {1,3,5,15} by decide] at dm
  refine ⟨?_,orderOf_dvd_of_pow_eq_one pe⟩
  rcases Finset.mem_insert.mp dm with h | h
  · have hsq' := orderOf_eq_one_iff.mp h
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 31) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  · exact h

private theorem linear_min {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 1)
    (hd : 31 ∣ p+1) (h61 : p ≠ 61) (n5 : ¬ 5 ∣ p+1) (n7 : ¬ 7 ∣ p+1) (n23 : ¬ 23 ∣ p+1)
    (n37 : ¬ 37 ∣ p+1) : p = 991 ∨ 3967 ≤ p := by
  by_contra! h
  obtain ⟨h991, hlt⟩ := h
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  obtain ⟨k,hk⟩ := hd
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 127 := by omega
  have hpform : p = 31*k-1 := by omega
  subst hpform
  clear hk
  interval_cases k <;> first | omega | (exact absurd hp (by norm_num))

private theorem donor_class {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n)
    (h4 : 4 ∣ padicValNat 2 n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n)
    (hlo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) :
    (991 ∈ n.primeFactors ∧ n.factorization 991 = 1) ∨
    (∃ p ∈ n.primeFactors, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p+1 ∧ 3967 ≤ p) ∨
    (∃ p ∈ S, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ ¬ 31 ∣ p+1 ∧
      orderOf ((p : ZMod 31)^2) ∈ ({3,5,15} : Finset ℕ) ∧
      orderOf ((p : ZMod 31)^2) ∣ n.factorization p) := by
  have nz := hn.2.ne'
  have one {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q qp q2 ql
    rw [qp.pow_dvd_iff_le_factorization nz] at hs
    have hp := qp.factorization_pos_of_dvd nz qd
    omega
  have hprod : 31 ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact h31.mul_left _
  obtain ⟨p,pm,hd⟩ := (Nat.Prime.prime (show Nat.Prime 31 by norm_num)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have pp := Nat.prime_of_mem_primeFactors pm
  have pn := Nat.dvd_of_mem_primeFactors pm
  have component : p^n.factorization p+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (p^n.factorization p) 1]
    exact Finset.dvd_prod_of_mem _ pm
  have hsq : ¬ 31^2 ∣ p^n.factorization p+1 := fun h =>
    simple 31 (by norm_num) (by decide) (by decide)
      ((show (31^2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  obtain ⟨odd,ne31,nonlin⟩ := donor_order hd hsq
  have p2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at odd
    obtain ⟨u,hu⟩ := odd
    clear * - h4 hu
    omega
  have p5 : p ≠ 5 := by
    rintro rfl
    rw [one (by decide : Nat.Prime 5) (by decide) (by decide) h5, pow_one] at hd
    norm_num at hd
  have p19 : p ≠ 19 := by
    rintro rfl
    rw [one (by decide : Nat.Prime 19) (by decide) (by decide) h19, pow_one] at hd
    norm_num at hd
  have p223 : p ≠ 223 := by
    rintro rfl
    rw [one (by norm_num : Nat.Prime 223) (by decide) (by decide) h223, pow_one] at hd
    norm_num at hd
  have suc : p+1 ∣ p^n.factorization p+1 := by simpa using odd.nat_add_dvd_pow_add_pow p 1
  have h3n : ¬ 3 ∣ p+1 := fun h =>
    collision hn pm (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,nz⟩) p5
      (one (by decide) (by decide) (by decide) h5) (by decide : Nat.Prime 3)
      (by decide) (simple 3 (by decide) (by decide) (by decide)) (by decide)
      (h.trans suc)
  have h5n : ¬ 5 ∣ p+1 := fun h =>
    collision hn pm (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,nz⟩) p19
      (one (by decide) (by decide) (by decide) h19) (by decide : Nat.Prime 5)
      (by decide) (simple 5 (by decide) (by decide) (by decide)) (by decide)
      (h.trans suc)
  have h7n : ¬ 7 ∣ p+1 := fun h =>
    collision hn pm (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 223),h223,nz⟩) p223
      (one (by norm_num) (by decide) (by decide) h223) (by decide : Nat.Prime 7)
      (by decide) (simple 7 (by decide) (by decide) (by decide)) (by decide)
      (h.trans suc)
  have small : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 152 → q ∣ p+1 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q qp q2 ql qd
    have hq2n : q ∣ 2*n := (qd.trans suc).trans component
    have hcop : q.Coprime 2 := (Nat.coprime_primes qp Nat.prime_two).mpr q2
    exact hlo q qp (hcop.dvd_of_dvd_mul_left hq2n) ql
  have h23n : ¬ 23 ∣ p+1 := fun h => by
    have := small 23 (by norm_num) (by decide) (by decide) h
    clear * - this
    omega
  have h37n : ¬ 37 ∣ p+1 := fun h => by
    have := small 37 (by norm_num) (by decide) (by decide) h
    clear * - this
    omega
  have p61 : p ≠ 61 := by
    rintro rfl
    have := hlo 61 pp pn (by decide)
    clear * - this
    omega
  have p3 : p ≠ 3 := by
    rintro rfl
    rw [one (by decide : Nat.Prime 3) (by decide) (by decide) pn,pow_one] at hd
    norm_num at hd
  have hpn3 : ¬ 3 ∣ p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp h).symm
  have hmod3 : p % 3 = 1 := by clear * - hpn3 h3n; omega
  by_cases hlin : 31 ∣ p+1
  · rcases linear_min pp p2 hmod3 hlin p61 h5n h7n h23n h37n with rfl | hbig
    · exact Or.inl ⟨pm, one pp (by decide) (by decide) pn⟩
    · exact Or.inr (Or.inl ⟨p,pm,hd,odd,ne31,hmod3,hlin,hbig⟩)
  · have he : 2 ≤ n.factorization p := by
      have pos := pp.factorization_pos_of_dvd nz pn
      by_contra! h
      have he1 : n.factorization p = 1 := by clear * - pos h; omega
      exact hlin (by simpa [he1] using hd)
    exact Or.inr (Or.inr ⟨p,(hS p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr he⟩,
      hd,odd,ne31,hmod3,hlin,(nonlin hlin).1,(nonlin hlin).2⟩)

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
    (991 ∈ n.primeFactors ∧ n.factorization 991 = 1) → padicValNat 2 n ≤ A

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
    (∃ p ∈ n.primeFactors, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p+1 ∧ 3967 ≤ p) → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∃ p ∈ S, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ ¬ 31 ∣ p+1 ∧
      orderOf ((p : ZMod 31)^2) ∈ ({3,5,15} : Finset ℕ) ∧
      orderOf ((p : ZMod 31)^2) ∣ n.factorization p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,ha z hz⟩) hb
  have sim : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2100 → ¬ q^2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hS q).mpr ⟨qp,q2,qs⟩))
  rcases donor_class hn hS sim h4 h5 h19 h31 h223 hlo with h|h|h
  · exact (hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 h).trans (le_max_left _ _)
  · exact (hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 h).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 h1783 h).trans
      ((le_max_right _ _).trans (le_max_right _ _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2
