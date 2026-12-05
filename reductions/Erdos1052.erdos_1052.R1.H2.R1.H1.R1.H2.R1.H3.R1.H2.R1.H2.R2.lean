import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @tctx

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2

-- Bound primes with a 5-smooth shift.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    ∀ p ∈ n.primeFactors, 5 < p → (∀ q, q.Prime → q ∣ p+1 → q ≤ 5) → p ≤ B

-- Bound the remaining primes whose shifts have no large prime cofactor-two or cofactor-four link.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 →
    ∀ p ∈ n.primeFactors, 5 < p → (∃ q, q.Prime ∧ 5 < q ∧ q ∣ p+1) →
      (∀ q, q.Prime → 5 < q → p+1 ≠ 2*q ∧ p+1 ≠ 4*q) → p ≤ B


-- The small-prime sieve forces every noninitial link to double.
theorem seedCoverage {P : Finset ℕ} {B : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (seeds : ∀ p ∈ P, B < p → ∃ q ∈ P, p+1 = 2*q ∨ p+1 = 4*q) :
    ∀ p ∈ P, p ≤ 4^B*B := by
  have witness (p : ℕ) (hp : p ∈ P) : ∃ r ∈ P, ∃ j : ℕ, r ≤ B ∧ j < r-1 ∧
      r ≤ p ∧ p ≤ 4^j*r ∧ (p : ZMod r) = 1-2^j ∧ (p = r ∨ p%3 = 1) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      have pp := pr p hp
      by_cases small : p ≤ B
      · exact ⟨p, hp, 0, small, by omega, le_rfl, by simp, by simp, Or.inl rfl⟩
      obtain ⟨q,hq,edge⟩ := seeds p hp (by omega)
      have qp := pr q hq
      have lt : q < p := by rcases edge with h | h <;> omega
      obtain ⟨r,hr,j,hB,hj,hrq,hsize,hmod,hstate⟩ := ih q lt hq
      have rp := pr r hr
      let : Fact r.Prime := ⟨rp.1⟩
      have nz (t : ℕ) (ht : t ∈ P) : t%3 ≠ 0 := by
        intro h
        have ht' := pr t ht
        have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht'.1).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      have nqp := nz q hq
      have npp := nz p hp
      have res : p%3 = 1 := by rcases edge with h | h <;> omega
      have shifted : (p : ZMod r) + 1 = 2*(q : ZMod r) := by
        rcases edge with eq | eq
        · exact_mod_cast congrArg (fun z : ℕ => (z : ZMod r)) eq
        · rcases hstate with eqr | h
          · subst q
            have casted := congrArg (fun z : ℕ => (z : ZMod r)) eq
            push_cast at casted
            simpa using casted
          · omega
      have hm : (p : ZMod r) = 1-2^(j+1) := by
        rw [hmod] at shifted
        rw [pow_succ]
        linear_combination shifted
      have hj' : j+1 < r-1 := by
        by_contra! h
        have eq : j+1=r-1 := by omega
        have two : (2 : ZMod r) ≠ 0 := by
          intro ht
          have dvd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using ht)
          have := Nat.le_of_dvd (by decide : 0 < 2) dvd
          omega
        rw [eq, ZMod.pow_card_sub_one_eq_one two, sub_self] at hm
        have peq := (Nat.prime_dvd_prime_iff_eq rp.1 pp.1).mp ((ZMod.natCast_eq_zero_iff _ _).mp hm)
        omega
      refine ⟨r,hr,j+1,hB,hj',by omega,?_,hm,Or.inr res⟩
      rw [pow_succ]
      rcases edge with h | h <;> nlinarith
  intro p hp
  obtain ⟨r,hr,j,hB,hj,_,hsize,_,_⟩ := witness p hp
  exact hsize.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hB)


theorem single_five_simple {n p : ℕ} (hn : n ≠ 0)
    (sole : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=5)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h5 : p ≠ 5) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  by_contra h
  exact h5 ((sole p).mp ⟨pp,h2,(pp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)

theorem five_budget {n M : ℕ} (hn : n ≠ 0) (hM : 5 ≤ M)
    (sole : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r=5)
    (bound : ∀ p ∈ n.primeFactors, 5 < p → p ≤ M)
    (balance : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n) :
    padicValNat 2 n ≤ (M+1)^2 := by
  have fbound (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ M := by
    by_cases h : 5 < p
    · exact bound p hp h
    · omega
  have card : n.primeFactors.card ≤ M+1 := by
    have sub : n.primeFactors ⊆ Finset.range (M+1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (fbound p hp))
    simpa using Finset.card_le_card sub
  have val (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1+p^n.factorization p).factorization 2 ≤ M+1 := by
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    by_cases h2 : p = 2
    · subst p
      have dv : 2 ∣ 2^n.factorization 2 := dvd_pow_self _ (by omega)
      rw [Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ 1+2^n.factorization 2 by omega)]
      omega
    by_cases h5 : p = 5
    · subst p
      have mod4 : 5^n.factorization 5 ≡ 1 [MOD 4] := by
        simpa using (show 5 ≡ 1 [MOD 4] by decide).pow (n.factorization 5)
      change 5^n.factorization 5 % 4 = 1 at mod4
      by_contra! bad
      have dv := (Nat.prime_two.pow_dvd_iff_le_factorization
        (by omega : 1+5^n.factorization 5 ≠ 0)).mpr (by omega : 2 ≤ (1+5^n.factorization 5).factorization 2)
      norm_num at dv
      omega
    rw [single_five_simple hn sole hp h2 h5, pow_one]
    have dvd := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p ≠ 0)).mpr
      (le_refl ((1+p).factorization 2))
    have le := Nat.le_of_dvd (by omega : 0 < 1+p) dvd
    have lt := Nat.lt_two_pow_self (n := (1+p).factorization 2)
    have := fbound p hp
    omega
  have vals := congrArg (fun z : ℕ => z.factorization 2) balance
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 2 =
    (2*n).factorization 2 at vals
  rw [Nat.factorization_prod (by intros; omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two] at vals
  have ub := Finset.sum_le_sum val
  simp only [Finset.sum_const, smul_eq_mul] at ub
  have cap := Nat.mul_le_mul_right (M+1) card
  rw [pow_two]
  omega



theorem five_bridge {n A B : ℕ} (hn : n ≠ 0)
    (sole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (bal : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hA : ∀ p ∈ n.primeFactors, 5 < p → (∀ q, q.Prime → q ∣ p+1 → q ≤ 5) → p ≤ A)
    (hB : ∀ p ∈ n.primeFactors, 5 < p → (∃ q, q.Prime ∧ 5 < q ∧ q ∣ p+1) →
      (∀ q, q.Prime → 5 < q → p+1 ≠ 2*q ∧ p+1 ≠ 4*q) → p ≤ B) :
    padicValNat 2 n ≤ (max 5 (4^(max A B)*(max A B))+1)^2 := by
  let K := max A B
  let M := max 5 (4^K*K)
  let P := n.primeFactors.filter (fun p => 5 < p)
  have prime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p := by
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm,by omega⟩
  have descent (p : ℕ) (hp : p ∈ P) (large : K < p) :
      ∃ q ∈ P, p+1=2*q ∨ p+1=4*q := by
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
    have v := single_five_simple hn sole hm (by omega) (by omega)
    have shift : p+1 ∣ 2*n := by
      rw [← bal]
      have h := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) hm
      simpa [v, Nat.add_comm] using h
    by_contra no
    by_cases smooth : ∀ q, q.Prime → q ∣ p+1 → q ≤ 5
    · exact (Nat.not_le_of_gt large) ((hA p hm hl smooth).trans (le_max_left _ _))
    push_neg at smooth
    obtain ⟨r,hr,hd,hbig⟩ := smooth
    apply (Nat.not_le_of_gt large)
    apply le_trans (hB p hm hl ⟨r,hr,hbig,hd⟩ ?_) (le_max_right _ _)
    intro q hq hq5
    have lift (edge : p+1=2*q ∨ p+1=4*q) : False := by
      have dvd : q ∣ p+1 := by rcases edge with h|h <;> rw [h] <;> simp
      have qq := hq.dvd_mul.mp (dvd.trans shift)
      have qn : q ∣ n := qq.resolve_left (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega)
      exact no ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,qn,hn⟩,hq5⟩,edge⟩
    exact ⟨fun h => lift (Or.inl h), fun h => lift (Or.inr h)⟩
  apply five_budget hn (le_max_left _ _) sole _ bal
  intro p hp h5
  exact (seedCoverage prime descent p (Finset.mem_filter.mpr ⟨hp,h5⟩)).trans (le_max_right _ _)


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2  := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨(max 5 (4^(max A B)*(max A B))+1)^2, ?_⟩
  intro n hn sole high even small od h14 bits factors e8 d313 d157 d79 m52
  exact five_bridge hn.2.ne' sole (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    (hA n hn sole high even small od h14 bits factors e8 d313 d157 d79 m52)
    (hB n hn sole high even small od h14 bits factors e8 d313 d157 d79 m52)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2
