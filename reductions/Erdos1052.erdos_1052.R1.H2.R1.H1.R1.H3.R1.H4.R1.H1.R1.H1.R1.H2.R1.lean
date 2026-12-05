import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-! A parity balance at 9161 and the forced prime divisors for the known suppliers. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem component {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (hr : r.Coprime 2) (hd : r ∣ 1+q^n.factorization q) :
    r ∣ n := dvd_of_dvd_two_mul hr (dvd_two_mul_of_src hn qm hd)

private theorem member {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (par : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (rp : r.Prime) (rd : r ∣ n) (r2 : r≠2) (r3 : r%3=2) : r ∈ S := by
  have rm := Nat.mem_primeFactors.mpr ⟨rp,rd,hn.2.ne'⟩
  have ep := fact_pos rm
  have he := par r rm r3
  exact (hS _).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private theorem mem_of_seed {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (rm : r ∈ S) :
    r ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨((hS r).mp rm).1,
    (dvd_pow_self _ (by decide : 2≠0)).trans ((hS r).mp rm).2.2,hn.2.ne'⟩

-- Remove the 5-component from the unitary divisor sum and use evenness at 9161.
private theorem other_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : 5 ∈ n.primeFactors) (ev : n.factorization 9161 % 2 = 0)
    (e10 : n.factorization 5 % 20 = 10) (low : ¬9161 ∣ n.factorization 5) :
    ∃ q ∈ n.primeFactors, q ≠ 5 ∧ q ≠ 9161 ∧
      Odd ((1+q^n.factorization q).factorization 9161) ∧ 9161 ∣ 1+q^n.factorization q := by
  have rp : Nat.Prime 9161 := by norm_num
  letI : Fact (Nat.Prime 9161) := ⟨rp⟩
  let m := n.factorization 5 / 10
  have em : n.factorization 5 = 10*m := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have ml : ¬9161 ∣ m := fun h => low (em ▸ dvd_mul_of_dvd_right h 10)
  have vb : padicValNat 9161 (5^10+1) = 1 := by
    have nz : (5:ℕ)^10+1 ≠ 0 := by decide
    have lo := (padicValNat_dvd_iff_le nz).mp (by decide : 9161^1 ∣ (5:ℕ)^10+1)
    have hi := mt (padicValNat_dvd_iff_le (n:=2) nz).mpr (by decide : ¬9161^2 ∣ (5:ℕ)^10+1)
    omega
  have lte := padicValNat.pow_add_pow (p:=9161) (x:=5^10) (y:=1) (by decide)
    (by decide) (by decide) mo
  rw [one_pow,vb,padicValNat.eq_zero_of_not_dvd ml,add_zero] at lte
  let f := fun q => (1+q^n.factorization q).factorization 9161
  have five : f 5 = 1 := by
    change (1+5^n.factorization 5).factorization 9161 = 1
    rw [Nat.factorization_def _ rp,em,pow_mul,add_comm]; exact lte
  have bal : n.factorization 9161 = 1 + ∑ q ∈ n.primeFactors.erase 5, f q := by
    have eqn : n.factorization 9161 = (2*n).factorization 9161 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.coe_add,Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(9161:ℕ) ∣ 2),zero_add]
    rw [eqn,← prod_eq_two_mul hn,Nat.factorization_prod (g:=fun q => 1+q^n.factorization q)
      (S:=n.primeFactors) (fun q _ => Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)),Finsupp.finsetSum_apply]
    change ∑ q ∈ n.primeFactors, f q = _
    rw [← Finset.add_sum_erase _ _ hm,five]
  have odd : Odd (∑ q ∈ n.primeFactors.erase 5, f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨hmem,ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨q5,qm⟩ := Finset.mem_erase.mp hmem
  have hd : 9161 ∣ 1+q^n.factorization q := by
    by_contra h; exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  refine ⟨q,qm,q5,?_,ho,hd⟩
  rintro rfl
  have ep := fact_pos qm
  exact rp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ (show n.factorization 9161 ≠ 0 by omega))).mpr hd)

private theorem exact_period {q e : ℕ} (hq : q=2 ∨ q=13 ∨ q=41)
    (hd : 9161 ∣ 1+q^e) : e%4580 = 2290 := by
  letI : Fact (Nat.Prime 9161) := ⟨by norm_num⟩
  have half : (q : ZMod 9161)^2290 = -1 := by
    rcases hq with rfl|rfl|rfl <;> push_cast <;> reduce_mod_char
  have ord : orderOf (q : ZMod 9161) = 4580 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show 4580=2290*2 by decide,pow_mul,half]; norm_num
    · intro p pp pd
      have fac : p ∈ ([2,2,5,229] : List ℕ) := by
        have d : p ∣ ([2,2,5,229] : List ℕ).prod := pd
        obtain ⟨r,rm,rd⟩ := (Prime.dvd_prod_iff pp.prime).mp d
        have rp : r.Prime := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at rm
          rcases rm with rfl|rfl|rfl|rfl <;> norm_num
        exact ((Nat.prime_dvd_prime_iff_eq pp rp).mp rd).symm ▸ rm
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at fac
      rcases fac with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> decide +kernel
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have both : (q : ZMod 9161)^(2*e) = 1 := by
    rw [mul_comm,pow_mul,show (q : ZMod 9161)^e = -1 by linear_combination he]; norm_num
  have d := orderOf_dvd_of_pow_eq_one both
  rw [ord] at d
  have nd : ¬4580 ∣ e := by
    intro h
    rw [← ord,orderOf_dvd_iff_pow_eq_one] at h
    rw [h] at he
    exact (by decide : (1:ZMod 9161)+1≠0) he
  omega

/-- A multiple of 9161 in the exponent of 5 forces two further divisors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    9161 ∣ v 5 → 1942133 ∈ S → 1906220881 ∣ n →
    a ≤ A

/-- The binary component supplies 9161 and forces a repeated prime among 11 and 2749. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a%4580=2290 → 2749 ∣ n → 5523481 ∣ n → (2749 ∈ S ∨ 11 ∈ S) →
    a ≤ A

/-- A supplier at 13 or 41 forces additional repeated primes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 →
    ((v 13 % 4580 = 2290 ∧ 17 ∈ S ∧ 641 ∈ S ∧ 421 ∣ n ∧ 601 ∣ n) ∨
      (v 41 % 4580 = 2290 ∧ 29 ∈ S ∧ 101 ∈ S ∧ 761 ∈ S ∧ 1056149 ∈ S)) →
    a ≤ A

/-- A supplier outside the known components contributes an odd valuation. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 →
    ∀ q ∈ n.primeFactors, q≠2 → q≠5 → q≠13 → q≠41 → q≠9161 →
    Odd ((1+q^v q).factorization 9161) → 9161 ∣ 1+q^v q →
    ((v q = 1 ∧ q%54966=36643) ∨ (q ∈ S ∧ 2 ≤ v q)) →
    a ≤ A

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max A (max B (max C D)),?_⟩
  intro n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161
  have m5 := mem_of_seed hn hS h5
  have mr := mem_of_seed hn hS h9161
  by_cases high : 9161 ∣ n.factorization 5
  · have idx : n.factorization 5 % (2*18322) = 18322 := by omega
    have block := one_add_pow_dvd_of_odd_mul (z:=5) idx
    have d1 := component hn m5 (by decide : Nat.Coprime 1942133 2)
      ((by decide +kernel : 1942133 ∣ 1+5^18322).trans block)
    have d2 := component hn m5 (by decide : Nat.Coprime 1906220881 2)
      ((by decide +kernel : 1906220881 ∣ 1+5^18322).trans block)
    exact (hA n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 high
      (member hn hS par (by norm_num) d1 (by decide) (by decide)) d2).trans (le_max_left _ _)
  obtain ⟨q,qm,q5,qr,ho,hd⟩ := other_source hn m5 (par 9161 mr (by decide)) e10 high
  have pull (r : ℕ) (g : r.Coprime 2) (idx : n.factorization q % 4580 = 2290)
      (d : r ∣ 1+q^2290) : r ∣ n :=
    component hn qm g (d.trans (one_add_pow_dvd_of_odd_mul (e0:=2290) idx))
  by_cases q2 : q=2
  · subst q
    have eqe := exact_period (Or.inl rfl) hd
    have d1 := pull 2749 (by decide) eqe (by decide +kernel)
    have d2 := pull 5523481 (by decide) eqe (by decide +kernel)
    have p : Nat.Prime 2749 := by norm_num
    have m := Nat.mem_primeFactors.mpr ⟨p,d1,hn.2.ne'⟩
    have alt : 2749 ∈ S ∨ 11 ∈ S := by
      by_cases e : n.factorization 2749 = 1
      · have dv : 11 ∣ 1+2749^n.factorization 2749 := by rw [e]; decide
        exact Or.inr (member hn hS par (by decide) (component hn m (by decide) dv) (by decide) (by decide))
      · have pos := fact_pos m
        exact Or.inl ((hS _).mpr ⟨p,by decide,(p.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
    rw [fact2_eq] at eqe
    exact (hB n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 high eqe d1 d2 alt).trans ((le_max_left _ _).trans (le_max_right _ _))
  have upperC := (le_max_left C D).trans ((le_max_right B _).trans (le_max_right A _))
  by_cases q13 : q=13
  · subst q
    have eqe := exact_period (Or.inr (Or.inl rfl)) hd
    exact (hC n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 high (Or.inl ⟨eqe,
      member hn hS par (by norm_num) (pull 17 (by decide) eqe (by decide +kernel)) (by decide) (by decide),
      member hn hS par (by norm_num) (pull 641 (by decide) eqe (by decide +kernel)) (by decide) (by decide),
      pull 421 (by decide) eqe (by decide +kernel), pull 601 (by decide) eqe (by decide +kernel)⟩)).trans upperC
  by_cases q41 : q=41
  · subst q
    have eqe := exact_period (Or.inr (Or.inr rfl)) hd
    exact (hC n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 high (Or.inr ⟨eqe,
      member hn hS par (by norm_num) (pull 29 (by decide) eqe (by decide +kernel)) (by decide) (by decide),
      member hn hS par (by norm_num) (pull 101 (by decide) eqe (by decide +kernel)) (by decide) (by decide),
      member hn hS par (by norm_num) (pull 761 (by decide) eqe (by decide +kernel)) (by decide) (by decide),
      member hn hS par (by norm_num) (pull 1056149 (by decide) eqe (by decide +kernel)) (by decide) (by decide)⟩)).trans upperC
  have qp := Nat.prime_of_mem_primeFactors qm
  have alt : (n.factorization q = 1 ∧ q%54966=36643) ∨ (q ∈ S ∧ 2 ≤ n.factorization q) := by
    by_cases e : n.factorization q = 1
    · have qmod := hs q qm q2 e
      have odd := qp.eq_two_or_odd.resolve_left q2
      rw [e,pow_one] at hd
      obtain ⟨k,hk⟩ := hd
      have k3 : k%3=1 := by omega
      have k2 : k%2=0 := by omega
      have k6 : k%6=4 := by omega
      exact Or.inl ⟨e,by omega⟩
    · have pos := fact_pos qm
      have two : 2 ≤ n.factorization q := by omega
      exact Or.inr ⟨(hS _).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr two⟩,two⟩
  exact (hD n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 high q qm q2 q5 q13 q41 qr ho hd alt).trans
    ((le_max_right C D).trans ((le_max_right B _).trans (le_max_right A _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
