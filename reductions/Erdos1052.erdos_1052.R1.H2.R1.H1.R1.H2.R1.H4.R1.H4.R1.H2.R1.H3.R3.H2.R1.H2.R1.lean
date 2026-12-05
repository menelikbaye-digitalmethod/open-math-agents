import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1
import Mathlib.Tactic

-- Credit: @tctx
-- The repeated component in desk note 261736 motivates H1. The product
-- elimination argument is from our public Lean proof in desk note 267777.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1
open Finset

/-- A bounded abundancy denominator for some odd unitary divisor containing the
full repeated prime power. A and D need not be relatively prime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    ∃ (Q : Finset ℕ) (A D : ℕ), 257^(n.factorization 257) ∈ Q ∧
      (∀ q ∈ Q, 3 ≤ q ∧ Odd q ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ q = p^(n.factorization p)) ∧
      0 < A ∧ 0 < D ∧ D ≤ K ∧
      D * (∏ q ∈ Q, (q+1)) = A * (∏ q ∈ Q, q)

/-- The binary exponent is bounded on each fixed repeat-exponent slice. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e → padicValNat 2 n ≤ A

section


private theorem chord (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) (k : ℕ) :
    (1+x)^k ≤ 1+((2:ℚ)^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have powpos : 1 ≤ (2:ℚ)^k := one_le_pow₀ (by norm_num)
    have extra := mul_nonneg (sub_nonneg.mpr powpos) (mul_nonneg lo (sub_nonneg.mpr hi))
    rw [pow_succ,pow_succ]
    have step := mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+x)
    nlinarith



private theorem smallest {P : Finset ℕ} (hne : P.Nonempty)
    (pos : ∀ q∈P, 0<q) {A B : ℕ} (bpos : 0<B)
    (eq : (B:ℚ)*(∏ q ∈ P, (1+1/(q:ℚ)))=A) : P.min' hne ≤ B*2^P.card := by
  let p := P.min' hne
  have hp := P.min'_mem hne
  have ppos : 0<(p:ℚ) := by exact_mod_cast pos p hp
  have pone : 1≤(p:ℚ) := by exact_mod_cast pos p hp
  have gt : 1 < (∏ q ∈ P, (1+1/(q:ℚ))) := by
    have sub : ({p}:Finset ℕ) ⊆ P := singleton_subset_iff.mpr hp
    have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=fun r : ℕ => 1+1/(r:ℚ)) sub
      (fun _ _ => by positivity) (fun r _ _ => le_add_of_nonneg_right (by positivity))
    simp only [Finset.prod_singleton] at cmp
    exact lt_of_lt_of_le (by have := one_div_pos.mpr ppos; linarith) cmp
  have ab : B<A := by
    have : (B:ℚ)<A := by nlinarith [show (0:ℚ)<B by exact_mod_cast bpos]
    exact_mod_cast this
  have abQ : (B:ℚ)+1 ≤ A := by exact_mod_cast (show B+1≤A by omega)
  have bound : (∏ q ∈ P, (1+1/(q:ℚ))) ≤ (1+1/(p:ℚ))^P.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq
      positivity
    · intro q hq
      have le : (p:ℚ) ≤ q := by exact_mod_cast P.min'_le q hq
      linarith [one_div_le_one_div_of_le ppos le]
  have hi : 1/(p:ℚ)≤1 := (div_le_iff₀ ppos).mpr (by linarith)
  have bd := bound.trans (chord _ (by positivity) hi _)
  have pb := mul_le_mul_of_nonneg_left bd (show (0:ℚ)≤B by positivity)
  rw [eq] at pb
  have gap := abQ.trans pb
  field_simp at gap
  change p ≤ _
  exact_mod_cast (show (p:ℚ)≤B*(2:ℚ)^P.card by nlinarith)


private theorem bounded (k D : ℕ) : ∃ C : ℕ, ∀ {A B : ℕ} {P : Finset ℕ},
    P.card ≤ k → (∀ q ∈ P, 0 < q) → 0 < B → B ≤ D →
    (B:ℚ)*(∏ q∈P,(1+1/(q:ℚ)))=A → ∀ q∈P, q≤C := by
  induction k generalizing D with
  | zero =>
    refine ⟨0, ?_⟩
    intro A B P sz pos hb hd eq
    have empty : P=∅ := Finset.card_eq_zero.mp (by omega)
    simp [empty]
  | succ k ih =>
    let m := D*2^(k+1)
    obtain ⟨C, ihC⟩ := ih (D*(m+1))
    refine ⟨max m C, ?_⟩
    intro A B P sz pos hb hd eq
    intro q hq
    let non : P.Nonempty := ⟨q,hq⟩
    let p := P.min' non
    have hp : p∈P := P.min'_mem non
    have pm : p ≤ m := (smallest non pos hb eq).trans
      (Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide) sz))
    by_cases same : q=p
    · exact same ▸ (pm.trans (le_max_left ..))
    have erase : P=insert p (P.erase p) := (insert_erase hp).symm
    have eq' := eq
    conv at eq' => lhs; arg 2; rw [erase,prod_insert (notMem_erase _ _)]
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    have reduced : ((B*(p+1):ℕ):ℚ)*(∏ r∈P.erase p,(1+1/(r:ℚ)))=(A*p:ℕ) := by
      push_cast
      field_simp [pp] at eq'
      linear_combination eq'
    have s' : (P.erase p).card≤k := by rw [card_erase_of_mem hp]; omega
    have below := ihC s' (fun r hr => pos r (mem_erase.mp hr).2)
      (Nat.mul_pos hb (by omega)) (Nat.mul_le_mul hd (by omega : p + 1 ≤ m + 1)) reduced
      q (mem_erase.mpr ⟨same,hq⟩)
    exact below.trans (le_max_right ..)

private theorem rational_balance {P : Finset ℕ} {A D : ℕ}
    (pos : ∀ q∈P, 0<q)
    (eq : D * (∏ q ∈ P, (q+1)) = A * (∏ q ∈ P, q)) :
    (D:ℚ)*(∏ q∈P,(1+1/(q:ℚ)))=A := by
  have ident (q : ℕ) (hq : q ∈ P) : 1+1/(q:ℚ) = ((q:ℚ)+1)/q := by
    have nz : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
    field_simp
  have nz : (∏ q∈P,(q:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => by exact_mod_cast (pos q hq).ne')
  simp_rw [Finset.prod_congr rfl ident, Finset.prod_div_distrib]
  rw [mul_div_assoc', div_eq_iff nz]
  rw [← Nat.cast_prod (R:=ℚ) (fun q : ℕ => q) P]
  exact_mod_cast eq

namespace OddProductCard
open Finset

/-- Each odd factor contributes a separate 2 on the shifted side of the
balance. The odd unshifted product cannot absorb any of these powers. -/
theorem pow_dvd {P : Finset ℕ} {A D : ℕ}
    (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : 2^P.card∣A := by
  have shifted : 2^P.card∣∏q∈P,(q+1) := by
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s:=P) (fun _ : ℕ => 2) (fun q => q+1)
        (fun q hq => (odd q hq).add_one.two_dvd))
  have allodd : Odd (∏q∈P,q) :=
    Finset.prod_induction (fun q : ℕ => q) Odd (fun _ _ ha hb => ha.mul hb) odd_one odd
  have both := dvd_mul_of_dvd_right shifted D
  rw [bal] at both
  exact ((Nat.coprime_two_left.mpr allodd).pow_left P.card).dvd_of_dvd_mul_right both

theorem card_le {P : Finset ℕ} {A D : ℕ} (apos : 0<A)
    (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : P.card≤A :=
  (Nat.lt_pow_self (by decide : 1<2)).le.trans
    (Nat.le_of_dvd apos (pow_dvd odd bal))


/-- Natural-number form of Bernoulli's inequality for (3/2)^k. -/
private theorem linear_power (k : ℕ) : 2^k*(k+2)≤2*3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = 2^k*(2*(k+1+2)) := by ring
      _ ≤ 2^k*(3*(k+2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*(2^k*(k+2)) := by ring
      _ ≤ 3*(2*3^k) := Nat.mul_le_mul_left 3 ih
      _ = _ := by ring

/-- The denominators q are odd and at least three. Even when A varies,
the rational abundancy denominator D alone bounds how many factors occur. -/
theorem card_add_two_le {P : Finset ℕ} {A D : ℕ} (apos : 0<A)
    (large : ∀ q∈P, 3≤q) (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : P.card+2≤2*D := by
  let k := P.card
  have pos : 0<∏q∈P,q := Finset.prod_pos fun q hq => by have := large q hq; omega
  have facts : 3^k*(∏q∈P,(q+1))≤4^k*(∏q∈P,q) := by
    have point (q) (hq : q∈P) : 3*(q+1)≤4*q := by have := large q hq; omega
    calc
      _ = ∏ q∈P, 3*(q+1) := by
        rw [Finset.prod_mul_distrib (f := fun _ : ℕ => (3:ℕ)) (g := fun q : ℕ => q+1), Finset.prod_const]
      _ ≤ ∏ q∈P, 4*q := Finset.prod_le_prod (fun q _ => Nat.zero_le (3*(q+1))) point
      _ = _ := by
        rw [Finset.prod_mul_distrib (f := fun _ : ℕ => (4:ℕ)) (g := fun q : ℕ => q), Finset.prod_const]
  have cross : 3^k*A≤4^k*D := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      (3^k*A)*(∏q∈P,q) = 3^k*(D*(∏q∈P,(q+1))) := by rw [mul_assoc,←bal]
      _ = D*(3^k*(∏q∈P,(q+1))) := by ring
      _ ≤ D*(4^k*(∏q∈P,q)) := Nat.mul_le_mul_left D facts
      _ = _ := by ring
  have count : 2^k≤A := Nat.le_of_dvd apos (pow_dvd odd bal)
  have scaled := (Nat.mul_le_mul_left (3^k) count).trans cross
  have four : (4:ℕ)^k=2^k*2^k :=
    (congrArg (fun t : ℕ => t^k) (by decide : (4:ℕ)=2*2)).trans (mul_pow 2 2 k)
  rw [Nat.mul_comm (3^k) (2^k),four,mul_assoc] at scaled
  have positive : 0<2^k := Nat.pow_pos (by decide)
  have three : 3^k≤2^k*D := Nat.le_of_mul_le_mul_left scaled positive
  have res : 2^k*(k+2)≤2^k*(2*D) := calc
    _ ≤ 2*3^k := linear_power k
    _ ≤ 2*(2^k*D) := Nat.mul_le_mul_left 2 three
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left res positive

theorem card_le_twice_denominator {P : Finset ℕ} {A D : ℕ} (apos : 0<A)
    (large : ∀ q∈P, 3≤q) (odd : ∀ q∈P, Odd q)
    (bal : D*(∏q∈P,(q+1))=A*(∏q∈P,q)) : P.card≤2*D := by
  have := card_add_two_le apos large odd bal
  omega


end OddProductCard

end

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1.H2 := by
  rintro ⟨K,hK⟩ h2
  change ∀ e : ℕ, ∃ A : ℕ, _ at h2
  choose F hF using h2
  obtain ⟨C,hC⟩ := bounded (2*K) K
  refine ⟨(range (C+1)).sup F, ?_⟩
  intro n un rep e32 a16 a24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783
  obtain ⟨Q,A,D,mem,units,apos,dpos,dk,eq⟩ := hK n un rep e32 a16 a24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783
  have oddQ (q) (hq : q ∈ Q) := (units q hq).2.1
  have large (q) (hq : q ∈ Q) := (units q hq).1
  have pos (q) (hq : q ∈ Q) : 0 < q := by obtain ⟨b,hb⟩ := oddQ q hq; omega
  have size := OddProductCard.card_le_twice_denominator apos large oddQ eq
  have power := hC (size.trans (Nat.mul_le_mul_left 2 dk)) pos dpos dk (rational_balance pos eq) _ mem
  have le : n.factorization 257 ≤ C := (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 257))).trans power
  exact (hF _ n un rep e32 a16 a24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 rfl).trans
    (Finset.le_sup (f:=F) (Finset.mem_range.mpr (by omega : n.factorization 257 < C+1)))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1
