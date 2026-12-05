import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-! A fixed abundance gap for the odd binary exponent at the ternary exponents five and seven.

The two remaining statements concern finite prime supports and fixed integers.
After cancelling the two forced cores, the binary factor puts each hypothetical
support in the same interval. Oddness uses one of five ternary factors at the
binary seed. The upper endpoint and the precision in both gaps are independent
of the unknown unitary perfect number.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

namespace FiveSevenCore
open Erdos1052 OMA.R_Erdos1052_erdos_1052_R1

private lemma simple {n z p : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2) (hz : p ≠ z) : n.factorization p = 1 := by
  have hlo := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hhi : ¬ 2 ≤ n.factorization p := fun h =>
    hz ((hs p).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private lemma odd_component {n q r : ℕ} (hn : IsUnitaryPerfect n)
    (hq : q.Prime) (hqN : q ∣ n) (hr : Odd r) (hd : r ∣ q^n.factorization q + 1) :
    r ∣ n := by
  apply hr.coprime_two_right.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  exact (show r ∣ 1+q^n.factorization q by simpa only [Nat.add_comm 1] using hd).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq,hqN,hn.2.ne'⟩))

private lemma split {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    {C : Finset ℕ} (hc : C ⊆ n.primeFactors) (h2 : 2 ∈ C) (h3 : 3 ∈ C) :
    let P := n.primeFactors \ C
    (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∏ p ∈ P, (p+1)) * (∏ q ∈ C, (1+q^n.factorization q)) =
      2 * ((∏ p ∈ P, p) * (∏ q ∈ C, q^n.factorization q)) := by
  dsimp only
  have facts {p} (h : p ∈ n.primeFactors \ C) :=
    And.intro (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp h).1) (Finset.mem_sdiff.mp h).2
  have big {p} (h : p ∈ n.primeFactors \ C) : 3 < p := by
    obtain ⟨⟨hp,_,_⟩,hnc⟩ := facts h
    have hne2 : p ≠ 2 := fun eq => hnc (eq ▸ h2)
    have hne3 : p ≠ 3 := fun eq => hnc (eq ▸ h3)
    have := hp.two_le
    omega
  have exp1 {p} (h : p ∈ n.primeFactors \ C) : n.factorization p = 1 := by
    obtain ⟨⟨hp,hd,_⟩,_⟩ := facts h
    have := big h
    exact simple hn hs hp hd (by omega) (by omega)
  refine ⟨fun p h => ⟨(facts h).1.1,big h⟩, ?_⟩
  have eq := prod_eq_two_mul hn
  conv_rhs at eq => rw [← prod_primeFactors_pow_self hn.2.ne']
  rw [← Finset.prod_sdiff hc (f := fun p => 1+p^n.factorization p),
      ← Finset.prod_sdiff hc (f := fun p => p^n.factorization p)] at eq
  have A := Finset.prod_congr (s₁ := n.primeFactors \ C) rfl
    (fun p hp => show 1+p^n.factorization p = p+1 by rw [exp1 hp,pow_one,Nat.add_comm])
  have B := Finset.prod_congr (s₁ := n.primeFactors \ C) rfl
    (fun p hp => show p^n.factorization p = p by rw [exp1 hp,pow_one])
  rwa [A,B] at eq

theorem strip_5 {n a : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : n.factorization 2 = a) (hpos : 0 < a) (he : n.factorization 3 = 5) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      61 ∉ P ∧ 31 ∉ P ∧
      (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P,p) := by
  have d2 : 2 ∣ n := Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.2.ne' |>.mpr (by omega)
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have d61 : 61 ∣ n := odd_component hn (q := 3) (by decide) d3 (by decide) (by rw [he]; decide)
  have e61 : n.factorization 61 = 1 := simple hn hs (by decide) d61 (by decide) (by decide)
  have d31 : 31 ∣ n := odd_component hn (q := 61) (by decide) d61 (by decide) (by rw [e61]; decide)
  have e31 : n.factorization 31 = 1 := simple hn hs (by decide) d31 (by decide) (by decide)
  let C : Finset ℕ := {2,3,61,31}
  have hc : C ⊆ n.primeFactors := by
    intro p h
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> apply Nat.mem_primeFactors.mpr <;> exact ⟨by norm_num1,by assumption,hn.2.ne'⟩
  obtain ⟨hf,eq⟩ := split hn hs hc (by decide) (by decide)
  refine ⟨n.primeFactors \ C,hf,by simp [C],by simp [C],?_⟩
  let P := n.primeFactors \ C
  change (∏ p ∈ P, (p+1)) * (∏ q ∈ C, (1+q^n.factorization q)) =
      2 * ((∏ p ∈ P, p) * (∏ q ∈ C, q^n.factorization q)) at eq
  change (2^a+1)*128*(∏ p ∈ P,(p+1)) = 2^a*243*(∏ p ∈ P,p)
  norm_num [C,ha,he,e61,e31] at eq
  nlinarith only [eq]

theorem strip_7 {n a : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : n.factorization 2 = a) (hpos : 0 < a) (he : n.factorization 3 = 7) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      547 ∉ P ∧ 137 ∉ P ∧ 23 ∉ P ∧
      (2^a+1)*128*(∏ p ∈ P, (p+1)) = 2^a*243*(∏ p ∈ P,p) := by
  have d2 : 2 ∣ n := Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.2.ne' |>.mpr (by omega)
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have d547 : 547 ∣ n := odd_component hn (q := 3) (by decide) d3 (by decide) (by rw [he]; decide)
  have e547 : n.factorization 547 = 1 := simple hn hs (by norm_num1) d547 (by decide) (by decide)
  have d137 : 137 ∣ n := odd_component hn (q := 547) (by norm_num1) d547 (by decide) (by rw [e547]; decide)
  have e137 : n.factorization 137 = 1 := simple hn hs (by decide) d137 (by decide) (by decide)
  have d23 : 23 ∣ n := odd_component hn (q := 137) (by decide) d137 (by decide) (by rw [e137]; decide)
  have e23 : n.factorization 23 = 1 := simple hn hs (by decide) d23 (by decide) (by decide)
  let C : Finset ℕ := {2,3,547,137,23}
  have hc : C ⊆ n.primeFactors := by
    intro p h
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> apply Nat.mem_primeFactors.mpr <;> exact ⟨by norm_num1,by assumption,hn.2.ne'⟩
  obtain ⟨hf,eq⟩ := split hn hs hc (by decide) (by decide)
  refine ⟨n.primeFactors \ C,hf,by simp [C],by simp [C],by simp [C],?_⟩
  let P := n.primeFactors \ C
  change (∏ p ∈ P, (p+1)) * (∏ q ∈ C, (1+q^n.factorization q)) =
      2 * ((∏ p ∈ P, p) * (∏ q ∈ C, q^n.factorization q)) at eq
  change (2^a+1)*128*(∏ p ∈ P,(p+1)) = 2^a*243*(∏ p ∈ P,p)
  norm_num [C,ha,he,e547,e137,e23] at eq
  nlinarith only [eq]

end FiveSevenCore

/- Prime multiplicities in the residual equation. -/
namespace ResidualLedger

lemma balance {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2^a+1)*128*(∏ p ∈ P,(p+1)) = 2^a*243*(∏ p ∈ P,p)) (r : ℕ) :
    (2^a+1).factorization r + (if 2 = r then 7 else 0) + ∑ p ∈ P, (p+1).factorization r =
      (if 2 = r then a else 0) + (if 3 = r then 5 else 0) + (if r ∈ P then 1 else 0) := by
  have c1 : (128:ℕ)=2^7 := by decide
  have c2 : (243:ℕ)=3^5 := by decide
  have hprod : (∏ p ∈ P,p).factorization r = if r ∈ P then 1 else 0 := by
    rw [Nat.factorization_prod (fun p h => (hP p h).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p h => by rw [(hP p h).1.factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' P r _
  have hs := congrArg (fun t : ℕ => t.factorization r) E
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun p _ => by omega),
    Nat.factorization_mul (by positivity) (by decide : (128:ℕ) ≠ 0),Nat.factorization_prod
    (fun p (_ : p ∈ P) => (by omega : p+1 ≠ 0)),Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.finsetSum_apply,Nat.factorization_mul (by positivity)
    (Finset.prod_ne_zero_iff.mpr fun p h => (hP p h).1.ne_zero),Nat.factorization_mul
    (by positivity) (by decide : (243:ℕ) ≠ 0),Finsupp.add_apply,Finsupp.add_apply,hprod,
    c1,c2,Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Nat.prime_two.factorization_pow] at hs
  simpa only [Finsupp.single_apply] using hs

lemma odd_budget {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2^a+1)*128*(∏ p ∈ P,(p+1)) = 2^a*243*(∏ p ∈ P,p)) :
    (2^a+1).factorization 3 + ∑ p ∈ P, (p+1).factorization 3 = 5 := by
  have h3 : 3 ∉ P := fun h => (Nat.lt_irrefl 3) (hP 3 h).2
  simpa [h3] using balance hP E 3

lemma ordinary_budget {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (E : (2^a+1)*128*(∏ p ∈ P,(p+1)) = 2^a*243*(∏ p ∈ P,p))
    {r : ℕ} (hr : 3 < r) :
    (2^a+1).factorization r + ∑ p ∈ P, (p+1).factorization r = if r ∈ P then 1 else 0 := by
  have h2 : 2 ≠ r := by omega
  have h3 : 3 ≠ r := by omega
  simpa [h2,h3] using balance hP E r

end ResidualLedger

open Erdos1052 FiveSevenCore ResidualLedger

/-- Fixed support gap after removing 31 and 61. -/
def H1 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3<p) ∧
    (∑ p ∈ P,(p+1).factorization 3) ≤ 4 ∧
    ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
    31 ∉ P → 61 ∉ P →
    let S := 128*∏ p ∈ P,(p+1)
    let K := 243*∏ p ∈ P,p
    S<K → (2^128+1)*S < 2^128*K

/-- Fixed support gap after removing 23, 137 and 547. -/
def H2 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3<p) ∧
    (∑ p ∈ P,(p+1).factorization 3) ≤ 4 ∧
    ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    let S := 128*∏ p ∈ P,(p+1)
    let K := 243*∏ p ∈ P,p
    S<K → (2^128+1)*S < 2^128*K

private lemma contradict_gap {B D S K : ℕ} (hs : 0 < S) (hb : B ≤ D)
    (eq : (D+1)*S=D*K) (gap : S<K → (B+1)*S<B*K) : False := by
  have lt : S<K := by
    by_contra! bad
    have := Nat.mul_le_mul_left D bad
    nlinarith only [eq,this,hs]
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le lt.le
  have prod : S=D*g := by rw [hg] at eq; nlinarith only [eq]
  have bound := Nat.mul_le_mul_right g hb
  have small := gap lt
  rw [hg] at small
  nlinarith only [small,prod,bound]

private lemma exact_odd {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3<p)
    (eq : (2^a+1)*128*(∏ p ∈ P,(p+1))=2^a*243*∏ p ∈ P,p) (ho : Odd a) :
    (∀ p ∈ P, p.Prime ∧ 3<p) ∧
    (∑ p ∈ P,(p+1).factorization 3) ≤ 4 ∧
    ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0 := by
  have d : 3 ∣ 2^a+1 := by
    simpa using ho.nat_add_dvd_pow_add_pow 2 1
  have v := Nat.prime_three.factorization_pos_of_dvd (by positivity : (2^a+1) ≠ 0) d
  have c := odd_budget hP eq
  refine ⟨hP,by omega,?_⟩
  intro r hr
  have s := ordinary_budget hP eq hr
  omega

theorem odd_bound (h1 : H1) (h2 : H2) {n : ℕ} (hn : IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=5 ∨ n.factorization 3=7) (ho : padicValNat 2 n % 2=1) :
    padicValNat 2 n ≤ 127 := by
  by_contra! large
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ha0 : 0 < a := by dsimp [a]; omega
  have ha128 : 2^128 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  have odd : Odd a := Nat.odd_iff.mpr ho
  have close (P : Finset ℕ) (E : (2^a+1)*128*(∏ p ∈ P,(p+1))=2^a*243*∏ p ∈ P,p)
      (gap : let S := 128*∏ p ∈ P,(p+1)
    let K := 243*∏ p ∈ P,p
    S<K → (2^128+1)*S < 2^128*K) : False := by
    have hs : 0 < 128*∏ p ∈ P,(p+1) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
    exact contradict_gap hs ha128 (by simpa only [Nat.mul_assoc] using E) gap
  rcases he with e | e
  · obtain ⟨P,hP,h61,h31,E⟩ := strip_5 hn hu ha ha0 e
    exact close P E (h1 P (exact_odd hP E odd) h31 h61)
  · obtain ⟨P,hP,h547,h137,h23,E⟩ := strip_7 hn hu ha ha0 e
    exact close P E (h2 P (exact_odd hP E odd) h23 h137 h547)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2
  refine ⟨127,?_⟩
  intro n hn hu he _ ho _
  exact odd_bound h1 h2 hn hu he ho

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1
