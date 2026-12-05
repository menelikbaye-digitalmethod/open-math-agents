import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2

/-!
An odd prime supplied by two distinct successors must divide the fixed
odd output of the smaller Aurifeuillian factor, unless one of the
supplying primes already divides that output. The parent balance is in
drdedge's reduction #69654. The two-factor divisibility argument is
also used by jleguina in #65110 for the contributions at 2 and 3.
-/

namespace KoaOkano.AurifeuillianCollision

open Finset

private theorem prime_mem {P : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (hP : ∀ p ∈ P, p.Prime) (hd : q ∣ ∏ p ∈ P, p) : q ∈ P := by
  obtain ⟨p, hp, hdvd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  exact (Nat.prime_dvd_prime_iff_eq hq (hP _ hp)).mp hdvd ▸ hp

private theorem no_square {P : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (hP : ∀ p ∈ P, p.Prime) : ¬ q*q ∣ ∏ p ∈ P, p := by
  intro hd
  have hm := prime_mem hq hP ((dvd_mul_right q q).trans hd)
  rw [← Finset.mul_prod_erase P (fun p => p) hm] at hd
  have hrest := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
  have hins := prime_mem hq (fun p hp => hP p (mem_of_mem_erase hp)) hrest
  exact (notMem_erase q P) hins

/-- Two different incoming successors have only one copy of their common
prime available in the squarefree output. -/
theorem collision {A d j x y q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hx : x.Prime) (hy : y.Prime) (hq : q.Prime)
    (hx2 : x ≠ 2) (hy2 : y ≠ 2) (hq2 : q ≠ 2) (hxy : x ≠ y)
    (hxa : x ∣ A) (hya : y ∣ A) (hqx : q ∣ x+1) (hqy : q ∣ y+1)
    (hbal : A * (∏ p ∈ P, (p+1)) = (2^j*d) * (∏ p ∈ P, p)) :
    x ∣ d ∨ y ∣ d ∨ q ∣ d := by
  by_contra! h
  obtain ⟨hxd, hyd, hqd⟩ := h
  have cop (p : ℕ) (hp : p.Prime) (hn : p ≠ 2) (hd : ¬ p ∣ d) :
      Nat.Coprime p (2^j*d) :=
    (((Nat.coprime_primes hp Nat.prime_two).mpr hn).pow_right j).mul_right
      (hp.coprime_iff_not_dvd.mpr hd)
  have member (p : ℕ) (hp : p.Prime) (hn : p ≠ 2) (hpd : ¬ p ∣ d) (hpa : p ∣ A) : p ∈ P := by
    apply prime_mem hp hP
    apply (cop p hp hn hpd).dvd_of_dvd_mul_left
    rw [← hbal]
    exact dvd_mul_of_dvd_left hpa _
  have mx := member x hx hx2 hxd hxa
  have my := member y hy hy2 hyd hya
  have sub : ({x,y}:Finset ℕ) ⊆ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hy'
    · exact mx
    · exact Finset.mem_singleton.mp hy' ▸ my
  have pair := Finset.prod_dvd_prod_of_subset ({x,y}:Finset ℕ) P (fun p => p+1) sub
  rw [Finset.prod_pair hxy] at pair
  have hdiv := (Nat.mul_dvd_mul hqx hqy).trans pair
  have rhs : q*q ∣ (2^j*d) * (∏ p ∈ P, p) := hbal ▸ dvd_mul_of_dvd_right hdiv _
  exact no_square hq hP (((cop q hq hq2 hqd).mul_left (cop q hq hq2 hqd)).dvd_of_dvd_mul_left rhs)

private theorem period_product {s : ℕ} (hr : s%60=7 ∨ s%60=52) :
    533 ∣ 2 * (2^s * (2^s-1)) + 1 := by
  have per : (2:ZMod 533)^60=1 := by decide +kernel
  have red : (2:ZMod 533)^s=(2:ZMod 533)^(s%60) := by
    conv_lhs => rw [← Nat.mod_add_div s 60, pow_add, pow_mul, per, one_pow, mul_one]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hpos : 1 ≤ (2:ℕ)^s := Nat.succ_le_of_lt (pow_pos (by decide) s)
  push_cast [Nat.cast_sub hpos]
  rw [red]
  rcases hr with h | h <;> rw [h] <;> decide +kernel

/-- The two congruence classes require 7, 13 or 41 in the fixed odd
divisor. This holds for arbitrarily large s in each class. -/
theorem obstructs {s j d : ℕ} {P : Finset ℕ} (hr : s%60=7 ∨ s%60=52)
    (hP : ∀ p ∈ P, p.Prime)
    (hbal : (2*(2^s*(2^s-1))+1) * (∏ p ∈ P, (p+1)) = (2^j*d) * (∏ p ∈ P, p)) :
    13 ∣ d ∨ 41 ∣ d ∨ 7 ∣ d := by
  have h := period_product hr
  exact collision hP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ((by decide : 13 ∣ (533:ℕ)).trans h) ((by decide : 41 ∣ (533:ℕ)).trans h)
    (by decide) (by decide) hbal

end KoaOkano.AurifeuillianCollision

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2

open Finset

/-- Two applications of the prime-factor balance bound all roots whose successors
meet a fixed finite set of odd primes. The bound does not involve the exponent. -/
def H1 : Prop :=
  ∀ {A j d : ℕ} {P Q : Finset ℕ}, 0<A → 0<d → (∀ p∈P, p.Prime) →
    (∀ q∈Q, q.Prime ∧ q ≠ 2) → ∀ w : ℕ → Bool, w 2 = false →
    (∀ p∈P, w p = true → ∃ q∈Q, q ∣ p+1) →
    A*(∏ p∈P,(p+1))=(2^j*d)*(∏ p∈P,p) →
    A.primeFactorsList.countP w ≤ d.primeFactorsList.countP w +
      d.primeFactorsList.countP (fun q => decide (q∈Q)) + Q.card

/-- For each fixed core, choose a finite set of odd primes. It suffices to
bound the roots in the requested class whose successors avoid this set. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2 ≤ c.factorization p) →
    (∏ u∈c.primeFactors,(1+u^c.factorization u)).primeFactorsList.countP
      (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) ≤
      c.primeFactorsList.countP (fun q => decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))) →
    (∀ p:ℕ, p.Prime → p≠5 → c≠p^2) →
    ∃ Q : Finset ℕ, (∀ q∈Q, q.Prime ∧ q≠2) ∧ ∃ K : ℕ,
    ∀ s j d : ℕ, ∀ P : Finset ℕ, 28 ≤ s → 4*(c+1) ≤ 2^s →
      Odd d → 1 < d → d < c → d ∣ c → (∀ p∈P, p.Prime ∧ 2 < p) →
      (∏ p∈P,(p+1))<2*(∏ p∈P,p) →
      (2*(2^s*(2^s-1))+1)*(∏ p∈P,(p+1))=(2^j*d)*(∏ p∈P,p) →
      ((s%60=7 ∨ s%60=52) → 13∣d ∨ 41∣d ∨ 7∣d) →
      (2*(2^s*(2^s-1))+1).primeFactorsList.countP
        (fun p => decide (p%24=13 ∧ ¬ ∃ q∈Q, q∣p+1)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2.H1 := by
  classical
  intro hcharge hrough c hc hcpr hcc hcne
  obtain ⟨Q,hQ,K,hK⟩ := hrough c hc hcpr hcc hcne
  let E := c.divisors.sup fun e => e.primeFactorsList.length
  refine ⟨2*E+Q.card+K,?_⟩
  intro s j d P hs hgap hd hd1 hdc hdiv hP hprod hbal
  let A := 2*(2^s*(2^s-1))+1
  let w := fun p : ℕ => decide (p%24=13 ∧ ∃ q∈Q, q∣p+1)
  let r := fun p : ℕ => decide (p%24=13 ∧ ¬ ∃ q∈Q, q∣p+1)
  have hpop := fun p hp => (hP p hp).1
  have hsm : A.primeFactorsList.countP w ≤ d.primeFactorsList.countP w +
      d.primeFactorsList.countP (fun q => decide (q∈Q)) + Q.card := by
    apply hcharge (by dsimp [A]; omega) hd.pos hpop hQ w (by simp [w])
    · intro p _ h
      exact (of_decide_eq_true h).2
    · exact hbal
  have special := fun hr => KoaOkano.AurifeuillianCollision.obstructs hr hpop hbal
  have hrest : A.primeFactorsList.countP r ≤ K :=
    hK s j d P hs hgap hd hd1 hdc hdiv hP hprod hbal special
  have split (l : List ℕ) : l.countP (fun p => decide (p%24=13)) = l.countP w + l.countP r := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.countP_cons, ih]
      by_cases h : p%24=13 <;> by_cases e : ∃ q∈Q, q∣p+1 <;>
        simp only [w,r,h,e,not_true_eq_false,not_false_eq_true,and_true,and_false,
          decide_true,decide_false,Bool.false_eq_true,if_true,if_false] <;> omega
  have he : d.primeFactorsList.length ≤ E :=
    Finset.le_sup (f:=fun e : ℕ => e.primeFactorsList.length) (Nat.mem_divisors.mpr ⟨hdiv,hc.pos.ne'⟩)
  have hlen₁ : d.primeFactorsList.countP w ≤ E := List.countP_le_length.trans he
  have hlen₂ : d.primeFactorsList.countP (fun q => decide (q∈Q)) ≤ E := List.countP_le_length.trans he
  change A.primeFactorsList.countP (fun p => decide (p%24=13)) ≤ _
  rw [split]
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R2_H1_R2
