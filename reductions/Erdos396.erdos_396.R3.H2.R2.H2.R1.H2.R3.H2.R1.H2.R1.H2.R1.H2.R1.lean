import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Thunfischpirat
-- The factorial-power anchor comes from parent PR #77636.
-- The exponent choices allow the simultaneous power construction of Balog and Wooley.

/-! # A moving-shift family for the factorial-power window

The rows have the form (u-i) times a polynomial cofactor. The cutoff
p^d ≤ T^(d+1) is above the side length of the parameter box by a fixed power.
The low estimate counts repeated divisors or missing single carries. The
high estimate concerns only the cofactors, using their own row's binomial.
The row-transport argument follows the central binomial recurrence.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Classical

/-- A small exceptional proportion in the prime range through T^(1+1/d).
The vector e and the exponent denominator d stay fixed as q increases. -/
def H1 : Prop :=
  ∀ k c r : ℕ, 0 < c → 0 < r → ∀ e : ℕ → ℕ, (∀ j ≤ k, 2 ≤ e j) →
  let d := 8*c*(k+1)*(1 + ∑ j ∈ range (k+1), e j)
  ∃ q₀ : ℕ, ∀ q ≥ q₀, q.Prime → ∃ B₀ : ℕ, ∀ B ≥ B₀,
  let M := B.factorial^2 * (k+1).factorial^(k+1)
  ∃ T₀ : ℕ, ∀ T ≥ T₀,
  let box := (Ico T (2*T) ×ˢ Ico T (2*T)).filter
    fun z => M ∣ z.1+1 ∧ M ∣ z.2
  c * (box.filter fun z =>
    let A := ∏ j ∈ range (k+1), (z.1-j)^(e j)
    let n := A*z.2^(r*q)+z.1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ k+1 < p ∧ p^d ≤ T^(d+1) ∧
      (p^2 ∣ n-i ∨ (p ∣ n-i ∧ ¬p ∣ n.centralBinom))).card ≤ box.card

/-- A positive proportion of boxes' parameters control the large prime
divisors of the horizontal cofactors. The cofactor is measured against
the binomial of its own row, with no condition on the smaller primes. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, ∃ c r : ℕ, 0 < c ∧ 0 < r ∧ ∃ e : ℕ → ℕ,
  (∀ j ≤ k, 2 ≤ e j) ∧
  let d := 8*c*(k+1)*(1 + ∑ j ∈ range (k+1), e j)
  ∀ q₀ : ℕ, ∃ q ≥ q₀, q.Prime ∧ ∀ B₀ : ℕ, ∃ B ≥ B₀,
  let M := B.factorial^2 * (k+1).factorial^(k+1)
  ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ G : Finset (ℕ × ℕ),
  let box := (Ico T (2*T) ×ˢ Ico T (2*T)).filter
    fun z => M ∣ z.1+1 ∧ M ∣ z.2
  G ⊆ box ∧ box.card < c * G.card ∧ ∀ z ∈ G, ∀ i ≤ k, ∀ p : ℕ,
    let A := ∏ j ∈ range (k+1), (z.1-j)^(e j)
    let Q := A/(z.1-i)*z.2^(r*q)+1
    p.Prime → T^(d+1) < p^d → p ∣ Q →
      Q.factorization p ≤ ((z.1-i)*Q).centralBinom.factorization p

private theorem transport {p n j : ℕ} (hd : p∣n) (hj : j<p) :
    n.centralBinom.factorization p ≤ (n+j).centralBinom.factorization p := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega)
    have nd : ¬p∣n+j+1 := by
      intro bad
      have h := Nat.dvd_sub bad hd
      rw [show n+j+1-n=j+1 by omega] at h
      exact (Nat.le_of_dvd (by omega) h).not_gt hj
    have eq := congrArg (fun v : ℕ => v.factorization p) (Nat.succ_mul_centralBinom_succ (n+j))
    simp only [Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (show 2*(2*(n+j)+1)≠0 by positivity) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add] at eq
    rw [←Nat.add_assoc]
    exact prev.trans (by omega)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro low high
  classical
  intro K
  obtain ⟨k,hK,c,r,hc,hr,e,he,H⟩ := high K
  let d := 8*c*(k+1)*(1 + ∑ j ∈ range (k+1), e j)
  obtain ⟨q₀,L⟩ := low k c r hc hr e he
  obtain ⟨q,hq,primeq,H⟩ := H q₀
  obtain ⟨B₀,L⟩ := L q hq primeq
  obtain ⟨B,hB,H⟩ := H B₀
  obtain ⟨T₀,L⟩ := L B hB
  obtain ⟨T,hT,G,inc,pop,rows⟩ := H (max T₀ (max (k+1) (2^d)))
  let M := B.factorial^2 * (k+1).factorial^(k+1)
  let box := (Ico T (2*T) ×ˢ Ico T (2*T)).filter
    fun z => M ∣ z.1+1 ∧ M ∣ z.2
  let bad := box.filter fun z =>
    let A := ∏ j ∈ range (k+1), (z.1-j)^(e j)
    let n := A*z.2^(r*q)+z.1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ k+1 < p ∧ p^d ≤ T^(d+1) ∧
      (p^2 ∣ n-i ∨ (p ∣ n-i ∧ ¬p ∣ n.centralBinom))
  have loss : c*bad.card ≤ box.card := L T ((le_max_left ..).trans hT)
  have pick : ∃ z ∈ G, z ∉ bad := by
    by_contra! hh
    have hn := Nat.mul_le_mul_left c (card_le_card hh)
    change box.card < c*G.card at pop
    omega
  obtain ⟨z,hz,good⟩ := pick
  have bz : z ∈ box := inc hz
  obtain ⟨bounds,modu,modv⟩ := mem_filter.mp bz
  have ur := mem_Ico.mp (mem_product.mp bounds).1
  have cap := (le_max_right T₀ (max (k+1) (2^d))).trans hT
  have ku : k < z.1 := by have := (le_max_left (k+1) (2^d)).trans cap; omega
  let A := ∏ j ∈ range (k+1), (z.1-j)^(e j)
  let n := A*z.2^(r*q)+z.1
  have un : z.1 ≤ n := Nat.le_add_left ..
  have mv : M ∣ z.2^(r*q) := modv.trans (dvd_pow_self _ (Nat.mul_ne_zero hr.ne' primeq.ne_zero))
  have mn : M ∣ n+1 := by
    change M ∣ A*z.2^(r*q)+z.1+1
    rw [Nat.add_assoc]
    exact dvd_add (dvd_mul_of_dvd_right mv A) modu
  have fm : (k+1).factorial^(k+1) ∣ M := dvd_mul_left _ _
  obtain ⟨t,ht⟩ := fm.trans mn
  refine ⟨k,hK,t,n,ht.trans (Nat.mul_comm ..),ku.trans_le un,?_⟩
  intro p hp pk i hi hit
  rw [← Nat.factorization_def _ hp]
  by_cases small : p^d ≤ T^(d+1)
  · have nohit : ¬(p^2 ∣ n-i ∨ (p ∣ n-i ∧ ¬p ∣ n.centralBinom)) :=
      fun h => good (mem_filter.mpr ⟨bz,i,hi,p,hp,pk,small,h⟩)
    have one : (n-i).factorization p < 2 := by
      by_contra! h
      exact nohit (Or.inl ((hp.pow_dvd_iff_le_factorization (by omega : n-i≠0)).mpr h))
    have paid : p ∣ n.centralBinom := by
      by_contra hn
      exact nohit (Or.inr ⟨hit,hn⟩)
    have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) paid
    omega
  have size : z.1 < p := by
    by_contra! h
    apply small
    calc p^d ≤ (2*T)^d := Nat.pow_le_pow_left (by omega) _
         _ = 2^d*T^d := Nat.mul_pow ..
         _ ≤ T*T^d := Nat.mul_le_mul_right _ ((le_max_right (k+1) (2^d)).trans cap)
         _ = T^(d+1) := by rw [pow_succ, Nat.mul_comm]
  let Q := A/(z.1-i)*z.2^(r*q)+1
  have dividesA : z.1-i ∣ A :=
    (dvd_pow_self _ (by have := he i hi; omega : e i ≠ 0)).trans
      (dvd_prod_of_mem _ (mem_range.mpr (by omega : i < k+1)))
  have factor : n-i = (z.1-i)*Q := by
    have id := Nat.mul_div_cancel' dividesA
    change A*z.2^(r*q)+z.1-i=(z.1-i)*(A/(z.1-i)*z.2^(r*q)+1)
    rw [Nat.mul_add, ← Nat.mul_assoc, id, Nat.mul_one]
    omega
  have free : ¬p ∣ z.1-i := fun h => by
    have := Nat.le_of_dvd (by omega : 0 < z.1-i) h
    omega
  have hitQ : p ∣ Q := (hp.dvd_mul.mp (factor ▸ hit)).resolve_left free
  have localPay := rows z hz i hi p hp (by omega : T^(d+1) < p^d) hitQ
  change Q.factorization p ≤ ((z.1-i)*Q).centralBinom.factorization p at localPay
  rw [← factor] at localPay
  have moved := transport (n:=n-i) (j:=i) hit (by omega)
  rw [Nat.sub_add_cancel (by omega : i ≤ n)] at moved
  have val : (n-i).factorization p = Q.factorization p := by
    rw [factor, Nat.factorization_mul (by omega) (by dsimp [Q]; omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd free, zero_add]
  rw [val]
  exact localPay.trans moved

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
