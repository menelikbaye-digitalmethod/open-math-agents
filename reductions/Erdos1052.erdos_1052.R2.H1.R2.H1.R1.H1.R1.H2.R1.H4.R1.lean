import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-! A maximal odd prime whose square is supplied separates a larger external source from a smaller high prime power. The Wieferich lemma is from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1_H4_R1
open Finset
open scoped BigOperators Classical

private theorem wieferich_of_square_shift {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : ¬p ∣ e) (hd : p ^ 2 ∣ z ^ e + 1) : z ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
  have hpz : ¬p ∣ z := by
    intro h
    have hz := h.trans (dvd_pow_self z he0)
    have hshift := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hz).mp hshift)
  let x : ZMod (p ^ 2) := z
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (z ^ e + 1) (p ^ 2)).mpr hd
    push_cast at h
    exact eq_neg_iff_add_eq_zero.mpr h
  have h2e : x ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; ring
  have hcop : z.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpz).symm.pow_right 2
  have heuler : x ^ (p * (p - 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    push_cast at h
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
    exact h
  have hprimecop : p.Coprime (2 * e) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr hp2, hp.coprime_iff_not_dvd.mpr he⟩
  have horder : orderOf x ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hcop' : (orderOf x).Coprime p := (hprimecop.coprime_dvd_right horder).symm
  have hfinal := hcop'.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler)
  have hpow : x ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hfinal
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact hpow

private theorem source_data {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (balance : (∏ r ∈ n.primeFactors, (1+r^(n.factorization r))) = 2*n)
    (pp : p.Prime) (odd : p ≠ 2) (hq : q ∈ n.primeFactors)
    (hit : p^2 ∣ 1+q^(n.factorization q)) :
    p ≠ q ∧ p^2 ∣ n ∧ p^2*q^(n.factorization q) ∣ n := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have pos := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have ne : p ≠ q := by
    intro equal
    subst q
    have dp := (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hit
    exact pp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p pos.ne')).mpr dp)
  have dvd := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^(n.factorization r)) hq
  rw [balance] at dvd
  have cop := ((Nat.coprime_primes pp Nat.prime_two).mpr odd).pow_left 2
  have sq := cop.dvd_of_dvd_mul_left (hit.trans dvd)
  have pair := (((Nat.coprime_primes pp qp).mpr ne).pow_left 2).pow_right (n.factorization q)
  have full : q^(n.factorization q) ∣ n := (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl
  exact ⟨ne,sq,pair.mul_dvd_of_dvd_of_dvd sq full⟩

private theorem source_count {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (balance : (∏ r ∈ n.primeFactors, (1+r^(n.factorization r))) = 2*n)
    (qp : q.Prime) (q2 : q ≠ 2)
    (clean : ∀ s ∈ n.primeFactors, ¬ q^2 ∣ 1+s^(n.factorization s)) :
    (n.primeFactors.filter (fun s => q ∣ 1+s^(n.factorization s))).card = n.factorization q := by
  classical
  have nz (s : ℕ) (_ : s ∈ n.primeFactors) : 1+s^(n.factorization s) ≠ 0 := by omega
  have total := congrArg (fun t : ℕ => t.factorization q) balance
  change (∏ s ∈ n.primeFactors, (1+s^(n.factorization s))).factorization q = (2*n).factorization q at total
  rw [Nat.factorization_prod nz,Finsupp.finsetSum_apply,Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)),zero_add] at total
  rw [Finset.card_filter,←total]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : q ∣ 1+s^(n.factorization s)
  · rw [if_pos h]
    have lo := (qp.dvd_iff_one_le_factorization (nz s hs)).mp h
    have up : ¬ 2 ≤ (1+s^(n.factorization s)).factorization q :=
      fun b => clean s hs ((qp.pow_dvd_iff_le_factorization (nz s hs)).mpr b)
    omega
  · rw [if_neg h]
    exact (Nat.factorization_eq_zero_of_not_dvd h).symm

private theorem smaller_source {n q p : ℕ} (pp : p.Prime) (p2 : p≠2)
    (qp : q.Prime) (q2 : q≠2) (less : q < p) (hit : p^2 ∣ 1+q^(n.factorization q)) :
    3 ≤ n.factorization q ∧ 2*p^2 ∣ 1+q^(n.factorization q) := by
  have two : 2 ∣ 1+q^(n.factorization q) := by
    simpa only [Nat.add_comm 1] using
      (even_iff_two_dvd.mp ((qp.odd_of_ne_two q2).pow (n := n.factorization q)).add_one)
  have cop := ((Nat.coprime_primes Nat.prime_two pp).mpr p2.symm).pow_right 2
  have dv := cop.mul_dvd_of_dvd_of_dvd two hit
  refine ⟨?_,dv⟩
  by_contra! low
  have le := Nat.pow_le_pow_right qp.pos (show n.factorization q ≤ 2 by omega)
  have cap := Nat.le_of_dvd (by positivity : 0 < 1+q^(n.factorization q)) dv
  have pair := Nat.pow_le_pow_left less.le 2
  have minimum := Nat.pow_le_pow_left pp.two_le 2
  omega

/-- Squares supplied by the binary component. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    6 ≤ n.primeFactors.card → ∀ p : ℕ, p.Prime → p ≠ 2 →
    p^2 ∣ 1+2^(n.factorization 2) → p^2*2^(n.factorization 2) ∣ n →
    (p ∣ n.factorization 2 ∨ 2^(p-1) ≡ 1 [MOD p^2]) → p ≤ A

/-- A larger supplier receives exactly one copy from each contributing component. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    6 ≤ n.primeFactors.card → ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ q ∈ n.primeFactors, p < q → p^2 ∣ 1+q^(n.factorization q) →
    p^2*q^(n.factorization q) ∣ n →
    (∀ s ∈ n.primeFactors, ¬ q^2 ∣ 1+s^(n.factorization s)) →
    (n.primeFactors.filter (fun s => q ∣ 1+s^(n.factorization s))).card = n.factorization q →
    p ≤ A

/-- A smaller odd supplier occurs at least cubically and pays the full even multiple. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    6 ≤ n.primeFactors.card → ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q < p → 3 ≤ n.factorization q →
    2*p^2 ∣ 1+q^(n.factorization q) → p^2*q^(n.factorization q) ∣ n →
    (p ∣ n.factorization q ∨ q^(p-1) ≡ 1 [MOD p^2]) → p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H4 := by
  classical
  rintro ⟨A,binary⟩ ⟨B,outer⟩ ⟨C,inner⟩ balanceHyp _ _
  refine ⟨max A (max B C),?_⟩
  intro n hn four six p pp p2 q hq hit
  have balance := (balanceHyp n hn).2.2
  let V := n.primeFactors.filter (fun t => t ≠ 2 ∧
    ∃ s ∈ n.primeFactors, t^2 ∣ 1+s^(n.factorization s))
  have member {a b : ℕ} (pr : a.Prime) (odd : a≠2) (src : b ∈ n.primeFactors)
      (hd : a^2 ∣ 1+b^(n.factorization b)) : a∈V := by
    have sq := (source_data hn balance pr odd src hd).2.1
    have ad := (dvd_pow_self a (by decide : (2:ℕ) ≠ 0)).trans sq
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,ad,hn.2.ne'⟩,odd,b,src,hd⟩
  have pv := member pp p2 hq hit
  have nonempty : V.Nonempty := ⟨p,pv⟩
  let m := V.max' nonempty
  have hm : m∈V := Finset.max'_mem _ _
  have biggest (a : ℕ) (ha : a∈V) : a ≤ m := Finset.le_max' V a ha
  apply (biggest p pv).trans
  obtain ⟨mf,m2,r,hr,hd⟩ := mem_filter.mp hm
  have mp := Nat.prime_of_mem_primeFactors mf
  have rp := Nat.prime_of_mem_primeFactors hr
  obtain ⟨ne,_,both⟩ := source_data hn balance mp m2 hr hd
  have dich : m ∣ n.factorization r ∨ r^(m-1) ≡ 1 [MOD m^2] := by
    by_cases he : m ∣ n.factorization r
    · exact Or.inl he
    · exact Or.inr (wieferich_of_square_shift mp m2 he (by simpa only [Nat.add_comm 1] using hd))
  by_cases bin : r=2
  · subst r
    exact (binary n hn four six m mp m2 hd both dich).trans (le_max_left _ _)
  by_cases rise : m < r
  · have clean (s : ℕ) (hs : s∈n.primeFactors) : ¬r^2 ∣ 1+s^(n.factorization s) :=
      fun bad => (Nat.not_le_of_gt rise) (biggest r (member rp bin hs bad))
    have cnt := source_count hn balance rp bin clean
    exact (outer n hn four six m mp m2 r hr rise hd both clean cnt).trans
      ((le_max_left B C).trans (le_max_right A _))
  · have fall : r < m := by omega
    obtain ⟨exp,twice⟩ := smaller_source mp m2 rp bin fall hd
    exact (inner n hn four six m mp m2 r hr bin fall exp twice both dich).trans
      ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1_H4_R1
