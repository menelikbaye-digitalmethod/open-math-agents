import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1
import Mathlib

/-! A cubic donor must receive almost all of its exponent from outside the cubic donors. The square-shift lemma is from the merged Erdos1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1 reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H2_R2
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

/-- A prime congruent to two modulo three sees the same valuation after a cubic lift. -/
theorem strip_cube {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (res : q % 3 = 2) (x t : ℕ) :
    (x^(3^t)+1).factorization q = (x+1).factorization q := by
  letI : Fact q.Prime := ⟨qp⟩
  have odd : Odd (3^t : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have small : x+1 ∣ x^(3^t)+1 := by simpa using odd.nat_add_dvd_pow_add_pow x 1
  by_cases h : q ∣ x^(3^t)+1
  · have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
    push_cast at hz
    have ypow : (-(x : ZMod q))^(3^t) = 1 := by rw [odd.neg_pow]; linear_combination -hz
    have yn : -(x : ZMod q) ≠ 0 := by
      intro zero
      rw [zero,zero_pow (by positivity : (3:ℕ)^t ≠ 0)] at ypow
      exact zero_ne_one ypow
    have cop : Nat.Coprime 3 (q-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have yo : orderOf (-(x : ZMod q)) = 1 := Nat.eq_one_of_dvd_coprimes (cop.pow_left t)
      (orderOf_dvd_of_pow_eq_one ypow) (ZMod.orderOf_dvd_card_sub_one yn)
    have ye := orderOf_eq_one_iff.mp yo
    have add : q ∣ x+1 := by
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast
      linear_combination -ye
    have nx : ¬q ∣ x := fun d => yn (neg_eq_zero.mpr ((ZMod.natCast_eq_zero_iff _ q).mpr d))
    have nq : ¬q ∣ 3^t := fun d => (show q ≠ 3 by omega)
      ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow d))
    have lift := padicValNat.pow_add_pow (p:=q) (x:=x) (y:=1) (qp.odd_of_ne_two q2) add nx odd
    simpa only [Nat.factorization_def _ qp,one_pow,padicValNat.eq_zero_of_not_dvd nq,add_zero] using lift
  · rw [Nat.factorization_eq_zero_of_not_dvd h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (d.trans small))]

private theorem stripped {q : ℕ} (qp : q.Prime) (q2 : q≠2) (res : q%3=2) (r e : ℕ) :
    (1+r^e).factorization q = (1+r^(ordCompl[3] e)).factorization q := by
  have dec : ordCompl[3] e * 3^(e.factorization 3) = e := by
    rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self e 3
  calc
    _ = ((r^(ordCompl[3] e))^(3^(e.factorization 3))+1).factorization q := by
      rw [←pow_mul,dec,Nat.add_comm]
    _ = _ := by simpa only [Nat.add_comm 1] using strip_cube qp q2 res (r^(ordCompl[3] e)) (e.factorization 3)

private theorem shortfall {D : Finset ℕ} {f : ℕ → ℕ} (ne : D.Nonempty)
    (pr : ∀ r ∈ D, r.Prime) (odd : ∀ r ∈ D, r≠2) (pos : ∀ r ∈ D, 0<f r) :
    ∃ q ∈ D, (∏ r ∈ D, (1+r^(f r))).factorization q < f q := by
  classical
  let A := fun r => (1+r^(f r))/2
  let P := ∏ r ∈ D, A r
  have size (r : ℕ) (hr : r∈D) : 2 ≤ r^(f r) :=
    (pr r hr).two_le.trans (Nat.le_self_pow (pos r hr).ne' r)
  have ap (r : ℕ) (hr : r∈D) : 0 < A r := by have := size r hr; dsimp [A]; omega
  have pp : 0<P := Finset.prod_pos ap
  have less : P < ∏ r ∈ D, r^(f r) := Finset.prod_lt_prod_of_nonempty ap
    (fun r hr => by have := size r hr; dsimp [A]; omega) ne
  have existsLow : ∃ q ∈ D, P.factorization q < f q := by
    by_contra! big
    have sub : D ⊆ P.primeFactors := by
      intro r hr
      have hp : 0 < P.factorization r := (pos r hr).trans_le (big r hr)
      exact Nat.mem_primeFactors.mpr ⟨pr r hr,((pr r hr).dvd_iff_one_le_factorization pp.ne').mpr hp,pp.ne'⟩
    have d := Finset.prod_dvd_prod_of_dvd (fun r => r^(f r)) (fun r => r^(P.factorization r))
      (fun r hr => pow_dvd_pow r (big r hr))
    have d2 := Finset.prod_dvd_prod_of_subset D P.primeFactors (fun r => r^(P.factorization r)) sub
    rw [← Nat.prod_primeFactors_pow_factorization pp.ne'] at d2
    exact (Nat.not_le_of_gt less) (Nat.le_of_dvd pp (d.trans d2))
  obtain ⟨q,hq,low⟩ := existsLow
  refine ⟨q,hq,?_⟩
  have component (r : ℕ) (hr : r∈D) : (1+r^(f r)).factorization q = (A r).factorization q := by
    obtain ⟨k,hk⟩ := ((pr r hr).odd_of_ne_two (odd r hr)).pow (n:=f r)
    have eq : 1+r^(f r) = 2*A r := by dsimp [A]; omega
    rw [eq,Nat.factorization_mul (by decide) (ap r hr).ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun d => odd q hq ((Nat.prime_dvd_prime_iff_eq (pr q hq) Nat.prime_two).mp d)),zero_add]
  have eq : (∏ r ∈ D, (1+r^(f r))).factorization q = P.factorization q := by
    change _ = (D.prod A).factorization q
    rw [Nat.factorization_prod_apply (fun r (_ : r∈D) => by omega : ∀ r ∈ D, 1+r^(f r) ≠ 0),
        Nat.factorization_prod_apply (fun r hr => (ap r hr).ne')]
    exact Finset.sum_congr rfl component
  exact eq.trans_lt low

/-- A donor in every nonempty subset receives all but strictly less than its
three-free exponent from sources outside that subset. -/
theorem outside_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {D : Finset ℕ}
    (ne : D.Nonempty) (sub : D ⊆ n.primeFactors) (odd : ∀ r ∈ D, r≠2)
    (res : ∀ r ∈ D, r%3=2) :
    ∃ q ∈ D, n.factorization q < ordCompl[3] (n.factorization q) +
      (∑ r ∈ n.primeFactors \ D, (1+r^(ordCompl[3] (n.factorization r))).factorization q) := by
  classical
  let f := fun r => ordCompl[3] (n.factorization r)
  have pr (r : ℕ) (hr : r∈D) := Nat.prime_of_mem_primeFactors (sub hr)
  have fp (r : ℕ) (hr : r∈D) : 0 < f r := Nat.ordCompl_pos 3
    (((pr r hr).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (sub hr))).ne')
  obtain ⟨q,hq,low⟩ := shortfall ne pr odd fp
  refine ⟨q,hq,?_⟩
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have nz (r : ℕ) (_ : r∈n.primeFactors) : 1+r^(n.factorization r) ≠ 0 := by omega
  have total := congrArg (fun a : ℕ => a.factorization q) bal
  change (∏ r ∈ n.primeFactors, (1+r^n.factorization r)).factorization q = (2*n).factorization q at total
  rw [Nat.factorization_prod_apply nz,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun d => odd q hq ((Nat.prime_dvd_prime_iff_eq (pr q hq) Nat.prime_two).mp d)),zero_add] at total
  have sums : (∑ r ∈ n.primeFactors, (1+r^(f r)).factorization q) = n.factorization q := by
    refine Eq.trans (Finset.sum_congr rfl (fun r _ => ?_)) total
    exact (stripped (pr q hq) (odd q hq) (res q hq) r (n.factorization r)).symm
  rw [← Finset.sum_sdiff sub] at sums
  have snz (r : ℕ) (_ : r∈D) : 1+r^(f r) ≠ 0 := by omega
  rw [Nat.factorization_prod_apply snz] at low
  change n.factorization q < f q + _
  change n.factorization q < f q + (∑ r ∈ n.primeFactors \ D, (1+r^(f r)).factorization q)
  omega

private theorem count_simple {E : Finset ℕ} (g : ℕ → ℕ) {q : ℕ} (qp : q.Prime)
    (nz : ∀ r ∈ E, g r ≠ 0) (clean : ∀ r ∈ E, ¬ q^2 ∣ g r) :
    (∑ r ∈ E, (g r).factorization q) = (E.filter (fun r => q∣g r)).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : q∣g r
  · rw [if_pos h]
    have lo := (qp.dvd_iff_one_le_factorization (nz r hr)).mp h
    have hi : ¬ 2 ≤ (g r).factorization q :=
      fun b => clean r hr ((qp.pow_dvd_iff_le_factorization (nz r hr)).mpr b)
    omega
  · rw [if_neg h]; exact Nat.factorization_eq_zero_of_not_dvd h

/-- An exterior source supplies a square even after removing all threes from its exponent. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∀ r ∈ n.primeFactors, r % 9 = 8 → ¬ Odd (n.factorization r)) →
    ∀ D : Finset ℕ, (∀ r, r∈D ↔ r∈n.primeFactors ∧ r≠2 ∧ r%3=2 ∧ Odd (n.factorization r) ∧ 3 ∣ n.factorization r) →
    ∀ q ∈ D,
    n.factorization q < ordCompl[3] (n.factorization q) +
      (∑ s ∈ n.primeFactors \ D, (1+s^(ordCompl[3] (n.factorization s))).factorization q) →
    (∃ s ∈ n.primeFactors \ D, q^2 ∣ 1+s^(ordCompl[3] (n.factorization s)) ∧
      (q ∣ ordCompl[3] (n.factorization s) ∨ s^(q-1) ≡ 1 [MOD q^2])) →
    ∃ w ∈ D, (n.factorization w).factorization 3 ≤ K

/-- Exterior sources that supply one copy each must be numerous. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z^2 ∣ n) → Even (padicValNat 2 n) →
    (∀ r ∈ n.primeFactors, r % 9 = 8 → ¬ Odd (n.factorization r)) →
    ∀ D : Finset ℕ, (∀ r, r∈D ↔ r∈n.primeFactors ∧ r≠2 ∧ r%3=2 ∧ Odd (n.factorization r) ∧ 3 ∣ n.factorization r) →
    ∀ q ∈ D,
    (∀ s ∈ n.primeFactors \ D, ¬ q^2 ∣ 1+s^(ordCompl[3] (n.factorization s))) →
    n.factorization q < ordCompl[3] (n.factorization q) +
      ((n.primeFactors \ D).filter (fun s => q∣1+s^(ordCompl[3] (n.factorization s)))).card →
    ∃ w ∈ D, (n.factorization w).factorization 3 ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1.H2 := by
  classical
  rintro ⟨A,square⟩ ⟨B,many⟩
  refine ⟨max A B,?_⟩
  intro n hn nine rep even lin ex
  let D := n.primeFactors.filter (fun r => r≠2 ∧ r%3=2 ∧ Odd (n.factorization r) ∧ 3 ∣ n.factorization r)
  have mem (r : ℕ) : r∈D ↔ r∈n.primeFactors ∧ r≠2 ∧ r%3=2 ∧ Odd (n.factorization r) ∧ 3 ∣ n.factorization r :=
    Finset.mem_filter
  obtain ⟨z,hz⟩ := ex
  have ne : D.Nonempty := ⟨z,(mem z).mpr hz⟩
  obtain ⟨q,hq,short⟩ := outside_supply hn ne (Finset.filter_subset ..)
    (fun r hr => ((mem r).mp hr).2.1) (fun r hr => ((mem r).mp hr).2.2.1)
  have qp := Nat.prime_of_mem_primeFactors ((mem q).mp hq).1
  let g := fun s => 1+s^(ordCompl[3] (n.factorization s))
  have result : ∃ w ∈ D, (n.factorization w).factorization 3 ≤ max A B := by
    by_cases has : ∃ s ∈ n.primeFactors \ D, q^2 ∣ g s
    · obtain ⟨s,hs,dv⟩ := has
      have cond : q ∣ ordCompl[3] (n.factorization s) ∨ s^(q-1) ≡ 1 [MOD q^2] := by
        by_cases d : q ∣ ordCompl[3] (n.factorization s)
        · exact Or.inl d
        · apply Or.inr
          exact wieferich_of_square_shift qp ((mem q).mp hq).2.1 d (by simpa only [g,Nat.add_comm 1] using dv)
      obtain ⟨w,hw,cap⟩ := square n hn nine rep even lin D mem q hq short ⟨s,hs,dv,cond⟩
      exact ⟨w,hw,cap.trans (le_max_left _ _)⟩
    · have clean : ∀ s ∈ n.primeFactors \ D, ¬ q^2 ∣ g s := fun s hs h => has ⟨s,hs,h⟩
      have count := count_simple g qp (fun s _ => by dsimp [g]; omega) clean
      change n.factorization q < _ + (∑ s ∈ n.primeFactors \ D, (g s).factorization q) at short
      rw [count] at short
      obtain ⟨w,hw,cap⟩ := many n hn nine rep even lin D mem q hq clean short
      exact ⟨w,hw,cap.trans (le_max_right _ _)⟩
  obtain ⟨w,hw,cap⟩ := result
  obtain ⟨wm,w2,w3,wo,wd⟩ := (mem w).mp hw
  exact ⟨w,wm,w2,w3,wo,wd,cap⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H2_R2
