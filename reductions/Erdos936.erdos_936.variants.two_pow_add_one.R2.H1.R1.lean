import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2
import Mathlib
import Mathlib.NumberTheory.Multiplicity

-- Credit: @witeg4

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1

/-- Every prime exponent supplies a larger prime factor of odd multiplicity
in the residue class 3 modulo 8. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  ∃ q : ℕ, q.Prime ∧ q%8=3 ∧ p < q ∧ p ∣ q-1 ∧ q ∣ 2^p+1 ∧ Odd (padicValNat q (2^p+1))

/-- For an exceptional pair, the triple exponent supplies a larger prime factor
with multiplicity one. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → 5 ≤ p → q.Prime → q%8=3 → p<q →
  p ∣ q-1 → q ∣ 2^p+1 → Odd (padicValNat q (2^p+1)) → q^3 ∣ 2^(q-1)-1 →
  ∃ t : ℕ, t.Prime ∧ p<t ∧ t ∣ 2^(3*p)+1 ∧ ¬t^2 ∣ 2^(3*p)+1

/-- The extra square required for powerfulness forces a cube when the valuation is odd. -/
theorem cube_from_factor {n p q : ℕ} (hn : Odd n) (pd : p ∣ n) (qp : q.Prime)
    (q4 : q%4=3) (qdn : ¬q ∣ n) (qp1 : p ∣ q-1) (qd : q ∣ 2^p+1)
    (odd : Odd (padicValNat q (2^p+1))) (power : (2^n+1 : ℕ).Powerful) :
    q^3 ∣ 2^(q-1)-1 := by
  let : Fact q.Prime := ⟨qp⟩
  obtain ⟨s,rfl⟩ := pd
  obtain ⟨op,os⟩ := Nat.odd_mul.mp hn
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have qds : ¬q ∣ s := fun H => qdn (dvd_mul_of_dvd_right H p)
  have base : ¬q ∣ 2^p := fun H => qp.not_dvd_one (by simpa using Nat.dvd_sub qd H)
  have val : padicValNat q (2^(p*s)+1)=padicValNat q (2^p+1) := by
    rw [pow_mul]; simpa [padicValNat.eq_zero_of_not_dvd qds] using
      padicValNat.pow_add_pow (p:=q) (x:=2^p) (y:=1) oq qd base os
  have pos := (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^p)) (k:=1)).mp (by simpa using qd)
  have qsum : q ∣ 2^(p*s)+1 := by
    simpa using (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^(p*s))) (k:=1)).mpr (val ▸ pos)
  have square := power q (qp.mem_primeFactors qsum (Nat.succ_ne_zero _))
  have low := (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^(p*s)))).mp square
  rw [val] at low
  obtain ⟨j,hj⟩ := odd
  have three : 3 ≤ padicValNat q (2^p+1) := by omega
  have cube : q^3 ∣ 2^p+1 := (Nat.pow_dvd_iff_le_padicValNat qp.ne_one (Nat.succ_ne_zero (2^p))).mpr three
  obtain ⟨u,hu⟩ := qp1
  have hzero := (ZMod.natCast_eq_zero_iff ..).mpr cube
  push_cast at hzero
  have neg : (-2 : ZMod (q^3))^p=1 := by rw [op.neg_pow]; linear_combination -hzero
  have ev : Even (q-1) := Nat.even_iff.mpr (by omega)
  have full : (2 : ZMod (q^3))^(q-1)=1 := by
    rw [← ev.neg_pow, hu, pow_mul,neg,one_pow]
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,full,sub_self]

/-- The maximal prime divisor is bigger than three for any admissible exponent above 3. -/
theorem largest_prime {n : ℕ} (size : 3 < n) (hn : Odd n) (h3 : 3 ∣ n) (h9 : 9 ∣ n → 19 ∣ n) :
    ∃ p ∈ n.primeFactors, 5 ≤ p ∧ ∀ q ∈ n.primeFactors, q ≤ p := by
  obtain ⟨m,hm⟩ := h3
  have m1 : m ≠ 1 := by omega
  let r := m.minFac
  have rp : r.Prime := Nat.minFac_prime m1
  have rd : r ∣ m := Nat.minFac_dvd m
  have rn : r ∣ n := hm ▸ dvd_mul_of_dvd_right rd 3
  have good : ∃ t ∈ n.primeFactors, 5 ≤ t := by
    by_cases h : r=3
    · have h99 : 9 ∣ n := by rw [hm]; exact Nat.mul_dvd_mul_left 3 (h ▸ rd)
      exact ⟨19,(by decide : Nat.Prime 19).mem_primeFactors (h9 h99) (by omega),by decide⟩
    · have nr2 : r ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (e ▸ rn))
      have nr4 : r ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ rp)
      exact ⟨r,rp.mem_primeFactors rn (by omega),by have := rp.two_le; omega⟩
  obtain ⟨t,ht,ht5⟩ := good
  have nonempty : n.primeFactors.Nonempty := ⟨t,ht⟩
  exact ⟨_,Finset.max'_mem _ nonempty, ht5.trans (Finset.le_max' _ _ ht),fun _ h => Finset.le_max' _ _ h⟩

/-- A seed factor of multiplicity one remains an obstruction at every odd multiple
of the seed exponent whose quotient is coprime to this factor (the parent reduction’s LTE argument). -/
theorem simple_seed {n d t : ℕ} (hn : Odd n) (dd : d ∣ n) (ht : t.Prime) (ot : Odd t)
    (td : t ∣ 2^d+1) (ts : ¬t^2 ∣ 2^d+1) (tn : ¬t ∣ n) : ¬(2^n+1 : ℕ).Powerful := by
  let : Fact t.Prime := ⟨ht⟩
  obtain ⟨s,rfl⟩ := dd
  have os := (Nat.odd_mul.mp hn).2
  have nt : ¬t ∣ s := fun H => tn (dvd_mul_of_dvd_right H d)
  have nx : ¬t ∣ 2^d := fun H => ht.not_dvd_one (by simpa using Nat.dvd_sub td H)
  have val : padicValNat t (2^(d*s)+1)=padicValNat t (2^d+1) := by
    rw [pow_mul]; simpa [padicValNat.eq_zero_of_not_dvd nt] using
      padicValNat.pow_add_pow (p:=t) (x:=2^d) (y:=1) ot td nx os
  have transfer (e : ℕ) : t^e ∣ 2^(d*s)+1 ↔ t^e ∣ 2^d+1 := by
    rw [Nat.pow_dvd_iff_le_padicValNat ht.ne_one (Nat.succ_ne_zero _),
      Nat.pow_dvd_iff_le_padicValNat ht.ne_one (Nat.succ_ne_zero _), val]
  have factor : t ∣ 2^(d*s)+1 := by simpa using (transfer 1).mpr (by simpa using td)
  exact fun power => ts ((transfer 2).mp (power t (ht.mem_primeFactors factor (Nat.succ_ne_zero _))))

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H1 := by
  intro h1 h2
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with n hn
  intro odd div3 div9 power
  obtain ⟨p,hp,p5,maximal⟩ := largest_prime (by omega) odd div3 (fun h => (div9 h).1)
  have pp := Nat.prime_of_mem_primeFactors hp
  have pn := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q,qp,q8,pq,pd,qd,oq⟩ := h1 p pp p5
  have exclude (t : ℕ) (tp : t.Prime) (b : p<t) : ¬t ∣ n :=
    fun h => b.not_ge (maximal t (tp.mem_primeFactors h (by omega)))
  have cube := cube_from_factor odd pn qp (by omega : q%4=3) (exclude q qp pq) pd qd oq power
  obtain ⟨t,tp,pt,td,ts⟩ := h2 p q pp p5 qp q8 pq pd qd oq cube
  have dd : 3*p ∣ n := by
    obtain ⟨s,hs⟩ := div3
    rw [hs] at pn ⊢
    have p3 : ¬p ∣ 3 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    exact Nat.mul_dvd_mul_left 3 ((pp.dvd_mul.mp pn).resolve_left p3)
  exact simple_seed odd dd tp (tp.odd_of_ne_two (by omega)) td ts (exclude t tp pt) power

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1
