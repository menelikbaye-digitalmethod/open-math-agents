import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2
import Mathlib

/-!
For an odd exponent, remove the supplying prime r from the binary seed and call the
complement w. Its signed order d determines the possible exponent. A deficient order
forces a pure prime power and w is the immediately preceding binary seed. The prime
index case with w = 3 supplies no child congruent to seven modulo eight. Bounded
orders at all the other simple seed primes therefore bound the height uniformly.
The complement period is the least common multiple of its core and simple-prime
periods. In the exceptional case a second simple prime realizes the preceding order.

The supplier equation is due to mattdorman (PR 65385). The signed-order test is used
by intellicoins1 (PR 78205). The cofactor-order dichotomy for general exponents occurs
in the work of sarrazola (PR 70564).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H2_R2

open Finset

lemma period_dvd_iff {m e : ℕ} (he : Odd e) :
    orderOf (-2 : ZMod m) ∣ e ↔ m ∣ 2^e+1 := by
  rw [orderOf_dvd_iff_pow_eq_one, he.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

lemma odd_divisor {e a : ℕ} (ha : Odd a) (he : e ∣ a) : Odd e := by
  obtain ⟨v, hv⟩ := he
  exact (Nat.odd_mul.mp (hv ▸ ha)).1

lemma seed_divides {e a : ℕ} (ha : Odd a) (he : e ∣ a) : 2^e+1 ∣ 2^a+1 := by
  obtain ⟨v, rfl⟩ := he
  simpa [pow_mul] using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (2^e) 1

/-- The signed order modulo a whole odd-index seed recovers its index. -/
lemma seed_period {e : ℕ} (he : Odd e) : orderOf (-2 : ZMod (2^e+1)) = e := by
  let d := orderOf (-2 : ZMod (2^e+1))
  have div : d ∣ e := (period_dvd_iff he).mpr dvd_rfl
  have back : 2^e+1 ∣ 2^d+1 := (period_dvd_iff (odd_divisor he div)).mp dvd_rfl
  have le := Nat.le_of_dvd (by positivity) back
  change d = e
  apply le_antisymm (Nat.le_of_dvd he.pos div)
  by_contra! h
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  omega

lemma triple_le_of_proper {e a : ℕ} (ha : Odd a) (he : e ∣ a) (hlt : e < a) :
    3*e ≤ a := by
  obtain ⟨v, hv⟩ := he
  have ov := (Nat.odd_mul.mp (hv ▸ ha)).2
  have v3 : 3 ≤ v := by
    obtain ⟨k, hk⟩ := ov
    by_contra! h
    have : v=1 := by omega
    simp [this] at hv
    omega
  rw [hv, mul_comm]
  exact Nat.mul_le_mul_left e v3

/-- A deficient complementary period forces every proper divisor layer into w. -/
lemma proper_layers {a w r : ℕ} (ha : Odd a) (ha5 : 5 ≤ a) (hr : r.Prime)
    (seed : w*r = 2^a+1) {d : ℕ} (dd : d ∣ a) (dl : d < a) (wd : w ∣ 2^d+1)
    {e : ℕ} (ed : e ∣ a) (el : e < a) :
    2^e+1 < r ∧ 2^e+1 ∣ w := by
  let m := max d e
  have hm : 3*m ≤ a := by
    dsimp [m]
    rcases le_total d e with h | h
    · simpa [max_eq_right h] using triple_le_of_proper ha ed el
    · simpa [max_eq_left h] using triple_le_of_proper ha dd dl
  have lhs : w ≤ 2^m+1 :=
    (Nat.le_of_dvd (by positivity) wd).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left d e)) 1)
  have rhs : 2^e+1 ≤ 2^m+1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right d e)) 1
  have gap : (2^m+1)^2 < 2^a+1 := by
    by_cases small : m ≤ 1
    · have b := Nat.pow_le_pow_right (by decide : 0 < 2) small
      have t := Nat.pow_le_pow_right (by decide : 0 < 2) ha5
      norm_num at b t
      nlinarith
    · have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m by omega)
      have t := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      rw [mul_comm 3 m, pow_mul] at t
      norm_num at b
      nlinarith [show 0 ≤ ((2:ℕ)^m)^2 * (2^m-3) by positivity,
        Nat.sub_add_cancel (show 3 ≤ (2:ℕ)^m by omega)]
  have large : 2^e+1 < r := by
    by_contra! h
    have := Nat.mul_le_mul lhs (h.trans rhs)
    nlinarith only [this, gap, seed]
  refine ⟨large, ?_⟩
  have cop : (2^e+1).Coprime r := (hr.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_lt large) (Nat.le_of_dvd (by positivity) h))).symm
  exact cop.dvd_of_dvd_mul_right (seed ▸ seed_divides ha ed)

/-- A natural number has a largest proper divisor containing every proper divisor
under divisibility only in the prime-power case. -/
lemma maximal_proper_divisor {a d : ℕ} (aa : 1 < a) (da : d ∣ a)
    (dl : d < a) (greatest : ∀ e, e ∣ a → e < a → e ∣ d) :
    ∃ q j : ℕ, q.Prime ∧ d=q^j ∧ a=d*q := by
  let q := a.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, atq⟩ : ∃ t, a=q*t := Nat.minFac_dvd a
  have t0 : 0<t := Nat.pos_of_ne_zero (fun h => by simp [h] at atq; omega)
  have tlt : t<a := by have := qp.two_le; nlinarith only [atq,t0,this]
  obtain ⟨z, dz⟩ := greatest t ⟨q,by rw [atq]; ring⟩ tlt
  have zq : z ∣ q := by
    apply Nat.dvd_of_mul_dvd_mul_left t0
    simpa [← dz, Nat.mul_comm t q, ← atq] using da
  have z1 : z=1 := (qp.eq_one_or_self_of_dvd z zq).resolve_right (by
    intro h
    have : d=a := by rw [dz,h,atq]; ring
    omega)
  have adq : a = d*q := by rw [dz,z1,atq]; ring
  have unique {s : ℕ} (sp : s.Prime) (sd : s ∣ a) : s=q := by
    obtain ⟨v, av⟩ := sd
    have v0 : 0<v := Nat.pos_of_ne_zero (fun h => by simp [h] at av; omega)
    have vl : v < a := by have := sp.two_le; nlinarith only [av,v0,this]
    obtain ⟨k, dk⟩ := greatest v ⟨s,by rw [av]; ring⟩ vl
    have sk : s = q*k := by
      apply Nat.eq_of_mul_eq_mul_left v0
      calc
        v*s = a := by rw [av]; ring
        _ = v*(q*k) := by rw [adq,dk]; ring
    exact ((Nat.prime_dvd_prime_iff_eq qp sp).mp ⟨k,sk⟩).symm
  have ap := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : a ≠ 0) unique
  cases en : a.primeFactorsList.length with
  | zero => simp [en] at ap; omega
  | succ j =>
    rw [en,pow_succ] at ap
    exact ⟨q,j,qp,Nat.eq_of_mul_eq_mul_right qp.pos (adq.symm.trans ap),adq⟩

/-- A supplier with complementary factor three cannot reach a prime seven modulo eight. -/
lemma three_complement {p r a : ℕ} (pp : p.Prime) (p8 : p%8=7) (ha : Odd a)
    (ha5 : 5 ≤ a) (seed : 3*r=2^a+1) (edge : p ∣ r+1) : False := by
  let : Fact p.Prime := ⟨pp⟩
  have p2 : p≠2 := by omega
  have nz : (2 : ZMod p) ≠ 0 := fun h => p2
    ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  obtain ⟨j, hj⟩ := ha
  have ae : a=(j-1)*2+3 := by omega
  have u := congrArg (fun n : ℕ => (n:ZMod p)) seed
  have v := (ZMod.natCast_eq_zero_iff _ p).mpr edge
  push_cast at u v
  rw [ae, pow_add, pow_mul] at u
  have eq : (2:ZMod p) * ((2:ZMod p)^(j-1))^2 = -1 := by
    apply mul_left_cancel₀ (show (4:ZMod p)≠0 by convert pow_ne_zero 2 nz using 1; norm_num)
    linear_combination -u + 3*v
  have sq : IsSquare (-2 : ZMod p) := ⟨2*(2:ZMod p)^(j-1), by linear_combination -2*eq⟩
  rcases (ZMod.exists_sq_eq_neg_two_iff p2).mp sq with h|h <;> omega

/-- The odd exponent is recovered from the complement, with only pure prime powers exceptional. -/
theorem complement_period {p r w a : ℕ} (pp : p.Prime) (p8 : p%8=7) (ha : Odd a)
    (ha5 : 5 ≤ a) (rp : r.Prime) (edge : p ∣ r+1) (seed : w*r=2^a+1) :
    let d := orderOf (-2 : ZMod w)
    a=d ∨ ∃ q j : ℕ, q.Prime ∧ 0<j ∧ d=q^j ∧ w=2^d+1 ∧ a=d*q ∧
      orderOf (-2 : ZMod r)=a := by
  intro d
  have dd : d ∣ a := (period_dvd_iff ha).mpr (seed ▸ dvd_mul_right w r)
  by_cases same : a=d
  · exact Or.inl same
  have dl : d<a := lt_of_le_of_ne (Nat.le_of_dvd ha.pos dd) (Ne.symm same)
  have wd : w ∣ 2^d+1 := (period_dvd_iff (odd_divisor ha dd)).mp dvd_rfl
  have layers := fun {e : ℕ} (ed : e ∣ a) (el : e<a) =>
    proper_layers ha ha5 rp seed dd dl wd ed el
  have wval := Nat.dvd_antisymm wd (layers dd dl).2
  have greatest (e : ℕ) (ed : e ∣ a) (el : e<a) : e ∣ d := by
    have s := (layers ed el).2.trans wd
    simpa [seed_period (odd_divisor ha ed)] using (period_dvd_iff (odd_divisor ha dd)).mpr s
  obtain ⟨q,j,qp,dj,aq⟩ := maximal_proper_divisor (by omega) dd dl greatest
  have j0 : 0<j := by
    by_contra! bad
    have je : j=0 := by omega
    have w3 : w=3 := by simp [dj,je] at wval; omega
    exact three_complement pp p8 ha ha5 (w3 ▸ seed) edge
  let l := orderOf (-2 : ZMod r)
  have la : l ∣ a := (period_dvd_iff ha).mpr (seed ▸ dvd_mul_left r w)
  have lr : l=a := by
    by_contra h
    have lt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos la) h
    have div : r ∣ 2^l+1 := (period_dvd_iff (odd_divisor ha la)).mp dvd_rfl
    exact (Nat.not_le_of_lt (layers la lt).1) (Nat.le_of_dvd (by positivity) div)
  exact Or.inr ⟨q,j,qp,j0,dj,wval,aq,lr⟩

/-- Deleting the supplier leaves only core factors and other simple seed primes. -/
lemma cofactor_support {c a r w : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 5≤a)
    (pr : ∀ t∈S, t.Prime ∧ ¬t ∣ 2^a*c) (hr : r∈S) (seed : w*r=2^a+1)
    (balance : (∏ q∈(2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
        (∏ t∈S, (1+t)) = 2*(2^a*c)*∏ t∈S, t) :
    w ∣ c * ∏ t∈(S.erase r).filter (fun t => t ∣ w), t := by
  classical
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.u_eq_mul_sigmaStar hc ha
  dsimp only at hu
  have nd : 2^a+1 ∣ 2*(2^a*c)*∏ t∈S,t := by
    rw [←balance,hu,add_comm 1]
    exact (dvd_mul_right (2^a+1) _).trans (dvd_mul_right _ _)
  have two : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
  have oddN : Odd (2^a+1) := Nat.odd_iff.mpr (by omega)
  have cop := (Nat.coprime_two_right.mpr oddN).pow_right (a+1)
  have clean : 2^a+1 ∣ c*∏t∈S,t := cop.dvd_of_dvd_mul_left (by
    convert nd using 1
    rw [pow_succ]
    ring)
  have erase : w ∣ c*∏ t∈S.erase r,t := by
    apply Nat.dvd_of_mul_dvd_mul_left (pr r hr).1.pos
    have rhs : r*(c*∏ t∈S.erase r,t) = c*∏ t∈S,t := by
      rw [mul_left_comm r c,Finset.mul_prod_erase S (fun t => t) hr]
    rwa [mul_comm r w,seed,rhs]
  let T := S.erase r
  have trim (U : Finset ℕ) (ps : ∀ t∈U, t.Prime) :
      ∀ b : ℕ, w ∣ b * ∏ t∈U,t → w ∣ b * ∏ t∈U.filter (fun t => t∣w),t := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert s U hs ih =>
      intro b h
      have sp := ps s (mem_insert_self s U)
      have pu : ∀ t∈U, t.Prime := fun t ht => ps t (mem_insert_of_mem ht)
      by_cases sw : s ∣ w
      · rw [Finset.prod_insert hs] at h
        rw [Finset.filter_insert,if_pos sw,Finset.prod_insert (fun h => hs (mem_filter.mp h).1)]
        simpa [mul_assoc] using ih pu (b*s) (by simpa [mul_assoc] using h)
      · rw [Finset.prod_insert hs] at h
        rw [Finset.filter_insert,if_neg sw]
        exact ih pu b ((sp.coprime_iff_not_dvd.mpr sw).symm.dvd_of_dvd_mul_left
          (by simpa [mul_left_comm b s] using h))
  exact trim T (fun t ht => (pr t (mem_erase.mp ht).2).1) c erase

/-- At bounded signed order, an odd-index seed prime has bounded size. -/
lemma size_of_small_period {s a K : ℕ} (ha : Odd a) (hs : s ∣ 2^a+1)
    (small : orderOf (-2 : ZMod s) ≤ K) : s ≤ 2^K+1 := by
  have div := (period_dvd_iff ha).mpr hs
  have back : s ∣ 2^(orderOf (-2 : ZMod s))+1 :=
    (period_dvd_iff (odd_divisor ha div)).mp dvd_rfl
  exact (Nat.le_of_dvd (by positivity) back).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) small) 1)

/-- With a high child, the exponent divides the square of the complementary period. -/
theorem index_dvd_period_sq {p r w a : ℕ} (pp : p.Prime) (p8 : p%8=7) (ha : Odd a)
    (ha5 : 5 ≤ a) (rp : r.Prime) (edge : p ∣ r+1) (seed : w*r=2^a+1) :
    a ∣ (orderOf (-2 : ZMod w))^2 := by
  rcases complement_period pp p8 ha ha5 rp edge seed with h|⟨q,j,_,j0,dj,_,aq,_⟩
  · rw [h,pow_two]
    apply dvd_mul_right
  · have qd : q ∣ orderOf (-2 : ZMod w) := dj ▸ dvd_pow_self q j0.ne'
    rw [aq,pow_two]
    exact Nat.mul_dvd_mul_left _ qd
/-- The complementary period is the least common multiple of the periods on its
core part and on the other simple seed primes. -/
lemma period_components {w c a : ℕ} {T : Finset ℕ} (ha : Odd a) (wd : w∣2^a+1)
    (support : w ∣ c*∏ s∈T,s) (ps : ∀ s∈T, s.Prime ∧ s∣w ∧ ¬s∣c) :
    orderOf (-2 : ZMod w) = Nat.lcm (orderOf (-2 : ZMod (w.gcd c)))
      (T.lcm (fun s => orderOf (-2 : ZMod s))) := by
  classical
  let d := orderOf (-2 : ZMod w)
  let g := w.gcd c
  let L := Nat.lcm (orderOf (-2 : ZMod g)) (T.lcm (fun s => orderOf (-2 : ZMod s)))
  have da : d∣a := (period_dvd_iff ha).mpr wd
  have od := odd_divisor ha da
  have whole : w∣2^d+1 := (period_dvd_iff od).mp dvd_rfl
  have ld : L∣d := Nat.lcm_dvd ((period_dvd_iff od).mpr ((Nat.gcd_dvd_left w c).trans whole))
    (Finset.lcm_dvd fun s hs => (period_dvd_iff od).mpr ((ps s hs).2.1.trans whole))
  have oL := odd_divisor od ld
  have gd : g∣2^L+1 := (period_dvd_iff oL).mp (Nat.dvd_lcm_left _ _)
  have td : (∏ s∈T,s) ∣ 2^L+1 := Finset.prod_primes_dvd _ (fun s hs => (ps s hs).1.prime)
    (fun s hs => (period_dvd_iff oL).mp ((Finset.dvd_lcm hs).trans (Nat.dvd_lcm_right _ _)))
  have cop : g.Coprime (∏ s∈T,s) := Nat.coprime_prod_right_iff.mpr fun s hs =>
    ((ps s hs).1.coprime_iff_not_dvd.mpr (fun h => (ps s hs).2.2 (h.trans (Nat.gcd_dvd_right w c)))).symm
  have cut : w ∣ g * ∏ s∈T,s := dvd_gcd_mul_of_dvd_mul support
  exact Nat.dvd_antisymm ((period_dvd_iff oL).mpr
    (cut.trans (cop.mul_dvd_of_dvd_of_dvd gd td))) ld

/-- A prime-power least common multiple above its core component is attained
by an individual prime in the complementary simple support. -/
lemma prime_power_component {T : Finset ℕ} {f : ℕ → ℕ} {g q j : ℕ}
    (qp : q.Prime) (j0 : 0<j) (hg : g < q^j)
    (eq : q^j = Nat.lcm g (T.lcm f)) : ∃ s∈T, f s=q^j := by
  classical
  have lower {n : ℕ} (div : n∣q^j) (ne : n≠q^j) : n∣q^(j-1) := by
    obtain ⟨t,tj,nt⟩ := (Nat.dvd_prime_pow qp).mp div
    have : t≠j := fun h => ne (h ▸ nt)
    rw [nt]
    exact pow_dvd_pow q (by omega)
  by_contra! no
  have gd : g∣q^j := eq ▸ Nat.dvd_lcm_left _ _
  have fd (s) (hs : s∈T) : f s∣q^j := eq ▸ (Finset.dvd_lcm hs).trans (Nat.dvd_lcm_right _ _)
  have div : q^j ∣ q^(j-1) := eq ▸ Nat.lcm_dvd (lower gd hg.ne)
    (Finset.lcm_dvd fun s hs => lower (fd s hs) (no s hs))
  have := (Nat.pow_dvd_pow_iff_le_right qp.one_lt).mp div
  omega

/-- At full complementary period the complement determines both the candidate
exponent and its supplying prime. The two simple seed primes may be restricted
to signed orders above a cutoff chosen for the core. -/
def H1 : Prop :=
  let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ t∈b.primeFactors, (1+t^b.factorization t)
    5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧ (∀ t∈S, t.Prime ∧ ¬t ∣ b) ∧
      u*(∏ t∈S, (1+t)) = 2*b*∏ t∈S,t
  ∀ c : ℕ, Odd c → (∀ t∈c.primeFactors, 2≤c.factorization t) →
    2≤c.primeFactors.card → 225≤c → ∃ K V : ℕ,
    ∀ w r : ℕ, ∀ S : Finset ℕ,
      let T := (S.erase r).filter (fun s => s∣w)
      let a := Nat.lcm (orderOf (-2 : ZMod (w.gcd c))) (T.lcm (fun s => orderOf (-2 : ZMod s)))
      admissible c a S → r∈S → w*r=2^a+1 → K<orderOf (-2 : ZMod r) →
      (∃ s∈S, s≠r ∧ s∣w ∧ K<orderOf (-2 : ZMod s)) →
      ∀ p∈S, p%8=7 → 2*p ∣ r+1 → (1+p).factorization 2 ≤ V

/-- At deficient period only the top prime quotient between two consecutive
prime-power indices remains. The supplier has order equal to the full index,
and a different simple seed prime realizes the preceding prime-power order. -/
def H2 : Prop :=
  let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ t∈b.primeFactors, (1+t^b.factorization t)
    5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧ (∀ t∈S, t.Prime ∧ ¬t ∣ b) ∧
      u*(∏ t∈S, (1+t)) = 2*b*∏ t∈S,t
  ∀ c : ℕ, Odd c → (∀ t∈c.primeFactors, 2≤c.factorization t) →
    2≤c.primeFactors.card → 225≤c → ∃ K V : ℕ,
    ∀ q j r : ℕ, ∀ S : Finset ℕ, q.Prime → 0<j →
      let d := q^j
      let a := d*q
      let w := 2^d+1
      admissible c a S → r∈S → w*r=2^a+1 → orderOf (-2 : ZMod r)=a → max c K<d →
      (∃ s∈S, s≠r ∧ s∣w ∧ orderOf (-2 : ZMod s)=d) →
      ∀ p∈S, p%8=7 → 2*p ∣ r+1 → (1+p).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H2 := by
  intro full power c hc hpow hcard h225
  obtain ⟨K₁,V₁,h₁⟩ := full c hc hpow hcard h225
  obtain ⟨K₂,V₂,h₂⟩ := power c hc hpow hcard h225
  let K := max c (max K₁ K₂)
  let L := (Icc 1 K).lcm id
  refine ⟨max (max 2 (K+1)) (max (L^2+1) (max V₁ V₂)), ?_⟩
  intro a S
  dsimp only
  intro ha5 ha hS4 sub pr eq ledger p hp _ _ ⟨r,hr,lt,edge,root⟩
  let h := (1+p).factorization 2
  change h ≤ _
  by_cases low : h ≤ 2
  · exact low.trans ((le_max_left _ _).trans (le_max_left _ _))
  have p8dvd : 2^3 ∣ 1+p := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr
    (by change 3≤h; omega)
  have p8 : p%8=7 := by change 8 ∣ 1+p at p8dvd; omega
  have rp := (pr r hr).1
  obtain ⟨w,sw⟩ := root
  have seed : w*r=2^a+1 := by rw [sw,mul_comm]
  have wpos : 0<w := by
    apply Nat.pos_of_ne_zero
    intro z
    simp [z] at seed
  have pe : p ∣ r+1 := (dvd_mul_left p 2).trans edge
  by_cases rsmall : orderOf (-2 : ZMod r) ≤ K
  · have rM : r ≤ 2^K+1 := size_of_small_period ha ⟨w,sw⟩ rsmall
    have twoh : 2^h ≤ 1+p := Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (1+p) 2)
    have hM : h ≤ K+1 := by
      by_contra! bad
      have top := Nat.pow_le_pow_right (by decide : 0<2) (show K+1+1 ≤ h by omega)
      simp only [pow_succ] at top
      have := Nat.two_pow_pos K
      omega
    exact hM.trans ((le_max_right _ _).trans (le_max_left _ _))
  let T := (S.erase r).filter (fun s => s∣w)
  let g := w.gcd c
  let f := fun s : ℕ => orderOf (-2 : ZMod s)
  have tw (s) (hs : s∈T) : s.Prime ∧ s∣w ∧ ¬s∣c := by
    obtain ⟨he,sw'⟩ := mem_filter.mp hs
    have sp := pr s (mem_erase.mp he).2
    exact ⟨sp.1,sw',fun sc => sp.2 (dvd_mul_of_dvd_right sc (2^a))⟩
  have sup := cofactor_support hc ha5 pr hr seed eq
  have wa : w∣2^a+1 := seed ▸ dvd_mul_right w r
  have comp : orderOf (-2 : ZMod w) = Nat.lcm (f g) (T.lcm f) :=
    period_components ha wa sup tw
  have da := (period_dvd_iff ha).mpr wa
  have gpos : 0<g := Nat.gcd_pos_of_pos_left c wpos
  let : NeZero g := ⟨gpos.ne'⟩
  have gc : f g ≤ c := (show f g ≤ g by
    simpa only [ZMod.card] using (orderOf_le_card_univ (x:=(-2 : ZMod g)))).trans
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right w c))
  have gK : c ≤ K := le_max_left _ _
  by_cases second : ∃ s∈S, s≠r ∧ s∣w ∧ K<orderOf (-2 : ZMod s)
  · have lower₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have lower₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨s,hs,sr,sdiv,sK⟩ := second
    have rK : K<orderOf (-2 : ZMod r) := by omega
    rcases complement_period (pr p hp).1 p8 ha ha5 rp pe seed with same | ⟨q,j,qp,j0,dj,wd,aq,ord⟩
    · have actual : a = Nat.lcm (f g) (T.lcm f) := same.trans comp
      apply le_trans (b := V₁) _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      apply h₁ w r S
      · change 5≤Nat.lcm (f g) (T.lcm f) ∧ _
        rw [←actual]
        exact ⟨ha5,ha,hS4,sub,pr,eq⟩
      · exact hr
      · change w*r=2^(Nat.lcm (f g) (T.lcm f))+1
        rw [←actual]; exact seed
      · exact lt_of_le_of_lt lower₁ rK
      · exact ⟨s,hs,sr,sdiv,lt_of_le_of_lt lower₁ sK⟩
      · exact hp
      · exact p8
      · exact edge
    · have aw : a=q^j*q := by rw [←dj]; exact aq
      have ww : w=2^(q^j)+1 := wd.trans (by rw [dj])
      have st : s∈T := mem_filter.mpr ⟨mem_erase.mpr ⟨sr,hs⟩,sdiv⟩
      have sd : f s∣q^j := dj ▸ comp ▸ (Finset.dvd_lcm st).trans (Nat.dvd_lcm_right _ _)
      have dK : K<q^j := sK.trans_le (Nat.le_of_dvd (pow_pos qp.pos _) sd)
      have ppcomp : q^j=Nat.lcm (f g) (T.lcm f) := dj.symm.trans comp
      obtain ⟨t,ht,ot⟩ := prime_power_component qp j0 ((gc.trans gK).trans_lt dK) ppcomp
      obtain ⟨ter,td⟩ := mem_filter.mp ht
      obtain ⟨tr,ts⟩ := mem_erase.mp ter
      apply le_trans (b := V₂) _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      apply h₂ q j r S qp j0
      · rw [←aw]
        exact ⟨ha5,ha,hS4,sub,pr,eq⟩
      · exact hr
      · simpa [←aw,←ww] using seed
      · exact ord.trans aw
      · exact (max_le gK lower₂).trans_lt dK
      · exact ⟨t,ts,tr,ww ▸ td,ot⟩
      · exact hp
      · exact p8
      · exact edge
  · have gda : f g ∣ a := ((Nat.dvd_lcm_left _ _).trans (comp ▸ da))
    have incl {n : ℕ} (pos : 0<n) (bound : n≤K) : n∣L :=
      Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨pos,bound⟩)
    have dl : orderOf (-2 : ZMod w) ∣ L := by
      rw [comp]
      apply Nat.lcm_dvd (incl (Nat.pos_of_dvd_of_pos gda ha.pos) (gc.trans gK))
      apply Finset.lcm_dvd
      intro s hs
      obtain ⟨he,sw'⟩ := mem_filter.mp hs
      obtain ⟨ne,sm⟩ := mem_erase.mp he
      have sa := (period_dvd_iff ha).mpr (sw'.trans wa)
      exact incl (Nat.pos_of_dvd_of_pos sa ha.pos) (le_of_not_gt (fun h => second ⟨s,sm,ne,sw',h⟩))
    have adiv := index_dvd_period_sq (pr p hp).1 p8 ha ha5 rp pe seed
    have aL : a ∣ L^2 := adiv.trans (by simpa [pow_two] using Nat.mul_dvd_mul dl dl)
    have Lpos : 0<L := by
      apply Nat.pos_of_ne_zero
      intro zero
      obtain ⟨t,ht,te⟩ := Finset.lcm_eq_zero_iff.mp zero
      have start := (mem_Icc.mp ht).1
      change t=0 at te
      omega
    have ab : a ≤ L^2 := Nat.le_of_dvd (pow_pos Lpos _) aL
    have hsum : h ≤ ∑ t∈S,(1+t).factorization 2 :=
      Finset.single_le_sum (fun t (_ : t∈S) => Nat.zero_le ((1+t).factorization 2)) hp
    have hb : h≤L^2+1 := by omega
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- The two height bounds also follow from the original bound. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H2) :
    H1 ∧ H2 := by
  let admissible (c a : ℕ) (S : Finset ℕ) : Prop :=
    let b := 2^a*c
    let u := ∏ t∈b.primeFactors, (1+t^b.factorization t)
    5≤a ∧ Odd a ∧ 4≤S.card ∧ S⊆Icc 3 u ∧ (∀ t∈S, t.Prime ∧ ¬t ∣ b) ∧
      u*(∏ t∈S, (1+t)) = 2*b*∏ t∈S,t
  have bound (c : ℕ) (hc : Odd c) (pw : ∀ t∈c.primeFactors, 2≤c.factorization t)
      (card : 2≤c.primeFactors.card) (lo : 225≤c) :
      ∃ V, ∀ {w r a : ℕ} {S : Finset ℕ}, admissible c a S → r∈S → w*r=2^a+1 →
        ∀ p∈S, p%8=7 → 2*p∣r+1 → (1+p).factorization 2 ≤ V := by
    obtain ⟨V,estimate⟩ := parent c hc pw card lo
    refine ⟨V,?_⟩
    intro w r a S ok hr seed p hp p8 edge
    obtain ⟨ha5,ha,hS4,sub,pr,eq⟩ := ok
    have ledger := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.two_adic_exact_multi hc ha5 pr eq
    have lt : p<r := by
      have := Nat.le_of_dvd (Nat.succ_pos r) edge
      have := (pr p hp).1.two_le
      omega
    have p4 : p%4=3 := by omega
    exact estimate a S ha5 ha hS4 sub pr eq ledger p hp p4
      (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.fac2_ge_two_of_mod_four_eq_three p4)
      ⟨r,hr,lt,edge,seed ▸ dvd_mul_left r w⟩
  constructor
  · intro c hc pw card lo
    obtain ⟨V,hV⟩ := bound c hc pw card lo
    exact ⟨0,V,fun _ _ _ ok hr seed _ _ => hV ok hr seed⟩
  · intro c hc pw card lo
    obtain ⟨V,hV⟩ := bound c hc pw card lo
    exact ⟨0,V,fun _ _ _ _ _ _ ok hr seed _ _ _ => hV ok hr seed⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H2_R2
