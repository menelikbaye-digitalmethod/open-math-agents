import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

/-!
# Recurring odd divisors of escaping suppliers

A prime outside the fixed core can appear in just one shifted simple supplier.
If it divides an escaping shifted mark infinitely often, it belongs to the limit set
and has no successor there. It must therefore lie in the finite remainder of the rays.
Taking valuation budgets bounds all recurring odd divisors by one explicit common multiple.

The two exponent shapes come from @strantalis's parent reduction (PR #58349).
Separate the dyadic and mixed cases along subsequences. A mixed mark is a Fermat prime.
When a fixed d divides the Fermat index u, its shifted mark is divisible by
2^(2^d-1)+1. This bounds every recurring divisor of u. A smooth integer above
that bound would have a divisor in a fixed finite interval. Hence the largest
prime factor of the escaping Fermat indices tends to infinity.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
open Finset Filter Topology Classical

/-- The Fermat number itself is the product of the two escaping suppliers. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        (∀ m : ℕ, Odd m → (∃ᶠ n in atTop, m∣1+p n ∨ m∣1+r n) →
          m ∣ (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))))) →
    (∀ n, 2^(a n)+1=p n*r n ∧ ∃u : ℕ, a n=2^u) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- One supplier is a Fermat prime and its index has escaping prime factors. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        (∀ m : ℕ, Odd m → (∃ᶠ n in atTop, m∣1+p n ∨ m∣1+r n) →
          m ∣ (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))))) →
    ∀ v s : ℕ → ℕ,
    (∀ n, 2^(a n)+1=p n*r n ∧ (s n).Prime ∧ Odd (s n) ∧ a n=2^(v n)*s n ∧
      (2^(2^(v n))+1=p n ∨ 2^(2^(v n))+1=r n)) →
    (∀ K : ℕ, ∀ᶠ n in atTop, ∃ t ∈ (v n).primeFactors, K<t) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

section Proof

private theorem budget_total {a c U t : ℕ} {S : Finset ℕ} (hc : c≠0) (ht2 : t≠2)
    (good : ∀j∈S, j.Prime ∧ ¬j∣2^a*c)
    (bal : U*(∏j∈S,(1+j))=(2*(2^a*c))*(∏j∈S,j)) :
    U.factorization t+(∑j∈S,(1+j).factorization t) =
      c.factorization t + if t∈S then 1 else 0 := by
  classical
  have hS : (∏j∈S,j)≠0 := Finset.prod_ne_zero_iff.mpr (fun j hj => (good j hj).1.ne_zero)
  have h2 : (2^a:ℕ)≠0 := pow_ne_zero _ two_ne_zero
  have hb : 2^a*c≠0 := mul_ne_zero h2 hc
  have hR : (2*(2^a*c))*(∏j∈S,j)≠0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hS
  have hU : U≠0 := by rintro rfl; simp_all
  have hS' : (∏j∈S,(1+j))≠0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have es : (∏j∈S,j).factorization t = if t∈S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun j hj => (good j hj).1.ne_zero)]
    calc
      _ = ∑j∈S,(if t=j then 1 else 0) := Finset.sum_congr rfl (fun j hj => by
        rw [(good j hj).1.factorization,Finsupp.single_apply]; split_ifs <;> grind)
      _ = _ := by simp
  have vv := congrArg (fun b : ℕ => b.factorization t) bal
  change (U*(∏j∈S,(1+j))).factorization t = (2*(2^a*c)*(∏j∈S,j)).factorization t at vv
  rw [Nat.factorization_mul hU hS',Nat.factorization_mul (mul_ne_zero two_ne_zero hb) hS,
    Nat.factorization_mul two_ne_zero hb,Nat.factorization_mul h2 hc] at vv
  simpa [Nat.factorization_prod_apply (fun (j : ℕ) (_ : j∈S) => (show 1+j ≠ 0 by omega)),es,
    Nat.prime_two.factorization,Nat.prime_two.factorization_pow,Finsupp.single_apply,ht2.symm] using vv

private theorem unique_source {a c U t w : ℕ} {S : Finset ℕ} (hc : c≠0) (ht : t.Prime)
    (ht2 : t≠2) (htc : ¬t∣c) (hw : w∈S) (div : t∣1+w)
    (good : ∀j∈S, j.Prime ∧ ¬j∣2^a*c)
    (bal : U*(∏j∈S,(1+j))=(2*(2^a*c))*(∏j∈S,j)) :
    t∈S ∧ ∀z∈S, t∣1+z → z=w := by
  classical
  have vb := budget_total hc ht2 good bal
  rw [Nat.factorization_eq_zero_of_not_dvd htc,zero_add] at vb
  have wpos := ht.factorization_pos_of_dvd (by omega : 1+w≠0) div
  have wle := Finset.single_le_sum (f:=fun j : ℕ => (1+j).factorization t) (fun j _ => Nat.zero_le _) hw
  have htS : t∈S := by by_contra hn; rw [if_neg hn] at vb; omega
  refine ⟨htS,?_⟩
  intro z hz dz
  by_contra ne
  have hne : w≠z := fun eq => ne eq.symm
  have both : ({w,z}:Finset ℕ) ⊆ S := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hw
    · simpa [Finset.mem_singleton.mp hj] using hz
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => (1+j).factorization t)
    both (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at hsum
  have zp := ht.factorization_pos_of_dvd (by omega : 1+z≠0) dz
  rw [if_pos htS] at vb
  omega

/-- A recurring prime divisor of escaping shifts must lie in the fixed core or in
the finite part of the limiting set. A stable successor would spend the prime twice. -/
private theorem recurring_prime {a U w : ℕ → ℕ} {S : ℕ → Finset ℕ} {c t : ℕ} {L : Set ℕ}
    {D I : Finset ℕ} {Q e : ℕ → ℕ → ℕ} (hc : c≠0) (ht : t.Prime) (ht2 : t≠2)
    (sample : ∀n, w n ∈ S n ∧ (∀j∈S n, j.Prime ∧ ¬j ∣ 2^(a n)*c) ∧
      U n*(∏j∈S n,(1+j))=(2*(2^(a n)*c))*(∏j∈S n,j))
    (stable : ∀j, ∀ᶠ n in atTop, j∈S n ↔ j∈L)
    (rays : L = (D : Set ℕ) ∪ {z | ∃i∈I,z∈Set.range (Q i)})
    (edge : ∀i∈I,∀m, Q i (m+1)+1=2^(e i m)*Q i m)
    (escape : Tendsto w atTop atTop) (hit : ∃ᶠ n in atTop,t∣1+w n) :
    t∣c ∨ t∈D := by
  classical
  by_cases htc : t∣c
  · exact Or.inl htc
  right
  have unique (n : ℕ) (h : t∣1+w n) := unique_source hc ht ht2 htc (sample n).1 h (sample n).2.1 (sample n).2.2
  obtain ⟨n,hd,hn⟩ := (hit.and_eventually (stable t)).exists
  have hl := hn.mp (unique n hd).1
  rw [rays] at hl
  rcases hl with h|⟨i,hi,m,hm⟩
  · exact h
  · let z := Q i (m+1)
    have hz : z∈L := by rw [rays]; exact Or.inr ⟨i,hi,m+1,rfl⟩
    have hd : t∣1+z := by rw [add_comm,show z+1=2^(e i m)*Q i m from edge i hi m,hm]; exact dvd_mul_left _ _
    have hzS : ∀ᶠ n in atTop,z∈S n := (stable z).mono fun n h => h.mpr hz
    obtain ⟨j,hj,inj,lt⟩ := (hit.and_eventually (hzS.and (escape.eventually_gt_atTop z))).exists
    exact False.elim ((Nat.ne_of_lt lt) ((unique j hj).2 z inj hd))

private lemma envelope_pos (c : ℕ) (D : Finset ℕ) : 0 < (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))) :=
  Finset.prod_pos fun _ ht => Nat.pow_pos (Finset.mem_filter.mp ht).2.pos

section Samples
variable {a U w : ℕ → ℕ} {S : ℕ → Finset ℕ} {c : ℕ} {L : Set ℕ}
    {D I : Finset ℕ} {Q e : ℕ → ℕ → ℕ} (hc : c≠0)
    (sample : ∀n, w n ∈ S n ∧ (∀j∈S n, j.Prime ∧ ¬j ∣ 2^(a n)*c) ∧
      U n*(∏j∈S n,(1+j))=(2*(2^(a n)*c))*(∏j∈S n,j))
    (stable : ∀j, ∀ᶠ n in atTop, j∈S n ↔ j∈L)
    (rays : L = (D : Set ℕ) ∪ {z | ∃i∈I,z∈Set.range (Q i)})
    (edge : ∀i∈I,∀m, Q i (m+1)+1=2^(e i m)*Q i m)
    (escape : Tendsto w atTop atTop)
include hc sample stable rays edge escape

/-- Every fixed odd recurrent divisor divides one and the same positive integer. -/
private theorem recurring_divisor {m : ℕ} (hm : Odd m) (hit : ∃ᶠ n in atTop,m∣1+w n) : m∣(∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))) := by
  classical
  let T := (c.primeFactors ∪ D).filter Nat.Prime
  have sub : m.primeFactors ⊆ T := by
    intro t ht
    obtain ⟨hp,dm,_⟩ := Nat.mem_primeFactors.mp ht
    have h2 : t≠2 := by rintro rfl; obtain ⟨z,hz⟩ := hm; omega
    have rh := recurring_prime hc hp h2 sample stable rays edge escape (hit.mono fun n hn => dm.trans hn)
    have hs : t∈c.primeFactors ∨ t∈D := rh.imp_left fun td => Nat.mem_primeFactors.mpr ⟨hp,td,hc⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hs,hp⟩
  obtain ⟨n,hn⟩ := hit.exists
  have bound (t : ℕ) (ht : t∈m.primeFactors) : m.factorization t ≤ max 1 (c.factorization t) := by
    obtain ⟨hp,dm,_⟩ := Nat.mem_primeFactors.mp ht
    have h2 : t≠2 := by rintro rfl; obtain ⟨z,hz⟩ := hm; omega
    have b := budget_total hc h2 (sample n).2.1 (sample n).2.2
    have wle := Finset.single_le_sum (f:=fun j : ℕ => (1+j).factorization t)
      (fun _ _ => Nat.zero_le _) (sample n).1
    have cap : c.factorization t + (if t∈S n then 1 else 0) ≤ max 1 (c.factorization t) := by
      by_cases htS : t∈S n
      · have nc : ¬t∣c := fun z => ((sample n).2.1 t htS).2 (z.trans (dvd_mul_left _ _))
        simp [htS,Nat.factorization_eq_zero_of_not_dvd nc]
      · simp [htS]
    have v := (Nat.factorization_le_iff_dvd hm.pos.ne' (by omega : 1+w n≠0)).mpr hn t
    omega
  calc
    m = ∏t∈m.primeFactors,t^(m.factorization t) := Nat.prod_primeFactors_pow_factorization hm.pos.ne'
    _ ∣ ∏t∈m.primeFactors,t^(max 1 (c.factorization t)) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun t ht => pow_dvd_pow t (bound t ht))
    _ ∣ (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))) := Finset.prod_dvd_prod_of_subset _ _ _ sub

omit hc sample stable rays edge escape in
private theorem fermat_shift_dvd {d u : ℕ} (hu : 0<u) (hdu : d∣u) :
    (2^(2^d-1)+1:ℕ)∣1+(2^(2^u)+1) := by
  obtain ⟨j,hj⟩ := Nat.pow_sub_one_dvd_pow_sub_one (x:=2) hdu
  have he : Odd (2^u-1:ℕ) := by
    obtain ⟨s,hs⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero hu.ne'
    have := Nat.two_pow_pos u
    exact ⟨s-1,by omega⟩
  have hje : Odd j := (Nat.odd_mul.mp (hj ▸ he)).2
  have hdiv := hje.nat_add_dvd_pow_add_pow (2^(2^d-1)) 1
  simp only [one_pow,←pow_mul,←hj] at hdiv
  have pos := Nat.two_pow_pos u
  have repr : (1+(2^(2^u)+1):ℕ)=2*(2^(2^u-1)+1) := by
    calc
      _ = 1+(2^(2^u-1+1)+1) := by rw [Nat.sub_add_cancel pos]
      _ = _ := by rw [pow_succ]; ring
  exact repr ▸ hdiv.trans (dvd_mul_left _ _)

/-- A recurrent fixed divisor of a Fermat index has a bound independent of the index. -/
private theorem bounded_recurrent_indices {v : ℕ → ℕ} {d : ℕ}
    (hit : ∃ᶠ n in atTop, d∣v n ∧ 0<v n ∧ w n=2^(2^(v n))+1) : d ≤ (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))) := by
  by_cases hd : d=0
  · simp [hd]
  have dpos : 0<d := Nat.pos_of_ne_zero hd
  have o : Odd (2^(2^d-1)+1:ℕ) := by
    have exp : 2^d-1 ≠ 0 := by have := Nat.one_lt_two_pow dpos.ne'; omega
    have he := (even_two : Even (2:ℕ)).pow_of_ne_zero exp
    exact he.add_one
  have div := recurring_divisor hc sample stable rays edge escape o (hit.mono fun n hn => by
    rw [hn.2.2]; exact fermat_shift_dvd hn.2.1 hn.1)
  have h1 := Nat.lt_two_pow_self (n:=d)
  have h2 := Nat.lt_two_pow_self (n:=2^d-1)
  exact (show d≤2^(2^d-1)+1 by omega).trans (Nat.le_of_dvd (envelope_pos c D) div)

omit hc sample stable rays edge escape in
private theorem medium_divisor {B K : ℕ} (hB : 0<B) (n : ℕ) (hn : B<n)
    (smooth : ∀t∈n.primeFactors,t≤K) : ∃d, d∣n ∧ B<d ∧ d≤B*K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp := Nat.minFac_prime (by omega : n≠1)
    obtain ⟨m,hm⟩ := Nat.minFac_dvd n
    have hh := hp.two_le
    have pos : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hm; omega
    have lt : m < n := by nlinarith
    have md : m∣n := by rw [hm]; exact dvd_mul_left _ _
    by_cases big : B < m
    · obtain ⟨d,hd,lo,hi⟩ := ih m lt big (fun t ht =>
        smooth t (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ht,
          (Nat.dvd_of_mem_primeFactors ht).trans md,by omega⟩))
      exact ⟨d,hd.trans md,lo,hi⟩
    · have pk := smooth n.minFac (Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd _,by omega⟩)
      exact ⟨n,dvd_rfl,hn,by calc
        n = m*n.minFac := hm.trans (Nat.mul_comm _ _)
        _ ≤ B*K := Nat.mul_le_mul (by omega) pk⟩

/-- On a mixed-exponent subsequence with an escaping Fermat mark, the largest prime
factor of its index tends to infinity. -/
private theorem escaping_index_primes {v : ℕ → ℕ} (fermat : ∀ᶠ n in atTop,w n=2^(2^(v n))+1) (K : ℕ) :
    ∀ᶠ n in atTop, ∃t∈(v n).primeFactors, K<t := by
  classical
  let C := (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t)))
  have cpos : 0<C := envelope_pos _ _
  have large : ∀ᶠ n in atTop,C<v n := by
    filter_upwards [escape.eventually_gt_atTop (2^(2^C)+1),fermat] with n hn hf
    by_contra! hv
    have e := Nat.pow_le_pow_right (by decide : 0<2) hv
    have p := Nat.pow_le_pow_right (by decide : 0<2) e
    omega
  have avoid : ∀ᶠ n in atTop, ∀d∈Finset.Ioc C (C*K), ¬d∣v n := by
    apply (eventually_all_finset _).2
    intro d hd
    by_contra h
    have freq : ∃ᶠ n in atTop,d∣v n := by simpa [Filter.Frequently] using h
    have pos : ∀ᶠ n in atTop,0<v n := large.mono fun n hn => cpos.trans hn
    have hle := bounded_recurrent_indices hc sample stable rays edge escape (freq.and_eventually (pos.and fermat))
    exact (Finset.mem_Ioc.mp hd).1.not_ge hle
  filter_upwards [large,avoid] with n hn ha
  by_contra! smooth
  obtain ⟨d,hd,lo,hi⟩ := medium_divisor cpos (v n) hn smooth
  exact ha d (Finset.mem_Ioc.mpr ⟨lo,hi⟩) hd

end Samples


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1.H2 := by
  intro pure mixed c a S p r L co kernel sample stable gain deficit rays shape escape
  classical
  obtain ⟨I,D,Q,e,card,desc,out,dis,edge⟩ := rays
  have links (i : ℕ) (hi : i∈I) (m : ℕ) := (edge i hi m).2
  let σ (b : ℕ) := ∏q∈b.primeFactors,(1+q^b.factorization q)
  have sam (f w : ℕ → ℕ) (mark : ∀n,w n=p (f n) ∨ w n=r (f n)) (n : ℕ) :
      w n ∈ S (f n) ∧ (∀j∈S (f n),j.Prime ∧ ¬j∣2^(a (f n))*c) ∧
      σ (2^(a (f n))*c)*(∏j∈S (f n),(1+j))=(2*(2^(a (f n))*c))*(∏j∈S (f n),j) := by
    have h := sample (f n)
    refine ⟨?_,h.2.2.2.1,h.2.2.2.2.1⟩
    rcases mark n with hmark|hmark
    · exact hmark ▸ h.2.2.2.2.2.1
    · exact hmark ▸ h.2.2.2.2.2.2.1
  have stab (f : ℕ → ℕ) (hf : StrictMono f) (j : ℕ) :
      ∀ᶠ n in atTop, j∈S (f n) ↔ j∈L := hf.tendsto_atTop.eventually (stable j)
  have growth (f w : ℕ → ℕ) (hf : StrictMono f) (mark : ∀n,w n=p (f n) ∨ w n=r (f n)) :
      Tendsto w atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [(escape.comp hf.tendsto_atTop).eventually_ge_atTop K] with n hn
    change K ≤ min (p (f n)) (r (f n)) at hn
    rcases mark n with h|h
    · exact h ▸ hn.trans (min_le_left _ _)
    · exact h ▸ hn.trans (min_le_right _ _)
  have limit_divisors (f : ℕ → ℕ) (hf : StrictMono f) (m : ℕ) (hm : Odd m)
      (hdiv : ∃ᶠ n in atTop,m∣1+p (f n) ∨ m∣1+r (f n)) :
      m ∣ (∏ t ∈ (c.primeFactors ∪ D).filter Nat.Prime, t^(max 1 (c.factorization t))) := by
    rcases frequently_or_distrib.mp hdiv with hp|hr
    · have mark (n : ℕ) : p (f n)=p (f n) ∨ p (f n)=r (f n) := Or.inl rfl
      exact recurring_divisor co.pos.ne' (sam f (p ∘ f) mark) (stab f hf) desc links
        (growth f (p ∘ f) hf mark) hm hp
    · have mark (n : ℕ) : r (f n)=p (f n) ∨ r (f n)=r (f n) := Or.inr rfl
      exact recurring_divisor co.pos.ne' (sam f (r ∘ f) mark) (stab f hf) desc links
        (growth f (r ∘ f) hf mark) hm hr
  have alternatives : ∃ᶠ n in atTop, (∃ u : ℕ, a n=2^u) ∨ ∃ u s : ℕ, s.Prime ∧ Odd s ∧ a n=2^u*s ∧ (2^(2^u)+1=p n ∨ 2^(2^u)+1=r n) :=
    (Eventually.of_forall (fun n => (shape n).2)).frequently
  rcases frequently_or_distrib.mp alternatives with pow|mix
  · obtain ⟨f,hf,ok⟩ := extraction_of_frequently_atTop pow
    exact pure c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) (stab f hf)
      gain deficit ⟨I,D,Q,e,card,desc,out,dis,edge,limit_divisors f hf⟩
      (fun n => ⟨(shape _).1,ok n⟩) (escape.comp hf.tendsto_atTop)
  · obtain ⟨f,hf,ok⟩ := extraction_of_frequently_atTop mix
    choose v s prime odd av mark using ok
    let w (n : ℕ) := 2^(2^(v n))+1
    exact mixed c (a ∘ f) (S ∘ f) (p ∘ f) (r ∘ f) L co kernel (fun n => sample _) (stab f hf)
      gain deficit ⟨I,D,Q,e,card,desc,out,dis,edge,limit_divisors f hf⟩ v s
      (fun n => ⟨(shape _).1,prime n,odd n,av n,mark n⟩)
      (escaping_index_primes co.pos.ne' (sam f w mark) (stab f hf) desc links (growth f w hf mark)
        (Eventually.of_forall (fun _ => rfl)))
      (escape.comp hf.tendsto_atTop)

end Proof
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1
