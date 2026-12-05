import OMAReductions.R_Erdos470_erdos_470_parts_i_R2
import Mathlib

/-! For a deficient odd core m with sum of divisors s and deficit D, test
a fixed excess E using factor pairs x*y = s*(s+D) - D*E. Congruence tests
recover the two prospective primes. One successful pair gives the odd weird
number witness through the merged core-gap reduction. -/
namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1

def H1 : Prop :=
  ∀ s D x y p q E : ℤ, 0 < D → D*p = s+x → D*q = s+y →
    (x*y+D*E = s*(s+D) ↔ s*((p+1)*(q+1)) = (s+D)*(p*q)+E)

def H2 : Prop :=
  ∃ m D E x y : ℕ,
    let s := ∑ a ∈ m.divisors, a
    let p := (s+x)/D
    let q := (s+y)/D
    Odd m ∧ s+D=2*m ∧ 0<D ∧ 0<x ∧ x<y ∧
    x*y + D*E = s*(s+D) ∧ D ∣ s+x ∧ D ∣ s+y ∧
    p.Prime ∧ q.Prime ∧ 2 ≤ E ∧ E<p ∧ p<q ∧
    m.Coprime (p*q) ∧ (∀ S ⊆ m.divisors, ∑ d ∈ S, d ≠ E)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2.H2 := by
  rintro h ⟨m,D,E,x,y,hdata⟩
  let s := ∑ a ∈ m.divisors, a
  let p := (s+x)/D
  let q := (s+y)/D
  change Odd m ∧ s+D=2*m ∧ 0<D ∧ 0<x ∧ x<y ∧
    x*y + D*E = s*(s+D) ∧ D ∣ s+x ∧ D ∣ s+y ∧
    p.Prime ∧ q.Prime ∧ 2 ≤ E ∧ E<p ∧ p<q ∧ m.Coprime (p*q) ∧ _ at hdata
  obtain ⟨hm,hD,hpos,_,_,hxy,hdx,hdy,hp,hq,he,hep,hpq,hcop,hgap⟩ := hdata
  have dx : D*p=s+x := by simpa only [p, Nat.mul_comm D] using Nat.div_mul_cancel hdx
  have dy : D*q=s+y := by simpa only [q, Nat.mul_comm D] using Nat.div_mul_cancel hdy
  have balance : s*((p+1)*(q+1))=(s+D)*(p*q)+E := by
    exact_mod_cast (h s D x y p q E (by exact_mod_cast hpos)
      (by exact_mod_cast dx) (by exact_mod_cast dy)).mp (by exact_mod_cast hxy)
  have op : Odd p := hp.odd_of_ne_two (by omega)
  have oq : Odd q := hq.odd_of_ne_two (by omega)
  refine ⟨m,p*q,E,hm,op.mul oq,hcop,by omega,?_,?_,hgap⟩
  · change s*(∑ d ∈ (p*q).divisors, d) = 2*m*(p*q)+E
    rw [(Nat.coprime_primes hp hq |>.mpr hpq.ne).sum_divisors_mul, hp.sum_divisors, hq.sum_divisors]
    simpa only [hD, Nat.add_comm 1] using balance
  · intro r hr
    have hd := (Nat.mem_primeFactors.mp hr).2.1
    have hrprime := (Nat.mem_primeFactors.mp hr).1
    have hr2 := hrprime.two_le
    rcases hrprime.dvd_mul.mp hd with hp' | hq'
    · have eq := (Nat.dvd_prime hp).mp hp'
      rcases eq with eq | eq <;> omega
    · have eq := (Nat.dvd_prime hq).mp hq'
      rcases eq with eq | eq <;> omega

/- Search certificates for small excess. In a balanced odd two-prime
extension the excess is 2 modulo 4. In the two base families below, any
excess divisible by 3 below the threshold already has a divisor subsum. -/
theorem odd_balance_mod_four {m s p q E : ℕ} (hm : Odd m) (hp : Odd p) (hq : Odd q)
    (hbal : s*((p+1)*(q+1))=2*m*(p*q)+E) : E%4=2 := by
  obtain ⟨v,hv⟩ := hm.mul (hp.mul hq)
  obtain ⟨u,hu⟩ := hp
  obtain ⟨w,hw⟩ := hq
  have four : s*((p+1)*(q+1))=4*(s*(u+1)*(w+1)) := by rw [hu,hw]; ring
  have rhs : 2*m*(p*q)=4*v+2 := by rw [Nat.mul_assoc 2,hv]; omega
  omega

theorem odd_balance_mod_twelve {m s p q E : ℕ} (hm : Odd m) (hp : Odd p) (hq : Odd q)
    (hbal : s*((p+1)*(q+1))=2*m*(p*q)+E) (hm3 : 3 ∣ m) (hs3 : 3 ∣ s) : E%12=6 := by
  have mod4 := odd_balance_mod_four hm hp hq hbal
  obtain ⟨i,hi⟩ : 3 ∣ s*((p+1)*(q+1)) := hs3.mul_right _
  obtain ⟨j,hj⟩ : 3 ∣ 2*m*(p*q) := (hm3.mul_left 2).mul_right _
  omega

theorem add_divisor_to_interval {S : Finset ℕ} {L H d : ℕ}
    (rep : ∀ e, L≤e → e≤H → ∃ T ⊆ S, ∑ x ∈ T, x = e)
    (fresh : d ∉ S) (overlap : L+d ≤ H+1) :
    ∀ e, L≤e → e≤H+d → ∃ T ⊆ insert d S, ∑ x ∈ T, x = e := by
  intro e lo hi
  by_cases low : e≤H
  · obtain ⟨T,sub,total⟩ := rep e lo low
    exact ⟨T,sub.trans (Finset.subset_insert _ _),total⟩
  · obtain ⟨T,sub,total⟩ := rep (e-d) (by omega) (by omega)
    refine ⟨insert d T,Finset.insert_subset_insert _ sub,?_⟩
    rw [Finset.sum_insert (fun hd => fresh (sub hd)),total]
    omega

theorem initial_subsums :
    ∀ e : ℕ, 3≤e → e≤13 → ∃ T ⊆ ({1,3,5,7} : Finset ℕ), ∑ x ∈ T, x = e := by
  intro e lo hi
  interval_cases e
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{7},by decide,by decide⟩
  · exact ⟨{1,7},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{1,3,7},by decide,by decide⟩
  · exact ⟨{5,7},by decide,by decide⟩
  · exact ⟨{1,5,7},by decide,by decide⟩

theorem gap_bound_315 {m E : ℕ} (large : 0 < m) (base : 315 ∣ m) (modE : E%12=6)
    (gap : ∀ T ⊆ m.divisors, ∑ x ∈ T, x ≠ E) : 630 ≤ E := by
  by_contra! low
  have r0 := initial_subsums
  have r1 := add_divisor_to_interval (d:=9) r0 (by decide) (by decide)
  have r2 := add_divisor_to_interval (d:=15) r1 (by decide) (by decide)
  have r3 := add_divisor_to_interval (d:=21) r2 (by decide) (by decide)
  have r4 := add_divisor_to_interval (d:=35) r3 (by decide) (by decide)
  have r5 := add_divisor_to_interval (d:=45) r4 (by decide) (by decide)
  have r6 := add_divisor_to_interval (d:=63) r5 (by decide) (by decide)
  have r7 := add_divisor_to_interval (d:=105) r6 (by decide) (by decide)
  let S : Finset ℕ := insert 105 (insert 63 (insert 45 (insert 35 (insert 21 (insert 15 (insert 9 ({1,3,5,7})))))))
  have hrep : ∀ e, 3≤e → e≤306 → ∃ T⊆S, ∑ x ∈ T, x=e := r7
  have hdiv : S ⊆ m.divisors := by
    exact (show S ⊆ (315:ℕ).divisors by decide).trans (Nat.divisors_subset_of_dvd large.ne' base)
  by_cases h : E≤306
  · obtain ⟨T,sub,sum⟩ := hrep E (by omega) h
    exact gap T (sub.trans hdiv) sum
  · obtain ⟨T,sub,sum⟩ := hrep (E-315) (by omega) (by omega)
    have fresh : 315 ∉ T := fun h => (by decide : 315 ∉ S) (sub h)
    apply gap (insert 315 T) (Finset.insert_subset (Nat.mem_divisors.mpr ⟨base,large.ne'⟩) (sub.trans hdiv))
    rw [Finset.sum_insert fresh,sum]
    omega

theorem gap_bound_1155 {m E : ℕ} (large : 0 < m) (base : 1155 ∣ m) (modE : E%12=6)
    (gap : ∀ T ⊆ m.divisors, ∑ x ∈ T, x ≠ E) : 2310 ≤ E := by
  by_contra! low
  have r0 := initial_subsums
  have r1 := add_divisor_to_interval (d:=11) r0 (by decide) (by decide)
  have r2 := add_divisor_to_interval (d:=15) r1 (by decide) (by decide)
  have r3 := add_divisor_to_interval (d:=21) r2 (by decide) (by decide)
  have r4 := add_divisor_to_interval (d:=33) r3 (by decide) (by decide)
  have r5 := add_divisor_to_interval (d:=35) r4 (by decide) (by decide)
  have r6 := add_divisor_to_interval (d:=55) r5 (by decide) (by decide)
  have r7 := add_divisor_to_interval (d:=77) r6 (by decide) (by decide)
  have r8 := add_divisor_to_interval (d:=105) r7 (by decide) (by decide)
  have r9 := add_divisor_to_interval (d:=165) r8 (by decide) (by decide)
  have r10 := add_divisor_to_interval (d:=231) r9 (by decide) (by decide)
  have r11 := add_divisor_to_interval (d:=385) r10 (by decide) (by decide)
  let S : Finset ℕ := insert 385 (insert 231 (insert 165 (insert 105 (insert 77 (insert 55 (insert 35 (insert 33 (insert 21 (insert 15 (insert 11 ({1,3,5,7})))))))))))
  have hrep : ∀ e, 3≤e → e≤1146 → ∃ T⊆S, ∑ x ∈ T, x=e := r11
  have hdiv : S ⊆ m.divisors := by
    exact (show S ⊆ (1155:ℕ).divisors by decide).trans (Nat.divisors_subset_of_dvd large.ne' base)
  by_cases h : E≤1146
  · obtain ⟨T,sub,sum⟩ := hrep E (by omega) h
    exact gap T (sub.trans hdiv) sum
  · obtain ⟨T,sub,sum⟩ := hrep (E-1155) (by omega) (by omega)
    have fresh : 1155 ∉ T := fun h => (by decide : 1155 ∉ S) (sub h)
    apply gap (insert 1155 T) (Finset.insert_subset (Nat.mem_divisors.mpr ⟨base,large.ne'⟩) (sub.trans hdiv))
    rw [Finset.sum_insert fresh,sum]
    omega

theorem necessary_abundancy {s m p q E G : ℕ}
    (balance : s*((p+1)*(q+1))=2*m*(p*q)+E) (pos : 0<E) (gap : G≤E)
    (ep : E<p) (pq : p<q) :
    2*m*(G+1)^2 < s*(G+2)^2 := by
  have hp : (p+1)*(G+1) ≤ p*(G+2) := by nlinarith
  have hq : (q+1)*(G+1) ≤ q*(G+2) := by nlinarith
  have bound := Nat.mul_le_mul_left s (Nat.mul_le_mul hp hq)
  have lt : 2*m*(p*q) < s*((p+1)*(q+1)) := by omega
  have hl := Nat.mul_lt_mul_of_pos_right lt (show 0<(G+1)^2 by positivity)
  have final : (2*m*(G+1)^2)*(p*q)<(s*(G+2)^2)*(p*q) := by
    calc
      _ = (2*m*(p*q))*(G+1)^2 := by ring
      _ < _ := hl
      _ = s*((p+1)*(G+1)*((q+1)*(G+1))) := by ring
      _ ≤ _ := bound
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right final

/- The large-prime tails of two whole core families are semiperfect whenever
the two-prime balance holds with the required small positive excess. -/
theorem geometric_dominance (r a : ℕ) (hr : 1 ≤ r) :
    (∑ i ∈ Finset.range (a+1), r^i)*(r-1)+1 = r^a*r := by
  induction a with
  | zero => simpa only [Nat.zero_add, pow_zero, Nat.one_mul, Finset.sum_range_one] using
      (show r-1+1=r by omega)
  | succ a ih =>
    rw [Finset.sum_range_succ,add_mul]
    have h1 : r-1+1=r := by omega
    have h2 : r^(a+1)*(r-1)+r^(a+1)=r^(a+1)*r := by
      calc
        _ = r^(a+1)*((r-1)+1) := by ring
        _ = _ := by rw [h1]
    rw [← pow_succ] at ih
    omega

theorem represented_315_large_prime_power {r a p q E : ℕ} (prime : r.Prime) (large : 157 ≤ r)
    (oddP : Odd p) (oddQ : Odd q) (pos : 0 < E) (ep : E < p) (pq : p < q)
    (balance : (∑ d ∈ (315*r^a).divisors, d)*((p+1)*(q+1))=2*(315*r^a)*(p*q)+E) :
    ∃ T ⊆ (315*r^a).divisors, ∑ x ∈ T, x = E := by
  classical
  by_contra! gap
  let m := 315*r^a
  let s := ∑ d ∈ m.divisors, d
  have hd : 315 ∣ m := dvd_mul_right _ _
  have nonzero : 0 < m := by dsimp [m]; positivity
  have cop : Nat.Coprime 315 r := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd prime]
    intro h
    have hf : 315 = 3*(3*(5*7)) := by decide
    rw [hf] at h
    rcases prime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    rcases prime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    rcases prime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<5) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<7) h
      omega
  have sigma : ∑ d ∈ (315:ℕ).divisors, d = 624 := by decide +kernel
  have hs : s=624*(∑ i ∈ Finset.range (a+1),r^i) := by
    dsimp [s,m]
    rw [(cop.pow_right a).sum_divisors_mul,sigma,Nat.sum_divisors_prime_pow prime]
  have h3s : 3 ∣ s := hs ▸ (show 3 ∣ 624 by decide).mul_right _
  have hrOdd := prime.odd_of_ne_two (by omega)
  have hmOdd : Odd m := (by decide : Odd 315).mul (show Odd (r^a) from hrOdd.pow)
  have congr := odd_balance_mod_twelve hmOdd oddP oddQ balance
    ((by decide : 3 ∣ 315).trans hd) h3s
  have gate := gap_bound_315 nonzero hd congr gap
  have strict := necessary_abundancy balance pos gate ep pq
  change 2*m*(630+1)^2 < s*(630+2)^2 at strict
  have geo := geometric_dominance r a (by omega)
  have sbound : s*(r-1) ≤ 624*(r^a*r) := by
    rw [hs,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have numeric : (624*(630+2)^2)*r ≤ (2*315*(630+1)^2)*(r-1) := by omega
  have compare : s*(630+2)^2*(r-1) ≤ 2*m*(630+1)^2*(r-1) := calc
    _ = (s*(r-1))*(630+2)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right ((630+2)^2) sbound
    _ = ((624*(630+2)^2)*r)*r^a := by ring
    _ ≤ _ := Nat.mul_le_mul_right (r^a) numeric
    _ = _ := by dsimp [m]; ring
  exact (not_lt_of_ge compare) (Nat.mul_lt_mul_of_pos_right strict (by omega))

theorem represented_1155_large_prime_power {r a p q E : ℕ} (prime : r.Prime) (large : 577 ≤ r)
    (oddP : Odd p) (oddQ : Odd q) (pos : 0 < E) (ep : E < p) (pq : p < q)
    (balance : (∑ d ∈ (1155*r^a).divisors, d)*((p+1)*(q+1))=2*(1155*r^a)*(p*q)+E) :
    ∃ T ⊆ (1155*r^a).divisors, ∑ x ∈ T, x = E := by
  classical
  by_contra! gap
  let m := 1155*r^a
  let s := ∑ d ∈ m.divisors, d
  have hd : 1155 ∣ m := dvd_mul_right _ _
  have nonzero : 0 < m := by dsimp [m]; positivity
  have cop : Nat.Coprime 1155 r := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd prime]
    intro h
    have hf : 1155 = 3*(5*(7*11)) := by decide
    rw [hf] at h
    rcases prime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega
    rcases prime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<5) h
      omega
    rcases prime.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0<7) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<11) h
      omega
  have sigma : ∑ d ∈ (1155:ℕ).divisors, d = 2304 := by decide +kernel
  have hs : s=2304*(∑ i ∈ Finset.range (a+1),r^i) := by
    dsimp [s,m]
    rw [(cop.pow_right a).sum_divisors_mul,sigma,Nat.sum_divisors_prime_pow prime]
  have h3s : 3 ∣ s := hs ▸ (show 3 ∣ 2304 by decide).mul_right _
  have hrOdd := prime.odd_of_ne_two (by omega)
  have hmOdd : Odd m := (by decide : Odd 1155).mul (show Odd (r^a) from hrOdd.pow)
  have congr := odd_balance_mod_twelve hmOdd oddP oddQ balance
    ((by decide : 3 ∣ 1155).trans hd) h3s
  have gate := gap_bound_1155 nonzero hd congr gap
  have strict := necessary_abundancy balance pos gate ep pq
  change 2*m*(2310+1)^2 < s*(2310+2)^2 at strict
  have geo := geometric_dominance r a (by omega)
  have sbound : s*(r-1) ≤ 2304*(r^a*r) := by
    rw [hs,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have numeric : (2304*(2310+2)^2)*r ≤ (2*1155*(2310+1)^2)*(r-1) := by omega
  have compare : s*(2310+2)^2*(r-1) ≤ 2*m*(2310+1)^2*(r-1) := calc
    _ = (s*(r-1))*(2310+2)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right ((2310+2)^2) sbound
    _ = ((2304*(2310+2)^2)*r)*r^a := by ring
    _ ≤ _ := Nat.mul_le_mul_right (r^a) numeric
    _ = _ := by dsimp [m]; ring
  exact (not_lt_of_ge compare) (Nat.mul_lt_mul_of_pos_right strict (by omega))

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1
