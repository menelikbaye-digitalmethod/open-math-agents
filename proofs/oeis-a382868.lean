import OMAStatements.S_oeis_a382868
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! # The EKG variant with priority for newly introduced prime factors -/
namespace Conjectures.GreedyPrimeSteps
open Finset Filter
noncomputable section

export OMA.S_oeis_a382868 (newPrime allowed candidate pick state a)

theorem a_zero : a 0 = 1 := rfl
theorem a_one : a 1 = 2 := rfl

private theorem exists_allowed (y : ℕ) {x : ℕ} (hx : 1<x) : ∃ p, allowed y x p := by
  classical
  by_cases h : ∃ q, newPrime y x q
  · have hp := Nat.find_spec h
    exact ⟨_,hp.1,hp.2.1,fun q hq => ⟨hp,Nat.find_min' h hq⟩⟩
  · exact ⟨x.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,fun q hq => (h ⟨q,hq⟩).elim⟩

private theorem exists_candidate (s : Finset ℕ) (y : ℕ) {x : ℕ} (hx : 1<x) :
    ∃ m, candidate s y x m := by
  obtain ⟨p,hp⟩ := exists_allowed y hx
  let K := s.sup id + 2
  have hK : 1<K := by dsimp [K]; omega
  have hmul : K ≤ K*p := Nat.le_mul_of_pos_right K hp.1.pos
  refine ⟨K*p,by omega,?_,p,hp,dvd_mul_left p K⟩
  intro hm
  have hb : K*p ≤ s.sup id := Finset.le_sup (f:=id) hm
  change s.sup id + 2 ≤ K*p at hmul
  omega

private theorem pick_spec (s : Finset ℕ) (y : ℕ) {x : ℕ} (hx : 1<x) :
    candidate s y x (pick s y x) ∧ ∀ m, candidate s y x m → pick s y x ≤ m := by
  classical
  have ex := exists_candidate s y hx
  rw [pick,dif_pos ex]
  exact ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩

private theorem last_big (n : ℕ) : 1 < (state n).2.2 := by
  induction n with
  | zero => decide
  | succ n ih => exact (pick_spec _ _ ih).1.1

theorem big (n : ℕ) : 1 < a (n+1) := last_big n

private theorem previous (n : ℕ) : (state n).2.1 = a n := by cases n <;> rfl

theorem used {n m : ℕ} : m ∈ (state n).1 ↔ ∃ i, i < n+2 ∧ a i=m := by
  induction n with
  | zero =>
    change m ∈ ({1,2} : Finset ℕ) ↔ _
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      have : i=0 ∨ i=1 := by omega
      rcases this with rfl|rfl <;> decide
  | succ n ih =>
    change m ∈ insert (a (n+2)) (state n).1 ↔ _
    rw [mem_insert,ih]
    constructor
    · rintro (rfl|⟨i,hi,e⟩)
      · exact ⟨_,by omega,rfl⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases e : i=n+2
      · exact Or.inl (congrArg a e)
      · exact Or.inr ⟨i,by omega,rfl⟩

theorem step (n : ℕ) : candidate (state n).1 (a n) (a (n+1)) (a (n+2)) ∧
    ∀ m, candidate (state n).1 (a n) (a (n+1)) m → a (n+2) ≤ m := by
  have h := pick_spec (state n).1 (state n).2.1 (last_big n)
  have e : a (n+2) = pick (state n).1 (a n) (a (n+1)) := by
    change pick (state n).1 (state n).2.1 _ = _
    rw [previous]
    rfl
  rw [e,← previous n]
  exact h

theorem fresh {i j : ℕ} (h : i<j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have : i=0 := by omega
      subst i
      decide
    | succ j => exact fun e => (step j).1.2.1 (used.mpr ⟨i,h,e⟩)

theorem injective : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (fresh h e).elim
  · exact h
  · exact (fresh h e.symm).elim

theorem escapes (m : ℕ) : ∃ N, ∀ i ≥ N, m < a i :=
  eventually_atTop.mp (injective.nat_tendsto_atTop.eventually_gt_atTop m)

def pivot (n : ℕ) := Classical.choose (step n).1.2.2

theorem pivot_allowed (n : ℕ) : allowed (a n) (a (n+1)) (pivot n) :=
  (Classical.choose_spec (step n).1.2.2).1

theorem pivot_dvd (n : ℕ) : pivot n ∣ a (n+2) :=
  (Classical.choose_spec (step n).1.2.2).2

theorem least {n m p : ℕ} (hp : allowed (a n) (a (n+1)) p) (hm : 1<m)
    (hd : p∣m) (hu : ∀ i<n+2, a i≠m) : a (n+2) ≤ m :=
  (step n).2 m ⟨hm,fun h => by obtain ⟨i,hi,e⟩ := used.mp h; exact hu i hi e,p,hp,hd⟩

end
end Conjectures.GreedyPrimeSteps

/-! # The first multiple of a new prime and the two following terms -/
namespace Conjectures.GreedyPrimeSteps
open Finset Filter

def firstAt (q k : ℕ) : Prop := q ∣ a k ∧ ∀ i<k, ¬q ∣ a i

private theorem arbitrary_prime (B : ℕ) : ∃ q, q.Prime ∧ B < q ∧ ∃ i, q ∣ a i := by
  by_contra! h
  obtain ⟨q,hB,hq⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨N,hN⟩ := escapes (B*q)
  let r := pivot N
  have hr := pivot_allowed N
  have hrB : r ≤ B := by
    by_contra! hrB
    exact h r hr.1 hrB (N+1) hr.2.1
  have hlarge : 1 < r*q := lt_of_lt_of_le hr.1.one_lt (Nat.le_mul_of_pos_right _ hq.pos)
  have bound := least hr hlarge (dvd_mul_right r q) (fun i _ e =>
    h q hq (by omega) i (e ▸ dvd_mul_left q r))
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right q hrB))) (hN (N+2) (by omega))

theorem late_first (N : ℕ) : ∃ q n, q.Prime ∧ 2<q ∧ N ≤ n ∧ firstAt q (n+2) := by
  classical
  let S := (range (N+2)).image a
  obtain ⟨q,hq,hbig,ex⟩ := arbitrary_prime (S.sup id + 2)
  let j := Nat.find ex
  have hj : firstAt q j := ⟨Nat.find_spec ex,fun i hi => Nat.find_min ex hi⟩
  have hN : N+2 ≤ j := by
    by_contra! h
    have mem : a j ∈ S := mem_image.mpr ⟨j,mem_range.mpr h,rfl⟩
    have le : a j ≤ S.sup id := Finset.le_sup (f:=id) mem
    have pos : 0 < a j := by cases j with
      | zero => decide
      | succ k => exact (big k).le
    have := Nat.le_of_dvd pos hj.1
    omega
  refine ⟨q,j-2,hq,by omega,by omega,?_⟩
  convert hj using 1 <;> omega

theorem arrival_product {q n : ℕ} (hq : q.Prime) (hf : firstAt q (n+2)) :
    a (n+2) = pivot n * q := by
  have hr := pivot_allowed n
  have hne : pivot n ≠ q := fun e => hf.2 (n+1) (by omega) (e ▸ hr.2.1)
  have hd := Nat.Prime.dvd_mul_of_dvd_ne hne hr.1 hq
    (pivot_dvd n) hf.1
  have hb := least hr (lt_of_lt_of_le hr.1.one_lt (Nat.le_mul_of_pos_right _ hq.pos))
    (dvd_mul_right (pivot n) q) (fun i hi e => hf.2 i hi (e ▸ dvd_mul_left q _))
  exact le_antisymm hb (Nat.le_of_dvd (Nat.zero_lt_of_lt (big (n+1))) hd)

theorem unique_new {r q y : ℕ} (hr : r.Prime) (hq : q.Prime) (hry : r ∣ y) (hqy : ¬q ∣ y) :
    ∀ p, allowed y (r*q) p ↔ p=q := by
  have eq : ∀ p, newPrime y (r*q) p → p=q := by
    rintro p ⟨hp,hd,hn⟩
    rcases hp.dvd_mul.mp hd with h|h
    · exact (hn (h.trans hry)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h
  have hnew : newPrime y (r*q) q := ⟨hq,dvd_mul_left _ _,hqy⟩
  intro p
  constructor
  · exact fun h => eq _ (h.2.2 q hnew).1
  · rintro rfl
    exact ⟨hq,dvd_mul_left _ _,fun z hz => ⟨hnew,(eq z hz).ge⟩⟩

theorem arrival_prime {q n : ℕ} (hq : q.Prime) (hf : firstAt q (n+2)) :
    a (n+3)=q := by
  have hp := arrival_product hq hf
  have hr := pivot_allowed n
  have un := unique_new hr.1 hq hr.2.1 (hf.2 (n+1) (by omega))
  rw [← hp] at un
  have ep := (un _).mp (pivot_allowed (n+1))
  have hd := pivot_dvd (n+1)
  rw [ep] at hd
  have hb := least ((un q).mpr rfl) hq.one_lt dvd_rfl (by
    intro i hi e
    by_cases he : i=n+2
    · rw [he,hp] at e
      have hg := Nat.mul_lt_mul_of_pos_right hr.1.one_lt hq.pos
      simpa [e] using hg
    · exact hf.2 i (by omega) (e ▸ dvd_rfl))
  exact le_antisymm hb (Nat.le_of_dvd (Nat.zero_lt_of_lt (big (n+2))) hd)

theorem earlier_prime_factor {q n p : ℕ} (hq : q.Prime) (hf : firstAt q (n+2))
    (hp : p.Prime) (hlt : p<q) : ∃ i<n+2, p ∣ a i := by
  by_contra! none
  have hr := pivot_allowed n
  have bound := least hr (lt_of_lt_of_le hr.1.one_lt (Nat.le_mul_of_pos_right _ hp.pos))
    (dvd_mul_right (pivot n) p) (fun i hi e => none i hi (e ▸ dvd_mul_left p _))
  rw [arrival_product hq hf] at bound
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hlt hr.1.pos)) bound

end Conjectures.GreedyPrimeSteps

/-! # The prime 2 is selected arbitrarily late -/
namespace Conjectures.GreedyPrimeSteps

private theorem second_multiple {q n : ℕ} (hq : q.Prime) (hf : firstAt q (n+2))
    (hr : pivot n ≠ 2) : a (n+4)=2*q := by
  have ha := arrival_product hq hf
  have hq' := arrival_prime hq hf
  have hallowed := pivot_allowed (n+2)
  have hpd := hallowed.2.1
  change pivot (n+2) ∣ a (n+3) at hpd
  rw [hq'] at hpd
  have ep := (Nat.prime_dvd_prime_iff_eq hallowed.1 hq).mp hpd
  rw [ep] at hallowed
  have h2 : 1<2*q := by have := hq.one_lt; omega
  have upper := least hallowed h2 (dvd_mul_left q 2) (by
    intro i hi e
    rcases lt_or_ge i (n+2) with h|h
    · exact hf.2 i h (e ▸ dvd_mul_left q 2)
    · have dis : i=n+2 ∨ i=n+3 := by omega
      rcases dis with rfl|rfl
      · rw [ha] at e
        exact hr (Nat.eq_of_mul_eq_mul_right hq.pos e)
      · rw [hq'] at e
        have := hq.pos
        omega)
  have hd := pivot_dvd (n+2)
  rw [ep] at hd
  obtain ⟨k,hk⟩ := hd
  change a (n+4)=q*k at hk
  have hn : k≠1 := by
    intro e
    rw [e,mul_one,← hq'] at hk
    exact fresh (show n+3<n+4 by omega) hk.symm
  have hpos : 0<k := by
    by_contra! hz
    have e : k=0 := by omega
    rw [e,mul_zero] at hk
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt (big (n+3)))) hk
  exact le_antisymm upper (by rw [hk,mul_comm 2 q]; exact Nat.mul_le_mul_left q (by omega))

theorem frequent_two (N : ℕ) : ∃ t ≥ N, pivot t=2 := by
  obtain ⟨q,n,hq,hq2,hn,hf⟩ := late_first N
  by_cases e : pivot n=2
  · exact ⟨n,hn,e⟩
  have hq' := arrival_prime hq hf
  have h2q := second_multiple hq hf e
  have hnq : ¬2 ∣ q := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    omega
  have un := unique_new hq Nat.prime_two (dvd_refl q) hnq
  rw [mul_comm q 2,← h2q,← hq'] at un
  exact ⟨n+3,by omega,(un _).mp (pivot_allowed (n+3))⟩

theorem even_occurs {m : ℕ} (hm : 0<m) (hd : 2 ∣ m) : ∃ i, a i=m := by
  by_contra! none
  have hm1 : 1<m := by obtain ⟨j,e⟩ := hd; omega
  obtain ⟨N,hN⟩ := escapes m
  obtain ⟨t,ht,he⟩ := frequent_two N
  have hp := pivot_allowed t
  rw [he] at hp
  exact (Nat.not_le_of_lt (hN (t+2) (by omega))) (least hp hm1 hd (fun i _ => none i))

end Conjectures.GreedyPrimeSteps

/-! # Every positive multiple of each prime occurs -/
namespace Conjectures.GreedyPrimeSteps
open Finset

private theorem prime_divisor {r p k : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hd : r ∣ 2*p^k) : r=2 ∨ r=p := by
  rcases hr.dvd_mul.mp hd with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))

private theorem late_even_power {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n ≥ N, ∃ k, 0<k ∧ a (n+2)=2*p^k := by
  let S := (range (N+2)).image a
  let k := S.sup id+1
  have hk : 0<k := Nat.succ_pos _
  have hlarge : k<p^k := Nat.lt_pow_self hp.one_lt
  have hp0 := hp.pos
  obtain ⟨i,hi⟩ := even_occurs (m:=2*p^k) (by positivity) (dvd_mul_right 2 _)
  have hlate : N+2 ≤ i := by
    by_contra! he
    have hm : a i ∈ S := mem_image.mpr ⟨i,mem_range.mpr he,rfl⟩
    have hsup : a i ≤ S.sup id := Finset.le_sup (f:=id) hm
    change S.sup id + 1 < p^k at hlarge
    omega
  refine ⟨i-2,by omega,k,hk,?_⟩
  simpa only [Nat.sub_add_cancel (show 2≤i by omega)] using hi

theorem multiple_occurs {p m : ℕ} (hp : p.Prime) (hm : 1<m) (hd : p∣m) :
    ∃ i, a i=m := by
  by_contra! absent
  obtain ⟨N,hN⟩ := escapes m
  obtain ⟨n,hn,k,hk,he⟩ := late_even_power hp N
  have hnp : pivot n ≠ p := by
    intro e
    have ha := pivot_allowed n
    rw [e] at ha
    exact (Nat.not_le_of_lt (hN (n+2) (by omega))) (least ha hm hd (fun i _ => absent i))
  have hpiv := pivot_dvd n
  rw [he] at hpiv
  have htwo := (prime_divisor (pivot_allowed n).1 hp hpiv).resolve_right hnp
  have prev := (pivot_allowed n).2.1
  rw [htwo] at prev
  have hpow : p ∣ p^k := dvd_pow_self p (by omega)
  have hcurr : p ∣ a (n+2) := he ▸ hpow.trans (dvd_mul_left _ _)
  have ha : allowed (a (n+1)) (a (n+2)) p := by
    refine ⟨hp,hcurr,?_⟩
    intro r hr
    have hrd := hr.2.1
    rw [he] at hrd
    rcases prime_divisor hr.1 hp hrd with rfl|rfl
    · exact (hr.2.2 prev).elim
    · exact ⟨hr,le_rfl⟩
  exact (Nat.not_le_of_lt (hN (n+3) (by omega))) (least ha hm hd (fun i _ => absent i))

theorem covers {m : ℕ} (hm : 0<m) : ∃ i, a i=m := by
  by_cases e : m=1
  · exact ⟨0,e.symm⟩
  · exact multiple_occurs (Nat.minFac_prime e) (by omega) (Nat.minFac_dvd _)

end Conjectures.GreedyPrimeSteps

/-! # The greedy permutation A382868 has its primes in increasing order -/
namespace Conjectures.GreedyPrimeSteps
open Finset

private theorem first_index {q : ℕ} (hq : q.Prime) (h2 : 2<q) {j : ℕ} (hj : q∣a j) :
    ∃ n, n+2 ≤ j ∧ firstAt q (n+2) := by
  classical
  have ex : ∃ i, q ∣ a i := ⟨j,hj⟩
  let t := Nat.find ex
  have hf : firstAt q t := ⟨Nat.find_spec ex,fun _ hi => Nat.find_min ex hi⟩
  have ht : 2≤t := by
    by_contra! h
    have dis : t=0 ∨ t=1 := by omega
    have hd := hf.1
    rcases dis with e|e
    · rw [e,a_zero] at hd
      exact hq.not_dvd_one hd
    · rw [e,a_one] at hd
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
  refine ⟨t-2,?_⟩
  rw [Nat.sub_add_cancel ht]
  exact ⟨Nat.find_min' ex hj,hf⟩

theorem smaller_precedes {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p<q)
    (hj : a j=q) : ∃ i<j, a i=p := by
  have hq2 : 2<q := lt_of_le_of_lt hp.two_le hlt
  obtain ⟨n,_,hf⟩ := first_index hq hq2 (j:=j) (by rw [hj])
  have ej : j=n+3 := injective (hj.trans (arrival_prime hq hf).symm)
  by_cases e : p=2
  · exact ⟨1,by omega,e.symm⟩
  obtain ⟨k,hk,hd⟩ := earlier_prime_factor hq hf hp hlt
  obtain ⟨u,hu,hfu⟩ := first_index hp (by have := hp.two_le; omega) hd
  exact ⟨u+3,by omega,arrival_prime hp hfu⟩

theorem ordered_primes {i j : ℕ} (hij : i<j) (hi : (a i).Prime) (hj : (a j).Prime) :
    a i<a j := by
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · exact h
  · exact (fresh hij h).elim
  · obtain ⟨k,hk,e⟩ := smaller_precedes hj hi h (j:=i) rfl
    have := injective e
    omega

theorem permutation_and_primes :
    (Function.Injective a ∧ ∀ m, (∃ i, a i=m) ↔ 0<m) ∧
    ∀ i j, i<j → (a i).Prime → (a j).Prime → a i<a j := by
  refine ⟨⟨injective,fun m => ⟨?_,covers⟩⟩,fun _ _ => ordered_primes⟩
  rintro ⟨i,rfl⟩
  cases i with
  | zero => decide
  | succ k => exact Nat.zero_lt_of_lt (big k)


end Conjectures.GreedyPrimeSteps

theorem OMA.solution : type_of% @OMA.S_oeis_a382868.main := Conjectures.GreedyPrimeSteps.permutation_and_primes
