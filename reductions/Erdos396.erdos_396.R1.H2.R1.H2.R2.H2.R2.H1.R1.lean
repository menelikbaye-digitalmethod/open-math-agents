import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2
import Mathlib.Data.Nat.Choose.Lucas

-- Credit: @MacChan1203
-- This reduction concerns the large-prime density estimate in PR 47865.
-- Lucas's theorem transfers the first required prime factor to the cofactor.
-- Repeated factors are removed by the square-divisor count from PR 41708.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1

open Finset

-- The first test looks at just the largest prime divisor of each site.
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ∣ (t/p).centralBinom)).card

-- The second test is a relative density bound for ordered pairs of
-- distinct prime factors. Its smaller prime is at most the square root
-- of the site. Both tests use the central binomial of the cofactor.
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let G := ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ∣ (t/p).centralBinom))
    G.card ≤ D * (G.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p q u : ℕ,
        p.Prime → q.Prime → p < q → 17 < p → N < p^k →
        (∀ r : ℕ, r.Prime → r ∣ t → r ≤ q) → p^2 < t →
        t = p*(q*u) → p ∣ (q*u).centralBinom)).card

theorem first_carry {p v : ℕ} (hp : p.Prime)
    (h : p ∣ v.centralBinom) : p ∣ (p*v).centralBinom := by
  letI : Fact p.Prime := ⟨hp⟩
  have hh := Choose.choose_mul_mul_modEq_choose_nat (p:=p) (a:=2*v) (b:=v)
  have hd : (((2*v).choose v) % p) = 0 := Nat.mod_eq_zero_of_dvd h
  apply Nat.dvd_of_mod_eq_zero
  change ((2*(p*v)).choose (p*v)) % p = 0
  rw [show 2*(p*v) = p*(2*v) by ring]
  change ((p*(2*v)).choose (p*v)) % p = ((2*v).choose v) % p at hh
  exact hh.trans hd

-- The telescoping square-divisor bound below is due to physbuzz, PR 41708.
/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  let A := C*D
  let T := 72*(A+1)
  refine ⟨2*A, ?_⟩
  intro k hk L
  obtain ⟨J, hJ⟩ := hD k hk
  obtain ⟨N, hn, hg⟩ := hC k hk (max (max J L) (max (T^k) 9))
  have hNL : L ≤ N := by omega
  have hNJ : J ≤ N := by omega
  have hlarge : T^k ≤ N := by omega
  have h9 : 9 ≤ N := by omega
  refine ⟨N,hNL,?_⟩
  let G := ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ∣ (t/p).centralBinom))
  let W := G.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p q u : ℕ,
        p.Prime → q.Prime → p < q → 17 < p → N < p^k →
        (∀ r : ℕ, r.Prime → r ∣ t → r ≤ q) → p^2 < t →
        t = p*(q*u) → p ∣ (q*u).centralBinom)
  let F := (range N).filter (fun m => 9 ≤ m ∧ ∀ t ∈ Icc (m-8) (m+9),
    ∀ p : ℕ, p.Prime → 17 < p → N < p^k → t.factorization p ≤ t.centralBinom.factorization p)
  change N < C * G.card at hg
  have hw := hJ N hNJ
  change G.card ≤ D * W.card at hw
  have many : N < A * W.card := by
    dsimp [A]
    rw [Nat.mul_assoc]
    exact hg.trans_le (Nat.mul_le_mul_left C hw)
  obtain ⟨E, hE, hsq⟩ := square_cover (N+9) T 18 (by dsimp [T]; omega)
  let B := E.image (fun x => x-9)
  have cap : (2*A)*B.card ≤ N := by
    have cap1 : B.card ≤ 18*((N+9)/T) := (card_image_le).trans hE
    have twice : 2*((2*A)*B.card) ≤ N+9 := calc
      _ ≤ 2*((2*A)*(18*((N+9)/T))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*A) cap1)
      _ = ((N+9)/T)*(72*A) := by ring
      _ ≤ ((N+9)/T)*T := Nat.mul_le_mul_left _ (by dsimp [T]; omega)
      _ ≤ N+9 := Nat.div_mul_le_self ..
    omega
  change N < (2*A) * F.card
  have cover : W ⊆ F ∪ B := by
    intro m hm
    obtain ⟨hmg,hpairs⟩ := mem_filter.mp hm
    obtain ⟨hmrange,hm9,hmax⟩ := mem_filter.mp hmg
    have hmN := mem_range.mp hmrange
    by_cases hmB : m ∈ B
    · exact mem_union_right _ hmB
    apply mem_union_left
    refine mem_filter.mpr ⟨hmrange,hm9,?_⟩
    intro t ht p hp h17 hcut
    have hit := mem_Icc.mp ht
    have htpos : t ≠ 0 := by omega
    by_cases dv : p ∣ t
    · have hpT : T < p := by
        by_contra! le
        exact (not_lt_of_ge (Nat.pow_le_pow_left le k |>.trans hlarge)) hcut
      have nsq : ¬p^2 ∣ t := by
        intro hs
        apply hmB
        apply mem_image.mpr
        refine ⟨m+9,?_,by omega⟩
        have hit' := hsq (m+9) (by omega) (by omega) (m+9-t) (by omega) p hpT
        exact hit' (by rwa [show m+9-(m+9-t)=t by omega])
      have lo : t.factorization p ≤ 1 := by
        by_contra! more
        exact nsq ((hp.pow_dvd_iff_le_factorization htpos).mpr (by omega))
      have unit : p ∣ t.centralBinom := by
        by_cases high : ∀ q : ℕ, q.Prime → q ∣ t → q ≤ p
        · have small := hmax t ht p hp dv h17 hcut high
          simpa [Nat.mul_div_cancel' dv] using first_carry hp small
        · have hpin := hp.mem_primeFactors dv htpos
          let q := t.primeFactors.max' ⟨p,hpin⟩
          have hqin : q ∈ t.primeFactors := Finset.max'_mem ..
          have hq := Nat.prime_of_mem_primeFactors hqin
          have hqd := Nat.dvd_of_mem_primeFactors hqin
          have greatest (r : ℕ) (hr : r.Prime) (hrt : r ∣ t) : r ≤ q :=
            t.primeFactors.le_max' r (hr.mem_primeFactors hrt htpos)
          have hpq : p < q := by
            apply lt_of_not_ge
            intro hle
            exact high (fun r hr hrt => (greatest r hr hrt).trans hle)
          have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
          have pq : p*q ∣ t := cop.mul_dvd_of_dvd_of_dvd dv hqd
          obtain ⟨u,hu⟩ := pq
          rw [Nat.mul_assoc] at hu
          have hu0 : 0 < u := by
            by_contra! hz
            have : u = 0 := by omega
            simp [this] at hu
            contradiction
          have smallsq : p^2 < t := calc
            _ = p*p := pow_two p
            _ < p*q := Nat.mul_lt_mul_of_pos_left hpq hp.pos
            _ ≤ (p*q)*u := Nat.le_mul_of_pos_right _ hu0
            _ = t := by rw [Nat.mul_assoc, ← hu]
          have small := hpairs t ht p q u hp hq hpq h17 hcut greatest smallsq hu
          rw [hu]
          exact first_carry hp small
      exact lo.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) unit)
    · simp [Nat.factorization_eq_zero_of_not_dvd dv]
  have cc := (card_le_card cover).trans (card_union_le F B)
  have total := Nat.mul_le_mul_left (2*A) cc
  rw [Nat.mul_add] at total
  have identity : 2*(A*W.card) = (2*A)*W.card := by ring
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1
