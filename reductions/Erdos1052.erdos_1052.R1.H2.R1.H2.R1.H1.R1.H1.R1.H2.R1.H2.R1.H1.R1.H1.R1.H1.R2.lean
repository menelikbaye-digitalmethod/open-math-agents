import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# The exponent of 65537 in the two-prime branch

Write e for the exponent of 65537 and y for the other repeated odd prime.
If 8192 does not divide e, the only remaining pairs (y, v₂(e)) are
(70657, 9) and (4513793, 12). If 8192 divides e, nine further values
of v₂(e) are impossible. Each high-valuation witness is a prime factor
of the relevant power of 65537 plus one whose successor forces an excluded prime.

The low-valuation factor witnesses, multiplicative lifting and collision
argument are adapted from @Pixelstorm44's reduction of the related
large-product branch. The high-valuation witnesses were found by a local
search and are certified below. Credit: @kennedygraham67-sketch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

private theorem comp {n t : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (ht : t ∈ n.primeFactors) : 1+t^n.factorization t ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul perf]
  exact Finset.dvd_prod_of_mem _ ht

private theorem simple {n t : ℕ} (nn : n ≠ 0) (pt : t.Prime) (ht : t ∣ n)
    (hs : ¬t^2 ∣ n) : n.factorization t = 1 := by
  have lo := pt.factorization_pos_of_dvd nn ht
  have hi := mt (pt.pow_dvd_iff_le_factorization nn).mpr hs
  omega



private theorem no_supplier : ∀ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), ¬ (m*4365089-1).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro m hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> norm_num

theorem exclude_sixteen {n y : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (reps : ∀ t : ℕ, t ∈ ({65537,y} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (large : 40423≤y)
    (supplier : 350000≤y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), p+1=m*y) :
    n.factorization 65537 % 32 ≠ 16 := by
  intro phase
  have nn := perf.2.ne'
  have core := (reps 65537).mp (by simp)
  have coreD : 65537∣n := (dvd_pow_self _ (by decide : 2≠0)).trans core.2.2
  let q : ℕ := 4365089
  have qp : q.Prime := by dsimp [q]; norm_num
  have hit : q ∣ 65537^16+1 := by decide +kernel
  have phaseEq : n.factorization 65537 = 16 * (2*(n.factorization 65537/32)+1) := by omega
  have boost := Odd.nat_add_dvd_pow_add_pow (65537^16) 1
    (show Odd (2*(n.factorization 65537/32)+1) from ⟨_,rfl⟩)
  rw [one_pow, ← pow_mul, ← phaseEq, Nat.add_comm (65537^n.factorization 65537)] at boost
  have mem := Nat.mem_primeFactors.mpr ⟨core.1,coreD,nn⟩
  have qn := (qp.dvd_mul.mp (hit.trans (boost.trans (comp perf mem)))).resolve_left
    (by dsimp [q]; decide)
  have sm (t : ℕ) (pr : t.Prime) (t2 : t≠2) (t5 : t<40423) : ¬t^2∣n := by
    intro sq
    have mem := (reps t).mpr ⟨pr,t2,sq⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have qsq : q^2 ∣ n := by
    by_contra h
    have qe := simple nn qp qn h
    have div := comp perf (Nat.mem_primeFactors.mpr ⟨qp,qn,nn⟩)
    rw [qe,pow_one] at div
    have d : 9 ∣ 2*n := dvd_trans (by decide : 9 ∣ 1+q) div
    exact sm 3 (by decide) (by decide) (by decide) ((show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left d)
  have qm := (reps q).mpr ⟨qp,by decide,qsq⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at qm
  have eq := qm.resolve_left (by decide)
  subst y
  obtain ⟨p,hp,m,hm,h⟩ := supplier (by decide)
  exact no_supplier m hm (by
    have ep : m*4365089-1=p := by clear * - h; dsimp [q] at h; omega
    rw [ep]; exact Nat.prime_of_mem_primeFactors hp)

-- Binary exponentiation certificate helper from the project proof of OEIS A394382.
theorem binary_pow_eq {G : Type*} [Monoid G] (x : G) (k : ℕ) :
    npowBinRec k x = x^k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (known : ∀ x ∈ xs, Nat.Prime x) (dvd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact (hq.not_dvd_one dvd).elim
  | cons x xs ih =>
    rcases hq.dvd_mul.mp dvd with hx | rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (known x List.mem_cons_self)).mp hx))
    · exact List.mem_cons_of_mem _ (ih (fun v hv => known v (List.mem_cons_of_mem _ hv)) rest)

/-- Lucas certificate with one previously certified prime and small remaining factors. -/
theorem lucas_step {n child : ℕ} (childPrime : child.Prime) (small : List ℕ) (g : ℕ)
    (cert : child * small.prod = n-1 ∧ (∀ q ∈ small, Nat.Prime q) ∧
      npowBinRec (n-1) (g : ZMod n) = 1 ∧
      ∀ q ∈ child :: small, npowBinRec ((n-1)/q) (g : ZMod n) ≠ 1) : n.Prime := by
  obtain ⟨factor, prime, one, proper⟩ := cert
  simp only [binary_pow_eq] at one proper
  apply lucas_primality n (g : ZMod n) one
  intro q hq hd
  apply proper q
  exact prime_mem_factors hq (child :: small) (List.forall_mem_cons.mpr ⟨childPrime, prime⟩)
    (by simpa only [List.prod_cons, factor] using hd)

private theorem prime_14379237889 : Nat.Prime 14379237889 :=
  lucas_step (by norm_num : Nat.Prime 2131) [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 191] 29 (by decide +kernel)

private theorem prime_427327 : Nat.Prime 427327 :=
  lucas_step (by norm_num : Nat.Prime 1063) [2, 3, 67] 3 (by decide +kernel)

private theorem prime_2478250459649 : Nat.Prime 2478250459649 :=
  lucas_step prime_427327 [2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 241] 3 (by decide +kernel)

private theorem prime_341114881 : Nat.Prime 341114881 :=
  lucas_step (by norm_num : Nat.Prime 347) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] 11 (by decide +kernel)

private theorem prime_170557441 : Nat.Prime 170557441 :=
  lucas_step (by norm_num : Nat.Prime 347) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] 11 (by decide +kernel)

private theorem prime_730882049 : Nat.Prime 730882049 :=
  lucas_step (by norm_num : Nat.Prime 6863) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13] 3 (by decide +kernel)

private theorem prime_1562050561 : Nat.Prime 1562050561 :=
  lucas_step (by norm_num : Nat.Prime 227) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7] 19 (by decide +kernel)

private theorem prime_13108510721 : Nat.Prime 13108510721 :=
  lucas_step (by norm_num : Nat.Prime 137) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 73] 3 (by decide +kernel)

private theorem prime_2967994369 : Nat.Prime 2967994369 :=
  lucas_step (by norm_num : Nat.Prime 37) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17] 13 (by decide +kernel)

private theorem prime_211812353 : Nat.Prime 211812353 :=
  lucas_step (by norm_num : Nat.Prime 101) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 3 (by decide +kernel)

private theorem prime_3238002689 : Nat.Prime 3238002689 :=
  lucas_step (by norm_num : Nat.Prime 193) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] 3 (by decide +kernel)

private theorem prime_5871690055681 : Nat.Prime 5871690055681 :=
  lucas_step (by norm_num : Nat.Prime 307) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 19] 26 (by decide +kernel)

private theorem prime_12454868287489 : Nat.Prime 12454868287489 :=
  lucas_step (by norm_num : Nat.Prime 37) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 19] 21 (by decide +kernel)

private theorem prime_1288490188801 : Nat.Prime 1288490188801 :=
  lucas_step (by norm_num : Nat.Prime 5) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5] 11 (by decide +kernel)

private theorem prime_39582418599937 : Nat.Prime 39582418599937 :=
  lucas_step (by norm_num : Nat.Prime 3) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] 5 (by decide +kernel)

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem seed {e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ 65537^k+1) :
    r ∣ 65537^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((65537:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem phases {n y : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (reps : ∀ t : ℕ, t ∈ ({65537,y} : Finset ℕ) ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (large : 40423 ≤ y) (cap : y < 17000000) (five : 5∣n)
    (gap : ∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423)
    (divides : 128 ∣ n.factorization 65537) :
    let e := n.factorization 65537
    (y=70657 ∧ e%1024=512) ∨ (y=4513793 ∧ e%8192=4096) ∨ (8192∣e ∧ (∀ k ∈ ([15,17,18,20,23,25,28,32,36] : List ℕ), e % (2 * 2^k) ≠ 2^k)) := by
  let e := n.factorization 65537
  change (y=70657 ∧ e%1024=512) ∨ (y=4513793 ∧ e%8192=4096) ∨ (8192∣e ∧ (∀ k ∈ ([15,17,18,20,23,25,28,32,36] : List ℕ), e % (2 * 2^k) ≠ 2^k))
  have nn := perf.2.ne'
  have core := (reps 65537).mp (by simp)
  have cd : 65537 ∣ n := (dvd_pow_self _ (by decide : 2≠0)).trans core.2.2
  have nmem {t : ℕ} (p : t.Prime) (h : t∣n) := Nat.mem_primeFactors.mpr ⟨p,h,nn⟩
  have lift {q : ℕ} (pr : q.Prime) (diff : q≠2) (d : q∣2*n) : q∣n :=
    ((Nat.coprime_primes pr Nat.prime_two).mpr diff).dvd_of_dvd_mul_left d
  have binary {q k : ℕ} (pr : q.Prime) (diff : q≠2) (phase : e%(2*k)=k)
      (hit : q∣65537^k+1) : q∣n := by
    apply lift pr diff
    exact (seed phase hit).trans (by simpa only [Nat.add_comm 1] using comp perf (nmem core.1 cd))
  have sqfree {q : ℕ} (pr : q.Prime) (h2 : q≠2) (hf : q≠65537) (hy : q≠y) : ¬ q^2∣n := by
    intro sq
    have h := (reps q).mpr ⟨pr,h2,sq⟩
    simp [hf,hy] at h
  have link {q r : ℕ} (pq : q.Prime) (q2 : q≠2) (qf : q≠65537) (qy : q≠y)
      (pr : r.Prime) (r2 : r≠2) (h : r∣1+q) (qd : q∣n) : r∣n := by
    have v := comp perf (nmem pq qd)
    rw [simple nn pq qd (sqfree pq q2 qf qy),pow_one] at v
    exact lift pr r2 (h.trans v)
  have ban {r : ℕ} (pr : r.Prime) (r2 : r≠2) (small : r<40423)
      (outside : ¬(r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967 ∨ r=7933 ∨ r=19423)) :
      ¬r∣n := fun d => outside (gap r pr d (sqfree pr r2 (by omega) (by omega)) (by omega))
  have noThree {q : ℕ} (pq : q.Prime) (q2 : q≠2) (qf : q≠65537) (q5 : q≠5)
      (qd : q∣n) (hit : 3∣q+1) : y=q := by
    by_contra diff
    have qe := simple nn pq qd (sqfree pq q2 qf (Ne.symm diff))
    have fivePr : Nat.Prime 5 := by decide
    have fe := simple nn fivePr five (sqfree fivePr (by decide) (by decide) (by omega))
    have block := collision perf (nmem pq qd) (nmem fivePr five) q5 fe Nat.prime_three
      (by decide) (sqfree Nat.prime_three (by decide) (by decide) (by omega)) (by decide)
    rw [qe,pow_one] at block
    exact block hit
  have phase128 (h : e%256=128) : False := by
    have hd := binary (k:=128) prime_14379237889 (by decide) h (by decide +kernel)
    have reach := link prime_14379237889 (by decide) (by decide) (by clear * - cap; omega) (by decide : Nat.Prime 83) (by decide) (by decide) hd
    exact ban (by decide : Nat.Prime 83) (by decide) (by decide) (by decide) reach
  have phase256 (h : e%512=256) : False := by
    have hd := binary (k:=256) prime_2478250459649 (by decide) h (by decide +kernel)
    have reach := link prime_2478250459649 (by decide) (by decide) (by clear * - cap; omega) (by decide : Nat.Prime 163) (by decide) (by decide) hd
    exact ban (by decide : Nat.Prime 163) (by decide) (by decide) (by decide) reach
  have phase512 (h : e%1024=512) : y=70657 := by
    have hd := binary (k:=512) (by norm_num : Nat.Prime 70657) (by decide) h (by decide +kernel)
    by_contra diff
    have reach := link (by norm_num : Nat.Prime 70657) (by decide) (by decide) (Ne.symm diff) (by decide : Nat.Prime 103) (by decide) (by decide) hd
    exact ban (by decide : Nat.Prime 103) (by decide) (by decide) (by decide) reach
  have phase1024 (h : e%2048=1024) : False := by
    have hd := binary (k:=1024) prime_341114881 (by decide) h (by decide +kernel)
    have reach := link prime_341114881 (by decide) (by decide) (by clear * - cap; omega) prime_170557441 (by decide) (by decide) hd
    have reach := link prime_170557441 (by decide) (by decide) (by clear * - cap; omega) (by decide : Nat.Prime 11) (by decide) (by decide) reach
    exact ban (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) reach
  have phase2048 (h : e%4096=2048) : False := by
    have hd := binary (k:=2048) prime_730882049 (by decide) h (by decide +kernel)
    have result := noThree prime_730882049 (by decide) (by decide) (by decide) hd (by decide)
    clear * - cap result
    omega
  have phase4096 (h : e%8192=4096) : y=4513793 := by
    have hd := binary (k:=4096) (by norm_num : Nat.Prime 4513793) (by decide) h (by decide +kernel)
    have result := noThree (by norm_num : Nat.Prime 4513793) (by decide) (by decide) (by decide) hd (by decide)
    exact result

  have binaryLarge {k q r : ℕ} (qpr : q.Prime) (big : 17000000 < q)
      (rp : r.Prime) (r2 : r≠2) (small : r<40423)
      (outside : ¬(r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967 ∨ r=7933 ∨ r=19423))
      (step : r∣1+q) (hit : npowBinRec k (65537 : ZMod q) = -1) : e%(2*k)≠k := by
    intro ph
    have dividesBase : q∣65537^k+1 := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast
      rw [← binary_pow_eq, hit]
      simp
    have qn := binary qpr (by omega) ph dividesBase
    exact ban rp r2 small outside (link qpr (by omega) (by omega) (by omega) rp r2 step qn)
  have highSieve : (∀ k ∈ ([15,17,18,20,23,25,28,32,36] : List ℕ), e % (2 * 2^k) ≠ 2^k) := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact binaryLarge prime_1562050561 (by decide) (by decide : Nat.Prime 173) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_13108510721 (by decide) (by decide : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_2967994369 (by decide) (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_211812353 (by decide) (by decide : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_3238002689 (by decide) (by decide : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_5871690055681 (by decide) (by decide : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_12454868287489 (by decide) (by decide : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_1288490188801 (by decide) (by decide : Nat.Prime 101) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    · exact binaryLarge prime_39582418599937 (by decide) (by decide : Nat.Prime 163) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  by_cases h : e%1024=512
  · exact Or.inl ⟨phase512 h,h⟩
  by_cases h' : e%8192=4096
  · exact Or.inr (Or.inl ⟨phase4096 h',h'⟩)
  right; right
  refine ⟨?_,highSieve⟩
  change 128∣e at divides
  have step {d e : ℕ} (hd : d ∣ e) (hd0 : 0<d) (miss : e%(2*d) ≠ d) : 2*d∣e := by
    obtain ⟨j,rfl⟩ := hd
    rcases Nat.even_or_odd j with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact ⟨a, by rw [ha]; ring⟩
    · apply False.elim (miss _)
      rw [ha, show d*(2*a+1) = d+2*d*a by ring, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
  exact step (step (step (step (step (step divides (by decide) phase128) (by decide) phase256)
    (by decide) h) (by decide) phase1024) (by decide) phase2048) (by decide) h'

/-- The two exceptional partner primes with their exact exponent phases. -/
def H1 : Prop := ∃ A : ℕ, ∀ n y : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p ∈ ({65537,y} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), q∣n) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) →
    (∀ N : Finset ℕ, ({65537,y} : Finset ℕ) ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z∣2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    (∏ z ∈ ({65537,y} : Finset ℕ), (1+5/(z:ℚ))) ≤ 5001/5000 →
    48≤padicValNat 2 n → padicValNat 2 n%32=16 →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬d∣padicValNat 2 n/16) →
    40423≤y → y<17000000 → (y%3=2 → y<8500000) → y≠65537 →
    4∣n.factorization y → ¬8191∣n →
    y∉([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000≤y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), p+1=m*y) →
    ((y=70657 ∧ n.factorization 65537%1024=512) ∨ (y=4513793 ∧ n.factorization 65537%8192=4096)) → padicValNat 2 n≤A

/-- The remaining high-divisibility branch. -/
def H2 : Prop := ∃ A : ℕ, ∀ n y : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p ∈ ({65537,y} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀ q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), q∣n) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) →
    (∀ N : Finset ℕ, ({65537,y} : Finset ℕ) ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z∣2^padicValNat 2 n+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    (∏ z ∈ ({65537,y} : Finset ℕ), (1+5/(z:ℚ))) ≤ 5001/5000 →
    48≤padicValNat 2 n → padicValNat 2 n%32=16 →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬d∣padicValNat 2 n/16) →
    40423≤y → y<17000000 → (y%3=2 → y<8500000) → y≠65537 →
    4∣n.factorization y → ¬8191∣n →
    y∉([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000≤y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048] : List ℕ), p+1=m*y) →
    8192∣n.factorization 65537 → (∀ k ∈ ([15,17,18,20,23,25,28,32,36] : List ℕ), n.factorization 65537 % (2 * 2^k) ≠ 2^k) → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A,low⟩ ⟨B,high⟩
  refine ⟨max A B,?_⟩
  intro n perf _ S reps _ _ _ h3 h5 h7 h19 extension _ _ h31 h223 h607 h3967 ha mass _ no8191 h7933 h19423 gap phase _ ef sieve _ y _ diff shape yl yu yr ey exclude supplies
  subst S
  have known : ∀ q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), q∣n := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have d := ef.resolve_left (exclude_sixteen perf reps yl supplies)
  rcases phases perf reps yl yu h5 gap d with x|x|x
  · exact (low n y perf reps known gap extension mass ha phase sieve yl yu yr diff ey no8191 exclude supplies (Or.inl x)).trans (le_max_left _ _)
  · exact (low n y perf reps known gap extension mass ha phase sieve yl yu yr diff ey no8191 exclude supplies (Or.inr x)).trans (le_max_left _ _)
  · exact (high n y perf reps known gap extension mass ha phase sieve yl yu yr diff ey no8191 exclude supplies x.1 x.2).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2
