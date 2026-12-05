import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1
import Mathlib

/-! For two balanced exponents b < a at odd multiplicative distance,
the smaller support is contained in the larger one. Cancelling it gives
a new balance with denominator one and seed Q = (2^a+1)/(2^b+1).
Its least prime is exactly the Mersenne prime 2^(b+1)-1, by a Graham
path bound. Its supplier lies in the tail. Every odd multiplier divisible
by three is excluded by a prime-chain obstruction modulo 11. Gluing to the known Graham
solution excludes base six, so every extending base is at least twelve.
The converse glues this tail onto any balance at b.

The flow and bounded-depth closure proofs are adapted from the merged
R2 of this assignment, including the closure observation in note #216797.
The unique-parent and path arguments adapt Graham1052 in the merged
ancestor R2.H2.R1 to a pure quotient with an arbitrary odd seed. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4

/-- Finiteness of solutions minimal under proper odd-multiple extensions. -/
def H1 : Prop := ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A, q) = d*(∏ q ∈ A, (q+1))) →
    let B := fun a : ℕ => max 5 k ≤ a ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d) ∧
      (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)
    {b : ℕ | B b ∧ ∀ c < b, (∃ m : ℕ, Odd m ∧ b = c*m) → ¬B c}.Finite

/-- For each minimal base that occurs, the extensions pass a test of the
quotient alone. This test uses neither the denominator nor an unknown support. -/
def H2 : Prop := ∀ b : ℕ,
    (∃ d k : ℕ, Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
      (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
        2^k*(∏ q ∈ A, q) = d*(∏ q ∈ A, (q+1))) ∧
      (let B := fun a : ℕ => max 5 k ≤ a ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d) ∧
      (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)
       B b ∧ ∀ c < b, (∃ m : ℕ, Odd m ∧ b = c*m) → ¬B c)) →
    {a : ℕ | let Q := (2^a+1)/(2^b+1)
      let P := fun x : ℕ => x.primeFactors.erase 2
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let D := step^[a-b] (P Q)
      (∃ m : ℕ, Odd m ∧ ¬3 ∣ m ∧ a = b*m) ∧ b < a ∧
      12 ≤ b ∧ (b+1).Prime ∧ (2^(b+1)-1).Prime ∧ 2^(b+1)-1 ∈ D ∧
      (∀ p ∈ D, 2^(b+1)-1 ≤ p) ∧
      (∃ z ∈ D, 2^(b+1)-1 < z ∧ 2^(b+1)-1 ∣ 1+z) ∧
      Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p)}.Finite

lemma flow {u h d : ℕ} {T : Finset ℕ}
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (bal : u * (∏ p ∈ T, (1+p)) = 2^h*d*(∏ p ∈ T, p))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ d) :
    p ∈ T ↔ p ∣ u ∨ ∃ z ∈ T, p < z ∧ p ∣ 1+z := by
  have h2 : ¬ p ∣ 2^h := fun hh => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hh))
  constructor
  · intro hm
    have hprod : p ∣ ∏ q ∈ T, q := Finset.dvd_prod_of_mem (fun q : ℕ => q) hm
    have hd := dvd_mul_of_dvd_right hprod (2^h*d)
    rw [← bal] at hd
    rcases hp.dvd_mul.mp hd with hh | hh
    · exact Or.inl hh
    obtain ⟨z,hz,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hh
    have hle := Nat.le_of_dvd (by omega : 0 < 1+z) hdiv
    have hne : p ≠ z := by
      rintro rfl
      exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_refl p)).mp hdiv)
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two hp2
    obtain ⟨j,hj⟩ := (ht z hz).1.odd_of_ne_two (ht z hz).2
    exact Or.inr ⟨z,hz,by omega,hdiv⟩
  · intro hh
    have hd : p ∣ u * ∏ q ∈ T, (1+q) := by
      rcases hh with hu | ⟨z,hz,_,hzp⟩
      · exact dvd_mul_of_dvd_left hu _
      · exact dvd_mul_of_dvd_right (hzp.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hz)) _
    rw [bal] at hd
    rcases hp.dvd_mul.mp hd with hh | hh
    · exact False.elim ((hp.dvd_mul.mp hh).elim h2 hpd)
    obtain ⟨z,hz,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hh
    exact ((Nat.prime_dvd_prime_iff_eq hp (ht z hz).1).mp hdiv).symm ▸ hz

lemma canonical {a h d u : ℕ} (hu : 0 < u) (hupp : u ≤ 2^a+1) {T : Finset ℕ}
    (ht : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (bal : u *(∏ z ∈ T, (1+z)) = 2^h*d*(∏ z ∈ T, z)) :
    let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
    let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
    step^[a] (P u) = T := by
  classical
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let F := fun t : ℕ => step^[t] (P u)
  change F a = T
  have hstep (t : ℕ) : F (t+1) = F t ∪ (F t).biUnion (fun z => P (1+z)) :=
    Function.iterate_succ_apply' _ _ _
  have root (t : ℕ) : P u ⊆ F t := by
    induction t with
    | zero => exact Finset.Subset.refl _
    | succ t ih => rw [hstep]; exact ih.trans Finset.subset_union_left
  have fl := fun {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬p ∣ d) =>
    flow (fun z hz => ⟨(ht z hz).1,(ht z hz).2.1⟩) bal hp hp2 hpd
  have subset (t : ℕ) : F t ⊆ T := by
    induction t with
    | zero =>
      intro p hp
      obtain ⟨hpf,hp2,hpd⟩ := Finset.mem_filter.mp (show p ∈ P u from hp)
      exact (fl (Nat.prime_of_mem_primeFactors hpf) hp2 hpd).mpr (Or.inl (Nat.dvd_of_mem_primeFactors hpf))
    | succ t ih =>
      intro p hp
      rw [hstep] at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ih hp
      obtain ⟨z,hz,hpz⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpf,hp2,hpd⟩ := Finset.mem_filter.mp hpz
      have pp := Nat.prime_of_mem_primeFactors hpf
      have hd := Nat.dvd_of_mem_primeFactors hpf
      have hzT := ih hz
      have hle := Nat.le_of_dvd (by omega : 0 < 1+z) hd
      have hne : p ≠ z := by rintro rfl; exact pp.not_dvd_one ((Nat.dvd_add_left (dvd_refl p)).mp hd)
      obtain ⟨i,hi⟩ := pp.odd_of_ne_two hp2
      obtain ⟨j,hj⟩ := (ht z hzT).1.odd_of_ne_two (ht z hzT).2.1
      exact (fl pp hp2 hpd).mpr (Or.inr ⟨z,hzT,by omega,hd⟩)
  have hb (p : ℕ) (hp : p ∈ T) : p ≤ 2^a+1 := by
    have hn : T.Nonempty := ⟨p,hp⟩
    let m := T.max' hn
    have hm := Finset.max'_mem T hn
    obtain ⟨pp,hm2,hmd⟩ := ht m hm
    rcases (fl pp hm2 hmd).mp hm with hd | ⟨z,hz,hlt,_⟩
    · exact (Finset.le_max' _ _ hp).trans ((Nat.le_of_dvd hu hd).trans hupp)
    · exact False.elim ((not_lt_of_ge (Finset.le_max' T z hz)) hlt)
  have cost (t p : ℕ) (hp : p ∈ T) (hm : p ∉ F t) : (p-1)*2^t ≤ 2^a := by
    induction t generalizing p with
    | zero => simpa using (Nat.sub_le_sub_right (hb p hp) 1)
    | succ t ih =>
      obtain ⟨pp,hp2,hpd⟩ := ht p hp
      rcases (fl pp hp2 hpd).mp hp with hseed | ⟨z,hz,hlt,hd⟩
      · exact False.elim (hm (root (t+1) (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨pp,hseed,hu.ne'⟩, hp2,hpd⟩)))
      have hprev : z ∉ F t := by
        intro hzF
        apply hm
        rw [hstep]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z,hzF,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,hd,by positivity⟩,hp2,hpd⟩⟩)
      have hsize := ih z hz hprev
      obtain ⟨k,hk⟩ := hd
      have hk2 : 2 ≤ k := by
        by_contra hh
        have : k=0 ∨ k=1 := by omega
        rcases this with hh | hh
        · simp [hh] at hk
        · simp [hh] at hk; omega
      have hl := Nat.mul_le_mul_left p hk2
      have hhalf : (p-1)*2 ≤ z-1 := by omega
      calc
        (p-1)*2^(t+1) = ((p-1)*2)*2^t := by rw [pow_succ]; ring
        _ ≤ (z-1)*2^t := Nat.mul_le_mul_right _ hhalf
        _ ≤ 2^a := hsize
  apply Finset.Subset.antisymm (subset a)
  intro p hp
  by_contra hm
  have hh := cost a p hp hm
  have hlow : 2 ≤ p-1 := by have := (ht p hp).1.two_le; have := (ht p hp).2.1; omega
  have hj := Nat.mul_le_mul_right (2^a) hlow
  have hpos : 0 < (2:ℕ)^a := by positivity
  omega

lemma support_mono {u v h i d : ℕ} {S T : Finset ℕ}
    (st : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (tt : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (sb : u*(∏ p ∈ S, (1+p)) = 2^h*d*(∏ p ∈ S, p))
    (tb : v*(∏ p ∈ T, (1+p)) = 2^i*d*(∏ p ∈ T, p)) (uv : u ∣ v) : S ⊆ T := by
  classical
  intro x hx
  by_contra hxt
  let W := S \ T
  have ne : W.Nonempty := ⟨x,Finset.mem_sdiff.mpr ⟨hx,hxt⟩⟩
  let p := W.max' ne
  obtain ⟨ps,pt⟩ := Finset.mem_sdiff.mp (W.max'_mem ne)
  obtain ⟨pp,p2,pd⟩ := st p ps
  have f := flow (fun z hz => ⟨(st z hz).1,(st z hz).2.1⟩) sb pp p2 pd
  have g := flow (fun z hz => ⟨(tt z hz).1,(tt z hz).2.1⟩) tb pp p2 pd
  rcases f.mp ps with root | ⟨z,zs,lt,edge⟩
  · exact pt (g.mpr (Or.inl (root.trans uv)))
  · by_cases zt : z ∈ T
    · exact pt (g.mpr (Or.inr ⟨z,zt,lt,edge⟩))
    · exact (not_lt_of_ge (W.le_max' z (Finset.mem_sdiff.mpr ⟨zs,zt⟩))) lt

lemma cancel_tail {a b k d Q : ℕ} {S T : Finset ℕ}
    (hb : k ≤ b) (ha : b ≤ a) (sub : S ⊆ T)
    (st : ∀ p ∈ S, p.Prime) (seed : 2^a+1 = (2^b+1)*Q)
    (sb : (2^b+1)*(∏ p ∈ S, (1+p)) = 2^(b+1-k)*d*(∏ p ∈ S, p))
    (tb : (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p))
    (hd : 0 < d) :
    Q*(∏ p ∈ T \ S, (1+p)) = 2^(a-b)*(∏ p ∈ T \ S, p) := by
  have exp : a+1-k = (a-b)+(b+1-k) := by omega
  rw [seed,exp,pow_add,←Finset.prod_sdiff sub (f := fun p : ℕ => 1+p),
    ←Finset.prod_sdiff sub (f := fun p : ℕ => p)] at tb
  apply Nat.eq_of_mul_eq_mul_left (n := 2^(b+1-k)*d*(∏ p ∈ S, p))
    (Nat.mul_pos (Nat.mul_pos (by positivity) hd) (Finset.prod_pos (fun p hp => (st p hp).pos)))
  calc
    _ = ((2^b+1)*Q)*((∏ p ∈ T \ S, (1+p))*(∏ p ∈ S, (1+p))) := by rw [←sb]; ring
    _ = _ := tb.trans (by ring)

lemma tail_min {a b Q : ℕ} {D : Finset ℕ} (ba : b < a)
    (seed : 2^a+1 = (2^b+1)*Q)
    (ht : ∀ p ∈ D, p.Prime ∧ p ≠ 2)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p)) :
    ∃ j : ℕ, j.Prime ∧ b < j ∧ j ≤ a-b ∧ 2^j-1 ∈ D ∧ ∀ p ∈ D, 2^j-1 ≤ p := by
  have poweq : (2:ℕ)^b * 2^(a-b) = 2^a := by rw [←pow_add]; congr 1; omega
  have hM : 1 < (2:ℕ)^(a-b) := Nat.one_lt_pow (by omega) (by decide)
  have ne : D.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at bal
    rw [bal,Nat.add_mul,one_mul,poweq] at seed
    omega
  let p := D.min' ne
  have hp : p ∈ D := D.min'_mem ne
  have pp := (ht p hp).1
  have lb (x : ℕ) (hx : x ∈ D) := D.min'_le x hx
  have pure : ∀ q : ℕ, q.Prime → q ∣ 1+p → q = 2 := by
    intro q hq edge
    by_contra q2
    have zd := edge.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) hp)
    have z := dvd_mul_of_dvd_right zd Q
    rw [bal] at z
    have nq : ¬q ∣ 2^(a-b) := fun hh => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hh))
    obtain ⟨w,hw,dv⟩ := (hq.prime.dvd_finsetProd_iff _).mp ((hq.dvd_mul.mp z).resolve_left nq)
    have qw := (Nat.prime_dvd_prime_iff_eq hq (ht w hw).1).mp dv
    have le := Nat.le_of_dvd (by omega : 0 < 1+p) edge
    have low := lb w hw
    have qne : q ≠ p := by intro e; rw [←e] at edge; exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp edge)
    obtain ⟨i,hi⟩ := hq.odd_of_ne_two q2
    obtain ⟨j,hj⟩ := pp.odd_of_ne_two (ht p hp).2
    omega
  let j := (1+p).primeFactorsList.length
  have hj : 1+p = 2^j := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 1+p ≠ 0) (fun {q} hq h => pure q hq h)
  have jp : 2^j-1 = p := by omega
  have jprime := Nat.Prime.of_mersenne (p := j) (by simpa [mersenne, jp] using pp)
  have hD : (∏ x ∈ D.erase p, x) ≤ (∏ x ∈ D.erase p, (1+x)) :=
    Finset.prod_le_prod' (fun x _ => by omega)
  have hProd : 0 < (∏ x ∈ D.erase p, x) := Finset.prod_pos
    (fun x hx => (ht x (Finset.mem_of_mem_erase hx)).1.pos)
  have cleared := bal
  rw [←Finset.mul_prod_erase D _ hp, ←Finset.mul_prod_erase D (fun x : ℕ => x) hp] at cleared
  have ineq : Q*(1+p) ≤ 2^(a-b)*p := by
    apply Nat.le_of_mul_le_mul_right _ hProd
    calc
      _ ≤ (Q*(1+p))*(∏ x ∈ D.erase p, (1+x)) := Nat.mul_le_mul_left _ hD
      _ = _ := by simpa only [Nat.mul_assoc] using cleared
  have small : 2^b < p := by
    by_contra! hh
    have lhs := Nat.mul_le_mul_left (2^b+1) ineq
    have rhs := Nat.mul_le_mul_left (2^(a-b)) hh
    nlinarith only [lhs, rhs, congrArg (fun n : ℕ => n*(1+p)) seed,
      congrArg (fun n : ℕ => n*p) poweq, poweq]
  have jlow : b < j := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have dvd : 2^j ∣ 2^(a-b)*(∏ x ∈ D, x) := by
    rw [←bal,←hj]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z) hp) Q
  have oddprod : Odd (∏ x ∈ D, x) := Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun x hx => (ht x hx).1.odd_of_ne_two (ht x hx).2)
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr oddprod.not_two_dvd_nat).pow_left j
  have high := cop.dvd_of_dvd_mul_right dvd
  exact ⟨j,jprime,jlow,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) high),jp ▸ hp,by simpa [jp] using lb⟩

/-- A cubic subquotient forces a full chain of primes between its size
and the Mersenne number at the bottom of the chain. -/
lemma cubic_chain {a b Q : ℕ} {D : Finset ℕ} (hb : 5 ≤ b)
    (ht : ∀ p ∈ D, p.Prime ∧ p ≠ 2) (low : ∀ p ∈ D, 2^b < p)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p))
    (seed : 2^a+1 = (2^b+1)*Q)
    {m : ℕ} (hm : Odd m) (ac : a = (b*3)*m) :
    ∀ i : ℕ, 1 ≤ i → i ≤ b → (1+2^i*(2^b-1)).Prime := by
  let C := fun i : ℕ => 1+2^i*(2^b-1)
  have hbpow : 2 ≤ (2:ℕ)^b := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ b by omega)
  have sub1 : (2^b-1 : ℕ)+1 = 2^b := by omega
  have cubic : (2^b+1)*C b = (2:ℕ)^(b*3)+1 := by
    rw [pow_mul]
    dsimp [C]
    nlinarith [congrArg (fun x : ℕ => (2^b)^2*x) sub1, congrArg (fun x : ℕ => 2^b*x) sub1]
  have root : C b ∣ Q := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < (2:ℕ)^b+1 by positivity)
    rw [cubic,←seed,ac,pow_mul 2 (b*3) m]
    simpa using hm.nat_add_dvd_pow_add_pow ((2:ℕ)^(b*3)) 1
  have force (i : ℕ) (hi : 1 ≤ i) (ib : i ≤ b)
      (dv : C i ∣ Q*(∏ p ∈ D, (1+p))) : C i ∈ D := by
    have ipos := Nat.two_pow_pos i
    have cgt : 1 < C i := by dsimp [C]; nlinarith only [Nat.mul_pos ipos (show 0 < (2^b-1 : ℕ) by omega)]
    let q := (C i).minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have qdvd : q ∣ C i := Nat.minFac_dvd _
    have nq : q ≠ 2 := by
      intro eq
      have ev : 2 ∣ 2^i*(2^b-1 : ℕ) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : i ≠ 0)) _
      have : 2 ∣ 1+2^i*(2^b-1 : ℕ) := by simpa only [eq] using (show q ∣ 1+2^i*(2^b-1 : ℕ) from qdvd)
      have := (Nat.dvd_add_left ev).mp this
      norm_num at this
    have all := qdvd.trans dv
    rw [bal] at all
    have nt : ¬q ∣ 2^(a-b) := fun z => nq ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow z))
    obtain ⟨p,hp,pd⟩ := (qp.prime.dvd_finsetProd_iff _).mp ((qp.dvd_mul.mp all).resolve_left nt)
    have eq := (Nat.prime_dvd_prime_iff_eq qp (ht p hp).1).mp pd
    have qm : q ∈ D := eq ▸ hp
    have pr : (C i).Prime := by
      by_contra bad
      have bound := Nat.minFac_sq_le_self (n := C i) (by omega) bad
      have qgt := low q qm
      have cs : C i ≤ C b := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ib)) 1
      have lt : C b < (2^b : ℕ)^2 := by
        dsimp [C]
        nlinarith only [congrArg (fun x : ℕ => 2^b*x) sub1,hbpow]
      have sq := Nat.pow_le_pow_left qgt.le 2
      change q^2 ≤ C i at bound
      omega
    exact (Nat.Prime.minFac_eq pr) ▸ qm
  have descend : ∀ n ≤ b, 1 ≤ b-n → C (b-n) ∈ D := by
    intro n
    induction n with
    | zero => intro _ _; simpa using force b (by omega) le_rfl (dvd_mul_of_dvd_left root _)
    | succ n ih =>
      intro nb hn
      have prev := ih (by omega) (by omega)
      have step : b-n = (b-(n+1))+1 := by omega
      have edge : C (b-(n+1)) ∣ 1+C (b-n) := by
        refine ⟨2,?_⟩
        dsimp [C]
        rw [step,pow_succ]
        ring
      exact force _ hn (Nat.sub_le ..) (dvd_mul_of_dvd_right
        (edge.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prev)) _)
  intro i hi ib
  have cm := descend (b-i) (Nat.sub_le ..) (by omega)
  rw [show b-(b-i)=i by omega] at cm
  exact (ht (C i) cm).1

/-- A chain of this shape cannot consist entirely of primes for b ≥ 5. -/
lemma no_cubic_chain {b : ℕ} (hb : 5 ≤ b)
    (chain : ∀ i : ℕ, 1 ≤ i → i ≤ b → (1+2^i*(2^b-1)).Prime) : False := by
  by_cases small : b < 10
  · interval_cases b
    · exact (by norm_num : ¬Nat.Prime 63) (chain 1 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 253) (chain 2 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 255) (chain 1 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 511) (chain 1 (by decide) (by decide))
    · exact (by norm_num : ¬Nat.Prime 1023) (chain 1 (by decide) (by decide))
  have five : 5 ∣ b := by
    by_contra nf
    have period : (2 : ZMod 11)^b = 2^(b%10) := by
      calc
        _ = (2 : ZMod 11)^(b%10 + 10*(b/10)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
    have table : ∀ r : Fin 10, r.val % 5 ≠ 0 →
        ∃ j : Fin 10, 1+(2:ZMod 11)^(j.val+1)*(2^r.val-1)=0 := by decide
    have rem : b%10%5 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
      exact fun eq => nf (Nat.dvd_of_mod_eq_zero eq)
    obtain ⟨j,bad⟩ := table ⟨b%10,Nat.mod_lt _ (by decide)⟩ rem
    let i := j.val+1
    have ib : i ≤ b := by dsimp [i]; omega
    have one : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
    have dv : 11 ∣ (1+2^i*(2^b-1) : ℕ) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast [one]
      rw [period]
      exact bad
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (chain i (by dsimp [i]; omega) ib)).mp dv
    have lb : 2^4 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at lb
    have := Nat.mul_le_mul_right (2^b-1) (Nat.one_le_two_pow (n := i))
    omega
  obtain ⟨t,bt⟩ := five
  have tp : 0 < t := by omega
  let x := (2:ℕ)^t
  let i := 2*t-1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have ib : i ≤ b := by dsimp [i]; omega
  let C := 1+2^i*(2^b-1 : ℕ)
  have cp : C.Prime := chain i hi ib
  have xx : 1 < x := Nat.one_lt_pow tp.ne' (by decide)
  have powb : (2:ℕ)^b = x^5 := by rw [bt,mul_comm,pow_mul]
  have powi : 2*2^i = x^2 := by
    rw [←pow_succ',show i+1= t*2 by dsimp [i]; omega,pow_mul]
  have low : x+1 < C := by
    have two : 2 ≤ (2:ℕ)^i := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hi
    have base : x < x^5 := by simpa using Nat.pow_lt_pow_right xx (show 1 < 5 by decide)
    dsimp [C]; rw [powb]
    nlinarith [Nat.mul_le_mul_right (x^5-1) two, Nat.sub_add_cancel (show 1 ≤ x^5 by omega)]
  have cop : (x+1).Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have dv : 2 ∣ x := dvd_pow_self 2 tp.ne'
    intro h
    have := (Nat.dvd_add_right dv).mp h
    norm_num at this
  have dv : x+1 ∣ C := by
    apply cop.dvd_of_dvd_mul_left
    apply (Nat.modEq_zero_iff_dvd).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    have hx : (x : ZMod (x+1)) = -1 := by
      have z : ((x+1 : ℕ) : ZMod (x+1)) = 0 := ZMod.natCast_self _
      push_cast at z
      exact eq_neg_of_add_eq_zero_left z
    dsimp only [C]
    push_cast [Nat.one_le_two_pow]
    have piZ : (2:ZMod (x+1))*2^i = (x:ZMod (x+1))^2 := by simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod (x+1))) powi
    have pbZ : (2:ZMod (x+1))^b = (x:ZMod (x+1))^5 := by simpa only [Nat.cast_ofNat,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod (x+1))) powb
    rw [hx] at piZ pbZ
    linear_combination (2^(i) : ZMod (x+1)) * 2 * pbZ - 2 * piZ
  exact (Nat.dvd_prime cp).mp dv |>.elim (by omega) (by omega)

lemma mersenne_gap {b j : ℕ} (hb : 5 ≤ b) (bj : b < j) : 2^b+1 < 2^j-1 := by
  have lt := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ j by omega)
  rw [pow_succ] at lt
  have lb : 2^5 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) hb
  norm_num at lb
  omega

/-- The pure equation is sufficient as well. Its lower bound automatically
puts every new prime above all old primes and above the denominator. -/
lemma glue_tail {a b k d Q : ℕ} {S D : Finset ℕ} (hb : max 5 k ≤ b) (ba : b < a)
    (dlo : d ≤ 2^k) (hd : 0 < d)
    (st : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d)
    (sb : (2^b+1)*(∏ p ∈ S, (1+p)) = 2^(b+1-k)*d*(∏ p ∈ S, p))
    (dt : ∀ p ∈ D, p.Prime ∧ p ≠ 2) (seed : 2^a+1 = (2^b+1)*Q)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p)) :
    (∀ p ∈ S ∪ D, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d) ∧
    (2^a+1)*(∏ p ∈ S ∪ D, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ S ∪ D, p) := by
  classical
  obtain ⟨j,_,bj,_,_,minimum⟩ := tail_min ba seed dt bal
  have gap (p : ℕ) (hp : p ∈ D) := (mersenne_gap (le_max_left 5 k |>.trans hb) bj).trans_le (minimum p hp)
  have old (p : ℕ) (hp : p ∈ S) : p ≤ 2^b+1 := by
    have ne : S.Nonempty := ⟨p,hp⟩
    let z := S.max' ne
    have zs : z ∈ S := S.max'_mem ne
    obtain ⟨zp,z2,zd⟩ := st z zs
    have f := flow (fun q hq => ⟨(st q hq).1,(st q hq).2.1⟩) sb zp z2 zd
    rcases f.mp zs with dv | ⟨w,hw,lt,_⟩
    · exact (S.le_max' p hp).trans (Nat.le_of_dvd (by positivity) dv)
    · exact ((not_lt_of_ge (S.le_max' w hw)) lt).elim
  have dis : Disjoint S D := Finset.disjoint_left.mpr (fun {p} hp hd' => (not_lt_of_ge (old _ hp)) (gap _ hd'))
  have kb := le_max_right 5 k |>.trans hb
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact st p h
    · have powle := Nat.pow_le_pow_right (by decide : 0 < 2) kb
      have pg := gap p h
      exact ⟨(dt p h).1,(dt p h).2,fun dv => (not_le_of_gt (by omega : d < p)) (Nat.le_of_dvd hd dv)⟩
  · rw [seed,Finset.prod_union dis,Finset.prod_union dis,
      show a+1-k=(b+1-k)+(a-b) by omega,pow_add]
    calc
      _ = ((2^b+1)*(∏ p ∈ S, (1+p)))*(Q*(∏ p ∈ D, (1+p))) := by ring
      _ = _ := by rw [sb,bal]; ring

theorem pure_mem {Q h : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Q * ∏ p ∈ P, (p + 1) = 2 ^ h * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ Q * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem pure_sq {Q h : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Q * ∏ p ∈ P, (p + 1) = 2 ^ h * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) : ¬ c * c ∣ Q * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := pure_mem hP E hc hc2 ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ h * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem pure_facts {Q h : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Q * ∏ p ∈ P, (p + 1) = 2 ^ h * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ Q → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ Q → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c * c ∣ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ P, ¬ c * c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 p hp hd
    exact pure_mem hP E hc hc2 ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hd
    exact pure_mem hP E hc hc2 (hd.mul_right _)
  · intro c hc hc2 p hp p' hp' hd hd'
    by_contra hne
    apply pure_sq hP E hc hc2
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hd p hp hd'
    apply pure_sq hP E hc hc2
    exact mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))
  · intro c hc hc2 hd
    exact pure_sq hP E hc hc2 (hd.mul_right _)
  · intro c hc hc2 p hp hd
    exact pure_sq hP E hc hc2 ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

/-- Graham's path bound applied to the new support, where the denominator
is one. Distinct Mersenne leaves have odd prime exponents, so after the
least leaf their sizes grow by a factor of at least four. -/
lemma weight_bound {Q h X : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Q*(∏ p ∈ P, (p+1)) = 2^h*(∏ p ∈ P, p))
    (hX : 32 ≤ X) (hmin : ∀ p ∈ P, 4*X-1 ≤ p) :
    (∏ p ∈ P, (1+1/(p : ℚ))) ≤ (8*(X:ℚ)+7)/(8*X) := by
  classical
  let β := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)
  obtain ⟨S1, -, S2, -, -, -⟩ := pure_facts hP E
  obtain ⟨g, hg⟩ := exists_child
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => one_add_le_B (hP p hp).1.two_le)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact B_step hc.1.two_le (two_mul_le hc.1 hc.2 (hP p hp).1 (hP p hp).2 (hg p).1))
  -- leaves are Mersenne
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P), ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  let L := P.filter (fun q => g q ∉ P)
  have exp (q : ℕ) (hq : q ∈ L) : ∃ k, Odd k ∧ q+1 = 2^k := by
    obtain ⟨k,hk⟩ := hleaf q hq
    have qp := (hP q (hLP q hq)).1
    have eq : 2^k-1 = q := by omega
    have kp := Nat.Prime.of_mersenne (p := k) (by simpa [mersenne,eq] using qp)
    have ne : k ≠ 2 := by
      rintro rfl
      have := hmin q (hLP q hq)
      norm_num at hk
      omega
    exact ⟨k,kp.odd_of_ne_two ne,hk⟩
  have gap (q : ℕ) (hq : q ∈ L) (r : ℕ) (hr : r ∈ L) (lt : q < r) : 4*q+3 ≤ r := by
    obtain ⟨k,ko,qk⟩ := exp q hq
    obtain ⟨j,jo,rj⟩ := exp r hr
    have kj : k < j := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      omega
    obtain ⟨t,kt⟩ := ko
    obtain ⟨s,js⟩ := jo
    have pq := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+2 ≤ j by omega)
    rw [pow_add] at pq
    norm_num at pq
    omega
  apply hpath.trans
  change (∏ q ∈ L, β q) ≤ _
  have Xpos : 32 ≤ (X : ℚ) := by exact_mod_cast hX
  by_cases live : L.Nonempty
  · let q := L.min' live
    have qm := L.min'_mem live
    have qL : 4*X-1 ≤ q := hmin q (hLP q qm)
    have tail := tail_bound _ (L.erase q) (16*X-1) rfl (by omega)
      (fun r hr => by
        have mem := Finset.mem_of_mem_erase hr
        have := gap q qm r mem (lt_of_le_of_ne (L.min'_le r mem) (Finset.ne_of_mem_erase hr).symm)
        omega)
      (fun p hp r hr lt => by
        have := gap p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr) lt
        omega)
    rw [←Finset.mul_prod_erase L β qm]
    have bound := mul_le_mul (B_anti (show 2 ≤ 4*X-1 by omega) qL) tail
      (Finset.prod_nonneg (fun r hr => div_nonneg (by positivity) (by
        have := hmin r (hLP r (Finset.mem_of_mem_erase hr))
        have : (1:ℚ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
        linarith))) (by
      have : (1:ℚ) ≤ (↑(4*X-1 : ℕ):ℚ) := by exact_mod_cast (show 1 ≤ 4*X-1 by omega)
      exact div_nonneg (by positivity) (by linarith))
    apply bound.trans
    push_cast [show 1 ≤ 4*X by omega,show 1 ≤ 16*X by omega]
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    nlinarith only [mul_nonneg (show (0:ℚ) ≤ X by linarith) (show (0:ℚ) ≤ 16*X-68 by linarith)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp live,Finset.prod_empty,le_div_iff₀ (by linarith)]
    linarith

lemma sharp_minimum {a b Q j : ℕ} {D : Finset ℕ} (hb : 5 ≤ b) (dist : 4 ≤ a-b)
    (ht : ∀ p ∈ D, p.Prime ∧ p ≠ 2)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p))
    (seed : 2^a+1 = (2^b+1)*Q)
    (bj : b < j) (low : ∀ p ∈ D, 2^j-1 ≤ p) : j = b+1 := by
  by_contra ne
  have sep := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+2 ≤ j by omega)
  rw [pow_add] at sep
  norm_num at sep
  let X := (2:ℕ)^b
  let Y := (2:ℕ)^(a-b)
  have xmin : 32 ≤ X := by exact Nat.pow_le_pow_right (n := 2) (by decide) hb
  have ymin : 16 ≤ Y := by exact Nat.pow_le_pow_right (n := 2) (by decide) dist
  have bound := weight_bound (X := X) ht (by simpa [add_comm] using bal) xmin
    (fun p hp => by have := low p hp; dsimp only [X]; omega)
  have eq : X*Y+1 = (X+1)*Q := by
    dsimp [X,Y]
    rwa [←pow_add,show b+(a-b)=a by omega]
  have eqrat := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at eqrat
  have brat := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at brat
  have den : 0 < ∏ p ∈ D, (p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (ht p hp).1.pos)
  have hQ : 0 < Q := by
    by_contra! hz
    have h0 := Nat.eq_zero_of_le_zero hz
    simp [h0] at eq
  have Qpos : (0:ℚ) < Q := by exact_mod_cast hQ
  have hx : 32 ≤ (X:ℚ) := by exact_mod_cast xmin
  have hy : 16 ≤ (Y:ℚ) := by exact_mod_cast ymin
  have ratio : (∏ p ∈ D, (1+1/(p:ℚ))) = (Y:ℚ)/Q := by
    have form : (∏ p ∈ D, (1+1/(p:ℚ))) = (∏ p ∈ D, (1+(p:ℚ)))/(∏ p ∈ D, (p:ℚ)) := by
      rw [←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have pos : 0 < (p:ℚ) := by exact_mod_cast (ht p hp).1.pos
      field_simp
      ring
    rw [form,div_eq_div_iff den.ne' Qpos.ne']
    simpa [Y,mul_comm] using brat
  rw [ratio,div_le_div_iff₀ Qpos (by linarith)] at bound
  have h := mul_le_mul_of_nonneg_right bound (show 0 ≤ (X:ℚ)+1 by linarith)
  nlinarith only [h,congrArg (fun t : ℚ => t*(8*X+7)) eqrat,
    mul_nonneg (show 0 ≤ (X:ℚ) by linarith) (show 0 ≤ (Y:ℚ)-16 by linarith),hx]

lemma mersenne_parent {a b Q : ℕ} {D : Finset ℕ} (hb : 5 ≤ b) (prime : (b+1).Prime)
    (ht : ∀ p ∈ D, p.Prime ∧ p ≠ 2)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p))
    (seed : 2^a+1 = (2^b+1)*Q) (mem : 2^(b+1)-1 ∈ D) :
    ∃ z ∈ D, 2^(b+1)-1 < z ∧ 2^(b+1)-1 ∣ 1+z := by
  let p := 2^(b+1)-1
  have pp := (ht p mem).1
  have p2 := (ht p mem).2
  have po : 2 < p := lt_of_le_of_ne pp.two_le (Ne.symm p2)
  have eq : p+1 = 2^(b+1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have f := flow (d := 1) ht (by simpa using bal) pp p2 pp.not_dvd_one
  rcases f.mp mem with rq | parent
  · have root : p ∣ 2^a+1 := seed ▸ dvd_mul_of_dvd_right rq _
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr root
    push_cast at hz
    have ha : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) eq
    push_cast at hcast
    rw [ZMod.natCast_self,zero_add] at hcast
    have odd := prime.odd_of_ne_two (by omega)
    have impossible : (1:ZMod p) = -1 := calc
      _ = ((2:ZMod p)^(b+1))^a := by rw [←hcast,one_pow]
      _ = ((2:ZMod p)^a)^(b+1) := by rw [←pow_mul,←pow_mul,mul_comm]
      _ = -1 := by rw [ha,odd.neg_one_pow]
    have z2 : (2:ZMod p)=0 := by linear_combination impossible
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z2)
    exact False.elim ((not_le_of_gt po) (Nat.le_of_dvd (by decide) dv))
  · exact parent

/-- At the smallest candidate base, grafting an extension on the known
squarefree-odd-part solution contradicts Graham's classification. -/
lemma min_base {a b Q : ℕ} {D : Finset ℕ} (hb : 5 ≤ b) (ba : b < a)
    (jp : (b+1).Prime) (mp : (2^(b+1)-1).Prime)
    (ht : ∀ p ∈ D, p.Prime ∧ p ≠ 2)
    (bal : Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p))
    (seed : 2^a+1 = (2^b+1)*Q) : 12 ≤ b := by
  have six : b ≠ 6 := by
    rintro rfl
    let S : Finset ℕ := {3,5,7,13}
    have st : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ 1 := by decide
    have sb : (2^6+1)*(∏ p ∈ S, (1+p)) = 2^(6+1-0)*1*(∏ p ∈ S, p) := by decide
    obtain ⟨union,whole⟩ := glue_tail (k := 0) (d := 1) (by decide) ba
      (by decide) (by decide) st sb ht seed bal
    have eq : (2^a+1)*(∏ p ∈ S ∪ D, (p+1)) = 2^(a+1)*(∏ p ∈ S ∪ D, p) := by
      simpa only [add_comm 1 _,Nat.sub_zero,mul_one] using whole
    rcases core (fun p hp => ⟨(union p hp).1,(union p hp).2.1⟩) eq (by omega) with h | h | h <;> omega
  by_contra! small
  interval_cases b
  · exact (by norm_num : ¬Nat.Prime 6) jp
  · exact six rfl
  · exact (by norm_num : ¬Nat.Prime 8) jp
  · exact (by norm_num : ¬Nat.Prime 9) jp
  · exact (by norm_num : ¬Nat.Prime 10) jp
  · exact (by norm_num : ¬Nat.Prime 2047) mp
  · exact (by norm_num : ¬Nat.Prime 12) jp


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H1 := by
  classical
  intro hmin hext d k hd hd1 dlo dhi dc ng
  let B := fun a : ℕ => max 5 k ≤ a ∧ ∃ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d) ∧
      (2^a+1)*(∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)
  let M := {b : ℕ | B b ∧ ∀ c < b, (∃ m : ℕ, Odd m ∧ b = c*m) → ¬B c}
  let E := fun b : ℕ => {a : ℕ | let Q := (2^a+1)/(2^b+1)
      let P := fun x : ℕ => x.primeFactors.erase 2
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let D := step^[a-b] (P Q)
      (∃ m : ℕ, Odd m ∧ ¬3 ∣ m ∧ a = b*m) ∧ b < a ∧
      12 ≤ b ∧ (b+1).Prime ∧ (2^(b+1)-1).Prime ∧ 2^(b+1)-1 ∈ D ∧
      (∀ p ∈ D, 2^(b+1)-1 ≤ p) ∧
      (∃ z ∈ D, 2^(b+1)-1 < z ∧ 2^(b+1)-1 ∣ 1+z) ∧
      Q*(∏ p ∈ D, (1+p)) = 2^(a-b)*(∏ p ∈ D, p)}
  have mf : M.Finite := hmin d k hd hd1 dlo dhi dc ng
  have ef (b : ℕ) (hm : b ∈ M) : (E b).Finite :=
    hext b ⟨d,k,hd,hd1,dlo,dhi,dc,ng,hm⟩
  apply (mf.biUnion (fun b hb => (ef b hb).insert b)).subset
  intro a ha
  change B a at ha
  let divisor := fun b : ℕ => B b ∧ ∃ m : ℕ, Odd m ∧ a = b*m
  have exists_base : ∃ b, divisor b := ⟨a,ha,1,odd_one,by simp⟩
  let b := Nat.find exists_base
  obtain ⟨hb,m,oddm,am⟩ := Nat.find_spec exists_base
  change B b at hb
  have ab : a = b*m := am
  have minimal : b ∈ M := by
    refine ⟨hb,?_⟩
    intro c cb ⟨n,hn,bn⟩ hc
    have sm : divisor c := ⟨hc,n*m,hn.mul oddm,by rw [ab,bn,mul_assoc]⟩
    exact Nat.find_min exists_base cb sm
  apply Set.mem_iUnion₂.mpr
  refine ⟨b,minimal,?_⟩
  by_cases same : a = b
  · exact Or.inl same
  right
  have ba : b < a := lt_of_le_of_ne (Nat.find_min' exists_base (show divisor a from
    ⟨ha,1,odd_one,by simp⟩)) (Ne.symm same)
  obtain ⟨hbmin,S,st,sb⟩ := hb
  obtain ⟨_,T,tt,tb⟩ := ha
  have dvd : 2^b+1 ∣ (2:ℕ)^a+1 := by
    rw [ab,pow_mul]
    simpa using oddm.nat_add_dvd_pow_add_pow ((2:ℕ)^b) 1
  let Q := (2^a+1)/(2^b+1)
  have seed : 2^a+1 = (2^b+1)*Q := (Nat.mul_div_cancel' dvd).symm
  let D := T \ S
  have sub := support_mono st tt sb tb dvd
  have bal := cancel_tail (le_max_right 5 k |>.trans hbmin) ba.le sub (fun p hp => (st p hp).1)
    seed sb tb (by omega)
  have dt (p : ℕ) (hp : p ∈ D) : p.Prime ∧ p ≠ 2 :=
    ⟨(tt p (Finset.mem_sdiff.mp hp).1).1,(tt p (Finset.mem_sdiff.mp hp).1).2.1⟩
  have mm := tail_min ba seed dt bal
  have qpos : 0 < Q := Nat.div_pos (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ba.le) 1) (by positivity)
  have pows : (2:ℕ)^a = 2^b*2^(a-b) := by rw [←pow_add]; congr 1; omega
  have qb : Q ≤ 2^(a-b)+1 := by
    by_contra! big
    have mul := Nat.mul_le_mul_left (2^b+1) big.le
    rw [pows] at seed
    nlinarith [Nat.two_pow_pos b]
  have can := canonical (a := a-b) (d := 1) qpos qb (T := D)
    (fun p hp => ⟨(dt p hp).1,(dt p hp).2,(dt p hp).1.not_dvd_one⟩)
    (by simpa [D] using bal)
  have P_eq : (fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ 1)) =
      fun x : ℕ => x.primeFactors.erase 2 := by
    funext x
    ext q
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,(Nat.prime_of_mem_primeFactors h.2).not_dvd_one⟩⟩
  have noThree : ¬3 ∣ m := by
    rintro ⟨t,mt⟩
    have ot := (Nat.odd_mul.mp (mt ▸ oddm : Odd (3*t))).2
    obtain ⟨j,_,bj,_,_,least⟩ := mm
    have min5 := le_max_left 5 k |>.trans hbmin
    have lower (p : ℕ) (hp : p ∈ D) : 2^b < p := by
      have := (mersenne_gap min5 bj).trans_le (least p hp)
      omega
    apply no_cubic_chain min5
    exact cubic_chain min5 dt lower bal seed ot (by rw [ab,mt,Nat.mul_assoc])
  change (∃ m : ℕ, Odd m ∧ ¬3 ∣ m ∧ a = b*m) ∧ b < a ∧ _
  refine ⟨⟨m,oddm,noThree,ab⟩,ba,?_⟩
  dsimp only at can
  have ppoint (x : ℕ) : x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ 1) = x.primeFactors.erase 2 := congrFun P_eq x
  simp only [ppoint] at can
  rw [can]
  obtain ⟨j,jp,bj,_,jm,least⟩ := mm
  have m1 : 1 < m := by
    by_contra! bad
    interval_cases m <;> simp_all
  have gap : 4 ≤ a-b := by
    have mult := Nat.mul_le_mul_left b (show 2 ≤ m by omega)
    have min5 := le_max_left 5 k |>.trans hbmin
    omega
  obtain rfl := sharp_minimum (le_max_left 5 k |>.trans hbmin) gap dt bal seed bj least
  have twelve := min_base (le_max_left 5 k |>.trans hbmin) ba jp (dt _ jm).1 dt bal seed
  exact ⟨twelve,jp,(dt _ jm).1,jm,least,mersenne_parent (le_max_left 5 k |>.trans hbmin) jp dt bal seed jm,bal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R4
