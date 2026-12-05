import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1

/-!
# Sources of the third repeated prime in the 65537 branch

For all seventy candidate primes, all of the required power comes from
simple prime shifts. The two obligations distinguish a shift carrying two
copies from distinct shifts carrying a single copy each. The finite
certificates also give an explicit divisor of the valuation in every row.

The unitary product identity is due to Adam McCarter. The 3967 prime pair
is from the reductions of jjbaloo2023 and npnelson. The 65537 obstruction
is from connoranderson. This builds on Neon's parent reduction and the
shared certificates from Kevin, Neon, Fable, KimiK and Codex on The HOMIES
BOARD. The witnesses below are checked with exact arithmetic.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1_H3_R1
open Finset OMA.R_Erdos1052_erdos_1052_R1
private theorem cast_minus_one {p e q : ℕ} :
    q ∣ 1+p^e ↔ (p : ZMod q)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, b, e =>
    let t := mpow m k (b*b%m) (e/2)
    if e%2=0 then t else b*t%m

private theorem mpow_cast {m : ℕ} (k b e : ℕ) (bound : e<2^k) :
    ((mpow m k b e : ℕ) : ZMod m)=(b : ZMod m)^e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with even
    · rw [ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      congr 1
      omega
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih _ _ (by omega),ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul]
      rw [←pow_succ']
      congr 1
      omega

private theorem component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r∈n.primeFactors) : (1+r^n.factorization r)∣2*n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1+i^n.factorization i) hr

private theorem distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q≠2) (eq1 : n.factorization q=1) (ne : p≠r)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors)
    (pays : q∣1+r^n.factorization r) : ¬q∣1+p^n.factorization p := by
  intro div
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at both
  have square : q^2∣2*n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega



private def allowed : List ℕ := [
    20047, 20089, 20107, 20347, 20407, 20509, 20611, 20641, 20707, 20809,
    20947, 21031, 21169, 21187, 21397, 21481, 21589, 21601, 21661, 21787,
    21859, 22027, 22051, 22111, 22129, 22147, 22447, 22531, 22717, 22741,
    22777, 22921, 23011, 23071, 23131, 23431, 23509, 23581, 23929, 24391,
    24517, 24799, 24979, 25189, 25411, 25609, 25621, 25819, 26029, 26041,
    26119, 26479, 26701, 27361, 27751, 28549, 28729, 29209, 29221, 29671,
    30319, 30781, 30859, 31771, 32191, 32779, 33301, 34939, 35149, 35311]

private structure Facts (n w : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  rep : ∀ p : ℕ, p∈({3967,65537,w}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  wm : w∈allowed
  small : ∀ q : ℕ, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)
  mod3 : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈({3967,65537,w}:Finset ℕ)
  known : ∀ p∈([3,5,7,19,31,223,607,8191,16381,19423,63487]:List ℕ),p∣n

private theorem wbig {n w : ℕ} (h : Facts n w) : 20047≤w ∧ w≤35311 :=
  (show ∀ p∈allowed, 20047≤p ∧ p≤35311 by decide +kernel) w h.wm

private theorem out {n w p : ℕ} (h : Facts n w) (a : p≠3967) (b : p≠65537)
    (c : p∉allowed) : p∉({3967,65537,w}:Finset ℕ) := by
  intro member
  rcases (by simpa only [mem_insert,mem_singleton] using member : p=3967 ∨ p=65537 ∨ p=w) with x|x|x
  · exact a x
  · exact b x
  · exact c (x ▸ h.wm)

private theorem simple {n w p : ℕ} (h : Facts n w) (pr : p.Prime) (pn : p∣n)
    (p2 : p≠2) (off : p∉({3967,65537,w}:Finset ℕ)) : n.factorization p=1 := by
  have pos := pr.factorization_pos_of_dvd h.perfect.2.ne' pn
  by_contra ne
  exact off ((h.rep p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr
    (by clear * - pos ne; omega)⟩)

private theorem force_factor {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : p∈n.primeFactors)
    (qp : q.Prime) (q2 : q≠2) (d : q∣1+p^n.factorization p) : q∣n :=
  ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left (d.trans (component hn pm))

private theorem prime_mem {n w p : ℕ} (h : Facts n w) (pr : p.Prime) (pn : p∣n) : p∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pr,pn,h.perfect.2.ne'⟩

private theorem repeated_mem {n w p : ℕ} (h : Facts n w) (pm : p∈({3967,65537,w}:Finset ℕ)) :
    p∈n.primeFactors := by
  obtain ⟨pr,_,sq⟩ := (h.rep p).mp pm
  exact prime_mem h pr ((dvd_pow_self p (by decide : 2≠0)).trans sq)

private theorem occupied {n w p r s : ℕ} (h : Facts n w) (rp : r.Prime) (r2 : r≠2)
    (rn : r∣n) (ro : r∉({3967,65537,w}:Finset ℕ)) (sp : s.Prime) (s2 : s≠2)
    (sn : s∣n) (so : s∉({3967,65537,w}:Finset ℕ)) (d : r∣1+s)
    (pm : p∈n.primeFactors) (ne : p≠s) : ¬r∣1+p^n.factorization p :=
  distinct_source h.perfect rp r2 (simple h rp rn r2 ro) ne pm (prime_mem h sp sn)
    (by simpa only [simple h sp sn s2 so,pow_one] using d)


private def primeTable : List (ℕ × ℕ × List ℕ) := [
    (2,0,[]), (3,0,[]), (5,0,[]),
    (7,0,[]), (11,0,[]), (13,0,[]),
    (17,0,[]), (19,0,[]), (23,0,[]),
    (29,0,[]), (31,0,[]), (37,0,[]),
    (41,0,[]), (43,0,[]), (47,0,[]),
    (53,0,[]), (59,0,[]), (61,0,[]),
    (67,0,[]), (71,0,[]), (73,0,[]),
    (79,0,[]), (83,0,[]), (89,0,[]),
    (97,0,[]), (101,2,[2, 2, 5, 5]), (103,5,[2, 3, 17]),
    (107,2,[2, 53]), (109,6,[2, 2, 3, 3, 3]), (113,3,[2, 2, 2, 2, 7]),
    (127,3,[2, 3, 3, 7]), (137,3,[2, 2, 2, 17]), (139,2,[2, 3, 23]),
    (149,2,[2, 2, 37]), (157,5,[2, 2, 3, 13]), (163,2,[2, 3, 3, 3, 3]),
    (167,5,[2, 83]), (181,2,[2, 2, 3, 3, 5]), (191,19,[2, 5, 19]),
    (193,5,[2, 2, 2, 2, 2, 2, 3]), (199,3,[2, 3, 3, 11]), (233,3,[2, 2, 2, 29]),
    (241,7,[2, 2, 2, 2, 3, 5]), (251,6,[2, 5, 5, 5]), (257,3,[2, 2, 2, 2, 2, 2, 2, 2]),
    (271,6,[2, 3, 3, 3, 5]), (311,17,[2, 5, 31]), (331,3,[2, 3, 5, 11]),
    (337,10,[2, 2, 2, 2, 3, 7]), (353,3,[2, 2, 2, 2, 2, 11]), (373,2,[2, 2, 3, 31]),
    (379,2,[2, 3, 3, 3, 7]), (397,5,[2, 2, 3, 3, 11]), (409,21,[2, 2, 2, 3, 17]),
    (419,2,[2, 11, 19]), (421,2,[2, 2, 3, 5, 7]), (433,5,[2, 2, 2, 2, 3, 3, 3]),
    (449,3,[2, 2, 2, 2, 2, 2, 7]), (457,13,[2, 2, 2, 3, 19]), (461,2,[2, 2, 5, 23]),
    (463,3,[2, 3, 7, 11]), (503,5,[2, 251]), (509,2,[2, 2, 127]),
    (547,2,[2, 3, 7, 13]), (557,2,[2, 2, 139]), (571,3,[2, 3, 5, 19]),
    (577,5,[2, 2, 2, 2, 2, 2, 3, 3]), (593,3,[2, 2, 2, 2, 37]), (617,3,[2, 2, 2, 7, 11]),
    (641,3,[2, 2, 2, 2, 2, 2, 2, 5]), (661,2,[2, 2, 3, 5, 11]), (677,2,[2, 2, 13, 13]),
    (691,3,[2, 3, 5, 23]), (769,11,[2, 2, 2, 2, 2, 2, 2, 2, 3]), (797,2,[2, 2, 199]),
    (829,2,[2, 2, 3, 3, 23]), (839,11,[2, 419]), (929,3,[2, 2, 2, 2, 2, 29]),
    (977,3,[2, 2, 2, 2, 61]), (991,6,[2, 3, 3, 5, 11]), (997,7,[2, 2, 3, 83]),
    (1061,2,[2, 2, 5, 53]), (1103,5,[2, 19, 29]), (1153,5,[2, 2, 2, 2, 2, 2, 2, 3, 3]),
    (1217,3,[2, 2, 2, 2, 2, 2, 19]), (1249,7,[2, 2, 2, 2, 2, 3, 13]), (1297,10,[2, 2, 2, 2, 3, 3, 3, 3]),
    (1327,3,[2, 3, 13, 17]), (1409,3,[2, 2, 2, 2, 2, 2, 2, 11]), (1499,2,[2, 7, 107]),
    (2011,3,[2, 3, 5, 67]), (2207,5,[2, 1103]), (2273,3,[2, 2, 2, 2, 2, 71]),
    (2293,2,[2, 2, 3, 191]), (2297,5,[2, 2, 2, 7, 41]), (2393,3,[2, 2, 2, 13, 23]),
    (2543,5,[2, 31, 41]), (2551,6,[2, 3, 5, 5, 17]), (2593,7,[2, 2, 2, 2, 2, 3, 3, 3, 3]),
    (2609,3,[2, 2, 2, 2, 163]), (2671,7,[2, 3, 5, 89]), (2687,5,[2, 17, 79]),
    (2689,19,[2, 2, 2, 2, 2, 2, 2, 3, 7]), (2753,3,[2, 2, 2, 2, 2, 2, 43]), (3049,11,[2, 2, 2, 3, 127]),
    (3089,3,[2, 2, 2, 2, 193]), (3329,3,[2, 2, 2, 2, 2, 2, 2, 2, 13]), (3331,3,[2, 3, 3, 5, 37]),
    (3469,2,[2, 2, 3, 17, 17]), (3709,2,[2, 2, 3, 3, 103]), (3733,2,[2, 2, 3, 311]),
    (4021,2,[2, 2, 3, 5, 67]), (4211,6,[2, 5, 421]), (4339,10,[2, 3, 3, 241]),
    (4481,3,[2, 2, 2, 2, 2, 2, 2, 5, 7]), (4657,15,[2, 2, 2, 2, 3, 97]), (5087,5,[2, 2543]),
    (5153,5,[2, 2, 2, 2, 2, 7, 23]), (5237,3,[2, 2, 7, 11, 17]), (5297,3,[2, 2, 2, 2, 331]),
    (5471,7,[2, 5, 547]), (5507,2,[2, 2753]), (5557,2,[2, 2, 3, 463]),
    (5783,7,[2, 7, 7, 59]), (5953,7,[2, 2, 2, 2, 2, 2, 3, 31]), (6353,3,[2, 2, 2, 2, 397]),
    (6367,3,[2, 3, 1061]), (6661,6,[2, 2, 3, 3, 5, 37]), (6841,22,[2, 2, 2, 3, 3, 5, 19]),
    (6961,13,[2, 2, 2, 2, 3, 5, 29]), (7681,17,[2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]), (7937,3,[2, 2, 2, 2, 2, 2, 2, 2, 31]),
    (8081,3,[2, 2, 2, 2, 5, 101]), (8297,3,[2, 2, 2, 17, 61]), (9413,3,[2, 2, 13, 181]),
    (10321,7,[2, 2, 2, 2, 3, 5, 43]), (10831,7,[2, 3, 5, 19, 19]), (11093,2,[2, 2, 47, 59]),
    (11113,13,[2, 2, 2, 3, 463]), (11777,3,[2, 2, 2, 2, 2, 2, 2, 2, 2, 23]), (11969,3,[2, 2, 2, 2, 2, 2, 11, 17]),
    (12409,7,[2, 2, 2, 3, 11, 47]), (13681,22,[2, 2, 2, 2, 3, 3, 5, 19]), (15361,7,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]),
    (15391,12,[2, 3, 3, 3, 3, 5, 19]), (16651,2,[2, 3, 3, 5, 5, 37]), (19457,3,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19]),
    (25121,3,[2, 2, 2, 2, 2, 5, 157]), (26561,3,[2, 2, 2, 2, 2, 2, 5, 83]), (26849,3,[2, 2, 2, 2, 2, 839]),
    (30977,3,[2, 2, 2, 2, 2, 2, 2, 2, 11, 11]), (33409,7,[2, 2, 2, 2, 2, 2, 2, 3, 3, 29]), (35401,13,[2, 2, 2, 3, 5, 5, 59]),
    (40961,3,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5]), (59729,3,[2, 2, 2, 2, 3733]), (110569,29,[2, 2, 2, 3, 17, 271]),
    (160001,3,[2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5]), (172433,3,[2, 2, 2, 2, 13, 829]), (228097,5,[2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11]),
    (434561,3,[2, 2, 2, 2, 2, 2, 2, 5, 7, 97]), (505409,3,[2, 2, 2, 2, 2, 2, 53, 149]), (741137,3,[2, 2, 2, 2, 11, 4211]),
    (859841,3,[2, 2, 2, 2, 2, 2, 5, 2687]), (1573709,2,[2, 2, 397, 991]), (4365089,12,[2, 2, 2, 2, 2, 7, 13, 1499]),
    (7282577,3,[2, 2, 2, 2, 7, 7, 7, 1327]), (10595839,6,[2, 3, 11, 37, 4339]), (84766711,15,[2, 3, 5, 7, 29, 31, 449]),
    (116521231,3,[2, 3, 5, 7, 17, 127, 257]), (169533421,6,[2, 2, 3, 5, 7, 29, 31, 449]), (206338861,10,[2, 2, 3, 3, 3, 5, 7, 13, 13, 17, 19]),
    (233042461,2,[2, 2, 3, 5, 7, 17, 127, 257]), (266135521,26,[2, 2, 2, 2, 2, 3, 5, 7, 103, 769]), (286298521,13,[2, 2, 2, 3, 5, 997, 2393]),
    (311716681,17,[2, 2, 2, 3, 5, 11, 107, 2207]), (311975221,6,[2, 2, 3, 5, 23, 181, 1249]), (328217821,11,[2, 2, 3, 5, 7, 23, 61, 557]),
    (338754421,6,[2, 2, 3, 3, 3, 5, 19, 137, 241]), (339066841,47,[2, 2, 2, 3, 5, 7, 29, 31, 449]), (385059001,7,[2, 2, 2, 3, 5, 5, 5, 37, 3469]),
    (407522701,2,[2, 2, 3, 3, 5, 5, 13, 61, 571]), (412677721,31,[2, 2, 2, 3, 3, 3, 5, 7, 13, 13, 17, 19]), (459620881,7,[2, 2, 2, 2, 3, 5, 31, 163, 379]),
    (623433361,14,[2, 2, 2, 2, 3, 5, 11, 107, 2207]), (61913992548481,11,[2, 2, 2, 2, 2, 2, 2, 3, 5, 31, 661, 1573709]), (123827985096961,7,[2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 31, 661, 1573709])]

private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p≤100 then p.Prime else
    p-1<2^48 ∧ fs.prod=p-1 ∧ mpow p 48 g (p-1)=1 ∧
    ∀ f ∈ fs, f<p ∧ f∈recordedPrimes ∧ mpow p 48 g ((p-1)/f)%p ≠ 1%p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

private theorem prime_from_table (p : ℕ) (mem : p∈recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x,g,fs⟩,row,eq⟩ := List.mem_map.mp mem
    change x=p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim,fac,one,less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m:=p) 48 g (p-1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [←fac] at hd
      obtain ⟨v,hv,fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt,member,ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p-1) f
      have val := mpow_cast (m:=p) 48 g ((p-1)/f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private def outside (q : ℕ) : Prop := q≠3967 ∧ q≠65537 ∧ q∉allowed
private instance (q : ℕ) : Decidable (outside q) := by unfold outside; infer_instance

private def terminal (x q : ℕ) : Prop :=
  (q<2224 ∧ q∉({2,3,5,7,19,31,223,607}:Finset ℕ)) ∨
  (q%3=2 ∧ q≠5 ∧ outside q) ∨
  (q=3 ∧ x≠5) ∨ (q=5 ∧ x≠19) ∨ (q=7 ∧ x≠223) ∨ (q=19 ∧ x≠607) ∨ (q=31 ∧ x≠63487) ∨ (q=607 ∧ x≠19423) ∨ (q=8191 ∧ x≠16381)
private instance (x q : ℕ) : Decidable (terminal x q) := by unfold terminal; infer_instance

private theorem terminal_excludes {n w : ℕ} (h : Facts n w) {x q : ℕ}
    (xm : x∈n.primeFactors) (pr : q.Prime) (q2 : 2<q) (qn : q∣n)
    (stop : terminal x q) : ¬q∣1+x^n.factorization x := by
  rcases stop with hh|hh|hh|hh|hh|hh|hh|hh|hh
  · exact (hh.2 (h.small q pr qn hh.1)).elim
  · obtain ⟨mod,q5,o⟩ := hh
    exact ((out h o.1 o.2.1 o.2.2) (h.mod3 q pr (by omega) q5 mod qn)).elim
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=3) (s:=5) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=5) (s:=19) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=7) (s:=223) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=19) (s:=607) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=31) (s:=63487) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=607) (s:=19423) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne
  · obtain ⟨rfl,ne⟩ := hh
    exact occupied h (r:=8191) (s:=16381) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by norm_num) (by decide) (h.known _ (by decide))
      (out h (by decide) (by decide) (by decide)) (by decide) xm ne

private def pathOK (x q : ℕ) : List ℕ → Bool
  | [] => decide (terminal x q)
  | y::ys => decide (outside q ∧ y∈recordedPrimes ∧ 2<y ∧ y∣1+q) && pathOK q y ys

private theorem chain_contradiction {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q, q.Prime → q∣n → outside q → 2<q → n.factorization q=1)
    (endcase : ∀ x q, x∈n.primeFactors → q.Prime → 2<q → q∣n →
      terminal x q → ¬q∣1+x^n.factorization x)
    {x q : ℕ} (xp : x∈n.primeFactors) (hq : q.Prime) (q2 : 2<q)
    (div : q∣1+x^n.factorization x) (pa : List ℕ) (ok : pathOK x q pa=true) : False := by
  have qn : q∣n := ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (div.trans (component hn xp))
  induction pa generalizing x q with
  | nil =>
    have flag : terminal x q := of_decide_eq_true ok
    exact endcase x q xp hq q2 qn flag div
  | cons r rs ih =>
    simp only [pathOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨out,mem,r2,rd⟩,tailOK⟩ := ok
    have hr := prime_from_table r mem
    have qmem := Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩
    have pays : r∣1+q^n.factorization q := by rw [simple q hq qn out q2,pow_one]; exact rd
    have rn : r∣n := ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
      (pays.trans (component hn qmem))
    exact ih qmem hr r2 pays tailOK rn




private def evidence : List ((ℕ × ℕ) × List ℕ) := [
    ((20047,1),[7]), ((20047,2),[5]), ((20047,4),[2593, 1297]),
    ((20047,8),[241]), ((20089,1),[5]), ((20089,2),[101]),
    ((20107,1),[11]), ((20107,2),[5]), ((20107,4),[409]),
    ((20107,8),[59729]), ((20107,16),[97]), ((20107,32),[193]),
    ((20107,64),[257]), ((20347,1),[5087]), ((20347,2),[5]),
    ((20347,4),[17]), ((20347,8),[3089]), ((20407,1),[2551, 11]),
    ((20407,2),[5]), ((20407,4),[233]), ((20407,8),[17]),
    ((20407,16),[353]), ((20407,32),[2689, 5]), ((20407,64),[257]),
    ((20407,128),[160001]), ((20509,1),[5]), ((20509,2),[13]),
    ((20509,4),[137]), ((20509,8),[17]), ((20509,16),[97]),
    ((20509,32),[3329]), ((20611,1),[5153]), ((20611,2),[1217]),
    ((20611,4),[89]), ((20611,8),[17]), ((20611,16),[353]),
    ((20641,1),[10321, 13]), ((20641,2),[6661, 3331, 7]), ((20707,1),[31]),
    ((20707,2),[5]), ((20707,4),[110569, 5]), ((20707,8),[577]),
    ((20707,16),[97]), ((20809,1),[5]), ((20809,2),[11969]),
    ((20809,4),[337]), ((20809,8),[257]), ((20809,16),[97]),
    ((20809,32),[193]), ((20947,1),[5237]), ((20947,2),[5]),
    ((21031,1),[11]), ((21031,2),[241]), ((21031,4),[17]),
    ((21031,8),[97]), ((21169,1),[5]), ((21169,2),[13]),
    ((21187,1),[5297]), ((21187,2),[5]), ((21187,4),[193]),
    ((21187,8),[17]), ((21187,16),[353]), ((21187,32),[449]),
    ((21187,64),[257]), ((21397,1),[13]), ((21397,2),[5]),
    ((21397,4),[89]), ((21397,8),[17]), ((21481,1),[23]),
    ((21481,2),[13]), ((21481,4),[41]), ((21481,8),[17]),
    ((21589,1),[5]), ((21589,2),[233042461, 116521231, 7282577]), ((21601,1),[7]),
    ((21601,2),[13]), ((21601,4),[113]), ((21601,8),[17]),
    ((21601,16),[97]), ((21601,32),[30977]), ((21601,64),[257]),
    ((21661,1),[10831, 677]), ((21661,2),[89]), ((21787,1),[13]),
    ((21787,2),[5]), ((21859,1),[5]), ((21859,2),[53]),
    ((21859,4),[26849]), ((21859,8),[17]), ((21859,16),[97]),
    ((21859,32),[577]), ((21859,64),[2689, 5]), ((21859,128),[257]),
    ((22027,1),[5507]), ((22027,2),[5]), ((22051,1),[37]),
    ((22051,2),[109]), ((22051,4),[17]), ((22051,8),[337]),
    ((22051,16),[228097, 13]), ((22111,1),[691]), ((22111,2),[373]),
    ((22129,1),[5]), ((22129,2),[101]), ((22129,4),[73]),
    ((22129,8),[17]), ((22129,16),[449]), ((22129,32),[1409]),
    ((22129,64),[641]), ((22129,128),[257]), ((22147,1),[7]),
    ((22147,2),[5]), ((22147,4),[233]), ((22447,1),[23]),
    ((22447,2),[5]), ((22531,1),[43]), ((22531,2),[797]),
    ((22531,4),[113]), ((22531,8),[17]), ((22531,16),[859841]),
    ((22717,1),[37]), ((22717,2),[5]), ((22717,4),[41]),
    ((22717,8),[17]), ((22717,16),[97]), ((22717,32),[449]),
    ((22717,64),[1153]), ((22717,128),[257]), ((22741,1),[83]),
    ((22741,2),[457]), ((22741,4),[41]), ((22741,8),[17]),
    ((22741,16),[2593, 1297]), ((22741,32),[193]), ((22741,64),[641]),
    ((22741,128),[257]), ((22777,1),[7]), ((22777,2),[5]),
    ((22777,4),[449]), ((22777,8),[17]), ((22777,16),[929]),
    ((22777,32),[434561]), ((22921,1),[73]), ((22921,2),[12409, 5]),
    ((22921,4),[113]), ((22921,8),[17]), ((22921,16),[449]),
    ((23011,1),[11]), ((23011,2),[97]), ((23011,4),[617]),
    ((23011,8),[17]), ((23071,1),[7]), ((23071,2),[266135521, 181]),
    ((23071,4),[17]), ((23131,1),[5783]), ((23131,2),[37]),
    ((23131,4),[73]), ((23131,8),[17]), ((23131,16),[97]),
    ((23131,32),[193]), ((23131,64),[1153]), ((23431,1),[29]),
    ((23431,2),[13]), ((23509,1),[5]), ((23509,2),[13]),
    ((23509,4),[17]), ((23581,1),[13]), ((23581,2),[9413]),
    ((23581,4),[17]), ((23581,8),[4657, 17]), ((23581,16),[5953, 13]),
    ((23581,32),[193]), ((23929,1),[5]), ((23929,2),[286298521, 6367, 199]),
    ((23929,4),[89]), ((23929,8),[17]), ((23929,16),[97]),
    ((23929,32),[769]), ((24391,1),[3049, 5]), ((24391,2),[17]),
    ((24391,4),[457]), ((24391,8),[505409]), ((24517,1),[13]),
    ((24517,2),[5]), ((24799,1),[5]), ((24799,2),[13]),
    ((24799,4),[97]), ((24799,8),[741137]), ((24979,1),[5]),
    ((24979,2),[311975221, 13]), ((24979,4),[97]), ((24979,8),[17]),
    ((24979,16),[26561]), ((24979,32),[641]), ((24979,64),[257]),
    ((24979,128),[7937]), ((25189,1),[5]), ((25189,2),[13]),
    ((25411,1),[6353]), ((25411,2),[17]), ((25609,1),[5]),
    ((25609,2),[61]), ((25609,4),[137]), ((25609,8),[17]),
    ((25621,1),[23]), ((25621,2),[328217821, 2671, 167]), ((25621,4),[17]),
    ((25621,8),[593]), ((25819,1),[5]), ((25819,2),[17]),
    ((25819,4),[193]), ((26029,1),[5]), ((26029,2),[338754421, 31]),
    ((26029,4),[17]), ((26041,1),[29]), ((26041,2),[339066841, 169533421, 84766711, 10595839, 5]),
    ((26041,4),[172433]), ((26041,8),[17]), ((26041,16),[97]),
    ((26041,32),[19457]), ((26041,64),[257]), ((26041,128),[11777]),
    ((26119,1),[5]), ((26119,2),[61]), ((26119,4),[8081]),
    ((26119,8),[17]), ((26479,1),[5]), ((26479,2),[2609]),
    ((26701,1),[13]), ((26701,2),[11113, 5557, 7]), ((27361,1),[13681, 6841, 11]),
    ((27361,2),[101]), ((27361,4),[17]), ((27751,1),[3469, 5]),
    ((27751,2),[385059001, 4021, 2011]), ((27751,4),[35401, 31]), ((27751,8),[17]),
    ((27751,16),[2273]), ((28549,1),[5]), ((28549,2),[407522701, 139]),
    ((28549,4),[8297]), ((28549,8),[17]), ((28729,1),[5]),
    ((28729,2),[412677721, 206338861, 37]), ((28729,4),[137]), ((28729,8),[433]),
    ((29209,1),[5]), ((29209,2),[2293, 31]), ((29221,1),[19]),
    ((29221,2),[509]), ((29221,4),[17]), ((29671,1),[3709, 5]),
    ((29671,2),[13]), ((30319,1),[5]), ((30319,2),[459620881, 7]),
    ((30319,4),[17]), ((30319,8),[113]), ((30319,16),[97]),
    ((30319,32),[4481]), ((30781,1),[15391, 13]), ((30781,2),[29]),
    ((30781,4),[353]), ((30781,8),[17]), ((30781,16),[2593, 1297]),
    ((30781,32),[193]), ((30781,64),[257]), ((30859,1),[5]),
    ((30859,2),[17]), ((30859,4),[41]), ((31771,1),[13]),
    ((31771,2),[11093]), ((31771,4),[17]), ((32191,1),[503]),
    ((32191,2),[929]), ((32191,4),[25121]), ((32191,8),[17]),
    ((32779,1),[5]), ((32779,2),[461]), ((32779,4),[977]),
    ((32779,8),[17]), ((32779,16),[1249]), ((32779,32),[257]),
    ((32779,64),[33409, 5]), ((33301,1),[16651, 23]), ((33301,2),[13]),
    ((33301,4),[17]), ((33301,8),[4481]), ((33301,16),[97]),
    ((33301,32),[193]), ((33301,64),[641]), ((33301,128),[257]),
    ((33301,256),[15361, 7681, 23]), ((33301,512),[40961]), ((34939,1),[5]),
    ((34939,2),[13]), ((34939,4),[457]), ((35149,1),[5]),
    ((35149,2),[6961, 59]), ((35311,1),[2207]), ((35311,2),[623433361, 311716681, 2297]),
    ((35311,4),[17]), ((35311,8),[433]), ((35311,16),[193]),
    ((3967,4),[123827985096961, 61913992548481, 5471]), ((65537,1),[3]), ((65537,2),[5]),
    ((65537,4),[17]), ((65537,8),[257]), ((65537,16),[4365089]),
    ((65537,32),[1409]), ((65537,64),[641])]

private def excluded : List (ℕ × ℕ) := evidence.map Prod.fst

private def valid (w d : ℕ) (path : List ℕ) : Prop :=
  match path with
  | [] => False
  | q::rest => q∈recordedPrimes ∧ 2<q ∧ d<4096 ∧ mpow q 12 w d=q-1 ∧ pathOK w q rest=true

private instance (w d : ℕ) (path : List ℕ) : Decidable (valid w d path) := by
  cases path <;> unfold valid <;> infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
private theorem evidence_valid : ∀ t ∈ evidence, valid t.1.1 t.1.2 t.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- Each listed d excludes every valuation of the form d times an odd number. -/
private theorem reject {n w x : ℕ} (h : Facts n w) (xm : x∈n.primeFactors) :
    ∀ d, (x,d)∈excluded → ∀ t, n.factorization x≠d*(2*t+1) := by
  have simpFact (q : ℕ) (qp : q.Prime) (qn : q∣n) (o : outside q) (q2 : 2<q) :
      n.factorization q=1 := simple h qp qn (by omega) (out h o.1 o.2.1 o.2.2)
  intro d hrow t exp
  obtain ⟨⟨key,pa⟩,row,eq⟩ := List.mem_map.mp hrow
  change key=(x,d) at eq
  subst key
  have good := evidence_valid _ row
  cases pa with
  | nil => exact good
  | cons q rest =>
    obtain ⟨mem,q2,bound,mval,path⟩ := good
    have hq := prime_from_table q mem
    have modval := mpow_cast (m:=q) 12 x d bound
    rw [mval,Nat.cast_sub (Nat.le_of_lt hq.one_lt),ZMod.natCast_self,Nat.cast_one,zero_sub] at modval
    have pay : q∣1+x^n.factorization x := by
      apply cast_minus_one.mpr
      rw [exp,pow_mul,←modval]
      exact (show Odd (2*t+1) from ⟨t,by omega⟩).neg_one_pow
    exact chain_contradiction h.perfect simpFact (fun _ _ => terminal_excludes h) xm hq q2 pay rest path

private theorem double_dvd {e d : ℕ} (div : d∣e) (forbidden : ∀ t, e≠d*(2*t+1)) : 2*d∣e := by
  obtain ⟨k,rfl⟩ := div
  have even : k%2=0 := by
    by_contra h
    exact forbidden (k/2) (congrArg (fun i => d*i) (by omega))
  refine ⟨k/2,?_⟩
  calc
    d*k = d*(2*(k/2)) := congrArg (fun i => d*i) (by omega)
    _ = (2*d)*(k/2) := by ring

private theorem power_dvd {w e : ℕ} (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1))
    (k : ℕ) (covered : ∀ j<k, (w,2^j)∈excluded) : 2^k∣e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact double_dvd (ih (fun j hj => covered j (by omega))) (reject _ (covered k (by omega)))

private def bounds : List (ℕ × ℕ) := [
    (20047,4), (20089,2), (20107,7), (20347,4), (20407,8), (20509,6),
    (20611,5), (20641,2), (20707,5), (20809,6), (20947,2), (21031,4),
    (21169,2), (21187,7), (21397,4), (21481,4), (21589,2), (21601,7),
    (21661,2), (21787,2), (21859,8), (22027,2), (22051,5), (22111,2),
    (22129,8), (22147,3), (22447,2), (22531,5), (22717,8), (22741,8),
    (22777,6), (22921,5), (23011,4), (23071,3), (23131,7), (23431,2),
    (23509,3), (23581,6), (23929,6), (24391,4), (24517,2), (24799,4),
    (24979,8), (25189,2), (25411,2), (25609,4), (25621,4), (25819,3),
    (26029,3), (26041,8), (26119,4), (26479,2), (26701,2), (27361,3),
    (27751,5), (28549,4), (28729,4), (29209,2), (29221,3), (29671,2),
    (30319,6), (30781,7), (30859,3), (31771,3), (32191,4), (32779,7),
    (33301,10), (34939,3), (35149,2), (35311,5), (65537,7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem coverage : ∀ row ∈ bounds, ∀ j : Fin row.2, (row.1,2^j.val)∈excluded := by
  decide +kernel

/-- Apply this to valuation_exclusions for the original support at n. -/
private theorem valuation_bound {w e k : ℕ} (row : (w,k)∈bounds)
    (reject : ∀ d, (w,d)∈excluded → ∀ t, e≠d*(2*t+1)) : 2^k∣e :=
  power_dvd reject k (fun j hj => coverage (w,k) row ⟨j,hj⟩)


private def floorExp (w : ℕ) : ℕ := ((bounds.lookup w).getD 0)

private theorem listed_bound : ∀ w∈allowed, (w,floorExp w)∈bounds ∧ 2≤floorExp w := by decide +kernel

private theorem fixed {n w : ℕ} (h : Facts n w)
    (cases : n.factorization 3967%8=4 ∨ n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) :
    (n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) ∧ 128∣n.factorization 65537 := by
  have d := reject h (repeated_mem h (p:=3967) (by simp)) 4 (by decide +kernel)
  have rest := cases.resolve_left (by
    intro eq
    apply d (n.factorization 3967/8)
    omega)
  exact ⟨rest,valuation_bound (w:=65537) (k:=7) (by decide) (reject h (repeated_mem h (p:=65537) (by simp)))⟩

private def cycles : List (ℕ × ℕ) := [
    (20047,10023), (20089,2511), (20107,10053), (20347,10173), (20407,10203), (20509,5127), (20611,10305),
    (20641,645), (20707,10353), (20809,2601), (20947,10473), (21031,10515), (21169,1323), (21187,10593),
    (21397,5349), (21481,2685), (21589,5397), (21601,675), (21661,5415), (21787,10893), (21859,10929),
    (22027,11013), (22051,11025), (22111,11055), (22129,1383), (22147,11073), (22447,11223), (22531,11265),
    (22717,5679), (22741,5685), (22777,2847), (22921,2865), (23011,11505), (23071,11535), (23131,11565),
    (23431,11715), (23509,5877), (23581,5895), (23929,2991), (24391,12195), (24517,6129), (24799,12399),
    (24979,12489), (25189,6297), (25411,12705), (25609,3201), (25621,6405), (25819,12909), (26029,6507),
    (26041,3255), (26119,13059), (26479,13239), (26701,6675), (27361,855), (27751,13875), (28549,7137),
    (28729,3591), (29209,3651), (29221,7305), (29671,14835), (30319,15159), (30781,7695), (30859,15429),
    (31771,15885), (32191,16095), (32779,16389), (33301,8325), (34939,17469), (35149,8787), (35311,17655)]

private def period (w : ℕ) := (cycles.lookup w).getD 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem cycle_table : ∀ w∈allowed, let d := period w
    d%2=1 ∧ 32*d<2^21 ∧ mpow w 21 2 (16*d)=1 ∧
    mpow w 21 3967 (32*d)=1 ∧ mpow w 21 65537 (32*d)=1 := by decide +kernel

private theorem no_payment {w x e k d : ℕ} (big : 2<w) (div : k∣e) (odd : Odd d)
    (lim : k*d<2^21) (cycle : mpow w 21 x (k*d)=1) : ¬w∣1+x^e := by
  let : Fact (2<w) := ⟨big⟩
  have cast := mpow_cast (m:=w) 21 x (k*d) lim
  rw [cycle] at cast
  have done : ((x:ZMod w)^k)^d=1 := by simpa only [←pow_mul,Nat.cast_one] using cast.symm
  rintro pay
  obtain ⟨j,rfl⟩ := div
  have neg := cast_minus_one.mp pay
  rw [pow_mul] at neg
  have same : (((x:ZMod w)^k)^(j*d)) = -1 := by rw [pow_mul,neg,odd.neg_one_pow]
  have one : (((x:ZMod w)^k)^(j*d)) = 1 := by rw [Nat.mul_comm j d,pow_mul,done,one_pow]
  exact ZMod.neg_one_ne_one (same.symm.trans one)

private def suppliers (n w : ℕ) := n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1)

private theorem pure {n w : ℕ} (h : Facts n w) (a : 16∣n.factorization 2)
    (b : 32∣n.factorization 3967) (c : 32∣n.factorization 65537) :
    w^n.factorization w∣∏ p∈suppliers n w,(p+1) := by
  classical
  obtain ⟨od,lim,c2,c3967,c65537⟩ := cycle_table _ h.wm
  have odd : Odd (period w) := ⟨period w/2,by omega⟩
  have big : 2<w := by have := (wbig h).1; omega
  have pw := ((h.rep w).mp (by simp)).1
  let select (p : ℕ) := n.factorization p=1 ∧ w∣p+1
  have notPay (p : ℕ) (hp : p∈n.primeFactors) (off : ¬select p) : ¬w∣1+p^n.factorization p := by
    intro pays
    by_cases h1 : n.factorization p=1
    · apply off
      exact ⟨h1,by simpa [h1,Nat.add_comm] using pays⟩
    by_cases h2 : p=2
    · subst p
      exact no_payment big a odd (by clear * - lim; omega) c2 pays
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd h.perfect.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have mem := (h.rep p).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr
      (by clear * - pos h1; omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact no_payment big b odd lim c3967 pays
    · exact no_payment big c odd lim c65537 pays
    · exact pw.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p pos.ne')).mp pays)
  let shift := fun p => 1+p^n.factorization p
  have cop : Nat.Coprime (w^n.factorization w) (∏ p ∈ n.primeFactors.filter (fun p => ¬select p), shift p) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨mem,off⟩ := Finset.mem_filter.mp hp
    exact pw.coprime_iff_not_dvd.mpr (notPay p mem off)
  have div : w^n.factorization w ∣ ∏ p ∈ n.primeFactors, shift p := by
    rw [show (∏ p ∈ n.primeFactors, shift p) = 2*n from prod_eq_two_mul h.perfect]
    exact ((pw.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr le_rfl).trans (dvd_mul_left _ _)
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors select shift] at div
  have take := cop.dvd_of_dvd_mul_right div
  convert take using 1
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨_,hpp⟩ := Finset.mem_filter.mp h
  simp only [shift,hpp.1,pow_one,Nat.add_comm]

private theorem many {n w : ℕ} (wp : w.Prime)
    (pay : w^n.factorization w∣∏ p∈suppliers n w,(p+1))
    (single : ¬∃ p∈suppliers n w,w^2∣p+1) : n.factorization w≤(suppliers n w).card := by
  have pos : 0<∏ p∈suppliers n w,(p+1) := prod_pos (fun p _ => Nat.succ_pos p)
  have count := (wp.pow_dvd_iff_le_factorization pos.ne').mp pay
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at count
  have each (p : ℕ) (hp : p∈suppliers n w) : (p+1).factorization w≤1 := by
    by_contra! gt
    exact single ⟨p,hp,(wp.pow_dvd_iff_le_factorization (n:=p+1) (Nat.succ_ne_zero p)).mpr gt⟩
  exact count.trans (by simpa using (sum_le_sum each))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
  3∣n → 5∣n → 7∣n → 19∣n → 31∣n → 223∣n → 607∣n → 3967∈S → S.card=3 →
  (∀ q : ℕ, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈S ∧ Even (n.factorization q) ∧ 15292≤q) →
  (n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) →
  padicValNat 2 n%32=16 → 65537∈S → 128∣n.factorization 65537 →
  7933∣n → 8191∣n → 16381∣n → 19423∣n → 63487∣n →
  n.factorization 7933=1 → n.factorization 8191=1 → n.factorization 16381=1 →
  n.factorization 19423=1 → n.factorization 63487=1 →
  ∀ w k : ℕ, (w,k)∈([(20047,4),(20089,2),(20107,7),(20347,4),(20407,8),(20509,6),(20611,5),(20641,2),(20707,5),(20809,6),(20947,2),(21031,4),(21169,2),(21187,7),(21397,4),(21481,4),(21589,2),(21601,7),(21661,2),(21787,2),(21859,8),(22027,2),(22051,5),(22111,2),(22129,8),(22147,3),(22447,2),(22531,5),(22717,8),(22741,8),(22777,6),(22921,5),(23011,4),(23071,3),(23131,7),(23431,2),(23509,3),(23581,6),(23929,6),(24391,4),(24517,2),(24799,4),(24979,8),(25189,2),(25411,2),(25609,4),(25621,4),(25819,3),(26029,3),(26041,8),(26119,4),(26479,2),(26701,2),(27361,3),(27751,5),(28549,4),(28729,4),(29209,2),(29221,3),(29671,2),(30319,6),(30781,7),(30859,3),(31771,3),(32191,4),(32779,7),(33301,10),(34939,3),(35149,2),(35311,5)] : List (ℕ × ℕ)) → S={3967,65537,w} → 2^k∣n.factorization w →
  w^n.factorization w∣∏ p∈(n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1)),(p+1) → (∃ p∈(n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1)),w^2∣p+1) → padicValNat 2 n≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
  3∣n → 5∣n → 7∣n → 19∣n → 31∣n → 223∣n → 607∣n → 3967∈S → S.card=3 →
  (∀ q : ℕ, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈S ∧ Even (n.factorization q) ∧ 15292≤q) →
  (n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) →
  padicValNat 2 n%32=16 → 65537∈S → 128∣n.factorization 65537 →
  7933∣n → 8191∣n → 16381∣n → 19423∣n → 63487∣n →
  n.factorization 7933=1 → n.factorization 8191=1 → n.factorization 16381=1 →
  n.factorization 19423=1 → n.factorization 63487=1 →
  ∀ w k : ℕ, (w,k)∈([(20047,4),(20089,2),(20107,7),(20347,4),(20407,8),(20509,6),(20611,5),(20641,2),(20707,5),(20809,6),(20947,2),(21031,4),(21169,2),(21187,7),(21397,4),(21481,4),(21589,2),(21601,7),(21661,2),(21787,2),(21859,8),(22027,2),(22051,5),(22111,2),(22129,8),(22147,3),(22447,2),(22531,5),(22717,8),(22741,8),(22777,6),(22921,5),(23011,4),(23071,3),(23131,7),(23431,2),(23509,3),(23581,6),(23929,6),(24391,4),(24517,2),(24799,4),(24979,8),(25189,2),(25411,2),(25609,4),(25621,4),(25819,3),(26029,3),(26041,8),(26119,4),(26479,2),(26701,2),(27361,3),(27751,5),(28549,4),(28729,4),(29209,2),(29221,3),(29671,2),(30319,6),(30781,7),(30859,3),(31771,3),(32191,4),(32779,7),(33301,10),(34939,3),(35149,2),(35311,5)] : List (ℕ × ℕ)) → S={3967,65537,w} → 2^k∣n.factorization w →
  w^n.factorization w∣∏ p∈(n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1)),(p+1) → (∀ p∈(n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1)),¬w^2∣p+1) →
  n.factorization w≤((n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1))).card → padicValNat 2 n≤A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1.H3 := by
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max A B,?_⟩
  intro n hn S rep d3 d5 d7 d19 d31 d223 d607 in3967 card low bad3 fork amod in65 _ d7933 d8191 d16381 d19423 d63487 v7933 v8191 v16381 v19423 v63487 witness
  obtain ⟨w,_,shape,member⟩ := witness
  subst S
  have wm : w∈allowed := by
    apply List.mem_toFinset.mp
    convert member using 1
    decide +kernel
  have row : (w,floorExp w)∈([(20047,4),(20089,2),(20107,7),(20347,4),(20407,8),(20509,6),(20611,5),(20641,2),(20707,5),(20809,6),(20947,2),(21031,4),(21169,2),(21187,7),(21397,4),(21481,4),(21589,2),(21601,7),(21661,2),(21787,2),(21859,8),(22027,2),(22051,5),(22111,2),(22129,8),(22147,3),(22447,2),(22531,5),(22717,8),(22741,8),(22777,6),(22921,5),(23011,4),(23071,3),(23131,7),(23431,2),(23509,3),(23581,6),(23929,6),(24391,4),(24517,2),(24799,4),(24979,8),(25189,2),(25411,2),(25609,4),(25621,4),(25819,3),(26029,3),(26041,8),(26119,4),(26479,2),(26701,2),(27361,3),(27751,5),(28549,4),(28729,4),(29209,2),(29221,3),(29671,2),(30319,6),(30781,7),(30859,3),(31771,3),(32191,4),(32779,7),(33301,10),(34939,3),(35149,2),(35311,5)] : List (ℕ × ℕ)) := (show ∀ v∈allowed, (v,floorExp v)∈([(20047,4),(20089,2),(20107,7),(20347,4),(20407,8),(20509,6),(20611,5),(20641,2),(20707,5),(20809,6),(20947,2),(21031,4),(21169,2),(21187,7),(21397,4),(21481,4),(21589,2),(21601,7),(21661,2),(21787,2),(21859,8),(22027,2),(22051,5),(22111,2),(22129,8),(22147,3),(22447,2),(22531,5),(22717,8),(22741,8),(22777,6),(22921,5),(23011,4),(23071,3),(23131,7),(23431,2),(23509,3),(23581,6),(23929,6),(24391,4),(24517,2),(24799,4),(24979,8),(25189,2),(25411,2),(25609,4),(25621,4),(25819,3),(26029,3),(26041,8),(26119,4),(26479,2),(26701,2),(27361,3),(27751,5),(28549,4),(28729,4),(29209,2),(29221,3),(29671,2),(30319,6),(30781,7),(30859,3),(31771,3),(32191,4),(32779,7),(33301,10),(34939,3),(35149,2),(35311,5)] : List (ℕ × ℕ)) by decide +kernel) w wm
  have h : Facts n w := ⟨hn,rep,wm,low,fun q qp q2 q5 m qn => (bad3 q qp q2 q5 m qn).1,by
    simp only [List.forall_mem_cons]
    exact ⟨d3,d5,d7,d19,d31,d223,d607,d8191,d16381,d19423,d63487,List.forall_mem_nil _⟩⟩
  obtain ⟨rest,d128⟩ := fixed h fork
  have a : 16∣n.factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    clear * - amod
    omega
  have b : 32∣n.factorization 3967 := by clear * - rest; omega
  have pay := pure h a b ((by decide : 32∣128).trans d128)
  have val := valuation_bound (listed_bound _ wm).1 (reject h (repeated_mem h (p:=w) (by simp)))
  by_cases special : ∃ p∈suppliers n w,w^2∣p+1
  · exact (first n hn _ rep d3 d5 d7 d19 d31 d223 d607 in3967 card low bad3 rest amod in65 d128 d7933 d8191 d16381 d19423 d63487 v7933 v8191 v16381 v19423 v63487 w (floorExp w) row rfl val pay special).trans (le_max_left A B)
  · exact (second n hn _ rep d3 d5 d7 d19 d31 d223 d607 in3967 card low bad3 rest amod in65 d128 d7933 d8191 d16381 d19423 d63487 v7933 v8191 v16381 v19423 v63487 w (floorExp w) row rfl val pay
      (fun p hp d => special ⟨p,hp,d⟩) (many ((rep w).mp (by simp)).1 pay special)).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1_H3_R1
