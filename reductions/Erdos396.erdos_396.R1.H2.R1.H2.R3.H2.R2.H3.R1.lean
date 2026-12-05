import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

import Mathlib

/-!
The 18-term cutoff density for Erdős 396.

For d at least 5, the number of endpoints below N losing a required prime
at the small-prime cutoff is at most 147456 N / d². This is smaller than
the target scale N/d for large d. The proof counts missing upper-half
digits and allows all eighteen possible offsets at the same endpoint.

The boundary between the square roots of n and 2n has density zero for
prime divisors of these windows, by a short-interval prime-counting estimate.
It remains to find enough windows smooth at the square root of the endpoint and
to control simultaneous digit obstructions on them at one fixed finer scale.
An odd Bonferroni sum through a chosen order gives a certificate. Each
endpoint has at most 18d candidate prime divisors. Summing all the way
through 18d+1 therefore gives the converse as well.

The mathematical background includes Ernst Eduard Kummer's carry criterion,
Édouard Lucas's digit theorem, Pafnuty Chebyshev's bound for the prime-counting
function, Carl Pomerance on the middle binomial coefficient, and Kevin
Ford and Sergei Konyagin on digit obstructions at small prime factors.
The merged cutoff formulation, divisor-offset lemmas and an earlier
square-root obstruction on an aligned window are due to Jiho Lee.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1

namespace DensityTail
open Finset
open scoped Classical
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3 (square_telescope divisor_offset)

/-- Count the integers in complete radix blocks with an upper bound on every low digit. -/
theorem digit_count (p b D t : ℕ) (hp : 0<p) :
    ((range (D*p^t)).filter (fun x => ∀ i<t, x/p^i%p<b)).card ≤ D*b^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let prev := (range (D*p^t)).filter (fun x => ∀ i<t, x/p^i%p<b)
    have bounded : ((range (D*p^(t+1))).filter (fun x => ∀ i<t+1, x/p^i%p<b)).card ≤
        (prev ×ˢ range b).card := by
      apply card_le_card_of_injOn (fun x => (x/p,x%p))
      · intro x hx
        obtain ⟨inr,abs⟩ := mem_filter.mp hx
        have xr := mem_range.mp inr
        apply mem_product.mpr
        refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul hp).mpr
          simpa [pow_succ,Nat.mul_assoc] using xr
        · intro i hi
          have later := abs (i+1) (by omega)
          simpa [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm] using later
        · simpa using abs 0 (by omega)
      · intro x _ y _ eqn
        have ed : x/p=y/p := congrArg Prod.fst eqn
        have er : x%p=y%p := congrArg Prod.snd eqn
        have eqx := Nat.mod_add_div x p
        rw [ed,er] at eqx
        exact eqx.symm.trans (Nat.mod_add_div y p)
    rw [card_product,card_range] at bounded
    calc
      _ ≤ prev.card*b := bounded
      _ ≤ (D*b^t)*b := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

theorem linear_shrink (b p h : ℕ) (hp : 3*b≤2*p) : (h+1)*b^h ≤ 2*p^h := by
  have bp : b≤p := by omega
  induction h with
  | zero => simp
  | succ h ih =>
    have H := Nat.mul_le_mul_right b ih
    have move := Nat.mul_le_mul_left (b^h) hp
    have scaled := Nat.mul_le_mul_left (p^h) hp
    have weak := Nat.mul_le_mul_right b (Nat.pow_le_pow_left bp h)
    simp only [pow_succ]
    nlinarith

theorem prime_group_single (N h p : ℕ) (prime : p.Prime) (low : p^(4*h+1)≤N) :
    let digitBad (p m : ℕ) : Prop := 0 < m ∧ p ∣ m ∧ ∀ i, 2 * (m / p / p^i % p) < p
    (h+1)^4*((range (N+1)).filter (digitBad p)).card ≤ 32*(N/p) := by
  intro digitBad
  let b := (p+1)/2
  let w := p^(4*h)
  let M := N/p
  let D := M/w+1
  have pp := prime.pos
  have pp2 := prime.two_le
  have wp : 0<w := pow_pos pp _
  have wm : w≤M := (Nat.le_div_iff_mul_le pp).mpr (by simpa [w,pow_succ] using low)
  have big : M<D*w := by
    have rem := Nat.mod_lt M wp
    have div := Nat.mod_add_div M w
    dsimp [D]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (M/w)]
    omega
  have lim : 3*b≤2*p := by dsimp [b]; omega
  have chars := digit_count p b D (4*h) pp
  have inject : ((range (N+1)).filter (digitBad p)).card ≤
      ((range (D*p^(4*h))).filter (fun x => ∀ i<4*h, x/p^i%p<b)).card := by
    apply card_le_card_of_injOn (fun m => m/p)
    · intro m hm
      obtain ⟨mn,mp,div,all⟩ := mem_filter.mp hm
      have mx := mem_range.mp mn
      have mm : m/p≤M := Nat.div_le_div_right (by omega)
      refine mem_filter.mpr ⟨mem_range.mpr (mm.trans_lt big),?_⟩
      intro i _
      have val := all i
      dsimp [b]
      omega
    · intro m hm n hn ee
      have dm := (mem_filter.mp hm).2.2.1
      have dn := (mem_filter.mp hn).2.2.1
      change m/p=n/p at ee
      simpa [Nat.div_mul_cancel dm,Nat.div_mul_cancel dn] using congrArg (fun x=>x*p) ee
  have single := linear_shrink b p h lim
  have four : (h+1)^4*b^(4*h)≤16*p^(4*h) := by
    have take := Nat.pow_le_pow_left single 4
    simpa [mul_pow,←pow_mul,Nat.mul_comm] using take
  have dbl : D*w≤2*M := by
    have dv := Nat.div_mul_le_self M w
    dsimp [D]; nlinarith
  calc
    _ ≤ (h+1)^4*(D*b^(4*h)) := Nat.mul_le_mul_left _ (inject.trans chars)
    _ = D*((h+1)^4*b^(4*h)) := by ring
    _ ≤ D*(16*p^(4*h)) := Nat.mul_le_mul_left D four
    _ = 16*(D*w) := by dsimp [w]; ring
    _ ≤ 32*M := by nlinarith

theorem few_large_divisors (N m R : ℕ) (hm : 0 < m) (mn : m≤N) (S : Finset ℕ)
    (allp : ∀ p∈S, p.Prime ∧ p∣m ∧ N<p^R) : S.card<R ∨ S=∅ := by
  by_cases nonempty : S.Nonempty
  · left
    let p := S.min' nonempty
    have pS : p∈S := min'_mem _ _
    have info := allp p pS
    have sub : S⊆m.primeFactors := fun q hq =>
      Nat.mem_primeFactors.mpr ⟨(allp q hq).1,(allp q hq).2.1,hm.ne'⟩
    have dv := (prod_dvd_prod_of_subset S m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
    have prod : (∏ q∈S,q) ≤ m := Nat.le_of_dvd hm dv
    have least : p^S.card ≤ ∏ q∈S,q := by
      simpa using (Finset.prod_le_prod' (fun q hq => S.min'_le q hq) : (∏ _q∈S,p)≤ _)
    by_contra! bad
    have pow := Nat.pow_le_pow_right info.1.pos bad
    omega
  · exact Or.inr (not_nonempty_iff_eq_empty.mp nonempty)

/-- Group the primes by the position of their next power beyond N and sum their reciprocals. -/
theorem group_multiples (N h : ℕ) :
    let primeGroup (N h : ℕ) : Finset ℕ := (range (N+1)).filter (fun p =>
      p.Prime ∧ p^(4*h+1)≤N ∧ N<p^(4*(h+1)+1))
    (∑ p∈primeGroup N h, N/p) ≤ (4*(h+1))*N := by
  intro primeGroup
  let S := primeGroup N h
  have loc (u : ℕ) (hu : u∈range N) : (S.filter (fun p => p∣u+1)).card ≤ 4*(h+1) := by
    have big := few_large_divisors N (u+1) (4*(h+1)+1) (by omega) (by have := mem_range.mp hu; omega)
      (S.filter (fun p => p∣u+1)) (fun q hq => by
        obtain ⟨pin,hit⟩ := mem_filter.mp hq
        obtain ⟨_,hp,_,hi⟩ := mem_filter.mp pin
        exact ⟨hp,hit,hi⟩)
    rcases big with v|v
    · omega
    · simp [v]
  calc
    (∑ p∈S, N/p) = ∑ p∈S, ((range N).filter (fun u => p∣u+1)).card := by simp [Nat.card_multiples]
    _ = ∑ u∈range N,(S.filter (fun p => p∣u+1)).card := by
      have eq : (∑ p∈S,∑ u∈range N, if p∣u+1 then (1:ℕ) else 0) =
          ∑ u∈range N,∑ p∈S,if p∣u+1 then 1 else 0 := Finset.sum_comm
      simpa only [Finset.sum_boole,Nat.cast_id] using eq
    _ ≤ ∑ _u∈range N,4*(h+1) := sum_le_sum loc
    _ = _ := by simp [Nat.mul_comm]

theorem group_mass (N h : ℕ) :
    let digitBad (p m : ℕ) : Prop := 0 < m ∧ p ∣ m ∧ ∀ i, 2 * (m / p / p^i % p) < p
    let primeGroup (N h : ℕ) : Finset ℕ := (range (N+1)).filter (fun p =>
      p.Prime ∧ p^(4*h+1)≤N ∧ N<p^(4*(h+1)+1))
    let badGroup (N h : ℕ) : Finset ℕ := (range (N+1)).filter (fun m : ℕ => ∃ p : ℕ, p ∈ primeGroup N h ∧ digitBad p m)
    (h+1)^3*(badGroup N h).card ≤ 128*N := by
  intro digitBad primeGroup badGroup
  let S := primeGroup N h
  let bad (p : ℕ) := (range (N+1)).filter (digitBad p)
  have sub : badGroup N h ⊆ S.biUnion bad := by
    intro m hm
    obtain ⟨mn,p,ps,hp⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨p,ps,mem_filter.mpr ⟨mn,hp⟩⟩
  have united := (card_le_card sub).trans (card_biUnion_le (s:=S) (t:=bad))
  have bound : (h+1)^4*(badGroup N h).card ≤ (h+1)*(128*N) := calc
    _ ≤ (h+1)^4*∑ p∈S,(bad p).card := Nat.mul_le_mul_left _ united
    _ = ∑ p∈S,(h+1)^4*(bad p).card := Finset.mul_sum ..
    _ ≤ ∑ p∈S,32*(N/p) := sum_le_sum (fun p hp =>
      prime_group_single N h p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.1)
    _ = 32*∑ p∈S,N/p := (Finset.mul_sum ..).symm
    _ ≤ 32*(4*(h+1)*N) := Nat.mul_le_mul_left 32 (group_multiples N h)
    _ = _ := by ring
  have cancel : (h+1)*((h+1)^3*(badGroup N h).card) ≤ (h+1)*(128*N) := by
    simpa only [← Nat.mul_assoc,← pow_succ'] using bound
  exact Nat.le_of_mul_le_mul_left cancel (by omega)

/-- Starts of size at most N together with an obstructing sub-power-sized prime. -/
theorem small_mass (N B : ℕ) (hB : 0<B) :
    let digitBad (p m : ℕ) : Prop := 0 < m ∧ p ∣ m ∧ ∀ i, 2 * (m / p / p^i % p) < p
    let smallBad (N t : ℕ) : Finset ℕ := (range (N+1)).filter (fun m => ∃ p, p.Prime ∧ p^t≤N ∧ digitBad p m)
    B^2*(smallBad N (4*B+1)).card ≤ 128*N := by
  intro digitBad smallBad
  let primeGroup (N h : ℕ) : Finset ℕ := (range (N+1)).filter (fun p =>
      p.Prime ∧ p^(4*h+1)≤N ∧ N<p^(4*(h+1)+1))
  let badGroup (N h : ℕ) : Finset ℕ := (range (N+1)).filter (fun m : ℕ => ∃ p : ℕ, p ∈ primeGroup N h ∧ digitBad p m)
  have sub : smallBad N (4*B+1) ⊆ (range (N+1)).biUnion (fun i => badGroup N (B+i)) := by
    intro m hm
    obtain ⟨inr,p,hp,low,bad⟩ := mem_filter.mp hm
    let k := Nat.log p N
    let h := (k-1)/4
    have lowk : 4*B+1≤k := Nat.le_log_of_pow_le hp.one_lt low
    have hiN : 0<N := (pow_pos hp.pos _).trans_le low
    have kN : k≤N := Nat.log_le_self _ _
    have hB' : B≤h := by dsimp [h]; omega
    have klo : 4*h+1≤k := by dsimp [h]; omega
    have khi : k<4*(h+1)+1 := by dsimp [h]; omega
    have pleg : p≤N := (Nat.le_of_dvd bad.1 bad.2.1).trans (by have := mem_range.mp inr;omega)
    have pin : p∈primeGroup N h := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,
      (Nat.pow_le_pow_right hp.pos klo).trans (Nat.pow_log_le_self p hiN.ne'),
      (Nat.lt_pow_succ_log_self hp.one_lt N).trans_le (Nat.pow_le_pow_right hp.pos (by omega))⟩
    apply mem_biUnion.mpr
    refine ⟨h-B,mem_range.mpr (by dsimp [h]; omega),?_⟩
    rw [show B+(h-B)=h by omega]
    exact mem_filter.mpr ⟨inr,p,pin,bad⟩
  have est (i : ℕ) : B*(badGroup N (B+i)).card ≤ (128*N)/(B+i+1)^2 := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      B*(badGroup N (B+i)).card*(B+i+1)^2 ≤
          (B+i+1)*(badGroup N (B+i)).card*(B+i+1)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (B+i+1)^3*(badGroup N (B+i)).card := by ring
      _ ≤ _ := group_mass N (B+i)
  have upper : B*(smallBad N (4*B+1)).card ≤ (128*N)/B := calc
    _ ≤ B*(∑ i∈range (N+1),(badGroup N (B+i)).card) :=
      Nat.mul_le_mul_left B ((card_le_card sub).trans card_biUnion_le)
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ i∈range (N+1), (128*N)/(B+i+1)^2 := sum_le_sum (fun i _ => est i)
    _ ≤ _ := (Nat.le_add_right _ _).trans (square_telescope (128*N) B (N+1) hB)
  calc
    B^2*(smallBad N (4*B+1)).card = B*(B*(smallBad N (4*B+1)).card) := by ring
    _ ≤ B*((128*N)/B) := Nat.mul_le_mul_left B upper
    _ ≤ _ := by simpa only [Nat.mul_comm B] using Nat.div_mul_le_self (128*N) B

/-- A high digit alone generates a Kummer carry, at the same integer n for every shift. -/
private theorem high_digit_divides {n p i : ℕ} (hp : p.Prime) (hi : p≤2*(n/p^i%p)) :
    p ∣ n.centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  have carry : p^(i+1)≤2*(n%p^(i+1)) := by
    rw [pow_succ,Nat.mod_mul]
    calc
      _ ≤ p^i*(2*(n/p^i%p)) := Nat.mul_le_mul_left _ hi
      _ = 2*(p^i*(n/p^i%p)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  have reach := Nat.le_log_of_pow_le hp.one_lt (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  have hval : padicValNat p n.centralBinom =
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun r => p^r≤2*(n%p^r))).card := by
    simpa only [Nat.centralBinom,two_mul] using
      (padicValNat_choose' (p:=p) (n:=n) (k:=n) (Nat.lt_succ_self (Nat.log p (n+n))))
  apply (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne').mpr
  rw [hval]
  exact card_ne_zero.mpr ⟨i+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,carry⟩⟩

/-- A divisor of the descending block is represented by the unique remainder n mod p.
Even p below the window size therefore uses one of the same shifts. -/
private theorem shift_digits {n p : ℕ} (hn : 18≤n) (hp : p.Prime)
    (hd : p∣n.descFactorial 18) (hc : ¬p∣n.centralBinom) :
    let digitBad (p m : ℕ) : Prop := 0 < m ∧ p ∣ m ∧ ∀ i, 2 * (m / p / p^i % p) < p
    ∃ s<18, s≤n ∧ digitBad p (n-s) := by
  intro digitBad
  obtain ⟨i,hi,di⟩ := divisor_offset hp 18 hd
  have hiN : i≤n := by omega
  have hm : n%p = i%p := by
    have hEq : n = (n-i)+i := (Nat.sub_add_cancel hiN).symm
    conv_lhs => rw [hEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd di,zero_add,Nat.mod_mod]
  let s := n%p
  have hs : s<18 := hm.trans_le (Nat.mod_le i p) |>.trans_lt hi
  have sn : s≤n := Nat.mod_le _ _
  have hpos : 0<n-s := by omega
  have hnf : n-s=p*(n/p) := by
    have := Nat.mod_add_div n p
    dsimp only [s]
    omega
  refine ⟨s,hs,sn,hpos,⟨n/p,hnf⟩,?_⟩
  intro t
  have hneq : ¬p≤2*((n/p/p^t)%p) := by
    intro hhigh
    apply hc
    apply high_digit_divides (i:=t+1) hp
    simpa only [Nat.div_div_eq_div_mul,pow_succ'] using hhigh
  rw [hnf,Nat.mul_div_cancel_left _ hp.pos]
  omega

/-- Uniform bound on actual small-prime failures for the same central binomial coefficient in all 18 shifts. -/
theorem small_prime_window (d N : ℕ) (hd : 5≤d) :
    d^2*((range N).filter (fun n => 18≤n ∧ ∃ p, p.Prime ∧ p^d≤N ∧
      p∣n.descFactorial 18 ∧ ¬p∣n.centralBinom)).card ≤ 147456*N := by
  let digitBad (p m : ℕ) : Prop := 0 < m ∧ p ∣ m ∧ ∀ i, 2 * (m / p / p^i % p) < p
  let smallBad (N t : ℕ) : Finset ℕ := (range (N+1)).filter (fun m => ∃ p, p.Prime ∧ p^t≤N ∧ digitBad p m)
  let B := (d-1)/4
  have hB : 0<B := by dsimp only [B]; omega
  have ld : 4*B+1≤d := by dsimp only [B]; omega
  have ud : d≤8*B := by dsimp only [B]; omega
  let A := (range N).filter (fun n => 18≤n ∧ ∃ p, p.Prime ∧ p^d≤N ∧ p∣n.descFactorial 18 ∧ ¬p∣n.centralBinom)
  let T := smallBad N (4*B+1)
  have cover : A ⊆ ((range 18) ×ˢ T).image (fun z : ℕ×ℕ => z.1+z.2) := by
    intro n hn
    obtain ⟨inr,hn18,p,hp,small,fac,miss⟩ := mem_filter.mp hn
    obtain ⟨s,hs,sn,dig⟩ := shift_digits hn18 hp fac miss
    have power := (Nat.pow_le_pow_right hp.pos ld).trans small
    have nle := mem_range.mp inr
    have hm : n-s∈T := mem_filter.mpr ⟨mem_range.mpr (by omega),p,hp,power,dig⟩
    exact mem_image.mpr ⟨(s,n-s),mem_product.mpr ⟨mem_range.mpr hs,hm⟩,
      by change s+(n-s)=n; omega⟩
  have ac : A.card ≤ 18*T.card := by
    simpa only [card_product,card_range] using (card_le_card cover).trans card_image_le
  have hb := small_mass N B hB
  change B^2*T.card≤128*N at hb
  change d^2*A.card≤147456*N
  calc
    d^2*A.card ≤ (8*B)^2*(18*T.card) := Nat.mul_le_mul (Nat.pow_le_pow_left ud 2) ac
    _ = 1152*(B^2*T.card) := by ring
    _ ≤ 1152*(128*N) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

/-- The cutoff can add at most the displayed error at each single scale. -/
theorem loss_at_scale (d N : ℕ) (hd : 5≤d) :
    d^2*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
      p∣n.descFactorial 18 → p∣n.centralBinom)).card ≤
    d^2*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
      p∣n.descFactorial 18 → p∣n.centralBinom)).card + 147456*N := by
  let A := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
    p∣n.descFactorial 18 → p∣n.centralBinom)
  let G := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
    p∣n.descFactorial 18 → p∣n.centralBinom)
  let E := (range N).filter (fun n => 18≤n ∧ ∃ p, p.Prime ∧ p^d≤N ∧
    p∣n.descFactorial 18 ∧ ¬p∣n.centralBinom)
  have inc : A⊆G∪E := by
    intro n hn
    obtain ⟨nN,low,hAll⟩ := mem_filter.mp hn
    by_cases full : ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p∣n.centralBinom
    · exact mem_union_left _ (mem_filter.mpr ⟨nN,low,full⟩)
    push Not at full
    obtain ⟨p,prime,div,miss⟩ := full
    have small : p^d≤N := le_of_not_gt (fun hi => miss (hAll p prime hi div))
    exact mem_union_right _ (mem_filter.mpr ⟨nN,low,p,prime,small,div,miss⟩)
  have bound := small_prime_window d N hd
  change d^2*E.card≤147456*N at bound
  calc
    d^2*A.card ≤ d^2*(G.card+E.card) :=
      Nat.mul_le_mul_left _ ((card_le_card inc).trans (card_union_le _ _))
    _ = d^2*G.card+d^2*E.card := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add_left bound _

/-- A fixed cutoff with enough density above the error preserves the desired full density. -/
theorem density_from_margin {d C : ℕ} (hd : 5≤d)
    (margin : ∀ L : ℕ, ∃ N≥L, (d^2+147456*C)*N <
      C*d^2*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
        p∣n.descFactorial 18 → p∣n.centralBinom)).card) :
    ∀ L : ℕ, ∃ N≥L, N<C*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom)).card := by
  intro L
  obtain ⟨N,above,dense⟩ := margin L
  refine ⟨N,above,?_⟩
  let A := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
    p∣n.descFactorial 18 → p∣n.centralBinom)
  let G := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
    p∣n.descFactorial 18 → p∣n.centralBinom)
  have loss := loss_at_scale d N hd
  change d^2*A.card≤d^2*G.card+147456*N at loss
  change (d^2+147456*C)*N<C*d^2*A.card at dense
  change N<C*G.card
  by_contra! low
  have cost := Nat.mul_le_mul_left C loss
  have lack := Nat.mul_le_mul_left (d^2) low
  nlinarith only [cost,lack,dense]

/-- The moving-cutoff density hypothesis gives positive upper density for all primes. -/
theorem moving_to_full
    (moving : ∀ d₀ : ℕ, ∃ d≥d₀, ∀ L : ℕ, ∃ N≥L,
      N<d*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
        p∣n.descFactorial 18 → p∣n.centralBinom)).card) :
    ∃ C : ℕ, ∀ L : ℕ, ∃ N≥L,
      N<C*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom)).card := by
  obtain ⟨d,hd,unbounded⟩ := moving 294912
  refine ⟨2*d,fun L => ?_⟩
  obtain ⟨N,above,dense⟩ := unbounded L
  refine ⟨N,above,?_⟩
  let A := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
    p∣n.descFactorial 18 → p∣n.centralBinom)
  let G := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
    p∣n.descFactorial 18 → p∣n.centralBinom)
  have loss := loss_at_scale d N (by omega)
  change d^2*A.card≤d^2*G.card+147456*N at loss
  change N<d*A.card at dense
  change N<2*d*G.card
  by_contra! low
  have first : d*N<d^2*A.card := by
    simpa only [pow_two,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left dense (by omega : 0<d)
  have doubled := Nat.mul_lt_mul_of_pos_left (first.trans_le loss) (by decide : 0<2)
  have budget := Nat.mul_le_mul_right N hd
  have bound := Nat.mul_le_mul_left d low
  nlinarith only [doubled,budget,bound]

end DensityTail

namespace DensityLargeGeometry

private theorem no_small_central {p a : ℕ} (hp : p.Prime) (ha : 2*a < p) :
    ¬ p ∣ a.centralBinom := by
  intro h
  have hd : a.centralBinom ∣ (2*a).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show a ≤ 2*a by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact (Nat.not_le_of_lt ha) (hp.dvd_factorial.mp (h.trans hd))

theorem digit_rec {p a b : ℕ} (hp : p.Prime) (ha : a < p) :
    p ∣ (a+p*b).centralBinom ↔ p ≤ 2*a ∨ p ∣ b.centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2*(a+p*b)) (k := a+p*b)).dvd_iff (dvd_refl p)
  rw [show 2*(a+p*b)=2*a+p*(2*b) by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
    Nat.div_eq_of_lt ha, zero_add] at h
  change p ∣ (2*(a+p*b)).choose (a+p*b) ↔ _
  rw [show 2*(a+p*b)=2*a+p*(2*b) by ring, h]
  by_cases hlow : 2*a < p
  · rw [Nat.mod_eq_of_lt hlow, Nat.div_eq_of_lt hlow, zero_add, hp.dvd_mul]
    exact or_congr (iff_of_false (no_small_central hp hlow) (by omega)) Iff.rfl
  · have hlt : 2*a%p<a := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [Nat.choose_eq_zero_of_lt hlt, show p ≤ 2*a by omega]

private theorem all_digits {p : ℕ} (hp : p.Prime) (u : ℕ) :
    (¬ p ∣ u.centralBinom) ↔ ∀ j : ℕ, 2*((u/p^j)%p)<p := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hn : u=0
    · subst u
      simp [Nat.centralBinom, hp.not_dvd_one, hp.pos]
    · have hu := ih (u/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
      have hrec := digit_rec (a := u%p) (b := u/p) hp (Nat.mod_lt u hp.pos)
      rw [Nat.mod_add_div] at hrec
      rw [hrec, not_or, hu]
      constructor
      · rintro ⟨h₀,hs⟩ (_|j)
        · simpa using Nat.lt_of_not_ge h₀
        · simpa [pow_succ', Nat.div_div_eq_div_mul] using hs j
      · intro h
        refine ⟨?_, fun j => ?_⟩
        · have := h 0
          simpa using Nat.not_le_of_lt (by simpa using this : 2*(u%p)<p)
        · simpa [pow_succ', Nat.div_div_eq_div_mul] using h (j+1)

private theorem cofactor_iff {p n i : ℕ} (hp : p.Prime) (hi : i<n+1)
    (hsmall : 2*i<p) (hd : p ∣ n-i) :
    (p ∣ n.centralBinom) ↔ p ∣ (n/p).centralBinom := by
  obtain ⟨u,hu⟩ := hd
  have hn : n=i+p*u := by omega
  have he := digit_rec (b := u) hp (show i<p by omega)
  rw [or_iff_right (by omega), ←hn] at he
  have hdiv : n/p=u := by
    rw [hn,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt (by omega),zero_add]
  simpa only [hdiv] using he

theorem no_carry_iff {p n i : ℕ} (hp : p.Prime) (hn : 18≤n) (hi : i<18)
    (hpbig : 34<p) (hd : p ∣ n-i) :
    (¬ p ∣ n.centralBinom) ↔ ∀ j : ℕ, 2*(((n/p)/p^j)%p)<p := by
  rw [cofactor_iff hp (by omega : i<n+1) (by omega) hd, all_digits hp]

theorem no_carry_iff_finite {p n N d : ℕ} (hp : p.Prime) (hn : 18≤n)
    (hpbig : 34<p) (hwin : p ∣ n.descFactorial 18) (hnN : n<N) (hNd : N<p^d) :
    (¬ p ∣ n.centralBinom) ↔ ∀ j<d, 2*(((n/p)/p^j)%p)<p := by
  obtain ⟨i,hi,hd⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.divisor_offset hp 18 hwin
  rw [no_carry_iff hp hn hi hpbig hd]
  constructor
  · intro h j _
    exact h j
  · intro h j
    by_cases hj : j<d
    · exact h j hj
    · have hb : n/p < p^j :=
        lt_of_le_of_lt (Nat.div_le_self _ _) ((hnN.trans hNd).trans_le
          (Nat.pow_le_pow_right hp.pos (by omega)))
      simpa [Nat.div_eq_of_lt hb] using hp.pos

theorem smooth_of_full {n : ℕ} (hn : 18≤n)
    (hfull : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)
    {p : ℕ} (hp : p.Prime) (hpbig : 34<p) (hwin : p ∣ n.descFactorial 18) :
    p^2 ≤ 2*n := by
  obtain ⟨i,hi,hd⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.divisor_offset hp 18 hwin
  have hc := (cofactor_iff hp (by omega : i<n+1) (by omega) hd).mp (hfull p hp hwin)
  by_contra! bad
  have hdu : 2*(n/p)<p := by
    have h := Nat.div_mul_le_self n p
    by_contra! large
    have hh := Nat.mul_le_mul_right p large
    nlinarith
  exact no_small_central hp hdu hc

end DensityLargeGeometry

namespace DensityLargeBand

open Filter Finset
open scoped Classical

private theorem prime_sparsity (J : ℕ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → J * m.primeCounting ≤ m := by
  have hev : ∀ᶠ x : ℝ in atTop, (J:ℝ)*(Nat.primeCounting ⌊x⌋₊:ℝ) ≤ x := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
      Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4+1)*(J:ℝ)),
      eventually_gt_atTop (1:ℝ)] with x hπ hlog hx
    have hpos := Real.log_pos hx
    have hp := (le_div_iff₀ hpos).mp hπ
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      (J:ℝ)*(Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x =
          (J:ℝ)*((Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x) := by ring
      _ ≤ (J:ℝ)*((Real.log 4+1)*x) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ ≤ x*Real.log x := by
        have hy := mul_le_mul_of_nonneg_left hlog (show 0≤x by linarith)
        linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨M, fun m hm => ?_⟩
  have h := hM m hm
  simpa only [Nat.floor_natCast, ←Nat.cast_mul, Nat.cast_le] using h

theorem band_card (N k A C : ℕ) (hA : 0<A) :
    ((range N).filter (fun n => k≤n ∧ ∃ p ∈ (C*A).primesLE,
        A≤p ∧ p ∣ n.descFactorial k)).card ≤ k*(C*A).primeCounting*(N/A) := by
  classical
  let run := fun i p : ℕ => (Icc 1 (N/A)).image (fun q => i+p*q)
  let cover := (range k).biUnion (fun i => (C*A).primesLE.biUnion (run i))
  calc
    _ ≤ cover.card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnN,hnk,p,hprime,hAp,hdiv⟩ := mem_filter.mp hn
      have hnN' := mem_range.mp hnN
      have hp := Nat.prime_of_mem_primesLE hprime
      obtain ⟨i,hi,hd⟩ :=
        OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.divisor_offset hp k hdiv
      obtain ⟨q,he⟩ := hd
      have hq : 0<q := by
        by_contra! h
        have hh := Nat.eq_zero_of_le_zero h
        simp [hh] at he
        omega
      have hqn : q≤N/A := by
        apply (Nat.le_div_iff_mul_le hA).mpr
        have hh := Nat.mul_le_mul_right q hAp
        rw [Nat.mul_comm]
        exact hh.trans (he ▸ (Nat.sub_le n i).trans hnN'.le)
      exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
        ⟨p,hprime,mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq,hqn⟩,by omega⟩⟩⟩
    _ ≤ ∑ i ∈ range k, ((C*A).primesLE.biUnion (run i)).card := card_biUnion_le
    _ ≤ ∑ i ∈ range k, ∑ p ∈ (C*A).primesLE, (run i p).card :=
      sum_le_sum (fun i _ => card_biUnion_le)
    _ ≤ ∑ _i ∈ range k, ∑ _p ∈ (C*A).primesLE, N/A :=
      sum_le_sum (fun i _ => sum_le_sum (fun p _ => by
        simpa only [run, Nat.card_Icc, Nat.add_sub_cancel] using
          (card_image_le (s := Icc 1 (N/A)) (f := fun q => i+p*q))))
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting, Nat.mul_assoc]

theorem band_zero_density (k C K : ℕ) : ∃ T : ℕ, ∀ A≥T, ∀ N : ℕ,
    K*((range N).filter (fun n => k≤n ∧ ∃ p ∈ (C*A).primesLE,
        A≤p ∧ p ∣ n.descFactorial k)).card ≤ N := by
  by_cases hC : C=0
  · subst C
    exact ⟨1, by simp⟩
  obtain ⟨M,hM⟩ := prime_sparsity (C*K*k)
  refine ⟨max 1 M, fun A hA N => ?_⟩
  have Apos : 0<A := by omega
  have Cpos : 0<C := Nat.pos_of_ne_zero hC
  have hCA : M≤C*A := (show M≤A by omega).trans (Nat.le_mul_of_pos_left _ Cpos)
  have hb := hM (C*A) hCA
  have hbound : K*k*(C*A).primeCounting ≤ A := by
    apply (Nat.mul_le_mul_left_iff Cpos).mp
    simpa [Nat.mul_assoc] using hb
  have h := Nat.mul_le_mul_left K (band_card N k A C Apos)
  calc
    _ ≤ K*(k*(C*A).primeCounting*(N/A)) := h
    _ = (K*k*(C*A).primeCounting)*(N/A) := by ring
    _ ≤ A*(N/A) := Nat.mul_le_mul_right _ hbound
    _ ≤ N := Nat.mul_div_le _ _

/-- Uniform density zero at the local square-root boundary n < p² ≤ 2n. -/
theorem local_square_boundary (k K : ℕ) : ∃ L : ℕ, ∀ N≥L,
    K*((range N).filter (fun n => k≤n ∧ ∃ p : ℕ, p.Prime ∧ n<p^2 ∧
      p^2≤2*n ∧ p ∣ n.descFactorial k)).card ≤ N := by
  let J := 2*K+2
  have Jpos : 0<J := by dsimp [J]; omega
  obtain ⟨T,hT⟩ := band_zero_density k (4*J) (2*K)
  refine ⟨((T+1)*J)^2, fun N hN => ?_⟩
  let Q := N.sqrt
  let A := Q/J
  have qlo : (T+1)*J ≤ Q := Nat.le_sqrt'.mpr hN
  have alo : T+1 ≤ A := (Nat.le_div_iff_mul_le Jpos).mpr qlo
  have ap : 0<A := by omega
  have rect : J*A ≤ Q := Nat.mul_div_le Q J
  have qq : Q^2≤N := Nat.sqrt_le' _
  have hsize : (J*A)^2≤N := (Nat.pow_le_pow_left rect 2).trans qq
  have hcost : (2*K)*(A^2) ≤ N := by
    have hjb : 2*K ≤ J^2 := by dsimp [J]; nlinarith
    simpa only [mul_pow] using (Nat.mul_le_mul_right (A^2) hjb).trans (by simpa [mul_pow] using hsize)
  let B := (range N).filter (fun n => k≤n ∧ ∃ p ∈ ((4*J)*A).primesLE,
      A≤p ∧ p∣n.descFactorial k)
  have bandCost : (2*K)*B.card≤N := by
    convert! hT A (by omega) N using 3
    ext x
    simp [B]
  have upper : Q+1≤2*J*A := by
    have hrem := Nat.mod_lt Q Jpos
    have hrec := Nat.mod_add_div Q J
    change Q%J + J*A = Q at hrec
    have hprod : J ≤ J*A := Nat.le_mul_of_pos_right _ ap
    nlinarith
  have sub : ((range N).filter (fun n => k≤n ∧ ∃ p : ℕ, p.Prime ∧ n<p^2 ∧
      p^2≤2*n ∧ p ∣ n.descFactorial k)) ⊆ range (A^2) ∪ B := by
    intro n hn
    obtain ⟨hr,hkn,p,hp,hlo,hhi,hdiv⟩ := mem_filter.mp hn
    by_cases nlow : n < A^2
    · exact mem_union_left _ (mem_range.mpr nlow)
    · have hAp : A≤p := by
        by_contra! hb
        have := Nat.pow_le_pow_left hb.le 2
        omega
      have hpa : p≤2*(Q+1) := by
        have hs := Nat.lt_succ_sqrt' N
        change N < (Q+1)^2 at hs
        have hNn := mem_range.mp hr
        by_contra! hb
        have := Nat.pow_le_pow_left hb.le 2
        nlinarith
      have high : p≤(4*J)*A := by nlinarith
      apply mem_union_right
      simp only [B,mem_filter]
      exact ⟨hr,hkn,p,Nat.mem_primesLE.mpr ⟨high,hp⟩,hAp,hdiv⟩
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at cnt
  have w := Nat.mul_le_mul_left K cnt
  nlinarith only [hcost,bandCost,w]

end DensityLargeBand

namespace DensityMoment
open Finset

/-- Inclusion--exclusion by the number of defective primes. The k-th moment
counts unordered k-tuples of distinct defects at the same endpoint. -/
theorem avoidance_count (A : Finset ℕ) (P : ℕ → Finset ℕ) (B : ℕ)
    (bounded : ∀ n ∈ A, (P n).card ≤ B) :
    (∑ k ∈ range (B+1), (-1 : ℤ)^k * ∑ n∈A, ((P n).card.choose k : ℤ)) =
      ((A.filter (fun n => (P n).card=0)).card : ℤ) := by
  have fiber (n : ℕ) (hn : n∈A) :
      (∑ k∈range (B+1), (-1 : ℤ)^k*((P n).card.choose k : ℤ)) =
        if (P n).card=0 then 1 else 0 := by
    rw [← Int.alternating_sum_range_choose]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ (bounded n hn)))
    intro k _ absent
    have gt : (P n).card<k := by
      simp only [mem_range,not_lt] at absent
      omega
    simp [Nat.choose_eq_zero_of_lt gt]
  calc
    _ = ∑ k∈range (B+1), ∑ n∈A, (-1 : ℤ)^k*((P n).card.choose k : ℤ) := by simp only [mul_sum]
    _ = ∑ n∈A, ∑ k∈range (B+1), (-1 : ℤ)^k*((P n).card.choose k : ℤ) := sum_comm
    _ = ∑ n∈A, if (P n).card=0 then (1:ℤ) else 0 := sum_congr rfl fiber
    _ = _ := Finset.sum_boole _ _

/-- Every odd truncation gives a lower sieve, including truncations shorter
than the maximum number of bad primes. -/
theorem odd_moment_lower (A : Finset ℕ) (P : ℕ → Finset ℕ) (t : ℕ) (odd : Odd t) :
    (∑ k ∈ range (t+1), (-1 : ℤ)^k * ∑ n∈A, ((P n).card.choose k : ℤ)) ≤
      ((A.filter (fun n => (P n).card=0)).card : ℤ) := by
  have scalar (a : ℕ) : (∑ k∈range (t+1), (-1 : ℤ)^k*(a.choose k : ℤ)) ≤
      if a=0 then 1 else 0 := by
    cases a with
    | zero =>
      have exactZero := avoidance_count {0} (fun _ => ∅) t (by simp)
      simpa using exactZero.le
    | succ a =>
      rw [Int.alternating_sum_range_choose_eq_choose,odd.neg_one_pow]
      simp
  calc
    _ = ∑ n∈A, ∑ k∈range (t+1), (-1 : ℤ)^k*((P n).card.choose k : ℤ) := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ ∑ n∈A, if (P n).card=0 then (1:ℤ) else 0 := sum_le_sum (fun n _ => scalar _)
    _ = _ := Finset.sum_boole _ _

/-- Expand a factorial moment as individual prime-tuple incidences. -/
theorem tuple_incidence (A R : Finset ℕ) (P : ℕ → Finset ℕ)
    (inside : ∀ n∈A, P n⊆R) (k : ℕ) :
    (∑ n∈A, ((P n).card.choose k : ℤ)) =
      ∑ T∈R.powersetCard k, ((A.filter (fun n => T⊆P n)).card : ℤ) := by
  classical
  have fiber (n : ℕ) (hn : n∈A) : (R.powersetCard k).filter (fun T => T⊆P n) = (P n).powersetCard k := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,size⟩,inc⟩
      exact ⟨inc,size⟩
    · rintro ⟨inc,size⟩
      exact ⟨⟨inc.trans (inside n hn),size⟩,inc⟩
  calc
    _ = ∑ n∈A, (((R.powersetCard k).filter (fun T => T⊆P n)).card : ℤ) := by
      apply sum_congr rfl
      intro n hn
      rw [fiber n hn,card_powersetCard]
    _ = ∑ n∈A, ∑ T∈R.powersetCard k, if T⊆P n then (1:ℤ) else 0 := by simp only [sum_boole]
    _ = ∑ T∈R.powersetCard k, ∑ n∈A, if T⊆P n then (1:ℤ) else 0 := sum_comm
    _ = _ := by simp only [sum_boole]

/-- The complete falling product has fewer than 18d distinct prime divisors
above N^(1/d) whenever the set is nonempty. The weak bound covers d=0 as well. -/
theorem large_divisor_card {N n d : ℕ} (h18 : 18≤n) (hn : n≤N) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ N<p^d ∧ p∣n.descFactorial 18) : P.card ≤ 18*d := by
  by_cases he : P.Nonempty
  · let q := P.min' he
    have hq := hP q (min'_mem _ _)
    let m := n.descFactorial 18
    have mp : 0 < m := Nat.descFactorial_pos.mpr h18
    have sub : P ⊆ m.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(hP p hp).1, (hP p hp).2.2, mp.ne'⟩
    have dvd := (prod_dvd_prod_of_subset P m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
    have product : (∏ p∈P,p) ≤ m := Nat.le_of_dvd mp dvd
    have least : q^P.card ≤ ∏ p∈P,p := by
      simpa using (Finset.prod_le_prod' (fun p hp => P.min'_le p hp) : (∏ _p∈P,q) ≤ _)
    have bound : m ≤ N^18 := (Nat.descFactorial_le_pow n 18).trans (Nat.pow_le_pow_left hn 18)
    have order : N^18 < q^(18*d) := by
      rw [Nat.mul_comm 18 d, pow_mul]
      exact Nat.pow_lt_pow_left hq.2.1 (by decide)
    by_contra! many
    have grow := Nat.pow_le_pow_right hq.1.pos (Nat.le_of_lt many)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

end DensityMoment

open Finset
open scoped Classical

/-- The two digit-count inputs of the parent hold unconditionally. -/
private theorem prefix_carries (p n L : ℕ) (hp : p.Prime) (hn : 0<n) (hd : p^L∣n+1) :
    L ≤ ((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  have base := hp.one_lt
  have cap : L≤Nat.log p (2*n) := Nat.le_log_of_pow_le base
    ((Nat.le_of_dvd (by omega) hd).trans (by omega))
  have sub : Icc 1 L ⊆ (Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j)) := by
    intro j hj
    obtain ⟨pos,le⟩ := mem_Icc.mp hj
    have s : 1<p^j := one_lt_pow₀ base (by omega)
    have div := (pow_dvd_pow p le).trans hd
    have z := Nat.mod_eq_zero_of_dvd div
    rw [Nat.add_mod, Nat.mod_eq_of_lt s] at z
    have r := Nat.mod_lt n (by omega : 0<p^j)
    have eq : n%p^j+1=p^j := by
      have d : p^j ∣ n%p^j+1 := Nat.dvd_of_mod_eq_zero z
      have lower := Nat.le_of_dvd (Nat.succ_pos (n%p^j)) d
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,le.trans cap⟩,by omega⟩
  simpa using card_le_card sub

private theorem legendre_carries (p n : ℕ) (hp : p.Prime) :
    ∑ j∈Icc 1 (Nat.log p (2*n)), ((2*n)/p^j-2*(n/p^j)) ≤
      ((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  have term (s : ℕ) (hs : 0<s) :
      (2*n)/s-2*(n/s) = if s≤2*(n%s) then 1 else 0 := by
    have r := Nat.mod_lt n hs
    have rep : 2*n = 2*(n%s)+(2*(n/s))*s := by
      have d := Nat.mod_add_div n s
      nlinarith only [d]
    rw [rep,Nat.add_mul_div_right _ _ hs]
    have upper : 2*(n%s)/s<2 := (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
    split_ifs with h
    · have lower : 1≤2*(n%s)/s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using h)
      omega
    · rw [Nat.div_eq_of_lt (by omega)]
      omega
  simp_rw [term _ (pow_pos hp.pos _)]
  simp

/-- Losing at most 147456 N / d² preserves half the measured density if
the selected scale satisfies the stated numerical margin. -/
private theorem retain_density {N K d kept full : ℕ} (hd : 0<d) (dense : N<K*kept)
    (loss : d^2*kept ≤ d^2*full+147456*N) (margin : 294912*K≤d^2) :
    N<2*K*full := by
  by_contra! poor
  have a := Nat.mul_lt_mul_of_pos_left dense (pow_pos hd 2)
  have b := Nat.mul_le_mul_left K loss
  have c := Nat.mul_le_mul_left (d^2) poor
  have e := Nat.mul_le_mul_right N margin
  nlinarith only [a,b,c,e]


private theorem full_subset_smooth (N : ℕ) : (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom) ⊆ (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n) := by
  intro n hn
  obtain ⟨hN,h18,allPrime⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hN,h18, fun p hp hlarge hdiv =>
    DensityLargeGeometry.smooth_of_full h18 allPrime hp hlarge hdiv⟩

private theorem at_scale (d N : ℕ) (big : 34^d≤N) :
    let S := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
    let P (n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*(((n/p)/p^j)%p)<p)
    let F := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom)
    let T := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
        p∣n.descFactorial 18 → p∣n.centralBinom)
    F ⊆ S.filter (fun n => (P n).card=0) ∧
      S.filter (fun n => (P n).card=0) ⊆ T ∧ (∀ n∈S, (P n).card≤18*d) := by
  let S := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
  let P (n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*(((n/p)/p^j)%p)<p)
  let F := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom)
  let T := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
        p∣n.descFactorial 18 → p∣n.centralBinom)
  change F ⊆ S.filter (fun n => (P n).card=0) ∧
    S.filter (fun n => (P n).card=0) ⊆ T ∧ (∀ n∈S, (P n).card≤18*d)
  have large {p : ℕ} (hh : N<p^d) : 34<p := by
    by_contra! small
    exact (not_lt_of_ge ((Nat.pow_le_pow_left small d).trans big)) hh
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨hN,h18,allPrime⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨full_subset_smooth N hn,card_eq_zero.mpr ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hb
    obtain ⟨hfac,hNd,digit⟩ := mem_filter.mp hb
    obtain ⟨hp,hdiv,-⟩ := Nat.mem_primeFactors.mp hfac
    exact (DensityLargeGeometry.no_carry_iff_finite hp h18 (large hNd) hdiv
      (mem_range.mp hN) hNd).mpr digit (allPrime p hp hdiv)
  · intro n hn
    obtain ⟨hs,zero⟩ := mem_filter.mp hn
    obtain ⟨hN,h18,-⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hN,h18,fun p hp hNd hdiv => ?_⟩
    by_contra miss
    have digits := (DensityLargeGeometry.no_carry_iff_finite hp h18 (large hNd)
      hdiv (mem_range.mp hN) hNd).mp miss
    have hfac := Nat.mem_primeFactors.mpr ⟨hp,hdiv,(Nat.descFactorial_pos.mpr h18).ne'⟩
    have hb : p∈P n := mem_filter.mpr ⟨hfac,hNd,digits⟩
    rw [card_eq_zero.mp zero] at hb
    exact notMem_empty p hb
  · intro n hn
    obtain ⟨hN,h18,-⟩ := mem_filter.mp hn
    apply DensityMoment.large_divisor_card h18 (mem_range.mp hN).le
    intro p hb
    obtain ⟨hfac,hNd,-⟩ := mem_filter.mp hb
    obtain ⟨hp,hdiv,-⟩ := Nat.mem_primeFactors.mp hfac
    exact ⟨hp,hNd,hdiv⟩



/-- The admissible square-root cutoff and the classical square-root cutoff
give the same positive upper density. -/
private theorem sqrt_positive_iff :
    (∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*((range N).filter
      (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p^2≤n)).card) ↔
    (∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*((range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)).card) := by
  let U (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
      p∣n.descFactorial 18 → p^2≤n)
  let S (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
  let E (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∃ p : ℕ, p.Prime ∧
      n<p^2 ∧ p^2≤2*n ∧ p∣n.descFactorial 18)
  have incl (N : ℕ) : U N ⊆ S N := by
    intro n hn
    obtain ⟨hN,h18,hall⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hN,h18,fun p hp _ hd => (hall p hp hd).trans (by omega)⟩
  have cover (N : ℕ) : S N ⊆ U N ∪ E N ∪ range 1156 := by
    intro n hn
    obtain ⟨hN,h18,hall⟩ := mem_filter.mp hn
    by_cases low : n<1156
    · exact mem_union_right _ (mem_range.mpr low)
    · apply mem_union_left
      by_cases full : ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p^2≤n
      · exact mem_union_left _ (mem_filter.mpr ⟨hN,h18,full⟩)
      · push Not at full
        obtain ⟨p,hp,hd,hlo⟩ := full
        have big : 34<p := by
          by_contra! small
          have hpow := Nat.pow_le_pow_left small 2
          norm_num at hpow
          omega
        exact mem_union_right _ (mem_filter.mpr ⟨hN,h18,p,hp,hlo,hall p hp big hd,hd⟩)
  change (∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*(U N).card) ↔
    (∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*(S N).card)
  constructor
  · rintro ⟨D,hD,freq⟩
    refine ⟨D,hD,fun L => ?_⟩
    obtain ⟨N,hL,dense⟩ := freq L
    exact ⟨N,hL,dense.trans_le (Nat.mul_le_mul_left D (card_le_card (incl N)))⟩
  · rintro ⟨D,hD,freq⟩
    obtain ⟨T,edge⟩ := DensityLargeBand.local_square_boundary 18 (4*D)
    refine ⟨2*D,by omega,fun L => ?_⟩
    obtain ⟨N,hL,dense⟩ := freq (max L (max T ((4*D)*1156)))
    have hsmall : (4*D)*1156≤N := by omega
    have hE : (4*D)*(E N).card≤N := edge N (by omega)
    have cnt : (S N).card≤(U N).card+(E N).card+1156 := calc
      (S N).card ≤ (U N ∪ E N ∪ range 1156).card := card_le_card (cover N)
      _ ≤ (U N ∪ E N).card+(range 1156).card := card_union_le _ _
      _ ≤ (U N).card+(E N).card+1156 := by
        rw [card_range]
        exact Nat.add_le_add_right (card_union_le _ _) _
    have hmul := Nat.mul_le_mul_left D cnt
    refine ⟨N,by omega,?_⟩
    nlinarith only [hsmall,hE,hmul,dense]



/-- Positive upper density of windows of eighteen consecutive integers
whose prime factors are at most the square root of their largest member. -/
def H1 : Prop :=
  ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ N≥L, N<D*((range N).filter (fun n =>
    18≤n ∧ ∀ p : ℕ, p.Prime → p∣n.descFactorial 18 → p^2≤n)).card

/-- On some of the same smooth-rich prefixes, a finite odd Bonferroni
bound retains a positive fraction after excluding bad prime-digit patterns.
Both the digit scale and the moment order are fixed before the prefix length. -/
def H2 : Prop :=
  let S (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
  let P (d N n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*(((n/p)/p^j)%p)<p)
  ∃ C : ℕ, 0<C ∧ ∀ D : ℕ, 0<D → (∀ L : ℕ, ∃ N≥L, N<D*(S N).card) →
    ∃ d : ℕ, 5≤d ∧ 294912*D*C^2≤d^2 ∧ ∃ b : ℕ, b≤9*d ∧
      ∀ L : ℕ, ∃ N≥L, 34^d≤N ∧ N<C*D*(S N).card ∧
        ((S N).card : ℤ) ≤ (C : ℤ) * ∑ k∈range (2*b+2),
          (-1 : ℤ)^k * ∑ n∈S N, ((P d N n).card.choose k : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H3 := by
  classical
  let S (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
  let P (d N n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*(((n/p)/p^j)%p)<p)
  let F (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom)
  let T (d N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → N<p^d →
        p∣n.descFactorial 18 → p∣n.centralBinom)
  rintro supply ⟨C,hC,bonus⟩ _ _
  obtain ⟨D,hD,stock⟩ := sqrt_positive_iff.mp supply
  obtain ⟨d,hd,margin,b,_hb,slices⟩ := bonus D hD stock
  let K := D*C^2
  intro d₀
  refine ⟨max d₀ (2*K),le_max_left ..,?_⟩
  intro L
  obtain ⟨N,above,big,sample,ret⟩ := slices L
  let Y := (S N).filter (fun n => (P d N n).card=0)
  obtain ⟨_fsub,tsub,_bounded⟩ := at_scale d N big
  have ysub : Y ⊆ T d N := tsub
  have odd : Odd (2*b+1) := ⟨b,by omega⟩
  have bound := DensityMoment.odd_moment_lower (S N) (P d N) (2*b+1) odd
  have fractionZ : ((S N).card : ℤ) ≤ (C : ℤ)*(Y.card : ℤ) := by
    exact ret.trans (mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg _))
  have fraction : (S N).card ≤ C*Y.card := by exact_mod_cast fractionZ
  have dense : N<K*(T d N).card := calc
    N < C*D*(S N).card := sample
    _ ≤ C*D*(C*Y.card) := Nat.mul_le_mul_left _ fraction
    _ = K*Y.card := by dsimp only [K]; ring
    _ ≤ K*(T d N).card := Nat.mul_le_mul_left _ (card_le_card ysub)
  have fullDense : N<2*K*(F N).card := retain_density (by omega : 0<d) dense
    (DensityTail.loss_at_scale d N hd) (by simpa only [K,Nat.mul_assoc] using margin)
  have fsub : F N ⊆ T (max d₀ (2*K)) N := by
    intro n hn
    obtain ⟨below,lo,all⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨below,lo,fun p hp _hw => all p hp⟩
  exact ⟨N, above, fullDense.trans_le (Nat.mul_le_mul (le_max_right ..) (card_le_card fsub))⟩

/-- Full-density endpoints witness both residual statements, and keeping a
positive fraction on one scale suffices to recover the original moving cutoff. -/
theorem equivalent_bounds : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H3 ↔ H1 ∧ H2 := by
  classical
  constructor
  · intro parent
    obtain ⟨K,frequent⟩ := DensityTail.moving_to_full (parent prefix_carries legendre_carries)
    let S (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime → 34<p →
        p∣n.descFactorial 18 → p^2≤2*n)
    let P (d N n : ℕ) := (n.descFactorial 18).primeFactors.filter (fun p => N<p^d ∧
        ∀ j<d, 2*(((n/p)/p^j)%p)<p)
    let F (N : ℕ) := (range N).filter (fun n => 18≤n ∧ ∀ p : ℕ, p.Prime →
        p∣n.descFactorial 18 → p∣n.centralBinom)
    let C := K+1
    have hC : 0<C := Nat.succ_pos _
    have abundant : ∀ L : ℕ, ∃ N≥L, N<C*(F N).card := by
      intro L
      obtain ⟨N,hN,good⟩ := frequent L
      exact ⟨N,hN,good.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ K))⟩
    constructor
    · apply sqrt_positive_iff.mpr
      refine ⟨C,hC,fun L => ?_⟩
      obtain ⟨N,hN,good⟩ := abundant L
      exact ⟨N,hN,good.trans_le (Nat.mul_le_mul_left C (card_le_card (full_subset_smooth N)))⟩
    · refine ⟨C,hC,?_⟩
      intro D hD _stock
      let J := 294912*D*C^2
      let d := max 5 J
      have hd : 5≤d := le_max_left .. 
      have margin : J≤d^2 := (le_max_right 5 J).trans (Nat.le_self_pow (by decide : 2≠0) d)
      refine ⟨d,hd,margin,9*d,le_rfl,?_⟩
      intro L
      obtain ⟨N,hN,good⟩ := abundant (max L (34^d))
      have big : 34^d≤N := (le_max_right ..).trans hN
      obtain ⟨fsub,_tsub,bounded⟩ := at_scale d N big
      let Y := (S N).filter (fun n => (P d N n).card=0)
      have fsub' : F N ⊆ Y := fsub
      have ysub : Y ⊆ S N := filter_subset .. 
      have hD' : C≤C*D := by
        simpa using (Nat.mul_le_mul_left C (show 1≤D by omega))
      have hSample : N<C*D*(S N).card := good.trans_le
        (Nat.mul_le_mul hD' (card_le_card (fsub'.trans ysub)))
      refine ⟨N,(le_max_left ..).trans hN,big,hSample,?_⟩
      have hSN : (S N).card≤N := calc
        (S N).card ≤ (range N).card := card_le_card (filter_subset ..)
        _ = N := card_range N
      have hY : (S N).card≤C*Y.card := hSN.trans
        (good.le.trans (Nat.mul_le_mul_left C (card_le_card fsub')))
      have cap : ∀ n∈S N, (P d N n).card≤18*d+1 := by
        intro n hn
        exact (bounded n hn).trans (Nat.le_succ _)
      have identity := DensityMoment.avoidance_count (S N) (P d N) (18*d+1) cap
      have arith : 2*(9*d)+2=(18*d+1)+1 := by omega
      change ((S N).card : ℤ) ≤ (C : ℤ) * ∑ k∈range (2*(9*d)+2),
        (-1 : ℤ)^k * ∑ n∈S N, ((P d N n).card.choose k : ℤ)
      rw [arith,identity]
      exact_mod_cast hY
  · rintro ⟨stock,moments⟩
    exact main stock moments


end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1
