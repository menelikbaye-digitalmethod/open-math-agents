import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1

/-!
Remove the seed prime w, its child q and the two primes p,r below q.
The reduced complementary fraction n/d determines all four: n=w, the
first gcd gives q, the second gives pr and p+r, and the square root gives
the individual children. If the complement lies in [0,c+1], an integral
dyadic gap gives a uniform bound without either hypothesis. Otherwise a
shared odd prime in the two child shifts must have its square dividing c.

The elementary normalization in reduced_pair follows reduced_ratio from
the adjacent Cunningham-chain reduction by @yuka30240.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1_H1_R1

/- Uniform separation from one for triples whose two shifts have no common odd prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) → 9 ≤ c →
  ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
    let b := 2^a*c
    let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
    let A := u*∏ s ∈ T, (1+s)
    let B := (2*b)*∏ s ∈ T, s
    let n := A/A.gcd B
    let d := B/A.gcd B
    let e := (n+1).gcd d
    let y := (n+1)/e
    let f := d/e
    let m := (y+1).gcd f
    let v := (y+1)/m
    let s := f/m-v-1
    let x := (s-Nat.sqrt (s^2-4*v))/2
    let z := s-x
    5 ≤ a → (∃ s ∈ T, c+1 < s) → (∀ w ∈ T, w ∈ Finset.Icc 3 u ∧ w.Prime ∧ ¬w ∣ b) →
    (x*z=v ∧ n.Prime ∧ y.Prime ∧ x.Prime ∧ z.Prime ∧ x<z ∧ 1+z<y ∧ y<n ∧ n≤u ∧
      x ∉ T ∧ z ∉ T ∧ y ∉ T ∧ n ∉ T ∧ n ∣ 2^a+1 ∧ ¬y ∣ u ∧ ¬x ∣ u ∧ ¬z ∣ u ∧
      ¬n ∣ b ∧ ¬y ∣ b ∧ ¬x ∣ b ∧ ¬z ∣ b) →
    (∃ t ∈ c.primeFactors, t ∣ m) →
    (¬ ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ 1+x ∧ l ∣ 1+z) → n ≤ K*(d-n)

/- The common-shift regime has a square divisor drawn from the fixed odd core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) → 9 ≤ c →
  ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
    let b := 2^a*c
    let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
    let A := u*∏ s ∈ T, (1+s)
    let B := (2*b)*∏ s ∈ T, s
    let n := A/A.gcd B
    let d := B/A.gcd B
    let e := (n+1).gcd d
    let y := (n+1)/e
    let f := d/e
    let m := (y+1).gcd f
    let v := (y+1)/m
    let s := f/m-v-1
    let x := (s-Nat.sqrt (s^2-4*v))/2
    let z := s-x
    5 ≤ a → (∃ s ∈ T, c+1 < s) → (∀ w ∈ T, w ∈ Finset.Icc 3 u ∧ w.Prime ∧ ¬w ∣ b) →
    (x*z=v ∧ n.Prime ∧ y.Prime ∧ x.Prime ∧ z.Prime ∧ x<z ∧ 1+z<y ∧ y<n ∧ n≤u ∧
      x ∉ T ∧ z ∉ T ∧ y ∉ T ∧ n ∉ T ∧ n ∣ 2^a+1 ∧ ¬y ∣ u ∧ ¬x ∣ u ∧ ¬z ∣ u ∧
      ¬n ∣ b ∧ ¬y ∣ b ∧ ¬x ∣ b ∧ ¬z ∣ b) →
    (∃ t ∈ c.primeFactors, t ∣ m) →
    (∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l^2 ∣ c ∧ l ∣ 1+x ∧ l ∣ 1+z) → n ≤ K*(d-n)

/- Erasing a fork recovers the branching prime as a reduced numerator.  A
second gcd recovers the cofactor of its two children.  Their symmetric
polynomials then give both children without enumerating divisors. -/
theorem reduced_pair {A B x y : ℕ} (hA : 0 < A) (hx : 0 < x)
    (hcop : x.Coprime y) (h : A*y = B*x) :
    A / A.gcd B = x ∧ B / A.gcd B = y := by
  obtain ⟨g, hg⟩ : x ∣ A := hcop.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  have hgpos : 0 < g := by by_contra! hn; simp [show g = 0 by omega] at hg; omega
  have hb : B = g*y := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [← h, hg]
    ac_rfl
  have ha : A = g*x := hg.trans (mul_comm _ _)
  rw [ha, hb, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one,
    Nat.mul_div_cancel_left _ hgpos, Nat.mul_div_cancel_left _ hgpos]
  exact ⟨rfl, rfl⟩

theorem reconstruct_fork {A B k p r q : ℕ} (hA : 0 < A) (hk : 0 < k)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hpr : p < r)
    (hrq : 1+r < q) (hpe : ¬ p ∣ 1+r) (hre : ¬ r ∣ 1+p)
    (hedge : q+1 = k*(p*r)) (hcross : A*(k*((1+p)*(1+r))) = B*q) :
    let n := A / A.gcd B
    let d := B / A.gcd B
    let m := (n+1).gcd d
    let v := (n+1)/m
    let s := d/m-v-1
    let x := (s-Nat.sqrt (s^2-4*v))/2
    n=q ∧ d=k*((1+p)*(1+r)) ∧ m=k ∧ v=p*r ∧ s=p+r ∧ x=p ∧ s-x=r := by
  have hkq : k < q := by
    have h3 : 3 ≤ p*r := by nlinarith only [Nat.mul_le_mul hp.two_le hr.two_le]
    have h := Nat.mul_le_mul_left k h3
    omega
  have cq (z : ℕ) (hz : 0 < z) (hzq : z < q) : q.Coprime z :=
    hq.coprime_iff_not_dvd.mpr (fun hd => hzq.not_ge (Nat.le_of_dvd hz hd))
  have cop := (cq k hk hkq).mul_right ((cq (1+p) (by omega) (by omega)).mul_right
    (cq (1+r) (by omega) hrq))
  obtain ⟨hn,hd⟩ := reduced_pair hA hq.pos cop hcross
  have cp : p.Coprime ((1+p)*(1+r)) := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hp.dvd_mul.mp h).elim (fun h' => hp.not_dvd_one ((Nat.dvd_add_left dvd_rfl).mp h')) hpe)
  have cr : r.Coprime ((1+p)*(1+r)) := hr.coprime_iff_not_dvd.mpr (fun h =>
    (hr.dvd_mul.mp h).elim hre (fun h' => hr.not_dvd_one ((Nat.dvd_add_left dvd_rfl).mp h')))
  have hc := cp.mul_left cr
  have hs : (1+p)*(1+r)-p*r-1=p+r := by
    have he : (1+p)*(1+r)=p*r+1+(p+r) := by ring
    omega
  have hdis : (p+r)^2=(r-p)^2+4*(p*r) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hpr.le
    simp only [Nat.add_sub_cancel_left]
    ring
  dsimp only
  rw [hn,hd,hedge,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one,
    Nat.mul_div_cancel_left _ hk,Nat.mul_div_cancel_left _ hk,hs]
  have discr : (p+r)^2-4*(p*r)=(r-p)^2 := by omega
  rw [discr,Nat.sqrt_eq']
  omega

theorem bound_from_gap {p r k n d K : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hk : 0 < k) (hn : n+1=k*(p*r)) (hd : d=k*((1+p)*(1+r)))
    (hgap : n ≤ K*(d-n)) : p ≤ 4*K+1 := by
  have hds : d = (n+1)+k*(p+r+1) := by rw [hn,hd]; ring
  have hdiff : d-n=k*(p+r+1)+1 := by omega
  have h1 : k*(p*r) ≤ K*(k*(p+r+1)+1)+1 := by
    rw [hdiff] at hgap
    omega
  have hr : 1 ≤ r := le_trans hp hpr
  have h2 : k*(p+r+1)+1 ≤ (k*r)*4 := by
    have hp' := Nat.mul_le_mul_left k hpr
    have hr' := Nat.mul_le_mul_left k hr
    nlinarith only [hp',hr',hk]
  have h3 : 1 ≤ k*r := Nat.mul_pos hk hr
  apply Nat.le_of_mul_le_mul_right (c := k*r)
  · calc
      p*(k*r) = k*(p*r) := by ring
      _ ≤ K*(k*(p+r+1)+1)+1 := h1
      _ ≤ K*((k*r)*4)+(k*r) := Nat.add_le_add (Nat.mul_le_mul_left _ h2) h3
      _ = (4*K+1)*(k*r) := by ring
  · exact h3

theorem recover_seeded_fork {A B j k p r q w : ℕ}
    (hA : 0 < A) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hw : w.Prime)
    (hpr : p < r) (hrq : 1+r < q) (hqw : q < w)
    (hpe : ¬ p ∣ 1+r) (hre : ¬ r ∣ 1+p)
    (hfork : q+1 = k*(p*r)) (hseed : w+1 = j*q)
    (hcross : A*(j*(k*((1+p)*(1+r)))) = B*w) :
    let n := A / A.gcd B
    let d := B / A.gcd B
    let e := (n+1).gcd d
    let y := (n+1)/e
    let f := d/e
    let m := (y+1).gcd f
    let v := (y+1)/m
    let s := f/m-v-1
    let x := (s-Nat.sqrt (s^2-4*v))/2
    n=w ∧ d=j*(k*((1+p)*(1+r))) ∧ e=j ∧ y=q ∧ m=k ∧ v=p*r ∧ x=p ∧ s-x=r := by
  have hprod : 3 ≤ p*r := by nlinarith only [Nat.mul_le_mul hp.two_le hr.two_le]
  have hkq : k < q := by have := Nat.mul_le_mul_left k hprod; omega
  have hjw : j < w := by have := Nat.mul_le_mul_left j hq.two_le; omega
  have cp {z s : ℕ} (h : z.Prime) (hs : 0 < s) (hlt : s < z) : z.Coprime s :=
    h.coprime_iff_not_dvd.mpr (fun hx => hlt.not_ge (Nat.le_of_dvd hs hx))
  have cq := (cp hq hk hkq).mul_right
    ((cp hq (by omega : 0<1+p) (show 1+p<q by omega)).mul_right
      (cp hq (by omega : 0<1+r) hrq))
  have cw := (cp hw hj hjw).mul_right ((cp hw hk (hkq.trans hqw)).mul_right
    ((cp hw (by omega : 0<1+p) (show 1+p<w by omega)).mul_right
      (cp hw (by omega : 0<1+r) (hrq.trans hqw))))
  obtain ⟨hn,hd⟩ := reduced_pair hA hw.pos cw hcross
  have old := reconstruct_fork (A := q) (B := k*((1+p)*(1+r))) hq.pos hk
    hp hr hq hpr hrq hpe hre hfork (by ring)
  dsimp only at old ⊢
  simp only [cq.gcd_eq_one,Nat.div_one] at old
  rw [hn,hd,hseed,Nat.gcd_mul_left,cq.gcd_eq_one,mul_one,
    Nat.mul_div_cancel_left _ hj,Nat.mul_div_cancel_left _ hj]
  exact ⟨rfl,rfl,rfl,rfl,old.2.2.1,old.2.2.2.1,old.2.2.2.2.2.1,old.2.2.2.2.2.2⟩

theorem transfer_gap {p r k q j n d K : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hk : 0 < k) (hj : 0 < j) (hq : q+1=k*(p*r)) (hn : n+1=j*q)
    (hd : d=j*(k*((1+p)*(1+r)))) (hgap : n ≤ K*(d-n)) : p ≤ 8*K+5 := by
  let f := k*((1+p)*(1+r))
  have hf : f=q+1+k*(1+p+r) := by dsimp [f]; rw [hq]; ring
  have fbig : q<f := by omega
  have dgap : d-n = j*(f-q)+1 := by
    have : j*q+j*(f-q)=j*f := by rw [← mul_add, Nat.add_sub_of_le fbig.le]
    change d=j*f at hd
    omega
  rw [dgap] at hgap
  have step : q ≤ K*(f-q)+(K+1) := by
    apply Nat.le_of_mul_le_mul_right (c := j)
    · have hj' := Nat.mul_le_mul_left (K+1) hj
      calc
        q*j = n+1 := by rw [hn]; ring
        _ ≤ K*(j*(f-q)+1)+1 := by omega
        _ ≤ (K*(f-q)+(K+1))*j := by nlinarith only [hj']
    · exact hj
  have hbig : 1 ≤ f-q := by omega
  have step' : q ≤ (2*K+1)*(f-q) := by
    have hscale := Nat.mul_le_mul_left (K+1) hbig
    nlinarith only [step,hscale]
  have bound := bound_from_gap hp hpr hk hq (show f=k*((1+p)*(1+r)) from rfl) step'
  omega

/- A complementary support lying in a fixed finite set cannot generate a
sequence of reduced fractions tending to one from below. -/
theorem dyadic_separation {z U V A B n d M : ℕ} (hU : U ≤ M)
    (ha : A=(z+1)*U) (hb : B=z*V) (hA : 0<A)
    (hcross : A*d=B*n) (hd : n<d) : n ≤ (M*(M+2))*(d-n) := by
  have hAB : A<B := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left hd hA
    have hle := Nat.mul_le_mul_right n h
    omega
  have hUV : U<V := by
    by_contra! h
    have hle := Nat.mul_le_mul_left z h
    nlinarith only [ha,hb,hAB,hle]
  have hz : z ≤ (B-A)+U := by
    have hle := Nat.mul_le_mul_left z hUV
    nlinarith only [ha,hb,hle,Nat.sub_add_cancel hAB.le]
  have hgap : A ≤ M*(M+2)*(B-A) := by
    have h₁ : z+1 ≤ (B-A)*(U+2) := by
      have hle := Nat.mul_le_mul_left (U+1) (show 1 ≤ B-A by omega)
      nlinarith only [hz,hle]
    calc
      A = (z+1)*U := ha
      _ ≤ ((B-A)*(U+2))*M := Nat.mul_le_mul h₁ hU
      _ ≤ M*(M+2)*(B-A) := by
        rw [show (B-A)*(U+2)*M=M*(U+2)*(B-A) by ring]
        gcongr
  have eqgap : A*(d-n)=(B-A)*n := by
    have aa := Nat.sub_add_cancel hd.le
    have bb := Nat.sub_add_cancel hAB.le
    have hh := congrArg (fun z : ℕ => A*z) aa
    have ii := congrArg (fun z : ℕ => z*n) bb
    nlinarith only [hh,ii,hcross]
  apply Nat.le_of_mul_le_mul_right (c := B-A)
  · calc
      n*(B-A) = A*(d-n) := by rw [eqgap]; ring
      _ ≤ (M*(M+2)*(B-A))*(d-n) := Nat.mul_le_mul_right _ hgap
      _ = _ := by ring
  · omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  classical
  intro hfree hshared c hc hpower hc9
  obtain ⟨K₁, hb₁⟩ := hfree c hc hpower hc9
  obtain ⟨K₂, hb₂⟩ := hshared c hc hpower hc9
  let F := ∏ l ∈ c.primeFactors, (1+l^c.factorization l)
  let M := F * ∏ s ∈ Finset.range (c+2), (1+s)
  let L := max (M*(M+2)) (max K₁ K₂)
  refine ⟨8*L+5, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hinter hS hbal q hqS hoff p r hp hr hpS hrS hne hfork hqu hpu hru hisol hpar
  obtain ⟨w,hwS,hwq,hqwedge,hunique,hseed⟩ := hpar
  let b := 2^a*c
  let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
  change u*(∏ s ∈ S, (1+s))=(2*b)*∏ s ∈ S, s at hbal
  have hqw : q<w := by
    have hle := Nat.le_of_dvd (by omega : 0<1+w) hqwedge
    have hw3 := (Finset.mem_Icc.mp (hinter hwS)).1
    have hq3 := (Finset.mem_Icc.mp (hinter hqS)).1
    obtain ⟨i,hi⟩ := (hS w hwS).1.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := (hS q hqS).1.odd_of_ne_two (by omega)
    omega
  obtain ⟨j,hj⟩ := hqwedge
  have wform : w+1=j*q := by rw [add_comm w 1,hj,mul_comm]
  have jpos : 0<j := by by_contra! h; rw [show j=0 by omega] at wform; omega
  have ordered (p r : ℕ) (hpS : p ∈ S) (hrS : r ∈ S) (hpr : p < r)
      (hpU : ¬ p ∣ u) (hrU : ¬ r ∣ u) (hpe : ¬ p ∣ 1+r) (hre : ¬ r ∣ 1+p)
      (hfork : ∃ t : ℕ, t.Prime ∧ t ∣ c ∧ p*r*t ∣ 1+q) : p ≤ 8*L+5 := by
    obtain ⟨t,ht,htc,i,hi⟩ := hfork
    let k := t*i
    have hedge : q+1 = k*(p*r) := by dsimp [k]; rw [add_comm q 1,hi]; ring
    have hk : 0 < k := by by_contra! h; rw [show k=0 by omega] at hedge; omega
    have hq := (hS q hqS).1
    have hpp := (hS p hpS).1
    have hrr := (hS r hrS).1
    have hww := (hS w hwS).1
    have hp3 := (Finset.mem_Icc.mp (hinter hpS)).1
    have hrq : 1+r < q := by
      have ab : 3*r ≤ p*r := Nat.mul_le_mul_right _ hp3
      have cd : 1*(p*r) ≤ k*(p*r) := Nat.mul_le_mul_right _ hk
      have hr3 := (Finset.mem_Icc.mp (hinter hrS)).1
      omega
    let T := (((S.erase q).erase p).erase r).erase w
    have hps : p ∈ S.erase q := Finset.mem_erase.mpr ⟨by omega,hpS⟩
    have hrs : r ∈ (S.erase q).erase p := Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hrS⟩⟩
    have hws : w ∈ ((S.erase q).erase p).erase r := by
      simp only [Finset.mem_erase]
      exact ⟨by omega,by omega,by omega,hwS⟩
    have split (f : ℕ → ℕ) :
        (∏ s ∈ S, f s)=f q*(f p*(f r*(f w*∏ s ∈ T, f s))) := by
      calc
        _ = f q*(∏ s ∈ S.erase q, f s) := (Finset.mul_prod_erase S f hqS).symm
        _ = _ := by rw [← Finset.mul_prod_erase (S.erase q) f hps,
          ← Finset.mul_prod_erase ((S.erase q).erase p) f hrs,
          ← Finset.mul_prod_erase (((S.erase q).erase p).erase r) f hws]
    let A := u * ∏ s ∈ T, (1+s)
    let B := (2*b)*∏ s ∈ T, s
    let D := j*(k*((1+p)*(1+r)))
    have hcross : A*D=B*w := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos hpp.pos hrr.pos) hq.pos)
      rw [split (fun s => 1+s),split (fun s => s),show 1+q=k*(p*r) by omega,
        show 1+w=j*q by omega] at hbal
      dsimp [A,B,D]
      linear_combination hbal
    have hA : 0 < A := Nat.mul_pos
      (Finset.prod_pos fun _ _ => Nat.add_pos_left Nat.one_pos _)
      (Finset.prod_pos fun _ _ => Nat.add_pos_left Nat.one_pos _)
    have hDv : w < D := by
      have feq : k*((1+p)*(1+r))=q+1+k*(1+p+r) := by rw [hedge]; ring
      have hle := Nat.mul_le_mul_left j (show q ≤ k*((1+p)*(1+r)) by omega)
      dsimp [D]
      omega
    have hbound : w ≤ L*(D-w) := by
      by_cases large : ∃ s ∈ T, c+1 < s
      swap
      · have subset : T ⊆ Finset.range (c+2) := by
          intro s hs
          exact Finset.mem_range.mpr (by by_contra! h; exact large ⟨s,hs,by omega⟩)
        have prodbd : (∏ s ∈ T, (1+s)) ≤ ∏ s ∈ Finset.range (c+2), (1+s) :=
          Finset.prod_le_prod_of_subset_of_one_le' subset (fun _ _ _ => by omega)
        have hU := Nat.mul_le_mul_left F prodbd
        have ha' : A=(2^a+1)*(F*∏ s ∈ T,(1+s)) := by
          have splitu := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1.u_split
            (a := a) (by omega) hc
          change u=(1+2^a)*F at splitu
          dsimp [A]
          rw [splitu]
          ring
        have hb' : B=2^a*((2*c)*∏ s ∈ T,s) := by dsimp [B,b]; ring
        have sm := dyadic_separation hU ha' hb' hA hcross hDv
        exact sm.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      obtain ⟨hn,hd,he,hy,hm,hv,hx,hz⟩ := recover_seeded_fork hA jpos hk
        hpp hrr hq hww hpr hrq hqw hpe hre hedge wform hcross
      dsimp only [A,B,b,u] at hn hd he hy hm hv hx hz
      have nt : ∀ s ∈ T, s ≠ p ∧ s ≠ r ∧ s ≠ q ∧ s ≠ w ∧ s ∈ S := by
        intro s hst
        simp only [T,Finset.mem_erase] at hst
        tauto
      have dataT : ∀ s ∈ T, s ∈ Finset.Icc 3 u ∧ s.Prime ∧ ¬s ∣ b :=
        fun s hst => ⟨hinter (nt s hst).2.2.2.2,hS s (nt s hst).2.2.2.2⟩
      have admiss : p*r=p*r ∧ w.Prime ∧ q.Prime ∧ p.Prime ∧ r.Prime ∧ p < r ∧
          1+r<q ∧ q<w ∧ w≤u ∧ p ∉ T ∧ r ∉ T ∧ q ∉ T ∧ w ∉ T ∧ w ∣ 2^a+1 ∧
          ¬q ∣ u ∧ ¬p ∣ u ∧ ¬r ∣ u ∧ ¬w ∣ b ∧ ¬q ∣ b ∧ ¬p ∣ b ∧ ¬r ∣ b :=
        ⟨rfl,hww,hq,hpp,hrr,hpr,hrq,hqw,(Finset.mem_Icc.mp (hinter hwS)).2,
          fun h => (nt p h).1 rfl,fun h => (nt r h).2.1 rfl,
          fun h => (nt q h).2.2.1 rfl,fun h => (nt w h).2.2.2.1 rfl,
          hseed,hqu,hpU,hrU,(hS w hwS).2,(hS q hqS).2,(hS p hpS).2,(hS r hrS).2⟩
      have hkc : ∃ t ∈ c.primeFactors, t ∣ k :=
        ⟨t,Nat.mem_primeFactors.mpr ⟨ht,htc,hc.pos.ne'⟩,dvd_mul_right t i⟩
      by_cases common : ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ 1+p ∧ l ∣ 1+r
      · obtain ⟨l,hl,hodd,hp',hr'⟩ := common
        have hsq : l^2 ∣ u*(∏ s ∈ S, (1+s)) := by
          rw [split (fun s => 1+s)]
          have hh : l^2 ∣ (1+p)*(1+r) := by rw [pow_two]; exact mul_dvd_mul hp' hr'
          exact hh.trans ⟨u*((1+q)*((1+w)*∏ s ∈ T, (1+s))), by ring⟩
        have hlc := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.odd_sq_dvd_lhs_dvd_core
          hS hbal hl hodd hsq
        have hlT (s : ℕ) (hst : s ∈ S) : (l^2).Coprime s := by
          apply Nat.Coprime.pow_left
          apply hl.coprime_iff_not_dvd.mpr
          intro hdv
          have heq := (Nat.prime_dvd_prime_iff_eq hl (hS s hst).1).mp hdv
          exact (hS s hst).2 (dvd_mul_of_dvd_right (heq ▸ hlc) _)
        have htwo : l.Coprime 2 := (Nat.coprime_primes hl Nat.prime_two).mpr hodd
        have hg : (l^2).Coprime ((2*2^a)*∏ s ∈ S, s) :=
          ((htwo.mul_right (htwo.pow_right a)).pow_left 2).mul_right
            (Nat.coprime_prod_right_iff.mpr (fun s hst => hlT s hst))
        have hdvd : l^2 ∣ c := by
          apply hg.dvd_of_dvd_mul_right
          rw [hbal] at hsq
          convert hsq using 1
          dsimp [b]
          ring
        have cert := hb₂ a T ha large dataT
        rw [hz,hx,hv,hm,hy,hd,hn] at cert
        exact (cert admiss hkc ⟨l,hl,hodd,hdvd,hp',hr'⟩).trans
          (Nat.mul_le_mul_right _ ((le_max_right K₁ K₂).trans (le_max_right _ _)))
      · have cert := hb₁ a T ha large dataT
        rw [hz,hx,hv,hm,hy,hd,hn] at cert
        exact (cert admiss hkc common).trans
          (Nat.mul_le_mul_right _ ((le_max_left K₁ K₂).trans (le_max_right _ _)))
    exact transfer_gap (by omega) hpr.le hk jpos hedge wform rfl hbound
  have hpq : p ≠ q := by
    intro heq
    obtain ⟨t,ht,htc,hd,_⟩ := hfork
    have hpd := (dvd_mul_right p r).trans ((dvd_mul_right (p*r) t).trans hd)
    rw [heq] at hpd
    exact (hS q hqS).1.not_dvd_one ((Nat.dvd_add_left dvd_rfl).mp hpd)
  have hrq : r ≠ q := by
    intro heq
    obtain ⟨t,ht,htc,hd,_⟩ := hfork
    have hrd := (dvd_mul_left r p).trans ((dvd_mul_right (p*r) t).trans hd)
    rw [heq] at hrd
    exact (hS q hqS).1.not_dvd_one ((Nat.dvd_add_left dvd_rfl).mp hrd)
  obtain ⟨t,ht,htc,he,_⟩ := hfork
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le]
    exact ordered p r hpS hrS h hpu hru (hisol r hrS hrq).1 (hisol p hpS hpq).2
      ⟨t,ht,htc,he⟩
  · rw [min_eq_right h.le]
    exact ordered r p hrS hpS h hru hpu (hisol p hpS hpq).2 (hisol r hrS hrq).1
      ⟨t,ht,htc,by simpa [Nat.mul_comm p r] using he⟩


end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1_H1_R1

