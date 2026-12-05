import OMAReductions.R_oeis_a393710_R1_H2_R1

-- Credit: @JohannesDav

/-! Reduce the odd-input step to small splitting primes for two explicit families of real quadratic fields. A least-prime-factor argument and a nearest-square construction handle the other inputs. -/

namespace A393710Research

/-- A nonzero square residue below the Minkowski bound gives a second
triple for n = 3 mod 4, even when the quotient must become the middle part. -/
theorem extra_of_root (n d r : ℕ) (hd : 3 ≤ d) (hr : 0<r) (hs : 2*r≤d)
    (hn : d^2 ≤ n) (he : n%4=3) (div : d ∣ n-r^2) : (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) := by
  have rr : r^2 ≤ n := (Nat.pow_le_pow_left (by omega : r≤d) 2).trans hn
  obtain ⟨z,hz⟩ := div
  have eq : r^2+d*z=n := by omega
  have rz : r<z := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    nlinarith [Nat.mul_le_mul hs hs, Nat.mul_le_mul_left d hs]
  have zbig : 2<z := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    have h₁ := Nat.mul_le_mul hs hs
    nlinarith [Nat.zero_le ((d-3)^2), show 3*d ≤ d*d from Nat.mul_le_mul_right d hd]
  have ne : d≠z := by
    rintro rfl
    have mod4 (x:ℕ) : x^2%4=0 ∨ x^2%4=1 := by
      have e := Nat.mod_lt x (by decide : 0<4)
      rw [Nat.pow_mod x]
      interval_cases x%4 <;> decide
    have e := he
    rw [← eq,← Nat.pow_two,Nat.add_mod] at e
    rcases mod4 r with h|h <;> rcases mod4 d with g|g <;> simp [h,g] at e
  by_cases h : d<z
  · exact ⟨r,d,z,hr,by omega,by omega,h,eq⟩
  · exact ⟨r,z,d,hr,rz,zbig,by omega,by simpa [Nat.mul_comm] using eq⟩

/-- Use the half-difference of two close odd factors as the modulus. -/
theorem factor_gap (p d : ℕ) (hp : 1<p) (hd : 3≤d) (nondiv : ¬ d∣p)
    (he : (p*(p+2*d))%4=3) : (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=(p*(p+2*d))) := by
  by_cases big : 2*p<d
  · exact ⟨p,2*p,d,by omega,by omega,by omega,big,by ring⟩
  have hn : d^2≤p*(p+2*d) := by nlinarith [Nat.mul_le_mul_right d (show d≤2*p by omega)]
  let u := p%d
  have hu : u<d := Nat.mod_lt _ (by omega)
  have up : 0<u := by
    by_contra! h
    apply nondiv
    exact Nat.dvd_of_mod_eq_zero (by change u=0; omega)
  have m : p*(p+2*d) ≡ u^2 [MOD d] := by
    calc p*(p+2*d) ≡ p*p [MOD d] := Nat.ModEq.mul_left p
            (by simp [Nat.ModEq,Nat.add_mod])
         _ ≡ u^2 [MOD d] := by simp [u,pow_two,Nat.ModEq,Nat.mul_mod]
  let r := min u (d-u)
  have rs : 2*r≤d := by dsimp [r]; omega
  have rp : 0<r := by dsimp [r]; omega
  have rm : r^2 ≡ u^2 [MOD d] := by
    by_cases h : u≤d-u
    · rw [show r=u from min_eq_left h]
    · rw [show r=d-u from min_eq_right (by omega)]
      have ee : (d-u)^2+2*d*u = u^2+d*d := by
        zify [hu.le]; ring
      have mm := congrArg (· % d) ee
      simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using mm
  apply extra_of_root _ d r hd rp rs hn he
  have le : r^2≤p*(p+2*d) := (Nat.pow_le_pow_left (by omega : r≤d) 2).trans hn
  exact (Nat.modEq_iff_dvd' le).mp (rm.trans m.symm)

/-- Under the existing odd-step hypothesis on divisors, every composite
exception has to be a product of twin primes. -/
theorem composite_twin_or_extra {n : ℕ} (large : 20000 < n) (res : n%4=3)
    (rough : ∀ d : ℕ, 3 ≤ d → d ∣ n → n ≤ 5*d^2) (np : ¬ n.Prime) :
    (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) ∨ ∃ p : ℕ, p.Prime ∧ (p+2).Prime ∧ n=p*(p+2) := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have eq : p*q=n := Nat.mul_div_cancel' pd
  have pq : p ≤ q := Nat.minFac_le_div (by omega) np
  have p3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! small
    have t : p=2 := by omega
    rw [t] at eq
    omega
  have top := rough p p3 pd
  have big : 5<p := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hq : q.Prime := by
    by_contra notprime
    have sq := Nat.minFac_sq_le_self (by omega : 0<q) notprime
    have divq : q ∣ n := ⟨p, by rw [←eq, Nat.mul_comm]⟩
    have rprime := Nat.minFac_prime (show q≠1 by omega)
    have le : p ≤ q.minFac := Nat.minFac_le_of_dvd rprime.two_le
      (dvd_trans (Nat.minFac_dvd q) divq)
    have low := (Nat.pow_le_pow_left le 2).trans sq
    have lt : 5*p < p*p := Nat.mul_lt_mul_of_pos_right big (by omega)
    have ltq : 5*p < q := by nlinarith
    have := Nat.mul_lt_mul_of_pos_left ltq (show 0<p by omega)
    nlinarith
  have mod : p%4*(q%4)%4=3 := by simpa only [←Nat.mul_mod,eq] using res
  have pr : p%4<4 := Nat.mod_lt _ (by decide)
  have qr : q%4<4 := Nat.mod_lt _ (by decide)
  have rem : (p%4=1 ∧ q%4=3) ∨ (p%4=3 ∧ q%4=1) := by
    interval_cases p%4 <;> interval_cases q%4 <;> norm_num at *
  let d := (q-p)/2
  have gap : q=p+2*d := by dsimp [d]; rcases rem with h|h <;> omega
  have odd : d%2=1 := by dsimp [d]; rcases rem with h|h <;> omega
  by_cases one : d=1
  · right
    exact ⟨p,hp,by simpa [gap,one] using hq, by simpa [gap,one] using eq.symm⟩
  left
  have nd : ¬ d ∣ p := by
    intro dv
    have same := (hp.eq_one_or_self_of_dvd d dv).resolve_left one
    have divides : p ∣ q := ⟨3,by rw [gap,same]; ring⟩
    have := (hq.eq_one_or_self_of_dvd p divides).resolve_left (by omega)
    omega
  rw [←eq,gap]
  apply factor_gap _ _ (by omega) (by omega) nd
  rwa [←gap,eq]

private theorem near_extra {n s d : ℕ} (hp : n.Prime) (hd : 3≤d) (small : d<s)
    (gap : n=s^2+d ∨ n+d=s^2) : (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) := by
  have ds : d ≤ s := by omega
  have low : s^2≤n+d := by rcases gap with h|h <;> omega
  have dn : d<n := by nlinarith [Nat.mul_le_mul ds ds]
  have congr : n ≡ s^2 [MOD d] := by
    rcases gap with h|h
    · rw [h]; simp [Nat.ModEq]
    · rw [←h]; simp [Nat.ModEq]
  let r := s%d
  have rr : r<d := Nat.mod_lt _ (by omega)
  have m : n ≡ r^2 [MOD d] := congr.trans (by simp [r,Nat.ModEq,Nat.pow_mod])
  have pos : 0<r := by
    by_contra! bad
    have hz : r=0 := by omega
    have divides : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa [hz,Nat.ModEq] using m)
    rcases hp.eq_one_or_self_of_dvd d divides with h|h <;> omega
  have bound : r ≤ s-d := by
    change s%d ≤ s-d
    rw [Nat.mod_eq_sub_mod ds]
    exact Nat.mod_le _ _
  have eqs : s=d+(s-d) := by omega
  have diff : 1 ≤ s-d := by omega
  have xsmall : r^2+d^2<n := by
    have v := Nat.pow_le_pow_left bound 2
    have k := Nat.mul_le_mul_left d diff
    have h : s^2 = d^2+2*d*(s-d)+(s-d)^2 := by nth_rw 1 [eqs]; ring
    nlinarith
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' (by omega : r^2≤n)).mp m.symm
  have eq : r^2+d*z=n := by omega
  refine ⟨r,d,z,pos,rr,by omega,?_,eq⟩
  by_contra! h
  have := Nat.mul_le_mul_left d h
  nlinarith

/-- A prime without an extra triple is within two of a square. -/
theorem prime_near {n : ℕ} (large : 20000<n) (hp : n.Prime) :
    (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) ∨ ∃ s d : ℕ, d≤2 ∧ (n=s^2+d ∨ n+d=s^2) := by
  let t := n.sqrt
  have left : t^2 ≤ n := Nat.sqrt_le' n
  have right : n < (t+1)^2 := Nat.lt_succ_sqrt' n
  have big : 3 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have make (s d : ℕ) (ds : d<s) (gap : n=s^2+d ∨ n+d=s^2) :
      (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) ∨ ∃ s d : ℕ, d≤2 ∧ (n=s^2+d ∨ n+d=s^2) := by
    by_cases short : d≤2
    · exact Or.inr ⟨s,d,short,gap⟩
    · exact Or.inl (near_extra hp (by omega) ds gap)
  by_cases lower : n≤t^2+t
  · have ne : n≠t^2+t := by
      intro h
      have dvd : t ∣ n := ⟨t+1,by rw [h]; ring⟩
      rcases hp.eq_one_or_self_of_dvd t dvd with e|e
      · omega
      · nlinarith
    exact make t (n-t^2) (by omega) (Or.inl (by omega))
  · have eq : (t+1)^2=t^2+2*t+1 := by ring
    exact make (t+1) ((t+1)^2-n) (by omega) (Or.inr (by omega))

/-- In the residue class three modulo four only the gap two survives. -/
theorem prime_two_or_extra {n : ℕ} (large : 20000<n) (hp : n.Prime) (res : n%4=3) :
    (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) ∨ ∃ s : ℕ, n=s^2+2 ∨ n+2=s^2 := by
  rcases prime_near large hp with h|⟨s,d,short,gap⟩
  · exact Or.inl h
  right
  by_cases two : d=2
  · exact ⟨s,two ▸ gap⟩
  exfalso
  have sqmod : s^2%4=0 ∨ s^2%4=1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt s (by decide : 0<4)
    interval_cases s%4 <;> decide
  have rem : n+1=s^2 := by
    rcases gap with h|h
    · have m := congrArg (· % 4) h
      rw [Nat.add_mod] at m
      rcases sqmod with g|g <;> omega
    · rcases sqmod with g|g <;> omega
  have big : 3<s := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have dvd : s-1 ∣ n := by
    refine ⟨s+1,?_⟩
    have eq : (s-1)*(s+1)+1=s^2 := by zify [show 1 ≤ s by omega]; ring
    omega
  rcases hp.eq_one_or_self_of_dvd (s-1) dvd with h|h
  · omega
  · have small : s-1<s := by omega
    nlinarith

end A393710Research

namespace OMA.R_oeis_a393710_R1_H2_R1_H1_R1
open A393710Research

/-- Small splitting for the discriminants coming from twin primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (p+2).Prime → 20000 < p*(p+2) →
    (∃ q r : ℕ, q.Prime ∧ 3 ≤ q ∧ q^2 ≤ (p*(p+2)) ∧
    0 < r ∧ 2*r ≤ q ∧ (p*(p+2)) ≡ r^2 [MOD q])

/-- Small splitting for prime radicands two away from a square. -/
def H2 : Prop := ∀ n s : ℕ, n.Prime → n%4=3 → 20000<n →
    (n=s^2+2 ∨ n+2=s^2) → (∃ q r : ℕ, q.Prime ∧ 3 ≤ q ∧ q^2 ≤ n ∧
    0 < r ∧ 2*r ≤ q ∧ n ≡ r^2 [MOD q])

theorem main : H1 → H2 → OMA.R_oeis_a393710_R1_H2_R1.H1 := by
  intro twin near n large _ odd rough _
  have ofSplit (res : n%4=3) (h : (∃ q r : ℕ, q.Prime ∧ 3 ≤ q ∧ q^2 ≤ n ∧
    0 < r ∧ 2*r ≤ q ∧ n ≡ r^2 [MOD q])) : (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) := by
    obtain ⟨q,r,_,q3,bound,pos,half,root⟩ := h
    apply extra_of_root n q r q3 pos half bound res
    have le := (Nat.pow_le_pow_left (show r≤q by omega) 2).trans bound
    exact (Nat.modEq_iff_dvd' le).mp root.symm
  have extra : (∃ x y z : ℕ, 0<x ∧ x<y ∧ 2<y ∧ y<z ∧ x^2+y*z=n) := by
    by_cases one : n%4=1
    · exact ⟨1,4,(n-1)/4,by decide,by decide,by decide,by omega,by omega⟩
    have res : n%4=3 := by omega
    by_cases prime : n.Prime
    · rcases prime_two_or_extra large prime res with hit|⟨s,gap⟩
      · exact hit
      · exact ofSplit res (near n s prime res large gap)
    · rcases composite_twin_or_extra large res rough prime with hit|⟨p,hp,hq,eq⟩
      · exact hit
      · apply ofSplit res
        exact eq ▸ twin p hp hq (eq ▸ large)
  obtain ⟨x,y,z,hx,hxy,hy,hyz,eq⟩ := extra
  refine ⟨x,y,hx,hxy,hy,?_,?_⟩
  · have := Nat.mul_lt_mul_of_pos_left hyz (show 0<y by omega)
    nlinarith
  · rw [←eq]
    simp [Nat.ModEq,Nat.add_mod]

end OMA.R_oeis_a393710_R1_H2_R1_H1_R1
