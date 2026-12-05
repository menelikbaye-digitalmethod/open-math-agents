import OMAStatements.S_oeis_a028231

-- Wesolowski's characterization, Barker's recurrence (OEIS A028231).
-- Statement @adamghaida; first formalization @sergevzhukov-pixel (#16707).
-- Use the fundamental Pell solution 2+√3 and its odd powers instead of
-- the incumbent's specialized two-coordinate descent (f97a776fa7b8ca9e74f6419db2ad6ef046f598cd).
open Pell Pell.Solution₁ OMA.S_oeis_a028231

private def e : Solution₁ 3 := mk 2 1 (by norm_num)

private theorem fundamental : IsFundamental e := by
  refine ⟨by decide,by decide,fun {b} hb => ?_⟩
  change 2 ≤ b.x
  omega

private theorem parity (n : ℕ) : (e^n).x%2=((n:ℤ)+1)%2 ∧ (e^n).y%2=(n:ℤ)%2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,x_mul,y_mul]
    change ((e^n).x*2+3*((e^n).y*1))%2= _ ∧ ((e^n).x*1+(e^n).y*2)%2= _
    push_cast
    omega

private def P (n : ℕ) : Solution₁ 3 := e^(2*n+1)
private def f (n : ℕ) : ℕ := ((3*(P n).y-1)/2).toNat

private theorem fy (n : ℕ) : 2*(f n:ℤ)+1=3*(P n).y := by
  have h := (parity (2*n+1)).2
  have hpos : 0<(P n).y := y_pow_succ_pos fundamental.x_pos fundamental.2.1 _
  dsimp [f,P] at *
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private theorem mono : StrictMono f := by
  intro i j hij
  have h := fundamental.y_strictMono (show ((2*i+1:ℕ):ℤ)<((2*j+1:ℕ):ℤ) by omega)
  simp only [zpow_natCast] at h
  have hi := fy i
  have hj := fy j
  change (P i).y<(P j).y at h
  omega

private theorem terms (k : ℕ) : IsTerm k ↔ ∃ n, f n=k := by
  constructor
  · rintro ⟨hd,t,ht⟩
    have H : k^2+k+1=3*t^2 := by
      have := Nat.div_mul_cancel hd
      rw [ht] at this
      nlinarith
    have hh : 3 ∣ (2*k+1)^2+3 := ⟨4*t^2,by nlinarith⟩
    have hs : 3 ∣ 2*k+1 := (by decide : Nat.Prime 3).dvd_of_dvd_pow (by simpa using Nat.dvd_sub hh (dvd_refl 3))
    obtain ⟨s,hs⟩ := hs
    have E : (2*(t:ℤ))^2-3*(s:ℤ)^2=1 := by
      have h : (k:ℤ)^2+k+1=3*(t:ℤ)^2 := by exact_mod_cast H
      have h' : 2*(k:ℤ)+1=3*(s:ℤ) := by exact_mod_cast hs
      nlinarith [congrArg (fun z : ℤ => z^2) h']
    let b : Solution₁ 3 := mk (2*t) s E
    have ht0 : 0<t := by by_contra! h; interval_cases t; simp at H
    obtain ⟨m,hm⟩ := fundamental.eq_pow_of_nonneg (a:=b) (by dsimp [b]; positivity) (by simp [b])
    have hx := congrArg Solution₁.x hm
    have hy := congrArg Solution₁.y hm
    simp [b] at hx hy
    have hpar := (parity m).1
    rw [← hx] at hpar
    obtain ⟨n,hn⟩ : ∃ n : ℕ,m=2*n+1 := ⟨m/2,by omega⟩
    refine ⟨n,?_⟩
    rw [hn] at hy
    have := fy n
    change (s:ℤ)=(P n).y at hy
    omega
  · rintro ⟨n,rfl⟩
    have hx := (parity (2*n+1)).1
    have hp : 0<(P n).x := x_pow_pos fundamental.x_pos _
    let t := ((P n).x/2).toNat
    have ht : 2*(t:ℤ)=(P n).x := by
      dsimp [t,P] at *
      push_cast at hx
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have H := (P n).prop
    have h := fy n
    have E : (f n)^2+f n+1=3*t^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      nlinarith [congrArg (fun z : ℤ => z^2) ht,congrArg (fun z : ℤ => z^2) h]
    exact ⟨⟨t^2,E⟩,t,by rw [E,Nat.mul_div_cancel_left _ (by decide)]; ring⟩

private theorem enum (n : ℕ) : a n=f n := by
  have hr : Set.ofPred IsTerm=Set.range f := by ext k; exact terms k
  have hi : (Set.ofPred IsTerm).Infinite := hr ▸ Set.infinite_range_of_injective mono.injective
  have h := Nat.nth_comp_of_strictMono (n:=n) (p:=IsTerm) mono (fun k hk => (terms k).1 hk) (fun h => (hi h).elim)
  rw [Nat.nth_of_forall (fun i _ => (terms (f i)).2 ⟨i,rfl⟩)] at h
  exact h.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a028231.main := by
  intro n
  have step (k : ℕ) : P (k+1)=P k*e^2 := by dsimp [P]; rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
  have xx : (e^2).x=7 := by decide
  have yy : (e^2).y=4 := by decide
  have h0 := fy n
  have h1 := fy (n+1)
  have h2 := fy (n+2)
  have h3 := fy (n+3)
  simp only [step,x_mul,y_mul,xx,yy] at h1 h2 h3
  simp only [enum]
  linarith
