import OMAReductions.R_oeis_a208242_R1

/-! The square case for repunit lengths divisible by three. -/

namespace A208242

open OMA.S_oeis_a208242

def phi (k : ℕ) := k^2+k+1
def gap (u : ℕ) := 3*u^2+3*u+1

def OnlyThree (a b : ℕ) : Prop := ∀ q : ℕ, q.Prime → q∣a → q∣b → q=3

private theorem append (b m n : ℕ) :
    repunit b (m+n)=repunit b m+b^m*repunit b n := by
  simp [repunit,Finset.sum_range_add,pow_add,Finset.mul_sum]

theorem triple (b m : ℕ) : repunit b (3*m)=phi (b^m)*repunit b m := by
  rw [show 3*m=m+(m+m) by omega,append b m (m+m),append b m m]
  unfold phi; ring

theorem isolate {b : ℕ} (big : 1<b) (m : ℕ) :
    OnlyThree (phi (b^m)) (repunit b m) := by
  intro q prime dq df
  have id : repunit b m*(b-1)+1=b^m := by
    simpa only [repunit,show b-1+1=b by omega] using geom_sum_mul_add (b-1) m
  have f:=(ZMod.natCast_eq_zero_iff _ q).mpr df
  have one:=(congrArg (fun n : ℕ => (n:ZMod q)) id).symm
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,f,zero_mul,zero_add] at one
  have zero:=(ZMod.natCast_eq_zero_iff _ q).mpr dq
  simp only [phi,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at zero
  have v : (b:ZMod q)^m=1 := by exact_mod_cast one
  rw [v] at zero
  have d : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by norm_num at zero ⊢; exact zero)
  exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp d

theorem unscaled {a b y e : ℕ} (iso : OnlyThree a b) (free : ¬3∣a)
    (eq : a*b=y^e) : ∃ z : ℕ, a=z^e := by
  have cop : a.Coprime b := by
    by_contra h
    obtain ⟨q,prime,da,db⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
    exact free (iso q prime da db ▸ da)
  apply exists_eq_pow_of_mul_eq_pow _ eq
  change IsUnit (a.gcd b)
  rw [show a.gcd b=1 from cop]
  exact isUnit_one

theorem scaled {t b y e : ℕ} (iso : OnlyThree (phi t) b) (ram : 3∣phi t)
    (eq : phi t*b=y^e) : ∃ u z : ℕ, t=3*u+1 ∧ gap u=z^e := by
  have zero:=(ZMod.natCast_eq_zero_iff _ 3).mpr ram
  have one : (t:ZMod 3)=1 := (by decide : ∀ v : ZMod 3, v^2+v+1=0 → v=1)
    _ (by simpa [phi] using zero)
  have rem : t%3=1 := (ZMod.natCast_eq_natCast_iff t 1 3).mp one
  obtain ⟨u,rfl⟩ : ∃ u, t=3*u+1 := ⟨t/3,by omega⟩
  have split : phi (3*u+1)=3*gap u := by unfold phi gap; ring
  have other : OnlyThree (gap u) (3*b) := by
    intro q prime dg db
    rcases prime.dvd_mul.mp db with h|h
    · exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h
    · exact iso q prime (split.symm ▸ dvd_mul_of_dvd_right dg 3) h
  have free : ¬3∣gap u := by rintro ⟨k,h⟩; unfold gap at h; omega
  have prod : gap u*(3*b)=y^e := by rw [split] at eq; convert eq using 1; ring
  obtain ⟨z,zpow⟩:=unscaled other free prod
  exact ⟨u,z,rfl,zpow⟩

end A208242

namespace A208242.SquarePellGap

private theorem slope {C s : ℤ} (cp : 0<C) (sp : 0<s) (eq : C^2=3*s^2+1) :
    3*s<2*C := by
  by_contra! h
  nlinarith only [eq,sq_nonneg s,
    mul_nonneg (sub_nonneg.mpr h) (show 0≤3*s+2*C by omega)]

theorem separated {X D C s : ℤ} (xp : 0<X) (cp : 0<C) (sp : 0<s) (lt : s<D)
    (first : X^2=3*D^2+1) (second : C^2=3*s^2+1) (xe : Even X) (ce : Even C) :
    11*s≤D := by
  by_contra! close
  have dp : 0<D := by omega
  have denom : 0<D*C+X*s := by positivity
  have identity : (D*C-X*s)*(D*C+X*s)=D^2-s^2 := by
    linear_combination D^2*second-s^2*first
  have hi : 0<D*C-X*s := by
    apply (mul_pos_iff_of_pos_right denom).mp
    rw [identity]
    nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<D+s by omega)]
  have lo : D*C-X*s<4 := by
    by_contra! h
    have bound:=mul_le_mul_of_nonneg_right h denom.le
    rw [identity] at bound
    nlinarith only [bound,mul_lt_mul_of_pos_left (slope cp sp second) dp,
      mul_lt_mul_of_pos_right (slope xp dp first) sp,
      mul_pos (sub_pos.mpr close) dp,mul_pos dp sp,sq_nonneg s]
  obtain ⟨a,ha⟩:=xe
  obtain ⟨b,hb⟩:=ce
  have even : D*C-X*s=2*(D*b-a*s) := by rw [ha,hb]; ring
  have two : D*C-X*s=2 := by omega
  have norm : (X*C-3*D*s)^2-3*(D*C-X*s)^2=1 := by
    linear_combination (C^2-3*s^2)*first+second
  rw [two] at norm
  have bad : (X*C-3*D*s)^2=13 := by linarith
  have red:=congrArg (fun z : ℤ => (z:ZMod 8)) bad
  exact (by decide : ∀ v : ZMod 8, v^2≠13) ((X*C-3*D*s:ℤ):ZMod 8)
    (by simpa only [Int.cast_pow,Int.cast_ofNat] using red)

/-- Neither positive t=3u+1 nor its cube can simultaneously supply a scaled square. -/
theorem no_pair {u v z w : ℕ} (pos : 0<u) (row : (3*u+1)^3=3*v+1)
    (first : 3*u^2+3*u+1=z^2) (second : 3*v^2+3*v+1=w^2) : False := by
  obtain ⟨n,hn⟩ : ∃ n, u=n+1 := ⟨u-1,by omega⟩
  have up : 0<z := by by_contra! h; interval_cases z; omega
  have vp : 0<w := by by_contra! h; interval_cases w; omega
  zify at row first second up vp hn
  let r : ℤ := 2*u+1
  let s : ℤ := 2*v+1
  let A : ℤ := 2*z
  let C : ℤ := 2*w
  let X := A^3+9*A*r^2
  let D := 3*r+12*r^3
  have pa : A^2=3*r^2+1 := by dsimp [A,r]; linear_combination -4*first
  have pc : C^2=3*s^2+1 := by dsimp [C,s]; linear_combination -4*second
  have px : X^2=3*D^2+1 := by
    dsimp [X,D]
    linear_combination (A^4+(21*r^2+1)*A^2+144*r^4+24*r^2+1)*pa
  have xe : Even X := ⟨(z:ℤ)*(A^2+9*r^2),by dsimp [X,A]; ring⟩
  have ce : Even C := ⟨w,by dsimp [C]; ring⟩
  have xp : 0<X := by dsimp [X,A,r]; positivity
  have cp : 0<C := by dsimp [C]; omega
  have sp : 0<s := by dsimp [s]; positivity
  have form : s=18*(u:ℤ)^3+18*u^2+6*u+1 := by dsimp [s]; linarith [row]
  have lt : s<D := by rw [form]; dsimp [D,r]; rw [hn]; apply sub_pos.mp; ring_nf; positivity
  have close : D<11*s := by rw [form]; dsimp [D,r]; rw [hn]; apply sub_pos.mp; ring_nf; positivity
  exact (not_le_of_gt close) (separated xp cp sp lt px pc xe ce)

end A208242.SquarePellGap

namespace A208242.TripleSquare

open OMA.S_oeis_a208242

private theorem square_factor {t F y : ℕ} (pos : 0<t) (iso : OnlyThree (phi t) F)
    (eq : phi t*F=y^2) : 3∣F ∧ ∃ u z : ℕ, t=3*u+1 ∧ gap u=z^2 := by
  have neither : ¬(phi t).Coprime F := by
    intro cop
    have unit : IsUnit (Nat.gcd (phi t) F) := by rw [show (phi t).gcd F=1 from cop]; exact isUnit_one
    obtain ⟨z,h⟩:=exists_eq_pow_of_mul_eq_pow unit eq
    unfold phi at h
    rcases le_or_gt z t with lo|hi
    · have bound:=Nat.pow_le_pow_left lo 2; omega
    · have bound:=Nat.pow_le_pow_left (show t+1≤z by omega) 2; nlinarith
  obtain ⟨q,prime,df,dr⟩:=Nat.Prime.not_coprime_iff_dvd.mp neither
  obtain rfl:=iso q prime df dr
  exact ⟨dr,scaled iso df eq⟩

private theorem common {t q : ℕ} (prime : q.Prime) (one : q∣phi t) (two : q∣phi (t^3)) :
    q=3 := by
  have a:=(ZMod.natCast_eq_zero_iff _ q).mpr one
  have b:=(ZMod.natCast_eq_zero_iff _ q).mpr two
  simp only [phi,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at a b
  have cub : (t:ZMod q)^3=1 := by linear_combination ((t:ZMod q)-1)*a
  rw [cub] at b
  have d : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by norm_num at b ⊢; exact b)
  exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp d

theorem no_square {b m y : ℕ} (base : 1<b) (odd : Odd m) : repunit b (3*m)≠y^2 := by
  intro square
  rw [triple] at square
  obtain ⟨three,u,z,form,high⟩:=square_factor (pow_pos (by omega) _) (isolate base m) square
  have b1 : (b:ZMod 3)=1 := by
    have one:=congrArg (fun n : ℕ => (n:ZMod 3)) form
    have eq : (b:ZMod 3)^m=1 := by simpa [show (3:ZMod 3)=0 by decide] using one
    rcases (by decide : ∀ a : ZMod 3, a=0 ∨ a=1 ∨ a= -1) b with h|h|h
    · simp [h,zero_pow odd.pos.ne'] at eq
    · exact h
    · rw [h,odd.neg_one_pow] at eq
      exact ((by decide : (-1:ZMod 3)≠1) eq).elim
  have zero:=(ZMod.natCast_eq_zero_iff _ 3).mpr three
  have div : 3∣m := (ZMod.natCast_eq_zero_iff m 3).mp (by simpa [repunit,b1] using zero)
  obtain ⟨d,hd⟩:=div
  let t:=b^d
  have tp : 1<t := Nat.one_lt_pow (by have := odd.pos; omega) base
  have cub : b^m=t^3 := by rw [hd,mul_comm 3 d,pow_mul]
  have prod : phi t*(phi (t^3)*repunit b d)=y^2 := by
    rw [cub,hd,triple] at square
    simpa only [t,mul_left_comm] using square
  have iso : OnlyThree (phi t) (phi (t^3)*repunit b d) := by
    intro q pr df dr
    rcases pr.dvd_mul.mp dr with h|h
    · exact common pr df h
    · exact isolate base d q pr df h
  obtain ⟨_,v,w,lowForm,low⟩:=square_factor (by omega : 0<t) iso prod
  have row : (3*v+1)^3=3*u+1 := by rw [←lowForm,←cub,form]
  exact SquarePellGap.no_pair (by omega) row low high

end A208242.TripleSquare

theorem OMA.solution : OMA.R_oeis_a208242_R1.H2 := by
  intro b m y base odd _ square
  exact (A208242.TripleSquare.no_square base odd square).elim
