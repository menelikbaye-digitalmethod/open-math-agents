import OMAStatements.S_oeis_a350755

/-!
# Gupta's Kaprekar prime conjecture

The prime cofactor criterion and the repunit converse are due to van Delden
and Vantieghem in Rivera's puzzle 837. The even-width exclusion also appears
in basvandorst/praime, writeup 838. The cubic obstruction below rules out all
decimal split widths divisible by three. Only proper cofactors at prime and
composite split widths coprime to six remain.

https://oeis.org/A350755
https://www.primepuzzles.net/puzzles/puzz_837.htm
https://github.com/basvandorst/praime/blob/main/writeup/838.md
-/

namespace Kaprekar
open OMA.S_oeis_a350755

/-- For a cube base (y+1)^3 at a Kaprekar split, the possible prime and the
base are determined up to the arithmetic conditions below. -/
theorem cube_obstruction {y p s k : ℕ} (hy : 4 ≤ y) (hp : p.Prime)
    (hk : 0 < k) (hprod : y*(y^2+3*y+3)=p*s)
    (hcong : p = 1+s*k) : 3*p=y^2+3*y+3 ∧ y+3=9*k := by
  have hsp : s < p := by nlinarith [Nat.le_mul_of_pos_right s hk]
  have hylt : y < p := by
    by_contra! hn
    have hsle : s ≤ y := by omega
    nlinarith [Nat.mul_le_mul hn hsle, Nat.zero_le (y^3)]
  have hd : p ∣ y*(y^2+3*y+3) := ⟨s,hprod⟩
  obtain h | hf := hp.dvd_mul.mp hd
  · exact False.elim (by have := Nat.le_of_dvd (by omega : 0<y) h; omega)
  obtain ⟨h,he⟩ := hf
  have hs' : s=y*h := by
    have eq : p*s=p*(y*h) := by rw [← hprod,he]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos eq
  have hh : h<y := by
    by_contra! hge
    have hp' : y^2 < p := by nlinarith [Nat.mul_le_mul_left y hge]
    have lower := Nat.mul_le_mul hp'.le hge
    nlinarith [Nat.mul_le_mul_left (y*y) hy, Nat.mul_le_mul_left y hy]
  have rem1 : (y^2+3*y+3)%y=3 := by
    rw [show y^2+3*y+3=3+(y+3)*y by ring]
    simp [Nat.mod_eq_of_lt (by omega : 3<y)]
  have rem2 : (p*h)%y=h := by
    rw [hcong,hs',show (1+y*h*k)*h=h+(h*k*h)*y by ring]
    simp [Nat.mod_eq_of_lt hh]
  have hh3 : h=3 := by rw [←rem2,←he,rem1]
  subst h
  constructor
  · omega
  · have eq : y*(y+3) = y*(9*k) := by nlinarith [he,hcong,hs']
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<y) eq

end Kaprekar

namespace Kaprekar
open OMA.S_oeis_a350755

private def Split (p m : ℕ) : Prop := ∃ q r : ℕ, r < 10^m ∧ p=q+r ∧ p^2=q*10^m+r

theorem parameters {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (h : Split p m) :
    ∃ s k : ℕ, 0<s ∧ 0<k ∧ 10^m=1+p*s ∧ p=1+s*k := by
  obtain ⟨q,r,hr,hpqr,hs⟩ := h
  have B : 9 ≤ 10^m-1 := by
    have := Nat.pow_le_pow_right (by decide : 0<10) hm
    omega
  have pp := hp.two_le
  have key : p*(p-1)=q*(10^m-1) := by
    have h1 := Nat.sub_add_cancel (show 1≤p by omega)
    have h2 := Nat.sub_add_cancel (show 1≤10^m by omega)
    nlinarith only [hs,hpqr,congrArg (p*·) h1,congrArg (q*·) h2]
  have hq : 0 < q := by
    by_contra! he
    have hz : q=0 := by omega
    rw [hz,zero_mul] at key
    have := Nat.mul_pos hp.pos (show 0<p-1 by omega)
    omega
  have hqp : q<p := by
    by_contra! ge
    have eq : q=p := by omega
    subst q
    have : p=10^m := by
      have : p*p = p*10^m := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have dv : 10 ∣ p := by rw [this]; exact dvd_pow_self _ (by omega)
    rcases (Nat.dvd_prime hp).mp dv with hb|hb
    · omega
    · rw [←hb] at hp; norm_num at hp
  have hdiv : p ∣ q*(10^m-1) := ⟨p-1,key.symm⟩
  obtain divq|divd := hp.dvd_mul.mp hdiv
  · have := Nat.le_of_dvd hq divq; omega
  obtain ⟨s,hs⟩ := divd
  have hsk : p-1=s*q := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [key,hs]; ring
  have spos : 0<s := by
    by_contra! hn
    have hz : s=0 := by omega
    rw [hz,mul_zero] at hs
    omega
  exact ⟨s,q,spos,hq,by omega,by omega⟩

theorem no_three {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (h : Split p m) : ¬ 3 ∣ m := by
  rintro ⟨d,rfl⟩
  obtain ⟨s,k,hs,hk,he,he2⟩ := parameters hp hm h
  let x := 10^d
  let y := x-1
  have xbig : 10≤x := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 1≤d)
  have xy : x=y+1 := by dsimp [y]; omega
  have eq : x^3=1+p*s := by simpa [x,Nat.mul_comm 3 d,pow_mul] using he
  have prod : y*(y^2+3*y+3)=p*s := by rw [xy] at eq; nlinarith
  obtain ⟨_,hh⟩ := cube_obstruction (by omega : 4≤y) hp hk prod he2
  have modx : x%9=1 := by simp [x,Nat.pow_mod _ _ 9]
  omega

end Kaprekar

namespace Kaprekar
open OMA.S_oeis_a350755

theorem no_two {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (h : Split p m) : ¬ 2 ∣ m := by
  rintro ⟨d,rfl⟩
  obtain ⟨s,k,hs,hk,he,he2⟩ := parameters hp hm h
  let x := 10^d
  let y := x-1
  have xb : 10≤x := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 1≤d)
  have xy : x=y+1 := by dsimp [y]; omega
  have eq : x^2=1+p*s := by simpa [x,Nat.mul_comm 2 d,pow_mul] using he
  have prod : y*(y+2)=p*s := by rw [xy] at eq; nlinarith
  have hsp : s < p := by nlinarith [Nat.le_mul_of_pos_right s hk]
  have yl : y < p := by
    by_contra! hn
    have sl : s ≤ y := by omega
    nlinarith [Nat.mul_le_mul hn sl]
  have hd : p ∣ y*(y+2) := ⟨s,prod⟩
  obtain h | h := hp.dvd_mul.mp hd
  · have := Nat.le_of_dvd (by omega : 0<y) h; omega
  obtain ⟨a,ha⟩ := h
  have ao : a=1 := by
    by_contra! ne
    have ha0 : a≠0 := by rintro rfl; simp at ha
    have : 2≤a := by omega
    nlinarith [Nat.mul_le_mul_left p this]
  subst a
  simp at ha
  have sy : s=y := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [←prod,ha]; ring
  rcases (show k=1 ∨ 2≤k by omega) with k1|k2
  · rw [k1,sy] at he2; omega
  · rw [sy] at he2
    nlinarith [Nat.mul_le_mul_left y k2]

theorem nine_dvd (k : ℕ) : 9 ∣ 10^k-1 := by
  have hm : 10^k%9=1 := by simp [Nat.pow_mod _ _ 9]
  omega

theorem repunit_id (k : ℕ) : 10^k=1+9*repunit k := by
  have h := Nat.div_mul_cancel (nine_dvd k)
  have pos : 0<10^k := by positivity
  unfold repunit
  omega

theorem repunit_case {k : ℕ} (prime : (repunit k).Prime) (mod9 : repunit k%9=1) :
    IsKaprekar (repunit k) := by
  let p := repunit k
  have pp : 2≤p := prime.two_le
  have id : 10^k=1+9*p := repunit_id k
  have km : 1≤k := by
    by_contra! hk
    have hzero : k=0 := by omega
    rw [hzero] at prime
    norm_num [repunit] at prime
  -- The Kaprekar left part is (p-1)/9 since 10^k-1 = 9p.
  let a := (p-1)/9
  have aa : p=1+9*a := by dsimp [a,p] at *; omega
  refine ⟨prime.pos, ⟨k,a,p-a,km,by omega,by omega,?_⟩,?_⟩
  · have sub := Nat.sub_add_cancel (show a≤p by omega)
    nlinarith
  · intro d hd eq
    have dv : 10 ∣ p := by change 10 ∣ repunit k; rw [eq]; exact dvd_pow_self _ (by omega)
    rcases (Nat.dvd_prime prime).mp dv with bad|bad
    · omega
    · rw [←bad] at prime; norm_num at prime

end Kaprekar

namespace Kaprekar
open OMA.S_oeis_a350755

theorem nine_cofactor {p s k m : ℕ} (hp : p.Prime) (e : 10^m=1+p*s)
    (h : p=1+s*k) : 9 ∣ s := by
  have dv : 9 ∣ p*s := by have := nine_dvd m; omega
  have ne : p≠3 := by
    rintro rfl
    have sd : 3 ∣ s := by omega
    obtain ⟨j,rfl⟩ := sd
    have : 3=1+3*(j*k) := by nlinarith
    omega
  have cop : Nat.Coprime 3 p := (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr ne.symm
  exact (show Nat.Coprime 9 p from cop.pow_left 2).dvd_of_dvd_mul_left dv

private theorem one_width {p s : ℕ} (hs : 9<s) (id : 10^1=1+p*s) (hp : p.Prime) : False := by
  have := hp.two_le
  norm_num at id
  nlinarith [Nat.mul_le_mul_left s (show 1≤p by omega)]

end Kaprekar

namespace OMA.R_oeis_a350755_R1
open OMA.S_oeis_a350755

/-- For prime split lengths coprime to six, exclude a proper cofactor of the repunit. -/
def H1 : Prop := ∀ m p s k : ℕ, m.Prime → ¬2∣m → ¬3∣m → p.Prime → 9∣s → 9<s →
    0<k → 10^m=1+p*s → p=1+s*k → False

/-- For composite split lengths coprime to six, exclude the same prime-divisor obstruction. -/
def H2 : Prop := ∀ m p s k : ℕ, 1 < m → ¬m.Prime → ¬2∣m → ¬3∣m → p.Prime → 9∣s →
    9<s → 0<k → 10^m=1+p*s → p=1+s*k → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350755.main := by
  intro first second
  refine ⟨?_,fun _ => Kaprekar.repunit_case⟩
  intro p hp ⟨_,⟨m,q,r,hm,hr,hpqr,hpow⟩,_⟩
  have sp : Kaprekar.Split p m := ⟨q,r,hr,hpqr,hpow⟩
  have no2 := Kaprekar.no_two hp hm sp
  have no3 := Kaprekar.no_three hp hm sp
  obtain ⟨s,k,hs,hk,id,idp⟩ := Kaprekar.parameters hp hm sp
  have dn := Kaprekar.nine_cofactor hp id idp
  by_cases large : 9<s
  · have mw : 1 < m := by
      by_contra! le
      have mo : m=1 := by omega
      exact Kaprekar.one_width large (mo ▸ id) hp
    by_cases prime : m.Prime
    · exact False.elim (first m p s k prime no2 no3 hp dn large hk id idp)
    · exact False.elim (second m p s k mw prime no2 no3 hp dn large hk id idp)
  · have se : s=9 := by omega
    rw [se,mul_comm] at id
    rw [se] at idp
    have hrp := Kaprekar.repunit_id m
    exact ⟨m,by omega,by omega⟩
end OMA.R_oeis_a350755_R1
