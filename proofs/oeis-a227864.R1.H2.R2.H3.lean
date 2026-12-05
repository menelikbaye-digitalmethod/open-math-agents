import OMAReductions.R_oeis_a227864_R1_H2_R2
import Mathlib

namespace A227864

open OMA.S_oeis_a227864

theorem reverse_two_digits {b a d : ℕ} (hb : 1 < b) (ha : 0 < a)
    (hab : a < b) (hd : d < b) :
    reversal b (d + b * a) = a + b * d := by
  rw [reversal, Nat.digits_add b hb d a hd (Or.inr ha.ne'),
    Nat.digits_of_lt b a ha.ne' hab]
  simp [Nat.ofDigits_cons]

theorem reverse_partition {x y : ℕ} (hx : 1 < x) (hy : y < x) :
    reversal x (x + y) = x * y + 1 := by
  simpa [Nat.add_comm] using reverse_two_digits (a := 1) hx (by decide) hx hy

end A227864

namespace A227864

open OMA.S_oeis_a227864

/-- A factorization of the square minus its desired units digit supplies a base. -/
theorem divisor_base {p b a d : ℕ} (hb : p < b) (ha : 0 < a) (hp : 1 ≤ p)
    (hd : d < b) (eq : p^2 = d + b*a) : reversal b (p^2) = a + b*d := by
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    nlinarith [Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)]
  rw [eq, reverse_two_digits (by omega) ha hab hd]

theorem two_digit_value {p b : ℕ} (hp : 1 ≤ p) (hb : p < b) (hi : b ≤ p^2) :
    reversal b (p^2) = p^2/b + b * (p^2%b) :=
  divisor_base hb (Nat.div_pos hi (by omega)) hp (Nat.mod_lt _ (by omega))
    (Nat.mod_add_div _ _).symm

end A227864

namespace A227864.HalfRow

def half (x : ℕ) := 2*x^2+1

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

def intact (p H : ℕ) : Prop := ∀ C:ℕ, p<C → C≤p^2 →
    H.gcd (reversal C (p^2))=1 ∨ H∣reversal C (p^2)

end A227864.HalfRow

namespace A227864.UpperSimpleGcd

open OMA.S_oeis_a227864

theorem base_in_row {p a W C : ℕ} (ap : 0 < a) (pa : a < p) (room : W*a*(a+1)≤p^2)
    (lc : p^2/(a+1) < C) (uc : C≤p^2/(a+1)+W) : p < C ∧ C≤p^2 ∧ p^2/C=a := by
  let v := p^2/(a+1)
  change v < C at lc
  change C≤v+W at uc
  have pv : p≤v := (Nat.le_div_iff_mul_le (by omega : 0 < a+1)).mpr
    (by nlinarith only [Nat.mul_le_mul_left p (show a+1≤p by omega)])
  have vr : W*a≤v := (Nat.le_div_iff_mul_le (by omega : 0 < a+1)).mpr room
  have trunc := Nat.mul_div_le (p^2) (a+1)
  change (a+1)*v≤p^2 at trunc
  have bottom : C*a≤p^2 := by nlinarith only [Nat.mul_le_mul_right a uc,trunc,vr]
  have rem := Nat.mod_add_div (p^2) (a+1)
  have cap := Nat.mod_lt (p^2) (show 0 < a+1 by omega)
  change p^2%(a+1)+(a+1)*v=p^2 at rem
  have top : p^2 < (a+1)*C := by
    nlinarith only [rem,cap,Nat.mul_le_mul_left (a+1) (show v+1≤C by omega)]
  refine ⟨by omega,(Nat.le_mul_of_pos_right C ap).trans bottom,le_antisymm ?_ ?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < C)).mpr top)
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < C)).mpr (by simpa [Nat.mul_comm] using bottom)

theorem lift_base {q : ℕ} (pq : q.Prime) (v : ℕ) (x : ZMod q) :
    ∃ B : ℕ, v < B ∧ B≤v+q ∧ (B:ZMod q)=x := by
  let _ : Fact q.Prime := ⟨pq⟩
  let i := (x-(v+1:ℕ)).val
  have il : i < q := ZMod.val_lt _
  refine ⟨v+1+i,by omega,by omega,?_⟩
  dsimp [i];push_cast;simp

theorem three_bases {p a q : ℕ} (pq : q.Prime) (ap : 0 < a) (pa : a < p)
    (room : 3*q*a*(a+1)≤p^2) (x : ZMod q) :
    ∃ B : ℕ, p < B ∧ B+2*q≤p^2 ∧ p^2/B=a ∧ p^2/(B+q)=a ∧ p^2/(B+2*q)=a ∧ (B:ZMod q)=x := by
  obtain ⟨B,lo,hi,bx⟩ := lift_base pq (p^2/(a+1)) x
  obtain ⟨pb,_,l0⟩ := base_in_row ap pa room lo (by omega)
  obtain ⟨_,_,l1⟩ := base_in_row (C:=B+q) ap pa room (by omega) (by omega)
  obtain ⟨_,cap,l2⟩ := base_in_row (C:=B+2*q) ap pa room (by omega) (by omega)
  exact ⟨B,pb,cap,l0,l1,l2,bx⟩

end A227864.UpperSimpleGcd

namespace A227864.HalfRow

open OMA.S_oeis_a227864

theorem row_mod {p B a q : ℕ} (pp : p.Prime) (lo : p < B) (hi : B≤p^2)
    (lead : p^2/B=a) :
    (reversal B (p^2):ZMod q)=a+(p:ZMod q)^2*B-a*B^2 := by
  rw [two_digit_value pp.one_le lo hi,lead]
  have z := congrArg (fun n:ℕ => (n:ZMod q)) (Nat.div_add_mod' (p^2) B)
  rw [lead] at z
  push_cast at z ⊢
  linear_combination (B:ZMod q)*z

theorem inert_row {p x r s a : ℕ} (pp : p.Prime) (pr : r.Prime) (ps : s.Prime)
    (ne : r≠s) (prod : half x=r*s) (ap : 0 < a) (pa : a < p) (ar : a < r) (as' : a < s)
    (room : 3*r*a*(a+1)≤p^2) (all : intact p (half x)) :
    ¬IsSquare ((p:ZMod r)^4+4*(a:ZMod r)^2) := by
  let _ : Fact r.Prime := ⟨pr⟩
  let _ : Fact s.Prime := ⟨ps⟩
  have rd : r∣half x := prod ▸ dvd_mul_right r s
  have sd : s∣half x := prod ▸ dvd_mul_left s r
  have nz {q n : ℕ} (lo : 0 < n) (lt : n < q) : (n:ZMod q)≠0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (Nat.not_dvd_of_pos_of_lt lo lt)
  have odd {q : ℕ} (qp : q.Prime) (qd : q∣half x) : 2 < q := by
    by_contra! h
    obtain rfl : q=2 := by have := qp.two_le; omega
    unfold half at qd; omega
  have tr : (2:ZMod r)≠0 := by exact_mod_cast nz (by decide : 0 < 2) (odd pr rd)
  have ts : (2:ZMod s)≠0 := by exact_mod_cast nz (by decide : 0 < 2) (odd ps sd)
  have sr : (r:ZMod s)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr
    (fun h => ne ((Nat.prime_dvd_prime_iff_eq ps pr).mp h).symm)
  rintro ⟨z,hz⟩
  let v := ((p:ZMod r)^2+z)/(2*a)
  have van : (a:ZMod r)+p^2*v-a*v^2=0 := by
    dsimp [v]
    field_simp [tr,nz ap ar]
    linear_combination hz
  obtain ⟨B,lo,hi,l0,l1,l2,bx⟩ := UpperSimpleGcd.three_bases pr ap pa room v
  have transfer {C : ℕ} (cl : p < C) (ch : C≤p^2) (lc : p^2/C=a) (cx : (C:ZMod r)=v) :
      (a:ZMod s)+p^2*C-a*C^2=0 := by
    have hit := (ZMod.natCast_eq_zero_iff (reversal C (p^2)) r).mp
      ((row_mod (q:=r) pp cl ch lc).trans (cx ▸ van))
    have div : s∣reversal C (p^2) := by
      rcases all C cl ch with unit|full
      · have d := Nat.dvd_gcd rd hit
        rw [unit] at d
        exact (pr.ne_one (Nat.dvd_one.mp d)).elim
      · exact sd.trans full
    exact (row_mod (q:=s) pp cl ch lc).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr div)
  have f0 := transfer lo (by omega) l0 bx
  have f1 := transfer (by omega) (by omega) l1 (by push_cast; simp [bx])
  have f2 := transfer (by omega) hi l2 (by push_cast; simp [bx])
  push_cast at f1 f2
  have zero : (2:ZMod s)*a*r^2=0 := by linear_combination -f2+2*f1-f0
  exact (mul_ne_zero (mul_ne_zero ts (nz ap as')) (pow_ne_zero 2 sr)) zero

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

private theorem sum_class {p B C a q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (bl : p < B) (bh : B≤p^2) (cl : p < C) (ch : C≤p^2) (bc : (B:ZMod q)≠C)
    (br : p^2/B=a) (cr : p^2/C=a) (hitB : q∣reversal B (p^2)) (hitC : q∣reversal C (p^2)) :
    a*(B+C)≡p^2 [MOD q] := by
  let _ : Fact q.Prime := ⟨qp⟩
  have fB := (row_mod (q:=q) pp bl bh br).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr hitB)
  have fC := (row_mod (q:=q) pp cl ch cr).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr hitC)
  have zero : ((B:ZMod q)-C)*((a:ZMod q)*(B+C)-p^2)=0 := by linear_combination fC-fB
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr bc))

theorem forced_divisor {p x r s a B C : ℕ} (big : 2000 < p) (pp : p.Prime) (form : p=2*x+1)
    (pr : r.Prime) (ps : s.Prime) (ne : r≠s) (prod : half x=r*s) (large : 3≤a)
    (bl : p < B) (bh : B≤p^2) (cl : p < C) (ch : C≤p^2) (br : p^2/B=a) (cr : p^2/C=a)
    (dr : (B:ZMod r)≠C) (ds : (B:ZMod s)≠C)
    (hitB : half x∣reversal B (p^2)) (hitC : half x∣reversal C (p^2)) :
    a*(B+C)=p^2+2*half x := by
  have rd : r∣half x := prod ▸ dvd_mul_right r s
  have sd : s∣half x := prod ▸ dvd_mul_left s r
  have rel := (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes pr ps).mpr ne)).mp
    ⟨sum_class pp pr bl bh cl ch dr br cr (rd.trans hitB) (rd.trans hitC),
     sum_class pp ps bl bh cl ch ds br cr (sd.trans hitB) (sd.trans hitC)⟩
  rw [←prod] at rel
  have limits : 2*half x≤p^2 ∧ p^2 < 3*half x := by
    rw [form];unfold half
    have sq := Nat.mul_le_mul_left x (show 1000≤x by omega)
    constructor <;> nlinarith only [sq,big,form]
  have digit {T : ℕ} (tl : p < T) (row : p^2/T=a) : T*a≤p^2 ∧ p^2 < T*(a+1) := by
    have lower := Nat.mul_div_le (p^2) T
    rw [row] at lower
    have upper := (Nat.div_lt_iff_lt_mul (by omega : 0 < T)).mp (show p^2/T < a+1 by omega)
    exact ⟨lower,by simpa only [Nat.mul_comm] using upper⟩
  obtain ⟨b0,b1⟩ := digit bl br
  obtain ⟨c0,c1⟩ := digit cl cr
  have mul := Nat.mul_le_mul_right (B+C) (show 3*(a+1)≤4*a by omega)
  have low : p^2+half x < a*(B+C) := by nlinarith only [b1,c1,limits.1,mul]
  have high : a*(B+C) < p^2+3*half x := by nlinarith only [b0,c0,limits.2]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show p^2≤a*(B+C) by omega)).mp rel.symm
  have eq : j=2 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with l|g
    · have sm := Nat.mul_le_mul_left (half x) (show j≤1 by omega)
      omega
    · have lg := Nat.mul_le_mul_left (half x) (show 3≤j by omega)
      omega
  rw [eq,show half x*2=2*half x from Nat.mul_comm ..] at hj
  omega

theorem one_period {p x r s a : ℕ} (big : 2000 < p) (pp : p.Prime) (form : p=2*x+1)
    (pr : r.Prime) (ps : s.Prime) (lt : r < s) (prod : half x=r*s)
    (large : 3≤a) (pa : a < p) (ar : a < r) (room : r*a*(a+1)≤p^2)
    (free : ¬a∣p^2+2*half x ∨ 2*a*(p^2/(a+1)+r) < p^2+2*half x) (all : intact p (half x)) :
    ¬∃ z:ZMod r, z≠0 ∧ (p:ZMod r)^4+4*a^2=z*z := by
  let _ : Fact r.Prime := ⟨pr⟩
  let rd : r∣half x := prod ▸ dvd_mul_right r s
  have tr : (2:ZMod r)≠0 := by
    have gt : 2 < r := by
      by_contra! h
      obtain rfl : r=2 := by have :=pr.two_le;omega
      unfold half at rd;omega
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) gt)
  have az : (a:ZMod r)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) ar)
  let v := p^2/(a+1)
  let root (z:ZMod r) := ((p:ZMod r)^2+z)/(2*a)
  have lift (z:ZMod r) (square : (p:ZMod r)^4+4*a^2=z*z) :
      ∃ B : ℕ, v < B ∧ B≤v+r ∧ (B:ZMod r)=root z ∧ p < B ∧ B≤p^2 ∧
        p^2/B=a ∧ half x∣reversal B (p^2) := by
    obtain ⟨B,lo,hi,bx⟩ := UpperSimpleGcd.lift_base pr v (root z)
    obtain ⟨pb,cap,row⟩ := UpperSimpleGcd.base_in_row (by omega) pa room lo hi
    have hit : r∣reversal B (p^2) := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [row_mod pp pb cap row,bx]
      dsimp [root];field_simp [tr,az];linear_combination square
    refine ⟨B,lo,hi,bx,pb,cap,row,?_⟩
    rcases all B pb cap with unit|full
    · have d := Nat.dvd_gcd rd hit
      rw [unit] at d; exact (pr.ne_one (Nat.dvd_one.mp d)).elim
    · exact full
  rintro ⟨z,zn,square⟩
  obtain ⟨B,lb,ub,bx,bl,bh,br,hB⟩ := lift z square
  obtain ⟨C,lc,uc,cx,cl,ch,cr,hC⟩ := lift (-z) (by simpa using square)
  have dr : (B:ZMod r)≠C := by
    rw [bx,cx]
    intro same
    have eq := (div_left_inj' (mul_ne_zero tr az)).mp same
    apply zn
    apply mul_left_cancel₀ tr
    linear_combination eq
  obtain ⟨i,bi⟩ := Nat.exists_eq_add_of_le (show v+1≤B by omega)
  obtain ⟨j,cj⟩ := Nat.exists_eq_add_of_le (show v+1≤C by omega)
  have ds : (B:ZMod s)≠C := by
    intro same
    rw [bi,cj] at same
    push_cast at same
    have diff := (ZMod.natCast_eq_natCast_iff i j s).mp (add_left_cancel same)
    have eq := diff.eq_of_lt_of_lt (by omega) (by omega)
    exact dr (by rw [bi,cj,eq])
  have val := forced_divisor big pp form pr ps lt.ne prod large bl bh cl ch br cr dr ds hB hC
  rcases free with miss|width
  · exact miss (val ▸ dvd_mul_right a (B+C))
  · change 2*a*(v+r) < p^2+2*half x at width
    nlinarith only [val,width,Nat.mul_le_mul_left a (show B+C≤2*(v+r) by omega)]

theorem interior_period {p x r s a : ℕ} (big : 2000 < p) (pp : p.Prime) (form : p=2*x+1)
    (pr : r.Prime) (ps : s.Prime) (lt : r < s) (prod : half x=r*s)
    (large : 3≤a) (pa : a < p) (ar : a < r) (width : (r*a+p)*(a+1)≤p^2)
    (all : intact p (half x)) : ¬∃ z:ZMod r, z≠0 ∧ (p:ZMod r)^4+4*a^2=z*z := by
  apply one_period big pp form pr ps lt prod large pa ar
    (by nlinarith only [width,Nat.zero_le (p*(a+1))]) (Or.inr ?_) all
  let v := p^2/(a+1)
  have bot : (a+1)*v≤p^2 := Nat.mul_div_le _ _
  have J : p^2+2*half x+2*p=2*p^2+3 := by rw [form];unfold half;ring
  change 2*a*(v+r) < p^2+2*half x
  by_contra! no
  have high := Nat.mul_le_mul_right (a+1) no
  have low := Nat.mul_le_mul_left (2*a) bot
  nlinarith only [high,low,Nat.mul_le_mul_left 2 width,congrArg (fun t:ℕ => t*(a+1)) J,
    Nat.zero_le a]

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

theorem triangle_square {q : ℕ} (qp : q.Prime) {D a b c : ZMod q}
    (rel : D=4*(a*b+a*c+b*c)) :
    IsSquare (D+4*a^2) ∨ IsSquare (D+4*b^2) ∨ IsSquare (D+4*c^2) := by
  let _ : Fact q.Prime := ⟨qp⟩
  by_contra! no
  obtain ⟨na,nb,nc⟩ := no
  have eq : (D+4*a^2)*(D+4*b^2)*(D+4*c^2)=(8*(a+b)*(a+c)*(b+c))^2 := by rw [rel];ring
  have sign := congrArg (quadraticChar (ZMod q)) eq
  rw [map_mul,map_mul,map_pow,quadraticChar_neg_one_iff_not_isSquare.mpr na,
    quadraticChar_neg_one_iff_not_isSquare.mpr nb,quadraticChar_neg_one_iff_not_isSquare.mpr nc] at sign
  nlinarith only [sign,sq_nonneg (quadraticChar (ZMod q) (8*(a+b)*(a+c)*(b+c)))]

end A227864.HalfRow

namespace A227864.TriangleDigits

private theorem lift_power (t : ℤ) (one : (t:ZMod 3)=1) (m : ℕ) :
    (2*3^m:ℤ) ∣ t*(t^(3^m)-1) := by
  induction m with
  | zero =>
    simp only [pow_zero,pow_one,mul_one]
    exact (Int.dvd_iff_emod_eq_zero).mpr (by
      rw [Int.mul_emod,Int.sub_emod]
      have b := Int.emod_nonneg t (by decide : (2:ℤ)≠0)
      have c := Int.emod_lt_of_pos t (by decide : (0:ℤ)<2)
      rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;> simp [h])
  | succ m ih =>
    let z := t^(3^m)
    have z1 : (z:ZMod 3)=1 := by dsimp [z];push_cast;rw [one,one_pow]
    have div : (3:ℤ)∣z^2+z+1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast;rw [z1];decide
    have h := Int.mul_dvd_mul ih div
    convert h using 1
    · ring
    · rw [pow_succ (3:ℕ) m,pow_mul];dsimp [z];ring

private theorem lift_root {t : ℤ} (one : (t:ZMod 3)=1) {d m : ℕ}
    (pos : 0<d) (three : 3∣d) (fit : d∣2*3^m) :
    ∃ a:ℤ, 0<a ∧ a<d ∧ (d:ℤ)∣t-a^2 := by
  obtain ⟨k,hk⟩ := (show Odd (3^m) from (by decide : Odd (3:ℕ)).pow)
  let y := t^(k+1)
  have eq : y^2-t=t*(t^(3^m)-1) := by
    change (t^(k+1))^2-t=_
    rw [←pow_mul,show (k+1)*2=3^m+1 by omega,pow_succ];ring
  have hit : (d:ℤ)∣y^2-t := by
    rw [eq]
    apply dvd_trans _ (lift_power t one m)
    exact_mod_cast fit
  let a := y%(d:ℤ)
  have lo : 0≤a := Int.emod_nonneg _ (by exact_mod_cast pos.ne')
  have hi : a<d := Int.emod_lt_of_pos _ (by exact_mod_cast pos)
  have relation : (d:ℤ)∣t-a^2 := by
    have v : y ≡ a [ZMOD (d:ℤ)] := (Int.mod_modEq ..).symm
    exact Int.modEq_iff_dvd.mp ((v.pow 2).symm.trans (Int.modEq_iff_dvd.mpr hit).symm)
  have nz : a≠0 := by
    rintro z
    rw [z,zero_pow (by decide : 2≠0),sub_zero] at relation
    have dz : (3:ℤ)∣t := (by exact_mod_cast three : (3:ℤ)∣(d:ℤ)).trans relation
    have bad := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dz
    rw [one] at bad;exact one_ne_zero bad
  exact ⟨a,by omega,hi,relation⟩

theorem denominator {K : ℕ} (large : 17≤K) {t : ℤ} (one : (t:ZMod 3)=1) :
    ∃ d:ℕ, K≤2*d^2 ∧ d^2≤2*K ∧ ∃ a:ℤ, 0<a ∧ a<d ∧ (d:ℤ)∣t-a^2 := by
  let m := Nat.log 9 (2*K)
  let D := 3^m
  have ds : D^2=9^m := by dsimp [D];rw [←pow_mul,Nat.mul_comm,pow_mul];rfl
  have lo : D^2≤2*K := ds ▸ Nat.pow_log_le_self 9 (by omega)
  have hi : 2*K < 9*D^2 := by rw [ds,←pow_succ'];exact Nat.lt_pow_succ_log_self (by decide) _
  have mp : 0 < m := by
    by_contra! no
    obtain mz : m=0 := by omega
    simp [D,mz] at hi
    omega
  have th : 3∣D := dvd_pow_self _ mp.ne'
  have dp : 0<D := pow_pos (by decide) _
  by_cases small : K≤2*D^2
  · exact ⟨D,small,lo,lift_root one dp th (dvd_mul_left D 2)⟩
  · exact ⟨2*D,by nlinarith only [hi],by nlinarith only [small],
      lift_root one (by omega) (th.trans (dvd_mul_left D 2)) (dvd_refl _)⟩

end A227864.TriangleDigits

namespace A227864.TriangleDigits

structure Triple (N : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  value : N=a*b+a*c+b*c
  nonzero : a≠0 ∧ b≠0 ∧ c≠0
  sums : a+b≠0 ∧ a+c≠0 ∧ b+c≠0

def Triple.height {N : ℤ} (T : Triple N) := max |T.a| (max |T.b| |T.c|)

theorem Triple.bounds {N : ℤ} (T : Triple N) :
    |T.a|≤T.height ∧ |T.b|≤T.height ∧ |T.c|≤T.height := by
  unfold height
  exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..)⟩

theorem Triple.height_source {N : ℤ} (T : Triple N) :
    T.height=|T.a| ∨ T.height=|T.b| ∨ T.height=|T.c| := by
  unfold height
  rcases max_choice |T.a| (max |T.b| |T.c|) with h|h
  · exact Or.inl h
  · exact Or.inr ((max_choice |T.b| |T.c|).imp h.trans h.trans)

theorem digit_bounds {N a b c d : ℤ} (ap : 0<a) (bp : 0<b) (sum : a+b=d)
    (val : N=a*b+a*c+b*c) (lo : |N|≤2*d^2) (hi : d^2≤2*|N|) :
    (0<N → 0<c ∧ a^2≤2*N ∧ b^2≤2*N ∧ c^2≤2*N) ∧
    (N<0 → c<0 ∧ 32*a^2≤81*(-N) ∧ 32*b^2≤81*(-N) ∧ 32*c^2≤81*(-N)) := by
  have dp : 0<d := by omega
  have dd := sq_pos_of_pos dp
  have a2 : a^2≤d^2 := by nlinarith only [sq_le_sq' (by omega : -d≤a) (by omega : a≤d)]
  have b2 : b^2≤d^2 := by nlinarith only [sq_le_sq' (by omega : -d≤b) (by omega : b≤d)]
  have ab : 4*(a*b)≤d^2 := by rw [←sum];nlinarith only [sq_nonneg (a-b)]
  have dc : d*c=N-a*b := by rw [←sum,val];ring
  constructor
  · intro pos
    rw [abs_of_pos pos] at lo hi
    have cpos : 0<c := by
      by_contra! no
      nlinarith only [dc,ab,hi,mul_nonpos_of_nonneg_of_nonpos dp.le no,pos]
    refine ⟨cpos,a2.trans hi,b2.trans hi,?_⟩
    have mag : d*c≤N := by nlinarith only [dc,mul_pos ap bp]
    have sq := mul_self_le_mul_self (mul_pos dp cpos).le mag
    by_contra! no
    nlinarith only [sq,mul_pos (sub_pos.mpr no) dd,mul_le_mul_of_nonneg_left lo pos.le]
  · intro neg
    rw [abs_of_neg neg] at lo hi
    have cn : c<0 := by
      by_contra! non
      nlinarith only [dc,mul_nonneg dp.le non,mul_pos ap bp,neg]
    refine ⟨cn,by omega,by omega,?_⟩
    have bd : 4*d*(-c)≤4*(-N)+d^2 := by nlinarith only [dc,ab]
    have sq := mul_self_le_mul_self (mul_nonneg (by positivity : (0:ℤ)≤4*d) (by omega : 0≤ -c)) bd
    have factors := mul_nonneg (show 0≤2*d^2-(-N) by omega) (show 0≤32*(-N)-d^2 by omega)
    by_contra! no
    nlinarith only [sq,factors,mul_pos (sub_pos.mpr no) dd]

end A227864.TriangleDigits

namespace A227864.TriangleDigits

theorem representation (N : ℤ) (res : ((-N:ℤ):ZMod 3)=1) :
    ∃ T : Triple N, T.height≤46 ∨ (0<N ∧ T.height^2≤2*N) ∨
      (N<0 ∧ 32*T.height^2≤81*(-N)) := by
  by_cases small : |N|≤16
  · have nb := abs_le.mp small
    let T : Triple N := ⟨-5,6,N+30,by ring,by refine ⟨by decide,by decide,?_⟩;omega,
      by refine ⟨by decide,?_,?_⟩ <;> omega⟩
    refine ⟨T,Or.inl ?_⟩
    change max |(-5:ℤ)| (max |(6:ℤ)| |N+30|)≤46
    rw [abs_of_pos (show 0<N+30 by omega)]
    norm_num
    omega
  have large : 17≤N.natAbs := by
    have : (N.natAbs:ℤ)=|N| := Int.natCast_natAbs N
    omega
  by_cases square : ∃ z:ℤ, z^2= -N
  · obtain ⟨z,eq⟩ := square
    let k := |z|
    have sq : k^2= -N := by simpa [k] using eq
    have kp : 5≤k := by
      have kz : 0≤k := abs_nonneg _
      have neg : N≤0 := by nlinarith only [sq,sq_nonneg k]
      rw [abs_of_nonpos neg] at small
      by_contra! no
      nlinarith only [sq,small,sq_le_sq' (by omega : -4≤k) (by omega : k≤4)]
    let T : Triple N := ⟨1,k-2,-(k+2),by nlinarith only [sq],
      by refine ⟨by decide,?_,?_⟩ <;> omega,by refine ⟨?_,?_,?_⟩ <;> omega⟩
    have ht : T.height=k+2 := by
      change max |(1:ℤ)| (max |k-2| |-(k+2)|)=k+2
      rw [abs_neg,abs_of_nonneg (by omega : 0≤k+2),abs_of_nonneg (by omega : 0≤k-2)]
      simp [max_eq_right (by omega : k-2≤k+2),max_eq_right (by omega : 1≤k+2)]
    refine ⟨T,Or.inr (Or.inr ⟨by nlinarith only [sq,sq_pos_of_pos (by omega : 0<k)],?_⟩)⟩
    rw [ht,←sq]
    nlinarith only [sq_le_sq' (by omega : -(3*k)≤2*(k+2)) (by omega : 2*(k+2)≤3*k),sq_nonneg k]
  obtain ⟨d,lo,hi,a,ap,ad,j,hj⟩ := denominator large res
  let b := (d:ℤ)-a
  let c := -j-a
  have bp : 0<b := by dsimp [b];omega
  have sum : a+b=d := by dsimp [b];ring
  have val : N=a*b+a*c+b*c := by dsimp [b,c];nlinarith only [hj]
  have lo' : |N|≤2*(d:ℤ)^2 := by rw [←Int.natCast_natAbs];exact_mod_cast lo
  have hi' : (d:ℤ)^2≤2*|N| := by rw [←Int.natCast_natAbs];exact_mod_cast hi
  obtain ⟨pos,neg⟩ := digit_bounds ap bp sum val lo' hi'
  have nz : N≠0 := by rintro rfl;norm_num at small
  have cn : c≠0 := (lt_or_gt_of_ne nz).elim (fun h => (neg h).1.ne) (fun h => (pos h).1.ne')
  have ac : a+c≠0 := by
    intro eq
    have h : c= -a := by omega
    rw [h] at val
    exact square ⟨a,by nlinarith only [val]⟩
  have bc : b+c≠0 := by
    intro eq
    have h : c= -b := by omega
    rw [h] at val
    exact square ⟨b,by nlinarith only [val]⟩
  let T : Triple N := ⟨a,b,c,val,⟨ap.ne',bp.ne',cn⟩,⟨by omega,ac,bc⟩⟩
  refine ⟨T,Or.inr ?_⟩
  rcases lt_or_gt_of_ne nz with n|p
  · right
    obtain ⟨_,ab,bb,cb⟩ := neg n
    refine ⟨n,?_⟩
    rcases T.height_source with h|h|h <;> rw [h,sq_abs] <;> assumption
  · left
    obtain ⟨_,ab,bb,cb⟩ := pos p
    refine ⟨p,?_⟩
    rcases T.height_source with h|h|h <;> rw [h,sq_abs] <;> assumption

end A227864.TriangleDigits

namespace A227864.HalfRow

theorem triangle_parameter {p x r s : ℕ} (big : 2000 < p) (form : p=2*x+1)
    (pr : r.Prime) (ps : s.Prime) (lt : r < s) (prod : half x=r*s) (cube : half x<r^3) :
    ∃ N:ℤ, ((-N:ℤ):ZMod 3)=1 ∧ (p:ZMod r)^4=4*(N:ZMod r) ∧
    3*(r:ℤ)-4*p-3≤4*N ∧ 4*N≤9*(r:ℤ)-4*p-3 := by
  have rb : 3 < r := by
    by_contra! no
    have sq := Nat.pow_le_pow_left (show 1000≤x by omega) 2
    have cb := Nat.pow_le_pow_left no 3
    unfold half at cube
    omega
  have nz {q : ℕ} (qp : q.Prime) (above : 3 < q) : (q:ZMod 3)≠0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (fun h => (by omega : 3≠q)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h))
  have n : p^2+3=2*r*s+2*p := by rw [form];unfold half at prod;nlinarith only [prod]
  have z := congrArg (fun n:ℕ => (n:ZMod 3)) n
  push_cast at z
  have p1 : (p:ZMod 3)=1 := (by decide +kernel : ∀ p r s:ZMod 3, r≠0 → s≠0 →
    p^2+3=2*r*s+2*p → p=1) p r s (nz pr rb) (nz ps (rb.trans lt)) z
  have red : p^4+4*p+3=(p+1)^2*(2*(r*s)) := by rw [←prod,form];unfold half;ring
  have modr := congrArg (fun n:ℕ => (n:ZMod r)) red
  push_cast at modr
  simp only [ZMod.natCast_self,zero_mul,mul_zero] at modr
  obtain ⟨k,hk⟩ := pr.odd_of_ne_two (by omega)
  let i := r/4
  have cl : r=4*i+1 ∨ r=4*i+3 := by dsimp [i];omega
  rcases cl with eq|eq
  · refine ⟨3*(i:ℤ)-p,?_,?_,by omega,by omega⟩
    · push_cast;rw [p1,show (3:ZMod 3)=0 by decide];simp
    · have eqr := congrArg (fun n:ℕ => (n:ZMod r)) eq
      push_cast at eqr ⊢
      rw [ZMod.natCast_self] at eqr
      linear_combination modr+3*eqr
  · refine ⟨9*(i:ℤ)+6-p,?_,?_,by omega,by omega⟩
    · push_cast;rw [p1,show (9:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide];simp
    · have eqr := congrArg (fun n:ℕ => (n:ZMod r)) eq
      push_cast at eqr ⊢
      rw [ZMod.natCast_self] at eqr
      linear_combination modr+9*eqr

theorem triangle_size {p r : ℕ} {N H : ℤ} (big : 2000 < p) (rp : r < p)
    (sq : 2*r^2≤p^2) (rb : 0 < r) (low : 3*(r:ℤ)-4*p-3≤4*N)
    (high : 4*N≤9*(r:ℤ)-4*p-3) (hp : 0≤H)
    (size : H≤46 ∨ (0<N ∧ H^2≤2*N) ∨ (N<0 ∧ 32*H^2≤81*(-N))) :
    H.natAbs^2≤3*p ∧ 8*r*H.natAbs^2≤7*p^2 := by
  suffices h : H^2≤3*(p:ℤ) ∧ 8*(r:ℤ)*H^2≤7*(p:ℤ)^2 by
    zify
    simpa only [Int.natCast_natAbs,abs_of_nonneg hp] using h
  zify at big rp sq rb
  have rr : 7*(r:ℤ)≤5*p := by
    by_contra! no
    have v := mul_self_le_mul_self (show 0≤5*(p:ℤ) by omega) no.le
    nlinarith only [v,sq,sq_pos_of_pos rb]
  have pb := mul_le_mul_of_nonneg_right (show (2000:ℤ)≤p by omega) (show (0:ℤ)≤p by omega)
  rcases size with small|⟨_,pos⟩|⟨_,neg⟩
  · have sm := sq_le_sq' (show -46≤H by omega) small
    constructor
    · nlinarith only [sm,big]
    · nlinarith only [mul_le_mul_of_nonneg_left sm rb.le,rr,pb]
  · constructor
    · omega
    · have a := mul_le_mul_of_nonneg_left pos rb.le
      have b := mul_le_mul_of_nonneg_left high rb.le
      have c := mul_le_mul_of_nonneg_left rr rb.le
      nlinarith only [a,b,c,sq,rb]
  · constructor
    · omega
    · have a := mul_le_mul_of_nonneg_left neg rb.le
      have b := mul_le_mul_of_nonneg_left low rb.le
      nlinarith only [a,b,sq_nonneg (2*(p:ℤ)-3*r),pb,rp]

end A227864.HalfRow

namespace A227864.HalfRow

theorem height_small {p H : ℕ} (big : 2000 < p) (sq : H^2≤3*p) : 20*H≤p := by
  by_contra! no
  have hh : 100≤H := by omega
  nlinarith only [sq,no,Nat.mul_le_mul_left H hh]

theorem period_misses {p x r s H k : ℕ} (big : 2000 < p) (pp : p.Prime) (form : p=2*x+1)
    (pr : r.Prime) (ps : s.Prime) (lt : r < s) (prod : half x=r*s) (cube : half x<r^3)
    (size : H^2≤3*p) (area : 8*r*H^2≤7*p^2) (kp : 0 < k) (kh : k≤H)
    (nz : ¬10*r≤p → (p:ZMod r)^4+4*(k:ZMod r)^2≠0)
    (all : intact p (half x)) : ¬IsSquare ((p:ZMod r)^4+4*(k:ZMod r)^2) := by
  have cap : 2*(r*s)≤p^2 ∧ p^2 < 3*half x := by
    rw [←prod,form];unfold half
    have grow := Nat.mul_le_mul_left x (show 1000≤x by omega)
    constructor <;> nlinarith only [grow,form,big]
  have rp : r < p := by
    by_contra! no
    nlinarith only [Nat.pow_le_pow_left no 2,Nat.mul_le_mul_left r lt.le,cap.1,pr.pos]
  have hp := height_small big size
  have kr : H < r := by
    by_contra! no
    have sq := (Nat.pow_le_pow_left no 2).trans size
    have b := Nat.mul_le_mul sq (show 10*r≤p by omega)
    nlinarith only [b,cube,cap.2]
  have use_three (room : 3*r*k*(k+1)≤p^2) :=
    inert_row pp pr ps lt.ne prod kp (kh.trans_lt (kr.trans rp)) (kh.trans_lt kr)
      (kh.trans_lt (kr.trans lt)) room all
  have ks := Nat.pow_le_pow_left kh 2
  by_cases far : 10*r≤p
  · apply use_three
    have w := Nat.mul_le_mul_left r (show 3*k*(k+1)≤10*p by nlinarith only [ks,size,hp,kh])
    nlinarith only [w,Nat.mul_le_mul_right p far]
  by_cases small : k≤2
  · apply use_three
    have d := Nat.mul_le_mul small (Nat.succ_le_succ small)
    have ee := Nat.mul_le_mul_left r (show 3*k*(k+1)≤18 by nlinarith only [d])
    nlinarith only [ee,rp,Nat.mul_le_mul_left p (show 18≤p by omega)]
  have width : (r*k+p)*(k+1)≤p^2 := by
    have h := Nat.mul_le_mul_left p (show 16*k+8≤p by omega)
    nlinarith only [area,h,Nat.mul_le_mul_left r ks,Nat.mul_le_mul_right k rp.le]
  rintro ⟨z,hz⟩
  apply interior_period big pp form pr ps lt prod (by omega) (kh.trans_lt (kr.trans rp))
    (kh.trans_lt kr) width all
  exact ⟨z,fun eq => nz far (by rw [hz,eq,zero_mul]),hz⟩

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

theorem hidden_pair_impossible {p x r s : ℕ} (big : 2000 < p) (pp : p.Prime)
    (form : p=2*x+1) (pr : r.Prime) (ps : s.Prime) (lt : r < s) (prod : half x=r*s)
    (cube : half x<r^3) : ¬intact p (half x) := by
  let _ : Fact r.Prime := ⟨pr⟩
  have cap : 2*r^2≤p^2 := by
    have rel : 2*(r*s)≤p^2 := by rw [←prod,form];unfold half;nlinarith only [big,form]
    nlinarith only [rel,Nat.mul_le_mul_left r lt.le]
  have rp : r < p := by
    by_contra! no
    nlinarith only [cap,Nat.pow_le_pow_left no 2,pr.pos]
  have four : (4:ZMod r)≠0 := by
    have rb : 4 < r := by
      by_contra! no
      have sq := Nat.pow_le_pow_left (show 1000≤x by omega) 2
      have cb := Nat.pow_le_pow_left no 3
      unfold half at cube
      omega
    exact_mod_cast (ZMod.natCast_eq_zero_iff 4 r).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) rb)
  obtain ⟨N,res,eq,lo,hi⟩ := triangle_parameter big form pr ps lt prod cube
  obtain ⟨T,shape⟩ := TriangleDigits.representation N res
  have ht : 0≤T.height := (abs_nonneg T.a).trans T.bounds.1
  let H := T.height.natAbs
  obtain ⟨size,area⟩ := triangle_size big rp cap pr.pos lo hi ht shape
  have bound {y:ℤ} (h : |y|≤T.height) : y.natAbs≤H := by
    change y.natAbs≤T.height.natAbs
    exact_mod_cast (show (y.natAbs:ℤ)≤(T.height.natAbs:ℤ) by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg ht];exact h)
  have small := height_small big size
  have good {y z : ℤ} (yb : |y|≤T.height) (zb : |z|≤T.height) (non : y+z≠0)
      (close : ¬10*r≤p) : (y:ZMod r)+z≠0 := by
    have sums := Int.natAbs_add_le y z
    have yl := bound yb
    have zl := bound zb
    change 20*H≤p at small
    have short : (y+z).natAbs<(r:ℤ).natAbs := by simpa using (show (y+z).natAbs < r by omega)
    intro zero
    apply non
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ short
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast;exact zero
  have dv : (p:ZMod r)^4=4*((T.a:ZMod r)*T.b+T.a*T.c+T.b*T.c) := by
    have v := congrArg (fun z:ℤ => 4*(z:ZMod r)) T.value
    simpa only [Int.cast_add,Int.cast_mul] using eq.trans v
  intro all
  have reject {y : ℤ} (yb : |y|≤T.height) (yn : y≠0)
      (nz : ¬10*r≤p → (p:ZMod r)^4+4*(y:ZMod r)^2≠0) :
      ¬IsSquare ((p:ZMod r)^4+4*(y:ZMod r)^2) := by
    have ys : ((y.natAbs:ℕ):ℤ)^2=y^2 := by rw [Int.natCast_natAbs,sq_abs]
    have cast := congrArg (fun z:ℤ => (z:ZMod r)) ys
    simp only [Int.cast_pow,Int.cast_natCast] at cast
    rw [←cast]
    apply period_misses big pp form pr ps lt prod cube size area (Int.natAbs_pos.mpr yn) (bound yb) _ all
    rwa [cast]
  obtain ⟨ha,hb,hc⟩ := T.bounds
  obtain ⟨ab,ac,bc⟩ := T.sums
  obtain ⟨an,bn,cn⟩ := T.nonzero
  rcases triangle_square pr dv with a|b|c
  · apply reject ha an _ a
    intro close
    have id : (p:ZMod r)^4+4*(T.a:ZMod r)^2=4*(T.a+T.b:ZMod r)*(T.a+T.c) := by rw [dv];ring
    rw [id];exact mul_ne_zero (mul_ne_zero four (good ha hb ab close)) (good ha hc ac close)
  · apply reject hb bn _ b
    intro close
    have id : (p:ZMod r)^4+4*(T.b:ZMod r)^2=4*(T.a+T.b:ZMod r)*(T.b+T.c) := by rw [dv];ring
    rw [id];exact mul_ne_zero (mul_ne_zero four (good ha hb ab close)) (good hb hc bc close)
  · apply reject hc cn _ c
    intro close
    have id : (p:ZMod r)^4+4*(T.c:ZMod r)^2=4*(T.a+T.c:ZMod r)*(T.b+T.c) := by rw [dv];ring
    rw [id];exact mul_ne_zero (mul_ne_zero four (good ha hc ac close)) (good hb hc bc close)

theorem intact_of_no_gcd {p h : ℕ} (pos : 0 < h)
    (none : ∀ B:ℕ, p<B → B≤p^2 → ¬(1<h.gcd (reversal B (p^2)) ∧ h.gcd (reversal B (p^2))<h)) :
    intact p h := by
  intro B lo hi
  let d := h.gcd (reversal B (p^2))
  have dp := Nat.gcd_pos_of_pos_left (reversal B (p^2)) pos
  have dh := Nat.gcd_le_left (reversal B (p^2)) pos
  by_cases one : d=1
  · exact Or.inl one
  · have eq : d=h := by
      by_contra ns
      apply none B lo hi
      change 1<d ∧ d<h
      dsimp [d] at one ns ⊢
      omega
    exact Or.inr (eq ▸ Nat.gcd_dvd_right h (reversal B (p^2)))

end A227864.HalfRow

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R2.H3 := by
  intro x r s p h big pp pr ps ne prod rc sc _ _ none _
  have all := A227864.HalfRow.intact_of_no_gcd (by positivity : 0 < 2*x^2+1) none
  exfalso
  rcases lt_or_gt_of_ne ne with rs|sr
  · exact A227864.HalfRow.hidden_pair_impossible big pp rfl pr ps rs prod rc all
  · exact A227864.HalfRow.hidden_pair_impossible big pp rfl ps pr sr (prod.trans (Nat.mul_comm ..)) sc all
