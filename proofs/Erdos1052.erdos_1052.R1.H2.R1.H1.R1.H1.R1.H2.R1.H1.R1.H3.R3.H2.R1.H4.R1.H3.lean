import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1
import Mathlib.NumberTheory.LucasLehmer
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H3: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# The odd index of the binary source in the 37 branch of Erdős 1052

For q = 47, 53, or 61, the original product identity and residue sieve give
a = 8p or a = 8p² for a prime p at least 53. In the square case p is at
least 1024 and the entire residual support contains the prime 2^(8p+1)-1.
Every prime dividing the binary source, other than 257 itself, is 1 modulo 32p.

The dyadic path and tail estimates are from the accepted ancestor in the
current reduction chain. The allocation proof, finite divisor calculations,
prime-index classification, and order argument are included below.
-/

/-
# Allocation of a product of two sources

Repeatedly move the greatest odd prime into the source divisible by it.
This generalizes the factor allocation in Left to Solve #48327 to an arbitrary odd multiplier.
-/

namespace OMA.OddPool
open Finset

private theorem split_source {R : Finset ℕ} {D F T : ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=T*(∏p∈R,p)) :
    ∃X⊆R,∃A B : ℕ,A*B=T ∧
      D*(∏p∈X,(p+1))=A*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=B*(∏p∈R\X,p) := by
  induction R using Finset.induction_on_max generalizing D F with
  | empty =>
    exact ⟨∅,Subset.rfl,D,F,by simpa using eq,by simp,by simp⟩
  | insert p S lt ih =>
    have ps : p∉S := fun h => (lt_irrefl p) (lt p h)
    have prime := (pr p (mem_insert_self ..)).1
    have pOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (pr p (mem_insert_self ..)).2)
    have ordinary (q : ℕ) (m : q∈S) : q.Prime ∧ q≠2 := pr q (mem_insert_of_mem m)
    simp only [prod_insert ps] at eq
    have noRest : ¬p∣∏q∈S,(q+1) := by
      intro bad
      obtain ⟨q,m,dv⟩ := prime.prime.exists_mem_finset_dvd bad
      have qOdd := Nat.odd_iff.mp ((ordinary q m).1.odd_of_ne_two (ordinary q m).2)
      have smaller := lt q m
      have lower := Nat.le_of_dvd (Nat.succ_pos q) dv
      omega
    have noSelf : ¬p∣p+1 := fun d => prime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp d))
    have hit : p∣D*F*((p+1)*∏q∈S,(q+1)) := eq ▸ (dvd_mul_right p _).mul_left _
    have side := prime.dvd_mul.mp ((prime.dvd_mul.mp hit).resolve_right
      (fun other => (prime.dvd_mul.mp other).elim noSelf noRest))
    have remove {A B : ℕ} (bal : (p*A)*B*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q)) :
        (A*(p+1))*B*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bal
    rcases side with ⟨d,rfl⟩|⟨f,rfl⟩
    · obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary (remove eq)
      have px : p∉X := fun h => ps (sub h)
      have comp : insert p S \ insert p X=S\X := by
        ext t
        simp only [mem_sdiff,mem_insert]
        by_cases same : t=p
        · subst t; simp [ps]
        · simp [same]
      refine ⟨insert p X,insert_subset_insert p sub,A,B,total,?_,by simpa only [comp] using right⟩
      simp only [prod_insert px]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) left
    · have flip : (p*f)*D*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using eq
      have rest : D*(f*(p+1))*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using remove flip
      obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary rest
      have px : p∉X := fun h => ps (sub h)
      have pc : p∉S\X := fun h => ps (mem_sdiff.mp h).1
      refine ⟨X,sub.trans (subset_insert _ _),A,B,total,left,?_⟩
      rw [insert_sdiff_of_notMem _ px]
      simp only [prod_insert pc]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) right

/-- The four terminal factors include the exact complementary binary exponents and odd multipliers. -/
theorem allocate {R : Finset ℕ} {D F I G : ℕ} (oddG : Odd G)
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=2^I*G*(∏p∈R,p)) :
    ∃ X⊆R,∃ i k g h : ℕ,i+k=I ∧ g*h=G ∧ 0<g ∧ 0<h ∧ Odd g ∧ Odd h ∧
      D*(∏p∈X,(p+1))=2^i*g*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=2^k*h*(∏p∈R\X,p) := by
  obtain ⟨X,sub,A,B,total,left,right⟩ := split_source pr eq
  have dvd : A∣2^I*G := total ▸ dvd_mul_right A B
  obtain ⟨a,g,da,dg,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,le,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨h,gh⟩ := dg
  have oddBoth := Nat.odd_mul.mp (show Odd (g*h) from gh ▸ oddG)
  have gpos : 0<g := by obtain ⟨l,hl⟩ := oddBoth.1; omega
  have hpos : 0<h := by obtain ⟨l,hl⟩ := oddBoth.2; omega
  have ik : i+(I-i)=I := by omega
  have other : B=2^(I-i)*h := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*g)
    rw [total,gh]
    conv_lhs => rw [← ik,pow_add]
    ring
  exact ⟨X,sub,i,I-i,g,h,ik,gh.symm,gpos,hpos,oddBoth.1,oddBoth.2,left,by simpa only [other] using right⟩

end OMA.OddPool

/- Reduced dyadic source factors of coprime odd index. -/
namespace OMA.QIndex

def part (d : ℕ) := (256^d+1)/257

theorem base_dvd {d : ℕ} (od : Odd d) : 257 ∣ 256^d+1 := by
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 256 1

theorem part_eq {d : ℕ} (od : Odd d) : 257*part d=256^d+1 :=
  Nat.mul_div_cancel' (base_dvd od)

theorem divides_part {d u : ℕ} (odd : Odd u) (du : d∣u) : part d ∣ part u := by
  obtain ⟨v,eq⟩ := du
  have both := Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))
  have full : 256^d+1 ∣ 256^u+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using both.2.nat_add_dvd_pow_add_pow (256^d) 1
  rw [←part_eq both.1,←part_eq odd] at full
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 257) full

private theorem divides_square {x c : ℕ} (pos : 1 ≤ x) (h : c∣x+1) : c∣x^2-1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le pos
  apply h.trans
  refine ⟨t,?_⟩
  have id : (1+t)^2=(1+t+1)*t+1 := by ring
  omega

private theorem not_mod_255 {c r : ℕ} (pc : c.Prime) (cr : c∣256^r+1) (hd : c∣255) : False := by
  have one : 256 ≡ 1 [MOD c] := (show 256 ≡ 1 [MOD 255] by decide).of_dvd hd
  have cong : 256^r+1 ≡ 2 [MOD c] := by simpa using (one.pow r).add_right 1
  have two : c∣2 := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr cr))
  have same := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp two
  exact (by decide : ¬2∣255) (same ▸ hd)

/-- A reduced alternating geometric sum of odd length is that length modulo 257. -/
theorem part_mod {d : ℕ} (od : Odd d) : part d ≡ d [MOD 257] := by
  obtain ⟨k,rfl⟩ := od
  induction k with
  | zero => decide
  | succ k ih =>
    let t := 2*k+1
    have ot : Odd t := ⟨k,rfl⟩
    have os : Odd (t+2) := ⟨k+1, by dsimp [t]; omega⟩
    have first := part_eq ot
    have next := part_eq os
    rw [pow_add] at next
    change 257*part (t+2)=256^t*65536+1 at next
    have recurrence : part (t+2)+255=65536*part t := by omega
    have same : part (t+2)+255 ≡ t [MOD 257] := by
      rw [recurrence]
      simpa only [one_mul] using (show 65536 ≡ 1 [MOD 257] by decide).mul ih
    have back := same.add_right 2
    rw [Nat.add_assoc] at back
    change part (t+2)+257 ≡ t+2 [MOD 257] at back
    have cancel : part (t+2)+257 ≡ part (t+2) [MOD 257] := Nat.modEq_iff_dvd.mpr (by simp)
    have : part (t+2) ≡ t+2 [MOD 257] := cancel.symm.trans back
    exact this

set_option maxRecDepth 4096 in
theorem coprime_parts {p q u : ℕ} (odd : Odd u) (pu : p∣u) (qu : q∣u)
    (cp : p.Coprime q) : (part p).Coprime (part q) := by
  apply Nat.coprime_of_dvd
  intro c pc hp hq
  have odd_of {r : ℕ} (d : r∣u) : Odd r := by
    obtain ⟨v,eq⟩ := d
    exact (Nat.odd_mul.mp (eq ▸ odd : Odd (r*v))).1
  have whole {r : ℕ} (d : r∣u) (h : c∣part r) : c∣256^r+1 := by
    rw [←part_eq (odd_of d)]
    exact h.mul_left _
  have square {r : ℕ} (h : c∣256^r+1) : c∣256^(2*r)-1 := by
    rw [Nat.mul_comm 2 r,pow_mul]
    exact divides_square (Nat.one_le_of_lt (pow_pos (by decide : 0 < 256) r)) h
  have gcddiv := Nat.dvd_gcd (square (whole pu hp)) (square (whole qu hq))
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at gcddiv
  change c∣255*257 at gcddiv
  rcases pc.dvd_mul.mp gcddiv with bad|bad
  · exact not_mod_255 pc (whole pu hp) bad
  · have same := (Nat.prime_dvd_prime_iff_eq pc (by decide : Nat.Prime 257)).mp bad
    subst c
    have pd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of pu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp))
    have qd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of qu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hq))
    have bad := Nat.dvd_gcd pd qd
    rw [cp.gcd_eq_one] at bad
    exact (by decide : ¬257∣1) bad

private theorem div_three_square {p : ℕ} (good : ¬3∣p) : 3∣8*p^2+1 := by
  have small := Nat.mod_lt p (by decide : 0 < 3)
  have off : p%3≠0 := fun h => good (Nat.dvd_of_mod_eq_zero h)
  have cases : p%3=1 ∨ p%3=2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  rcases cases with d|d <;> rw [d]

/-- If every proper divisor forces the indicated Mersenne prime, a prime power
index has exponent at most two. The result also records the forced leaf. -/
theorem of_prime_power {u : ℕ} {R : Finset ℕ} (pow : IsPrimePow u)
    (proper_leaf : ∀d, 2≤d → d∣u → d<u → 2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  obtain ⟨p,k,pp,positive,pk⟩ := (isPrimePow_nat_iff u).mp pow
  have div : p∣u := pk ▸ dvd_pow_self p positive.ne'
  by_cases one : k=1
  · left
    rw [one,pow_one] at pk
    exact pk ▸ pp
  have lower : p<u := by
    rw [←pk]
    simpa only [pow_one] using pow_lt_pow_right₀ pp.one_lt (show 1<k by omega)
  obtain ⟨mem,mers⟩ := proper_leaf p pp.two_le div lower
  have idx := Nat.Prime.of_mersenne mers
  have p3 : ¬3∣p := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    subst p
    exact (by decide : ¬(8*3+1 : ℕ).Prime) idx
  have k2 : k=2 := by
    by_contra ne
    have gt : 2<k := by omega
    have sub : p^2∣u := pk ▸ (pow_dvd_pow p gt.le)
    have low : p^2<u := pk ▸ pow_lt_pow_right₀ pp.one_lt gt
    have big : 2≤p^2 := (Nat.le_self_pow (by decide) p).trans' pp.two_le
    have bad := Nat.Prime.of_mersenne ((proper_leaf _ big sub low).2)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three bad).mp (div_three_square p3)
    omega
  have index : ¬3∣8*p+1 := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three idx).mp d
    have := pp.two_le
    omega
  exact Or.inr ⟨p,pp,by simpa [k2] using pk.symm,by omega,idx,mem,mers⟩

end OMA.QIndex

/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace OMA.QIndex
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    mass S ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change mass S ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*(mass S*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end OMA.QIndex

/- The closure and uniqueness of a purely dyadic forest follow from its
exact balance and the distinct primes in its denominator. -/

namespace OMA.QIndex
open Finset

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

/-- A pure complementary factor of the reduced binary seed forces the leaf
of Mersenne exponent 8d+1 in its own denominator. -/
theorem pure_leaf {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have k4 : (4:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ 8*u-8*d by omega)
  apply tail_forces_leaf (by omega : 16≤8*d) (show Even (8*d) from ⟨4*d,by omega⟩) k4 pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QIndex

/- Full consumption of an arbitrary fixed odd pool at every nontrivial divisor
restricts the odd index to a prime or a prime square. -/
namespace OMA.QIndex
open Finset

/-- Every factor attached to a nontrivial index takes the whole odd multiplier
and has the specified difference between its binary exponent and the seed exponent. -/
def Full {u : ℕ} (R : Finset ℕ) (G b : ℕ) : Prop :=
  ∀ {d i g : ℕ} {S : Finset ℕ}, 2≤d → d∣u → S⊆R → g∣G →
    part d*(∏p∈S,(p+1))=2^i*g*(∏p∈S,p) → g=G ∧ i+b=8*d

private theorem right_one {G g h : ℕ} (pos : 0<G) (whole : g=G) (all : g*h=G) : h=1 := by
  apply Nat.eq_of_mul_eq_mul_left pos
  simpa only [whole,mul_one] using all

/-- Coprime indices have coprime reduced source factors. Allocating those factors
separately cannot give the full, nontrivial pool twice. -/
theorem prime_power {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (oddG : Odd G) (large : 1<G) (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p))
    (full : Full (u:=u) R G b) : IsPrimePow u := by
  by_contra no
  obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp no
  obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp mp
  obtain ⟨qq,qu,_⟩ := Nat.mem_primeFactors.mp mq
  have cop := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qq).mp h))
  have both := (coprime_parts odd pu qu cop).mul_dvd_of_dvd_of_dvd
    (divides_part odd pu) (divides_part odd qu)
  obtain ⟨F,rest⟩ := both
  have triple : part p*(part q*F)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by
    rw [←mul_assoc,←rest]
    exact eq
  obtain ⟨X,sub,i,k,g,h,_,gh,_,_,_,oh,bx,cy⟩ := OMA.OddPool.allocate oddG pr triple
  have hg : g∣G := ⟨h,gh.symm⟩
  have hh : h∣G := ⟨g,gh.symm.trans (mul_comm g h)⟩
  have h1 := right_one (by omega : 0<G) (full pp.two_le pu sub hg bx).1 gh
  have yp : ∀r∈R\X,r.Prime ∧ r≠2 := fun r m => pr r (mem_sdiff.mp m).1
  obtain ⟨Y,subY,_,_,r,s,_,rs,_,_,_,_,qy,_⟩ := OMA.OddPool.allocate oh yp cy
  have rr : r∣h := ⟨s,rs.symm⟩
  have rg := (full qq.two_le qu (subY.trans sdiff_subset) (rr.trans hh) qy).1
  have r1 := Nat.dvd_one.mp (h1 ▸ rr : r∣1)
  omega

/-- The complement to each proper index has a purely dyadic balance. -/
theorem proper_leaf {R : Finset ℕ} {u d n G b : ℕ} (odd : Odd u) (d2 : 2≤d)
    (du : d∣u) (proper : d<u) (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) :
    2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 := right_one (by omega : 0<G) whole gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  obtain ⟨m,prime⟩ := pure_leaf d2 proper (fun p h => pr p (mem_sdiff.mp h).1) seed cy
  exact ⟨(mem_sdiff.mp m).1,prime⟩

theorem classify {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime :=
  of_prime_power (prime_power odd two oddG large (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) eq full)
    (fun _ d2 du lt => proper_leaf odd d2 du lt scale oddG large pr eq full)

/-- Exponent form for an application whose residual number is indexed by a. -/
theorem classify_exponent {R : Finset ℕ} {a n G b : ℕ} (floor : 16≤a) (residue : a%16=8)
    (scale : n+b=a) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part (a/8)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=a/8) R G b) :
    (∃p : ℕ, p.Prime ∧ a=8*p) ∨ ∃p : ℕ, p.Prime ∧ a=8*p^2 ∧ p%3=2 ∧
      (8*p+1).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  have au : a=8*(a/8) := by omega
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  rcases classify odd (by omega) (by omega : n+b=8*(a/8)) oddG large pr eq full with
    first|⟨p,pp,pk,rem,idx,mem,mers⟩
  · exact Or.inl ⟨a/8,first,au⟩
  · exact Or.inr ⟨p,pp,au.trans (congrArg (8*·) pk),rem,idx,mem,mers⟩

end OMA.QIndex

/- A finite divisor sieve for the required complementary Mersenne prime. The listed witnesses are checked in the kernel. Larger divisors were retrieved from the public FactorDB Mersenne records. -/
namespace Thirteen43SmallSource
namespace MersenneSieve
open Finset

private abbrev picked (p : ℕ) : Prop := p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=29 ∨ p=71 ∨ p=101 ∨ p=107 ∨ p=131 ∨ p=137 ∨ p=149 ∨ p=179 ∨ p=239 ∨ p=269 ∨ p=347 ∨ p=401 ∨ p=431 ∨ p=449 ∨ p=479 ∨ p=491 ∨ p=509 ∨ p=557 ∨ p=599 ∨ p=617 ∨ p=659 ∨ p=677 ∨ p=761 ∨ p=809 ∨ p=821 ∨ p=857 ∨ p=929 ∨ p=941 ∨ p=947 ∨ p=977

private abbrev entry (p d : ℕ) : Prop := picked p ∨ p≤1 ∨
  (1<d ∧ d<p ∧ d∣p) ∨ (1<d ∧ d<8*p+1 ∧ d∣8*p+1)

private lemma from_entry {p d : ℕ} (cert : entry p d) (prime : p.Prime) (index : (8*p+1).Prime) : picked p := by
  rcases cert with ok|tiny|⟨lo,hi,dv⟩|⟨lo,hi,dv⟩
  · exact ok
  · have := prime.two_le
    omega
  · rcases (Nat.dvd_prime prime).mp dv with eq|eq <;> omega
  · rcases (Nat.dvd_prime index).mp dv with eq|eq <;> omega

private def row0 : List ℕ := [0,0,0,5,2,0,2,3,2,3,2,0,2,3,2,3,2,0,2,3,2,3,2,5,2,5,2,3,2,0,2,3]
set_option maxRecDepth 8192 in
private theorem block0 : ∀r : Fin 32, entry (0+r.val) (row0[r.val]!) := by decide +kernel

private def row1 : List ℕ := [2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,7,2,3,2,5,2,5,2,3,2,11,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block1 : ∀r : Fin 32, entry (32+r.val) (row1[r.val]!) := by decide +kernel

private def row2 : List ℕ := [2,5,2,3,2,3,2,0,2,3,2,3,2,7,2,3,2,3,2,5,2,5,2,3,2,23,2,7,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block2 : ∀r : Fin 32, entry (64+r.val) (row2[r.val]!) := by decide +kernel

private def row3 : List ℕ := [2,3,2,3,2,0,2,3,2,3,2,0,2,3,2,3,2,5,2,5,2,3,2,7,2,11,2,3,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block3 : ∀r : Fin 32, entry (96+r.val) (row3[r.val]!) := by decide +kernel

private def row4 : List ℕ := [2,3,2,0,2,7,2,3,2,0,2,3,2,3,2,11,2,5,2,3,2,0,2,3,2,3,2,5,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block4 : ∀r : Fin 32, entry (128+r.val) (row4[r.val]!) := by decide +kernel

private def row5 : List ℕ := [2,7,2,3,2,3,2,7,2,13,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,11,2,3,2,11]
set_option maxRecDepth 8192 in
private theorem block5 : ∀r : Fin 32, entry (160+r.val) (row5[r.val]!) := by decide +kernel

private def row6 : List ℕ := [2,3,2,3,2,19,2,3,2,3,2,7,2,5,2,3,2,11,2,3,2,3,2,5,2,7,2,3,2,13,2,3]
set_option maxRecDepth 8192 in
private theorem block6 : ∀r : Fin 32, entry (192+r.val) (row6[r.val]!) := by decide +kernel

private def row7 : List ℕ := [2,3,2,23,2,3,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,13,2,3,2,7,2,11,2,3]
set_option maxRecDepth 8192 in
private theorem block7 : ∀r : Fin 32, entry (224+r.val) (row7[r.val]!) := by decide +kernel

private def row8 : List ℕ := [2,11,2,7,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,3,2,3,2,13,2,3,2,3,2,7]
set_option maxRecDepth 8192 in
private theorem block8 : ∀r : Fin 32, entry (256+r.val) (row8[r.val]!) := by decide +kernel

private def row9 : List ℕ := [2,17,2,3,2,5,2,5,2,3,2,13,2,7,2,3,2,5,2,3,2,3,2,19,2,3,2,3,2,43,2,11]
set_option maxRecDepth 8192 in
private theorem block9 : ∀r : Fin 32, entry (288+r.val) (row9[r.val]!) := by decide +kernel

private def row10 : List ℕ := [2,3,2,17,2,5,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,11,2,7,2,3,2,0,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block10 : ∀r : Fin 32, entry (320+r.val) (row10[r.val]!) := by decide +kernel

private def row11 : List ℕ := [2,5,2,5,2,3,2,13,2,19,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block11 : ∀r : Fin 32, entry (352+r.val) (row11[r.val]!) := by decide +kernel

private def row12 : List ℕ := [2,5,2,3,2,11,2,17,2,3,2,5,2,3,2,3,2,0,2,13,2,3,2,11,2,3,2,3,2,7,2,5]
set_option maxRecDepth 8192 in
private theorem block12 : ∀r : Fin 32, entry (384+r.val) (row12[r.val]!) := by decide +kernel

private def row13 : List ℕ := [2,3,2,7,2,3,2,3,2,5,2,7,2,3,2,0,2,3,2,3,2,19,2,3,2,3,2,5,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block13 : ∀r : Fin 32, entry (416+r.val) (row13[r.val]!) := by decide +kernel

private def row14 : List ℕ := [2,0,2,11,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,37,2,7,2,3,2,11,2,5,2,3,2,0]
set_option maxRecDepth 8192 in
private theorem block14 : ∀r : Fin 32, entry (448+r.val) (row14[r.val]!) := by decide +kernel

private def row15 : List ℕ := [2,13,2,3,2,5,2,3,2,3,2,0,2,17,2,3,2,7,2,3,2,3,2,5,2,5,2,3,2,0,2,7]
set_option maxRecDepth 8192 in
private theorem block15 : ∀r : Fin 32, entry (480+r.val) (row15[r.val]!) := by decide +kernel

private def row16 : List ℕ := [2,3,2,5,2,11,2,3,2,11,2,3,2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block16 : ∀r : Fin 32, entry (512+r.val) (row16[r.val]!) := by decide +kernel

private def row17 : List ℕ := [2,5,2,3,2,3,2,19,2,7,2,3,2,0,2,13,2,3,2,5,2,5,2,3,2,29,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block17 : ∀r : Fin 32, entry (544+r.val) (row17[r.val]!) := by decide +kernel

private def row18 : List ℕ := [2,3,2,3,2,7,2,11,2,3,2,7,2,19,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block18 : ∀r : Fin 32, entry (576+r.val) (row18[r.val]!) := by decide +kernel

private def row19 : List ℕ := [2,3,2,13,2,3,2,3,2,0,2,3,2,3,2,7,2,5,2,3,2,17,2,3,2,3,2,5,2,7,2,3]
set_option maxRecDepth 8192 in
private theorem block19 : ∀r : Fin 32, entry (608+r.val) (row19[r.val]!) := by decide +kernel

private def row20 : List ℕ := [2,23,2,3,2,3,2,31,2,11,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,23,2,3,2,11]
set_option maxRecDepth 8192 in
private theorem block20 : ∀r : Fin 32, entry (640+r.val) (row20[r.val]!) := by decide +kernel

private def row21 : List ℕ := [2,3,2,3,2,0,2,7,2,3,2,5,2,5,2,3,2,13,2,3,2,3,2,5,2,17,2,3,2,71,2,19]
set_option maxRecDepth 8192 in
private theorem block21 : ∀r : Fin 32, entry (672+r.val) (row21[r.val]!) := by decide +kernel

private def row22 : List ℕ := [2,3,2,7,2,3,2,3,2,23,2,5,2,3,2,11,2,7,2,3,2,5,2,3,2,3,2,17,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block22 : ∀r : Fin 32, entry (704+r.val) (row22[r.val]!) := by decide +kernel

private def row23 : List ℕ := [2,11,2,3,2,3,2,5,2,5,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,0,2,7,2,3,2,13]
set_option maxRecDepth 8192 in
private theorem block23 : ∀r : Fin 32, entry (736+r.val) (row23[r.val]!) := by decide +kernel

private def row24 : List ℕ := [2,3,2,3,2,5,2,5,2,3,2,19,2,11,2,3,2,5,2,3,2,3,2,7,2,13,2,3,2,7,2,17]
set_option maxRecDepth 8192 in
private theorem block24 : ∀r : Fin 32, entry (768+r.val) (row24[r.val]!) := by decide +kernel

private def row25 : List ℕ := [2,3,2,11,2,5,2,3,2,0,2,3,2,3,2,5,2,19,2,3,2,0,2,3,2,3,2,13,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block25 : ∀r : Fin 32, entry (800+r.val) (row25[r.val]!) := by decide +kernel

private def row26 : List ℕ := [2,7,2,5,2,3,2,7,2,29,2,3,2,5,2,7,2,3,2,23,2,3,2,3,2,0,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block26 : ∀r : Fin 32, entry (832+r.val) (row26[r.val]!) := by decide +kernel

private def row27 : List ℕ := [2,5,2,3,2,11,2,13,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,47,2,7,2,3,2,19,2,5]
set_option maxRecDepth 8192 in
private theorem block27 : ∀r : Fin 32, entry (864+r.val) (row27[r.val]!) := by decide +kernel

private def row28 : List ℕ := [2,3,2,29,2,17,2,3,2,5,2,3,2,3,2,37,2,11,2,3,2,7,2,3,2,3,2,13,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block28 : ∀r : Fin 32, entry (896+r.val) (row28[r.val]!) := by decide +kernel

private def row29 : List ℕ := [2,0,2,7,2,3,2,5,2,3,2,3,2,0,2,23,2,3,2,0,2,13,2,3,2,5,2,5,2,3,2,7]
set_option maxRecDepth 8192 in
private theorem block29 : ∀r : Fin 32, entry (928+r.val) (row29[r.val]!) := by decide +kernel

private def row30 : List ℕ := [2,31,2,3,2,5,2,3,2,3,2,17,2,7,2,3,2,0,2,11,2,3,2,5,2,5,2,3,2,23,2,3]
set_option maxRecDepth 8192 in
private theorem block30 : ∀r : Fin 32, entry (960+r.val) (row30[r.val]!) := by decide +kernel

private def row31 : List ℕ := [2,3,2,5,2,3,2,3,2,7,2,17,2,3,2,19,2,3,2,3,2,5,2,5,2,3,2,31,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block31 : ∀r : Fin 32, entry (992+r.val) (row31[r.val]!) := by decide +kernel

private theorem blocks (b r : Fin 32) : ∃d, entry (32*b.val+r.val) d := by
  fin_cases b
  · exact ⟨_,block0 r⟩
  · exact ⟨_,block1 r⟩
  · exact ⟨_,block2 r⟩
  · exact ⟨_,block3 r⟩
  · exact ⟨_,block4 r⟩
  · exact ⟨_,block5 r⟩
  · exact ⟨_,block6 r⟩
  · exact ⟨_,block7 r⟩
  · exact ⟨_,block8 r⟩
  · exact ⟨_,block9 r⟩
  · exact ⟨_,block10 r⟩
  · exact ⟨_,block11 r⟩
  · exact ⟨_,block12 r⟩
  · exact ⟨_,block13 r⟩
  · exact ⟨_,block14 r⟩
  · exact ⟨_,block15 r⟩
  · exact ⟨_,block16 r⟩
  · exact ⟨_,block17 r⟩
  · exact ⟨_,block18 r⟩
  · exact ⟨_,block19 r⟩
  · exact ⟨_,block20 r⟩
  · exact ⟨_,block21 r⟩
  · exact ⟨_,block22 r⟩
  · exact ⟨_,block23 r⟩
  · exact ⟨_,block24 r⟩
  · exact ⟨_,block25 r⟩
  · exact ⟨_,block26 r⟩
  · exact ⟨_,block27 r⟩
  · exact ⟨_,block28 r⟩
  · exact ⟨_,block29 r⟩
  · exact ⟨_,block30 r⟩
  · exact ⟨_,block31 r⟩


private theorem small_pair (p : Fin 1024) (prime : p.val.Prime) (index : (8*p.val+1).Prime) : picked p.val := by
  let b : Fin 32 := ⟨p.val/32,by have := p.isLt; omega⟩
  let r : Fin 32 := ⟨p.val%32,by omega⟩
  obtain ⟨d,tab⟩ := blocks b r
  have eq : 32*b.val+r.val=p.val := by dsimp [b,r]; omega
  rw [eq] at tab
  exact from_entry tab prime index

set_option maxRecDepth 32768 in
private theorem composite {n : ℕ} (d : ℕ) (lo : 1 < d) (hi : d < 2^n-1)
    (part : d∣2^n-1) : ¬(2^n-1).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp part with one|all <;> omega

set_option maxRecDepth 32768 in
private theorem reject5 : ¬(2^41-1 : ℕ).Prime :=
  composite (n:=41) 13367 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject17 : ¬(2^137-1 : ℕ).Prime :=
  composite (n:=137) 32032215596496435569 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject29 : ¬(2^233-1 : ℕ).Prime :=
  composite (n:=233) 1399 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject71 : ¬(2^569-1 : ℕ).Prime :=
  composite (n:=569) 15854617 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject101 : ¬(2^809-1 : ℕ).Prime :=
  composite (n:=809) 4148386731260605647525186547488842396461625774241327567978137 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject107 : ¬(2^857-1 : ℕ).Prime :=
  composite (n:=857) 6857 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject131 : ¬(2^1049-1 : ℕ).Prime :=
  composite (n:=1049) 33569 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject137 : ¬(2^1097-1 : ℕ).Prime :=
  composite (n:=1097) 980719 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject149 : ¬(2^1193-1 : ℕ).Prime :=
  composite (n:=1193) 121687 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject179 : ¬(2^1433-1 : ℕ).Prime :=
  composite (n:=1433) 20063 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject239 : ¬(2^1913-1 : ℕ).Prime :=
  composite (n:=1913) 6301423 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject269 : ¬(2^2153-1 : ℕ).Prime :=
  composite (n:=2153) 66074717928721 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject347 : ¬(2^2777-1 : ℕ).Prime :=
  composite (n:=2777) 413561875799 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject401 : ¬(2^3209-1 : ℕ).Prime :=
  composite (n:=3209) 314661421704271 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject431 : ¬(2^3449-1 : ℕ).Prime :=
  composite (n:=3449) 565822247 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject449 : ¬(2^3593-1 : ℕ).Prime :=
  composite (n:=3593) 21559 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject479 : ¬(2^3833-1 : ℕ).Prime :=
  composite (n:=3833) 14193959303 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject491 : ¬(2^3929-1 : ℕ).Prime :=
  composite (n:=3929) 160020313 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject509 : ¬(2^4073-1 : ℕ).Prime :=
  composite (n:=4073) 5669617 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject557 : ¬(2^4457-1 : ℕ).Prime :=
  composite (n:=4457) 1631263 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject599 : ¬(2^4793-1 : ℕ).Prime :=
  composite (n:=4793) 67103 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject617 : ¬(2^4937-1 : ℕ).Prime :=
  composite (n:=4937) 224209400033890009931837488284049711636925260561 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject659 : ¬(2^5273-1 : ℕ).Prime :=
  composite (n:=5273) 38134337 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject677 : ¬(2^5417-1 : ℕ).Prime :=
  composite (n:=5417) 433361 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject761 : ¬(2^6089-1 : ℕ).Prime :=
  composite (n:=6089) 52969672361 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject809 : ¬(2^6473-1 : ℕ).Prime :=
  composite (n:=6473) 2796337 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject821 : ¬(2^6569-1 : ℕ).Prime :=
  composite (n:=6569) 6621553 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject857 : ¬(2^6857-1 : ℕ).Prime :=
  composite (n:=6857) 1567422963895137373273 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject929 : ¬(2^7433-1 : ℕ).Prime :=
  composite (n:=7433) 1735955307676370227033 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject941 : ¬(2^7529-1 : ℕ).Prime :=
  composite (n:=7529) 105407 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject947 : ¬(2^7577-1 : ℕ).Prime :=
  composite (n:=7577) 757126627374005209 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject977 : ¬(2^7817-1 : ℕ).Prime :=
  composite (n:=7817) 85164882170233 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem small_mersenne {p : ℕ} (prime : p.Prime) (lt : p < 1024)
    (mers : (2^(8*p+1)-1).Prime) : p=2 ∨ p=11 := by
  have index : (8*p+1).Prime := Nat.Prime.of_mersenne mers
  have pool := small_pair ⟨p,lt⟩ prime index
  change p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=29 ∨ p=71 ∨ p=101 ∨ p=107 ∨ p=131 ∨ p=137 ∨ p=149 ∨ p=179 ∨ p=239 ∨ p=269 ∨ p=347 ∨ p=401 ∨ p=431 ∨ p=449 ∨ p=479 ∨ p=491 ∨ p=509 ∨ p=557 ∨ p=599 ∨ p=617 ∨ p=659 ∨ p=677 ∨ p=761 ∨ p=809 ∨ p=821 ∨ p=857 ∨ p=929 ∨ p=941 ∨ p=947 ∨ p=977 at pool
  rcases pool with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · rw [show 8*5+1=41 by decide] at mers
    exact (reject5 mers).elim
  · omega
  · rw [show 8*17+1=137 by decide] at mers
    exact (reject17 mers).elim
  · rw [show 8*29+1=233 by decide] at mers
    exact (reject29 mers).elim
  · rw [show 8*71+1=569 by decide] at mers
    exact (reject71 mers).elim
  · rw [show 8*101+1=809 by decide] at mers
    exact (reject101 mers).elim
  · rw [show 8*107+1=857 by decide] at mers
    exact (reject107 mers).elim
  · rw [show 8*131+1=1049 by decide] at mers
    exact (reject131 mers).elim
  · rw [show 8*137+1=1097 by decide] at mers
    exact (reject137 mers).elim
  · rw [show 8*149+1=1193 by decide] at mers
    exact (reject149 mers).elim
  · rw [show 8*179+1=1433 by decide] at mers
    exact (reject179 mers).elim
  · rw [show 8*239+1=1913 by decide] at mers
    exact (reject239 mers).elim
  · rw [show 8*269+1=2153 by decide] at mers
    exact (reject269 mers).elim
  · rw [show 8*347+1=2777 by decide] at mers
    exact (reject347 mers).elim
  · rw [show 8*401+1=3209 by decide] at mers
    exact (reject401 mers).elim
  · rw [show 8*431+1=3449 by decide] at mers
    exact (reject431 mers).elim
  · rw [show 8*449+1=3593 by decide] at mers
    exact (reject449 mers).elim
  · rw [show 8*479+1=3833 by decide] at mers
    exact (reject479 mers).elim
  · rw [show 8*491+1=3929 by decide] at mers
    exact (reject491 mers).elim
  · rw [show 8*509+1=4073 by decide] at mers
    exact (reject509 mers).elim
  · rw [show 8*557+1=4457 by decide] at mers
    exact (reject557 mers).elim
  · rw [show 8*599+1=4793 by decide] at mers
    exact (reject599 mers).elim
  · rw [show 8*617+1=4937 by decide] at mers
    exact (reject617 mers).elim
  · rw [show 8*659+1=5273 by decide] at mers
    exact (reject659 mers).elim
  · rw [show 8*677+1=5417 by decide] at mers
    exact (reject677 mers).elim
  · rw [show 8*761+1=6089 by decide] at mers
    exact (reject761 mers).elim
  · rw [show 8*809+1=6473 by decide] at mers
    exact (reject809 mers).elim
  · rw [show 8*821+1=6569 by decide] at mers
    exact (reject821 mers).elim
  · rw [show 8*857+1=6857 by decide] at mers
    exact (reject857 mers).elim
  · rw [show 8*929+1=7433 by decide] at mers
    exact (reject929 mers).elim
  · rw [show 8*941+1=7529 by decide] at mers
    exact (reject941 mers).elim
  · rw [show 8*947+1=7577 by decide] at mers
    exact (reject947 mers).elim
  · rw [show 8*977+1=7817 by decide] at mers
    exact (reject977 mers).elim


end MersenneSieve
end Thirteen43SmallSource

/- A previously certified finite Mersenne sieve gives the size of the square
index when the common H4 source sieve has excluded the residue 88 modulo 176. -/
namespace OMA.QIndex
open Finset

theorem classify_large_square {R : Finset ℕ} {a n G b : ℕ}
    (floor : 16≤a) (residue : a%16=8) (no88 : a%176≠88)
    (scale : n+b=a) (oddG : Odd G) (large : 1<G) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part (a/8)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=a/8) R G b) :
    (∃p : ℕ, p.Prime ∧ a=8*p) ∨ ∃p : ℕ, p.Prime ∧ 1024≤p ∧ a=8*p^2 ∧ p%3=2 ∧
      (8*p+1).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  rcases classify_exponent floor residue scale oddG large pr eq full with
    ok|⟨p,pp,pk,mod3,index,mem,mers⟩
  · exact Or.inl ok
  · have high : 1024≤p := by
      by_contra! small
      rcases Thirteen43SmallSource.MersenneSieve.small_mersenne pp small mers with two|eleven
      · subst p; norm_num at pk; omega
      · subst p; norm_num at pk; omega
    exact Or.inr ⟨p,pp,high,pk,mod3,index,mem,mers⟩

end OMA.QIndex

/- Normalization and natural phase bounds for the q = 47, 53, 61 residual balances. -/
namespace OMA.QNormalization

abbrev part (d : ℕ) : ℕ := (256^d + 1) / 257

def pool (q : ℕ) : ℕ :=
  if q = 47 then 4366629 else if q = 53 then 547119 else 548451

def shift (q : ℕ) : ℕ := if q = 47 then 30 else 27

theorem part_exact {u : ℕ} (hu : Odd u) : 257 * part u = 2 ^ (8*u) + 1 := by
  have divides : 257 ∣ 256^u + 1 := by
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow 256 1
  calc
    257 * part u = 256^u + 1 := Nat.mul_div_cancel' divides
    _ = 2^(8*u) + 1 := by rw [pow_mul]; rfl

private theorem constants {q : ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ)) :
    2^(shift q+1) * (3^5*37*31*q) = (2^27*(q+1)) * pool q ∧
    256*(257*pool q) ≤ 271*2^(shift q) ∧ shift q ≤ 30 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

/-- One low-level cancellation step. The dyadic exponent has been reduced by `shift q`. -/
theorem raw {a u n q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (hu : Odd u) (index : a = 8*u)
    (budget : n + shift q = a)
    (bal : (2^a+1)*2^27*(q+1)*(∏ p∈R,(p+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ p∈R,p)) :
    part u * (∏ p∈R,(p+1)) = 2^n * pool q * (∏ p∈R,p) := by
  have full : 2^a+1 = 257 * part u := index ▸ (part_exact hu).symm
  have powers : (2:ℕ)^(a+1) = 2^n*2^(shift q+1) := by
    rw [← pow_add]; congr 1; omega
  rw [full, powers] at bal
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 257*(2^27*(q+1)) by positivity)
  calc
    (257*(2^27*(q+1))) * (part u*(∏p∈R,(p+1))) =
       (257*part u)*2^27*(q+1)*(∏p∈R,(p+1)) := by ring
    _ = (2^n*2^(shift q+1))*(3^5*257*37*31*q)*(∏p∈R,p) := bal
    _ = (257*2^n)*(2^(shift q+1)*(3^5*37*31*q))*(∏p∈R,p) := by ring
    _ = _ := by rw [(constants hq).1]; ring

/-- The literal modulus, lower bound and balance in #50486.H4 imply the normalized equation. -/
theorem raw_h4 {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (bal : (2^a+1)*2^27*(q+1)*(∏ p∈R,(p+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ p∈R,p)) :
    ∃ u n : ℕ, Odd u ∧ a = 8*u ∧ n + shift q = 8*u ∧
      part u * (∏ p∈R,(p+1)) = 2^n * pool q * (∏ p∈R,p) := by
  have hu : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have index : a = 8*(a/8) := by omega
  have bound := (constants hq).2.2
  have budget : a-shift q + shift q = a := by omega
  exact ⟨a/8,a-shift q,hu,index,budget.trans index,raw hq hu index budget bal⟩

private abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1 + 1/(p:ℚ))

private theorem monotone {S R : Finset ℕ} (sub : S ⊆ R) : mass S ≤ mass R := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0 ≤ 1/(p:ℚ) := by positivity
    linarith

private theorem mass_one (S : Finset ℕ) : 1 ≤ mass S := by
  simpa [mass] using (monotone (Finset.empty_subset S))

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀ p∈S, 0 < p)
    (eq : D*(∏p∈S,(p+1)) = N*(∏p∈S,p)) : (D:ℚ) * mass S = N := by
  have prod_pos : 0 < ∏ p∈S, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast pos p hp
  have factor : mass S * (∏p∈S,(p:ℚ)) = ∏p∈S,((p:ℚ)+1) := by
    rw [mass, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  apply mul_right_cancel₀ prod_pos.ne'
  rw [mul_assoc, factor]
  simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
    congrArg (fun x : ℕ => (x:ℚ)) eq

private theorem scalar_part {S : Finset ℕ} {u i g : ℕ} (hu : Odd u)
    (pos : ∀p∈S, 0<p) (eq : part u*(∏p∈S,(p+1)) = 2^i*g*(∏p∈S,p)) :
    ((2:ℚ)^(8*u)+1)*mass S = (2:ℚ)^i*(257*(g:ℚ)) := by
  have h := scalar pos eq
  have hpart : 257*(part u:ℚ) = (2:ℚ)^(8*u)+1 := by exact_mod_cast part_exact hu
  push_cast at h
  rw [← hpart]
  calc
    257*(part u:ℚ)*mass S = 257*((part u:ℚ)*mass S) := by ring
    _ = _ := by rw [h]; ring

/-- The phase corridor in natural numbers. It uses only the two balances,
positivity of the residual set, and the subset inclusion. -/
theorem phase {q u n d i g : ℕ} {S R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (hu : Odd u)
    (budget : n + shift q = 8*u) (pos : ∀p∈R, 0<p)
    (whole : part u * (∏p∈R,(p+1)) = 2^n * pool q * (∏p∈R,p))
    (sub : S⊆R) (hd : Odd d) (floor : 16 ≤ 8*d)
    (component : part d * (∏p∈S,(p+1)) = 2^i * g * (∏p∈S,p)) :
    2^(8*d) < 2^i*(257*g) ∧ 16*(2^i*(257*g)) < 17*2^(8*d) := by
  have whole' := scalar_part hu pos whole
  have comp' := scalar_part hd (fun p hp => pos p (sub hp)) component
  have cap : 256*(257*(pool q:ℚ)) ≤ 271*(2:ℚ)^(shift q) := by
    exact_mod_cast (constants hq).2.1
  have split : (2:ℚ)^n*(2:ℚ)^(shift q) = (2:ℚ)^(8*u) := by rw [←pow_add, budget]
  have rhs_cap : (2:ℚ)^n*(257*(pool q:ℚ)) ≤ (2:ℚ)^(8*u)*(271/256) := by
    rw [← split, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cap]
  have mass_cap : mass R ≤ 271/256 := by
    by_contra! large
    have worse := mul_lt_mul_of_pos_left large (show 0 < (2:ℚ)^(8*u) by positivity)
    nlinarith only [mass_one R, whole', rhs_cap, worse]
  have lhs : ((2:ℚ)^(8*d)+1)*1 ≤ ((2:ℚ)^(8*d)+1)*mass S :=
    mul_le_mul_of_nonneg_left (mass_one S) (by positivity)
  have rhs := mul_le_mul_of_nonneg_left ((monotone sub).trans mass_cap)
    (show 0 ≤ (2:ℚ)^(8*d)+1 by positivity)
  have large : (512:ℚ) ≤ (2:ℚ)^(8*d) := calc
    512 = (2:ℚ)^9 := by norm_num
    _ ≤ (2:ℚ)^(8*d) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have lo : (2:ℚ)^(8*d) < (2:ℚ)^i*(257*(g:ℚ)) := by linarith only [lhs,comp']
    exact_mod_cast lo
  · have hi : 16*((2:ℚ)^i*(257*(g:ℚ))) < 17*(2:ℚ)^(8*d) := by
      linarith only [rhs,comp',large]
    exact_mod_cast hi

/-- A divisor of the odd index automatically has the required parity for the corridor. -/
theorem phase_of_dvd {q u n d i g : ℕ} {S R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (hu : Odd u)
    (budget : n + shift q = 8*u) (pos : ∀p∈R, 0<p)
    (whole : part u * (∏p∈R,(p+1)) = 2^n * pool q * (∏p∈R,p))
    (sub : S⊆R) (du : d∣u) (floor : 16 ≤ 8*d)
    (component : part d * (∏p∈S,(p+1)) = 2^i * g * (∏p∈S,p)) :
    2^(8*d) < 2^i*(257*g) ∧ 16*(2^i*(257*g)) < 17*2^(8*d) := by
  obtain ⟨v,hv⟩ := du
  exact phase hq hu budget pos whole sub (Nat.odd_mul.mp (hv ▸ hu : Odd (d*v))).1 floor component

end OMA.QNormalization

/- A gap for the mass of a purely dyadic prime-factor forest excludes the
phase zero of the odd factor of 256^d+1. -/

namespace OMA.QZero
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private abbrev mass (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 + 1 / (p : ℚ))

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀ p ∈ S, 0 < p)
    (bal : D * (∏ p ∈ S, (p+1)) = N * (∏ p ∈ S, p)) : (D : ℚ) * mass S = N := by
  have nz : ((∏ p ∈ S, p : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have expand : mass S * ((∏ p ∈ S, p : ℕ) : ℚ) = ((∏ p ∈ S, (p+1) : ℕ) : ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [expand]
  exact_mod_cast bal

/-- A pure dyadic balance with mass below 257/256 has mass at most 2048/2047.
All its Mersenne leaves have size at least 8191. -/
theorem dyadic_gap {D i : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : D * (∏ p ∈ S, (p+1)) = 2^i * (∏ p ∈ S, p))
    (upper : (2 : ℚ)^i < (D : ℚ) * (257/256)) :
    (2 : ℚ)^i ≤ (D : ℚ) * (2048/2047) := by
  have dpos : (0 : ℚ) < D := by
    have zp : (0 : ℚ) < 2^i := by positivity
    linarith
  have scale : (D : ℚ) * mass S = (2 : ℚ)^i := by
    simpa using scalar (fun p hp => (pr p hp).1.pos) bal
  have small : mass S < 257/256 :=
    (mul_lt_mul_iff_of_pos_left dpos).mp (scale ▸ upper)
  have large : ∀ p ∈ S, 256 < p := by
    intro p hp
    by_contra! le
    have ss : ({p} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hp
    have incl : mass {p} ≤ mass S := by
      apply prod_le_prod_of_subset_of_one_le ss
      · intro t _; positivity
      · intro t _ _
        have ht : (0 : ℚ) ≤ 1 / (t : ℚ) := by positivity
        linarith
    have pos : (0 : ℚ) < p := by exact_mod_cast (pr p hp).1.pos
    have inv := one_div_le_one_div_of_le pos (show (p : ℚ) ≤ 256 by exact_mod_cast le)
    simp only [mass, prod_singleton] at incl
    linarith only [small,incl,inv]
  let β (p : ℕ) : ℚ := if p ≤ 256 then 1 else ((p : ℚ)+1)/((p : ℚ)-1)
  have onS : ∀ p ∈ S, β p = ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    simp only [β,if_neg (Nat.not_le.mpr (large p hp))]
  have supplier : ∀ c : ℕ, c.Prime → c ∣ 2^i → c ∈ ({2} : Finset ℕ) := by
    intro c cp dvd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp
      (cp.dvd_of_dvd_pow dvd))
  have global : (2^0+1) * D * (∏ p ∈ S, (p+1)) =
      2^(0+1) * 2^i * (∏ p ∈ S,p) := by
    norm_num
    linear_combination 2 * bal
  obtain ⟨L, sub, leaves, bound⟩ := master_gen pr supplier (by positivity) global β
    (fun p hp => by rw [onS p hp]; exact ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ c hc _ _ ne => False.elim (ne (onS c hc)))
  have powers : ∀ q ∈ L, ∃ k, q+1 = 2^k := by
    intro q hq
    apply two_pow_of_no_odd_prime
    intro c cp c2 dvd
    exact c2 (mem_singleton.mp (leaves q hq c cp c2 dvd))
  have cap := mersenne_bound β L (fun q h => (pr q (sub h)).1) powers
    (fun q hq => by
      rw [onS q (sub hq)]
      have q2 : (2 : ℚ) ≤ q := by exact_mod_cast (pr q (sub hq)).1.two_le
      exact ⟨div_pos (by linarith) (by linarith),le_rfl⟩)
    (by norm_num [β])
  have limit : (∏ q ∈ L, β q) ≤ 2048/2047 := by simpa [β] using cap
  have positive : (0 : ℚ) < 2^i := by positivity
  have ratio : (1 : ℚ) ≤ ((D : ℚ) / 2^i) * (∏ q ∈ L, β q) := by
    push_cast at bound
    norm_num at bound
    linarith only [bound]
  have val : ((2 : ℚ)^i) ≤ (D : ℚ) * (∏ q ∈ L, β q) := by
    rw [div_mul_eq_mul_div] at ratio
    simpa using (le_div_iff₀ positive).mp ratio
  exact val.trans (mul_le_mul_of_nonneg_left limit dpos.le)

/-- The odd factor of 256^d+1 remaining after removing 257 cannot by itself
supply a dyadic component of phase 8d−8. -/
theorem no_pure_part {d i : ℕ} {S : Finset ℕ}
    (odd : Odd d) (d2 : 2 ≤ d) (idx : i+8 = 8*d)
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (bal : ((256^d+1)/257) * (∏ p ∈ S, (p+1)) = 2^i * (∏ p ∈ S, p)) : False := by
  let D := (256^d+1)/257
  have dvd : 257 ∣ 256^d+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 256 1
  have product : 257*D = 256^d+1 := Nat.mul_div_cancel' dvd
  have shift : 256^d = 256*2^i := by
    calc 256^d = ((2:ℕ)^8)^d := rfl
         _ = 2^(8*d) := (pow_mul ..).symm
         _ = 2^(i+8) := by rw [idx]
         _ = 256*2^i := by rw [pow_add]; ring
  have align : 257*(D : ℚ) = 256*(2:ℚ)^i+1 := by
    exact_mod_cast product.trans (congrArg (·+1) shift)
  have top : (2:ℚ)^i < (D:ℚ)*(257/256) := by linarith only [align]
  have cap := dyadic_gap pr bal top
  change (2:ℚ)^i ≤ (D:ℚ)*(2048/2047) at cap
  have hi : 8 ≤ i := by omega
  have minimum : (256:ℚ) ≤ 2^i := (by norm_num : (256:ℚ) ≤ 2^8).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hi)
  linarith only [cap,align,minimum]

end OMA.QZero

namespace OMA.ElevenDivisorPhase

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => subproducts ps ++ (subproducts ps).map (p * ·)

private theorem mem_subproducts (ps : List ℕ) {g : ℕ}
    (primes : ∀ p ∈ ps, p.Prime) (divides : g ∣ ps.prod) :
    g ∈ subproducts ps := by
  induction ps generalizing g with
  | nil =>
    have eg : g = 1 := Nat.dvd_one.mp (by simpa using divides)
    simp [subproducts, eg]
  | cons p ps ih =>
    obtain ⟨a, k, ap, kp, eg⟩ := exists_dvd_and_dvd_of_dvd_mul
      (show g ∣ p * ps.prod by simpa using divides)
    have mem := ih (fun t ht => primes t (by simp [ht])) kp
    rcases (Nat.dvd_prime (primes p (by simp))).mp ap with e | e
    · simp [subproducts, eg, e, mem]
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨k, mem, by simp [eg, e]⟩

private def near (g : ℕ) : Prop :=
  16 * (257 * g) < 17 * 2^(Nat.log 2 (257 * g))

private def ends (G b g : ℕ) : Prop :=
  (g = 1 ∧ Nat.log 2 (257 * g) = 8) ∨ (g = G ∧ Nat.log 2 (257 * g) = b)

private theorem endpoints {g G b : ℕ}
    (scale : (G = 4366629 ∧ b = 30) ∨ (G = 547119 ∧ b = 27) ∨
      (G = 548451 ∧ b = 27))
    (divides : g ∣ G) (h : near g) : ends G b g := by
  rcases scale with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let ps : List ℕ := [3, 3, 3, 3, 31, 37, 47]
    have mem := mem_subproducts ps (by decide +kernel) (g := g) (by exact divides)
    have table : ∀ x ∈ subproducts ps, near x → ends 4366629 30 x := by
      unfold near ends
      decide +kernel
    exact table g mem h
  · let ps : List ℕ := [3, 3, 31, 37, 53]
    have mem := mem_subproducts ps (by decide +kernel) (g := g) (by exact divides)
    have table : ∀ x ∈ subproducts ps, near x → ends 547119 27 x := by
      unfold near ends
      decide +kernel
    exact table g mem h
  · let ps : List ℕ := [3, 3, 3, 3, 3, 37, 61]
    have mem := mem_subproducts ps (by decide +kernel) (g := g) (by exact divides)
    have table : ∀ x ∈ subproducts ps, near x → ends 548451 27 x := by
      unfold near ends
      decide +kernel
    exact table g mem h

/-- A divisor can fill the allowed binary interval only at one of the two ends. -/
theorem bill {t i g G b : ℕ}
    (scale : (G = 4366629 ∧ b = 30) ∨ (G = 547119 ∧ b = 27) ∨
      (G = 548451 ∧ b = 27))
    (divides : g ∣ G)
    (lo : 2^t < 2^i * (257 * g))
    (hi : 16 * (2^i * (257 * g)) < 17 * 2^t) :
    (g = 1 ∧ i + 8 = t) ∨ (g = G ∧ i + b = t) := by
  have pos : 0 < 257 * g := by
    by_contra! z
    have eq : 257 * g = 0 := by omega
    simp [eq] at lo
  let d := Nat.log 2 (257 * g)
  have low : 2^d ≤ 257 * g := Nat.pow_log_le_self 2 pos.ne'
  have high : 257 * g < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lower : 2^(i+d) ≤ 2^i * (257 * g) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ low
  have upper : 2^i * (257 * g) < 2^(i+d+1) := by
    rw [Nat.add_assoc, pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by positivity)
  have lt1 : i + d < t + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  have lt2 : t < i + d + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    omega
  have eq : t = i + d := by omega
  rw [eq, pow_add] at hi
  have localBound : near g := by
    change 16 * (257 * g) < 17 * 2^d
    apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi
  rcases endpoints scale divides localBound with ⟨eg, ed⟩ | ⟨eg, ed⟩
  · change d = 8 at ed
    exact Or.inl ⟨eg, by omega⟩
  · change d = b at ed
    exact Or.inr ⟨eg, by omega⟩

end OMA.ElevenDivisorPhase

/- Allocation of all three odd coefficients in the branch containing 37 and 31. -/

open Finset

namespace OMA.ElevenQIndices

private theorem pool_scale {q : ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ)) :
    (QNormalization.pool q = 4366629 ∧ QNormalization.shift q = 30) ∨
    (QNormalization.pool q = 547119 ∧ QNormalization.shift q = 27) ∨
    (QNormalization.pool q = 548451 ∧ QNormalization.shift q = 27) := by
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

/-- Every nontrivial index divisor takes the entire odd coefficient. -/
theorem full {q u n : ℕ} {R : Finset ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ))
    (hu : Odd u) (shift : n + QNormalization.shift q = 8*u)
    (pr : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (whole : QIndex.part u * (∏ p ∈ R,(p+1)) = 2^n * QNormalization.pool q * (∏ p ∈ R,p)) :
    QIndex.Full (u := u) R (QNormalization.pool q) (QNormalization.shift q) := by
  intro d i g S d2 du sub dg component
  obtain ⟨lo, hi⟩ := QNormalization.phase_of_dvd hq hu shift
    (fun p m => (pr p m).1.pos) whole sub du (by omega) component
  rcases ElevenDivisorPhase.bill (pool_scale hq) dg lo hi with ⟨rfl, idx⟩ | rem
  · have odd : Odd d := by
      obtain ⟨v, eq⟩ := du
      exact (Nat.odd_mul.mp (eq ▸ hu : Odd (d*v))).1
    exact (QZero.no_pure_part odd d2 idx (fun p m => pr p (sub m))
      (by simpa only [QIndex.part, mul_one] using component)).elim
  · exact rem

/-- The original large-exponent problem admits just a prime index or a large prime square. -/
theorem raw_shape {a q : ℕ} {R : Finset ℕ} (hq : q ∈ ({47,53,61} : Finset ℕ))
    (h8 : a % 16 = 8) (ha : 262 ≤ a) (no88 : a % 176 ≠ 88)
    (pr : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : (2^a+1)*2^27*(q+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ r ∈ R,r)) :
    (∃ p : ℕ, p.Prime ∧ a = 8*p) ∨
    ∃ p : ℕ, p.Prime ∧ 1024 ≤ p ∧ a = 8*p^2 ∧ p%3 = 2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1 ∈ R ∧ (2^(8*p+1)-1).Prime := by
  obtain ⟨u,n,hu,au,shift,whole⟩ := QNormalization.raw_h4 hq h8 ha bal
  have small : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p m => ⟨(pr p m).1,(pr p m).2.1⟩
  have oddG : Odd (QNormalization.pool q) := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have large : 1 < QNormalization.pool q := by
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> decide
  have allocation : QIndex.Full (u := u) R (QNormalization.pool q) (QNormalization.shift q) :=
    full hq hu shift small whole
  have index : a/8 = u := by omega
  apply QIndex.classify_large_square (G := QNormalization.pool q)
    (b := QNormalization.shift q) (n := n) (by omega) h8 no88 (shift.trans au.symm)
    oddG large pr
  · rwa [index]
  · rwa [index]

end OMA.ElevenQIndices

/- Orders and least possible ordinary seed primes in the three branches of #50486.H4. -/
namespace OMA.Eleven37Terminal
open Finset

/-- Every prime factor of the seed has order sixteen times a divisor of the odd
part of the index. The supplementary law for two doubles the congruence. -/
private theorem dyadic_class {a q : ℕ} (ha : a%16=8) (hq : q.Prime) (hs : q∣2^a+1) :
    ∃ d, d ∣ a/8 ∧ orderOf (2 : ZMod q) = 16*d ∧ 32*d ∣ q-1 ∧
      (d=1 → q=257) := by
  have apos : 0 < a := by omega
  have nd : ¬q ∣ 2 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self 2 apos.ne'))).mp hs)
  have : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q) ≠ 0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) nd)
  have neg : (2:ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have nondiv : ¬ orderOf (2:ZMod q) ∣ a := by
    intro h
    have he := (orderOf_dvd_iff_pow_eq_one.mp h).symm.trans neg
    apply nz
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) he
         _ = 0 := by ring
  have dbl : orderOf (2:ZMod q) ∣ 2*a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 a, pow_mul, neg]
    norm_num
  obtain ⟨k,hk⟩ := dbl
  have kpos : 0 < k := by
    by_contra! z
    have zk : k=0 := by omega
    simp [zk] at hk
    omega
  have kodd : Odd k := by
    rw [Nat.odd_iff]
    by_contra he
    have ke : k = 2*(k/2) := by omega
    apply nondiv
    refine ⟨k/2,?_⟩
    have heq : 2*a = 2*(orderOf (2:ZMod q)*(k/2)) := by
      calc 2*a = orderOf (2:ZMod q)*k := hk
           _ = orderOf (2:ZMod q)*(2*(k/2)) := congrArg (_*·) ke
           _ = _ := by ring
    omega
  have cop : k.Coprime 16 := by
    exact kodd.coprime_two_right.pow_right 4
  have decomp : 2*a = 16*(a/8) := by omega
  have kd : k ∣ a/8 := cop.dvd_of_dvd_mul_left (by
    rw [← decomp,hk]
    exact dvd_mul_left _ _)
  obtain ⟨d,dt⟩ := kd
  have ddiv : d ∣ a/8 := ⟨k,dt.trans (Nat.mul_comm _ _)⟩
  have ord : orderOf (2:ZMod q) = 16*d := by
    apply Nat.eq_of_mul_eq_mul_right kpos
    calc orderOf (2:ZMod q)*k = 2*a := hk.symm
         _ = 16*(a/8) := decomp
         _ = (16*d)*k := by rw [dt]; ring
  have gdvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at gdvd
  have qpos := hq.pos
  have mod16 : q%16=1 := by
    have dvd16 : 16 ∣ q-1 := (dvd_mul_right _ _).trans gdvd
    omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (fun e => nd (e ▸ dvd_rfl))).mpr
    (Or.inl (by omega : q%8=1))
  have bnz : b ≠ 0 := by rintro rfl; simp at hb; exact nz hb
  have bf := ZMod.pow_card_sub_one_eq_one bnz
  have half : 2*((q-1)/2) = q-1 := by omega
  have hdbl : orderOf (2:ZMod q) ∣ (q-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hb, ← sq, ← pow_mul, half]
    exact bf
  rw [ord] at hdbl
  refine ⟨d,ddiv,ord,?_,?_⟩
  · obtain ⟨w,hw⟩ := hdbl
    exact ⟨w,by calc q-1 = 2*((q-1)/2) := half.symm
                     _ = 32*d*w := by rw [hw]; ring⟩
  · rintro rfl
    simp only [mul_one] at ord
    have hred := pow_mod_orderOf (2:ZMod q) a
    rw [ord,ha,neg] at hred
    have h257 : q ∣ 257 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc ((257 : ℕ):ZMod q) = 2^8+1 := by norm_num
           _ = -1+1 := congrArg (·+1) hred
           _ = 0 := by ring
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp h257).resolve_left hq.ne_one
/-- The complement of the sixteen exceptions in the registered sieve of #50486.H4. -/
abbrev H4Sieve (a : ℕ) : Prop :=
  ∀ d : ℕ, 1≤d → d≤400 →
    d∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) → a%(2*d)≠d

/-- An eligible p or p² index gives an ordinary prime of exact order 16p or 16p².
Two is a square modulo r, so twice its order divides r−1. -/
theorem order_cases {a u p r : ℕ} (ha : a=8*u) (shape : u=p ∨ u=p^2)
    (prime : p.Prime) (odd : Odd p) (rp : r.Prime) (ordinary : r≠257) (seed : r∣2^a+1) :
    ∃ d : ℕ, (d=p ∨ (u=p^2 ∧ d=p^2)) ∧ orderOf (2:ZMod r)=16*d ∧ 32*d∣r-1 := by
  have ou : Odd u := shape.elim (fun e => e ▸ odd) (fun e => e ▸ odd.pow)
  obtain ⟨k,hk⟩ := ou
  have a8 : a%16=8 := by omega
  obtain ⟨d,du,ord,dvd,first⟩ := dyadic_class a8 rp seed
  have reindex : a/8=u := by omega
  rw [reindex] at du
  have nontrivial : d≠1 := fun h => ordinary (first h)
  refine ⟨d,?_,ord,dvd⟩
  rcases shape with e|e
  · exact Or.inl (((Nat.dvd_prime prime).mp (e ▸ du)).resolve_left nontrivial)
  · obtain ⟨j,cap,dj⟩ := (Nat.dvd_prime_pow prime).mp (show d∣p^2 by simpa only [e] using du)
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact (nontrivial (by simpa only [pow_zero] using dj)).elim
    · exact Or.inl (by simpa only [pow_one] using dj)
    · exact Or.inr ⟨e,dj⟩

private theorem divided_index {d m : ℕ} (h : 32*d∣m) : 2*d∣m/16 := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  rw [hk,show 32*d*k=(2*d*k)*16 by ring,Nat.mul_div_cancel _ (by decide : 0<16)]

/-- Uniform census interface, with the doubled congruence and its divided form. -/
theorem raw_terminal {a u p r : ℕ} (ha : a=8*u) (shape : u=p ∨ u=p^2)
    (prime : p.Prime) (odd : Odd p) (rp : r.Prime) (ordinary : r≠257) (seed : r∣2^a+1) :
    32*p∣r-1 ∧ 2*p∣(r-1)/16 ∧ 32*p+1≤r ∧
    (orderOf (2:ZMod r)=16*p ∨
      (u=p^2 ∧ orderOf (2:ZMod r)=16*p^2 ∧ 32*p^2∣r-1 ∧ 2*p^2∣(r-1)/16)) := by
  obtain ⟨d,cases,ord,dv⟩ := order_cases ha shape prime odd rp ordinary seed
  have pd : p∣d := cases.elim (fun e => e ▸ dvd_rfl) (fun h => h.2 ▸ dvd_pow_self p (by decide : (2:ℕ)≠0))
  have all := (Nat.mul_dvd_mul_left 32 pd).trans dv
  have rp2 := rp.two_le
  have floor := Nat.le_of_dvd (by omega : 0<r-1) all
  refine ⟨all,divided_index all,by omega,?_⟩
  rcases cases with rfl|⟨e,rfl⟩
  · exact Or.inl ord
  · exact Or.inr ⟨e,ord,dv,divided_index dv⟩

private theorem first_seed_of_order {p r : ℕ} (prime : p.Prime) (odd : Odd p)
    (seed : r∣2^(8*p^2)+1) (ord : orderOf (2:ZMod r)=16*p) : r∣2^(8*p)+1 := by
  obtain ⟨k,hk⟩ := odd
  have shift : 8*p^2=8*p+(16*p)*k := calc
    8*p^2=(8*p)*p := by ring
    _=(8*p)*(2*k+1) := congrArg ((8*p)*·) hk
    _=_ := by ring
  have ppos := prime.pos
  have rem : (8*p^2)%(16*p)=8*p := by
    rw [shift,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 8*p<16*p)]
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at z
  have reduce := pow_mod_orderOf (2:ZMod r) (8*p^2)
  rw [ord,rem] at reduce
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rwa [reduce]

/-- An odd multiple of 8p fails the raw sieve for every odd prime below 53. -/
theorem sieve_prime_floor {a p t : ℕ} (prime : p.Prime) (odd : Odd p)
    (ht : Odd t) (ha : a=(8*p)*t) (sieve : H4Sieve a) : 53≤p := by
  obtain ⟨k,hk⟩ := ht
  have p2 : p≠2 := fun h => (by decide : ¬Odd 2) (h ▸ odd)
  have pmin := prime.two_le
  have pos : 0<8*p := by omega
  have rem : a%(2*(8*p))=8*p := by
    have eq : a=8*p+(2*(8*p))*k := by rw [ha,hk]; ring
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 8*p<2*(8*p))]
  by_contra! low
  have gap : ∀ v : Fin 53, v.val.Prime → v.val≤47 := by decide +kernel
  have cap : p≤47 := gap ⟨p,low⟩ prime
  apply sieve (8*p) (by omega) (by omega) _ rem
  intro mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  omega

theorem sieved_terminal {a u p r : ℕ} (ha : a=8*u) (shape : u=p ∨ u=p^2)
    (prime : p.Prime) (odd : Odd p) (sieve : H4Sieve a)
    (rp : r.Prime) (ordinary : r≠257) (seed : r∣2^a+1) :
    53≤p ∧ 1697≤r ∧ 32*p∣r-1 ∧ 2*p∣(r-1)/16 := by
  have lb : 53≤p := by
    rcases shape with e|e
    · apply sieve_prime_floor prime odd (show Odd 1 by decide) _ sieve
      simpa only [mul_one,e] using ha
    · apply sieve_prime_floor prime odd odd _ sieve
      rw [ha,e]; ring
  obtain ⟨div,small,high,_⟩ := raw_terminal ha shape prime odd rp ordinary seed
  exact ⟨lb,by omega,div,small⟩

private theorem sieve_of_fin {a : ℕ}
    (h : ∀d : Fin 401, 1≤d.val →
      d.val∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) →
      a%(2*d.val)≠d.val) : H4Sieve a := by
  intro d pos small exc
  exact h ⟨d,by omega⟩ pos exc

end OMA.Eleven37Terminal

/- Exponent and prime-divisor restrictions from the three original product equations. -/

open Finset

namespace OMA.ElevenQIndices

theorem classification {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (sieve : Eleven37Terminal.H4Sieve a)
    (pr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 3)
    (bal : (2^a+1)*2^27*(q+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ r ∈ R, r)) :
    ∃ p : ℕ, p.Prime ∧ 53 ≤ p ∧
      (a = 8*p ∨
      (a = 8*p^2 ∧ 1024 ≤ p ∧ p%3 = 2 ∧ (8*p+1).Prime ∧
        2^(8*p+1)-1 ∈ R ∧ (2^(8*p+1)-1).Prime)) ∧
      (∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r = 257 ∨ 32*p ∣ r-1) := by
  have no88 : a % 176 ≠ 88 := sieve 88 (by decide) (by decide) (by decide)
  obtain ⟨p,pp,eq⟩ | ⟨p,pp,high,eq,res,index,mem,prime⟩ := raw_shape hq h8 ha no88 pr bal
  · have odd : Odd p := pp.odd_of_ne_two (by rintro rfl; norm_num at eq; omega)
    have floor := Eleven37Terminal.sieve_prime_floor pp odd (show Odd 1 by decide)
      (by simpa only [mul_one] using eq) sieve
    refine ⟨p, pp, floor, Or.inl eq, ?_⟩
    intro r rp dv
    by_cases first : r = 257
    · exact Or.inl first
    · exact Or.inr (Eleven37Terminal.raw_terminal eq (Or.inl rfl) pp odd rp first dv).1
  · have odd : Odd p := pp.odd_of_ne_two (by omega)
    refine ⟨p, pp, by omega, Or.inr ⟨eq,high,res,index,mem,prime⟩, ?_⟩
    intro r rp dv
    by_cases first : r = 257
    · exact Or.inl first
    · exact Or.inr (Eleven37Terminal.raw_terminal eq (Or.inr rfl) pp odd rp first dv).1

end OMA.ElevenQIndices

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H3 := by
  intro a R h8 ha sieve pr bal
  exact OMA.ElevenQIndices.classification (q := 47) (by decide) h8 ha sieve
    (fun r hr => ⟨(pr r hr).2.1, (pr r hr).2.2.1, by have := (pr r hr).1; omega⟩) bal
