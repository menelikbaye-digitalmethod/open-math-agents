import OMAReductions.R_oeis_a064708_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A putative diagonal run forces five ordinary primes. Four of them form two
twin-prime pairs. The valuation at 3 excludes higher prime powers, and sieving
the five forms modulo 11 and 61 raises the exponent restriction to 1 modulo 60.
The remaining two repunit cofactors are coprime to the stripped 5 and 7. -/

namespace OMA.R_oeis_a064708_R1_H1_R1_H2_R1

/-- A proper prime power close in size to 6ᵃ cannot lie one unit from a
multiple of 3^(a−1). -/
def H1 : Prop := ∀ a y l : ℕ, 13 ≤ a → 1 < y → l.Prime → y^l ≤ 6^a+1 →
    ¬ (3^(a-1) ∣ y^l-1 ∨ 3^(a-1) ∣ y^l+1)

/-- Once five explicitly prescribed numbers are prime and the initial offset
has two distinct prime factors, the two complementary divisors cannot both be
prime powers. -/
def H2 : Prop := ∀ a : ℕ, 13 ≤ a → a % 60 = 1 → a.Prime →
    let t := 6^(a-2)
    let N := 6^a
    (9*t-1).Prime → (12*t-1).Prime → (18*t-1).Prime →
    (18*t+1).Prime → (12*t+1).Prime → (N-5).primeFactors.card = 2 →
    ¬ (IsPrimePow ((N-1)/5) ∧ IsPrimePow ((N+1)/7))

lemma growth {a : ℕ} (h : 13≤a) : 6^a+1 < (3^(a-2)-1)^2 := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 6 n,show n+1-2=n-2+1 by omega,pow_succ 3 (n-2)]
    have one : 1≤3^(n-2) := Nat.one_le_pow _ _ (by decide)
    have eq : 3^(n-2)-1+1=3^(n-2) := Nat.sub_add_cancel one
    have eq2 : 3^(n-2)*3-1+1=3^(n-2)*3 := Nat.sub_add_cancel (by omega)
    have e3 : 3^(n-2)*3-1=3*(3^(n-2)-1)+2 := by omega
    rw [e3]
    nlinarith [Nat.zero_le ((3^(n-2)-1)^2)]

lemma adjacent_power {a y l : ℕ} (ha : 13≤a) (hy : 1<y) (pr : l.Prime)
    (bound : y^l≤6^a+1)
    (adj : 3^(a-1) ∣ y^l-1 ∨ 3^(a-1) ∣ y^l+1) : False := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have three : 3∣3^(a-1) := dvd_pow_self 3 (by omega)
  have ypos : 0<y^l := by positivity
  have not3 : ¬3∣y := by
    intro d
    have e := d.trans (dvd_pow_self y pr.ne_zero)
    rcases adj with j|j <;> have := three.trans j <;> omega
  have ys : y^2=(y-1)*(y+1)+1 := by
    have h : y-1+1=y := Nat.sub_add_cancel (by omega)
    nlinarith
  have near : 3∣y-1 ∨ 3∣y+1 := by omega
  have dys : 3∣y^2-1 := by
    rw [ys,Nat.add_sub_cancel]
    rcases near with lo|hi
    · exact dvd_mul_of_dvd_left lo _
    · exact dvd_mul_of_dvd_right hi _
  have zn : ¬3∣y^2 := fun h=>not3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  have yge := Nat.pow_le_pow_right (show 1≤y by omega) (show 2≤l from pr.two_le)
  have yspos : 1<y^2 := one_lt_pow' hy (by decide)
  have v := padicValNat.pow_sub_pow (p:=3) (by decide : Odd 3) (y:=1) yspos dys zn pr.ne_zero
  simp only [one_pow] at v
  have fact : (y^2)^l-1=(y^l-1)*(y^l+1) := by
    rw [←pow_mul,mul_comm 2 l,pow_mul]
    simpa only [one_pow,mul_comm] using Nat.pow_two_sub_pow_two (y^l) 1
  have dv : 3^(a-1) ∣ (y^2)^l-1 := by
    rw [fact]
    rcases adj with lo|hi
    · exact dvd_mul_of_dvd_left lo _
    · exact dvd_mul_of_dvd_right hi _
  have pos : 1<(y^2)^l := one_lt_pow' yspos pr.ne_zero
  have low := (padicValNat_dvd_iff_le (show (y^2)^l-1≠0 by omega)).mp dv
  have vl : padicValNat 3 l≤1 := by
    by_cases eq : l=3
    · subst l
      simp
    · rw [padicValNat.eq_zero_of_not_dvd (fun h=>eq ((Nat.prime_dvd_prime_iff_eq (by decide) pr).mp h).symm)]
      omega
  rw [v,ys,Nat.add_sub_cancel,padicValNat.mul (by omega) (by omega)] at low
  have gap {x : ℕ} (xp : 0<x) (cap : x≤y+1) (val : a-2≤padicValNat 3 x) : False := by
    have lower := Nat.le_of_dvd xp ((padicValNat_dvd_iff_le xp.ne').mpr val)
    have y2 := Nat.pow_le_pow_left (show 3^(a-2)-1≤y by omega) 2
    have g := growth ha
    omega
  rcases near with lo|hi
  · have k := padicValNat.eq_zero_of_not_dvd (p:=3) (n:=y+1) (by omega)
    exact gap (x:=y-1) (by omega) (by omega) (by omega)
  · have k := padicValNat.eq_zero_of_not_dvd (p:=3) (n:=y-1) (by omega)
    exact gap (x:=y+1) (by omega) (by omega) (by omega)

lemma strip (no_powers : H1) {a m k : ℕ} (ha : 13≤a) (cap : m≤6^a+1) (cop : k.Coprime m)
    (primek : k.primeFactors.card=1) (card : (k*m).primeFactors.card=2)
    (adj : 3^(a-1)∣m-1 ∨ 3^(a-1)∣m+1) : m.Prime := by
  rw [cop.primeFactors_mul,Finset.card_union_of_disjoint cop.disjoint_primeFactors,primek] at card
  have power := isPrimePow_iff_card_primeFactors_eq_one.mpr (show m.primeFactors.card=1 by omega)
  obtain ⟨q,e,qprime,ep,qe⟩ := (isPrimePow_nat_iff m).mp power
  by_cases single : e=1
  · rw [←qe,single,pow_one]
    exact qprime 
  · obtain ⟨l,lp,u,eu⟩ := Nat.exists_prime_and_dvd single
    have up : 0<u := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      simp [eu] at ep
    have m_eq : (q^u)^l=m := by rw [←pow_mul,mul_comm u l,←eu,qe]
    exact (no_powers a _ l ha (one_lt_pow' qprime.one_lt up.ne') lp (m_eq ▸ cap) (m_eq ▸ adj)).elim

theorem five_primes (no_powers : H1) {a : ℕ} (ha : 13≤a)
    (all : ∀ i < 9, (2^a*3^a-5+i).primeFactors.card=2) :
    let t := 6^(a-2)
    (9*t-1).Prime ∧ (12*t-1).Prime ∧ (18*t-1).Prime ∧ (18*t+1).Prime ∧ (12*t+1).Prime := by
  let t := 6^(a-2)
  have mul : 6^a=36*t := by
    change 6^a=36*6^(a-2)
    conv_lhs => rw [show a=2+(a-2) by omega,pow_add]
    rfl
  have pos : 0<t := by dsimp [t]; positivity
  have evenT : 2∣t := (by decide : 2∣6).trans (dvd_pow_self 6 (by omega))
  have threeT : 3∣t := (by decide : 3∣6).trans (dvd_pow_self 6 (by omega))
  have tri : 3^(a-1)∣3*t := by
    rw [show a-1=(a-2)+1 by omega,pow_succ']
    exact Nat.mul_dvd_mul_left 3 (pow_dvd_pow_of_dvd (by decide : 3∣6) _)
  have tri_mul (u : ℕ) : 3^(a-1)∣(u*3)*t :=
    tri.trans ⟨u,by ring⟩
  have card {k m i : ℕ} (hi : i<9) (eq : k*m=36*t-5+i) : (k*m).primeFactors.card=2 := by
    rw [eq,←mul,show (6:ℕ)^a=2^a*3^a by rw [←mul_pow];rfl]
    exact all i hi
  have two {z : ℕ} (odd : ¬2∣z) : Nat.Coprime 2 z := (Nat.prime_two.coprime_iff_not_dvd).mpr odd
  have three {z : ℕ} (nondiv : ¬3∣z) : Nat.Coprime 3 z := ((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr nondiv
  have card2 := Finset.card_singleton 2
  have card3 := Finset.card_singleton 3
  have f2 : (2:ℕ).primeFactors.card=1 := by rw [Nat.prime_two.primeFactors]; exact card2
  have f3 : (3:ℕ).primeFactors.card=1 := by rw [Nat.prime_three.primeFactors]; exact card3
  have f4 : (4:ℕ).primeFactors.card=1 := by rw [show 4=2^2 by decide,Nat.primeFactors_pow 2 (by decide : (2:ℕ)≠0)]; exact f2
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply strip no_powers (k:=4) ha (by rw [mul]; omega) ((two (z:=(9*t-1)) (by omega)).pow_left 2) f4 (card (i:=1) (by decide) (by omega))
    right
    convert tri_mul 3 using 1; omega
  · apply strip no_powers (k:=3) ha (by rw [mul]; omega) (three (by omega)) f3 (card (i:=2) (by decide) (by omega))
    right
    convert tri_mul 4 using 1; omega
  · apply strip no_powers (k:=2) ha (by rw [mul]; omega) (two (by omega)) f2 (card (i:=3) (by decide) (by omega))
    right
    convert tri_mul 6 using 1; omega
  · apply strip no_powers (k:=2) ha (by rw [mul]; omega) (two (by omega)) f2 (card (i:=7) (by decide) (by omega))
    left
    convert tri_mul 6 using 1; omega
  · apply strip no_powers (k:=3) ha (by rw [mul]; omega) (three (by omega)) f3 (card (i:=8) (by decide) (by omega))
    left
    convert tri_mul 4 using 1; omega

lemma period {n : ℕ} (z : ZMod n) {k : ℕ} (h : z^k=1) (a : ℕ) : z^a=z^(a%k) := by
  conv_lhs => rw [←Nat.mod_add_div a k,pow_add,pow_mul,h,one_pow,mul_one]

lemma outside {a : ℕ} (ha : 13≤a) (pa : a.Prime) :
    let N := 6^a
    5*((N-1)/5)=N-1 ∧ Nat.Coprime 5 ((N-1)/5) ∧
    7*((N+1)/7)=N+1 ∧ Nat.Coprime 7 ((N+1)/7) := by
  dsimp only
  have pn : 0<(6:ℕ)^a := by positivity
  have d5 : 5∣6^a-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub pn,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,show (6:ZMod 5)=1 by decide,one_pow,sub_self]
  have d7 : 7∣6^a+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,show (6:ZMod 7)= -1 by decide,
        (pa.odd_of_ne_two (by omega)).neg_one_pow,neg_add_cancel]
  have e5 := Nat.mul_div_cancel' d5
  have e7 := Nat.mul_div_cancel' d7
  refine ⟨e5,Nat.prime_five.coprime_iff_not_dvd.mpr ?_,e7,(by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr ?_⟩
  · intro h
    have dd : 25∣6^a-1 := e5 ▸ Nat.mul_dvd_mul_left 5 h
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dd
    rw [Nat.cast_sub pn,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at eq
    rw [period 6 (by decide : (6:ZMod 25)^5=1) a] at eq
    have tab : ∀ i : Fin 5, (6:ZMod 25)^i.val=1 → i.val=0 := by decide
    have dv := Nat.dvd_of_mod_eq_zero (tab ⟨a%5,Nat.mod_lt _ (by decide)⟩ eq)
    exact (by omega : 5≠a) ((Nat.prime_dvd_prime_iff_eq Nat.prime_five pa).mp dv)
  · intro h
    have dd : 49∣6^a+1 := e7 ▸ Nat.mul_dvd_mul_left 7 h
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dd
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at eq
    have unit : (36 : ZMod 49)^a=1 := by
      rw [show (36:ZMod 49)=6^2 by decide,←pow_mul,mul_comm 2 a,pow_mul,
        eq_neg_of_add_eq_zero_left eq]
      norm_num
    rw [period 36 (by decide : (36:ZMod 49)^7=1) a] at unit
    have tab : ∀i : Fin 7, (36:ZMod 49)^i.val=1 → i.val=0 := by decide
    have dv := Nat.dvd_of_mod_eq_zero (tab ⟨a%7,Nat.mod_lt _ (by decide)⟩ unit)
    exact (by omega : 7≠a) ((Nat.prime_dvd_prime_iff_eq (by decide) pa).mp dv)

lemma edge_support {m k : ℕ} (kp : k.Prime) (cop : Nat.Coprime k m) :
    (k*m).primeFactors.card=2 ↔ IsPrimePow m := by
  rw [cop.primeFactors_mul,Finset.card_union_of_disjoint cop.disjoint_primeFactors,
    kp.primeFactors,Finset.card_singleton,isPrimePow_iff_card_primeFactors_eq_one]
  omega

lemma no_root {t q : ℕ} (tpos : 100<t) (qp : q.Prime) (small : q≤100)
    (primes : (9*t-1).Prime ∧ (12*t-1).Prime ∧ (18*t-1).Prime ∧ (18*t+1).Prime ∧ (12*t+1).Prime) :
    let x := (t:ZMod q)
    (9*x-1)*(12*x-1)*(18*x-1)*(18*x+1)*(12*x+1)≠0 := by
  have : Fact q.Prime := ⟨qp⟩
  have ok {m : ℕ} (h : m.Prime) (gt : q < m) : (m:ZMod q)≠0 := by
    intro eq
    exact gt.ne ((Nat.prime_dvd_prime_iff_eq qp h).mp ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  obtain ⟨h1,h2,h3,h4,h5⟩ := primes
  have all := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ok h1 (by omega))
    (ok h2 (by omega))) (ok h3 (by omega))) (ok h4 (by omega))) (ok h5 (by omega))
  simpa only [Nat.cast_sub (show 1≤9*t by omega),Nat.cast_sub (show 1≤12*t by omega),
    Nat.cast_sub (show 1≤18*t by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using all

lemma residue60 {a : ℕ} (ha : 13≤a) (cong : a%12=1) (pa : a.Prime)
    (primes : let t:=6^(a-2); (9*t-1).Prime ∧ (12*t-1).Prime ∧ (18*t-1).Prime ∧ (18*t+1).Prime ∧ (12*t+1).Prime) :
    a%60=1 := by
  let s : Fin 60 := ⟨(a-2)%60,Nat.mod_lt _ (by decide)⟩
  have bound : 100<6^(a-2) := (show 100<6^3 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have eleven := no_root bound (by decide : Nat.Prime 11) (by decide) primes
  have sixty := no_root bound (by decide : Nat.Prime 61) (by decide) primes
  dsimp only at eleven sixty
  rw [Nat.cast_pow,Nat.cast_ofNat,period 6 (by decide : (6:ZMod 11)^60=1) (a-2)] at eleven
  rw [Nat.cast_pow,Nat.cast_ofNat,period 6 (by decide : (6:ZMod 61)^60=1) (a-2)] at sixty
  have tab : ∀ s : Fin 60, s.val%12=11 → s.val%5≠3 →
      (let x:ZMod 11 := 6^s.val; (9*x-1)*(12*x-1)*(18*x-1)*(18*x+1)*(12*x+1)≠0) →
      (let x:ZMod 61 := 6^s.val; (9*x-1)*(12*x-1)*(18*x-1)*(18*x+1)*(12*x+1)≠0) → s.val=59 := by decide +kernel
  have h5 : ¬5∣a := fun dv => (by omega : 5≠a) ((Nat.prime_dvd_prime_iff_eq Nat.prime_five pa).mp dv)
  have h12 : s.val%12=11 := by dsimp [s]; omega
  have no5 : s.val%5≠3 := by dsimp [s]; omega
  have high := tab s h12 no5 eleven sixty
  dsimp [s] at high
  omega

theorem main : H1 → H2 → OMA.R_oeis_a064708_R1_H1_R1.H2 := by
  intro no_powers residual a ha congr pa all
  have forms := five_primes no_powers ha all
  have new_residue := residue60 ha congr pa forms
  obtain ⟨p1,p2,p3,p4,p5⟩ := forms
  have N : 2^a*3^a=6^a := by rw [←mul_pow]; rfl
  have large : 5≤6^a := (show 5≤6^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have at_zero := all 0 (by decide)
  have left := all 4 (by decide)
  have right := all 6 (by decide)
  rw [N,Nat.add_zero] at at_zero
  rw [N,show 6^a-5+4=6^a-1 by omega] at left
  rw [N,show 6^a-5+6=6^a+1 by omega] at right
  obtain ⟨e5,c5,e7,c7⟩ := outside ha pa
  apply residual a ha new_residue pa p1 p2 p3 p4 p5 at_zero
  exact ⟨(edge_support Nat.prime_five c5).mp (by rw [e5]; exact left),
    (edge_support (by decide : Nat.Prime 7) c7).mp (by rw [e7]; exact right)⟩

end OMA.R_oeis_a064708_R1_H1_R1_H2_R1
