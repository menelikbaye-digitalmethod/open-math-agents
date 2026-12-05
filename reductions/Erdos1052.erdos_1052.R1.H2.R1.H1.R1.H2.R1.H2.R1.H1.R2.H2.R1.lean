import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-!
# Residue obstructions to prime powers dividing the binary exponent

Write m = v₂(n). If d is an odd divisor of m, then F(d) = 4^d+1 divides
2^m+1. Among the ordinary prime factors of the latter, the balance equation
allows at most one prime congruent to 2 modulo 3, and permits no square of
such a prime. Consequently two factors of F(d) that are both 2 modulo 3
and prime to 5, with product dividing F(d), give a contradiction.

For d congruent to 5 or 7 modulo 8 and prime to 5, the Sophie Germain
factorization of 4^d+1 supplies these two factors after one factor of 5
is removed. For the two remaining odd classes, it suffices for each fixed
prime q to find a height k and a divisor of F(q^k)/5 congruent to 2 modulo 3.
This excludes q^k from m. The certificate table handles every such prime
between 421 and 1200 inclusive. The two hypotheses ask for purely arithmetic
witnesses at the remaining primes. Their general existence is open here.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 main

/-- Two ordinary factors that each need a prime congruent to two modulo three. -/
private def Collision (s : ℕ) : Prop :=
  ∃ x y : ℕ, x % 3 = 2 ∧ y % 3 = 2 ∧ ¬5 ∣ x ∧ ¬5 ∣ y ∧ x*y ∣ s

private theorem prime_two_mod_three {x : ℕ} (hx : x % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p % 3 = 2 := by
  have aux : ∀ l : List ℕ, l.prod % 3 = 2 → ∃ p ∈ l, p%3=2 := by
    intro l
    induction l with
    | nil => decide
    | cons a l ih =>
      simp only [List.prod_cons]
      intro h
      by_cases ha : a%3=2
      · exact ⟨a,List.mem_cons_self,ha⟩
      have hb : l.prod%3=2 := by
        by_contra hb
        have ha' : a%3 = 0 ∨ a%3 = 1 := by omega
        have hb' : l.prod%3 = 0 ∨ l.prod%3 = 1 := by omega
        rw [Nat.mul_mod] at h
        rcases ha' with ha|ha <;> rcases hb' with hb|hb <;> simp [ha,hb] at h
      obtain ⟨p,hp,hr⟩ := ih hb
      exact ⟨p,List.mem_cons_of_mem _ hp,hr⟩
  have hx0 : x ≠ 0 := by omega
  obtain ⟨p,hp,hr⟩ := aux x.primeFactorsList (by rwa [Nat.prod_primeFactorsList hx0])
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp,
    (Nat.mem_primeFactorsList_iff_dvd hx0 (Nat.prime_of_mem_primeFactorsList hp)).mp hp,hr⟩

private def minusFactor (z : ℕ) := 2*z*z+1-2*z
private def plusFactor (z : ℕ) := 2*z*z+1+2*z

private theorem minus_add {z : ℕ} (hz : 1 ≤ z) :
    minusFactor z + 2*z = 2*z*z+1 := by
  apply Nat.sub_add_cancel
  nlinarith [Nat.mul_le_mul_left (2*z) hz]

private theorem factors {z : ℕ} (hz : 1 ≤ z) :
    minusFactor z * plusFactor z = 4*z^4+1 := by
  have ha := minus_add hz
  dsimp [plusFactor]
  nlinarith only [congrArg (fun t : ℕ => t*(2*z*z+1)) ha,
    congrArg (fun t : ℕ => t*(2*z)) ha]

private theorem collision_classes (d : ℕ) (hc : d%8=5 ∨ d%8=7) (h5 : ¬5 ∣ d) :
    Collision (2^(2*d)+1) := by
  let t := d/2
  let z := 2^t
  let r := t%20
  let w := 2^r
  have hd : d=2*t+1 := by dsimp [t]; omega
  have ht : t = 20*(t/20)+r := by dsimp [r]; omega
  have hzw : z ≡ w [MOD 75] := by
    change 2^t ≡ 2^r [MOD 75]
    calc 2^t = 2^(20*(t/20)+r) := congrArg (2^·) ht
         _ = (2^20)^(t/20)*2^r := by rw [pow_add,pow_mul]
         _ ≡ 1^(t/20)*2^r [MOD 75] :=
           ((show 2^20 ≡ 1 [MOD 75] by decide).pow _).mul_right _
         _ = 2^r := by simp
  have hzz : 2*z*z+1 ≡ 2*w*w+1 [MOD 75] :=
    (((hzw.mul_left 2).mul hzw).add_right 1)
  have hm : minusFactor z ≡ minusFactor w [MOD 75] := by
    apply (hzw.mul_left 2).add_right_cancel
    rwa [minus_add (by exact Nat.one_le_pow _ _ (by decide)),minus_add (by exact Nat.one_le_pow _ _ (by decide))]
  have hp := hzz.add (hzw.mul_left 2)
  change plusFactor z % 75 = plusFactor w % 75 at hp
  change minusFactor z % 75 = minusFactor w % 75 at hm
  have table : ∀ i : Fin 20, ((2*i.val+1)%8=5 ∨ (2*i.val+1)%8=7) →
      ¬5 ∣ 2*i.val+1 →
      ((minusFactor (2^i.val)%75)%3=2 ∧ ¬5 ∣ minusFactor (2^i.val)%75 ∧
       (plusFactor (2^i.val)%75)/5%3=2 ∧ 5 ∣ plusFactor (2^i.val)%75 ∧ ¬25 ∣ plusFactor (2^i.val)%75) ∨
      ((plusFactor (2^i.val)%75)%3=2 ∧ ¬5 ∣ plusFactor (2^i.val)%75 ∧
       (minusFactor (2^i.val)%75)/5%3=2 ∧ 5 ∣ minusFactor (2^i.val)%75 ∧ ¬25 ∣ minusFactor (2^i.val)%75) := by decide
  have row := table ⟨r,Nat.mod_lt _ (by decide)⟩ (by change (2*r+1)%8=5 ∨ (2*r+1)%8=7; omega)
    (by change ¬5 ∣ 2*r+1; omega)
  dsimp only [w] at hm hp
  rw [← hm, ← hp] at row
  have eqn : minusFactor z * plusFactor z = 2^(2*d)+1 := by
    rw [factors (by exact Nat.one_le_pow _ _ (by decide)), hd, show 2*(2*t+1)=t*4+2 by omega,pow_add,pow_mul]
    dsimp [z]; ring
  rw [← eqn]
  rcases row with a|a
  · refine ⟨minusFactor z,plusFactor z/5,?_,?_,?_,?_,Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd ?_)⟩ <;>
      omega
  · refine ⟨minusFactor z/5,plusFactor z,?_,?_,?_,?_,Nat.mul_dvd_mul (Nat.div_dvd_of_dvd ?_) dvd_rfl⟩ <;>
      omega


private theorem seed_dvd {m d : ℕ} (hm : m%4=2) (hd : Odd d) (hdm : d ∣ m) :
    2^(2*d)+1 ∣ 2^m+1 := by
  have he : m = 2*(m/2) := by omega
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr hd
  obtain ⟨t,ht⟩ := hc.dvd_of_dvd_mul_left (he ▸ hdm : d ∣ 2*(m/2))
  have ht' : Odd (d*t) := by rw [← ht,Nat.odd_iff]; omega
  have hp := (Nat.odd_mul.mp ht').2
  have hr := hp.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  rw [one_pow,← pow_mul, mul_assoc, ← ht, ← he] at hr
  exact hr

private theorem no_collision {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (hm : 128 ≤ padicValNat 2 n) : ¬ Collision (2^padicValNat 2 n+1) := by
  classical
  let m := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))
  have hzn : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r^2 ∣ n := (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp,hr2,hsq⟩)
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  change (2^m+1)*(1+5^4)*∏ p ∈ P,(p+1) = 2^(m+1)*5^4*∏ p ∈ P,p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  obtain ⟨_,mem,uniq,_,sq,_⟩ := facts hP (prime_dvd_prime_pow (z:=5) (e:=4) (by norm_num)) E
  rintro ⟨x,y,hx,hy,hx5,hy5,hxy⟩
  obtain ⟨p,hp,hpx,hpr⟩ := prime_two_mod_three hx
  obtain ⟨q,hq,hqy,hqr⟩ := prime_two_mod_three hy
  have hd : p*q ∣ 2^m+1 := (Nat.mul_dvd_mul hpx hqy).trans hxy
  have hpD := (dvd_mul_right p q).trans hd
  have hqD := (dvd_mul_left q p).trans hd
  have h2 : ¬ 2 ∣ 2^m+1 := by
    have hpow : 2 ∣ 2^m := dvd_pow_self _ (by dsimp [m]; omega)
    omega
  have hp2 : p≠2 := by rintro rfl; exact h2 hpD
  have hq2 : q≠2 := by rintro rfl; exact h2 hqD
  have hp5 : p ∉ ({5}:Finset ℕ) := by simpa using (show p≠5 by rintro rfl; exact hx5 hpx)
  have hq5 : q ∉ ({5}:Finset ℕ) := by simpa using (show q≠5 by rintro rfl; exact hy5 hqy)
  have e := uniq 3 (by decide) (by decide) (by decide) p (mem p hp hp2 hp5 hpD)
    q (mem q hq hq2 hq5 hqD) (by omega) (by omega)
  subst q
  exact sq p hp hp2 hp5 hd

private theorem transfer {s t : ℕ} (h : s ∣ t) : Collision s → Collision t := by
  rintro ⟨x,y,hx,hy,hx5,hy5,hxy⟩
  exact ⟨x,y,hx,hy,hx5,hy5,hxy.trans h⟩


/-- One divisor congruent to two modulo three suffices after removing the factor five. -/
private def Witness (d : ℕ) : Prop := ∃ x : ℕ, x%3=2 ∧ x ∣ (2^(2*d)+1)/5

private theorem collision_of_witness {d : ℕ} (ho : Odd d) (h5 : ¬5 ∣ d)
    (hw : Witness d) : Collision (2^(2*d)+1) := by
  let s := 2^(2*d)+1
  let r := d%10
  have hr : d=10*(d/10)+r := by dsimp [r]; omega
  have hs : s ≡ 4^r+1 [MOD 75] := by
    change 2^(2*d)+1 ≡ 4^r+1 [MOD 75]
    rw [pow_mul,show 2^2=4 by decide]
    apply Nat.ModEq.add_right
    calc 4^d = 4^(10*(d/10)+r) := congrArg (4^·) hr
         _ = (4^10)^(d/10)*4^r := by rw [pow_add,pow_mul]
         _ ≡ 1^(d/10)*4^r [MOD 75] :=
           ((show 4^10 ≡ 1 [MOD 75] by decide).pow _).mul_right _
         _ = 4^r := by simp
  have tab : ∀ i : Fin 10, i.val%2=1 → ¬5 ∣ i.val →
    let v := (4^i.val+1)%75
    5 ∣ v ∧ ¬25 ∣ v ∧ v/5%3=1 := by decide
  obtain ⟨a,b,c⟩ := tab ⟨r,Nat.mod_lt _ (by decide)⟩ (by
    change r%2=1; rw [Nat.odd_iff] at ho; omega) (by change ¬5 ∣ r; omega)
  change s%75=(4^r+1)%75 at hs
  change 5 ∣ (4^r+1)%75 at a
  change ¬25 ∣ (4^r+1)%75 at b
  change (4^r+1)%75/5%3=1 at c
  rw [← hs] at a b c
  have hv : 5 ∣ s := by omega
  have hnv : ¬5 ∣ s/5 := by omega
  have hv3 : s/5%3=1 := by omega
  obtain ⟨x,hx,y,hy⟩ := hw
  change s/5=x*y at hy
  have hy3 : y%3=2 := by
    rw [hy,Nat.mul_mod,hx] at hv3
    omega
  rw [hy] at hnv
  refine ⟨x,y,hx,hy3,fun h => hnv (h.trans (dvd_mul_right ..)),
    fun h => hnv (h.trans (dvd_mul_left ..)),?_⟩
  rw [← hy]
  exact Nat.div_dvd_of_dvd hv

/-- Binary modular exponentiation keeps every intermediate bounded by the modulus squared
times two, including when the exponent itself is a large prime power. -/
private def residue (M : ℕ) : ℕ → ℕ → ℕ
  | 0, e => 2^e%M
  | fuel+1, e =>
    if e=0 then 1%M else
      let v := residue M fuel (e/2)
      (v*v*2^(e%2))%M

private theorem residue_spec (M fuel e : ℕ) : residue M fuel e = 2^e%M := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [residue]
    split
    next he => simp [he]
    next he =>
      rw [ih]
      have eqn : 2^e=(2^(e/2)*2^(e/2))*2^(e%2) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
      rw [eqn]
      exact ((Nat.mod_modEq _ M).mul (Nat.mod_modEq _ M)).mul_right _

private def rows : List (ℕ × ℕ × ℕ) := [
  (433,1,1733), (443,2,17269913), (449,1,3593),
  (457,9,3477809519950792697070629), (467,5,444236663342141), (491,1,3929),
  (499,1,1997), (521,1,16673), (523,1,8369),
  (547,2,1196837), (563,1,51797), (569,1,257189),
  (571,2,32604101), (577,1,2309), (587,2,1378277),
  (593,3,16682228561), (601,4,3653052547229), (617,1,86381),
  (619,1,2477), (641,2,105185537), (643,3,160572015029),
  (659,1,5273), (673,1,2693), (683,2,1865957),
  (691,1,11057), (739,1,2957), (761,1,1567661),
  (769,2,16558109), (787,2,17342333), (809,1,6473),
  (811,4,110744809943297), (827,1,36389), (857,6,1584692209391683397),
  (859,4,191652866296673), (881,1,292493), (883,1,3533),
  (907,5,2455253996485229), (929,1,7433), (937,1,802073),
  (947,1,189401), (953,2,515862713), (971,1,19421),
  (977,5,7121357782149257), (1009,3,361589792609), (1019,2,2533600841),
  (1033,1,4133), (1049,7,27954930251649249596981), (1051,1,92489),
  (1091,3,150637202237), (1097,1,114089), (1123,1,4493),
  (1129,1,4517), (1153,4,3379131689105273), (1163,1,37217),
  (1171,2,219398561), (1187,1,9497), (1193,3,33958721141)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem table_ok : rows.all (fun (q,k,x) =>
    decide (x%3=2 ∧ (residue (5*x) 128 (2*q^k)+1)%(5*x)=0)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem coverage : ∀ i : Fin 1201, 420 < i.val → i.val.Prime →
    (i.val%8=1 ∨ i.val%8=3) → i.val ∈ rows.map Prod.fst := by decide +kernel

private theorem finite_witness {q : ℕ} (hq : 420 < q) (hbound : q ≤ 1200)
    (hp : q.Prime) (hc : q%8=1 ∨ q%8=3) : ∃ k : ℕ, Witness (q^k) := by
  obtain ⟨⟨a,k,x⟩,hrow,he⟩ := List.mem_map.mp (coverage ⟨q,by omega⟩ hq hp hc)
  change a=q at he
  subst a
  have test := List.all_eq_true.mp table_ok _ hrow
  simp only [decide_eq_true_eq] at test
  obtain ⟨hx,hr⟩ := test
  rw [residue_spec, Nat.mod_add_mod] at hr
  have hd := Nat.dvd_of_mod_eq_zero hr
  obtain ⟨c,hc⟩ := hd
  refine ⟨k,x,hx,c,?_⟩
  rw [hc,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 5)]

/-- At primes in this class the single-divisor search is purely arithmetic. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
  ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

/-- The other residue class not eliminated by the Sophie Germain factorization. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →
  ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro h1 h2 B
  have heights : ∀ q : ℕ, ∃ k : ℕ, q.Prime → 420 < q → Collision (2^(2*q^k)+1) := by
    intro q
    by_cases h : q.Prime ∧ 420 < q
    · obtain ⟨hp,hq⟩ := h
      have ho := hp.odd_of_ne_two (by omega)
      have hq5 : ¬5 ∣ q := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h
        omega
      have lift : ∀ k, Witness (q^k) → Collision (2^(2*q^k)+1) :=
        fun k => collision_of_witness (ho.pow) (fun hd => hq5 (Nat.Prime.dvd_of_dvd_pow (by decide) hd))
      by_cases a : q%8=1
      · have witness : ∃ k, Witness (q^k) := by
          by_cases u : 1200 < q
          · exact h1 q hp u a
          · exact finite_witness hq (by omega) hp (Or.inl a)
        obtain ⟨k,hk⟩ := witness
        exact ⟨k,fun _ _ => lift k hk⟩
      by_cases b : q%8=3
      · have witness : ∃ k, Witness (q^k) := by
          by_cases u : 1200 < q
          · exact h2 q hp u b
          · exact finite_witness hq (by omega) hp (Or.inr b)
        obtain ⟨k,hk⟩ := witness
        exact ⟨k,fun _ _ => lift k hk⟩
      refine ⟨1,fun _ _ => ?_⟩
      rw [pow_one]
      apply collision_classes q _ hq5
      rw [Nat.odd_iff] at ho
      omega
    · exact ⟨0,fun hp hq => (h ⟨hp,hq⟩).elim⟩
  choose K hK using heights
  let U := Finset.range (B+1)
  refine ⟨∑ q ∈ U, (K q+2), ?_⟩
  intro n hn hs he h4 hm hsmall h5 h27 hb
  let m := padicValNat 2 n
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have no := no_collision hn hs he hm
  let f : Multiset ℕ := m.primeFactorsList
  have sub : ∀ q ∈ f, q ∈ U := by
    intro q hq
    have hf := Nat.mem_primeFactors.mp (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb q hf.1 hf.2.1))
  calc
    m.primeFactorsList.length = f.card := rfl
    _ = ∑ q ∈ U, f.count q := (Multiset.sum_count_eq_card sub).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q _
      dsimp only [f]
      rw [Multiset.coe_count]
      change m.primeFactorsList.count q ≤ K q+2
      rw [Nat.primeFactorsList_count_eq]
      by_cases hq : q ∈ m.primeFactors
      · obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
        have dvd_of_le {k : ℕ} : q^k ∣ m ↔ k ≤ m.factorization q := hp.pow_dvd_iff_le_factorization hm0
        by_cases hl : 420 < q
        · by_contra! bad
          have ht := dvd_of_le.mpr (show K q ≤ m.factorization q by omega)
          exact no (transfer (seed_dvd h4 ((hp.odd_of_ne_two (by omega)).pow) ht) (hK q hp hl))
        have small : q=2 ∨ q=3 := by
          have lo := hp.two_le
          by_contra! a
          have nq4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
          have nq6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hp
          by_cases e : q=5
          · exact h5 (e ▸ hd)
          exact hsmall q hp (by omega) (by omega) hd
        rcases small with rfl | rfl
        · by_contra! bad
          have h := dvd_of_le.mpr (show 2 ≤ m.factorization 2 by omega)
          change 4 ∣ padicValNat 2 n at h
          omega
        · by_contra! bad
          exact h27 (dvd_of_le.mpr (show 3 ≤ m.factorization 3 by omega))
      · have hz : m.factorization q=0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hq
        omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
