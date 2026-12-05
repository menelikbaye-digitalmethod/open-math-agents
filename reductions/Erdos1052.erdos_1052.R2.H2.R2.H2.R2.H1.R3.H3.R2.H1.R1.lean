import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2
import Mathlib

/-! A uniform translation obstruction for alternating dyadic shifts at a fork. The finite-field progression argument generalizes the specific multipliers in PR 53129 by gui-daniel. The halving-chain estimate is due to physbuzz in PR 40868. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2_H1_R1
open Finset
open scoped BigOperators Classical

/-- An odd factor of the total exponent supplies a prime with odd order for two. -/
lemma odd_period {h D u : ℕ} (large : 2 ≤ h) (odd : Odd h) (posD : 0<D) (div : h∣D) :
    ∃ l : ℕ, l.Prime ∧ l ≤ 2^D ∧ (2:ZMod l)^D=1 ∧ (1+(2:ZMod l)^u)≠0 := by
  have big : 4 ≤ 2^h := (Nat.pow_le_pow_right (by decide : 0<2) large)
  obtain ⟨l,lp,ld⟩ := Nat.exists_prime_and_dvd (show 2^h-1≠1 by omega)
  have product : 2^h-1+1=2^h := by omega
  have unit : (2:ZMod l)^h=1 := by
    have a := (ZMod.natCast_eq_zero_iff _ _).mpr ld
    have b := congrArg (fun x : ℕ => (x:ZMod l)) product
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at b
    rw [a,zero_add] at b
    exact b.symm
  have l2 : l≠2 := by
    rintro rfl
    have hh : h≠0 := by omega
    rw [show (2:ZMod 2)=0 by decide,zero_pow hh] at unit
    exact zero_ne_one unit
  have nn : (2:ZMod l)≠0 := fun hz => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using hz)))
  obtain ⟨k,hk⟩ := div
  have dl : h ≤ D := by
    by_cases dk : k=0
    · subst k; simp_all
    · rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨l,lp,(Nat.le_of_dvd (by omega) ld).trans ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) dl)),?_,?_⟩
  · rw [hk,pow_mul,unit,one_pow]
  · intro hz
    have neg : (2:ZMod l)^u = -1 := by linear_combination hz
    have bad : (1:ZMod l) = -1 := calc
      (1:ZMod l) = ((2:ZMod l)^h)^u := by rw [unit,one_pow]
      _ = ((2:ZMod l)^u)^h := pow_right_comm .. 
      _ = -1 := by rw [neg,odd.neg_one_pow]
    apply nn
    linear_combination bad

/-- Every positive pair except (1,1) admits a translation modulus independent of the chain. -/
lemma translation_prime (u v : ℕ) (large : 3 ≤ u+v) :
    ∃ l : ℕ, l.Prime ∧ l ≤ 2^(u+v) ∧ (2:ZMod l)^(u+v)=1 ∧ (1+(2:ZMod l)^u)≠0 := by
  let D := u+v
  change ∃ l : ℕ, l.Prime ∧ l ≤ 2^D ∧ (2:ZMod l)^D=1 ∧ (1+(2:ZMod l)^u)≠0
  change 3≤D at large
  have bound : 8 ≤ 2^D := Nat.pow_le_pow_right (by decide : 0<2) large
  by_cases four : 4∣D
  · obtain ⟨k,hk⟩ := four
    by_cases eu : Even u
    · refine ⟨3,by decide,by omega,?_,?_⟩
      · rw [hk,pow_mul,show (2:ZMod 3)^4=1 by decide,one_pow]
      · obtain ⟨j,hj⟩ := eu
        rw [show u=2*j by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
        decide
    · refine ⟨5,by decide,by omega,?_,?_⟩
      · rw [hk,pow_mul,show (2:ZMod 5)^4=1 by decide,one_pow]
      · have ou : Odd u := Nat.not_even_iff_odd.mp eu
        intro hz
        have h : (2:ZMod 5)^u = -1 := by linear_combination hz
        have f : ((2:ZMod 5)^u)^2 = -1 := by
          rw [pow_right_comm,show (2:ZMod 5)^2 = -1 by decide,ou.neg_one_pow]
        rw [h] at f
        exact (by decide : ((-1:ZMod 5)^2)≠ -1) f
  · by_cases evenD : Even D
    · have d2 : 2∣D := even_iff_two_dvd.mp evenD
      have od : Odd (D/2) := by
        rw [Nat.odd_iff]
        omega
      exact odd_period (h:=D/2) (by omega) od (by omega) ⟨2,by omega⟩
    · exact odd_period (h:=D) (by omega) (Nat.not_even_iff_odd.mp evenD) (by omega) (dvd_refl D)

/-- An arithmetic progression with nonzero step visits zero in its first p positions. -/
lemma hit {p : ℕ} [Fact p.Prime] (g : ℕ → ℕ) (d : ZMod p) (hd : d ≠ 0)
    (step : ∀ i < p, (g (i+1) : ZMod p) = (g i : ZMod p) + d) :
    ∃ i < p, p ∣ g i := by
  let a : ZMod p := -(g 0 : ZMod p) / d
  have orb (i : ℕ) (hi : i ≤ p) : (g i : ZMod p) = (g 0 : ZMod p) + i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step i (by omega), ih (by omega), Nat.cast_add_one]
      ring
  have pos := (Fact.out : Nat.Prime p).pos
  have hl := ZMod.val_lt a
  refine ⟨a.val, hl, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [orb a.val hl.le, ZMod.natCast_zmod_val]
  dsimp [a]
  rw [div_mul_cancel₀ _ hd, add_neg_cancel]

/-- Over l matching two-edge blocks, some even-indexed vertex must be divisible by l. -/
lemma block_hit {l u v : ℕ} (lp : l.Prime) (unit : (2:ZMod l)^(u+v)=1)
    (off : (1+(2:ZMod l)^u)≠0) (g : ℕ → ℕ)
    (blocks : ∀ j<l, ∃ y : ℕ, 1+g j=2^u*y ∧ 1+y=2^v*g (j+1)) :
    ∃ j<l, l∣g j := by
  let : Fact l.Prime := ⟨lp⟩
  apply hit g _ off
  intro j hj
  obtain ⟨y,first,second⟩ := blocks j hj
  have eq : 1+g j+2^u=2^(u+v)*g (j+1) := by
    rw [first,pow_add,Nat.mul_assoc,←second,Nat.mul_add,Nat.mul_one,Nat.add_comm]
  have h := congrArg (fun n : ℕ => (n:ZMod l)) eq
  push_cast at h
  rw [unit,one_mul] at h
  linear_combination -h

/-- A fixed pair of exponents either breaks, or encounters a prime at most 2^(u+v). -/
lemma local_exit {S : Finset ℕ} {start u v : ℕ} (hs : start∈S) (pr : ∀ s∈S,s.Prime)
    (large : 3≤u+v) :
    let edge := fun x z : ℕ => ∃ y∈S, z∈S ∧ 1+x=2^u*y ∧ 1+y=2^v*z
    ∃ k < 2^(u+v), ∃ g : ℕ → ℕ, g 0=start ∧ (∀ i<k, edge (g i) (g (i+1))) ∧
      g k∈S ∧ (g k≤2^(u+v) ∨ ¬∃ z,edge (g k) z) := by
  classical
  intro edge
  obtain ⟨l,lp,lim,unit,off⟩ := translation_prime u v large
  let next := fun x => if h : ∃ z,edge x z then h.choose else x
  let g := fun i => next^[i] start
  have zero : g 0=start := rfl
  have step (i : ℕ) (h : ∃ z,edge (g i) z) : edge (g i) (g (i+1)) := by
    change edge (g i) (next^[(i+1)] start)
    rw [Function.iterate_succ_apply']
    exact (show edge (g i) (next (g i)) by simpa only [next,dif_pos h] using h.choose_spec)
  have mem (i : ℕ) : g i∈S := by
    induction i with
    | zero => exact hs
    | succ i ih =>
      by_cases h : ∃ z,edge (g i) z
      · obtain ⟨_,_,mem,_⟩ := step i h
        exact mem
      · change next^[i+1] start∈S
        rw [Function.iterate_succ_apply']
        exact (show next (g i)∈S by simpa only [next,dif_neg h] using ih)
  by_cases fail : ∃ i, i<l ∧ ¬∃ z,edge (g i) z
  · obtain ⟨lt,stop⟩ := Nat.find_spec fail
    refine ⟨Nat.find fail,lt.trans_le lim,g,zero,?_,mem _,Or.inr stop⟩
    intro i hi
    apply step
    by_contra h
    exact Nat.find_min fail hi ⟨hi.trans lt,h⟩
  · have cont (i : ℕ) (hi : i<l) : ∃ z,edge (g i) z := by
      by_contra h
      exact fail ⟨i,hi,h⟩
    obtain ⟨k,hk,dv⟩ := block_hit lp unit off g (fun i hi => by
      obtain ⟨y,_,_,one,two⟩ := step i (cont i hi)
      exact ⟨y,one,two⟩)
    have eq := (Nat.prime_dvd_prime_iff_eq lp (pr _ (mem k))).mp dv
    exact ⟨k,hk.trans_le lim,g,zero,fun i hi => step i (cont i (hi.trans hk)),mem k,Or.inl (eq ▸ lim)⟩

lemma link_succ {r j : ℕ} : (fun r j : ℕ => 2^j*(r-1)+1) r (j+1)+1=2*(fun r j : ℕ => 2^j*(r-1)+1) r j := by
  simp only [pow_succ];ring

lemma short_chain {r j : ℕ} (hp : r.Prime) (h2 : r ≠ 2)
    (h : ∀ i ≤ j, ((fun r j : ℕ => 2^j*(r-1)+1) r i).Prime) : j < r-1 := by
  have hr:=hp.two_le
  have co : r.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun dv => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dv))
  have fermat : 2^(r-1) ≡ 1 [MOD r] := Nat.ModEq.pow_card_sub_one_eq_one hp co.symm
  have dx : r ∣ (fun r j : ℕ => 2^j*(r-1)+1) r (r-1) := by
    have e:=(fermat.mul_right (r-1)).add_right 1
    apply Nat.dvd_of_mod_eq_zero
    change (2^(r-1)*(r-1)+1)%r=(1*(r-1)+1)%r at e
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using e
  by_contra! nj
  have big : 1 < 2^(r-1) := Nat.one_lt_pow (by omega) (by decide)
  have product := Nat.mul_lt_mul_of_pos_right big (show 0 < r-1 by omega)
  have ne : r < (fun r j : ℕ => 2^j*(r-1)+1) r (r-1) := by dsimp only;omega
  exact ne.ne ((Nat.prime_dvd_prime_iff_eq hp (h _ nj)).mp dx)


lemma prefix_bound {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ x ≠ 2) {B X : ℕ}
    (base : ∀ e ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r)), e ≤ X → e ≤ B) :
    ∀ p ∈ P, p ≤ X → p ≤ (fun B : ℕ => 2^B*B+1) B := by
  have chain (p : ℕ) (mem : p ∈ P) (fit : p ≤ X) :
      ∃ r ∈ P, r ≤ B ∧ ∃ j, p=(fun r j : ℕ => 2^j*(r-1)+1) r j ∧ ∀ i ≤ j, (fun r j : ℕ => 2^j*(r-1)+1) r i ∈ P := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      have pp:=(pr p mem).1.two_le
      by_cases small : p ≤ B
      · have z : (fun r j : ℕ => 2^j*(r-1)+1) p 0=p := by simp [Nat.sub_add_cancel (by omega : 1 ≤ p)]
        exact ⟨p,mem,small,0,z.symm,fun i hi => by
          have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
          simpa only [h0, z] using mem⟩
      have plain : ∃ t ∈ P, p+1=2*t := by
        by_contra hn
        exact small (base p (mem_filter.mpr ⟨mem,hn⟩) fit)
      obtain ⟨t,ht,et⟩:=plain
      obtain ⟨r,hr,rb,j,eq,run⟩:=ih t (by omega) ht (by omega)
      have s:=link_succ (r:=r) (j:=j)
      have top : p=(fun r j : ℕ => 2^j*(r-1)+1) r (j+1) := by omega
      refine ⟨r,hr,rb,j+1,top,?_⟩
      intro i hi
      by_cases e : i=j+1
      · rwa [e,←top]
      · exact run i (by omega)
  intro p mem fit
  obtain ⟨r,hr,rb,j,eq,seq⟩:=chain p mem fit
  have short := short_chain (pr r hr).1 (pr r hr).2 (fun i hi => (pr _ (seq i hi)).1)
  rw [eq]
  dsimp only
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)) _

lemma doubling_end {S : Finset ℕ} {x B : ℕ} (xs : x∈S) (pr : ∀ z∈S,z.Prime ∧ z≠2)
    (ends : ∀ e∈S, Relation.ReflTransGen (fun k l : ℕ => l∈S ∧ k+1=2*l) x e →
      (¬∃ l∈S,e+1=2*l) → e≤B) : x≤2^B*B+1 := by
  classical
  let P := S.filter (Relation.ReflTransGen (fun k l : ℕ => l∈S ∧ k+1=2*l) x)
  have xp : x∈P := mem_filter.mpr ⟨xs,.refl⟩
  apply prefix_bound (P:=P) (fun z hz => pr z (mem_filter.mp hz).1) (X:=x) _ x xp le_rfl
  intro e he _
  obtain ⟨ep,stop⟩ := mem_filter.mp he
  obtain ⟨es,path⟩ := mem_filter.mp ep
  apply ends e es path
  rintro ⟨z,zs,eq⟩
  exact stop ⟨z,mem_filter.mpr ⟨zs,path.tail ⟨zs,eq⟩⟩,eq⟩

lemma block_size {x y z u v : ℕ} (up : 0<u) (vp : 0<v) (yp : 2≤y) (zp : 2≤z)
    (one : 1+x=2^u*y) (two : 1+y=2^v*z) :
    z≤x ∧ 2^(u+v)≤(x+1)^2 := by
  have mu : 2≤2^u := Nat.pow_le_pow_right (by decide : 0<2) up
  have mv : 2≤2^v := Nat.pow_le_pow_right (by decide : 0<2) vp
  have a := Nat.mul_le_mul_right y mu
  have b := Nat.mul_le_mul_right z mv
  have ly : y≤x := by omega
  refine ⟨by omega,?_⟩
  rw [pow_add,pow_two]
  have hu : 2^u ≤ 1+x := one ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hv : 2^v ≤ 1+y := two ▸ Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)

lemma block_growth (g : ℕ → ℕ) {u v k : ℕ}
    (blocks : ∀ i<k, ∃ y : ℕ, 1+g i=2^u*y ∧ 1+y=2^v*g (i+1)) :
    g 0 ≤ (2^(u+v))^k * g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨y,h,i⟩ := blocks k (by omega)
    have step : g k≤2^(u+v)*g (k+1) := by
      rw [pow_add,Nat.mul_assoc,←i,Nat.mul_add,Nat.mul_one,←h]
      exact (Nat.le_add_left (g k) 1).trans (Nat.le_add_left _ _)
    exact (ih (fun j hj => blocks j (by omega))).trans (by
      simpa only [pow_succ,Nat.mul_assoc] using (Nat.mul_le_mul_left ((2^(u+v))^k) step))

lemma doubling_path_le {S : Finset ℕ} {x e : ℕ} (pr : ∀ z∈S,z.Prime)
    (trail : Relation.ReflTransGen (fun k l : ℕ => l∈S ∧ k+1=2*l) x e) : e≤x := by
  induction trail with
  | refl => exact le_rfl
  | @tail a b _ last ih =>
    have bound := (pr b last.1).two_le
    have eq : a+1=2*b := last.2
    exact (show b≤a by omega).trans ih

/-- Bound the first terminal of the halving chain when the smaller child has no genuine dyadic pair. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          (∃ x, edge p x) → (∃ y, edge r y) →
          (∀ z, ¬ (Relation.ReflTransGen edge p z ∧ Relation.ReflTransGen edge r z)) →
          let block := fun (u v x z : ℕ) => ∃ y∈S, z∈S ∧ 1+x=2^u*y ∧ 1+y=2^v*z
          ¬ (∃ u v z, 0<u ∧ 0<v ∧ 3≤u+v ∧ block u v (min p r) z) →
          ∀ e∈S, Relation.ReflTransGen (fun k l : ℕ => l∈S ∧ k+1=2*l) (min p r) e →
          (¬∃ l∈S,e+1=2*l) → e≤B

/-- Bound the combined dyadic multiplier of the first pair at the smaller child. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          (∃ x, edge p x) → (∃ y, edge r y) →
          (∀ z, ¬ (Relation.ReflTransGen edge p z ∧ Relation.ReflTransGen edge r z)) →
          let block := fun (u v x z : ℕ) => ∃ y∈S, z∈S ∧ 1+x=2^u*y ∧ 1+y=2^v*z
          ∀ u v z, 0<u → 0<v → 3≤u+v → block u v (min p r) z → 2^(u+v)≤B

/-- With bounded combined multiplier, bound only the vertex at the first mismatch within the translation horizon. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ M : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
      let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
      ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → edge q p → edge q r →
          (∃ x, edge p x) → (∃ y, edge r y) →
          (∀ z, ¬ (Relation.ReflTransGen edge p z ∧ Relation.ReflTransGen edge r z)) →
          let block := fun (u v x z : ℕ) => ∃ y∈S, z∈S ∧ 1+x=2^u*y ∧ 1+y=2^v*z
          ∀ u v, 0<u → 0<v → 3≤u+v → 2^(u+v)≤M → (∃ z,block u v (min p r) z) →
          ∀ k<2^(u+v), ∀ g : ℕ → ℕ, g 0=min p r →
          (∀ i<k,block u v (g i) (g (i+1))) → (¬∃ z,block u v (g k) z) → g k≤B

/-- The original bound also bounds the terminal vertices and initial dyadic multipliers. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2.H1) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro c hc pow
    obtain ⟨B,bd⟩ := h c hc pow
    refine ⟨B,?_⟩
    intro a S b u ha card sub ps bal edge sole t ts seed q qs path p pp r rr ne ep er cp cr sep block _ e _ trail _
    have le := doubling_path_le (fun z hz => (ps z hz).1) trail
    exact le.trans (bd a S ha card sub ps bal t ts seed q qs path p pp r rr ne ep er cp cr sep)
  · intro c hc pow
    obtain ⟨B,bd⟩ := h c hc pow
    refine ⟨(B+1)^2,?_⟩
    intro a S b u ha card sub ps bal edge sole t ts seed q qs path p pp r rr ne ep er cp cr sep block i j z ip jp large pair
    obtain ⟨y,ys,zs,one,two⟩ := pair
    have s := (block_size ip jp (ps y ys).1.two_le (ps z zs).1.two_le one two).2
    exact s.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (bd a S ha card sub ps bal t ts seed q qs path p pp r rr ne ep er cp cr sep) 1) 2)
  · intro c hc pow M
    obtain ⟨B,bd⟩ := h c hc pow
    refine ⟨B,?_⟩
    intro a S b u ha card sub ps bal edge sole t ts seed q qs path p pp r rr ne ep er cp cr sep block u' v up vp large cap ready k hk g root steps stop
    have le (j : ℕ) (hj : j≤k) : g j≤g 0 := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        obtain ⟨y,ys,zs,one,two⟩ := steps j (by omega)
        exact (block_size up vp (ps y ys).1.two_le (ps _ zs).1.two_le one two).1.trans (ih (by omega))
    exact (le k le_rfl).trans (root ▸ bd a S ha card sub ps bal t ts seed q qs path p pp r rr ne ep er cp cr sep)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2.H1 := by
  classical
  intro h1 h2 h3 c hc pow
  obtain ⟨B,ends⟩ := h1 c hc pow
  obtain ⟨M,caps⟩ := h2 c hc pow
  obtain ⟨A,stops⟩ := h3 c hc pow M
  refine ⟨max (2^B*B+1) ((max 1 M)^M*max M A),?_⟩
  intro a S b u ha card sub ps bal edge sole t ts seed q qs path p pp r rr ne ep er cp cr sep
  let x := min p r
  have xs : x∈S := by
    rcases le_total p r with l | l
    · simpa only [x,min_eq_left l] using pp
    · simpa only [x,min_eq_right l] using rr
  let blk := fun (u v h z : ℕ) => ∃ y∈S, z∈S ∧ 1+h=2^u*y ∧ 1+y=2^v*z
  by_cases start : (∃ i j z : ℕ, 0 < i ∧ 0 < j ∧ 3 ≤ i+j ∧ blk i j x z)
  · obtain ⟨i,j,z,ip,jp,large,first⟩ := start
    have cap := caps a S ha card sub ps bal t ts seed q qs path p pp r rr ne ep er cp cr sep i j z ip jp large first
    obtain ⟨k,hk,g,root,steps,mem,alt⟩ := local_exit xs (fun s hs => (ps s hs).1) large
    have terminal : g k ≤ max M A := by
      rcases alt with sm | bad
      · exact (sm.trans cap).trans (le_max_left ..)
      · exact (stops a S ha card sub ps bal t ts seed q qs path p pp r rr ne ep er cp cr sep i j ip jp large cap ⟨z,first⟩ k hk g root steps bad).trans (le_max_right ..)
    have back := block_growth g (u:=i) (v:=j) (k:=k) (fun s hs => by
      obtain ⟨y,_,_,a,b⟩ := steps s hs
      exact ⟨y,a,b⟩)
    rw [root] at back
    have one : 0 < max 1 M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
    have pw := (Nat.pow_le_pow_left (cap.trans (le_max_right 1 M)) k).trans
      (Nat.pow_le_pow_right one (hk.le.trans cap))
    exact (back.trans (Nat.mul_le_mul pw terminal)).trans (le_max_right ..)
  · have stop := ends a S ha card sub ps bal t ts seed q qs path p pp r rr ne ep er cp cr sep start
    have pr (s : ℕ) (hs : s∈S) : s.Prime ∧ s≠2 :=
      ⟨(ps s hs).1,by have := (mem_Icc.mp (sub hs)).1; omega⟩
    exact (doubling_end xs pr stop).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R2_H1_R1
