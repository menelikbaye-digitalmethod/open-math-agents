import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Binary bound for a two-repeat support

The certificate below is due to futurum-dev, accepted PR 49803. The proof
uses pwamsley2015’s notes and adammcarter’s chain estimate as credited below.
Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high

For a unitary perfect number coprime to three, two repeated odd primes imply
a binary exponent of at most nine. Every terminal simple prime has an even
shift supported on two and those repeated primes. Subtracting a finite list
of known smooth shifts from the exact geometric-series mass bounds all
remaining shifts. Eleven rational certificates include the cases where the
smaller repeated prime is five, seven, or eleven.

The simple-prime chain estimate and the unitary balance come from
adammcarter's merged reductions. The reciprocal-mass and retained-product
estimates build on pwamsley2015's desk notes.
-/
-- uses note #221580
-- uses note #221583
-- uses note #222088
-- uses note #222829

namespace TwoRepeatCertificate
open Finset

def invNat (x : ℕ) : ℚ := 1 / (x:ℚ)
def lossInv (x : ℕ) : ℚ := (x:ℚ)/((x:ℚ)-2)
def geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)

theorem expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p∈S,p^n.factorization p := by
  calc
    n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈X, invNat n ≤ ∏ p∈S, geom p := by
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S,(1/(p.val:ℚ))^(g p)
  have val (n : ℕ) (hn : n∈X) : w (f n) = invNat n := by
    rw [show w (f n) = ∏ p∈S,(1/(p:ℚ))^n.factorization p from
      Finset.prod_coe_sort S (fun p => (1/(p:ℚ))^n.factorization p)]
    simp_rw [one_div,inv_pow,Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k:ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [invNat,←ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m+1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2≤p) : ∑ i∈range k, (1/(p:ℚ))^i ≤ geom p := by
    have hpos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have big : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have eq := geom_sum_mul (1/(p:ℚ)) k
    have pos : 0 ≤ (1/(p:ℚ))^k := by positivity
    unfold geom
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i∈range k, (1/(p:ℚ))^i
    change z * ((p:ℚ)-1) ≤ p
    change z * (1/(p:ℚ)-1) = _ at eq
    have aux : z * ((p:ℚ)-1) = (p:ℚ) - p*(1/(p:ℚ))^k := by
      calc _ = -((p:ℚ) * (z*(1/(p:ℚ)-1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n∈X, invNat n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i∈range (m+1),(1/(p.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, geom p.val := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S geom

theorem even_mass {u v : ℕ} (hu : 5≤u) (huv : u<v) (X : Finset ℕ)
    (hx : ∀ t∈X, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ {2,u,v}) :
    ∑ t∈X, invNat t ≤ geom u * geom v := by
  classical
  let Y := X.image (fun t => t/2)
  have scale (t : ℕ) (h : t∈X) : 2*(t/2)=t := Nat.mul_div_cancel' (hx t h).2.1
  have inj : Set.InjOn (fun t : ℕ => t/2) X := by
    intro s hs t ht eq
    change s/2=t/2 at eq
    have := scale s hs; have := scale t ht; omega
  have tot := mass (S:={2,u,v}) (X:=Y) (fun p hp => by
    simp only [mem_insert,mem_singleton] at hp; omega) (fun t ht => by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨by have := scale z hz; have := (hx z hz).1; omega,(hx z hz).2.2⟩)
  have eq : (∑ t∈Y, invNat t) = 2*∑ t∈X, invNat t := by
    dsimp only [Y]
    rw [sum_image inj,mul_sum]
    apply sum_congr rfl
    intro t ht
    have et := congrArg (fun k : ℕ => (k:ℚ)) (scale t ht)
    push_cast at et
    unfold invNat
    rw [←et]
    ring
  rw [eq] at tot
  have n2 : (2:ℕ) ∉ ({u,v}:Finset ℕ) := by simp; omega
  have uv : u ∉ ({v}:Finset ℕ) := by simp; omega
  rw [prod_insert n2,prod_insert uv,prod_singleton] at tot
  norm_num [geom] at tot ⊢
  linarith

def near (b c : ℕ) (K : Finset ℕ) := K.filter (fun t =>
  (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠b ∧ t-1≠c)

theorem retained (T : Finset ℕ) (hT : ∀ t∈T, 2<t) :
    1 - 2 * ∑ t∈T, invNat t ≤ ∏ t∈T, (1-2*invNat t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have gt := hT t (mem_insert_self t T)
    have hq : (2:ℚ)<t := by exact_mod_cast gt
    have pos : 0 ≤ 1-2*invNat t := by
      unfold invNat; rw [mul_one_div]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
    have ih' := ih fun z hz => hT z (mem_insert_of_mem hz)
    have mul := mul_le_mul_of_nonneg_left ih' pos
    have s : 0 ≤ ∑ z∈T, invNat z := sum_nonneg fun z _ => by unfold invNat; positivity
    have v : 0 ≤ invNat t := by unfold invNat; positivity
    rw [sum_insert ht,prod_insert ht]
    nlinarith [mul_nonneg v s]

theorem certificate {u v : ℕ} (hu : 5≤u) (huv : u<v) (K G X : Finset ℕ) (C M : ℚ)
    (hc : 0 ≤ C) (hm : geom u * geom v ≤ M)
    (hs : ∀ t∈X∪K, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ {2,u,v})
    (hx : ∀ t∈X, 2<t) (hg : ∀ t∈G, 2<t) (hnear : X∩K ⊆ G)
    (numeric : C * G.prod lossInv < 2*(1-2*(M- ∑ t∈K,invNat t))) :
    C*X.prod lossInv < 2 := by
  classical
  let T := X \ K
  have dis : Disjoint T K := disjoint_sdiff_self_left
  have unionEq : T ∪ K = X∪K := by ext t; simp [T]
  have mass := (even_mass hu huv (X∪K) hs).trans hm
  rw [←unionEq,sum_union dis] at mass
  have pos (t : ℕ) (h : 2<t) : 1 ≤ lossInv t := by
    have qt : (2:ℚ)<t := by exact_mod_cast h
    unfold lossInv; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have gpos : 0 ≤ G.prod lossInv := prod_nonneg fun t ht => (zero_le_one.trans (pos t (hg t ht)))
  have tpos (t : ℕ) (h : t∈T) : 2<t := hx t (mem_sdiff.mp h).1
  have ret := retained T tpos
  let r := ∏ t∈T, (1-2*invNat t)
  have rpos : 0 < r := by
    change _ < ∏ t∈T,(1-2*invNat t)
    exact prod_pos fun t ht => by
      have qt : (2:ℚ)<t := by exact_mod_cast tpos t ht
      unfold invNat; rw [mul_one_div]; exact sub_pos.mpr ((div_lt_one (by linarith)).mpr qt)
  have identity : T.prod lossInv * r = 1 := by
    unfold r
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro t ht
    have qt : (2:ℚ)<t := by exact_mod_cast tpos t ht
    unfold lossInv invNat
    field_simp [show (t:ℚ)-2≠0 by linarith,show (t:ℚ)≠0 by linarith]
  have nears := prod_le_prod_of_subset_of_one_le (f:=lossInv) hnear
    (fun t ht => zero_le_one.trans (pos t (hg t (hnear ht)))) (fun t ht _ => pos t (hg t ht))
  have upper : C*X.prod lossInv*r ≤ C*G.prod lossInv := by
    rw [←prod_inter_mul_prod_sdiff X K lossInv]
    change C * ((X∩K).prod lossInv * T.prod lossInv) * r ≤ _
    calc C * ((X∩K).prod lossInv * T.prod lossInv) * r =
          C * (X∩K).prod lossInv * (T.prod lossInv * r) := by ring
      _ ≤ _ := by rw [identity,mul_one]; exact mul_le_mul_of_nonneg_left nears hc
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_right bad rpos.le
  change 1-2*(∑ t∈T,invNat t) ≤ r at ret
  linarith

def coreFactor (u : ℕ) : ℚ := 1+1/(u:ℚ)^2
def coeff (u v : ℕ) : ℚ := (1025/1024)*coreFactor u*coreFactor v

theorem row {u v U V b c : ℕ} (uPrime : u.Prime) (vPrime : v.Prime)
    (hu : 5 ≤ U) (hv : 5 ≤ V) (ul : U ≤ u) (vl : V ≤ v) (uv : u < v)
    (bu : b=1 ∨ b=u) (cv : c=1 ∨ c=v)
    (K X : Finset ℕ)
    (checkK : ∀ t ∈ K, 0 < t ∧ 2 ∣ t ∧ (t/2) ∣ 2^12*b^6*c^6)
    (hx : ∀ t ∈ X, 2 < t ∧ 2 ∣ t ∧ (t/2).primeFactors ⊆ {2,u,v} ∧
      (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠u ∧ t-1≠v)
    (val : coeff U V * (near b c K).prod lossInv < 
      2*(1-2*(geom U*geom V - ∑ t ∈ K,invNat t))) : coeff u v * X.prod lossInv < 2 := by
  classical
  have monotoneG {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) : geom n ≤ geom m := by
    have mpos : (1:ℚ) < m := by exact_mod_cast (by omega : 1 < m)
    have npos : (1:ℚ) < n := by exact_mod_cast (by omega : 1 < n)
    have le : (m:ℚ) ≤ n := by exact_mod_cast hmn
    unfold geom
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have gpos {m : ℕ} (hm : 5 ≤ m) : 0 ≤ geom m := by
    unfold geom
    have le : (1:ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_nonneg (by positivity) (by linarith)
  have fpos (m : ℕ) : 0 ≤ coreFactor m := by unfold coreFactor; positivity
  have monotoneF {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) : coreFactor n ≤ coreFactor m := by
    have mp : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have le : (m:ℚ) ≤ n := by exact_mod_cast hmn
    have h := one_div_le_one_div_of_le (sq_pos_of_pos mp) (pow_le_pow_left₀ mp.le le 2)
    unfold coreFactor; linarith
  have cc : coeff u v ≤ coeff U V := by
    unfold coeff
    exact mul_le_mul (mul_le_mul_of_nonneg_left (monotoneF hu ul) (by norm_num))
      (monotoneF hv vl) (fpos v) (mul_nonneg (by norm_num) (fpos U))
  have bound := certificate (u:=u) (v:=v) (by omega) uv K (near b c K) X (coeff U V) (geom U*geom V)
    (by unfold coeff; exact mul_nonneg (mul_nonneg (by norm_num) (fpos U)) (fpos V))
    (mul_le_mul (monotoneG hu ul) (monotoneG hv vl) (gpos (by omega)) (gpos hu)) (fun t ht => by
      rcases mem_union.mp ht with h | h
      · obtain ⟨gt,even,sub,_⟩ := hx t h
        exact ⟨by omega, even,sub⟩
      · obtain ⟨gt,even,d⟩ := checkK t h
        refine ⟨gt,even,?_⟩
        intro r hr
        have pr := Nat.prime_of_mem_primeFactors hr
        have rd := (Nat.dvd_of_mem_primeFactors hr).trans d
        rcases pr.dvd_mul.mp rd with h | h
        · rcases pr.dvd_mul.mp h with h | h
          · have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
            simp [this]
          · have hh := pr.dvd_of_dvd_pow h
            rcases bu with e | e
            · exact False.elim (pr.not_dvd_one (e ▸ hh))
            · have := (Nat.prime_dvd_prime_iff_eq pr uPrime).mp (e ▸ hh)
              simp [this]
        · have hh := pr.dvd_of_dvd_pow h
          rcases cv with e | e
          · exact False.elim (pr.not_dvd_one (e ▸ hh))
          · have := (Nat.prime_dvd_prime_iff_eq pr vPrime).mp (e ▸ hh)
            simp [this])
    (fun t ht => (hx t ht).1)
    (fun t ht => by have := (mem_filter.mp ht).2.1.two_le; omega)
    (fun t ht => by
      obtain ⟨mem,km⟩ := mem_inter.mp ht
      obtain ⟨gt,_,_,pr,md,nu,nv⟩ := hx t mem
      exact mem_filter.mpr ⟨km,pr,md,by rcases bu with e|e <;> omega,by rcases cv with e|e <;> omega⟩)
    val
  have xp : 0 ≤ X.prod lossInv := prod_nonneg fun t ht => by
    have gt : (2:ℚ) < t := by exact_mod_cast (hx t ht).1
    unfold lossInv; exact div_nonneg (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right cc xp).trans_lt bound
def keysR0 : Finset ℕ := {2,4,8,16,32,64,128,256,512}

theorem smoothR0 : ∀ t∈keysR0, 0<t ∧ 2∣t ∧ (t/2)∣2^12*1^6*1^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR0 : coeff 17 17 * (near 1 1 keysR0).prod lossInv <
    2*(1-2*(geom 17*geom 17 - ∑ t∈keysR0,invNat t)) := by decide +kernel

def keysR1 : Finset ℕ := {2,4,8,16,26,32,52,64,104,128,208,256,338,416,512}

theorem smoothR1 : ∀ t∈keysR1, 0<t ∧ 2∣t ∧ (t/2)∣2^12*13^6*1^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR1 : coeff 13 14 * (near 13 1 keysR1).prod lossInv <
    2*(1-2*(geom 13*geom 14 - ∑ t∈keysR1,invNat t)) := by decide +kernel

def keysR2 : Finset ℕ := {2,4,8,16,22,32,44,64,88,128,176,242,256,352,484,512}

theorem smoothR2 : ∀ t∈keysR2, 0<t ∧ 2∣t ∧ (t/2)∣2^12*11^6*1^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR2 : coeff 11 12 * (near 11 1 keysR2).prod lossInv <
    2*(1-2*(geom 11*geom 12 - ∑ t∈keysR2,invNat t)) := by decide +kernel

def keysR3 : Finset ℕ := {2,4,8,14,16,28,32,56,64,98,112,128,196,224,256,392,448,512}

theorem smoothR3 : ∀ t∈keysR3, 0<t ∧ 2∣t ∧ (t/2)∣2^12*7^6*1^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR3 : coeff 7 9 * (near 7 1 keysR3).prod lossInv <
    2*(1-2*(geom 7*geom 9 - ∑ t∈keysR3,invNat t)) := by decide +kernel

def keysR4 : Finset ℕ := {2,4,8,10,16,20,32,40,50,64,80,100,128,160,200,250,256,320,400,500,512}

theorem smoothR4 : ∀ t∈keysR4, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*1^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR4 : coeff 5 26 * (near 5 1 keysR4).prod lossInv <
    2*(1-2*(geom 5*geom 26 - ∑ t∈keysR4,invNat t)) := by decide +kernel

def keysR5 : Finset ℕ := {2,4,8,10,14,16,20,28,32,40,50,56,64,70,80,98,100,112,128,140,160,196,200,224,250,256,280,320,350,392,400,448,490,500,512,560}

theorem smoothR5 : ∀ t∈keysR5, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*7^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR5 : coeff 5 7 * (near 5 7 keysR5).prod lossInv <
    2*(1-2*(geom 5*geom 7 - ∑ t∈keysR5,invNat t)) := by decide +kernel

def keysR6 : Finset ℕ := {2,4,8,10,16,20,22,32,40,44,50,64,80,88,100,110,128,160,176,200,220,242,250,256,320,352,400,440,484,500,512,550}

theorem smoothR6 : ∀ t∈keysR6, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*11^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR6 : coeff 5 11 * (near 5 11 keysR6).prod lossInv <
    2*(1-2*(geom 5*geom 11 - ∑ t∈keysR6,invNat t)) := by decide +kernel

def keysR7 : Finset ℕ := {2,4,8,10,16,20,26,32,40,50,52,64,80,100,104,128,130,160,200,208,250,256,260,320,338,400,416,500,512,520}

theorem smoothR7 : ∀ t∈keysR7, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*13^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR7 : coeff 5 13 * (near 5 13 keysR7).prod lossInv <
    2*(1-2*(geom 5*geom 13 - ∑ t∈keysR7,invNat t)) := by decide +kernel

def keysR8 : Finset ℕ := {2,4,8,10,16,20,32,34,40,50,64,68,80,100,128,136,160,170,200,250,256,272,320,340,400,500,512,544,578}

theorem smoothR8 : ∀ t∈keysR8, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*17^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR8 : coeff 5 17 * (near 5 17 keysR8).prod lossInv <
    2*(1-2*(geom 5*geom 17 - ∑ t∈keysR8,invNat t)) := by decide +kernel

def keysR9 : Finset ℕ := {2,4,8,10,16,20,32,38,40,50,64,76,80,100,128,152,160,190,200,250,256,304,320,380,400,500,512}

theorem smoothR9 : ∀ t∈keysR9, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*19^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR9 : coeff 5 19 * (near 5 19 keysR9).prod lossInv <
    2*(1-2*(geom 5*geom 19 - ∑ t∈keysR9,invNat t)) := by decide +kernel

def keysR10 : Finset ℕ := {2,4,8,10,16,20,32,40,46,50,64,80,92,100,128,160,184,200,230,250,256,320,368,400,460,500,512}

theorem smoothR10 : ∀ t∈keysR10, 0<t ∧ 2∣t ∧ (t/2)∣2^12*5^6*23^6 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem numericR10 : coeff 5 23 * (near 5 23 keysR10).prod lossInv <
    2*(1-2*(geom 5*geom 23 - ∑ t∈keysR10,invNat t)) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem all_pairs {u v : ℕ} (up : u.Prime) (vp : v.Prime) (hu : 5≤u) (uv : u<v)
    (X : Finset ℕ) (hx : ∀ t∈X, 2<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ {2,u,v} ∧
      (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠u ∧ t-1≠v) : coeff u v * X.prod lossInv < 2 := by
  have ucase : 17≤u ∨ u=5 ∨ u=7 ∨ u=11 ∨ u=13 := by
    by_cases big : 17≤u
    · exact Or.inl big
    apply Or.inr
    have check : ∀ x : Fin 17, 5≤x.val → x.val.Prime → x.val=5 ∨ x.val=7 ∨ x.val=11 ∨ x.val=13 := by decide +kernel
    exact check ⟨u,by omega⟩ hu up
  have vcase : 26≤v ∨ v=7 ∨ v=11 ∨ v=13 ∨ v=17 ∨ v=19 ∨ v=23 := by
    by_cases big : 26≤v
    · exact Or.inl big
    apply Or.inr
    have check : ∀ x : Fin 26, 6≤x.val → x.val.Prime → x.val=7 ∨ x.val=11 ∨ x.val=13 ∨ x.val=17 ∨ x.val=19 ∨ x.val=23 := by decide +kernel
    exact check ⟨v,by omega⟩ (show 6≤v by omega) vp
  by_cases h0 : 17 ≤ u
  · exact row (U:=17) (V:=17) (b:=1) (c:=1) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR0 X smoothR0 hx numericR0
  by_cases h1 : u = 13
  · exact row (U:=13) (V:=14) (b:=13) (c:=1) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR1 X smoothR1 hx numericR1
  by_cases h2 : u = 11
  · exact row (U:=11) (V:=12) (b:=11) (c:=1) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR2 X smoothR2 hx numericR2
  by_cases h3 : u = 7
  · exact row (U:=7) (V:=9) (b:=7) (c:=1) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR3 X smoothR3 hx numericR3
  by_cases h4 : u = 5 ∧ 26 ≤ v
  · exact row (U:=5) (V:=26) (b:=5) (c:=1) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR4 X smoothR4 hx numericR4
  by_cases h5 : u=5 ∧ v=7
  · exact row (U:=5) (V:=7) (b:=5) (c:=7) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR5 X smoothR5 hx numericR5
  by_cases h6 : u=5 ∧ v=11
  · exact row (U:=5) (V:=11) (b:=5) (c:=11) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR6 X smoothR6 hx numericR6
  by_cases h7 : u=5 ∧ v=13
  · exact row (U:=5) (V:=13) (b:=5) (c:=13) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR7 X smoothR7 hx numericR7
  by_cases h8 : u=5 ∧ v=17
  · exact row (U:=5) (V:=17) (b:=5) (c:=17) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR8 X smoothR8 hx numericR8
  by_cases h9 : u=5 ∧ v=19
  · exact row (U:=5) (V:=19) (b:=5) (c:=19) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR9 X smoothR9 hx numericR9
  by_cases h10 : u=5 ∧ v=23
  · exact row (U:=5) (V:=23) (b:=5) (c:=23) up vp (by decide) (by decide) (by omega) (by omega) uv (by omega) (by omega) keysR10 X smoothR10 hx numericR10
  omega


theorem binary_bound {n u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n) (uv : u < v)
    (hS : ∀ z, z ∈ ({u,v}:Finset ℕ) ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) :
    padicValNat 2 n ≤ 9 := by
  classical
  let S : Finset ℕ := {u,v}
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p∉S)
  let a := n.factorization 2
  have um : u ∈ S := by simp [S]
  have vm : v ∈ S := by simp [S]
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p≠2 ∧ p^2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr,h2,sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have up := (source u um).1
  have vp := (source v vm).1
  have hu : 5 ≤ u := by
    have u3 : u≠3 := fun e => h3 (e ▸ Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (zpf u um)))
    have := (source u um).2.1
    have := up.two_le
    have := up.eq_two_or_odd
    omega
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r≠2) (nr : r∉S) : n.factorization r=1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S)=S := by ext r; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨zpf r h,h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  change a ≤ 9
  by_contra! large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2^a+1)*(∏ z ∈ T.filter (fun r => r ∈ S),(1+z^n.factorization z))*(∏ p ∈ P,(p+1))=
    2^(a+1)*(∏ z ∈ T.filter (fun r => r ∈ S),z^n.factorization z)*(∏ p ∈ P,p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ p ∈ S,p^n.factorization p) : c ∈ S := by
    obtain ⟨r,hr,d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p≠2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h),ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s:=S) (f:=fun p => p^n.factorization p) fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)
  have hpβ (p : ℕ) (hp : p ∈ P) : 1+1/(p:ℚ) ≤ beta p ∧ beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le,le_rfl⟩
  obtain ⟨L,sub,term,bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p+1)
  have xin (t : ℕ) (ht : t ∈ X) : 2 < t ∧ 2 ∣ t ∧ (t/2).primeFactors ⊆ {2,u,v} ∧
      (t-1).Prime ∧ (t-1)%3=1 ∧ t-1≠u ∧ t-1≠v := by
    obtain ⟨p,pl,rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn,ep,pow_one,add_comm 1 p] at dv
    have prime3 : ¬3 ∣ p := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬3 ∣ p+1 := fun d => h3 ((Nat.prime_three.dvd_mul.mp (d.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p+1 := by omega
    refine ⟨by omega,ev,?_,pr.1,by omega,fun eq => no (eq ▸ um),fun eq => no (eq ▸ vm)⟩
    intro r hr
    by_cases e : r=2
    · simp [e]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have num := all_pairs up vp hu uv X xin
  have same : X.prod lossInv = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by change p+1=q+1 at eq; omega)]
    apply prod_congr rfl
    intro p _
    dsimp [lossInv,beta]; push_cast; ring_nf
  rw [same] at num
  have power (z : ℕ) (hz : z ∈ S) : (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z ≤ coreFactor z := by
    obtain ⟨pr,_,sq⟩ := source z hz
    have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one : (1:ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0:ℚ) < z := by linarith
    have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
    rw [add_div,div_self (pow_pos zp _).ne']
    unfold coreFactor
    linarith
  have ratio : ((∏ p ∈ S,(1+p^n.factorization p) : ℕ):ℚ)/((∏ p ∈ S,p^n.factorization p : ℕ):ℚ) ≤ 
      coreFactor u * coreFactor v := by
    push_cast
    rw [←Finset.prod_div_distrib]
    calc _ ≤ ∏ p ∈ S,coreFactor p := prod_le_prod (fun p _ => by positivity) power
         _ = _ := prod_pair uv.ne
  have b2 : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    have e : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2^10) e
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2:ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  unfold coeff at num
  linarith [bound,bd]


end TwoRepeatCertificate


private theorem incompatible_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (card : S.card=2) (h3 : ¬3∣n) (ha : 125≤padicValNat 2 n) : False := by
  obtain ⟨u,v,ne,rfl⟩ := Finset.card_eq_two.mp card
  have bound : padicValNat 2 n ≤ 9 := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact TwoRepeatCertificate.binary_bound hn h3 h hS
    · apply TwoRepeatCertificate.binary_bound hn h3 h
      simpa [Finset.pair_comm] using hS
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0,?_⟩
  intro n hn S hS card _ h3 _ ha
  exact (incompatible_support hn S hS card h3 ha).elim
