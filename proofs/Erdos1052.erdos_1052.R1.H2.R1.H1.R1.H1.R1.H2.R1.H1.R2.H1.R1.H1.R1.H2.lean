import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
A prime square greater than 2500 gives two large odd factors of the dyadic exponent.
Their two prime components have incompatible abundancies at every permitted ternary valuation.
-/

namespace E1052E11Composite

namespace E1052ElevenForced
open Finset

private def cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
private def weight (q : ℕ) : ℚ :=
  if q=3 then 1 else
  if q=7 then 1 else
  if q=5 then 128/97 else
  if q=19 then 320/291 else
  if q=37 then 304/291 else
  if q=73 then 296/291 else
  if q=23 then 18/17 else
  if q=47 then 36/35 else
  if q=31 then 256/243 else
  if q=61 then 248/243 else
  if q=127 then 96/95 else
  if q=53 then 36/35 else
  if q=71 then 48/47 else
  cap q
private def small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
private def active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cap_mono {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) : cap r ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : (q:ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma raw_le_cap {q : ℕ} (hq : 2 ≤ q) : 1+1/(q:ℚ) ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have e : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by field_simp
  unfold cap
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma weight_eq_of_not_small {p : ℕ} (hp : p ∉ small) : weight p=cap p := by
  simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp_all [weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_bounds {p : ℕ} (hprime : p.Prime) (h3 : p≠3) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  by_cases hs : p ∈ small
  · simp only [small, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight,cap] at *
  · rw [weight_eq_of_not_small hs]
    exact ⟨raw_le_cap hprime.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem active_closed {c : ℕ} (h : c∈active) :
    (∀ k : Fin 8, (c*k.val-1).Prime → (1+1/(c:ℚ))*weight (c*k.val-1) ≤ weight c) ∧
    2 ≤ 8*c-1 ∧ (1+1/(c:ℚ))*cap (8*c-1) ≤ weight c := by
  simp only [active,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_step {p c : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hc3 : c≠3) (hc7 : c≠7)
    (hd : c ∣ p+1) (hw : weight c ≠ cap c) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have hs : c ∈ small := by
    by_contra h
    exact hw (weight_eq_of_not_small h)
  have ha : c ∈ active := by
    simp only [small,active,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    tauto
  have h := active_closed ha
  obtain ⟨k,hk⟩ := hd
  have eq : p=c*k-1 := by omega
  by_cases hb : k<8
  · have result := h.1 ⟨k,hb⟩
    change (c*k-1).Prime → (1+1/(c:ℚ))*weight (c*k-1) ≤ weight c at result
    rw [←eq] at result
    exact result hp
  · have mul := Nat.mul_le_mul_left c (by omega : 8≤k)
    rw [Nat.mul_comm c 8] at mul
    have d := (weight_bounds hp hp3 hp7).2.trans (cap_mono h.2.1 (by omega : 8*c-1≤p))
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans h.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem eleven_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (odd : a%2=1)
    (E : (2^a+1)*(1+3^11)*∏ p∈P,(p+1) = 2^(a+1)*3^11*∏ p∈P,p) : 11∈P := by
  exact _root_.E1052ElevenForced.eleven_in_simple_primes hP h3 odd E

end E1052ElevenForced

namespace E11ThreeTowerData

def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

def corr (b u : ℕ) : ℚ := bump (b * u) / bump b

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos (n : ℕ) : 0 < bump n := by
  exact _root_.E11ThreeTowerData.bump_pos n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one (n : ℕ) : 1 ≤ bump n := by
  exact _root_.E11ThreeTowerData.bump_one n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec (n : ℕ) : bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  exact _root_.E11ThreeTowerData.bump_spec n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti {a b : ℕ} (h : a ≤ b) : bump b ≤ bump a := by
  exact _root_.E11ThreeTowerData.bump_anti h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  exact _root_.E11ThreeTowerData.le_mul b hu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) :
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  exact _root_.E11ThreeTowerData.corr_bounds hb hu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) (ob : Odd b) :
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  exact _root_.E11ThreeTowerData.stage_data hb hu ob

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar {b u c : ℕ} (hu : 2 ≤ u)
    (hc : 2^(b*u)+1 = (2^b+1)*c) :
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  exact _root_.E11ThreeTowerData.step_scalar hu hc

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  exact _root_.E11ThreeTowerData.extract_step b ou

end E11ThreeTowerData

namespace E5RemainderLeaves
open Finset

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
def roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈smallMersenne := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem finite_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀p∈Q,3∣p+1 → p∈K)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime) :
    abundance Q ≤ abundance K*((∏q∈roots K,cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  exact _root_.E5RemainderLeaves.finite_upper f sub ban valid paid closed unique square high Jpos sizes mers cert

end E5RemainderLeaves

namespace E11TwoScalar
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_blocks (v t d : Fin 2→ℕ) (A F : Fin 2→ℚ)
    (pos : ∀i,1≤v i) (sumv : ∑i,v i=8) (degrees : (∑i,t i)+12=∑i,d i)
    (one : ∀i,1≤A i) (lower : ∀i,32/33≤F i)
    (value : ∀i,A i*F i*2^(d i)=(3:ℚ)^(v i)*2^(t i)) :
    ∀i, (v i=1 ∧ A i*F i=3/2) ∨ (v i=7 ∧ A i*F i=2187/2048) ∨
      (v i=2 ∧ A i*F i=9/8) ∨ (v i=6 ∧ A i*F i=729/512) ∨
      (v i=4 ∧ A i*F i=81/64) := by
  let k (x : ℕ) := if x=7 then 11 else 3*x/2
  have vs : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have ds : (t 0+t 1)+12=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have p0 := pos 0
  have p1 := pos 1
  have vs7 (i : Fin 2) : v i≤7 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  have cap (i : Fin 2) : d i≤t i+k (v i) := by
    by_contra! huge
    have table : ∀x : Fin 8,1≤x.val →
        (3:ℚ)^x.val < (32/33)*(2:ℚ)^(k x.val+1) := by decide +kernel
    have small := table ⟨v i,by have := vs7 i; omega⟩ (pos i)
    have exp : (2:ℚ)^(t i+(k (v i)+1))≤2^(d i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at exp
    have f := (lower i).trans (le_mul_of_one_le_left (by linarith [lower i] : 0≤F i) (one i))
    have comp := mul_le_mul_of_nonneg_right f (by positivity : (0:ℚ)≤2^(d i))
    rw [value i] at comp
    have a := mul_le_mul_of_nonneg_left exp (by norm_num : (0:ℚ)≤32/33)
    have b := mul_lt_mul_of_pos_right small (by positivity : (0:ℚ)<2^(t i))
    nlinarith only [a,b,comp]
  have c0 := cap 0
  have c1 := cap 1
  have ktbl : ∀x y : Fin 8,1≤x.val → 1≤y.val → x.val+y.val=8 →
      k x.val+k y.val≤12 ∧ (12≤k x.val+k y.val →
        (x.val=1 ∨ x.val=2 ∨ x.val=4 ∨ x.val=6 ∨ x.val=7) ∧
        (y.val=1 ∨ y.val=2 ∨ y.val=4 ∨ y.val=6 ∨ y.val=7)) := by decide +kernel
  have tp := ktbl ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ p0 p1 vs
  change k (v 0)+k (v 1)≤12 ∧ _ at tp
  have enough : 12≤k (v 0)+k (v 1) := by omega
  have ks := tp.2 (show 12≤k (v 0)+k (v 1) from enough)
  change (v 0=1 ∨ v 0=2 ∨ v 0=4 ∨ v 0=6 ∨ v 0=7) ∧
      (v 1=1 ∨ v 1=2 ∨ v 1=4 ∨ v 1=6 ∨ v 1=7) at ks
  have eqs (i : Fin 2) : d i=t i+k (v i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  intro i
  have e := value i
  rw [eqs,pow_add] at e
  have cancel : A i*F i*(2:ℚ)^(k (v i))=(3:ℚ)^(v i) := by
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [e]
  have options : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    fin_cases i
    · exact ks.1
    · exact ks.2
  rcases options with h|h|h|h|h
  · exact Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem window {A F R : ℚ} (a : 0≤A) (b : A≤2) (_r : R≤2) (v : A*F=R)
    (f1 : F≤1+1/(2:ℚ)^51) (f2 : 1≤(1+1/(2:ℚ)^51)*F) :
    R-1/(2:ℚ)^50≤A ∧ A≤R+1/(2:ℚ)^50 := by
  have h1 := mul_le_mul_of_nonneg_left f1 a
  have h2 := mul_le_mul_of_nonneg_left f2 a
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith only [v,h1,h2,b,_r]

end E11TwoScalar

namespace E11TwoTower
open Finset E11ThreeTowerData
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_stages {b r : ℕ} (ob : Odd b) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) :
    ∃ (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ),
      3*(∏i,C i)=2^(b*r)+1 ∧ (∑i,d i)=b*r ∧
      (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0) ∧
      (∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) ∧
      (∀i,32/33≤F i) ∧
      (∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
        1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) ∧
      (∀i,F i≤1+1/(2:ℚ)^51) ∧ (∀i,1≤(1+1/(2:ℚ)^51)*F i) := by
  obtain ⟨c0,h0⟩ : (3:ℕ)∣2^b+1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ob
  obtain ⟨c1,h1⟩ := extract_step b orr
  have l1 := le_mul b hr
  let C : Fin 2 → ℕ := ![c0,c1]
  let d : Fin 2 → ℕ := ![b,b*r-b]
  let F : Fin 2 → ℚ := ![bump b,corr b r]
  have tel : 3*(c0*c1)=2^(b*r)+1 := by rw [←mul_assoc,←h0,←h1]
  have zeroScalar : (c0:ℚ)*3=bump b*(2:ℚ)^b := by
    rw [bump_spec,mul_comm]
    exact_mod_cast h0.symm
  have haveFirst : (32/33:ℚ)≤bump b := (by norm_num : (32/33:ℚ)≤1).trans (bump_one b)
  have nextUpper {d u : ℕ} (hd : 51≤d) (hu : 2≤u) : corr d u≤bump 51 :=
    (corr_bounds (by omega : 5≤d) hu).2.trans (bump_one 51)
  have nextLower {d u : ℕ} (hd : 51≤d) : 1≤bump 51*corr d u := by
    have pos : 0≤corr d u := by unfold corr; exact div_nonneg (bump_pos _).le (bump_pos _).le
    calc 1 ≤ bump (d*u) := bump_one _
         _ = bump d*corr d u := by unfold corr; field_simp [(bump_pos d).ne']
         _ ≤ bump 51*corr d u := mul_le_mul_of_nonneg_right (bump_anti hd) pos
  refine ⟨C,d,F,?_,?_,zeroScalar,?_,?_,?_,?_,?_⟩
  · simpa [C,Fin.prod_univ_two,Nat.mul_assoc] using tel
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact step_scalar hr h1
  · intro i
    fin_cases i <;> first | exact haveFirst | exact (corr_bounds (by omega : 5≤b) hr).1
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact stage_data (by omega : 5≤b) hr ob
  · intro i
    change F i≤bump 51
    fin_cases i <;> first | exact bump_anti hb | exact nextUpper hb hr
  · intro i
    change 1≤bump 51*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 51) (bump_one b)
    · exact nextLower hb


end E11TwoTower

namespace E11TwoForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : 3*∏ i,C i =S) (hq : q.Prime) (hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : 3*∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*6561*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^13 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 (hQ q hq).2.2 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*8192*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨8192,by change (2^a+1)*8192*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*8192; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end E11TwoForest

namespace E11TwoForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 2)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 2) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+12=a ∧ (∑i,(X i).factorization 3)+1=8 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (3:ℕ).factorization p+(∑i,(X i).factorization p)+(8192:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(6561:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (3*(∏i,X i)*8192).factorization p=(2^(a+1)*6561*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (3:ℕ).factorization 2=0 by decide +kernel, show (8192:ℕ).factorization 2=13 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (6561:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (3:ℕ).factorization 3=1 by decide +kernel, show (8192:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (6561:ℕ).factorization 3=8 by decide +kernel] at hthree
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance_lt_two {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q)) :
    (∏ q∈Q,(1+1/(q:ℚ)))<2 := by
  have hp : 0<∏ q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  suffices hn : (∏ q∈Q,(q+1)) < 2*(∏ q∈Q,q) by exact_mod_cast hn
  by_contra! h
  have small : 2^(a+1)*6561 < (2^a+1)*8192*2 := by rw [pow_succ]; omega
  have hlt := Nat.mul_lt_mul_of_pos_right small hp
  have hle := Nat.mul_le_mul_left ((2^a+1)*8192) h
  rw [E] at hle
  nlinarith only [hlt,hle]


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem data {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)

    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ)
    (src : 3*(∏i,C i)=2^a+1) (degree : (∑i,d i)=a)
    (head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0))
    (subsequent : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) (upper : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
      1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
 :
    ∃ (T : Fin 2→Finset ℕ) (v : Fin 2→ℕ),
      (∀i,T i⊆Q) ∧ (∀q∈Q,∃!i,q∈T i) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∑i,v i)=8 ∧
      (∀i,(∑q∈T i,(q+1).factorization 3)+(if i=0 then 1 else 0)≤v i) ∧
      (∀i,1≤E5RemainderLeaves.abundance (T i) ∧ E5RemainderLeaves.abundance (T i)<2) ∧
      (∀i,let X:=E5RemainderLeaves.abundance (T i)*F i
        (v i=1 ∧ X=3/2) ∨ (v i=7 ∧ X=2187/2048) ∨ (v i=2 ∧ X=9/8) ∨
        (v i=6 ∧ X=729/512) ∨ (v i=4 ∧ X=81/64)) := by
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 2) := C i * ∏ q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let g (i : Fin 2) := (X i).factorization 3
  let v (i : Fin 2) := g i + if i=0 then 1 else 0
  let A (i : Fin 2) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := by
    have h : C i∣2^a+1 := by rw [←src]; exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
    exact Nat.pos_of_dvd_of_pos h (by positivity)
  have xpos (i : Fin 2) : 0<X i :=
    Nat.mul_pos (cpos i) (Finset.prod_pos fun q _ => by omega)
  have ef : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    calc _ = (3*∏i,C i)*8192*(∏q∈Q,(q+1)) := by rw [hc]; ring
         _ = _ := by rw [src,E]
  obtain ⟨sum2,sum3⟩ := budgets hQ X xpos ef
  have sumv : (∑i,v i)=8 := by
    simp only [v,Finset.sum_add_distrib]
    simpa [g] using sum3
  have sumd : (∑i,t i)+12=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have hAl (i : Fin 2) : A i<2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub i)
      (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_two (fun q hq => (hQ q hq).1) E)
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(g i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq => (hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1) : ℕ):ℚ) =
        (2:ℚ)^(t i)*3^(g i)*((∏q∈T i,q : ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq => (hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    by_cases h : i=0
    · subst i
      rw [mul_assoc,←head,show v 0=g 0+1 by simp [v],pow_succ]
      nlinarith only [raw 0]
    · rw [mul_assoc,←subsequent i h,show v i=g i by simp [v,h],raw i]
  have positive (i : Fin 2) : 1≤v i := by
    by_cases hi : i=0
    · subst i; simp [v]
    obtain ⟨hF,b,u,hbo,hb,hu,he⟩ := tail i hi
    by_contra! hn
    have hz : (X i).factorization 3=0 := by simpa [v,g,hi] using (show v i=0 by omega)
    have hclosed : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q pr h2 hdiv
      by_cases h3 : q=3
      · subst q
        have hd : 3∣X i :=
          (hdiv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left (C i)
        have hbad := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' hd
        omega
      · exact closed i p hp q pr h2 h3 hdiv
    have obs : A i ≠ 1/F i := by
      rw [he]
      exact ForestMersenneTail.no_zero_forest hbo hb hu (T i)
        (fun q hq => ⟨(hQ q (sub i hq)).1,(hQ q (sub i hq)).2.1⟩) hclosed
        (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge (hA i) (hAl i)
      (by linarith [upper i]) hF (value i) obs)
  have squares (i : Fin 2) (p : ℕ) (hp : p∈T i) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q3 : q≠3)
      (_ : q∣p+1) : ¬q^2∣p+1 := by
    intro bad
    have off : q∉({3}:Finset ℕ) := by simpa using q3
    have bk : ∀r, r.Prime → r∣6561 → r∈({3}:Finset ℕ) :=
      prime_dvd_prime_pow (e:=8) Nat.prime_three
    have pair (r : ℕ) (hr : r∈Q) := And.intro (hQ r hr).1 (hQ r hr).2.1
    have dv := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun q : ℕ => q+1) (sub i hp))
    exact S_sq pair bk E pr q2 off (dv.mul_left _)
  have actual (i : Fin 2) : A i=E5RemainderLeaves.abundance (T i) := by
    apply Finset.prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (hQ q (sub i hq)).1.ne_zero
    field_simp
  have scalar := E11TwoScalar.two_blocks v t d A F positive sumv sumd hA upper value
  refine ⟨T,v,sub,part,closed,unique,squares,sumv,?_,?_,?_⟩
  · intro i
    have pp : (∏q∈T i,(q+1))≠0 := (Finset.prod_pos (fun q _ => by omega)).ne'
    change (∑q∈T i,(q+1).factorization 3)+(if i=0 then 1 else 0)≤(X i).factorization 3+_
    dsimp only [X]
    rw [Nat.factorization_mul (cpos i).ne' pp,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => by omega)]
    omega
  · intro i; rw [←actual]; exact ⟨hA i,hAl i⟩
  · intro i; rw [←actual]; exact scalar i

end E11TwoForest

namespace E11Multiplicity


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stripped_separated (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) :
    ∃ Q : Finset ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧ Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) ∧
      (2^(padicValNat 2 n)+1)*8192*(∏q∈Q,(q+1))=
        2^(padicValNat 2 n+1)*6561*(∏q∈Q,q) := by
  classical
  have nz : n≠0 := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hp := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2≤n.factorization r := fun hh =>
      h3 ((repeated r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr hh⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,nz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect h3pf (by decide) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  have hP3 : 3∉P := by simp [P]
  have hp5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,nz⟩
  have h5P : 5∈P := by simp [P,hp5]
  have kernel : ∀q : ℕ,q.Prime → q∣3^11 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP kernel E
  have fixed := E1052Strip.forced_fixed child seed
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ {7,17,67,83,331,661}
  have h11 := E1052ElevenForced.eleven_in_simple_primes hP hP3 odd E
  refine ⟨Q,?_,?_,?_,?_,stripped⟩
  · intro q hq
    have pm : q∈P := (mem_sdiff.mp hq).1
    exact ⟨(hP q pm).1,(hP q pm).2,fun h => hP3 (h ▸ pm)⟩
  · exact mem_sdiff.mpr ⟨h5P,by decide⟩
  · exact mem_sdiff.mpr ⟨h11,by decide⟩

  · apply Finset.disjoint_left.mpr
    intro q hq hd
    rcases Finset.mem_insert.mp hd with eq|other
    · subst q; exact hP3 (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hq).2 other

end E11Multiplicity

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem one_slot_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤1)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈insert 3 K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    rcases mem_insert.mp hq with eq|hk
    · subst q
      by_contra different
      let v (x : ℕ) := (x+1).factorization 3
      have hcost := sum_erase_add R v (hH hr)
      have low := single_le_sum (f:=v) (fun x _ => Nat.zero_le (v x))
        (mem_erase.mpr ⟨different,hH hp⟩ : p∈R.erase r)
      have one : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
      have two : 0<v r := Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) dr
      change (∑x∈R,v x)≤1 at budget
      omega
    · exact unique q (sub hk) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem one_slot_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤1)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈insert 3 (roots K),2≤f k ∧ f k≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(insert 3 (roots K)).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        ¬p.Prime) :
    abundance Q ≤ abundance K*((∏q∈insert 3 (roots K),cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := one_slot_remainder sub valid budget closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈insert 3 (roots K),q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have key : q.Prime ∧ q≠2 := by
      rcases mem_insert.mp hq with rfl|hk
      · exact ⟨Nat.prime_three,by decide⟩
      · exact ⟨(valid q (sub hk)).1,(valid q (sub hk)).2.1⟩
    have wmem : q∈W := mem_erase.mpr ⟨key.2,
      Nat.mem_primeFactors.mpr ⟨key.1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆insert 3 (roots K) := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      rcases mem_insert.mp ((support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d) with eq|hk
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hk,unused p hp x hk d⟩)
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u
        intro twice
        have x := single_le_sum (f:=fun y : ℕ => (y+1).factorization 3)
          (fun y _ => Nat.zero_le _) r
        have y := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1≠0)).1 twice
        omega
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    rcases res with v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    have included : g x∈insert 3 K := by
      rcases mem_insert.mp (gr x hx) with e|hr
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (mem_filter.mp hr).1
    exact uniq x hx y hy (g x) included (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆insert 3 (roots K) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,cap p)≤∏q∈insert 3 (roots K),cap (f q) := by
    calc _ ≤ ∏p∈H,cap (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,cap (f x) := (prod_image (f:=fun x : ℕ => cap (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤∏p∈insert 3 (roots K),cap (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))


end E5RemainderLeaves

namespace E1052ElevenForced
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- A component this close to nine eighths, with at most two ordinary
ternary unit and with the four specified small primes absent, must contain 23. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem twenty_three_near_nine_two {Q : Finset ℕ}
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r)
    (absent : Disjoint Q ({3,5,7,11,17}:Finset ℕ))
    (cost : (∑q∈Q,(q+1).factorization 3)≤2)
    (lo : 9/8-1/(2:ℚ)^50≤E5RemainderLeaves.abundance Q) : 23∈Q := by
  classical
  by_contra n23
  have notQ {p : ℕ} (h : p∈({3,5,7,11,17}:Finset ℕ)) : p∉Q :=
    fun hm => disjoint_left.mp absent hm h
  have hb (p : ℕ) (h : p∈Q) : 1+1/(p:ℚ)≤weight p ∧ weight p≤cap p :=
    weight_bounds (valid p h).1 (valid p h).2.2 (fun e => notQ (by decide : 7∈({3,5,7,11,17}:Finset ℕ)) (e ▸ h))
  have off7 (p : ℕ) (h : p∈Q) : p≠7 := fun e => notQ (by decide) (e ▸ h)
  obtain ⟨L,sub,leaf,path⟩ := E1052FiveLeaves.component_frontier weight
    (fun p h => ⟨(valid p h).1,(valid p h).2.1⟩) closed unique hb
    (fun p hp q hq hd _diff => weight_step (valid p hp).1 (valid p hp).2.2 (off7 p hp)
      (valid q hq).2.2 (off7 q hq) hd _diff)
  let T := L.filter (fun p => 3∣p+1)
  let M := L.filter (fun p => ¬3∣p+1)
  have subT : T⊆Q := (filter_subset _ _).trans sub
  have mform {p : ℕ} (h : p∈M) : ∃e,p+1=2^e := by
    obtain ⟨hL,hn⟩ := mem_filter.mp h
    exact two_pow_of_no_odd_prime (fun c pc c2 hd => hn ((leaf p hL c pc c2 hd) ▸ hd))
  have mers := mersenne_bound weight M (fun p h => (valid p (sub (mem_filter.mp h).1)).1)
    (fun _ h => mform h) (fun p h => ⟨(by positivity : (0:ℚ)<1+1/(p:ℚ)).trans_le
      (hb p (sub (mem_filter.mp h).1)).1,(hb p (sub (mem_filter.mp h).1)).2⟩)
    (by norm_num [weight])
  have large {p : ℕ} (h : p∈T) : 47≤p := by
    by_contra! little
    have t : ∀k : Fin 47,k.val.Prime → k.val≠2 → k.val≠5 → k.val≠11 →
        k.val≠17 → k.val≠23 → 3∣k.val+1 → k.val=29 ∨ k.val=41 := by decide +kernel
    have hm := subT h
    have off {w : ℕ} (hw : w∉Q) : p≠w := fun e => hw (e ▸ hm)
    have bound := t ⟨p,little⟩ (valid p hm).1 (valid p hm).2.1
      (off (w:=5) (notQ (by decide))) (off (w:=11) (notQ (by decide)))
      (off (w:=17) (notQ (by decide))) (off (w:=23) n23) (mem_filter.mp h).2
    change p=29 ∨ p=41 at bound
    rcases bound with rfl|rfl
    · exact notQ (by decide : 5∈({3,5,7,11,17}:Finset ℕ)) (closed 29 hm 5 (by decide) (by decide) (by decide) (by decide))
    · exact notQ (by decide : 7∈({3,5,7,11,17}:Finset ℕ)) (closed 41 hm 7 (by decide) (by decide) (by decide) (by decide))
  let v (p : ℕ) := (p+1).factorization 3
  have one (p : ℕ) (h : p∈T) : 1≤v p :=
    Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
  have sum : (∑p∈T,v p)≤2 :=
    (sum_le_sum_of_subset_of_nonneg subT (fun _ _ _ => Nat.zero_le _)).trans cost
  have cardBound (U : Finset ℕ) (incl : U⊆T) : U.card≤∑p∈U,v p := by
    calc _ = ∑_∈U,(1:ℕ) := by simp
         _ ≤ _ := sum_le_sum (fun p hp => one p (incl hp))
  have two : T.card≤2 := (cardBound T (by rfl)).trans sum
  have pos (p : ℕ) (h : p∈T) : 0≤weight p :=
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (hb p (subT h)).1
  have bySize (U : Finset ℕ) (inc : U⊆T) (c : ℚ) (k : ℕ)
      (sz : U.card≤k) (hc : 1≤c) (all : ∀p∈U,weight p≤c) : (∏p∈U,weight p)≤c^k := by
    calc _ ≤ ∏_∈U,c := prod_le_prod (fun p h => pos p (inc h)) all
         _ = c^U.card := by simp
         _ ≤ _ := pow_le_pow_right₀ hc sz
  have coarse (p : ℕ) (h : p∈T) : weight p≤24/23 :=
    (hb p (subT h)).2.trans ((cap_mono (by decide) (large h)).trans (by norm_num [cap]))
  have mixed : (∏p∈T,weight p)≤(24/23)*(96/95) := by
    by_cases oneLeaf : T.card≤1
    · exact (bySize T (by rfl) (24/23) 1 oneLeaf (by norm_num) coarse).trans (by norm_num)
    have each (p : ℕ) (hp : p∈T) : v p=1 := by
      have x := sum_erase_add T v hp
      have y := cardBound (T.erase p) (erase_subset p T)
      have z := card_erase_of_mem hp
      have w := one p hp
      omega
    have fine (p : ℕ) (hp : p∈T) (off : p≠47) : weight p≤96/95 := by
      have big : 191≤p := by
        by_contra! lt
        have test : ∀j : Fin 191,47≤j.val → j.val≠47 → j.val.Prime →
            (j.val+1).factorization 3=1 →
            (∀q∈(j.val+1).primeFactors,q=2 ∨ q=3) → False := by decide +kernel
        apply test ⟨p,lt⟩ (large hp) off (valid p (subT hp)).1 (each p hp)
        intro q hq
        by_cases isTwo : q=2
        · exact Or.inl isTwo
        · exact Or.inr (leaf p (mem_filter.mp hp).1 q (Nat.prime_of_mem_primeFactors hq)
            isTwo (Nat.dvd_of_mem_primeFactors hq))
      exact (hb p (subT hp)).2.trans ((cap_mono (by decide) big).trans (by norm_num [cap]))
    by_cases has : 47∈T
    · have sz : (T.erase 47).card≤1 := by
        have e := card_erase_of_mem has
        omega
      have tail := bySize (T.erase 47) (erase_subset 47 T) (96/95) 1 sz (by norm_num)
        (fun p hp => fine p (mem_erase.mp hp).2 (mem_erase.mp hp).1)
      rw [pow_one] at tail
      rw [←mul_prod_erase T weight has]
      exact mul_le_mul (coarse 47 has) tail (prod_nonneg (fun p hp => pos p (mem_erase.mp hp).2))
        (by norm_num)
    · exact (bySize T (by rfl) (96/95) 2 two (by norm_num)
        (fun p hp => fine p hp (fun e => has (e ▸ hp)))).trans (by norm_num)
  have split : (∏p∈T,weight p)*(∏p∈M,weight p)=∏p∈L,weight p :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←split] at path
  have pos : 0≤∏p∈M,weight p := prod_nonneg (fun p h =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (hb p (sub (mem_filter.mp h).1)).1)
  have total := path.trans (mul_le_mul mixed mers pos (by norm_num))
  exact (not_lt_of_ge lo) (total.trans_lt (by norm_num [weight,cap]))

end E1052ElevenForced

namespace E11SquareTwoFinite
open Finset E5RemainderLeaves
private def upperLimit : ℚ := 9/8+1/(2:ℚ)^50

structure Inputs (Q : Finset ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤2
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : (9/8-1/(2:ℚ)^50)≤abundance Q
  high : abundance Q≤upperLimit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem remaining {Q K : Finset ℕ} {u : ℕ}
    (sub : K⊆Q) (cost : (∑p∈Q,(p+1).factorization 3)≤2)
    (used : (∑p∈K,(p+1).factorization 3)=u) :
    (∑p∈Q\K,(p+1).factorization 3)≤2-u := by
  have eq : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
    sum_sdiff sub
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_payers {Q K : Finset ℕ}
    (cost : (∑p∈Q\K,(p+1).factorization 3)≤0) :
    ∀p∈Q,3∣p+1 → p∈K := by
  intro p hp pay
  by_contra out
  have hi := single_le_sum (f:=fun k : ℕ => (k+1).factorization 3) (fun k _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨hp,out⟩ : p∈Q\K)
  have one := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) pay
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem fastCert {B K D : Finset ℕ} {hi : ℚ} {f : ℕ→ℕ} (last : ℕ→Prop)
    (z : ℕ) (zpos : 0<z) (atZ : hi<abundance K*(((z:ℚ)+1)/z))
    (cover : ∀ W∈B.powerset,∀ wn : W.Nonempty,∀ e : Fin 32,
      let p:=2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ last p) :
    ∀ W∈B.powerset,∀ wn : W.Nonempty,∀ e : Fin 32,
      let p:=2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ last p := by
  intro W hw wn e
  let p:=2^e.val*(∏q∈W,q)-1
  rcases cover W hw wn e with a|a|a|a|a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · apply Or.inr (Or.inr (Or.inr (Or.inl (atZ.trans_le ?_))))
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
    have hz : (0:ℚ)<z := by exact_mod_cast zpos
    have hp : (0:ℚ)<p := by exact_mod_cast a.1
    apply (div_le_div_iff₀ hz hp).2
    have h : (p:ℚ)≤z := by exact_mod_cast a.2
    change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
    nlinarith only [h]
  · exact Or.inr (Or.inr (Or.inr (Or.inr a)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_factor_cert {B K D : Finset ℕ} {f : ℕ→ℕ} {z : ℕ}
    (last : ℕ→Prop) (factorSet : Finset ℕ) (notprime : ∀p : ℕ,¬p.Prime → last p)
    (cover : ∀W∈B.powerset,∀wn : W.Nonempty,∀e : Fin 32,
       let p:=2^e.val*(∏q∈W,q)-1
       f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨
          ∃d∈factorSet,1<d ∧ d<p ∧ d∣p) :
    ∀W∈B.powerset,∀wn : W.Nonempty,∀e : Fin 32,
       let p:=2^e.val*(∏q∈W,q)-1
       f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ last p := by
  intro W hw wn e
  rcases cover W hw wn e with a|a|a|a|⟨d,_,above,below,dvd⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · apply Or.inr (Or.inr (Or.inr (Or.inr (notprime _ ?_))))
    intro hp
    rcases (Nat.dvd_prime hp).mp dvd with e|e <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node54 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,31} : Finset ℕ)) : False := by
  have used : (∑p∈({23} : Finset ℕ),(p+1).factorization 3)=1 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.one_slot_upper (K:=({23} : Finset ℕ)) (D:=({3,5,7,11,17,31} : Finset ℕ)) (J:=({127,8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=3 then 47 else if x=23 then 121 else 2) sub ban v.valid unused v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(insert 3 (roots ({23} : Finset ℕ)))) (K:=({23} : Finset ℕ)) (D:=({3,5,7,11,17,31} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=3 then 47 else if x=23 then 121 else 2)) (fun p : ℕ => ¬p.Prime) 12 (by decide) (by decide +kernel) (small_factor_cert (B:=(insert 3 (roots ({23} : Finset ℕ)))) (K:=({23} : Finset ℕ)) (D:=({3,5,7,11,17,31} : Finset ℕ)) (f:=(fun x : ℕ => if x=3 then 47 else if x=23 then 121 else 2)) (z:=12) (fun p : ℕ => ¬p.Prime) ({2,3,7}:Finset ℕ) (fun _ h => h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node53 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47,61} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31} : Finset ℕ),(p+1).factorization 3)=1 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.one_slot_upper (K:=({23,31} : Finset ℕ)) (D:=({3,5,7,11,17,47,61} : Finset ℕ)) (J:=({127,8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=3 then 137 else if x=23 then 311 else if x=31 then 311 else 2) sub ban v.valid unused v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(insert 3 (roots ({23,31} : Finset ℕ)))) (K:=({23,31} : Finset ℕ)) (D:=({3,5,7,11,17,47,61} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=3 then 137 else if x=23 then 311 else if x=31 then 311 else 2)) (fun p : ℕ => ¬p.Prime) 22 (by decide) (by decide +kernel) (small_factor_cert (B:=(insert 3 (roots ({23,31} : Finset ℕ)))) (K:=({23,31} : Finset ℕ)) (D:=({3,5,7,11,17,47,61} : Finset ℕ)) (f:=(fun x : ℕ => if x=3 then 137 else if x=23 then 311 else if x=31 then 311 else 2)) (z:=22) (fun p : ℕ => ¬p.Prime) ({2,3,5,7,13}:Finset ℕ) (fun _ h => h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node52 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47,127} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,61} : Finset ℕ),(p+1).factorization 3)=1 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.one_slot_upper (K:=({23,31,61} : Finset ℕ)) (D:=({3,5,7,11,17,47,127} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=3 then 137 else if x=23 then 324 else if x=61 then 324 else 2) sub ban v.valid unused v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(insert 3 (roots ({23,31,61} : Finset ℕ)))) (K:=({23,31,61} : Finset ℕ)) (D:=({3,5,7,11,17,47,127} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=3 then 137 else if x=23 then 324 else if x=61 then 324 else 2)) (fun p : ℕ => ¬p.Prime) 36 (by decide) (by decide +kernel) (small_factor_cert (B:=(insert 3 (roots ({23,31,61} : Finset ℕ)))) (K:=({23,31,61} : Finset ℕ)) (D:=({3,5,7,11,17,47,127} : Finset ℕ)) (f:=(fun x : ℕ => if x=3 then 137 else if x=23 then 324 else if x=61 then 324 else 2)) (z:=36) (fun p : ℕ => ¬p.Prime) ({2,3,5,7,11}:Finset ℕ) (fun _ h => h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node51 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47,137,191} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,61,127} : Finset ℕ),(p+1).factorization 3)=1 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.one_slot_upper (K:=({23,31,61,127} : Finset ℕ)) (D:=({3,5,7,11,17,47,137,191} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=3 then 383 else if x=23 then 367 else if x=61 then 475 else if x=127 then 475 else 2) sub ban v.valid unused v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(insert 3 (roots ({23,31,61,127} : Finset ℕ)))) (K:=({23,31,61,127} : Finset ℕ)) (D:=({3,5,7,11,17,47,137,191} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=3 then 383 else if x=23 then 367 else if x=61 then 475 else if x=127 then 475 else 2)) (fun p : ℕ => ¬p.Prime) 51 (by decide) (by decide +kernel) (small_factor_cert (B:=(insert 3 (roots ({23,31,61,127} : Finset ℕ)))) (K:=({23,31,61,127} : Finset ℕ)) (D:=({3,5,7,11,17,47,137,191} : Finset ℕ)) (f:=(fun x : ℕ => if x=3 then 383 else if x=23 then 367 else if x=61 then 475 else if x=127 then 475 else 2)) (z:=51) (fun p : ℕ => ¬p.Prime) ({2,3,5,7,11}:Finset ℕ) (fun _ h => h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node50 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61,127,191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47,137} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,61,127,191} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,61,127,191} : Finset ℕ)) (D:=({3,5,7,11,17,47,137} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=23 then 367 else if x=61 then 487 else if x=127 then 924 else if x=191 then 924 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,61,127,191} : Finset ℕ))) (K:=({23,31,61,127,191} : Finset ℕ)) (D:=({3,5,7,11,17,47,137} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=23 then 367 else if x=61 then 487 else if x=127 then 924 else if x=191 then 924 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 70 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,61,127,191} : Finset ℕ))) (K:=({23,31,61,127,191} : Finset ℕ)) (D:=({3,5,7,11,17,47,137} : Finset ℕ)) (f:=(fun x : ℕ => if x=23 then 367 else if x=61 then 487 else if x=127 then 924 else if x=191 then 924 else 2)) (z:=70) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,7,11}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node49 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47,137} : Finset ℕ)) : False := by
  by_cases h : 191∈Q
  · apply node50 v ?_ ban
    rw [show ({23,31,61,127,191} : Finset ℕ)=insert 191 ({23,31,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node51 v sub
    rw [show ({3,5,7,11,17,47,137,191} : Finset ℕ)=insert 191 ({3,5,7,11,17,47,137} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node48 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61,127,137} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,61,127,137} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,61,127,137} : Finset ℕ)) (D:=({3,5,7,11,17,47} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=61 then 487 else if x=127 then 518 else if x=137 then 518 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,61,127,137} : Finset ℕ))) (K:=({23,31,61,127,137} : Finset ℕ)) (D:=({3,5,7,11,17,47} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=61 then 487 else if x=127 then 518 else if x=137 then 518 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 82 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,61,127,137} : Finset ℕ))) (K:=({23,31,61,127,137} : Finset ℕ)) (D:=({3,5,7,11,17,47} : Finset ℕ)) (f:=(fun x : ℕ => if x=61 then 487 else if x=127 then 518 else if x=137 then 518 else 2)) (z:=82) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,11}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node47 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47} : Finset ℕ)) : False := by
  by_cases h : 137∈Q
  · apply node48 v ?_ ban
    rw [show ({23,31,61,127,137} : Finset ℕ)=insert 137 ({23,31,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node49 v sub
    rw [show ({3,5,7,11,17,47,137} : Finset ℕ)=insert 137 ({3,5,7,11,17,47} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node46 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,61} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47} : Finset ℕ)) : False := by
  by_cases h : 127∈Q
  · apply node47 v ?_ ban
    rw [show ({23,31,61,127} : Finset ℕ)=insert 127 ({23,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node52 v sub
    rw [show ({3,5,7,11,17,47,127} : Finset ℕ)=insert 127 ({3,5,7,11,17,47} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node45 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,47} : Finset ℕ)) : False := by
  by_cases h : 61∈Q
  · apply node46 v ?_ ban
    rw [show ({23,31,61} : Finset ℕ)=insert 61 ({23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node53 v sub
    rw [show ({3,5,7,11,17,47,61} : Finset ℕ)=insert 61 ({3,5,7,11,17,47} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node44 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,61,127} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47} : Finset ℕ)) (D:=({3,5,7,11,17,61,127} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=23 then 271 else if x=31 then 271 else if x=47 then 271 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47} : Finset ℕ))) (K:=({23,31,47} : Finset ℕ)) (D:=({3,5,7,11,17,61,127} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=23 then 271 else if x=31 then 271 else if x=47 then 271 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 44 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47} : Finset ℕ))) (K:=({23,31,47} : Finset ℕ)) (D:=({3,5,7,11,17,61,127} : Finset ℕ)) (f:=(fun x : ℕ => if x=23 then 271 else if x=31 then 271 else if x=47 then 271 else 2)) (z:=44) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,7,11,13}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node43 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,61} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,127} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,127} : Finset ℕ)) (D:=({3,5,7,11,17,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=23 then 367 else if x=31 then 677 else if x=47 then 677 else if x=127 then 677 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,127} : Finset ℕ))) (K:=({23,31,47,127} : Finset ℕ)) (D:=({3,5,7,11,17,61} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=23 then 367 else if x=31 then 677 else if x=47 then 677 else if x=127 then 677 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 68 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,127} : Finset ℕ))) (K:=({23,31,47,127} : Finset ℕ)) (D:=({3,5,7,11,17,61} : Finset ℕ)) (f:=(fun x : ℕ => if x=23 then 367 else if x=31 then 677 else if x=47 then 677 else if x=127 then 677 else 2)) (z:=68) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,7,11,13}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node42 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,61} : Finset ℕ)) : False := by
  by_cases h : 127∈Q
  · apply node43 v ?_ ban
    rw [show ({23,31,47,127} : Finset ℕ)=insert 127 ({23,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node44 v sub
    rw [show ({3,5,7,11,17,61,127} : Finset ℕ)=insert 127 ({3,5,7,11,17,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node41 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,367,487} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61} : Finset ℕ)) (D:=({3,5,7,11,17,367,487} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=23 then 1237 else if x=47 then 751 else if x=61 then 1237 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61} : Finset ℕ))) (K:=({23,31,47,61} : Finset ℕ)) (D:=({3,5,7,11,17,367,487} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=23 then 1237 else if x=47 then 751 else if x=61 then 1237 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 161 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61} : Finset ℕ))) (K:=({23,31,47,61} : Finset ℕ)) (D:=({3,5,7,11,17,367,487} : Finset ℕ)) (f:=(fun x : ℕ => if x=23 then 1237 else if x=47 then 751 else if x=61 then 1237 else 2)) (z:=161) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,11}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node40 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,487} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,367,751} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,487} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,487} : Finset ℕ)) (D:=({3,5,7,11,17,367,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=23 then 1471 else if x=47 then 1609 else if x=487 then 1609 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,487} : Finset ℕ))) (K:=({23,31,47,61,487} : Finset ℕ)) (D:=({3,5,7,11,17,367,751} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=23 then 1471 else if x=47 then 1609 else if x=487 then 1609 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 242 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,487} : Finset ℕ))) (K:=({23,31,47,61,487} : Finset ℕ)) (D:=({3,5,7,11,17,367,751} : Finset ℕ)) (f:=(fun x : ℕ => if x=23 then 1471 else if x=47 then 1609 else if x=487 then 1609 else 2)) (z:=242) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,7}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node39 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,487,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,367} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,487,751} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,487,751} : Finset ℕ)) (D:=({3,5,7,11,17,367} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=23 then 1471 else if x=487 then 3461 else if x=751 then 3461 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,487,751} : Finset ℕ))) (K:=({23,31,47,61,487,751} : Finset ℕ)) (D:=({3,5,7,11,17,367} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=23 then 1471 else if x=487 then 3461 else if x=751 then 3461 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 359 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,487,751} : Finset ℕ))) (K:=({23,31,47,61,487,751} : Finset ℕ)) (D:=({3,5,7,11,17,367} : Finset ℕ)) (f:=(fun x : ℕ => if x=23 then 1471 else if x=487 then 3461 else if x=751 then 3461 else 2)) (z:=359) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,7,19}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node38 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,487} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,367} : Finset ℕ)) : False := by
  by_cases h : 751∈Q
  · apply node39 v ?_ ban
    rw [show ({23,31,47,61,487,751} : Finset ℕ)=insert 751 ({23,31,47,61,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node40 v sub
    rw [show ({3,5,7,11,17,367,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,367} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node37 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,367} : Finset ℕ)) : False := by
  by_cases h : 487∈Q
  · apply node38 v ?_ ban
    rw [show ({23,31,47,61,487} : Finset ℕ)=insert 487 ({23,31,47,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node41 v sub
    rw [show ({3,5,7,11,17,367,487} : Finset ℕ)=insert 487 ({3,5,7,11,17,367} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node36 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,733,751} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367} : Finset ℕ)) (D:=({3,5,7,11,17,487,733,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=47 then 1889 else if x=61 then 1889 else if x=367 then 1889 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367} : Finset ℕ))) (K:=({23,31,47,61,367} : Finset ℕ)) (D:=({3,5,7,11,17,487,733,751} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=47 then 1889 else if x=61 then 1889 else if x=367 then 1889 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 290 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367} : Finset ℕ))) (K:=({23,31,47,61,367} : Finset ℕ)) (D:=({3,5,7,11,17,487,733,751} : Finset ℕ)) (f:=(fun x : ℕ => if x=47 then 1889 else if x=61 then 1889 else if x=367 then 1889 else 2)) (z:=290) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node35 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,733} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,751} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,751} : Finset ℕ)) (D:=({3,5,7,11,17,487,733} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=61 then 1951 else if x=367 then 4875 else if x=751 then 4875 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,751} : Finset ℕ))) (K:=({23,31,47,61,367,751} : Finset ℕ)) (D:=({3,5,7,11,17,487,733} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=61 then 1951 else if x=367 then 4875 else if x=751 then 4875 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 473 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,751} : Finset ℕ))) (K:=({23,31,47,61,367,751} : Finset ℕ)) (D:=({3,5,7,11,17,487,733} : Finset ℕ)) (f:=(fun x : ℕ => if x=61 then 1951 else if x=367 then 4875 else if x=751 then 4875 else 2)) (z:=473) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,19}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node34 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,733} : Finset ℕ)) : False := by
  by_cases h : 751∈Q
  · apply node35 v ?_ ban
    rw [show ({23,31,47,61,367,751} : Finset ℕ)=insert 751 ({23,31,47,61,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node36 v sub
    rw [show ({3,5,7,11,17,487,733,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,487,733} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node33 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,751} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733} : Finset ℕ)) (D:=({3,5,7,11,17,487,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=47 then 5077 else if x=61 then 1951 else if x=733 then 5077 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733} : Finset ℕ))) (K:=({23,31,47,61,367,733} : Finset ℕ)) (D:=({3,5,7,11,17,487,751} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=47 then 5077 else if x=61 then 1951 else if x=733 then 5077 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 481 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733} : Finset ℕ))) (K:=({23,31,47,61,367,733} : Finset ℕ)) (D:=({3,5,7,11,17,487,751} : Finset ℕ)) (f:=(fun x : ℕ => if x=47 then 5077 else if x=61 then 1951 else if x=733 then 5077 else 2)) (z:=481) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,31}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node32 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,1951} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751} : Finset ℕ)) (D:=({3,5,7,11,17,487,1951} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=61 then 26755 else if x=733 then 26755 else if x=751 then 6007 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751} : Finset ℕ))) (K:=({23,31,47,61,367,733,751} : Finset ℕ)) (D:=({3,5,7,11,17,487,1951} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=61 then 26755 else if x=733 then 26755 else if x=751 then 6007 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 1340 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751} : Finset ℕ))) (K:=({23,31,47,61,367,733,751} : Finset ℕ)) (D:=({3,5,7,11,17,487,1951} : Finset ℕ)) (f:=(fun x : ℕ => if x=61 then 26755 else if x=733 then 26755 else if x=751 then 6007 else 2)) (z:=1340) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,11,19,37}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node31 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007,8191} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,8191} : Finset ℕ)) (J:=({131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=733 then 46486 else if x=751 then 46486 else if x=1951 then 15607 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,8191} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 46486 else if x=751 then 46486 else if x=1951 then 15607 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 4286 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,8191} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 46486 else if x=751 then 46486 else if x=1951 then 15607 else 2)) (z:=4286) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,7,11}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node30 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007,15607,16381} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,8191} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,15607,16381} : Finset ℕ)) (J:=({131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=733 then 86845 else if x=751 then 86845 else if x=1951 then 86845 else if x=8191 then 86845 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,15607,16381} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 86845 else if x=751 then 86845 else if x=1951 then 86845 else if x=8191 then 86845 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 8992 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,15607,16381} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 86845 else if x=751 then 86845 else if x=1951 then 86845 else if x=8191 then 86845 else 2)) (z:=8992) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,7,149}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node29 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007,15607} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,15607} : Finset ℕ)) (J:=({131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=733 then 260130 else if x=751 then 260130 else if x=1951 then 249727 else if x=16381 then 260130 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,15607} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 260130 else if x=751 then 260130 else if x=1951 then 249727 else if x=16381 then 260130 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 19937 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007,15607} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 260130 else if x=751 then 260130 else if x=1951 then 249727 else if x=16381 then 260130 else 2)) (z:=19937) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,7,17,97,149,181}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node28 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007,15607} : Finset ℕ)) : False := by
  by_cases h : 16381∈Q
  · apply node29 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ)=insert 16381 ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node30 v sub
    rw [show ({3,5,7,11,17,487,6007,15607,16381} : Finset ℕ)=insert 16381 ({3,5,7,11,17,487,6007,15607} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node27 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007} : Finset ℕ)) (J:=({131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=733 then 293880 else if x=751 then 293880 else if x=8191 then 262111 else if x=15607 then 293880 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 293880 else if x=751 then 293880 else if x=8191 then 262111 else if x=15607 then 293880 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 21218 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ)) (D:=({3,5,7,11,17,487,6007} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 293880 else if x=751 then 293880 else if x=8191 then 262111 else if x=15607 then 293880 else 2)) (z:=21218) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,7,17,97}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node26 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007} : Finset ℕ)) : False := by
  by_cases h : 15607∈Q
  · apply node27 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ)=insert 15607 ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node28 v sub
    rw [show ({3,5,7,11,17,487,6007,15607} : Finset ℕ)=insert 15607 ({3,5,7,11,17,487,6007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node25 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,6007} : Finset ℕ)) : False := by
  by_cases h : 8191∈Q
  · apply node26 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)=insert 8191 ({23,31,47,61,367,733,751,1951} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node31 v sub
    rw [show ({3,5,7,11,17,487,6007,8191} : Finset ℕ)=insert 8191 ({3,5,7,11,17,487,6007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node24 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,15607} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,6007} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)) (D:=({3,5,7,11,17,487,15607} : Finset ℕ)) (J:=({131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=733 then 125687 else if x=1951 then 125687 else if x=6007 then 125687 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)) (D:=({3,5,7,11,17,487,15607} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 125687 else if x=1951 then 125687 else if x=6007 then 125687 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 14965 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)) (D:=({3,5,7,11,17,487,15607} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 125687 else if x=1951 then 125687 else if x=6007 then 125687 else 2)) (z:=14965) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,17,149}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node23 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,499423,524287} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)) (D:=({3,5,7,11,17,487,499423,524287} : Finset ℕ)) (J:=(∅ : Finset ℕ))
    (fun x : ℕ => if x=733 then 2190045 else if x=6007 then 2190045 else if x=15607 then 2190045 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)) (D:=({3,5,7,11,17,487,499423,524287} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 2190045 else if x=6007 then 2190045 else if x=15607 then 2190045 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 364016 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)) (D:=({3,5,7,11,17,487,499423,524287} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 2190045 else if x=6007 then 2190045 else if x=15607 then 2190045 else 2)) (z:=364016) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,1103}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node22 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,499423} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ)) (D:=({3,5,7,11,17,487,499423} : Finset ℕ)) (J:=(∅ : Finset ℕ))
    (fun x : ℕ => if x=733 then 8806261 else if x=6007 then 9913928 else if x=15607 then 9913928 else if x=524287 then 9913928 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ)) (D:=({3,5,7,11,17,487,499423} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 8806261 else if x=6007 then 9913928 else if x=15607 then 9913928 else if x=524287 then 9913928 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 1190800 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ)) (D:=({3,5,7,11,17,487,499423} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 8806261 else if x=6007 then 9913928 else if x=15607 then 9913928 else if x=524287 then 9913928 else 2)) (z:=1190800) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,7,59,1103}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node21 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487,499423} : Finset ℕ)) : False := by
  by_cases h : 524287∈Q
  · apply node22 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ)=insert 524287 ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node23 v sub
    rw [show ({3,5,7,11,17,487,499423,524287} : Finset ℕ)=insert 524287 ({3,5,7,11,17,487,499423} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node20 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ)) (D:=({3,5,7,11,17,487} : Finset ℕ)) (J:=(∅ : Finset ℕ))
    (fun x : ℕ => if x=733 then 8137115 else if x=6007 then 8137115 else if x=499423 then 8137115 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ)) (D:=({3,5,7,11,17,487} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=733 then 8137115 else if x=6007 then 8137115 else if x=499423 then 8137115 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 1342618 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ))) (K:=({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ)) (D:=({3,5,7,11,17,487} : Finset ℕ)) (f:=(fun x : ℕ => if x=733 then 8137115 else if x=6007 then 8137115 else if x=499423 then 8137115 else 2)) (z:=1342618) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,7,1103}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node19 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  by_cases h : 499423∈Q
  · apply node20 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ)=insert 499423 ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node21 v sub
    rw [show ({3,5,7,11,17,487,499423} : Finset ℕ)=insert 499423 ({3,5,7,11,17,487} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node18 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  by_cases h : 15607∈Q
  · apply node19 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)=insert 15607 ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node24 v sub
    rw [show ({3,5,7,11,17,487,15607} : Finset ℕ)=insert 15607 ({3,5,7,11,17,487} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node17 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751,1951} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  by_cases h : 6007∈Q
  · apply node18 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)=insert 6007 ({23,31,47,61,367,733,751,1951} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node25 v sub
    rw [show ({3,5,7,11,17,487,6007} : Finset ℕ)=insert 6007 ({3,5,7,11,17,487} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node16 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  by_cases h : 1951∈Q
  · apply node17 v ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951} : Finset ℕ)=insert 1951 ({23,31,47,61,367,733,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node32 v sub
    rw [show ({3,5,7,11,17,487,1951} : Finset ℕ)=insert 1951 ({3,5,7,11,17,487} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node15 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,733} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  by_cases h : 751∈Q
  · apply node16 v ?_ ban
    rw [show ({23,31,47,61,367,733,751} : Finset ℕ)=insert 751 ({23,31,47,61,367,733} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node33 v sub
    rw [show ({3,5,7,11,17,487,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,487} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node14 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,487} : Finset ℕ)) : False := by
  by_cases h : 733∈Q
  · apply node15 v ?_ ban
    rw [show ({23,31,47,61,367,733} : Finset ℕ)=insert 733 ({23,31,47,61,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node34 v sub
    rw [show ({3,5,7,11,17,487,733} : Finset ℕ)=insert 733 ({3,5,7,11,17,487} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node13 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,733,751} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,487} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,487} : Finset ℕ)) (D:=({3,5,7,11,17,733,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=47 then 5333 else if x=367 then 5333 else if x=487 then 5333 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,487} : Finset ℕ))) (K:=({23,31,47,61,367,487} : Finset ℕ)) (D:=({3,5,7,11,17,733,751} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=47 then 5333 else if x=367 then 5333 else if x=487 then 5333 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 719 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,487} : Finset ℕ))) (K:=({23,31,47,61,367,487} : Finset ℕ)) (D:=({3,5,7,11,17,733,751} : Finset ℕ)) (f:=(fun x : ℕ => if x=47 then 5333 else if x=367 then 5333 else if x=487 then 5333 else 2)) (z:=719) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,7,31}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node12 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,733} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,487,751} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,487,751} : Finset ℕ)) (D:=({3,5,7,11,17,733} : Finset ℕ)) (J:=({131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=367 then 155173 else if x=487 then 155173 else if x=751 then 155173 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,487,751} : Finset ℕ))) (K:=({23,31,47,61,367,487,751} : Finset ℕ)) (D:=({3,5,7,11,17,733} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=367 then 155173 else if x=487 then 155173 else if x=751 then 155173 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 17316 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,487,751} : Finset ℕ))) (K:=({23,31,47,61,367,487,751} : Finset ℕ)) (D:=({3,5,7,11,17,733} : Finset ℕ)) (f:=(fun x : ℕ => if x=367 then 155173 else if x=487 then 155173 else if x=751 then 155173 else 2)) (z:=17316) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({3,5,7,97}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node11 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,733} : Finset ℕ)) : False := by
  by_cases h : 751∈Q
  · apply node12 v ?_ ban
    rw [show ({23,31,47,61,367,487,751} : Finset ℕ)=insert 751 ({23,31,47,61,367,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node13 v sub
    rw [show ({3,5,7,11,17,733,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,733} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node10 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487,733} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,131071} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,487,733} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,487,733} : Finset ℕ)) (D:=({3,5,7,11,17,131071} : Finset ℕ)) (J:=({524287} : Finset ℕ))
    (fun x : ℕ => if x=47 then 137803 else if x=487 then 591925 else if x=733 then 591925 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,487,733} : Finset ℕ))) (K:=({23,31,47,61,367,487,733} : Finset ℕ)) (D:=({3,5,7,11,17,131071} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=47 then 137803 else if x=487 then 591925 else if x=733 then 591925 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 39850 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,487,733} : Finset ℕ))) (K:=({23,31,47,61,367,487,733} : Finset ℕ)) (D:=({3,5,7,11,17,131071} : Finset ℕ)) (f:=(fun x : ℕ => if x=47 then 137803 else if x=487 then 591925 else if x=733 then 591925 else 2)) (z:=39850) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,17,23}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node9 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487,733,131071} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17,137803} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,487,733,131071} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,487,733,131071} : Finset ℕ)) (D:=({3,5,7,11,17,137803} : Finset ℕ)) (J:=({524287} : Finset ℕ))
    (fun x : ℕ => if x=47 then 586439 else if x=487 then 586439 else if x=733 then 586439 else if x=131071 then 586439 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,487,733,131071} : Finset ℕ))) (K:=({23,31,47,61,367,487,733,131071} : Finset ℕ)) (D:=({3,5,7,11,17,137803} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=47 then 586439 else if x=487 then 586439 else if x=733 then 586439 else if x=131071 then 586439 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 57260 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,487,733,131071} : Finset ℕ))) (K:=({23,31,47,61,367,487,733,131071} : Finset ℕ)) (D:=({3,5,7,11,17,137803} : Finset ℕ)) (f:=(fun x : ℕ => if x=47 then 586439 else if x=487 then 586439 else if x=733 then 586439 else if x=131071 then 586439 else 2)) (z:=57260) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,11,17,23}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node8 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487,733,131071,137803} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  have used : (∑p∈({23,31,47,61,367,487,733,131071,137803} : Finset ℕ),(p+1).factorization 3)=2 := by decide +kernel
  have unused := remaining sub v.cost used
  have bounded := E5RemainderLeaves.finite_upper (K:=({23,31,47,61,367,487,733,131071,137803} : Finset ℕ)) (D:=({3,5,7,11,17} : Finset ℕ)) (J:=({524287} : Finset ℕ))
    (fun x : ℕ => if x=487 then 939710 else if x=131071 then 939710 else if x=137803 then 939710 else 2) sub ban v.valid (no_payers unused) v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fastCert (B:=(roots ({23,31,47,61,367,487,733,131071,137803} : Finset ℕ))) (K:=({23,31,47,61,367,487,733,131071,137803} : Finset ℕ)) (D:=({3,5,7,11,17} : Finset ℕ)) (hi:=upperLimit) (f:=(fun x : ℕ => if x=487 then 939710 else if x=131071 then 939710 else if x=137803 then 939710 else 2)) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) 97970 (by decide) (by decide +kernel) (small_factor_cert (B:=(roots ({23,31,47,61,367,487,733,131071,137803} : Finset ℕ))) (K:=({23,31,47,61,367,487,733,131071,137803} : Finset ℕ)) (D:=({3,5,7,11,17} : Finset ℕ)) (f:=(fun x : ℕ => if x=487 then 939710 else if x=131071 then 939710 else if x=137803 then 939710 else 2)) (z:=97970) (fun p : ℕ => p%3≠1 ∨ ¬p.Prime) ({2,3,5,11,23}:Finset ℕ) (fun _ h => Or.inr h) (by decide +kernel)))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node7 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487,733,131071} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 137803∈Q
  · apply node8 v ?_ ban
    rw [show ({23,31,47,61,367,487,733,131071,137803} : Finset ℕ)=insert 137803 ({23,31,47,61,367,487,733,131071} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node9 v sub
    rw [show ({3,5,7,11,17,137803} : Finset ℕ)=insert 137803 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node6 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487,733} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 131071∈Q
  · apply node7 v ?_ ban
    rw [show ({23,31,47,61,367,487,733,131071} : Finset ℕ)=insert 131071 ({23,31,47,61,367,487,733} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node10 v sub
    rw [show ({3,5,7,11,17,131071} : Finset ℕ)=insert 131071 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node5 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367,487} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 733∈Q
  · apply node6 v ?_ ban
    rw [show ({23,31,47,61,367,487,733} : Finset ℕ)=insert 733 ({23,31,47,61,367,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node11 v sub
    rw [show ({3,5,7,11,17,733} : Finset ℕ)=insert 733 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node4 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61,367} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 487∈Q
  · apply node5 v ?_ ban
    rw [show ({23,31,47,61,367,487} : Finset ℕ)=insert 487 ({23,31,47,61,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node14 v sub
    rw [show ({3,5,7,11,17,487} : Finset ℕ)=insert 487 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node3 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47,61} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 367∈Q
  · apply node4 v ?_ ban
    rw [show ({23,31,47,61,367} : Finset ℕ)=insert 367 ({23,31,47,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node37 v sub
    rw [show ({3,5,7,11,17,367} : Finset ℕ)=insert 367 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node2 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31,47} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 61∈Q
  · apply node3 v ?_ ban
    rw [show ({23,31,47,61} : Finset ℕ)=insert 61 ({23,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node42 v sub
    rw [show ({3,5,7,11,17,61} : Finset ℕ)=insert 61 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node1 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23,31} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 47∈Q
  · apply node2 v ?_ ban
    rw [show ({23,31,47} : Finset ℕ)=insert 47 ({23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node45 v sub
    rw [show ({3,5,7,11,17,47} : Finset ℕ)=insert 47 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node0 {Q : Finset ℕ} (v : Inputs Q) (sub : ({23} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,11,17} : Finset ℕ)) : False := by
  by_cases h : 31∈Q
  · apply node1 v ?_ ban
    rw [show ({23,31} : Finset ℕ)=insert 31 ({23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node54 v sub
    rw [show ({3,5,7,11,17,31} : Finset ℕ)=insert 31 ({3,5,7,11,17} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (v : Inputs Q) (h23 : 23∈Q)
    (ban : Disjoint Q ({3,5,7,11,17}:Finset ℕ)) : False := by
  exact node0 v (by simpa using h23) ban

end E11SquareTwoFinite

namespace E11SquareEndpoint
open Finset E5RemainderLeaves
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_charges_impossible {Q : Finset ℕ}
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (away : Disjoint Q ({3,5,7,11,17}:Finset ℕ))
    (cost : (∑p∈Q,(p+1).factorization 3)≤2)
    (low : (9/8-1/(2:ℚ)^50)≤abundance Q)
    (high : abundance Q≤9/8+1/(2:ℚ)^50) : False := by
  have h := E1052ElevenForced.twenty_three_near_nine_two valid closed unique away cost low
  exact E11SquareTwoFinite.exclusion ⟨valid,cost,closed,unique,square,low,high⟩ h away
end E11SquareEndpoint

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30) (gsize : 2≤g ∧ g≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ ¬p.Prime) :
    abundance Q≤abundance K*(((∏q∈roots K,cap (f q))*cap g^t)*
      ((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆roots K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      (if wn : (W p).Nonempty then f ((W p).min' wn) else g)≤p := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^30 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change b≤p
    by_contra! small
    have eBound : (p+1).factorization 2<32 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z
    · omega
    · have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact (ok p rem).1 z
    · exact (ok p rem).2.1 z
    · exact (not_lt_of_ge (ok p rem).2.2) z
    · exact z vp.1
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆roots K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈O,cap (f (code p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p (sO hp)).two_le))
          (fun p hp => cap_anti (sizes _ (lab p hp)).1 (thresh p hp))
         _ = ∏q∈O.image code,cap (f q) := (prod_image (f:=fun q : ℕ => cap (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,cap p)≤cap g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,cap g := prod_le_prod
           (fun p hp => zero_le_one.trans (one_cap (lempr p (sT hp)).two_le))
           (fun p hp => cap_anti gsize.1 (by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp)))
         _ = cap g^Vt.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈roots K,cap (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,cap p := prod_nonneg (fun p h => zero_le_one.trans (one_cap (lempr p (sT h)).two_le))
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,cap p)*(∏p∈Vt,cap p)=∏p∈H,cap p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈roots K,cap (f q))*cap g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E11BalancedNumeric
open Finset E5RemainderLeaves

def low : ℚ := 81/64-1/(2:ℚ)^50
def high : ℚ := 81/64+1/(2:ℚ)^50

structure Inputs (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : low≤abundance Q
  upper : abundance Q≤high

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node {Q K D : Finset ℕ} {v : ℕ} (h : Inputs Q v)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : roots K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ high<abundance K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : high<abundance K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(536870912/536870908)))<low) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.cost
    omega
  have s : ∀q∈roots K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=high) (t:=t) (g:=g)
    f sub ban h.valid budget h.closed h.unique h.square h.upper jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.lower) (ready.trans_lt gap)

end E11BalancedNumeric

namespace E11BalancedNo23
open Finset E5RemainderLeaves E11BalancedNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 53 6 (fun q : ℕ => if q=11 then 104 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n45 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 7 (fun q : ℕ => if q=11 then 73 else if q=47 then 73 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n44 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n45 h ?_ ban
    rw [show ({11,47} : Finset ℕ)=insert 47 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n46 h inc
    rw [show ({3,5,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n43 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43} : Finset ℕ) ({2,5} : Finset ℕ)
    3 71 7 (fun q : ℕ => if q=43 then 80 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,53} : Finset ℕ) ({2} : Finset ℕ)
    0 2 8 (fun q : ℕ => if q=43 then 45 else if q=53 then 45 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n41 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n42 h ?_ ban
    rw [show ({11,43,53} : Finset ℕ)=insert 53 ({11,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n43 h inc
    rw [show ({3,5,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n40 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 9 (fun q : ℕ => if q=43 then 125 else if q=47 then 125 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n39 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n40 h ?_ ban
    rw [show ({11,43,47} : Finset ℕ)=insert 47 ({11,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n41 h inc
    rw [show ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n39 h ?_ ban
    rw [show ({11,43} : Finset ℕ)=insert 43 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n44 h inc
    rw [show ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n37 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 100 8 (fun q : ℕ => if q=11 then 100 else if q=31 then 100 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n36 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 93 9 (fun q : ℕ => if q=11 then 93 else if q=31 then 93 else if q=71 then 93 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n35 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n36 h ?_ ban
    rw [show ({11,31,71} : Finset ℕ)=insert 71 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n37 h inc
    rw [show ({3,5,7,17,23,43,47,53,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n34 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    3 107 9 (fun q : ℕ => if q=11 then 131 else if q=61 then 152 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n33 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,61,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 114 11 (fun q : ℕ => if q=11 then 114 else if q=61 then 114 else if q=71 then 114 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n32 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n33 h ?_ ban
    rw [show ({11,31,61,71} : Finset ℕ)=insert 71 ({11,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n34 h inc
    rw [show ({3,5,7,17,23,43,47,53,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n32 h ?_ ban
    rw [show ({11,31,61} : Finset ℕ)=insert 61 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n35 h inc
    rw [show ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n30 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,53} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 9 (fun q : ℕ => if q=11 then 82 else if q=31 then 61 else if q=53 then 82 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n29 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n30 h ?_ ban
    rw [show ({11,31,53} : Finset ℕ)=insert 53 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n31 h inc
    rw [show ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 126 9 (fun q : ℕ => if q=11 then 126 else if q=31 then 126 else if q=47 then 126 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,47,71} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 11 (fun q : ℕ => if q=11 then 122 else if q=31 then 122 else if q=47 then 122 else if q=71 then 122 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n26 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n27 h ?_ ban
    rw [show ({11,31,47,71} : Finset ℕ)=insert 71 ({11,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n28 h inc
    rw [show ({3,5,7,17,23,43,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,43,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n25 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,47,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 166 12 (fun q : ℕ => if q=11 then 131 else if q=47 then 166 else if q=61 then 166 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n24 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,47,61,71} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 14 (fun q : ℕ => if q=11 then 162 else if q=47 then 162 else if q=61 then 162 else if q=71 then 162 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n23 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n24 h ?_ ban
    rw [show ({11,31,47,61,71} : Finset ℕ)=insert 71 ({11,31,47,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n25 h inc
    rw [show ({3,5,7,17,23,43,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n23 h ?_ ban
    rw [show ({11,31,47,61} : Finset ℕ)=insert 61 ({11,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n26 h inc
    rw [show ({3,5,7,17,23,43,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n21 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n22 h ?_ ban
    rw [show ({11,31,47} : Finset ℕ)=insert 47 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n29 h inc
    rw [show ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n20 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 107 10 (fun q : ℕ => if q=31 then 185 else if q=43 then 185 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 126 12 (fun q : ℕ => if q=31 then 126 else if q=43 then 126 else if q=71 then 126 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n19 h ?_ ban
    rw [show ({11,31,43,71} : Finset ℕ)=insert 71 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n20 h inc
    rw [show ({3,5,7,17,23,47,53,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,71,83,107,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61} : Finset ℕ) ({2,5,11} : Finset ℕ)
    3 163 12 (fun q : ℕ => if q=43 then 163 else if q=61 then 163 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n16 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61,107} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61,107} : Finset ℕ) ({2,5} : Finset ℕ)
    0 2 14 (fun q : ℕ => if q=43 then 115 else if q=61 then 115 else if q=107 then 115 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 107∈Q
  · apply n16 h ?_ ban
    rw [show ({11,31,43,61,107} : Finset ℕ)=insert 107 ({11,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n17 h inc
    rw [show ({3,5,7,17,23,47,53,67,71,83,107,331,661} : Finset ℕ)=insert 107 ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61,71} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 169 15 (fun q : ℕ => if q=43 then 169 else if q=61 then 169 else if q=71 then 169 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n13 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n14 h ?_ ban
    rw [show ({11,31,43,61,71} : Finset ℕ)=insert 71 ({11,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n15 h inc
    rw [show ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n12 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n13 h ?_ ban
    rw [show ({11,31,43,61} : Finset ℕ)=insert 61 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n18 h inc
    rw [show ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,53} : Finset ℕ) ({2,3,5} : Finset ℕ)
    0 2 12 (fun q : ℕ => if q=31 then 61 else if q=43 then 152 else if q=53 then 152 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n11 h ?_ ban
    rw [show ({11,31,43,53} : Finset ℕ)=insert 53 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n12 h inc
    rw [show ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 177 13 (fun q : ℕ => if q=31 then 177 else if q=43 then 177 else if q=47 then 177 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n8 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,47,71} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 16 (fun q : ℕ => if q=31 then 188 else if q=43 then 188 else if q=47 then 188 else if q=71 then 188 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n8 h ?_ ban
    rw [show ({11,31,43,47,71} : Finset ℕ)=insert 71 ({11,31,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n9 h inc
    rw [show ({3,5,7,17,23,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,47,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 191 17 (fun q : ℕ => if q=43 then 257 else if q=47 then 281 else if q=61 then 431 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n5 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,47,61,71} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 23 (fun q : ℕ => if q=43 then 309 else if q=47 then 309 else if q=61 then 309 else if q=71 then 283 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n4 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n5 h ?_ ban
    rw [show ({11,31,43,47,61,71} : Finset ℕ)=insert 71 ({11,31,43,47,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n6 h inc
    rw [show ({3,5,7,17,23,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n4 h ?_ ban
    rw [show ({11,31,43,47,61} : Finset ℕ)=insert 61 ({11,31,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n7 h inc
    rw [show ({3,5,7,17,23,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n2 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n3 h ?_ ban
    rw [show ({11,31,43,47} : Finset ℕ)=insert 47 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n10 h inc
    rw [show ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n1 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n2 h ?_ ban
    rw [show ({11,31,43} : Finset ℕ)=insert 43 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n21 h inc
    rw [show ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 31∈Q
  · apply n1 h ?_ ban
    rw [show ({11,31} : Finset ℕ)=insert 31 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n38 h inc
    rw [show ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := n0 h (by simpa using has) ban
end E11BalancedNo23

namespace E11BalancedNo31
open Finset E5RemainderLeaves E11BalancedNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 53 6 (fun q : ℕ => if q=11 then 104 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 7 (fun q : ℕ => if q=11 then 73 else if q=47 then 73 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n16 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n17 h ?_ ban
    rw [show ({11,47} : Finset ℕ)=insert 47 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n18 h inc
    rw [show ({3,5,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43} : Finset ℕ) ({2,5} : Finset ℕ)
    3 71 7 (fun q : ℕ => if q=43 then 80 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,53} : Finset ℕ) ({2} : Finset ℕ)
    0 2 8 (fun q : ℕ => if q=43 then 45 else if q=53 then 45 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n13 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n14 h ?_ ban
    rw [show ({11,43,53} : Finset ℕ)=insert 53 ({11,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n15 h inc
    rw [show ({3,5,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n12 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 9 (fun q : ℕ => if q=43 then 125 else if q=47 then 125 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n12 h ?_ ban
    rw [show ({11,43,47} : Finset ℕ)=insert 47 ({11,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n13 h inc
    rw [show ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n11 h ?_ ban
    rw [show ({11,43} : Finset ℕ)=insert 43 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n16 h inc
    rw [show ({3,5,7,17,23,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    2 71 8 (fun q : ℕ => if q=11 then 119 else if q=23 then 119 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n8 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,47} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 117 11 (fun q : ℕ => if q=11 then 117 else if q=23 then 117 else if q=47 then 117 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n8 h ?_ ban
    rw [show ({11,23,47} : Finset ℕ)=insert 47 ({11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n9 h inc
    rw [show ({3,5,7,17,31,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,31,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    2 120 11 (fun q : ℕ => if q=23 then 120 else if q=43 then 120 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n5 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 13 (fun q : ℕ => if q=23 then 114 else if q=43 then 114 else if q=71 then 114 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n4 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n5 h ?_ ban
    rw [show ({11,23,43,71} : Finset ℕ)=insert 71 ({11,23,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n6 h inc
    rw [show ({3,5,7,17,31,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43,47} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 15 (fun q : ℕ => if q=23 then 137 else if q=43 then 192 else if q=47 then 192 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n2 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n3 h ?_ ban
    rw [show ({11,23,43,47} : Finset ℕ)=insert 47 ({11,23,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n4 h inc
    rw [show ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n1 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n2 h ?_ ban
    rw [show ({11,23,43} : Finset ℕ)=insert 43 ({11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n7 h inc
    rw [show ({3,5,7,17,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 23∈Q
  · apply n1 h ?_ ban
    rw [show ({11,23} : Finset ℕ)=insert 23 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n10 h inc
    rw [show ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)=insert 23 ({3,5,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := n0 h (by simpa using has) ban
end E11BalancedNo31

namespace E11BalancedNo47
open Finset E5RemainderLeaves E11BalancedNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n84 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 53 6 (fun q : ℕ => if q=11 then 104 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n83 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43} : Finset ℕ) ({2,5} : Finset ℕ)
    3 71 7 (fun q : ℕ => if q=43 then 80 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n82 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,53} : Finset ℕ) ({2} : Finset ℕ)
    0 2 8 (fun q : ℕ => if q=43 then 45 else if q=53 then 45 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n81 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n82 h ?_ ban
    rw [show ({11,43,53} : Finset ℕ)=insert 53 ({11,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n83 h inc
    rw [show ({3,5,7,17,23,31,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n80 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n81 h ?_ ban
    rw [show ({11,43} : Finset ℕ)=insert 43 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n84 h inc
    rw [show ({3,5,7,17,23,31,43,47,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n79 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 100 8 (fun q : ℕ => if q=11 then 100 else if q=31 then 100 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n78 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 93 9 (fun q : ℕ => if q=11 then 93 else if q=31 then 93 else if q=71 then 93 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n77 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n78 h ?_ ban
    rw [show ({11,31,71} : Finset ℕ)=insert 71 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n79 h inc
    rw [show ({3,5,7,17,23,43,47,53,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n76 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    3 107 9 (fun q : ℕ => if q=11 then 131 else if q=61 then 152 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n75 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,61,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 114 11 (fun q : ℕ => if q=11 then 114 else if q=61 then 114 else if q=71 then 114 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n74 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n75 h ?_ ban
    rw [show ({11,31,61,71} : Finset ℕ)=insert 71 ({11,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n76 h inc
    rw [show ({3,5,7,17,23,43,47,53,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n73 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n74 h ?_ ban
    rw [show ({11,31,61} : Finset ℕ)=insert 61 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n77 h inc
    rw [show ({3,5,7,17,23,43,47,53,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n72 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,53} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 9 (fun q : ℕ => if q=11 then 82 else if q=31 then 61 else if q=53 then 82 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n71 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n72 h ?_ ban
    rw [show ({11,31,53} : Finset ℕ)=insert 53 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n73 h inc
    rw [show ({3,5,7,17,23,43,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n70 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
    3 107 10 (fun q : ℕ => if q=31 then 185 else if q=43 then 185 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n69 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,71} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 126 12 (fun q : ℕ => if q=31 then 126 else if q=43 then 126 else if q=71 then 126 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n68 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n69 h ?_ ban
    rw [show ({11,31,43,71} : Finset ℕ)=insert 71 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n70 h inc
    rw [show ({3,5,7,17,23,47,53,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n67 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,71,83,107,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61} : Finset ℕ) ({2,5,11} : Finset ℕ)
    3 163 12 (fun q : ℕ => if q=43 then 163 else if q=61 then 163 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n66 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61,107} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61,107} : Finset ℕ) ({2,5} : Finset ℕ)
    0 2 14 (fun q : ℕ => if q=43 then 115 else if q=61 then 115 else if q=107 then 115 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n65 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 107∈Q
  · apply n66 h ?_ ban
    rw [show ({11,31,43,61,107} : Finset ℕ)=insert 107 ({11,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n67 h inc
    rw [show ({3,5,7,17,23,47,53,67,71,83,107,331,661} : Finset ℕ)=insert 107 ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n64 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61,71} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 169 15 (fun q : ℕ => if q=43 then 169 else if q=61 then 169 else if q=71 then 169 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n63 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n64 h ?_ ban
    rw [show ({11,31,43,61,71} : Finset ℕ)=insert 71 ({11,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n65 h inc
    rw [show ({3,5,7,17,23,47,53,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n62 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n63 h ?_ ban
    rw [show ({11,31,43,61} : Finset ℕ)=insert 61 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n68 h inc
    rw [show ({3,5,7,17,23,47,53,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n61 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,53} : Finset ℕ) ({2,3,5} : Finset ℕ)
    0 2 12 (fun q : ℕ => if q=31 then 61 else if q=43 then 152 else if q=53 then 152 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n60 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 53∈Q
  · apply n61 h ?_ ban
    rw [show ({11,31,43,53} : Finset ℕ)=insert 53 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n62 h inc
    rw [show ({3,5,7,17,23,47,53,67,83,331,661} : Finset ℕ)=insert 53 ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n59 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n60 h ?_ ban
    rw [show ({11,31,43} : Finset ℕ)=insert 43 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n71 h inc
    rw [show ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n58 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 31∈Q
  · apply n59 h ?_ ban
    rw [show ({11,31} : Finset ℕ)=insert 31 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n80 h inc
    rw [show ({3,5,7,17,23,31,47,67,83,331,661} : Finset ℕ)=insert 31 ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n57 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    2 71 8 (fun q : ℕ => if q=11 then 119 else if q=23 then 119 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n56 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    2 120 11 (fun q : ℕ => if q=23 then 120 else if q=43 then 120 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n55 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 13 (fun q : ℕ => if q=23 then 114 else if q=43 then 114 else if q=71 then 114 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n54 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n55 h ?_ ban
    rw [show ({11,23,43,71} : Finset ℕ)=insert 71 ({11,23,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n56 h inc
    rw [show ({3,5,7,17,31,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n53 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n54 h ?_ ban
    rw [show ({11,23,43} : Finset ℕ)=insert 43 ({11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n57 h inc
    rw [show ({3,5,7,17,31,43,47,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n52 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,31} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    2 191 12 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=31 then 270 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n51 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,31,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 16 (fun q : ℕ => if q=11 then 181 else if q=23 then 181 else if q=31 then 181 else if q=71 then 181 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n50 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n51 h ?_ ban
    rw [show ({11,23,31,71} : Finset ℕ)=insert 71 ({11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n52 h inc
    rw [show ({3,5,7,17,43,47,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,43,47,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n49 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 191 16 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=61 then 290 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n48 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,131,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 191 19 (fun q : ℕ => if q=11 then 197 else if q=23 then 320 else if q=61 then 320 else if q=127 then 320 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n47 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,131,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,61,127,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 191 22 (fun q : ℕ => if q=11 then 249 else if q=61 then 249 else if q=127 then 249 else if q=137 then 249 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,131,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 137∈Q
  · apply n47 h ?_ ban
    rw [show ({11,23,31,61,127,137} : Finset ℕ)=insert 137 ({11,23,31,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n48 h inc
    rw [show ({3,5,7,17,43,47,67,71,83,131,137,331,661} : Finset ℕ)=insert 137 ({3,5,7,17,43,47,67,71,83,131,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n45 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61,127,131} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61,127,131} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 23 (fun q : ℕ => if q=23 then 137 else if q=61 then 349 else if q=127 then 349 else if q=131 then 349 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n44 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 131∈Q
  · apply n45 h ?_ ban
    rw [show ({11,23,31,61,127,131} : Finset ℕ)=insert 131 ({11,23,31,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n46 h inc
    rw [show ({3,5,7,17,43,47,67,71,83,131,331,661} : Finset ℕ)=insert 131 ({3,5,7,17,43,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n43 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n44 h ?_ ban
    rw [show ({11,23,31,61,127} : Finset ℕ)=insert 127 ({11,23,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n49 h inc
    rw [show ({3,5,7,17,43,47,67,71,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,43,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,61,71} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 22 (fun q : ℕ => if q=11 then 287 else if q=23 then 287 else if q=61 then 287 else if q=71 then 283 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n41 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n42 h ?_ ban
    rw [show ({11,23,31,61,71} : Finset ℕ)=insert 71 ({11,23,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n43 h inc
    rw [show ({3,5,7,17,43,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n40 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n41 h ?_ ban
    rw [show ({11,23,31,61} : Finset ℕ)=insert 61 ({11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n50 h inc
    rw [show ({3,5,7,17,43,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n39 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,71,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,43} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    2 191 19 (fun q : ℕ => if q=23 then 137 else if q=31 then 261 else if q=43 then 257 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,71,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,43,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    2 191 22 (fun q : ℕ => if q=23 then 367 else if q=31 then 446 else if q=43 then 257 else if q=127 then 446 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n37 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({31,43,127,137} : Finset ℕ) ({2,3,5,11,13} : Finset ℕ)
    1 191 27 (fun q : ℕ => if q=31 then 341 else if q=43 then 257 else if q=127 then 341 else if q=137 then 341 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n36 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 137∈Q
  · apply n37 h ?_ ban
    rw [show ({11,23,31,43,127,137} : Finset ℕ)=insert 137 ({11,23,31,43,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n38 h inc
    rw [show ({3,5,7,17,47,61,67,71,83,137,331,661} : Finset ℕ)=insert 137 ({3,5,7,17,47,61,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n35 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n36 h ?_ ban
    rw [show ({11,23,31,43,127} : Finset ℕ)=insert 127 ({11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n39 h inc
    rw [show ({3,5,7,17,47,61,67,71,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,47,61,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n34 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,31,43,71} : Finset ℕ) ({2,3,5,7,13} : Finset ℕ)
    0 2 26 (fun q : ℕ => if q=23 then 367 else if q=31 then 458 else if q=43 then 458 else if q=71 then 283 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n33 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n34 h ?_ ban
    rw [show ({11,23,31,43,71} : Finset ℕ)=insert 71 ({11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n35 h inc
    rw [show ({3,5,7,17,47,61,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n32 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,127,137,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 297 28 (fun q : ℕ => if q=23 then 297 else if q=43 then 257 else if q=61 then 297 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,127,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 369 33 (fun q : ℕ => if q=23 then 367 else if q=43 then 257 else if q=61 then 369 else if q=191 then 369 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n30 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,127,137,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 191∈Q
  · apply n31 h ?_ ban
    rw [show ({11,23,31,43,61,191} : Finset ℕ)=insert 191 ({11,23,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n32 h inc
    rw [show ({3,5,7,17,47,67,71,83,127,137,191,331,661} : Finset ℕ)=insert 191 ({3,5,7,17,47,67,71,83,127,137,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n29 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 191 35 (fun q : ℕ => if q=43 then 257 else if q=61 then 435 else if q=137 then 435 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,127,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 137∈Q
  · apply n29 h ?_ ban
    rw [show ({11,23,31,43,61,137} : Finset ℕ)=insert 137 ({11,23,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n30 h inc
    rw [show ({3,5,7,17,47,67,71,83,127,137,331,661} : Finset ℕ)=insert 137 ({3,5,7,17,47,67,71,83,127,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,191,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 383 36 (fun q : ℕ => if q=23 then 367 else if q=43 then 581 else if q=61 then 487 else if q=127 then 581 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n26 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,257} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61,127,257} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 383 42 (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 487 else if q=257 then 487 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n25 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,191,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 257∈Q
  · apply n26 h ?_ ban
    rw [show ({11,23,31,43,61,127,257} : Finset ℕ)=insert 257 ({11,23,31,43,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n27 h inc
    rw [show ({3,5,7,17,47,67,71,83,137,191,257,331,661} : Finset ℕ)=insert 257 ({3,5,7,17,47,67,71,83,137,191,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n24 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 383 45 (fun q : ℕ => if q=23 then 367 else if q=43 then 939 else if q=61 then 487 else if q=127 then 761 else if q=191 then 939 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n23 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,191,257} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61,127,191,257} : Finset ℕ) ({2,3,7,11} : Finset ℕ)
    0 2 54 (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 730 else if q=191 then 730 else if q=257 then 730 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 257∈Q
  · apply n23 h ?_ ban
    rw [show ({11,23,31,43,61,127,191,257} : Finset ℕ)=insert 257 ({11,23,31,43,61,127,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n24 h inc
    rw [show ({3,5,7,17,47,67,71,83,137,257,331,661} : Finset ℕ)=insert 257 ({3,5,7,17,47,67,71,83,137,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n21 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,137,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 191∈Q
  · apply n22 h ?_ ban
    rw [show ({11,23,31,43,61,127,191} : Finset ℕ)=insert 191 ({11,23,31,43,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n25 h inc
    rw [show ({3,5,7,17,47,67,71,83,137,191,331,661} : Finset ℕ)=insert 191 ({3,5,7,17,47,67,71,83,137,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n20 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,191,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,137} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 383 49 (fun q : ℕ => if q=43 then 604 else if q=61 then 487 else if q=127 then 604 else if q=137 then 547 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,137,257} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,127,137,257} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 62 (fun q : ℕ => if q=61 then 487 else if q=127 then 517 else if q=137 then 517 else if q=257 then 517 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,191,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 257∈Q
  · apply n19 h ?_ ban
    rw [show ({11,23,31,43,61,127,137,257} : Finset ℕ)=insert 257 ({11,23,31,43,61,127,137} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n20 h inc
    rw [show ({3,5,7,17,47,67,71,83,191,257,331,661} : Finset ℕ)=insert 257 ({3,5,7,17,47,67,71,83,191,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,137,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,137,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 67 (fun q : ℕ => if q=43 then 905 else if q=61 then 487 else if q=127 then 905 else if q=137 then 547 else if q=191 then 905 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n16 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 191∈Q
  · apply n17 h ?_ ban
    rw [show ({11,23,31,43,61,127,137,191} : Finset ℕ)=insert 191 ({11,23,31,43,61,127,137} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n18 h inc
    rw [show ({3,5,7,17,47,67,71,83,191,331,661} : Finset ℕ)=insert 191 ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 137∈Q
  · apply n16 h ?_ ban
    rw [show ({11,23,31,43,61,127,137} : Finset ℕ)=insert 137 ({11,23,31,43,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n21 h inc
    rw [show ({3,5,7,17,47,67,71,83,137,331,661} : Finset ℕ)=insert 137 ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n15 h ?_ ban
    rw [show ({11,23,31,43,61,127} : Finset ℕ)=insert 127 ({11,23,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n28 h inc
    rw [show ({3,5,7,17,47,67,71,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n13 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,71} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 47 (fun q : ℕ => if q=23 then 367 else if q=43 then 487 else if q=61 then 487 else if q=71 then 283 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n12 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,283,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,71,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 75 (fun q : ℕ => if q=23 then 367 else if q=43 then 1793 else if q=61 then 487 else if q=71 then 1793 else if q=127 then 1793 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127,283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,367,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,127,283} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 103 (fun q : ℕ => if q=23 then 1471 else if q=43 then 1535 else if q=61 then 487 else if q=127 then 1535 else if q=283 then 1535 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127,283,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,487,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,283,367} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 144 (fun q : ℕ => if q=43 then 2068 else if q=61 then 1951 else if q=127 then 2068 else if q=283 then 2068 else if q=367 then 733 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127,283,367,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,127,283,367,487} : Finset ℕ) ({2,3,5,7,11,17,31} : Finset ℕ)
    0 2 204 (fun q : ℕ => if q=43 then 4266 else if q=127 then 4266 else if q=283 then 4266 else if q=367 then 733 else if q=487 then 4266 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n8 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127,283,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 487∈Q
  · apply n9 h ?_ ban
    rw [show ({11,23,31,43,61,71,127,283,367,487} : Finset ℕ)=insert 487 ({11,23,31,43,61,71,127,283,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n10 h inc
    rw [show ({3,5,7,17,47,67,83,331,487,661} : Finset ℕ)=insert 487 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127,283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 367∈Q
  · apply n8 h ?_ ban
    rw [show ({11,23,31,43,61,71,127,283,367} : Finset ℕ)=insert 367 ({11,23,31,43,61,71,127,283} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n11 h inc
    rw [show ({3,5,7,17,47,67,83,331,367,661} : Finset ℕ)=insert 367 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 283∈Q
  · apply n7 h ?_ ban
    rw [show ({11,23,31,43,61,71,127,283} : Finset ℕ)=insert 283 ({11,23,31,43,61,71,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n12 h inc
    rw [show ({3,5,7,17,47,67,83,283,331,661} : Finset ℕ)=insert 283 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n5 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n6 h ?_ ban
    rw [show ({11,23,31,43,61,71,127} : Finset ℕ)=insert 127 ({11,23,31,43,61,71} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n13 h inc
    rw [show ({3,5,7,17,47,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n4 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n5 h ?_ ban
    rw [show ({11,23,31,43,61,71} : Finset ℕ)=insert 71 ({11,23,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n14 h inc
    rw [show ({3,5,7,17,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n4 h ?_ ban
    rw [show ({11,23,31,43,61} : Finset ℕ)=insert 61 ({11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n33 h inc
    rw [show ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n2 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n3 h ?_ ban
    rw [show ({11,23,31,43} : Finset ℕ)=insert 43 ({11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n40 h inc
    rw [show ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n1 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 31∈Q
  · apply n2 h ?_ ban
    rw [show ({11,23,31} : Finset ℕ)=insert 31 ({11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n53 h inc
    rw [show ({3,5,7,17,31,47,67,83,331,661} : Finset ℕ)=insert 31 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 23∈Q
  · apply n1 h ?_ ban
    rw [show ({11,23} : Finset ℕ)=insert 23 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n58 h inc
    rw [show ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)=insert 23 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := n0 h (by simpa using has) ban
end E11BalancedNo47

namespace E11BalancedElevenThree
open Finset E5RemainderLeaves E11BalancedNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n110 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 47 6 (fun q : ℕ => if q=11 then 43 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n109 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 8 (fun q : ℕ => if q=11 then 90 else if q=31 then 90 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n108 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 71 9 (fun q : ℕ => if q=11 then 131 else if q=61 then 155 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n107 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n108 h ?_ ban
    rw [show ({11,31,61} : Finset ℕ)=insert 61 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n109 h inc
    rw [show ({3,5,7,17,23,43,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n106 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,31,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 128 9 (fun q : ℕ => if q=11 then 128 else if q=31 then 61 else if q=47 then 128 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n105 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n106 h ?_ ban
    rw [show ({11,31,47} : Finset ℕ)=insert 47 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n107 h inc
    rw [show ({3,5,7,17,23,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n104 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43} : Finset ℕ) ({2,3,5} : Finset ℕ)
    2 71 10 (fun q : ℕ => if q=31 then 187 else if q=43 then 187 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n103 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61} : Finset ℕ) ({2,5,11} : Finset ℕ)
    2 130 12 (fun q : ℕ => if q=43 then 130 else if q=61 then 130 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n102 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43,61,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,61,71} : Finset ℕ) ({2,5,11} : Finset ℕ)
    0 2 15 (fun q : ℕ => if q=43 then 127 else if q=61 then 127 else if q=71 then 127 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n101 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n102 h ?_ ban
    rw [show ({11,31,43,61,71} : Finset ℕ)=insert 71 ({11,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n103 h inc
    rw [show ({3,5,7,17,23,47,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n100 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n101 h ?_ ban
    rw [show ({11,31,43,61} : Finset ℕ)=insert 61 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n104 h inc
    rw [show ({3,5,7,17,23,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n99 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,43,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 141 13 (fun q : ℕ => if q=31 then 141 else if q=43 then 141 else if q=47 then 141 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n98 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({43,47,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 191 17 (fun q : ℕ => if q=43 then 200 else if q=47 then 200 else if q=61 then 200 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n97 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n98 h ?_ ban
    rw [show ({11,31,43,47,61} : Finset ℕ)=insert 61 ({11,31,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n99 h inc
    rw [show ({3,5,7,17,23,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n96 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n97 h ?_ ban
    rw [show ({11,31,43,47} : Finset ℕ)=insert 47 ({11,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n100 h inc
    rw [show ({3,5,7,17,23,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n95 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n96 h ?_ ban
    rw [show ({11,31,43} : Finset ℕ)=insert 43 ({11,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n105 h inc
    rw [show ({3,5,7,17,23,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n94 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 31∈Q
  · apply n95 h ?_ ban
    rw [show ({11,31} : Finset ℕ)=insert 31 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n110 h inc
    rw [show ({3,5,7,17,23,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n93 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 47 8 (fun q : ℕ => if q=11 then 85 else if q=23 then 85 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n92 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 47 11 (fun q : ℕ => if q=23 then 137 else if q=43 then 204 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n91 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n92 h ?_ ban
    rw [show ({11,23,43} : Finset ℕ)=insert 43 ({11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n93 h inc
    rw [show ({3,5,7,17,31,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,31,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n90 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,31} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 142 12 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=31 then 142 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n89 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 144 16 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=61 then 144 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n88 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({11,23,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 19 (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=61 then 420 else if q=127 then 420 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n87 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n88 h ?_ ban
    rw [show ({11,23,31,61,127} : Finset ℕ)=insert 127 ({11,23,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n89 h inc
    rw [show ({3,5,7,17,43,47,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n86 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n87 h ?_ ban
    rw [show ({11,23,31,61} : Finset ℕ)=insert 61 ({11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n90 h inc
    rw [show ({3,5,7,17,43,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n85 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,31,47} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 18 (fun q : ℕ => if q=11 then 216 else if q=23 then 216 else if q=31 then 216 else if q=47 then 216 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n84 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({11,23,47,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 26 (fun q : ℕ => if q=11 then 388 else if q=23 then 367 else if q=47 then 388 else if q=61 then 388 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n83 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n84 h ?_ ban
    rw [show ({11,23,31,47,61} : Finset ℕ)=insert 61 ({11,23,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n85 h inc
    rw [show ({3,5,7,17,43,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n82 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,43,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n83 h ?_ ban
    rw [show ({11,23,31,47} : Finset ℕ)=insert 47 ({11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n86 h inc
    rw [show ({3,5,7,17,43,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,43,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n81 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,43} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    1 165 19 (fun q : ℕ => if q=23 then 137 else if q=31 then 165 else if q=43 then 165 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n80 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,43,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    1 191 22 (fun q : ℕ => if q=23 then 137 else if q=31 then 389 else if q=43 then 257 else if q=127 then 389 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n79 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n80 h ?_ ban
    rw [show ({11,23,31,43,127} : Finset ℕ)=insert 127 ({11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n81 h inc
    rw [show ({3,5,7,17,47,61,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n78 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,127,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 28 (fun q : ℕ => if q=23 then 248 else if q=43 then 248 else if q=61 then 248 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n77 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,137} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 35 (fun q : ℕ => if q=43 then 219 else if q=61 then 219 else if q=137 then 219 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n76 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,127,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 137∈Q
  · apply n77 h ?_ ban
    rw [show ({11,23,31,43,61,137} : Finset ℕ)=insert 137 ({11,23,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n78 h inc
    rw [show ({3,5,7,17,47,67,83,127,137,331,661} : Finset ℕ)=insert 137 ({3,5,7,17,47,67,83,127,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n75 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,137,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 383 36 (fun q : ℕ => if q=23 then 367 else if q=43 then 257 else if q=61 then 475 else if q=127 then 475 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n74 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,137,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,61,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 45 (fun q : ℕ => if q=23 then 367 else if q=43 then 496 else if q=61 then 487 else if q=127 then 496 else if q=191 then 496 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n73 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,137,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 191∈Q
  · apply n74 h ?_ ban
    rw [show ({11,23,31,43,61,127,191} : Finset ℕ)=insert 191 ({11,23,31,43,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n75 h inc
    rw [show ({3,5,7,17,47,67,83,137,191,331,661} : Finset ℕ)=insert 191 ({3,5,7,17,47,67,83,137,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n72 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,137} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 49 (fun q : ℕ => if q=43 then 408 else if q=61 then 408 else if q=127 then 408 else if q=137 then 408 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n71 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 137∈Q
  · apply n72 h ?_ ban
    rw [show ({11,23,31,43,61,127,137} : Finset ℕ)=insert 137 ({11,23,31,43,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n73 h inc
    rw [show ({3,5,7,17,47,67,83,137,331,661} : Finset ℕ)=insert 137 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n70 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n71 h ?_ ban
    rw [show ({11,23,31,43,61,127} : Finset ℕ)=insert 127 ({11,23,31,43,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n76 h inc
    rw [show ({3,5,7,17,47,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n69 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n70 h ?_ ban
    rw [show ({11,23,31,43,61} : Finset ℕ)=insert 61 ({11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n79 h inc
    rw [show ({3,5,7,17,47,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n68 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,61,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,31,43,47} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    0 2 32 (fun q : ℕ => if q=23 then 367 else if q=31 then 687 else if q=43 then 687 else if q=47 then 687 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n67 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,61} : Finset ℕ) ({3,5,7,11} : Finset ℕ)
    0 2 71 (fun q : ℕ => if q=23 then 367 else if q=43 then 1370 else if q=47 then 751 else if q=61 then 487 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n66 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,367,487,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,61,127} : Finset ℕ) ({2,3,5,7,11,17} : Finset ℕ)
    0 2 163 (fun q : ℕ => if q=23 then 1471 else if q=43 then 5072 else if q=47 then 751 else if q=61 then 1951 else if q=127 then 5072 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n65 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,367,661,751} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,47,127,487} : Finset ℕ) ({2,3,5,7,11,31} : Finset ℕ)
    0 2 246 (fun q : ℕ => if q=23 then 1471 else if q=43 then 3299 else if q=47 then 3299 else if q=127 then 3299 else if q=487 then 3299 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n64 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,487,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,367,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,43,127,487,751} : Finset ℕ) ({2,3,5,7,17,19} : Finset ℕ)
    0 2 367 (fun q : ℕ => if q=23 then 1471 else if q=43 then 5503 else if q=127 then 10037 else if q=487 then 10037 else if q=751 then 6007 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n63 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,367,661} : Finset ℕ)) : False := by
  by_cases inQ : 751∈Q
  · apply n64 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,487,751} : Finset ℕ)=insert 751 ({11,23,31,43,47,61,127,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n65 h inc
    rw [show ({3,5,7,17,67,83,331,367,661,751} : Finset ℕ)=insert 751 ({3,5,7,17,67,83,331,367,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n62 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,367,661} : Finset ℕ)) : False := by
  by_cases inQ : 487∈Q
  · apply n63 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,487} : Finset ℕ)=insert 487 ({11,23,31,43,47,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n66 h inc
    rw [show ({3,5,7,17,67,83,331,367,487,661} : Finset ℕ)=insert 487 ({3,5,7,17,67,83,331,367,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n61 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,733,751} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,61,127,367} : Finset ℕ) ({2,3,5,7,31} : Finset ℕ)
    0 2 295 (fun q : ℕ => if q=43 then 3828 else if q=47 then 3828 else if q=61 then 1951 else if q=127 then 3828 else if q=367 then 3828 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n60 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,733,1951} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,367,751} : Finset ℕ) ({2,3,5,17,19} : Finset ℕ)
    0 2 487 (fun q : ℕ => if q=43 then 5503 else if q=61 then 5629 else if q=127 then 5629 else if q=367 then 5629 else if q=751 then 5629 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n59 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,751,1951} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,733} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,127,367,751,1951} : Finset ℕ) ({2,3,5,17,19,47} : Finset ℕ)
    0 2 650 (fun q : ℕ => if q=43 then 5503 else if q=127 then 10418 else if q=367 then 10418 else if q=751 then 6007 else if q=1951 then 10418 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n58 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,733} : Finset ℕ)) : False := by
  by_cases inQ : 1951∈Q
  · apply n59 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,751,1951} : Finset ℕ)=insert 1951 ({11,23,31,43,47,61,127,367,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n60 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,733,1951} : Finset ℕ)=insert 1951 ({3,5,7,17,67,83,331,487,661,733} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n57 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,733} : Finset ℕ)) : False := by
  by_cases inQ : 751∈Q
  · apply n58 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,751} : Finset ℕ)=insert 751 ({11,23,31,43,47,61,127,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n61 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,733,751} : Finset ℕ)=insert 751 ({3,5,7,17,67,83,331,487,661,733} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n56 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,751} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,61,127,733} : Finset ℕ) ({2,3,5,11,17,31} : Finset ℕ)
    0 2 495 (fun q : ℕ => if q=43 then 5503 else if q=47 then 11467 else if q=61 then 1951 else if q=127 then 21151 else if q=733 then 21151 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n55 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951,5503,6007} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,733,751} : Finset ℕ) ({2,3,5,7,11,17,19,37,67} : Finset ℕ)
    0 2 1460 (fun q : ℕ => if q=43 then 20983 else if q=61 then 15493 else if q=127 then 30456 else if q=733 then 30456 else if q=751 then 30456 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n54 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951,5503} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,61,127,733,6007} : Finset ℕ) ({2,3,5,7,11,17,19,37,41,67} : Finset ℕ)
    0 2 1929 (fun q : ℕ => if q=43 then 20983 else if q=61 then 15493 else if q=127 then 196394 else if q=733 then 196394 else if q=6007 then 196394 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n53 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951,5503} : Finset ℕ)) : False := by
  by_cases inQ : 6007∈Q
  · apply n54 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,6007} : Finset ℕ)=insert 6007 ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n55 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,1951,5503,6007} : Finset ℕ)=insert 6007 ({3,5,7,17,67,83,331,487,661,1951,5503} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n52 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951,6007} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,127,733,751,5503} : Finset ℕ) ({2,3,5,7,11,17,37} : Finset ℕ)
    0 2 1987 (fun q : ℕ => if q=61 then 15493 else if q=127 then 72319 else if q=733 then 72319 else if q=751 then 72319 else if q=5503 then 72319 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n51 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({61,127,733,5503,6007} : Finset ℕ) ({2,3,5,11,17,37,41} : Finset ℕ)
    0 2 2971 (fun q : ℕ => if q=61 then 15493 else if q=127 then 42478 else if q=733 then 42478 else if q=5503 then 42478 else if q=6007 then 42478 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n50 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503,6007,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951,15493} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({61,127,733,5503,6007,8191} : Finset ℕ) ({2,3,5,7,11,17,19,37,41,43} : Finset ℕ)
    0 2 4663 (fun q : ℕ => if q=61 then 31231 else if q=127 then 744727 else if q=733 then 918881 else if q=5503 then 918881 else if q=6007 then 918881 else if q=8191 then 16381 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n49 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503,6007,8191,15493} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({733,5503,6007,8191,15493} : Finset ℕ) ({2,3,5,7,17,19,41,43} : Finset ℕ)
    0 2 6671 (fun q : ℕ => if q=733 then 918383 else if q=5503 then 918383 else if q=6007 then 918383 else if q=8191 then 16381 else if q=15493 then 918383 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n48 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503,6007,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ)) : False := by
  by_cases inQ : 15493∈Q
  · apply n49 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,5503,6007,8191,15493} : Finset ℕ)=insert 15493 ({11,23,31,43,47,61,127,367,733,751,5503,6007,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n50 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,1951,15493} : Finset ℕ)=insert 15493 ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n47 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ)) : False := by
  by_cases inQ : 8191∈Q
  · apply n48 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,5503,6007,8191} : Finset ℕ)=insert 8191 ({11,23,31,43,47,61,127,367,733,751,5503,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n51 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,1951,8191} : Finset ℕ)=insert 8191 ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,5503} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ)) : False := by
  by_cases inQ : 6007∈Q
  · apply n47 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,5503,6007} : Finset ℕ)=insert 6007 ({11,23,31,43,47,61,127,367,733,751,5503} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n52 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,1951,6007} : Finset ℕ)=insert 6007 ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n45 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ)) : False := by
  by_cases inQ : 5503∈Q
  · apply n46 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,5503} : Finset ℕ)=insert 5503 ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n53 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,1951,5503} : Finset ℕ)=insert 5503 ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n44 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,6007,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({43,127,733,751,1951} : Finset ℕ) ({2,3,5,7,11,13,17,19,29,37,67,83,97} : Finset ℕ)
    0 2 5805 (fun q : ℕ => if q=43 then 252151 else if q=127 then 190753 else if q=733 then 606497 else if q=751 then 606497 else if q=1951 then 15607 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n43 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,6007,131071} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({43,127,733,751,1951,8191} : Finset ℕ) ({2,3,5,7,13,17,19,37,83,97,149} : Finset ℕ)
    0 2 19934 (fun q : ℕ => if q=43 then 252151 else if q=127 then 190753 else if q=733 then 325603 else if q=751 then 325603 else if q=1951 then 249727 else if q=8191 then 262111 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,8191,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,6007} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({43,127,733,751,1951,8191,131071} : Finset ℕ) ({2,3,5,7,11,13,17,19,29,37,83,97,149} : Finset ℕ)
    0 2 23510 (fun q : ℕ => if q=43 then 252151 else if q=127 then 190753 else if q=733 then 1288800 else if q=751 then 1288800 else if q=1951 then 249727 else if q=8191 then 262111 else if q=131071 then 1288800 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n41 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,6007} : Finset ℕ)) : False := by
  by_cases inQ : 131071∈Q
  · apply n42 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,8191,131071} : Finset ℕ)=insert 131071 ({11,23,31,43,47,61,127,367,733,751,1951,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n43 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,6007,131071} : Finset ℕ)=insert 131071 ({3,5,7,17,67,83,331,487,661,6007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n40 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,6007} : Finset ℕ)) : False := by
  by_cases inQ : 8191∈Q
  · apply n41 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,8191} : Finset ℕ)=insert 8191 ({11,23,31,43,47,61,127,367,733,751,1951} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n44 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,6007,8191} : Finset ℕ)=insert 8191 ({3,5,7,17,67,83,331,487,661,6007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n39 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,524287,699007} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({43,127,733,1951,6007} : Finset ℕ) ({2,3,5,7,11,19,37,277,359,967,1103} : Finset ℕ)
    0 2 172954 (fun q : ℕ => if q=43 then 1008607 else if q=127 then 744727 else if q=733 then 6607347 else if q=1951 then 3995647 else if q=6007 then 6607347 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,699007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({733,1951,6007,699007} : Finset ℕ) ({2,3,5,173,967,1103} : Finset ℕ)
    0 2 229817 (fun q : ℕ => if q=733 then 1841701 else if q=1951 then 1841701 else if q=6007 then 1841701 else if q=699007 then 1841701 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n37 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,524287} : Finset ℕ)) : False := by
  by_cases inQ : 699007∈Q
  · apply n38 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,699007} : Finset ℕ)=insert 699007 ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n39 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,524287,699007} : Finset ℕ)=insert 699007 ({3,5,7,17,67,83,331,487,661,249727,252151,524287} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n36 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007,744727,1008607} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({43,127,733,1951,6007,524287} : Finset ℕ) ({2,3,5,7,11,13,17,277,359,367,967,1103} : Finset ℕ)
    0 2 258096 (fun q : ℕ => if q=43 then 5482596 else if q=127 then 5482596 else if q=733 then 5482596 else if q=1951 then 3995647 else if q=6007 then 5482596 else if q=524287 then 1048573 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n35 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,1008607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007,744727} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({127,1951,6007,524287,1008607} : Finset ℕ) ({2,3,5,7,11,17,277,967} : Finset ℕ)
    0 2 346854 (fun q : ℕ => if q=127 then 7928863 else if q=1951 then 3995647 else if q=6007 then 18565450 else if q=524287 then 1048573 else if q=1008607 then 18565450 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n34 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007,744727} : Finset ℕ)) : False := by
  by_cases inQ : 1008607∈Q
  · apply n35 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,1008607} : Finset ℕ)=insert 1008607 ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n36 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,699007,744727,1008607} : Finset ℕ)=insert 1008607 ({3,5,7,17,67,83,331,487,661,249727,252151,699007,744727} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n33 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,744727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007,1048573} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({43,1951,6007,524287,744727} : Finset ℕ) ({2,3,5,7,11,359,967} : Finset ℕ)
    0 2 394984 (fun q : ℕ => if q=43 then 3961513 else if q=1951 then 3961513 else if q=6007 then 3961513 else if q=524287 then 3961513 else if q=744727 then 3961513 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n32 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,744727,1048573} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({43,1951,6007,744727,1048573} : Finset ℕ) ({2,3,5,7,11,967} : Finset ℕ)
    0 2 633687 (fun q : ℕ => if q=43 then 7476165 else if q=1951 then 3995647 else if q=6007 then 7476165 else if q=744727 then 7476165 else if q=1048573 then 7476165 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,744727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007} : Finset ℕ)) : False := by
  by_cases inQ : 1048573∈Q
  · apply n32 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,744727,1048573} : Finset ℕ)=insert 1048573 ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,744727} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n33 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,699007,1048573} : Finset ℕ)=insert 1048573 ({3,5,7,17,67,83,331,487,661,249727,252151,699007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n30 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,699007} : Finset ℕ)) : False := by
  by_cases inQ : 744727∈Q
  · apply n31 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,744727} : Finset ℕ)=insert 744727 ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n34 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,699007,744727} : Finset ℕ)=insert 744727 ({3,5,7,17,67,83,331,487,661,249727,252151,699007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n29 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,699007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151,1048573} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({733,1951,6007,524287,699007} : Finset ℕ) ({2,3,5,7,173,967,1103} : Finset ℕ)
    0 2 409179 (fun q : ℕ => if q=733 then 4132409 else if q=1951 then 3995647 else if q=6007 then 4132409 else if q=524287 then 4132409 else if q=699007 then 4132409 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,699007,1048573} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({733,1951,6007,699007,1048573} : Finset ℕ) ({2,3,5,7,173,967,1103} : Finset ℕ)
    0 2 671034 (fun q : ℕ => if q=733 then 8144644 else if q=1951 then 3995647 else if q=6007 then 8144644 else if q=699007 then 8144644 else if q=1048573 then 8144644 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,699007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ)) : False := by
  by_cases inQ : 1048573∈Q
  · apply n28 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,699007,1048573} : Finset ℕ)=insert 1048573 ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,699007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n29 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,1048573} : Finset ℕ)=insert 1048573 ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n26 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ)) : False := by
  by_cases inQ : 699007∈Q
  · apply n27 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287,699007} : Finset ℕ)=insert 699007 ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n30 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,699007} : Finset ℕ)=insert 699007 ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n25 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n26 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,524287} : Finset ℕ)=insert 524287 ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n37 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151,524287} : Finset ℕ)=insert 524287 ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n24 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,252151} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({127,1951,6007,252151} : Finset ℕ) ({2,3,5,7,11,17,797,967} : Finset ℕ)
    0 2 550662 (fun q : ℕ => if q=127 then 4587164 else if q=1951 then 3995647 else if q=6007 then 4587164 else if q=252151 then 4587164 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n23 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,249727} : Finset ℕ)) : False := by
  by_cases inQ : 252151∈Q
  · apply n24 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,252151} : Finset ℕ)=insert 252151 ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n25 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727,252151} : Finset ℕ)=insert 252151 ({3,5,7,17,67,83,331,487,661,249727} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,699007,744727,1008607} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({43,127,733,6007,249727} : Finset ℕ) ({2,3,5,7,11,13,17,367,1103} : Finset ℕ)
    0 2 562588 (fun q : ℕ => if q=43 then 5649567 else if q=127 then 5649567 else if q=733 then 5649567 else if q=6007 then 5649567 else if q=249727 then 5649567 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n21 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,1008607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,699007,744727} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({127,6007,249727,1008607} : Finset ℕ) ({3,5,7,11} : Finset ℕ)
    0 2 1272212 (fun q : ℕ => if q=127 then 10275097 else if q=6007 then 10275097 else if q=249727 then 10275097 else if q=1008607 then 10275097 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n20 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,699007,744727} : Finset ℕ)) : False := by
  by_cases inQ : 1008607∈Q
  · apply n21 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,1008607} : Finset ℕ)=insert 1008607 ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n22 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,699007,744727,1008607} : Finset ℕ)=insert 1008607 ({3,5,7,17,67,83,331,487,661,699007,744727} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,744727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,699007} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({43,6007,249727,744727} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 2300304 (fun q : ℕ => if q=43 then 18723332 else if q=6007 then 18723332 else if q=249727 then 18723332 else if q=744727 then 18723332 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,699007} : Finset ℕ)) : False := by
  by_cases inQ : 744727∈Q
  · apply n19 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,744727} : Finset ℕ)=insert 744727 ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n20 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,699007,744727} : Finset ℕ)=insert 744727 ({3,5,7,17,67,83,331,487,661,699007} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,699007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661,8806261} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({733,6007,249727,699007} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 2882689 (fun q : ℕ => if q=733 then 23996636 else if q=6007 then 23996636 else if q=249727 then 23996636 else if q=699007 then 22368223 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n16 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,699007,8806261} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({249727,699007,8806261} : Finset ℕ) ({2,3,5,7,107} : Finset ℕ)
    0 2 4285543 (fun q : ℕ => if q=249727 then 29308435 else if q=699007 then 22368223 else if q=8806261 then 29308435 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,699007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 8806261∈Q
  · apply n16 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,699007,8806261} : Finset ℕ)=insert 8806261 ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,699007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n17 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,8806261} : Finset ℕ)=insert 8806261 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 699007∈Q
  · apply n15 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727,699007} : Finset ℕ)=insert 699007 ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n18 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,699007} : Finset ℕ)=insert 699007 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n13 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 249727∈Q
  · apply n14 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007,249727} : Finset ℕ)=insert 249727 ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n23 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,249727} : Finset ℕ)=insert 249727 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n12 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751,1951} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 6007∈Q
  · apply n13 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951,6007} : Finset ℕ)=insert 6007 ({11,23,31,43,47,61,127,367,733,751,1951} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n40 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,6007} : Finset ℕ)=insert 6007 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 1951∈Q
  · apply n12 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751,1951} : Finset ℕ)=insert 1951 ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n45 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,1951} : Finset ℕ)=insert 1951 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,733} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 751∈Q
  · apply n11 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733,751} : Finset ℕ)=insert 751 ({11,23,31,43,47,61,127,367,733} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n56 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,751} : Finset ℕ)=insert 751 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,487,661} : Finset ℕ)) : False := by
  by_cases inQ : 733∈Q
  · apply n10 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,733} : Finset ℕ)=insert 733 ({11,23,31,43,47,61,127,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n57 h inc
    rw [show ({3,5,7,17,67,83,331,487,661,733} : Finset ℕ)=insert 733 ({3,5,7,17,67,83,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n8 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({43,47,127,367,487} : Finset ℕ) ({2,3,5,7,17,31} : Finset ℕ)
    0 2 752 (fun q : ℕ => if q=43 then 5503 else if q=47 then 11418 else if q=127 then 11418 else if q=367 then 11418 else if q=487 then 11418 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 487∈Q
  · apply n8 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367,487} : Finset ℕ)=insert 487 ({11,23,31,43,47,61,127,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n9 h inc
    rw [show ({3,5,7,17,67,83,331,487,661} : Finset ℕ)=insert 487 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 367∈Q
  · apply n7 h ?_ ban
    rw [show ({11,23,31,43,47,61,127,367} : Finset ℕ)=insert 367 ({11,23,31,43,47,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n62 h inc
    rw [show ({3,5,7,17,67,83,331,367,661} : Finset ℕ)=insert 367 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n5 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n6 h ?_ ban
    rw [show ({11,23,31,43,47,61,127} : Finset ℕ)=insert 127 ({11,23,31,43,47,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n67 h inc
    rw [show ({3,5,7,17,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n4 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 61∈Q
  · apply n5 h ?_ ban
    rw [show ({11,23,31,43,47,61} : Finset ℕ)=insert 61 ({11,23,31,43,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n68 h inc
    rw [show ({3,5,7,17,61,67,83,331,661} : Finset ℕ)=insert 61 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31,43} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 47∈Q
  · apply n4 h ?_ ban
    rw [show ({11,23,31,43,47} : Finset ℕ)=insert 47 ({11,23,31,43} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n69 h inc
    rw [show ({3,5,7,17,47,67,83,331,661} : Finset ℕ)=insert 47 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n2 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 43∈Q
  · apply n3 h ?_ ban
    rw [show ({11,23,31,43} : Finset ℕ)=insert 43 ({11,23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n82 h inc
    rw [show ({3,5,7,17,43,67,83,331,661} : Finset ℕ)=insert 43 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n1 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11,23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 31∈Q
  · apply n2 h ?_ ban
    rw [show ({11,23,31} : Finset ℕ)=insert 31 ({11,23} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n91 h inc
    rw [show ({3,5,7,17,31,67,83,331,661} : Finset ℕ)=insert 31 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 23∈Q
  · apply n1 h ?_ ban
    rw [show ({11,23} : Finset ℕ)=insert 23 ({11} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n94 h inc
    rw [show ({3,5,7,17,23,67,83,331,661} : Finset ℕ)=insert 23 ({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := n0 h (by simpa using has) ban
end E11BalancedElevenThree

namespace E11BalancedFiveThree
open Finset E5RemainderLeaves E11BalancedNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n156 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,79,83,89,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 162 18 (fun q : ℕ => if q=5 then 162 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n155 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,89} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,79,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({89} : Finset ℕ) (∅ : Finset ℕ)
    0 2 23 (fun q : ℕ => if q=89 then 77 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n154 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,79,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 89∈Q
  · apply n155 h ?_ ban
    rw [show ({5,89} : Finset ℕ)=insert 89 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n156 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,71,79,83,89,331,661} : Finset ℕ)=insert 89 ({3,7,11,17,19,23,29,31,47,59,67,71,79,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n153 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({79} : Finset ℕ) ({2,5,11} : Finset ℕ)
    2 149 24 (fun q : ℕ => if q=79 then 149 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n152 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,157,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({79,127} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 191 29 (fun q : ℕ => if q=79 then 345 else if q=127 then 345 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n151 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({127,157} : Finset ℕ) ({2,5,7,11} : Finset ℕ)
    2 306 37 (fun q : ℕ => if q=127 then 306 else if q=157 then 306 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n150 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79,127,157,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({127,157,191} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 383 46 (fun q : ℕ => if q=127 then 427 else if q=157 then 313 else if q=191 then 427 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n149 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 191∈Q
  · apply n150 h ?_ ban
    rw [show ({5,79,127,157,191} : Finset ℕ)=insert 191 ({5,79,127,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n151 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,71,83,191,331,661} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n148 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 157∈Q
  · apply n149 h ?_ ban
    rw [show ({5,79,127,157} : Finset ℕ)=insert 157 ({5,79,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n152 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,71,83,157,331,661} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n147 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n148 h ?_ ban
    rw [show ({5,79,127} : Finset ℕ)=insert 127 ({5,79} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n153 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,71,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n146 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 79∈Q
  · apply n147 h ?_ ban
    rw [show ({5,79} : Finset ℕ)=insert 79 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n154 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,71,79,83,331,661} : Finset ℕ)=insert 79 ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n145 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,79,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({5,71} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 24 (fun q : ℕ => if q=5 then 173 else if q=71 then 173 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n144 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({71,79} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 36 (fun q : ℕ => if q=71 then 152 else if q=79 then 152 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n143 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,157,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({71,79,127} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 52 (fun q : ℕ => if q=71 then 283 else if q=79 then 348 else if q=127 then 348 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n142 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,283,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({71,127,157} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 79 (fun q : ℕ => if q=71 then 686 else if q=127 then 686 else if q=157 then 313 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n141 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79,127,157,283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({127,157,283} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 111 (fun q : ℕ => if q=127 then 1735 else if q=157 then 313 else if q=283 then 1735 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n140 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 283∈Q
  · apply n141 h ?_ ban
    rw [show ({5,71,79,127,157,283} : Finset ℕ)=insert 283 ({5,71,79,127,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n142 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,83,283,331,661} : Finset ℕ)=insert 283 ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n139 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 157∈Q
  · apply n140 h ?_ ban
    rw [show ({5,71,79,127,157} : Finset ℕ)=insert 157 ({5,71,79,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n143 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,83,157,331,661} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n138 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n139 h ?_ ban
    rw [show ({5,71,79,127} : Finset ℕ)=insert 127 ({5,71,79} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n144 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n137 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 79∈Q
  · apply n138 h ?_ ban
    rw [show ({5,71,79} : Finset ℕ)=insert 79 ({5,71} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n145 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,79,83,331,661} : Finset ℕ)=insert 79 ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n136 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 71∈Q
  · apply n137 h ?_ ban
    rw [show ({5,71} : Finset ℕ)=insert 71 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n146 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,71,83,331,661} : Finset ℕ)=insert 71 ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n135 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({59} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 191 26 (fun q : ℕ => if q=59 then 201 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n134 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 59∈Q
  · apply n135 h ?_ ban
    rw [show ({5,59} : Finset ℕ)=insert 59 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n136 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,59,67,83,331,661} : Finset ℕ)=insert 59 ({3,7,11,17,19,23,29,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n133 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,127,173,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({29} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 191 51 (fun q : ℕ => if q=29 then 233 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n132 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,173} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,127,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({173} : Finset ℕ) (∅ : Finset ℕ)
    0 2 73 (fun q : ℕ => if q=173 then 151 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n131 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,127,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 173∈Q
  · apply n132 h ?_ ban
    rw [show ({5,29,173} : Finset ℕ)=insert 173 ({5,29} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n133 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,127,173,331,661} : Finset ℕ)=insert 173 ({3,7,11,17,19,23,31,47,67,83,127,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n130 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,191,331,347,383,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({29,127} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 579 86 (fun q : ℕ => if q=29 then 463 else if q=127 then 579 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n129 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127,383} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,191,331,347,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({29,127,383} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 111 (fun q : ℕ => if q=29 then 463 else if q=127 then 929 else if q=383 then 929 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n128 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,191,331,347,661} : Finset ℕ)) : False := by
  by_cases inQ : 383∈Q
  · apply n129 h ?_ ban
    rw [show ({5,29,127,383} : Finset ℕ)=insert 383 ({5,29,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n130 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,173,191,331,347,383,661} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,31,47,67,83,173,191,331,347,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n127 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127,347} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,191,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({127,347} : Finset ℕ) ({2,11} : Finset ℕ)
    0 2 115 (fun q : ℕ => if q=127 then 479 else if q=347 then 479 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n126 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,191,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 347∈Q
  · apply n127 h ?_ ban
    rw [show ({5,29,127,347} : Finset ℕ)=insert 347 ({5,29,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n128 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,173,191,331,347,661} : Finset ℕ)=insert 347 ({3,7,11,17,19,23,31,47,67,83,173,191,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n125 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({29,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 158 (fun q : ℕ => if q=29 then 463 else if q=127 then 2360 else if q=191 then 2360 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n124 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,173,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 191∈Q
  · apply n125 h ?_ ban
    rw [show ({5,29,127,191} : Finset ℕ)=insert 191 ({5,29,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n126 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,173,191,331,661} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,31,47,67,83,173,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n123 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127,173} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({127,173} : Finset ℕ) ({3,11} : Finset ℕ)
    0 2 173 (fun q : ℕ => if q=127 then 776 else if q=173 then 691 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n122 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 173∈Q
  · apply n123 h ?_ ban
    rw [show ({5,29,127,173} : Finset ℕ)=insert 173 ({5,29,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n124 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,173,331,661} : Finset ℕ)=insert 173 ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n121 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 127∈Q
  · apply n122 h ?_ ban
    rw [show ({5,29,127} : Finset ℕ)=insert 127 ({5,29} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n131 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,127,331,661} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n120 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 29∈Q
  · apply n121 h ?_ ban
    rw [show ({5,29} : Finset ℕ)=insert 29 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n134 h inc
    rw [show ({3,7,11,17,19,23,29,31,47,67,83,331,661} : Finset ℕ)=insert 29 ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n119 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151,1367,1823} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({19} : Finset ℕ) ({3,5,7,11,13,37} : Finset ℕ)
    2 3555 511 (fun q : ℕ => if q=19 then 3555 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n118 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,1823} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151,1367} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({1823} : Finset ℕ) ({2,5,13,37} : Finset ℕ)
    1 3511 712 (fun q : ℕ => if q=1823 then 3511 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n117 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151,1367} : Finset ℕ)) : False := by
  by_cases inQ : 1823∈Q
  · apply n118 h ?_ ban
    rw [show ({5,19,1823} : Finset ℕ)=insert 1823 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n119 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151,1367,1823} : Finset ℕ)=insert 1823 ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151,1367} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n116 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,1367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({1367} : Finset ℕ) ({2} : Finset ℕ)
    0 2 819 (fun q : ℕ => if q=1367 then 2091 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n115 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151} : Finset ℕ)) : False := by
  by_cases inQ : 1367∈Q
  · apply n116 h ?_ ban
    rw [show ({5,19,1367} : Finset ℕ)=insert 1367 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n117 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151,1367} : Finset ℕ)=insert 1367 ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n114 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,1151} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({19,1151} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 923 (fun q : ℕ => if q=19 then 5195 else if q=1151 then 4603 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n113 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,911} : Finset ℕ)) : False := by
  by_cases inQ : 1151∈Q
  · apply n114 h ?_ ban
    rw [show ({5,19,1151} : Finset ℕ)=insert 1151 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n115 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683,911,1151} : Finset ℕ)=insert 1151 ({3,7,11,17,23,31,47,67,83,331,607,661,683,911} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n112 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,911} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,3643} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({911} : Finset ℕ) ({2,3,5,37} : Finset ℕ)
    1 6143 1170 (fun q : ℕ => if q=911 then 7539 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n111 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,911,3643} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683,6143} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({3643} : Finset ℕ) ({2,5,11,37} : Finset ℕ)
    1 12642 1724 (fun q : ℕ => if q=3643 then 12642 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n110 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,911,3643,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({3643,6143} : Finset ℕ) ({2,3,5} : Finset ℕ)
    0 2 2398 (fun q : ℕ => if q=3643 then 27684 else if q=6143 then 24571 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n109 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,911,3643} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ)) : False := by
  by_cases inQ : 6143∈Q
  · apply n110 h ?_ ban
    rw [show ({5,19,911,3643,6143} : Finset ℕ)=insert 6143 ({5,19,911,3643} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n111 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683,6143} : Finset ℕ)=insert 6143 ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n108 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,911} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ)) : False := by
  by_cases inQ : 3643∈Q
  · apply n109 h ?_ ban
    rw [show ({5,19,911,3643} : Finset ℕ)=insert 3643 ({5,19,911} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n112 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683,3643} : Finset ℕ)=insert 3643 ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n107 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ)) : False := by
  by_cases inQ : 911∈Q
  · apply n108 h ?_ ban
    rw [show ({5,19,911} : Finset ℕ)=insert 911 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n113 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683,911} : Finset ℕ)=insert 911 ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n106 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,683} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661,2731} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({683} : Finset ℕ) ({3} : Finset ℕ)
    0 2 2047 (fun q : ℕ => if q=683 then 8893 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n105 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,683,2731} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({2731} : Finset ℕ) ({3} : Finset ℕ)
    0 2 8191 (fun q : ℕ => if q=2731 then 19421 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n104 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,683} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661} : Finset ℕ)) : False := by
  by_cases inQ : 2731∈Q
  · apply n105 h ?_ ban
    rw [show ({5,19,683,2731} : Finset ℕ)=insert 2731 ({5,19,683} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n106 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,2731} : Finset ℕ)=insert 2731 ({3,7,11,17,23,31,47,67,83,331,607,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n103 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,607,661} : Finset ℕ)) : False := by
  by_cases inQ : 683∈Q
  · apply n104 h ?_ ban
    rw [show ({5,19,683} : Finset ℕ)=insert 683 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n107 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661,683} : Finset ℕ)=insert 683 ({3,7,11,17,23,31,47,67,83,331,607,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n102 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607} : Finset ℕ) ({2,3,5,7,11,17} : Finset ℕ)
    2 21849 3276 (fun q : ℕ => if q=607 then 19423 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n101 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,16381,19423} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,8191} : Finset ℕ) ({2,3,5,7,11,23,191,227} : Finset ℕ)
    2 73727 5462 (fun q : ℕ => if q=607 then 21851 else if q=8191 then 109968 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n100 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,16381} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({8191,19423} : Finset ℕ) ({2,3,5,7,11,23,191} : Finset ℕ)
    2 71120 7600 (fun q : ℕ => if q=8191 then 71120 else if q=19423 then 71120 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n99 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,16381} : Finset ℕ)) : False := by
  by_cases inQ : 19423∈Q
  · apply n100 h ?_ ban
    rw [show ({5,19,607,8191,19423} : Finset ℕ)=insert 19423 ({5,19,607,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n101 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,16381,19423} : Finset ℕ)=insert 19423 ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,16381} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n98 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,19423,21851} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,16381} : Finset ℕ) ({2,3,5,7,11,23,181,191} : Finset ℕ)
    2 73727 8195 (fun q : ℕ => if q=607 then 58271 else if q=16381 then 139380 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n97 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381,21851} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,19423} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({16381,21851} : Finset ℕ) ({2,3,181} : Finset ℕ)
    0 2 13115 (fun q : ℕ => if q=16381 then 69976 else if q=21851 then 69976 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n96 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,19423} : Finset ℕ)) : False := by
  by_cases inQ : 21851∈Q
  · apply n97 h ?_ ban
    rw [show ({5,19,607,8191,16381,21851} : Finset ℕ)=insert 21851 ({5,19,607,8191,16381} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n98 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,19423,21851} : Finset ℕ)=insert 21851 ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,19423} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n95 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,73727} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({16381,19423} : Finset ℕ) ({2,3,5,7,23,181,191,197} : Finset ℕ)
    2 175030 14179 (fun q : ℕ => if q=16381 then 175030 else if q=19423 then 116537 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n94 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381,19423,73727} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({16381,19423,73727} : Finset ℕ) ({2,3,5,7,181} : Finset ℕ)
    0 2 17555 (fun q : ℕ => if q=16381 then 159956 else if q=19423 then 155383 else if q=73727 then 159956 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n93 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ)) : False := by
  by_cases inQ : 73727∈Q
  · apply n94 h ?_ ban
    rw [show ({5,19,607,8191,16381,19423,73727} : Finset ℕ)=insert 73727 ({5,19,607,8191,16381,19423} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n95 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,73727} : Finset ℕ)=insert 73727 ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n92 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191,16381} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ)) : False := by
  by_cases inQ : 19423∈Q
  · apply n93 h ?_ ban
    rw [show ({5,19,607,8191,16381,19423} : Finset ℕ)=insert 19423 ({5,19,607,8191,16381} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n96 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,19423} : Finset ℕ)=insert 19423 ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n91 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ)) : False := by
  by_cases inQ : 16381∈Q
  · apply n92 h ?_ ban
    rw [show ({5,19,607,8191,16381} : Finset ℕ)=insert 16381 ({5,19,607,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n99 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,16381} : Finset ℕ)=insert 16381 ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n90 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ)) : False := by
  by_cases inQ : 8191∈Q
  · apply n91 h ?_ ban
    rw [show ({5,19,607,8191} : Finset ℕ)=insert 8191 ({5,19,607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n102 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283,8191} : Finset ℕ)=insert 8191 ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n89 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({7283} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 26891 5957 (fun q : ℕ => if q=7283 then 26891 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n88 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,29131} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({7283,8191} : Finset ℕ) ({2,3,5,7,19,23,37,103,197,227,421} : Finset ℕ)
    1 242425 21855 (fun q : ℕ => if q=7283 then 242425 else if q=8191 then 196583 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n87 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,262111} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({8191,29131} : Finset ℕ) ({3,5,17,19,197,227,241,421} : Finset ℕ)
    1 786431 87505 (fun q : ℕ => if q=8191 then 790134 else if q=29131 then 790134 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n86 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,524221} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({29131,262111} : Finset ℕ) ({2,3,5,7,11,13,17,19,241,421} : Finset ℕ)
    1 786431 131361 (fun q : ℕ => if q=29131 then 3207009 else if q=262111 then 3207009 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n85 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111,524221} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,524221} : Finset ℕ) ({2,3,5,13,17,19,241,421} : Finset ℕ)
    1 786431 175285 (fun q : ℕ => if q=29131 then 1268078 else if q=524221 then 1268078 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n84 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111,524221,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,786431} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,524221,524287} : Finset ℕ) ({2,3,5,11,13,17,19,71} : Finset ℕ)
    1 3186723 263322 (fun q : ℕ => if q=29131 then 3186723 else if q=524221 then 3186723 else if q=524287 then 1048573 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n83 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111,524221,524287,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,524221,524287,786431} : Finset ℕ) ({2,3,7,13,17,41} : Finset ℕ)
    0 2 395874 (fun q : ℕ => if q=29131 then 9816019 else if q=524221 then 9816019 else if q=524287 then 1048573 else if q=786431 then 9816019 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n82 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111,524221,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ)) : False := by
  by_cases inQ : 786431∈Q
  · apply n83 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,262111,524221,524287,786431} : Finset ℕ)=insert 786431 ({5,19,607,7283,8191,29131,262111,524221,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n84 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,786431} : Finset ℕ)=insert 786431 ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n81 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111,524221} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n82 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,262111,524221,524287} : Finset ℕ)=insert 524287 ({5,19,607,7283,8191,29131,262111,524221} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n85 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n80 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,262111} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ)) : False := by
  by_cases inQ : 524221∈Q
  · apply n81 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,262111,524221} : Finset ℕ)=insert 524221 ({5,19,607,7283,8191,29131,262111} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n86 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,524221} : Finset ℕ)=insert 524221 ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n79 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ)) : False := by
  by_cases inQ : 262111∈Q
  · apply n80 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,262111} : Finset ℕ)=insert 262111 ({5,19,607,7283,8191,29131} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n87 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583,262111} : Finset ℕ)=insert 262111 ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n78 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,196583} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({29131,196583} : Finset ℕ) ({2,3,7,13,241} : Finset ℕ)
    0 2 157707 (fun q : ℕ => if q=29131 then 1588136 else if q=196583 then 1588136 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n77 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,131071} : Finset ℕ)) : False := by
  by_cases inQ : 196583∈Q
  · apply n78 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,196583} : Finset ℕ)=insert 196583 ({5,19,607,7283,8191,29131} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n79 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,131071,196583} : Finset ℕ)=insert 196583 ({3,7,11,17,23,31,47,67,83,331,661,6143,131071} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n76 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,524287,786431} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({8191,29131,131071} : Finset ℕ) ({2,3,5,7,11,13,17,19,71} : Finset ℕ)
    1 3185947 263274 (fun q : ℕ => if q=8191 then 1048447 else if q=29131 then 3185947 else if q=131071 then 3185947 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n75 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({8191,29131,131071,786431} : Finset ℕ) ({2,3,5,7,13,67} : Finset ℕ)
    0 2 395766 (fun q : ℕ => if q=8191 then 1048447 else if q=29131 then 29659651 else if q=131071 then 4194271 else if q=786431 then 29659651 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n74 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,524287} : Finset ℕ)) : False := by
  by_cases inQ : 786431∈Q
  · apply n75 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,786431} : Finset ℕ)=insert 786431 ({5,19,607,7283,8191,29131,131071} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n76 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,524287,786431} : Finset ℕ)=insert 786431 ({3,7,11,17,23,31,47,67,83,331,661,6143,524287} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n73 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,1048447,1048573} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({8191,29131,131071,524287} : Finset ℕ) ({2,3,5,7,11,13,19,23,61,71} : Finset ℕ)
    1 7783328 528833 (fun q : ℕ => if q=8191 then 7783328 else if q=29131 then 7783328 else if q=131071 then 4194271 else if q=524287 then 3145721 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n72 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048573} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,1048447} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({8191,29131,131071,1048573} : Finset ℕ) ({2,3,5,7,11,13,19,23,31,61,67,71,787,1531} : Finset ℕ)
    1 44413590 1066919 (fun q : ℕ => if q=8191 then 44413590 else if q=29131 then 44413590 else if q=131071 then 4194271 else if q=1048573 then 6291437 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n71 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,1048447} : Finset ℕ)) : False := by
  by_cases inQ : 1048573∈Q
  · apply n72 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048573} : Finset ℕ)=insert 1048573 ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n73 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,1048447,1048573} : Finset ℕ)=insert 1048573 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,1048447} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n70 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,2096893,3145721} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,131071,524287,1048447} : Finset ℕ) ({2,3,5,7,11,13,17,19,23,31,47,61,67,71,1223,1889,6563} : Finset ℕ)
    1 438878437 1067049 (fun q : ℕ => if q=29131 then 178980863 else if q=131071 then 4194271 else if q=524287 then 16777183 else if q=1048447 then 6290681 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n69 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,3145721} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,2096893} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,131071,1048447,3145721} : Finset ℕ) ({2,3,5,7,19,29,67} : Finset ℕ)
    0 2 1614801 (fun q : ℕ => if q=29131 then 44451201 else if q=131071 then 4194271 else if q=1048447 then 44451201 else if q=3145721 then 44451201 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n68 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,2096893} : Finset ℕ)) : False := by
  by_cases inQ : 3145721∈Q
  · apply n69 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447,3145721} : Finset ℕ)=insert 3145721 ({5,19,607,7283,8191,29131,131071,524287,1048447} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n70 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,2096893,3145721} : Finset ℕ)=insert 3145721 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,2096893} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n67 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721,4194271} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,131071,524287,2096893} : Finset ℕ) ({2,3,5,7,11,13,19,23,31,47,61,67,71,233,1873} : Finset ℕ)
    1 34356065 2172650 (fun q : ℕ => if q=29131 then 34356065 else if q=131071 then 34356065 else if q=524287 then 16777183 else if q=2096893 then 12581357 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n66 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721,12581357} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,524287,2096893,4194271} : Finset ℕ) ({2,3,5,7,11,13,17,19,23,31,47,61,67,1889,6563} : Finset ℕ)
    1 168627058 4507616 (fun q : ℕ => if q=29131 then 168627058 else if q=524287 then 16777183 else if q=2096893 then 168627058 else if q=4194271 then 33554167 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n65 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271,12581357} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721,16777183} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,524287,4194271,12581357} : Finset ℕ) ({2,3,5,7,61,67,1889} : Finset ℕ)
    0 2 7024246 (fun q : ℕ => if q=29131 then 79672469 else if q=524287 then 79672469 else if q=4194271 then 33554167 else if q=12581357 then 79672469 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n64 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271,12581357,16777183} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,4194271,12581357,16777183} : Finset ℕ) ({2,3,5,7,13,19,61,67,1889} : Finset ℕ)
    0 2 12083239 (fun q : ℕ => if q=29131 then 382078894 else if q=4194271 then 33554167 else if q=12581357 then 382078894 else if q=16777183 then 382078894 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n63 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271,12581357} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ)) : False := by
  by_cases inQ : 16777183∈Q
  · apply n64 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271,12581357,16777183} : Finset ℕ)=insert 16777183 ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271,12581357} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n65 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721,16777183} : Finset ℕ)=insert 16777183 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n62 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ)) : False := by
  by_cases inQ : 12581357∈Q
  · apply n63 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271,12581357} : Finset ℕ)=insert 12581357 ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n66 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721,12581357} : Finset ℕ)=insert 12581357 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n61 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ)) : False := by
  by_cases inQ : 4194271∈Q
  · apply n62 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,4194271} : Finset ℕ)=insert 4194271 ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n67 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721,4194271} : Finset ℕ)=insert 4194271 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n60 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,3145721} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({29131,131071,2096893,3145721} : Finset ℕ) ({3,5,7,19,67,71} : Finset ℕ)
    0 2 7023702 (fun q : ℕ => if q=29131 then 59292442 else if q=131071 then 59292442 else if q=2096893 then 59292442 else if q=3145721 then 59292442 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n59 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ)) : False := by
  by_cases inQ : 3145721∈Q
  · apply n60 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893,3145721} : Finset ℕ)=insert 3145721 ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n61 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,3145721} : Finset ℕ)=insert 3145721 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n58 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,1048447} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ)) : False := by
  by_cases inQ : 2096893∈Q
  · apply n59 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447,2096893} : Finset ℕ)=insert 2096893 ({5,19,607,7283,8191,29131,131071,524287,1048447} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n68 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,2096893} : Finset ℕ)=insert 2096893 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n57 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ)) : False := by
  by_cases inQ : 1048447∈Q
  · apply n58 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,1048447} : Finset ℕ)=insert 1048447 ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n71 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431,1048447} : Finset ℕ)=insert 1048447 ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n56 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({8191,29131,131071,524287,786431} : Finset ℕ) ({2,3,5,7,11,67,1289,1531,1889} : Finset ℕ)
    0 2 1614497 (fun q : ℕ => if q=8191 then 377674665 else if q=29131 then 377674665 else if q=131071 then 4194271 else if q=524287 then 16777183 else if q=786431 then 377674665 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n55 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  by_cases inQ : 786431∈Q
  · apply n56 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287,786431} : Finset ℕ)=insert 786431 ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n57 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,786431} : Finset ℕ)=insert 786431 ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n54 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n55 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071,524287} : Finset ℕ)=insert 524287 ({5,19,607,7283,8191,29131,131071} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n74 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n53 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191,29131} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  by_cases inQ : 131071∈Q
  · apply n54 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131,131071} : Finset ℕ)=insert 131071 ({5,19,607,7283,8191,29131} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n77 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,131071} : Finset ℕ)=insert 131071 ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n52 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  by_cases inQ : 29131∈Q
  · apply n53 h ?_ ban
    rw [show ({5,19,607,7283,8191,29131} : Finset ℕ)=insert 29131 ({5,19,607,7283,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n88 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,29131} : Finset ℕ)=insert 29131 ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n51 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,7283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  by_cases inQ : 8191∈Q
  · apply n52 h ?_ ban
    rw [show ({5,19,607,7283,8191} : Finset ℕ)=insert 8191 ({5,19,607,7283} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n89 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,8191} : Finset ℕ)=insert 8191 ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n50 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)) : False := by
  by_cases inQ : 7283∈Q
  · apply n51 h ?_ ban
    rw [show ({5,19,607,7283} : Finset ℕ)=insert 7283 ({5,19,607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n90 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143,7283} : Finset ℕ)=insert 7283 ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n49 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,19423} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,6143} : Finset ℕ) ({2,3,5,7,11,23,197,421} : Finset ℕ)
    1 264714 7024 (fun q : ℕ => if q=607 then 58271 else if q=6143 then 24571 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n48 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,24571,36857} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({6143,19423} : Finset ℕ) ({2,3,5,11,23} : Finset ℕ)
    1 83577 11004 (fun q : ℕ => if q=6143 then 83577 else if q=19423 then 83577 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n47 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,19423,36857} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,24571} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19423,36857} : Finset ℕ) ({2,3,5} : Finset ℕ)
    0 2 15688 (fun q : ℕ => if q=19423 then 89568 else if q=36857 then 89568 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,24571} : Finset ℕ)) : False := by
  by_cases inQ : 36857∈Q
  · apply n47 h ?_ ban
    rw [show ({5,19,607,6143,19423,36857} : Finset ℕ)=insert 36857 ({5,19,607,6143,19423} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n48 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,24571,36857} : Finset ℕ)=insert 36857 ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,24571} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n45 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,19423,24571} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19423,24571} : Finset ℕ) ({2,3,5,7,23,157,197,421} : Finset ℕ)
    1 287130 19930 (fun q : ℕ => if q=19423 then 116537 else if q=24571 then 287130 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n44 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191} : Finset ℕ)) : False := by
  by_cases inQ : 24571∈Q
  · apply n45 h ?_ ban
    rw [show ({5,19,607,6143,19423,24571} : Finset ℕ)=insert 24571 ({5,19,607,6143,19423} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n46 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,24571} : Finset ℕ)=insert 24571 ({3,7,11,17,23,31,47,67,83,331,661,7283,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n43 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,8191} : Finset ℕ)) : False := by
  by_cases inQ : 19423∈Q
  · apply n44 h ?_ ban
    rw [show ({5,19,607,6143,19423} : Finset ℕ)=insert 19423 ({5,19,607,6143} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n49 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,8191,19423} : Finset ℕ)=insert 19423 ({3,7,11,17,23,31,47,67,83,331,661,7283,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,131071} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({607,6143,8191} : Finset ℕ) ({3,5,7,11,17,71,197,227,241,379,421} : Finset ℕ)
    1 786431 49314 (fun q : ℕ => if q=607 then 1069895 else if q=6143 then 1069895 else if q=8191 then 196583 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n41 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,262111} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({607,6143,8191,131071} : Finset ℕ) ({2,3,5,7,11,13,17,19,71,197,227,241,379,421} : Finset ℕ)
    1 786431 79061 (fun q : ℕ => if q=607 then 1371272 else if q=6143 then 1371272 else if q=8191 then 1048447 else if q=131071 then 1371272 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n40 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,262111} : Finset ℕ) ({2,3,5,7,11,13,17,71,241,379,421} : Finset ℕ)
    1 786431 113208 (fun q : ℕ => if q=607 then 1273355 else if q=6143 then 1273355 else if q=131071 then 1273355 else if q=262111 then 1273355 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n39 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221,786431} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,262111,524287} : Finset ℕ) ({2,3,5,7,11,13,17,71,241,379,421} : Finset ℕ)
    1 2249957 144386 (fun q : ℕ => if q=607 then 1864703 else if q=6143 then 1572607 else if q=131071 then 2249957 else if q=262111 then 2249957 else if q=524287 then 1048573 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524287,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,262111,524287,786431} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    0 2 176856 (fun q : ℕ => if q=607 then 3241875 else if q=6143 then 1572607 else if q=131071 then 3241875 else if q=262111 then 3241875 else if q=524287 then 1048573 else if q=786431 then 3241875 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n37 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221} : Finset ℕ)) : False := by
  by_cases inQ : 786431∈Q
  · apply n38 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111,524287,786431} : Finset ℕ)=insert 786431 ({5,19,607,6143,8191,131071,262111,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n39 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221,786431} : Finset ℕ)=insert 786431 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n36 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n37 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111,524287} : Finset ℕ)=insert 524287 ({5,19,607,6143,8191,131071,262111} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n40 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n35 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,524221} : Finset ℕ) ({2,3,5,7,11,13,17,71,241,379,421} : Finset ℕ)
    1 786431 144391 (fun q : ℕ => if q=607 then 1864703 else if q=6143 then 1572607 else if q=131071 then 1969767 else if q=524221 then 1969767 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n34 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,786431} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,524221,524287} : Finset ℕ) ({2,3,5,7,11,13,17,29,41,71,241} : Finset ℕ)
    1 14170007 199271 (fun q : ℕ => if q=607 then 1864703 else if q=6143 then 1572607 else if q=131071 then 4194271 else if q=524221 then 14170007 else if q=524287 then 1048573 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n33 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221,524287,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,1048573} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,524221,524287,786431} : Finset ℕ) ({2,3,5,7,11,13,17} : Finset ℕ)
    0 2 266901 (fun q : ℕ => if q=607 then 4052732 else if q=6143 then 1572607 else if q=131071 then 4052732 else if q=524221 then 4052732 else if q=524287 then 4052732 else if q=786431 then 4052732 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n32 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221,524287,786431,1048573} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({607,6143,131071,524221,786431,1048573} : Finset ℕ) ({2,3,5,7,11,13,17,29,41} : Finset ℕ)
    0 2 358034 (fun q : ℕ => if q=607 then 7714903 else if q=6143 then 1572607 else if q=131071 then 4194271 else if q=524221 then 7714903 else if q=786431 then 7714903 else if q=1048573 then 7714903 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221,524287,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)) : False := by
  by_cases inQ : 1048573∈Q
  · apply n32 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111,524221,524287,786431,1048573} : Finset ℕ)=insert 1048573 ({5,19,607,6143,8191,131071,262111,524221,524287,786431} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n33 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,1048573} : Finset ℕ)=insert 1048573 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n30 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)) : False := by
  by_cases inQ : 786431∈Q
  · apply n31 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111,524221,524287,786431} : Finset ℕ)=insert 786431 ({5,19,607,6143,8191,131071,262111,524221,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n34 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,786431} : Finset ℕ)=insert 786431 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n29 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111,524221} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n30 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111,524221,524287} : Finset ℕ)=insert 524287 ({5,19,607,6143,8191,131071,262111,524221} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n35 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,262111} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)) : False := by
  by_cases inQ : 524221∈Q
  · apply n29 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111,524221} : Finset ℕ)=insert 524221 ({5,19,607,6143,8191,131071,262111} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n36 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,524221} : Finset ℕ)=insert 524221 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)) : False := by
  by_cases inQ : 262111∈Q
  · apply n28 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,262111} : Finset ℕ)=insert 262111 ({5,19,607,6143,8191,131071} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n41 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583,262111} : Finset ℕ)=insert 262111 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n26 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071,196583} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({607,6143,131071,196583} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    0 2 132248 (fun q : ℕ => if q=607 then 2431564 else if q=6143 then 1572607 else if q=131071 then 2431564 else if q=196583 then 2431564 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n25 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271} : Finset ℕ)) : False := by
  by_cases inQ : 196583∈Q
  · apply n26 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071,196583} : Finset ℕ)=insert 196583 ({5,19,607,6143,8191,131071} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n27 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,196583} : Finset ℕ)=insert 196583 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n24 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,58271} : Finset ℕ)) : False := by
  by_cases inQ : 131071∈Q
  · apply n25 h ?_ ban
    rw [show ({5,19,607,6143,8191,131071} : Finset ℕ)=insert 131071 ({5,19,607,6143,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n42 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271,131071} : Finset ℕ)=insert 131071 ({3,7,11,17,23,31,47,67,83,331,661,7283,58271} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n23 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,524287,1048447} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,8191,58271} : Finset ℕ) ({3,5,11} : Finset ℕ)
    0 2 320846 (fun q : ℕ => if q=6143 then 1572607 else if q=8191 then 2176841 else if q=58271 then 2176841 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,1048447} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,524287,1572607} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,58271,1048447} : Finset ℕ) ({2,3,5} : Finset ℕ)
    0 2 462329 (fun q : ℕ => if q=6143 then 3328575 else if q=58271 then 3328575 else if q=1048447 then 2096893 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n21 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,1048447,1572607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({58271,1048447,1572607} : Finset ℕ) ({2,3,5,389,761} : Finset ℕ)
    0 2 654847 (fun q : ℕ => if q=58271 then 7069274 else if q=1048447 then 2096893 else if q=1572607 then 7069274 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n20 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,1048447} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,524287} : Finset ℕ)) : False := by
  by_cases inQ : 1572607∈Q
  · apply n21 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271,1048447,1572607} : Finset ℕ)=insert 1572607 ({5,19,607,6143,8191,58271,1048447} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n22 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,524287,1572607} : Finset ℕ)=insert 1572607 ({3,7,11,17,23,31,47,67,83,331,661,7283,524287} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,524287} : Finset ℕ)) : False := by
  by_cases inQ : 1048447∈Q
  · apply n20 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271,1048447} : Finset ℕ)=insert 1048447 ({5,19,607,6143,8191,58271} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n23 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,524287,1048447} : Finset ℕ)=insert 1048447 ({3,7,11,17,23,31,47,67,83,331,661,7283,524287} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447,1048573,1572607} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,8191,58271,524287} : Finset ℕ) ({3,5,7,389} : Finset ℕ)
    0 2 826856 (fun q : ℕ => if q=6143 then 6655860 else if q=8191 then 6655860 else if q=58271 then 6655860 else if q=524287 then 6655860 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287,1572607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447,1048573} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({8191,58271,524287,1572607} : Finset ℕ) ({3,5,7,389,761} : Finset ℕ)
    0 2 1743640 (fun q : ℕ => if q=8191 then 14132731 else if q=58271 then 14132731 else if q=524287 then 14132731 else if q=1572607 then 14132731 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n16 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447,1048573} : Finset ℕ)) : False := by
  by_cases inQ : 1572607∈Q
  · apply n17 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271,524287,1572607} : Finset ℕ)=insert 1572607 ({5,19,607,6143,8191,58271,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n18 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447,1048573,1572607} : Finset ℕ)=insert 1572607 ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447,1048573} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287,1048573} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,8191,58271,1048573} : Finset ℕ) ({3,5,7,1531} : Finset ℕ)
    0 2 3910489 (fun q : ℕ => if q=6143 then 25161727 else if q=8191 then 35547962 else if q=58271 then 35547962 else if q=1048573 then 35547962 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447} : Finset ℕ)) : False := by
  by_cases inQ : 1048573∈Q
  · apply n15 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271,524287,1048573} : Finset ℕ)=insert 1048573 ({5,19,607,6143,8191,58271,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n16 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447,1048573} : Finset ℕ)=insert 1048573 ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n13 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287,1048447} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,58271,524287,1048447} : Finset ℕ) ({3,5,7,29,139} : Finset ℕ)
    0 2 3912242 (fun q : ℕ => if q=6143 then 25161727 else if q=58271 then 80870305 else if q=524287 then 16777183 else if q=1048447 then 80870305 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n12 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ)) : False := by
  by_cases inQ : 1048447∈Q
  · apply n13 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271,524287,1048447} : Finset ℕ)=insert 1048447 ({5,19,607,6143,8191,58271,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n14 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,1048447} : Finset ℕ)=insert 1048447 ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191,58271} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n12 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271,524287} : Finset ℕ)=insert 524287 ({5,19,607,6143,8191,58271} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n19 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ)) : False := by
  by_cases inQ : 58271∈Q
  · apply n11 h ?_ ban
    rw [show ({5,19,607,6143,8191,58271} : Finset ℕ)=insert 58271 ({5,19,607,6143,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n24 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,58271} : Finset ℕ)=insert 58271 ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ)) : False := by
  by_cases inQ : 8191∈Q
  · apply n10 h ?_ ban
    rw [show ({5,19,607,6143,8191} : Finset ℕ)=insert 8191 ({5,19,607,6143} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n43 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283,8191} : Finset ℕ)=insert 8191 ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n8 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,7283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,524287} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283} : Finset ℕ) ({3,11,383} : Finset ℕ)
    0 2 197669 (fun q : ℕ => if q=6143 then 791848 else if q=7283 then 791848 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,7283,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661,1048573} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283,524287} : Finset ℕ) ({2,3,11,13,383} : Finset ℕ)
    0 2 317300 (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 2136345 else if q=524287 then 2136345 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,7283,524287,1048573} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283,1048573} : Finset ℕ) ({2,3,5,13,383} : Finset ℕ)
    0 2 454978 (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 4354073 else if q=1048573 then 4354073 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n5 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,7283,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 1048573∈Q
  · apply n6 h ?_ ban
    rw [show ({5,19,607,6143,7283,524287,1048573} : Finset ℕ)=insert 1048573 ({5,19,607,6143,7283,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n7 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,1048573} : Finset ℕ)=insert 1048573 ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n4 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143,7283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 524287∈Q
  · apply n5 h ?_ ban
    rw [show ({5,19,607,6143,7283,524287} : Finset ℕ)=insert 524287 ({5,19,607,6143,7283} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n8 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 7283∈Q
  · apply n4 h ?_ ban
    rw [show ({5,19,607,6143,7283} : Finset ℕ)=insert 7283 ({5,19,607,6143} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n9 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,7283} : Finset ℕ)=insert 7283 ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n2 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19,607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 6143∈Q
  · apply n3 h ?_ ban
    rw [show ({5,19,607,6143} : Finset ℕ)=insert 6143 ({5,19,607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n50 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,661,6143} : Finset ℕ)=insert 6143 ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n1 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 607∈Q
  · apply n2 h ?_ ban
    rw [show ({5,19,607} : Finset ℕ)=insert 607 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n103 h inc
    rw [show ({3,7,11,17,23,31,47,67,83,331,607,661} : Finset ℕ)=insert 607 ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  by_cases inQ : 19∈Q
  · apply n1 h ?_ ban
    rw [show ({5,19} : Finset ℕ)=insert 19 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨inQ,inc⟩
  · apply n120 h inc
    rw [show ({3,7,11,17,19,23,31,47,67,83,331,661} : Finset ℕ)=insert 19 ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨inQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3) (has : 5∈Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := n0 h (by simpa using has) ban
end E11BalancedFiveThree

namespace E11PairFinal
open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem impossible {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (five : 5∈Q) (eleven : 11∈Q) (fixed : Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ))
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : 3*(∏i,C i)=2^a+1) (degrees : (∑i,d i)=a)
    (head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0)) (next : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i))
    (lowerF : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃b u : ℕ,Odd b ∧ 3≤b ∧ 2≤u ∧
         1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (upperF : ∀i,F i≤1+1/(2:ℚ)^51) (recipF : ∀i,1≤(1+1/(2:ℚ)^51)*F i) : False := by
  classical
  obtain ⟨T,v,sub,part,closed,unique,square,sumv,spend,arange,rates⟩ :=
    E11TwoForest.data hQ E C d F source degrees head next lowerF tail
  let A (i : Fin 2) := abundance (T i)
  let W (i : Fin 2) := ∑q∈T i,(q+1).factorization 3
  let rate (u : ℕ) : ℚ := if u=1 then 3/2 else if u=2 then 9/8 else if u=4 then 81/64
    else if u=6 then 729/512 else 2187/2048
  have choice (i : Fin 2) : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    rcases rates i with h|h|h|h|h <;> omega
  have value (i : Fin 2) : A i*F i=rate (v i) := by
    rcases rates i with h|h|h|h|h <;> obtain ⟨eq,eq'⟩ := h <;> simpa [rate,A,eq] using eq'
  have bound (i : Fin 2) : rate (v i)-1/(2:ℚ)^50≤A i ∧ A i≤rate (v i)+1/(2:ℚ)^50 := by
    apply E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le _ (value i) (upperF i) (recipF i)
    rcases choice i with h|h|h|h|h <;> norm_num [rate,h]
  have sum : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have indices (i : Fin 2) : i=0 ∨ i=1 := by omega
  have both {i j : Fin 2} (sep : i≠j) : v i+v j=8 := by
    rcases indices i with rfl|rfl <;> rcases indices j with rfl|rfl <;> omega
  have ordinary (i : Fin 2) (q : ℕ) (hq : q∈T i) := hQ q (sub i hq)
  have uniq (i : Fin 2) (q : ℕ) (hq : q∈T i) (p : ℕ) (hp : p∈T i) (r : ℕ) (hr : r∈T i) :=
    unique q (sub i hq) p (sub i hp) r (sub i hr)
  have incA (i : Fin 2) {S : Finset ℕ} (inc : S⊆T i) : abundance S≤A i := by
    have one (q : ℕ) (hq : q∈T i) : (1:ℚ)≤((q:ℚ)+1)/q :=
      (one_le_div (show (0:ℚ)<q by exact_mod_cast (ordinary i q hq).1.pos)).2 (by linarith)
    exact prod_le_prod_of_subset_of_one_le inc (fun q h => zero_le_one.trans (one q (inc h)))
      (fun q h _ => one q h)
  have separate {i j : Fin 2} (diff : i≠j) {q : ℕ} (hi : q∈T i) : q∉T j := by
    intro hj
    exact diff ((part q (sub i hi)).unique hi hj)
  have across {q : ℕ} (hq : q∈Q) (away : q∉T 0) : q∈T 1 := by
    obtain ⟨i,hi,_⟩ := part q hq
    rcases indices i with rfl|rfl
    · exact False.elim (away hi)
    · exact hi
  have cost (i : Fin 2) : W i≤v i := by
    have h:=spend i
    change W i+_≤v i at h
    omega
  have cost0 : W 0+1≤v 0 := by simpa [W] using spend 0
  have bans (i : Fin 2) : Disjoint (T i) ({3,7,17,67,83,331,661}:Finset ℕ) :=
    disjoint_left.mpr (fun _ h => disjoint_left.mp fixed (sub i h))
  have abFive : abundance {5}=6/5 := by decide +kernel
  have abEleven : abundance {11}=12/11 := by decide +kernel
  have abBoth : abundance {5,11}=72/55 := by decide +kernel
  have nineteen (i : Fin 2) (hc : v i=1) : False := by
    have atI (q : ℕ) (qh : q∈Q) (ql : 12/11≤abundance {q}) : q∈T i := by
      by_contra outside
      obtain ⟨j,qj,_⟩:=part q qh
      have diff : i≠j := by rintro rfl; exact outside qj
      have g7 : v j=7 := by have s := both diff; omega
      have hL := ql.trans (incA j (show ({q}:Finset ℕ)⊆T j by simpa using qj))
      have hU := (bound j).2
      rw [g7] at hU
      norm_num [rate] at hU
      linarith
    have f := atI 5 five (by rw [abFive]; norm_num)
    have e := atI 11 eleven (by rw [abEleven])
    have take : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have two := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) take
      (fun _ _ _ => Nat.zero_le _)
    rw [show (∑p∈({5,11}:Finset ℕ),(p+1).factorization 3)=2 by decide +kernel] at two
    change 2≤W i at two
    have c := cost i
    omega
  have lowTwo (i : Fin 2) (hc : v i=2) : False := by
    have win : (9/8-1/(2:ℚ)^50)≤A i ∧ A i≤9/8+1/(2:ℚ)^50 := by simpa [rate,hc] using bound i
    have awayFive : 5∉T i := by
      intro h5
      have h := incA i (show ({5}:Finset ℕ)⊆T i by simpa using h5)
      rw [abFive] at h
      linarith [win.2]
    have wc : W i≤2 := (cost i).trans hc.le
    by_cases has : 11∈T i
    · have form : (∏q∈T i,(1+1/(q:ℚ)))=A i := by
        apply prod_congr rfl
        intro q hq
        have nz : (q:ℚ)≠0 := by exact_mod_cast (ordinary i q hq).1.ne_zero
        field_simp
      apply E11NineEnd.no_window (T i) (ordinary i) has (closed i) (uniq i) (square i) wc
      · intro w2
        have ni : i≠0 := by
          rintro rfl
          change W 0=2 at w2
          omega
        rw [form]
        have mon := mul_le_mul_of_nonneg_left (tail i ni).1 (zero_le_one.trans (arange i).1)
        have val : A i*F i=9/8 := by simpa [rate,hc] using value i
        change A i*F i≤A i*1 at mon
        linarith
      · rw [form]; linarith [win.1]
      · exact form ▸ win.2
    · apply E11SquareEndpoint.two_charges_impossible (ordinary i) (closed i) (uniq i) (square i) _ wc win.1 win.2
      apply disjoint_left.mpr
      intro q hq mem
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact disjoint_left.mp (bans i) hq (by decide)
      · exact awayFive hq
      · exact disjoint_left.mp (bans i) hq (by decide)
      · exact has hq
      · exact disjoint_left.mp (bans i) hq (by decide)
  have v4 (i : Fin 2) : v i=4 := by
    have atLeast (x : ℕ) (c : x=1 ∨ x=2 ∨ x=4 ∨ x=6 ∨ x=7) (n1 : x≠1) (n2 : x≠2) : 4≤x := by
      rcases c with bad|bad|eq|eq|eq
      · exact False.elim (n1 bad)
      · exact False.elim (n2 bad)
      · omega
      · omega
      · omega
    have lo0 := atLeast (v 0) (choice 0) (nineteen 0) (lowTwo 0)
    have lo1 := atLeast (v 1) (choice 1) (nineteen 1) (lowTwo 1)
    have z0 : v 0=4 := by omega
    have z1 : v 1=4 := by omega
    rcases indices i with rfl|rfl
    · exact z0
    · exact z1
  have inp (i : Fin 2) (u : ℕ) (wc : W i≤u) : E11BalancedNumeric.Inputs (T i) u := by
    have win := bound i
    rw [v4] at win
    exact ⟨ordinary i,wc,closed i,uniq i,square i,by simpa [rate,E11BalancedNumeric.low,A] using win.1,
      by simpa [rate,E11BalancedNumeric.high,A] using win.2⟩
  have cannotShare (i : Fin 2) (e : 11∈T i) : 5∉T i := by
    intro f
    have s : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have bothA := incA i s
    rw [abBoth] at bothA
    have upper := (bound i).2
    rw [v4] at upper
    norm_num [rate] at upper
    linarith
  have thr : W 0≤3 := by have h:=v4 0; omega
  have four : W 1≤4 := (cost 1).trans (v4 1).le
  have bz : 11∉T 0 := by
    intro ee
    have missing := cannotShare 0 ee
    apply E11BalancedElevenThree.exclusion (inp 0 3 thr) ee
    rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨missing,bans 0⟩
  have e1 := across eleven bz
  have no51 := cannotShare 1 e1
  have f0 : 5∈T 0 := by
    by_contra no
    exact no51 (across five no)
  let D : Finset ℕ := insert 5 {3,7,17,67,83,331,661}
  have d1 : Disjoint (T 1) D := disjoint_insert_right.mpr ⟨no51,bans 1⟩
  have imp (q : ℕ) (reject : Disjoint (T 1) (insert q D) → False) : q∈T 1 := by
    by_contra out
    exact reject (disjoint_insert_right.mpr ⟨out,d1⟩)
  have h23 : 23∈T 1 := imp 23 (fun h => E11BalancedNo23.exclusion (inp 1 4 four) e1 (by
    rwa [show ({3,5,7,17,23,67,83,331,661}:Finset ℕ)=insert 23 D by decide]))
  have h31 : 31∈T 1 := imp 31 (fun h => E11BalancedNo31.exclusion (inp 1 4 four) e1 (by
    rwa [show ({3,5,7,17,31,67,83,331,661}:Finset ℕ)=insert 31 D by decide]))
  have h47 : 47∈T 1 := imp 47 (fun h => E11BalancedNo47.exclusion (inp 1 4 four) e1 (by
    rwa [show ({3,5,7,17,47,67,83,331,661}:Finset ℕ)=insert 47 D by decide]))
  apply E11BalancedFiveThree.exclusion (inp 0 3 thr) f0
  rw [show ({3,7,11,17,23,31,47,67,83,331,661}:Finset ℕ)=
    insert 47 (insert 31 (insert 23 (insert 11 {3,7,17,67,83,331,661}))) by decide]
  exact disjoint_insert_right.mpr ⟨separate (by decide : (1:Fin 2)≠0) h47,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h31,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h23,disjoint_insert_right.mpr ⟨bz,bans 0⟩⟩⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_two_factors (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) {b r : ℕ} (ob : Odd b) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) (eq : padicValNat 2 n=b*r) : False := by
  obtain ⟨Q,hQ,h5,h11,missing,E⟩:=E11Multiplicity.stripped_separated n perfect repeated eleven five odd
  obtain ⟨C,d,F,source,deg,head,next,lower,tail,upper,recip⟩:=E11TwoTower.two_stages ob orr hb hr
  rw [eq] at E
  exact impossible hQ h5 h11 missing E C d F source deg head next lower tail upper recip

end E11PairFinal

namespace E11PairFinal

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem two_large_factors {a : ℕ} (oa : Odd a) (large : 50^2<a) (composite : ¬a.Prime) :
    ∃ b r : ℕ, Odd b ∧ Odd r ∧ 51≤b ∧ 2≤r ∧ a=b*r := by
  have nz : a≠0 := by omega
  have equation := Nat.prod_primeFactorsList nz
  have factors : ∀p∈a.primeFactorsList,p.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize he : a.primeFactorsList=L at equation factors
  rcases L with _|⟨p,L⟩
  · simp at equation; omega
  rcases L with _|⟨q,L⟩
  · have pp := factors p (by simp)
    simp at equation
    exact False.elim (composite (equation ▸ pp))
  have p2 := (factors p (by simp)).two_le
  have q2 := (factors q (by simp)).two_le
  let u := q*L.prod
  have eq : a=p*u := by simpa [u] using equation.symm
  have nl : L.prod≠0 := by intro h; simp [u,h] at eq; omega
  have u2 : 2≤u := q2.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nl))
  obtain ⟨op,ou⟩ := Nat.odd_mul.mp (eq ▸ oa)
  by_cases h : 51≤p
  · exact ⟨p,u,op,ou,h,u2,eq⟩
  · have hu : 51≤u := by
      by_contra! w
      have hi := Nat.mul_le_mul (show p≤50 by omega) (show u≤50 by omega)
      norm_num at hi large
      omega
    exact ⟨u,p,ou,op,hu,p2,eq.trans (Nat.mul_comm _ _)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_when_large (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) (large : 50^2<padicValNat 2 n) :
    (padicValNat 2 n).Prime := by
  by_contra composite
  obtain ⟨b,r,ob,orr,hb,hr,eq⟩:=two_large_factors (Nat.odd_iff.mpr odd) large composite
  exact no_two_factors n perfect repeated eleven five odd ob orr hb hr eq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem square_bound (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) (square : ∃p : ℕ, p.Prime ∧ padicValNat 2 n=p^2) :
    padicValNat 2 n≤2500 := by
  by_contra! huge
  have h := prime_when_large n perfect repeated eleven five odd (by norm_num; exact huge)
  obtain ⟨p,pp,eq⟩:=square
  rw [eq,pow_two] at h
  exact (Nat.not_prime_mul pp.ne_one pp.ne_one) h

end E11PairFinal

end E1052E11Composite

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  refine ⟨2500,?_⟩
  intro n perfect repeated eleven _ _ _ five _ _ odd _ _ square
  exact E1052E11Composite.E11PairFinal.square_bound n perfect repeated eleven five odd square
