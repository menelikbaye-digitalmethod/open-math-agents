import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1

/-! The least remaining prime in the third residual equation for 47 lies in the finite window up to 283. -/

section

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad

end Core243Event

namespace Core243Large

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]

def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)

end Core243Large

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p

theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

end ElevenForest

namespace OMA.ElevenCensusReplay

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

end OMA.ElevenCensusReplay
end


section

namespace OMA.FortySevenRouted
open Finset ElevenPartitionBridge

def Routes (c q : ℕ) : Prop := c∈used q ∧ ∀r∈used q,c≤r

def owner (q : ℕ) : ℕ:=if hn:(used q).Nonempty then (used q).min' hn else 1

theorem owner_routes {q : ℕ} (hn : (used q).Nonempty) : Routes (owner q) q:=by
  rw [owner,dif_pos hn]
  exact ⟨min'_mem _ _,fun _ h=>min'_le _ _ h⟩

theorem owner_eq_one {q : ℕ} : owner q=1 ↔ used q=∅:=by
  by_cases hn:(used q).Nonempty
  · have has:=used_iff.mp (owner_routes hn).1
    exact ⟨fun eq=>(has.1.ne_one eq).elim,fun eq=>(hn.ne_empty eq).elim⟩
  · rw [not_nonempty_iff_eq_empty] at hn
    simp [owner,hn]

theorem routes_divisor {c q : ℕ} (route : Routes c q) : c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣q+1:=
  used_iff.mp route.1

def Routed (S : Finset ℕ) : ℕ→ℕ→List ℕ→Prop
  | _,_,[]=>True
  | lo,c,q::qs=>q∈S ∧ lo≤q ∧ Routes c q ∧ Routed S (q+1) q qs

def pathMass (qs : List ℕ) : ℚ:=(qs.map ElevenForest.AW).prod
def pathCost (qs : List ℕ) : ℕ:=(qs.map cost).sum

theorem initial {p z g b : ℕ} {O S : Finset ℕ} (op : Odd p)
    (old : ∀r∈O,r.Prime ∧ 5≤r) (future : ∀r∈S,r.Prime ∧ 5≤r) (away : Disjoint O S)
    (no257 : ∀r∈S,¬257∣r+1) (budget : ∑r∈S,cost r=b)
    (row : g=3^b*∏r∈O,r)
    (raw : ((2^(8*p)+1)/257)*2^z*(∏r∈S,(r+1))=2^(8*p+1)*g*(∏r∈S,r)) :
    State (8*p) z b O S:=by
  have divides : 257∣2^(8*p)+1:=by
    rw [pow_mul,show (2:ℕ)^8=256 by decide]
    simpa only [one_pow] using op.nat_add_dvd_pow_add_pow 256 1
  have mult:=Nat.mul_div_cancel' divides
  refine ⟨old,future,away,no257,budget,?_⟩
  calc (2^(8*p)+1)*2^z*(∏r∈S,(r+1))=257*(((2^(8*p)+1)/257)*2^z*(∏r∈S,(r+1))):=by
         calc _= (257*(((2^(8*p)+1)/257)))*2^z*(∏r∈S,(r+1)):=by rw [mult]
              _=_:=by ring
       _=257*(2^(8*p+1)*g*(∏r∈S,r)):=congrArg (257*·) raw
       _=_:=by rw [row,denominator];ring

theorem routed_successor_unique {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {c p q : ℕ} (hp : p∈S) (hq : q∈S) (rp : Routes c p) (rq : Routes c q) : p=q:=by
  obtain ⟨cp,c2,c3,first⟩:=routes_divisor rp
  exact (graph st).2.1 p hp q hq c cp c2 c3 first (routes_divisor rq).2.2.2

theorem routed_step {c q : ℕ} (pr : q.Prime) (nq : q≠2) (hit : Routes c q) : 2*c≤q+1:=by
  obtain ⟨cp,c2,_,dv⟩:=routes_divisor hit
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le cp c2 pr nq dv

private theorem pair_dvd {q c r : ℕ} (qp : q.Prime) (q2 : q≠2)
    (hc : c∈used q) (hr : r∈used q) (distinct : r≠c) : 2*c*r∣q+1:=by
  obtain ⟨cp,c2,_,cd⟩:=used_iff.mp hc
  obtain ⟨rp,r2,_,rd⟩:=used_iff.mp hr
  have two : 2∣q+1:=by have odd:=Nat.odd_iff.mp (qp.odd_of_ne_two q2);omega
  have twoc : Nat.Coprime 2 c:=Nat.Coprime.symm (cp.coprime_iff_not_dvd.mpr fun d=>c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d))
  have next : Nat.Coprime (2*c) r:=by
    apply Nat.Coprime.symm
    apply rp.coprime_iff_not_dvd.mpr
    intro bad
    rcases rp.dvd_mul.mp bad with l|t
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp l)
    · exact distinct ((Nat.prime_dvd_prime_iff_eq rp cp).mp t)
  exact next.mul_dvd_of_dvd_of_dvd (twoc.mul_dvd_of_dvd_of_dvd two cd) rd

theorem other_below_floor {q c lo : ℕ} (qp : q.Prime) (q2 : q≠2) (hit : Routes c q)
    (small : q<2*c*max c lo-1) {r : ℕ} (hr : r∈(used q).erase c) : c<r ∧ r<lo:=by
  obtain ⟨ne,mem⟩:=mem_erase.mp hr
  have lt : c<r:=lt_of_le_of_ne (hit.2 r mem) ne.symm
  refine ⟨lt,?_⟩
  by_contra! high
  have product:=Nat.le_of_dvd (Nat.succ_pos q) (pair_dvd qp q2 hit.1 mem ne)
  have bigger:=Nat.mul_le_mul_left (2*c) (max_le lt.le high)
  omega

def SlotsAt (S O : Finset ℕ) (lo c : ℕ) : Prop:=
  ∀q∈S,Routes c q → ∀r∈used q,c<r → r<lo → r∈O

theorem actual_slots {a z b lo c : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (floor : ∀p∈S,lo≤p) : SlotsAt S O lo c:=by
  intro q hq _ r hr _ less
  obtain ⟨rp,r2,r3,dv⟩:=used_iff.mp hr
  rcases mem_union.mp ((graph st).1 q hq r rp r2 r3 dv) with old|future
  · exact old
  · exact (less.not_ge (floor r future)).elim

theorem recursive_slots (S : Finset ℕ) (c : ℕ) : SlotsAt S ∅ (c+1) c:=by
  intro _ _ _ r _ larger below
  omega

def Shape (O : Finset ℕ) (lo c q : ℕ) : Prop:=
  ∃B⊆O.filter (fun r=>c<r ∧ r<lo),∃k:ℕ,1≤k ∧ q+1=2^k*3^(cost q)*(c*∏r∈B,r)

theorem shape_below {a z b lo c q : ℕ} {O S E : Finset ℕ} (st : State a z b O S)
    (slots : SlotsAt S E lo c) (hq : q∈S) (hit : Routes c q)
    (small : q<2*c*max c lo-1) : Shape E lo c q:=by
  have pq:=st.future q hq
  let B:=(used q).erase c
  have sub : B⊆E.filter (fun r=>c<r ∧ r<lo):=by
    intro r hr
    have lt:=other_below_floor pq.1 (by omega) hit small hr
    have mem:=(mem_erase.mp hr).2
    exact mem_filter.mpr ⟨slots q hq hit r mem lt.1 lt.2,lt⟩
  have even : 2∣q+1:=by have odd:=Nat.odd_iff.mp (pq.1.odd_of_ne_two (by omega));omega
  refine ⟨B,sub,(q+1).factorization 2,Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) even,?_⟩
  have full:=candidate_shape ((graph st).2.2 q hq)
  have product : c*(∏r∈B,r)=(∏r∈used q,r):=mul_prod_erase _ id hit.1
  rw [product]
  exact full

end OMA.FortySevenRouted
end


section

namespace OMA.FortySevenRouted
open Finset ElevenPartitionBridge ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def stopAt (mult c lo : ℕ) : ℕ:=max (lo+1) (min (2*c*max c lo-1) (lo*mult))

theorem stop_below (mult : ℕ) {c lo : ℕ} (hc : 2≤c) (hl : 2≤lo) :
    lo≤ stopAt mult c lo ∧ stopAt mult c lo≤2*c*max c lo-1:=by
  have big : 4*lo≤2*c*max c lo:=Nat.mul_le_mul (by omega) (le_max_right _ _)
  refine ⟨(Nat.le_succ _).trans (le_max_left _ _),max_le (by omega) (min_le_left _ _)⟩

private theorem positiveA (p : ℕ) : 0≤AW p:=by unfold AW;positivity

private theorem one_beta {p : ℕ} (hp : 2≤p) : (1:ℚ)≤BW p:=by
  have ge : (1:ℚ)≤AW p:=by unfold AW;exact le_add_of_nonneg_right (by positivity)
  exact ge.trans (one_add_le_B hp)

theorem tail_beta {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ 5≤p)
    {c lo : ℕ} {xs : List ℕ} (hc : 2≤c) (chain : Routed S lo c xs) :
    AW c*pathMass xs≤BW c:=by
  induction xs generalizing c lo with
  | nil => simpa only [pathMass,List.map_nil,List.prod_nil,mul_one,AW,BW] using (one_add_le_B (p:=c) hc)
  | cons q qs ih =>
    obtain ⟨hq,_,route,tail⟩:=chain
    have actual:=pr q hq
    have grow:=routed_step actual.1 (by omega) route
    have rest:=ih (c:=q) (lo:=q+1) (by omega) tail
    calc AW c*pathMass (q::qs)=AW c*(AW q*pathMass qs):=rfl
         _≤AW c*BW q:=mul_le_mul_of_nonneg_left rest (positiveA c)
         _≤BW c:=B_step hc grow

structure PathUpper (mult : ℕ) (accept : ℕ→Prop)
    (E : ℕ→Finset ℕ→ℕ→ℕ→ℕ→ℚ) : Prop where
  base : ∀other c lo k, 2≤c → 2≤lo → BW (max lo (2*c-1))≤E 0 other c lo k
  far : ∀d other c lo k, 2≤c → 2≤lo → BW (stopAt mult c lo)≤E (d+1) other c lo k
  next : ∀d other c lo k q, 2≤c → 2≤lo → lo≤q → q<stopAt mult c lo →
    accept q → Shape other lo c q → cost q≤k →
    AW q*E d ∅ q (q+1) (k-cost q)≤E (d+1) other c lo k

theorem path_upper_sound {a z b mult : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {accept : ℕ→Prop} (ok : ∀q∈S,accept q) {E : ℕ→Finset ℕ→ℕ→ℕ→ℕ→ℚ}
    (cert : PathUpper mult accept E) {d c lo k : ℕ} {other : Finset ℕ} {xs : List ℕ}
    (hc : 2≤c) (hl : 2≤lo) (slots : SlotsAt S other lo c) (chain : Routed S lo c xs)
    (fits : pathCost xs≤k) : pathMass xs≤E d other c lo k:=by
  induction d generalizing other c lo k xs with
  | zero =>
    have base:=cert.base other c lo k hc hl
    have low : 2≤ max lo (2*c-1):=hl.trans (le_max_left _ _)
    cases xs with
    | nil => exact (one_beta low).trans base
    | cons q qs =>
      obtain ⟨hq,floor,route,tail⟩:=chain
      have actual:=st.future q hq
      have grows:=routed_step actual.1 (by omega) route
      have large : max lo (2*c-1)≤q:=max_le floor (by omega)
      exact (tail_beta st.future (by omega : 2≤q) tail).trans ((B_anti low large).trans base)
  | succ d ih =>
    have stop:=stop_below mult hc hl
    have far:=cert.far d other c lo k hc hl
    cases xs with
    | nil => exact (one_beta (hl.trans stop.1)).trans far
    | cons q qs =>
      obtain ⟨hq,floor,route,tail⟩:=chain
      have actual:=st.future q hq
      by_cases small:q<stopAt mult c lo
      · have shape:=shape_below st slots hq route (small.trans_le stop.2)
        change cost q+pathCost qs≤k at fits
        have tailFit : pathCost qs≤k-cost q:=by omega
        have after:=ih (c:=q) (lo:=q+1) (k:=k-cost q) (other:=∅) (xs:=qs)
          (by omega) (by omega) (recursive_slots S q) tail tailFit
        exact (mul_le_mul_of_nonneg_left after (positiveA q)).trans
          (cert.next d other c lo k q hc hl floor small (ok q hq) shape (by omega))
      · have large : stopAt mult c lo≤q:=by omega
        exact (tail_beta st.future (by omega : 2≤q) tail).trans ((B_anti (hl.trans stop.1) large).trans far)

end OMA.FortySevenRouted
end


section

namespace Core243Event

def windowDoubles (H L fuel z : ℕ) : List ℕ :=
  if z=0 then [] else
    let k := if z≤L then (L/z).log2+1 else 0
    if fuel≤k then [] else doubles H (fuel-k) (z <<< k)

private theorem doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private theorem doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
    z≤x ∧ x≤H := by
  induction fuel generalizing z with
  | zero => simp [doubles] at mem
  | succ f ih =>
    rw [doubles] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · omega
      · have := ih rest
        omega
    · contradiction

private theorem filter_skip {H L : ℕ} (fuel z k : ℕ)
    (skip : ∀ t<k, z*2^t≤L) :
    (doubles H fuel z).filter (fun x => decide (L<x)) =
      (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) := by
  induction k generalizing fuel z with
  | zero => simp
  | succ k ih =>
    have drop : z≤L := by simpa using skip 0 (Nat.succ_pos _)
    have tail : ∀ t<k, (2*z)*2^t≤L := by
      intro t ht
      have h := skip (t+1) (by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
    cases fuel with
    | zero => simp [doubles]
    | succ f =>
      have head : (doubles H (f+1) z).filter (fun x => decide (L<x)) =
          (doubles H f (2*z)).filter (fun x => decide (L<x)) := by
        by_cases hz : z≤H
        · simp [doubles,hz,show ¬L<z by omega]
        · rw [doubles_empty _ (by omega),doubles_empty _ (by omega)]
      rw [head,ih f (2*z) tail]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,mul_comm]

theorem windowDoubles_eq (H L fuel z : ℕ) :
    windowDoubles H L fuel z = (doubles H fuel z).filter (fun x => decide (L<x)) := by
  by_cases zero : z=0
  · subst z
    simp only [windowDoubles]
    induction fuel with
    | zero => rfl
    | succ n ih => simpa [doubles] using ih
  let k := if z≤L then (L/z).log2+1 else 0
  have pos : 0<z := Nat.pos_of_ne_zero zero
  have dropped : ∀ t<k, z*2^t ≤ L := by
    intro t ht
    by_cases low : z≤L
    · simp only [k,low,if_true] at ht
      have dp : L/z ≠ 0 := (Nat.div_pos low pos).ne'
      have le : 2^t ≤ L/z := (Nat.le_log2 dp).mp (by omega)
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp le
    · simp [k,low] at ht
  have first : L<z*2^k := by
    by_cases low : z≤L
    · simp only [k,low,if_true]
      have lt : L/z < 2^((L/z).log2+1) := Nat.lt_log2_self
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp lt
    · simpa [k,low] using (Nat.lt_of_not_ge low)
  rw [filter_skip fuel z k dropped]
  have all : (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) =
      doubles H (fuel-k) (z*2^k) :=
    List.filter_eq_self.mpr fun x hx => by simpa using first.trans_le (doubles_bounds hx).1
  rw [all]
  unfold windowDoubles
  rw [if_neg zero]
  change (if fuel≤k then [] else doubles H (fuel-k) (z <<< k)) = _
  rw [Nat.shiftLeft_eq]
  split
  · rename_i short
    rw [Nat.sub_eq_zero_of_le short]
    rfl
  · rfl

end Core243Event
end


section

namespace OMA.Eleven47.ResidualWindows

def ceilQuot (n d : ℕ) : ℕ := (n+d-1)/d

def scale (Q n d : ℕ) : ℕ := ceilQuot (n*Q) d

def roundMul (Q x y : ℕ) : ℕ := ceilQuot (x*y) Q

def val (Q x : ℕ) : ℚ := (x:ℚ)/Q

theorem le_ceilQuot_mul (n d : ℕ) (hd : 0 < d) : n ≤ ceilQuot n d*d := by
  have decomp := Nat.mod_add_div (n+d-1) d
  have small := Nat.mod_lt (n+d-1) hd
  unfold ceilQuot
  rw [Nat.mul_comm]
  omega

theorem scale_sound {Q n d : ℕ} (hQ : 0 < Q) (hd : 0 < d) :
    (n:ℚ)/d ≤ val Q (scale Q n d) := by
  apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hQ)).mpr
  exact_mod_cast le_ceilQuot_mul (n*Q) d hd

theorem roundMul_sound {Q x y : ℕ} (hQ : 0 < Q) :
    val Q x*val Q y ≤ val Q (roundMul Q x y) := by
  have pos : (0:ℚ) < Q := by exact_mod_cast hQ
  have bound : (x:ℚ)*y ≤ (roundMul Q x y:ℚ)*Q := by
    exact_mod_cast le_ceilQuot_mul (x*y) Q hQ
  unfold val
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos pos pos) pos).mpr
  calc
    (x:ℚ)*y*Q ≤ (roundMul Q x y:ℚ)*Q*Q := mul_le_mul_of_nonneg_right bound pos.le
    _ = _ := by ring

def merge (Q : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k+1)).sup fun i => roundMul Q (f i) (g (k-i))

theorem merge_free (Q C : ℕ) (hQ : 0 < Q) (f : ℕ → ℕ) (k : ℕ) :
    merge Q f (fun j => if j=0 then C else 0) k = roundMul Q (f k) C := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    have le := Finset.mem_range.mp hi
    by_cases eq : i=k
    · simp [eq]
    · have away : k-i≠0 := by omega
      have gone : (Q-1)/Q=0 := Nat.div_eq_of_lt (by omega)
      simp [away,roundMul,ceilQuot,gone]
  · have mem : k∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    simpa [merge] using (Finset.le_sup (s:=Finset.range (k+1))
      (f:=fun i => roundMul Q (f i) (if k-i=0 then C else 0)) mem)

theorem merge_sound {Q i j : ℕ} {x y : ℚ} (hQ : 0 < Q)
    (f g : ℕ → ℕ) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hx : x ≤ val Q (f i)) (hy : y ≤ val Q (g j)) :
    x*y ≤ val Q (merge Q f g (i+j)) := by
  have m : roundMul Q (f i) (g j) ≤ merge Q f g (i+j) := by
    simpa [merge] using (Finset.le_sup (s:=Finset.range (i+j+1))
      (f:=fun z => roundMul Q (f z) (g (i+j-z))) (Finset.mem_range.mpr (by omega : i < i+j+1)))
  calc
    x*y ≤ val Q (f i)*val Q (g j) := mul_le_mul hx hy y0 (x0.trans hx)
    _ ≤ _ := roundMul_sound hQ
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast m) (by positivity)

private theorem fold_aux {α : Type*} {Q : ℕ} (hQ : 0 < Q) (xs : List α)
    (w : α → ℚ) (cost : α → ℕ) (caps : α → ℕ → ℕ)
    (nonneg : ∀x∈xs,0 ≤ w x) (bound : ∀x∈xs,w x ≤ val Q (caps x (cost x)))
    (acc : ℕ → ℕ) (k : ℕ) (x : ℚ) (h0 : 0 ≤ x) (hx : x ≤ val Q (acc k)) :
    x*(xs.map w).prod ≤ val Q
      ((xs.foldl (fun memo item => merge Q memo (caps item)) acc) (k+(xs.map cost).sum)) := by
  induction xs generalizing acc k x with
  | nil => simpa using hx
  | cons a t ih =>
    have aw := nonneg a (by simp)
    have ab := bound a (by simp)
    have start := merge_sound hQ acc (caps a) h0 aw hx ab
    have tail := ih (fun q h => nonneg q (List.mem_cons_of_mem _ h))
      (fun q h => bound q (List.mem_cons_of_mem _ h))
      (merge Q acc (caps a)) (k+cost a) (x*w a) (mul_nonneg h0 aw) start
    simpa [Nat.add_assoc,mul_assoc] using tail

theorem fold_budget {α : Type*} {Q : ℕ} (hQ : 0 < Q) (xs : List α)
    (w : α → ℚ) (cost : α → ℕ) (caps : α → ℕ → ℕ) (budget : ℕ)
    (nonneg : ∀x∈xs,0 ≤ w x) (bound : ∀x∈xs,w x ≤ val Q (caps x (cost x)))
    (cost_le : (xs.map cost).sum ≤ budget) :
    (xs.map w).prod ≤ val Q
      ((xs.foldl (fun memo item => merge Q memo (caps item)) (fun _ => Q)) budget) := by
  have unit : (1:ℚ) ≤ val Q Q := by simp [val,(Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ) : (Q:ℚ)≠0)]
  have h := fold_aux hQ xs w cost caps nonneg bound (fun _ => Q)
    (budget-(xs.map cost).sum) 1 (by decide) unit
  simpa only [one_mul,Nat.sub_add_cancel cost_le] using h

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.FortySevenRouted
open Finset ElevenPartitionBridge ElevenForest
open OMA.Eleven47.ResidualWindows (val scale roundMul scale_sound roundMul_sound)

def nearby (E : Finset ℕ) (c lo k stop : ℕ) : List (ℕ×ℕ):=
  let peers:=(E.filter (fun r=>c< r)).sort (· ≤ ·)
  (Core243Event.products (stop/(2*c)) peers).flatMap fun prod=>
    (List.range (k+1)).flatMap fun j=>
      (Core243Event.windowDoubles stop lo (stop.log2+1) (2*(c*prod)*3^j)).map (fun w=>(w-1,j))

theorem nearby_complete {E : Finset ℕ} {c lo k stop q : ℕ}
    (c2 : 2 ≤ c) (low : lo ≤ q) (upper : q< stop) (budget : cost q ≤ k) (form : Shape E lo c q) :
    (q,cost q)∈nearby E c lo k stop:=by
  obtain ⟨B,sub,n,positive,shape⟩:=form
  let peers:=(E.filter (fun r=>c< r)).sort (· ≤ ·)
  let take:=fun r=>decide (r∈B)
  have pr (r : ℕ) (hr : r∈peers) : 0< r:=by
    have old : r∈E.filter (fun t=>c< t):=(Finset.mem_sort (· ≤ ·)).mp hr
    have z:=(mem_filter.mp old).2
    omega
  have filtered : (peers.filter take).toFinset=B:=by
    ext r
    simp only [List.mem_toFinset,List.mem_filter,take,decide_eq_true_eq]
    refine ⟨And.right,fun hr=>⟨?_,hr⟩⟩
    have entry:=mem_filter.mp (sub hr)
    exact (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mpr ⟨entry.1,entry.2.1⟩)
  have pair : (peers.filter take).prod=∏r∈B,r:=by
    have nd : peers.Nodup:=Finset.sort_nodup _ _
    have eq:=List.prod_toFinset id (List.Nodup.filter take nd)
    simpa only [filtered,List.map_id_fun,id_eq] using eq.symm
  let prod:=(peers.filter take).prod
  let m:=2*(c*prod)*3^(cost q)
  obtain ⟨t,et⟩:∃t,n=t+1:=⟨n-1,by omega⟩
  have eq : q+1=m*2^t:=by
    rw [shape,et,pow_succ]
    dsimp only [m,prod]
    rw [pair]
    ring
  have mpos : 0 < m:=by
    by_contra! no
    have zero : m=0:=by omega
    rw [zero,zero_mul] at eq
    omega
  have powSmall : 2^t ≤ q+1:=by rw [eq];exact Nat.le_mul_of_pos_left _ mpos
  have stopPos : stop≠0:=by omega
  have bit:= (Nat.le_log2 stopPos).mpr (powSmall.trans (by omega : q+1 ≤ stop))
  have mSmall : m ≤ q+1:=by rw [eq];exact Nat.le_mul_of_pos_right _ (by positivity)
  have prodSmall : prod ≤ stop/(2*c):=by
    apply (Nat.le_div_iff_mul_le (by omega : 0< 2*c)).mpr
    have bound : prod*(2*c) ≤ m:=by
      calc _=2*(c*prod):=by ring
           _ ≤ m:=Nat.le_mul_of_pos_right _ (by positivity)
    exact bound.trans (mSmall.trans (by omega))
  have first:=Core243Event.products_filter_complete (stop/(2*c)) peers take pr prodSmall
  have win : q+1∈Core243Event.windowDoubles stop lo (stop.log2+1) m:=by
    rw [Core243Event.windowDoubles_eq]
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (by omega)⟩
    rw [eq]
    exact Core243Event.doubles_complete stop (stop.log2+1) m t (by omega) (by rw [←eq];omega)
  refine List.mem_flatMap.mpr ⟨prod,first,List.mem_flatMap.mpr ⟨cost q,List.mem_range.mpr (by omega),?_⟩⟩
  exact List.mem_map.mpr ⟨q+1,win,by simp⟩

private def best (xs : List ℕ) (initial : ℕ):=xs.foldl max initial

private theorem best_ge_start (xs : List ℕ) (n : ℕ) : n ≤ best xs n:=by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left n x).trans (ih (max n x))

private theorem best_ge_mem {x : ℕ} (xs : List ℕ) (n : ℕ) (h : x∈xs) : x ≤ best xs n:=by
  induction xs generalizing n with
  | nil => contradiction
  | cons r xs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact (le_max_right n x).trans (best_ge_start xs (max n x))
    · exact ih (max n r) tail

def alphaI (Q p : ℕ):=scale Q (p+1) p
def betaI (Q p : ℕ):=scale Q (p+1) (p-1)

def chooseParent (Q mult : ℕ) (ok : ℕ→Bool) : ℕ→Finset ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,c,lo,_=>betaI Q (max lo (2*c-1))
  | d+1,other,c,lo,k=>
    let stop:=stopAt mult c lo
    let labels:=(nearby other c lo k stop).filter (fun x=>ok x.1)
    best (labels.map (fun x=>roundMul Q (alphaI Q x.1) (chooseParent Q mult ok d ∅ x.1 (x.1+1) (k-x.2))))
      (betaI Q stop)

private theorem val_mono (Q : ℕ) {x y : ℕ} (h : x ≤ y) : val Q x ≤ val Q y:=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem alpha_sound {Q p : ℕ} (hQ : 0< Q) (hp : 0< p) : AW p ≤ val Q (alphaI Q p):=by
  have cert:=scale_sound (n:=p+1) hQ hp
  calc AW p=((p+1:ℕ):ℚ)/p:=by
         unfold AW
         push_cast
         field_simp
       _ ≤ _:=cert

theorem beta_sound {Q p : ℕ} (hQ : 0< Q) (hp : 2 ≤ p) : BW p ≤ val Q (betaI Q p):=by
  have cert:=scale_sound (n:=p+1) hQ (by omega : 0< p-1)
  simpa only [betaI,BW,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ p)] using cert

theorem chooseParent_checked {Q : ℕ} (hQ : 0< Q) (mult : ℕ) (ok : ℕ→Bool) :
    PathUpper mult (fun q=>ok q=true)
      (fun d other c lo k=>val Q (chooseParent Q mult ok d other c lo k)):=by
  constructor
  · intro other c lo k _ hl
    exact beta_sound hQ (hl.trans (le_max_left _ _))
  · intro d other c lo k hc hl
    have stop:= (stop_below mult hc hl).1
    exact (beta_sound hQ (hl.trans stop)).trans (val_mono Q (best_ge_start _ _))
  · intro d other c lo k q hc hl lq top keep form kq
    let stop:=stopAt mult c lo
    let labels:=(nearby other c lo k stop).filter (fun x=>ok x.1)
    let f:=fun (x:ℕ×ℕ)=>roundMul Q (alphaI Q x.1) (chooseParent Q mult ok d ∅ x.1 (x.1+1) (k-x.2))
    have mem : (q,cost q)∈labels:=List.mem_filter.mpr ⟨nearby_complete hc lq top kq form,keep⟩
    have take:=best_ge_mem (labels.map f) (betaI Q stop) (List.mem_map.mpr ⟨(q,cost q),mem,rfl⟩)
    have aa:=alpha_sound hQ (p:=q) (by omega)
    have nn : 0 ≤ val Q (chooseParent Q mult ok d ∅ q (q+1) (k-cost q)):=by unfold OMA.Eleven47.ResidualWindows.val;positivity
    exact (mul_le_mul_of_nonneg_right aa nn).trans ((roundMul_sound hQ).trans (val_mono Q take))

theorem chooseParent_sound {a z b Q : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (hQ : 0< Q) (mult : ℕ) (ok : ℕ→Bool) (actual : ∀q∈S,ok q=true)
    {d c lo k : ℕ} {other : Finset ℕ} {xs : List ℕ}
    (hc : 2 ≤ c) (hl : 2 ≤ lo) (slots : SlotsAt S other lo c) (chain : Routed S lo c xs)
    (fits : pathCost xs ≤ k) : pathMass xs ≤ val Q (chooseParent Q mult ok d other c lo k):=
  path_upper_sound st actual (chooseParent_checked hQ mult ok) hc hl slots chain fits

end OMA.FortySevenRouted
end


section

namespace OMA.Eleven47.ResidualWindows

def trial : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def possiblePrime (r : ℕ) : Bool :=
  decide (2 ≤ r ∧ r≠49141) && !(trial.any (Core243Event.divisorReject r)) &&
    !Core243Event.fermatReject (r.log2+1) r 2 &&
    !Core243Event.fermatReject (r.log2+1) r 3

theorem possiblePrime_of_prime {r : ℕ} (pr : r.Prime) : possiblePrime r=true := by
  have ne : r≠49141 := by
    rintro rfl
    exact Nat.not_prime_of_dvd_of_lt (by decide : 157∣49141) (by decide) (by decide) pr
  have t : trial.any (Core243Event.divisorReject r)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
    exact Core243Event.divisorReject_sound hp pr
  have f (a : ℕ) : Core243Event.fermatReject (r.log2+1) r a=false :=
    Bool.eq_false_iff.mpr fun h => Core243Event.fermatReject_sound h pr
  simp [possiblePrime,pr.two_le,ne,t,f]

def allowed (catalog : List ℕ) (r : ℕ) : Bool :=
  decide (r≠257 ∧ r≠331 ∧ r≠661 ∧ ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1 ∧
    (¬127∣r+1 ∨ 30000 ≤ r ∨ r∈catalog)) && possiblePrime r

theorem allowed_of_prime (catalog : List ℕ) {r : ℕ} (pr : r.Prime)
    (off : r∉({257,331,661}:Finset ℕ)) (shifts : ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (gate : 127∣r+1 → 30000 ≤ r ∨ r∈catalog) : allowed catalog r=true := by
  have absent : r≠257 ∧ r≠331 ∧ r≠661 := by simpa using off
  have cases : ¬127∣r+1 ∨ 30000 ≤ r ∨ r∈catalog := by
    by_cases h : 127∣r+1
    · exact Or.inr (gate h)
    · exact Or.inl h
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨absent.1,absent.2.1,absent.2.2,shifts.1,shifts.2.1,shifts.2.2,cases⟩,
    possiblePrime_of_prime pr⟩

theorem gate_of_supplier {S : Finset ℕ} {catalog : List ℕ}
    (supplier : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧ (30000 ≤ q ∨ q∈catalog))
    {r : ℕ} (mem : r∈S) (dv : 127∣r+1) : 30000 ≤ r ∨ r∈catalog := by
  obtain ⟨q,_,_,unique,cat⟩ := supplier
  rw [unique r mem dv]
  exact cat

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge FortySevenRouted

def smoothStart (lo j : ℕ) : ℕ :=
  let m:=2*3^j
  m*2^(lo/m).size

def smoothSmall (lo j : ℕ) : List ℕ :=
  (List.range 16).map fun i => smoothStart lo j*2^i-1

def smoothTail (lo j : ℕ) : ℕ := smoothStart lo j*2^16-1

theorem smooth_split {lo j k q : ℕ} (lb : lo ≤ q) (kp : 0 < k) (sh : q+1=2^k*3^j) :
    q∈smoothSmall lo j ∨ smoothTail lo j ≤ q := by
  cases k with
  | zero => omega
  | succ k =>
    let m:=2*3^j
    let h:=(lo/m).size
    have mp : 0 < m := by dsimp [m];positivity
    have base : q+1=m*2^k := by rw [sh,pow_succ];unfold m;ring
    have mn : h ≤ k := by
      apply Nat.size_le.mpr
      apply (Nat.div_lt_iff_lt_mul mp).mpr
      rw [Nat.mul_comm]
      omega
    have back : q+1=smoothStart lo j*2^(k-h) := by
      change q+1=m*2^h*2^(k-h)
      rw [Nat.mul_assoc,←pow_add,show h+(k-h)=k by omega]
      exact base
    by_cases small : k-h < 16
    · left
      exact List.mem_map.mpr ⟨k-h,List.mem_range.mpr small,by omega⟩
    · right
      have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ k-h by omega)
      have h := Nat.mul_le_mul_left (smoothStart lo j) pw
      unfold smoothTail
      omega

theorem empty_used_shape {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {p : ℕ} (pm : p∈S) (no : used p=∅) :
    0 < (p+1).factorization 2 ∧ p+1=2^(p+1).factorization 2*3^(cost p) := by
  obtain ⟨pr,pl⟩ := st.future p pm
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have div : 2∣p+1 := by omega
  exact ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) div,
    by simpa only [no,Finset.prod_empty,mul_one] using candidate_shape ((graph st).2.2 p pm)⟩

theorem smooth_card {a z b j : ℕ} {O S R : Finset ℕ} (st : State a z b O S)
    (inc : R⊆S) (jp : 0 < j) (uniform : ∀r∈R,cost r=j) : R.card ≤ b/j := by
  apply (Nat.le_div_iff_mul_le jp).mpr
  calc
    R.card*j = ∑r∈R,j := by simp
    _ = ∑r∈R,cost r := Finset.sum_congr rfl (fun r h => (uniform r h).symm)
    _ ≤ ∑r∈S,cost r := Finset.sum_le_sum_of_subset_of_nonneg inc (by simp)
    _ = b := st.total

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open OMA.FortySevenRouted

inductive WindowLine where
  | slot (c : ℕ)
  | mers (p : ℕ)
  | mersTail
  | smooth (j i : ℕ)
  | smoothTail (j i : ℕ)
deriving DecidableEq, Repr

def smoothAt (lo j i : ℕ) : ℕ := smoothStart lo j*2^i-1

def lines (O : List ℕ) (lo b : ℕ) (ok : ℕ → Bool) : List WindowLine :=
  O.map WindowLine.slot ++
  ((OMA.ElevenCensusReplay.mersennes.filter fun q => decide (lo ≤ q)).map WindowLine.mers) ++
  [.mersTail] ++
  (List.range b).flatMap fun h =>
    let j:=h+1
    (((List.range 16).filter fun i => ok (smoothAt lo j i)).map (WindowLine.smooth j)) ++
    ((List.range (b/j)).map (WindowLine.smoothTail j))

def mersPower (lo : ℕ) : ℕ := 2^max 62 (lo.log2+1)

def lineCap (Q lo : ℕ) (old child : ℕ → ℕ → ℕ) : WindowLine → ℕ → ℕ
  | .slot r,k => old r k
  | .mers q,k => roundMul Q (alphaI Q q) (child q k)
  | .mersTail,k => if k=0 then scale Q (mersPower lo) (mersPower lo-4) else 0
  | .smooth j i,k =>
      if k<j then Q else
        let q:=smoothAt lo j i
        roundMul Q (alphaI Q q) (child q (k-j))
  | .smoothTail j _,k => if k<j then Q else betaI Q (smoothTail lo j)

def globalCap (Q : ℕ) (O : List ℕ) (lo b : ℕ) (ok : ℕ → Bool)
    (old child : ℕ → ℕ → ℕ) : ℕ :=
  ((lines O lo b ok).foldl (fun acc g => merge Q acc (lineCap Q lo old child g)) (fun _ => Q)) b

theorem globalCap_sound {Q lo b : ℕ} (hQ : 0 < Q) (O : List ℕ) (ok : ℕ→Bool)
    (old child : ℕ→ℕ→ℕ) (w : WindowLine→ℚ) (s : WindowLine→ℕ)
    (pos : ∀L∈lines O lo b ok,0 ≤ w L)
    (bd : ∀L∈lines O lo b ok,w L ≤ val Q (lineCap Q lo old child L (s L)))
    (charged : ((lines O lo b ok).map s).sum ≤ b) :
    ((lines O lo b ok).map w).prod ≤ val Q (globalCap Q O lo b ok old child) :=
  fold_budget hQ (lines O lo b ok) w s (lineCap Q lo old child) b pos bd charged

theorem smoothAt_mem {lo j p : ℕ} (h : p∈smoothSmall lo j) :
    ∃ i < 16, smoothAt lo j i=p := by
  obtain ⟨i,im,eq⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp im,eq⟩

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.FortySevenRouted
open Finset ElevenPartitionBridge ElevenForest
open OMA.Eleven47.ResidualWindows (val roundMul roundMul_sound)

def nearbyList (E : List ℕ) (c lo k stop : ℕ) : List (ℕ×ℕ):=
  let peers:=(E.filter (fun r=>decide (c<r)))
  (Core243Event.products (stop/(2*c)) peers).flatMap fun prod=>
    (List.range (k+1)).flatMap fun j=>
      (Core243Event.windowDoubles stop lo (stop.log2+1) (2*(c*prod)*3^j)).map (fun w=>(w-1,j))

theorem nearbyList_complete {E : List ℕ} {c lo k stop q : ℕ}
    (nd : E.Nodup) (c2 : 2 ≤ c) (low : lo ≤ q) (upper : q< stop) (budget : cost q ≤ k) (form : Shape E.toFinset lo c q) :
    (q,cost q)∈nearbyList E c lo k stop:=by
  obtain ⟨B,sub,n,positive,shape⟩:=form
  let peers:=(E.filter (fun r=>decide (c<r)))
  let take:=fun r=>decide (r∈B)
  have pr (r : ℕ) (hr : r∈peers) : 0< r:=by
    have z:=of_decide_eq_true (List.mem_filter.mp hr).2
    omega
  have filtered : (peers.filter take).toFinset=B:=by
    ext r
    simp only [List.mem_toFinset,List.mem_filter,take,decide_eq_true_eq]
    refine ⟨And.right,fun hr=>⟨?_,hr⟩⟩
    have entry:=mem_filter.mp (sub hr)
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp entry.1,decide_eq_true entry.2.1⟩
  have pair : (peers.filter take).prod=∏r∈B,r:=by
    have nd : peers.Nodup:= List.Nodup.filter _ nd
    have eq:=List.prod_toFinset id (List.Nodup.filter take nd)
    simpa only [filtered,List.map_id_fun,id_eq] using eq.symm
  let prod:=(peers.filter take).prod
  let m:=2*(c*prod)*3^(cost q)
  obtain ⟨t,et⟩:∃t,n=t+1:=⟨n-1,by omega⟩
  have eq : q+1=m*2^t:=by
    rw [shape,et,pow_succ]
    dsimp only [m,prod]
    rw [pair]
    ring
  have mpos : 0 < m:=by
    by_contra! no
    have zero : m=0:=by omega
    rw [zero,zero_mul] at eq
    omega
  have powSmall : 2^t ≤ q+1:=by rw [eq];exact Nat.le_mul_of_pos_left _ mpos
  have stopPos : stop≠0:=by omega
  have bit:= (Nat.le_log2 stopPos).mpr (powSmall.trans (by omega : q+1 ≤ stop))
  have mSmall : m ≤ q+1:=by rw [eq];exact Nat.le_mul_of_pos_right _ (by positivity)
  have prodSmall : prod ≤ stop/(2*c):=by
    apply (Nat.le_div_iff_mul_le (by omega : 0< 2*c)).mpr
    have bound : prod*(2*c) ≤ m:=by
      calc _=2*(c*prod):=by ring
           _ ≤ m:=Nat.le_mul_of_pos_right _ (by positivity)
    exact bound.trans (mSmall.trans (by omega))
  have first:=Core243Event.products_filter_complete (stop/(2*c)) peers take pr prodSmall
  have win : q+1∈Core243Event.windowDoubles stop lo (stop.log2+1) m:=by
    rw [Core243Event.windowDoubles_eq]
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (by omega)⟩
    rw [eq]
    exact Core243Event.doubles_complete stop (stop.log2+1) m t (by omega) (by rw [←eq];omega)
  refine List.mem_flatMap.mpr ⟨prod,first,List.mem_flatMap.mpr ⟨cost q,List.mem_range.mpr (by omega),?_⟩⟩
  exact List.mem_map.mpr ⟨q+1,win,by simp⟩

private def listBest (xs : List ℕ) (initial : ℕ):=xs.foldl max initial

private theorem listBest_ge_start (xs : List ℕ) (n : ℕ) : n ≤ listBest xs n:=by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left n x).trans (ih (max n x))

private theorem listBest_ge_mem {x : ℕ} (xs : List ℕ) (n : ℕ) (h : x∈xs) : x ≤ listBest xs n:=by
  induction xs generalizing n with
  | nil => contradiction
  | cons r xs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact (le_max_right n x).trans (listBest_ge_start xs (max n x))
    · exact ih (max n r) tail

def chooseParentList (Q mult : ℕ) (ok : ℕ→Bool) : ℕ→List ℕ→ℕ→ℕ→ℕ→ℕ
  | 0,_,c,lo,_=>betaI Q (max lo (2*c-1))
  | d+1,other,c,lo,k=>
    let stop:=stopAt mult c lo
    let labels:=(nearbyList other c lo k stop).filter (fun x=>ok x.1)
    listBest (labels.map (fun x=>roundMul Q (alphaI Q x.1) (chooseParent Q mult ok d ∅ x.1 (x.1+1) (k-x.2))))
      (betaI Q stop)

private theorem grid_mono (Q : ℕ) {x y : ℕ} (le : x ≤ y) : val Q x ≤ val Q y:=
  div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

theorem chooseParentList_sound {a z b Q : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (hQ : 0<Q) (mult : ℕ) (ok : ℕ→Bool) (actual : ∀q∈S,ok q=true)
    {d c lo k : ℕ} {other : List ℕ} {xs : List ℕ} (nd : other.Nodup)
    (hc : 2≤c) (hl : 2≤lo) (slots : SlotsAt S other.toFinset lo c) (chain : Routed S lo c xs)
    (fits : pathCost xs≤k) : pathMass xs≤val Q (chooseParentList Q mult ok d other c lo k):=by
  cases d with
  | zero => exact chooseParent_sound (d:=0) st hQ mult ok actual hc hl slots chain fits
  | succ d =>
    let stop:=stopAt mult c lo
    let labels:=(nearbyList other c lo k stop).filter (fun x=>ok x.1)
    let f:=fun (x:ℕ×ℕ)=>roundMul Q (alphaI Q x.1) (chooseParent Q mult ok d ∅ x.1 (x.1+1) (k-x.2))
    have stopLo:=stop_below mult hc hl
    have base:= (beta_sound hQ (hl.trans stopLo.1)).trans (grid_mono Q (listBest_ge_start (labels.map f) (betaI Q stop)))
    cases xs with
    | nil =>
      have one : 1 ≤ BW stop:=by
        have a : (1:ℚ) ≤ AW stop:=by unfold AW;exact le_add_of_nonneg_right (by positivity)
        exact a.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (hl.trans stopLo.1))
      exact one.trans base
    | cons q qs =>
      obtain ⟨hq,loq,hit,tail⟩:=chain
      have qsPos:=(st.future q hq).2
      by_cases small:q<stop
      · change cost q+pathCost qs≤k at fits
        have elt:=nearbyList_complete nd hc loq small (show cost q≤k by omega)
          (shape_below st slots hq hit (small.trans_le stopLo.2))
        have target : (q,cost q)∈labels:=List.mem_filter.mpr ⟨elt,actual q hq⟩
        have pick:=listBest_ge_mem (labels.map f) (betaI Q stop) (List.mem_map.mpr ⟨(q,cost q),target,rfl⟩)
        have lower:=chooseParent_sound (d:=d) (k:=k-cost q) st hQ mult ok actual (by omega)
          (by omega) (recursive_slots S q) tail (by omega)
        have aw:=alpha_sound hQ (p:=q) (by omega)
        have pos : 0 ≤ pathMass qs:=List.prod_nonneg (by
          intro val mem
          obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
          unfold AW
          positivity)
        have zeroaw : 0 ≤ AW q:=by unfold AW;positivity
        exact (mul_le_mul aw lower pos (zeroaw.trans aw)).trans ((roundMul_sound hQ).trans (grid_mono Q pick))
      · have sub:=tail_beta st.future (by omega : 2≤q) tail
        exact sub.trans ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (hl.trans stopLo.1) (le_of_not_gt small)).trans base)

end OMA.FortySevenRouted
end


section

namespace OMA.Eleven47.ResidualWindows
open FortySevenRouted

def cap (Q mult depth : ℕ) (O : List ℕ) (lo b : ℕ) (catalog : List ℕ) : ℕ :=
  let ok:=allowed catalog
  globalCap Q O lo b ok
    (fun c k => chooseParentList Q mult ok depth O c lo k)
    (fun q k => chooseParentList Q mult ok depth [] q (q+1) k)

theorem slot_mem {O : List ℕ} {c lo b : ℕ} {ok : ℕ→Bool} (cm : c∈O) :
    WindowLine.slot c∈lines O lo b ok := by
  simp [lines,cm]

theorem mers_mem {O : List ℕ} {q lo b : ℕ} {ok : ℕ→Bool}
    (qm : q∈OMA.ElevenCensusReplay.mersennes) (ql : lo ≤ q) :
    WindowLine.mers q∈lines O lo b ok := by
  simp [lines,qm,ql]

theorem mersTail_mem (O : List ℕ) (lo b : ℕ) (ok : ℕ→Bool) :
    WindowLine.mersTail∈lines O lo b ok := by simp [lines]

private theorem append_mem {O : List ℕ} {lo b : ℕ} {ok : ℕ→Bool} {L : WindowLine}
    (m : L ∈ (List.range b).flatMap fun h =>
      let j:=h+1
      (((List.range 16).filter fun i => ok (smoothAt lo j i)).map (WindowLine.smooth j)) ++
      ((List.range (b/j)).map (WindowLine.smoothTail j))) : L∈lines O lo b ok := by
  simp only [lines,List.mem_append]
  aesop

theorem small_mem {O : List ℕ} {lo b j i : ℕ} {ok : ℕ→Bool}
    (jp : 0 < j) (jb : j ≤ b) (ib : i < 16) (h : ok (smoothAt lo j i)=true) :
    WindowLine.smooth j i∈lines O lo b ok := by
  cases j with
  | zero => omega
  | succ j =>
    apply append_mem
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),List.mem_append_left _ ?_⟩
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr ib,h⟩,rfl⟩

theorem big_mem {O : List ℕ} {lo b j i : ℕ} {ok : ℕ→Bool}
    (jp : 0 < j) (jb : j ≤ b) (ib : i < b/j) :
    WindowLine.smoothTail j i∈lines O lo b ok := by
  cases j with
  | zero => omega
  | succ j =>
    apply append_mem
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),List.mem_append_right _ ?_⟩
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr ib,rfl⟩

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.FortySevenPathFibers
open Finset

def headOf (S : Finset ℕ) (d : ℕ→ℕ) (q : ℕ) : ℕ :=
  if _h : d q ∈ S ∧ d q<q then headOf S d (d q) else q
termination_by q
decreasing_by exact _h.2

def roots (S : Finset ℕ) (d : ℕ→ℕ) : Finset ℕ := S.filter (fun q => d q∉S)

def fiber (S : Finset ℕ) (d : ℕ→ℕ) (b : ℕ) : Finset ℕ :=
  S.filter (fun q => headOf S d q=b)

def chain (S : Finset ℕ) (d : ℕ→ℕ) (b : ℕ) : List ℕ := (fiber S d b).sort

def Steps (S : Finset ℕ) (d : ℕ→ℕ) : ℕ→List ℕ→Prop
  | _,[] => True
  | c,q::qs => q∈S ∧ c<q ∧ d q=c ∧ Steps S d q qs

theorem at_root {S : Finset ℕ} {d : ℕ→ℕ} {q : ℕ} (h : d q∉S) : headOf S d q=q := by
  rw [headOf]
  simp [h]

theorem head_spec {S : Finset ℕ} {d : ℕ→ℕ}
    (dec : ∀q∈S,d q∈S → d q<q) (q : ℕ) (qm : q∈S) :
    headOf S d q∈roots S d ∧ headOf S d q≤q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases p : d q∈S
    · have lt := dec q qm p
      rw [headOf,dif_pos ⟨p,lt⟩]
      have prev := ih (d q) lt p
      exact ⟨prev.1,prev.2.trans lt.le⟩
    · rw [at_root p]
      exact ⟨Finset.mem_filter.mpr ⟨qm,p⟩,le_rfl⟩

private theorem list_steps {S : Finset ℕ} {d : ℕ→ℕ}
    (unique : ∀c∈S,∀u∈S,∀v∈S,d u=c → d v=c → u=v)
    (qs : List ℕ) (b : ℕ) (sorted : (b::qs).Pairwise (·<·))
    (members : ∀x∈b::qs,x∈S)
    (prev : ∀q∈qs,d q∈b::qs ∧ d q<q) : Steps S d b qs := by
  induction qs generalizing b with
  | nil => trivial
  | cons a rest ih =>
    obtain ⟨front,sortedTail⟩ := List.pairwise_cons.mp sorted
    have am : a∈S := members a (by simp)
    have bm : b∈S := members b (by simp)
    have first := prev a (by simp)
    have eq : d a=b := by
      rcases List.mem_cons.mp first.1 with h|h
      · exact h
      · rcases List.mem_cons.mp h with h|h
        · omega
        · have bigger := (List.pairwise_cons.mp sortedTail).1 (d a) h
          omega
    refine ⟨am,front a (by simp),eq,ih a sortedTail (fun x hx => members x (List.mem_cons_of_mem _ hx)) ?_⟩
    intro q qr
    have qs' : q∈a::rest := List.mem_cons_of_mem _ qr
    obtain ⟨child,lt⟩ := prev q qs'
    refine ⟨?_,lt⟩
    rcases List.mem_cons.mp child with h|h
    · have same := unique b bm q (members q (List.mem_cons_of_mem _ qs')) a am h eq
      have bigger := (List.pairwise_cons.mp sortedTail).1 q qr
      omega
    · exact h

theorem chain_spec {S : Finset ℕ} {d : ℕ→ℕ}
    (dec : ∀q∈S,d q∈S → d q<q)
    (unique : ∀c∈S,∀u∈S,∀v∈S,d u=c → d v=c → u=v)
    {b : ℕ} (br : b∈roots S d) :
    ∃qs,chain S d b=b::qs ∧ Steps S d b qs := by
  obtain ⟨bm,bd⟩ := Finset.mem_filter.mp br
  have memFiber : ∀x : ℕ,x∈chain S d b ↔ x∈S ∧ headOf S d x=b := by
    intro x
    simp [chain,fiber]
  have rootMem := (memFiber b).mpr ⟨bm,at_root bd⟩
  have sorted : (chain S d b).Pairwise (·<·) := (fiber S d b).sortedLT_sort.pairwise
  cases eq : chain S d b with
  | nil => simp [eq] at rootMem
  | cons a qs =>
    rw [eq] at rootMem sorted
    have am := (memFiber a).mp (by rw [eq]; simp)
    have le := (head_spec dec a am.1).2
    rw [am.2] at le
    have ab : a=b := by
      rcases List.mem_cons.mp rootMem with h|h
      · exact h.symm
      · have smaller := (List.pairwise_cons.mp sorted).1 b h
        omega
    subst a
    refine ⟨qs,rfl,list_steps unique qs b sorted (fun x hx => ((memFiber x).mp (eq ▸ hx)).1) ?_⟩
    intro q qm
    have qf := (memFiber q).mp (eq ▸ List.mem_cons_of_mem b qm)
    have bq := (List.pairwise_cons.mp sorted).1 q qm
    have dm : d q∈S := by
      by_contra n
      have := at_root (S:=S) n
      omega
    have lt := dec q qf.1 dm
    have he : headOf S d (d q)=b := by
      have cur := qf.2
      rw [headOf,dif_pos ⟨dm,lt⟩] at cur
      exact cur
    exact ⟨eq ▸ (memFiber (d q)).mpr ⟨dm,he⟩,lt⟩

theorem mass_partition {S : Finset ℕ} {d : ℕ→ℕ}
    (dec : ∀q∈S,d q∈S → d q<q) (w : ℕ→ℚ) :
    (∏q∈S,w q)=((roots S d).sort.map (fun b => ((chain S d b).map w).prod)).prod := by
  have fold (b : ℕ) : ((chain S d b).map w).prod=∏q∈fiber S d b,w q := by
    unfold chain
    rw [←List.prod_toFinset w ((fiber S d b).sort_nodup (·≤·)),Finset.sort_toFinset]
  simp_rw [fold]
  rw [←List.prod_toFinset _ ((roots S d).sort_nodup (·≤·)),Finset.sort_toFinset]
  exact (Finset.prod_fiberwise_of_maps_to (fun q qm => (head_spec dec q qm).1) w).symm

theorem cost_partition {S : Finset ℕ} {d : ℕ→ℕ}
    (dec : ∀q∈S,d q∈S → d q<q) (j : ℕ→ℕ) :
    (∑q∈S,j q)=((roots S d).sort.map (fun b => ((chain S d b).map j).sum)).sum := by
  have fold (b : ℕ) : ((chain S d b).map j).sum=∑q∈fiber S d b,j q := by
    unfold chain
    rw [←List.sum_toFinset j ((fiber S d b).sort_nodup (·≤·)),Finset.sort_toFinset]
  simp_rw [fold]
  rw [←List.sum_toFinset _ ((roots S d).sort_nodup (·≤·)),Finset.sort_toFinset]
  exact (Finset.sum_fiberwise_of_maps_to (fun q qm => (head_spec dec q qm).1) j).symm

end OMA.FortySevenPathFibers
end


section

namespace OMA.FortySevenPathFibers
open Finset ElevenPartitionBridge FortySevenRouted

abbrev startList (S : Finset ℕ) : List ℕ := (roots S owner).sort
abbrev actualPath (S : Finset ℕ) (r : ℕ) : List ℕ := chain S owner r

private theorem pointed {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {q : ℕ} (inside : owner q∈S) : (used q).Nonempty := by
  by_contra! e
  have one := owner_eq_one.mpr e
  have lo := (st.future _ inside).2
  omega

theorem owner_lower {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (q : ℕ) (qm : q∈S) (on : owner q∈S) : owner q<q := by
  obtain ⟨qp,q5⟩ := st.future q qm
  have le := routed_step qp (by omega) (owner_routes (pointed st on))
  have lo := (st.future _ on).2
  omega

theorem owner_injective_over {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (c : ℕ) (cm : c∈S) (u : ℕ) (um : u∈S) (v : ℕ) (vm : v∈S)
    (du : owner u=c) (dv : owner v=c) : u=v := by
  have a := owner_routes (pointed st (show owner u∈S by rw [du]; exact cm))
  have b' := owner_routes (pointed st (show owner v∈S by rw [dv]; exact cm))
  rw [du] at a
  rw [dv] at b'
  exact routed_successor_unique st um vm a b'

private theorem routed_steps {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {c : ℕ} {qs : List ℕ} (cm : c∈S) (walk : Steps S owner c qs) : Routed S (c+1) c qs := by
  induction qs generalizing c with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨qm,lt,eq,rest⟩ := walk
    have r := owner_routes (pointed st (show owner q∈S by rw [eq]; exact cm))
    rw [eq] at r
    exact ⟨qm,by omega,r,ih qm rest⟩

theorem actual_start {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {r : ℕ} (rr : r∈startList S) :
    ∃qs,actualPath S r=r::qs ∧ r∈S ∧ Routed S (r+1) r qs ∧
      (((used r).Nonempty ∧ owner r∈O ∧ Routes (owner r) r ∧
        ∀lo : ℕ,lo≤r → Routed S lo (owner r) (r::qs)) ∨
       (used r=∅ ∧ r+1=2^(r+1).factorization 2*3^(cost r))) := by
  have root : r∈roots S owner := by simpa [startList] using rr
  obtain ⟨rm,out⟩ := Finset.mem_filter.mp root
  obtain ⟨qs,eq,steps⟩ := chain_spec (owner_lower st) (owner_injective_over st) root
  have routed := routed_steps st rm steps
  refine ⟨qs,eq,rm,routed,?_⟩
  by_cases nonempty : (used r).Nonempty
  · have h := owner_routes nonempty
    obtain ⟨cp,c2,c3,cd⟩ := routes_divisor h
    have old := Finset.mem_union.mp ((graph st).1 r rm _ cp c2 c3 cd)
    exact Or.inl ⟨nonempty,old.resolve_right out,h,fun lo le => ⟨rm,le,h,routed⟩⟩
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    have shape := candidate_shape ((graph st).2.2 r rm)
    exact Or.inr ⟨empty,by simpa only [empty,Finset.prod_empty,mul_one] using shape⟩

theorem old_roots_injective {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {x y : ℕ} (rx : x∈startList S) (ry : y∈startList S)
    (nx : (used x).Nonempty) (ny : (used y).Nonempty) (eq : owner x=owner y) : x=y := by
  have xm : x∈roots S owner := by simpa [startList] using rx
  have ym : y∈roots S owner := by simpa [startList] using ry
  have xs := (Finset.mem_filter.mp xm).1
  have ys := (Finset.mem_filter.mp ym).1
  have a := owner_routes nx
  rw [eq] at a
  exact routed_successor_unique st xs ys a (owner_routes ny)

theorem forest_partition {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S) :
    (∏q∈S, ElevenForest.AW q) = ((startList S).map (fun r=>pathMass (actualPath S r))).prod ∧
    ((startList S).map (fun r=>pathCost (actualPath S r))).sum=b := by
  refine ⟨mass_partition (owner_lower st) ElevenForest.AW,?_⟩
  exact (cost_partition (owner_lower st) cost).symm.trans st.total

end OMA.FortySevenPathFibers
end


section

namespace OMA.FortySevenRouted
open Finset ElevenForest
open OMA.ElevenCensusReplay (mersennes)
open OMA.Eleven47.ResidualWindows (scale scale_sound val)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def mersennePower (lo : ℕ):=2^(max 62 (lo.log2+1))
def mersenneTailI (Q lo : ℕ):=scale Q (mersennePower lo) (mersennePower lo-4)

theorem unlisted_exponent {q k : ℕ} (qp : q.Prime) (eq : q+1=2^k) (no : q∉mersennes) : 62 ≤ k:=by
  by_contra! small
  have table : (List.range 62).all Core243Large.mCheck=true:=by decide +kernel
  have test:=List.all_eq_true.mp table k (List.mem_range.mpr small)
  have defq : 2^k-1=q:=by omega
  simp only [Core243Large.mCheck,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at test
  rcases test with first|allowed|bad
  · have two:=qp.two_le
    interval_cases k <;> norm_num at eq <;> omega
  · have listed : Core243Large.mExponents.map (fun i=>2^i-1)=mersennes:=by decide +kernel
    apply no
    rw [←listed]
    exact List.mem_map.mpr ⟨k,by simpa using allowed,defq⟩
  · rw [defq] at bad
    exact Core243Event.divisorReject_sound bad qp

theorem unlisted_mersenne_tail {Q lo : ℕ} (hQ : 0< Q) (pos : 0< lo) (R : Finset ℕ)
    (prime : ∀p∈R,p.Prime) (root : ∀p∈R,∃k:ℕ,p+1=2^k)
    (floor : ∀p∈R,lo ≤ p) (absent : ∀p∈R,p∉mersennes) :
    (∏p∈R,BW p) ≤ val Q (mersenneTailI Q lo):=by
  let P:=mersennePower lo
  have large : 8 ≤ P:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3 ≤ max 62 (lo.log2+1) by omega)
  have start (p : ℕ) (hp : p∈R) : P-1 ≤ p:=by
    obtain ⟨k,eq⟩:=root p hp
    have bottom:=unlisted_exponent (prime p hp) eq (absent p hp)
    have lt : lo< 2^k:=by have ge:=floor p hp;omega
    have dyn:=(Nat.log2_lt pos.ne').mpr lt
    have pp : P ≤ 2^k:=Nat.pow_le_pow_right (by decide) (max_le bottom (by omega))
    omega
  have gaps (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p< q) : 2*p+1 ≤ q:=by
    obtain ⟨k,ks⟩:=root p hp
    obtain ⟨t,ts⟩:=root q hq
    have diff : k< t:=by
      by_contra! bad
      have pw:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad
      omega
    have pw : 2^(k+1) ≤ 2^t:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have tail:=tail_bound R.card R (P-1) rfl (by omega) start gaps
  change (∏p∈R,BW p) ≤ ((↑(P-1):ℚ)+1)/((↑(P-1):ℚ)-3) at tail
  rw [Nat.cast_sub (by omega : 1 ≤ P),Nat.cast_one] at tail
  have upper:=scale_sound (n:=P) hQ (by omega : 0< P-4)
  rw [Nat.cast_sub (by omega : 4 ≤ P),Nat.cast_ofNat] at upper
  calc _ ≤ (P:ℚ)/(P-4):=by convert tail using 1; ring
       _ ≤ _:=upper

end OMA.FortySevenRouted
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge FortySevenRouted FortySevenPathFibers
open OMA.ElevenCensusReplay (mersennes)

def bigSet (S : Finset ℕ) (lo j : ℕ) : Finset ℕ :=
  (roots S owner).filter fun r => used r=∅ ∧ cost r=j ∧ r∉smoothSmall lo j

def rank (P : Finset ℕ) (r : ℕ) : ℕ := (P.filter (·<r)).card

theorem rank_lt {P : Finset ℕ} {r : ℕ} (mem : r∈P) : rank P r < P.card := by
  have sub : P.filter (·<r) ⊆ P.erase r := by
    intro q h
    obtain ⟨qm,ql⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨ql.ne,qm⟩
  have le := card_le_card sub
  rw [card_erase_of_mem mem] at le
  have pos := card_pos.mpr ⟨r,mem⟩
  unfold rank
  omega

private theorem rank_strict {P : Finset ℕ} {x y : ℕ} (xm : x∈P) (less : x < y) :
    rank P x < rank P y := by
  have sub : insert x (P.filter (·<x)) ⊆ P.filter (·<y) := by
    intro q h
    rcases mem_insert.mp h with rfl|inside
    · exact mem_filter.mpr ⟨xm,less⟩
    · obtain ⟨qm,ql⟩ := mem_filter.mp inside
      exact mem_filter.mpr ⟨qm,ql.trans less⟩
  have le := card_le_card sub
  have miss : x∉P.filter (·<x) := by simp
  simpa [rank,card_insert_of_notMem miss] using le

theorem rank_injective {P : Finset ℕ} {x y : ℕ} (xm : x∈P) (ym : y∈P) (e : rank P x=rank P y) :
    x=y := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact (rank_strict xm h).ne e
  · exact (rank_strict ym h).ne e.symm

noncomputable def nearIndex (lo j r : ℕ) : ℕ :=
  if h : r∈smoothSmall lo j then (smoothAt_mem h).choose else 0

private theorem nearIndex_spec {lo j r : ℕ} (h : r∈smoothSmall lo j) :
    nearIndex lo j r < 16 ∧ smoothAt lo j (nearIndex lo j r)=r := by
  simpa only [nearIndex,dif_pos h] using (smoothAt_mem h).choose_spec

noncomputable def tag (S : Finset ℕ) (lo r : ℕ) : WindowLine :=
  if (used r).Nonempty then .slot (owner r) else
  if cost r=0 then (if r∈mersennes then .mers r else .mersTail) else
  if r∈smoothSmall lo (cost r) then .smooth (cost r) (nearIndex lo (cost r) r)
    else .smoothTail (cost r) (rank (bigSet S lo (cost r)) r)

def TagSpec (S : Finset ℕ) (lo r : ℕ) : WindowLine → Prop
  | .slot c => (used r).Nonempty ∧ owner r=c
  | .mers p => used r=∅ ∧ cost r=0 ∧ r=p ∧ r∈mersennes
  | .mersTail => used r=∅ ∧ cost r=0 ∧ r∉mersennes
  | .smooth j i => used r=∅ ∧ cost r=j ∧ 0 < j ∧ i < 16 ∧ smoothAt lo j i=r
  | .smoothTail j i =>
    used r=∅ ∧ cost r=j ∧ 0 < j ∧ r∉smoothSmall lo j ∧ rank (bigSet S lo j) r=i

theorem tag_spec (S : Finset ℕ) (lo r : ℕ) : TagSpec S lo r (tag S lo r) := by
  by_cases n : (used r).Nonempty
  · simp [tag,n,TagSpec]
  have em := Finset.not_nonempty_iff_eq_empty.mp n
  by_cases zero : cost r=0
  · by_cases listed : r∈mersennes <;> simp [tag,zero,listed,TagSpec,em]
  by_cases hit : r∈smoothSmall lo (cost r)
  · have ⟨bound,back⟩ := nearIndex_spec hit
    simp [tag,zero,hit,TagSpec,em,bound,back,Nat.pos_of_ne_zero zero]
  · simp [tag,zero,hit,TagSpec,em,Nat.pos_of_ne_zero zero]

theorem bigSet_mem {S : Finset ℕ} {lo j r : ℕ} (rr : r∈startList S)
    (empty : used r=∅) (costEq : cost r=j) (miss : r∉smoothSmall lo j) :
    r∈bigSet S lo j := by
  exact mem_filter.mpr ⟨by simpa [startList] using rr,empty,costEq,miss⟩

theorem bigSet_card {S O : Finset ℕ} {a z b j lo : ℕ}
    (st : State a z b O S) (jp : 0 < j) : (bigSet S lo j).card ≤ b/j := by
  apply smooth_card st _ jp
  · intro r h
    exact (mem_filter.mp h).2.2.1
  · intro r h
    exact (mem_filter.mp (mem_filter.mp h).1).1

theorem tag_mem {a z b lo : ℕ} {S : Finset ℕ} {O : List ℕ} (st : State a z b O.toFinset S)
    (floor : ∀r∈S,lo ≤ r) {ok : ℕ→Bool} (accept : ∀r∈S,ok r=true)
    {r : ℕ} (rr : r∈startList S) : tag S lo r∈lines O lo b ok := by
  obtain ⟨qs,_,rm,_,or⟩ := actual_start st rr
  have lim : cost r ≤ b := (single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) rm).trans st.total.le
  have h := tag_spec S lo r
  cases eq : tag S lo r with
  | slot c =>
    rw [eq] at h
    rcases or with hi|hi
    · exact slot_mem (List.mem_toFinset.mp (h.2 ▸ hi.2.1))
    · exact False.elim (h.1.ne_empty hi.1)
  | mers q =>
    rw [eq] at h
    exact mers_mem (h.2.2.1 ▸ h.2.2.2) (h.2.2.1 ▸ floor r rm)
  | mersTail => exact mersTail_mem _ _ _ _
  | smooth j i =>
    rw [eq] at h
    exact small_mem h.2.2.1 (h.2.1 ▸ lim) h.2.2.2.1 (h.2.2.2.2.symm ▸ accept r rm)
  | smoothTail j i =>
    rw [eq] at h
    obtain ⟨empty,cj,jp,miss,ri⟩ := h
    have mem := bigSet_mem rr empty cj miss
    exact big_mem jp (cj ▸ lim) (ri ▸ (rank_lt mem).trans_le (bigSet_card st jp))

theorem ordinary_tag_injective {a z b lo : ℕ} {S O : Finset ℕ} (st : State a z b O S)
    {x y : ℕ} (rx : x∈startList S) (ry : y∈startList S)
    (e : tag S lo x=tag S lo y) (ordinary : tag S lo x≠.mersTail) : x=y := by
  have hx:=tag_spec S lo x
  have hy:=tag_spec S lo y
  rw [←e] at hy
  cases line : tag S lo x with
  | slot c =>
    rw [line] at hx hy
    exact old_roots_injective st rx ry hx.1 hy.1 (hx.2.trans hy.2.symm)
  | mers q =>
    rw [line] at hx hy
    exact hx.2.2.1.trans hy.2.2.1.symm
  | mersTail => exact False.elim (ordinary line)
  | smooth j i =>
    rw [line] at hx hy
    exact hx.2.2.2.2.symm.trans hy.2.2.2.2
  | smoothTail j i =>
    rw [line] at hx hy
    obtain ⟨xe,xc,_,xm,xr⟩ := hx
    obtain ⟨ye,yc,_,ym,yr⟩ := hy
    exact rank_injective (bigSet_mem rx xe xc xm) (bigSet_mem ry ye yc ym) (xr.trans yr.symm)

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.FortySevenPathFibers
open Finset ElevenPartitionBridge FortySevenRouted

variable {L : Type*} [DecidableEq L]

def groupSet (S : Finset ℕ) (tag : ℕ→L) (l : L) : Finset ℕ :=
  (roots S owner).filter (fun r => tag r=l)

def groupMass (S : Finset ℕ) (tag : ℕ→L) (l : L) : ℚ :=
  ∏r∈groupSet S tag l,pathMass (actualPath S r)

def groupCost (S : Finset ℕ) (tag : ℕ→L) (pay : ℕ→ℕ) (l : L) : ℕ :=
  ∑r∈groupSet S tag l,pay r

theorem group_nonneg (S : Finset ℕ) (tag : ℕ→L) (l : L) : 0≤groupMass S tag l := by
  apply Finset.prod_nonneg
  intro r _
  apply List.prod_nonneg
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  unfold ElevenForest.AW
  positivity

theorem empty_group {S : Finset ℕ} {tag : ℕ→L} {l : L}
    (empty : ∀r∈roots S owner,tag r≠l) (pay : ℕ→ℕ) :
    groupMass S tag l=1 ∧ groupCost S tag pay l=0 := by
  have es : groupSet S tag l=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r rm
    obtain ⟨rs,rt⟩ := Finset.mem_filter.mp rm
    exact empty r rs rt
  simp [groupMass,groupCost,es]

theorem single_group {S : Finset ℕ} {tag : ℕ→L} {l : L} {r : ℕ}
    (rm : r∈roots S owner) (hit : tag r=l) (only : ∀q∈roots S owner,tag q=l → q=r)
    (pay : ℕ→ℕ) : groupMass S tag l=pathMass (actualPath S r) ∧ groupCost S tag pay l=pay r := by
  have es : groupSet S tag l={r} := by
    ext q
    rw [groupSet,mem_filter,mem_singleton]
    exact ⟨fun ⟨qm,h⟩ => only q qm h,fun e => e ▸ ⟨rm,hit⟩⟩
  simp [groupMass,groupCost,es]

theorem grouped_partition {a z b : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (ls : List L) (unique : ls.Nodup) (tag : ℕ→L) (pay : ℕ→ℕ)
    (cover : ∀r∈startList S,tag r∈ls)
    (charge : ∀r∈startList S,pay r≤pathCost (actualPath S r)) :
    (∏r∈S,ElevenForest.AW r)=(ls.map (groupMass S tag)).prod ∧
    (ls.map (groupCost S tag pay)).sum≤b := by
  have image : ∀r∈roots S owner,tag r∈ls.toFinset := by
    intro r rm
    exact List.mem_toFinset.mpr (cover _ (by simpa [startList] using rm))
  obtain ⟨mass,budget⟩ := forest_partition st
  have costRoots : ∑r∈roots S owner,pathCost (actualPath S r)=b := by
    rw [← List.sum_toFinset _ ((roots S owner).sort_nodup (·≤·)),Finset.sort_toFinset] at budget
    exact budget
  constructor
  · calc
      (∏r∈S,ElevenForest.AW r) = ∏r∈roots S owner,pathMass (actualPath S r) := by
        rw [mass,←List.prod_toFinset _ ((roots S owner).sort_nodup (·≤·)),Finset.sort_toFinset]
      _ = ∏l∈ls.toFinset,groupMass S tag l := (Finset.prod_fiberwise_of_maps_to image _).symm
      _ = (ls.map (groupMass S tag)).prod := List.prod_toFinset _ unique
  · calc
      (ls.map (groupCost S tag pay)).sum = ∑l∈ls.toFinset,groupCost S tag pay l :=
        (List.sum_toFinset _ unique).symm
      _ = ∑r∈roots S owner,pay r := Finset.sum_fiberwise_of_maps_to image _
      _ ≤ ∑r∈roots S owner,pathCost (actualPath S r) :=
        Finset.sum_le_sum (fun r rm => charge r (by simpa [startList] using rm))
      _ = b := costRoots

end OMA.FortySevenPathFibers
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge FortySevenRouted FortySevenPathFibers
open ElevenForest

abbrev oldCap (Q mult depth : ℕ) (ok : ℕ→Bool) (O : List ℕ) (lo c k : ℕ) :=
  chooseParentList Q mult ok depth O c lo k

abbrev childCap (Q mult depth : ℕ) (ok : ℕ→Bool) (q k : ℕ) :=
  chooseParentList Q mult ok depth [] q (q+1) k

noncomputable def pay (S : Finset ℕ) (lo r : ℕ) : ℕ :=
  match tag S lo r with
  | .mersTail => 0
  | .smoothTail j _ => j
  | _ => pathCost (actualPath S r)

theorem pay_le {a z b lo : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    {r : ℕ} (rr : r∈startList S) : pay S lo r ≤ pathCost (actualPath S r) := by
  obtain ⟨qs,back,_,_,_⟩ := actual_start st rr
  have h := tag_spec S lo r
  unfold pay
  cases e : tag S lo r <;> try exact le_rfl
  · exact Nat.zero_le _
  · rw [e] at h
    rename_i j i
    rw [back]
    change j ≤ cost r+pathCost qs
    rw [h.2.1]
    omega

theorem path_nonneg (xs : List ℕ) : 0 ≤ pathMass xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons r xs ih =>
    exact mul_nonneg (show 0 ≤ AW r by unfold AW;positivity) ih

private theorem beta_le {p q : ℕ} (p2 : 2 ≤ p) (pq : p ≤ q) : BW q ≤ BW p := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast p2
  have le : (p:ℚ) ≤ q := by exact_mod_cast pq
  unfold BW
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [le]

theorem head_bound {a z b Q : ℕ} {S O : Finset ℕ} (st : State a z b O S)
    (hQ : 0 < Q) (mult dep : ℕ) {ok : ℕ→Bool} (accept : ∀q∈S,ok q=true)
    {r : ℕ} {qs : List ℕ} (rp : 2 ≤ r) (chain : Routed S (r+1) r qs) :
    AW r*pathMass qs ≤ val Q (roundMul Q (alphaI Q r) (childCap Q mult dep ok r (pathCost qs))) := by
  have b := chooseParentList_sound st hQ mult ok accept (other:=[]) (d:=dep) (by simp)
    rp (by omega) (recursive_slots S r) chain le_rfl
  have h := alpha_sound hQ (show 0 < r by omega)
  exact (mul_le_mul h b (path_nonneg _) (by unfold val;positivity)).trans (roundMul_sound hQ)

theorem assigned_bound {a z b Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (hQ : 0 < Q) (mult dep : ℕ) {ok : ℕ→Bool}
    (accept : ∀q∈S,ok q=true) (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup)
    {r : ℕ} (rr : r∈startList S) (notTail : tag S lo r≠.mersTail) :
    pathMass (actualPath S r) ≤ val Q (lineCap Q lo (oldCap Q mult dep ok O lo)
      (childCap Q mult dep ok) (tag S lo r) (pay S lo r)) := by
  obtain ⟨qs,back,rm,chain,split⟩ := actual_start st rr
  have r5 := (st.future r rm).2
  have h := tag_spec S lo r
  have cmass : pathMass (actualPath S r)=AW r*pathMass qs := by rw [back];rfl
  have ccost : pathCost (actualPath S r)=cost r+pathCost qs := by rw [back];rfl
  have start := head_bound st hQ mult dep accept (by omega) chain
  unfold pay
  cases e : tag S lo r with
  | slot c =>
    rw [e] at h
    rcases split with slot|drop
    · have c2 := (st.old _ slot.2.1).2
      have result := chooseParentList_sound st hQ mult ok accept (d:=dep) nd
        (by omega : 2 ≤ owner r) lo2 (actual_slots st floor) (slot.2.2.2 lo (floor r rm)) le_rfl
      simpa only [←back,h.2,lineCap,oldCap] using result
    · exact False.elim (h.1.ne_empty drop.1)
  | mers p =>
    rw [e] at h
    rw [cmass,ccost,h.2.1,Nat.zero_add]
    simpa only [←h.2.2.1,lineCap] using start
  | mersTail => exact False.elim (notTail e)
  | smooth j i =>
    rw [e] at h
    obtain ⟨_,cj,_,_,ri⟩ := h
    rw [cmass,ccost,cj]
    simpa only [lineCap,show ¬ j+pathCost qs < j by omega,if_false,
      Nat.add_sub_cancel_left,ri] using start
  | smoothTail j i =>
    rw [e] at h
    obtain ⟨em,cj,jp,miss,_⟩ := h
    obtain ⟨kp,shape⟩ := empty_used_shape st rm em
    rw [cj] at shape
    have far := (smooth_split (floor r rm) kp shape).resolve_left miss
    have positive : 0 < smoothStart lo j := by unfold smoothStart;positivity
    have t2 : 2 ≤ smoothTail lo j := by unfold smoothTail;norm_num;omega
    have μ := (tail_beta st.future (by omega : 2 ≤ r) chain).trans (beta_le t2 far)
    simpa only [cmass,lineCap,lt_self_iff_false,if_false] using μ.trans (beta_sound hQ t2)

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge FortySevenRouted FortySevenPathFibers
open ElevenForest

private theorem ordinary_slot_mem {O : List ℕ} {lo b c : ℕ} {ok : ℕ→Bool}
    (h : WindowLine.slot c∈lines O lo b ok) : c∈O := by
  simpa [lines,List.mem_flatMap,List.mem_map] using h

private theorem ordinary_mers_floor {O : List ℕ} {lo b r : ℕ} {ok : ℕ→Bool}
    (h : WindowLine.mers r∈lines O lo b ok) : lo ≤ r := by
  have m : r∈OMA.ElevenCensusReplay.mersennes ∧ lo ≤ r := by
    simpa [lines,List.mem_flatMap,List.mem_map] using h
  exact m.2

private theorem no_zero_smooth (O : List ℕ) (lo b i : ℕ) (ok : ℕ→Bool) :
    WindowLine.smooth 0 i∉lines O lo b ok ∧ WindowLine.smoothTail 0 i∉lines O lo b ok := by
  simp [lines,List.mem_flatMap,List.mem_map]

private theorem unit_eq {Q : ℕ} (hQ : 0 < Q) : val Q Q=1 := by
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ))

private theorem empty_bound {a z b Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (hQ : 0 < Q) (mult dep : ℕ) {ok : ℕ→Bool}
    (accept : ∀q∈S,ok q=true) (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup)
    {L : WindowLine} (mem : L∈lines O lo b ok) (ord : L≠.mersTail) :
    1 ≤ val Q (lineCap Q lo (oldCap Q mult dep ok O lo) (childCap Q mult dep ok) L 0) := by
  cases L with
  | slot c =>
    have cp := (st.old c (List.mem_toFinset.mpr (ordinary_slot_mem mem))).2
    exact chooseParentList_sound st hQ mult ok accept (other:=O) (d:=dep) (xs:=[]) nd
      (by omega) lo2 (actual_slots st floor) (by trivial) (by decide)
  | mers q =>
    have ql := ordinary_mers_floor mem
    have bs := head_bound st hQ mult dep accept (r:=q) (qs:=[]) (by omega) (by trivial)
    have one : (1:ℚ) ≤ AW q := by unfold AW;exact le_add_of_nonneg_right (by positivity)
    change 1 ≤ val Q (roundMul Q (alphaI Q q) (childCap Q mult dep ok q 0))
    exact one.trans (by simpa only [pathMass,pathCost,List.map_nil,List.prod_nil,mul_one,List.sum_nil] using bs)
  | mersTail => exact False.elim (ord rfl)
  | smooth j i =>
    have jp : 0 < j := by
      by_contra! h
      have e : j=0 := by omega
      exact (no_zero_smooth O lo b i ok).1 (e ▸ mem)
    simp [lineCap,jp,unit_eq hQ]
  | smoothTail j i =>
    have jp : 0 < j := by
      by_contra! h
      have e : j=0 := by omega
      exact (no_zero_smooth O lo b i ok).2 (e ▸ mem)
    simp [lineCap,jp,unit_eq hQ]

theorem mers_group {a z b Q lo : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (hQ : 0 < Q) (floor : ∀q∈S,lo ≤ q) (lp : 0 < lo) :
    groupMass S (tag S lo) .mersTail ≤ val Q (scale Q (mersPower lo) (mersPower lo-4)) ∧
      groupCost S (tag S lo) (pay S lo) .mersTail=0 := by
  let R:=groupSet S (tag S lo) .mersTail
  have data (q : ℕ) (qm : q∈R) :
      q∈S ∧ (∃k:ℕ,q+1=2^k) ∧ q∉OMA.ElevenCensusReplay.mersennes ∧
      pathMass (actualPath S q) ≤ BW q := by
    obtain ⟨root,h⟩ := Finset.mem_filter.mp qm
    have rs : q∈startList S := by simpa [startList] using root
    obtain ⟨qs,back,inside,chain,_⟩ := actual_start st rs
    have hs:=tag_spec S lo q
    rw [show tag S lo q=.mersTail from h] at hs
    obtain ⟨eq,c0,absent⟩ := hs
    have shape := (empty_used_shape st inside eq).2
    simp only [c0,pow_zero,mul_one] at shape
    have qp := (st.future _ inside).2
    refine ⟨inside,⟨_,shape⟩,absent,?_⟩
    rw [back]
    change AW q*pathMass qs ≤ BW q
    exact tail_beta st.future (by omega) chain
  constructor
  · have bound := unlisted_mersenne_tail hQ lp R (fun q h => (st.future q (data q h).1).1)
      (fun q h => (data q h).2.1) (fun q h => floor q (data q h).1) (fun q h => (data q h).2.2.1)
    change (∏r∈R,pathMass (actualPath S r)) ≤ _
    exact (Finset.prod_le_prod (fun q _ => path_nonneg _) (fun q h => (data q h).2.2.2)).trans bound
  · apply Finset.sum_eq_zero
    intro q h
    have e : tag S lo q=.mersTail := (Finset.mem_filter.mp h).2
    simp [pay,e]

theorem group_bound {a z b Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (hQ : 0 < Q) (mult dep : ℕ) {ok : ℕ→Bool}
    (accept : ∀q∈S,ok q=true) (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup)
    {L : WindowLine} (lm : L∈lines O lo b ok) :
    groupMass S (tag S lo) L ≤ val Q (lineCap Q lo (oldCap Q mult dep ok O lo)
      (childCap Q mult dep ok) L (groupCost S (tag S lo) (pay S lo) L)) := by
  by_cases free : L=.mersTail
  · subst L
    obtain ⟨bound,cost⟩ := mers_group st hQ floor (by omega)
    simpa only [cost,lineCap,if_true] using bound
  by_cases hit : ∃r∈roots S owner,tag S lo r=L
  · obtain ⟨r,rm,e⟩ := hit
    have rr : r∈startList S := by simpa [startList] using rm
    have notTail : tag S lo r≠.mersTail := e ▸ free
    have sole (q : ℕ) (qm : q∈roots S owner) (qe : tag S lo q=L) : q=r :=
      ordinary_tag_injective st (by simpa [startList] using qm) rr (qe.trans e.symm) (qe ▸ free)
    obtain ⟨mass,cost⟩ := single_group rm e sole (pay S lo)
    rw [mass,cost,←e]
    exact assigned_bound st hQ mult dep accept floor lo2 nd rr notTail
  · have absent : ∀r∈roots S owner,tag S lo r≠L := fun r rm e => hit ⟨r,rm,e⟩
    obtain ⟨mass,cost⟩ := empty_group absent (pay S lo)
    rw [mass,cost]
    exact empty_bound st hQ mult dep accept floor lo2 nd lm free

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows

private def catalogBlock (lo b : ℕ) (ok : ℕ → Bool) (h : ℕ) : List WindowLine :=
  (((List.range 16).filter fun i => ok (smoothAt lo (h+1) i)).map (WindowLine.smooth (h+1))) ++
    (List.range (b/(h+1))).map (WindowLine.smoothTail (h+1))

private def blockIndex : WindowLine → Option ℕ
  | .smooth j _ | .smoothTail j _ => some j
  | _ => none

private theorem block_index {lo b h : ℕ} {ok : ℕ → Bool} {x : WindowLine}
    (hx : x ∈ catalogBlock lo b ok h) : blockIndex x=some (h+1) := by
  rcases List.mem_append.mp hx with ha|ha <;>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha <;> rfl

private theorem block_nodup (lo b : ℕ) (ok : ℕ → Bool) (h : ℕ) :
    (catalogBlock lo b ok h).Nodup := by
  apply List.Nodup.append
  · apply List.Nodup.map _ (List.Nodup.filter _ List.nodup_range)
    intro i k e
    exact (WindowLine.smooth.inj e).2
  · apply List.Nodup.map _ List.nodup_range
    intro i k e
    exact (WindowLine.smoothTail.inj e).2
  · intro x ha hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,_,eq⟩ := List.mem_map.mp hb
    cases eq

theorem lines_nodup {O : List ℕ} (hO : O.Nodup) (lo b : ℕ) (ok : ℕ → Bool) :
    (lines O lo b ok).Nodup := by
  let tail := (List.range b).flatMap (catalogBlock lo b ok)
  let ms := (OMA.ElevenCensusReplay.mersennes.filter fun q => decide (lo≤q)).map WindowLine.mers
  have nt : tail.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun h _ => block_nodup lo b ok h, List.nodup_range.imp ?_⟩
    intro h k ne x hm km
    have eq := (block_index hm).symm.trans (block_index km)
    exact ne (Nat.succ.inj (Option.some.inj eq))
  have noTail (x : WindowLine) (nx : blockIndex x=none) : x∉tail := by
    intro hx
    obtain ⟨h,_,hm⟩ := List.mem_flatMap.mp hx
    have eq := block_index hm
    rw [nx] at eq
    contradiction
  have ndM : ms.Nodup := by
    have nd : OMA.ElevenCensusReplay.mersennes.Nodup := by decide +kernel
    exact (nd.filter _).map (fun _ _ e => WindowLine.mers.inj e)
  simp only [lines,List.append_assoc,List.cons_append,List.nil_append]
  change ((O.map WindowLine.slot) ++ (ms ++ (WindowLine.mersTail::tail))).Nodup
  apply ((hO.map (fun _ _ e => WindowLine.slot.inj e))).append
  · apply ndM.append (List.nodup_cons.mpr ⟨noTail _ rfl,nt⟩)
    intro x hx hx'
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hx' with e|t
    · cases e
    · exact noTail _ rfl t
  · intro x hx hx'
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hx' with h|h
    · obtain ⟨q,_,e⟩ := List.mem_map.mp h
      cases e
    · rcases List.mem_cons.mp h with e|t
      · cases e
      · exact noTail _ rfl t

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge

theorem state_cut {a z b H Q C : ℕ} {O S : Finset ℕ}
    (st : State a z b O S) (hH : H ≤ 2^a) (hQ : 0 < Q)
    (upper : ∏q∈S,ElevenForest.AW q ≤ val Q C)
    (cut : 2^z*(H+1)*C < 2*denominator b O*H*Q) : False := by
  have dpos : 0 < denominator b O := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun q h => (st.old q h).1.pos))
  have balance : (2^a+1)*2^z*(∏q∈S,(q+1))=2*2^a*denominator b O*(∏q∈S,q) := by
    simpa only [pow_succ (2:ℕ) a,Nat.mul_comm (2^a) 2] using st.balance
  have low := (ElevenCensusState.from_integer_balance H (2^a) (2^z) (denominator b O) S hH dpos
    (fun q h => (st.future q h).1.pos) balance).1
  have equal : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q h
    have pos : (0:ℚ) < q := by exact_mod_cast (st.future q h).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  rw [equal] at low
  have le := low.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  have posQ : (0:ℚ) < Q := by exact_mod_cast hQ
  have posH : (0:ℚ) < (H:ℚ)+1 := by positivity
  unfold val at le
  field_simp at le
  have strict : (2:ℚ)^z*((H:ℚ)+1)*C < 2*(denominator b O:ℚ)*H*Q := by exact_mod_cast cut
  push_cast at le
  nlinarith only [le,strict]

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows

private def cells (b : ℕ) (f : ℕ→ℕ) : List ℕ := (List.range (b+1)).map f

private def cell (xs : List ℕ) (k : ℕ) : ℕ := xs[k]?.getD 0

private theorem cell_cells (b : ℕ) (f : ℕ→ℕ) {k : ℕ} (h : k≤b) :
    cell (cells b f) k = f k := by
  simp [cell,cells,List.getElem?_range (by omega : k<b+1)]

private def maximumThrough (f : ℕ→ℕ) : ℕ→ℕ
  | 0 => f 0
  | n+1 => max (f (n+1)) (maximumThrough f n)

private theorem maximumThrough_eq (f : ℕ→ℕ) (n : ℕ) :
    maximumThrough f n = (Finset.range (n+1)).sup f := by
  induction n with
  | zero => simp [maximumThrough]
  | succ n ih => rw [maximumThrough,ih,Finset.range_add_one (n:=n+1),Finset.sup_insert]

private def mergeRow (Q b : ℕ) (prev fresh : List ℕ) : List ℕ :=
  cells b fun k => maximumThrough (fun i => roundMul Q (cell prev i) (cell fresh (k-i))) k

private theorem mergeRow_eq {Q b : ℕ} (f g : ℕ→ℕ) (prev : List ℕ)
    (agree : ∀i≤b,cell prev i=f i) {k : ℕ} (hk : k≤b) :
    cell (mergeRow Q b prev (cells b g)) k=merge Q f g k := by
  rw [mergeRow,cell_cells _ _ hk,maximumThrough_eq,merge]
  apply Finset.sup_congr rfl
  intro i hi
  have ik : i≤k := by have h:=Finset.mem_range.mp hi;omega
  rw [agree i (ik.trans hk),cell_cells _ _ (le_trans (Nat.sub_le _ _) hk)]

private def execLine (Q lo b : ℕ) (old child : ℕ→ℕ→ℕ) (prev : List ℕ)
    (line : WindowLine) : List ℕ :=
  if line=.mersTail then
    let t:=scale Q (mersPower lo) (mersPower lo-4)
    cells b fun k => roundMul Q (cell prev k) t
  else
    mergeRow Q b prev (cells b (lineCap Q lo old child line))

private theorem execLine_eq {Q lo b : ℕ} (hQ : 0<Q) (old child : ℕ→ℕ→ℕ)
    (prev : List ℕ) (f : ℕ→ℕ) (agree : ∀i≤b,cell prev i=f i)
    (line : WindowLine) {k : ℕ} (hk : k≤b) :
    cell (execLine Q lo b old child prev line) k=merge Q f (lineCap Q lo old child line) k := by
  by_cases h : line=.mersTail
  · subst line
    rw [execLine,if_pos rfl,cell_cells _ _ hk,agree k hk]
    exact (merge_free Q _ hQ f k).symm
  · rw [execLine,if_neg h]
    exact mergeRow_eq f _ prev agree hk

private theorem rows_eq {Q lo b : ℕ} (hQ : 0<Q) (old child : ℕ→ℕ→ℕ)
    (rows : List WindowLine) (prev : List ℕ) (f : ℕ→ℕ)
    (agree : ∀i≤b,cell prev i=f i) (k : ℕ) (hk : k≤b) :
    cell (rows.foldl (execLine Q lo b old child) prev) k=
      (rows.foldl (fun acc g => merge Q acc (lineCap Q lo old child g)) f) k := by
  induction rows generalizing prev f with
  | nil => exact agree k hk
  | cons line rows ih =>
    exact ih _ _ (fun i hi => execLine_eq hQ old child prev f agree line hi)

def capTable (Q mult depth : ℕ) (O : List ℕ) (lo b : ℕ) (catalog : List ℕ) : ℕ :=
  let ok:=allowed catalog
  let old:=fun c k => OMA.FortySevenRouted.chooseParentList Q mult ok depth O c lo k
  let child:=fun q k => OMA.FortySevenRouted.chooseParentList Q mult ok depth [] q (q+1) k
  let rows:=lines O lo b ok
  cell (rows.foldl (execLine Q lo b old child) (cells b fun _ => Q)) b

theorem capTable_eq {Q : ℕ} (hQ : 0<Q) (mult depth : ℕ) (O : List ℕ)
    (lo b : ℕ) (catalog : List ℕ) : capTable Q mult depth O lo b catalog = cap Q mult depth O lo b catalog := by
  exact rows_eq hQ _ _ _ _ (fun _ => Q) (fun i hi => cell_cells b _ hi) b le_rfl

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge FortySevenRouted FortySevenPathFibers

theorem physical_model {a z b Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (hQ : 0 < Q) (mult dep : ℕ) {ok : ℕ→Bool}
    (accept : ∀q∈S,ok q=true) (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup) :
    (∏q∈S,ElevenForest.AW q) ≤ val Q
      (globalCap Q O lo b ok (oldCap Q mult dep ok O lo) (childCap Q mult dep ok)) := by
  obtain ⟨mass,cost⟩ := grouped_partition st (lines O lo b ok) (lines_nodup nd lo b ok)
    (tag S lo) (pay S lo) (fun _ rm => tag_mem st floor accept rm) (fun _ rm => pay_le st rm)
  rw [mass]
  exact globalCap_sound hQ O ok _ _ _ _ (fun L _ => group_nonneg S (tag S lo) L)
    (fun _ inside => group_bound st hQ mult dep accept floor lo2 nd inside) cost

theorem cap_sound {a z b Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (hQ : 0 < Q) (mult dep : ℕ) (catalog : List ℕ)
    (accept : ∀q∈S,allowed catalog q=true) (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup) :
    (∏q∈S,ElevenForest.AW q) ≤ val Q (cap Q mult dep O lo b catalog) :=
  physical_model st hQ mult dep accept floor lo2 nd

theorem capTable_sound {a z b Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (hQ : 0 < Q) (mult dep : ℕ) (catalog : List ℕ)
    (accept : ∀q∈S,allowed catalog q=true) (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup) :
    (∏q∈S,ElevenForest.AW q) ≤ val Q (capTable Q mult dep O lo b catalog) := by
  rw [capTable_eq hQ]
  exact cap_sound st hQ mult dep catalog accept floor lo2 nd

theorem physical_cut {a z b H Q lo : ℕ} {S : Finset ℕ} {O : List ℕ}
    (st : State a z b O.toFinset S) (seed : H ≤ 2^a) (hQ : 0 < Q) (mult dep : ℕ)
    (catalog : List ℕ) (accept : ∀q∈S,allowed catalog q=true)
    (floor : ∀q∈S,lo ≤ q) (lo2 : 2 ≤ lo) (nd : O.Nodup)
    (cut : 2^z*(H+1)*capTable Q mult dep O lo b catalog < 2*denominator b O.toFinset*H*Q) :
    False :=
  state_cut st seed hQ (capTable_sound st hQ mult dep catalog accept floor lo2 nd) cut

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge

def roots (slots : List ℕ) (b lo hi : ℕ) (catalog : List ℕ) : List ℕ :=
  let top:=hi+1
  let raw:=(Core243Event.products (top/2) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      (Core243Event.windowDoubles top lo (top.log2+1) (2*d*3^j)).map (fun w=>w-1)
  ((raw.filter (allowed catalog)).eraseDups).insertionSort (·≤·)

theorem roots_complete {a t b lo hi p : ℕ} {slots catalog : List ℕ} {S : Finset ℕ}
    (st : State a t b slots.toFinset S) (nd : slots.Nodup) (hp : p∈S)
    (least : ∀r∈S,p≤r) (lower : lo≤p) (upper : p≤hi) (ok : allowed catalog p=true) :
    p∈roots slots b lo hi catalog := by
  obtain ⟨pos,sub,shape,_,_,_⟩:=advance st hp least
  let take:=fun r=>decide (r∈used p)
  have select : (slots.filter take).toFinset=used p := by
    ext r
    simp only [List.mem_toFinset,List.mem_filter,take,decide_eq_true_eq]
    exact ⟨And.right,fun hr=>⟨List.mem_toFinset.mp (sub hr),hr⟩⟩
  let d:=(slots.filter take).prod
  have pair : d=∏r∈used p,r := by
    have eq:=List.prod_toFinset id (nd.filter take)
    simpa only [select,List.map_id_fun,id_eq,d] using eq.symm
  let m:=2*d*3^(cost p)
  let n:=(p+1).factorization 2
  obtain ⟨k,exp⟩ : ∃k,n=k+1 := ⟨n-1,by dsimp [n];omega⟩
  have eq : p+1=m*2^k := by
    change p+1=2*d*3^(cost p)*2^k
    calc _=2^n*oddPart p := shape
         _=_ := by rw [exp,pow_succ,oddPart,pair];ring
  have mpos : 0 < m := by
    by_contra! no
    have zero : m=0 := by omega
    rw [zero,zero_mul] at eq
    omega
  have powSmall : 2^k≤p+1 := by rw [eq];exact Nat.le_mul_of_pos_left _ mpos
  have mSmall : m≤p+1 := by rw [eq];exact Nat.le_mul_of_pos_right _ (by positivity)
  have bit:=(Nat.le_log2 (by omega : hi+1≠0)).mpr (powSmall.trans (by omega : p+1≤hi+1))
  have dSmall : d≤(hi+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have le : d*2 ≤ m := by
      rw [Nat.mul_comm d 2]
      exact Nat.le_mul_of_pos_right _ (by positivity : 0<3^(cost p))
    exact le.trans (mSmall.trans (by omega))
  have generated:=Core243Event.products_filter_complete ((hi+1)/2) slots take
    (fun r hr=>(st.old r (List.mem_toFinset.mpr hr)).1.pos) dSmall
  have window : p+1∈Core243Event.windowDoubles (hi+1) lo ((hi+1).log2+1) m := by
    rw [Core243Event.windowDoubles_eq]
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (by omega)⟩
    rw [eq]
    exact Core243Event.doubles_complete _ _ _ k (by omega) (by rw [←eq];omega)
  have budget : cost p≤b := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.total.le
  simp only [roots,List.mem_insertionSort,List.mem_eraseDups,List.mem_filter]
  refine ⟨List.mem_flatMap.mpr ⟨d,generated,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩,ok⟩
  exact List.mem_map.mpr ⟨p+1,window,by simp⟩

structure Frame where
  slots : List ℕ
  budget : ℕ
  twos : ℕ
  den : ℕ
  floor : ℕ
deriving DecidableEq, Repr, Inhabited

structure Physical (a : ℕ) (catalog : List ℕ) (s : Frame) (S : Finset ℕ) : Prop where
  state : State a s.twos s.budget s.slots.toFinset S
  nodup : s.slots.Nodup
  den : s.den=denominator s.budget s.slots.toFinset
  floor : ∀r∈S,s.floor≤r
  keep : ∀r∈S,allowed catalog r=true

def shiftVal (p r : ℕ) : ℕ := ElevenCensusReplay.valuation p ((r+1).log2+1) (r+1)

theorem shiftVal_eq {p : ℕ} (pr : p.Prime) (r : ℕ) : shiftVal p r=(r+1).factorization p := by
  have bit : r+1<2^((r+1).log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  exact ElevenCensusReplay.valuation_correct pr _ _ (Nat.succ_pos _) (bit.trans_le (Nat.pow_le_pow_left pr.two_le _))

private def remainingSlots (slots : List ℕ) (r : ℕ) :=
  (slots.filter fun c=>(r+1)%c != 0) ++ [r]

private def oddShift (r : ℕ) := (r+1)/2^(shiftVal 2 r)

def nextFrame (s : Frame) (r : ℕ) : Frame :=
  ⟨remainingSlots s.slots r,s.budget-shiftVal 3 r,s.twos+shiftVal 2 r,
   s.den/oddShift r*r,r+1⟩

def nextFrame? (s : Frame) (r : ℕ) : Option Frame :=
  if s.den % oddShift r=0 then some (nextFrame s r) else none

private theorem slots_eq {a : ℕ} {cat : List ℕ} {s : Frame} {S : Finset ℕ}
    (h : Physical a cat s S) (p : ℕ) :
    (remainingSlots s.slots p).toFinset=insert p (s.slots.toFinset \ used p) := by
  ext q
  simp only [remainingSlots,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
    mem_insert,mem_sdiff,bne_iff_ne]
  by_cases inList : q∈s.slots
  · obtain ⟨pr,q5⟩:=h.state.old q (List.mem_toFinset.mpr inList)
    have equiv : q∈used p ↔ (p+1)%q=0 := by
      rw [used_iff]
      exact ⟨fun e=>Nat.mod_eq_zero_of_dvd e.2.2.2,
        fun e=>⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero e⟩⟩
    simp [inList,equiv,or_comm]
  · simp [inList]

theorem next_physical {a p : ℕ} {catalog : List ℕ} {s : Frame} {S : Finset ℕ}
    (h : Physical a catalog s S) (hp : p∈S) (least : ∀r∈S,p≤r) :
    nextFrame? s p=some (nextFrame s p) ∧ Physical a catalog (nextFrame s p) (S.erase p) := by
  obtain ⟨_,_,shape,div,denStep,step⟩:=advance h.state hp least
  have v2:=shiftVal_eq Nat.prime_two p
  have v3 : shiftVal 3 p=cost p := shiftVal_eq Nat.prime_three p
  have same : oddShift p=oddPart p := by
    rw [oddShift,v2]
    exact Nat.div_eq_of_eq_mul_right (by positivity) shape
  have nextSet:=slots_eq h p
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [nextFrame?,same,h.den,if_pos (Nat.mod_eq_zero_of_dvd div)]
  · simpa only [nextFrame,v2,v3,nextSet] using step
  · change ((s.slots.filter (fun c=>(p+1)%c != 0)) ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hpold=>(Finset.disjoint_left.mp h.state.disjoint (List.mem_toFinset.mpr hpold) hp).elim,
      h.nodup.filter _⟩
  · simpa only [nextFrame,same,h.den,v3,nextSet] using denStep
  · intro r hr
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hr
    change p+1≤r
    have le:=least r mem
    omega
  · exact fun r hr=>h.keep r (Finset.mem_of_mem_erase hr)

theorem least_step {a lo hi : ℕ} {catalog : List ℕ} {s : Frame} {S : Finset ℕ}
    (h : Physical a catalog s S) (low : ∀r∈S,lo≤r) (high : ∃r∈S,r≤hi) :
    ∃ p∈roots s.slots s.budget lo hi catalog, p∈S ∧ (∀r∈S,p≤r) ∧
      nextFrame? s p=some (nextFrame s p) ∧ Physical a catalog (nextFrame s p) (S.erase p) := by
  obtain ⟨r,hr,rh⟩:=high
  have nonempty : S.Nonempty:=⟨r,hr⟩
  let p:=S.min' nonempty
  have hp : p∈S:=S.min'_mem nonempty
  have least : ∀q∈S,p≤q:=fun q hq=>S.min'_le q hq
  exact ⟨p,roots_complete h.state h.nodup hp least (low p hp) ((least r hr).trans rh) (h.keep p hp),
    hp,least,next_physical h hp least⟩

end OMA.Eleven47.ResidualWindows
end


section

namespace OMA.Eleven47.ResidualWindows
open Finset ElevenPartitionBridge FortySevenRouted

inductive ResidualRow where
  | h2 | h3 | h4

namespace ResidualRow

def den0 : ResidualRow→ℕ
  | .h2 => 8608629087 | .h3 => 2152976517 | .h4 => 8631514233

def startFrame : ResidualRow→Frame
  | .h2 => ⟨[37,47,61,71,127],2,42,257*8608629087,128⟩
  | .h3 => ⟨[47,61,73,127],4,40,257*2152976517,128⟩
  | .h4 => ⟨[31,47,71,73,127],2,42,257*8631514233,128⟩

def catalog : ResidualRow→List ℕ
  | .h2 => [761,1523,9397,15493]
  | .h3 => [761,1523,15493,18287,18541]
  | .h4 => [761,1523,7873,18541]

def top : ResidualRow→ℕ
  | .h2 | .h3 => 487 | .h4 => 283

def firstPrimes : ResidualRow→List ℕ
  | .h2 => [191,281,283,383,443,487]
  | .h3 => [191,281,383,431,487]
  | .h4 => [191,281,283]

private theorem staticData (v : ResidualRow) :
    (∀r∈v.startFrame.slots.toFinset,r.Prime ∧ 5 ≤ r ∧ r ≤ 127) ∧
    v.startFrame.slots.Nodup ∧ v.startFrame.den=denominator v.startFrame.budget v.startFrame.slots.toFinset ∧
    v.den0=3^v.startFrame.budget*∏r∈v.startFrame.slots.toFinset,r ∧
    v.startFrame.floor=128 ∧ 1 ≤ v.top := by
  cases v <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem exactCut (v : ResidualRow) :
    2^v.startFrame.twos*(((2^212)^2)+1)*capTable (((2^256)^2)) 96 3 v.startFrame.slots (v.top+1)
      v.startFrame.budget v.catalog < 2*v.startFrame.den*((2^212)^2)*((2^256)^2) := by
  cases v <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem census (v : ResidualRow) :
    roots v.startFrame.slots v.startFrame.budget 128 v.top v.catalog=v.firstPrimes := by
  cases v <;> decide +kernel

private theorem square_le_pow {m n : ℕ} (h : m*2≤n) :
    ((2:ℕ)^m)^2 ≤ 2^n := by
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem first (v : ResidualRow) {p : ℕ} {S : Finset ℕ} (pr : p.Prime) (large : 53 ≤ p)
    (ordinary : ∀r∈S,127 < r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (balance : ((2^(8*p)+1)/257)*2^v.startFrame.twos*(∏r∈S,(r+1)) =
      2^(8*p+1)*v.den0*(∏r∈S,r))
    (shifts : ∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (costs : (∑r∈S,(r+1).factorization 3)=v.startFrame.budget)
    (supplier : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧ (30000 ≤ q ∨ q∈v.catalog.toFinset)) :
    ∃r∈v.firstPrimes,r∈S ∧ ∀t∈S,r ≤ t := by
  obtain ⟨old,nd,deq,row,firstLow,top1⟩ := staticData v
  have gate : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧ (30000 ≤ q ∨ q∈v.catalog) := by
    simpa only [List.mem_toFinset] using supplier
  have st := initial (pr.odd_of_ne_two (by omega))
    (fun r rm => ⟨(old r rm).1,(old r rm).2.1⟩)
    (fun r rm => ⟨(ordinary r rm).2.1,by have := (ordinary r rm).1;omega⟩)
    (Finset.disjoint_left.mpr (fun r ro rs => (not_lt_of_ge (old r ro).2.2) (ordinary r rs).1))
    (fun r rm => (shifts r rm).2.2) costs row balance
  have keep (r : ℕ) (rm : r∈S) : allowed v.catalog r=true :=
    allowed_of_prime v.catalog (ordinary r rm).2.1 (ordinary r rm).2.2 (shifts r rm)
      (gate_of_supplier gate rm)
  have low (r : ℕ) (rm : r∈S) : 128 ≤ r := (ordinary r rm).1
  have hphys : Physical (8*p) v.catalog v.startFrame S := ⟨st,nd,deq,firstLow ▸ low,keep⟩
  have high : ∃r∈S,r ≤ v.top := by
    by_contra! all
    apply physical_cut st (H:=((2^212)^2)) (Q:=((2^256)^2)) (lo:=v.top+1)
      (square_le_pow (m:=212) (n:=8*p) (by omega)) (by positivity) 96 3 v.catalog keep
      (fun q hq => Nat.succ_le_of_lt (all q hq)) (by omega) nd
    rw [←deq]
    exact exactCut v
  obtain ⟨r,rm,inside,least,_,_⟩ := least_step hphys low high
  exact ⟨r,census v ▸ rm,inside,least⟩

end ResidualRow
end OMA.Eleven47.ResidualWindows
end


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro p S
  dsimp only
  intro pr large _order ordinary balance shifts costs supplier
  obtain ⟨m,member,actual,least⟩ :=
    OMA.Eleven47.ResidualWindows.ResidualRow.first .h4 pr large ordinary balance shifts costs
      (by simpa [OMA.Eleven47.ResidualWindows.ResidualRow.catalog] using supplier)
  exact ⟨m,actual,by simpa [OMA.Eleven47.ResidualWindows.ResidualRow.firstPrimes] using member,least⟩
