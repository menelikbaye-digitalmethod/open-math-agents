import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1

/-!
For the exponent-eleven normalized balance in the class eight modulo
sixteen, nineteen is forced by the published certificate of @kaleidoKurt
for the sibling reduction ending H3.R3.H1 (the public no-nineteen proof
is included below with its certificate). The normalization and its prime
successor rules are from #41536 and #35627. The numerical checker in that
proof credits #42675.

Splitting off any proper divisor of the odd cofactor forces Mersenne
membership in the zero-charge geometric quotient. The other orientation
would require two disjoint components to contain 8191, as the three new
finite certificates verify. The common source above five then excludes
two distinct head primes. A prime cube fails the residue condition for
its square. Thus the three- and four-factor cases here are impossible.
The dyadic and component decomposition follows #54273.
-/

namespace E11Even19Reduction
open Finset
/-- Three abundance windows for simple odd primes with unique incoming edges. -/
def LocalTest : Prop :=
  ∀ T : Finset ℕ, (∀ p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
    Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) →
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
    (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
    let w := ∑p∈T,(p+1).factorization 3
    let A : ℚ := ∏p∈T,((p:ℚ)+1)/p
    let window (r : ℚ) := r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50
    (w≤2 → window (9/8) → 5∉T → False) ∧
    (w≤2 → window (2313/2048) → 5∉T → 8191∈T) ∧
    (w≤4 → window (81/64) → 5∈T → 19∈T → 8191∈T)
end E11Even19Reduction

/- Generic finite certificate checker adapted from PR #42675. -/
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
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*3^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=3 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=3 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hdvd : n ∣ 2^K*3^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*3^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 3
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*3^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=3 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 3 ∉ slots := fun hc => by have := (hp 3 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 3 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 3 Nat.prime_three
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=3
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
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
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)
def autoReject (fuel p : Nat) : Bool :=
  trialReject p || fermatBases.any (fermatReject fuel p)
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  unfold autoReject at h
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp h with h | h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
structure Witness where
  p : Nat
  fermat : Bool
  a : Nat
  deriving DecidableEq, Repr
def witnessOK (fuel p : Nat) (w : Witness) : Bool :=
  (p == w.p) && (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a)
theorem witnessOK_sound {fuel p : Nat} {w : Witness} (h : witnessOK fuel p w = true) :
    ¬ p.Prime := by
  unfold witnessOK at h
  have hr := ((Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h).2
  change (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a) = true at hr
  split at hr
  · exact fermatReject_sound hr
  · exact divisorReject_sound hr
def lookupReject (fuel : Nat) (lookup : Nat → Option Witness) (p : Nat) : Bool :=
  match lookup p with
  | none => false
  | some w => witnessOK fuel p w
theorem lookupReject_sound {fuel p : Nat} {lookup : Nat → Option Witness}
    (h : lookupReject fuel lookup p = true) : ¬ p.Prime := by
  unfold lookupReject at h
  cases he : lookup p with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    exact witnessOK_sound h
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
end Core243Event
namespace Core243Large
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.lower.d < cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.upper.d < cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  Core243Event.candidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 3^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  Core243Event.cover (cand cfg s lo hi) (skip cfg s)
    (Core243Event.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 5 ≤ q ∧ q ≤ s.last
  future_prime : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 3^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)
private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL,decide_eq_true_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU,decide_eq_true_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 3 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_three.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 3 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 3 :=
      Finset.sum_le_sum (fun p hp => one_le_fact3 (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p ∧ p ≤ x := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1,h'.2.2.trans hx⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt =>
    (not_lt_of_ge (hO p hp).2.2) (hTx p hpt))
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2.1
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 3 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 3^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 3 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 3 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 3^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 3^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 3 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 3
    · subst q
      have hbound : (p+1).factorization 3 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (3:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 3^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 5 ≤ c ∧ c ≤ s.last :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 3 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 3 ∉ e.consumed := fun hc => by have := (hcons 3 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 3 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      have hle := (h.slots_prime e.p ho).2.2
      omega
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 5 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,by change c ≤ e.p; omega⟩
    · exact ⟨hpp.1,hpp.2.1,le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 3^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_three.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 3) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      Core243Event.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      Core243Event.cover_prime hcand hraw hppPrime hskip
        (fun q hq => Core243Event.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end Core243Large
namespace Core243Preorder
open Core243Large
def Closed (V : St → Prop) (ss : List St) : Prop :=
  ∀ s ∈ ss, ¬ V s
theorem closed_nil (V : St → Prop) : Closed V [] := by
  intro s hs
  simp at hs
theorem closed_cons {V : St → Prop} {s : St} {ss : List St}
    (h : ¬ V s) (hs : Closed V ss) : Closed V (s::ss) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · subst q
    exact h
  · exact hs q he
inductive Step where
  | ref
  | node (lo hi : Nat) (es : List Edge)
def check (cfg : Cfg) : List Step → List St → List St → Bool
  | [], refs, goals => decide (refs=[] ∧ goals=[])
  | _::_, _, [] => false
  | .ref::_, [], _::_ => false
  | .ref::rest, r::rs, s::ss =>
    if s=r then check cfg rest rs ss else false
  | .node lo hi es::rest, refs, s::ss =>
    checkBranch cfg s lo hi es &&
      check cfg rest refs (es.map (next s) ++ ss)
theorem check_sound {cfg : Cfg} {V : St → Prop} (r : Rules cfg V)
    (steps : List Step) (refs goals : List St)
    (h : check cfg steps refs goals = true)
    (hr : Closed V refs) : Closed V goals := by
  induction steps generalizing refs goals with
  | nil =>
    have he : refs=[] ∧ goals=[] := decide_eq_true_eq.mp h
    rw [he.2]
    exact closed_nil _
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | ref =>
        cases refs with
        | nil => simp [check] at h
        | cons t ts =>
          by_cases he : s=t
          · have hrest : check cfg rest ts ss = true := by
              simpa [check,he] using h
            have ht : ¬ V t := hr t (by simp)
            have hts : Closed V ts := fun q hq => hr q (List.mem_cons_of_mem _ hq)
            exact closed_cons (he.symm ▸ ht) (ih ts ss hrest hts)
          · simp [check,he] at h
      | node lo hi es =>
        have hboth : (checkBranch cfg s lo hi es &&
            check cfg rest refs (es.map (next s) ++ ss)) = true := h
        obtain ⟨hb,hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hboth
        have hall := ih refs (es.map (next s) ++ ss) hrest hr
        have hchildren : ∀ e ∈ es, ¬ V (next s e) := by
          intro e he
          exact hall (next s e) (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)))
        have htail : Closed V ss := fun q hq =>
          hall q (List.mem_append.mpr (Or.inr hq))
        exact closed_cons (r.branch s lo hi es hb hchildren) htail
theorem close_chunk (cfg : Cfg) (root : St) (steps : List Step) (refs : List St)
    (h : check cfg steps refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬ Viable cfg root :=
  check_sound (rulesViable cfg) steps refs [root] h hr root (by simp)
end Core243Preorder

/- Numerical search parameters for the exponent-eleven case without 19. -/
namespace ElevenNo19Cert
open Core243Large
def cfg : Cfg := ⟨⟨8857349999999955713,4428700000000000000⟩,⟨177147,88574⟩,
  41,[7,11,17,43,67,83,257,331,661,19],by decide,by decide⟩
def root : St := ⟨3,[],6,⟨24626369560117248,17600441976049009⟩⟩
end ElevenNo19Cert

/- The exponent-eleven balance supplies the numerical search's initial state.
The nine-prime normalization is due to the authors of PRs 35627 and 41536. -/
namespace OMA.ElevenInitial
open Core243Large Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev fixedPrimes : Finset ℕ := {7,17,67,83,331,661,257,43,11}
abbrev NineBalance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R,p)
def root : St := ⟨3,[],6,⟨24626369560117248,17600441976049009⟩⟩

theorem balance_weight {a : ℕ} {R : Finset ℕ} (hR : ∀ p∈R,p.Prime)
    (E : NineBalance a R) :
    root.w.val * (∏ p ∈ R,(1+1/(p:ℚ))) =
      (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
  have pr : 0 < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hR p hp).pos)
  have eq : (∏ p ∈ R,(1+1/(p:ℚ))) = (∏ p ∈ R,((p:ℚ)+1))/(∏ p ∈ R,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hR p hp).ne_zero
    field_simp
  rw [eq]
  have hc := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hc
  rw [pow_succ] at hc
  change (24626369560117248/17600441976049009:ℚ)*_ = _
  field_simp [pr.ne', (show (2:ℚ)^a+1 ≠ 0 by positivity)]
  norm_num at hc ⊢
  nlinarith only [hc]

theorem valid (cfg : Cfg) {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 fixedPrimes)
    (used : ∀ p∈R, ¬257 ∣ p+1) (E : NineBalance a R)
    (budget : ∑ p ∈ R,(p+1).factorization 3 ≤ 6)
    (excluded : ∀ p∈R, p ∉ cfg.fixed)
    (low : cfg.lower.val ≤ (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1))
    (high : (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) < cfg.upper.val) :
    Valid cfg root R := by
  have all (p : ℕ) (hp : p∈R) := And.intro (hR p hp).1 (hR p hp).2.1
  have denom (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h]
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts all denom E
  have weight := balance_weight (fun p hp => (hR p hp).1) E
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, excluded, ?_, by decide, ?_, ?_⟩
  · simp [root]
  · intro p hp
    obtain ⟨prime,h2,hf⟩ := hR p hp
    have h3 : p ≠ 3 := fun e => hf (mem_insert.mpr (Or.inl e))
    have ge : 5 ≤ p := by
      have := prime.two_le
      by_contra! small
      have h4 : p=4 := by omega
      rw [h4] at prime
      norm_num at prime
    exact ⟨prime,ge,show 3<p by omega⟩
  · intro p hp c hc h2 h3 div
    have ne : c ≠ 257 := by rintro rfl; exact used p hp div
    have here := child c hc h2 (by simp [h3,ne]) p hp div
    exact mem_union.mpr (Or.inr here)
  · intro p hp p' hp' c hc h2 h3 div div'
    have ne : c ≠ 257 := by rintro rfl; exact used p hp div
    exact unique c hc h2 (by simp [h3,ne]) p hp p' hp' div div'
  · intro p hp c hc h2 h3 div
    have d := (dvd_mul_right c c).trans div
    have ne : c ≠ 257 := by rintro rfl; exact used p hp d
    exact square c hc h2 (by simp [h3,ne]) p hp div
  · intro dv
    have nz (p : ℕ) (_ : p∈R) : p+1 ≠ 0 := by omega
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (n:=∏ p ∈ R,(p+1))
      (Finset.prod_ne_zero_iff.mpr nz)).mp dv
    rw [Nat.factorization_prod_apply nz] at v
    change 6+1 ≤ _ at v
    omega
  · exact weight.symm ▸ low
  · exact weight.symm ▸ high

end OMA.ElevenInitial

namespace OMA.ElevenInitial
open Core243Large Finset

theorem no19_window {a : Nat} (ha : 262 ≤ a) :
    ElevenNo19Cert.cfg.lower.val ≤ (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) ∧
    (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) < ElevenNo19Cert.cfg.upper.val := by
  have pw : (2:ℚ)^64 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : 0 < (2:ℚ)^a + 1 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    norm_num [ElevenNo19Cert.cfg, Frac.val] at pw ⊢
    linarith
  · rw [div_lt_iff₀ hd]
    norm_num [ElevenNo19Cert.cfg, Frac.val]

end OMA.ElevenInitial

/- Consequences of a closed no-19 certificate. -/
namespace OMA.ElevenInitial
open Core243Large Finset

theorem nineteen_in_normalized
    (closed : ¬Viable ElevenNo19Cert.cfg ElevenNo19Cert.root) {a : ℕ} {R : Finset ℕ}
    (ha : 262 ≤ a) (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 fixedPrimes)
    (used : ∀ p∈R, ¬257 ∣ p+1) (bal : NineBalance a R)
    (budget : ∑ p ∈ R,(p+1).factorization 3 ≤ 6) : 19 ∈ R := by
  by_contra miss
  obtain ⟨low,high⟩ := no19_window ha
  apply closed
  refine ⟨R,valid ElevenNo19Cert.cfg hR used bal budget ?_ low high⟩
  intro p hp
  have exc := (hR p hp).2.2
  have ne19 : p ≠ 19 := by rintro rfl; exact miss hp
  simp only [ElevenNo19Cert.cfg,List.mem_cons,List.not_mem_nil,or_false]
  simp only [fixedPrimes,mem_insert,mem_singleton,not_or] at exc
  tauto

end OMA.ElevenInitial

namespace ElevenNo19Cert
open Core243Large Core243Preorder
private def e0 : Edge := ⟨5,1,1,[]⟩
private def e1 : Edge := ⟨23,3,1,[]⟩
private def e2 : Edge := ⟨31,5,0,[]⟩
private def e3 : Edge := ⟨29,1,1,[5]⟩
private def e4 : Edge := ⟨47,4,1,[]⟩
private def e5 : Edge := ⟨53,1,3,[]⟩
private def e6 : Edge := ⟨59,2,1,[5]⟩
private def e7 : Edge := ⟨71,3,2,[]⟩
private def e8 : Edge := ⟨79,4,0,[5]⟩
private def e9 : Edge := ⟨89,1,2,[5]⟩
private def e10 : Edge := ⟨107,2,3,[]⟩
private def e11 : Edge := ⟨61,1,0,[31]⟩
private def e12 : Edge := ⟨127,7,0,[]⟩
private def e13 : Edge := ⟨137,1,1,[23]⟩
private def e14 : Edge := ⟨173,1,1,[29]⟩
private def e15 : Edge := ⟨191,6,1,[]⟩
private def e16 : Edge := ⟨281,1,1,[47]⟩
private def e17 : Edge := ⟨347,2,1,[29]⟩
private def e18 : Edge := ⟨367,4,0,[23]⟩
private def e19 : Edge := ⟨383,7,1,[]⟩
private def e20 : Edge := ⟨283,2,0,[71]⟩
private def e21 : Edge := ⟨463,4,0,[29]⟩
private def e22 : Edge := ⟨487,3,0,[61]⟩
private def e23 : Edge := ⟨751,4,0,[47]⟩
private def e24 : Edge := ⟨1471,6,0,[23]⟩
private def e25 : Edge := ⟨1951,5,0,[61]⟩
private def e26 : Edge := ⟨2161,1,0,[23,47]⟩
private def e27 : Edge := ⟨8191,13,0,[]⟩
private def e28 : Edge := ⟨10903,3,0,[29,47]⟩
private def e29 : Edge := ⟨11743,5,0,[367]⟩
private def e30 : Edge := ⟨14731,2,0,[29,127]⟩
private def e31 : Edge := ⟨15607,3,0,[1951]⟩
private def e32 : Edge := ⟨16381,1,0,[8191]⟩
private def e33 : Edge := ⟨6007,3,0,[751]⟩
private def e34 : Edge := ⟨15493,1,0,[61,127]⟩
private def e35 : Edge := ⟨59263,7,0,[463]⟩
private def e36 : Edge := ⟨71881,1,0,[127,283]⟩
private def e37 : Edge := ⟨94207,12,0,[23]⟩
private def e38 : Edge := ⟨131071,17,0,[]⟩
private def e39 : Edge := ⟨170383,4,0,[23,463]⟩
private def e40 : Edge := ⟨190753,1,0,[127,751]⟩
private def e41 : Edge := ⟨249727,7,0,[1951]⟩
private def e42 : Edge := ⟨524287,19,0,[]⟩
private def e43 : Edge := ⟨1048573,1,0,[524287]⟩
private def e44 : Edge := ⟨2930401,1,0,[751,1951]⟩
private def e45 : Edge := ⟨3995647,11,0,[1951]⟩
private def e46 : Edge := ⟨6152191,13,0,[751]⟩
private def e47 : Edge := ⟨11721607,3,0,[751,1951]⟩
private def e48 : Edge := ⟨717967,4,0,[23,1951]⟩
private def e49 : Edge := ⟨4194271,5,0,[131071]⟩
private def e50 : Edge := ⟨12058531,2,0,[23,131071]⟩
private def e51 : Edge := ⟨16777183,5,0,[524287]⟩
private def e52 : Edge := ⟨33554167,3,0,[4194271]⟩
private def e53 : Edge := ⟨36803071,9,0,[71881]⟩
private def e54 : Edge := ⟨49217527,3,0,[6152191]⟩
private def e55 : Edge := ⟨579583,11,0,[283]⟩
private def e56 : Edge := ⟨4636663,3,0,[579583]⟩
private def e57 : Edge := ⟨67108351,9,0,[131071]⟩
private def e58 : Edge := ⟨15052801,1,0,[127,59263]⟩
private def e59 : Edge := ⟨4600447,7,0,[127,283]⟩
private def e60 : Edge := ⟨22447,4,0,[23,61]⟩
private def e61 : Edge := ⟨31231,9,0,[61]⟩
private def e62 : Edge := ⟨44893,1,0,[22447]⟩
private def e63 : Edge := ⟨11467,2,0,[47,61]⟩
private def e64 : Edge := ⟨8647,3,0,[23,47]⟩
private def e65 : Edge := ⟨15583,5,0,[487]⟩
private def e66 : Edge := ⟨733,1,0,[367]⟩
private def e67 : Edge := ⟨6673,1,0,[47,71]⟩
private def e68 : Edge := ⟨36067,2,0,[71,127]⟩
private def e69 : Edge := ⟨2781703,3,0,[463,751]⟩
private def e70 : Edge := ⟨3615103,7,0,[61,463]⟩
private def e71 : Edge := ⟨5863807,7,0,[61,751]⟩
private def e72 : Edge := ⟨7173721,1,0,[61,127,463]⟩
private def e73 : Edge := ⟨7995391,17,0,[61]⟩
private def e74 : Edge := ⟨8021011,2,0,[61,71,463]⟩
private def e75 : Edge := ⟨9233407,10,0,[71,127]⟩
private def e76 : Edge := ⟨11635993,1,0,[61,127,751]⟩
private def e77 : Edge := ⟨63463423,13,0,[61,127]⟩
private def e78 : Edge := ⟨190650367,11,0,[127,733]⟩
private def e79 : Edge := ⟨384303103,19,0,[733]⟩
private def e80 : Edge := ⟨507707383,3,0,[63463423]⟩
private def e81 : Edge := ⟨1574961151,21,0,[751]⟩
private def e82 : Edge := ⟨2147483647,31,0,[]⟩
private def e83 : Edge := ⟨33661951,10,0,[71,463]⟩
private def e84 : Edge := ⟨43440511,7,0,[463,733]⟩
private def e85 : Edge := ⟨31981567,19,0,[61]⟩
private def e86 : Edge := ⟨57389767,3,0,[7173721]⟩
private def e87 : Edge := ⟨98435053,1,0,[49217527]⟩
private def e88 : Edge := ⟨15990781,1,0,[7995391]⟩
private def e89 : Edge := ⟨173762047,9,0,[463,733]⟩
private def e90 : Edge := ⟨196870111,5,0,[6152191]⟩
private def e91 : Edge := ⟨4061658373,1,0,[127,15990781]⟩
private def e92 : Edge := ⟨4261412863,25,0,[127]⟩
private def e93 : Edge := ⟨4308729727,7,0,[33661951]⟩
private def e94 : Edge := ⟨347524087,3,0,[43440511]⟩
private def e95 : Edge := ⟨590938111,16,0,[71,127]⟩
private def e96 : Edge := ⟨1181876221,1,0,[590938111]⟩
private def e97 : Edge := ⟨385534543,4,0,[71,463,733]⟩
private def e98 : Edge := ⟨538591231,14,0,[71,463]⟩
private def e99 : Edge := ⟨5560385503,5,0,[173762047]⟩
private def e100 : Edge := ⟨67323901,1,0,[33661951]⟩
private def e101 : Edge := ⟨255852511,5,0,[7995391]⟩
private def e102 : Edge := ⟨16042021,1,0,[8021011]⟩
private def e103 : Edge := ⟨64168087,3,0,[8021011]⟩
private def e104 : Edge := ⟨85027,2,0,[29,733]⟩
private def e105 : Edge := ⟨144271,4,0,[71,127]⟩
private def e106 : Edge := ⟨340111,4,0,[29,733]⟩
private def e107 : Edge := ⟨348463,4,0,[29,751]⟩
private def e108 : Edge := ⟨1994623,7,0,[15583]⟩
private def e109 : Edge := ⟨18466303,9,0,[36067]⟩
private def e110 : Edge := ⟨43533823,9,0,[85027]⟩
private def e111 : Edge := ⟨54172633,1,0,[751,36067]⟩
private def e112 : Edge := ⟨127710553,1,0,[751,85027]⟩
private def e113 : Edge := ⟨147730423,3,0,[18466303]⟩
private def e114 : Edge := ⟨348270583,3,0,[43533823]⟩
private def e115 : Edge := ⟨2147477503,11,0,[1048573]⟩
private def e116 : Edge := ⟨2787703,3,0,[348463]⟩
private def e117 : Edge := ⟨1900543,16,0,[29]⟩
private def e118 : Edge := ⟨521,1,2,[29]⟩
private def e119 : Edge := ⟨563,2,1,[47]⟩
private def e120 : Edge := ⟨547,2,0,[137]⟩
private def e121 : Edge := ⟨761,1,1,[127]⟩
private def e122 : Edge := ⟨821,1,1,[137]⟩
private def e123 : Edge := ⟨691,2,0,[173]⟩
private def e124 : Edge := ⟨1093,1,0,[547]⟩
private def e125 : Edge := ⟨1381,1,0,[691]⟩
private def e126 : Edge := ⟨5527,3,0,[691]⟩
private def e127 : Edge := ⟨11047,3,0,[1381]⟩
private def e128 : Edge := ⟨262111,5,0,[8191]⟩
private def e129 : Edge := ⟨1048447,7,0,[8191]⟩
private def e130 : Edge := ⟨17033311,5,0,[487,1093]⟩
private def e131 : Edge := ⟨2096893,1,0,[1048447]⟩
private def e132 : Edge := ⟨43039111,3,0,[487,11047]⟩
private def e133 : Edge := ⟨536866807,3,0,[67108351]⟩
private def e134 : Edge := ⟨524221,1,0,[262111]⟩
private def e135 : Edge := ⟨22093,1,0,[11047]⟩
private def e136 : Edge := ⟨2767,4,0,[173]⟩
private def e137 : Edge := ⟨1123,2,0,[281]⟩
private def e138 : Edge := ⟨1531,2,0,[383]⟩
private def e139 : Edge := ⟨3061,1,0,[1531]⟩
private def e140 : Edge := ⟨1523,2,1,[127]⟩
private def e141 : Edge := ⟨1103,4,1,[23]⟩
private def e142 : Edge := ⟨211,2,0,[53]⟩
private def e143 : Edge := ⟨421,1,0,[211]⟩
private def e144 : Edge := ⟨157,1,0,[79]⟩
private def e145 : Edge := ⟨313,1,0,[157]⟩
private def e146 : Edge := ⟨2503,3,0,[313]⟩
private def e147 : Edge := ⟨40063,7,0,[313]⟩
private def e148 : Edge := ⟨53887,7,0,[421]⟩
private def e149 : Edge := ⟨318007,3,0,[127,313]⟩
private def e150 : Edge := ⟨744727,3,0,[127,733]⟩
private def e151 : Edge := ⟨862207,11,0,[421]⟩
private def e152 : Edge := ⟨1724413,1,0,[862207]⟩
private def e153 : Edge := ⟨3448831,13,0,[421]⟩
private def e154 : Edge := ⟨107773,1,0,[53887]⟩
private def e155 : Edge := ⟨713941,1,0,[487,733]⟩
private def e156 : Edge := ⟨20023,3,0,[2503]⟩
private def e157 : Edge := ⟨631,3,0,[79]⟩
private def e158 : Edge := ⟨229,1,0,[5,23]⟩
private def e159 : Edge := ⟨353,1,1,[59]⟩
private def e160 : Edge := ⟨179,2,2,[5]⟩
private def e161 : Edge := ⟨239,4,1,[5]⟩
private def e162 : Edge := ⟨1697,1,1,[283]⟩
private def e163 : Edge := ⟨941,1,1,[157]⟩
private def e164 : Edge := ⟨431,4,3,[]⟩
private def e165 : Edge := ⟨269,1,3,[5]⟩
private def r0 : St := ⟨11743,[29,47,127,283,1951,11743],0,⟨223702854183453571587844882111800457297920,111933400725730580297973216165649308827855⟩⟩
private def f0 : List St := []
private def s0 : List Step := [
  .node 11743 16058 [e30,e31],
  .node 14731 14731 [],
  .node 15607 16175 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k0 : check cfg s0 f0 [r0] = true := by decide
private theorem c0 : ¬ Viable cfg r0 :=
  close_chunk cfg r0 s0 f0 k0
    (closed_nil _)
private def r1 : St := ⟨1951,[29,47,127,283,367,1951],0,⟨19048267556492981231935020615786823680,9531925464168490189727771111781427985⟩⟩
private def f1 : List St := [r0]
private def s1 : List Step := [
  .node 1951 15131 [e27,e28,e29,e30],
  .node 8191 20865 [e28,e29,e30,e31,e32],
  .node 10903 20511 [e29,e31,e32],
  .node 11743 24286 [e31,e32],
  .node 15607 27325 [e32],
  .node 16381 32474 [],
  .node 16381 26881 [],
  .node 15607 22167 [e32],
  .node 16381 24315 [],
  .node 16381 21874 [],
  .node 11743 23898 [e30,e31,e32],
  .node 14731 21924 [e31,e32],
  .node 15607 24852 [e32],
  .node 16381 29885 [],
  .node 16381 24393 [],
  .node 15607 26219 [e32],
  .node 16381 29799 [],
  .node 16381 25877 [],
  .node 14731 18684 [e31,e32],
  .node 15607 19653 [e32],
  .node 16381 21055 [],
  .node 16381 19365 [],
  .node 15607 22106 [e32],
  .node 16381 23768 [],
  .node 16381 21862 [],
  .node 10903 13123 [e29],
  .node 11743 13658 [],
  .ref,
  .node 14731 14731 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k1 : check cfg s1 f1 [r1] = true := by decide
private theorem c1 : ¬ Viable cfg r1 :=
  close_chunk cfg r1 s1 f1 k1
    (closed_cons c0 (closed_nil _))
private def r2 : St := ⟨367,[29,47,61,127,283,367],0,⟨9758333789186978090130645807267840,4885661437298047252551394726694735⟩⟩
private def f2 : List St := [r1]
private def s2 : List Step := [
  .node 754 9192 [e25,e27],
  .ref,
  .node 8191 11306 [e28],
  .node 10903 10903 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k2 : check cfg s2 f2 [r2] = true := by decide
private theorem c2 : ¬ Viable cfg r2 :=
  close_chunk cfg r2 s2 f2 k2
    (closed_cons c1 (closed_nil _))
private def r3 : St := ⟨524287,[23,751,1951,59263,71881,131071,524287],0,⟨5287305952967439046850020158834945679500511624802168828067840,2643680370539023537694255940162582561147465231608812701625865⟩⟩
private def f3 : List St := []
private def s3 : List Step := [
  .node 524287 2968491 [e48,e43,e44],
  .node 717967 3610783 [e43],
  .node 1048573 5063927 [e49],
  .node 4194271 5283007 [],
  .node 1048573 3720907 [e44],
  .node 2930401 3246729 [],
  .node 2930401 2930401 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k3 : check cfg s3 f3 [r3] = true := by decide
private theorem c3 : ¬ Viable cfg r3 :=
  close_chunk cfg r3 s3 f3 k3
    (closed_nil _)
private def r4 : St := ⟨131071,[23,751,1951,59263,71881,131071],0,⟨10084735780653837293338814084691897734643004655460679680,5042429758012354946230320301976937366647399671570747895⟩⟩
private def f4 : List St := [r3]
private def s4 : List Step := [
  .node 150954 1811717 [e41,e42,e48],
  .node 381661 4581577 [e42,e49],
  .node 1402984 19667485 [e49,e46,e50,e51],
  .node 4194271 29572402 [e46,e51],
  .node 6152191 45034807 [e51,e52,e53],
  .node 16777183 55717868 [e52,e53,e54],
  .node 33554167 62610619 [e53,e54],
  .node 36803071 71804672 [e54],
  .node 49217527 78096649 [],
  .node 49217527 66214269 [],
  .node 36803071 60937646 [e54],
  .node 49217527 63984982 [],
  .node 49217527 56971951 [],
  .node 33554167 47758240 [e53],
  .node 36803071 50781464 [e54],
  .node 49217527 51188102 [],
  .node 36803071 46778635 [],
  .node 16777183 33831984 [e52],
  .node 33554167 33878735 [],
  .node 6152191 25487397 [e50,e51],
  .node 12058531 25731071 [e51],
  .node 16777183 28805766 [],
  .node 16777183 27901684 [],
  .node 12058531 18315786 [e51],
  .node 16777183 18745566 [],
  .node 16777183 20248883 [],
  .node 4194271 4667783 [],
  .ref,
  .node 717967 1911779 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k4 : check cfg s4 f4 [r4] = true := by decide
private theorem c4 : ¬ Viable cfg r4 :=
  close_chunk cfg r4 s4 f4 k4
    (closed_cons c3 (closed_nil _))
private def r5 : St := ⟨71881,[23,751,1951,59263,71881],0,⟨76940428014021585795126450231108838917869603389440,38470979530272561788880227525363637773782146100745⟩⟩
private def f5 : List St := [r4]
private def s5 : List Step := [
  .node 71881 701607 [e37,e38,e41,e42],
  .node 274797 2748681 [e42],
  .node 577470 6933382 [e43,e44,e45,e46],
  .node 1285327 15442416 [e44,e45,e46,e47],
  .node 2930401 22944710 [],
  .node 3995647 22778691 [e46],
  .node 6152191 32943100 [],
  .node 6152191 19526903 [],
  .node 11721607 13191407 [],
  .node 2930401 7196797 [],
  .node 3995647 8105453 [e46],
  .node 6152191 8655031 [],
  .node 6152191 7114047 [],
  .ref,
  .node 249727 975742 [e42],
  .node 524287 1438631 [e43],
  .node 1048573 1554266 [],
  .node 524287 958013 [e48],
  .node 717967 784044 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k5 : check cfg s5 f5 [r5] = true := by decide
private theorem c5 : ¬ Viable cfg r5 :=
  close_chunk cfg r5 s5 f5 k5
    (closed_cons c4 (closed_nil _))
private def r6 : St := ⟨524287,[283,1951,59263,94207,131071,190753,524287],0,⟨1321830374318319893257811558451468001743330507283291178222317731840,660920749904575473785003616292964147896846000259726778042653709215⟩⟩
private def f6 : List St := []
private def s6 : List Step := [
  .node 524287 5052781 [e55,e43,e45,e49],
  .node 955743 13392334 [e43,e45,e49,e56],
  .node 10795774 152675912 [e57],
  .node 67108351 182300619 [],
  .node 3995647 17607808 [e49,e56,e51],
  .node 4194271 25149037 [e56,e51],
  .node 4636663 41054633 [e51,e52],
  .node 16777183 49750491 [e52],
  .node 33554167 54103005 [],
  .node 33554167 42643332 [],
  .node 16777183 27430338 [],
  .node 4636663 24161699 [e51],
  .node 16777183 26074490 [],
  .node 16777183 17754309 [],
  .node 4194271 17349199 [e56,e51],
  .node 4636663 23677391 [e51],
  .node 16777183 25419861 [],
  .node 16777183 17448349 [],
  .node 4636663 16873532 [e51],
  .node 16777183 16889698 [],
  .node 1048573 7704692 [e45,e49],
  .node 3995647 8935397 [e49],
  .node 4194271 10539139 [],
  .node 4194271 8868314 [],
  .node 3995647 5285863 [e49],
  .node 4194271 5576108 [],
  .node 4194271 5231242 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k6 : check cfg s6 f6 [r6] = true := by decide
private theorem c6 : ¬ Viable cfg r6 :=
  close_chunk cfg r6 s6 f6 k6
    (closed_nil _)
private def r7 : St := ⟨190753,[283,1951,59263,94207,131071,190753],0,⟨2521191357266082560077307812598167422758732809607107502407680,1260608693148171657479593459866378811408343140798316147534945⟩⟩
private def f7 : List St := [r6]
private def s7 : List Step := [
  .node 213718 2565143 [e41,e42,e55],
  .node 1482209 17811111 [e49],
  .node 4194271 27566163 [],
  .ref,
  .node 579583 4064043 [e45],
  .node 3995647 4078004 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k7 : check cfg s7 f7 [r7] = true := by decide
private theorem c7 : ¬ Viable cfg r7 :=
  close_chunk cfg r7 s7 f7 k7
    (closed_cons c6 (closed_nil _))
private def r8 : St := ⟨524287,[127,283,751,1951,59263,94207,131071,524287],0,⟨6929502785358733726463463720034536637466739923059496410152960,3464798718261707411076122610354564006316262393040878927422655⟩⟩
private def f8 : List St := []
private def s8 : List Step := [
  .node 524287 1996725 [e55,e43],
  .node 579583 2544633 [e43],
  .node 1048573 2999588 [e44],
  .node 2930401 2930401 [],
  .node 1048573 2266468 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k8 : check cfg s8 f8 [r8] = true := by decide
private theorem c8 : ¬ Viable cfg r8 :=
  close_chunk cfg r8 s8 f8 k8
    (closed_nil _)
private def r9 : St := ⟨579583,[127,751,1951,59263,94207,131071,579583],0,⟨7660348782252037674176407159256929173449560149319677672161280,3830227405078278054641317390812912146348847685610766109768895⟩⟩
private def f9 : List St := []
private def s9 : List Step := [
  .node 579583 1708339 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k9 : check cfg s9 f9 [r9] = true := by decide
private theorem c9 : ¬ Viable cfg r9 :=
  close_chunk cfg r9 s9 f9 k9
    (closed_nil _)
private def r10 : St := ⟨131071,[127,283,751,1951,59263,94207,131071],0,⟨13216977663724391415526320877141068720754127355689041920,6608591703135319798271028292432511212973547681023712065⟩⟩
private def f10 : List St := [r7,r8,r9]
private def s10 : List Step := [
  .node 131071 1411223 [e40,e41,e42,e55],
  .ref,
  .node 249727 2366422 [e42,e55],
  .node 524287 3991265 [e55,e43],
  .node 579583 7007164 [e43,e49,e56,e46],
  .node 1048573 12032784 [e49,e56,e46],
  .node 4194271 14661680 [e56,e46],
  .node 4636663 18273022 [e46,e58],
  .node 6152191 22438376 [e58],
  .node 15052801 20682579 [],
  .node 15052801 16156347 [],
  .node 6152191 17227708 [e58],
  .node 15052801 15077825 [],
  .node 4636663 14362293 [e46],
  .node 6152191 16815828 [e58],
  .node 15052801 15052801 [],
  .node 6152191 13708526 [],
  .node 4194271 7749637 [e56,e46],
  .node 4636663 8676187 [e46],
  .node 6152191 9307292 [],
  .node 6152191 8100178 [],
  .node 4636663 7559262 [e46],
  .node 6152191 7858829 [],
  .node 6152191 7149095 [],
  .node 1048573 5237183 [e49,e59],
  .node 4194271 5430068 [e59],
  .node 4600447 4665275 [],
  .node 4600447 4600447 [],
  .node 579583 3340708 [],
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k10 : check cfg s10 f10 [r10] = true := by decide
private theorem c10 : ¬ Viable cfg r10 :=
  close_chunk cfg r10 s10 f10 k10
    (closed_cons c7 (closed_cons c8 (closed_cons c9 (closed_nil _))))
private def r11 : St := ⟨94207,[127,283,751,1951,59263,94207],0,⟨100837537107272273372850958840492772832901972623360,50419938072764530661023630646233806204069150926015⟩⟩
private def f11 : List St := [r10]
private def s11 : List Step := [
  .node 94207 683764 [e38,e40,e41,e42,e55],
  .ref,
  .node 190753 812511 [e41,e42,e55],
  .node 249727 1204360 [e42,e55],
  .node 524287 1876228 [e55,e43],
  .node 579583 2569354 [e43],
  .node 1048573 3228621 [],
  .node 1048573 2205017 [],
  .node 579583 1520268 [],
  .node 524287 1153826 [e55,e43],
  .node 579583 1383317 [e43],
  .node 1048573 1477662 [],
  .node 1048573 1177465 [],
  .node 579583 903264 [],
  .node 249727 885901 [e42,e55],
  .node 524287 1202937 [e55,e43],
  .node 579583 1412315 [e43],
  .node 1048573 1498979 [],
  .node 1048573 1233194 [],
  .node 579583 990611 [],
  .node 524287 873668 [e55],
  .node 579583 972343 [],
  .node 579583 709263 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k11 : check cfg s11 f11 [r11] = true := by decide
private theorem c11 : ¬ Viable cfg r11 :=
  close_chunk cfg r11 s11 f11 k11
    (closed_cons c10 (closed_nil _))
private def r12 : St := ⟨131071,[23,127,283,751,1951,59263,131071],0,⟨140295703801422293388314377517207336115341874954240,70149688485307034490760010322295702155609961903295⟩⟩
private def f12 : List St := []
private def s12 : List Step := [
  .node 131071 681751 [e40,e41,e42,e55],
  .node 190753 784674 [e41,e42,e55,e48],
  .node 249727 1063019 [e42,e55],
  .node 524287 1492338 [e55,e43],
  .node 579583 1828660 [e43],
  .node 1048573 2087493 [],
  .node 1048573 1605587 [],
  .node 579583 1254806 [],
  .node 524287 1045454 [e55,e48],
  .node 579583 1200661 [e48,e43],
  .node 717967 1119003 [e43],
  .node 1048573 1144631 [],
  .node 1048573 1230405 [],
  .node 717967 920320 [],
  .node 579583 844436 [e48],
  .node 717967 717967 [],
  .node 717967 717967 [],
  .node 249727 846895 [e42,e55],
  .node 524287 1094120 [e55,e43],
  .node 579583 1240479 [e43],
  .node 1048573 1273782 [],
  .node 1048573 1100952 [],
  .node 579583 917416 [],
  .node 524287 837288 [e55,e48],
  .node 579583 904303 [e48],
  .node 717967 763050 [],
  .node 717967 717967 [],
  .node 579583 702387 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k12 : check cfg s12 f12 [r12] = true := by decide
private theorem c12 : ¬ Viable cfg r12 :=
  close_chunk cfg r12 s12 f12 k12
    (closed_nil _)
private def r13 : St := ⟨59263,[23,127,283,751,1951,59263],0,⟨1070371275340441081148638744485529602930769920,535203732979126080450748146594560979588238145⟩⟩
private def f13 : List St := [r5,r11,r12]
private def s13 : List Step := [
  .node 59263 492812 [e36,e37,e38,e40,e41],
  .ref,
  .ref,
  .ref,
  .node 190753 523349 [e41],
  .node 249727 528596 [e42],
  .node 524287 662105 [e55],
  .node 579583 686544 [],
  .node 249727 524287 [e42],
  .node 524287 589805 [e55],
  .node 579583 591893 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k13 : check cfg s13 f13 [r13] = true := by decide
private theorem c13 : ¬ Viable cfg r13 :=
  close_chunk cfg r13 s13 f13 k13
    (closed_cons c5 (closed_cons c11 (closed_cons c12 (closed_nil _))))
private def r14 : St := ⟨94207,[127,283,463,751,1951,94207],0,⟨1701497318899707636555935455596867792131850240,850782749316850828696212318752574223445811905⟩⟩
private def f14 : List St := []
private def s14 : List Step := [
  .node 94207 392041 [e38,e40,e41],
  .node 131071 524287 [e40,e41,e42],
  .node 190753 556795 [e41,e42],
  .node 249727 683856 [e42,e55],
  .node 524287 873818 [e55],
  .node 579583 972567 [],
  .node 579583 709382 [],
  .node 524287 676544 [e55],
  .node 579583 699964 [],
  .node 249727 614307 [e42,e55],
  .node 524287 737805 [e55],
  .node 579583 772974 [],
  .node 579583 620503 [],
  .node 524287 609237 [e55],
  .node 579583 614477 [],
  .node 190753 394218 [e41],
  .node 249727 460886 [],
  .node 249727 442473 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k14 : check cfg s14 f14 [r14] = true := by decide
private theorem c14 : ¬ Viable cfg r14 :=
  close_chunk cfg r14 s14 f14 k14
    (closed_nil _)
private def r15 : St := ⟨131071,[23,127,283,463,751,1951,131071],0,⟨2367300617599593233469127590395642145574748160,1183701272046758255416701994875313469713142465⟩⟩
private def f15 : List St := []
private def s15 : List Step := [
  .node 131071 416735 [e39,e40,e41],
  .node 170383 432817 [e40,e41],
  .node 190753 444781 [e41],
  .node 249727 524287 [e42],
  .node 524287 541167 [],
  .node 249727 505882 [],
  .node 190753 423249 [e41],
  .node 249727 491562 [],
  .node 249727 469012 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k15 : check cfg s15 f15 [r15] = true := by decide
private theorem c15 : ¬ Viable cfg r15 :=
  close_chunk cfg r15 s15 f15 k15
    (closed_nil _)
private def r16 : St := ⟨249727,[23,127,283,463,751,249727],0,⟨4510354985289849998533464774279197095719075840,2255282767083647785173278139895380418636112705⟩⟩
private def f16 : List St := []
private def s16 : List Step := [
  .node 249727 301067 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k16 : check cfg s16 f16 [r16] = true := by decide
private theorem c16 : ¬ Viable cfg r16 :=
  close_chunk cfg r16 s16 f16 k16
    (closed_nil _)
private def r17 : St := ⟨1951,[23,127,283,463,751,1951],0,⟨18061070385739084117653866503873002209280,9030992912595145039075783314961459588415⟩⟩
private def f17 : List St := [r13,r14,r15,r16]
private def s17 : List Step := [
  .node 22202 291093 [e35,e36,e37,e38,e39,e40,e41],
  .ref,
  .node 71881 366138 [e37,e38,e39,e41],
  .node 94207 524287 [e38,e41,e42],
  .node 131071 931497 [e41,e42],
  .node 249727 1351638 [e42],
  .node 524287 2008389 [e43],
  .node 1048573 2326708 [],
  .node 524287 1275611 [e43],
  .node 1048573 1323368 [],
  .node 249727 605783 [e42],
  .node 524287 787846 [],
  .node 524287 598902 [],
  .node 131071 524287 [e39,e41,e42],
  .node 170383 567271 [e41,e42],
  .node 249727 734006 [e42],
  .node 524287 1019455 [],
  .node 524287 723928 [],
  .node 249727 615606 [e42],
  .node 524287 765390 [],
  .node 524287 609674 [],
  .node 170383 373083 [e41],
  .node 249727 446621 [],
  .node 249727 414436 [],
  .ref,
  .ref,
  .node 170383 271319 [e40,e41],
  .node 190753 210517 [],
  .node 249727 279370 [],
  .node 190753 260254 [e41],
  .node 249727 263964 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k17 : check cfg s17 f17 [r17] = true := by decide
private theorem c17 : ¬ Viable cfg r17 :=
  close_chunk cfg r17 s17 f17 k17
    (closed_cons c13 (closed_cons c14 (closed_cons c15 (closed_cons c16 (closed_nil _)))))
private def r18 : St := ⟨31231,[23,127,283,463,6007,8191,31231],0,⟨14222742110538356146682518563097018010613086945280,7113096166877480513170227582530672450523369695255⟩⟩
private def f18 : List St := []
private def s18 : List Step := [
  .node 31231 64268 [e35],
  .node 59263 65186 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k18 : check cfg s18 f18 [r18] = true := by decide
private theorem c18 : ¬ Viable cfg r18 :=
  close_chunk cfg r18 s18 f18 k18
    (closed_nil _)
private def r19 : St := ⟨8191,[23,61,127,283,463,6007,8191],0,⟨455390052207298800803103181451620709868503040,227757553932870561722974851350602684849136105⟩⟩
private def f19 : List St := [r18]
private def s19 : List Step := [
  .node 8191 56032 [e34,e32,e60,e61],
  .node 15493 64755 [e32,e35],
  .node 16381 96566 [e35,e37],
  .node 59263 110473 [e37],
  .node 94207 115457 [],
  .node 94207 97052 [],
  .node 59263 65978 [],
  .node 16381 74148 [e60,e61,e35,e36],
  .node 22447 83181 [e62,e35,e36],
  .node 44893 98371 [e35,e36],
  .node 59263 113328 [e36],
  .node 71881 99312 [],
  .node 71881 83463 [],
  .node 59263 90486 [e36],
  .node 71881 72559 [],
  .node 71881 71881 [],
  .node 31231 89290 [e35,e36],
  .node 59263 97526 [e36,e37],
  .node 71881 84016 [],
  .node 94207 98218 [],
  .node 71881 77538 [],
  .node 59263 77388 [e36],
  .node 71881 71881 [],
  .node 71881 71881 [],
  .node 22447 58449 [e62],
  .node 44893 62206 [e35],
  .node 59263 62988 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k19 : check cfg s19 f19 [r19] = true := by decide
private theorem c19 : ¬ Viable cfg r19 :=
  close_chunk cfg r19 s19 f19 k19
    (closed_cons c18 (closed_nil _))
private def r20 : St := ⟨6007,[23,61,127,283,463,6007],0,⟨55589605982336279394910056329543543685120,27805830049184539338661317464363653381655⟩⟩
private def f20 : List St := [r19]
private def s20 : List Step := [
  .node 6007 32263 [e27,e34,e60,e61],
  .ref,
  .node 15493 32532 [],
  .node 22447 28285 [],
  .node 31231 32478 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k20 : check cfg s20 f20 [r20] = true := by decide
private theorem c20 : ¬ Viable cfg r20 :=
  close_chunk cfg r20 s20 f20 k20
    (closed_cons c19 (closed_nil _))
private def r21 : St := ⟨751,[23,61,127,283,463,751],0,⟨9252597533677809486503005381082480640,4628904619474702736584204671943341665⟩⟩
private def f21 : List St := [r17,r20]
private def s21 : List Step := [
  .node 1793 22288 [e25,e33,e27,e34],
  .ref,
  .ref,
  .node 8191 33628 [e34,e32,e60,e61],
  .node 15493 34113 [e32],
  .node 16381 41275 [],
  .node 16381 39406 [e60,e61],
  .node 22447 37569 [],
  .node 31231 41204 [],
  .node 22447 30560 [],
  .node 31231 34064 [],
  .node 15493 19545 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k21 : check cfg s21 f21 [r21] = true := by decide
private theorem c21 : ¬ Viable cfg r21 :=
  close_chunk cfg r21 s21 f21 k21
    (closed_cons c17 (closed_cons c20 (closed_nil _)))
private def r22 : St := ⟨463,[23,47,61,127,283,463],0,⟨12303986082018363678860379496120320,6163654619806528277741950295530415⟩⟩
private def f22 : List St := [r21]
private def s22 : List Step := [
  .node 529 7385 [e23,e24,e25,e26],
  .ref,
  .node 1471 10088 [e25,e27],
  .node 1951 17723 [e27,e31],
  .node 8191 25226 [e31,e32],
  .node 15607 28114 [e32],
  .node 16381 32536 [],
  .node 16381 27720 [],
  .node 15607 18217 [],
  .node 8191 12694 [e63],
  .node 11467 11467 [],
  .node 1951 8845 [e26,e27,e64],
  .node 2161 11185 [e27],
  .node 8191 15388 [],
  .node 8191 10786 [e64],
  .node 8647 9078 [],
  .node 8647 8647 [],
  .node 2161 8191 [e27],
  .node 8191 8603 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k22 : check cfg s22 f22 [r22] = true := by decide
private theorem c22 : ¬ Viable cfg r22 :=
  close_chunk cfg r22 s22 f22 k22
    (closed_cons c21 (closed_nil _))
private def r23 : St := ⟨2161,[29,127,283,487,2161],0,⟨27977142973599066184404561529436897280,14010093450252114482059552234704702935⟩⟩
private def f23 : List St := []
private def s23 : List Step := [
  .node 2161 7883 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k23 : check cfg s23 f23 [r23] = true := by decide
private theorem c23 : ¬ Viable cfg r23 :=
  close_chunk cfg r23 s23 f23 k23
    (closed_nil _)
private def r24 : St := ⟨487,[23,29,47,127,283,487],0,⟨12940399155226210076042812918333440,6483152915433648534039589187739335⟩⟩
private def f24 : List St := [r23]
private def s24 : List Step := [
  .node 500 6931 [e23,e24,e26],
  .node 1506 18616 [e33,e27,e30,e65],
  .node 6007 25096 [e27,e30,e65],
  .node 8191 39318 [e30,e65,e32],
  .node 14731 41639 [e65,e32],
  .node 15583 53567 [e32],
  .node 16381 73631 [],
  .node 16381 52829 [],
  .node 15583 47961 [e32],
  .node 16381 60644 [],
  .node 16381 47453 [],
  .node 14731 23365 [e65],
  .node 15583 28032 [],
  .node 15583 28587 [],
  .node 8191 26792 [e30,e65,e32],
  .node 14731 25855 [e65,e32],
  .node 15583 30646 [e32],
  .node 16381 36426 [],
  .node 16381 30070 [],
  .node 15583 30442 [e32],
  .node 16381 35236 [],
  .node 16381 29967 [],
  .node 14731 15722 [e65],
  .node 15583 15768 [],
  .node 15583 19370 [],
  .node 1471 9261 [e27],
  .node 8191 11411 [e28],
  .node 10903 10903 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k24 : check cfg s24 f24 [r24] = true := by decide
private theorem c24 : ¬ Viable cfg r24 :=
  close_chunk cfg r24 s24 f24 k24
    (closed_cons c23 (closed_nil _))
private def r25 : St := ⟨283,[23,29,47,61,127,283],0,⟨26517211383660266549268059258880,13312428984463344012401620508705⟩⟩
private def f25 : List St := [r2,r22,r24]
private def s25 : List Step := [
  .node 283 3172 [e18,e21,e22,e23,e24,e25,e26],
  .ref,
  .ref,
  .ref,
  .node 751 4894 [e24,e25],
  .node 1471 6771 [e25,e33],
  .node 1951 8191 [e33,e27],
  .node 6007 8540 [e27],
  .node 8191 10790 [],
  .node 8191 9525 [],
  .node 6007 6948 [],
  .node 1951 6187 [e33],
  .node 6007 6225 [],
  .node 1471 3867 [e25],
  .node 1951 4632 [],
  .node 1951 3626 [e26],
  .node 2161 3275 [],
  .node 2161 2800 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k25 : check cfg s25 f25 [r25] = true := by decide
private theorem c25 : ¬ Viable cfg r25 :=
  close_chunk cfg r25 s25 f25 k25
    (closed_cons c2 (closed_cons c22 (closed_cons c24 (closed_nil _))))
private def r26 : St := ⟨15583,[47,71,127,367,463,15583],0,⟨121247856991707210789236415169242731642880,60659378406451652533378964447298441411035⟩⟩
private def f26 : List St := []
private def s26 : List Step := [
  .node 15583 20174 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k26 : check cfg s26 f26 [r26] = true := by decide
private theorem c26 : ¬ Viable cfg r26 :=
  close_chunk cfg r26 s26 f26 k26
    (closed_nil _)
private def r27 : St := ⟨487,[47,71,127,367,463,487],0,⟨7780278297722485291917121096588984320,3892663698033219054955975386465920645⟩⟩
private def f27 : List St := [r26]
private def s27 : List Step := [
  .node 1554 19229 [e67,e27,e29,e65],
  .node 6673 21088 [e27,e29,e65],
  .node 8191 34080 [e29,e65,e32],
  .node 11743 44951 [e65,e32],
  .node 15583 59176 [e32],
  .node 16381 84662 [e35],
  .node 59263 92600 [],
  .node 16381 58278 [],
  .node 15583 41675 [e32],
  .node 16381 52888 [],
  .node 16381 41228 [],
  .node 11743 25704 [e65],
  .node 15583 30688 [],
  .node 15583 23132 [],
  .node 8191 27891 [e29,e65,e32],
  .node 11743 33589 [e65,e32],
  .node 15583 39701 [e32,e68],
  .node 16381 48013 [e68],
  .node 36067 42349 [],
  .node 36067 36067 [],
  .node 16381 39352 [e68],
  .node 36067 36067 [],
  .node 15583 31979 [e32],
  .node 16381 37161 [e68],
  .node 36067 36067 [],
  .node 16381 31590 [],
  .node 11743 22040 [e65],
  .node 15583 24358 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k27 : check cfg s27 f27 [r27] = true := by decide
private theorem c27 : ¬ Viable cfg r27 :=
  close_chunk cfg r27 s27 f27 k27
    (closed_cons c26 (closed_nil _))
private def r28 : St := ⟨98435053,[71,127,463,733,15990781,98435053],0,⟨33534986497970708155490095196211467495063524507499071537572489973242286571520,16767588050867234984313134584444611781471066550312445529151742530869653899255⟩⟩
private def f28 : List St := []
private def s28 : List Step := [
  .node 112615990 1509736661 [e89,e78,e79,e97,e98,e95],
  .node 320026935 3200274483 [e95,e82],
  .node 698074240 5584613430 [e96,e82,e99],
  .node 1705320317 13642678913 [e82,e99],
  .node 8282341063 82826841846 [],
  .node 5560385503 19677706250 [],
  .node 2147483647 10342907718 [e99],
  .node 5560385503 12706440663 [],
  .node 5560385503 5592736393 [],
  .node 2147483647 4512854835 [e91,e92],
  .node 4061658373 4061658373 [],
  .node 4261412863 4566746433 [],
  .node 275138739 2751391184 [e98,e82],
  .node 562482106 4499869519 [e82],
  .node 2147483647 7620975131 [],
  .node 2147483647 3699316029 [],
  .node 384303103 2147483647 [e98,e95,e82],
  .node 538591231 2261972506 [e82],
  .node 2147483647 2865659886 [],
  .node 590938111 2180838963 [e96,e82],
  .node 1181876221 2674312345 [e82],
  .node 2147483647 3561308823 [],
  .node 2147483647 2736675406 [],
  .node 2147483647 2244545765 [],
  .node 385534543 1494041182 [],
  .node 538591231 1641575086 [],
  .node 590938111 1598419110 [e96],
  .node 1181876221 1752864943 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k28 : check cfg s28 f28 [r28] = true := by decide
private theorem c28 : ¬ Viable cfg r28 :=
  close_chunk cfg r28 s28 f28 k28
    (closed_nil _)
private def r29 : St := ⟨49217527,[71,127,463,733,15990781,49217527],0,⟨340681344046102805566501697618934282243229373425233977497208362106880,170341636844216815571919635015024696349491136559985857163623841710835⟩⟩
private def f29 : List St := [r28]
private def s29 : List Step := [
  .node 52524549 662712896 [e87,e89,e78,e79,e97,e98,e95],
  .ref,
  .node 173762047 809559797 [e95],
  .node 590938111 669049757 [],
  .node 190650367 777472875 [e98],
  .node 538591231 655824163 [],
  .node 384303103 773930115 [e98,e95],
  .node 538591231 652899775 [],
  .node 590938111 630337247 [],
  .node 385534543 464403974 [],
  .node 538591231 555787235 [],
  .node 590938111 590938111 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k29 : check cfg s29 f29 [r29] = true := by decide
private theorem c29 : ¬ Viable cfg r29 :=
  close_chunk cfg r29 s29 f29 k29
    (closed_cons c28 (closed_nil _))
private def r30 : St := ⟨173762047,[71,127,6152191,15990781,173762047],0,⟨1202772476846936114178288986268118635702174437938561863755141040046080,601389653474091333065113805894870886000448728295911349462984856465435⟩⟩
private def f30 : List St := []
private def s30 : List Step := [
  .node 173762047 297228047 [e90],
  .node 196870111 355375899 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k30 : check cfg s30 f30 [r30] = true := by decide
private theorem c30 : ¬ Viable cfg r30 :=
  close_chunk cfg r30 s30 f30 k30
    (closed_nil _)
private def r31 : St := ⟨190650367,[71,463,6152191,15990781,190650367],0,⟨1319672609585839192230174524890289993383811262360236342953804856033280,659840052096291992004348233711956085747543663630405915824548935019035⟩⟩
private def f31 : List St := []
private def s31 : List Step := [
  .node 190650367 286379644 [e90],
  .node 196870111 337534438 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k31 : check cfg s31 f31 [r31] = true := by decide
private theorem c31 : ¬ Viable cfg r31 :=
  close_chunk cfg r31 s31 f31 k31
    (closed_nil _)
private def r32 : St := ⟨15990781,[71,127,463,733,6152191,15990781],0,⟨6921951546329242817040744054007228527268362064531846814760960,3460995446687453751423139058064105828590110522212663329541605⟩⟩
private def f32 : List St := [r29,r30,r31]
private def s32 : List Step := [
  .node 25408645 312293807 [e83,e84,e54,e89,e78,e90],
  .node 103631771 1147022769 [e78,e90,e79],
  .node 227048429 2147483647 [e82],
  .node 2147483647 2303471341 [],
  .node 218815549 2188157895 [e79,e82],
  .node 508143924 5081452169 [e82,e91,e92,e93],
  .node 2147483647 7987857956 [e91,e92,e93],
  .node 4061658373 7921808666 [e93],
  .node 4308729727 9765736793 [],
  .node 4261412863 9466588220 [e93],
  .node 4308729727 11588278050 [],
  .node 4308729727 9447382225 [],
  .node 4061658373 4066330866 [],
  .node 4261412863 5338267780 [e93],
  .node 4308729727 5800242311 [],
  .node 4308729727 5319971502 [],
  .node 2147483647 2748210436 [],
  .node 384303103 1635026181 [],
  .node 61211892 649124429 [e90,e94,e95],
  .node 196870111 968440866 [e94,e95],
  .node 347524087 1342574307 [e95],
  .node 590938111 1389817190 [e96],
  .node 1181876221 1476404062 [],
  .node 590938111 864375642 [],
  .node 347524087 798220383 [e95],
  .node 590938111 638373837 [],
  .node 590938111 590938111 [],
  .ref,
  .ref,
  .ref,
  .node 196870111 353777282 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k32 : check cfg s32 f32 [r32] = true := by decide
private theorem c32 : ¬ Viable cfg r32 :=
  close_chunk cfg r32 s32 f32 k32
    (closed_cons c29 (closed_cons c30 (closed_cons c31 (closed_nil _))))
private def r33 : St := ⟨7995391,[71,127,463,733,6152191,7995391],0,⟨432871359657660445689319262435522448324813762362081280,216436923667921770138878085946152713153291920026461705⟩⟩
private def f33 : List St := [r32]
private def s33 : List Step := [
  .node 9814244 118857324 [e88,e83,e84,e54],
  .ref,
  .node 33661951 140342499 [e54,e100],
  .node 49217527 196323688 [e100,e87,e78],
  .node 67323901 277140950 [e87,e78,e101],
  .node 98435053 385746811 [e78,e101,e79],
  .node 190650367 386874579 [e101],
  .node 255852511 466507388 [],
  .node 255852511 441824516 [e79],
  .node 384303103 465025769 [],
  .node 384303103 386109435 [],
  .node 190650367 234445377 [],
  .node 255852511 283028357 [],
  .node 98435053 245234446 [e78],
  .node 190650367 198105462 [],
  .node 190650367 190650367 [],
  .node 67323901 177302803 [],
  .node 43440511 128301523 [e54],
  .node 49217527 173540512 [e87],
  .node 98435053 210683997 [],
  .node 49217527 148803214 [e87],
  .node 98435053 165767505 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k33 : check cfg s33 f33 [r33] = true := by decide
private theorem c33 : ¬ Viable cfg r33 :=
  close_chunk cfg r33 s33 f33 k33
    (closed_cons c32 (closed_nil _))
private def r34 : St := ⟨9233407,[61,463,733,6152191,9233407],0,⟨499897675465307919925793005812129343819780442522910720,249950278360852464607760632459601798673585530390667785⟩⟩
private def f34 : List St := []
private def s34 : List Step := [
  .node 9233407 84939356 [e85,e84,e54],
  .node 31981567 115656349 [e84,e54],
  .node 43440511 126097329 [e54],
  .node 49217527 185506851 [e87],
  .node 98435053 242673467 [],
  .node 49217527 151182827 [e87],
  .node 98435053 174569146 [e89],
  .node 173762047 173762047 [],
  .node 43440511 83692419 [e54],
  .node 49217527 107536851 [e87],
  .node 98435053 110956722 [],
  .node 49217527 102655608 [e87],
  .node 98435053 103767911 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k34 : check cfg s34 f34 [r34] = true := by decide
private theorem c34 : ¬ Viable cfg r34 :=
  close_chunk cfg r34 s34 f34 k34
    (closed_nil _)
private def r35 : St := ⟨33661951,[61,127,733,6152191,33661951],0,⟨1822461604255413912800331981819022725894160195969351680,911236125800517185244371078799420974994614785021354505⟩⟩
private def f35 : List St := []
private def s35 : List Step := [
  .node 33661951 48013682 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k35 : check cfg s35 f35 [r35] = true := by decide
private theorem c35 : ¬ Viable cfg r35 :=
  close_chunk cfg r35 s35 f35 k35
    (closed_nil _)
private def r36 : St := ⟨43440511,[61,71,127,6152191,43440511],0,⟨2351873866054961968455357997664337426197921520502702080,1175943811053457673659412656642157005631797411548807305⟩⟩
private def f36 : List St := []
private def s36 : List Step := [
  .node 43440511 44446059 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k36 : check cfg s36 f36 [r36] = true := by decide
private theorem c36 : ¬ Viable cfg r36 :=
  close_chunk cfg r36 s36 f36 k36
    (closed_nil _)
private def r37 : St := ⟨49217527,[61,71,127,463,733,49217527],0,⟨2664642116902957778706353622168828532116383342285291520,1332328854764310933098584665185616526539527611943458385⟩⟩
private def f37 : List St := []
private def s37 : List Step := [
  .node 49217527 53938158 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k37 : check cfg s37 f37 [r37] = true := by decide
private theorem c37 : ¬ Viable cfg r37 :=
  close_chunk cfg r37 s37 f37 k37
    (closed_nil _)
private def r38 : St := ⟨6152191,[61,71,127,463,733,6152191],0,⟨54140104657490270106746393727227188901408931840,27070211283966196292198603663804898741448907255⟩⟩
private def f38 : List St := [r33,r34,r35,r36,r37]
private def s38 : List Step := [
  .node 6152191 53089491 [e72,e73,e74,e75,e85,e83,e84,e54],
  .node 11419813 92340609 [e54,e86],
  .node 49217527 120631250 [e86,e87],
  .node 57389767 163622275 [e87],
  .node 98435053 206536276 [],
  .node 98435053 130435231 [],
  .node 57389767 115588457 [],
  .ref,
  .node 9775915 78925914 [e102,e54,e103],
  .node 25027578 204998926 [e54,e78,e90],
  .node 50921792 427655869 [e87,e78,e79],
  .node 105496642 935930079 [e78,e79],
  .node 236196052 1816836569 [],
  .node 384303103 1345547692 [],
  .node 190650367 445718006 [],
  .node 384303103 444365306 [],
  .node 190650367 190650367 [],
  .node 196870111 207859786 [],
  .node 49217527 98713134 [e103,e87],
  .node 64168087 120301301 [e87],
  .node 98435053 132917221 [],
  .node 98435053 98806177 [],
  .node 64168087 85478929 [],
  .ref,
  .node 31981567 61163048 [e83,e84,e54],
  .node 33661951 57646219 [e54],
  .node 49217527 63044529 [],
  .node 43440511 51082333 [e54],
  .node 49217527 52068752 [],
  .node 49217527 64880509 [],
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k38 : check cfg s38 f38 [r38] = true := by decide
private theorem c38 : ¬ Viable cfg r38 :=
  close_chunk cfg r38 s38 f38 k38
    (closed_cons c33 (closed_cons c34 (closed_cons c35 (closed_cons c36 (closed_cons c37 (closed_nil _))))))
private def r39 : St := ⟨7995391,[71,127,463,733,751,7995391],0,⟨70360508849148473534200373206090194897170595840,35180462321134335741344520341802247874503883255⟩⟩
private def f39 : List St := []
private def s39 : List Step := [
  .node 7995391 45539917 [e75,e88,e83,e84],
  .node 9233407 64431864 [e88,e84],
  .node 15990781 107913654 [e84],
  .node 43440511 114865468 [],
  .node 43440511 54963811 [],
  .node 15990781 59710684 [e83,e84],
  .node 33661951 56515216 [],
  .node 43440511 51636527 [],
  .node 33661951 39198234 [],
  .node 43440511 43440511 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k39 : check cfg s39 f39 [r39] = true := by decide
private theorem c39 : ¬ Viable cfg r39 :=
  close_chunk cfg r39 s39 f39 k39
    (closed_nil _)
private def r40 : St := ⟨751,[61,71,127,463,733,751],0,⟨8800132482453452380346126019348419051520,4400092793602506211559199586587103479305⟩⟩
private def f40 : List St := [r38,r39]
private def s40 : List Step := [
  .node 2567337 30881899 [e69,e70,e71,e46,e72,e73,e74,e75,e76],
  .node 33314985 343817544 [e77,e78],
  .node 70129109 600236208 [e79,e80],
  .node 384303103 738565087 [e80],
  .node 507707383 884082541 [],
  .node 507707383 639058667 [],
  .node 190650367 322671084 [],
  .node 8858084 89317704 [e75],
  .node 217920294 2147483647 [e79,e81,e82],
  .node 503341939 4026745657 [e81,e82],
  .node 1574961151 5918124096 [e82],
  .node 2147483647 11285173503 [],
  .node 2147483647 6574385497 [],
  .node 1574961151 2147483647 [e82],
  .node 2147483647 2512948425 [],
  .node 2147483647 2187282717 [],
  .node 5863807 45863253 [e75,e83,e84],
  .node 9233407 72901506 [e84],
  .node 43440511 62797180 [],
  .node 33661951 37825007 [],
  .node 43440511 43440511 [],
  .ref,
  .node 7173721 32105372 [],
  .ref,
  .node 8021011 30313986 [e102],
  .node 16042021 39688780 [],
  .node 9233407 35679274 [e85],
  .node 31981567 36741280 [],
  .node 11635993 26434317 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k40 : check cfg s40 f40 [r40] = true := by decide
private theorem c40 : ¬ Viable cfg r40 :=
  close_chunk cfg r40 s40 f40 k40
    (closed_cons c38 (closed_cons c39 (closed_nil _)))
private def r41 : St := ⟨733,[47,61,71,127,463,733],0,⟨11702303833049803697268784600197365760,5858978420243017591956324349649938055⟩⟩
private def f41 : List St := [r40]
private def s41 : List Step := [
  .node 750 9146 [e23,e25,e67,e27],
  .ref,
  .node 1951 15008 [e67,e27],
  .node 6673 15391 [e27],
  .node 8191 22742 [e31,e32],
  .node 15607 25031 [e32],
  .node 16381 28839 [],
  .node 16381 24658 [],
  .node 8191 20664 [e31,e32],
  .node 15607 21844 [e32],
  .node 16381 23405 [],
  .node 16381 21606 [],
  .node 6673 8191 [e27],
  .node 8191 10415 [],
  .node 8191 11237 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k41 : check cfg s41 f41 [r41] = true := by decide
private theorem c41 : ¬ Viable cfg r41 :=
  close_chunk cfg r41 s41 f41 k41
    (closed_cons c40 (closed_nil _))
private def r42 : St := ⟨751,[61,71,127,367,463,751],0,⟨11989281311244485531806711198022369280,6002855107233978460517325493297549085⟩⟩
private def f42 : List St := []
private def s42 : List Step := [
  .node 751 8924 [e25,e33,e27],
  .node 1951 14419 [e33,e27,e29],
  .node 6007 18024 [e27,e29,e31],
  .node 8191 25750 [e29,e31,e32],
  .node 11743 30532 [e31,e32],
  .node 15607 35492 [e32],
  .node 16381 41990 [e68],
  .node 36067 36067 [],
  .node 16381 35221 [],
  .node 15607 28878 [e32],
  .node 16381 33447 [],
  .node 16381 28463 [],
  .node 11743 20183 [e31],
  .node 15607 21780 [],
  .node 15607 18600 [],
  .node 8191 19714 [e29,e31,e32],
  .node 11743 22229 [e31,e32],
  .node 15607 24152 [e32],
  .node 16381 26684 [],
  .node 16381 23862 [],
  .node 15607 20618 [e32],
  .node 16381 21743 [],
  .node 16381 20406 [],
  .node 11743 15107 [],
  .node 6007 9884 [e27],
  .node 8191 12847 [e29],
  .node 11743 13094 [],
  .node 8191 10904 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k42 : check cfg s42 f42 [r42] = true := by decide
private theorem c42 : ¬ Viable cfg r42 :=
  close_chunk cfg r42 s42 f42 k42
    (closed_nil _)
private def r43 : St := ⟨463,[47,61,71,127,367,463],0,⟨15943193233037879696551477656944640,7993149277275603808944507980422835⟩⟩
private def f43 : List St := [r27,r41,r42]
private def s43 : List Step := [
  .node 463 4935 [e22,e66,e23,e25],
  .ref,
  .ref,
  .ref,
  .node 1951 6254 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k43 : check cfg s43 f43 [r43] = true := by decide
private theorem c43 : ¬ Viable cfg r43 :=
  close_chunk cfg r43 s43 f43 k43
    (closed_cons c27 (closed_cons c41 (closed_cons c42 (closed_nil _))))
private def r44 : St := ⟨6152191,[15583,36067,85027,524287,6152191],0,⟨1426769492000127378065148550806694666378168435372012826837165015040,713389399329488175259656179626699810325524298831180272559055238055⟩⟩
private def f44 : List St := []
private def s44 : List Step := [
  .node 6152191 11198534 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k44 : check cfg s44 f44 [r44] = true := by decide
private theorem c44 : ¬ Viable cfg r44 :=
  close_chunk cfg r44 s44 f44 k44
    (closed_nil _)
private def r45 : St := ⟨524287,[751,15583,36067,85027,524287],0,⟨231912380497898534061542382098395932113004346316241890181120,115956965466366075965400973348633000881397261370978286038105⟩⟩
private def f45 : List St := [r44]
private def s45 : List Step := [
  .node 961170 9620318 [e43,e108,e46],
  .node 11531181 116563629 [e109,e110,e111],
  .node 30704333 316081958 [e110,e112,e113],
  .node 104187864 1153839157 [e113,e114],
  .node 353486743 3534873693 [e81,e115,e82],
  .node 1574961151 4557845468 [e115,e82],
  .node 2147477503 5785843446 [e82],
  .node 2147483647 9503481198 [],
  .node 2147483647 6943006784 [],
  .node 2147477503 4215784611 [e82],
  .node 2147483647 6323672476 [],
  .node 2147483647 5077658328 [],
  .node 348270583 1725509840 [e81],
  .node 1574961151 1767754228 [],
  .node 127710553 336033394 [e113],
  .node 147730423 469536714 [],
  .node 147730423 402118720 [],
  .node 43533823 159186471 [e111],
  .node 54172633 180343042 [],
  .node 54172633 118816795 [],
  .node 1994623 18583253 [e46,e51,e109],
  .node 6152191 26625826 [e51,e109],
  .node 16777183 31205426 [e109],
  .node 18466303 38194508 [],
  .node 18466303 29932299 [],
  .node 16777183 19097209 [e109],
  .node 18466303 19317201 [],
  .node 18466303 18612723 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k45 : check cfg s45 f45 [r45] = true := by decide
private theorem c45 : ¬ Viable cfg r45 :=
  close_chunk cfg r45 s45 f45 k45
    (closed_cons c44 (closed_nil _))
private def r46 : St := ⟨85027,[751,15583,36067,85027],0,⟨442337761874959056971630825230399955965050404198154240,221170781397147127366120032250719550325293706254357415⟩⟩
private def f46 : List St := [r45]
private def s46 : List Step := [
  .node 339241 2714793 [e42,e108],
  .ref,
  .node 1994623 3086227 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k46 : check cfg s46 f46 [r46] = true := by decide
private theorem c46 : ¬ Viable cfg r46 :=
  close_chunk cfg r46 s46 f46 k46
    (closed_cons c45 (closed_nil _))
private def r47 : St := ⟨348463,[733,15583,36067,131071,348463],0,⟨237607363920766438035768525178574822669667481696449740144640,118804852716796805564388927149994433646589727029805000033085⟩⟩
private def f47 : List St := []
private def s47 : List Step := [
  .node 348463 2376113 [e42,e108],
  .node 524287 5214664 [e43,e108,e116,e49],
  .node 1048573 8905206 [e108,e116,e49],
  .node 1994623 14181404 [e116,e49],
  .node 2787703 24617387 [e49,e109],
  .node 4194271 48185049 [e109,e52],
  .node 18466303 61574075 [e52],
  .node 33554167 72689978 [],
  .node 33554167 52788614 [],
  .node 18466303 26374441 [],
  .node 4194271 19744697 [e109],
  .node 18466303 20021914 [],
  .node 2787703 12135823 [e49],
  .node 4194271 15991734 [],
  .node 4194271 10819526 [],
  .node 1994623 6667203 [e116,e49],
  .node 2787703 8326759 [e49],
  .node 4194271 9977413 [],
  .node 4194271 7558497 [],
  .node 2787703 6177654 [e49],
  .node 4194271 6822940 [],
  .node 4194271 5481368 [],
  .node 1994623 2495432 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k47 : check cfg s47 f47 [r47] = true := by decide
private theorem c47 : ¬ Viable cfg r47 :=
  close_chunk cfg r47 s47 f47 k47
    (closed_nil _)
private def r48 : St := ⟨524287,[29,733,751,15583,36067,131071,524287],0,⟨357496583909071795838011985538892501457351762717721891962880,178750225465347100836923224126203159684872104686223140053165⟩⟩
private def f48 : List St := []
private def s48 : List Step := [
  .node 524287 2707436 [e43,e117,e108],
  .node 1048573 3319685 [e117,e108],
  .node 1900543 3791545 [e108],
  .node 1994623 4389052 [e49],
  .node 4194271 4423289 [],
  .node 1994623 3733001 [],
  .node 1900543 2913602 [e108],
  .node 1994623 3209327 [],
  .node 1994623 2878907 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k48 : check cfg s48 f48 [r48] = true := by decide
private theorem c48 : ¬ Viable cfg r48 :=
  close_chunk cfg r48 s48 f48 k48
    (closed_nil _)
private def r49 : St := ⟨131071,[29,733,751,15583,36067,131071],0,⟨681870620554107276607536288335595133700088048396533760,340939648447028251390790204842391971734702757623635795⟩⟩
private def f49 : List St := [r47,r48]
private def s49 : List Step := [
  .node 141257 1695323 [e106,e107,e42],
  .node 340111 2416578 [e42,e108],
  .node 524287 5379400 [e43,e108,e49],
  .node 1048573 9396619 [e108,e49,e46],
  .node 1994623 15469752 [e49,e46],
  .node 4194271 22334437 [e46,e109],
  .node 6152191 32021931 [e109],
  .node 18466303 37430930 [e52],
  .node 33554167 38316324 [],
  .node 18466303 23311028 [],
  .node 6152191 19570633 [e109],
  .node 18466303 19807541 [],
  .node 4194271 11553629 [e46],
  .node 6152191 13697208 [],
  .node 6152191 10504559 [],
  .node 1994623 6938887 [e49,e46],
  .node 4194271 7983757 [e46],
  .node 6152191 8577241 [],
  .node 6152191 7121003 [],
  .node 4194271 5701609 [],
  .node 1994623 2551519 [],
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k49 : check cfg s49 f49 [r49] = true := by decide
private theorem c49 : ¬ Viable cfg r49 :=
  close_chunk cfg r49 s49 f49 k49
    (closed_cons c47 (closed_cons c48 (closed_nil _)))
private def r50 : St := ⟨36067,[29,733,751,15583,36067],0,⟨5202259983475549900875368410763512677765564334080,2601182934798912432122973082088272552545587945645⟩⟩
private def f50 : List St := [r46,r49]
private def s50 : List Step := [
  .node 67986 679915 [e104,e38,e106,e107,e42],
  .ref,
  .ref,
  .node 340111 679710 [e42],
  .node 524287 1005934 [],
  .node 348463 669028 [e42],
  .node 524287 997099 [],
  .node 524287 918019 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k50 : check cfg s50 f50 [r50] = true := by decide
private theorem c50 : ¬ Viable cfg r50 :=
  close_chunk cfg r50 s50 f50 k50
    (closed_cons c46 (closed_cons c49 (closed_nil _)))
private def r51 : St := ⟨15583,[29,71,127,733,751,15583],0,⟨144234778293100529579554408638225370904002560,72120856594640874819723655476980967436869935⟩⟩
private def f51 : List St := [r50]
private def s51 : List Step := [
  .node 23565 310729 [e68,e104,e38,e105,e40],
  .ref,
  .node 85027 372329 [e38,e105,e40],
  .node 131071 524287 [e105,e40,e42],
  .node 144271 620662 [e42],
  .node 524287 813199 [],
  .node 190753 561771 [e42],
  .node 524287 714994 [],
  .node 524287 624074 [],
  .node 144271 401474 [],
  .node 190753 366453 [],
  .node 131071 451767 [e105,e40,e106,e107],
  .node 144271 498794 [e106,e107],
  .node 340111 440102 [],
  .node 348463 436716 [],
  .node 190753 466073 [e106],
  .node 340111 402686 [],
  .node 340111 398264 [],
  .node 348463 396041 [],
  .node 144271 315582 [],
  .node 190753 284353 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k51 : check cfg s51 f51 [r51] = true := by decide
private theorem c51 : ¬ Viable cfg r51 :=
  close_chunk cfg r51 s51 f51 k51
    (closed_cons c50 (closed_nil _))
private def r52 : St := ⟨751,[29,71,127,487,733,751],0,⟨9255311748787251641398511847935406243840,4628175357417754913670259608354037568945⟩⟩
private def f52 : List St := [r51]
private def s52 : List Step := [
  .node 9379 131071 [e30,e65,e68,e104,e38],
  .node 25823 286471 [e38],
  .node 131071 439913 [],
  .ref,
  .node 36067 133220 [e104,e38],
  .node 85027 131071 [e38],
  .node 131071 165368 [],
  .node 131071 167211 [],
  .node 85027 124983 [],
  .node 131071 137095 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k52 : check cfg s52 f52 [r52] = true := by decide
private theorem c52 : ¬ Viable cfg r52 :=
  close_chunk cfg r52 s52 f52 k52
    (closed_cons c51 (closed_nil _))
private def r53 : St := ⟨733,[29,47,71,127,487,733],0,⟨12307595410621345267817170010552401920,6162683565136824119401144618314297695⟩⟩
private def f53 : List St := [r52]
private def s53 : List Step := [
  .node 733 8461 [e23,e67,e27],
  .ref,
  .node 6673 8191 [e27],
  .node 8191 9150 [],
  .node 8191 10221 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k53 : check cfg s53 f53 [r53] = true := by decide
private theorem c53 : ¬ Viable cfg r53 :=
  close_chunk cfg r53 s53 f53 k53
    (closed_cons c52 (closed_nil _))
private def r54 : St := ⟨487,[29,47,71,127,367,487],0,⟨16767841158884666577407588570234880,8407480989272611349796923080919915⟩⟩
private def f54 : List St := [r53]
private def s54 : List Step := [
  .node 487 4729 [e66,e23],
  .ref,
  .node 751 8270 [e33,e27],
  .node 6007 8945 [e27],
  .node 8191 11445 [],
  .node 8191 9944 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k54 : check cfg s54 f54 [r54] = true := by decide
private theorem c54 : ¬ Viable cfg r54 :=
  close_chunk cfg r54 s54 f54 k54
    (closed_cons c53 (closed_nil _))
private def r55 : St := ⟨367,[29,47,61,71,127,367],0,⟨34360330243616120035671288053760,17263821333208647535517295854045⟩⟩
private def f55 : List St := [r43,r54]
private def s55 : List Step := [
  .node 367 2615 [e21,e22,e66,e23,e25],
  .ref,
  .ref,
  .node 733 3720 [e23,e25],
  .node 751 6333 [e25,e33],
  .node 1951 8191 [e33,e27],
  .node 6007 8191 [e27],
  .node 8191 9530 [],
  .node 8191 8681 [],
  .node 6007 6403 [],
  .node 1951 4423 [],
  .node 751 3683 [e25],
  .node 1951 4370 [],
  .node 1951 2806 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k55 : check cfg s55 f55 [r55] = true := by decide
private theorem c55 : ¬ Viable cfg r55 :=
  close_chunk cfg r55 s55 f55 k55
    (closed_cons c43 (closed_cons c54 (closed_nil _)))
private def r56 : St := ⟨751,[23,29,61,71,127,751],0,⟨70214587889128593116371762544640,35327329213187177926903240289885⟩⟩
private def f56 : List St := []
private def s56 : List Step := [
  .node 751 2007 [e24,e25],
  .node 1471 2164 [e25],
  .node 1951 2225 [],
  .node 1951 2018 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k56 : check cfg s56 f56 [r56] = true := by decide
private theorem c56 : ¬ Viable cfg r56 :=
  close_chunk cfg r56 s56 f56 k56
    (closed_nil _)
private def r57 : St := ⟨127,[23,29,47,61,71,127],0,⟨93370462618522065314324152320,47040385104110756227567563635⟩⟩
private def f57 : List St := [r25,r55,r56]
private def s57 : List Step := [
  .node 131 1641 [e20,e18,e21,e22,e23,e24],
  .ref,
  .ref,
  .node 463 2329 [e22,e23,e24,e25,e26],
  .node 487 3869 [e23,e24,e26],
  .node 751 6778 [e24,e33],
  .node 1471 8989 [e33,e27],
  .node 6007 9980 [e27],
  .node 8191 12983 [],
  .node 8191 11002 [],
  .node 6007 6957 [],
  .node 1471 4955 [],
  .node 2161 3677 [],
  .node 751 3140 [e24,e25],
  .node 1471 3819 [e25],
  .node 1951 4563 [],
  .node 1951 3575 [],
  .node 1471 2636 [e25],
  .node 1951 2890 [],
  .node 1951 2422 [e26],
  .node 2161 2161 [],
  .node 2161 2161 [],
  .node 487 2282 [e23,e24,e26],
  .node 751 3055 [e24],
  .node 1471 3694 [],
  .node 1471 2564 [],
  .node 2161 2161 [],
  .ref,
  .node 1471 1680 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k57 : check cfg s57 f57 [r57] = true := by decide
private theorem c57 : ¬ Viable cfg r57 :=
  close_chunk cfg r57 s57 f57 k57
    (closed_cons c25 (closed_cons c55 (closed_cons c56 (closed_nil _))))
private def r58 : St := ⟨367,[29,47,61,71,367],0,⟨268440080028250937778681937920,135935601048886988468640124835⟩⟩
private def f58 : List St := []
private def s58 : List Step := [
  .node 367 804 [e21,e22,e66,e23],
  .node 463 973 [e22,e66,e23],
  .node 487 1216 [e66,e23],
  .node 733 1455 [e23],
  .node 751 1808 [],
  .node 751 1438 [],
  .node 733 1060 [e23],
  .node 751 1228 [],
  .node 751 1051 [],
  .node 487 960 [e66,e23],
  .node 733 1045 [e23],
  .node 751 1202 [],
  .node 751 1036 [],
  .node 733 824 [e23],
  .node 751 852 [],
  .node 751 818 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k58 : check cfg s58 f58 [r58] = true := by decide
private theorem c58 : ¬ Viable cfg r58 :=
  close_chunk cfg r58 s58 f58 k58
    (closed_nil _)
private def r59 : St := ⟨463,[23,47,61,71,463],0,⟨338467926992142486764425052160,171493687426797481365069149315⟩⟩
private def f59 : List St := []
private def s59 : List Step := [
  .node 463 738 [e22],
  .node 487 891 [e23],
  .node 751 963 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k59 : check cfg s59 f59 [r59] = true := by decide
private theorem c59 : ¬ Viable cfg r59 :=
  close_chunk cfg r59 s59 f59 k59
    (closed_nil _)
private def r60 : St := ⟨71,[23,29,47,61,71],0,⟨729456739207203635268157440,370396733103234301004469005⟩⟩
private def f60 : List St := [r57,r58,r59]
private def s60 : List Step := [
  .node 71 659 [e12,e20,e18,e21,e22],
  .ref,
  .node 283 860 [e18,e21,e22,e23],
  .node 367 1123 [e21,e22,e66,e23],
  .node 463 1482 [e22,e66,e23],
  .node 487 2129 [e66,e23],
  .node 733 3000 [e23],
  .node 751 4995 [],
  .node 751 2971 [],
  .node 733 1857 [e23],
  .node 751 2467 [e25],
  .node 1951 2642 [],
  .node 751 1846 [],
  .node 487 1459 [e66,e23],
  .node 733 1821 [e23],
  .node 751 2404 [],
  .node 751 1810 [],
  .node 733 1295 [e23],
  .node 751 1610 [],
  .node 751 1281 [],
  .node 463 1056 [e22,e23],
  .node 487 1348 [e23],
  .node 751 1643 [e24],
  .node 1471 1692 [],
  .node 751 1175 [],
  .node 487 1044 [e23],
  .node 751 1157 [],
  .node 751 892 [],
  .ref,
  .ref,
  .node 487 724 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k60 : check cfg s60 f60 [r60] = true := by decide
private theorem c60 : ¬ Viable cfg r60 :=
  close_chunk cfg r60 s60 f60 k60
    (closed_cons c57 (closed_cons c58 (closed_cons c59 (closed_nil _))))
private def r61 : St := ⟨1048447,[487,1093,11047,131071,190753,524287,1048447],0,⟨8149463739438263408406087306733251653642246902213984201344295213693265478942720,4074761019025204522870022620345362220557345334287309587856821568903435170613655⟩⟩
private def f61 : List St := []
private def s61 : List Step := [
  .node 1048447 9285639 [e43,e131,e49],
  .node 1801933 25269489 [e131,e49,e130],
  .node 12810134 181507345 [e130,e132,e57],
  .node 51667030 651346469 [e57],
  .node 224546165 2694557021 [e133,e115,e82],
  .node 536866807 4631840497 [e115,e82],
  .node 2147477503 5646792644 [e82],
  .node 2147483647 8436586704 [],
  .node 2147483647 6587920622 [],
  .node 2147477503 2839217709 [e82],
  .node 2147483647 3859849835 [],
  .node 2147483647 3407058673 [],
  .node 43039111 222646139 [e57],
  .node 67108351 307724584 [],
  .node 67108351 224969746 [],
  .node 4194271 44358912 [e130,e52,e132],
  .node 17033311 46710984 [e52],
  .node 33554167 50685836 [],
  .node 33554167 46874585 [e132],
  .node 43039111 43039111 [],
  .node 43039111 43039111 [],
  .node 17033311 22903692 [],
  .node 2096893 13581572 [e49],
  .node 4194271 17668111 [e51,e130],
  .node 16777183 17825881 [e130],
  .node 17033311 17033311 [],
  .node 17033311 17033311 [],
  .node 4194271 11029840 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k61 : check cfg s61 f61 [r61] = true := by decide
private theorem c61 : ¬ Viable cfg r61 :=
  close_chunk cfg r61 s61 f61 k61
    (closed_nil _)
private def r62 : St := ⟨524287,[487,1093,8191,11047,131071,190753,524287],0,⟨7772883099055235365422116601618059888179716020454981268831926059941232640,3886473058748038310825461487653035604620305398639425348021236713828581865⟩⟩
private def f62 : List St := [r61]
private def s62 : List Step := [
  .node 524287 5687599 [e129,e43,e49],
  .ref,
  .node 1048573 9284934 [e49],
  .node 4194271 11028844 [],
  .node 4194271 6046391 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k62 : check cfg s62 f62 [r62] = true := by decide
private theorem c62 : ¬ Viable cfg r62 :=
  close_chunk cfg r62 s62 f62 k62
    (closed_cons c61 (closed_nil _))
private def r63 : St := ⟨190753,[487,1093,8191,11047,131071,190753],0,⟨14825597951994391184658272937046165253028327980909311807311870689280,7412873213999275798990746456908211732544017682375159689294673935895⟩⟩
private def f63 : List St := [r62]
private def s63 : List Step := [
  .node 228844 2746720 [e128,e42,e129],
  .node 1803077 21673333 [e49,e130],
  .node 4194271 38064380 [e130,e52],
  .node 17033311 38979232 [e52],
  .node 33554167 40621147 [],
  .node 33554167 39115941 [],
  .node 17033311 18337738 [],
  .ref,
  .node 1048447 3513852 [e131],
  .node 2096893 4062955 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k63 : check cfg s63 f63 [r63] = true := by decide
private theorem c63 : ¬ Viable cfg r63 :=
  close_chunk cfg r63 s63 f63 k63
    (closed_cons c62 (closed_nil _))
private def r64 : St := ⟨131071,[127,487,751,1093,8191,11047,131071],0,⟨77721033121163336992452441034243922816970170905508203273912320,38861109466164494393224465444361093836238579117367274377308215⟩⟩
private def f64 : List St := [r63]
private def s64 : List Step := [
  .node 131071 1456631 [e40,e128,e42,e129],
  .ref,
  .node 262111 2415440 [e134,e42],
  .node 524221 3600403 [e42],
  .node 524287 8076310 [e43,e49,e46],
  .node 1048573 15572898 [e49,e46],
  .node 4194271 20278692 [e46,e130],
  .node 6152191 25540264 [e130],
  .node 17033311 23573563 [],
  .node 17033311 17868084 [],
  .node 6152191 18499628 [e130],
  .node 17033311 17033311 [],
  .node 4194271 9181250 [e46],
  .node 6152191 9875883 [],
  .node 6152191 8454029 [],
  .node 524287 4114492 [e43],
  .node 1048573 5451417 [e49],
  .node 4194271 5695280 [],
  .node 524287 2076880 [e129,e43],
  .node 1048447 2370345 [e43,e131],
  .node 1048573 2760336 [e131],
  .node 2096893 2891006 [],
  .node 2096893 2415342 [],
  .node 1048573 2370304 [],
  .node 1048447 1557707 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k64 : check cfg s64 f64 [r64] = true := by decide
private theorem c64 : ¬ Viable cfg r64 :=
  close_chunk cfg r64 s64 f64 k64
    (closed_cons c63 (closed_nil _))
private def r65 : St := ⟨11047,[127,487,751,1093,8191,11047],0,⟨592964425057703681888217476152373678718339316600862146560,296488998071003459142178402883636302738504925707191326665⟩⟩
private def f65 : List St := [r64]
private def s65 : List Step := [
  .node 57998 696029 [e38,e40,e128,e42],
  .ref,
  .node 190753 833453 [e128,e42],
  .node 262111 1222030 [e134,e42],
  .node 524221 1593496 [e42],
  .node 524287 2747153 [e43],
  .node 1048573 3514442 [],
  .node 524287 1912122 [e43],
  .node 1048573 2254760 [],
  .node 524287 1189187 [e129,e43],
  .node 1048447 1221995 [e43],
  .node 1048573 1274700 [],
  .node 1048573 1221961 [],
  .node 262111 893823 [e134,e42],
  .node 524221 1040552 [e42],
  .node 524287 1456736 [e43],
  .node 1048573 1557799 [],
  .node 524287 1215476 [e43],
  .node 1048573 1248600 [],
  .node 524287 893792 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k65 : check cfg s65 f65 [r65] = true := by decide
private theorem c65 : ¬ Viable cfg r65 :=
  close_chunk cfg r65 s65 f65 k65
    (closed_cons c64 (closed_nil _))
private def r66 : St := ⟨8191,[127,487,751,1093,1381,8191],0,⟨53671653245628501257079786038411810166395665876254720,26838870106907165668704481115564071941568292360567695⟩⟩
private def f66 : List St := [r65]
private def s66 : List Step := [
  .node 9279 131071 [e127,e65,e32,e38],
  .ref,
  .node 22940 301706 [e38,e40,e128],
  .node 131071 435536 [e40,e128],
  .node 190753 446064 [e128],
  .node 262111 518899 [],
  .node 262111 489517 [],
  .node 190753 273140 [e128],
  .node 262111 277026 [],
  .node 262111 311106 [],
  .node 21405 279722 [e38,e40],
  .node 131071 396935 [e40],
  .node 190753 399628 [],
  .node 190753 246799 [],
  .node 131071 135309 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k66 : check cfg s66 f66 [r66] = true := by decide
private theorem c66 : ¬ Viable cfg r66 :=
  close_chunk cfg r66 s66 f66 k66
    (closed_cons c65 (closed_nil _))
private def r67 : St := ⟨1381,[127,487,751,1093,1381],0,⟨6551715484085510407358372319142066670702595932160,3276629240252370366097482739050674147426235180145⟩⟩
private def f67 : List St := [r66]
private def s67 : List Step := [
  .node 4350 47446 [e33,e27,e127,e65],
  .node 15777 167888 [e38],
  .node 131071 225711 [],
  .ref,
  .node 11047 83163 [e65,e135],
  .node 15583 140187 [e135,e38],
  .node 33459 383566 [e38,e40],
  .node 131071 539171 [e40,e42],
  .node 190753 587751 [e42],
  .node 524287 757616 [],
  .node 524287 650700 [],
  .node 190753 384085 [],
  .node 131071 178334 [],
  .node 22093 131071 [e38],
  .node 131071 133364 [],
  .node 15583 68216 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k67 : check cfg s67 f67 [r67] = true := by decide
private theorem c67 : ¬ Viable cfg r67 :=
  close_chunk cfg r67 s67 f67 k67
    (closed_cons c66 (closed_nil _))
private def r68 : St := ⟨1093,[127,487,691,751,1093],0,⟨4740749264895448919940935107917559096022138880,2372649703296430388195135944279995762075478045⟩⟩
private def f68 : List St := [r67]
private def s68 : List Step := [
  .node 1093 10699 [e125,e126,e33,e27],
  .ref,
  .node 5527 13267 [e33,e27],
  .node 6007 17028 [e27,e65],
  .node 8191 25797 [e65,e32],
  .node 15583 29689 [e32],
  .node 16381 35299 [],
  .node 16381 29148 [],
  .node 15583 17433 [],
  .node 8191 18998 [e65,e32],
  .node 15583 19869 [e32],
  .node 16381 20987 [],
  .node 16381 19625 [],
  .node 6007 13018 [e27],
  .node 8191 18573 [e65,e32],
  .node 15583 19314 [e32],
  .node 16381 20220 [],
  .node 16381 19084 [],
  .node 8191 14483 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k68 : check cfg s68 f68 [r68] = true := by decide
private theorem c68 : ¬ Viable cfg r68 :=
  close_chunk cfg r68 s68 f68 k68
    (closed_cons c67 (closed_nil _))
private def r69 : St := ⟨751,[127,487,547,691,751],0,⟨4333408834456534661737600647091004658155520,2170768255531958269162978906020124210499065⟩⟩
private def f69 : List St := [r68]
private def s69 : List Step := [
  .node 751 6230 [e124,e125,e126,e33],
  .ref,
  .node 1381 8886 [e33,e27],
  .node 6007 10097 [e27],
  .node 8191 13993 [e127],
  .node 11047 14992 [],
  .node 8191 11349 [e127],
  .node 11047 11427 [],
  .node 5527 6435 [e33],
  .node 6007 6592 [],
  .node 6007 6289 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k69 : check cfg s69 f69 [r69] = true := by decide
private theorem c69 : ¬ Viable cfg r69 :=
  close_chunk cfg r69 s69 f69 k69
    (closed_cons c68 (closed_nil _))
private def r70 : St := ⟨691,[47,127,487,547,691],0,⟨5762511747947519496991490222195484917760,2890503669150410478246310127856357137815⟩⟩
private def f70 : List St := [r69]
private def s70 : List Step := [
  .node 691 3406 [e23,e124,e125],
  .ref,
  .node 1093 4947 [e125],
  .node 1381 7708 [],
  .node 1381 4521 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k70 : check cfg s70 f70 [r70] = true := by decide
private theorem c70 : ¬ Viable cfg r70 :=
  close_chunk cfg r70 s70 f70 k70
    (closed_cons c69 (closed_nil _))
private def r71 : St := ⟨547,[47,127,173,487,547],0,⟨8327329115531097539005043673692897280,4183073327279899389647337377505581965⟩⟩
private def f71 : List St := [r70]
private def s71 : List Step := [
  .node 547 2282 [e123,e23,e124],
  .ref,
  .node 751 3277 [e124,e136],
  .node 1093 4680 [e136],
  .node 2767 5633 [],
  .node 2767 3436 [],
  .node 1093 2884 [e136],
  .node 2767 2914 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k71 : check cfg s71 f71 [r71] = true := by decide
private theorem c71 : ¬ Viable cfg r71 :=
  close_chunk cfg r71 s71 f71 k71
    (closed_cons c70 (closed_nil _))
private def r72 : St := ⟨487,[47,127,137,173,487],0,⟨15195856050239229085775627141775360,7647300415502558299172463212990095⟩⟩
private def f72 : List St := [r71]
private def s72 : List Step := [
  .node 487 1610 [e120,e123,e23],
  .ref,
  .node 691 2099 [e23,e125],
  .node 751 2914 [e125],
  .node 1381 3693 [],
  .node 1381 2414 [],
  .node 751 2050 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k72 : check cfg s72 f72 [r72] = true := by decide
private theorem c72 : ¬ Viable cfg r72 :=
  close_chunk cfg r72 s72 f72 k72
    (closed_cons c71 (closed_nil _))
private def r73 : St := ⟨691,[47,61,127,137,691],0,⟨21548222104027759277370356520714240,10850687037191514958374069979827835⟩⟩
private def f73 : List St := []
private def s73 : List Step := [
  .node 691 1467 [e23,e125],
  .node 751 1823 [e125],
  .node 1381 1982 [e25],
  .node 1951 1993 [],
  .node 1381 1491 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k73 : check cfg s73 f73 [r73] = true := by decide
private theorem c73 : ¬ Viable cfg r73 :=
  close_chunk cfg r73 s73 f73 k73
    (closed_nil _)
private def r74 : St := ⟨173,[47,61,127,137,173],0,⟨31139049283277108782327104798720,15702875596514493427458856700185⟩⟩
private def f74 : List St := [r72,r73]
private def s74 : List Step := [
  .node 173 1210 [e22,e120,e123,e23],
  .ref,
  .node 547 1554 [e123,e23,e124],
  .node 691 2005 [e23,e124,e125,e25],
  .node 751 2735 [e124,e125,e25],
  .node 1093 3647 [e125,e25],
  .node 1381 4955 [e25],
  .node 1951 6642 [e33],
  .node 6007 6823 [],
  .node 1951 4485 [],
  .node 1381 3410 [e25],
  .node 1951 4132 [],
  .node 1951 3040 [],
  .node 1093 2455 [e125,e25],
  .node 1381 2986 [e25],
  .node 1951 3443 [],
  .node 1951 2625 [],
  .node 1381 2260 [e25],
  .node 1951 2387 [],
  .node 1951 2019 [],
  .node 751 1959 [e124,e25],
  .node 1093 2387 [e25],
  .node 1951 2529 [],
  .node 1951 1962 [],
  .node 1093 1737 [],
  .ref,
  .node 751 1429 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k74 : check cfg s74 f74 [r74] = true := by decide
private theorem c74 : ¬ Viable cfg r74 :=
  close_chunk cfg r74 s74 f74 k74
    (closed_cons c72 (closed_cons c73 (closed_nil _)))
private def r75 : St := ⟨547,[47,61,127,191,463,547],0,⟨8736869891704758073710209756005662720,4390710182090934739346512045019657095⟩⟩
private def f75 : List St := []
private def s75 : List Step := [
  .node 547 2491 [e23,e124,e25],
  .node 751 3441 [e124,e25],
  .node 1093 4665 [e25],
  .node 1951 5826 [],
  .node 1951 4034 [],
  .node 1093 3074 [e25],
  .node 1951 3475 [],
  .node 1951 2637 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k75 : check cfg s75 f75 [r75] = true := by decide
private theorem c75 : ¬ Viable cfg r75 :=
  close_chunk cfg r75 s75 f75 k75
    (closed_nil _)
private def r76 : St := ⟨463,[47,61,127,137,191,463],0,⟨15943193233037879696551477656944640,8026892471829862411968029332759885⟩⟩
private def f76 : List St := [r75]
private def s76 : List Step := [
  .node 463 1806 [e22,e120,e23],
  .node 487 2612 [e120,e23],
  .node 547 4338 [e23,e124],
  .node 751 8191 [e124,e33,e27],
  .node 1274 15686 [e33,e27,e65],
  .node 6007 20048 [e27,e65],
  .node 8191 29382 [e65,e32],
  .node 15583 33955 [e32],
  .node 16381 39856 [],
  .node 16381 33700 [],
  .node 15583 21267 [],
  .node 8191 21775 [e65,e32],
  .node 15583 23319 [e32],
  .node 16381 25478 [],
  .node 16381 23039 [],
  .node 15583 15706 [],
  .node 6007 8191 [e27],
  .node 8191 9071 [],
  .node 8191 8360 [],
  .node 1093 6481 [],
  .node 751 3678 [],
  .ref,
  .node 751 2258 [e25],
  .node 1951 2332 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k76 : check cfg s76 f76 [r76] = true := by decide
private theorem c76 : ¬ Viable cfg r76 :=
  close_chunk cfg r76 s76 f76 k76
    (closed_cons c75 (closed_nil _))
private def r77 : St := ⟨191,[29,47,61,127,137,191],0,⟨34360330243616120035671288053760,17336700803088255749390992079395⟩⟩
private def f77 : List St := [r76]
private def s77 : List Step := [
  .node 191 1363 [e21,e22,e120,e23],
  .ref,
  .node 487 1777 [e120,e23],
  .node 547 2437 [e23,e124],
  .node 751 3339 [e124],
  .node 1093 4480 [],
  .node 1093 2993 [],
  .node 751 2214 [],
  .node 547 1720 [e23,e124],
  .node 751 2126 [e124,e25],
  .node 1093 2537 [e25],
  .node 1951 2699 [],
  .node 1951 2164 [],
  .node 1093 1943 [],
  .node 751 1606 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k77 : check cfg s77 f77 [r77] = true := by decide
private theorem c77 : ¬ Viable cfg r77 :=
  close_chunk cfg r77 s77 f77 k77
    (closed_cons c76 (closed_nil _))
private def r78 : St := ⟨347,[47,61,127,137,347],0,⟨62278098566554217564654209597440,31496519260060862539469498699215⟩⟩
private def f78 : List St := []
private def s78 : List Step := [
  .node 347 897 [e22,e120,e23],
  .node 487 1099 [e120,e23],
  .node 547 1375 [e23,e124],
  .node 751 1684 [e124],
  .node 1093 1947 [],
  .node 1093 1471 [],
  .node 751 1243 [],
  .node 547 1068 [e23],
  .node 751 1201 [e124],
  .node 1093 1243 [],
  .node 751 943 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k78 : check cfg s78 f78 [r78] = true := by decide
private theorem c78 : ¬ Viable cfg r78 :=
  close_chunk cfg r78 s78 f78 k78
    (closed_nil _)
private def r79 : St := ⟨751,[61,127,137,383,463,751],0,⟨23978562622488971063613422396044738560,12087953729580307932678534979422638755⟩⟩
private def f79 : List St := []
private def s79 : List Step := [
  .node 751 1513 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k79 : check cfg s79 f79 [r79] = true := by decide
private theorem c79 : ¬ Viable cfg r79 :=
  close_chunk cfg r79 s79 f79 k79
    (closed_nil _)
private def r80 : St := ⟨463,[47,61,127,137,383,463],0,⟨31886386466075759393102955313889280,16095810558695483265883535258885005⟩⟩
private def f80 : List St := [r79]
private def s80 : List Step := [
  .node 463 1296 [e22,e120,e23],
  .node 487 1665 [e120,e23,e138],
  .node 547 2230 [e23,e124,e138],
  .node 751 2963 [e124,e138],
  .node 1093 3827 [e138],
  .node 1531 4834 [e139],
  .node 3061 5467 [],
  .node 1531 3532 [e139],
  .node 3061 3645 [],
  .node 1093 2687 [e138],
  .node 1531 3147 [e139],
  .node 3061 3165 [],
  .node 1531 2454 [],
  .node 751 2042 [e138],
  .node 1531 2188 [],
  .node 1531 1694 [],
  .node 547 1614 [e23,e124,e138],
  .node 751 1966 [e124,e138,e25],
  .node 1093 2313 [e138,e25],
  .node 1531 2577 [e25],
  .node 1951 2802 [],
  .node 1951 2403 [],
  .node 1531 2085 [e25],
  .node 1951 2122 [],
  .node 1951 1970 [],
  .node 1093 1785 [e138],
  .node 1531 1862 [],
  .node 1531 1632 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k80 : check cfg s80 f80 [r80] = true := by decide
private theorem c80 : ¬ Viable cfg r80 :=
  close_chunk cfg r80 s80 f80 k80
    (closed_cons c79 (closed_nil _))
private def r81 : St := ⟨383,[29,47,61,127,137,383],0,⟨68720660487232240071342576107520,34764169673208387183333769457635⟩⟩
private def f81 : List St := [r80]
private def s81 : List Step := [
  .node 383 1051 [e21,e22,e120,e23],
  .ref,
  .node 487 1281 [e120,e23],
  .node 547 1591 [e23,e124,e138],
  .node 751 1933 [e124,e138],
  .node 1093 2267 [e138],
  .node 1531 2508 [],
  .node 1531 2040 [],
  .node 1093 1751 [e138],
  .node 1531 1817 [],
  .node 1531 1604 [],
  .node 751 1492 [],
  .node 547 1251 [e23,e124],
  .node 751 1443 [e124],
  .node 1093 1555 [e138],
  .node 1531 1561 [],
  .node 1093 1288 [],
  .node 751 1142 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k81 : check cfg s81 f81 [r81] = true := by decide
private theorem c81 : ¬ Viable cfg r81 :=
  close_chunk cfg r81 s81 f81 k81
    (closed_cons c80 (closed_nil _))
private def r82 : St := ⟨547,[47,61,127,463,547],1,⟨45504530685962281633907342479196160,22988011424559867745269696570783545⟩⟩
private def f82 : List St := []
private def s82 : List Step := [
  .node 547 1195 [e119,e23,e121,e124],
  .node 563 1209 [e124],
  .node 1093 1243 [],
  .node 751 1355 [e121,e124],
  .node 761 1263 [e124],
  .node 1093 1370 [],
  .node 1093 1442 [],
  .node 761 1075 [],
  .node 1093 1218 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k82 : check cfg s82 f82 [r82] = true := by decide
private theorem c82 : ¬ Viable cfg r82 :=
  close_chunk cfg r82 s82 f82 k82
    (closed_nil _)
private def r83 : St := ⟨463,[47,61,127,137,463],1,⟨83037464755405623419538946129920,42025615035758441947476593365235⟩⟩
private def f83 : List St := [r82]
private def s83 : List Step := [
  .node 463 1011 [e22,e120,e119,e23,e121,e122],
  .node 487 1222 [e120,e119,e23,e121,e122],
  .node 547 1502 [e119,e23,e121,e124],
  .node 563 1609 [e124],
  .node 1093 1825 [],
  .node 751 1802 [e121,e124,e140],
  .node 761 1871 [e124],
  .node 1093 2257 [],
  .node 1093 2071 [e140],
  .node 1523 1707 [],
  .node 1523 1523 [],
  .node 761 1492 [e124],
  .node 1093 1651 [],
  .node 1093 1623 [e140],
  .node 1523 1523 [],
  .node 563 1243 [],
  .node 751 1398 [e121,e122],
  .node 761 1326 [],
  .node 821 1272 [],
  .node 761 1113 [],
  .node 821 1084 [],
  .ref,
  .node 563 962 [],
  .node 751 1086 [e121,e122],
  .node 761 906 [],
  .node 821 868 [],
  .node 761 848 [],
  .node 821 825 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k83 : check cfg s83 f83 [r83] = true := by decide
private theorem c83 : ¬ Viable cfg r83 :=
  close_chunk cfg r83 s83 f83 k83
    (closed_cons c82 (closed_nil _))
private def r84 : St := ⟨487,[29,47,127,137,487],1,⟨87332506035857638423997857136640,44204048644523458376719440537515⟩⟩
private def f84 : List St := []
private def s84 : List Step := [
  .node 487 1002 [e120,e119,e23,e121,e122],
  .node 547 1182 [e119,e23,e121,e124],
  .node 563 1194 [e124],
  .node 1093 1223 [],
  .node 751 1336 [e121,e124],
  .node 761 1236 [e124],
  .node 1093 1322 [],
  .node 1093 1415 [],
  .node 761 1054 [],
  .node 1093 1202 [],
  .node 563 942 [],
  .node 751 1074 [e121,e122],
  .node 761 864 [],
  .node 821 830 [],
  .node 761 823 [],
  .node 821 821 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k84 : check cfg s84 f84 [r84] = true := by decide
private theorem c84 : ¬ Viable cfg r84 :=
  close_chunk cfg r84 s84 f84 k84
    (closed_nil _)
private def r85 : St := ⟨547,[29,47,61,127,547],1,⟨98070109236987675935145134653440,49650132666435999449826558468215⟩⟩
private def f85 : List St := []
private def s85 : List Step := [
  .node 547 964 [e119,e23,e121],
  .node 563 880 [],
  .node 751 1038 [e121],
  .node 761 788 [],
  .node 761 775 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k85 : check cfg s85 f85 [r85] = true := by decide
private theorem c85 : ¬ Viable cfg r85 :=
  close_chunk cfg r85 s85 f85 k85
    (closed_nil _)
private def r86 : St := ⟨751,[29,61,127,137,751],1,⟨134577960120829803473045878210560,68166818340938639098390759432595⟩⟩
private def f86 : List St := []
private def s86 : List Step := [
  .node 751 880 [e121,e122],
  .node 761 761 [],
  .node 821 821 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k86 : check cfg s86 f86 [r86] = true := by decide
private theorem c86 : ¬ Viable cfg r86 :=
  close_chunk cfg r86 s86 f86 k86
    (closed_nil _)
private def r87 : St := ⟨137,[29,47,61,127,137],1,⟨178960053352167291852454625280,90768067031875684551785298845⟩⟩
private def f87 : List St := [r74,r77,r78,r81,r83,r84,r85,r86]
private def s87 : List Step := [
  .node 137 855 [e14,e15,e16,e17,e19,e21,e22,e120,e119,e23,e121,e122],
  .ref,
  .ref,
  .node 281 955 [e21,e22,e120],
  .node 463 1202 [e22,e120,e137],
  .node 487 1596 [e120,e137],
  .node 547 2254 [e124,e137],
  .node 1093 2840 [e137],
  .node 1123 3800 [],
  .node 1123 2820 [],
  .node 1123 1785 [],
  .node 547 1541 [e124,e137],
  .node 1093 1717 [e137],
  .node 1123 2086 [e25],
  .node 1951 2161 [],
  .node 1123 1699 [],
  .node 1123 1224 [],
  .node 487 1187 [e120,e137],
  .node 547 1516 [e124,e137],
  .node 1093 1679 [e137],
  .node 1123 2011 [],
  .node 1123 1662 [],
  .node 1123 1205 [],
  .node 547 1156 [e124,e137],
  .node 1093 1173 [e137],
  .node 1123 1192 [],
  .node 1123 1165 [],
  .ref,
  .ref,
  .ref,
  .ref,
  .ref,
  .node 563 764 [],
  .ref,
  .node 761 761 [],
  .node 821 821 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k87 : check cfg s87 f87 [r87] = true := by decide
private theorem c87 : ¬ Viable cfg r87 :=
  close_chunk cfg r87 s87 f87 k87
    (closed_cons c74 (closed_cons c77 (closed_cons c78 (closed_cons c81 (closed_cons c83 (closed_cons c84 (closed_cons c85 (closed_cons c86 (closed_nil _)))))))))
private def r88 : St := ⟨5527,[127,191,487,733,751,5527],0,⟨16427942010456554632224443777686797204282157301760,8226184375539367454637340063198491069797792789545⟩⟩
private def f88 : List St := []
private def s88 : List Step := [
  .node 5527 8191 [e33,e27],
  .node 6007 8446 [e27],
  .node 8191 11312 [],
  .node 8191 9652 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k88 : check cfg s88 f88 [r88] = true := by decide
private theorem c88 : ¬ Viable cfg r88 :=
  close_chunk cfg r88 s88 f88 k88
    (closed_nil _)
private def r89 : St := ⟨6007,[127,191,487,691,733,6007],0,⟨17854391389077963138640459156357141389892764303360,8940598795705623358061606976593692031169774070345⟩⟩
private def f89 : List St := []
private def s89 : List Step := [
  .node 6007 8191 [e27],
  .node 8191 9390 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k89 : check cfg s89 f89 [r89] = true := by decide
private theorem c89 : ¬ Viable cfg r89 :=
  close_chunk cfg r89 s89 f89 k89
    (closed_nil _)
private def r90 : St := ⟨751,[127,191,487,691,733,751],0,⟨2971769538794601055033365372229883720022097920,1488363375346366465467222736240002002858294335⟩⟩
private def f90 : List St := [r88,r89]
private def s90 : List Step := [
  .node 751 8191 [e125,e126,e33,e27],
  .node 1381 13069 [e33,e27,e127],
  .node 6007 15964 [e27,e127,e65],
  .node 8191 22236 [e127,e65,e32],
  .node 11047 25969 [e65,e32,e135],
  .node 15583 29215 [e32,e135],
  .node 16381 33826 [e135],
  .node 22093 37112 [],
  .node 22093 31218 [],
  .node 16381 28777 [e135],
  .node 22093 30630 [],
  .node 22093 26752 [],
  .node 15583 23939 [e32],
  .node 16381 26373 [],
  .node 16381 23644 [],
  .node 11047 17524 [e65],
  .node 15583 18087 [],
  .node 15583 16042 [],
  .node 8191 17586 [e127,e65,e32],
  .node 11047 19511 [e65,e32],
  .node 15583 20547 [e32],
  .node 16381 21943 [],
  .node 16381 20287 [],
  .node 15583 17971 [e32],
  .node 16381 18327 [],
  .node 16381 17804 [],
  .node 11047 13566 [],
  .ref,
  .ref,
  .node 8191 8584 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k90 : check cfg s90 f90 [r90] = true := by decide
private theorem c90 : ¬ Viable cfg r90 :=
  close_chunk cfg r90 s90 f90 k90
    (closed_cons c88 (closed_cons c89 (closed_nil _)))
private def r91 : St := ⟨733,[47,127,191,487,691,733],0,⟨3951821195205586509352879484348249627688960,1981842044402618462672733337203731029105585⟩⟩
private def f91 : List St := [r90]
private def s91 : List Step := [
  .node 733 4398 [e23,e125],
  .ref,
  .node 1381 5986 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k91 : check cfg s91 f91 [r91] = true := by decide
private theorem c91 : ¬ Viable cfg r91 :=
  close_chunk cfg r91 s91 f91 k91
    (closed_cons c90 (closed_nil _))
private def r92 : St := ⟨691,[47,127,191,367,487,691],0,⟨5383952582023959822006647798839577149440,2703740851845318502964165535066481622245⟩⟩
private def f92 : List St := [r91]
private def s92 : List Step := [
  .node 691 2932 [e66,e23,e125],
  .ref,
  .node 751 4346 [e125],
  .node 1381 5890 [],
  .node 1381 3562 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k92 : check cfg s92 f92 [r92] = true := by decide
private theorem c92 : ¬ Viable cfg r92 :=
  close_chunk cfg r92 s92 f92 k92
    (closed_cons c91 (closed_nil _))
private def r93 : St := ⟨487,[47,127,173,191,367,487],0,⟨7780278297722485291917121096588984320,3912794286317392913117460976941362695⟩⟩
private def f93 : List St := [r92]
private def s93 : List Step := [
  .node 487 2166 [e123,e66,e23],
  .ref,
  .node 733 2874 [e23,e136],
  .node 751 4219 [e136],
  .node 2767 4714 [],
  .node 2767 2897 [],
  .node 751 2852 [e136],
  .node 2767 2869 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k93 : check cfg s93 f93 [r93] = true := by decide
private theorem c93 : ¬ Viable cfg r93 :=
  close_chunk cfg r93 s93 f93 k93
    (closed_cons c92 (closed_nil _))
private def r94 : St := ⟨367,[47,61,127,173,191,367],0,⟨15943193233037879696551477656944640,8034485187510047049522507139509985⟩⟩
private def f94 : List St := [r93]
private def s94 : List Step := [
  .node 367 1581 [e22,e123,e66,e23],
  .ref,
  .node 691 1953 [e66,e23,e125,e25],
  .node 733 2510 [e23,e125,e25],
  .node 751 3479 [e125,e25],
  .node 1381 4403 [e25],
  .node 1951 5422 [],
  .node 1951 4086 [],
  .node 1381 2958 [e25],
  .node 1951 3299 [],
  .node 1951 2663 [],
  .node 751 2493 [e125,e25],
  .node 1381 2935 [e25],
  .node 1951 3264 [],
  .node 1951 2640 [],
  .node 1381 2129 [e25],
  .node 1951 2179 [],
  .node 1951 1953 [],
  .node 733 1927 [e23],
  .node 751 2451 [e25],
  .node 1951 2583 [],
  .node 751 1917 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k94 : check cfg s94 f94 [r94] = true := by decide
private theorem c94 : ¬ Viable cfg r94 :=
  close_chunk cfg r94 s94 f94 k94
    (closed_cons c93 (closed_nil _))
private def r95 : St := ⟨191,[23,47,61,127,173,191],0,⟨43323894654994238305846406676480,21892330211199038282077676129455⟩⟩
private def f95 : List St := [r94]
private def s95 : List Step := [
  .node 191 1163 [e18,e22,e123,e23],
  .ref,
  .node 487 1452 [e123,e23],
  .node 691 1761 [e23,e125,e24],
  .node 751 2188 [e125,e24],
  .node 1381 2478 [e24],
  .node 1471 2942 [],
  .node 1471 2425 [],
  .node 1381 1864 [e24],
  .node 1471 1997 [],
  .node 1471 1833 [],
  .node 751 1732 [e24],
  .node 1471 1795 [],
  .node 691 1348 [e23],
  .node 751 1592 [e125,e24],
  .node 1381 1643 [e24],
  .node 1471 1692 [],
  .node 1471 1619 [],
  .node 751 1307 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k95 : check cfg s95 f95 [r95] = true := by decide
private theorem c95 : ¬ Viable cfg r95 :=
  close_chunk cfg r95 s95 f95 k95
    (closed_cons c94 (closed_nil _))
private def r96 : St := ⟨691,[47,61,127,367,383,691],0,⟨22065379434524425500027245077211381760,11132725698063332365430785769595476755⟩⟩
private def f96 : List St := []
private def s96 : List Step := [
  .node 691 1368 [e66,e23],
  .node 733 1622 [e23,e125,e138],
  .node 751 1979 [e125,e138,e25],
  .node 1381 2166 [e138,e25],
  .node 1531 2417 [e25],
  .node 1951 2627 [],
  .node 1951 2228 [],
  .node 1531 2102 [e25],
  .node 1951 2143 [],
  .node 1951 1984 [],
  .node 1381 1681 [e138],
  .node 1531 1724 [],
  .node 1531 1642 [],
  .node 751 1615 [e125,e138],
  .node 1381 1672 [e138],
  .node 1531 1712 [],
  .node 1531 1633 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k96 : check cfg s96 f96 [r96] = true := by decide
private theorem c96 : ¬ Viable cfg r96 :=
  close_chunk cfg r96 s96 f96 k96
    (closed_nil _)
private def r97 : St := ⟨733,[47,61,127,173,383,733],0,⟨23404607666099607394537569200394731520,11809389199248079050449733674549181565⟩⟩
private def f97 : List St := []
private def s97 : List Step := [
  .node 733 1337 [e23],
  .node 751 1597 [e138],
  .node 1531 1612 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k97 : check cfg s97 f97 [r97] = true := by decide
private theorem c97 : ¬ Viable cfg r97 :=
  close_chunk cfg r97 s97 f97 k97
    (closed_nil _)
private def r98 : St := ⟨383,[47,61,127,173,367,383],0,⟨31886386466075759393102955313889280,16111035742493968690927331070326305⟩⟩
private def f98 : List St := [r96,r97]
private def s98 : List Step := [
  .node 383 1176 [e22,e123,e66,e23],
  .node 487 1471 [e123,e66,e23],
  .node 691 1789 [e66,e23,e125,e138],
  .node 733 2245 [e23,e125,e138],
  .node 751 2990 [e125,e138],
  .node 1381 3649 [e138],
  .node 1531 4553 [e139],
  .node 3061 5045 [],
  .node 1531 3572 [e139],
  .node 3061 3695 [],
  .node 1381 2567 [e138],
  .node 1531 3018 [],
  .node 1531 2477 [],
  .node 751 2232 [e125,e138],
  .node 1381 2546 [e138],
  .node 1531 2989 [],
  .node 1531 2457 [],
  .node 1381 1901 [e138],
  .node 1531 2024 [],
  .node 1531 1851 [],
  .node 733 1767 [e23,e138],
  .node 751 2198 [e138],
  .node 1531 2408 [],
  .node 1531 1823 [],
  .node 751 1759 [e138],
  .node 1531 1813 [],
  .ref,
  .ref,
  .node 751 1326 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k98 : check cfg s98 f98 [r98] = true := by decide
private theorem c98 : ¬ Viable cfg r98 :=
  close_chunk cfg r98 s98 f98 k98
    (closed_cons c96 (closed_cons c97 (closed_nil _)))
private def r99 : St := ⟨751,[127,173,367,487,751],1,⟨30472756666079734060008724294973521920,15384861303792471611262896302005043895⟩⟩
private def f99 : List St := []
private def s99 : List Step := [
  .node 751 1235 [e121],
  .node 761 1097 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k99 : check cfg s99 f99 [r99] = true := by decide
private theorem c99 : ¬ Viable cfg r99 :=
  close_chunk cfg r99 s99 f99 k99
    (closed_nil _)
private def r100 : St := ⟨761,[47,173,367,487,761],0,⟨30877979494086113502296074352087531520,15589719643390240873729779075666895345⟩⟩
private def f100 : List St := []
private def s100 : List Step := [
  .node 761 983 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k100 : check cfg s100 f100 [r100] = true := by decide
private theorem c100 : ¬ Viable cfg r100 :=
  close_chunk cfg r100 s100 f100 k100
    (closed_nil _)
private def r101 : St := ⟨487,[47,127,173,367,487],1,⟨40522282800637944228735005711400960,20485833959776926246688277366185145⟩⟩
private def f101 : List St := [r99,r100]
private def s101 : List Step := [
  .node 487 1115 [e119,e123,e66,e23,e121],
  .node 563 1109 [e123,e66],
  .node 691 1313 [e66],
  .node 733 1619 [e125],
  .node 1381 1692 [],
  .node 733 1278 [],
  .node 691 1271 [e66,e23,e121],
  .node 733 1509 [e23,e121,e125],
  .node 751 1812 [e121,e125,e140],
  .node 761 1884 [e125],
  .node 1381 2073 [],
  .node 1381 1933 [e140],
  .node 1523 1555 [],
  .node 1523 1523 [],
  .node 761 1503 [e125],
  .node 1381 1541 [],
  .node 1381 1537 [e140],
  .node 1523 1523 [],
  .node 751 1503 [e121,e125],
  .node 761 1491 [e125],
  .node 1381 1532 [],
  .node 1381 1530 [e140],
  .node 1523 1523 [],
  .node 761 1145 [],
  .node 733 1245 [e23,e121],
  .node 751 1485 [e121],
  .node 761 1459 [],
  .node 761 1110 [],
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k101 : check cfg s101 f101 [r101] = true := by decide
private theorem c101 : ¬ Viable cfg r101 :=
  close_chunk cfg r101 s101 f101 k101
    (closed_cons c99 (closed_cons c100 (closed_nil _)))
private def r102 : St := ⟨367,[47,61,127,173,367],1,⟨83037464755405623419538946129920,42065367473874591882316791306335⟩⟩
private def f102 : List St := [r98,r101]
private def s102 : List Step := [
  .node 367 936 [e19,e22,e119,e123,e66,e23,e121],
  .ref,
  .ref,
  .node 563 864 [e123,e66],
  .node 691 942 [e66],
  .node 733 1100 [],
  .node 733 918 [],
  .node 691 1008 [e66,e23,e121],
  .node 733 1112 [e23,e121],
  .node 751 1325 [e121],
  .node 761 1054 [],
  .node 761 877 [],
  .node 751 1102 [e121],
  .node 761 864 [],
  .node 761 823 [],
  .node 733 991 [e23,e121],
  .node 751 1078 [e121],
  .node 761 834 [],
  .node 761 804 [],
  .node 751 985 [e121],
  .node 761 797 [],
  .node 761 785 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k102 : check cfg s102 f102 [r102] = true := by decide
private theorem c102 : ¬ Viable cfg r102 :=
  close_chunk cfg r102 s102 f102 k102
    (closed_cons c98 (closed_cons c101 (closed_nil _)))
private def r103 : St := ⟨383,[23,47,61,127,173,383],0,⟨86647789309988476611692813352960,43899279952299642209611256322415⟩⟩
private def f103 : List St := []
private def s103 : List Step := [
  .node 383 928 [e22,e123,e23],
  .node 487 1103 [e123,e23],
  .node 691 1253 [e23],
  .node 751 1478 [e125,e24],
  .node 1381 1504 [e24],
  .node 1471 1512 [],
  .node 1471 1480 [],
  .node 751 1217 [],
  .node 691 996 [e23],
  .node 751 1085 [],
  .node 751 974 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k103 : check cfg s103 f103 [r103] = true := by decide
private theorem c103 : ¬ Viable cfg r103 :=
  close_chunk cfg r103 s103 f103 k103
    (closed_nil _)
private def r104 : St := ⟨487,[23,47,127,173,487],1,⟨110114898914777022360692950302720,55819711062062469337025278926935⟩⟩
private def f104 : List St := []
private def s104 : List Step := [
  .node 487 875 [e119,e123,e23,e121],
  .node 563 762 [e123],
  .node 691 803 [],
  .node 691 937 [e23,e121],
  .node 751 1009 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 912 [e121],
  .node 761 761 [],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k104 : check cfg s104 f104 [r104] = true := by decide
private theorem c104 : ¬ Viable cfg r104 :=
  close_chunk cfg r104 s104 f104 k104
    (closed_nil _)
private def r105 : St := ⟨691,[23,47,61,127,691],1,⟨156146536985708400560654757396480,79202095161981861010029707881955⟩⟩
private def f105 : List St := []
private def s105 : List Step := [
  .node 691 791 [e23,e121],
  .node 751 802 [e121],
  .node 761 761 [],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k105 : check cfg s105 f105 [r105] = true := by decide
private theorem c105 : ¬ Viable cfg r105 :=
  close_chunk cfg r105 s105 f105 k105
    (closed_nil _)
private def r106 : St := ⟨751,[23,61,127,173,751],1,⟨169685254065394100031231759482880,86079266956075799737383951692255⟩⟩
private def f106 : List St := []
private def s106 : List Step := [
  .node 751 777 [e121],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k106 : check cfg s106 f106 [r106] = true := by decide
private theorem c106 : ¬ Viable cfg r106 :=
  close_chunk cfg r106 s106 f106 k106
    (closed_nil _)
private def r107 : St := ⟨761,[23,47,61,173,761],0,⟨171941706912008383276327926497280,87225462255091456191942992327305⟩⟩
private def f107 : List St := []
private def s107 : List Step := [
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k107 : check cfg s107 f107 [r107] = true := by decide
private theorem c107 : ¬ Viable cfg r107 :=
  close_chunk cfg r107 s107 f107 k107
    (closed_nil _)
private def r108 : St := ⟨173,[23,47,61,127,173],1,⟨225645284661428324509616701440,114619529901565645455904063505⟩⟩
private def f108 : List St := [r95,r102,r103,r104,r105,r106,r107]
private def s108 : List Step := [
  .node 173 772 [e15,e16,e18,e19,e22,e119,e123,e23,e121],
  .ref,
  .node 281 834 [e18,e22,e123],
  .node 367 1080 [e22,e123,e66],
  .node 487 1387 [e123,e66,e137],
  .node 691 1735 [e66,e137,e125],
  .node 733 2273 [e137,e125],
  .node 1123 2850 [e125],
  .node 1381 3591 [],
  .node 1381 2712 [],
  .node 1123 2009 [e125],
  .node 1381 2337 [],
  .node 1381 1854 [],
  .node 733 1711 [e137],
  .node 1123 1968 [],
  .node 1123 1474 [],
  .node 691 1256 [e66,e137],
  .node 733 1550 [e137,e125],
  .node 1123 1713 [e125],
  .node 1381 1863 [],
  .node 1381 1599 [],
  .node 1123 1309 [],
  .node 733 1225 [e137],
  .node 1123 1263 [],
  .node 487 1007 [e123],
  .node 691 1137 [e137],
  .node 1123 1142 [],
  .node 691 880 [],
  .ref,
  .ref,
  .ref,
  .node 563 667 [],
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k108 : check cfg s108 f108 [r108] = true := by decide
private theorem c108 : ¬ Viable cfg r108 :=
  close_chunk cfg r108 s108 f108 k108
    (closed_cons c95 (closed_cons c102 (closed_cons c103 (closed_cons c104 (closed_cons c105 (closed_cons c106 (closed_cons c107 (closed_nil _))))))))
private def r109 : St := ⟨347,[23,47,61,127,191,347],0,⟨86647789309988476611692813352960,43911205683734487190063315704745⟩⟩
private def f109 : List St := []
private def s109 : List Step := [
  .node 347 909 [e18,e22,e23],
  .node 367 1145 [e22,e66,e23],
  .node 487 1424 [e66,e23],
  .node 733 1699 [e23],
  .node 751 2094 [],
  .node 751 1691 [],
  .node 733 1290 [e23],
  .node 751 1542 [],
  .node 751 1280 [],
  .node 487 1076 [e23],
  .node 751 1178 [],
  .node 751 949 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k109 : check cfg s109 f109 [r109] = true := by decide
private theorem c109 : ¬ Viable cfg r109 :=
  close_chunk cfg r109 s109 f109 k109
    (closed_nil _)
private def r110 : St := ⟨487,[29,47,127,191,367,383,487],0,⟨17170269346697898575265370695920517120,8662428969130413212277384706176542845⟩⟩
private def f110 : List St := []
private def s110 : List Step := [
  .node 487 1610 [e66,e23,e138],
  .node 733 1909 [e23,e138],
  .node 751 2333 [e138],
  .node 1531 2556 [],
  .node 1531 1991 [],
  .node 751 1901 [e138],
  .node 1531 1981 [],
  .node 1531 1624 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k110 : check cfg s110 f110 [r110] = true := by decide
private theorem c110 : ¬ Viable cfg r110 :=
  close_chunk cfg r110 s110 f110 k110
    (closed_nil _)
private def r111 : St := ⟨383,[29,47,61,127,191,367,383],0,⟨35184978169462906916527398967050240,17787328478707213988249249910013435⟩⟩
private def f111 : List St := [r110]
private def s111 : List Step := [
  .node 383 1302 [e21,e22,e66,e23],
  .node 463 1630 [e22,e66,e23,e138],
  .node 487 2141 [e66,e23,e138],
  .node 733 2706 [e23,e138],
  .node 751 3643 [e138],
  .node 1531 4389 [e139],
  .node 3061 4731 [],
  .node 1531 3097 [e139],
  .node 3061 3103 [],
  .node 751 2689 [e138],
  .node 1531 3074 [e139],
  .node 3061 3077 [],
  .node 1531 2294 [],
  .node 733 1937 [e23,e138],
  .node 751 2375 [e138,e25],
  .node 1531 2615 [e25],
  .node 1951 2807 [],
  .node 1951 2464 [],
  .node 1531 2027 [e25],
  .node 1951 2043 [],
  .node 751 1929 [e138],
  .node 1531 2016 [e25],
  .node 1951 2030 [],
  .node 1531 1648 [],
  .ref,
  .node 733 1492 [e23],
  .node 751 1738 [e138],
  .node 1531 1779 [],
  .node 751 1484 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k111 : check cfg s111 f111 [r111] = true := by decide
private theorem c111 : ¬ Viable cfg r111 :=
  close_chunk cfg r111 s111 f111 k111
    (closed_cons c110 (closed_nil _))
private def r112 : St := ⟨487,[29,47,127,191,367,487],1,⟨44714243090359110873086902853959680,22617308013395334757904398710643715⟩⟩
private def f112 : List St := []
private def s112 : List Step := [
  .node 487 1238 [e119,e66,e23,e121],
  .node 563 1259 [e66],
  .node 733 1469 [],
  .node 733 1399 [e23,e121],
  .node 751 1626 [e121,e140],
  .node 761 1645 [],
  .node 1523 1523 [],
  .node 761 1345 [],
  .node 751 1389 [e121],
  .node 761 1331 [],
  .node 761 1152 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k112 : check cfg s112 f112 [r112] = true := by decide
private theorem c112 : ¬ Viable cfg r112 :=
  close_chunk cfg r112 s112 f112 k112
    (closed_nil _)
private def r113 : St := ⟨733,[29,47,61,127,191,733],1,⟨67254619730171285616487267817226240,34042067297369158886127154527519185⟩⟩
private def f113 : List St := []
private def s113 : List Step := [
  .node 733 1129 [e23,e121],
  .node 751 1256 [e121],
  .node 761 1125 [],
  .node 761 1000 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k113 : check cfg s113 f113 [r113] = true := by decide
private theorem c113 : ¬ Viable cfg r113 :=
  close_chunk cfg r113 s113 f113 k113
    (closed_nil _)
private def r114 : St := ⟨751,[29,61,127,191,367,751],1,⟨68903915581864859378199489643806720,34878025293757487480875161050705195⟩⟩
private def f114 : List St := []
private def s114 : List Step := [
  .node 751 1122 [e121],
  .node 761 992 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k114 : check cfg s114 f114 [r114] = true := by decide
private theorem c114 : ¬ Viable cfg r114 :=
  close_chunk cfg r114 s114 f114 k114
    (closed_nil _)
private def r115 : St := ⟨761,[29,47,61,191,367,761],0,⟨69820191055027955912484057325240320,35342446402862114477957386896919645⟩⟩
private def f115 : List St := []
private def s115 : List Step := [
  .node 761 932 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k115 : check cfg s115 f115 [r115] = true := by decide
private theorem c115 : ¬ Viable cfg r115 :=
  close_chunk cfg r115 s115 f115 k115
    (closed_nil _)
private def r116 : St := ⟨367,[29,47,61,127,191,367],1,⟨91627547316309653428456768143360,46442110910462699708222584621445⟩⟩
private def f116 : List St := [r111,r112,r113,r114,r115]
private def s116 : List Step := [
  .node 367 1048 [e19,e21,e22,e119,e66,e23,e121],
  .ref,
  .node 463 1250 [e22,e119,e66,e23,e121],
  .node 487 1531 [e119,e66,e23,e121,e140],
  .node 563 1628 [e66],
  .node 733 1997 [],
  .node 733 1799 [e23,e121,e140],
  .node 751 2170 [e121,e140],
  .node 761 2336 [],
  .node 1523 1946 [],
  .node 761 1855 [],
  .node 1523 1546 [],
  .node 751 1791 [e121,e140],
  .node 761 1846 [],
  .node 1523 1538 [],
  .node 761 1532 [],
  .node 1523 1523 [],
  .node 563 1273 [e66],
  .node 733 1489 [],
  .node 733 1417 [e23,e121],
  .node 751 1646 [e121,e140],
  .node 761 1669 [],
  .node 1523 1523 [],
  .node 761 1370 [],
  .node 751 1406 [e121],
  .node 761 1354 [],
  .node 761 1167 [],
  .ref,
  .node 563 1020 [e66],
  .node 733 1129 [],
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k116 : check cfg s116 f116 [r116] = true := by decide
private theorem c116 : ¬ Viable cfg r116 :=
  close_chunk cfg r116 s116 f116 k116
    (closed_cons c111 (closed_cons c112 (closed_cons c113 (closed_cons c114 (closed_cons c115 (closed_nil _))))))
private def r117 : St := ⟨383,[23,29,47,61,127,191,383],0,⟨95611353721366594881867931975680,48466835091845269722749999754805⟩⟩
private def f117 : List St := []
private def s117 : List Step := [
  .node 383 1039 [e21,e22,e23],
  .node 463 1237 [e22,e23],
  .node 487 1512 [e23,e24],
  .node 751 1766 [e24,e138],
  .node 1471 1827 [e138],
  .node 1531 1900 [],
  .node 1531 1812 [],
  .node 1471 1519 [],
  .node 751 1387 [],
  .node 487 1226 [e23],
  .node 751 1371 [],
  .node 751 1110 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k117 : check cfg s117 f117 [r117] = true := by decide
private theorem c117 : ¬ Viable cfg r117 :=
  close_chunk cfg r117 s117 f117 k117
    (closed_nil _)
private def r118 : St := ⟨463,[23,47,61,127,191,463],1,⟨115530385746651302148923751137280,58590455998758119795387075421605⟩⟩
private def f118 : List St := []
private def s118 : List Step := [
  .node 463 1005 [e22,e119,e23,e121],
  .node 487 1179 [e119,e23,e121,e141],
  .node 563 1189 [],
  .node 751 1304 [e121,e141],
  .node 761 1216 [],
  .node 1103 1103 [],
  .node 761 1082 [],
  .node 1103 1103 [],
  .node 563 964 [],
  .node 751 1066 [e121],
  .node 761 927 [],
  .node 761 876 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k118 : check cfg s118 f118 [r118] = true := by decide
private theorem c118 : ¬ Viable cfg r118 :=
  close_chunk cfg r118 s118 f118 k118
    (closed_nil _)
private def r119 : St := ⟨487,[23,29,47,127,191,487],1,⟨121506095354236714329040496885760,61627542270831974817178198121645⟩⟩
private def f119 : List St := []
private def s119 : List Step := [
  .node 487 998 [e119,e23,e121],
  .node 563 950 [],
  .node 751 1056 [e121],
  .node 761 898 [],
  .node 761 856 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k119 : check cfg s119 f119 [r119] = true := by decide
private theorem c119 : ¬ Viable cfg r119 :=
  close_chunk cfg r119 s119 f119 k119
    (closed_nil _)
private def r120 : St := ⟨751,[23,29,61,127,191,751],1,⟨187238901037676248310324700119040,95035491263644380056880547822085⟩⟩
private def f120 : List St := []
private def s120 : List Step := [
  .node 751 894 [e121],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k120 : check cfg s120 f120 [r120] = true := by decide
private theorem c120 : ¬ Viable cfg r120 :=
  close_chunk cfg r120 s120 f120 k120
    (closed_nil _)
private def r121 : St := ⟨191,[23,29,47,61,127,191],1,⟨248987900316058840838197739520,126545261336410625907963445835⟩⟩
private def f121 : List St := [r109,r116,r117,r118,r119,r120]
private def s121 : List Step := [
  .node 191 870 [e16,e17,e18,e19,e21,e22,e119,e23,e121],
  .node 281 958 [e18,e21,e22],
  .node 367 1224 [e21,e22,e66,e137],
  .node 463 1570 [e22,e66,e137],
  .node 487 2146 [e66,e137],
  .node 733 2837 [e137],
  .node 1123 3594 [],
  .node 1123 2552 [],
  .node 733 1910 [e137],
  .node 1123 2222 [e25],
  .node 1951 2291 [],
  .node 1123 1705 [],
  .node 487 1548 [e66,e137],
  .node 733 1879 [e137],
  .node 1123 2171 [],
  .node 1123 1675 [],
  .node 733 1414 [e137],
  .node 1123 1502 [],
  .node 1123 1246 [],
  .node 463 1157 [e22,e137],
  .node 487 1443 [e137],
  .node 1123 1530 [e24],
  .node 1471 1546 [],
  .node 1123 1165 [],
  .node 487 1146 [e137],
  .node 1123 1150 [],
  .ref,
  .ref,
  .ref,
  .ref,
  .ref,
  .node 563 798 [],
  .ref,
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k121 : check cfg s121 f121 [r121] = true := by decide
private theorem c121 : ¬ Viable cfg r121 :=
  close_chunk cfg r121 s121 f121 k121
    (closed_cons c109 (closed_cons c116 (closed_cons c117 (closed_cons c118 (closed_cons c119 (closed_cons c120 (closed_nil _)))))))
private def r122 : St := ⟨487,[29,127,281,367,487],1,⟨65674044538964944094846388566753280,33274678281487377313985005432936565⟩⟩
private def f122 : List St := []
private def s122 : List Step := [
  .node 487 916 [e66,e121],
  .node 733 976 [e121],
  .node 761 761 [],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k122 : check cfg s122 f122 [r122] = true := by decide
private theorem c122 : ¬ Viable cfg r122 :=
  close_chunk cfg r122 s122 f122 k122
    (closed_nil _)
private def r123 : St := ⟨733,[29,61,127,281,733],1,⟨98780222728689075749215674606551040,50082831992464574068071887027397335⟩⟩
private def f123 : List St := []
private def s123 : List Step := [
  .node 733 813 [e121],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k123 : check cfg s123 f123 [r123] = true := by decide
private theorem c123 : ¬ Viable cfg r123 :=
  close_chunk cfg r123 s123 f123 k123
    (closed_nil _)
private def r124 : St := ⟨367,[29,61,127,281,367],1,⟨134577960120829803473045878210560,68325828093403238837751551196995⟩⟩
private def f124 : List St := [r122,r123]
private def s124 : List Step := [
  .node 367 798 [e19,e21,e22,e66,e121],
  .node 383 966 [e21,e22,e66],
  .node 463 1169 [e22,e66,e137],
  .node 487 1462 [e66,e137],
  .node 733 1753 [e137,e138],
  .node 1123 1975 [e138],
  .node 1531 2130 [],
  .node 1531 1806 [],
  .node 1123 1556 [e138],
  .node 1531 1562 [],
  .node 733 1328 [e137],
  .node 1123 1391 [],
  .node 1123 1179 [],
  .node 487 1157 [e66,e137],
  .node 733 1309 [e137],
  .node 1123 1366 [],
  .node 1123 1165 [],
  .node 733 1032 [],
  .node 463 932 [e22,e66,e121],
  .node 487 1109 [e66,e121],
  .node 733 1236 [e121,e137],
  .node 761 1099 [],
  .node 1123 1268 [],
  .node 761 977 [],
  .node 733 986 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .ref,
  .ref,
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k124 : check cfg s124 f124 [r124] = true := by decide
private theorem c124 : ¬ Viable cfg r124 :=
  close_chunk cfg r124 s124 f124 k124
    (closed_cons c122 (closed_cons c123 (closed_nil _)))
private def r125 : St := ⟨281,[23,29,61,127,281],1,⟨365700978589211422481102929920,186173918510635528168260357485⟩⟩
private def f125 : List St := [r124]
private def s125 : List Step := [
  .node 281 676 [e17,e18,e19,e21,e22],
  .node 347 667 [e18,e22],
  .node 367 823 [e22,e66],
  .node 487 990 [e66],
  .node 733 1086 [],
  .node 733 849 [],
  .node 487 743 [],
  .ref,
  .node 383 792 [e21,e22],
  .node 463 924 [e22],
  .node 487 1098 [],
  .node 487 906 [],
  .node 463 744 [e22],
  .node 487 858 [e121],
  .node 761 761 [],
  .node 487 733 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k125 : check cfg s125 f125 [r125] = true := by decide
private theorem c125 : ¬ Viable cfg r125 :=
  close_chunk cfg r125 s125 f125 k125
    (closed_cons c124 (closed_nil _))
private def r126 : St := ⟨383,[23,47,61,127,347,383],0,⟨173295578619976953223385626705920,88052312967907374836619109502185⟩⟩
private def f126 : List St := []
private def s126 : List Step := [
  .node 383 757 [e22,e23],
  .node 487 854 [e23],
  .node 751 884 [],
  .node 751 759 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k126 : check cfg s126 f126 [r126] = true := by decide
private theorem c126 : ¬ Viable cfg r126 :=
  close_chunk cfg r126 s126 f126 k126
    (closed_nil _)
private def r127 : St := ⟨487,[23,47,127,347,487],1,⟨220229797829554044721385900605440,111962079413501022311836831142465⟩⟩
private def f127 : List St := []
private def s127 : List Step := [
  .node 487 698 [e119],
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k127 : check cfg s127 f127 [r127] = true := by decide
private theorem c127 : ¬ Viable cfg r127 :=
  close_chunk cfg r127 s127 f127 k127
    (closed_nil _)
private def r128 : St := ⟨563,[23,61,127,347,563],0,⟨254527881098091150046847639224320,129434601046819457005265166187285⟩⟩
private def f128 : List St := []
private def s128 : List Step := [
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k128 : check cfg s128 f128 [r128] = true := by decide
private theorem c128 : ¬ Viable cfg r128 :=
  close_chunk cfg r128 s128 f128 k128
    (closed_nil _)
private def r129 : St := ⟨347,[23,47,61,127,347],1,⟨451290569322856649019233402880,229901600438400456492478092695⟩⟩
private def f129 : List St := [r126,r127,r128]
private def s129 : List Step := [
  .node 347 643 [e18,e19,e22,e119],
  .node 367 764 [e19,e22,e119,e66,e23,e121],
  .node 383 916 [e22,e66,e23],
  .node 487 1087 [e66,e23],
  .node 733 1203 [e23],
  .node 751 1416 [],
  .node 751 1193 [],
  .node 733 965 [e23],
  .node 751 1039 [],
  .node 751 959 [],
  .node 487 862 [e119,e66,e23,e121],
  .node 563 746 [e66],
  .node 733 753 [],
  .node 733 902 [e23,e121],
  .node 751 967 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 896 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 612 [],
  .node 733 771 [e23,e121],
  .node 751 776 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 767 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k129 : check cfg s129 f129 [r129] = true := by decide
private theorem c129 : ¬ Viable cfg r129 :=
  close_chunk cfg r129 s129 f129 k129
    (closed_cons c126 (closed_cons c127 (closed_cons c128 (closed_nil _))))
private def r130 : St := ⟨487,[29,47,127,367,383,487],1,⟨89428486180718221746173805707919360,45353031251991692210876359718201795⟩⟩
private def f130 : List St := []
private def s130 : List Step := [
  .node 487 1006 [e119,e66,e23,e121],
  .node 563 962 [e66],
  .node 733 1047 [],
  .node 733 1072 [e23,e121],
  .node 751 1173 [e121],
  .node 761 1017 [],
  .node 761 922 [],
  .node 751 1066 [e121],
  .node 761 913 [],
  .node 761 866 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k130 : check cfg s130 f130 [r130] = true := by decide
private theorem c130 : ¬ Viable cfg r130 :=
  close_chunk cfg r130 s130 f130 k130
    (closed_nil _)
private def r131 : St := ⟨733,[29,47,61,127,383,733],1,⟨134509239460342571232974535634452480,68262365313572711274275917193925905⟩⟩
private def f131 : List St := []
private def s131 : List Step := [
  .node 733 906 [e23,e121],
  .node 751 945 [e121],
  .node 761 761 [],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k131 : check cfg s131 f131 [r131] = true := by decide
private theorem c131 : ¬ Viable cfg r131 :=
  close_chunk cfg r131 s131 f131 k131
    (closed_nil _)
private def r132 : St := ⟨761,[29,47,61,367,383,761],0,⟨139640382110055911824968114650480640,70869931792126648403443346500105885⟩⟩
private def f132 : List St := []
private def s132 : List Step := [
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k132 : check cfg s132 f132 [r132] = true := by decide
private theorem c132 : ¬ Viable cfg r132 :=
  close_chunk cfg r132 s132 f132 k132
    (closed_nil _)
private def r133 : St := ⟨383,[29,47,61,127,367,383],1,⟨183255094632619306856913536286720,93127374234069183184551046649285⟩⟩
private def f133 : List St := [r130,r131,r132]
private def s133 : List Step := [
  .node 383 876 [e21,e22,e119,e66,e23,e121],
  .node 463 1013 [e22,e119,e66,e23,e121],
  .node 487 1190 [e119,e66,e23,e121],
  .node 563 1201 [e66],
  .node 733 1378 [],
  .node 733 1328 [e23,e121],
  .node 751 1544 [e121,e140,e138],
  .node 761 1548 [e138],
  .node 1531 1551 [],
  .node 1523 1523 [],
  .node 1531 1546 [],
  .node 761 1249 [],
  .node 751 1319 [e121],
  .node 761 1236 [],
  .node 761 1095 [],
  .node 563 974 [e66],
  .node 733 1062 [],
  .node 733 1082 [e23,e121],
  .node 751 1187 [e121],
  .node 761 1036 [],
  .node 761 946 [],
  .node 751 1076 [e121],
  .node 761 939 [],
  .node 761 886 [],
  .ref,
  .node 563 805 [e66],
  .node 733 825 [],
  .ref,
  .node 751 901 [e121],
  .node 761 761 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k133 : check cfg s133 f133 [r133] = true := by decide
private theorem c133 : ¬ Viable cfg r133 :=
  close_chunk cfg r133 s133 f133 k133
    (closed_cons c130 (closed_cons c131 (closed_cons c132 (closed_nil _))))
private def r134 : St := ⟨487,[29,47,127,367,487],2,⟨232886682762287035797327619031040,118415225201022695067562296914365⟩⟩
private def f134 : List St := []
private def s134 : List Step := [
  .node 487 829 [e118,e119,e66,e23,e121],
  .node 521 521 [],
  .node 563 732 [],
  .node 733 851 [e23,e121],
  .node 751 881 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 847 [e121],
  .node 761 761 [],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k134 : check cfg s134 f134 [r134] = true := by decide
private theorem c134 : ¬ Viable cfg r134 :=
  close_chunk cfg r134 s134 f134 k134
    (closed_nil _)
private def r135 : St := ⟨367,[29,47,61,127,367],2,⟨477226808939112778273212334080,243152413143783768105877406395⟩⟩
private def f135 : List St := [r133,r134]
private def s135 : List Step := [
  .node 367 753 [e19,e21,e22,e118,e119,e66,e23],
  .ref,
  .node 463 841 [e22,e119,e66,e23,e121],
  .node 487 974 [e119,e66,e23,e121],
  .node 563 909 [e66,e121],
  .node 733 989 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 733 1031 [e23,e121],
  .node 751 1114 [e121],
  .node 761 932 [],
  .node 761 834 [],
  .node 751 1025 [e121],
  .node 761 823 [],
  .node 761 797 [],
  .node 563 747 [e66],
  .node 733 752 [],
  .node 733 867 [e23,e121],
  .node 751 902 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 862 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .ref,
  .node 521 521 [],
  .node 563 650 [],
  .node 733 757 [e23],
  .node 751 758 [],
  .node 751 754 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k135 : check cfg s135 f135 [r135] = true := by decide
private theorem c135 : ¬ Viable cfg r135 :=
  close_chunk cfg r135 s135 f135 k135
    (closed_cons c133 (closed_cons c134 (closed_nil _)))
private def r136 : St := ⟨521,[23,47,61,127,521],0,⟨676935853984284973528850104320,345183670975235267529052121885⟩⟩
private def f136 : List St := []
private def s136 : List Step := [
  .node 521 521 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k136 : check cfg s136 f136 [r136] = true := by decide
private theorem c136 : ¬ Viable cfg r136 :=
  close_chunk cfg r136 s136 f136 k136
    (closed_nil _)
private def r137 : St := ⟨563,[23,29,61,127,563],1,⟨731401957178422844962205859840,373010377656540221917190680655⟩⟩
private def f137 : List St := []
private def s137 : List Step := [
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k137 : check cfg s137 f137 [r137] = true := by decide
private theorem c137 : ¬ Viable cfg r137 :=
  close_chunk cfg r137 s137 f137 k137
    (closed_nil _)
private def r138 : St := ⟨127,[23,29,47,61,127],2,⟨1296811980812806462698946560,662540635269165580669965685⟩⟩
private def f138 : List St := [r87,r108,r121,r125,r129,r135,r136,r137]
private def s138 : List Step := [
  .node 127 657 [e13,e14,e15,e16,e17,e18,e19,e21,e22,e118,e119],
  .ref,
  .ref,
  .ref,
  .ref,
  .ref,
  .ref,
  .node 383 746 [e21,e22,e119],
  .node 463 835 [e22,e119,e23,e121],
  .node 487 965 [e119,e23,e121],
  .node 563 894 [],
  .node 751 1015 [e121],
  .node 761 804 [],
  .node 761 785 [],
  .node 563 731 [],
  .node 751 854 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 487 822 [e119,e23,e121],
  .node 563 713 [],
  .node 751 839 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 638 [],
  .node 463 706 [e22,e119],
  .node 487 777 [e119,e23,e121],
  .node 563 643 [],
  .node 751 783 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 595 [],
  .node 487 698 [e118,e119],
  .node 521 521 [],
  .node 563 586 [],
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k138 : check cfg s138 f138 [r138] = true := by decide
private theorem c138 : ¬ Viable cfg r138 :=
  close_chunk cfg r138 s138 f138 k138
    (closed_cons c87 (closed_cons c108 (closed_cons c121 (closed_cons c125 (closed_cons c129 (closed_cons c135 (closed_cons c136 (closed_cons c137 (closed_nil _)))))))))
private def r139 : St := ⟨487,[23,29,47,191,487],1,⟨949266369954974330695628881920,485256238353007675725812583635⟩⟩
private def f139 : List St := []
private def s139 : List Step := [
  .node 487 504 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k139 : check cfg s139 f139 [r139] = true := by decide
private theorem c139 : ¬ Viable cfg r139 :=
  close_chunk cfg r139 s139 f139 k139
    (closed_nil _)
private def r140 : St := ⟨191,[23,29,47,61,191],1,⟨1945217971219209694048419840,996419380601658471716247605⟩⟩
private def f140 : List St := [r139]
private def s140 : List Step := [
  .node 191 501 [e16,e17,e18,e19,e21,e22],
  .node 281 476 [e18,e21],
  .node 367 528 [e21,e22],
  .node 463 566 [e22],
  .node 487 616 [],
  .node 487 552 [],
  .node 463 480 [],
  .node 347 440 [e18],
  .node 367 472 [],
  .node 367 541 [e19,e21,e22],
  .node 383 603 [e21,e22],
  .node 463 672 [e22],
  .node 487 787 [e66,e23],
  .node 733 807 [e23],
  .node 751 838 [],
  .node 751 800 [],
  .node 487 656 [],
  .node 463 565 [e22,e119],
  .node 487 597 [e119],
  .node 563 563 [],
  .node 563 563 [],
  .node 487 557 [],
  .node 383 534 [e21,e22],
  .node 463 556 [e22],
  .node 487 584 [],
  .node 487 548 [],
  .node 463 510 [e22],
  .node 487 516 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k140 : check cfg s140 f140 [r140] = true := by decide
private theorem c140 : ¬ Viable cfg r140 :=
  close_chunk cfg r140 s140 f140 k140
    (closed_cons c139 (closed_nil _))
private def r141 : St := ⟨281,[23,29,61,281],1,⟨2857038895228214238133616640,1465936366225476599750081555⟩⟩
private def f141 : List St := []
private def s141 : List Step := [
  .node 281 363 [e17],
  .node 347 347 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k141 : check cfg s141 f141 [r141] = true := by decide
private theorem c141 : ¬ Viable cfg r141 :=
  close_chunk cfg r141 s141 f141 k141
    (closed_nil _)
private def r142 : St := ⟨347,[23,47,61,347],1,⟨3525707572834817570462760960,1810248822349609893641559785⟩⟩
private def f142 : List St := []
private def s142 : List Step := [
  .node 347 347 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k142 : check cfg s142 f142 [r142] = true := by decide
private theorem c142 : ¬ Viable cfg r142 :=
  close_chunk cfg r142 s142 f142 k142
    (closed_nil _)
private def r143 : St := ⟨367,[29,47,61,367],2,⟨3728334444836818580259471360,1914585930266013922093522885⟩⟩
private def f143 : List St := []
private def s143 : List Step := [
  .node 367 422 [e19],
  .node 383 433 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k143 : check cfg s143 f143 [r143] = true := by decide
private theorem c143 : ¬ Viable cfg r143 :=
  close_chunk cfg r143 s143 f143 k143
    (closed_nil _)
private def r144 : St := ⟨383,[23,29,47,61,383],1,⟨3890435942438419388096839680,1998055616599137144855093365⟩⟩
private def f144 : List St := []
private def s144 : List Step := [
  .node 383 418 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k144 : check cfg s144 f144 [r144] = true := by decide
private theorem c144 : ¬ Viable cfg r144 :=
  close_chunk cfg r144 s144 f144 k144
    (closed_nil _)
private def r145 : St := ⟨61,[23,29,47,61],2,⟨10131343600100050489835520,5216855395820201422598155⟩⟩
private def f145 : List St := [r60,r138,r140,r141,r142,r143,r144]
private def s145 : List Step := [
  .node 61 411 [e7,e12,e13,e14,e15,e16,e17,e18,e19],
  .ref,
  .ref,
  .node 137 457 [e14,e15,e16,e17,e19],
  .node 173 496 [e22],
  .node 487 500 [],
  .node 191 600 [e21,e22,e120],
  .node 463 649 [e22,e120],
  .node 487 730 [e120],
  .node 547 876 [e23],
  .node 751 980 [],
  .node 547 692 [],
  .node 487 638 [e120],
  .node 547 675 [],
  .node 547 615 [],
  .node 281 406 [],
  .node 347 372 [],
  .node 383 480 [e21],
  .node 463 486 [],
  .node 173 427 [e15,e16,e18,e19],
  .node 191 550 [e18,e22],
  .node 367 629 [e22],
  .node 487 697 [e123],
  .node 691 701 [],
  .node 487 569 [],
  .node 281 369 [e18],
  .node 367 370 [],
  .node 367 446 [e19],
  .node 383 472 [],
  .node 383 440 [],
  .ref,
  .ref,
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k145 : check cfg s145 f145 [r145] = true := by decide
private theorem c145 : ¬ Viable cfg r145 :=
  close_chunk cfg r145 s145 f145 k145
    (closed_cons c60 (closed_cons c138 (closed_cons c140 (closed_cons c141 (closed_cons c142 (closed_cons c143 (closed_cons c144 (closed_nil _))))))))
private def r146 : St := ⟨127,[23,29,31,47,127],2,⟨20916322271174297785466880,10861321889658452142130585⟩⟩
private def f146 : List St := []
private def s146 : List Step := [
  .node 127 372 [e13,e14,e15,e16,e17,e18],
  .node 137 396 [e14,e15,e16,e17,e19],
  .node 173 407 [],
  .node 191 478 [e21],
  .node 463 482 [],
  .node 281 345 [],
  .node 347 347 [],
  .node 383 399 [],
  .node 173 377 [e15,e16,e18],
  .node 191 451 [e18],
  .node 367 473 [],
  .node 281 317 [],
  .node 367 379 [],
  .node 191 432 [e16,e17,e18,e19],
  .node 281 396 [e18],
  .node 367 404 [],
  .node 347 375 [e18],
  .node 367 378 [],
  .node 367 446 [e19],
  .node 383 461 [],
  .node 383 442 [],
  .node 281 328 [],
  .node 347 347 [],
  .node 367 373 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k146 : check cfg s146 f146 [r146] = true := by decide
private theorem c146 : ¬ Viable cfg r146 :=
  close_chunk cfg r146 s146 f146 k146
    (closed_nil _)
private def r147 : St := ⟨47,[23,29,31,47],2,⟨163408767743549201448960,85522219603609859386855⟩⟩
private def f147 : List St := [r145,r146]
private def s147 : List Step := [
  .node 47 264 [e11,e7,e12,e13,e14,e15],
  .ref,
  .node 71 318 [e12,e20],
  .node 127 509 [e20,e18,e21],
  .node 283 598 [e18,e21],
  .node 367 685 [e21],
  .node 463 769 [e66,e23],
  .node 733 778 [e23],
  .node 751 788 [],
  .node 751 773 [],
  .node 463 636 [],
  .node 367 551 [e21],
  .node 463 579 [],
  .node 463 519 [],
  .node 283 328 [],
  .ref,
  .node 137 259 [e14,e15],
  .node 173 207 [],
  .node 191 289 [],
  .node 173 236 [e15],
  .node 191 256 [],
  .node 191 286 [e16],
  .node 281 281 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k147 : check cfg s147 f147 [r147] = true := by decide
private theorem c147 : ¬ Viable cfg r147 :=
  close_chunk cfg r147 s147 f147 k147
    (closed_cons c145 (closed_cons c146 (closed_nil _)))
private def r148 : St := ⟨191,[23,29,61,71,127,191],0,⟨373481850474088261257296609280,191164118189045839137561801155⟩⟩
private def f148 : List St := []
private def s148 : List Step := [
  .node 191 518 [e20,e18,e21,e22],
  .node 283 611 [e18,e21,e22],
  .node 367 706 [e21,e22],
  .node 463 795 [e22,e66],
  .node 487 940 [e66],
  .node 733 1004 [],
  .node 733 812 [],
  .node 487 782 [e66],
  .node 733 795 [],
  .node 463 653 [e22],
  .node 487 715 [],
  .node 487 644 [],
  .node 367 565 [e21,e22],
  .node 463 598 [e22],
  .node 487 647 [],
  .node 487 588 [],
  .node 463 531 [e22],
  .node 487 543 [],
  .node 487 525 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k148 : check cfg s148 f148 [r148] = true := by decide
private theorem c148 : ¬ Viable cfg r148 :=
  close_chunk cfg r148 s148 f148 k148
    (closed_nil _)
private def r149 : St := ⟨283,[23,29,61,127,283],1,⟨552441903826255553109751234560,283243169882198808774502564015⟩⟩
private def f149 : List St := []
private def s149 : List Step := [
  .node 283 469 [e17,e18,e19,e21],
  .node 347 386 [e18],
  .node 367 396 [],
  .node 367 504 [e19,e21,e22],
  .node 383 564 [e21,e22],
  .node 463 609 [e22],
  .node 487 697 [],
  .node 487 596 [],
  .node 463 520 [e22],
  .node 487 539 [],
  .node 487 511 [],
  .node 383 497 [e21,e22],
  .node 463 510 [e22],
  .node 487 523 [],
  .node 487 501 [],
  .node 463 471 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k149 : check cfg s149 f149 [r149] = true := by decide
private theorem c149 : ¬ Viable cfg r149 :=
  close_chunk cfg r149 s149 f149 k149
    (closed_nil _)
private def r150 : St := ⟨127,[23,29,61,71,127],1,⟨1945217971219209694048419840,1000859257534271409097182205⟩⟩
private def f150 : List St := [r148,r149]
private def s150 : List Step := [
  .node 127 423 [e13,e14,e15,e20,e17,e18,e19],
  .node 137 474 [e20,e21],
  .node 283 569 [e21,e22,e120],
  .node 463 604 [e22,e120],
  .node 487 656 [e120],
  .node 547 729 [],
  .node 547 625 [],
  .node 487 594 [e120],
  .node 547 612 [],
  .node 547 575 [],
  .node 463 477 [],
  .node 173 442 [e20,e18],
  .node 283 515 [e18,e22],
  .node 367 587 [e22],
  .node 487 630 [],
  .node 487 525 [],
  .node 367 466 [],
  .ref,
  .ref,
  .node 347 353 [],
  .node 367 436 [e19],
  .node 383 452 [],
  .node 383 432 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k150 : check cfg s150 f150 [r150] = true := by decide
private theorem c150 : ¬ Viable cfg r150 :=
  close_chunk cfg r150 s150 f150 k150
    (closed_cons c148 (closed_cons c149 (closed_nil _)))
private def r151 : St := ⟨71,[23,29,61,71],1,⟨15197015400150075734753280,7880781555387963851158915⟩⟩
private def f151 : List St := [r150]
private def s151 : List Step := [
  .node 71 276 [e12,e13,e14,e15],
  .ref,
  .node 137 276 [],
  .node 173 243 [],
  .node 191 310 [e20],
  .node 283 321 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k151 : check cfg s151 f151 [r151] = true := by decide
private theorem c151 : ¬ Viable cfg r151 :=
  close_chunk cfg r151 s151 f151 k151
    (closed_cons c150 (closed_nil _))
private def r152 : St := ⟨61,[23,29,61],3,⟨211069658335417718538240,110996923315323434523365⟩⟩
private def f152 : List St := [r151]
private def s152 : List Step := [
  .node 61 239 [e7,e10,e12,e13,e14,e15],
  .ref,
  .node 107 190 [e12],
  .node 127 302 [],
  .node 127 330 [e13,e14,e15],
  .node 137 342 [e14,e15],
  .node 173 340 [e15],
  .node 191 415 [],
  .node 191 401 [e17,e19],
  .node 347 347 [],
  .node 383 405 [],
  .node 173 324 [e15],
  .node 191 382 [e18],
  .node 367 385 [e19],
  .node 383 386 [],
  .node 191 376 [e17,e18],
  .node 347 347 [],
  .node 367 378 [],
  .node 137 224 [e14,e15],
  .node 173 173 [],
  .node 191 238 [],
  .node 173 207 [e15],
  .node 191 213 [],
  .node 191 251 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k152 : check cfg s152 f152 [r152] = true := by decide
private theorem c152 : ¬ Viable cfg r152 :=
  close_chunk cfg r152 s152 f152 k152
    (closed_cons c151 (closed_nil _))
private def r153 : St := ⟨71,[23,29,31,71],1,⟨245113151615323802173440,129193140252261702478015⟩⟩
private def f153 : List St := []
private def s153 : List Step := [
  .node 71 190 [e12,e13,e14],
  .node 127 268 [e13,e14,e15],
  .node 137 266 [],
  .node 173 238 [],
  .node 191 292 [e20],
  .node 283 295 [],
  .node 137 158 [],
  .node 173 173 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k153 : check cfg s153 f153 [r153] = true := by decide
private theorem c153 : ¬ Viable cfg r153 :=
  close_chunk cfg r153 s153 f153 k153
    (closed_nil _)
private def r154 : St := ⟨107,[23,29,31,107],0,⟨367669727422985703260160,194699521225239467114755⟩⟩
private def f154 : List St := []
private def s154 : List Step := [
  .node 107 127 [e12],
  .node 127 187 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k154 : check cfg s154 f154 [r154] = true := by decide
private theorem c154 : ¬ Viable cfg r154 :=
  close_chunk cfg r154 s154 f154 k154
    (closed_nil _)
private def r155 : St := ⟨127,[23,29,31,127],3,⟨435756713982797870530560,231091955099116003024055⟩⟩
private def f155 : List St := []
private def s155 : List Step := [
  .node 127 236 [e13,e14,e15],
  .node 137 221 [e14,e15],
  .node 173 173 [],
  .node 191 234 [],
  .node 173 204 [e15],
  .node 191 209 [],
  .node 191 248 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k155 : check cfg s155 f155 [r155] = true := by decide
private theorem c155 : ¬ Viable cfg r155 :=
  close_chunk cfg r155 s155 f155 k155
    (closed_nil _)
private def r156 : St := ⟨137,[29,31,137],2,⟨469800207262703954165760,249288172036054270978705⟩⟩
private def f156 : List St := []
private def s156 : List Step := [
  .node 137 154 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k156 : check cfg s156 f156 [r156] = true := by decide
private theorem c156 : ¬ Viable cfg r156 :=
  close_chunk cfg r156 s156 f156 k156
    (closed_nil _)
private def r157 : St := ⟨173,[23,31,173],2,⟨592356783070365855252480,314794553009032035615445⟩⟩
private def f157 : List St := []
private def s157 : List Step := [
  .node 173 173 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k157 : check cfg s157 f157 [r157] = true := by decide
private theorem c157 : ¬ Viable cfg r157 :=
  close_chunk cfg r157 s157 f157 k157
    (closed_nil _)
private def r158 : St := ⟨31,[23,29,31],3,⟨3404349327990608363520,1819621693693826795465⟩⟩
private def f158 : List St := [r147,r152,r153,r154,r155,r156,r157]
private def s158 : List Step := [
  .node 31 180 [e4,e5,e11,e7,e10,e12,e13,e14],
  .ref,
  .node 53 167 [e11,e12],
  .node 61 253 [e12,e142],
  .node 127 422 [e142,e18],
  .node 211 528 [e18,e143,e21,e22],
  .node 367 593 [e143,e21,e22],
  .node 421 687 [e21,e22],
  .node 463 840 [e22,e66],
  .node 487 1038 [e66],
  .node 733 1159 [],
  .node 733 883 [],
  .node 487 816 [e66],
  .node 733 857 [],
  .node 463 655 [e22],
  .node 487 771 [e66],
  .node 733 791 [],
  .node 487 640 [],
  .node 421 564 [e21,e22],
  .node 463 608 [e22],
  .node 487 695 [],
  .node 487 595 [],
  .node 463 547 [e22],
  .node 487 571 [],
  .node 487 539 [],
  .node 367 439 [],
  .node 211 272 [],
  .node 127 249 [e142],
  .node 211 262 [],
  .ref,
  .ref,
  .ref,
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k158 : check cfg s158 f158 [r158] = true := by decide
private theorem c158 : ¬ Viable cfg r158 :=
  close_chunk cfg r158 s158 f158 k158
    (closed_cons c147 (closed_cons c152 (closed_cons c153 (closed_cons c154 (closed_cons c155 (closed_cons c156 (closed_cons c157 (closed_nil _))))))))
private def r159 : St := ⟨29,[23,29],3,⟨106385916499706511360,58697473990123445015⟩⟩
private def f159 : List St := [r158]
private def s159 : List Step := [
  .node 29 121 [e2,e4,e5,e7,e10],
  .ref,
  .node 47 129 [e7,e12],
  .node 71 127 [e12],
  .node 127 168 [],
  .node 127 162 [e13],
  .node 137 137 [],
  .node 53 89 [],
  .node 71 110 [],
  .node 107 107 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k159 : check cfg s159 f159 [r159] = true := by decide
private theorem c159 : ¬ Viable cfg r159 :=
  close_chunk cfg r159 s159 f159 k159
    (closed_cons c158 (closed_nil _))
private def r160 : St := ⟨318007,[421,733,751,15583,131071,318007],0,⟨53368255357996443627255699827097873511311049837077017139515228160,26684515649984719729097842457372381087304779763423368721826317085⟩⟩
private def f160 : List St := []
private def s160 : List Step := [
  .node 318007 1349324 [e42,e151],
  .node 524287 2004010 [e151,e43,e108],
  .node 862207 2402947 [e43,e152,e108],
  .node 1048573 2873267 [e152,e108],
  .node 1724413 3232161 [e108],
  .node 1994623 3647529 [],
  .node 1994623 3100931 [],
  .node 1724413 2571596 [e108],
  .node 1994623 2729505 [],
  .node 1994623 2487829 [],
  .node 1048573 2320833 [e108],
  .node 1994623 2385866 [],
  .node 1994623 2005583 [],
  .node 862207 1521210 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k160 : check cfg s160 f160 [r160] = true := by decide
private theorem c160 : ¬ Viable cfg r160 :=
  close_chunk cfg r160 s160 f160 k160
    (closed_nil _)
private def r161 : St := ⟨524287,[127,313,421,733,751,15583,131071,524287],0,⟨87986264072392013523076892250979503369406580013651968384575733760,43993826100002637528763582337647893169394890891791525711887330485⟩⟩
private def f161 : List St := []
private def s161 : List Step := [
  .node 524287 1579377 [e150,e151,e43],
  .node 744727 1593118 [e151,e43],
  .node 862207 1835347 [e43,e152],
  .node 1048573 2097595 [e152,e108],
  .node 1724413 2176084 [e108],
  .node 1994623 2216411 [],
  .node 1994623 2115800 [],
  .node 1724413 1855239 [],
  .node 1048573 1744073 [],
  .node 862207 1783572 [e43,e152],
  .node 1048573 1982047 [e152],
  .node 1724413 2032662 [e108],
  .node 1994623 2040444 [],
  .node 1724413 1792357 [],
  .node 1048573 1702496 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k161 : check cfg s161 f161 [r161] = true := by decide
private theorem c161 : ¬ Viable cfg r161 :=
  close_chunk cfg r161 s161 f161 k161
    (closed_nil _)
private def r162 : St := ⟨744727,[313,421,751,15583,131071,744727],0,⟨124980610790451735395458236336302687807638976136030203077522882560,62491326563459830663135870970612474725415562295405431698357418685⟩⟩
private def f162 : List St := []
private def s162 : List Step := [
  .node 744727 1069247 [e151],
  .node 862207 1137535 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k162 : check cfg s162 f162 [r162] = true := by decide
private theorem c162 : ¬ Viable cfg r162 :=
  close_chunk cfg r162 s162 f162 k162
    (closed_nil _)
private def r163 : St := ⟨862207,[127,313,733,751,15583,131071,862207],0,⟨144696160837800928489122545459618636400469414788076088632446812160,72349275912248394668879186469617551123534363223079908541446268085⟩⟩
private def f163 : List St := []
private def s163 : List Step := [
  .node 862207 1234784 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k163 : check cfg s163 f163 [r163] = true := by decide
private theorem c163 : ¬ Viable cfg r163 :=
  close_chunk cfg r163 s163 f163 k163
    (closed_nil _)
private def r164 : St := ⟨131071,[127,313,421,733,751,15583,131071],0,⟨167820480484756495519784721853217131365597877528480469483520,83911724112943173354982256545838239684361601359163064718155⟩⟩
private def f164 : List St := [r160,r161,r162,r163]
private def s164 : List Step := [
  .node 131071 1162991 [e40,e149,e42,e150,e151],
  .node 190753 1765860 [e42,e151],
  .node 524287 2864038 [e151,e43,e108],
  .node 862207 3754972 [e43,e152,e108],
  .node 1048573 5045567 [e152,e108,e49],
  .node 1724413 6378697 [e108,e49],
  .node 1994623 8267108 [e49],
  .node 4194271 9621745 [],
  .node 4194271 6985009 [],
  .node 1994623 6158271 [e49],
  .node 4194271 6679564 [],
  .node 4194271 5222222 [],
  .node 1724413 4446587 [e108,e49],
  .node 1994623 5288737 [e49],
  .node 4194271 5529205 [],
  .node 4194271 4491620 [],
  .node 1994623 4338338 [e49],
  .node 4194271 4363317 [],
  .node 1048573 3558242 [e108,e153],
  .node 1994623 4077853 [e153],
  .node 3448831 4205697 [e49],
  .node 4194271 4207990 [],
  .node 3448831 3577156 [],
  .node 1994623 3088399 [],
  .node 862207 2129267 [e152,e108],
  .node 1724413 2234175 [e108],
  .node 1994623 2303331 [],
  .node 1994623 2158408 [],
  .ref,
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k164 : check cfg s164 f164 [r164] = true := by decide
private theorem c164 : ¬ Viable cfg r164 :=
  close_chunk cfg r164 s164 f164 k164
    (closed_cons c160 (closed_cons c161 (closed_cons c162 (closed_cons c163 (closed_nil _)))))
private def r165 : St := ⟨15583,[127,313,421,733,751,15583],0,⟨1280368656042148555906560683084237147259505291202396160,640200533397495810324040074050234145496422559980186805⟩⟩
private def f165 : List St := [r164]
private def s165 : List Step := [
  .node 50842 610148 [e148,e38,e40,e149,e42],
  .node 900010 10809197 [e108,e46],
  .node 1994623 19710326 [e46],
  .node 6152191 26889297 [],
  .node 6152191 12663277 [],
  .ref,
  .node 190753 693241 [e42],
  .node 524287 942482 [e151],
  .node 862207 964943 [],
  .node 318007 597988 [e42],
  .node 524287 786902 [],
  .node 524287 756971 [e150],
  .node 744727 744727 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k165 : check cfg s165 f165 [r165] = true := by decide
private theorem c165 : ¬ Viable cfg r165 :=
  close_chunk cfg r165 s165 f165 k165
    (closed_cons c164 (closed_nil _))
private def r166 : St := ⟨751,[127,313,421,487,733,751],0,⟨82159179674162510004271091060333492508951828234240,41083265956330347835720982740822315696362867225835⟩⟩
private def f166 : List St := [r165]
private def s166 : List Step := [
  .node 11927 149956 [e65,e147,e148,e38],
  .ref,
  .node 40063 217933 [e148,e38,e40],
  .node 53887 328717 [e154,e38,e40],
  .node 107773 440742 [e38,e40],
  .node 131071 597981 [e40,e42],
  .node 190753 660439 [e42],
  .node 524287 835944 [e155],
  .node 713941 713941 [],
  .node 524287 714381 [e155],
  .node 713941 713941 [],
  .node 190753 454867 [],
  .node 131071 484830 [e40],
  .node 190753 507748 [],
  .node 190753 307446 [],
  .node 131071 295151 [e40],
  .node 190753 270646 [],
  .node 190753 190753 [],
  .node 53887 195230 [e154,e38,e40],
  .node 107773 229941 [e38,e40],
  .node 131071 314198 [e40],
  .node 190753 293487 [],
  .node 190753 190753 [],
  .node 131071 259700 [e40],
  .node 190753 223950 [],
  .node 190753 190753 [],
  .node 131071 185287 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k166 : check cfg s166 f166 [r166] = true := by decide
private theorem c166 : ¬ Viable cfg r166 :=
  close_chunk cfg r166 s166 f166 k166
    (closed_cons c165 (closed_nil _))
private def r167 : St := ⟨733,[47,127,313,421,487,733],0,⟨109254228290109720750360493431294537910840197120,54704748277403925214009297923864601459870662085⟩⟩
private def f167 : List St := [r166]
private def s167 : List Step := [
  .node 733 8599 [e23,e146,e27],
  .ref,
  .node 2503 12048 [e27],
  .node 8191 15961 [e65],
  .node 15583 16039 [],
  .node 8191 10423 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k167 : check cfg s167 f167 [r167] = true := by decide
private theorem c167 : ¬ Viable cfg r167 :=
  close_chunk cfg r167 s167 f167 k167
    (closed_cons c166 (closed_nil _))
private def r168 : St := ⟨487,[47,127,313,367,421,487],0,⟨148847722466089537807030645001763675627847680,74631307336158151724432875748792089304052745⟩⟩
private def f168 : List St := [r167]
private def s168 : List Step := [
  .node 487 4772 [e66,e23,e146],
  .ref,
  .node 751 8402 [e146,e33,e27],
  .node 2503 11665 [e33,e27],
  .node 6007 13918 [e27,e29],
  .node 8191 18916 [e29,e65,e32],
  .node 11743 21060 [e65,e32,e156],
  .node 15583 22652 [e32,e156],
  .node 16381 24720 [e156],
  .node 20023 26260 [],
  .node 20023 23421 [],
  .node 16381 22336 [e156],
  .node 20023 23000 [],
  .node 20023 21280 [],
  .node 15583 19615 [e32],
  .node 16381 20421 [e156],
  .node 20023 20523 [],
  .node 16381 19416 [],
  .node 11743 14453 [],
  .node 8191 15296 [e29],
  .node 11743 16282 [e65],
  .node 15583 16449 [e32],
  .node 16381 16466 [],
  .node 6007 9131 [e27],
  .node 8191 11751 [e29],
  .node 11743 11753 [],
  .node 8191 10135 [],
  .node 2503 5673 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k168 : check cfg s168 f168 [r168] = true := by decide
private theorem c168 : ¬ Viable cfg r168 :=
  close_chunk cfg r168 s168 f168 k168
    (closed_cons c167 (closed_nil _))
private def r169 : St := ⟨421,[47,61,127,313,367,421],0,⟨305015824725593315178341485659351794319360,153247037651248771508075720223392380501135⟩⟩
private def f169 : List St := [r168]
private def s169 : List Step := [
  .node 421 2628 [e22,e66,e23,e25,e146],
  .ref,
  .node 733 3747 [e23,e25,e146],
  .node 751 6410 [e25,e146,e33],
  .node 1951 8191 [e146,e33,e27],
  .node 2503 9965 [e33,e27],
  .node 6007 11477 [e27],
  .node 8191 15121 [],
  .node 8191 12499 [],
  .node 6007 8191 [e27],
  .node 8191 9741 [],
  .node 8191 8827 [],
  .node 2503 8149 [e33],
  .node 6007 8191 [e27],
  .node 8191 8775 [],
  .node 6007 6498 [],
  .node 1951 4460 [e146],
  .node 2503 5238 [],
  .node 2503 4160 [],
  .node 751 3709 [e25,e146],
  .node 1951 4407 [e146],
  .node 2503 5164 [],
  .node 2503 4104 [],
  .node 1951 2824 [e146],
  .node 2503 2917 [],
  .node 2503 2654 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k169 : check cfg s169 f169 [r169] = true := by decide
private theorem c169 : ¬ Viable cfg r169 :=
  close_chunk cfg r169 s169 f169 k169
    (closed_cons c168 (closed_nil _))
private def r170 : St := ⟨367,[47,61,127,211,313,367],0,⟨722786314515623969616922951799411834880,364007215323631286242460143048437958435⟩⟩
private def f170 : List St := [r169]
private def s170 : List Step := [
  .node 367 1729 [e143,e22,e66,e23],
  .ref,
  .node 487 2455 [e66,e23],
  .node 733 3405 [e23,e146],
  .node 751 5471 [e146],
  .node 2503 6690 [e33],
  .node 6007 6846 [],
  .node 2503 3670 [],
  .node 751 3374 [e146],
  .node 2503 3626 [],
  .node 733 2152 [e23,e25],
  .node 751 2827 [e25,e146],
  .node 1951 3106 [e146],
  .node 2503 3305 [],
  .node 2503 2902 [],
  .node 1951 2197 [],
  .node 751 2139 [e25],
  .node 1951 2182 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k170 : check cfg s170 f170 [r170] = true := by decide
private theorem c170 : ¬ Viable cfg r170 :=
  close_chunk cfg r170 s170 f170 k170
    (closed_cons c169 (closed_nil _))
private def r171 : St := ⟨313,[23,47,61,127,211,313],0,⟨1964093245966369482654681934237532160,991845273361393150524414558715089805⟩⟩
private def f171 : List St := [r170]
private def s171 : List Step := [
  .node 313 1242 [e18,e143,e22,e23],
  .ref,
  .node 421 1646 [e22,e23,e24],
  .node 487 2291 [e23,e24,e26],
  .node 751 3072 [e24,e146],
  .node 1471 3720 [e146],
  .node 2503 4121 [],
  .node 2503 3219 [],
  .node 1471 2579 [e146],
  .node 2503 2599 [],
  .node 2161 2161 [],
  .node 751 2014 [e24,e25],
  .node 1471 2175 [e25],
  .node 1951 2239 [],
  .node 1951 2027 [],
  .node 1471 1687 [],
  .node 487 1577 [e23,e24],
  .node 751 1911 [e24],
  .node 1471 2033 [],
  .node 1471 1600 [],
  .node 751 1429 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k171 : check cfg s171 f171 [r171] = true := by decide
private theorem c171 : ¬ Viable cfg r171 :=
  close_chunk cfg r171 s171 f171 k171
    (closed_cons c170 (closed_nil _))
private def r172 : St := ⟨211,[23,47,61,127,157,211],0,⟨6255074031740030199537203612221440,3168834739173780033624327663626485⟩⟩
private def f172 : List St := [r171]
private def s172 : List Step := [
  .node 211 933 [e145,e18,e143,e22,e23],
  .ref,
  .node 367 1184 [e143,e22,e66,e23],
  .node 421 1547 [e22,e66,e23],
  .node 487 2103 [e66,e23],
  .node 733 2764 [e23],
  .node 751 3986 [],
  .node 751 2743 [],
  .node 733 1877 [e23],
  .node 751 2370 [e25],
  .node 1951 2477 [],
  .node 751 1867 [],
  .node 487 1485 [e66,e23],
  .node 733 1787 [e23],
  .node 751 2229 [],
  .node 751 1778 [],
  .node 733 1351 [e23],
  .node 751 1614 [],
  .node 751 1339 [],
  .node 421 1145 [e22,e23],
  .node 487 1424 [e23],
  .node 751 1691 [e24],
  .node 1471 1743 [],
  .node 751 1279 [],
  .node 487 1111 [e23],
  .node 751 1229 [],
  .node 751 981 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k172 : check cfg s172 f172 [r172] = true := by decide
private theorem c172 : ¬ Viable cfg r172 :=
  close_chunk cfg r172 s172 f172 k172
    (closed_cons c171 (closed_nil _))
private def r173 : St := ⟨157,[23,47,53,61,127,157],0,⟨29505066187452972639326432133120,15018174119307014377366481818135⟩⟩
private def f173 : List St := [r172]
private def s173 : List Step := [
  .node 157 682 [e142,e145,e18,e22],
  .ref,
  .node 313 834 [e18,e22,e23],
  .node 367 1028 [e22,e66,e23],
  .node 487 1248 [e66,e23],
  .node 733 1452 [e23],
  .node 751 1733 [],
  .node 751 1438 [],
  .node 733 1118 [e23],
  .node 751 1274 [],
  .node 751 1110 [],
  .node 487 972 [e23],
  .node 751 1033 [],
  .node 751 852 [],
  .node 367 807 [e22,e66,e23],
  .node 487 930 [e66,e23],
  .node 733 992 [e23],
  .node 751 1079 [],
  .node 751 986 [],
  .node 733 824 [e23],
  .node 751 845 [],
  .node 751 820 [],
  .node 487 742 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k173 : check cfg s173 f173 [r173] = true := by decide
private theorem c173 : ¬ Viable cfg r173 :=
  close_chunk cfg r173 s173 f173 k173
    (closed_cons c172 (closed_nil _))
private def r174 : St := ⟨631,[47,61,127,211,367,631],0,⟨9207468974721324453718763717189959680,4674071607602843686921152403564525585⟩⟩
private def f174 : List St := []
private def s174 : List Step := [
  .node 631 751 [e66,e23],
  .node 733 756 [e23],
  .node 751 757 [],
  .node 751 751 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k174 : check cfg s174 f174 [r174] = true := by decide
private theorem c174 : ¬ Viable cfg r174 :=
  close_chunk cfg r174 s174 f174 k174
    (closed_nil _)
private def r175 : St := ⟨367,[47,61,79,127,211,367],0,⟨14568780023293234895124626134794240,7407403498578199186879797786948535⟩⟩
private def f175 : List St := [r174]
private def s175 : List Step := [
  .node 367 727 [e143,e22,e157],
  .node 421 850 [e22,e157,e66,e23],
  .node 487 995 [e157,e66,e23],
  .node 631 1125 [e66,e23],
  .node 733 1291 [e23],
  .node 751 1543 [],
  .node 751 1280 [],
  .node 733 1072 [e23],
  .node 751 1200 [],
  .node 751 1064 [],
  .node 631 914 [e66,e23],
  .node 733 974 [e23],
  .node 751 1082 [],
  .node 751 967 [],
  .node 733 879 [e23],
  .node 751 918 [],
  .node 751 873 [],
  .node 487 808 [e157,e66,e23],
  .node 631 869 [e66,e23],
  .node 733 926 [e23],
  .node 751 1023 [],
  .node 751 917 [],
  .node 733 829 [e23],
  .node 751 859 [],
  .node 751 824 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k175 : check cfg s175 f175 [r175] = true := by decide
private theorem c175 : ¬ Viable cfg r175 :=
  close_chunk cfg r175 s175 f175 k175
    (closed_cons c174 (closed_nil _))
private def r176 : St := ⟨211,[23,47,61,79,127,211],0,⟨39589076150253355693273440583680,20183660759068662634549857730105⟩⟩
private def f176 : List St := [r175]
private def s176 : List Step := [
  .node 211 625 [e18,e143,e22],
  .ref,
  .node 421 692 [e22,e157],
  .node 487 773 [e157,e23],
  .node 631 836 [e23],
  .node 751 871 [],
  .node 751 781 [],
  .node 631 709 [],
  .node 487 662 [e157],
  .node 631 671 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k176 : check cfg s176 f176 [r176] = true := by decide
private theorem c176 : ¬ Viable cfg r176 :=
  close_chunk cfg r176 s176 f176 k176
    (closed_cons c175 (closed_nil _))
private def r177 : St := ⟨127,[23,47,53,61,79,127],0,⟨186740925237044130628648304640,95657159995586078836729183555⟩⟩
private def f177 : List St := [r173,r176]
private def s177 : List Step := [
  .node 127 501 [e144,e142,e18,e22],
  .ref,
  .ref,
  .node 367 541 [e22],
  .node 487 556 [],
  .node 487 504 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k177 : check cfg s177 f177 [r177] = true := by decide
private theorem c177 : ¬ Viable cfg r177 :=
  close_chunk cfg r177 s177 f177 k177
    (closed_cons c173 (closed_cons c176 (closed_nil _)))
private def r178 : St := ⟨211,[23,47,61,79,211],0,⟨309289657423854341353698754560,158926462669831989248424076615⟩⟩
private def f178 : List St := []
private def s178 : List Step := [
  .node 211 358 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k178 : check cfg s178 f178 [r178] = true := by decide
private theorem c178 : ¬ Viable cfg r178 :=
  close_chunk cfg r178 s178 f178 k178
    (closed_nil _)
private def r179 : St := ⟨79,[23,47,53,61,79],0,⟨1458913478414407270536314880,753205984217213219186843965⟩⟩
private def f179 : List St := [r177,r178]
private def s179 : List Step := [
  .node 79 314 [e12,e144,e142],
  .ref,
  .node 157 393 [e142,e145,e18],
  .node 211 483 [e145,e18,e143],
  .node 313 559 [e18,e143,e22],
  .node 367 663 [e143,e22],
  .node 421 797 [e22,e66,e23],
  .node 487 963 [e66,e23],
  .node 733 1048 [e23],
  .node 751 1208 [],
  .node 751 1039 [],
  .node 733 821 [e23],
  .node 751 855 [],
  .node 751 814 [],
  .node 487 749 [e66],
  .node 733 755 [e23],
  .node 751 757 [],
  .node 421 627 [e22],
  .node 487 694 [],
  .node 487 588 [],
  .node 367 524 [e143,e22],
  .node 421 571 [e22],
  .node 487 626 [],
  .node 487 538 [],
  .node 421 501 [e22],
  .node 487 506 [],
  .node 313 420 [e18],
  .node 367 441 [],
  .node 367 400 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k179 : check cfg s179 f179 [r179] = true := by decide
private theorem c179 : ¬ Viable cfg r179 :=
  close_chunk cfg r179 s179 f179 k179
    (closed_cons c177 (closed_cons c178 (closed_nil _)))
private def r180 : St := ⟨61,[5,23,47,53,61],0,⟨18236418480180090881703936,9534252964774850875782835⟩⟩
private def f180 : List St := [r179]
private def s180 : List Step := [
  .node 61 225 [e8,e12,e142],
  .ref,
  .node 127 328 [e142,e158],
  .node 211 370 [e158,e18],
  .node 229 327 [],
  .node 367 370 [],
  .node 229 288 [],
  .node 211 229 [e158],
  .node 229 229 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k180 : check cfg s180 f180 [r180] = true := by decide
private theorem c180 : ¬ Viable cfg r180 :=
  close_chunk cfg r180 s180 f180 k180
    (closed_cons c179 (closed_nil _))
private def r181 : St := ⟨53,[5,23,31,47,53],0,⟨294135781938388562608128,156299228930735260258735⟩⟩
private def f181 : List St := [r180]
private def s181 : List Step := [
  .node 53 164 [e11,e8,e12],
  .ref,
  .node 79 208 [e12,e144],
  .node 127 298 [e144,e142],
  .node 157 354 [e142,e145],
  .node 211 410 [e145,e18],
  .node 313 440 [e18,e143],
  .node 367 463 [e143],
  .node 421 479 [],
  .node 421 445 [],
  .node 367 422 [e143],
  .node 421 423 [],
  .node 313 364 [],
  .node 211 325 [],
  .node 157 226 [e142],
  .node 211 232 [],
  .node 127 222 [e142],
  .node 211 226 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k181 : check cfg s181 f181 [r181] = true := by decide
private theorem c181 : ¬ Viable cfg r181 :=
  close_chunk cfg r181 s181 f181 k181
    (closed_cons c180 (closed_nil _))
private def r182 : St := ⟨191,[23,47,59,61,191],1,⟨3890435942438419388096839680,2027198050189581028664089955⟩⟩
private def f182 : List St := []
private def s182 : List Step := [
  .node 191 279 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k182 : check cfg s182 f182 [r182] = true := by decide
private theorem c182 : ¬ Viable cfg r182 :=
  close_chunk cfg r182 s182 f182 k182
    (closed_nil _)
private def r183 : St := ⟨61,[23,47,59,61],2,⟨20262687200200100979671040,10613602357013513239079005⟩⟩
private def f183 : List St := [r182]
private def s183 : List Step := [
  .node 61 259 [e7,e12,e13,e15],
  .node 71 310 [e12,e20],
  .node 127 491 [e20,e18,e22],
  .node 283 574 [e18,e22],
  .node 367 648 [e22],
  .node 487 706 [],
  .node 487 596 [],
  .node 367 527 [e22],
  .node 487 538 [],
  .node 487 492 [],
  .node 283 317 [],
  .node 127 364 [e13,e15,e16,e159],
  .node 137 385 [e15,e16,e159,e19],
  .node 191 463 [],
  .node 281 333 [],
  .node 353 353 [],
  .node 383 386 [],
  .node 191 422 [e16,e159,e18,e19],
  .node 281 383 [e18],
  .node 367 388 [],
  .node 353 359 [],
  .node 367 432 [e19],
  .node 383 444 [],
  .node 383 429 [],
  .node 281 319 [],
  .node 353 353 [],
  .node 137 252 [e15],
  .node 191 280 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k183 : check cfg s183 f183 [r183] = true := by decide
private theorem c183 : ¬ Viable cfg r183 :=
  close_chunk cfg r183 s183 f183 k183
    (closed_cons c182 (closed_nil _))
private def r184 : St := ⟨59,[23,31,47,59],2,⟨326817535487098402897920,173993481262516610476705⟩⟩
private def f184 : List St := [r183]
private def s184 : List Step := [
  .node 59 192 [e11,e7,e12,e13,e15],
  .ref,
  .node 71 206 [e12],
  .node 127 295 [e20],
  .node 283 297 [],
  .node 127 256 [e13,e15],
  .node 137 248 [e15],
  .node 191 270 [],
  .node 191 271 [],
  .node 137 167 [],
  .node 191 192 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k184 : check cfg s184 f184 [r184] = true := by decide
private theorem c184 : ¬ Viable cfg r184 :=
  close_chunk cfg r184 s184 f184 k184
    (closed_cons c183 (closed_nil _))
private def r185 : St := ⟨487,[47,127,137,157,283,487],0,⟨752406568481472758661433314323579535360,379870508571962943419791185630611833265⟩⟩
private def f185 : List St := []
private def s185 : List Step := [
  .node 487 1272 [e120,e23],
  .node 547 1577 [e23,e124],
  .node 751 1912 [e124],
  .node 1093 2238 [],
  .node 1093 1731 [],
  .node 751 1477 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k185 : check cfg s185 f185 [r185] = true := by decide
private theorem c185 : ¬ Viable cfg r185 :=
  close_chunk cfg r185 s185 f185 k185
    (closed_nil _)
private def r186 : St := ⟨283,[47,61,127,137,157,283],0,⟨1541816738691542538240642037548318720,780021578176515284229550689179901095⟩⟩
private def f186 : List St := [r185]
private def s186 : List Step := [
  .node 283 1045 [e145,e22,e120,e23],
  .node 313 1446 [e22,e120,e23],
  .node 487 1922 [e120,e23],
  .node 547 2717 [e23,e124,e146],
  .node 751 3889 [e124,e146],
  .node 1093 5528 [e146],
  .node 2503 6775 [e33],
  .node 6007 6953 [],
  .node 2503 4374 [],
  .node 1093 3427 [e146],
  .node 2503 3700 [],
  .node 2503 2765 [],
  .node 751 2443 [],
  .node 547 1855 [e23,e124],
  .node 751 2336 [e124,e25],
  .node 1093 2842 [e25,e146],
  .node 1951 3128 [e146],
  .node 2503 3336 [],
  .node 2503 2921 [],
  .node 1951 2432 [],
  .node 1093 2156 [e25],
  .node 1951 2208 [],
  .node 751 1723 [],
  .ref,
  .node 547 1242 [e23,e124],
  .node 751 1429 [e124],
  .node 1093 1539 [],
  .node 1093 1277 [],
  .node 751 1133 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k186 : check cfg s186 f186 [r186] = true := by decide
private theorem c186 : ¬ Viable cfg r186 :=
  close_chunk cfg r186 s186 f186 k186
    (closed_cons c185 (closed_nil _))
private def r187 : St := ⟨157,[47,61,71,127,137,157],0,⟨5428932178491346965636063512494080,2756259993556591110351769219716965⟩⟩
private def f187 : List St := [r186]
private def s187 : List Step := [
  .node 157 799 [e20,e145,e22,e120,e23],
  .ref,
  .node 313 1015 [e22,e120,e23],
  .node 487 1228 [e120,e23],
  .node 547 1510 [e23,e124],
  .node 751 1814 [e124],
  .node 1093 2090 [],
  .node 1093 1635 [],
  .node 751 1407 [],
  .node 547 1200 [e23,e124],
  .node 751 1364 [e124],
  .node 1093 1454 [],
  .node 1093 1224 [],
  .node 751 1091 [],
  .node 487 917 [e120,e23],
  .node 547 1074 [e23],
  .node 751 1180 [e124],
  .node 1093 1204 [],
  .node 751 970 [],
  .node 547 880 [e23],
  .node 751 920 [],
  .node 751 809 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k187 : check cfg s187 f187 [r187] = true := by decide
private theorem c187 : ¬ Viable cfg r187 :=
  close_chunk cfg r187 s187 f187 k187
    (closed_cons c186 (closed_nil _))
private def r188 : St := ⟨137,[47,61,71,79,127,137],0,⟨34360330243616120035671288053760,17555796137303128091412542800745⟩⟩
private def f188 : List St := [r187]
private def s188 : List Step := [
  .node 137 561 [e144,e20,e22,e120],
  .ref,
  .node 283 672 [e22,e120,e157],
  .node 487 728 [e120,e157],
  .node 547 794 [e157,e23],
  .node 631 869 [e23],
  .node 751 944 [],
  .node 751 810 [],
  .node 631 757 [e23],
  .node 751 760 [],
  .node 547 705 [e157],
  .node 631 726 [],
  .node 631 681 [],
  .node 487 579 [e120],
  .node 547 588 [],
  .node 547 564 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k188 : check cfg s188 f188 [r188] = true := by decide
private theorem c188 : ¬ Viable cfg r188 :=
  close_chunk cfg r188 s188 f188 k188
    (closed_cons c187 (closed_nil _))
private def r189 : St := ⟨367,[47,61,127,157,191,283,367],0,⟨789410170210069779579208723224739184640,399103449382767823931670179995938153695⟩⟩
private def f189 : List St := []
private def s189 : List Step := [
  .node 367 1294 [e22,e66,e23],
  .node 487 1597 [e66,e23],
  .node 733 1892 [e23],
  .node 751 2307 [],
  .node 751 1884 [],
  .node 733 1481 [e23],
  .node 751 1724 [],
  .node 751 1472 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k189 : check cfg s189 f189 [r189] = true := by decide
private theorem c189 : ¬ Viable cfg r189 :=
  close_chunk cfg r189 s189 f189 k189
    (closed_nil _)
private def r190 : St := ⟨283,[23,47,61,127,157,191,283],0,⟨2145136332092580922769588921806356480,1087475338917623498451417384185117585⟩⟩
private def f190 : List St := [r189]
private def s190 : List Step := [
  .node 283 1034 [e145,e18,e22,e23],
  .node 313 1353 [e18,e22,e23],
  .node 367 1836 [e22,e66,e23],
  .node 487 2512 [e66,e23,e146],
  .node 733 3326 [e23,e146],
  .node 751 4864 [e146],
  .node 2503 5648 [],
  .node 2503 3519 [],
  .node 751 3300 [e146],
  .node 2503 3486 [],
  .node 2503 2514 [],
  .node 733 2236 [e23,e25],
  .node 751 2840 [e25,e146],
  .node 1951 3073 [e146],
  .node 2503 3220 [],
  .node 2503 2905 [],
  .node 1951 2292 [],
  .node 751 2224 [e25],
  .node 1951 2278 [],
  .node 487 1688 [e23,e24],
  .node 751 2010 [e24],
  .node 1471 2141 [],
  .node 1471 1730 [],
  .node 751 1553 [e24],
  .node 1471 1567 [],
  .ref,
  .node 487 1219 [e23],
  .node 751 1360 [],
  .node 751 1103 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k190 : check cfg s190 f190 [r190] = true := by decide
private theorem c190 : ¬ Viable cfg r190 :=
  close_chunk cfg r190 s190 f190 k190
    (closed_cons c189 (closed_nil _))
private def r191 : St := ⟨191,[23,47,61,71,127,157,191],0,⟨7553296943987960995667566626078720,3842669042111743810782393583692995⟩⟩
private def f191 : List St := [r190]
private def s191 : List Step := [
  .node 191 820 [e20,e145,e18,e22,e23],
  .ref,
  .node 313 1009 [e18,e22,e23],
  .node 367 1255 [e22,e66,e23],
  .node 487 1538 [e66,e23],
  .node 733 1809 [e23],
  .node 751 2185 [],
  .node 751 1802 [],
  .node 733 1424 [e23],
  .node 751 1655 [],
  .node 751 1413 [],
  .node 487 1184 [e23],
  .node 751 1310 [],
  .node 751 1070 [],
  .node 367 976 [e22,e66,e23],
  .node 487 1139 [e66,e23],
  .node 733 1255 [e23],
  .node 751 1449 [],
  .node 751 1246 [],
  .node 733 1033 [e23],
  .node 751 1117 [],
  .node 751 1027 [],
  .node 487 926 [e23],
  .node 751 971 [],
  .node 751 833 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k191 : check cfg s191 f191 [r191] = true := by decide
private theorem c191 : ¬ Viable cfg r191 :=
  close_chunk cfg r191 s191 f191 k191
    (closed_cons c190 (closed_nil _))
private def r192 : St := ⟨367,[61,71,127,157,281,367],0,⟨4082556998225492918158319761395548160,2074779739821245046987203681180667515⟩⟩
private def f192 : List St := []
private def s192 : List Step := [
  .node 367 749 [e22,e66],
  .node 487 840 [e66],
  .node 733 871 [],
  .node 733 752 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k192 : check cfg s192 f192 [r192] = true := by decide
private theorem c192 : ¬ Viable cfg r192 :=
  close_chunk cfg r192 s192 f192 k192
    (closed_nil _)
private def r193 : St := ⟨281,[23,61,71,127,157,281],0,⟨11093904886482317712386738482053120,5653350789703664978166767523653045⟩⟩
private def f193 : List St := [r192]
private def s193 : List Step := [
  .node 281 640 [e20,e145,e18,e22],
  .node 283 789 [e145,e18,e22],
  .node 313 998 [e18,e22],
  .node 367 1291 [e22,e66,e137],
  .node 487 1657 [e66,e137],
  .node 733 2041 [e137],
  .node 1123 2405 [],
  .node 1123 1831 [],
  .node 733 1513 [e137],
  .node 1123 1626 [],
  .node 1123 1331 [],
  .node 487 1204 [e137],
  .node 1123 1222 [],
  .node 367 961 [e22,e66],
  .node 487 1150 [e66,e137],
  .node 733 1298 [e137],
  .node 1123 1350 [],
  .node 1123 1156 [],
  .node 733 1025 [],
  .node 487 901 [],
  .node 313 772 [e18,e22],
  .node 367 936 [e22,e66],
  .node 487 1114 [e66],
  .node 733 1243 [e137],
  .node 1123 1278 [],
  .node 733 990 [],
  .node 487 874 [],
  .ref,
  .node 487 683 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k193 : check cfg s193 f193 [r193] = true := by decide
private theorem c193 : ¬ Viable cfg r193 :=
  close_chunk cfg r193 s193 f193 k193
    (closed_cons c192 (closed_nil _))
private def r194 : St := ⟨487,[47,127,283,313,367,487],1,⟨630015100008486523252506828526943930941440,318511716716569016595436739303459940868495⟩⟩
private def f194 : List St := []
private def s194 : List Step := [
  .node 487 1297 [e119,e66,e23,e121],
  .node 563 1330 [e66],
  .node 733 1567 [],
  .node 733 1484 [e23,e121],
  .node 751 1728 [e121,e140,e162],
  .node 761 1768 [],
  .node 1523 1523 [],
  .node 1697 1697 [],
  .node 761 1470 [],
  .node 751 1475 [e121],
  .node 761 1453 [],
  .node 761 1224 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k194 : check cfg s194 f194 [r194] = true := by decide
private theorem c194 : ¬ Viable cfg r194 :=
  close_chunk cfg r194 s194 f194 k194
    (closed_nil _)
private def r195 : St := ⟨367,[47,61,127,283,313,367],1,⟨1291014549197718285353497599440458874880,654028165742441512516297205961930063385⟩⟩
private def f195 : List St := [r194]
private def s195 : List Step := [
  .node 367 1089 [e19,e22,e119,e66,e23,e121],
  .node 383 1367 [e22,e66,e23],
  .node 487 1710 [e66,e23,e138],
  .node 733 2051 [e23,e138],
  .node 751 2549 [e138,e146],
  .node 1531 2866 [e146],
  .node 2503 2952 [],
  .node 2503 2556 [],
  .node 1531 2175 [],
  .node 751 2042 [e138],
  .node 1531 2162 [],
  .node 1531 1744 [],
  .node 733 1577 [e23,e138],
  .node 751 1855 [e138],
  .node 1531 1923 [],
  .node 1531 1585 [],
  .node 751 1571 [e138],
  .node 1531 1578 [],
  .ref,
  .node 563 1076 [e66],
  .node 733 1198 [],
  .node 733 1186 [e23,e121],
  .node 751 1341 [e121],
  .node 761 1243 [],
  .node 761 1068 [],
  .node 751 1178 [e121],
  .node 761 1059 [],
  .node 761 978 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k195 : check cfg s195 f195 [r195] = true := by decide
private theorem c195 : ¬ Viable cfg r195 :=
  close_chunk cfg r195 s195 f195 k195
    (closed_cons c194 (closed_nil _))
private def r196 : St := ⟨313,[23,47,61,127,283,313],1,⟨3508191709776408384112765215870812160,1782093094666053167619338435863569655⟩⟩
private def f196 : List St := [r195]
private def s196 : List Step := [
  .node 313 899 [e18,e19,e22,e119,e23,e121],
  .ref,
  .node 383 1080 [e22,e23],
  .node 487 1283 [e23],
  .node 751 1455 [],
  .node 751 1165 [],
  .node 487 1035 [e119,e23,e121],
  .node 563 1003 [],
  .node 751 1105 [e121,e141],
  .node 761 972 [],
  .node 1103 1103 [],
  .node 761 905 [],
  .node 563 832 [],
  .node 751 930 [e121],
  .node 761 778 [],
  .node 761 772 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k196 : check cfg s196 f196 [r196] = true := by decide
private theorem c196 : ¬ Viable cfg r196 :=
  close_chunk cfg r196 s196 f196 k196
    (closed_cons c195 (closed_nil _))
private def r197 : St := ⟨733,[47,61,127,157,283,733],1,⟨3017849296532245928183016681494575841280,1531637845013449292889603360926820244285⟩⟩
private def f197 : List St := []
private def s197 : List Step := [
  .node 733 901 [e23,e121],
  .node 751 939 [e121],
  .node 761 761 [],
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k197 : check cfg s197 f197 [r197] = true := by decide
private theorem c197 : ¬ Viable cfg r197 :=
  close_chunk cfg r197 s197 f197 k197
    (closed_nil _)
private def r198 : St := ⟨761,[47,61,157,283,367,761],0,⟨3132971613021214437704984620298183639040,1590145156964849811581157104591146256345⟩⟩
private def f198 : List St := []
private def s198 : List Step := [
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k198 : check cfg s198 f198 [r198] = true := by decide
private theorem c198 : ¬ Viable cfg r198 :=
  close_chunk cfg r198 s198 f198 k198
    (closed_nil _)
private def r199 : St := ⟨367,[47,61,127,157,283,367],1,⟨4111511303177446768641712100128849920,2089546855407161381841205130868786145⟩⟩
private def f199 : List St := [r197,r198]
private def s199 : List Step := [
  .node 367 873 [e19,e22,e119,e66,e23,e121],
  .node 383 1042 [e22,e66,e23],
  .node 487 1230 [e66,e23],
  .node 733 1387 [e23],
  .node 751 1612 [e138],
  .node 1531 1626 [],
  .node 751 1377 [],
  .node 733 1121 [e23],
  .node 751 1244 [],
  .node 751 1114 [],
  .node 487 1001 [e119,e66,e23,e121,e163],
  .node 563 955 [e66],
  .node 733 1038 [],
  .node 733 1066 [e23,e121,e163],
  .node 751 1163 [e121,e163],
  .node 761 1006 [],
  .node 941 941 [],
  .node 761 913 [],
  .node 941 941 [],
  .node 751 1060 [e121,e163],
  .node 761 904 [],
  .node 941 941 [],
  .node 761 860 [],
  .node 941 941 [],
  .node 563 801 [e66],
  .node 733 820 [],
  .ref,
  .node 751 897 [e121],
  .node 761 761 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k199 : check cfg s199 f199 [r199] = true := by decide
private theorem c199 : ¬ Viable cfg r199 :=
  close_chunk cfg r199 s199 f199 k199
    (closed_cons c197 (closed_cons c198 (closed_nil _)))
private def r200 : St := ⟨283,[23,47,61,127,157,283],1,⟨11172585062982192306091608967741440,5693588161872374337441975833429935⟩⟩
private def f200 : List St := [r196,r199]
private def s200 : List Step := [
  .node 283 746 [e145,e18,e19,e22,e119],
  .ref,
  .ref,
  .node 383 866 [e22,e23],
  .node 487 993 [e23],
  .node 751 1049 [],
  .node 751 889 [],
  .node 487 819 [e119,e23,e121],
  .node 563 720 [],
  .node 751 834 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 657 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k200 : check cfg s200 f200 [r200] = true := by decide
private theorem c200 : ¬ Viable cfg r200 :=
  close_chunk cfg r200 s200 f200 k200
    (closed_cons c196 (closed_cons c199 (closed_nil _)))
private def r201 : St := ⟨761,[47,61,71,313,367,761],0,⟨3463919318622046948730159052019822755840,1758711781378084773939583652781020417795⟩⟩
private def f201 : List St := []
private def s201 : List Step := [
  .node 761 761 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k201 : check cfg s201 f201 [r201] = true := by decide
private theorem c201 : ¬ Viable cfg r201 :=
  close_chunk cfg r201 s201 f201 k201
    (closed_nil _)
private def r202 : St := ⟨367,[47,61,71,127,313,367],1,⟨4545825877456754525892597181128376320,2311053589195906404651226876190565595⟩⟩
private def f202 : List St := [r201]
private def s202 : List Step := [
  .node 367 855 [e19,e22,e119,e66,e23,e121],
  .node 383 1017 [e22,e66,e23],
  .node 487 1195 [e66,e23],
  .node 733 1335 [e23],
  .node 751 1552 [e138],
  .node 1531 1555 [],
  .node 751 1325 [],
  .node 733 1087 [e23],
  .node 751 1194 [],
  .node 751 1080 [],
  .node 487 977 [e119,e66,e23,e121],
  .node 563 918 [e66],
  .node 733 995 [],
  .node 733 1035 [e23,e121],
  .node 751 1119 [e121],
  .node 761 942 [],
  .node 761 868 [],
  .node 751 1029 [e121],
  .node 761 860 [],
  .node 761 830 [],
  .node 563 780 [e66],
  .node 733 792 [],
  .node 733 879 [e23,e121],
  .node 751 910 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 875 [e121],
  .node 761 761 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k202 : check cfg s202 f202 [r202] = true := by decide
private theorem c202 : ¬ Viable cfg r202 :=
  close_chunk cfg r202 s202 f202 k202
    (closed_cons c201 (closed_nil _))
private def r203 : St := ⟨313,[23,47,61,71,127,313],1,⟨12352787710480311211664666253066240,6297148744403014726570100480083285⟩⟩
private def f203 : List St := [r202]
private def s203 : List Step := [
  .node 313 733 [e18,e19,e22,e119],
  .ref,
  .node 383 849 [e22,e23],
  .node 487 969 [e23],
  .node 751 1019 [],
  .node 751 868 [],
  .node 487 800 [e119,e23,e121],
  .node 563 699 [],
  .node 751 811 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 643 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k203 : check cfg s203 f203 [r203] = true := by decide
private theorem c203 : ¬ Viable cfg r203 :=
  close_chunk cfg r203 s203 f203 k203
    (closed_cons c202 (closed_nil _))
private def r204 : St := ⟨157,[23,47,61,71,127,157],1,⟨39340088249937296852435242844160,20118686084354679637604154888445⟩⟩
private def f204 : List St := [r191,r193,r200,r203]
private def s204 : List Step := [
  .node 157 628 [e15,e16,e20,e145,e18,e19,e22,e119],
  .ref,
  .ref,
  .ref,
  .ref,
  .node 367 712 [e19,e22,e119],
  .node 383 825 [e22,e66,e23],
  .node 487 934 [e66,e23],
  .node 733 985 [e23],
  .node 751 1051 [],
  .node 751 980 [],
  .node 733 843 [e23],
  .node 751 864 [],
  .node 751 839 [],
  .node 487 776 [e119,e66,e23,e121],
  .node 563 653 [],
  .node 733 785 [e23,e121],
  .node 751 794 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 781 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 602 [],
  .node 383 703 [e22],
  .node 487 770 [e23],
  .node 751 774 [],
  .node 487 660 [e119],
  .node 563 563 [],
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k204 : check cfg s204 f204 [r204] = true := by decide
private theorem c204 : ¬ Viable cfg r204 :=
  close_chunk cfg r204 s204 f204 k204
    (closed_cons c191 (closed_cons c193 (closed_cons c200 (closed_cons c203 (closed_nil _)))))
private def r205 : St := ⟨487,[23,47,71,79,127,191,487],0,⟨23329170308013449151175775402065920,11919616710244708508605259078079545⟩⟩
private def f205 : List St := []
private def s205 : List Step := [
  .node 487 621 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k205 : check cfg s205 f205 [r205] = true := by decide
private theorem c205 : ¬ Viable cfg r205 :=
  close_chunk cfg r205 s205 f205 k205
    (closed_nil _)
private def r206 : St := ⟨191,[23,47,61,71,79,127,191],0,⟨47805676860683297440933965987840,24475598994342317266129895437535⟩⟩
private def f206 : List St := [r205]
private def s206 : List Step := [
  .node 191 598 [e20,e18,e22],
  .node 283 704 [e18,e22,e157],
  .node 367 815 [e22,e157,e66,e23],
  .node 487 919 [e157,e66,e23],
  .node 631 1004 [e66,e23],
  .node 733 1085 [e23],
  .node 751 1221 [],
  .node 751 1077 [],
  .node 733 968 [e23],
  .node 751 1028 [],
  .node 751 962 [],
  .node 631 857 [e66,e23],
  .node 733 887 [e23],
  .node 751 930 [],
  .node 751 882 [],
  .node 733 831 [e23],
  .node 751 849 [],
  .node 751 827 [],
  .node 487 760 [e157,e23],
  .node 631 793 [e23],
  .node 751 804 [],
  .node 751 762 [],
  .node 631 717 [],
  .node 367 668 [e22,e157],
  .node 487 721 [e157],
  .node 631 745 [e66],
  .node 733 748 [],
  .node 631 676 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k206 : check cfg s206 f206 [r206] = true := by decide
private theorem c206 : ¬ Viable cfg r206 :=
  close_chunk cfg r206 s206 f206 k206
    (closed_cons c205 (closed_nil _))
private def r207 : St := ⟨283,[23,47,61,79,127,283],1,⟨70712563689760710798048158023680,36264892750779454378611311040955⟩⟩
private def f207 : List St := []
private def s207 : List Step := [
  .node 283 556 [e18,e19,e22],
  .node 367 610 [e19,e22,e119],
  .node 383 692 [e22,e157],
  .node 487 765 [e157,e66,e23],
  .node 631 799 [e66,e23],
  .node 733 818 [e23],
  .node 751 844 [],
  .node 751 813 [],
  .node 733 772 [e23],
  .node 751 778 [],
  .node 751 768 [],
  .node 631 710 [],
  .node 487 643 [e119,e157],
  .node 563 563 [],
  .node 631 646 [],
  .node 563 563 [],
  .node 383 603 [e22],
  .node 487 633 [e157],
  .node 631 634 [],
  .node 487 571 [e119],
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k207 : check cfg s207 f207 [r207] = true := by decide
private theorem c207 : ¬ Viable cfg r207 :=
  close_chunk cfg r207 s207 f207 k207
    (closed_nil _)
private def r208 : St := ⟨127,[23,47,61,71,79,127],1,⟨248987900316058840838197739520,128144497352577577309580604385⟩⟩
private def f208 : List St := [r188,r204,r206,r207]
private def s208 : List Step := [
  .node 127 488 [e13,e144,e15,e16,e20,e18,e19,e22],
  .ref,
  .ref,
  .ref,
  .node 281 464 [e20,e18],
  .node 283 553 [e18,e22],
  .node 367 620 [e22],
  .node 487 666 [e157],
  .node 631 679 [],
  .node 487 573 [],
  .node 367 497 [e22],
  .node 487 501 [],
  .ref,
  .node 367 517 [e19,e22],
  .node 383 556 [e22],
  .node 487 577 [],
  .node 487 524 [],
  .node 383 512 [e22],
  .node 487 518 [],
  .node 487 489 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k208 : check cfg s208 f208 [r208] = true := by decide
private theorem c208 : ¬ Viable cfg r208 :=
  close_chunk cfg r208 s208 f208 k208
    (closed_cons c188 (closed_cons c204 (closed_cons c206 (closed_cons c207 (closed_nil _)))))
private def r209 : St := ⟨281,[23,61,71,157,281],0,⟨86671131925643107128021394391040,44514573147272952583990295461835⟩⟩
private def f209 : List St := []
private def s209 : List Step := [
  .node 281 347 [e20,e145],
  .node 283 376 [e145,e18],
  .node 313 418 [e18],
  .node 367 487 [e22],
  .node 487 561 [],
  .node 367 381 [],
  .node 313 361 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k209 : check cfg s209 f209 [r209] = true := by decide
private theorem c209 : ¬ Viable cfg r209 :=
  close_chunk cfg r209 s209 f209 k209
    (closed_nil _)
private def r210 : St := ⟨283,[23,47,61,157,283],1,⟨87285820804548377391340695060480,44831402849388774310566738845905⟩⟩
private def f210 : List St := []
private def s210 : List Step := [
  .node 283 433 [e145,e18,e19],
  .node 313 479 [e18,e19],
  .node 367 534 [e19,e22],
  .node 383 628 [e22],
  .node 487 695 [],
  .node 487 562 [],
  .node 383 524 [e22],
  .node 487 544 [],
  .node 367 454 [e19],
  .node 383 484 [],
  .node 383 448 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k210 : check cfg s210 f210 [r210] = true := by decide
private theorem c210 : ¬ Viable cfg r210 :=
  close_chunk cfg r210 s210 f210 k210
    (closed_nil _)
private def r211 : St := ⟨383,[23,47,61,71,157,383],0,⟨118020264749811890557305728532480,60672887955179860639388908049405⟩⟩
private def f211 : List St := []
private def s211 : List Step := [
  .node 383 401 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k211 : check cfg s211 f211 [r211] = true := by decide
private theorem c211 : ¬ Viable cfg r211 :=
  close_chunk cfg r211 s211 f211 k211
    (closed_nil _)
private def r212 : St := ⟨157,[23,47,61,71,157],1,⟨307344439452635131659650334720,158414851057910863288221692035⟩⟩
private def f212 : List St := [r209,r210,r211]
private def s212 : List Step := [
  .node 157 398 [e15,e16,e20,e145,e18,e19],
  .node 191 481 [e20,e145,e18],
  .node 283 560 [e145,e18,e22],
  .node 313 659 [e18,e22],
  .node 367 775 [e22,e66,e23],
  .node 487 880 [e66,e23],
  .node 733 926 [e23],
  .node 751 997 [],
  .node 751 919 [],
  .node 733 785 [e23],
  .node 751 794 [],
  .node 751 781 [],
  .node 487 710 [],
  .node 367 627 [e22],
  .node 487 676 [],
  .node 487 579 [],
  .node 313 540 [e18,e22],
  .node 367 612 [e22],
  .node 487 657 [],
  .node 487 555 [],
  .node 367 514 [e22],
  .node 487 521 [],
  .ref,
  .ref,
  .node 313 421 [e18,e19],
  .node 367 437 [e19],
  .node 383 459 [],
  .node 383 432 [],
  .node 367 405 [e19],
  .node 383 411 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k212 : check cfg s212 f212 [r212] = true := by decide
private theorem c212 : ¬ Viable cfg r212 :=
  close_chunk cfg r212 s212 f212 k212
    (closed_cons c209 (closed_cons c210 (closed_cons c211 (closed_nil _))))
private def r213 : St := ⟨79,[23,47,61,71,79],1,⟨1945217971219209694048419840,1009011790177776199288036255⟩⟩
private def f213 : List St := [r208,r212]
private def s213 : List Step := [
  .node 79 328 [e12,e13,e144,e15,e16,e20],
  .ref,
  .node 137 342 [e144,e20],
  .node 157 437 [e20,e145],
  .node 283 506 [e145,e22],
  .node 313 618 [e22,e120],
  .node 487 665 [e120],
  .node 547 716 [],
  .node 547 641 [],
  .node 487 513 [],
  .node 313 485 [],
  .node 283 361 [],
  .ref,
  .node 191 383 [e20,e18],
  .node 283 413 [e18],
  .node 367 426 [],
  .node 367 387 [],
  .node 281 281 [],
  .node 283 340 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k213 : check cfg s213 f213 [r213] = true := by decide
private theorem c213 : ¬ Viable cfg r213 :=
  close_chunk cfg r213 s213 f213 k213
    (closed_cons c208 (closed_cons c212 (closed_nil _)))
private def r214 : St := ⟨71,[5,23,47,61,71],1,⟨24315224640240121175605248,12772301141490837965671345⟩⟩
private def f214 : List St := [r213]
private def s214 : List Step := [
  .node 71 244 [e8,e12,e13,e15,e158,e161],
  .ref,
  .node 127 339 [e13,e15,e158,e161,e16,e20],
  .node 137 353 [e20],
  .node 283 372 [],
  .node 191 389 [e158,e20,e18],
  .node 229 363 [e20],
  .node 283 396 [],
  .node 283 414 [e18],
  .node 367 426 [],
  .node 367 392 [],
  .node 229 307 [e16,e20],
  .node 281 281 [],
  .node 283 314 [],
  .node 239 304 [e20],
  .node 283 310 [],
  .node 281 293 [e20],
  .node 283 296 [],
  .node 283 351 [],
  .node 137 232 [],
  .node 191 259 [e158],
  .node 229 229 [],
  .node 229 229 [],
  .node 239 239 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k214 : check cfg s214 f214 [r214] = true := by decide
private theorem c214 : ¬ Viable cfg r214 :=
  close_chunk cfg r214 s214 f214 k214
    (closed_cons c213 (closed_nil _))
private def r215 : St := ⟨383,[47,61,127,137,157,191,383],0,⟨5559226550775139292811329036793937920,2839840666318948021064267235633170995⟩⟩
private def f215 : List St := []
private def s215 : List Step := [
  .node 383 646 [e22,e120],
  .node 487 692 [e120],
  .node 547 741 [],
  .node 547 671 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k215 : check cfg s215 f215 [r215] = true := by decide
private theorem c215 : ¬ Viable cfg r215 :=
  close_chunk cfg r215 s215 f215 k215
    (closed_nil _)
private def r216 : St := ⟨487,[47,127,137,157,191,487],1,⟨7064850408276739517947730650925629440,3610972335502161060726627007188914555⟩⟩
private def f216 : List St := []
private def s216 : List Step := [
  .node 487 610 [e120,e119],
  .node 547 624 [e119],
  .node 563 563 [],
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k216 : check cfg s216 f216 [r216] = true := by decide
private theorem c216 : ¬ Viable cfg r216 :=
  close_chunk cfg r216 s216 f216 k216
    (closed_nil _)
private def r217 : St := ⟨547,[47,61,127,157,191,547],1,⟨7933479556835355032449500812924682240,4055855990800168583608757644624920455⟩⟩
private def f217 : List St := []
private def s217 : List Step := [
  .node 547 596 [e119],
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k217 : check cfg s217 f217 [r217] = true := by decide
private theorem c217 : ¬ Viable cfg r217 :=
  close_chunk cfg r217 s217 f217 k217
    (closed_nil _)
private def r218 : St := ⟨563,[61,127,137,157,191,563],0,⟨8165113996450985836316639522791096320,4174491632212970589710659147941188695⟩⟩
private def f218 : List St := []
private def s218 : List Step := [
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k218 : check cfg s218 f218 [r218] = true := by decide
private theorem c218 : ¬ Viable cfg r218 :=
  close_chunk cfg r218 s218 f218 k218
    (closed_nil _)
private def r219 : St := ⟨191,[47,61,127,137,157,191],1,⟨14477152475976925241696169366650880,7414727588300125381368843957266765⟩⟩
private def f219 : List St := [r215,r216,r217,r218]
private def s219 : List Step := [
  .node 191 588 [e16,e145,e19,e22,e120,e119],
  .node 281 593 [e145,e22,e120],
  .node 313 704 [e22,e120],
  .node 487 773 [e120],
  .node 547 863 [],
  .node 547 747 [],
  .node 487 620 [e120],
  .node 547 642 [],
  .node 547 603 [],
  .node 313 680 [e19,e22,e120,e119],
  .node 383 778 [e22,e120,e23],
  .node 487 865 [e120,e23],
  .node 547 978 [e23],
  .node 751 1040 [],
  .node 751 892 [],
  .node 547 837 [e23],
  .node 751 857 [],
  .node 751 783 [],
  .node 487 728 [e120,e119],
  .node 547 779 [e119,e23,e121],
  .node 563 647 [],
  .node 751 787 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 563 616 [],
  .node 547 708 [e119],
  .node 563 589 [],
  .node 563 578 [],
  .ref,
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k219 : check cfg s219 f219 [r219] = true := by decide
private theorem c219 : ¬ Viable cfg r219 :=
  close_chunk cfg r219 s219 f219 k219
    (closed_cons c215 (closed_cons c216 (closed_cons c217 (closed_cons c218 (closed_nil _)))))
private def r220 : St := ⟨157,[47,61,127,137,157],2,⟨75401835812379818967167548784640,38820563289529452258475622812915⟩⟩
private def f220 : List St := [r219]
private def s220 : List Step := [
  .node 157 482 [e15,e16,e145,e19],
  .ref,
  .node 281 457 [e145,e19],
  .node 313 516 [e19,e22],
  .node 383 578 [e22,e120],
  .node 487 616 [e120],
  .node 547 647 [],
  .node 547 589 [],
  .node 487 527 [],
  .node 383 480 [],
  .node 313 530 [e19,e22],
  .node 383 575 [e22,e120,e119],
  .node 487 602 [e120,e119],
  .node 547 623 [e119],
  .node 563 563 [],
  .node 563 563 [],
  .node 547 582 [e119],
  .node 563 563 [],
  .node 563 563 [],
  .node 487 540 [],
  .node 383 504 [e22],
  .node 487 508 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k220 : check cfg s220 f220 [r220] = true := by decide
private theorem c220 : ¬ Viable cfg r220 :=
  close_chunk cfg r220 s220 f220 k220
    (closed_cons c219 (closed_nil _))
private def r221 : St := ⟨137,[47,61,79,127,137],2,⟨477226808939112778273212334080,247264734328213071710035814095⟩⟩
private def f221 : List St := [r220]
private def s221 : List Step := [
  .node 137 396 [e144,e15,e16,e19],
  .ref,
  .node 191 464 [e16,e19],
  .node 281 434 [],
  .node 383 481 [],
  .node 281 354 [],
  .node 383 398 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k221 : check cfg s221 f221 [r221] = true := by decide
private theorem c221 : ¬ Viable cfg r221 :=
  close_chunk cfg r221 s221 f221 k221
    (closed_cons c220 (closed_nil _))
private def r222 : St := ⟨313,[23,47,61,127,191,313],2,⟨32940767227947496564439110008176640,16940217044802476236266044953463485⟩⟩
private def f222 : List St := []
private def s222 : List Step := [
  .node 313 567 [e18,e19,e22,e119],
  .node 367 624 [e19,e22,e119],
  .node 383 698 [e22,e119],
  .node 487 759 [e119,e66,e23],
  .node 563 629 [],
  .node 733 764 [e23,e121],
  .node 751 767 [e121],
  .node 761 761 [],
  .node 761 761 [],
  .node 751 760 [],
  .node 563 575 [],
  .node 487 655 [e119],
  .node 563 563 [],
  .node 563 563 [],
  .node 383 617 [e22,e119],
  .node 487 647 [e119],
  .node 563 563 [],
  .node 563 563 [],
  .node 487 583 [e119],
  .node 563 563 [],
  .node 563 563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k222 : check cfg s222 f222 [r222] = true := by decide
private theorem c222 : ¬ Viable cfg r222 :=
  close_chunk cfg r222 s222 f222 k222
    (closed_nil _)
private def r223 : St := ⟨191,[23,47,61,127,157,191],2,⟨104906901999832791606493980917760,54122099184672448039188642023845⟩⟩
private def f223 : List St := [r222]
private def s223 : List Step := [
  .node 191 515 [e16,e145,e18,e19,e22],
  .node 281 501 [e145,e18,e19,e22],
  .node 313 568 [e18,e19,e22],
  .node 367 636 [e19,e22],
  .node 383 733 [e22,e66],
  .node 487 806 [e66],
  .node 733 823 [],
  .node 733 733 [],
  .node 487 678 [],
  .node 383 628 [e22],
  .node 487 667 [],
  .node 487 588 [],
  .node 367 541 [e19,e22],
  .node 383 594 [e22],
  .node 487 629 [],
  .node 487 556 [],
  .node 383 534 [e22],
  .node 487 547 [],
  .node 487 504 [],
  .ref,
  .node 367 546 [e19,e22],
  .node 383 588 [e22,e119],
  .node 487 614 [e119],
  .node 563 563 [],
  .node 563 563 [],
  .node 487 558 [],
  .node 383 542 [e22],
  .node 487 552 [],
  .node 487 519 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k223 : check cfg s223 f223 [r223] = true := by decide
private theorem c223 : ¬ Viable cfg r223 :=
  close_chunk cfg r223 s223 f223 k223
    (closed_cons c222 (closed_nil _))
private def r224 : St := ⟨157,[23,47,61,127,157],3,⟨546390114582462456283822817280,283361775835981403346537392795⟩⟩
private def f224 : List St := [r223]
private def s224 : List Step := [
  .node 157 441 [e15,e16,e145,e18,e19,e164],
  .ref,
  .node 281 411 [e145,e18,e19],
  .node 313 439 [e18,e19],
  .node 367 462 [e19],
  .node 383 496 [e22],
  .node 487 501 [],
  .node 383 456 [],
  .node 367 421 [e19],
  .node 383 432 [],
  .node 383 417 [],
  .node 313 468 [e18,e19,e164],
  .node 367 491 [e19,e164,e22],
  .node 383 520 [e22],
  .node 487 529 [],
  .node 431 431 [],
  .node 487 492 [],
  .node 383 486 [],
  .node 431 431 [],
  .node 367 454 [e19,e164],
  .node 383 468 [],
  .node 431 431 [],
  .node 383 450 [],
  .node 431 431 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k224 : check cfg s224 f224 [r224] = true := by decide
private theorem c224 : ¬ Viable cfg r224 :=
  close_chunk cfg r224 s224 f224 k224
    (closed_cons c223 (closed_nil _))
private def r225 : St := ⟨127,[23,47,61,79,127],3,⟨3458165282167483900530524160,1804852075388416581825078935⟩⟩
private def f225 : List St := [r221,r224]
private def s225 : List Step := [
  .node 127 375 [e13,e144,e15,e16,e18],
  .ref,
  .ref,
  .node 191 427 [e16,e18,e19],
  .node 281 396 [e18,e19],
  .node 367 402 [e19],
  .node 383 408 [],
  .node 383 399 [],
  .node 367 438 [e19],
  .node 383 449 [],
  .node 383 435 [],
  .node 281 338 [],
  .node 367 376 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k225 : check cfg s225 f225 [r225] = true := by decide
private theorem c225 : ¬ Viable cfg r225 :=
  close_chunk cfg r225 s225 f225 k225
    (closed_cons c221 (closed_cons c224 (closed_nil _)))
private def r226 : St := ⟨79,[23,47,61,79],3,⟨27016916266933467972894720,14211433664475721116732905⟩⟩
private def f226 : List St := [r225]
private def s226 : List Step := [
  .node 79 277 [e10,e12,e13,e144,e15],
  .node 107 242 [e12,e144],
  .node 127 360 [e144],
  .node 157 444 [e145,e18],
  .node 313 485 [e18],
  .node 367 528 [e22],
  .node 487 544 [],
  .node 367 464 [],
  .node 157 281 [],
  .ref,
  .node 137 277 [e144,e15],
  .node 157 325 [e15,e16,e145],
  .node 191 379 [e16,e145],
  .node 281 311 [],
  .node 313 396 [e19],
  .node 383 399 [],
  .node 281 281 [],
  .node 313 328 [],
  .node 191 305 [e16],
  .node 281 281 [],
  .node 157 317 [e15,e16,e145],
  .node 191 356 [e16,e145],
  .node 281 298 [],
  .node 313 366 [],
  .node 281 281 [],
  .node 313 318 [],
  .node 191 300 [e16],
  .node 281 281 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k226 : check cfg s226 f226 [r226] = true := by decide
private theorem c226 : ¬ Viable cfg r226 :=
  close_chunk cfg r226 s226 f226 k226
    (closed_cons c225 (closed_nil _))
private def r227 : St := ⟨137,[5,47,61,137],2,⟨46604180560460232253243392,24645144456116123961929215⟩⟩
private def f227 : List St := []
private def s227 : List Step := [
  .node 137 206 [e160,e15],
  .node 179 179 [],
  .node 191 210 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k227 : check cfg s227 f227 [r227] = true := by decide
private theorem c227 : ¬ Viable cfg r227 :=
  close_chunk cfg r227 s227 f227 k227
    (closed_nil _)
private def r228 : St := ⟨179,[23,47,61,179],1,⟨60788061600600302939013120,32200590201786760505002405⟩⟩
private def f228 : List St := []
private def s228 : List Step := [
  .node 179 179 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k228 : check cfg s228 f228 [r228] = true := by decide
private theorem c228 : ¬ Viable cfg r228 :=
  close_chunk cfg r228 s228 f228 k228
    (closed_nil _)
private def r229 : St := ⟨191,[5,23,47,61,191],2,⟨64840599040640323134947328,34359288986264085231594745⟩⟩
private def f229 : List St := []
private def s229 : List Step := [
  .node 191 228 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k229 : check cfg s229 f229 [r229] = true := by decide
private theorem c229 : ¬ Viable cfg r229 :=
  close_chunk cfg r229 s229 f229 k229
    (closed_nil _)
private def r230 : St := ⟨61,[5,23,47,61],3,⟨337711453336668349661184,179891565373110393882695⟩⟩
private def f230 : List St := [r214,r226,r227,r228,r229]
private def s230 : List Step := [
  .node 61 222 [e7,e8,e9,e10,e12,e13,e160,e15],
  .ref,
  .ref,
  .node 89 192 [e12,e13,e15],
  .node 127 272 [e13,e15],
  .node 137 271 [],
  .node 191 298 [],
  .node 137 154 [],
  .node 191 193 [],
  .node 107 180 [e12],
  .node 127 261 [e158],
  .node 229 229 [],
  .node 127 289 [e13,e160,e15,e158,e161,e165,e16],
  .node 137 292 [e160,e15,e161,e16],
  .node 179 185 [],
  .node 191 320 [e161,e16],
  .node 239 275 [],
  .node 281 281 [],
  .node 239 246 [],
  .node 281 281 [],
  .node 179 221 [e15],
  .node 191 233 [],
  .node 191 313 [e158,e161,e16],
  .node 229 277 [],
  .node 239 275 [],
  .node 281 281 [],
  .node 229 258 [],
  .node 239 256 [],
  .node 269 269 [],
  .node 281 281 [],
  .ref,
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k230 : check cfg s230 f230 [r230] = true := by decide
private theorem c230 : ¬ Viable cfg r230 :=
  close_chunk cfg r230 s230 f230 k230
    (closed_cons c214 (closed_cons c226 (closed_cons c227 (closed_cons c228 (closed_cons c229 (closed_nil _))))))
private def r231 : St := ⟨157,[23,31,47,71,127,157],1,⟨634517552418343497619923271680,329814525973027535042691063745⟩⟩
private def f231 : List St := []
private def s231 : List Step := [
  .node 157 363 [e15,e16,e20,e145],
  .node 191 420 [e20,e145,e18],
  .node 283 457 [e145,e18],
  .node 313 503 [e18],
  .node 367 554 [],
  .node 367 480 [],
  .node 313 445 [e18],
  .node 367 465 [],
  .node 367 430 [],
  .node 281 318 [e20,e145],
  .node 283 328 [e145],
  .node 313 333 [],
  .node 313 319 [],
  .node 283 381 [e145,e18],
  .node 313 398 [e18,e19],
  .node 367 407 [e19],
  .node 383 416 [],
  .node 383 402 [],
  .node 367 384 [e19],
  .node 383 384 [],
  .node 313 373 [e18],
  .node 367 374 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k231 : check cfg s231 f231 [r231] = true := by decide
private theorem c231 : ¬ Viable cfg r231 :=
  close_chunk cfg r231 s231 f231 k231
    (closed_nil _)
private def r232 : St := ⟨127,[23,31,47,71,79,127],1,⟨4015933876065465174809640960,2100729464796353726386567285⟩⟩
private def f232 : List St := [r231]
private def s232 : List Step := [
  .node 127 311 [e13,e144,e15,e16,e20],
  .node 137 318 [e144,e20],
  .node 157 383 [e20,e145],
  .node 283 413 [e145],
  .node 313 449 [],
  .node 313 401 [],
  .node 283 327 [],
  .ref,
  .node 191 348 [e20],
  .node 283 365 [],
  .node 281 281 [],
  .node 283 317 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k232 : check cfg s232 f232 [r232] = true := by decide
private theorem c232 : ¬ Viable cfg r232 :=
  close_chunk cfg r232 s232 f232 k232
    (closed_cons c231 (closed_nil _))
private def r233 : St := ⟨79,[23,31,47,71,79],1,⟨31374483406761446678200320,16541176888160265562098955⟩⟩
private def f233 : List St := [r232]
private def s233 : List Step := [
  .node 79 227 [e12,e13,e144,e15],
  .ref,
  .node 137 209 [e144],
  .node 157 236 [],
  .node 157 250 [e15],
  .node 191 270 [],
  .node 191 236 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k233 : check cfg s233 f233 [r233] = true := by decide
private theorem c233 : ¬ Viable cfg r233 :=
  close_chunk cfg r233 s233 f233 k233
    (closed_cons c232 (closed_nil _))
private def r234 : St := ⟨71,[5,23,31,47,71],1,⟨392181042584518083477504,209381985926079310912645⟩⟩
private def f234 : List St := [r233]
private def s234 : List Step := [
  .node 71 183 [e8,e12,e13],
  .ref,
  .node 127 242 [e13,e15,e158,e161],
  .node 137 228 [],
  .node 191 255 [e158],
  .node 229 229 [],
  .node 229 229 [],
  .node 239 239 [],
  .node 137 157 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k234 : check cfg s234 f234 [r234] = true := by decide
private theorem c234 : ¬ Viable cfg r234 :=
  close_chunk cfg r234 s234 f234 k234
    (closed_cons c233 (closed_nil _))
private def r235 : St := ⟨79,[23,31,47,79],3,⟨435756713982797870530560,232974322368454444536605⟩⟩
private def f235 : List St := []
private def s235 : List Step := [
  .node 79 209 [e10,e12,e13,e144,e15],
  .node 107 166 [e12,e144],
  .node 127 239 [e144],
  .node 157 271 [],
  .node 157 170 [],
  .node 127 271 [e13,e144,e15],
  .node 137 271 [e144,e15],
  .node 157 308 [e15,e16],
  .node 191 344 [e16,e145],
  .node 281 281 [],
  .node 313 352 [],
  .node 281 281 [],
  .node 191 291 [e16],
  .node 281 281 [],
  .node 157 303 [e15,e16],
  .node 191 332 [e16,e145],
  .node 281 281 [],
  .node 313 336 [],
  .node 281 281 [],
  .node 191 289 [e16],
  .node 281 281 [],
  .node 137 191 [e144,e15],
  .node 157 203 [e15],
  .node 191 207 [],
  .node 191 192 [],
  .node 157 222 [e15],
  .node 191 229 [],
  .node 191 213 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k235 : check cfg s235 f235 [r235] = true := by decide
private theorem c235 : ¬ Viable cfg r235 :=
  close_chunk cfg r235 s235 f235 k235
    (closed_nil _)
private def r236 : St := ⟨47,[5,23,31,47],3,⟨5446958924784973381632,2949042055296891702995⟩⟩
private def f236 : List St := [r181,r184,r230,r234,r235]
private def s236 : List Step := [
  .node 47 176 [e5,e6,e11,e7,e8,e9,e10,e12,e13],
  .ref,
  .ref,
  .ref,
  .ref,
  .ref,
  .node 89 140 [e12,e13],
  .node 127 190 [e13],
  .node 137 151 [],
  .node 137 137 [],
  .node 107 131 [e12],
  .node 127 178 [],
  .node 127 220 [e13,e160,e15],
  .node 137 204 [e160,e15],
  .node 179 179 [],
  .node 191 207 [],
  .node 179 179 [],
  .node 191 226 [],
  .node 137 154 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k236 : check cfg s236 f236 [r236] = true := by decide
private theorem c236 : ¬ Viable cfg r236 :=
  close_chunk cfg r236 s236 f236 k236
    (closed_cons c181 (closed_cons c184 (closed_cons c230 (closed_cons c234 (closed_cons c235 (closed_nil _))))))
private def r237 : St := ⟨79,[23,53,61,79],1,⟨30394030800300151469506560,16025659238664111046528595⟩⟩
private def f237 : List St := []
private def s237 : List Step := [
  .node 79 189 [e12,e13,e144],
  .node 127 266 [e13,e144,e15,e142],
  .node 137 263 [e144,e142],
  .node 157 318 [e142,e145],
  .node 211 365 [e145],
  .node 313 387 [],
  .node 313 320 [],
  .node 211 283 [],
  .node 157 310 [e15,e142],
  .node 191 355 [e142,e145],
  .node 211 417 [e145,e18],
  .node 313 448 [e18,e143],
  .node 367 475 [e143],
  .node 421 496 [e22],
  .node 487 501 [],
  .node 421 456 [],
  .node 367 430 [e143],
  .node 421 432 [],
  .node 313 367 [e18],
  .node 367 367 [],
  .node 211 343 [e145],
  .node 313 351 [],
  .node 191 289 [e142],
  .node 211 319 [],
  .node 211 281 [],
  .node 137 156 [],
  .node 157 199 [e15],
  .node 191 202 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k237 : check cfg s237 f237 [r237] = true := by decide
private theorem c237 : ¬ Viable cfg r237 :=
  close_chunk cfg r237 s237 f237 k237
    (closed_nil _)
private def r238 : St := ⟨61,[5,23,53,61],1,⟨379925385003751893368832,202856446059039380335805⟩⟩
private def f238 : List St := [r237]
private def s238 : List Step := [
  .node 61 152 [e8,e12,e13],
  .ref,
  .node 127 201 [e13,e15],
  .node 137 171 [],
  .node 191 204 [],
  .node 137 137 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k238 : check cfg s238 f238 [r238] = true := by decide
private theorem c238 : ¬ Viable cfg r238 :=
  close_chunk cfg r238 s238 f238 k238
    (closed_cons c237 (closed_nil _))
private def r239 : St := ⟨53,[5,23,31,53],1,⟨6127828790383095054336,3325515509164580005505⟩⟩
private def f239 : List St := [r238]
private def s239 : List Step := [
  .node 53 127 [e6,e11,e8,e12],
  .node 59 127 [e11,e12],
  .node 61 164 [e12],
  .node 127 243 [e142],
  .node 211 255 [],
  .node 127 162 [],
  .ref,
  .node 79 141 [e12,e13],
  .node 127 187 [e13,e144],
  .node 137 153 [],
  .node 157 197 [e15],
  .node 191 199 [],
  .node 137 137 [],
  .node 127 151 [e13],
  .node 137 137 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k239 : check cfg s239 f239 [r239] = true := by decide
private theorem c239 : ¬ Viable cfg r239 :=
  close_chunk cfg r239 s239 f239 k239
    (closed_cons c238 (closed_nil _))
private def r240 : St := ⟨191,[23,61,71,79,127,191],1,⟨995951601264235363352790958080,520757425411538665236806285905⟩⟩
private def f240 : List St := []
private def s240 : List Step := [
  .node 191 306 [e20],
  .node 283 311 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k240 : check cfg s240 f240 [r240] = true := by decide
private theorem c240 : ¬ Viable cfg r240 :=
  close_chunk cfg r240 s240 f240 k240
    (closed_nil _)
private def r241 : St := ⟨127,[23,61,71,79,127],2,⟨5187247923251225850795786240,2726478667076118666161289455⟩⟩
private def f241 : List St := [r240]
private def s241 : List Step := [
  .node 127 281 [e13,e144,e15],
  .node 137 282 [e144,e15],
  .node 157 332 [e15,e20,e145],
  .node 191 389 [e20,e145],
  .node 283 420 [e145],
  .node 313 460 [],
  .node 313 408 [],
  .node 283 344 [e145],
  .node 313 353 [],
  .node 313 336 [],
  .node 191 313 [e20],
  .node 283 321 [],
  .node 157 323 [e15,e20,e145],
  .node 191 365 [e20,e145],
  .node 283 386 [e145,e18,e19],
  .node 313 405 [e18,e19],
  .node 367 416 [e19],
  .node 383 428 [],
  .node 383 411 [],
  .node 367 390 [e19],
  .node 383 392 [],
  .node 383 387 [],
  .node 313 377 [e18],
  .node 367 380 [],
  .node 283 330 [e145],
  .node 313 334 [],
  .node 313 324 [],
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k241 : check cfg s241 f241 [r241] = true := by decide
private theorem c241 : ¬ Viable cfg r241 :=
  close_chunk cfg r241 s241 f241 k241
    (closed_cons c240 (closed_nil _))
private def r242 : St := ⟨79,[23,61,71,79],2,⟨40525374400400201959342080,21468335961229280835915665⟩⟩
private def f242 : List St := [r241]
private def s242 : List Step := [
  .node 79 208 [e12,e13,e144,e15],
  .ref,
  .node 137 186 [e144],
  .node 157 198 [e15],
  .node 191 202 [],
  .node 157 223 [e15],
  .node 191 233 [],
  .node 191 212 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k242 : check cfg s242 f242 [r242] = true := by decide
private theorem c242 : ¬ Viable cfg r242 :=
  close_chunk cfg r242 s242 f242 k242
    (closed_cons c241 (closed_nil _))
private def r243 : St := ⟨71,[5,23,61,71],2,⟨506567180005002524491776,271751088116826339695135⟩⟩
private def f243 : List St := [r242]
private def s243 : List Step := [
  .node 71 171 [e8,e9,e12,e13],
  .ref,
  .node 89 127 [e12],
  .node 127 185 [],
  .node 127 220 [e13,e160,e15],
  .node 137 201 [e15],
  .node 191 204 [],
  .node 179 179 [],
  .node 191 227 [],
  .node 137 144 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k243 : check cfg s243 f243 [r243] = true := by decide
private theorem c243 : ¬ Viable cfg r243 :=
  close_chunk cfg r243 s243 f243 k243
    (closed_cons c242 (closed_nil _))
private def r244 : St := ⟨107,[5,23,61,107],1,⟨759850770007503786737664,409540372232400258413795⟩⟩
private def f244 : List St := []
private def s244 : List Step := [
  .node 107 127 [e12],
  .node 127 161 [e13],
  .node 137 137 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k244 : check cfg s244 f244 [r244] = true := by decide
private theorem c244 : ¬ Viable cfg r244 :=
  close_chunk cfg r244 s244 f244 k244
    (closed_nil _)
private def r245 : St := ⟨127,[5,23,61,127],4,⟨900563875564448932429824,486089974518830213257495⟩⟩
private def f245 : List St := []
private def s245 : List Step := [
  .node 127 204 [e13,e160,e15],
  .node 137 186 [e160],
  .node 179 179 [],
  .node 179 179 [],
  .node 191 207 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k245 : check cfg s245 f245 [r245] = true := by decide
private theorem c245 : ¬ Viable cfg r245 :=
  close_chunk cfg r245 s245 f245 k245
    (closed_nil _)
private def r246 : St := ⟨61,[5,23,61],4,⟨7035655277847257284608,3827480114321497742185⟩⟩
private def f246 : List St := [r243,r244,r245]
private def s246 : List Step := [
  .node 61 166 [e7,e8,e9,e10,e12,e13],
  .ref,
  .node 79 195 [e10,e12,e13,e144,e15],
  .node 107 149 [e12,e13],
  .node 127 215 [e13,e144,e15],
  .node 137 177 [e144],
  .node 157 205 [],
  .node 157 237 [e15],
  .node 191 256 [],
  .node 191 222 [],
  .node 137 137 [],
  .node 127 251 [e13,e144,e15],
  .node 137 242 [e144,e15],
  .node 157 274 [e15],
  .node 191 301 [],
  .node 191 259 [],
  .node 157 274 [e15],
  .node 191 296 [],
  .node 191 263 [],
  .node 137 175 [e144],
  .node 157 181 [],
  .node 157 204 [e15],
  .node 191 207 [],
  .node 191 196 [],
  .node 89 129 [e12],
  .node 127 174 [e13],
  .node 137 137 [],
  .ref,
  .ref,
  .node 137 143 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k246 : check cfg s246 f246 [r246] = true := by decide
private theorem c246 : ¬ Viable cfg r246 :=
  close_chunk cfg r246 s246 f246 k246
    (closed_cons c243 (closed_cons c244 (closed_cons c245 (closed_nil _))))
private def r247 : St := ⟨71,[5,23,31,71],2,⟨8170438387177460072448,4454935870767644913035⟩⟩
private def f247 : List St := []
private def s247 : List Step := [
  .node 71 138 [e8,e9,e12,e13],
  .node 79 162 [e12,e13,e144],
  .node 127 206 [e13,e144,e15],
  .node 137 184 [e144],
  .node 157 195 [e15],
  .node 191 197 [],
  .node 157 220 [e15],
  .node 191 229 [],
  .node 191 210 [],
  .node 137 137 [],
  .node 157 163 [],
  .node 89 117 [],
  .node 127 169 [e13],
  .node 137 142 [],
  .node 137 137 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k247 : check cfg s247 f247 [r247] = true := by decide
private theorem c247 : ¬ Viable cfg r247 :=
  close_chunk cfg r247 s247 f247 k247
    (closed_nil _)
private def r248 : St := ⟨79,[23,31,79],4,⟨9078264874641622302720,4956900475924562649715⟩⟩
private def f248 : List St := []
private def s248 : List Step := [
  .node 79 159 [e10,e12,e13,e144],
  .node 107 127 [e12],
  .node 127 147 [e13],
  .node 137 137 [],
  .node 127 194 [e13,e144,e15],
  .node 137 174 [e144],
  .node 157 179 [],
  .node 157 202 [e15],
  .node 191 204 [],
  .node 191 194 [],
  .node 137 137 [],
  .node 157 159 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k248 : check cfg s248 f248 [r248] = true := by decide
private theorem c248 : ¬ Viable cfg r248 :=
  close_chunk cfg r248 s248 f248 k248
    (closed_nil _)
private def r249 : St := ⟨127,[5,23,31,127],4,⟨14525223799426595684352,7968688106866069069795⟩⟩
private def f249 : List St := []
private def s249 : List Step := [
  .node 127 165 [e13],
  .node 137 142 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k249 : check cfg s249 f249 [r249] = true := by decide
private theorem c249 : ¬ Viable cfg r249 :=
  close_chunk cfg r249 s249 f249 k249
    (closed_nil _)
private def r250 : St := ⟨31,[5,23,31],4,⟨113478310933020278784,62745575644614717085⟩⟩
private def f250 : List St := [r236,r239,r246,r247,r248,r249]
private def s250 : List Step := [
  .node 31 139 [e4,e5,e6,e11,e7,e8,e9,e10,e12,e13],
  .ref,
  .ref,
  .node 59 143 [e11,e7,e10,e12,e13],
  .node 61 178 [e7,e10,e12,e13],
  .node 71 187 [e12,e13],
  .node 127 263 [e13,e15],
  .node 137 259 [],
  .node 191 285 [e20],
  .node 283 286 [],
  .node 137 155 [],
  .node 107 127 [e12],
  .node 127 182 [],
  .node 127 232 [e13,e15],
  .node 137 216 [e15],
  .node 191 226 [],
  .node 191 243 [],
  .node 137 151 [],
  .node 71 143 [e12,e13],
  .node 127 185 [e13],
  .node 137 153 [],
  .node 137 137 [],
  .node 107 122 [],
  .node 127 176 [e13],
  .node 137 150 [],
  .node 137 137 [],
  .ref,
  .ref,
  .ref,
  .node 89 127 [e12],
  .node 127 128 [],
  .node 107 121 [],
  .ref,
  .node 137 137 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k250 : check cfg s250 f250 [r250] = true := by decide
private theorem c250 : ¬ Viable cfg r250 :=
  close_chunk cfg r250 s250 f250 k250
    (closed_cons c236 (closed_cons c239 (closed_cons c246 (closed_cons c247 (closed_cons c248 (closed_cons c249 (closed_nil _)))))))
private def r251 : St := ⟨23,[5,23],4,⟨3546197216656883712,2024050827245636035⟩⟩
private def f251 : List St := [r159,r250]
private def s251 : List Step := [
  .node 23 103 [e3,e2,e4,e5,e6,e7,e8,e9],
  .ref,
  .ref,
  .node 47 125 [e5,e6,e7,e8,e9,e10],
  .node 53 104 [e8],
  .node 79 116 [],
  .node 59 127 [e7,e12],
  .node 71 119 [],
  .node 127 127 [],
  .node 71 119 [e8],
  .node 79 127 [e12],
  .node 127 142 [e13],
  .node 137 137 [],
  .node 79 127 [e10,e12],
  .node 107 107 [],
  .node 127 142 [e13],
  .node 137 137 [],
  .node 89 89 [],
  .node 107 107 [],
  .node 53 76 [e6],
  .node 59 59 [],
  .node 59 97 [e7],
  .node 71 73 [],
  .node 71 90 [e8,e9],
  .node 79 95 [],
  .node 89 89 [],
  .node 79 109 [e10],
  .node 107 107 [],
  .node 89 89 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k251 : check cfg s251 f251 [r251] = true := by decide
private theorem c251 : ¬ Viable cfg r251 :=
  close_chunk cfg r251 s251 f251 k251
    (closed_cons c159 (closed_cons c250 (closed_nil _)))
private def r252 : St := ⟨61,[29,61],4,⟨8794569097309071605760,4825953187622758022755⟩⟩
private def f252 : List St := []
private def s252 : List Step := [
  .node 61 129 [e7,e10,e12],
  .node 71 127 [e12],
  .node 127 158 [],
  .node 107 107 [],
  .node 127 155 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k252 : check cfg s252 f252 [r252] = true := by decide
private theorem c252 : ¬ Viable cfg r252 :=
  close_chunk cfg r252 s252 f252 k252
    (closed_nil _)
private def r253 : St := ⟨31,[29,31],4,⟨141847888666275348480,79113986682340295455⟩⟩
private def f253 : List St := [r252]
private def s253 : List Step := [
  .node 31 127 [e4,e5,e11,e7,e10,e12],
  .node 47 136 [e5,e11,e7,e10,e12],
  .node 53 127 [e11,e12],
  .node 61 150 [e12],
  .node 127 214 [e142],
  .node 211 215 [],
  .node 127 149 [],
  .node 61 167 [e7,e10,e12],
  .node 71 173 [e12,e14],
  .node 127 238 [e14,e15],
  .node 173 197 [],
  .node 191 253 [],
  .node 173 173 [],
  .node 107 127 [e12],
  .node 127 161 [],
  .node 127 214 [e14,e15],
  .node 173 180 [],
  .node 191 219 [],
  .node 71 133 [e12],
  .node 127 171 [],
  .node 107 112 [],
  .node 127 166 [],
  .node 53 107 [e11],
  .node 61 127 [e12],
  .node 127 137 [],
  .ref,
  .node 71 122 [],
  .node 107 107 [],
  .node 127 128 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k253 : check cfg s253 f253 [r253] = true := by decide
private theorem c253 : ¬ Viable cfg r253 :=
  close_chunk cfg r253 s253 f253 k253
    (closed_cons c252 (closed_nil _))
private def r254 : St := ⟨29,[29],4,⟨4432746520821104640,2552064086527106305⟩⟩
private def f254 : List St := [r253]
private def s254 : List Step := [
  .node 29 79 [e2,e4,e5,e7],
  .ref,
  .node 47 96 [e5,e7],
  .node 53 53 [],
  .node 71 73 [],
  .node 53 53 [],
  .node 71 71 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k254 : check cfg s254 f254 [r254] = true := by decide
private theorem c254 : ¬ Viable cfg r254 :=
  close_chunk cfg r254 s254 f254 k254
    (closed_cons c253 (closed_nil _))
private def r255 : St := ⟨61,[5,47,61],4,⟨14071310555694514569216,7821372407526538864465⟩⟩
private def f255 : List St := []
private def s255 : List Step := [
  .node 61 132 [e7,e8,e9,e10,e12],
  .node 71 129 [e8,e9,e12],
  .node 79 150 [e12],
  .node 127 189 [e144],
  .node 157 197 [e15],
  .node 191 199 [],
  .node 89 89 [],
  .node 127 158 [],
  .node 79 149 [e10,e12],
  .node 107 127 [e12],
  .node 127 130 [],
  .node 127 181 [e144],
  .node 157 185 [],
  .node 89 117 [],
  .node 107 109 [],
  .node 127 155 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k255 : check cfg s255 f255 [r255] = true := by decide
private theorem c255 : ¬ Viable cfg r255 :=
  close_chunk cfg r255 s255 f255 k255
    (closed_nil _)
private def r256 : St := ⟨79,[31,47,79],4,⟨18156529749283244605440,10129318363845845414635⟩⟩
private def f256 : List St := []
private def s256 : List Step := [
  .node 79 127 [e10,e12],
  .node 107 107 [],
  .node 127 148 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k256 : check cfg s256 f256 [r256] = true := by decide
private theorem c256 : ¬ Viable cfg r256 :=
  close_chunk cfg r256 s256 f256 k256
    (closed_nil _)
private def r257 : St := ⟨107,[5,31,47,107],1,⟨24511315161532380217344,13719456518120322270455⟩⟩
private def f257 : List St := []
private def s257 : List Step := [
  .node 107 107 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k257 : check cfg s257 f257 [r257] = true := by decide
private theorem c257 : ¬ Viable cfg r257 :=
  close_chunk cfg r257 s257 f257 k257
    (closed_nil _)
private def r258 : St := ⟨127,[5,31,47,127],4,⟨29050447598853191368704,16283840914030662881755⟩⟩
private def f258 : List St := []
private def s258 : List Step := [
  .node 127 131 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k258 : check cfg s258 f258 [r258] = true := by decide
private theorem c258 : ¬ Viable cfg r258 :=
  close_chunk cfg r258 s258 f258 k258
    (closed_nil _)
private def r259 : St := ⟨47,[5,31,47],4,⟨226956621866040557568,128219219795517030565⟩⟩
private def f259 : List St := [r255,r256,r257,r258]
private def s259 : List Step := [
  .node 47 127 [e5,e6,e11,e7,e8,e9,e10,e12],
  .node 53 114 [e6,e11,e8],
  .node 59 112 [e11],
  .node 61 127 [e12],
  .node 127 147 [],
  .node 61 127 [e8,e12],
  .node 79 129 [e12],
  .node 127 170 [e144],
  .node 157 174 [],
  .node 127 140 [],
  .node 79 127 [e12],
  .node 127 128 [],
  .node 59 127 [e11,e7,e10,e12],
  .node 61 135 [e7,e10,e12],
  .node 71 131 [e12],
  .node 127 169 [],
  .node 107 107 [],
  .node 127 164 [],
  .node 71 127 [e12],
  .node 127 130 [],
  .node 107 107 [],
  .node 127 134 [],
  .ref,
  .node 71 127 [e8,e9,e12],
  .node 79 127 [e12],
  .node 127 149 [],
  .node 89 89 [],
  .node 127 128 [],
  .ref,
  .node 89 95 [],
  .ref,
  .ref
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k259 : check cfg s259 f259 [r259] = true := by decide
private theorem c259 : ¬ Viable cfg r259 :=
  close_chunk cfg r259 s259 f259 k259
    (closed_cons c255 (closed_cons c256 (closed_cons c257 (closed_cons c258 (closed_nil _)))))
private def r260 : St := ⟨61,[5,61],5,⟨293152303243635720192,166412178883543380095⟩⟩
private def f260 : List St := []
private def s260 : List Step := [
  .node 61 126 [e7,e8,e9,e10],
  .node 71 120 [e8,e9,e10],
  .node 79 127 [e10,e12],
  .node 107 107 [],
  .node 127 139 [],
  .node 89 89 [],
  .node 107 107 [],
  .node 79 127 [e10,e12],
  .node 107 107 [],
  .node 127 140 [],
  .node 89 89 [],
  .node 107 107 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k260 : check cfg s260 f260 [r260] = true := by decide
private theorem c260 : ¬ Viable cfg r260 :=
  close_chunk cfg r260 s260 f260 k260
    (closed_nil _)
private def r261 : St := ⟨31,[5,31],5,⟨4728262955542511616,2728068506287596395⟩⟩
private def f261 : List St := [r259,r260]
private def s261 : List Step := [
  .node 31 110 [e4,e5,e6,e11,e7,e8,e9,e10],
  .ref,
  .node 53 89 [e6,e11,e7,e8,e9],
  .node 59 72 [e11],
  .node 61 87 [],
  .node 61 105 [e7,e8,e9],
  .node 71 71 [],
  .node 79 119 [],
  .node 89 89 [],
  .node 71 71 [],
  .node 79 93 [],
  .node 89 89 [],
  .node 59 107 [e11,e7,e10],
  .node 61 127 [e7,e10,e12],
  .node 71 121 [],
  .node 107 107 [],
  .node 127 127 [],
  .node 71 92 [],
  .node 107 107 [],
  .ref,
  .node 71 101 [e8,e9],
  .node 79 108 [e10],
  .node 107 107 [],
  .node 89 89 [],
  .node 79 117 [e10],
  .node 107 107 [],
  .node 89 89 [],
  .node 107 107 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k261 : check cfg s261 f261 [r261] = true := by decide
private theorem c261 : ¬ Viable cfg r261 :=
  close_chunk cfg r261 s261 f261 k261
    (closed_cons c259 (closed_cons c260 (closed_nil _)))
private def r262 : St := ⟨5,[5],5,⟨147758217360703488,88002209880245045⟩⟩
private def f262 : List St := [r251,r254,r261]
private def s262 : List Step := [
  .node 5 75 [e1,e3,e2,e4,e5,e6,e7],
  .ref,
  .ref,
  .ref,
  .node 47 85 [e5,e6,e7,e8],
  .node 53 53 [],
  .node 59 72 [e7],
  .node 71 71 [],
  .node 71 71 [],
  .node 79 87 [],
  .node 53 53 [],
  .node 59 63 [],
  .node 71 71 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k262 : check cfg s262 f262 [r262] = true := by decide
private theorem c262 : ¬ Viable cfg r262 :=
  close_chunk cfg r262 s262 f262 k262
    (closed_cons c251 (closed_cons c254 (closed_cons c261 (closed_nil _))))
private def r263 : St := ⟨3,[],6,⟨24626369560117248,17600441976049009⟩⟩
private def f263 : List St := [r262]
private def s263 : List Step := [
  .node 3 35 [e0,e1,e2],
  .ref,
  .node 23 39 [e2],
  .node 31 51 [e4],
  .node 47 52 [],
  .node 31 43 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k263 : check cfg s263 f263 [r263] = true := by decide
private theorem c263 : ¬ Viable cfg r263 :=
  close_chunk cfg r263 s263 f263 k263
    (closed_cons c262 (closed_nil _))
theorem close : ¬ Viable cfg root := c263
end ElevenNo19Cert

namespace E11Even19Numerics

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

end E5RemainderLeaves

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

def lowerAt (target : ℚ) : ℚ := target-1/(2:ℚ)^50
def upperAt (target : ℚ) : ℚ := target+1/(2:ℚ)^50
abbrev low := lowerAt (81/64)
abbrev high := upperAt (81/64)

structure ComponentInputs (target : ℚ) (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : lowerAt target≤abundance Q
  upper : abundance Q≤upperAt target

abbrev Inputs (Q : Finset ℕ) (v : ℕ) := ComponentInputs (81/64) Q v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node_full {target : ℚ} {Q K D : Finset ℕ} {v : ℕ} (h : ComponentInputs target Q v)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : roots K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ (upperAt target)<abundance K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (upperAt target)<abundance K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(536870912/536870908)))<(lowerAt target)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.cost
    omega
  have s : ∀q∈roots K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(upperAt target)) (t:=t) (g:=g)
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


structure BoundRow where
  known : Finset ℕ
  absent : Finset ℕ
  terminals : Finset ℕ
  parents : Finset ℕ
  divisors : Finset ℕ
  budget : ℕ
  remaining : ℕ
  outsideBound : ℕ
  cutoff : ℕ
  exponentCount : ℕ
  parentBound : ℕ → ℕ

/- The known odd part already scales every candidate. Only exponents up to the
first power of two that passes the particular parent threshold need testing. -/
def BoundRow.validAt (row : BoundRow) (target : ℚ) : Prop :=
  let K := row.known
  let D := row.absent
  let J := row.terminals
  let R := row.parents
  let factors := row.divisors
  let t := row.remaining
  let g := row.outsideBound
  let z := row.cutoff
  let f := row.parentBound
  roots K=R ∧
  (∑p∈K,(p+1).factorization 3)+t=row.budget ∧
  (∀p∈J,2≤p) ∧ (∀q∈R,2≤f q ∧ f q≤2^30) ∧ (2≤g ∧ g≤2^30) ∧
  (∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ upperAt target<abundance K*(((p:ℚ)+1)/p)) ∧
  0<z ∧ upperAt target<abundance K*(((z:ℚ)+1)/z) ∧
  (∀W∈R.powerset,∀c : Fin (t+1),
    let scale := 3^c.val*(∏q∈W,q)
    let limit := if wn : W.Nonempty then f (W.min' wn) else g
    let endExp := min row.exponentCount ((limit/scale).log2+1)
    limit<2^endExp*scale ∧
      ∀e : Fin endExp, let p:=2^e.val*scale-1
        limit≤p ∨ (W=∅ ∧ c.val=0) ∨ p∈K ∨ p∈D ∨
        (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p) ∧
  abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(536870912/536870908)))<lowerAt target

instance (row : BoundRow) (target : ℚ) : Decidable (row.validAt target) := by
  unfold BoundRow.validAt
  dsimp only
  infer_instance

abbrev BoundRow.valid (row : BoundRow) : Prop := row.validAt (81/64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclude_at (row : BoundRow) {Q : Finset ℕ} {target : ℚ}
    (h : ComponentInputs target Q row.budget) (inc : row.known⊆Q)
    (ban : Disjoint Q row.absent) (ok : row.validAt target) : False := by
  obtain ⟨r,c,j,s,g,m,z,b,verified,gap⟩ := ok
  apply low_node_full h inc ban row.terminals row.parents row.divisors
    row.remaining row.outsideBound row.cutoff row.parentBound r c j s g m z b ?_ gap
  intro W hw c e
  let scale := 3^c.val*(∏q∈W,q)
  let limit := if wn : W.Nonempty then row.parentBound (W.min' wn) else row.outsideBound
  let endExp := min row.exponentCount ((limit/scale).log2+1)
  have localCover := verified W hw c
  change limit<2^endExp*scale ∧ _ at localCover
  simp only [Nat.mul_assoc]
  by_cases inside : e.val<endExp
  · exact localCover.2 ⟨e.val,inside⟩
  · left
    have grow : (2:ℕ)^endExp*scale≤2^e.val*scale :=
      Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (by decide) (by omega))
    have lt : limit<2^e.val*scale := lt_of_lt_of_le localCover.1 grow
    change limit≤2^e.val*scale-1
    omega

theorem exclude_row (row : BoundRow) {Q : Finset ℕ} (h : Inputs Q row.budget)
    (inc : row.known⊆Q) (ban : Disjoint Q row.absent) (ok : row.valid) : False :=
  exclude_at row h inc ban ok

end E11BalancedNumeric

namespace Even257Low8191
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({2,5} : Finset ℕ)
private def collection2 : Finset ℕ := insert 31 ({23} : Finset ℕ)
private def collection3 : Finset ℕ := insert 47 ({31} : Finset ℕ)
private def collection4 : Finset ℕ := insert 71 ({31} : Finset ℕ)
private def collection5 : Finset ℕ := ({131071,524287} : Finset ℕ)
private def collection6 : Finset ℕ := ({2,3,7} : Finset ℕ)
private def collection7 : Finset ℕ := ({2,3,11} : Finset ℕ)
private def collection8 : Finset ℕ := insert 47 collection2
private def collection9 : Finset ℕ := insert 61 collection2
private def collection10 : Finset ℕ := ({127,131071,524287} : Finset ℕ)
private def collection11 : Finset ℕ := ({2,3,5,7} : Finset ℕ)
private def collection12 : Finset ℕ := insert 61 collection8
private def collection13 : Finset ℕ := insert 127 collection9
private def collection14 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection15 : Finset ℕ := insert 127 collection12
private def collection16 : Finset ℕ := insert 367 collection12
private def collection17 : Finset ℕ := insert 137 collection13
private def collection18 : Finset ℕ := insert 487 collection15
private def collection19 : Finset ℕ := insert 751 collection15
private def collection20 : Finset ℕ := insert 1471 collection15
private def collection21 : Finset ℕ := insert 487 collection16
private def collection22 : Finset ℕ := insert 8647 collection18
private def collection23 : Finset ℕ := insert 15583 collection18
private def collection24 : Finset ℕ := insert 1471 collection19
private def collection25 : Finset ℕ := insert 1951 collection19
private def collection26 : Finset ℕ := insert 733 collection21
private def collection27 : Finset ℕ := insert 6007 collection24
private def collection28 : Finset ℕ := insert 6007 collection25
private def collection29 : Finset ℕ := insert 31231 collection27
private def collection30 : Finset ℕ := ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)
private def collection31 : Finset ℕ := insert 23 collection30
private def collection32 : Finset ℕ := insert 31 collection30
private def collection33 : Finset ℕ := insert 47 collection30
private def collection34 : Finset ℕ := insert 61 collection30
private def collection35 : Finset ℕ := insert 127 collection30
private def collection36 : Finset ℕ := insert 487 collection30
private def collection37 : Finset ℕ := insert 8647 collection30
private def collection38 : Finset ℕ := insert 31 collection31
private def collection39 : Finset ℕ := insert 47 collection31
private def collection40 : Finset ℕ := insert 61 collection33
private def collection41 : Finset ℕ := insert 127 collection33
private def collection42 : Finset ℕ := insert 137 collection33
private def collection43 : Finset ℕ := insert 367 collection35
private def collection44 : Finset ℕ := insert 487 collection35
private def collection45 : Finset ℕ := insert 733 collection35
private def collection46 : Finset ℕ := insert 751 collection36
private def collection47 : Finset ℕ := insert 1471 collection36
private def collection48 : Finset ℕ := insert 6007 collection36
private def collection49 : Finset ℕ := insert 31231 collection36
private def collection50 : Finset ℕ := insert 15583 collection37
private def collection51 : Finset ℕ := insert 71 collection39
private def collection52 : Finset ℕ := insert 1471 collection46
private def collection53 : Finset ℕ := insert 1951 collection47
private def collection54 : Finset ℕ := insert 6007 collection47

private def row48 : BoundRow :=
  ⟨(∅ : Finset ℕ), collection38, collection10, (∅ : Finset ℕ), collection1, 2, 2, 38, 7, 6, (fun _ : ℕ => 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row48_valid : row48.validAt (2313/2048) := by decide +kernel

private theorem n48 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection38) : False :=
  exclude_at row48 h inc ban row48_valid

private def row47 : BoundRow :=
  ⟨({31} : Finset ℕ), collection51, collection10, ({31} : Finset ℕ), collection1, 2, 2, 97, 10, 7, (fun q : ℕ => if q=31 then 61 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row47_valid : row47.validAt (2313/2048) := by decide +kernel

private theorem n47 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection51) : False :=
  exclude_at row47 h inc ban row47_valid

private def row46 : BoundRow :=
  ⟨collection4, collection39, collection10, collection4, ({2} : Finset ℕ), 2, 0, 2, 12, 7, (fun q : ℕ => if q=31 then 61 else if q=71 then 74 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row46_valid : row46.validAt (2313/2048) := by decide +kernel

private theorem n46 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection4⊆Q)
    (ban : Disjoint Q collection39) : False :=
  exclude_at row46 h inc ban row46_valid

private theorem n45 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 71∈Q
  · apply n46 h ?_ ban
    rw [show collection4=insert 71 ({31} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n47 h inc
    rw [show collection51=insert 71 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row44 : BoundRow :=
  ⟨collection3, collection31, collection10, collection3, ({2,3,5,11} : Finset ℕ), 2, 1, 191, 14, 8, (fun q : ℕ => if q=31 then 61 else if q=47 then 204 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row44_valid : row44.validAt (2313/2048) := by decide +kernel

private theorem n44 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection3⊆Q)
    (ban : Disjoint Q collection31) : False :=
  exclude_at row44 h inc ban row44_valid

private theorem n43 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection31) : False := by
  by_cases isMember : 47∈Q
  · apply n44 h ?_ ban
    rw [show collection3=insert 47 ({31} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n45 h inc
    rw [show collection39=insert 47 collection31 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n42 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection31) : False := by
  by_cases isMember : 31∈Q
  · apply n43 h ?_ ban
    rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n48 h inc
    rw [show collection38=insert 31 collection31 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row41 : BoundRow :=
  ⟨({23} : Finset ℕ), collection32, collection10, ({23} : Finset ℕ), collection6, 2, 1, 47, 12, 7, (fun q : ℕ => if q=23 then 97 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row41_valid : row41.validAt (2313/2048) := by decide +kernel

private theorem n41 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : ({23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection32) : False :=
  exclude_at row41 h inc ban row41_valid

private def row40 : BoundRow :=
  ⟨collection2, collection40, collection10, collection2, ({2,3,5,7,13} : Finset ℕ), 2, 1, 191, 20, 9, (fun q : ℕ => if q=23 then 137 else if q=31 then 307 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row40_valid : row40.validAt (2313/2048) := by decide +kernel

private theorem n40 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection40) : False :=
  exclude_at row40 h inc ban row40_valid

private def row39 : BoundRow :=
  ⟨collection9, collection41, collection5, ({23,61} : Finset ℕ), collection14, 2, 1, 191, 31, 9, (fun q : ℕ => if q=23 then 137 else if q=61 then 333 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row39_valid : row39.validAt (2313/2048) := by decide +kernel

private theorem n39 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection9⊆Q)
    (ban : Disjoint Q collection41) : False :=
  exclude_at row39 h inc ban row39_valid

private def row38 : BoundRow :=
  ⟨collection13, collection42, collection5, ({23,61,127} : Finset ℕ), collection14, 2, 1, 191, 42, 10, (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 621 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row38_valid : row38.validAt (2313/2048) := by decide +kernel

private theorem n38 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection13⊆Q)
    (ban : Disjoint Q collection42) : False :=
  exclude_at row38 h inc ban row38_valid

private def row37 : BoundRow :=
  ⟨collection17, collection33, collection5, ({61,127,137} : Finset ℕ), collection7, 2, 0, 2, 62, 9, (fun q : ℕ => if q=61 then 376 else if q=127 then 376 else if q=137 then 376 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row37_valid : row37.validAt (2313/2048) := by decide +kernel

private theorem n37 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection17⊆Q)
    (ban : Disjoint Q collection33) : False :=
  exclude_at row37 h inc ban row37_valid

private theorem n36 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection13⊆Q)
    (ban : Disjoint Q collection33) : False := by
  by_cases isMember : 137∈Q
  · apply n37 h ?_ ban
    rw [show collection17=insert 137 collection13 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n38 h inc
    rw [show collection42=insert 137 collection33 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n35 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection9⊆Q)
    (ban : Disjoint Q collection33) : False := by
  by_cases isMember : 127∈Q
  · apply n36 h ?_ ban
    rw [show collection13=insert 127 collection9 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n39 h inc
    rw [show collection41=insert 127 collection33 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n34 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection33) : False := by
  by_cases isMember : 61∈Q
  · apply n35 h ?_ ban
    rw [show collection9=insert 61 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n40 h inc
    rw [show collection40=insert 61 collection33 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row33 : BoundRow :=
  ⟨collection8, collection34, collection10, collection8, ({2,3,7,11,13} : Finset ℕ), 2, 0, 2, 37, 10, (fun q : ℕ => if q=23 then 367 else if q=31 then 820 else if q=47 then 751 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row33_valid : row33.validAt (2313/2048) := by decide +kernel

private theorem n33 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection8⊆Q)
    (ban : Disjoint Q collection34) : False :=
  exclude_at row33 h inc ban row33_valid

private def row32 : BoundRow :=
  ⟨collection12, collection43, collection5, ({23,47,61} : Finset ℕ), ({3,11} : Finset ℕ), 2, 0, 2, 98, 10, (fun q : ℕ => if q=23 then 675 else if q=47 then 675 else if q=61 then 487 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row32_valid : row32.validAt (2313/2048) := by decide +kernel

private theorem n32 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection12⊆Q)
    (ban : Disjoint Q collection43) : False :=
  exclude_at row32 h inc ban row32_valid

private def row31 : BoundRow :=
  ⟨collection16, collection44, collection5, ({47,61,367} : Finset ℕ), collection7, 2, 0, 2, 135, 11, (fun q : ℕ => if q=47 then 751 else if q=61 then 1038 else if q=367 then 733 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row31_valid : row31.validAt (2313/2048) := by decide +kernel

private theorem n31 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection16⊆Q)
    (ban : Disjoint Q collection44) : False :=
  exclude_at row31 h inc ban row31_valid

private def row30 : BoundRow :=
  ⟨collection21, collection45, collection5, ({47,367,487} : Finset ℕ), collection6, 2, 0, 2, 188, 11, (fun q : ℕ => if q=47 then 751 else if q=367 then 1536 else if q=487 then 1536 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row30_valid : row30.validAt (2313/2048) := by decide +kernel

private theorem n30 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection21⊆Q)
    (ban : Disjoint Q collection45) : False :=
  exclude_at row30 h inc ban row30_valid

private def row29 : BoundRow :=
  ⟨collection26, collection35, collection5, ({47,487,733} : Finset ℕ), collection11, 2, 0, 2, 254, 12, (fun q : ℕ => if q=47 then 751 else if q=487 then 3222 else if q=733 then 3222 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row29_valid : row29.validAt (2313/2048) := by decide +kernel

private theorem n29 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection26⊆Q)
    (ban : Disjoint Q collection35) : False :=
  exclude_at row29 h inc ban row29_valid

private theorem n28 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection21⊆Q)
    (ban : Disjoint Q collection35) : False := by
  by_cases isMember : 733∈Q
  · apply n29 h ?_ ban
    rw [show collection26=insert 733 collection21 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n30 h inc
    rw [show collection45=insert 733 collection35 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n27 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection16⊆Q)
    (ban : Disjoint Q collection35) : False := by
  by_cases isMember : 487∈Q
  · apply n28 h ?_ ban
    rw [show collection21=insert 487 collection16 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n31 h inc
    rw [show collection44=insert 487 collection35 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n26 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection12⊆Q)
    (ban : Disjoint Q collection35) : False := by
  by_cases isMember : 367∈Q
  · apply n27 h ?_ ban
    rw [show collection16=insert 367 collection12 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n32 h inc
    rw [show collection43=insert 367 collection35 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row25 : BoundRow :=
  ⟨collection15, collection52, collection5, ({23,47,61,127} : Finset ℕ), ({2,3,5,17,31} : Finset ℕ), 2, 0, 2, 450, 15, (fun q : ℕ => if q=23 then 2161 else if q=47 then 11467 else if q=61 then 1951 else if q=127 then 27721 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row25_valid : row25.validAt (2313/2048) := by decide +kernel

private theorem n25 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection52) : False :=
  exclude_at row25 h inc ban row25_valid

private def row24 : BoundRow :=
  ⟨collection20, collection46, collection5, ({47,61,127,1471} : Finset ℕ), ({2,3,5,7,17,31} : Finset ℕ), 2, 0, 2, 650, 14, (fun q : ℕ => if q=47 then 11467 else if q=61 then 1951 else if q=127 then 12576 else if q=1471 then 12576 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row24_valid : row24.validAt (2313/2048) := by decide +kernel

private theorem n24 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection20⊆Q)
    (ban : Disjoint Q collection46) : False :=
  exclude_at row24 h inc ban row24_valid

private theorem n23 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 1471∈Q
  · apply n24 h ?_ ban
    rw [show collection20=insert 1471 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n25 h inc
    rw [show collection52=insert 1471 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row22 : BoundRow :=
  ⟨collection19, collection53, collection5, ({23,61,127,751} : Finset ℕ), ({2,3,7,17,19,31,37} : Finset ℕ), 2, 0, 2, 1128, 14, (fun q : ℕ => if q=23 then 11246 else if q=61 then 11246 else if q=127 then 11246 else if q=751 then 6007 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row22_valid : row22.validAt (2313/2048) := by decide +kernel

private theorem n22 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection19⊆Q)
    (ban : Disjoint Q collection53) : False :=
  exclude_at row22 h inc ban row22_valid

private def row21 : BoundRow :=
  ⟨collection25, collection54, collection5, ({23,127,751,1951} : Finset ℕ), ({2,3,5,7,11,17,47} : Finset ℕ), 2, 0, 2, 2679, 15, (fun q : ℕ => if q=23 then 26558 else if q=127 then 26558 else if q=751 then 26558 else if q=1951 then 15607 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row21_valid : row21.validAt (2313/2048) := by decide +kernel

private theorem n21 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection25⊆Q)
    (ban : Disjoint Q collection54) : False :=
  exclude_at row21 h inc ban row21_valid

private def row20 : BoundRow :=
  ⟨collection28, collection47, collection5, ({23,127,1951,6007} : Finset ℕ), ({2,3,5,7,11,41} : Finset ℕ), 2, 0, 2, 4837, 17, (fun q : ℕ => if q=23 then 94207 else if q=127 then 104603 else if q=1951 then 15607 else if q=6007 then 104603 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row20_valid : row20.validAt (2313/2048) := by decide +kernel

private theorem n20 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection28⊆Q)
    (ban : Disjoint Q collection47) : False :=
  exclude_at row20 h inc ban row20_valid

private theorem n19 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection25⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 6007∈Q
  · apply n20 h ?_ ban
    rw [show collection28=insert 6007 collection25 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n21 h inc
    rw [show collection54=insert 6007 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n18 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection19⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 1951∈Q
  · apply n19 h ?_ ban
    rw [show collection25=insert 1951 collection19 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n22 h inc
    rw [show collection53=insert 1951 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row17 : BoundRow :=
  ⟨collection24, collection48, collection5, ({61,127,751,1471} : Finset ℕ), ({2,3,5,7,37,97,103} : Finset ℕ), 2, 0, 2, 4853, 17, (fun q : ℕ => if q=61 then 15493 else if q=127 then 103747 else if q=751 then 103747 else if q=1471 then 103747 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row17_valid : row17.validAt (2313/2048) := by decide +kernel

private theorem n17 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection48) : False :=
  exclude_at row17 h inc ban row17_valid

private def row16 : BoundRow :=
  ⟨collection27, collection49, collection5, ({61,127,1471,6007} : Finset ℕ), ({2,3,5,7,11,13,19,103} : Finset ℕ), 2, 0, 2, 25286, 20, (fun q : ℕ => if q=61 then 179461 else if q=127 then 643722 else if q=1471 then 643722 else if q=6007 then 643722 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row16_valid : row16.validAt (2313/2048) := by decide +kernel

private theorem n16 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection27⊆Q)
    (ban : Disjoint Q collection49) : False :=
  exclude_at row16 h inc ban row16_valid

private def row15 : BoundRow :=
  ⟨collection29, collection36, ({524287} : Finset ℕ), ({127,1471,6007,31231} : Finset ℕ), ({2,3,5,7,11,13,17,19,97} : Finset ℕ), 2, 0, 2, 132847, 22, (fun q : ℕ => if q=127 then 2159110 else if q=1471 then 2159110 else if q=6007 then 2159110 else if q=31231 then 2159110 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row15_valid : row15.validAt (2313/2048) := by decide +kernel

private theorem n15 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection29⊆Q)
    (ban : Disjoint Q collection36) : False :=
  exclude_at row15 h inc ban row15_valid

private theorem n14 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection27⊆Q)
    (ban : Disjoint Q collection36) : False := by
  by_cases isMember : 31231∈Q
  · apply n15 h ?_ ban
    rw [show collection29=insert 31231 collection27 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n16 h inc
    rw [show collection49=insert 31231 collection36 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n13 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection36) : False := by
  by_cases isMember : 6007∈Q
  · apply n14 h ?_ ban
    rw [show collection27=insert 6007 collection24 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n17 h inc
    rw [show collection48=insert 6007 collection36 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n12 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection19⊆Q)
    (ban : Disjoint Q collection36) : False := by
  by_cases isMember : 1471∈Q
  · apply n13 h ?_ ban
    rw [show collection24=insert 1471 collection19 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n18 h inc
    rw [show collection47=insert 1471 collection36 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n11 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection36) : False := by
  by_cases isMember : 751∈Q
  · apply n12 h ?_ ban
    rw [show collection19=insert 751 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n23 h inc
    rw [show collection46=insert 751 collection36 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row10 : BoundRow :=
  ⟨collection18, collection50, collection5, ({23,47,127,487} : Finset ℕ), ({2,3,5,7,11,17,53} : Finset ℕ), 2, 0, 2, 6061, 17, (fun q : ℕ => if q=23 then 34591 else if q=47 then 68125 else if q=127 then 68125 else if q=487 then 68125 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row10_valid : row10.validAt (2313/2048) := by decide +kernel

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection18⊆Q)
    (ban : Disjoint Q collection50) : False :=
  exclude_at row10 h inc ban row10_valid

private def row9 : BoundRow :=
  ⟨collection23, collection37, collection5, ({23,47,127,15583} : Finset ℕ), ({2,3,5,7,11,17,43,53} : Finset ℕ), 2, 0, 2, 9919, 18, (fun q : ℕ => if q=23 then 34591 else if q=47 then 251015 else if q=127 then 251015 else if q=15583 then 251015 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row9_valid : row9.validAt (2313/2048) := by decide +kernel

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection23⊆Q)
    (ban : Disjoint Q collection37) : False :=
  exclude_at row9 h inc ban row9_valid

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection18⊆Q)
    (ban : Disjoint Q collection37) : False := by
  by_cases isMember : 15583∈Q
  · apply n9 h ?_ ban
    rw [show collection23=insert 15583 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n10 h inc
    rw [show collection50=insert 15583 collection37 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row7 : BoundRow :=
  ⟨collection22, collection30, collection5, ({127,487,8647} : Finset ℕ), collection11, 2, 0, 2, 20270, 18, (fun q : ℕ => if q=127 then 198337 else if q=487 then 198337 else if q=8647 then 198337 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row7_valid : row7.validAt (2313/2048) := by decide +kernel

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection22⊆Q)
    (ban : Disjoint Q collection30) : False :=
  exclude_at row7 h inc ban row7_valid

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection18⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 8647∈Q
  · apply n7 h ?_ ban
    rw [show collection22=insert 8647 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n8 h inc
    rw [show collection37=insert 8647 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 487∈Q
  · apply n6 h ?_ ban
    rw [show collection18=insert 487 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n11 h inc
    rw [show collection36=insert 487 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection12⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 127∈Q
  · apply n5 h ?_ ban
    rw [show collection15=insert 127 collection12 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n26 h inc
    rw [show collection35=insert 127 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection8⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 61∈Q
  · apply n4 h ?_ ban
    rw [show collection12=insert 61 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n33 h inc
    rw [show collection34=insert 61 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 47∈Q
  · apply n3 h ?_ ban
    rw [show collection8=insert 47 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n34 h inc
    rw [show collection33=insert 47 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : ({23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 31∈Q
  · apply n2 h ?_ ban
    rw [show collection2=insert 31 ({23} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n41 h inc
    rw [show collection32=insert 31 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 23∈Q
  · apply n1 h ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n42 h inc
    rw [show collection31=insert 23 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False :=
  n0 h inc (by rw [show collection30=({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]; exact ban)

end Even257Low8191


namespace Even257High8191
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({5,19} : Finset ℕ)
private def collection2 : Finset ℕ := ({131071,524287} : Finset ℕ)
private def collection3 : Finset ℕ := insert 607 collection1
private def collection4 : Finset ℕ := insert 683 collection1
private def collection5 : Finset ℕ := insert 863 collection1
private def collection6 : Finset ℕ := insert 911 collection1
private def collection7 : Finset ℕ := insert 1151 collection1
private def collection8 : Finset ℕ := insert 1367 collection1
private def collection9 : Finset ℕ := insert 1823 collection1
private def collection10 : Finset ℕ := insert 6143 collection3
private def collection11 : Finset ℕ := insert 6911 collection3
private def collection12 : Finset ℕ := insert 7283 collection3
private def collection13 : Finset ℕ := insert 27647 collection3
private def collection14 : Finset ℕ := insert 2731 collection4
private def collection15 : Finset ℕ := insert 6143 collection6
private def collection16 : Finset ℕ := insert 1823 collection7
private def collection17 : Finset ℕ := insert 7283 collection10
private def collection18 : Finset ℕ := insert 19423 collection10
private def collection19 : Finset ℕ := insert 21851 collection10
private def collection20 : Finset ℕ := insert 24571 collection10
private def collection21 : Finset ℕ := insert 73727 collection10
private def collection22 : Finset ℕ := insert 524287 collection17
private def collection23 : Finset ℕ := insert 24571 collection18
private def collection24 : Finset ℕ := insert 36857 collection18
private def collection25 : Finset ℕ := insert 73727 collection18
private def collection26 : Finset ℕ := insert 24571 collection19
private def collection27 : Finset ℕ := insert 786431 collection22
private def collection28 : Finset ℕ := insert 1048573 collection22
private def collection29 : Finset ℕ := insert 73727 collection23
private def collection30 : Finset ℕ := insert 116537 collection23
private def collection31 : Finset ℕ := ({2,3,5,7,11,23,191,197} : Finset ℕ)
private def collection32 : Finset ℕ := insert 1048573 collection27
private def collection33 : Finset ℕ := insert 1572607 collection32
private def collection34 : Finset ℕ := ({3,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)
private def collection35 : Finset ℕ := insert 607 collection34
private def collection36 : Finset ℕ := insert 6143 collection34
private def collection37 : Finset ℕ := insert 7283 collection34
private def collection38 : Finset ℕ := insert 524287 collection34
private def collection39 : Finset ℕ := insert 786431 collection34
private def collection40 : Finset ℕ := insert 1048573 collection34
private def collection41 : Finset ℕ := insert 1572607 collection34
private def collection42 : Finset ℕ := insert 683 collection35
private def collection43 : Finset ℕ := insert 2731 collection35
private def collection44 : Finset ℕ := insert 6911 collection36
private def collection45 : Finset ℕ := insert 19423 collection37
private def collection46 : Finset ℕ := insert 24571 collection37
private def collection47 : Finset ℕ := insert 73727 collection37
private def collection48 : Finset ℕ := insert 1048573 collection39
private def collection49 : Finset ℕ := insert 863 collection42
private def collection50 : Finset ℕ := insert 7283 collection44
private def collection51 : Finset ℕ := insert 21851 collection45
private def collection52 : Finset ℕ := insert 24571 collection45
private def collection53 : Finset ℕ := insert 36857 collection46
private def collection54 : Finset ℕ := insert 116537 collection47
private def collection55 : Finset ℕ := insert 911 collection49
private def collection56 : Finset ℕ := insert 6143 collection49
private def collection57 : Finset ℕ := insert 27647 collection50
private def collection58 : Finset ℕ := insert 73727 collection51
private def collection59 : Finset ℕ := insert 73727 collection53
private def collection60 : Finset ℕ := insert 1151 collection55
private def collection61 : Finset ℕ := insert 1823 collection55
private def collection62 : Finset ℕ := insert 24571 collection58
private def collection63 : Finset ℕ := insert 1367 collection60
private def collection64 : Finset ℕ := insert 1823 collection63

private def row60 : BoundRow :=
  ⟨collection1, collection64, collection2, ({19} : Finset ℕ), ({2,3,5,7,11,13,37} : Finset ℕ), 4, 3, 4141, 511, 13, (fun q : ℕ => if q=19 then 4141 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row60_valid : row60.validAt (81/64) := by decide +kernel

private theorem n60 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection64) : False :=
  exclude_at row60 h inc ban row60_valid

private def row59 : BoundRow :=
  ⟨collection9, collection63, collection2, ({1823} : Finset ℕ), ({2,3,5,7,13,37} : Finset ℕ), 4, 2, 4337, 712, 13, (fun q : ℕ => if q=1823 then 4337 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row59_valid : row59.validAt (81/64) := by decide +kernel

private theorem n59 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection9⊆Q)
    (ban : Disjoint Q collection63) : False :=
  exclude_at row59 h inc ban row59_valid

private theorem n58 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection63) : False := by
  by_cases isMember : 1823∈Q
  · apply n59 h ?_ ban
    rw [show collection9=insert 1823 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n60 h inc
    rw [show collection64=insert 1823 collection63 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row57 : BoundRow :=
  ⟨collection8, collection60, collection2, ({1367} : Finset ℕ), ({2,3,5,37} : Finset ℕ), 4, 1, 3331, 819, 12, (fun q : ℕ => if q=1367 then 3331 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row57_valid : row57.validAt (81/64) := by decide +kernel

private theorem n57 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection8⊆Q)
    (ban : Disjoint Q collection60) : False :=
  exclude_at row57 h inc ban row57_valid

private theorem n56 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection60) : False := by
  by_cases isMember : 1367∈Q
  · apply n57 h ?_ ban
    rw [show collection8=insert 1367 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n58 h inc
    rw [show collection63=insert 1367 collection60 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row55 : BoundRow :=
  ⟨collection7, collection61, collection2, ({19,1151} : Finset ℕ), ({2,3,5,7,11,37} : Finset ℕ), 4, 1, 6143, 923, 13, (fun q : ℕ => if q=19 then 6587 else if q=1151 then 4603 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row55_valid : row55.validAt (81/64) := by decide +kernel

private theorem n55 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection7⊆Q)
    (ban : Disjoint Q collection61) : False :=
  exclude_at row55 h inc ban row55_valid

private def row54 : BoundRow :=
  ⟨collection16, collection55, collection2, ({1151,1823} : Finset ℕ), ({3,23} : Finset ℕ), 4, 0, 2, 1870, 15, (fun q : ℕ => if q=1151 then 4603 else if q=1823 then 24750 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row54_valid : row54.validAt (81/64) := by decide +kernel

private theorem n54 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection16⊆Q)
    (ban : Disjoint Q collection55) : False :=
  exclude_at row54 h inc ban row54_valid

private theorem n53 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection7⊆Q)
    (ban : Disjoint Q collection55) : False := by
  by_cases isMember : 1823∈Q
  · apply n54 h ?_ ban
    rw [show collection16=insert 1823 collection7 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n55 h inc
    rw [show collection61=insert 1823 collection55 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n52 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection55) : False := by
  by_cases isMember : 1151∈Q
  · apply n53 h ?_ ban
    rw [show collection7=insert 1151 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n56 h inc
    rw [show collection60=insert 1151 collection55 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row51 : BoundRow :=
  ⟨collection6, collection56, collection2, ({911} : Finset ℕ), ({2,3,5,7,11,17,37} : Finset ℕ), 4, 2, 13984, 1170, 14, (fun q : ℕ => if q=911 then 3643 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row51_valid : row51.validAt (81/64) := by decide +kernel

private theorem n51 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection6⊆Q)
    (ban : Disjoint Q collection56) : False :=
  exclude_at row51 h inc ban row51_valid

private def row50 : BoundRow :=
  ⟨collection15, collection49, collection2, ({911,6143} : Finset ℕ), ({2,3,5,11,37} : Finset ℕ), 4, 1, 47759, 1445, 16, (fun q : ℕ => if q=911 then 3643 else if q=6143 then 24571 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row50_valid : row50.validAt (81/64) := by decide +kernel

private theorem n50 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection15⊆Q)
    (ban : Disjoint Q collection49) : False :=
  exclude_at row50 h inc ban row50_valid

private theorem n49 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection6⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 6143∈Q
  · apply n50 h ?_ ban
    rw [show collection15=insert 6143 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n51 h inc
    rw [show collection56=insert 6143 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n48 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 911∈Q
  · apply n49 h ?_ ban
    rw [show collection6=insert 911 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n52 h inc
    rw [show collection55=insert 911 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row47 : BoundRow :=
  ⟨collection5, collection42, collection2, ({19,863} : Finset ℕ), ({3,7,11} : Finset ℕ), 4, 0, 2, 1260, 13, (fun q : ℕ => if q=19 then 5168 else if q=863 then 5168 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row47_valid : row47.validAt (81/64) := by decide +kernel

private theorem n47 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection5⊆Q)
    (ban : Disjoint Q collection42) : False :=
  exclude_at row47 h inc ban row47_valid

private theorem n46 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 863∈Q
  · apply n47 h ?_ ban
    rw [show collection5=insert 863 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n48 h inc
    rw [show collection49=insert 863 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row45 : BoundRow :=
  ⟨collection4, collection43, collection2, ({683} : Finset ℕ), ({2,3,5,7,17,37} : Finset ℕ), 4, 1, 6143, 2047, 14, (fun q : ℕ => if q=683 then 13937 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row45_valid : row45.validAt (81/64) := by decide +kernel

private theorem n45 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection4⊆Q)
    (ban : Disjoint Q collection43) : False :=
  exclude_at row45 h inc ban row45_valid

private def row44 : BoundRow :=
  ⟨collection14, collection35, collection2, ({2731} : Finset ℕ), ({2,3,5,7,11} : Finset ℕ), 4, 1, 47674, 8191, 16, (fun q : ℕ => if q=2731 then 32771 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row44_valid : row44.validAt (81/64) := by decide +kernel

private theorem n44 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection14⊆Q)
    (ban : Disjoint Q collection35) : False :=
  exclude_at row44 h inc ban row44_valid

private theorem n43 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection4⊆Q)
    (ban : Disjoint Q collection35) : False := by
  by_cases isMember : 2731∈Q
  · apply n44 h ?_ ban
    rw [show collection14=insert 2731 collection4 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n45 h inc
    rw [show collection43=insert 2731 collection35 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n42 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection35) : False := by
  by_cases isMember : 683∈Q
  · apply n43 h ?_ ban
    rw [show collection4=insert 683 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n46 h inc
    rw [show collection42=insert 683 collection35 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row41 : BoundRow :=
  ⟨collection3, collection57, collection2, ({607} : Finset ℕ), ({2,3,5,7,11,17,23} : Finset ℕ), 4, 3, 32774, 3276, 16, (fun q : ℕ => if q=607 then 19423 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row41_valid : row41.validAt (81/64) := by decide +kernel

private theorem n41 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection57) : False :=
  exclude_at row41 h inc ban row41_valid

private def row40 : BoundRow :=
  ⟨collection13, collection50, collection2, ({607,27647} : Finset ℕ), ({3,5} : Finset ℕ), 4, 0, 2, 3717, 14, (fun q : ℕ => if q=607 then 16008 else if q=27647 then 16008 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row40_valid : row40.validAt (81/64) := by decide +kernel

private theorem n40 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection13⊆Q)
    (ban : Disjoint Q collection50) : False :=
  exclude_at row40 h inc ban row40_valid

private theorem n39 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection50) : False := by
  by_cases isMember : 27647∈Q
  · apply n40 h ?_ ban
    rw [show collection13=insert 27647 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n41 h inc
    rw [show collection57=insert 27647 collection50 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row38 : BoundRow :=
  ⟨collection12, collection44, collection2, ({7283} : Finset ℕ), ({2,3,5,7,11,23,191} : Finset ℕ), 4, 2, 49940, 5957, 16, (fun q : ℕ => if q=7283 then 29131 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row38_valid : row38.validAt (81/64) := by decide +kernel

private theorem n38 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection12⊆Q)
    (ban : Disjoint Q collection44) : False :=
  exclude_at row38 h inc ban row38_valid

private theorem n37 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 7283∈Q
  · apply n38 h ?_ ban
    rw [show collection12=insert 7283 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n39 h inc
    rw [show collection50=insert 7283 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row36 : BoundRow :=
  ⟨collection11, collection36, collection2, ({607,6911} : Finset ℕ), ({2,3,7} : Finset ℕ), 4, 0, 2, 6232, 16, (fun q : ℕ => if q=607 then 19423 else if q=6911 then 52096 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.validAt (81/64) := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection11⊆Q)
    (ban : Disjoint Q collection36) : False :=
  exclude_at row36 h inc ban row36_valid

private theorem n35 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection36) : False := by
  by_cases isMember : 6911∈Q
  · apply n36 h ?_ ban
    rw [show collection11=insert 6911 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection44=insert 6911 collection36 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row34 : BoundRow :=
  ⟨collection10, collection62, collection2, ({607,6143} : Finset ℕ), collection31, 4, 2, 115313, 7024, 17, (fun q : ℕ => if q=607 then 58271 else if q=6143 then 36857 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row34_valid : row34.validAt (81/64) := by decide +kernel

private theorem n34 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection62) : False :=
  exclude_at row34 h inc ban row34_valid

private def row33 : BoundRow :=
  ⟨collection20, collection58, collection2, ({607,24571} : Finset ℕ), ({2,3,5,7,11,23,157,191,197} : Finset ℕ), 4, 2, 124341, 9836, 17, (fun q : ℕ => if q=607 then 58271 else if q=24571 then 124341 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row33_valid : row33.validAt (81/64) := by decide +kernel

private theorem n33 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection20⊆Q)
    (ban : Disjoint Q collection58) : False :=
  exclude_at row33 h inc ban row33_valid

private theorem n32 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection58) : False := by
  by_cases isMember : 24571∈Q
  · apply n33 h ?_ ban
    rw [show collection20=insert 24571 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n34 h inc
    rw [show collection62=insert 24571 collection58 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row31 : BoundRow :=
  ⟨collection21, collection51, collection2, ({607,6143,73727} : Finset ℕ), ({2,3,5} : Finset ℕ), 4, 0, 2, 7763, 18, (fun q : ℕ => if q=607 then 141272 else if q=6143 then 24571 else if q=73727 then 141272 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row31_valid : row31.validAt (81/64) := by decide +kernel

private theorem n31 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection21⊆Q)
    (ban : Disjoint Q collection51) : False :=
  exclude_at row31 h inc ban row31_valid

private theorem n30 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection51) : False := by
  by_cases isMember : 73727∈Q
  · apply n31 h ?_ ban
    rw [show collection21=insert 73727 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n32 h inc
    rw [show collection58=insert 73727 collection51 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row29 : BoundRow :=
  ⟨collection19, collection52, collection2, ({6143,21851} : Finset ℕ), ({2,3} : Finset ℕ), 4, 0, 2, 10352, 16, (fun q : ℕ => if q=6143 then 51606 else if q=21851 then 51606 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row29_valid : row29.validAt (81/64) := by decide +kernel

private theorem n29 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection19⊆Q)
    (ban : Disjoint Q collection52) : False :=
  exclude_at row29 h inc ban row29_valid

private def row28 : BoundRow :=
  ⟨collection26, collection45, collection2, ({21851,24571} : Finset ℕ), ({2,3,157} : Finset ℕ), 4, 0, 2, 17890, 18, (fun q : ℕ => if q=21851 then 87403 else if q=24571 then 143565 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row28_valid : row28.validAt (81/64) := by decide +kernel

private theorem n28 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection26⊆Q)
    (ban : Disjoint Q collection45) : False :=
  exclude_at row28 h inc ban row28_valid

private theorem n27 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection19⊆Q)
    (ban : Disjoint Q collection45) : False := by
  by_cases isMember : 24571∈Q
  · apply n28 h ?_ ban
    rw [show collection26=insert 24571 collection19 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n29 h inc
    rw [show collection52=insert 24571 collection45 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n26 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection45) : False := by
  by_cases isMember : 21851∈Q
  · apply n27 h ?_ ban
    rw [show collection19=insert 21851 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n30 h inc
    rw [show collection51=insert 21851 collection45 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row25 : BoundRow :=
  ⟨collection18, collection59, collection2, ({6143,19423} : Finset ℕ), collection31, 4, 2, 111726, 11004, 17, (fun q : ℕ => if q=6143 then 110573 else if q=19423 then 111726 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row25_valid : row25.validAt (81/64) := by decide +kernel

private theorem n25 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection18⊆Q)
    (ban : Disjoint Q collection59) : False :=
  exclude_at row25 h inc ban row25_valid

private def row24 : BoundRow :=
  ⟨collection25, collection53, collection2, ({6143,19423,73727} : Finset ℕ), ({2,3,5,7} : Finset ℕ), 4, 0, 2, 12934, 17, (fun q : ℕ => if q=6143 then 103045 else if q=19423 then 103045 else if q=73727 then 103045 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row24_valid : row24.validAt (81/64) := by decide +kernel

private theorem n24 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection25⊆Q)
    (ban : Disjoint Q collection53) : False :=
  exclude_at row24 h inc ban row24_valid

private theorem n23 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection18⊆Q)
    (ban : Disjoint Q collection53) : False := by
  by_cases isMember : 73727∈Q
  · apply n24 h ?_ ban
    rw [show collection25=insert 73727 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n25 h inc
    rw [show collection59=insert 73727 collection53 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row22 : BoundRow :=
  ⟨collection24, collection46, collection2, ({19423,36857} : Finset ℕ), ({2,3,5,23,197} : Finset ℕ), 4, 1, 145471, 15688, 18, (fun q : ℕ => if q=19423 then 116537 else if q=36857 then 145471 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row22_valid : row22.validAt (81/64) := by decide +kernel

private theorem n22 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection24⊆Q)
    (ban : Disjoint Q collection46) : False :=
  exclude_at row22 h inc ban row22_valid

private theorem n21 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection18⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 36857∈Q
  · apply n22 h ?_ ban
    rw [show collection24=insert 36857 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n23 h inc
    rw [show collection53=insert 36857 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row20 : BoundRow :=
  ⟨collection23, collection54, collection2, ({19423,24571} : Finset ℕ), ({2,3,5,7,23,43,157,191,197,421} : Finset ℕ), 4, 2, 294911, 19930, 19, (fun q : ℕ => if q=19423 then 155383 else if q=24571 then 429362 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row20_valid : row20.validAt (81/64) := by decide +kernel

private theorem n20 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection54) : False :=
  exclude_at row20 h inc ban row20_valid

private def row19 : BoundRow :=
  ⟨collection30, collection47, collection2, ({24571,116537} : Finset ℕ), ({2,3,5,7,23,157,197,421} : Finset ℕ), 4, 1, 266525, 24041, 19, (fun q : ℕ => if q=24571 then 266525 else if q=116537 then 266525 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row19_valid : row19.validAt (81/64) := by decide +kernel

private theorem n19 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection30⊆Q)
    (ban : Disjoint Q collection47) : False :=
  exclude_at row19 h inc ban row19_valid

private theorem n18 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 116537∈Q
  · apply n19 h ?_ ban
    rw [show collection30=insert 116537 collection23 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n20 h inc
    rw [show collection54=insert 116537 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row17 : BoundRow :=
  ⟨collection29, collection37, collection2, ({19423,24571,73727} : Finset ℕ), ({2,3,5,7,79,157} : Finset ℕ), 4, 0, 2, 27314, 20, (fun q : ℕ => if q=19423 then 155383 else if q=24571 then 786271 else if q=73727 then 945902 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row17_valid : row17.validAt (81/64) := by decide +kernel

private theorem n17 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection29⊆Q)
    (ban : Disjoint Q collection37) : False :=
  exclude_at row17 h inc ban row17_valid

private theorem n16 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection37) : False := by
  by_cases isMember : 73727∈Q
  · apply n17 h ?_ ban
    rw [show collection29=insert 73727 collection23 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n18 h inc
    rw [show collection47=insert 73727 collection37 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n15 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection18⊆Q)
    (ban : Disjoint Q collection37) : False := by
  by_cases isMember : 24571∈Q
  · apply n16 h ?_ ban
    rw [show collection23=insert 24571 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n21 h inc
    rw [show collection46=insert 24571 collection37 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n14 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection37) : False := by
  by_cases isMember : 19423∈Q
  · apply n15 h ?_ ban
    rw [show collection18=insert 19423 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n26 h inc
    rw [show collection45=insert 19423 collection37 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row13 : BoundRow :=
  ⟨collection17, collection38, (∅ : Finset ℕ), ({6143,7283} : Finset ℕ), ({3,5,7,11,13,71,241,383} : Finset ℕ), 4, 1, 786431, 197669, 21, (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 1617374 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row13_valid : row13.validAt (81/64) := by decide +kernel

private theorem n13 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection17⊆Q)
    (ban : Disjoint Q collection38) : False :=
  exclude_at row13 h inc ban row13_valid

private def row12 : BoundRow :=
  ⟨collection22, collection48, (∅ : Finset ℕ), ({6143,7283,524287} : Finset ℕ), ({2,3,5,7,11,13,71,151,241,383} : Finset ℕ), 4, 1, 3234748, 317300, 22, (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 3234748 else if q=524287 then 3145721 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row12_valid : row12.validAt (81/64) := by decide +kernel

private theorem n12 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection22⊆Q)
    (ban : Disjoint Q collection48) : False :=
  exclude_at row12 h inc ban row12_valid

private def row11 : BoundRow :=
  ⟨collection28, collection39, (∅ : Finset ℕ), ({6143,7283,1048573} : Finset ℕ), ({2,3,5,7,13,71,151,241,383} : Finset ℕ), 4, 1, 6657925, 454978, 23, (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 6657925 else if q=1048573 then 6291437 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.validAt (81/64) := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection28⊆Q)
    (ban : Disjoint Q collection39) : False :=
  exclude_at row11 h inc ban row11_valid

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection22⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 1048573∈Q
  · apply n11 h ?_ ban
    rw [show collection28=insert 1048573 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection48=insert 1048573 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row9 : BoundRow :=
  ⟨collection27, collection40, (∅ : Finset ℕ), ({6143,7283,524287,786431} : Finset ℕ), ({2,3,5,7,11,13} : Finset ℕ), 4, 0, 2, 531910, 24, (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 9986847 else if q=524287 then 9986847 else if q=786431 then 9986847 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row9_valid : row9.validAt (81/64) := by decide +kernel

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection27⊆Q)
    (ban : Disjoint Q collection40) : False :=
  exclude_at row9 h inc ban row9_valid

private def row8 : BoundRow :=
  ⟨collection32, collection41, (∅ : Finset ℕ), ({6143,7283,786431,1048573} : Finset ℕ), ({3,5,7,11,13} : Finset ℕ), 4, 0, 2, 1079519, 24, (fun q : ℕ => if q=6143 then 8706183 else if q=7283 then 8706183 else if q=786431 then 8706183 else if q=1048573 then 8706183 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row8_valid : row8.validAt (81/64) := by decide +kernel

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection32⊆Q)
    (ban : Disjoint Q collection41) : False :=
  exclude_at row8 h inc ban row8_valid

private def row7 : BoundRow :=
  ⟨collection33, collection34, (∅ : Finset ℕ), ({7283,786431,1048573,1572607} : Finset ℕ), ({3,5,7,11} : Finset ℕ), 4, 0, 2, 3442918, 25, (fun q : ℕ => if q=7283 then 28268485 else if q=786431 then 28268485 else if q=1048573 then 28268485 else if q=1572607 then 28268485 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row7_valid : row7.validAt (81/64) := by decide +kernel

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection33⊆Q)
    (ban : Disjoint Q collection34) : False :=
  exclude_at row7 h inc ban row7_valid

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection32⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 1572607∈Q
  · apply n7 h ?_ ban
    rw [show collection33=insert 1572607 collection32 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n8 h inc
    rw [show collection41=insert 1572607 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection27⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 1048573∈Q
  · apply n6 h ?_ ban
    rw [show collection32=insert 1048573 collection27 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n9 h inc
    rw [show collection40=insert 1048573 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection22⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 786431∈Q
  · apply n5 h ?_ ban
    rw [show collection27=insert 786431 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n10 h inc
    rw [show collection39=insert 786431 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection17⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 524287∈Q
  · apply n4 h ?_ ban
    rw [show collection22=insert 524287 collection17 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n13 h inc
    rw [show collection38=insert 524287 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 7283∈Q
  · apply n3 h ?_ ban
    rw [show collection17=insert 7283 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n14 h inc
    rw [show collection37=insert 7283 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 6143∈Q
  · apply n2 h ?_ ban
    rw [show collection10=insert 6143 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n35 h inc
    rw [show collection36=insert 6143 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection34) : False := by
  by_cases isMember : 607∈Q
  · apply n1 h ?_ ban
    rw [show collection3=insert 607 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n42 h inc
    rw [show collection35=insert 607 collection34 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4)
    (inc : ({5,19} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False :=
  n0 h (by rw [show collection1=({5,19} : Finset ℕ) by decide]; exact inc) (by rw [show collection34=({3,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]; exact ban)

end Even257High8191


namespace Even257TailNine
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({2,5} : Finset ℕ)
private def collection2 : Finset ℕ := insert 31 ({23} : Finset ℕ)
private def collection3 : Finset ℕ := insert 47 ({31} : Finset ℕ)
private def collection4 : Finset ℕ := insert 71 ({31} : Finset ℕ)
private def collection5 : Finset ℕ := ({131071,524287} : Finset ℕ)
private def collection6 : Finset ℕ := ({2,3,7} : Finset ℕ)
private def collection7 : Finset ℕ := ({2,3,11} : Finset ℕ)
private def collection8 : Finset ℕ := insert 47 collection2
private def collection9 : Finset ℕ := insert 61 collection2
private def collection10 : Finset ℕ := insert 127 collection2
private def collection11 : Finset ℕ := insert 61 collection3
private def collection12 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection13 : Finset ℕ := insert 61 collection8
private def collection14 : Finset ℕ := insert 127 collection8
private def collection15 : Finset ℕ := insert 127 collection9
private def collection16 : Finset ℕ := insert 137 collection9
private def collection17 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection18 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection19 : Finset ℕ := ({2,3,7,11,13} : Finset ℕ)
private def collection20 : Finset ℕ := insert 367 collection13
private def collection21 : Finset ℕ := insert 487 collection13
private def collection22 : Finset ℕ := insert 137 collection15
private def collection23 : Finset ℕ := insert 191 collection15
private def collection24 : Finset ℕ := insert 487 collection20
private def collection25 : Finset ℕ := insert 733 collection20
private def collection26 : Finset ℕ := insert 751 collection20
private def collection27 : Finset ℕ := insert 751 collection21
private def collection28 : Finset ℕ := insert 733 collection24
private def collection29 : Finset ℕ := insert 751 collection24
private def collection30 : Finset ℕ := insert 751 collection25
private def collection31 : Finset ℕ := insert 131071 collection28
private def collection32 : Finset ℕ := insert 1951 collection30
private def collection33 : Finset ℕ := insert 137803 collection31
private def collection34 : Finset ℕ := insert 6007 collection32
private def collection35 : Finset ℕ := insert 8191 collection32
private def collection36 : Finset ℕ := insert 15607 collection34
private def collection37 : Finset ℕ := insert 15607 collection35
private def collection38 : Finset ℕ := insert 16381 collection35
private def collection39 : Finset ℕ := ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)
private def collection40 : Finset ℕ := insert 499423 collection36
private def collection41 : Finset ℕ := insert 524287 collection36
private def collection42 : Finset ℕ := insert 23 collection39
private def collection43 : Finset ℕ := insert 31 collection39
private def collection44 : Finset ℕ := insert 47 collection39
private def collection45 : Finset ℕ := insert 61 collection39
private def collection46 : Finset ℕ := insert 367 collection39
private def collection47 : Finset ℕ := insert 487 collection39
private def collection48 : Finset ℕ := insert 733 collection39
private def collection49 : Finset ℕ := insert 131071 collection39
private def collection50 : Finset ℕ := insert 137803 collection39
private def collection51 : Finset ℕ := insert 31 collection42
private def collection52 : Finset ℕ := insert 47 collection42
private def collection53 : Finset ℕ := insert 61 collection42
private def collection54 : Finset ℕ := insert 61 collection44
private def collection55 : Finset ℕ := insert 127 collection44
private def collection56 : Finset ℕ := insert 137 collection44
private def collection57 : Finset ℕ := insert 127 collection45
private def collection58 : Finset ℕ := insert 487 collection46
private def collection59 : Finset ℕ := insert 751 collection46
private def collection60 : Finset ℕ := insert 733 collection47
private def collection61 : Finset ℕ := insert 751 collection47
private def collection62 : Finset ℕ := insert 1951 collection47
private def collection63 : Finset ℕ := insert 6007 collection47
private def collection64 : Finset ℕ := insert 15607 collection47
private def collection65 : Finset ℕ := insert 499423 collection47
private def collection66 : Finset ℕ := insert 751 collection48
private def collection67 : Finset ℕ := insert 71 collection52
private def collection68 : Finset ℕ := insert 127 collection54
private def collection69 : Finset ℕ := insert 137 collection55
private def collection70 : Finset ℕ := insert 191 collection56
private def collection71 : Finset ℕ := insert 751 collection60
private def collection72 : Finset ℕ := insert 8191 collection63
private def collection73 : Finset ℕ := insert 15607 collection63
private def collection74 : Finset ℕ := insert 524287 collection65
private def collection75 : Finset ℕ := insert 16381 collection73

private def row68 : BoundRow :=
  ⟨(∅ : Finset ℕ), collection51, collection17, (∅ : Finset ℕ), collection1, 2, 2, 40, 7, 6, (fun _ : ℕ => 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row68_valid : row68.validAt (9/8) := by decide +kernel

private theorem n68 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection51) : False :=
  exclude_at row68 h inc ban row68_valid

private def row67 : BoundRow :=
  ⟨({31} : Finset ℕ), collection67, collection17, ({31} : Finset ℕ), collection1, 2, 2, 108, 11, 7, (fun q : ℕ => if q=31 then 61 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row67_valid : row67.validAt (9/8) := by decide +kernel

private theorem n67 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection67) : False :=
  exclude_at row67 h inc ban row67_valid

private def row66 : BoundRow :=
  ⟨collection4, collection52, collection17, collection4, ({2} : Finset ℕ), 2, 0, 2, 13, 7, (fun q : ℕ => if q=31 then 61 else if q=71 then 87 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row66_valid : row66.validAt (9/8) := by decide +kernel

private theorem n66 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection4⊆Q)
    (ban : Disjoint Q collection52) : False :=
  exclude_at row66 h inc ban row66_valid

private theorem n65 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection52) : False := by
  by_cases isMember : 71∈Q
  · apply n66 h ?_ ban
    rw [show collection4=insert 71 ({31} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n67 h inc
    rw [show collection67=insert 71 collection52 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row64 : BoundRow :=
  ⟨collection3, collection53, collection17, collection3, ({2,3,5} : Finset ℕ), 2, 1, 123, 14, 7, (fun q : ℕ => if q=31 then 123 else if q=47 then 123 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row64_valid : row64.validAt (9/8) := by decide +kernel

private theorem n64 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection3⊆Q)
    (ban : Disjoint Q collection53) : False :=
  exclude_at row64 h inc ban row64_valid

private def row63 : BoundRow :=
  ⟨collection11, collection42, collection17, ({47,61} : Finset ℕ), ({2,3,5,11} : Finset ℕ), 2, 1, 184, 20, 8, (fun q : ℕ => if q=47 then 184 else if q=61 then 184 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row63_valid : row63.validAt (9/8) := by decide +kernel

private theorem n63 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection11⊆Q)
    (ban : Disjoint Q collection42) : False :=
  exclude_at row63 h inc ban row63_valid

private theorem n62 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection3⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 61∈Q
  · apply n63 h ?_ ban
    rw [show collection11=insert 61 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n64 h inc
    rw [show collection53=insert 61 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n61 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 47∈Q
  · apply n62 h ?_ ban
    rw [show collection3=insert 47 ({31} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n65 h inc
    rw [show collection52=insert 47 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n60 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 31∈Q
  · apply n61 h ?_ ban
    rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n68 h inc
    rw [show collection51=insert 31 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row59 : BoundRow :=
  ⟨({23} : Finset ℕ), collection43, collection17, ({23} : Finset ℕ), collection6, 2, 1, 47, 12, 7, (fun q : ℕ => if q=23 then 121 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row59_valid : row59.validAt (9/8) := by decide +kernel

private theorem n59 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection43) : False :=
  exclude_at row59 h inc ban row59_valid

private def row58 : BoundRow :=
  ⟨collection2, collection68, collection12, collection2, ({2,3,5,7} : Finset ℕ), 2, 1, 140, 22, 8, (fun q : ℕ => if q=23 then 137 else if q=31 then 140 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row58_valid : row58.validAt (9/8) := by decide +kernel

private theorem n58 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection68) : False :=
  exclude_at row58 h inc ban row58_valid

private def row57 : BoundRow :=
  ⟨collection10, collection54, collection12, collection10, ({2,3,5,7,11,13} : Finset ℕ), 2, 1, 191, 27, 9, (fun q : ℕ => if q=23 then 137 else if q=31 then 389 else if q=127 then 389 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row57_valid : row57.validAt (9/8) := by decide +kernel

private theorem n57 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection10⊆Q)
    (ban : Disjoint Q collection54) : False :=
  exclude_at row57 h inc ban row57_valid

private theorem n56 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection54) : False := by
  by_cases isMember : 127∈Q
  · apply n57 h ?_ ban
    rw [show collection10=insert 127 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n58 h inc
    rw [show collection68=insert 127 collection54 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row55 : BoundRow :=
  ⟨collection9, collection69, collection12, ({23,61} : Finset ℕ), collection18, 2, 1, 191, 36, 8, (fun q : ℕ => if q=23 then 243 else if q=61 then 243 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row55_valid : row55.validAt (9/8) := by decide +kernel

private theorem n55 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection9⊆Q)
    (ban : Disjoint Q collection69) : False :=
  exclude_at row55 h inc ban row55_valid

private def row54 : BoundRow :=
  ⟨collection16, collection55, collection12, ({61,137} : Finset ℕ), ({2,11} : Finset ℕ), 2, 0, 2, 49, 8, (fun q : ℕ => if q=61 then 204 else if q=137 then 204 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row54_valid : row54.validAt (9/8) := by decide +kernel

private theorem n54 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection16⊆Q)
    (ban : Disjoint Q collection55) : False :=
  exclude_at row54 h inc ban row54_valid

private theorem n53 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection9⊆Q)
    (ban : Disjoint Q collection55) : False := by
  by_cases isMember : 137∈Q
  · apply n54 h ?_ ban
    rw [show collection16=insert 137 collection9 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n55 h inc
    rw [show collection69=insert 137 collection55 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row52 : BoundRow :=
  ⟨collection15, collection70, collection12, ({23,61,127} : Finset ℕ), collection18, 2, 1, 383, 51, 9, (fun q : ℕ => if q=23 then 367 else if q=61 then 475 else if q=127 then 475 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row52_valid : row52.validAt (9/8) := by decide +kernel

private theorem n52 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection70) : False :=
  exclude_at row52 h inc ban row52_valid

private def row51 : BoundRow :=
  ⟨collection23, collection56, collection12, ({23,61,127,191} : Finset ℕ), ({2,3,7,11} : Finset ℕ), 2, 0, 2, 70, 10, (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 924 else if q=191 then 924 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row51_valid : row51.validAt (9/8) := by decide +kernel

private theorem n51 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection23⊆Q)
    (ban : Disjoint Q collection56) : False :=
  exclude_at row51 h inc ban row51_valid

private theorem n50 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 191∈Q
  · apply n51 h ?_ ban
    rw [show collection23=insert 191 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n52 h inc
    rw [show collection70=insert 191 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row49 : BoundRow :=
  ⟨collection22, collection44, collection12, ({61,127,137} : Finset ℕ), collection7, 2, 0, 2, 82, 10, (fun q : ℕ => if q=61 then 487 else if q=127 then 518 else if q=137 then 518 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row49_valid : row49.validAt (9/8) := by decide +kernel

private theorem n49 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection22⊆Q)
    (ban : Disjoint Q collection44) : False :=
  exclude_at row49 h inc ban row49_valid

private theorem n48 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 137∈Q
  · apply n49 h ?_ ban
    rw [show collection22=insert 137 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n50 h inc
    rw [show collection56=insert 137 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n47 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection9⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 127∈Q
  · apply n48 h ?_ ban
    rw [show collection15=insert 127 collection9 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n53 h inc
    rw [show collection55=insert 127 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n46 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 61∈Q
  · apply n47 h ?_ ban
    rw [show collection9=insert 61 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n56 h inc
    rw [show collection54=insert 61 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row45 : BoundRow :=
  ⟨collection8, collection57, collection12, collection8, collection19, 2, 0, 2, 44, 9, (fun q : ℕ => if q=23 then 271 else if q=31 then 271 else if q=47 then 271 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row45_valid : row45.validAt (9/8) := by decide +kernel

private theorem n45 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection8⊆Q)
    (ban : Disjoint Q collection57) : False :=
  exclude_at row45 h inc ban row45_valid

private def row44 : BoundRow :=
  ⟨collection14, collection45, collection12, collection14, collection19, 2, 0, 2, 68, 10, (fun q : ℕ => if q=23 then 367 else if q=31 then 677 else if q=47 then 677 else if q=127 then 677 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row44_valid : row44.validAt (9/8) := by decide +kernel

private theorem n44 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection14⊆Q)
    (ban : Disjoint Q collection45) : False :=
  exclude_at row44 h inc ban row44_valid

private theorem n43 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection8⊆Q)
    (ban : Disjoint Q collection45) : False := by
  by_cases isMember : 127∈Q
  · apply n44 h ?_ ban
    rw [show collection14=insert 127 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n45 h inc
    rw [show collection57=insert 127 collection45 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row42 : BoundRow :=
  ⟨collection13, collection58, collection12, ({23,47,61} : Finset ℕ), collection7, 2, 0, 2, 161, 11, (fun q : ℕ => if q=23 then 1237 else if q=47 then 751 else if q=61 then 1237 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row42_valid : row42.validAt (9/8) := by decide +kernel

private theorem n42 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection13⊆Q)
    (ban : Disjoint Q collection58) : False :=
  exclude_at row42 h inc ban row42_valid

private def row41 : BoundRow :=
  ⟨collection21, collection59, collection12, ({23,47,487} : Finset ℕ), collection6, 2, 0, 2, 242, 11, (fun q : ℕ => if q=23 then 1471 else if q=47 then 1609 else if q=487 then 1609 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row41_valid : row41.validAt (9/8) := by decide +kernel

private theorem n41 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection21⊆Q)
    (ban : Disjoint Q collection59) : False :=
  exclude_at row41 h inc ban row41_valid

private def row40 : BoundRow :=
  ⟨collection27, collection46, collection12, ({23,487,751} : Finset ℕ), ({2,3,7,19} : Finset ℕ), 2, 0, 2, 359, 12, (fun q : ℕ => if q=23 then 1471 else if q=487 then 3461 else if q=751 then 3461 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row40_valid : row40.validAt (9/8) := by decide +kernel

private theorem n40 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection27⊆Q)
    (ban : Disjoint Q collection46) : False :=
  exclude_at row40 h inc ban row40_valid

private theorem n39 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection21⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 751∈Q
  · apply n40 h ?_ ban
    rw [show collection27=insert 751 collection21 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n41 h inc
    rw [show collection59=insert 751 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n38 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection13⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 487∈Q
  · apply n39 h ?_ ban
    rw [show collection21=insert 487 collection13 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n42 h inc
    rw [show collection58=insert 487 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row37 : BoundRow :=
  ⟨collection20, collection71, collection12, ({47,61,367} : Finset ℕ), ({2,3} : Finset ℕ), 2, 0, 2, 290, 11, (fun q : ℕ => if q=47 then 1889 else if q=61 then 1889 else if q=367 then 1889 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row37_valid : row37.validAt (9/8) := by decide +kernel

private theorem n37 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection20⊆Q)
    (ban : Disjoint Q collection71) : False :=
  exclude_at row37 h inc ban row37_valid

private def row36 : BoundRow :=
  ⟨collection26, collection60, collection12, ({61,367,751} : Finset ℕ), ({2,3,5,19} : Finset ℕ), 2, 0, 2, 473, 13, (fun q : ℕ => if q=61 then 1951 else if q=367 then 4875 else if q=751 then 4875 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.validAt (9/8) := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection26⊆Q)
    (ban : Disjoint Q collection60) : False :=
  exclude_at row36 h inc ban row36_valid

private theorem n35 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection20⊆Q)
    (ban : Disjoint Q collection60) : False := by
  by_cases isMember : 751∈Q
  · apply n36 h ?_ ban
    rw [show collection26=insert 751 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection71=insert 751 collection60 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row34 : BoundRow :=
  ⟨collection25, collection61, collection12, ({47,61,733} : Finset ℕ), ({2,3,5,31} : Finset ℕ), 2, 0, 2, 481, 13, (fun q : ℕ => if q=47 then 5077 else if q=61 then 1951 else if q=733 then 5077 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row34_valid : row34.validAt (9/8) := by decide +kernel

private theorem n34 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection25⊆Q)
    (ban : Disjoint Q collection61) : False :=
  exclude_at row34 h inc ban row34_valid

private def row33 : BoundRow :=
  ⟨collection30, collection62, collection12, ({61,733,751} : Finset ℕ), ({3,5,11,19,37} : Finset ℕ), 2, 0, 2, 1340, 15, (fun q : ℕ => if q=61 then 26755 else if q=733 then 26755 else if q=751 then 6007 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row33_valid : row33.validAt (9/8) := by decide +kernel

private theorem n33 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection30⊆Q)
    (ban : Disjoint Q collection62) : False :=
  exclude_at row33 h inc ban row33_valid

private def row32 : BoundRow :=
  ⟨collection32, collection72, collection5, ({733,751,1951} : Finset ℕ), ({3,5,7,11} : Finset ℕ), 2, 0, 2, 4286, 16, (fun q : ℕ => if q=733 then 46486 else if q=751 then 46486 else if q=1951 then 15607 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row32_valid : row32.validAt (9/8) := by decide +kernel

private theorem n32 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection32⊆Q)
    (ban : Disjoint Q collection72) : False :=
  exclude_at row32 h inc ban row32_valid

private def row31 : BoundRow :=
  ⟨collection35, collection75, collection5, ({733,751,1951,8191} : Finset ℕ), ({3,5,7,149} : Finset ℕ), 2, 0, 2, 8992, 17, (fun q : ℕ => if q=733 then 86845 else if q=751 then 86845 else if q=1951 then 86845 else if q=8191 then 86845 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row31_valid : row31.validAt (9/8) := by decide +kernel

private theorem n31 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection35⊆Q)
    (ban : Disjoint Q collection75) : False :=
  exclude_at row31 h inc ban row31_valid

private def row30 : BoundRow :=
  ⟨collection38, collection73, collection5, ({733,751,1951,16381} : Finset ℕ), ({3,5,7,17,97,149,181} : Finset ℕ), 2, 0, 2, 19937, 18, (fun q : ℕ => if q=733 then 260130 else if q=751 then 260130 else if q=1951 then 249727 else if q=16381 then 260130 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row30_valid : row30.validAt (9/8) := by decide +kernel

private theorem n30 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection38⊆Q)
    (ban : Disjoint Q collection73) : False :=
  exclude_at row30 h inc ban row30_valid

private theorem n29 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection35⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 16381∈Q
  · apply n30 h ?_ ban
    rw [show collection38=insert 16381 collection35 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n31 h inc
    rw [show collection75=insert 16381 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row28 : BoundRow :=
  ⟨collection37, collection63, collection5, ({733,751,8191,15607} : Finset ℕ), ({3,5,7,17,97} : Finset ℕ), 2, 0, 2, 21218, 19, (fun q : ℕ => if q=733 then 293880 else if q=751 then 293880 else if q=8191 then 262111 else if q=15607 then 293880 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row28_valid : row28.validAt (9/8) := by decide +kernel

private theorem n28 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection37⊆Q)
    (ban : Disjoint Q collection63) : False :=
  exclude_at row28 h inc ban row28_valid

private theorem n27 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection35⊆Q)
    (ban : Disjoint Q collection63) : False := by
  by_cases isMember : 15607∈Q
  · apply n28 h ?_ ban
    rw [show collection37=insert 15607 collection35 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n29 h inc
    rw [show collection73=insert 15607 collection63 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n26 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection32⊆Q)
    (ban : Disjoint Q collection63) : False := by
  by_cases isMember : 8191∈Q
  · apply n27 h ?_ ban
    rw [show collection35=insert 8191 collection32 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n32 h inc
    rw [show collection72=insert 8191 collection63 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row25 : BoundRow :=
  ⟨collection34, collection64, collection5, ({733,1951,6007} : Finset ℕ), ({3,5,17,149} : Finset ℕ), 2, 0, 2, 14965, 17, (fun q : ℕ => if q=733 then 125687 else if q=1951 then 125687 else if q=6007 then 125687 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row25_valid : row25.validAt (9/8) := by decide +kernel

private theorem n25 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection34⊆Q)
    (ban : Disjoint Q collection64) : False :=
  exclude_at row25 h inc ban row25_valid

private def row24 : BoundRow :=
  ⟨collection36, collection74, (∅ : Finset ℕ), ({733,6007,15607} : Finset ℕ), ({3,5,1103} : Finset ℕ), 2, 0, 2, 364016, 22, (fun q : ℕ => if q=733 then 2190045 else if q=6007 then 2190045 else if q=15607 then 2190045 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row24_valid : row24.validAt (9/8) := by decide +kernel

private theorem n24 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection36⊆Q)
    (ban : Disjoint Q collection74) : False :=
  exclude_at row24 h inc ban row24_valid

private def row23 : BoundRow :=
  ⟨collection41, collection65, (∅ : Finset ℕ), ({733,6007,15607,524287} : Finset ℕ), ({2,3,5,7,59,1103} : Finset ℕ), 2, 0, 2, 1190800, 24, (fun q : ℕ => if q=733 then 8806261 else if q=6007 then 9913928 else if q=15607 then 9913928 else if q=524287 then 9913928 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row23_valid : row23.validAt (9/8) := by decide +kernel

private theorem n23 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection41⊆Q)
    (ban : Disjoint Q collection65) : False :=
  exclude_at row23 h inc ban row23_valid

private theorem n22 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection36⊆Q)
    (ban : Disjoint Q collection65) : False := by
  by_cases isMember : 524287∈Q
  · apply n23 h ?_ ban
    rw [show collection41=insert 524287 collection36 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n24 h inc
    rw [show collection74=insert 524287 collection65 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row21 : BoundRow :=
  ⟨collection40, collection47, (∅ : Finset ℕ), ({733,6007,499423} : Finset ℕ), ({2,3,5,7,1103} : Finset ℕ), 2, 0, 2, 1342618, 23, (fun q : ℕ => if q=733 then 8137115 else if q=6007 then 8137115 else if q=499423 then 8137115 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row21_valid : row21.validAt (9/8) := by decide +kernel

private theorem n21 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection40⊆Q)
    (ban : Disjoint Q collection47) : False :=
  exclude_at row21 h inc ban row21_valid

private theorem n20 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection36⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 499423∈Q
  · apply n21 h ?_ ban
    rw [show collection40=insert 499423 collection36 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n22 h inc
    rw [show collection65=insert 499423 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n19 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection34⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 15607∈Q
  · apply n20 h ?_ ban
    rw [show collection36=insert 15607 collection34 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n25 h inc
    rw [show collection64=insert 15607 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n18 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection32⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 6007∈Q
  · apply n19 h ?_ ban
    rw [show collection34=insert 6007 collection32 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n26 h inc
    rw [show collection63=insert 6007 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n17 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection30⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 1951∈Q
  · apply n18 h ?_ ban
    rw [show collection32=insert 1951 collection30 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n33 h inc
    rw [show collection62=insert 1951 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n16 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection25⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 751∈Q
  · apply n17 h ?_ ban
    rw [show collection30=insert 751 collection25 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n34 h inc
    rw [show collection61=insert 751 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n15 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection20⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 733∈Q
  · apply n16 h ?_ ban
    rw [show collection25=insert 733 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n35 h inc
    rw [show collection60=insert 733 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row14 : BoundRow :=
  ⟨collection24, collection66, collection12, ({47,367,487} : Finset ℕ), ({3,5,7,31} : Finset ℕ), 2, 0, 2, 719, 13, (fun q : ℕ => if q=47 then 5333 else if q=367 then 5333 else if q=487 then 5333 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row14_valid : row14.validAt (9/8) := by decide +kernel

private theorem n14 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection66) : False :=
  exclude_at row14 h inc ban row14_valid

private def row13 : BoundRow :=
  ⟨collection29, collection48, collection5, ({367,487,751} : Finset ℕ), ({3,5,7,97} : Finset ℕ), 2, 0, 2, 17316, 18, (fun q : ℕ => if q=367 then 155173 else if q=487 then 155173 else if q=751 then 155173 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row13_valid : row13.validAt (9/8) := by decide +kernel

private theorem n13 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection29⊆Q)
    (ban : Disjoint Q collection48) : False :=
  exclude_at row13 h inc ban row13_valid

private theorem n12 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 751∈Q
  · apply n13 h ?_ ban
    rw [show collection29=insert 751 collection24 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n14 h inc
    rw [show collection66=insert 751 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row11 : BoundRow :=
  ⟨collection28, collection49, ({524287} : Finset ℕ), ({47,487,733} : Finset ℕ), ({2,3,5,17,23} : Finset ℕ), 2, 0, 2, 39850, 20, (fun q : ℕ => if q=47 then 137803 else if q=487 then 591925 else if q=733 then 591925 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.validAt (9/8) := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection28⊆Q)
    (ban : Disjoint Q collection49) : False :=
  exclude_at row11 h inc ban row11_valid

private def row10 : BoundRow :=
  ⟨collection31, collection50, ({524287} : Finset ℕ), ({47,487,733,131071} : Finset ℕ), ({2,3,5,11,17,23} : Finset ℕ), 2, 0, 2, 57260, 20, (fun q : ℕ => if q=47 then 586439 else if q=487 then 586439 else if q=733 then 586439 else if q=131071 then 586439 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row10_valid : row10.validAt (9/8) := by decide +kernel

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection31⊆Q)
    (ban : Disjoint Q collection50) : False :=
  exclude_at row10 h inc ban row10_valid

private def row9 : BoundRow :=
  ⟨collection33, collection39, ({524287} : Finset ℕ), ({487,131071,137803} : Finset ℕ), ({2,3,5,11,23} : Finset ℕ), 2, 0, 2, 97970, 20, (fun q : ℕ => if q=487 then 939710 else if q=131071 then 939710 else if q=137803 then 939710 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row9_valid : row9.validAt (9/8) := by decide +kernel

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection33⊆Q)
    (ban : Disjoint Q collection39) : False :=
  exclude_at row9 h inc ban row9_valid

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection31⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 137803∈Q
  · apply n9 h ?_ ban
    rw [show collection33=insert 137803 collection31 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n10 h inc
    rw [show collection50=insert 137803 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection28⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 131071∈Q
  · apply n8 h ?_ ban
    rw [show collection31=insert 131071 collection28 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n11 h inc
    rw [show collection49=insert 131071 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 733∈Q
  · apply n7 h ?_ ban
    rw [show collection28=insert 733 collection24 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection48=insert 733 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection20⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 487∈Q
  · apply n6 h ?_ ban
    rw [show collection24=insert 487 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n15 h inc
    rw [show collection47=insert 487 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection13⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 367∈Q
  · apply n5 h ?_ ban
    rw [show collection20=insert 367 collection13 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n38 h inc
    rw [show collection46=insert 367 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection8⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 61∈Q
  · apply n4 h ?_ ban
    rw [show collection13=insert 61 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n43 h inc
    rw [show collection45=insert 61 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection2⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 47∈Q
  · apply n3 h ?_ ban
    rw [show collection8=insert 47 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n46 h inc
    rw [show collection44=insert 47 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 31∈Q
  · apply n2 h ?_ ban
    rw [show collection2=insert 31 ({23} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n59 h inc
    rw [show collection43=insert 31 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection39) : False := by
  by_cases isMember : 23∈Q
  · apply n1 h ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n60 h inc
    rw [show collection42=insert 23 collection39 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False :=
  n0 h inc (by rw [show collection39=({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]; exact ban)

end Even257TailNine

open Finset E5RemainderLeaves E11BalancedNumeric
theorem numerical : E11Even19Reduction.LocalTest := by
  intro T valid outside closed unique square
  dsimp only
  let D : Finset ℕ := {3,7,11,17,43,67,83,257,331,661}
  have profile (v : ℕ) (r : ℚ) (cost : (∑p∈T,(p+1).factorization 3)≤v)
      (win : lowerAt r≤abundance T ∧ abundance T≤upperAt r) : ComponentInputs r T v :=
    ⟨valid,cost,closed,unique,square,win.1,win.2⟩
  refine ⟨?_,?_,?_⟩
  · intro w hw h5
    apply Even257TailNine.exclusion (profile 2 (9/8) w hw) (Finset.empty_subset _)
    rw [show ({3,5,7,11,17,43,67,83,257,331,661}:Finset ℕ)=insert 5 D by decide]
    exact disjoint_insert_right.mpr ⟨h5,outside⟩
  · intro w hw h5
    by_contra no
    apply Even257Low8191.exclusion (profile 2 (2313/2048) w hw) (Finset.empty_subset _)
    rw [show ({3,5,7,11,17,43,67,83,257,331,661,8191}:Finset ℕ)=insert 8191 (insert 5 D) by decide]
    exact disjoint_insert_right.mpr ⟨no,disjoint_insert_right.mpr ⟨h5,outside⟩⟩
  · intro w hw h5 h19
    by_contra no
    apply Even257High8191.exclusion (profile 4 (81/64) w hw) (Finset.insert_subset_iff.mpr ⟨h5, by simpa using h19⟩)
    rw [show ({3,7,11,17,43,67,83,257,331,661,8191}:Finset ℕ)=insert 8191 D by decide]
    exact disjoint_insert_right.mpr ⟨no,outside⟩

end E11Even19Numerics


namespace E11Even19

namespace BinarySourceComponent

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace EvenMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Even b) (blocked : q≠2^(b+1)-1) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (8*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have avoid : e≠b+1 := by
    intro same
    have qq : q=2^(b+1)-1 := by rw [same] at he; omega
    exact blocked qq
  have bb := Nat.even_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-3)/2
  have hade : e=b+3+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem leaf_bound {b : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (L : Finset ℕ) (blocked : (2^(b+1)-1)∉L)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (8*(2:ℚ)^b)/(8*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(8*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb (fun e => blocked (e ▸ hq)) hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (8*(2:ℚ)^b*4^j)/(8*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=8*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=8*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 8*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 8*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_component {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (blocked : (2^(b+1)-1)∉L) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L blocked (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hcmp : 8*B/(8*B-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith only [hB]
  have hA : A ≤ 4*B/(4*B-3) := (graham.trans ht).trans hcmp
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (blocked : (2^(b+1)-1)∉Q) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L (fun h => blocked (Finset.mem_filter.mp h).1) _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end EvenMersenneTail

namespace FourGeometricBlocks

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks

namespace E11ThreeTowerData

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u) (_ob : Odd b),
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  intro bump corr b u hb hu ob
  exact ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end E11ThreeTowerData

namespace GeometricForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem S_mem {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ S * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ S * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ S → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ S → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ S) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (S * ∏ p ∈ P, (p + 1)) = S * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      S
    rwa [← mul_assoc] at h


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
    (C : I → ℕ) (hprod : ∏ i,C i =S) (hq : q.Prime) (_hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣∏i,C i := hS
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact (mul_dvd_mul hj hi).trans hd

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
theorem grouped {a S : ℕ} (hS : 0<S) {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : S*262144*(∏ q∈Q,(q+1))=2^(a+1)*729*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : ∏ i,C i=S) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀i,∀q∈Q,q∣S → (q∈T i ↔ q∣C i)) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀q∈Q,∀r∈Q,q∣r+1 → (q∈T i ↔ r∈T i)) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∀q∈Q,q∣S ∨ ∃r∈Q,q∣r+1 ∧ q<r) := by
  classical
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣729 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=6) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,sqSucc,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    rw [←src]
    exact dvd_prod_of_mem C (mem_univ i)
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*729*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^18 at hh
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
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),rootT,?_,?_,qU,edgeT,(fun p hp q pr h2 h3 _ => by simpa only [pow_two] using sqSucc q pr h2 (off h3) p hp),parent⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by exact hS)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣S*262144*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨262144,by change S*262144*(∏ q∈Q,(q+1))=(S*(∏ q∈Q,(q+1)))*262144; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end GeometricForest

namespace GeometricForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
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
theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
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
theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 1*(∏i,X i)*262144=2^(a+1)*729*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+17=a ∧ (∑i,(X i).factorization 3)=6 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (1:ℕ).factorization p+(∑i,(X i).factorization p)+(262144:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(729:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (1*(∏i,X i)*262144).factorization p=(2^(a+1)*729*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (1:ℕ).factorization 2=0 by decide +kernel, show (262144:ℕ).factorization 2=18 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (729:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (1:ℕ).factorization 3=0 by decide +kernel, show (262144:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (729:ℕ).factorization 3=6 by decide +kernel] at hthree
  omega


end GeometricForest

end E11Even19

namespace E11Even19
open Finset

set_option maxHeartbeats 4000000 in
theorem degree_cap {v t d : ℕ} (hv : 1 ≤ v) (hv6 : v ≤ 6)
    {A F : ℚ} (hA : 1 ≤ A) (hF : 32/33 ≤ F)
    (value : A * F * 2^d = (3:ℚ)^v * 2^t) : d ≤ t + 3*v/2 := by
  by_contra! h
  have small : (3:ℚ)^v < (32/33)*(2:ℚ)^(3*v/2+1) := by
    interval_cases v <;> norm_num
  have large : (2:ℚ)^(t+(3*v/2+1)) ≤ 2^d :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at large
  have hFpos : 0 ≤ F := by linarith
  have mult := hF.trans (le_mul_of_one_le_left hFpos hA)
  have hcomp := mul_le_mul_of_nonneg_right mult (show (0:ℚ) ≤ 2^d by positivity)
  rw [value] at hcomp
  have hfrac := mul_le_mul_of_nonneg_left large (show (0:ℚ) ≤ 32/33 by norm_num)
  have tiny := mul_lt_mul_of_pos_right small (show (0:ℚ) < 2^t by positivity)
  nlinarith only [tiny,hcomp,hfrac]



end E11Even19

namespace E11Even19
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1100000 in
theorem two_layers {c e : ℕ} (oc : Odd c) (oe : Odd e) (hc : 2≤c) (he : 2≤e) :
    ∃ (C d : Fin 2→ℕ) (F : Fin 2→ℚ),
      257*(∏i,C i)=2^(8*c*e)+1 ∧ (∑i,d i)+8=8*c*e ∧
      (∀i,(C i:ℚ)=F i*(2:ℚ)^(d i)) ∧ (∀i,32/33≤F i ∧ F i≤1) ∧
      F 0=(1+1/(2:ℚ)^(8*c))/(257/256) ∧
      F 1=(1+1/(2:ℚ)^(8*c*e))/(1+1/(2:ℚ)^(8*c)) ∧
      257*C 0=2^(8*c)+1 := by
  let bump (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let corr (b u : ℕ) := bump (b*u)/bump b
  obtain ⟨C0,h0⟩ := E11ThreeTowerData.extract_step 8 oc
  obtain ⟨C1,h1⟩ := E11ThreeTowerData.extract_step (8*c) oe
  have base : 257*C0=2^(8*c)+1 := by norm_num at h0; omega
  let C : Fin 2→ℕ := ![C0,C1]
  let d : Fin 2→ℕ := ![8*c-8,8*c*e-8*c]
  let F : Fin 2→ℚ := ![corr 8 c,corr (8*c) e]
  have le0 := E11ThreeTowerData.le_mul 8 hc
  have le1 := E11ThreeTowerData.le_mul (8*c) he
  refine ⟨C,d,F,?_,?_,?_,?_,?_,?_,base⟩
  · simp [C,Fin.prod_univ_two]
    norm_num at h0
    rw [h1,h0]
    ring
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i
    fin_cases i
    · exact E11ThreeTowerData.step_scalar hc h0
    · exact E11ThreeTowerData.step_scalar he h1
  · intro i
    fin_cases i
    · exact E11ThreeTowerData.corr_bounds (b:=8) (by decide) hc
    · exact E11ThreeTowerData.corr_bounds (b:=8*c) (by omega) he
  · norm_num [F,corr,bump]
  · rfl

theorem two_charges {v t d : Fin 2→ℕ} {A F : Fin 2→ℚ}
    (charged : ∀i,1≤v i) (total : ∑i,v i=6) (degrees : (∑i,t i)+9=∑i,d i)
    (one : ∀i,1≤A i) (wide : ∀i,32/33≤F i)
    (eq : ∀i,A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i)) :
    (v 0=2 ∧ A 0*F 0=9/8 ∧ v 1=4 ∧ A 1*F 1=81/64) ∨
    (v 0=4 ∧ A 0*F 0=81/64 ∧ v 1=2 ∧ A 1*F 1=9/8) := by
  have ht : v 0+v 1=6 := by simpa [Fin.sum_univ_two] using total
  have hd : t 0+t 1+9=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have v0 := charged 0
  have v1 := charged 1
  have c0 := degree_cap v0 (by omega) (one 0) (wide 0) (eq 0)
  have c1 := degree_cap v1 (by omega) (one 1) (wide 1) (eq 1)
  have table : ∀x y:Fin 7, 1≤x.val → 1≤y.val → x.val+y.val=6 →
      9≤3*x.val/2+3*y.val/2 → (x.val=2 ∧ y.val=4) ∨ (x.val=4 ∧ y.val=2) := by decide +kernel
  have which := table ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ v0 v1 ht (by change 9≤3*v 0/2+3*v 1/2; omega)
  change (v 0=2 ∧ v 1=4) ∨ (v 0=4 ∧ v 1=2) at which
  have rate (i : Fin 2) (den : ℕ) (di : d i=t i+den) :
      A i*F i=(3:ℚ)^(v i)/2^den := by
    have h := eq i
    rw [di,pow_add] at h
    apply (eq_div_iff (by positivity)).2
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [h]
  rcases which with ⟨s0,s1⟩|⟨s0,s1⟩
  · left
    rw [s0] at c0; rw [s1] at c1
    norm_num at c0 c1
    exact ⟨s0,((rate 0 3 (by omega)).trans (by norm_num [s0])),s1,((rate 1 6 (by omega)).trans (by norm_num [s1]))⟩
  · right
    rw [s0] at c0; rw [s1] at c1
    norm_num at c0 c1
    exact ⟨s0,((rate 0 6 (by omega)).trans (by norm_num [s0])),s1,((rate 1 3 (by omega)).trans (by norm_num [s1]))⟩

theorem head_window {A F X : ℚ} (pos : 0≤A) (two : A≤2) (large : 2^52≤X)
    (corr : F=(1+1/X)/(257/256)) (rate : A*F=9/8) :
    2313/2048-1/(2:ℚ)^50≤A ∧ A≤2313/2048+1/(2:ℚ)^50 := by
  rw [corr] at rate
  have eq : A*(1+1/X)=2313/2048 := by linear_combination (257/256)*rate
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^52) large
  have iz : 0≤1/X := by positivity
  have small := mul_le_mul two inv iz (by norm_num : (0:ℚ)≤2)
  have lower : 0≤A*(1/X) := mul_nonneg pos iz
  constructor <;> nlinarith only [eq,small,lower]

theorem tail_window {A F X Y r : ℚ} (pos : 0≤A) (rpos : 0≤r) (rtwo : r≤2)
    (large : 2^52≤X) (xy : X≤Y) (corr : F=(1+1/Y)/(1+1/X)) (rate : A*F=r) :
    r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50 := by
  have xp : 0<X := by linarith
  have yp : 0<Y := xp.trans_le xy
  have bp : 0<1+1/X := by positivity
  have cp : 0<1+1/Y := by positivity
  rw [corr,←mul_div_assoc] at rate
  have eq := (div_eq_iff bp.ne').mp rate
  have ix := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^52) large
  have iy := one_div_le_one_div_of_le xp xy
  have lo : r≤A := by
    apply (le_of_mul_le_mul_right _ cp : _)
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by linarith) rpos
  have hi : A≤r*(1+1/X) := by
    rw [←eq]
    exact le_mul_of_one_le_right pos (by linarith [show 0≤1/Y by positivity])
  have small := mul_le_mul rtwo ix (show 0≤1/X by positivity) (by norm_num : (0:ℚ)≤2)
  constructor <;> nlinarith only [lo,hi,small]
end E11Even19

namespace E11Even19
open Finset GeometricForest

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem proper_head (tests : E11Even19Reduction.LocalTest) {a c e r : ℕ} {Q : Finset ℕ}
    (power : a=8*c*e) (oc : Odd c) (oe : Odd e) (hc : 7≤c) (he : 2≤e)
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (outside : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ))
    (five : 5∈Q) (nineteen : 19∈Q)
    (E : (2^a+1)*2^18*(∏q∈Q,(q+1))=2^(a+1)*(3^6*257)*(∏q∈Q,q))
    (rin : r∈Q) (root : r∣2^a+1)
    (anchor : ∀T : Finset ℕ,5∈T → (∀q∈Q,∀p∈Q,q∣p+1 → (q∈T ↔ p∈T)) → r∈T) :
    2^(8*c+1)-1∈Q ∧ r∣2^(8*c)+1 := by
  classical
  obtain ⟨C,d,F,source,degree,approx,wide,firstF,secondF,head⟩ := two_layers oc oe (by omega) he
  rw [←power] at source degree
  let S := ∏i,C i
  have source' : 257*S=2^a+1 := source
  have hS : 0<S := by
    apply Nat.pos_of_ne_zero
    intro eq
    have hp : 0<2^a+1 := by positivity
    rw [←source',eq,mul_zero] at hp
    exact Nat.lt_irrefl 0 hp
  have stripped : S*262144*(∏q∈Q,(q+1))=2^(a+1)*729*(∏q∈Q,q) := by
    rw [←source'] at E
    norm_num at E
    nlinarith only [E]
  obtain ⟨T,sub,part,roots,fac,closed,unique,edge,square,_⟩:=GeometricForest.grouped hS hQ stripped C rfl
  let X (i : Fin 2) := C i * ∏q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let v (i : Fin 2) := (X i).factorization 3
  let A (i : Fin 2) : ℚ := ∏q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem C (mem_univ i)) hS
  have xpos (i : Fin 2) : 0<X i := Nat.mul_pos (cpos i) (prod_pos fun q _ => by omega)
  have ef : 1*(∏i,X i)*262144=2^(a+1)*729*(∏q∈Q,q) := by
    have hcprod : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,GeometricForest.split_product sub part]
    rw [one_mul,hcprod,←stripped]
    dsimp only [S]
    ring
  obtain ⟨sum2,sumv⟩:=GeometricForest.budgets hQ X xpos ef
  have sumd : (∑i,t i)+9=∑i,d i := by dsimp only [t]; omega
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have whole : (∏q∈Q,(1+1/(q:ℚ)))<2 := by
    rw [GeometricForest.abundance (fun q hq=>(hQ q hq).1)]
    have denominator : 0<∏q∈Q,q := prod_pos (fun q hq=>(hQ q hq).1.pos)
    apply (div_lt_iff₀ (by exact_mod_cast denominator)).2
    suffices h : (∏q∈Q,(q+1))<2*(∏q∈Q,q) by exact_mod_cast h
    by_contra! h
    have small : 2^(a+1)*(3^6*257)<(2^a+1)*2^18*2 := by rw [pow_succ 2 a]; omega
    have hi := Nat.mul_lt_mul_of_pos_right small denominator
    have lo := Nat.mul_le_mul_left ((2^a+1)*2^18) h
    rw [E] at lo
    nlinarith only [hi,lo]
  have upper (i : Fin 2) : A i<2 :=
    (prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ=>1+1/(q:ℚ)) (sub i)
      (fun q _=>by positivity) (fun q _ _=>one q)).trans_lt whole
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(v i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := prod_pos (fun q hq=>(hQ q (sub i hq)).1.pos)
    have hcast : (C i:ℚ)*((∏q∈T i,(q+1):ℕ):ℚ)=
        (2:ℚ)^(t i)*3^(v i)*((∏q∈T i,q:ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [GeometricForest.abundance (fun q hq=>(hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [hcast]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    rw [mul_assoc,←approx i,raw i]
  have cost (i : Fin 2) : (∑p∈T i,(p+1).factorization 3)≤v i := by
    change _≤(C i*(∏p∈T i,(p+1))).factorization 3
    rw [Nat.factorization_mul (cpos i).ne' (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun p _=>by omega)]
    omega
  have same (i : Fin 2) : (∏p∈T i,((p:ℚ)+1)/p)=A i := by
    apply Finset.prod_congr rfl
    intro p hp
    have ppos : 0<(p:ℚ) := by exact_mod_cast (hQ p (sub i hp)).1.pos
    field_simp
  let window (z y : ℚ) := z-1/(2:ℚ)^50≤y ∧ y≤z+1/(2:ℚ)^50
  have certified (i : Fin 2) :
      (v i≤2 → window (9/8) (A i) → 5∉T i → False) ∧
      (v i≤2 → window (2313/2048) (A i) → 5∉T i → 8191∈T i) ∧
      (v i≤4 → window (81/64) (A i) → 5∈T i → 19∈T i → 8191∈T i) := by
    have h:=tests (T i) (fun p hp => hQ p (sub i hp)) (outside.mono_left (sub i)) (closed i)
      (fun q hq p hp u hu => unique q (sub i hq) p (sub i hp) u (sub i hu))
      (fun p hp => square p (sub i hp))
    dsimp only at h
    rw [same i] at h
    exact ⟨fun w => h.1 ((cost i).trans w),fun w=>h.2.1 ((cost i).trans w),fun w=>h.2.2 ((cost i).trans w)⟩
  have ea : Even 8 := by decide
  have blocked_charge (i : Fin 2) {b u : ℕ} (eb : Even b) (hb : 3≤b) (hu : 2≤u)
      (miss : 2^(b+1)-1∉T i) (ratio : 1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) : 1≤v i := by
    by_contra! zero
    have clear : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q qp q2 hd
      by_cases q3 : q=3
      · subst q
        have dx : 3∣X i := (hd.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hp)).mul_left (C i)
        have pos : 1≤v i := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' dx
        omega
      · exact closed i p hp q qp q2 q3 hd
    have obs : A i≠1/F i := by
      rw [ratio]
      exact EvenMersenneTail.no_zero_forest eb hb hu (T i) miss
        (fun q h=>⟨(hQ q (sub i h)).1,(hQ q (sub i h)).2.1⟩) clear
        (fun q h p hp z hz => unique q (sub i h) p (sub i hp) z (sub i hz))
    exact (not_le_of_gt zero) (FourGeometricBlocks.positive_charge (hA i) (upper i)
      (by linarith [(wide i).1]) (wide i).2 (value i) obs)
  have first : 1≤v 0 := by
    apply blocked_charge 0 ea (by decide : 3≤8) (show 2≤c by omega)
    · intro h
      exact (by decide : ¬Nat.Prime (2^(8+1)-1)) (hQ _ (sub 0 h)).1
    · rw [firstF,pow_mul (2:ℚ) 8 c]
      norm_num
  have lastRatio : 1/F 1=(1+1/(2:ℚ)^(8*c))/(1+1/((2:ℚ)^(8*c))^e) := by
    rw [secondF,pow_mul]
    simp
  have size : (2:ℚ)^52≤2^(8*c) := pow_le_pow_right₀ (by norm_num) (by omega)
  have grow : (2:ℚ)^(8*c)≤2^(8*c*e) :=
    pow_le_pow_right₀ (by norm_num) (E11ThreeTowerData.le_mul (8*c) he)
  have away_five (i : Fin 2) (small : A i<6/5) : 5∉T i := by
    intro mem
    have sin : ({5}:Finset ℕ)⊆T i := by simpa using mem
    have big:=Finset.prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ=>1+1/(q:ℚ)) sin
      (fun q _=>by positivity) (fun q _ _=>one q)
    norm_num at big
    exact (not_lt_of_ge big) (by simpa only [A,one_div] using small)
  have emptyTail : v 1=0 := by
    by_contra! positive
    have both (i : Fin 2) : 1≤v i := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact first
      · omega
    rcases two_charges both sumv sumd hA (fun i => (wide i).1) value with ⟨v0,b,v1,z⟩|⟨_,_,v1,z⟩
    · have wb := head_window (by linarith [hA 0]) (upper 0).le size firstF b
      have wt := tail_window (by linarith [hA 1]) (by norm_num : (0:ℚ)≤81/64)
        (by norm_num : (81/64:ℚ)≤2) size grow secondF z
      have no5 := away_five 0 (by linarith [wb.2])
      obtain ⟨j,member,_⟩ := part 5 five
      have noZero : j≠0 := fun e => no5 (e ▸ member)
      have oneIndex : j=1 := by omega
      have f1 : 5∈T 1 := oneIndex ▸ member
      have n1 := (edge 1 5 five 19 nineteen (by decide)).mp f1
      have left := (certified 0).2.1 v0.le wb no5
      have right := (certified 1).2.2 v1.le wt f1 n1
      have impossible : (0:Fin 2)=1 := (part 8191 (sub 0 left)).unique left right
      omega
    · have wt := tail_window (by linarith [hA 1]) (by norm_num : (0:ℚ)≤9/8)
        (by norm_num : (9/8:ℚ)≤2) size grow secondF z
      exact (certified 1).1 v1.le wt (away_five 1 (by linarith [wt.2]))
  have required : 2^(8*c+1)-1∈T 1 := by
    by_contra absent
    have positive := blocked_charge 1 (ea.mul_right c) (by omega) he absent lastRatio
    omega
  have h5n : 5∉T 1 := by
    intro got
    have dx : 3∣X 1 :=
      ((by decide : 3∣5+1).trans (dvd_prod_of_mem (fun p:ℕ=>p+1) got)).mul_left (C 1)
    have add : 1≤v 1 := Nat.prime_three.factorization_pos_of_dvd (xpos 1).ne' dx
    omega
  obtain ⟨k,member,_⟩ := part 5 five
  have noOne : k≠1 := fun e => h5n (e ▸ member)
  have k0 : k=0 := by omega
  have r0 := anchor (T 0) (k0 ▸ member) (edge 0)
  have r257 : r≠257 := by
    intro h
    rw [h] at rin
    exact disjoint_left.mp outside rin (by decide)
  have rs : r∣S := by
    rw [←source'] at root
    rcases (hQ r rin).1.dvd_mul.mp root with h|h
    · exact False.elim (r257 ((Nat.prime_dvd_prime_iff_eq (hQ r rin).1 (by norm_num : Nat.Prime 257)).mp h))
    · exact h
  have rc := (roots 0 r rin rs).mp r0
  refine ⟨sub 1 required,?_⟩
  rw [←head]
  exact rc.mul_left _
end E11Even19

namespace E11Even19
open Finset

/-- The same binary-source prime lies above five in every successor-closed coloring. -/
theorem anchored_root {Q : Finset ℕ} {S : ℕ} (five : 5∈Q)
    (up : ∀q∈Q,q∣S ∨ ∃r∈Q,q∣r+1 ∧ q<r) :
    ∃r∈Q,r∣S ∧ ∀T : Finset ℕ, 5∈T →
      (∀q∈Q,∀p∈Q,q∣p+1 → (q∈T ↔ p∈T)) → r∈T := by
  classical
  let edge (r q : ℕ) := r∈Q ∧ q∈Q ∧ q∣r+1
  let Z := Q.filter (fun r => Relation.ReflTransGen edge r 5)
  have zz : 5∈Z := mem_filter.mpr ⟨five,Relation.ReflTransGen.refl⟩
  have ne : Z.Nonempty := ⟨5,zz⟩
  let r := Z.max' ne
  obtain ⟨rin,path⟩ := mem_filter.mp (Z.max'_mem ne)
  change Relation.ReflTransGen edge r 5 at path
  have source : r∣S := by
    rcases up r rin with h|⟨s,hs,div,greater⟩
    · exact h
    · have sz : s∈Z := mem_filter.mpr ⟨hs,path.head ⟨hs,rin,div⟩⟩
      exact False.elim ((not_lt_of_ge (Z.le_max' s sz)) greater)
  refine ⟨r,rin,source,?_⟩
  intro T has sides
  have lift {p q : ℕ} (h : Relation.ReflTransGen edge p q) : q∈T → p∈T := by
    induction h with
    | refl => exact id
    | tail earlier step ih => exact fun x=>ih ((sides _ step.2.1 _ step.1 step.2.2).mp x)
  exact lift path has

/-- An ordinary prime shared by two distinct prime-indexed heads would have to be 257. -/
theorem no_common_head {r p q : ℕ} (pr : r.Prime) (r257 : r≠257)
    (pp : p.Prime) (pq : q.Prime) (op : Odd p) (different : p≠q)
    (hp : r∣2^(8*p)+1) (hq : r∣2^(8*q)+1) : False := by
  let x : ZMod r := (2:ZMod r)^8
  have oneRoot (k : ℕ) (div : r∣2^(8*k)+1) : x^k=-1 := by
    have zero := (ZMod.natCast_eq_zero_iff (2^(8*k)+1) r).mpr div
    push_cast at zero
    rw [pow_mul] at zero
    change x^k+1=0 at zero
    linear_combination zero
  have pRoot := oneRoot p hp
  have qRoot := oneRoot q hq
  have squareRoot (k : ℕ) (h : x^k=-1) : (x^2)^k=1 := by
    rw [←pow_mul,Nat.mul_comm 2 k,pow_mul,h]
    norm_num
  have opd := orderOf_dvd_of_pow_eq_one (squareRoot p pRoot)
  have oqd := orderOf_dvd_of_pow_eq_one (squareRoot q qRoot)
  have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr (fun h => different ((Nat.prime_dvd_prime_iff_eq pp pq).mp h))
  have gr := Nat.dvd_gcd opd oqd
  rw [cop.gcd_eq_one] at gr
  have squ : x^2=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gr)
  obtain ⟨j,jp⟩ := op
  have xp : x^p=x := by rw [jp,pow_add,pow_mul,squ,one_pow,pow_one,one_mul]
  rw [xp] at pRoot
  have zero : (257:ZMod r)=0 := by
    have constant : (257:ZMod r)=(2:ZMod r)^8+1 := by norm_num
    rw [constant]
    change x+1=0
    rw [pRoot]
    simp
  exact r257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp
    ((ZMod.natCast_eq_zero_iff 257 r).mp zero))
end E11Even19

namespace E11Even19
open Finset

private theorem mersenne_residue {c : ℕ} (large : 2≤c) (noThree : ¬3∣c)
    (candidate : (2^(8*c+1)-1).Prime) : c%3=2 := by
  have expPrime := (Nat.prime_of_pow_sub_one_prime (a:=2) (by omega : 8*c+1≠1) candidate).2
  have noFirst : c%3≠1 := by
    intro r
    have divides : 3∣8*c+1 := by omega
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three expPrime).mp divides
    omega
  omega

/-- Every proper prime divisor has the same first binary source. The residue
condition also excludes its third power, since its square is one modulo three. -/
theorem prime_or_square {m r : ℕ} (om : Odd m) (size : 2 ≤ m) (noThree : ¬ 3 ∣ m)
    (pr : r.Prime) (r257 : r≠257)
    (each : ∀c e : ℕ, 2≤c → 2≤e → m=c*e →
      (2^(8*c+1)-1).Prime ∧ r∣2^(8*c)+1) :
    m.Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ m=p^2 ∧ (2^(8*p+1)-1).Prime := by
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k,mk⟩ := Nat.minFac_dvd m
  change m=p*k at mk
  have kp : 1≤k := by
    by_contra! small
    have z : k=0 := by omega
    rw [z,mul_zero] at mk
    omega
  by_cases one : k=1
  · left
    simpa only [mk,one,mul_one] using pp
  have k2 : 2≤k := by omega
  have ep := each p k pp.two_le k2 mk
  have op : Odd p := (Nat.odd_mul.mp (mk ▸ om)).1
  have p3 : ¬3∣p := fun h=>noThree (h.trans ⟨k,mk⟩)
  have residue := mersenne_residue pp.two_le p3 ep.1
  let q := k.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨l,kl⟩ := Nat.minFac_dvd k
  change k=q*l at kl
  have lp : 1≤l := by
    by_contra! small
    have z : l=0 := by omega
    rw [z,mul_zero] at kl
    omega
  have pGrow : p≤p*l := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p lp
  have eqm : m=q*(p*l) := by rw [mk,kl]; ring
  have eq := each q (p*l) qp.two_le (pp.two_le.trans pGrow) eqm
  have same : p=q := by
    by_contra h
    exact no_common_head pr r257 pp qp op h ep.2 eq.2
  rw [←same] at kl
  have mpl : m=p^2*l := by rw [mk,kl]; ring
  have unit : l=1 := by
    by_contra ne
    have ptwo : 2≤p^2 := by nlinarith only [pp.two_le]
    have sr := (each (p^2) l ptwo (by omega) mpl).1
    have ps3 : ¬3∣p^2 := fun h=>p3 (Nat.prime_three.dvd_of_dvd_pow h)
    have bad := mersenne_residue ptwo ps3 sr
    rw [pow_two,Nat.mul_mod,residue] at bad
    contradiction
  exact Or.inr ⟨p,pp,residue,by simpa only [unit,mul_one] using mpl,ep.1⟩

end E11Even19

namespace E11Even19
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem even_shape (tests : E11Even19Reduction.LocalTest) {a : ℕ} {Q : Finset ℕ}
    (modEight : a%16=8) (large : 262≤a) (block3 : a%48≠24) (block5 : a%80≠40)
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (outside : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ))
    (five : 5∈Q) (nineteen : 19∈Q)
    (E : (2^a+1)*2^18*(∏q∈Q,(q+1))=2^(a+1)*(3^6*257)*(∏q∈Q,q)) :
    (a/8).Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ a/8=p^2 ∧ 2^(8*p+1)-1∈Q := by
  let m:=a/8
  have ma : a=8*m := by dsimp [m]; omega
  have om : Odd m := ⟨a/16,by dsimp [m]; omega⟩
  have three : ¬ 3 ∣ m := by dsimp [m]; omega
  have nofive : ¬5∣m := by dsimp [m]; omega
  have up (q : ℕ) (hq : q∈Q) : q∣2^a+1 ∨ ∃p∈Q,q∣p+1 ∧ q<p := by
    have hd : q∣2^(a+1)*(3^6*257)*(∏p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h|h
    · rcases (hQ q hq).1.dvd_mul.mp h with h|h
      · exact Or.inl h
      · exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow h)))
    · obtain ⟨p,hp,div⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have grow:=two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 div
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨p,hp,div,by omega⟩
  obtain ⟨r,rin,root,anchor⟩:=anchored_root five up
  have r257 : r≠257 := by
    intro h
    rw [h] at rin
    exact disjoint_left.mp outside rin (by decide)
  have each (c e : ℕ) (hc : 2≤c) (he : 2≤e) (eq : m=c*e) :
      2^(8*c+1)-1∈Q ∧ r∣2^(8*c)+1 := by
    obtain ⟨oc,oe⟩ := Nat.odd_mul.mp (eq ▸ om)
    have cne3 : c≠3 := by
      intro h
      exact three ⟨e,by simpa only [h] using eq⟩
    have cne5 : c≠5 := by
      intro h
      exact nofive ⟨e,by simpa only [h] using eq⟩
    have dim := Nat.odd_iff.mp oc
    have c7 : 7≤c := by omega
    have form : a=8*c*e := by rw [ma,eq]; ring
    exact proper_head tests form oc oe c7 he hQ outside five nineteen E rin root anchor
  have cases:=prime_or_square om (show 2 ≤ m by dsimp [m];omega) three (hQ r rin).1 r257
    (fun c e hc he eq => ⟨(hQ _ (each c e hc he eq).1).1,(each c e hc he eq).2⟩)
  rcases cases with prime|⟨p,pp,rp,form,_⟩
  · exact Or.inl prime
  · have div : m=p*p := by simpa only [pow_two] using form
    exact Or.inr ⟨p,pp,rp,form,(each p p pp.two_le pp.two_le div).1⟩

end E11Even19

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1.H2 := by
  refine ⟨0,?_⟩
  intro a Q modEight large sieve shape reserved E budget five _twentyThree _thirtyOne many _four _separated
  have hQ (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p≠3 := by
    obtain ⟨pr,nt,m⟩ := shape p hp
    exact ⟨pr,nt,fun eq => m (eq ▸ by simp)⟩
  have out : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro p hp bad
    apply (shape p hp).2.2
    rwa [show insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ)=
      ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) by decide]
  have nineteen := OMA.ElevenInitial.nineteen_in_normalized ElevenNo19Cert.close large shape reserved E budget
  have res:=E11Even19.even_shape E11Even19Numerics.numerical modEight large
    (sieve 24 (by decide) (by decide) (by decide)) (sieve 40 (by decide) (by decide) (by decide))
    hQ out five nineteen E
  rcases res with prime | ⟨p,pr,_,eq,_⟩
  · rw [Nat.primeFactorsList_prime prime] at many
    simp at many
  · rw [eq,pr.primeFactorsList_pow] at many
    simp at many
