import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
namespace Core243Small
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
def ltL (a : Frac) : Bool := decide (a.n*5000 < 9959*a.d)
def ltU (a : Frac) : Bool := decide (a.n*122 < 243*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  forced : List Nat
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init : St := ⟨3,[],5,⟨1,1⟩,[5,31,61]⟩
def mt (x : Nat) : Frac :=
  ([7,31,127].filter (fun p => decide (x < p))).foldl
    (fun acc p => acc.mul (bWeight p)) ⟨2048,2047⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, (if e.p == 5 || e.p == 61 then slots else slots ++ [e.p]),
    s.b-e.j, s.w.mul (aWeight e.p), s.forced.filter (fun p => p != e.p)⟩
def cand (s : St) (lo hi : Nat) : List Nat :=
  Core243Event.candidates 12 s.b lo hi s.slots
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 3^e.j * e.consumed.prod)
def checkPrune (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL s.w && ltL (cap s s.last)
def checkBranch (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi ≤ 3467) &&
  ltL s.w && ((lo == s.last) || !(ltU (s.w.mul (aWeight lo)))) &&
  (s.forced.contains hi || ltL (cap s hi)) &&
  Core243Event.cover (cand s lo hi)
    (fun p => !(ltU (s.w.mul (aWeight p)))) Core243Event.trialReject
    (es.map Edge.p) && es.all (shape s)
structure Rules (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (s : St) (T : Finset Nat) : Prop where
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
  blocked : ∀ p ∈ T, ¬ 5 ∣ p+1 ∧ ¬ 61 ∣ p+1
  budget : ¬ 3^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  forced_mem : ∀ p ∈ s.forced, p ∈ T
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : (9959/5000 : ℚ) ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < (243/122 : ℚ)
def Viable (s : St) : Prop := ∃ T : Finset Nat, Valid s T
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
theorem initial_valid {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : 20 ≤ m) (hmod : m%4 = 2) : Valid init P := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1,S2,S3,S4,S5,S6,S7,S8⟩ := facts hP hK E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61 (by norm_num)
  have hd5 : 5 ∣ 2^m+1 := five_dvd_two_pow_add_one hmod
  have h5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hd5
  have hp5 : ∀ p ∈ P, 5 ≤ p := by
    intro p hp
    have hpr := (hP p hp).1
    have hp2 := (hP p hp).2
    have hp3 : p ≠ 3 := fun h => h3P (h ▸ hp)
    have hpge := hpr.two_le
    by_contra! hlt
    interval_cases p <;> norm_num at *
  have hprodpos : 0 < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
  have hW : (∏ p ∈ P, (1+1/(p:ℚ))) = (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1) := by
    have hc : ((2:ℚ)^m+1)*244*∏ p ∈ P, ((p:ℚ)+1) =
        2^(m+1)*243*∏ p ∈ P, (p:ℚ) := by
      have hc := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at hc
      exact hc
    have heq : (∏ p ∈ P, (1+1/(p:ℚ))) = (∏ p ∈ P, ((p:ℚ)+1))/∏ p ∈ P, (p:ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    rw [heq]
    have hpow : (0:ℚ) < 2^m := by positivity
    field_simp [hprodpos.ne', (show (2:ℚ)^m+1 ≠ 0 by positivity)]
    have hc' : (2:ℚ)^(m+1) = 2^m * 2 := pow_succ _ _
    rw [hc'] at hc
    norm_num at hc ⊢
    linear_combination hc / 2
  have hpow : (2:ℚ)^20 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · simp [init]
  · intro p hp
    exact ⟨(hP p hp).1, hp5 p hp, by change 3 < p; have := hp5 p hp; omega⟩
  · intro p hp c hc hc2 hc3 hd
    simpa [init] using S1 c hc hc2 (hn3 hc3) p hp hd
  · intro p hp p' hp' c hc hc2 hc3 hd hd'
    exact S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
  · intro p hp c hc hc2 hc3
    exact S6 c hc hc2 (hn3 hc3) p hp
  · intro p hp
    exact ⟨S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hd5 p hp,
      S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num) p hp⟩
  · intro hb
    have hb' : 3^(5+1) ∣ (2^m+1)*∏ p ∈ P, (p+1) := by
      change 3^(5+1) ∣ ∏ p ∈ P, (p+1) at hb
      obtain ⟨k,hk⟩ := hb
      exact ⟨(2^m+1)*k, by rw [hk]; ring⟩
    exact budget_kernel3 hP h3P E (Finset.Subset.refl _) hb'
  · intro p hp
    simp [init] at hp
    rcases hp with rfl | rfl | rfl
    · exact h5
    · exact h31
    · exact h61
  · change (9959/5000 : ℚ) ≤ (1:ℚ)/1 * ∏ p ∈ P, (1+1/(p:ℚ))
    rw [div_one, one_mul]
    rw [hW, le_div_iff₀ (by positivity)]
    norm_num at hpow ⊢
    linarith
  · change (1:ℚ)/1 * (∏ p ∈ P, (1+1/(p:ℚ))) < (243/122:ℚ)
    rw [div_one, one_mul]
    rw [hW, div_lt_iff₀ (by positivity)]
    norm_num <;> linarith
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
    ltL a = true ↔ a.val < (9959/5000 : ℚ) := by
  rw [ltL, decide_eq_true_eq, Frac.val, div_lt_iff₀ (by exact_mod_cast hd)]
  constructor <;> intro h
  · have h' : (a.n : ℚ)*5000 < 9959*(a.d : ℚ) := by exact_mod_cast h
    linarith
  · have h' : (a.n : ℚ)*5000 < 9959*(a.d : ℚ) := by linarith
    exact_mod_cast h'
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU a = true ↔ a.val < (243/122 : ℚ) := by
  rw [ltU, decide_eq_true_eq, Frac.val, div_lt_iff₀ (by exact_mod_cast hd)]
  constructor <;> intro h
  · have h' : (a.n : ℚ)*122 < 243*(a.d : ℚ) := by exact_mod_cast h
    linarith
  · have h' : (a.n : ℚ)*122 < 243*(a.d : ℚ) := by linarith
    exact_mod_cast h'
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
    have h := (List.mem_filter.mp hp).1
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    change 0 < p-1
    rcases h with rfl | rfl | rfl <;> decide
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
private theorem mt_val {x : Nat} (hx : 3 ≤ x) :
    (mt x).val = MB x 3 * MB x 7 * MB x 31 * MB x 127 * (2048/2047 : ℚ) := by
  by_cases h7 : x < 7
  · have h31 : x < 31 := by omega
    have h127 : x < 127 := by omega
    norm_num [mt, MB, BW, Frac.mul, Frac.val, bWeight, h7, h31, h127, show ¬x < 3 by omega]
  · by_cases h31 : x < 31
    · have h127 : x < 127 := by omega
      norm_num [mt, MB, BW, Frac.mul, Frac.val, bWeight, h7, h31, h127, show ¬x < 3 by omega]
    · by_cases h127 : x < 127
      · norm_num [mt, MB, BW, Frac.mul, Frac.val, bWeight, h7, h31, h127, show ¬x < 3 by omega]
      · norm_num [mt, MB, BW, Frac.mul, Frac.val, bWeight, h7, h31, h127, show ¬x < 3 by omega]
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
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
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid s T) :
    ∑ p ∈ T, (p+1).factorization 3 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_three.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid s T)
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
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid s T)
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
    have hmerb := mersenne_bound (MB x) RM (fun p hp => (h.future_prime p (hRM hp)).1) hmer
      (fun p hp => by
        have hpx := hTx p (hRM hp)
        simp only [MB,if_pos hpx]
        exact ⟨bw_pos (by omega),le_rfl⟩)
      ⟨mb_ge x (by decide),mb_ge x (by decide),mb_ge x (by decide),mb_ge x (by decide)⟩
    rw [← mt_val hx3] at hmerb
    refine (le_of_eq (Finset.prod_congr rfl (fun p hp => ?_))).trans hmerb
    exact (if_pos (hTx p (hRM hp))).symm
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
private theorem least_children {s : St} {T : Finset Nat} (h : Valid s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p ≤ 3467) :
    p+1 ∣ 2^12 * 3^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^12 * 3^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow (p := 2) (b := 12)
      (n := p+1) (by norm_num; omega)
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
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ (c = e.p ∧ e.p ≠ 5 ∧ e.p ≠ 61) := by
  by_cases h5 : e.p = 5 <;> by_cases h61 : e.p = 61 <;>
    simp [next, h5, h61, List.mem_filter, and_assoc]
private theorem advance {s : St} {T : Finset Nat} (h : Valid s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid (next s e) (T.erase e.p) := by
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
    change (if e.p == 5 || e.p == 61 then l else l ++ [e.p]).Nodup
    split
    · exact hl
    · apply List.nodup_append.mpr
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
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | ⟨rfl,_,_⟩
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
        refine ⟨rfl,?_,?_⟩
        · intro h5
          exact (h.blocked r hrT).1 (h5 ▸ hd)
        · intro h61
          exact (h.blocked r hrT).2 (h61 ▸ hd)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.blocked r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 3^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_three.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 3) hp, hjexact] at hall
    omega
  · intro p hp'
    have hf : p ∈ s.forced ∧ p ≠ e.p := by
      simpa [next] using hp'
    exact Finset.mem_erase.mpr ⟨hf.2,h.forced_mem p hf.1⟩
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change (9959/5000 : ℚ) ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < (243/122 : ℚ)
    rw [hweight]
    exact h.weight_hi
theorem rulesViable : Rules Viable := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhi3467,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff h.weight_pos.2).mp hw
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
    have hltU : s.w.val * AW p < (243/122 : ℚ) := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : (243/122 : ℚ) ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hhiCheck with he | he
      · exact hmin hi (h.forced_mem hi (by simpa using he))
      · by_contra! hlt
        have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
        have hlt' := (ltL_iff (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp he
        exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (hphi.trans hhi3467)
    have hraw : p ∈ cand s lo hi := by
      exact Core243Event.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : (!(ltU (s.w.mul (aWeight p)))) = false := by simp [hpass]
    have hpcand : p ∈ es.map Edge.p :=
      Core243Event.cover_prime hcand hraw hppPrime hskip
        (fun q hq => Core243Event.trialReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
private def s0 : St := ⟨3, [], 5, ⟨1, 1⟩, [5, 31, 61]⟩
private def es0 : List Edge := [⟨5, 1, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck0 : checkBranch s0 3 5 es0 = true := by decide
private def s1 : St := ⟨5, [], 4, ⟨6, 5⟩, [31, 61]⟩
private def es1 : List Edge := [⟨7, 3, 0, []⟩, ⟨11, 2, 1, []⟩, ⟨17, 1, 2, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck1 : checkBranch s1 5 22 es1 = true := by decide
private def s2 : St := ⟨7, [7], 4, ⟨48, 35⟩, [31, 61]⟩
private def es2 : List Edge := [⟨11, 2, 1, []⟩, ⟨13, 1, 0, [7]⟩, ⟨17, 1, 2, []⟩, ⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck2 : checkBranch s2 7 31 es2 = true := by decide
private def s3 : St := ⟨11, [7, 11], 3, ⟨576, 385⟩, [31, 61]⟩
private def es3 : List Edge := [⟨13, 1, 0, [7]⟩, ⟨17, 1, 2, []⟩, ⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck3 : checkBranch s3 11 31 es3 = true := by decide
private def s4 : St := ⟨13, [11, 13], 3, ⟨8064, 5005⟩, [31, 61]⟩
private def es4 : List Edge := [⟨17, 1, 2, []⟩, ⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck4 : checkBranch s4 13 31 es4 = true := by decide
private def s5 : St := ⟨17, [11, 13, 17], 1, ⟨145152, 85085⟩, [31, 61]⟩
private def es5 : List Edge := [⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck5 : checkBranch s5 17 31 es5 = true := by decide
private def s6 : St := ⟨23, [11, 13, 17, 23], 0, ⟨3483648, 1956955⟩, [31, 61]⟩
private def es6 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck6 : checkBranch s6 23 31 es6 = true := by decide
private def s7 : St := ⟨31, [11, 13, 17, 23, 31], 0, ⟨111476736, 60665605⟩, [61]⟩
private def es7 : List Edge := [⟨43, 2, 0, [11]⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck7 : checkBranch s7 31 61 es7 = true := by decide
private def s8 : St := ⟨43, [13, 17, 23, 31, 43], 0, ⟨4904976384, 2608621015⟩, [61]⟩
private def es8 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck8 : checkBranch s8 43 61 es8 = true := by decide
private def s9 : St := ⟨61, [13, 17, 23, 43], 0, ⟨304108535808, 159125881915⟩, []⟩
private def es9 : List Edge := [⟨67, 2, 0, [17]⟩, ⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck9 : checkBranch s9 61 270 es9 = true := by decide
private def s10 : St := ⟨67, [13, 23, 43, 67], 0, ⟨20679380434944, 10661434088305⟩, []⟩
private def es10 : List Edge := [⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck10 : checkBranch s10 67 366 es10 = true := by decide
private def s11 : St := ⟨103, [23, 43, 67, 103], 0, ⟨2150655565234176, 1098127711095415⟩, []⟩
private def es11 : List Edge := [⟨127, 7, 0, []⟩, ⟨367, 4, 0, [23]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck11 : checkBranch s11 103 822 es11 = true := by decide
private def s12 : St := ⟨127, [23, 43, 67, 103, 127], 0, ⟨275283912349974528, 139462219309117705⟩, []⟩
private def es12 : List Edge := [⟨367, 4, 0, [23]⟩, ⟨823, 3, 0, [103]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck12 : checkBranch s12 127 1470 es12 = true := by decide
private def s13 : St := ⟨367, [43, 67, 103, 127, 367], 0, ⟨101304479744790626304, 51182634486446197735⟩, []⟩
private def es13 : List Edge := [⟨733, 1, 0, [367]⟩, ⟨823, 3, 0, [103]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck13 : checkBranch s13 367 2142 es13 = true := by decide
private def s14 : St := ⟨733, [43, 67, 103, 127, 733], 0, ⟨74357488132676319707136, 37516871078565062939755⟩, []⟩
private def es14 : List Edge := [⟨823, 3, 0, [103]⟩, ⟨2143, 5, 0, [67]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck14 : checkBranch s14 733 3467 es14 = true := by decide
private def s15 : St := ⟨823, [43, 67, 127, 733, 823], 0, ⟨61270570221325287438680064, 30876384897659046799418365⟩, []⟩
private def es15 : List Edge := [⟨2143, 5, 0, [67]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck15 : checkBranch s15 823 3467 es15 = true := by decide
private def s16 : St := ⟨2143, [43, 127, 733, 823, 2143], 0, ⟨131364102554521416268530057216, 66168092835683337291153556195⟩, []⟩
private def es16 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck16 : checkBranch s16 2143 3467 es16 = true := by decide
private def s17 : St := ⟨2143, [43, 103, 127, 733, 2143], 0, ⟨159422454556458029452099584, 80398654721364929879894965⟩, []⟩
private def es17 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck17 : checkBranch s17 2143 3467 es17 = true := by decide
private def s18 : St := ⟨823, [43, 67, 127, 367, 823], 0, ⟨83474891309707476074496, 42123308182345220735905⟩, []⟩
private def es18 : List Edge := [⟨2143, 5, 0, [67]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck18 : checkBranch s18 823 3467 es18 = true := by decide
private def s19 : St := ⟨2143, [43, 127, 367, 823, 2143], 0, ⟨178970166968012828703719424, 90270249434765808037044415⟩, []⟩
private def es19 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck19 : checkBranch s19 2143 3467 es19 = true := by decide
private def s20 : St := ⟨823, [23, 43, 67, 127, 823], 0, ⟨226833943776379011072, 114777406491403871215⟩, []⟩
private def es20 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck20 : checkBranch s20 823 1470 es20 = true := by decide
private def s21 : St := ⟨367, [43, 67, 103, 367], 0, ⟨791441248006176768, 403012869972017305⟩, []⟩
private def es21 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck21 : checkBranch s21 367 732 es21 = true := by decide
private def s22 : St := ⟨127, [13, 23, 43, 67, 127], 0, ⟨2646960695672832, 1354002129214735⟩, []⟩
private def es22 : List Edge := [⟨367, 4, 0, [23]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck22 : checkBranch s22 127 1116 es22 = true := by decide
private def s23 : St := ⟨367, [13, 43, 67, 127, 367], 0, ⟨974081536007602176, 496918781421807745⟩, []⟩
private def es23 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck23 : checkBranch s23 367 732 es23 = true := by decide
private def s24 : St := ⟨103, [17, 23, 43, 103], 0, ⟨31627287724032, 16389965837245⟩, []⟩
private def es24 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck24 : checkBranch s24 103 270 es24 = true := by decide
private def s25 : St := ⟨127, [17, 23, 43, 103, 127], 0, ⟨4048292828676096, 2081525661330115⟩, []⟩
private def es25 : List Edge := [⟨271, 4, 0, [17]⟩, ⟨367, 4, 0, [23]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck25 : checkBranch s25 127 822 es25 = true := by decide
private def s26 : St := ⟨271, [23, 43, 103, 127, 271], 0, ⟨1101135649399898112, 564093454220461165⟩, []⟩
private def es26 : List Edge := [⟨367, 4, 0, [23]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck26 : checkBranch s26 271 540 es26 = true := by decide
private def s27 : St := ⟨367, [43, 103, 127, 271, 367], 0, ⟨405217918979162505216, 207022297698909247555⟩, []⟩
private def es27 : List Edge := [⟨541, 1, 0, [271]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck27 : checkBranch s27 367 732 es27 = true := by decide
private def s28 : St := ⟨541, [43, 103, 127, 367, 541], 0, ⟨219628112086706077827072, 111999063055109902927255⟩, []⟩
private def es28 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck28 : checkBranch s28 541 732 es28 = true := by decide
private def s29 : St := ⟨367, [17, 43, 103, 127, 367], 0, ⟨1489771760952803328, 763919917708152205⟩, []⟩
private def es29 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck29 : checkBranch s29 367 732 es29 = true := by decide
private def s30 : St := ⟨127, [13, 17, 23, 43, 127], 0, ⟨38925892583424, 20208987003205⟩, []⟩
private def es30 : List Edge := [⟨271, 4, 0, [17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck30 : checkBranch s30 127 366 es30 = true := by decide
private def s31 : St := ⟨271, [13, 23, 43, 127, 271], 0, ⟨10587842782691328, 5476635477868555⟩, []⟩
private def es31 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck31 : checkBranch s31 271 366 es31 = true := by decide
private def s32 : St := ⟨61, [11, 13, 17, 23], 0, ⟨6911557632, 3700601905⟩, []⟩
private def es32 : List Edge := [⟨67, 2, 0, [17]⟩, ⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck32 : checkBranch s32 61 270 es32 = true := by decide
private def s33 : St := ⟨67, [11, 13, 23, 67], 0, ⟨469985918976, 247940327635⟩, []⟩
private def es33 : List Edge := [⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck33 : checkBranch s33 67 366 es33 = true := by decide
private def s34 : St := ⟨103, [11, 23, 67, 103], 0, ⟨48878535573504, 25537853746405⟩, []⟩
private def es34 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck34 : checkBranch s34 103 366 es34 = true := by decide
private def s35 : St := ⟨127, [11, 23, 67, 103, 127], 0, ⟨6256452553408512, 3243307425793435⟩, []⟩
private def es35 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck35 : checkBranch s35 127 366 es35 = true := by decide
private def s36 : St := ⟨127, [11, 13, 23, 67, 127], 0, ⟨60158197628928, 31488421609645⟩, []⟩
private def es36 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck36 : checkBranch s36 127 366 es36 = true := by decide
private def s37 : St := ⟨103, [11, 17, 23, 103], 0, ⟨718801993728, 381161996215⟩, []⟩
private def es37 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck37 : checkBranch s37 103 270 es37 = true := by decide
private def s38 : St := ⟨127, [11, 17, 23, 103, 127], 0, ⟨92006655197184, 48407573519305⟩, []⟩
private def es38 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck38 : checkBranch s38 127 270 es38 = true := by decide
private def s39 : St := ⟨127, [11, 13, 17, 23, 127], 0, ⟨884679376896, 469976441935⟩, []⟩
private def es39 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck39 : checkBranch s39 127 270 es39 = true := by decide
private def s40 : St := ⟨31, [11, 13, 17, 31], 1, ⟨4644864, 2637635⟩, [61]⟩
private def es40 : List Edge := [⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck40 : checkBranch s40 31 61 es40 = true := by decide
private def s41 : St := ⟨43, [13, 17, 31, 43], 1, ⟨204374016, 113418305⟩, [61]⟩
private def es41 : List Edge := [⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck41 : checkBranch s41 43 61 es41 = true := by decide
private def s42 : St := ⟨47, [13, 17, 31, 43, 47], 0, ⟨9809952768, 5330660335⟩, [61]⟩
private def es42 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck42 : checkBranch s42 47 61 es42 = true := by decide
private def s43 : St := ⟨61, [13, 17, 43, 47], 0, ⟨608217071616, 325170280435⟩, []⟩
private def es43 : List Edge := [⟨67, 2, 0, [17]⟩, ⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck43 : checkBranch s43 61 270 es43 = true := by decide
private def s44 : St := ⟨67, [13, 43, 47, 67], 0, ⟨41358760869888, 21786408789145⟩, []⟩
private def es44 : List Edge := [⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck44 : checkBranch s44 67 750 es44 = true := by decide
private def s45 : St := ⟨103, [43, 47, 67, 103], 0, ⟨4301311130468352, 2244000105281935⟩, []⟩
private def es45 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck45 : checkBranch s45 103 750 es45 = true := by decide
private def s46 : St := ⟨127, [43, 47, 67, 103, 127], 0, ⟨550567824699949056, 284988013370805745⟩, []⟩
private def es46 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck46 : checkBranch s46 127 750 es46 = true := by decide
private def s47 : St := ⟨127, [13, 43, 47, 67, 127], 0, ⟨5293921391345664, 2766873916221415⟩, []⟩
private def es47 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck47 : checkBranch s47 127 750 es47 = true := by decide
private def s48 : St := ⟨103, [17, 43, 47, 103], 0, ⟨63254575448064, 33492538884805⟩, []⟩
private def es48 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck48 : checkBranch s48 103 270 es48 = true := by decide
private def s49 : St := ⟨127, [17, 43, 47, 103, 127], 0, ⟨8096585657352192, 4253552438370235⟩, []⟩
private def es49 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck49 : checkBranch s49 127 270 es49 = true := by decide
private def s50 : St := ⟨127, [13, 17, 43, 47, 127], 0, ⟨77851785166848, 41296625615245⟩, []⟩
private def es50 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck50 : checkBranch s50 127 270 es50 = true := by decide
private def s51 : St := ⟨61, [13, 17, 43], 1, ⟨12671188992, 6918516605⟩, []⟩
private def es51 : List Edge := [⟨67, 2, 0, [17]⟩, ⟨101, 1, 1, [17]⟩, ⟨103, 3, 0, [13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck51 : checkBranch s51 61 126 es51 = true := by decide
private def s52 : St := ⟨67, [13, 43, 67], 1, ⟨861640851456, 463540612535⟩, []⟩
private def es52 : List Edge := [⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck52 : checkBranch s52 67 190 es52 = true := by decide
private def s53 : St := ⟨103, [43, 67, 103], 1, ⟨89610648551424, 47744683091105⟩, []⟩
private def es53 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck53 : checkBranch s53 103 190 es53 = true := by decide
private def s54 : St := ⟨127, [43, 67, 103, 127], 1, ⟨11470163014582272, 6063574752570335⟩, []⟩
private def es54 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck54 : checkBranch s54 127 190 es54 = true := by decide
private def s55 : St := ⟨127, [13, 43, 67, 127], 1, ⟨110290028986368, 58869657791945⟩, []⟩
private def es55 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck55 : checkBranch s55 127 190 es55 = true := by decide
private def s56 : St := ⟨101, [13, 43, 101], 0, ⟨1292461277184, 698770177105⟩, []⟩
private theorem ck56 : checkPrune s56 = true := by decide
private def s57 : St := ⟨103, [17, 43, 103], 1, ⟨1317803655168, 712607210315⟩, []⟩
private def es57 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck57 : checkBranch s57 103 126 es57 = true := by decide
private def s58 : St := ⟨47, [11, 13, 17, 31, 47], 0, ⟨222953472, 123968845⟩, [61]⟩
private def es58 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck58 : checkBranch s58 47 61 es58 = true := by decide
private def s59 : St := ⟨61, [11, 13, 17, 47], 0, ⟨13823115264, 7562099545⟩, []⟩
private def es59 : List Edge := [⟨67, 2, 0, [17]⟩, ⟨103, 3, 0, [13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck59 : checkBranch s59 61 126 es59 = true := by decide
private def s60 : St := ⟨67, [11, 13, 47, 67], 0, ⟨939971837952, 506660669515⟩, []⟩
private def es60 : List Edge := [⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck60 : checkBranch s60 67 570 es60 = true := by decide
private def s61 : St := ⟨103, [11, 47, 67, 103], 0, ⟨97757071147008, 52186048960045⟩, []⟩
private def es61 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck61 : checkBranch s61 103 750 es61 = true := by decide
private def s62 : St := ⟨127, [11, 47, 67, 103, 127], 0, ⟨12512905106817024, 6627628217925715⟩, []⟩
private def es62 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck62 : checkBranch s62 127 750 es62 = true := by decide
private def s63 : St := ⟨127, [11, 13, 47, 67, 127], 0, ⟨120316395257856, 64345905028405⟩, []⟩
private def es63 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck63 : checkBranch s63 127 570 es63 = true := by decide
private def s64 : St := ⟨103, [11, 17, 47, 103], 0, ⟨1437603987456, 778896253135⟩, []⟩
private def es64 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck64 : checkBranch s64 103 126 es64 = true := by decide
private def s65 : St := ⟨61, [11, 13, 17], 1, ⟨287981568, 160895735⟩, []⟩
private def es65 : List Edge := [⟨67, 2, 0, [17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck65 : checkBranch s65 61 100 es65 = true := by decide
private def s66 : St := ⟨67, [11, 13, 67], 1, ⟨19582746624, 10780014245⟩, []⟩
private def es66 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck66 : checkBranch s66 67 102 es66 = true := by decide
private def s67 : St := ⟨23, [11, 13, 23], 2, ⟨193536, 115115⟩, [31, 61]⟩
private def es67 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck67 : checkBranch s67 23 31 es67 = true := by decide
private def s68 : St := ⟨31, [11, 13, 23, 31], 2, ⟨6193152, 3568565⟩, [61]⟩
private def es68 : List Edge := [⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck68 : checkBranch s68 31 61 es68 = true := by decide
private def s69 : St := ⟨43, [13, 23, 31, 43], 2, ⟨272498688, 153448295⟩, [61]⟩
private def es69 : List Edge := [⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck69 : checkBranch s69 43 61 es69 = true := by decide
private def s70 : St := ⟨47, [13, 23, 31, 43, 47], 1, ⟨13079937024, 7212069865⟩, [61]⟩
private def es70 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck70 : checkBranch s70 47 61 es70 = true := by decide
private def s71 : St := ⟨61, [13, 23, 43, 47], 1, ⟨810956095488, 439936261765⟩, []⟩
private def es71 : List Edge := [⟨103, 3, 0, [13]⟩, ⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck71 : checkBranch s71 61 136 es71 = true := by decide
private def s72 : St := ⟨103, [23, 43, 47, 103], 1, ⟨84339433930752, 45313434961795⟩, []⟩
private def es72 : List Edge := [⟨127, 7, 0, []⟩, ⟨137, 1, 1, [23]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck72 : checkBranch s72 103 190 es72 = true := by decide
private def s73 : St := ⟨127, [23, 43, 47, 103, 127], 1, ⟨10795447543136256, 5754806240147965⟩, []⟩
private def es73 : List Edge := [⟨137, 1, 1, [23]⟩, ⟨191, 6, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck73 : checkBranch s73 127 256 es73 = true := by decide
private def s74 : St := ⟨137, [43, 47, 103, 127, 137], 0, ⟨1489771760952803328, 788408454900271205⟩, []⟩
private def es74 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck74 : checkBranch s74 137 546 es74 = true := by decide
private def s75 : St := ⟨191, [23, 43, 47, 103, 127, 191], 0, ⟨2072725928282161152, 1099167991868261315⟩, []⟩
private theorem ck75 : checkPrune s75 = true := by decide
private def s76 : St := ⟨137, [43, 47, 103, 137], 0, ⟨11638841882443776, 6207940589765915⟩, []⟩
private theorem ck76 : checkPrune s76 = true := by decide
private def s77 : St := ⟨127, [13, 23, 43, 47, 127], 1, ⟨103802380222464, 55871905244155⟩, []⟩
private def es77 : List Edge := [⟨137, 1, 1, [23]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck77 : checkBranch s77 127 190 es77 = true := by decide
private def s78 : St := ⟨137, [13, 43, 47, 127, 137], 0, ⟨14324728470700032, 7654451018449235⟩, []⟩
private theorem ck78 : checkPrune s78 = true := by decide
private def s79 : St := ⟨61, [13, 23, 43], 2, ⟨16894918656, 9360345995⟩, []⟩
private def es79 : List Edge := [⟨71, 3, 2, []⟩, ⟨103, 3, 0, [13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck79 : checkBranch s79 61 126 es79 = true := by decide
private def s80 : St := ⟨71, [13, 23, 43, 71], 0, ⟨1216434143232, 664584565645⟩, []⟩
private def es80 : List Edge := [⟨103, 3, 0, [13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck80 : checkBranch s80 71 126 es80 = true := by decide
private def s81 : St := ⟨103, [23, 43, 71, 103], 0, ⟨126509150896128, 68452210261435⟩, []⟩
private def es81 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck81 : checkBranch s81 103 126 es81 = true := by decide
private def s82 : St := ⟨103, [23, 43, 103], 2, ⟨1757071540224, 964115637485⟩, []⟩
private def es82 : List Edge := [⟨127, 7, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck82 : checkBranch s82 103 136 es82 = true := by decide
private def s83 : St := ⟨127, [23, 43, 103, 127], 2, ⟨224905157148672, 122442685960595⟩, []⟩
private theorem ck83 : checkPrune s83 = true := by decide
private def s84 : St := ⟨47, [11, 13, 23, 31, 47], 1, ⟨297271296, 167722555⟩, [61]⟩
private def es84 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck84 : checkBranch s84 47 61 es84 = true := by decide
private def s85 : St := ⟨61, [11, 13, 23, 47], 1, ⟨18430820352, 10231075855⟩, []⟩
private def es85 : List Edge := [⟨103, 3, 0, [13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck85 : checkBranch s85 61 126 es85 = true := by decide
private def s86 : St := ⟨103, [11, 23, 47, 103], 1, ⟨1916805316608, 1053800813065⟩, []⟩
private def es86 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck86 : checkBranch s86 103 126 es86 = true := by decide
private def s87 : St := ⟨61, [11, 13, 23], 2, ⟨383975424, 217682465⟩, []⟩
private def es87 : List Edge := [⟨71, 3, 2, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck87 : checkBranch s87 61 102 es87 = true := by decide
private def s88 : St := ⟨71, [11, 13, 23, 71], 0, ⟨27646230528, 15455455015⟩, []⟩
private def es88 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck88 : checkBranch s88 71 102 es88 = true := by decide
private def s89 : St := ⟨31, [11, 13, 31], 3, ⟨258048, 155155⟩, [61]⟩
private def es89 : List Edge := [⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩, ⟨53, 1, 3, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck89 : checkBranch s89 31 61 es89 = true := by decide
private def s90 : St := ⟨43, [13, 31, 43], 3, ⟨11354112, 6671665⟩, [61]⟩
private def es90 : List Edge := [⟨47, 4, 1, []⟩, ⟨53, 1, 3, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck90 : checkBranch s90 43 61 es90 = true := by decide
private def s91 : St := ⟨47, [13, 31, 43, 47], 2, ⟨544997376, 313568255⟩, [61]⟩
private def es91 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck91 : checkBranch s91 47 61 es91 = true := by decide
private def s92 : St := ⟨61, [13, 43, 47], 2, ⟨33789837312, 19127663555⟩, []⟩
private def es92 : List Edge := [⟨71, 3, 2, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck92 : checkBranch s92 61 102 es92 = true := by decide
private def s93 : St := ⟨71, [13, 43, 47, 71], 0, ⟨2432868286464, 1358064112405⟩, []⟩
private theorem ck93 : checkPrune s93 = true := by decide
private def s94 : St := ⟨53, [13, 31, 43, 53], 0, ⟨613122048, 353598245⟩, [61]⟩
private theorem ck94 : checkPrune s94 = true := by decide
private def s95 : St := ⟨61, [13, 43], 3, ⟨703954944, 406971565⟩, []⟩
private def es95 : List Edge := [⟨71, 3, 2, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck95 : checkBranch s95 61 102 es95 = true := by decide
private def s96 : St := ⟨71, [13, 43, 71], 1, ⟨50684755968, 28894981115⟩, []⟩
private theorem ck96 : checkPrune s96 = true := by decide
private def s97 : St := ⟨47, [11, 13, 31, 47], 2, ⟨12386304, 7292285⟩, [61]⟩
private def es97 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck97 : checkBranch s97 47 61 es97 = true := by decide
private def s98 : St := ⟨61, [11, 13, 47], 2, ⟨767950848, 444829385⟩, []⟩
private def es98 : List Edge := [⟨71, 3, 2, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck98 : checkBranch s98 61 102 es98 = true := by decide
private def s99 : St := ⟨71, [11, 13, 47, 71], 0, ⟨55292461056, 31582886335⟩, []⟩
private theorem ck99 : checkPrune s99 = true := by decide
private def s100 : St := ⟨53, [11, 13, 31, 53], 0, ⟨13934592, 8223215⟩, [61]⟩
private theorem ck100 : checkPrune s100 = true := by decide
private def s101 : St := ⟨61, [11, 13], 3, ⟨15998976, 9464455⟩, []⟩
private def es101 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck101 : checkBranch s101 61 70 es101 = true := by decide
private def s102 : St := ⟨17, [7, 11, 17], 1, ⟨10368, 6545⟩, [31, 61]⟩
private def es102 : List Edge := [⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck102 : checkBranch s102 17 31 es102 = true := by decide
private def s103 : St := ⟨23, [7, 11, 17, 23], 0, ⟨248832, 150535⟩, [31, 61]⟩
private def es103 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck103 : checkBranch s103 23 31 es103 = true := by decide
private def s104 : St := ⟨31, [7, 11, 17, 23, 31], 0, ⟨7962624, 4666585⟩, [61]⟩
private def es104 : List Edge := [⟨43, 2, 0, [11]⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck104 : checkBranch s104 31 61 es104 = true := by decide
private def s105 : St := ⟨43, [7, 17, 23, 31, 43], 0, ⟨350355456, 200663155⟩, [61]⟩
private def es105 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck105 : checkBranch s105 43 61 es105 = true := by decide
private def s106 : St := ⟨61, [7, 17, 23, 43], 0, ⟨21722038272, 12240452455⟩, []⟩
private def es106 : List Edge := [⟨67, 2, 0, [17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck106 : checkBranch s106 61 126 es106 = true := by decide
private def s107 : St := ⟨67, [7, 23, 43, 67], 0, ⟨1477098602496, 820110314485⟩, []⟩
private def es107 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck107 : checkBranch s107 67 126 es107 = true := by decide
private def s108 : St := ⟨61, [7, 11, 17, 23], 0, ⟨493682688, 284661685⟩, []⟩
private def es108 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck108 : checkBranch s108 61 66 es108 = true := by decide
private def s109 : St := ⟨31, [7, 11, 17, 31], 1, ⟨331776, 202895⟩, [61]⟩
private def es109 : List Edge := [⟨41, 1, 1, [7]⟩, ⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck109 : checkBranch s109 31 60 es109 = true := by decide
private def s110 : St := ⟨41, [11, 17, 31, 41], 0, ⟨13934592, 8318695⟩, [61]⟩
private theorem ck110 : checkPrune s110 = true := by decide
private def s111 : St := ⟨43, [7, 17, 31, 43], 1, ⟨14598144, 8724485⟩, [61]⟩
private def es111 : List Edge := [⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck111 : checkBranch s111 43 60 es111 = true := by decide
private def s112 : St := ⟨47, [7, 17, 31, 43, 47], 0, ⟨700710912, 410050795⟩, [61]⟩
private def es112 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck112 : checkBranch s112 47 61 es112 = true := by decide
private def s113 : St := ⟨61, [7, 17, 43, 47], 0, ⟨43444076544, 25013098495⟩, []⟩
private theorem ck113 : checkPrune s113 = true := by decide
private def s114 : St := ⟨47, [7, 11, 17, 31, 47], 0, ⟨15925248, 9536065⟩, [61]⟩
private def es114 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck114 : checkBranch s114 47 60 es114 = true := by decide
private def s115 : St := ⟨23, [7, 11, 23], 2, ⟨13824, 8855⟩, [31, 61]⟩
private def es115 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck115 : checkBranch s115 23 31 es115 = true := by decide
private def s116 : St := ⟨31, [7, 11, 23, 31], 2, ⟨442368, 274505⟩, [61]⟩
private def es116 : List Edge := [⟨41, 1, 1, [7]⟩, ⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck116 : checkBranch s116 31 61 es116 = true := by decide
private def s117 : St := ⟨41, [11, 23, 31, 41], 1, ⟨18579456, 11254705⟩, [61]⟩
private def es117 : List Edge := [⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck117 : checkBranch s117 41 60 es117 = true := by decide
private def s118 : St := ⟨43, [23, 31, 41, 43], 1, ⟨817496064, 483952315⟩, [61]⟩
private def es118 : List Edge := [⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck118 : checkBranch s118 43 60 es118 = true := by decide
private def s119 : St := ⟨47, [23, 31, 41, 43, 47], 0, ⟨39239811072, 22745758805⟩, [61]⟩
private def es119 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck119 : checkBranch s119 47 61 es119 = true := by decide
private def s120 : St := ⟨61, [23, 41, 43, 47], 0, ⟨2432868286464, 1387491287105⟩, []⟩
private theorem ck120 : checkPrune s120 = true := by decide
private def s121 : St := ⟨47, [11, 23, 31, 41, 47], 0, ⟨891813888, 528971135⟩, [61]⟩
private def es121 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck121 : checkBranch s121 47 60 es121 = true := by decide
private def s122 : St := ⟨43, [7, 23, 31, 43], 2, ⟨19464192, 11803715⟩, [61]⟩
private def es122 : List Edge := [⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck122 : checkBranch s122 43 61 es122 = true := by decide
private def s123 : St := ⟨47, [7, 23, 31, 43, 47], 1, ⟨934281216, 554774605⟩, [61]⟩
private def es123 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck123 : checkBranch s123 47 61 es123 = true := by decide
private def s124 : St := ⟨61, [7, 23, 43, 47], 1, ⟨57925435392, 33841250905⟩, []⟩
private def es124 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck124 : checkBranch s124 61 82 es124 = true := by decide
private def s125 : St := ⟨61, [7, 23, 43], 2, ⟨1206779904, 720026615⟩, []⟩
private theorem ck125 : checkPrune s125 = true := by decide
private def s126 : St := ⟨47, [7, 11, 23, 31, 47], 1, ⟨21233664, 12901735⟩, [61]⟩
private def es126 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck126 : checkBranch s126 47 61 es126 = true := by decide
private def s127 : St := ⟨61, [7, 11, 23, 47], 1, ⟨1316487168, 787005835⟩, []⟩
private theorem ck127 : checkPrune s127 = true := by decide
private def s128 : St := ⟨61, [7, 11, 23], 2, ⟨27426816, 16744805⟩, []⟩
private theorem ck128 : checkPrune s128 = true := by decide
private def s129 : St := ⟨31, [7, 11, 31], 3, ⟨18432, 11935⟩, [61]⟩
private def es129 : List Edge := [⟨41, 1, 1, [7]⟩, ⟨43, 2, 0, [11]⟩, ⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck129 : checkBranch s129 31 52 es129 = true := by decide
private def s130 : St := ⟨41, [11, 31, 41], 2, ⟨774144, 489335⟩, [61]⟩
private theorem ck130 : checkPrune s130 = true := by decide
private def s131 : St := ⟨43, [7, 31, 43], 3, ⟨811008, 513205⟩, [61]⟩
private def es131 : List Edge := [⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck131 : checkBranch s131 43 52 es131 = true := by decide
private def s132 : St := ⟨47, [7, 31, 43, 47], 2, ⟨38928384, 24120635⟩, [61]⟩
private def es132 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck132 : checkBranch s132 47 60 es132 = true := by decide
private def s133 : St := ⟨47, [7, 11, 31, 47], 2, ⟨884736, 560945⟩, [61]⟩
private def es133 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck133 : checkBranch s133 47 60 es133 = true := by decide
private def s134 : St := ⟨13, [13], 4, ⟨672, 455⟩, [31, 61]⟩
private def es134 : List Edge := [⟨17, 1, 2, []⟩, ⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck134 : checkBranch s134 13 31 es134 = true := by decide
private def s135 : St := ⟨17, [13, 17], 2, ⟨12096, 7735⟩, [31, 61]⟩
private def es135 : List Edge := [⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck135 : checkBranch s135 17 31 es135 = true := by decide
private def s136 : St := ⟨23, [13, 17, 23], 1, ⟨290304, 177905⟩, [31, 61]⟩
private def es136 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck136 : checkBranch s136 23 31 es136 = true := by decide
private def s137 : St := ⟨31, [13, 17, 23, 31], 1, ⟨9289728, 5515055⟩, [61]⟩
private def es137 : List Edge := [⟨47, 4, 1, []⟩, ⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck137 : checkBranch s137 31 61 es137 = true := by decide
private def s138 : St := ⟨47, [13, 17, 23, 31, 47], 0, ⟨445906944, 259207585⟩, [61]⟩
private def es138 : List Edge := [⟨61, 1, 0, [31]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck138 : checkBranch s138 47 61 es138 = true := by decide
private def s139 : St := ⟨61, [13, 17, 23, 47], 0, ⟨27646230528, 15811662685⟩, []⟩
private def es139 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck139 : checkBranch s139 61 66 es139 = true := by decide
private def s140 : St := ⟨61, [13, 17, 23], 1, ⟨575963136, 336418355⟩, []⟩
private theorem ck140 : checkPrune s140 = true := by decide
private def s141 : St := ⟨31, [13, 17, 31], 2, ⟨387072, 239785⟩, [61]⟩
private def es141 : List Edge := [⟨47, 4, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck141 : checkBranch s141 31 60 es141 = true := by decide
private def s142 : St := ⟨47, [13, 17, 31, 47], 1, ⟨18579456, 11269895⟩, [61]⟩
private def es142 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck142 : checkBranch s142 47 60 es142 = true := by decide
private def s143 : St := ⟨23, [13, 23], 3, ⟨16128, 10465⟩, [31, 61]⟩
private def es143 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck143 : checkBranch s143 23 31 es143 = true := by decide
private def s144 : St := ⟨31, [13, 23, 31], 3, ⟨516096, 324415⟩, [61]⟩
private def es144 : List Edge := [⟨47, 4, 1, []⟩, ⟨53, 1, 3, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck144 : checkBranch s144 31 60 es144 = true := by decide
private def s145 : St := ⟨47, [13, 23, 31, 47], 2, ⟨24772608, 15247505⟩, [61]⟩
private def es145 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck145 : checkBranch s145 47 60 es145 = true := by decide
private def s146 : St := ⟨53, [13, 23, 31, 53], 0, ⟨27869184, 17193995⟩, [61]⟩
private theorem ck146 : checkPrune s146 = true := by decide
private def s147 : St := ⟨31, [13, 31], 4, ⟨21504, 14105⟩, [61]⟩
private def es147 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck147 : checkBranch s147 31 46 es147 = true := by decide
private def s148 : St := ⟨17, [7, 17], 2, ⟨864, 595⟩, [31, 61]⟩
private def es148 : List Edge := [⟨23, 3, 1, []⟩, ⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck148 : checkBranch s148 17 31 es148 = true := by decide
private def s149 : St := ⟨23, [7, 17, 23], 1, ⟨20736, 13685⟩, [31, 61]⟩
private def es149 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck149 : checkBranch s149 23 31 es149 = true := by decide
private def s150 : St := ⟨31, [7, 17, 23, 31], 1, ⟨663552, 424235⟩, [61]⟩
private def es150 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck150 : checkBranch s150 31 40 es150 = true := by decide
private def s151 : St := ⟨31, [7, 17, 31], 2, ⟨27648, 18445⟩, [61]⟩
private def es151 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck151 : checkBranch s151 31 40 es151 = true := by decide
private def s152 : St := ⟨23, [7, 23], 3, ⟨1152, 805⟩, [31, 61]⟩
private def es152 : List Edge := [⟨31, 5, 0, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck152 : checkBranch s152 23 31 es152 = true := by decide
private def s153 : St := ⟨31, [7, 23, 31], 3, ⟨36864, 24955⟩, [61]⟩
private def es153 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck153 : checkBranch s153 31 40 es153 = true := by decide
private def s154 : St := ⟨31, [7, 31], 4, ⟨1536, 1085⟩, [61]⟩
private def es154 : List Edge := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck154 : checkBranch s154 31 40 es154 = true := by decide
private def s155 : St := ⟨11, [11], 3, ⟨72, 55⟩, [31, 61]⟩
private def es155 : List Edge := [⟨17, 1, 2, []⟩, ⟨23, 3, 1, []⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ck155 : checkBranch s155 11 30 es155 = true := by decide
private def s156 : St := ⟨17, [11, 17], 1, ⟨1296, 935⟩, [31, 61]⟩
private theorem ck156 : checkPrune s156 = true := by decide
private def s157 : St := ⟨23, [11, 23], 2, ⟨1728, 1265⟩, [31, 61]⟩
private theorem ck157 : checkPrune s157 = true := by decide
private def s158 : St := ⟨17, [17], 2, ⟨108, 85⟩, [31, 61]⟩
private theorem ck158 : checkPrune s158 = true := by decide
private theorem close158 {V : St → Prop} (r : Rules V) : ¬ V s158 := by
  exact r.prune _ ck158
private theorem close157 {V : St → Prop} (r : Rules V) : ¬ V s157 := by
  exact r.prune _ ck157
private theorem close156 {V : St → Prop} (r : Rules V) : ¬ V s156 := by
  exact r.prune _ ck156
private theorem close155 {V : St → Prop} (r : Rules V) : ¬ V s155 := by
  apply r.branch _ 11 30 es155 ck155
  intro e he
  simp only [es155, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close156 r
  · subst e
    exact close157 r
private theorem close154 {V : St → Prop} (r : Rules V) : ¬ V s154 := by
  apply r.branch _ 31 40 es154 ck154
  intro e he
  simp only [es154, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close153 {V : St → Prop} (r : Rules V) : ¬ V s153 := by
  apply r.branch _ 31 40 es153 ck153
  intro e he
  simp only [es153, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close152 {V : St → Prop} (r : Rules V) : ¬ V s152 := by
  apply r.branch _ 23 31 es152 ck152
  intro e he
  simp only [es152, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close153 r
private theorem close151 {V : St → Prop} (r : Rules V) : ¬ V s151 := by
  apply r.branch _ 31 40 es151 ck151
  intro e he
  simp only [es151, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close150 {V : St → Prop} (r : Rules V) : ¬ V s150 := by
  apply r.branch _ 31 40 es150 ck150
  intro e he
  simp only [es150, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close149 {V : St → Prop} (r : Rules V) : ¬ V s149 := by
  apply r.branch _ 23 31 es149 ck149
  intro e he
  simp only [es149, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close150 r
private theorem close148 {V : St → Prop} (r : Rules V) : ¬ V s148 := by
  apply r.branch _ 17 31 es148 ck148
  intro e he
  simp only [es148, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close149 r
  · subst e
    exact close151 r
private theorem close147 {V : St → Prop} (r : Rules V) : ¬ V s147 := by
  apply r.branch _ 31 46 es147 ck147
  intro e he
  simp only [es147, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close146 {V : St → Prop} (r : Rules V) : ¬ V s146 := by
  exact r.prune _ ck146
private theorem close145 {V : St → Prop} (r : Rules V) : ¬ V s145 := by
  apply r.branch _ 47 60 es145 ck145
  intro e he
  simp only [es145, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close144 {V : St → Prop} (r : Rules V) : ¬ V s144 := by
  apply r.branch _ 31 60 es144 ck144
  intro e he
  simp only [es144, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close145 r
  · subst e
    exact close146 r
private theorem close143 {V : St → Prop} (r : Rules V) : ¬ V s143 := by
  apply r.branch _ 23 31 es143 ck143
  intro e he
  simp only [es143, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close144 r
private theorem close142 {V : St → Prop} (r : Rules V) : ¬ V s142 := by
  apply r.branch _ 47 60 es142 ck142
  intro e he
  simp only [es142, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close141 {V : St → Prop} (r : Rules V) : ¬ V s141 := by
  apply r.branch _ 31 60 es141 ck141
  intro e he
  simp only [es141, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close142 r
private theorem close140 {V : St → Prop} (r : Rules V) : ¬ V s140 := by
  exact r.prune _ ck140
private theorem close139 {V : St → Prop} (r : Rules V) : ¬ V s139 := by
  apply r.branch _ 61 66 es139 ck139
  intro e he
  simp only [es139, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close138 {V : St → Prop} (r : Rules V) : ¬ V s138 := by
  apply r.branch _ 47 61 es138 ck138
  intro e he
  simp only [es138, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close139 r
private theorem close137 {V : St → Prop} (r : Rules V) : ¬ V s137 := by
  apply r.branch _ 31 61 es137 ck137
  intro e he
  simp only [es137, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close138 r
  · subst e
    exact close140 r
private theorem close136 {V : St → Prop} (r : Rules V) : ¬ V s136 := by
  apply r.branch _ 23 31 es136 ck136
  intro e he
  simp only [es136, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close137 r
private theorem close135 {V : St → Prop} (r : Rules V) : ¬ V s135 := by
  apply r.branch _ 17 31 es135 ck135
  intro e he
  simp only [es135, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close136 r
  · subst e
    exact close141 r
private theorem close134 {V : St → Prop} (r : Rules V) : ¬ V s134 := by
  apply r.branch _ 13 31 es134 ck134
  intro e he
  simp only [es134, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close135 r
  · subst e
    exact close143 r
  · subst e
    exact close147 r
private theorem close133 {V : St → Prop} (r : Rules V) : ¬ V s133 := by
  apply r.branch _ 47 60 es133 ck133
  intro e he
  simp only [es133, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close132 {V : St → Prop} (r : Rules V) : ¬ V s132 := by
  apply r.branch _ 47 60 es132 ck132
  intro e he
  simp only [es132, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close131 {V : St → Prop} (r : Rules V) : ¬ V s131 := by
  apply r.branch _ 43 52 es131 ck131
  intro e he
  simp only [es131, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close132 r
private theorem close130 {V : St → Prop} (r : Rules V) : ¬ V s130 := by
  exact r.prune _ ck130
private theorem close129 {V : St → Prop} (r : Rules V) : ¬ V s129 := by
  apply r.branch _ 31 52 es129 ck129
  intro e he
  simp only [es129, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close130 r
  · subst e
    exact close131 r
  · subst e
    exact close133 r
private theorem close128 {V : St → Prop} (r : Rules V) : ¬ V s128 := by
  exact r.prune _ ck128
private theorem close127 {V : St → Prop} (r : Rules V) : ¬ V s127 := by
  exact r.prune _ ck127
private theorem close126 {V : St → Prop} (r : Rules V) : ¬ V s126 := by
  apply r.branch _ 47 61 es126 ck126
  intro e he
  simp only [es126, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close127 r
private theorem close125 {V : St → Prop} (r : Rules V) : ¬ V s125 := by
  exact r.prune _ ck125
private theorem close124 {V : St → Prop} (r : Rules V) : ¬ V s124 := by
  apply r.branch _ 61 82 es124 ck124
  intro e he
  simp only [es124, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close123 {V : St → Prop} (r : Rules V) : ¬ V s123 := by
  apply r.branch _ 47 61 es123 ck123
  intro e he
  simp only [es123, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close124 r
private theorem close122 {V : St → Prop} (r : Rules V) : ¬ V s122 := by
  apply r.branch _ 43 61 es122 ck122
  intro e he
  simp only [es122, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close123 r
  · subst e
    exact close125 r
private theorem close121 {V : St → Prop} (r : Rules V) : ¬ V s121 := by
  apply r.branch _ 47 60 es121 ck121
  intro e he
  simp only [es121, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close120 {V : St → Prop} (r : Rules V) : ¬ V s120 := by
  exact r.prune _ ck120
private theorem close119 {V : St → Prop} (r : Rules V) : ¬ V s119 := by
  apply r.branch _ 47 61 es119 ck119
  intro e he
  simp only [es119, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close120 r
private theorem close118 {V : St → Prop} (r : Rules V) : ¬ V s118 := by
  apply r.branch _ 43 60 es118 ck118
  intro e he
  simp only [es118, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close119 r
private theorem close117 {V : St → Prop} (r : Rules V) : ¬ V s117 := by
  apply r.branch _ 41 60 es117 ck117
  intro e he
  simp only [es117, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close118 r
  · subst e
    exact close121 r
private theorem close116 {V : St → Prop} (r : Rules V) : ¬ V s116 := by
  apply r.branch _ 31 61 es116 ck116
  intro e he
  simp only [es116, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h | h
  · subst e
    exact close117 r
  · subst e
    exact close122 r
  · subst e
    exact close126 r
  · subst e
    exact close128 r
private theorem close115 {V : St → Prop} (r : Rules V) : ¬ V s115 := by
  apply r.branch _ 23 31 es115 ck115
  intro e he
  simp only [es115, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close116 r
private theorem close114 {V : St → Prop} (r : Rules V) : ¬ V s114 := by
  apply r.branch _ 47 60 es114 ck114
  intro e he
  simp only [es114, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close113 {V : St → Prop} (r : Rules V) : ¬ V s113 := by
  exact r.prune _ ck113
private theorem close112 {V : St → Prop} (r : Rules V) : ¬ V s112 := by
  apply r.branch _ 47 61 es112 ck112
  intro e he
  simp only [es112, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close113 r
private theorem close111 {V : St → Prop} (r : Rules V) : ¬ V s111 := by
  apply r.branch _ 43 60 es111 ck111
  intro e he
  simp only [es111, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close112 r
private theorem close110 {V : St → Prop} (r : Rules V) : ¬ V s110 := by
  exact r.prune _ ck110
private theorem close109 {V : St → Prop} (r : Rules V) : ¬ V s109 := by
  apply r.branch _ 31 60 es109 ck109
  intro e he
  simp only [es109, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close110 r
  · subst e
    exact close111 r
  · subst e
    exact close114 r
private theorem close108 {V : St → Prop} (r : Rules V) : ¬ V s108 := by
  apply r.branch _ 61 66 es108 ck108
  intro e he
  simp only [es108, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close107 {V : St → Prop} (r : Rules V) : ¬ V s107 := by
  apply r.branch _ 67 126 es107 ck107
  intro e he
  simp only [es107, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close106 {V : St → Prop} (r : Rules V) : ¬ V s106 := by
  apply r.branch _ 61 126 es106 ck106
  intro e he
  simp only [es106, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close107 r
private theorem close105 {V : St → Prop} (r : Rules V) : ¬ V s105 := by
  apply r.branch _ 43 61 es105 ck105
  intro e he
  simp only [es105, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close106 r
private theorem close104 {V : St → Prop} (r : Rules V) : ¬ V s104 := by
  apply r.branch _ 31 61 es104 ck104
  intro e he
  simp only [es104, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close105 r
  · subst e
    exact close108 r
private theorem close103 {V : St → Prop} (r : Rules V) : ¬ V s103 := by
  apply r.branch _ 23 31 es103 ck103
  intro e he
  simp only [es103, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close104 r
private theorem close102 {V : St → Prop} (r : Rules V) : ¬ V s102 := by
  apply r.branch _ 17 31 es102 ck102
  intro e he
  simp only [es102, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close103 r
  · subst e
    exact close109 r
private theorem close101 {V : St → Prop} (r : Rules V) : ¬ V s101 := by
  apply r.branch _ 61 70 es101 ck101
  intro e he
  simp only [es101, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close100 {V : St → Prop} (r : Rules V) : ¬ V s100 := by
  exact r.prune _ ck100
private theorem close99 {V : St → Prop} (r : Rules V) : ¬ V s99 := by
  exact r.prune _ ck99
private theorem close98 {V : St → Prop} (r : Rules V) : ¬ V s98 := by
  apply r.branch _ 61 102 es98 ck98
  intro e he
  simp only [es98, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close99 r
private theorem close97 {V : St → Prop} (r : Rules V) : ¬ V s97 := by
  apply r.branch _ 47 61 es97 ck97
  intro e he
  simp only [es97, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close98 r
private theorem close96 {V : St → Prop} (r : Rules V) : ¬ V s96 := by
  exact r.prune _ ck96
private theorem close95 {V : St → Prop} (r : Rules V) : ¬ V s95 := by
  apply r.branch _ 61 102 es95 ck95
  intro e he
  simp only [es95, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close96 r
private theorem close94 {V : St → Prop} (r : Rules V) : ¬ V s94 := by
  exact r.prune _ ck94
private theorem close93 {V : St → Prop} (r : Rules V) : ¬ V s93 := by
  exact r.prune _ ck93
private theorem close92 {V : St → Prop} (r : Rules V) : ¬ V s92 := by
  apply r.branch _ 61 102 es92 ck92
  intro e he
  simp only [es92, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close93 r
private theorem close91 {V : St → Prop} (r : Rules V) : ¬ V s91 := by
  apply r.branch _ 47 61 es91 ck91
  intro e he
  simp only [es91, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close92 r
private theorem close90 {V : St → Prop} (r : Rules V) : ¬ V s90 := by
  apply r.branch _ 43 61 es90 ck90
  intro e he
  simp only [es90, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close91 r
  · subst e
    exact close94 r
  · subst e
    exact close95 r
private theorem close89 {V : St → Prop} (r : Rules V) : ¬ V s89 := by
  apply r.branch _ 31 61 es89 ck89
  intro e he
  simp only [es89, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h | h
  · subst e
    exact close90 r
  · subst e
    exact close97 r
  · subst e
    exact close100 r
  · subst e
    exact close101 r
private theorem close88 {V : St → Prop} (r : Rules V) : ¬ V s88 := by
  apply r.branch _ 71 102 es88 ck88
  intro e he
  simp only [es88, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close87 {V : St → Prop} (r : Rules V) : ¬ V s87 := by
  apply r.branch _ 61 102 es87 ck87
  intro e he
  simp only [es87, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close88 r
private theorem close86 {V : St → Prop} (r : Rules V) : ¬ V s86 := by
  apply r.branch _ 103 126 es86 ck86
  intro e he
  simp only [es86, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close85 {V : St → Prop} (r : Rules V) : ¬ V s85 := by
  apply r.branch _ 61 126 es85 ck85
  intro e he
  simp only [es85, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close86 r
private theorem close84 {V : St → Prop} (r : Rules V) : ¬ V s84 := by
  apply r.branch _ 47 61 es84 ck84
  intro e he
  simp only [es84, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close85 r
private theorem close83 {V : St → Prop} (r : Rules V) : ¬ V s83 := by
  exact r.prune _ ck83
private theorem close82 {V : St → Prop} (r : Rules V) : ¬ V s82 := by
  apply r.branch _ 103 136 es82 ck82
  intro e he
  simp only [es82, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close83 r
private theorem close81 {V : St → Prop} (r : Rules V) : ¬ V s81 := by
  apply r.branch _ 103 126 es81 ck81
  intro e he
  simp only [es81, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close80 {V : St → Prop} (r : Rules V) : ¬ V s80 := by
  apply r.branch _ 71 126 es80 ck80
  intro e he
  simp only [es80, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close81 r
private theorem close79 {V : St → Prop} (r : Rules V) : ¬ V s79 := by
  apply r.branch _ 61 126 es79 ck79
  intro e he
  simp only [es79, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close80 r
  · subst e
    exact close82 r
private theorem close78 {V : St → Prop} (r : Rules V) : ¬ V s78 := by
  exact r.prune _ ck78
private theorem close77 {V : St → Prop} (r : Rules V) : ¬ V s77 := by
  apply r.branch _ 127 190 es77 ck77
  intro e he
  simp only [es77, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close78 r
private theorem close76 {V : St → Prop} (r : Rules V) : ¬ V s76 := by
  exact r.prune _ ck76
private theorem close75 {V : St → Prop} (r : Rules V) : ¬ V s75 := by
  exact r.prune _ ck75
private theorem close74 {V : St → Prop} (r : Rules V) : ¬ V s74 := by
  apply r.branch _ 137 546 es74 ck74
  intro e he
  simp only [es74, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close73 {V : St → Prop} (r : Rules V) : ¬ V s73 := by
  apply r.branch _ 127 256 es73 ck73
  intro e he
  simp only [es73, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close74 r
  · subst e
    exact close75 r
private theorem close72 {V : St → Prop} (r : Rules V) : ¬ V s72 := by
  apply r.branch _ 103 190 es72 ck72
  intro e he
  simp only [es72, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close73 r
  · subst e
    exact close76 r
private theorem close71 {V : St → Prop} (r : Rules V) : ¬ V s71 := by
  apply r.branch _ 61 136 es71 ck71
  intro e he
  simp only [es71, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close72 r
  · subst e
    exact close77 r
private theorem close70 {V : St → Prop} (r : Rules V) : ¬ V s70 := by
  apply r.branch _ 47 61 es70 ck70
  intro e he
  simp only [es70, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close71 r
private theorem close69 {V : St → Prop} (r : Rules V) : ¬ V s69 := by
  apply r.branch _ 43 61 es69 ck69
  intro e he
  simp only [es69, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close70 r
  · subst e
    exact close79 r
private theorem close68 {V : St → Prop} (r : Rules V) : ¬ V s68 := by
  apply r.branch _ 31 61 es68 ck68
  intro e he
  simp only [es68, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close69 r
  · subst e
    exact close84 r
  · subst e
    exact close87 r
private theorem close67 {V : St → Prop} (r : Rules V) : ¬ V s67 := by
  apply r.branch _ 23 31 es67 ck67
  intro e he
  simp only [es67, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close68 r
private theorem close66 {V : St → Prop} (r : Rules V) : ¬ V s66 := by
  apply r.branch _ 67 102 es66 ck66
  intro e he
  simp only [es66, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close65 {V : St → Prop} (r : Rules V) : ¬ V s65 := by
  apply r.branch _ 61 100 es65 ck65
  intro e he
  simp only [es65, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close66 r
private theorem close64 {V : St → Prop} (r : Rules V) : ¬ V s64 := by
  apply r.branch _ 103 126 es64 ck64
  intro e he
  simp only [es64, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close63 {V : St → Prop} (r : Rules V) : ¬ V s63 := by
  apply r.branch _ 127 570 es63 ck63
  intro e he
  simp only [es63, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close62 {V : St → Prop} (r : Rules V) : ¬ V s62 := by
  apply r.branch _ 127 750 es62 ck62
  intro e he
  simp only [es62, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close61 {V : St → Prop} (r : Rules V) : ¬ V s61 := by
  apply r.branch _ 103 750 es61 ck61
  intro e he
  simp only [es61, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close62 r
private theorem close60 {V : St → Prop} (r : Rules V) : ¬ V s60 := by
  apply r.branch _ 67 570 es60 ck60
  intro e he
  simp only [es60, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close61 r
  · subst e
    exact close63 r
private theorem close59 {V : St → Prop} (r : Rules V) : ¬ V s59 := by
  apply r.branch _ 61 126 es59 ck59
  intro e he
  simp only [es59, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close60 r
  · subst e
    exact close64 r
private theorem close58 {V : St → Prop} (r : Rules V) : ¬ V s58 := by
  apply r.branch _ 47 61 es58 ck58
  intro e he
  simp only [es58, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close59 r
private theorem close57 {V : St → Prop} (r : Rules V) : ¬ V s57 := by
  apply r.branch _ 103 126 es57 ck57
  intro e he
  simp only [es57, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close56 {V : St → Prop} (r : Rules V) : ¬ V s56 := by
  exact r.prune _ ck56
private theorem close55 {V : St → Prop} (r : Rules V) : ¬ V s55 := by
  apply r.branch _ 127 190 es55 ck55
  intro e he
  simp only [es55, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close54 {V : St → Prop} (r : Rules V) : ¬ V s54 := by
  apply r.branch _ 127 190 es54 ck54
  intro e he
  simp only [es54, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close53 {V : St → Prop} (r : Rules V) : ¬ V s53 := by
  apply r.branch _ 103 190 es53 ck53
  intro e he
  simp only [es53, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close54 r
private theorem close52 {V : St → Prop} (r : Rules V) : ¬ V s52 := by
  apply r.branch _ 67 190 es52 ck52
  intro e he
  simp only [es52, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close53 r
  · subst e
    exact close55 r
private theorem close51 {V : St → Prop} (r : Rules V) : ¬ V s51 := by
  apply r.branch _ 61 126 es51 ck51
  intro e he
  simp only [es51, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close52 r
  · subst e
    exact close56 r
  · subst e
    exact close57 r
private theorem close50 {V : St → Prop} (r : Rules V) : ¬ V s50 := by
  apply r.branch _ 127 270 es50 ck50
  intro e he
  simp only [es50, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close49 {V : St → Prop} (r : Rules V) : ¬ V s49 := by
  apply r.branch _ 127 270 es49 ck49
  intro e he
  simp only [es49, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close48 {V : St → Prop} (r : Rules V) : ¬ V s48 := by
  apply r.branch _ 103 270 es48 ck48
  intro e he
  simp only [es48, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close49 r
private theorem close47 {V : St → Prop} (r : Rules V) : ¬ V s47 := by
  apply r.branch _ 127 750 es47 ck47
  intro e he
  simp only [es47, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close46 {V : St → Prop} (r : Rules V) : ¬ V s46 := by
  apply r.branch _ 127 750 es46 ck46
  intro e he
  simp only [es46, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close45 {V : St → Prop} (r : Rules V) : ¬ V s45 := by
  apply r.branch _ 103 750 es45 ck45
  intro e he
  simp only [es45, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close46 r
private theorem close44 {V : St → Prop} (r : Rules V) : ¬ V s44 := by
  apply r.branch _ 67 750 es44 ck44
  intro e he
  simp only [es44, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close45 r
  · subst e
    exact close47 r
private theorem close43 {V : St → Prop} (r : Rules V) : ¬ V s43 := by
  apply r.branch _ 61 270 es43 ck43
  intro e he
  simp only [es43, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close44 r
  · subst e
    exact close48 r
  · subst e
    exact close50 r
private theorem close42 {V : St → Prop} (r : Rules V) : ¬ V s42 := by
  apply r.branch _ 47 61 es42 ck42
  intro e he
  simp only [es42, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close43 r
private theorem close41 {V : St → Prop} (r : Rules V) : ¬ V s41 := by
  apply r.branch _ 43 61 es41 ck41
  intro e he
  simp only [es41, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close42 r
  · subst e
    exact close51 r
private theorem close40 {V : St → Prop} (r : Rules V) : ¬ V s40 := by
  apply r.branch _ 31 61 es40 ck40
  intro e he
  simp only [es40, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close41 r
  · subst e
    exact close58 r
  · subst e
    exact close65 r
private theorem close39 {V : St → Prop} (r : Rules V) : ¬ V s39 := by
  apply r.branch _ 127 270 es39 ck39
  intro e he
  simp only [es39, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close38 {V : St → Prop} (r : Rules V) : ¬ V s38 := by
  apply r.branch _ 127 270 es38 ck38
  intro e he
  simp only [es38, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close37 {V : St → Prop} (r : Rules V) : ¬ V s37 := by
  apply r.branch _ 103 270 es37 ck37
  intro e he
  simp only [es37, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close38 r
private theorem close36 {V : St → Prop} (r : Rules V) : ¬ V s36 := by
  apply r.branch _ 127 366 es36 ck36
  intro e he
  simp only [es36, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close35 {V : St → Prop} (r : Rules V) : ¬ V s35 := by
  apply r.branch _ 127 366 es35 ck35
  intro e he
  simp only [es35, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close34 {V : St → Prop} (r : Rules V) : ¬ V s34 := by
  apply r.branch _ 103 366 es34 ck34
  intro e he
  simp only [es34, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close35 r
private theorem close33 {V : St → Prop} (r : Rules V) : ¬ V s33 := by
  apply r.branch _ 67 366 es33 ck33
  intro e he
  simp only [es33, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close34 r
  · subst e
    exact close36 r
private theorem close32 {V : St → Prop} (r : Rules V) : ¬ V s32 := by
  apply r.branch _ 61 270 es32 ck32
  intro e he
  simp only [es32, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close33 r
  · subst e
    exact close37 r
  · subst e
    exact close39 r
private theorem close31 {V : St → Prop} (r : Rules V) : ¬ V s31 := by
  apply r.branch _ 271 366 es31 ck31
  intro e he
  simp only [es31, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close30 {V : St → Prop} (r : Rules V) : ¬ V s30 := by
  apply r.branch _ 127 366 es30 ck30
  intro e he
  simp only [es30, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close31 r
private theorem close29 {V : St → Prop} (r : Rules V) : ¬ V s29 := by
  apply r.branch _ 367 732 es29 ck29
  intro e he
  simp only [es29, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close28 {V : St → Prop} (r : Rules V) : ¬ V s28 := by
  apply r.branch _ 541 732 es28 ck28
  intro e he
  simp only [es28, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close27 {V : St → Prop} (r : Rules V) : ¬ V s27 := by
  apply r.branch _ 367 732 es27 ck27
  intro e he
  simp only [es27, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close28 r
private theorem close26 {V : St → Prop} (r : Rules V) : ¬ V s26 := by
  apply r.branch _ 271 540 es26 ck26
  intro e he
  simp only [es26, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close27 r
private theorem close25 {V : St → Prop} (r : Rules V) : ¬ V s25 := by
  apply r.branch _ 127 822 es25 ck25
  intro e he
  simp only [es25, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close26 r
  · subst e
    exact close29 r
private theorem close24 {V : St → Prop} (r : Rules V) : ¬ V s24 := by
  apply r.branch _ 103 270 es24 ck24
  intro e he
  simp only [es24, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close25 r
private theorem close23 {V : St → Prop} (r : Rules V) : ¬ V s23 := by
  apply r.branch _ 367 732 es23 ck23
  intro e he
  simp only [es23, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close22 {V : St → Prop} (r : Rules V) : ¬ V s22 := by
  apply r.branch _ 127 1116 es22 ck22
  intro e he
  simp only [es22, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close23 r
private theorem close21 {V : St → Prop} (r : Rules V) : ¬ V s21 := by
  apply r.branch _ 367 732 es21 ck21
  intro e he
  simp only [es21, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close20 {V : St → Prop} (r : Rules V) : ¬ V s20 := by
  apply r.branch _ 823 1470 es20 ck20
  intro e he
  simp only [es20, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close19 {V : St → Prop} (r : Rules V) : ¬ V s19 := by
  apply r.branch _ 2143 3467 es19 ck19
  intro e he
  simp only [es19, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close18 {V : St → Prop} (r : Rules V) : ¬ V s18 := by
  apply r.branch _ 823 3467 es18 ck18
  intro e he
  simp only [es18, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close19 r
private theorem close17 {V : St → Prop} (r : Rules V) : ¬ V s17 := by
  apply r.branch _ 2143 3467 es17 ck17
  intro e he
  simp only [es17, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close16 {V : St → Prop} (r : Rules V) : ¬ V s16 := by
  apply r.branch _ 2143 3467 es16 ck16
  intro e he
  simp only [es16, List.mem_cons, List.mem_nil_iff, or_false] at he
private theorem close15 {V : St → Prop} (r : Rules V) : ¬ V s15 := by
  apply r.branch _ 823 3467 es15 ck15
  intro e he
  simp only [es15, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close16 r
private theorem close14 {V : St → Prop} (r : Rules V) : ¬ V s14 := by
  apply r.branch _ 733 3467 es14 ck14
  intro e he
  simp only [es14, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close15 r
  · subst e
    exact close17 r
private theorem close13 {V : St → Prop} (r : Rules V) : ¬ V s13 := by
  apply r.branch _ 367 2142 es13 ck13
  intro e he
  simp only [es13, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close14 r
  · subst e
    exact close18 r
private theorem close12 {V : St → Prop} (r : Rules V) : ¬ V s12 := by
  apply r.branch _ 127 1470 es12 ck12
  intro e he
  simp only [es12, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close13 r
  · subst e
    exact close20 r
private theorem close11 {V : St → Prop} (r : Rules V) : ¬ V s11 := by
  apply r.branch _ 103 822 es11 ck11
  intro e he
  simp only [es11, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close12 r
  · subst e
    exact close21 r
private theorem close10 {V : St → Prop} (r : Rules V) : ¬ V s10 := by
  apply r.branch _ 67 366 es10 ck10
  intro e he
  simp only [es10, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close11 r
  · subst e
    exact close22 r
private theorem close9 {V : St → Prop} (r : Rules V) : ¬ V s9 := by
  apply r.branch _ 61 270 es9 ck9
  intro e he
  simp only [es9, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close10 r
  · subst e
    exact close24 r
  · subst e
    exact close30 r
private theorem close8 {V : St → Prop} (r : Rules V) : ¬ V s8 := by
  apply r.branch _ 43 61 es8 ck8
  intro e he
  simp only [es8, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close9 r
private theorem close7 {V : St → Prop} (r : Rules V) : ¬ V s7 := by
  apply r.branch _ 31 61 es7 ck7
  intro e he
  simp only [es7, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close8 r
  · subst e
    exact close32 r
private theorem close6 {V : St → Prop} (r : Rules V) : ¬ V s6 := by
  apply r.branch _ 23 31 es6 ck6
  intro e he
  simp only [es6, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close7 r
private theorem close5 {V : St → Prop} (r : Rules V) : ¬ V s5 := by
  apply r.branch _ 17 31 es5 ck5
  intro e he
  simp only [es5, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h
  · subst e
    exact close6 r
  · subst e
    exact close40 r
private theorem close4 {V : St → Prop} (r : Rules V) : ¬ V s4 := by
  apply r.branch _ 13 31 es4 ck4
  intro e he
  simp only [es4, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close5 r
  · subst e
    exact close67 r
  · subst e
    exact close89 r
private theorem close3 {V : St → Prop} (r : Rules V) : ¬ V s3 := by
  apply r.branch _ 11 31 es3 ck3
  intro e he
  simp only [es3, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h | h
  · subst e
    exact close4 r
  · subst e
    exact close102 r
  · subst e
    exact close115 r
  · subst e
    exact close129 r
private theorem close2 {V : St → Prop} (r : Rules V) : ¬ V s2 := by
  apply r.branch _ 7 31 es2 ck2
  intro e he
  simp only [es2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h | h | h
  · subst e
    exact close3 r
  · subst e
    exact close134 r
  · subst e
    exact close148 r
  · subst e
    exact close152 r
  · subst e
    exact close154 r
private theorem close1 {V : St → Prop} (r : Rules V) : ¬ V s1 := by
  apply r.branch _ 5 22 es1 ck1
  intro e he
  simp only [es1, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with h | h | h
  · subst e
    exact close2 r
  · subst e
    exact close155 r
  · subst e
    exact close158 r
private theorem close0 {V : St → Prop} (r : Rules V) : ¬ V s0 := by
  apply r.branch _ 3 5 es0 ck0
  intro e he
  simp only [es0, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst e
  exact close1 r
theorem root_closed {V : St → Prop} (r : Rules V) : ¬ V init := close0 r
theorem root_no_extension (r : Rules Viable) : ∀ T, ¬ Valid init T := by
  intro T h
  exact root_closed r ⟨T,h⟩
theorem exclude_balance_v2one (r : Rules Viable) {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : 20 ≤ m) (hmod : m%4 = 2) : False :=
  root_no_extension r P (initial_valid hP h3P E hm hmod)
theorem exclude_balance_v2one_complete {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : 20 ≤ m) (hmod : m%4 = 2) : False :=
  exclude_balance_v2one rulesViable hP h3P E hm hmod
end Core243Small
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
  norm_num <;> ring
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
private theorem fold_num (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.n) (hf : ∀ p ∈ l, 0 < (f p).n) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).n := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem balance_weight {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    (∏ p ∈ P, AW p) = (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1) := by
  have hprodpos : 0 < ∏ p ∈ P, (p:ℚ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
  have hc : ((2:ℚ)^m+1)*244*∏ p ∈ P, ((p:ℚ)+1) =
      2^(m+1)*243*∏ p ∈ P, (p:ℚ) := by
    have hc := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hc
    exact hc
  have heq : (∏ p ∈ P, AW p) = (∏ p ∈ P, ((p:ℚ)+1))/∏ p ∈ P, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
    unfold AW
    field_simp
  rw [heq]
  have hpow : (0:ℚ) < 2^m := by positivity
  field_simp [hprodpos.ne', (show (2:ℚ)^m+1 ≠ 0 by positivity)]
  have hc' : (2:ℚ)^(m+1) = 2^m * 2 := pow_succ _ _
  rw [hc'] at hc
  norm_num at hc ⊢
  linear_combination hc / 2
theorem initial_fixed (cfg : Cfg) {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hnd : cfg.fixed.Nodup)
    (hfix : ∀ c ∈ cfg.fixed, c ∈ P)
    (hexhausted : ∀ c ∈ cfg.fixed, ∀ p ∈ P \ cfg.fixed.toFinset, ¬ c ∣ p+1)
    (h9 : 9 ∣ ∏ c ∈ cfg.fixed.toFinset, (c+1))
    (hlo : cfg.lower.val ≤ (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1))
    (hhi : (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1) < cfg.upper.val) :
    Valid cfg (init cfg) (P \ cfg.fixed.toFinset) := by
  classical
  let D := cfg.fixed.toFinset
  let T := P \ D
  have hD : D ⊆ P := fun c hc => hfix c (List.mem_toFinset.mp hc)
  have hT : T ⊆ P := Finset.sdiff_subset
  have hdis : Disjoint D T := Finset.disjoint_sdiff
  have hsplit : D ∪ T = P := Finset.union_sdiff_of_subset hD
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1,S2,S3,S4,S5,S6,S7,S8⟩ := facts hP hK E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  have hp5 : ∀ p ∈ P, 5 ≤ p := by
    intro p hp
    have hpr := (hP p hp).1
    have hp2 := (hP p hp).2
    have hp3 : p ≠ 3 := fun h => h3P (h ▸ hp)
    have hpge := hpr.two_le
    by_contra! hlt
    interval_cases p <;> norm_num at *
  have hinitW : (init cfg).w.val = ∏ p ∈ D, AW p := by
    change (cfg.fixed.foldl (fun (acc : Frac) p => acc.mul (aWeight p)) (⟨1,1⟩ : Frac)).val = _
    rw [fold_val]
    change (1:ℚ)/1 * (cfg.fixed.map (fun p => (aWeight p).val)).prod = _
    rw [div_one,one_mul]
    change _ = ∏ p ∈ cfg.fixed.toFinset, AW p
    rw [List.prod_toFinset AW hnd]
    have hm : cfg.fixed.map (fun p => (aWeight p).val) = cfg.fixed.map AW := by
      apply List.map_congr_left
      intro p hp
      exact val_a (hP p (hfix p hp)).1.pos
    rw [hm]
  have hfull : (init cfg).w.val * (∏ p ∈ T, AW p) =
      (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1) := by
    rw [hinitW,← Finset.prod_union hdis,hsplit,balance_weight hP E]
  change Valid cfg (init cfg) T
  refine ⟨by simp [init],by simp [init],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [init]
  · intro p hp
    have hp' := hT hp
    have h5 := hp5 p hp'
    exact ⟨(hP p hp').1,h5,by change 3<p; omega⟩
  · intro p hp c hc hc2 hc3 hd
    have hcP := S1 c hc hc2 (hn3 hc3) p (hT hp) hd
    have hnotD : c ∉ D := by
      intro hcd
      exact hexhausted c (List.mem_toFinset.mp hcd) p hp hd
    have hcT : c ∈ T := Finset.mem_sdiff.mpr ⟨hcP,hnotD⟩
    exact Finset.mem_union.mpr (Or.inr hcT)
  · intro p hp p' hp' c hc hc2 hc3 hd hd'
    exact S3 c hc hc2 (hn3 hc3) p (hT hp) p' (hT hp') hd hd'
  · intro p hp c hc hc2 hc3
    exact S6 c hc hc2 (hn3 hc3) p (hT hp)
  · intro p hp hpfix
    exact (Finset.mem_sdiff.mp hp).2 (List.mem_toFinset.mpr hpfix)
  · intro hbad
    change 3^4 ∣ ∏ p ∈ T, (p+1) at hbad
    have hm := mul_dvd_mul h9 hbad
    change 9 * 3^4 ∣ (∏ p ∈ D, (p+1)) * ∏ p ∈ T, (p+1) at hm
    rw [← Finset.prod_union hdis,hsplit] at hm
    have hb : 3^6 ∣ ∏ p ∈ P, (p+1) := by simpa using hm
    exact budget_kernel3 hP h3P E (Finset.Subset.refl _) (hb.mul_left (2^m+1))
  · constructor
    · apply fold_num
      · decide
      · intro p hp
        change 0 < p+1
        omega
    · apply fold_den
      · decide
      · intro p hp
        exact (hP p (hfix p hp)).1.pos
  · change cfg.lower.val ≤ (init cfg).w.val * ∏ p ∈ T, AW p
    rwa [hfull]
  · change (init cfg).w.val * (∏ p ∈ T, AW p) < cfg.upper.val
    rwa [hfull]
def commonLower : Frac := ⟨243*10^11-122,122*10^11⟩
def commonUpper : Frac := ⟨243,122⟩
def cfg17 : Cfg :=
  ⟨commonLower,commonUpper,41,[17,31,61],by decide,by decide⟩
def cfg257 : Cfg :=
  ⟨commonLower,commonUpper,41,[11,31,43,61,257],by decide,by decide⟩
private theorem low_window {m : Nat} (hm : 38 ≤ m) :
    commonLower.val ≤ (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1) ∧
    (243/122:ℚ)*(2:ℚ)^m/((2:ℚ)^m+1) < commonUpper.val := by
  have hpow : (2:ℚ)^38 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
  have hd : 0 < (2:ℚ)^m+1 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    norm_num [commonLower,Frac.val] at hpow ⊢
    linarith
  · rw [div_lt_iff₀ hd]
    norm_num [commonUpper,Frac.val]
    <;> linarith
private theorem seed17 {m : Nat} (hm : m%8=4) : 17 ∣ 2^m+1 := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, m=4*k := ⟨m/4,by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h
private theorem seed257 {m : Nat} (hm : m%16=8) : 257 ∣ 2^m+1 := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, m=8*k := ⟨m/8,by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h
theorem initial17 {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : 38 ≤ m) (hmod : m%8=4) :
    Valid cfg17 (init cfg17) (P \ cfg17.fixed.toFinset) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1,S2,S3,S4,S5,S6,S7,S8⟩ := facts hP hK E
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by decide) 61 h61 (by norm_num)
  have h17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (by decide) (seed17 hmod)
  obtain ⟨hl,hu⟩ := low_window hm
  refine initial_fixed cfg17 hP h3P E (by decide) ?_ ?_ (by decide) hl hu
  · intro c hc
    simp [cfg17] at hc
    rcases hc with rfl|rfl|rfl
    · exact h17
    · exact h31
    · exact h61
  · intro c hc p hp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpD := (Finset.mem_sdiff.mp hp).2
    simp [cfg17] at hc
    rcases hc with rfl|rfl|rfl
    · exact S4 17 (by norm_num) (by norm_num) (by decide) (seed17 hmod) p hpP
    · intro hd
      have he := S3 31 (by norm_num) (by norm_num) (by decide) p hpP 61 h61 hd (by norm_num)
      exact hpD (by rw [he]; decide)
    · exact S8 61 (by norm_num) (by norm_num) (by decide) (by norm_num) p hpP
theorem initial257 {m : Nat} {P : Finset Nat}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : 38 ≤ m) (hmod : m%16=8) :
    Valid cfg257 (init cfg257) (P \ cfg257.fixed.toFinset) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1,S2,S3,S4,S5,S6,S7,S8⟩ := facts hP hK E
  have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by decide) 61 h61 (by norm_num)
  have h257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (by decide) (seed257 hmod)
  have h43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (by decide) 257 h257 (by norm_num)
  have h11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by decide) 43 h43 (by norm_num)
  obtain ⟨hl,hu⟩ := low_window hm
  refine initial_fixed cfg257 hP h3P E (by decide) ?_ ?_ (by decide) hl hu
  · intro c hc
    simp [cfg257] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact h11
    · exact h31
    · exact h43
    · exact h61
    · exact h257
  · intro c hc p hp
    have hpP := (Finset.mem_sdiff.mp hp).1
    have hpD := (Finset.mem_sdiff.mp hp).2
    simp [cfg257] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · intro hd
      have he := S3 11 (by norm_num) (by norm_num) (by decide) p hpP 43 h43 hd (by norm_num)
      exact hpD (by rw [he]; decide)
    · intro hd
      have he := S3 31 (by norm_num) (by norm_num) (by decide) p hpP 61 h61 hd (by norm_num)
      exact hpD (by rw [he]; decide)
    · intro hd
      have he := S3 43 (by norm_num) (by norm_num) (by decide) p hpP 257 h257 hd (by norm_num)
      exact hpD (by rw [he]; decide)
    · exact S8 61 (by norm_num) (by norm_num) (by decide) (by norm_num) p hpP
    · exact S4 257 (by norm_num) (by norm_num) (by decide) (seed257 hmod) p hpP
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
namespace CertV2
open Core243Large Core243Preorder
private def e0 : Edge := ⟨524287,19,0,[]⟩
private def e1 : Edge := ⟨1048573,1,0,[524287]⟩
private def e2 : Edge := ⟨16381,1,0,[8191]⟩
private def e3 : Edge := ⟨4194271,5,0,[131071]⟩
private def e4 : Edge := ⟨8191,13,0,[]⟩
private def e5 : Edge := ⟨131071,17,0,[]⟩
private def e6 : Edge := ⟨16777183,5,0,[524287]⟩
private def e7 : Edge := ⟨127,7,0,[]⟩
private def e8 : Edge := ⟨19423,5,0,[607]⟩
private def e9 : Edge := ⟨33554167,3,0,[4194271]⟩
private def e10 : Edge := ⟨262111,5,0,[8191]⟩
private def e11 : Edge := ⟨13183,7,0,[103]⟩
private def e12 : Edge := ⟨823,3,0,[103]⟩
private def e13 : Edge := ⟨67108351,9,0,[131071]⟩
private def e14 : Edge := ⟨2147483647,31,0,[]⟩
private def e15 : Edge := ⟨770047,14,0,[47]⟩
private def e16 : Edge := ⟨3405823,11,0,[1663]⟩
private def e17 : Edge := ⟨2096893,1,0,[1048447]⟩
private def e18 : Edge := ⟨1663,7,0,[13]⟩
private def e19 : Edge := ⟨103,3,0,[13]⟩
private def e20 : Edge := ⟨11743,5,0,[367]⟩
private def e21 : Edge := ⟨155383,3,0,[19423]⟩
private def e22 : Edge := ⟨5503,7,0,[43]⟩
private def e23 : Edge := ⟨26407,3,0,[3301]⟩
private def e24 : Edge := ⟨524221,1,0,[262111]⟩
private def e25 : Edge := ⟨1169023,7,0,[9133]⟩
private def e26 : Edge := ⟨1048447,7,0,[8191]⟩
private def e27 : Edge := ⟨191,6,1,[]⟩
private def e28 : Edge := ⟨2288287,5,0,[43,1663]⟩
private def e29 : Edge := ⟨367,4,0,[23]⟩
private def e30 : Edge := ⟨38273023,19,0,[73]⟩
private def e31 : Edge := ⟨4746493,1,0,[2373247]⟩
private def e32 : Edge := ⟨47,4,1,[]⟩
private def e33 : Edge := ⟨9352183,3,0,[1169023]⟩
private def e34 : Edge := ⟨1689607,3,0,[127,1663]⟩
private def e35 : Edge := ⟨6152191,13,0,[751]⟩
private def e36 : Edge := ⟨151,3,0,[19]⟩
private def e37 : Edge := ⟨210943,11,0,[103]⟩
private def e38 : Edge := ⟨2373247,7,0,[18541]⟩
private def e39 : Edge := ⟨585727,12,0,[11,13]⟩
private def e40 : Edge := ⟨33548287,11,0,[16381]⟩
private def e41 : Edge := ⟨733,1,0,[367]⟩
private def e42 : Edge := ⟨1471,6,0,[23]⟩
private def e43 : Edge := ⟨157,1,0,[79]⟩
private def e44 : Edge := ⟨23,3,1,[]⟩
private def e45 : Edge := ⟨43,2,0,[11]⟩
private def e46 : Edge := ⟨571,2,0,[11,13]⟩
private def e47 : Edge := ⟨607,5,0,[19]⟩
private def e48 : Edge := ⟨6758431,5,0,[127,1663]⟩
private def e49 : Edge := ⟨73,1,0,[37]⟩
private def e50 : Edge := ⟨9343,7,0,[73]⟩
private def e51 : Edge := ⟨9492991,9,0,[18541]⟩
private def e52 : Edge := ⟨18127,4,0,[11,103]⟩
private def e53 : Edge := ⟨20023,3,0,[2503]⟩
private def e54 : Edge := ⟨2069503,10,0,[43,47]⟩
private def e55 : Edge := ⟨383,7,1,[]⟩
private def e56 : Edge := ⟨52813,1,0,[26407]⟩
private def e57 : Edge := ⟨738197503,26,0,[11]⟩
private def e58 : Edge := ⟨1117,1,0,[13,43]⟩
private def e59 : Edge := ⟨2287,4,0,[11,13]⟩
private def e60 : Edge := ⟨3301,1,0,[13,127]⟩
private def e61 : Edge := ⟨54493183,15,0,[1663]⟩
private def e62 : Edge := ⟨6977611,2,0,[191,9133]⟩
private def e63 : Edge := ⟨9133,1,0,[4567]⟩
private def e64 : Edge := ⟨99356287,7,0,[776221]⟩
private def e65 : Edge := ⟨131,2,1,[11]⟩
private def e66 : Edge := ⟨263,3,1,[11]⟩
private def e67 : Edge := ⟨3343,4,0,[11,19]⟩
private def e68 : Edge := ⟨37486591,18,0,[11,13]⟩
private def e69 : Edge := ⟨4261412863,25,0,[127]⟩
private def e70 : Edge := ⟨52201,1,0,[43,607]⟩
private def e71 : Edge := ⟨6007,3,0,[751]⟩
private def e72 : Edge := ⟨699007,7,0,[43,127]⟩
private def e73 : Edge := ⟨1213,1,0,[607]⟩
private def e74 : Edge := ⟨1333417,1,0,[73,9133]⟩
private def e75 : Edge := ⟨149503,11,0,[73]⟩
private def e76 : Edge := ⟨1531,2,0,[383]⟩
private def e77 : Edge := ⟨208807,3,0,[43,607]⟩
private def e78 : Edge := ⟨2478403,2,0,[47,13183]⟩
private def e79 : Edge := ⟨257,1,1,[43]⟩
private def e80 : Edge := ⟨26161,1,0,[103,127]⟩
private def e81 : Edge := ⟨309823,6,0,[47,103]⟩
private def e82 : Edge := ⟨4534951,3,0,[43,13183]⟩
private def e83 : Edge := ⟨5722111,12,0,[11,127]⟩
private def e84 : Edge := ⟨6681511,3,0,[43,19423]⟩
private def e85 : Edge := ⟨9931,2,0,[13,191]⟩
private def e86 : Edge := ⟨18541,1,0,[73,127]⟩
private def e87 : Edge := ⟨34414591,13,0,[4201]⟩
private def e88 : Edge := ⟨37,1,0,[19]⟩
private def e89 : Edge := ⟨4567,3,0,[571]⟩
private def e90 : Edge := ⟨751,4,0,[47]⟩
private def e91 : Edge := ⟨79,4,0,[5]⟩
private def e92 : Edge := ⟨109051903,23,0,[13]⟩
private def e93 : Edge := ⟨1162303,6,0,[11,13,127]⟩
private def e94 : Edge := ⟨19861,1,0,[9931]⟩
private def e95 : Edge := ⟨2202533887,19,0,[4201]⟩
private def e96 : Edge := ⟨25447,3,0,[3181]⟩
private def e97 : Edge := ⟨29,1,1,[5]⟩
private def e98 : Edge := ⟨3061,1,0,[1531]⟩
private def e99 : Edge := ⟨3104887,3,0,[388111]⟩
private def e100 : Edge := ⟨311,3,1,[13]⟩
private def e101 : Edge := ⟨313,1,0,[157]⟩
private def e102 : Edge := ⟨3181,1,0,[37,43]⟩
private def e103 : Edge := ⟨3561367,3,0,[367,1213]⟩
private def e104 : Edge := ⟨49217527,3,0,[6152191]⟩
private def e105 : Edge := ⟨536866807,3,0,[67108351]⟩
private def e106 : Edge := ⟨566911,7,0,[43,103]⟩
private def e107 : Edge := ⟨73063,3,0,[9133]⟩
private def e108 : Edge := ⟨745741,1,0,[372871]⟩
private def e109 : Edge := ⟨9859231,5,0,[308101]⟩
private def e110 : Edge := ⟨1073733343,5,0,[33554167]⟩
private def e111 : Edge := ⟨1270531,2,0,[191,1663]⟩
private def e112 : Edge := ⟨13259053,1,0,[127,52201]⟩
private def e113 : Edge := ⟨137,1,1,[23]⟩
private def e114 : Edge := ⟨1747,2,0,[19,23]⟩
private def e115 : Edge := ⟨19,2,0,[5]⟩
private def e116 : Edge := ⟨223,5,0,[7]⟩
private def e117 : Edge := ⟨227,2,1,[19]⟩
private def e118 : Edge := ⟨2405791,5,0,[75181]⟩
private def e119 : Edge := ⟨2541061,1,0,[1270531]⟩
private def e120 : Edge := ⟨26726911,9,0,[52201]⟩
private def e121 : Edge := ⟨28537,1,0,[19,751]⟩
private def e122 : Edge := ⟨3340927,7,0,[43,607]⟩
private def e123 : Edge := ⟨41,1,1,[7]⟩
private def e124 : Edge := ⟨53740543,10,0,[11,13,367]⟩
private def e125 : Edge := ⟨61590973,1,0,[30795487]⟩
private def e126 : Edge := ⟨617,1,1,[103]⟩
private def e127 : Edge := ⟨6209773,1,0,[3104887]⟩
private def e128 : Edge := ⟨74973181,1,0,[37486591]⟩
private def e129 : Edge := ⟨83,2,1,[7]⟩
private def e130 : Edge := ⟨1009207,3,0,[126151]⟩
private def e131 : Edge := ⟨1051,2,0,[263]⟩
private def e132 : Edge := ⟨109,1,0,[5,11]⟩
private def e133 : Edge := ⟨11,2,1,[]⟩
private def e134 : Edge := ⟨113,1,1,[19]⟩
private def e135 : Edge := ⟨13,1,0,[7]⟩
private def e136 : Edge := ⟨13363711,9,0,[43,607]⟩
private def e137 : Edge := ⟨153064063,7,0,[73,16381]⟩
private def e138 : Edge := ⟨159860863,7,0,[751,1663]⟩
private def e139 : Edge := ⟨160183,3,0,[20023]⟩
private def e140 : Edge := ⟨16147423,5,0,[504607]⟩
private def e141 : Edge := ⟨216903103,6,0,[11,308101]⟩
private def e142 : Edge := ⟨223283551,5,0,[6977611]⟩
private def e143 : Edge := ⟨36612607,9,0,[43,1663]⟩
private def e144 : Edge := ⟨39727,4,0,[13,191]⟩
private def e145 : Edge := ⟨4201,1,0,[11,191]⟩
private def e146 : Edge := ⟨427327,6,0,[11,607]⟩
private def e147 : Edge := ⟨436204183,3,0,[13,4194271]⟩
private def e148 : Edge := ⟨4798275583,13,0,[585727]⟩
private def e149 : Edge := ⟨4831,5,0,[151]⟩
private def e150 : Edge := ⟨49209343,13,0,[6007]⟩
private def e151 : Edge := ⟨5017977721,1,0,[2508988861]⟩
private def e152 : Edge := ⟨504607,5,0,[13,1213]⟩
private def e153 : Edge := ⟨523,2,0,[131]⟩
private def e154 : Edge := ⟨625663,10,0,[13,47]⟩
private def e155 : Edge := ⟨761,1,1,[127]⟩
private def e156 : Edge := ⟨776221,1,0,[388111]⟩
private def e157 : Edge := ⟨1170751,6,0,[11,1663]⟩
private def e158 : Edge := ⟨12241,1,0,[6121]⟩
private def e159 : Edge := ⟨12721,1,0,[6361]⟩
private def e160 : Edge := ⟨149634943,7,0,[1169023]⟩
private def e161 : Edge := ⟨15823,4,0,[23,43]⟩
private def e162 : Edge := ⟨16404757,1,0,[43,190753]⟩
private def e163 : Edge := ⟨196870111,5,0,[6152191]⟩
private def e164 : Edge := ⟨2018413,1,0,[1009207]⟩
private def e165 : Edge := ⟨246271,9,0,[13,37]⟩
private def e166 : Edge := ⟨30795487,5,0,[73,13183]⟩
private def e167 : Edge := ⟨3079627,2,0,[47,16381]⟩
private def e168 : Edge := ⟨308101,1,0,[127,1213]⟩
private def e169 : Edge := ⟨3153719551,8,0,[47,262111]⟩
private def e170 : Edge := ⟨33640447,12,0,[43,191]⟩
private def e171 : Edge := ⟨33882103,3,0,[4235263]⟩
private def e172 : Edge := ⟨372871,3,0,[127,367]⟩
private def e173 : Edge := ⟨384826657,1,0,[367,524287]⟩
private def e174 : Edge := ⟨40063,7,0,[313]⟩
private def e175 : Edge := ⟨445183,8,0,[37,47]⟩
private def e176 : Edge := ⟨4811581,1,0,[2405791]⟩
private def e177 : Edge := ⟨500953,1,0,[19,13183]⟩
private def e178 : Edge := ⟨50893,1,0,[25447]⟩
private def e179 : Edge := ⟨64591,4,0,[11,367]⟩
private def e180 : Edge := ⟨67231,5,0,[11,191]⟩
private def e181 : Edge := ⟨67280893,1,0,[33640447]⟩
private def e182 : Edge := ⟨74167,3,0,[73,127]⟩
private def e183 : Edge := ⟨77585077,1,0,[37,1048447]⟩
private def e184 : Edge := ⟨872413567,7,0,[13,524287]⟩
private def e185 : Edge := ⟨913063,3,0,[19,6007]⟩
private def e186 : Edge := ⟨9151,6,0,[11,13]⟩
private def e187 : Edge := ⟨94207,12,0,[23]⟩
private def e188 : Edge := ⟨9623161,1,0,[4811581]⟩
private def e189 : Edge := ⟨9661,1,0,[4831]⟩
private def e190 : Edge := ⟨318644493367,3,0,[190753,208807]⟩
private def r0 : St := ⟨367,[11,19,103,367],0,⟨5290382673838080,2657842599607195⟩⟩
private def f0 : List St := []
private def s0 : List Step := [
  .node 1504 12393 [e67,e4,e20],
  .node 3343 17321 [e4,e20,e11],
  .node 8191 35663 [e20,e11,e2],
  .node 11743 57486 [e11,e2],
  .node 13183 126359 [e2],
  .node 46857 456473 [e5],
  .node 131071 729345 [e0],
  .node 524287 1010486 [],
  .node 16381 102407 [],
  .node 13183 53884 [e2],
  .node 16381 91511 [],
  .node 16381 48997 [],
  .node 11743 22716 [e11],
  .node 13183 32364 [],
  .node 13183 20546 [],
  .node 8191 19105 [e20,e11,e2,e52],
  .node 11743 22657 [e11,e2,e52],
  .node 13183 27593 [e2],
  .node 16381 33183 [],
  .node 16381 25303 [e52],
  .node 18127 18127 [],
  .node 18127 18127 [],
  .node 13183 21523 [e2],
  .node 16381 24038 [],
  .node 16381 19934 [e52],
  .node 18127 18127 [],
  .node 18127 18127 [],
  .node 11743 12627 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k0 : check cfg17 s0 f0 [r0] = true := by decide
private theorem c0 : ¬ Viable cfg17 r0 :=
  close_chunk cfg17 r0 s0 f0 k0
    (closed_nil _)
private def r1 : St := ⟨607,[11,23,103,607],0,⟨8740632243732480,4395941302347595⟩⟩
private def f1 : List St := []
private def s1 : List Step := [
  .node 607 5418 [e12,e73,e42],
  .node 1903 15805 [e4],
  .node 8191 26036 [e2,e8],
  .node 16381 30536 [e8],
  .node 19423 36353 [],
  .node 19423 28459 [],
  .node 1213 8924 [e42,e4],
  .node 4238 36893 [e4,e11,e52],
  .node 8783 105526 [e11,e2,e52],
  .node 26325 292660 [e5,e10],
  .node 131071 452150 [e10],
  .node 262111 524287 [e24,e0],
  .node 524221 524287 [e0],
  .node 524287 528835 [],
  .node 524287 528061 [],
  .node 262111 301444 [],
  .node 18941 204176 [e5],
  .node 131071 290221 [e37,⟨290047,8,0,[11,103]⟩],
  .node 210943 313809 [],
  .node 290047 290047 [],
  .node 18127 145834 [e5],
  .node 131071 202030 [],
  .node 13183 56742 [],
  .node 18127 37111 [],
  .node 8191 12265 [],
  .node 1471 8191 [e4],
  .node 8191 10041 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k1 : check cfg17 s1 f1 [r1] = true := by decide
private theorem c1 : ¬ Viable cfg17 r1 :=
  close_chunk cfg17 r1 s1 f1 k1
    (closed_nil _)
private def r2 : St := ⟨109051903,[11,367,524287,4194271,9859231,109051903],0,⟨458873814078260242064460356246599148393959348068649732669440,230381093127164559294419629193702696202682137086554696188355⟩⟩
private def f2 : List St := []
private def s2 : List Step := [
  .node 179228509 2152679165 [⟨315495391,5,0,[9859231]⟩,e173,e57,⟨1476392191,8,0,[11,524287]⟩,e14],
  .node 414963402 4989956691 [e57,⟨1476392191,8,0,[11,524287]⟩,e14],
  .node 947687596 11426618321 [e14],
  .node 2147483647 23951350633 [⟨12314476543,25,0,[367]⟩],
  .node 12314476543 27815696153 [],
  .node 1476392191 5788699646 [e14],
  .node 2147483647 9509903911 [],
  .node 2147483647 7219586601 [],
  .node 384826657 3360354709 [e57,e14],
  .node 738197503 6168174160 [e14],
  .node 2147483647 10384539390 [],
  .node 2147483647 4780466953 [],
  .node 738197503 2843738099 [e14],
  .node 2147483647 3649107532 [],
  .node 1476392191 2147483647 [e14],
  .node 2147483647 2432740266 [],
  .node 2147483647 2584465544 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k2 : check cfg17 s2 f2 [r2] = true := by decide
private theorem c2 : ¬ Viable cfg17 r2 :=
  close_chunk cfg17 r2 s2 f2 k2
    (closed_nil _)
private def r3 : St := ⟨9859231,[11,13,367,524287,4194271,9859231],0,⟨4207847797671283594135691168185372979768967152271360,2112582053035466600655466133348472572759066268532285⟩⟩
private def f3 : List St := [r2]
private def s3 : List Step := [
  .node 67799299 868742322 [e92,⟨315495391,5,0,[9859231]⟩,e173,e147,e57],
  .ref,
  .node 315495391 1127453623 [e173,e147,e57,e184],
  .node 384826657 1243026508 [e147,e57],
  .node 436204183 1390729589 [e57],
  .node 738197503 1819122249 [],
  .node 738197503 1494716987 [],
  .node 436204183 1197468704 [e57],
  .node 738197503 1418025649 [],
  .node 738197503 1260374255 [e184],
  .node 872413567 1063516661 [],
  .node 872413567 957973396 [],
  .node 384826657 891702775 [e147,e57],
  .node 436204183 896660468 [e57],
  .node 738197503 965764809 [],
  .node 738197503 940601365 [],
  .node 436204183 866920830 [e57],
  .node 738197503 907928626 [],
  .node 738197503 900595049 [e184],
  .node 872413567 872413567 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k3 : check cfg17 s3 f3 [r3] = true := by decide
private theorem c3 : ¬ Viable cfg17 r3 :=
  close_chunk cfg17 r3 s3 f3 k3
    (closed_cons c2 (closed_nil _))
private def r4 : St := ⟨4194271,[11,13,367,308101,524287,4194271],0,⟨426792654607507318433696576790704689753620480,214274526384001612362613892843009010820323235⟩⟩
private def f4 : List St := [r3]
private def s4 : List Step := [
  .node 8607540 104129737 [⟨9771007,11,0,[13,367]⟩,e109,e6,e9,e68,e124],
  .node 72287725 775358251 [e141,e57],
  .node 216903103 965377887 [],
  .node 738197503 785240472 [],
  .ref,
  .node 17676451 215687315 [e9,e68,e124,e92],
  .node 37355413 464512451 [e68,e124,e92,e141],
  .node 10675092639 112796256879 [⟨12314476543,25,0,[367]⟩,⟨24628758577,1,0,[367,33554167]⟩,⟨57893410303,9,0,[367,308101]⟩,⟨98515034311,3,0,[367,33554167]⟩],
  .node 80187549480 1342248355917 [],
  .node 24628758577 166484628003 [],
  .node 57893410303 110886918128 [],
  .node 98515034311 98515034311 [],
  .node 122519649 1107172511 [e110],
  .node 1073733343 1118786597 [],
  .node 109051903 720132829 [e141],
  .node 216903103 829652518 [],
  .node 216903103 471182828 [],
  .node 37486591 345305177 [e128,⟨299892727,3,0,[37486591]⟩],
  .node 74973181 640131615 [],
  .node 299892727 358891833 [],
  .node 53740543 216051723 [],
  .node 109051903 258252514 [e141],
  .node 216903103 216903103 [],
  .node 33554167 140452235 [e68,e124,e92],
  .node 37486591 170177736 [e128],
  .node 74973181 220147986 [],
  .node 53740543 119706050 [],
  .node 109051903 149034834 [],
  .node 37486591 112911866 [e128],
  .node 74973181 129264841 [],
  .node 53740543 76898424 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k4 : check cfg17 s4 f4 [r4] = true := by decide
private theorem c4 : ¬ Viable cfg17 r4 :=
  close_chunk cfg17 r4 s4 f4 k4
    (closed_cons c3 (closed_nil _))
private def r5 : St := ⟨308101,[11,13,367,131071,308101],0,⟨194084309806337455609245000007680,97441725742743888119146289311555⟩⟩
private def f5 : List St := [r4]
private def s5 : List Step := [
  .node 442096 4422798 [e0,e39,e3],
  .node 2820097 33930771 [e3,⟨9771007,11,0,[13,367]⟩,e109,⟨13631383,3,0,[13,131071]⟩,e6],
  .ref,
  .node 9771007 39790274 [e109,e6],
  .node 9859231 66715632 [e6],
  .node 16777183 110760190 [e13],
  .node 67108351 132269454 [],
  .node 16777183 52161322 [],
  .node 9859231 47574965 [⟨13631383,3,0,[13,131071]⟩,e6,e68],
  .node 13631383 55905470 [e6],
  .node 16777183 83844355 [],
  .node 16777183 62296000 [e68,e124],
  .node 37486591 57439768 [],
  .node 53740543 53740543 [],
  .node 37486591 40225041 [],
  .node 13631383 35675914 [e6],
  .node 16777183 45311115 [],
  .node 16777183 40808481 [e68],
  .node 37486591 37486591 [],
  .node 1802874 14447391 [e3,e109],
  .node 4194271 25371634 [e109],
  .node 9859231 37403283 [e9],
  .node 33554167 38890366 [],
  .node 9859231 17099980 [],
  .node 4194271 4483875 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k5 : check cfg17 s5 f5 [r5] = true := by decide
private theorem c5 : ¬ Viable cfg17 r5 :=
  close_chunk cfg17 r5 s5 f5 k5
    (closed_cons c4 (closed_nil _))
private def r6 : St := ⟨524287,[11,13,127,367,1213,131071,524287],0,⟨330267491349439639880493611089920,165813905389745456426051361677785⟩⟩
private def f6 : List St := []
private def s6 : List Step := [
  .node 524287 3889596 [e39,e1,e93,e103],
  .node 585727 6342272 [e1,e103,e3],
  .node 1064592 12787863 [e103,e3],
  .node 3561367 15206841 [e3,⟨7122733,1,0,[3561367]⟩],
  .node 4194271 23856194 [⟨7122733,1,0,[3561367]⟩],
  .node 7122733 35870218 [e9],
  .node 33554167 36500065 [],
  .node 7122733 19334759 [],
  .node 4194271 17143607 [⟨14245471,5,0,[367,1213]⟩],
  .node 14245471 14296593 [],
  .node 3561367 6012848 [e3],
  .node 4194271 7028696 [],
  .node 4194271 7066011 [],
  .node 1048573 5291668 [e93,e103,e3],
  .node 1162303 5601274 [e103,e3],
  .node 3561367 4903059 [e3],
  .node 4194271 5355578 [],
  .node 4194271 6114025 [],
  .node 3561367 4798265 [e3],
  .node 4194271 4977460 [],
  .node 4194271 5532943 [],
  .node 1162303 3650988 [e103],
  .node 3561367 3561367 [],
  .node 3561367 3561367 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k6 : check cfg17 s6 f6 [r6] = true := by decide
private theorem c6 : ¬ Viable cfg17 r6 :=
  close_chunk cfg17 r6 s6 f6 k6
    (closed_nil _)
private def r7 : St := ⟨131071,[11,13,127,367,1213,131071],0,⟨629935248087767867814051840,316265528975056517567766055⟩⟩
private def f7 : List St := [r5,r6]
private def s7 : List Step := [
  .node 181565 2179165 [e168,e172,e152,e0,e39,e93],
  .ref,
  .node 372871 3540065 [e152,e0,e39,e108],
  .node 1184827 9489151 [e3],
  .node 4194271 13230847 [],
  .node 1088858 13079648 [e3],
  .node 4194271 17672126 [⟨13663231,10,0,[11,1213]⟩,⟨16406323,2,0,[11,372871]⟩,e6],
  .node 13663231 15019041 [],
  .node 16406323 16406323 [],
  .node 16777183 17862695 [],
  .node 894082 7158658 [e3],
  .node 4194271 9100140 [],
  .node 745741 6739184 [e3],
  .node 4194271 7944245 [],
  .node 504607 2836913 [e0],
  .node 617839 7418367 [e1,e3,e83],
  .node 1504061 18074193 [e3,e83,e140],
  .node 4194271 28201476 [e83,e140],
  .node 5722111 39880523 [e140,e9],
  .node 16147423 52960608 [e9],
  .node 33554167 61912572 [],
  .node 33554167 41853295 [],
  .node 16147423 33005093 [],
  .node 5722111 20442816 [e140],
  .node 16147423 21899171 [],
  .node 16147423 18516074 [],
  .node 4194271 8700782 [e83],
  .node 5722111 7582992 [],
  .node 5722111 6308723 [],
  .ref,
  .node 585727 2631982 [],
  .node 1162303 1584797 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k7 : check cfg17 s7 f7 [r7] = true := by decide
private theorem c7 : ¬ Viable cfg17 r7 :=
  close_chunk cfg17 r7 s7 f7 k7
    (closed_cons c5 (closed_cons c6 (closed_nil _)))
private def r8 : St := ⟨126151,[11,127,367,126151],0,⟨606289607366699921115709440,304393899075557177008577455⟩⟩
private def f8 : List St := []
private def s8 : List Step := [
  .node 191935 1535761 [e172,e0,e130],
  .node 395539 2374119 [e0,e108,e130],
  .node 1610722 12905248 [],
  .node 842287 5057716 [e130],
  .node 5092534 30701605 [⟨23863711,5,0,[745741]⟩],
  .node 23863711 35835788 [],
  .node 1009207 3905292 [e164],
  .node 2018413 5764031 [],
  .node 524287 3028658 [e130,e1],
  .node 1009207 4327289 [e1,e164],
  .node 1048573 7367900 [e164,e83],
  .node 2018413 11603618 [e83],
  .node 5722111 11644163 [],
  .node 5722111 5954050 [],
  .node 2018413 5508195 [],
  .node 1048573 4258734 [],
  .node 1009207 1859088 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k8 : check cfg17 s8 f8 [r8] = true := by decide
private theorem c8 : ¬ Viable cfg17 r8 :=
  close_chunk cfg17 r8 s8 f8 k8
    (closed_nil _)
private def r9 : St := ⟨372871,[11,13,1213,372871],0,⟨1792031981086595004330147840,899712705743133864562035055⟩⟩
private def f9 : List St := []
private def s9 : List Step := [
  .node 372871 765240 [e152,e0,e39,e108],
  .node 504607 525092 [e0],
  .node 524287 1218557 [e108,e1],
  .node 745741 1531336 [e1],
  .node 1048573 1808950 [],
  .node 1048573 1288165 [],
  .node 524287 1170017 [e39,e108,e1],
  .node 585727 1169062 [e108,e1],
  .node 745741 1443103 [e1],
  .node 1048573 1670704 [],
  .node 1048573 1216484 [],
  .node 745741 1364027 [e1],
  .node 1048573 1509839 [],
  .node 1048573 1204905 [],
  .node 585727 585727 [],
  .node 745741 771968 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k9 : check cfg17 s9 f9 [r9] = true := by decide
private theorem c9 : ¬ Viable cfg17 r9 :=
  close_chunk cfg17 r9 s9 f9 k9
    (closed_nil _)
private def r10 : St := ⟨11743,[11,127,607,1663,8191,11743],0,⟨633762597667582839636948418560,318194509335478360537886848915⟩⟩
private def f10 : List St := []
private def s10 : List Step := [
  .node 34690 479795 [e5,e10,e146],
  .node 131071 660504 [e10,e146,e0],
  .node 262111 805488 [e146,e24,e0],
  .node 427327 787370 [e24,e0],
  .node 524221 890832 [e0],
  .node 524287 1247139 [e1],
  .node 1048573 1287783 [],
  .node 524287 1065993 [e1],
  .node 1048573 1068953 [],
  .node 524221 884592 [e0],
  .node 524287 1179434 [e1,e157],
  .node 1048573 1200844 [e157],
  .node 1170751 1170751 [],
  .node 1170751 1170751 [],
  .node 524287 1031987 [],
  .node 427327 605485 [e0],
  .node 524287 787341 [],
  .node 524287 805466 [],
  .node 262111 524287 [e146,e24,e0],
  .node 427327 472439 [],
  .node 524221 524287 [e0],
  .node 524287 575364 [],
  .node 524287 566158 [],
  .node 427327 427327 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k10 : check cfg17 s10 f10 [r10] = true := by decide
private theorem c10 : ¬ Viable cfg17 r10 :=
  close_chunk cfg17 r10 s10 f10 k10
    (closed_nil _)
private def r11 : St := ⟨8191,[11,127,367,607,1663,8191],0,⟨53964798847716522448650240,27096526384695423702451405⟩⟩
private def f11 : List St := [r10]
private def s11 : List Step := [
  .node 8772 126441 [e20,e2,e8,e179],
  .ref,
  .node 18890 244301 [e8,e179,e5],
  .node 689046 8273896 [⟨720763,2,0,[11,16381]⟩,e157,e34,e16,e83,e48],
  .node 15658473 158914702 [e61,⟨64600897,1,0,[1663,19423]⟩],
  .node 54493183 224336365 [],
  .node 64600897 168608550 [],
  .node 1674680 16773112 [],
  .node 1689607 11648345 [],
  .node 3405823 10374074 [e83],
  .node 5722111 9910699 [],
  .node 5722111 7267289 [],
  .node 6758431 6929899 [],
  .node 64591 297285 [e5],
  .node 131071 461390 [],
  .node 131071 337428 [],
  .node 19423 204498 [e179,e5,e21],
  .node 64591 231491 [e5,e21],
  .node 131071 337374 [e21,e10],
  .node 155383 411902 [e10],
  .node 262111 465057 [],
  .node 262111 357930 [],
  .node 155383 263793 [e10],
  .node 262111 264358 [],
  .node 131071 274237 [e21,e10],
  .node 155383 313795 [e10],
  .node 262111 324458 [],
  .node 262111 276368 [],
  .node 155383 218299 [],
  .node 64591 125115 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k11 : check cfg17 s11 f11 [r11] = true := by decide
private theorem c11 : ¬ Viable cfg17 r11 :=
  close_chunk cfg17 r11 s11 f11 k11
    (closed_cons c10 (closed_nil _))
private def r12 : St := ⟨1213,[11,13,127,367,1213],0,⟨4806024536802428190720,2412932906402304991705⟩⟩
private def f12 : List St := [r8,r7,r9]
private def s12 : List Step := [
  .node 76120 761259 [⟨126151,3,0,[13,1213]⟩,e5,⟨152671,5,0,[13,367]⟩,e168,e172,e152,e0,e39],
  .ref,
  .ref,
  .node 152671 1214677 [e168,e0],
  .node 308101 1796178 [e0],
  .node 697344 5582405 [e1],
  .node 2081885 16687618 [e109],
  .node 9859231 21165724 [],
  .node 524287 2137319 [e1],
  .node 1048573 2684505 [],
  .node 308101 808862 [e0,e39],
  .node 524287 1252648 [e39,e1],
  .node 585727 1274736 [e1],
  .node 1048573 1373484 [],
  .node 1048573 1316714 [],
  .node 585727 617677 [],
  .ref,
  .node 504607 654119 [e0],
  .node 524287 1081428 [e1],
  .node 1048573 1089966 [],
  .node 524287 1068683 [e39,e1],
  .node 585727 1015769 [],
  .node 1048573 1072798 [],
  .node 585727 617184 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k12 : check cfg17 s12 f12 [r12] = true := by decide
private theorem c12 : ¬ Viable cfg17 r12 :=
  close_chunk cfg17 r12 s12 f12 k12
    (closed_cons c8 (closed_cons c7 (closed_cons c9 (closed_nil _))))
private def r13 : St := ⟨3301,[11,367,607,3301],0,⟨13072070033378597928960,6566439838445184482785⟩⟩
private def f13 : List St := []
private def s13 : List Step := [
  .node 3301 15526 [e4,e20],
  .node 8191 25435 [e20,e2,e8],
  .node 11743 32467 [e2,e8,e23],
  .node 16381 40492 [e8,e23],
  .node 19423 51158 [e23],
  .node 26407 63449 [e56],
  .node 52813 66814 [],
  .node 26407 46723 [],
  .node 19423 38983 [e23],
  .node 26407 44252 [],
  .node 26407 34443 [],
  .node 16381 29513 [e8,e23],
  .node 19423 34913 [e23],
  .node 26407 39045 [],
  .node 26407 30718 [],
  .node 19423 27568 [e23],
  .node 26407 27978 [],
  .node 11743 17395 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k13 : check cfg17 s13 f13 [r13] = true := by decide
private theorem c13 : ¬ Viable cfg17 r13 :=
  close_chunk cfg17 r13 s13 f13 k13
    (closed_nil _)
private def r14 : St := ⟨2287,[127,367,607,2287],0,⟨9057812306593044234240,4549363196159993005795⟩⟩
private def f14 : List St := []
private def s14 : List Step := [
  .node 2499 20999 [e4,e20,e8],
  .node 8191 38626 [e20,e2,e8],
  .node 11743 57558 [e2,e8],
  .node 16381 88738 [e8],
  .node 19423 131071 [e5],
  .node 131071 163380 [e21],
  .node 155383 165509 [],
  .node 19423 81798 [],
  .node 16381 50544 [e8],
  .node 19423 68324 [],
  .node 19423 48214 [],
  .node 11743 27044 [e8],
  .node 19423 31113 [],
  .node 19423 21583 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k14 : check cfg17 s14 f14 [r14] = true := by decide
private theorem c14 : ¬ Viable cfg17 r14 :=
  close_chunk cfg17 r14 s14 f14 k14
    (closed_nil _)
private def r15 : St := ⟨607,[11,13,127,367,607],0,⟨3958834050084372480,1989227457874942285⟩⟩
private def f15 : List St := [r12,r11,r14,r13]
private def s15 : List Step := [
  .node 1193 12223 [e73,e18,e59,e60,e4,e186,e20],
  .ref,
  .node 4235 46086 [e4,e20,e8],
  .ref,
  .node 11743 75855 [e8],
  .node 19423 124462 [],
  .node 19423 60423 [],
  .ref,
  .ref,
  .node 8191 17240 [e186,e20,e2],
  .node 9151 16754 [e20,e2],
  .node 11743 19209 [e2,⟨18301,1,0,[9151]⟩],
  .node 16381 20382 [⟨18301,1,0,[9151]⟩,e8],
  .node 18301 21611 [e8],
  .node 19423 23912 [],
  .node 19423 20898 [],
  .node 18301 19532 [e8],
  .node 19423 19587 [],
  .node 16381 16882 [],
  .node 11743 19021 [e2],
  .node 16381 19819 [e8],
  .node 19423 19955 [],
  .node 16381 17422 [],
  .node 9151 10007 [],
  .node 11743 12349 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k15 : check cfg17 s15 f15 [r15] = true := by decide
private theorem c15 : ¬ Viable cfg17 r15 :=
  close_chunk cfg17 r15 s15 f15 k15
    (closed_cons c12 (closed_cons c11 (closed_cons c14 (closed_cons c13 (closed_nil _)))))
private def r16 : St := ⟨733,[11,13,19,127,733],0,⟨4779250317042647040,2402147819806149415⟩⟩
private def f16 : List St := []
private def s16 : List Step := [
  .node 892 9083 [e18,e59,e60,e67,e4],
  .node 1926 20010 [e67,e4],
  .node 4550 39868 [e4],
  .node 10239 127256 [e2],
  .node 27313 304914 [e5],
  .node 131071 476821 [],
  .node 8191 31773 [e2],
  .node 16381 37899 [⟨32251,2,0,[11,733]⟩],
  .node 32251 32251 [],
  .node 2287 12053 [e4],
  .node 8191 18462 [e2],
  .node 16381 19067 [],
  .node 3301 10025 [e67,e4],
  .node 3343 12026 [e4],
  .node 8191 21229 [e2],
  .node 16381 23553 [],
  .node 8191 14444 [],
  .node 3343 9977 [e4],
  .node 8191 14346 [],
  .node 8191 11672 [e186,⟨10867,2,0,[11,13,19]⟩],
  .node 9151 9401 [],
  .node 10867 10867 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k16 : check cfg17 s16 f16 [r16] = true := by decide
private theorem c16 : ¬ Viable cfg17 r16 :=
  close_chunk cfg17 r16 s16 f16 k16
    (closed_nil _)
private def r17 : St := ⟨367,[11,13,19,127,367],0,⟨6511240213954560,3277145729612755⟩⟩
private def f17 : List St := [r15,r16]
private def s17 : List Step := [
  .node 402 4504 [e46,e47,e41,e18,e59,e60,e67],
  .node 1362 11197 [e89,e4],
  .node 4567 16145 [e4,e63,e20],
  .node 8191 26779 [e63,e20,e2],
  .node 9133 37888 [e20,e2],
  .node 11743 55935 [e2],
  .node 16381 84937 [e107],
  .node 73063 88534 [],
  .node 16381 49288 [],
  .node 11743 34690 [e2],
  .node 16381 44010 [],
  .node 16381 31831 [],
  .node 9133 20724 [e20],
  .node 11743 26590 [],
  .node 11743 18451 [],
  .node 8191 16881 [e20,e2],
  .node 11743 18955 [e2],
  .node 16381 20003 [],
  .node 16381 17011 [],
  .ref,
  .ref,
  .node 1663 6177 [e67],
  .node 3343 5878 [],
  .node 2287 4459 [],
  .node 3301 3717 [e67],
  .node 3343 3343 [],
  .node 3343 3699 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k17 : check cfg17 s17 f17 [r17] = true := by decide
private theorem c17 : ¬ Viable cfg17 r17 :=
  close_chunk cfg17 r17 s17 f17 k17
    (closed_cons c15 (closed_cons c16 (closed_nil _)))
private def r18 : St := ⟨571,[19,23,127,571],0,⟨10120732071690240,5098774418552815⟩⟩
private def f18 : List St := []
private def s18 : List Step := [
  .node 571 2506 [e47,e42,e114],
  .node 607 5177 [e73,e42,e89],
  .node 1213 8286 [e42,e89,e4],
  .node 3279 27992 [e89,e4],
  .node 11637 119663 [],
  .node 8191 61081 [e2],
  .node 16381 97399 [],
  .node 4567 10717 [e4,e63],
  .node 8191 15927 [e63],
  .node 9133 19422 [e2],
  .node 16381 20367 [],
  .node 9133 11375 [],
  .node 8191 11092 [],
  .node 1471 8191 [e89,e4],
  .node 4567 8929 [e4],
  .node 8191 12369 [e63],
  .node 9133 14026 [],
  .node 8191 9241 [],
  .node 4567 5418 [],
  .node 1471 3184 [],
  .node 1747 1954 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k18 : check cfg17 s18 f18 [r18] = true := by decide
private theorem c18 : ¬ Viable cfg17 r18 :=
  close_chunk cfg17 r18 s18 f18 k18
    (closed_nil _)
private def r19 : St := ⟨571,[151,367,571],0,⟨4422759915328634880,2224872298842057865⟩⟩
private def f19 : List St := []
private def s19 : List Step := [
  .node 571 3503 [e41],
  .node 1631 10107 [e89,e149,e4],
  .node 4567 16014 [e149,e4,e63],
  .node 5353 35780 [e4,e63,e189],
  .node 15459 131429 [e2,e5],
  .node 274711 2198265 [e0],
  .node 577093 5774062 [e1],
  .node 1283461 12850061 [],
  .node 131071 175399 [⟨154591,5,0,[4831]⟩],
  .node 154591 183639 [],
  .node 12940 103091 [e107],
  .node 73063 129755 [],
  .node 12010 93480 [],
  .node 8191 31672 [e63,e2],
  .node 9133 55905 [e2],
  .node 16381 97497 [e107],
  .node 73063 109729 [],
  .node 16381 41766 [],
  .node 9133 22626 [],
  .node 4831 15518 [e4,e189],
  .node 8191 30240 [e189,e2],
  .node 9661 49675 [e2],
  .node 16381 79999 [],
  .node 16381 39311 [],
  .node 9661 21192 [],
  .node 8191 16966 [e2],
  .node 16381 17170 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k19 : check cfg17 s19 f19 [r19] = true := by decide
private theorem c19 : ¬ Viable cfg17 r19 :=
  close_chunk cfg17 r19 s19 f19 k19
    (closed_nil _)
private def r20 : St := ⟨127,[11,13,19,23,127],0,⟨17693587537920,8929552396765⟩⟩
private def f20 : List St := [r17,r18]
private def s20 : List Step := [
  .node 191 2023 [e29,e46,e47,e42,e18,e114],
  .ref,
  .ref,
  .node 607 3034 [e73,e42,e18,e59],
  .node 1213 4046 [e42,e18,e59,e60],
  .node 1471 5582 [e18,e59,e60],
  .node 1663 8191 [e4],
  .node 8191 8401 [],
  .node 2287 5907 [],
  .node 3301 5061 [],
  .node 1663 5348 [],
  .node 2287 3758 [],
  .node 3301 3301 [],
  .node 1471 3823 [e18,e59,e60],
  .node 1663 4964 [],
  .node 2287 3446 [],
  .node 3301 3301 [],
  .node 1663 3712 [],
  .node 2287 2478 [],
  .node 1471 2233 [e18],
  .node 1663 2522 [],
  .node 1663 2139 [e114],
  .node 1747 1747 [],
  .node 1747 1747 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k20 : check cfg17 s20 f20 [r20] = true := by decide
private theorem c20 : ¬ Viable cfg17 r20 :=
  close_chunk cfg17 r20 s20 f20 k20
    (closed_cons c17 (closed_cons c18 (closed_nil _)))
private def r21 : St := ⟨1048447,[37,43,191,1663,524287,1048447],0,⟨13854545021667007839959193936199680,6955789419750228667202484106820605⟩⟩
private def f21 : List St := []
private def s21 : List Step := [
  .node 1048447 8687382 [e1,e111,e17,e28,e16],
  .node 2333321 28061176 [e16],
  .node 7409674 89537306 [e170,e183],
  .node 33640447 95880746 [e181,e183],
  .node 67280893 107281597 [e183],
  .node 77585077 81980733 [],
  .node 77585077 77585077 [],
  .node 77585077 77585077 [],
  .node 1680169 16828175 [e17,e119,e6],
  .node 8454378 85218393 [e6,⟨40656991,5,0,[1270531]⟩],
  .node 17042411 173187766 [⟨40656991,5,0,[1270531]⟩],
  .node 40656991 301706605 [],
  .node 40656991 107817242 [],
  .node 4959295 49824325 [e6],
  .node 16777183 70871512 [],
  .node 16777183 16840971 [],
  .node 2096893 13268205 [e28,e16],
  .node 2288287 21394506 [e6],
  .node 16777183 22975288 [],
  .node 3405823 19646269 [e6],
  .node 16777183 20342011 [],
  .node 2288287 10589791 [],
  .node 3405823 11032464 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k21 : check cfg17 s21 f21 [r21] = true := by decide
private theorem c21 : ¬ Viable cfg17 r21 :=
  close_chunk cfg17 r21 s21 f21 k21
    (closed_nil _)
private def r22 : St := ⟨8191,[37,43,191,1663,8191],0,⟨25204347287911079608320,12654088136982615768445⟩⟩
private def f22 : List St := [r21]
private def s22 : List Step := [
  .node 235660 2357125 [e10,e0,e26,e111,e28],
  .node 2335240 23403579 [e16,⟨19396213,1,0,[37,262111]⟩],
  .node 7429051 74810918 [⟨19396213,1,0,[37,262111]⟩,e170],
  .node 19396213 97425680 [e170],
  .node 33640447 114530585 [e181],
  .node 67280893 159894715 [],
  .node 33640447 76964365 [e181],
  .node 67280893 80842828 [],
  .node 19396213 19396213 [],
  .node 524287 5138955 [e26,e1,e111,e28,e16],
  .ref,
  .node 1048573 8686661 [e111,e28,e16],
  .node 1679846 16824930 [e119],
  .node 4956478 49795889 [⟨45083263,7,0,[43,8191]⟩],
  .node 45083263 45083263 [],
  .node 2288287 10588506 [],
  .node 3405823 11031302 [],
  .node 1270531 6459811 [e119],
  .node 2541061 8661785 [],
  .node 2288287 5268435 [],
  .node 3405823 5721231 [],
  .node 1048447 3040748 [e111,e17,e28],
  .node 1270531 3197963 [e17,e119],
  .node 2096893 3876470 [e119],
  .node 2541061 4848002 [],
  .node 2541061 3499523 [],
  .node 2096893 3426311 [e28,e16],
  .node 2288287 2738121 [],
  .node 3405823 3433196 [],
  .node 2288287 2484834 [],
  .node 1270531 2248613 [],
  .node 2288287 2288287 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k22 : check cfg17 s22 f22 [r22] = true := by decide
private theorem c22 : ¬ Viable cfg17 r22 :=
  close_chunk cfg17 r22 s22 f22 k22
    (closed_cons c21 (closed_nil _))
private def r23 : St := ⟨6361,[13,191,6361],0,⟨37430534567626549493760,18797095356170655789265⟩⟩
private def f23 : List St := []
private def s23 : List Step := [
  .node 6361 25329 [e4,e85,e159],
  .node 8191 69687 [e85,e159,e2,e144],
  .node 30135 204307 [e5],
  .node 131071 368018 [e10],
  .node 262111 425300 [],
  .node 18093 155490 [e144,e5],
  .node 39727 228322 [e5],
  .node 131071 428973 [e10],
  .node 262111 524287 [e24,e0],
  .node 524221 524287 [e0],
  .node 524287 544523 [],
  .node 524287 539301 [],
  .node 131071 221048 [],
  .node 16381 131071 [e144,e5],
  .node 39727 136857 [e5],
  .node 131071 209920 [],
  .node 131071 148826 [],
  .node 39727 62059 [],
  .node 9931 29371 [e159,e94],
  .node 13045 69469 [e94],
  .node 38014 177861 [e5],
  .node 131071 403767 [],
  .node 19861 46599 [],
  .node 12721 37910 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k23 : check cfg17 s23 f23 [r23] = true := by decide
private theorem c23 : ¬ Viable cfg17 r23 :=
  close_chunk cfg17 r23 s23 f23 k23
    (closed_nil _)
private def r24 : St := ⟨3181,[13,191,3181],0,⟨5883454034521620480,2955053506708167865⟩⟩
private def f24 : List St := [r23]
private def s24 : List Step := [
  .node 3181 15225 [⟨6361,1,0,[3181]⟩,e4,e85],
  .ref,
  .node 8191 29412 [e85,e2,e96],
  .node 9931 35025 [e2,e94,e96],
  .node 16381 54416 [e94,e96],
  .node 19861 100148 [e96],
  .node 25447 167255 [e178,e5],
  .node 50893 369811 [e5],
  .node 131071 644654 [e0],
  .node 524287 930769 [],
  .node 131071 283246 [],
  .node 25447 84550 [e178],
  .node 50893 116926 [],
  .node 19861 49605 [e96],
  .node 25447 73476 [e178],
  .node 50893 94426 [],
  .node 25447 43145 [],
  .node 16381 37923 [e96],
  .node 25447 45332 [e144],
  .node 39727 39727 [],
  .node 25447 31023 [],
  .node 9931 10379 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k24 : check cfg17 s24 f24 [r24] = true := by decide
private theorem c24 : ¬ Viable cfg17 r24 :=
  close_chunk cfg17 r24 s24 f24 k24
    (closed_cons c23 (closed_nil _))
private def r25 : St := ⟨191,[13,37,43,191],0,⟨1848979897712640,928969980103165⟩⟩
private def f25 : List St := [r22,r24]
private def s25 : List Step := [
  .node 1374 11293 [e18,e102,⟨3847,3,0,[13,37]⟩,e22,e4,e85],
  .node 7915 74594 [e4],
  .ref,
  .ref,
  .node 3847 13378 [e22,e4],
  .node 5503 22490 [e4],
  .node 8191 55287 [e2],
  .node 16381 95630 [],
  .node 8191 24509 [e2],
  .node 16381 29367 [],
  .node 5503 15189 [e4,e85],
  .node 8191 24715 [e85,⟨15391,5,0,[13,37]⟩,e2],
  .node 9931 26322 [e2,e94],
  .node 16381 32938 [e94],
  .node 19861 41552 [],
  .node 19861 29524 [],
  .node 15391 21844 [e2],
  .node 16381 26217 [],
  .node 16381 28316 [],
  .node 9931 12296 [],
  .node 8191 17055 [e85,⟨15391,5,0,[13,37]⟩,e2],
  .node 9931 15219 [],
  .node 15391 15391 [],
  .node 16381 17233 [],
  .node 9931 9931 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k25 : check cfg17 s25 f25 [r25] = true := by decide
private theorem c25 : ¬ Viable cfg17 r25 :=
  close_chunk cfg17 r25 s25 f25 k25
    (closed_cons c22 (closed_cons c24 (closed_nil _)))
private def r26 : St := ⟨524287,[11,13,47,75181,524287],0,⟨1992547648541747685290661642240,1000374245386714593698775637165⟩⟩
private def f26 : List St := []
private def s26 : List Step := [
  .node 1891656 18950130 [e118,⟨4235263,13,0,[11,47]⟩,⟨9623167,7,0,[75181]⟩,e6],
  .node 8851627 89256045 [e6,e68,⟨67764223,17,0,[11,47]⟩],
  .node 18737534 190721517 [e68,⟨67764223,17,0,[11,47]⟩,e92,⟨160169983,18,0,[13,47]⟩],
  .node 37486591 310604058 [e128,⟨299892727,3,0,[37486591]⟩],
  .node 74973181 644217779 [],
  .node 299892727 314346585 [],
  .node 67764223 212340039 [e92],
  .node 109051903 280647852 [],
  .node 109051903 231146943 [],
  .node 160169983 160169983 [],
  .node 37486591 93719588 [e128],
  .node 74973181 102241093 [],
  .node 67764223 72706888 [],
  .node 4235263 27435968 [⟨9623167,7,0,[75181]⟩,e6],
  .node 9623167 42627530 [e6,e171],
  .node 16777183 62467116 [e171],
  .node 33882103 81174370 [],
  .node 33882103 46640367 [],
  .node 16777183 34485245 [e171],
  .node 33882103 34691093 [],
  .node 9623167 23596873 [e6],
  .node 16777183 26266071 [],
  .node 16777183 19584259 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k26 : check cfg17 s26 f26 [r26] = true := by decide
private theorem c26 : ¬ Viable cfg17 r26 :=
  close_chunk cfg17 r26 s26 f26 k26
    (closed_nil _)
private def r27 : St := ⟨75181,[11,13,47,75181],0,⟨3800483033259864206868480,1908066088586431846867795⟩⟩
private def f27 : List St := [r26]
private def s27 : List Step := [
  .node 410510 3285351 [e0,e39,e154,e15,e118],
  .ref,
  .node 1372289 8244331 [e118],
  .node 3194423 19224045 [e176],
  .node 9504474 57538915 [e188],
  .node 770628970 4641732700 [⟨1231764607,7,0,[9623161]⟩,⟨1809154267,2,0,[47,9623161]⟩,e14],
  .node 2058469169 12479789963 [e14,e148],
  .node 49660785457 529239322448 [],
  .node 4798275583 22028929180 [],
  .node 1809154267 5406309221 [e14,e148],
  .node 3581205534 21880641034 [e148],
  .node 14118834896 91175993220 [],
  .node 4798275583 6190802792 [],
  .node 2147483647 9673992948 [e148],
  .node 4798275583 12933447165 [],
  .node 1193766 7170617 [e118],
  .node 2405791 14248923 [e176],
  .node 4811581 28135652 [e188],
  .node 9623161 54876403 [],
  .node 879223 7039588 [e118],
  .node 2405791 11099295 [e176],
  .node 4811581 15596529 [e188],
  .node 9623161 19559009 [],
  .node 2405791 3741292 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k27 : check cfg17 s27 f27 [r27] = true := by decide
private theorem c27 : ¬ Viable cfg17 r27 :=
  close_chunk cfg17 r27 s27 f27 k27
    (closed_cons c26 (closed_nil _))
private def r28 : St := ⟨37591,[11,13,47,37591],0,⟨50550438047137136640,25379631670055357695⟩⟩
private def f28 : List St := [r27]
private def s28 : List Step := [
  .node 63543 524287 [⟨75181,1,0,[37591]⟩,e5,e0],
  .ref,
  .node 131071 1233536 [e0,e39,e154,e15],
  .node 524287 1935664 [e39,e154,e15,e1],
  .node 585727 2226108 [e15,e1],
  .node 770047 3131338 [e1],
  .node 1048573 4464593 [e3],
  .node 4194271 4537708 [],
  .node 1048573 2826082 [],
  .node 625663 2173384 [e1],
  .node 1048573 2741647 [],
  .node 770047 2448579 [e1],
  .node 1048573 3040188 [],
  .node 1048573 2287568 [],
  .node 585727 1250098 [e15],
  .node 770047 1568359 [],
  .node 625663 1221955 [],
  .node 770047 1452029 [],
  .node 524287 671056 [e39,e154],
  .node 585727 585727 [],
  .node 625663 625663 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k28 : check cfg17 s28 f28 [r28] = true := by decide
private theorem c28 : ¬ Viable cfg17 r28 :=
  close_chunk cfg17 r28 s28 f28 k28
    (closed_cons c27 (closed_nil _))
private def r29 : St := ⟨36607,[37,47,127,36607],0,⟨49227240796701327360,24715282289529847015⟩⟩
private def f29 : List St := []
private def s29 : List Step := [
  .node 66568 532582 [e5,e175,e0],
  .node 135268 1352864 [e175,e0,e15,⟨883411,2,0,[37,47,127]⟩],
  .node 445183 1554768 [e0],
  .node 524287 3088222 [e1],
  .node 1048573 4377455 [e3],
  .node 4194271 4425779 [],
  .node 524287 2188034 [e15,⟨883411,2,0,[37,47,127]⟩,e1],
  .node 770047 2866868 [e1],
  .node 1048573 3712784 [],
  .node 883411 1838067 [e1],
  .node 1048573 2353826 [],
  .node 1048573 2648599 [],
  .node 770047 1641199 [],
  .node 883411 883411 [],
  .node 445183 524287 [e0],
  .node 524287 595778 [],
  .node 524287 713875 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k29 : check cfg17 s29 f29 [r29] = true := by decide
private theorem c29 : ¬ Viable cfg17 r29 :=
  close_chunk cfg17 r29 s29 f29 k29
    (closed_nil _)
private def r30 : St := ⟨127,[11,13,37,47,127],0,⟨1344712652881920,675151809477145⟩⟩
private def f30 : List St := [r29,r28]
private def s30 : List Step := [
  .node 23618 259583 [⟨27823,4,0,[37,47]⟩,⟨36607,8,0,[11,13]⟩,⟨37591,3,0,[37,127]⟩,⟨39103,6,0,[13,47]⟩,⟨72643,2,0,[11,13,127]⟩,⟨122173,1,0,[13,37,127]⟩,e5,⟨131317,1,0,[11,47,127]⟩,e165],
  .node 156297 1250564 [e0,e39,e93],
  .node 524287 2227289 [e39,e1,e93],
  .node 585727 2875128 [e1],
  .node 1048573 4374435 [],
  .node 1048573 2827985 [e93],
  .node 1162303 2203414 [],
  .node 1162303 1444543 [],
  .node 585727 1279362 [],
  .node 1162303 1162303 [],
  .ref,
  .ref,
  .node 59644 524287 [e5,e0],
  .node 131071 1094646 [e0,⟨827023,4,0,[11,37,127]⟩],
  .node 524287 1660205 [⟨827023,4,0,[11,37,127]⟩,e1],
  .node 827023 1247476 [e1],
  .node 1048573 1378191 [],
  .node 1048573 1879463 [],
  .node 827023 827023 [],
  .node 524287 617756 [],
  .node 72643 242351 [e5],
  .node 131071 467072 [e175],
  .node 445183 445183 [],
  .node 122173 180562 [e5],
  .node 131071 352287 [],
  .node 131071 388427 [⟨131317,1,0,[11,47,127]⟩,e165],
  .node 131317 343661 [e165],
  .node 246271 263894 [],
  .node 246271 351297 [],
  .node 131317 171725 [],
  .node 246271 246271 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k30 : check cfg17 s30 f30 [r30] = true := by decide
private theorem c30 : ¬ Viable cfg17 r30 :=
  close_chunk cfg17 r30 s30 f30 k30
    (closed_cons c29 (closed_cons c28 (closed_nil _)))
private def r31 : St := ⟨16777183,[73,4201,13183,131071,262111,16777183],0,⟨44353058554593334604398603437607016025737749887713280,22267792199047989870901608697567569197232097631869585⟩⟩
private def f31 : List St := []
private def s31 : List Step := [
  .node 16777183 182579513 [e166,e87,e30,e13],
  .node 30795487 300729275 [e87,e125,e13],
  .node 194878581 2147483647 [e14],
  .node 2147483647 2383757799 [],
  .node 61590973 587669962 [e13,⟨492727783,3,0,[61590973]⟩],
  .node 327716066 3282561550 [⟨492727783,3,0,[61590973]⟩,e105,e14,e95],
  .node 978565734 9833971315 [e14,e95],
  .node 2147483647 21769817588 [e95],
  .node 9782826946 123457598173 [],
  .node 2202533887 17766386721 [],
  .node 841210882 8447786912 [e14,e95],
  .node 2147483647 16711213845 [e95],
  .node 3716384235 45444532942 [],
  .node 2202533887 13703896696 [],
  .node 2147483647 4649828971 [e95],
  .node 2202533887 5642498210 [],
  .node 2202533887 3741191278 [],
  .node 492727783 617411749 [],
  .node 67108351 544922774 [e105],
  .node 536866807 546974685 [],
  .node 34414591 327266654 [e30,e13],
  .node 87141212 1138597353 [],
  .node 67108351 551316745 [e105],
  .node 536866807 554300580 [],
  .node 38273023 303055363 [e13],
  .node 67108351 485919464 [],
  .node 67108351 236111182 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k31 : check cfg17 s31 f31 [r31] = true := by decide
private theorem c31 : ¬ Viable cfg17 r31 :=
  close_chunk cfg17 r31 s31 f31 k31
    (closed_nil _)
private def r32 : St := ⟨524287,[73,4201,13183,131071,262111,524287],0,⟨2643653342217223975394118788803115947571281920,1327266454627573047924768341477086421315908495⟩⟩
private def f32 : List St := [r31]
private def s32 : List Step := [
  .node 7919794 95747571 [e6,e166,e87,e30,e13],
  .ref,
  .node 30795487 107692172 [e87,e125,e13],
  .node 34414591 156740260 [e125,e13],
  .node 61590973 210244491 [e13],
  .node 67108351 306162466 [],
  .node 67108351 204505073 [],
  .node 61590973 130512328 [e13],
  .node 67108351 162022457 [],
  .node 67108351 126873949 [],
  .node 34414591 124646695 [e30,e13],
  .node 38273023 171076536 [e13],
  .node 67108351 217223001 [],
  .node 67108351 147472990 [],
  .node 38273023 120965930 [e13],
  .node 67108351 142348398 [],
  .node 67108351 104682446 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k32 : check cfg17 s32 f32 [r32] = true := by decide
private theorem c32 : ¬ Viable cfg17 r32 :=
  close_chunk cfg17 r32 s32 f32 k32
    (closed_cons c31 (closed_nil _))
private def r33 : St := ⟨131071,[73,4201,8191,13183,131071],0,⟨19237457987075060801707165687480320,9658368729996980647003618388655535⟩⟩
private def f33 : List St := [r32]
private def s33 : List Step := [
  .node 170975 1710030 [e10,e0,e26],
  .node 491734 4919613 [e24,e0,e3],
  .node 7934885 79942817 [e166,e87,e30,e13],
  .node 30795487 86377117 [e87,e125,e13],
  .node 34414591 125865957 [e125,e13],
  .node 61590973 169049080 [e13],
  .node 67108351 246744060 [],
  .node 67108351 164411472 [],
  .node 61590973 99759196 [e13],
  .node 67108351 128814999 [],
  .node 67108351 95519237 [],
  .node 34414591 104131988 [e30,e13],
  .node 38273023 143053522 [e13],
  .node 67108351 181809484 [],
  .node 67108351 120792240 [],
  .node 38273023 101049552 [e13],
  .node 67108351 115675810 [],
  .node 67108351 83957009 [],
  .ref,
  .node 4194271 5141919 [],
  .node 524287 3045298 [e26,e1],
  .node 1048447 4017800 [e1,e17],
  .node 1048573 5902514 [e17,e3],
  .node 2096893 7711407 [e3],
  .node 4194271 9106668 [],
  .node 4194271 6425945 [],
  .node 2096893 4781233 [e3],
  .node 4194271 4918907 [],
  .node 1048573 4017646 [],
  .node 1048447 2030319 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k33 : check cfg17 s33 f33 [r33] = true := by decide
private theorem c33 : ¬ Viable cfg17 r33 :=
  close_chunk cfg17 r33 s33 f33 k33
    (closed_cons c32 (closed_nil _))
private def r34 : St := ⟨13183,[73,4201,8191,13183],0,⟨146770156761742102063805890560,73688067764776194940174549585⟩⟩
private def f34 : List St := [r33]
private def s34 : List Step := [
  .node 74193 593591 [e5,e75,e10,e0],
  .ref,
  .node 149503 1178469 [e10,e0,e26],
  .node 336220 2690615 [e24,e0],
  .node 937520 7506757 [],
  .node 937309 9381333 [e1],
  .node 8833428 89071007 [e87],
  .node 34414591 120174201 [],
  .node 524287 2048711 [e26,e1],
  .node 1048447 2546261 [e1,e17],
  .node 1048573 3362871 [e17],
  .node 2096893 3960676 [],
  .node 2096893 2690401 [],
  .node 1048573 2546187 [],
  .node 1048447 1229285 [],
  .node 262111 827977 [e24,e0],
  .node 524221 1026181 [e0],
  .node 524287 1710231 [e1],
  .node 1048573 2030555 [],
  .node 524287 1289531 [e1],
  .node 1048573 1368129 [],
  .node 524287 827937 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k34 : check cfg17 s34 f34 [r34] = true := by decide
private theorem c34 : ¬ Viable cfg17 r34 :=
  close_chunk cfg17 r34 s34 f34 k34
    (closed_cons c33 (closed_nil _))
private def r35 : St := ⟨4201,[73,103,4201],0,⟨1358941057462063595520,682410955882379668945⟩⟩
private def f35 : List St := [r34]
private def s35 : List Step := [
  .node 4729 31195 [e4,e50,e11],
  .node 11193 113869 [e11,e2],
  .ref,
  .node 35352 326924 [e5,e75,e37,⟨240607,5,0,[73,103]⟩],
  .node 131071 524287 [e75,e37,⟨240607,5,0,[73,103]⟩,e0],
  .node 149503 715975 [e37,e0],
  .node 210943 1083851 [e0],
  .node 524287 1639566 [e1],
  .node 1048573 1847864 [],
  .node 524287 985002 [],
  .node 210943 628331 [e0],
  .node 524287 826414 [],
  .node 240607 524287 [e0],
  .node 524287 630670 [],
  .node 524287 593786 [],
  .node 149503 449901 [e37],
  .node 210943 524287 [e0],
  .node 524287 613446 [],
  .node 210943 400286 [],
  .node 240607 247552 [],
  .node 9579 70333 [e11],
  .node 35050 242776 [e5],
  .node 131071 468257 [],
  .node 13183 51510 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k35 : check cfg17 s35 f35 [r35] = true := by decide
private theorem c35 : ¬ Viable cfg17 r35 :=
  close_chunk cfg17 r35 s35 f35 k35
    (closed_cons c34 (closed_nil _))
private def r36 : St := ⟨191,[11,73,103,191],0,⟨323403393018101760,162440122799899945⟩⟩
private def f36 : List St := [r35]
private def s36 : List Step := [
  .node 2224 18589 [e145,e4,e50,e11,e52],
  .ref,
  .node 8191 32439 [e50,e11,e2,e52],
  .node 9343 49691 [e11,e2,e52],
  .node 13183 79752 [e2,e180],
  .node 16381 131071 [e180,e5],
  .node 67231 131071 [e5],
  .node 131071 161716 [],
  .node 131071 155416 [],
  .node 67231 67231 [],
  .node 16381 71328 [e52,e180],
  .node 18127 94083 [],
  .node 67231 67231 [],
  .node 18127 54766 [],
  .node 13183 43026 [e2],
  .node 16381 58353 [],
  .node 16381 40449 [e52],
  .node 18127 41654 [],
  .node 18127 30313 [],
  .node 9343 24743 [e11,e52],
  .node 13183 32327 [],
  .node 18127 18780 [],
  .node 13183 21533 [],
  .node 18127 18127 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k36 : check cfg17 s36 f36 [r36] = true := by decide
private theorem c36 : ¬ Viable cfg17 r36 :=
  close_chunk cfg17 r36 s36 f36 k36
    (closed_cons c35 (closed_nil _))
private def r37 : St := ⟨383,[11,73,103,383],0,⟨646806786036203520,325730717446919785⟩⟩
private def f37 : List St := []
private def s37 : List Step := [
  .node 383 2856 [e12,e76],
  .node 823 5043 [e76],
  .node 1531 8191 [e98,e4],
  .node 3061 9402 [⟨6121,1,0,[3061]⟩,e4,e50],
  .node 6121 11449 [e4,e50],
  .node 8191 17687 [e50,e158,e2],
  .node 9343 21817 [e158,e2],
  .node 12241 26549 [e2,⟨24481,1,0,[12241]⟩],
  .node 16381 31426 [⟨24481,1,0,[12241]⟩],
  .node 24481 34201 [],
  .node 24481 27122 [],
  .node 16381 23791 [],
  .node 12241 19901 [e2],
  .node 16381 21437 [],
  .node 16381 18047 [],
  .node 9343 12674 [e158],
  .node 12241 12903 [],
  .node 8191 13187 [e50],
  .node 9343 15283 [],
  .node 9343 9423 [],
  .node 8191 8572 [],
  .node 1531 3725 [e98],
  .node 3061 4015 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k37 : check cfg17 s37 f37 [r37] = true := by decide
private theorem c37 : ¬ Viable cfg17 r37 :=
  close_chunk cfg17 r37 s37 f37 k37
    (closed_nil _)
private def r38 : St := ⟨1169023,[73,16381,524287,776221,1169023],0,⟨235395178006039058275420474181018209781328538956399284060160,118181964296462386100269651564276024835456524684261971545905⟩⟩
private def f38 : List St := []
private def s38 : List Step := [
  .node 5121572 51462520 [e33,e6,e40,e30],
  .node 11321743 114430524 [e6,e40,e30,e64],
  .node 34817906 359912772 [e30,e64,e137],
  .node 385685023 3864332982 [⟨397425151,9,0,[776221]⟩,e14],
  .node 13056154988 139720126310 [],
  .node 2147483647 5654756135 [],
  .node 99356287 564342950 [e137],
  .node 153064063 715147115 [],
  .node 153064063 376447597 [],
  .node 33548287 173666921 [e30,e64],
  .node 38273023 317930394 [e64],
  .node 99356287 467537967 [],
  .node 99356287 210452320 [],
  .node 38273023 163235440 [e64],
  .node 99356287 194497520 [],
  .node 99356287 118941963 [],
  .node 16777183 74232761 [e40,e30],
  .node 33548287 95325585 [e30],
  .node 38273023 126942914 [e64],
  .node 99356287 136411714 [],
  .node 38273023 92095153 [],
  .node 33548287 59390971 [e30],
  .node 38273023 71268051 [],
  .node 38273023 56314216 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k38 : check cfg17 s38 f38 [r38] = true := by decide
private theorem c38 : ¬ Viable cfg17 r38 :=
  close_chunk cfg17 r38 s38 f38 k38
    (closed_nil _)
private def r39 : St := ⟨1048573,[73,9133,16381,388111,1048573],0,⟨272011504358053348308512520852871449106812417374945280,136565635814331920513853073713095269033477223739363055⟩⟩
private def f39 : List St := []
private def s39 : List Step := [
  .node 1048573 7223625 [e25,e74,e99],
  .node 1887262 18906034 [e99,e33],
  .node 4812431 48342157 [e127,e33,e40,e30],
  .node 21386412 218234272 [e40,e30,e160,e137],
  .node 58993989 624432697 [e160,⟨612366631,3,0,[73,1048573]⟩],
  .node 149634943 1071626996 [⟨612366631,3,0,[73,1048573]⟩],
  .node 612366631 989186889 [],
  .node 612366631 612366631 [],
  .node 48471695 507762337 [e160],
  .node 149634943 768561402 [],
  .node 149634943 246484097 [e137],
  .node 153064063 206291577 [],
  .node 153064063 183173149 [],
  .node 9913923 100068161 [e40,e30],
  .node 33548287 142604316 [e30],
  .node 38273023 227293180 [],
  .node 38273023 135494339 [],
  .node 33548287 54331872 [e30],
  .node 38273023 63166475 [],
  .node 38273023 51745552 [],
  .node 9352183 23696415 [],
  .node 1573984 12610464 [e99],
  .node 3192263 25614678 [e127],
  .node 6569404 52880515 [e40,⟨42669343,5,0,[1333417]⟩],
  .node 33548287 65452956 [⟨42669343,5,0,[1333417]⟩],
  .node 42669343 80423980 [],
  .node 42669343 57464441 [],
  .node 3104887 9413770 [e127],
  .node 6209773 10807880 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k39 : check cfg17 s39 f39 [r39] = true := by decide
private theorem c39 : ¬ Viable cfg17 r39 :=
  close_chunk cfg17 r39 s39 f39 k39
    (closed_nil _)
private def r40 : St := ⟨388111,[73,9133,16381,388111],0,⟨494786987801151315377054186070093531709440,248412628957137232691473270734989791440805⟩⟩
private def f40 : List St := [r38,r39]
private def s40 : List Step := [
  .node 388111 1884404 [e0,e156,e25,e74],
  .node 524287 4277117 [e156,e1,e25,e74,e99],
  .node 951775 9526250 [e1,e25,e74],
  .node 10310264 104107695 [e40,e30,e64],
  .node 33548287 150951149 [e30,e64],
  .node 38273023 249261354 [e64],
  .node 99356287 332737231 [],
  .node 99356287 173471743 [],
  .node 38273023 143007680 [e64],
  .node 99356287 160653094 [],
  .node 99356287 105367414 [],
  .ref,
  .node 3325411 26686387 [e6],
  .node 16777183 33228334 [],
  .ref,
  .node 1169023 6744870 [e99],
  .node 3104887 8616712 [e127],
  .node 6209773 9541274 [e33],
  .node 9352183 9606015 [],
  .node 1333417 5037560 [e99],
  .node 3104887 6319127 [e127],
  .node 6209773 6356440 [],
  .node 3104887 4722892 [],
  .node 776221 2705370 [e25,e74],
  .node 1169023 3806502 [],
  .node 1333417 2718463 [],
  .node 1169023 2359910 [],
  .node 1333417 1456946 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k40 : check cfg17 s40 f40 [r40] = true := by decide
private theorem c40 : ¬ Viable cfg17 r40 :=
  close_chunk cfg17 r40 s40 f40 k40
    (closed_cons c38 (closed_cons c39 (closed_nil _)))
private def r41 : St := ⟨4194271,[191,9133,18541,262111,524287,4194271],0,⟨109011971350144544647693953105068453175454333918761587834880,54730308966046616023982941222306793522410227936265936931035⟩⟩
private def f41 : List St := []
private def s41 : List Step := [
  .node 4194271 34986472 [e62,e51,e6,e9],
  .node 6977611 50081585 [e51,e6,e9],
  .node 10496520 106007085 [e6,e9],
  .node 28038771 287947467 [e9,e142],
  .node 170580267 2030044824 [e142,e110],
  .node 722683023 7253146731 [e110,e14],
  .node 2210420602 22352262248 [],
  .node 2147483647 13142753875 [],
  .node 1073733343 2147483647 [e14],
  .node 2147483647 2503335899 [],
  .node 223283551 310422396 [],
  .node 33554167 154964857 [],
  .node 16777183 71393166 [e9],
  .node 33554167 90689069 [],
  .node 33554167 57114677 [],
  .node 9492991 50494672 [e6,e9],
  .node 16777183 67399041 [e9],
  .node 33554167 80948982 [],
  .node 33554167 56165980 [],
  .node 16777183 42345227 [e9],
  .node 33554167 44686779 [],
  .node 33554167 35287733 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k41 : check cfg17 s41 f41 [r41] = true := by decide
private theorem c41 : ¬ Viable cfg17 r41 :=
  close_chunk cfg17 r41 s41 f41 k41
    (closed_nil _)
private def r42 : St := ⟨524287,[191,9133,18541,131071,262111,524287],0,⟨25990677607495304226262377143177279197785535587287040,13048825163192034092213626926421014169663864813758085⟩⟩
private def f42 : List St := [r41]
private def s42 : List Step := [
  .node 1717190 20639475 [e38,e3,e62,e51,e6],
  .node 6211838 74978172 [e62,e6,e13],
  .node 56601407 597690694 [e13,e142],
  .node 361515901 3621732529 [e105,e14],
  .node 1106842801 11130278877 [e14],
  .node 2284099100 27727150231 [],
  .node 2147483647 5227737253 [],
  .node 223283551 816163187 [],
  .node 16777183 119472149 [e13],
  .node 67108351 140284354 [],
  .node 67108351 76778951 [],
  .ref,
  .node 6977611 22826119 [e51,e6],
  .node 9492991 30052253 [e6],
  .node 16777183 36610057 [],
  .node 16777183 25087406 [],
  .node 9492991 25206416 [e6],
  .node 16777183 28022214 [],
  .node 16777183 21635627 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k42 : check cfg17 s42 f42 [r42] = true := by decide
private theorem c42 : ¬ Viable cfg17 r42 :=
  close_chunk cfg17 r42 s42 f42 k42
    (closed_cons c41 (closed_nil _))
private def r43 : St := ⟨524221,[191,9133,18541,131071,524221],0,⟨25987405770790869468879157773496016799204881737973760,13047182508575820693349863187520099619169197169743055⟩⟩
private def f43 : List St := []
private def s43 : List Step := [
  .node 1717898 17206669 [e38,e3,e62,e51],
  .node 6221118 62575700 [e62],
  .node 57381340 485115309 [e13,e142],
  .node 395883952 3173378923 [e105,e14],
  .node 1507537596 12152277841 [e14],
  .node 5058883220 51907198068 [],
  .node 2147483647 4865443962 [],
  .node 223283551 665983236 [],
  .node 4194271 29175820 [e62,e51],
  .node 6977611 40113510 [e51,e9],
  .node 10523045 85022102 [e9],
  .node 33554167 124434943 [],
  .node 33554167 42909573 [],
  .node 9492991 42121456 [e9],
  .node 33554167 44993469 [],
  .node 6977611 18270910 [e51],
  .node 9492991 24059165 [],
  .node 9492991 21015947 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k43 : check cfg17 s43 f43 [r43] = true := by decide
private theorem c43 : ¬ Viable cfg17 r43 :=
  close_chunk cfg17 r43 s43 f43 k43
    (closed_nil _)
private def r44 : St := ⟨1169023,[191,18541,131071,1048447,1048573,1169023],0,⟨127438340005052962352398443086279801621197613143957251880554332160,63981493395369778144342576622600461338243378089307535124791899055⟩⟩
private def f44 : List St := []
private def s44 : List Step := [
  .node 1169023 7345299 [e17,e38,e3],
  .node 2096893 10373427 [e38,e3,e33,e51],
  .node 2373247 16316800 [e3,e31,e33],
  .node 4194271 24144000 [e31,e33],
  .node 4746493 41908800 [e33,e9],
  .node 9352183 66886224 [e9],
  .node 33554167 80210374 [],
  .node 33554167 44105143 [],
  .node 9352183 30762054 [],
  .node 4746493 22867750 [e33],
  .node 9352183 28719844 [],
  .node 9352183 19092732 [],
  .node 4194271 13066466 [e33,e51],
  .node 9352183 14193907 [e51],
  .node 9492991 16199386 [],
  .node 9492991 14130287 [],
  .node 9352183 10605038 [e51],
  .node 9492991 10924987 [],
  .node 9492991 10569482 [],
  .node 2373247 9898260 [e3,e31,e33],
  .node 4194271 12321418 [e31,e33],
  .node 4746493 15722611 [e33],
  .node 9352183 18202397 [],
  .node 9352183 13156855 [],
  .node 4746493 11980203 [e33],
  .node 9352183 12693599 [],
  .node 9352183 10015218 [],
  .node 4194271 8600440 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k44 : check cfg17 s44 f44 [r44] = true := by decide
private theorem c44 : ¬ Viable cfg17 r44 :=
  close_chunk cfg17 r44 s44 f44 k44
    (closed_nil _)
private def r45 : St := ⟨1048573,[191,9133,18541,131071,1048447,1048573],0,⟨109012595126407124534995383402119889430155080771615682723840,54730739596543248630987223196293367485706763758546696792785⟩⟩
private def f45 : List St := [r44]
private def s45 : List Step := [
  .node 1048573 4820995 [e25,e17,e38,e3],
  .ref,
  .node 2096893 5963572 [e38,e3],
  .node 2373247 7543122 [e3,e31,e62],
  .node 4194271 8872900 [e31,e62],
  .node 4746493 10510174 [e62],
  .node 6977611 9310439 [],
  .node 6977611 7251796 [],
  .node 4746493 8550740 [e62],
  .node 6977611 6977611 [],
  .node 6977611 6977611 [],
  .node 4194271 6513063 [],
  .node 2373247 5803412 [e3,e31],
  .node 4194271 6285718 [e31],
  .node 4746493 6840270 [],
  .node 4746493 6073912 [],
  .node 4194271 4969507 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k45 : check cfg17 s45 f45 [r45] = true := by decide
private theorem c45 : ¬ Viable cfg17 r45 :=
  close_chunk cfg17 r45 s45 f45 k45
    (closed_cons c44 (closed_nil _))
private def r46 : St := ⟨524287,[191,8191,9133,18541,131071,524287],0,⟨99158671131025303024136159897972161510291537920,49783584676690539856067188810927485567808542235⟩⟩
private def f46 : List St := [r45]
private def s46 : List Step := [
  .node 524287 2729393 [e26,e1,e25,e38],
  .node 1048447 3485545 [e1,e25,e17,e38],
  .ref,
  .node 1169023 4637906 [e17,e38,e3],
  .node 2096893 5685914 [e38,e3],
  .node 2373247 7104312 [e3,e31],
  .node 4194271 8248960 [e31],
  .node 4746493 9677320 [e33],
  .node 9352183 9745080 [],
  .node 4746493 7887983 [],
  .node 4194271 6121308 [],
  .node 2373247 5540138 [e3,e31],
  .node 4194271 5920067 [e31],
  .node 4746493 6310112 [],
  .node 4746493 5731818 [],
  .node 4194271 4738138 [],
  .node 2096893 4017682 [e38],
  .node 2373247 4709947 [e3],
  .node 4194271 4836317 [e31],
  .node 4746493 4859307 [],
  .node 2373247 3846062 [],
  .node 1048573 3485429 [e25,e38],
  .node 1169023 4637700 [e38,e3],
  .node 2373247 5539845 [e3,e31],
  .node 4194271 5919665 [e31],
  .node 4746493 6309542 [],
  .node 4746493 5731441 [],
  .node 4194271 4737881 [],
  .node 2373247 3845892 [],
  .node 1169023 3388714 [e38],
  .node 2373247 3705847 [],
  .node 2373247 2813847 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k46 : check cfg17 s46 f46 [r46] = true := by decide
private theorem c46 : ¬ Viable cfg17 r46 :=
  close_chunk cfg17 r46 s46 f46 k46
    (closed_cons c45 (closed_nil _))
private def r47 : St := ⟨131071,[191,8191,9133,18541,131071],0,⟨189130155813265424774429626270241091747840,94954833281562464558661932893486745938405⟩⟩
private def f47 : List St := [r43,r42,r46]
private def s47 : List Step := [
  .node 158607 1586311 [e10,e0,e26,e25],
  .node 401654 4018064 [e24,e0,e25,e38],
  .ref,
  .ref,
  .node 1169023 6122402 [e38,e3],
  .node 2373247 8250946 [e3,e31],
  .node 4194271 10271561 [e31,e33],
  .node 4746493 13108222 [e33],
  .node 9352183 14571254 [],
  .node 9352183 10530361 [],
  .node 4746493 9987012 [e33],
  .node 9352183 10159419 [],
  .node 4194271 6917394 [],
  .node 2373247 4837000 [e3,e31],
  .node 4194271 5029687 [e31],
  .node 4746493 5131747 [],
  .node 4746493 4860168 [],
  .ref,
  .node 1048447 1819692 [e25],
  .node 1169023 2198219 [e17],
  .node 2096893 2234206 [],
  .node 1169023 1741742 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k47 : check cfg17 s47 f47 [r47] = true := by decide
private theorem c47 : ¬ Viable cfg17 r47 :=
  close_chunk cfg17 r47 s47 f47 k47
    (closed_cons c43 (closed_cons c42 (closed_cons c46 (closed_nil _))))
private def r48 : St := ⟨16381,[73,127,191,9133,16381],0,⟨1274856195637216358620847039179653120,640055625728560212649147462285247755⟩⟩
private def f48 : List St := [r40]
private def s48 : List Step := [
  .node 146564 1465855 [e75,⟨223087,4,0,[73,191]⟩,⟨388111,4,0,[127,191]⟩,e0,⟨892351,6,0,[73,191]⟩,e25,e74],
  .node 7458101 75105510 [e40,⟨66572383,5,0,[127,16381]⟩],
  .node 33548287 96769596 [],
  .node 66572383 66572383 [],
  .node 427287 3419670 [e0,e25],
  .node 2309508 23145142 [e6],
  .node 16777183 25571639 [],
  .node 1169023 5390865 [],
  .ref,
  .node 524287 2441703 [⟨892351,6,0,[73,191]⟩,e1,e25,e74],
  .node 892351 2635763 [e1,e25],
  .node 1048573 3520766 [e25],
  .node 1169023 5038097 [],
  .node 1169023 3403035 [],
  .node 1048573 3029594 [e25,e74],
  .node 1169023 3864098 [],
  .node 1333417 3114320 [],
  .node 1169023 2956256 [],
  .node 1333417 2342814 [],
  .node 892351 1309848 [e25],
  .node 1169023 1393800 [],
  .node 1169023 1565213 [],
  .node 1333417 1333417 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k48 : check cfg17 s48 f48 [r48] = true := by decide
private theorem c48 : ¬ Viable cfg17 r48 :=
  close_chunk cfg17 r48 s48 f48 k48
    (closed_cons c40 (closed_nil _))
private def r49 : St := ⟨18541,[191,8191,9133,18541],0,⟨1442948576456187627978741655504158720,724453412895014645182091636544214555⟩⟩
private def f49 : List St := [r47]
private def s49 : List Step := [
  .node 71764 574161 [e107,e5,e10,e0],
  .node 4039322 32437264 [e51],
  .node 9492991 56621515 [⟨55820131,2,0,[191,73063]⟩],
  .node 55820131 55820131 [],
  .ref,
  .node 262111 790655 [e24,e0],
  .node 524221 951927 [e0],
  .node 524287 1586484 [e1,e25],
  .node 1048573 1819882 [e25],
  .node 1169023 2198565 [],
  .node 1169023 1742003 [],
  .node 524287 1217903 [e1,e25],
  .node 1048573 1269140 [e25],
  .node 1169023 1306435 [],
  .node 1169023 1230768 [],
  .node 524287 790619 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k49 : check cfg17 s49 f49 [r49] = true := by decide
private theorem c49 : ¬ Viable cfg17 r49 :=
  close_chunk cfg17 r49 s49 f49 k49
    (closed_cons c47 (closed_nil _))
private def r50 : St := ⟨9133,[73,127,191,8191,9133],0,⟨77820546675449661739766026076160,39073049614099274320807488082855⟩⟩
private def f50 : List St := [r48,r49]
private def s50 : List Step := [
  .node 14734 156123 [e2,e86,e107,e182,e5,e75],
  .ref,
  .ref,
  .node 73063 198550 [e182,e5,e75],
  .node 74167 216907 [e5],
  .node 131071 341850 [e10],
  .node 262111 369989 [],
  .node 131071 280796 [e75,⟨223087,4,0,[73,191]⟩,e10],
  .node 149503 332900 [e10],
  .node 262111 351909 [],
  .node 223087 229524 [],
  .node 262111 284857 [],
  .node 149503 216290 [],
  .node 74167 158200 [e5],
  .node 131071 226565 [],
  .node 131071 204948 [e75],
  .node 149503 225891 [],
  .node 149503 157871 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k50 : check cfg17 s50 f50 [r50] = true := by decide
private theorem c50 : ¬ Viable cfg17 r50 :=
  close_chunk cfg17 r50 s50 f50 k50
    (closed_cons c48 (closed_cons c49 (closed_nil _)))
private def r51 : St := ⟨4567,[73,127,191,4567],0,⟨1040023916311908943134720,522308297559824587096285⟩⟩
private def f51 : List St := [r50]
private def s51 : List Step := [
  .node 4567 28534 [e4,e63,e50,e86],
  .node 8191 63179 [e63,e50,e2,e86],
  .ref,
  .node 14218 150347 [e2,e5],
  .node 107715 1077269 [e5,⟨388111,4,0,[127,191]⟩,e0],
  .node 604505 7258179 [e3],
  .node 4194271 8481243 [],
  .node 388111 1192934 [e0,e156],
  .node 524287 2083853 [e156,e1],
  .node 776221 2848589 [e1],
  .node 1048573 3911089 [],
  .node 1048573 2600695 [],
  .node 776221 1452937 [],
  .node 524287 1627034 [e1],
  .node 1048573 1828813 [],
  .node 131071 195108 [],
  .node 16381 102843 [e86,e182],
  .node 18541 136609 [e5],
  .node 131071 184747 [],
  .node 74167 85385 [],
  .node 18541 76667 [],
  .node 9133 46819 [e50,e86],
  .node 12059 125304 [e107],
  .node 73063 131071 [e5],
  .node 131071 159497 [],
  .node 18541 51309 [],
  .node 9343 46154 [],
  .node 18541 23189 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k51 : check cfg17 s51 f51 [r51] = true := by decide
private theorem c51 : ¬ Viable cfg17 r51 :=
  close_chunk cfg17 r51 s51 f51 k51
    (closed_cons c50 (closed_nil _))
private def r52 : St := ⟨191,[11,13,73,127,191],0,⟨398034945253048320,200290248500847505⟩⟩
private def f52 : List St := [r51]
private def s52 : List Step := [
  .node 440 4987 [e46,e18,e59,e60,e145],
  .node 1928 16022 [e89,e4,e50],
  .ref,
  .node 8191 26509 [e50,e2,e86],
  .node 9343 37010 [e2],
  .node 16381 47813 [],
  .node 16381 31357 [e86],
  .node 18541 27163 [],
  .node 18541 22275 [],
  .node 9343 20394 [],
  .node 1663 7123 [e145],
  .node 4201 6467 [],
  .node 2287 5102 [],
  .node 3301 4288 [e145],
  .node 4201 4201 [],
  .node 4201 4201 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k52 : check cfg17 s52 f52 [r52] = true := by decide
private theorem c52 : ¬ Viable cfg17 r52 :=
  close_chunk cfg17 r52 s52 f52 k52
    (closed_cons c51 (closed_nil _))
private def r53 : St := ⟨127,[11,13,73,127],1,⟨2073098673192960,1048640044507055⟩⟩
private def f53 : List St := [r52]
private def s53 : List Step := [
  .node 133 1383 [e27,e66,e100,e55,e46,e155,⟨857,1,1,[11,13]⟩],
  .ref,
  .node 270 2331 [e131,e18],
  .node 1051 3224 [e18],
  .node 1663 4256 [],
  .node 1663 2691 [],
  .node 311 1991 [],
  .node 383 2164 [e46,e76,e18],
  .node 571 2787 [e76],
  .node 1531 3609 [e98],
  .node 3061 3838 [],
  .node 1531 2414 [e18,e59],
  .node 1663 2843 [],
  .node 2287 2287 [],
  .node 1663 2341 [],
  .node 571 1460 [e155],
  .node 761 1404 [],
  .node 761 1304 [],
  .node 857 857 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k53 : check cfg17 s53 f53 [r53] = true := by decide
private theorem c53 : ¬ Viable cfg17 r53 :=
  close_chunk cfg17 r53 s53 f53 k53
    (closed_cons c52 (closed_nil _))
private def r54 : St := ⟨127,[11,37,103,127],1,⟨2913544081244160,1479588008003105⟩⟩
private def f54 : List St := []
private def s54 : List Step := [
  .node 127 895 [e65,e27,e66,e55,⟨443,2,1,[37]⟩,e126,e155,e12,⟨887,3,1,[37]⟩],
  .node 260 2243 [e153,e12],
  .node 523 4831 [e12],
  .node 1418 11668 [e4,⟨9397,1,0,[37,127]⟩],
  .node 8191 17745 [⟨9397,1,0,[37,127]⟩,e2],
  .node 9397 17108 [e2],
  .node 16381 17497 [],
  .node 16381 18122 [],
  .node 9397 9397 [],
  .node 823 3401 [],
  .node 191 1681 [e12,⟨1627,2,0,[11,37]⟩],
  .node 823 2112 [⟨1627,2,0,[11,37]⟩],
  .node 1627 1711 [],
  .node 1627 1627 [],
  .node 263 1084 [e12,e131],
  .node 823 1213 [e131],
  .node 1051 1314 [],
  .node 1051 1096 [],
  .node 383 1167 [e12],
  .node 823 1304 [],
  .node 443 897 [e12],
  .node 823 925 [],
  .node 617 756 [],
  .node 761 761 [],
  .node 823 915 [⟨887,3,1,[37]⟩],
  .node 887 887 [],
  .node 887 887 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k54 : check cfg17 s54 f54 [r54] = true := by decide
private theorem c54 : ¬ Viable cfg17 r54 :=
  close_chunk cfg17 r54 s54 f54 k54
    (closed_nil _)
private def r55 : St := ⟨43,[13,37,43],1,⟨9630103633920,4863717173315⟩⟩
private def f55 : List St := [r25]
private def s55 : List Step := [
  .node 167 1406 [e27,e79,e100,e55,⟨443,2,1,[37]⟩,⟨887,3,1,[37]⟩,⟨1031,3,1,[43]⟩,e58],
  .ref,
  .node 483 3328 [e18],
  .node 1663 4993 [⟨4111,4,0,[257]⟩],
  .node 4111 5594 [],
  .node 364 2423 [],
  .node 383 2598 [e58,e76,e18],
  .node 1117 2747 [e76],
  .node 1531 3919 [e98],
  .node 3061 4558 [],
  .node 1531 3298 [e18,e98,e102],
  .node 1663 4384 [e98,e102],
  .node 3061 5123 [e102],
  .node 3181 3687 [],
  .node 3181 3345 [],
  .node 3061 3385 [e102],
  .node 3181 3181 [],
  .node 3181 3181 [],
  .node 1663 3198 [e102],
  .node 3181 3181 [],
  .node 443 1748 [e58,e18],
  .node 1117 1218 [],
  .node 1663 1794 [],
  .node 887 1165 [e58],
  .node 1117 1117 [],
  .node 1031 1067 [],
  .node 1117 1117 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k55 : check cfg17 s55 f55 [r55] = true := by decide
private theorem c55 : ¬ Viable cfg17 r55 :=
  close_chunk cfg17 r55 s55 f55 k55
    (closed_cons c25 (closed_nil _))
private def r56 : St := ⟨73,[11,13,73],1,⟨16196083384320,8257008224465⟩⟩
private def f56 : List St := [r36,r37,r53]
private def s56 : List Step := [
  .node 73 530 [e19,e7,e65,e27,e66,e100,e55],
  .node 175 1479 [e27,e66,e55,e126,e12],
  .ref,
  .node 532 3719 [e12,e131],
  .node 1510 9332 [e4],
  .node 8191 15048 [e50],
  .node 9343 19333 [e2,⟨16831,6,0,[263]⟩],
  .node 16381 20569 [⟨16831,6,0,[263]⟩],
  .node 16831 23139 [],
  .node 16831 20342 [],
  .node 1080 8191 [e4],
  .node 8191 9063 [],
  .ref,
  .node 617 1583 [],
  .node 823 1907 [],
  .ref,
  .node 131 803 [e153],
  .node 523 1080 [],
  .node 191 812 [e46],
  .node 571 630 [],
  .node 263 532 [],
  .node 311 463 [],
  .node 383 609 [e46],
  .node 571 571 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k56 : check cfg17 s56 f56 [r56] = true := by decide
private theorem c56 : ¬ Viable cfg17 r56 :=
  close_chunk cfg17 r56 s56 f56 k56
    (closed_cons c36 (closed_cons c37 (closed_cons c53 (closed_nil _))))
private def r57 : St := ⟨131071,[47,103,5503,19423,131071],0,⟨10778356425715991983829161082880,5411439384699793118409188387935⟩⟩
private def f57 : List St := []
private def s57 : List Step := [
  .node 131071 648237 [e21,e37,e81,e0],
  .node 155383 1112252 [e37,e81,e0,e15],
  .node 235233 2352855 [e0,e15],
  .node 524287 5122067 [e15,e1,e3],
  .node 956828 11492239 [e1,e3],
  .node 10935817 132587475 [e13],
  .node 67108351 158719637 [],
  .node 4194271 14892726 [],
  .node 1048573 8638516 [e3],
  .node 4194271 10428370 [],
  .node 4194271 5359162 [],
  .node 770047 3388069 [],
  .node 309823 1388137 [e0],
  .node 524287 2593518 [e1],
  .node 1048573 3445793 [],
  .node 524287 1694099 [e15,e1],
  .node 770047 2074405 [e1],
  .node 1048573 2483900 [],
  .node 1048573 1931972 [],
  .node 770047 1251267 [],
  .node 210943 935817 [e0,e15],
  .node 524287 1366977 [e15,e1],
  .node 770047 1604305 [e1],
  .node 1048573 1794520 [],
  .node 1048573 1455362 [],
  .node 770047 989046 [],
  .node 309823 655801 [e0],
  .node 524287 954186 [],
  .node 524287 861196 [e15],
  .node 770047 887458 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k57 : check cfg17 s57 f57 [r57] = true := by decide
private theorem c57 : ¬ Viable cfg17 r57 :=
  close_chunk cfg17 r57 s57 f57 k57
    (closed_nil _)
private def r58 : St := ⟨524287,[43,47,8191,13183,19423,524287],0,⟨846001718275808079269528764824944640,424743693937259921034660165313942945⟩⟩
private def f58 : List St := []
private def s58 : List Step := [
  .node 524287 2438567 [e15,e26,e1,e54],
  .node 770047 3312811 [e26,e1],
  .node 1048447 4496892 [e1,e17],
  .node 1048573 6997766 [e17,e82,e84],
  .node 2096893 9693547 [e82,e84],
  .node 4534951 9828711 [],
  .node 6681511 8523301 [],
  .node 4534951 6280353 [],
  .node 6681511 6681511 [],
  .node 2096893 5475418 [e82],
  .node 4534951 4569876 [],
  .node 1048573 4496699 [],
  .node 1048447 3024856 [e1,e54,e17,e78],
  .node 1048573 3982141 [e54,e17,e78],
  .node 2069503 3908084 [e17],
  .node 2096893 4870089 [],
  .node 2096893 4730820 [e78,e82],
  .node 2478403 4625382 [],
  .node 4534951 4534951 [],
  .node 2478403 3625679 [],
  .node 2069503 2666031 [e17],
  .node 2096893 2931229 [],
  .node 2096893 3318578 [e78],
  .node 2478403 2719402 [],
  .node 2478403 2531517 [],
  .node 1048573 3024768 [e54,e78],
  .node 2069503 2665929 [],
  .node 2478403 2531426 [],
  .node 2069503 2069503 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k58 : check cfg17 s58 f58 [r58] = true := by decide
private theorem c58 : ¬ Viable cfg17 r58 :=
  close_chunk cfg17 r58 s58 f58 k58
    (closed_nil _)
private def r59 : St := ⟨262111,[43,47,13183,19423,262111],0,⟨422949223290841307208051154338447360,212345517553532960310508959006427585⟩⟩
private def f59 : List St := []
private def s59 : List Step := [
  .node 331780 3318838 [e24,e0,e15,e54,e78],
  .node 903792 9045587 [e54,e78,e82,e84],
  .node 2069503 12855458 [],
  .node 2478403 11395591 [e84],
  .node 6681511 9933140 [],
  .node 4534951 9029449 [],
  .node 6681511 7442525 [],
  .node 903596 10852347 [e1,e54,e78,e82,e84],
  .node 6535464 78908455 [e84,⟨26726047,5,0,[43,19423]⟩,⟨58424383,6,0,[47,19423]⟩],
  .node 298992296 2994417937 [⟨2147477503,11,0,[1048573]⟩,e14],
  .node 2147477503 3321952948 [e14,e169],
  .node 2147483647 4982926666 [e169],
  .node 3153719551 4509451999 [],
  .node 3153719551 3153719551 [],
  .node 2147483647 4152436591 [e169],
  .node 3153719551 3382086460 [],
  .node 26726047 87215683 [⟨53452093,1,0,[26726047]⟩],
  .node 53452093 103571140 [],
  .node 58424383 67887121 [],
  .node 2069503 16063125 [],
  .node 2478403 14239618 [e84],
  .node 6681511 14477037 [],
  .node 4534951 11296345 [],
  .node 6681511 9920412 [],
  .node 770047 5832669 [e82],
  .node 4534951 4711566 [],
  .node 2069503 2931567 [],
  .node 2478403 2719693 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k59 : check cfg17 s59 f59 [r59] = true := by decide
private theorem c59 : ¬ Viable cfg17 r59 :=
  close_chunk cfg17 r59 s59 f59 k59
    (closed_nil _)
private def r60 : St := ⟨210943,[43,47,16381,131071,155383,210943],0,⟨8613991823681006558146176033190747122727649280,4324732419924087161397010931668601771419263355⟩⟩
private def f60 : List St := []
private def s60 : List Step := [
  .node 353180 4239573 [e0,e15,e54,e167,e3],
  .node 1082181 15165911 [e54,e167,e3],
  .node 2268336 27277984 [e3,e6],
  .node 4939951 59554895 [e6,e40,e9],
  .node 16777183 84572550 [e40,e9],
  .node 33548287 107064252 [e9],
  .node 33554167 145844044 [],
  .node 33554167 107059262 [],
  .node 33548287 69894638 [e9],
  .node 33554167 84575875 [],
  .node 33554167 69892511 [],
  .node 16777183 31181238 [],
  .node 3079627 20053198 [e3,e6],
  .node 4194271 33334457 [e6],
  .node 16777183 39948985 [e9],
  .node 33554167 41532036 [],
  .node 16777183 20868167 [],
  .node 4194271 20446837 [e6],
  .node 16777183 21220424 [],
  .node 770047 7833654 [e3],
  .node 4194271 9277644 [],
  .node 2069503 4260276 [e3],
  .node 4194271 4277103 [],
  .node 3079627 3667968 [],
  .node 4194271 4248751 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k60 : check cfg17 s60 f60 [r60] = true := by decide
private theorem c60 : ¬ Viable cfg17 r60 :=
  close_chunk cfg17 r60 s60 f60 k60
    (closed_nil _)
private def r61 : St := ⟨155383,[43,47,103,16381,131071,155383],0,⟨40835443642298461004561286565110868869120,20501900607861304529645501067438131492485⟩⟩
private def f61 : List St := [r60]
private def s61 : List Step := [
  .node 155383 1584978 [e37,e81,e0,e106,e15],
  .ref,
  .node 309823 2302325 [e0],
  .node 524287 4925937 [e1,e3],
  .node 1048573 8094937 [e3],
  .node 4194271 9646398 [],
  .node 4194271 5104010 [],
  .node 524287 2471869 [e106,e15,e1,e54],
  .node 566911 3077092 [e15,e1],
  .node 770047 4613319 [e1,e3],
  .node 1048573 7283819 [e3],
  .node 4194271 8516274 [],
  .node 4194271 4707382 [],
  .node 1048573 4073169 [e167],
  .node 3079627 3483290 [],
  .node 770047 3207251 [e1],
  .node 1048573 4103849 [],
  .node 1048573 2972366 [e54],
  .node 2069503 2671199 [],
  .node 2069503 2128876 [],
  .node 566911 1722019 [e15],
  .node 770047 2218025 [],
  .node 770047 1913125 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k61 : check cfg17 s61 f61 [r61] = true := by decide
private theorem c61 : ¬ Viable cfg17 r61 :=
  close_chunk cfg17 r61 s61 f61 k61
    (closed_cons c60 (closed_nil _))
private def r62 : St := ⟨131071,[43,47,103,16381,19423,131071],0,⟨262803400879746054964225959977287680,131944296402188814282421507291261795⟩⟩
private def f62 : List St := [r61]
private def s62 : List Step := [
  .node 131071 856728 [e21,e37,e81,e0,e106,e15],
  .ref,
  .node 210943 1295034 [e0,e15],
  .node 524287 1902480 [e15,e1],
  .node 770047 2310158 [e1],
  .node 1048573 2741595 [],
  .node 1048573 2185745 [e54],
  .node 2069503 2069503 [],
  .node 770047 1499493 [],
  .node 309823 927719 [e0],
  .node 524287 1352604 [e1],
  .node 1048573 1435869 [],
  .node 524287 1157080 [e106,e15,e1],
  .node 566911 1161049 [e15,e1],
  .node 770047 1292285 [e1],
  .node 1048573 1372006 [],
  .node 1048573 1186504 [],
  .node 770047 1262868 [e1],
  .node 1048573 1316686 [],
  .node 1048573 1177386 [],
  .node 566911 763440 [],
  .node 770047 876460 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k62 : check cfg17 s62 f62 [r62] = true := by decide
private theorem c62 : ¬ Viable cfg17 r62 :=
  close_chunk cfg17 r62 s62 f62 k62
    (closed_cons c61 (closed_nil _))
private def r63 : St := ⟨16381,[43,47,103,607,16381],0,⟨103224404317639826535874560,51828387665548489947066115⟩⟩
private def f63 : List St := [r62]
private def s63 : List Step := [
  .node 16381 144288 [e8,e70,e5],
  .node 46216 524287 [e5,e21,e37,e81,e0],
  .ref,
  .node 155383 657872 [e37,e81,e0,e106],
  .node 210943 956032 [e0,e15],
  .node 524287 1403090 [e15,e1],
  .node 770047 1654276 [e1],
  .node 1048573 1870357 [],
  .node 1048573 1504847 [],
  .node 770047 1017468 [],
  .node 309823 668177 [e0],
  .node 524287 980613 [],
  .node 524287 878287 [e106,e15],
  .node 566911 763562 [],
  .node 770047 910274 [],
  .node 566911 566911 [],
  .node 210943 591870 [e0],
  .node 524287 764474 [],
  .node 309823 524287 [e0],
  .node 524287 527881 [],
  .node 524287 561120 [],
  .node 52201 159524 [e5],
  .node 131071 229291 [e37],
  .node 210943 236138 [],
  .node 131071 185025 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k63 : check cfg17 s63 f63 [r63] = true := by decide
private theorem c63 : ¬ Viable cfg17 r63 :=
  close_chunk cfg17 r63 s63 f63 k63
    (closed_cons c62 (closed_nil _))
private def r64 : St := ⟨8191,[43,47,103,607,8191],0,⟨6301086821977769902080,3163933072800713628415⟩⟩
private def f64 : List St := [r59,r58,r63]
private def s64 : List Step := [
  .node 8191 86887 [e11,e2,e8,e70],
  .node 17148 183494 [e8,e70,e5],
  .node 146429 1464499 [e21,e10,e0,e15,e26],
  .node 2541173 25472352 [e82],
  .node 5780034 46491902 [],
  .ref,
  .ref,
  .node 770047 1808432 [e26],
  .node 1048447 2185381 [e17],
  .node 2096893 2208683 [],
  .node 1048447 1625788 [],
  .node 52201 226365 [e5],
  .node 131071 360859 [e10],
  .node 262111 398381 [],
  .node 131071 254850 [e77],
  .node 208807 208807 [],
  .ref,
  .node 19423 131071 [e5],
  .node 131071 157215 [e21],
  .node 155383 157680 [],
  .node 52201 78147 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k64 : check cfg17 s64 f64 [r64] = true := by decide
private theorem c64 : ¬ Viable cfg17 r64 :=
  close_chunk cfg17 r64 s64 f64 k64
    (closed_cons c59 (closed_cons c58 (closed_cons c63 (closed_nil _))))
private def r65 : St := ⟨8191,[19,103,5503,6007,8191],0,⟨257714037136977429613133168640,129400417904097397814477215495⟩⟩
private def f65 : List St := []
private def s65 : List Step := [
  .node 9859 121434 [e11,e2],
  .node 39106 459660 [e5,e10],
  .node 131071 668879 [e10,e177,e0],
  .node 262111 849540 [e177,e24,e0],
  .node 500953 789508 [e24,e0],
  .node 524221 949712 [e0],
  .node 524287 1443323 [e1],
  .node 1048573 1560843 [],
  .node 524287 1173968 [e1],
  .node 1048573 1202735 [],
  .node 524221 969923 [e0,e185],
  .node 524287 1357860 [e185,e1],
  .node 913063 1231540 [e1],
  .node 1048573 1287715 [],
  .node 1048573 1428064 [],
  .node 913063 913063 [],
  .node 524287 1145857 [e185,e1],
  .node 913063 985204 [],
  .node 1048573 1163853 [],
  .node 500953 573556 [e0],
  .node 524287 789472 [],
  .node 524287 849512 [],
  .node 262111 524287 [e177,e24,e0],
  .node 500953 500953 [],
  .node 524221 524287 [e0],
  .node 524287 566379 [],
  .node 524287 557413 [],
  .node 24765 273499 [e5,e37],
  .node 131071 414741 [e37],
  .node 210943 496010 [],
  .node 210943 295400 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k65 : check cfg17 s65 f65 [r65] = true := by decide
private theorem c65 : ¬ Viable cfg17 r65 :=
  close_chunk cfg17 r65 s65 f65 k65
    (closed_nil _)
private def r66 : St := ⟨751,[19,43,103,751],0,⟨951348814738882560,477905037347282545⟩⟩
private def f66 : List St := [r65]
private def s66 : List Step := [
  .node 1748 14477 [e22,e71,e4,e11],
  .node 5503 21570 [e71,e4,e11],
  .node 6007 39133 [e4,e11],
  .ref,
  .node 13183 62220 [],
  .node 8191 40191 [e11,e2,e121],
  .node 13183 57818 [e2,e121],
  .node 16381 89357 [e121],
  .node 28537 104073 [⟨57073,1,0,[28537]⟩],
  .node 57073 131071 [e5],
  .node 131071 134799 [],
  .node 28537 58007 [⟨57073,1,0,[28537]⟩],
  .node 57073 58325 [],
  .node 16381 53258 [e121],
  .node 28537 50986 [],
  .node 28537 33571 [],
  .node 13183 27115 [],
  .node 6007 20718 [e4,e11],
  .node 8191 37871 [e11,e2],
  .node 13183 53135 [e2],
  .node 16381 78644 [],
  .node 16381 49259 [],
  .node 13183 25595 [],
  .node 8191 23228 [e11,e2],
  .node 13183 28196 [e2],
  .node 16381 34058 [e121],
  .node 28537 28537 [],
  .node 16381 25938 [],
  .node 13183 14967 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k66 : check cfg17 s66 f66 [r66] = true := by decide
private theorem c66 : ¬ Viable cfg17 r66 :=
  close_chunk cfg17 r66 s66 f66 k66
    (closed_cons c65 (closed_nil _))
private def r67 : St := ⟨607,[43,47,103,607],0,⟨769175637448458240,386269450958456065⟩⟩
private def f67 : List St := [r57,r64]
private def s67 : List Step := [
  .node 3902 33731 [e22,e4,e11,e8],
  .node 13414 131071 [e8,e5],
  .node 43370 415775 [e5,e21,e37,e81],
  .ref,
  .node 155383 524287 [e37,e81,e0],
  .node 210943 673424 [e0],
  .node 524287 991956 [e15],
  .node 770047 1084748 [e1],
  .node 1048573 1097367 [],
  .node 309823 524287 [e0],
  .node 524287 626446 [],
  .node 524287 624732 [],
  .node 210943 524287 [e0],
  .node 524287 551702 [],
  .node 309823 312845 [],
  .node 131071 144231 [],
  .ref,
  .node 13183 49591 [e8],
  .node 19423 72838 [],
  .node 19423 43083 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k67 : check cfg17 s67 f67 [r67] = true := by decide
private theorem c67 : ¬ Viable cfg17 r67 :=
  close_chunk cfg17 r67 s67 f67 k67
    (closed_cons c57 (closed_cons c64 (closed_nil _)))
private def r68 : St := ⟨2096893,[127,751,1663,52201,2096893],0,⟨1113714237332839467064052528473762253053624320,559148989912145290411151053928611356561949405⟩⟩
private def f68 : List St := []
private def s68 : List Step := [
  .node 2096893 20139257 [e16,e35,e48,e112],
  .node 4905225 49278590 [e35,e112,e120],
  .node 24201051 247621745 [e120,e104,e163],
  .node 256078873 2564085287 [⟨532610821,1,0,[127,2096893]⟩,e14],
  .node 532610821 3955534351 [e14,⟨3421044607,7,0,[26726911]⟩],
  .node 2147483647 6423344120 [⟨3421044607,7,0,[26726911]⟩],
  .node 3421044607 7908182292 [],
  .node 3421044607 4172850611 [],
  .node 2147483647 3368473582 [],
  .node 49217527 498350201 [⟨98435053,1,0,[49217527]⟩],
  .node 98435053 1009364097 [⟨532610821,1,0,[127,2096893]⟩],
  .node 532610821 975270283 [],
  .node 196870111 264679865 [],
  .node 13259053 62741301 [],
  .node 26726911 60418430 [],
  .node 6152191 29940216 [e48,e112,e120],
  .node 6758431 43002523 [e120],
  .node 26726911 53828511 [e104],
  .node 49217527 55563687 [],
  .node 13259053 30938349 [],
  .node 26726911 30868011 [],
  .node 6758431 22950301 [],
  .node 13259053 17355974 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k68 : check cfg17 s68 f68 [r68] = true := by decide
private theorem c68 : ¬ Viable cfg17 r68 :=
  close_chunk cfg17 r68 s68 f68 k68
    (closed_nil _)
private def r69 : St := ⟨524287,[127,751,1663,8191,52201,524287],0,⟨265595257885111942245237690673586503680,133344124018376947288006091125533890785⟩⟩
private def f69 : List St := []
private def s69 : List Step := [
  .node 48040754 603642490 [⟨49211527,3,0,[751,8191]⟩,e61,⟨108973063,3,0,[1663,8191]⟩,e138],
  .node 2019315680 20399974434 [e14,e69,⟨6920634367,15,0,[127,1663]⟩,⟨6975114247,3,0,[1663,524287]⟩],
  .node 33834096923 489089128163 [⟨199995645727,5,0,[127,49211527]⟩],
  .node 199995645727 511893946274 [],
  .node 4261412863 39133929065 [⟨6975114247,3,0,[1663,524287]⟩],
  .node 8533407066 71322918264 [],
  .node 6920634367 23141367222 [],
  .node 6975114247 23066064367 [],
  .node 405722240 4878604415 [⟨1254494431,5,0,[751,52201]⟩,⟨1562466013,1,0,[127,751,8191]⟩,⟨1574961151,21,0,[751]⟩,e14,e69],
  .node 1254494431 6014726615 [e14,⟨2508988861,1,0,[1254494431]⟩,e69],
  .node 2147483647 10025693609 [⟨2508988861,1,0,[1254494431]⟩,e69],
  .node 2508988861 15030855836 [e69,e151],
  .node 4261412863 21288154087 [e151],
  .node 5017977721 32929913506 [],
  .node 5017977721 20030905478 [],
  .node 4261412863 12470632795 [],
  .node 2508988861 7911273353 [e69,e151],
  .node 4261412863 9714820801 [e151],
  .node 5017977721 12047153555 [],
  .node 5017977721 9243723747 [],
  .node 4261412863 6704333601 [],
  .node 1562466013 4396314801 [e14],
  .node 2147483647 7385281015 [],
  .node 1574961151 6576122487 [e14,e69],
  .node 2147483647 10300765871 [e69],
  .node 4261412863 12450439628 [],
  .node 4261412863 7377593093 [],
  .node 2147483647 7020857079 [e69],
  .node 4261412863 7870242649 [],
  .node 4261412863 5024136168 [],
  .node 108973063 934340471 [],
  .node 159860863 734005475 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k69 : check cfg17 s69 f69 [r69] = true := by decide
private theorem c69 : ¬ Viable cfg17 r69 :=
  close_chunk cfg17 r69 s69 f69 k69
    (closed_nil _)
private def r70 : St := ⟨1048447,[1663,131071,190753,208807,524287,1048447],0,⟨27849075553681683026802370078967558818812657262688993280,13981848268610966291764282149333039431537102326383959695⟩⟩
private def f70 : List St := []
private def s70 : List Step := [
  .node 1777237 21362410 [e17,e16,e3,e6],
  .node 11658441 141445365 [e6,e61,e13],
  .node 38211701 475555454 [e61,e13],
  .node 127892376 1743493924 [],
  .node 88741235 1161398004 [e105],
  .node 536866807 1416812581 [],
  .node 54493183 180485076 [e13],
  .node 67108351 232620277 [],
  .node 67108351 171582663 [],
  .node 3716698 44756145 [e3,e6],
  .node 32641844 404051558 [e9],
  .node 1200529346 14493710842 [e14,⟨8588877823,13,0,[1048447]⟩],
  .node 2722535963 38643712956 [⟨8588877823,13,0,[1048447]⟩],
  .node 8588877823 56944276676 [],
  .node 8588877823 16804293132 [],
  .node 16777183 57549858 [],
  .node 4194271 37115629 [e6,e9],
  .node 16777183 45504675 [e9],
  .node 33554167 48994618 [],
  .node 33554167 37920614 [],
  .node 16777183 22597602 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k70 : check cfg17 s70 f70 [r70] = true := by decide
private theorem c70 : ¬ Viable cfg17 r70 :=
  close_chunk cfg17 r70 s70 f70 k70
    (closed_nil _)
private def r71 : St := ⟨4194271,[43,607,1663,190753,524221,524287,4194271],0,⟨73312071763005466107184566953858501047818166471186607096463360,36806896441368653048996835210614223669677480795692247842386955⟩⟩
private def f71 : List St := []
private def s71 : List Step := [
  .node 4194271 40763525 [e136,e162,e6,e9,e143],
  .node 13363711 44673641 [e6,e9],
  .node 16777183 57413517 [e9,e61],
  .node 33554167 66932210 [e61],
  .node 54493183 70172672 [],
  .node 54493183 58035552 [],
  .node 33554167 47844679 [],
  .node 16404757 42479927 [e6,e9],
  .node 16777183 53840245 [e9],
  .node 33554167 61245807 [e61],
  .node 54493183 63203812 [],
  .node 33554167 44866943 [],
  .node 16777183 49323645 [e9,e143],
  .node 33554167 53515426 [e143],
  .node 36612607 47167470 [],
  .node 36612607 43627441 [],
  .node 33554167 42277463 [e143],
  .node 36612607 36612607 [],
  .node 36612607 36612607 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k71 : check cfg17 s71 f71 [r71] = true := by decide
private theorem c71 : ¬ Viable cfg17 r71 :=
  close_chunk cfg17 r71 s71 f71 k71
    (closed_nil _)
private def r72 : St := ⟨524287,[43,607,1663,131071,190753,524221,524287],0,⟨17479093335626651325232261272959526956720538503746682880,8775516994817133430099494098167291448186700572207243605⟩⟩
private def f72 : List St := [r71]
private def s72 : List Step := [
  .node 1715850 24060575 [e28,e122,e16,e3,e136,e162,e6],
  .node 6859037 82840497 [e6,e13],
  .node 16777183 140759283 [e13],
  .node 67108351 170574114 [],
  .node 67108351 86915606 [],
  .node 3527548 42470865 [e3,e6],
  .node 22191376 271947244 [e9,e61],
  .node 65530836 837775393 [],
  .node 54493183 465562236 [],
  .node 16777183 53825689 [],
  .node 3457977 48568956 [e3,e136,e162,e6],
  .node 19698268 280957849 [e9,⟨231574141,1,0,[607,190753]⟩],
  .node 47702357 699056926 [⟨231574141,1,0,[607,190753]⟩,⟨636484417,1,0,[607,524287]⟩],
  .node 231574141 763907417 [],
  .node 636484417 636484417 [],
  .node 231574141 242759717 [],
  .node 13363711 56227038 [e6],
  .node 16777183 78015446 [e13],
  .node 67108351 80636614 [],
  .node 16404757 52795513 [e6],
  .node 16777183 71561779 [e13],
  .node 67108351 72524347 [],
  .node 16777183 61230236 [],
  .ref,
  .node 13363711 23137132 [e6],
  .node 16777183 25559419 [],
  .node 16404757 21741547 [e6],
  .node 16777183 23478358 [],
  .node 16777183 25937243 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k72 : check cfg17 s72 f72 [r72] = true := by decide
private theorem c72 : ¬ Viable cfg17 r72 :=
  close_chunk cfg17 r72 s72 f72 k72
    (closed_cons c71 (closed_nil _))
private def r73 : St := ⟨524287,[43,607,1663,131071,190753,262111,524287],0,⟨33342922150590115113887363126613394624263267287040,16740109600372998086874608415472274953095546672505⟩⟩
private def f73 : List St := []
private def s73 : List Step := [
  .node 524287 5623720 [e1,e28,e122,e16,e3],
  .node 1048573 9115896 [e28,e122,e16,e3],
  .node 2288287 10921296 [e3],
  .node 4194271 13947807 [],
  .node 3340927 9705120 [e16,e3],
  .node 3405823 12727424 [e3],
  .node 4194271 17035159 [],
  .node 4194271 12023563 [],
  .node 3405823 11270653 [e3],
  .node 4194271 13947785 [e136],
  .node 13363711 13363711 [],
  .node 4194271 10791159 [],
  .node 2288287 5846678 [e3],
  .node 4194271 6346762 [],
  .node 3340927 5288713 [e16,e3],
  .node 3405823 6136901 [e3],
  .node 4194271 7043833 [],
  .node 4194271 5657796 [],
  .node 3405823 6308399 [e3],
  .node 4194271 6980804 [],
  .node 4194271 5962394 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k73 : check cfg17 s73 f73 [r73] = true := by decide
private theorem c73 : ¬ Viable cfg17 r73 :=
  close_chunk cfg17 r73 s73 f73 k73
    (closed_nil _)
private def r74 : St := ⟨208807,[1663,8191,131071,190753,208807],0,⟨50663357822616643431048070446749319922974720,25436011591517406927065834146925261046634255⟩⟩
private def f74 : List St := [r70]
private def s74 : List Step := [
  .node 292071 2921519 [e0,e26],
  .node 659429 7918045 [e26,e1,e16,e3],
  .ref,
  .node 1776876 21358053 [e16,e3],
  .node 3715116 44737021 [e3],
  .node 32520183 402498297 [e9],
  .node 1055323715 12731339490 [e110,⟨2147477503,11,0,[1048573]⟩,e14],
  .node 61551286407 1068943633281 [e190],
  .node 318644493367 1236438955287 [],
  .node 2147477503 25162858902 [e14],
  .node 61528475487 1246432143290 [e190],
  .node 318644493367 1482622584304 [],
  .node 2147483647 29356586707 [],
  .node 4194271 37102477 [e9],
  .node 33554167 37904140 [],
  .node 3405823 9820684 [e3],
  .node 4194271 12201441 [],
  .node 4194271 9396250 [],
  .node 1048447 4050083 [e17,e16],
  .node 2096893 5019604 [e16,e3],
  .node 3405823 5694115 [e3],
  .node 4194271 6464692 [],
  .node 4194271 5279315 [],
  .node 3405823 4251124 [e3],
  .node 4194271 4270419 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k74 : check cfg17 s74 f74 [r74] = true := by decide
private theorem c74 : ¬ Viable cfg17 r74 :=
  close_chunk cfg17 r74 s74 f74 k74
    (closed_cons c70 (closed_nil _))
private def r75 : St := ⟨1689607,[751,131071,208807,524221,524287,1689607],0,⟨32327962869763281352306045239751334331010995286655824381870080,16230507086839763670457356979410318432924141667349063931128965⟩⟩
private def f75 : List St := []
private def s75 : List Step := [
  .node 2251159 27070984 [e3,e35,e6],
  .node 4859205 58576986 [e35,e6,e9],
  .node 23120719 283588015 [e9,e104,e163],
  .node 74356678 959052621 [e163],
  .node 196870111 1614453308 [e110],
  .node 1073733343 1795268711 [],
  .node 49217527 545530419 [⟨98435053,1,0,[49217527]⟩],
  .node 98435053 1013688379 [],
  .node 196870111 310984700 [],
  .node 16777183 82613989 [e9],
  .node 33554167 103939936 [],
  .node 33554167 68549472 [],
  .node 6152191 42744886 [e6],
  .node 16777183 54266580 [e104],
  .node 49217527 55403306 [],
  .node 16777183 30857577 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k75 : check cfg17 s75 f75 [r75] = true := by decide
private theorem c75 : ¬ Viable cfg17 r75 :=
  close_chunk cfg17 r75 s75 f75 k75
    (closed_nil _)
private def r76 : St := ⟨3405823,[127,751,131071,208807,524221,524287,3405823],0,⟨65165027517003149812522421900601114871959171601447960958730240,32716622467841258010536229383333632588037927722787483104123885⟩⟩
private def f76 : List St := []
private def s76 : List Step := [
  .node 3405823 18880196 [e3,e35,e6],
  .node 4194271 27827619 [e35,e6],
  .node 6152191 41109535 [e6,e9],
  .node 16777183 49831137 [e9,e104],
  .node 33554167 54214323 [e104],
  .node 49217527 55337958 [],
  .node 49217527 49934896 [],
  .node 33554167 42712457 [],
  .node 16777183 31259135 [],
  .node 6152191 24180705 [e6],
  .node 16777183 26100318 [],
  .node 16777183 19283049 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k76 : check cfg17 s76 f76 [r76] = true := by decide
private theorem c76 : ¬ Viable cfg17 r76 :=
  close_chunk cfg17 r76 s76 f76 k76
    (closed_nil _)
private def r77 : St := ⟨524221,[127,751,1663,131071,208807,524221],0,⟨36494083705366131483062764577415874755402682859520,18322186489693075197081673102499828176450912891885⟩⟩
private def f77 : List St := [r75,r76]
private def s77 : List Step := [
  .node 524221 4078188 [e0,e34,e16],
  .node 965186 13524838 [e1,e34,e16,e3,e35,e48],
  .node 12137067 171872184 [⟨33292033,1,0,[127,131071]⟩,e61,e13,e138],
  .node 33292033 233378292 [e61,e138],
  .node 54493183 362891392 [⟨313628113,1,0,[751,208807]⟩],
  .node 313628113 313628113 [],
  .node 159860863 205614380 [],
  .node 54493183 221852605 [e13],
  .node 67108351 290434222 [],
  .node 67108351 210353588 [e138],
  .node 159860863 185035356 [],
  .node 159860863 159860863 [],
  .ref,
  .ref,
  .node 4194271 17572220 [e35,e48,e6],
  .node 6152191 22076157 [e48,e6],
  .node 6758431 24680946 [e6],
  .node 16777183 27248291 [],
  .node 16777183 23302834 [],
  .node 6758431 18497146 [e6],
  .node 16777183 18884343 [],
  .node 16777183 17712111 [],
  .node 6152191 16044212 [e48],
  .node 6758431 16560279 [],
  .node 6758431 13526169 [],
  .node 1689607 4254179 [e3],
  .node 4194271 4269425 [],
  .node 3405823 4245827 [e3],
  .node 4194271 4258915 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k77 : check cfg17 s77 f77 [r77] = true := by decide
private theorem c77 : ¬ Viable cfg17 r77 :=
  close_chunk cfg17 r77 s77 f77 k77
    (closed_cons c75 (closed_cons c76 (closed_nil _)))
private def r78 : St := ⟨262111,[127,751,1663,131071,208807,262111],0,⟨69615704234782461405783741577835105652572160,34951263855688870146525364497988116035891185⟩⟩
private def f78 : List St := [r77]
private def s78 : List Step := [
  .node 262111 2474189 [e24,e0,e34],
  .ref,
  .node 524287 4757498 [e1,e34,e16,e3],
  .node 1048573 7038548 [e34,e16,e3,e35,e48],
  .node 1689607 8588648 [e3,e35],
  .node 4194271 10355784 [e35],
  .node 6152191 11994935 [],
  .node 6152191 9327439 [],
  .node 3405823 8257483 [e3,e35],
  .node 4194271 9608710 [e35],
  .node 6152191 10601419 [],
  .node 6152191 8756923 [],
  .node 4194271 7935429 [e35,e48],
  .node 6152191 8417870 [e48],
  .node 6758431 6758431 [],
  .node 6758431 6758431 [],
  .node 6152191 7211716 [e48],
  .node 6758431 6758431 [],
  .node 6758431 6758431 [],
  .node 1689607 5104494 [e3],
  .node 4194271 5336097 [],
  .node 3405823 5094473 [e3],
  .node 4194271 5322963 [],
  .node 4194271 4866412 [],
  .node 1689607 2181996 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k78 : check cfg17 s78 f78 [r78] = true := by decide
private theorem c78 : ¬ Viable cfg17 r78 :=
  close_chunk cfg17 r78 s78 f78 k78
    (closed_cons c77 (closed_nil _))
private def r79 : St := ⟨190753,[43,607,1663,8191,131071,190753],0,⟨242631306380103460744071445762371747840,121815895020365250815661515882730277465⟩⟩
private def f79 : List St := [r74,r72,r73]
private def s79 : List Step := [
  .node 190753 1461280 [e77,e10,e0,e26],
  .ref,
  .node 262111 2729254 [e24,e0,e28],
  .node 524221 4820796 [e0,e28,e122,e16,e3],
  .ref,
  .node 2288287 4872802 [e3],
  .node 4194271 5078184 [],
  .node 3340927 4231508 [e16,e3],
  .node 3405823 4603524 [e3],
  .node 4194271 4839636 [],
  .node 4194271 4244067 [],
  .node 3405823 5257663 [e3],
  .node 4194271 5613465 [],
  .node 4194271 4969254 [],
  .ref,
  .node 2288287 2288287 [],
  .node 524287 2220591 [e26,e1],
  .node 1048447 2616414 [e1,e17,e28],
  .node 1048573 3183874 [e17,e28],
  .node 2096893 3484962 [e28,e122,e16],
  .node 2288287 3113628 [],
  .node 3340927 3340927 [],
  .node 3405823 3501233 [],
  .node 2288287 2838375 [],
  .node 2096893 2729107 [e28],
  .node 2288287 2288287 [],
  .node 2288287 2288287 [],
  .node 1048573 2616358 [e28],
  .node 2288287 2288287 [],
  .node 1048447 1586195 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k79 : check cfg17 s79 f79 [r79] = true := by decide
private theorem c79 : ¬ Viable cfg17 r79 :=
  close_chunk cfg17 r79 s79 f79 k79
    (closed_cons c74 (closed_cons c72 (closed_cons c73 (closed_nil _))))
private def r80 : St := ⟨262111,[43,127,607,751,1663,131071,262111],0,⟨333395771401394876660778042880709099520,167385498837150431482303584161393612455⟩⟩
private def f80 : List St := []
private def s80 : List Step := [
  .node 262111 1452406 [e24,e0,e72],
  .node 524221 1810754 [e0,e72,e34],
  .node 524287 2747143 [e72,e1,e34,e28],
  .node 699007 3186429 [e1],
  .node 1048573 4069819 [e16],
  .node 3405823 4206502 [e3],
  .node 4194271 4208956 [],
  .node 1048573 3285045 [e34,e28],
  .node 1689607 3254812 [],
  .node 2288287 3002597 [],
  .node 1689607 2585914 [],
  .node 2288287 2424136 [],
  .node 699007 1904464 [],
  .node 1689607 1689607 [],
  .node 524287 2069369 [e72,e1,e34],
  .node 699007 2221790 [e1],
  .node 1048573 2618022 [],
  .node 1048573 2360527 [e34,e28],
  .node 1689607 2144987 [],
  .node 2288287 2288287 [],
  .node 1689607 1832588 [],
  .node 699007 1461886 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k80 : check cfg17 s80 f80 [r80] = true := by decide
private theorem c80 : ¬ Viable cfg17 r80 :=
  close_chunk cfg17 r80 s80 f80 k80
    (closed_nil _)
private def r81 : St := ⟨131071,[43,127,607,751,1663,8191,131071],0,⟨1271959205993601501116995951656960,638605395565811551145520730382905⟩⟩
private def f81 : List St := [r79,r78,r80]
private def s81 : List Step := [
  .node 131071 1040556 [⟨190753,1,0,[127,751]⟩,e77,e10,e0,e72],
  .ref,
  .node 208807 1384842 [e10,e0,e26],
  .ref,
  .node 524287 2071651 [e26,e1,e34],
  .node 1048447 2412087 [e1,e34,e17],
  .node 1048573 2886344 [e34,e17],
  .node 1689607 2727234 [e17],
  .node 2096893 2948845 [],
  .node 2096893 3079581 [],
  .node 1689607 2164317 [e17],
  .node 2096893 2181856 [],
  .node 2096893 2474068 [],
  .node 1048573 2412039 [e34],
  .node 1689607 2164263 [],
  .node 1689607 1793983 [],
  .node 1048447 1479802 [],
  .ref,
  .node 524287 1385642 [e72,e26,e1],
  .node 699007 1381566 [e26,e1],
  .node 1048447 1461844 [e1],
  .node 1048573 1586934 [],
  .node 1048573 1461803 [],
  .node 1048447 1452371 [e1],
  .node 1048573 1551980 [],
  .node 1048573 1452336 [],
  .node 699007 944006 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k81 : check cfg17 s81 f81 [r81] = true := by decide
private theorem c81 : ¬ Viable cfg17 r81 :=
  close_chunk cfg17 r81 s81 f81 k81
    (closed_cons c79 (closed_cons c78 (closed_cons c80 (closed_nil _))))
private def r82 : St := ⟨190753,[43,607,1663,8191,190753],0,⟨1851129962006404577210017744158720,929388613960107505212148498773415⟩⟩
private def f82 : List St := []
private def s82 : List Step := [
  .node 190753 631257 [e77,e10,e0],
  .node 208807 723831 [e10,e0],
  .node 262111 1105410 [e24,e0],
  .node 524221 1501067 [e0],
  .node 524287 2922106 [e1],
  .node 1048573 4051023 [e16],
  .node 3405823 4252418 [],
  .node 524287 1876250 [e1],
  .node 1048573 2285138 [],
  .node 524287 1093499 [e26,e1],
  .node 1048447 1105374 [e1],
  .node 1048573 1125701 [],
  .node 1048573 1105339 [],
  .node 262111 831515 [e24,e0],
  .node 524221 974297 [e0],
  .node 524287 1461402 [e1],
  .node 1048573 1586310 [],
  .node 524287 1185902 [e1],
  .node 1048573 1217800 [],
  .node 524287 831483 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k82 : check cfg17 s82 f82 [r82] = true := by decide
private theorem c82 : ¬ Viable cfg17 r82 :=
  close_chunk cfg17 r82 s82 f82 k82
    (closed_nil _)
private def r83 : St := ⟨52201,[127,751,1663,8191,52201],0,⟨506582752008651623239970570895360,254334217744054205593512887265055⟩⟩
private def f83 : List St := [r69,r68]
private def s83 : List Step := [
  .node 518627 5188794 [e0,e26,e34,e16],
  .ref,
  .node 1048447 10272861 [e34,e17,e16,e35,e48],
  .node 2614231 20965177 [e35],
  .node 6152191 36522771 [e120],
  .node 26726911 41605851 [],
  .ref,
  .node 3405823 14709693 [e35,e112],
  .node 6152191 19331885 [e112],
  .node 13259053 16373768 [],
  .node 13259053 13259053 [],
  .node 6152191 12332054 [e48],
  .node 6758431 11349950 [],
  .node 6758431 8855933 [],
  .node 1689607 5990820 [],
  .node 3405823 5970148 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k83 : check cfg17 s83 f83 [r83] = true := by decide
private theorem c83 : ¬ Viable cfg17 r83 :=
  close_chunk cfg17 r83 s83 f83 k83
    (closed_cons c69 (closed_cons c68 (closed_nil _)))
private def r84 : St := ⟨19423,[751,3301,5503,8191,19423],0,⟨2058752304163160196847240400118743040,1033701315072963827634228910820759965⟩⟩
private def f84 : List St := []
private def s84 : List Step := [
  .node 19423 131071 [e23,e5],
  .node 26407 224900 [e56,e5,e21],
  .node 52813 391704 [e5,e21,e10],
  .node 131071 552619 [e21,e10,e0],
  .node 155383 785389 [e10,e0],
  .node 262111 1046765 [e24,e0],
  .node 524221 1255717 [e0],
  .node 524287 1830318 [e1],
  .node 1048573 2090014 [],
  .node 524287 1464966 [e1],
  .node 1048573 1568796 [],
  .node 524287 1046723 [],
  .node 262111 670407 [e24,e0],
  .node 524221 710006 [e0],
  .node 524287 973739 [],
  .node 524287 851978 [],
  .node 524287 670389 [],
  .node 155383 523731 [e10],
  .node 262111 524287 [e24,e0],
  .node 524221 524287 [e0],
  .node 524287 697872 [],
  .node 524287 654510 [],
  .node 262111 446949 [],
  .node 131071 325780 [e21,e10],
  .node 155383 394751 [e10],
  .node 262111 439202 [],
  .node 262111 342416 [],
  .node 155383 253223 [],
  .node 131071 149090 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k84 : check cfg17 s84 f84 [r84] = true := by decide
private theorem c84 : ¬ Viable cfg17 r84 :=
  close_chunk cfg17 r84 s84 f84 k84
    (closed_nil _)
private def r85 : St := ⟨8191,[607,751,3301,5503,8191],0,⟨105990130980393337976072920104960,53220476500693189910633213757955⟩⟩
private def f85 : List St := [r84]
private def s85 : List Step := [
  .node 8191 84347 [e2,e8,e23],
  .node 16381 137416 [e8,e23,e5],
  .node 39835 469757 [e5,e21],
  .node 131071 686779 [e21,e0],
  .node 155383 1087235 [e0],
  .node 524287 1533437 [e1],
  .node 1048573 1661483 [],
  .node 524287 878596 [],
  .node 155383 535716 [e0],
  .node 524287 673315 [],
  .node 26407 286503 [e56,e5],
  .node 52813 524287 [e5,e0],
  .node 131071 987305 [e0],
  .node 524287 1366260 [e1],
  .node 1048573 1438919 [],
  .node 524287 626212 [],
  .node 131071 439977 [],
  .node 131071 173874 [],
  .ref,
  .node 26407 123932 [e56],
  .node 52813 131071 [e5],
  .node 131071 161931 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k85 : check cfg17 s85 f85 [r85] = true := by decide
private theorem c85 : ¬ Viable cfg17 r85 :=
  close_chunk cfg17 r85 s85 f85 k85
    (closed_cons c84 (closed_nil _))
private def r86 : St := ⟨19423,[43,3301,6007,16381,19423],0,⟨36814806199632948617599375971357095362560,18483899487907831056892814256850135926385⟩⟩
private def f86 : List St := []
private def s86 : List Step := [
  .node 24784 273736 [e23,e5,e21],
  .node 403364 4035175 [e0,⟨2271001,1,0,[43,26407]⟩],
  .node 1748884 21021042 [⟨2271001,1,0,[43,26407]⟩,e84,⟨9084007,3,0,[43,26407]⟩,⟨13520383,9,0,[26407]⟩,e6],
  .node 7606959 76615313 [e6,e40,e150],
  .node 16777183 141009020 [e40,e150],
  .node 33548287 243251780 [e150,⟨233347921,1,0,[6007,19423]⟩],
  .node 49209343 481039257 [],
  .node 233347921 233347921 [],
  .node 49209343 197643672 [],
  .node 33548287 99290639 [e150],
  .node 49209343 124388808 [],
  .node 49209343 89008040 [],
  .node 6681511 23742263 [⟨13520383,9,0,[26407]⟩,e6],
  .node 13520383 28799567 [e6],
  .node 16777183 34767772 [e40],
  .node 33548287 35086623 [],
  .node 16777183 26491792 [],
  .node 9084007 21702660 [e6,⟨18168013,1,0,[9084007]⟩],
  .node 16777183 23421708 [⟨18168013,1,0,[9084007]⟩],
  .node 18168013 25920178 [],
  .node 18168013 22812208 [],
  .node 13520383 23644475 [e6],
  .node 16777183 26339855 [],
  .node 16777183 22141183 [],
  .node 2271001 3755778 [],
  .node 131071 415194 [e21],
  .node 155383 524287 [e0],
  .node 524287 534130 [],
  .node 155383 332271 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k86 : check cfg17 s86 f86 [r86] = true := by decide
private theorem c86 : ¬ Viable cfg17 r86 :=
  close_chunk cfg17 r86 s86 f86 k86
    (closed_nil _)
private def r87 : St := ⟨16381,[43,607,3301,6007,16381],0,⟨1895325689849307486490906917800509440,951650079179726667193163479217944495⟩⟩
private def f87 : List St := [r86]
private def s87 : List Step := [
  .node 16381 131071 [e8,e23,e70,e5],
  .ref,
  .node 26407 199411 [e70,e56,e5],
  .node 52201 258139 [e56,e5],
  .node 63003 524287 [e5,e0],
  .node 131071 1213338 [e0],
  .node 524287 1894426 [e1],
  .node 1048573 2230195 [],
  .node 524287 663545 [],
  .node 131071 428053 [],
  .node 52813 320379 [e5,e77],
  .node 131071 508829 [e77],
  .node 208807 524287 [e0],
  .node 524287 532071 [],
  .node 208807 277331 [],
  .node 131071 282232 [e77],
  .node 208807 237056 [],
  .node 52201 131071 [e5],
  .node 131071 149253 [],
  .node 131071 137444 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k87 : check cfg17 s87 f87 [r87] = true := by decide
private theorem c87 : ¬ Viable cfg17 r87 :=
  close_chunk cfg17 r87 s87 f87 k87
    (closed_cons c86 (closed_nil _))
private def r88 : St := ⟨6007,[43,607,3301,6007],0,⟨14123000808764683358841077760,7092509918723015529962063845⟩⟩
private def f88 : List St := [r87]
private def s88 : List Step := [
  .node 6007 31264 [e4,e8,e23],
  .node 8191 74737 [e2,e8,e23,e70],
  .ref,
  .node 19423 121481 [e23],
  .node 26407 167481 [e56,e5,e21],
  .node 52813 245257 [e5,e21],
  .node 131071 362056 [e21,e10],
  .node 155383 449298 [e10],
  .node 262111 524165 [],
  .node 262111 391947 [],
  .node 155383 286717 [e10],
  .node 262111 295979 [],
  .node 131071 224976 [e21],
  .node 155383 253343 [],
  .node 155383 170806 [],
  .node 26407 104239 [e70,e56],
  .node 52201 104131 [e56],
  .node 52813 131071 [e5],
  .node 131071 138307 [],
  .node 52813 129872 [],
  .node 52201 62835 [],
  .node 19423 39139 [e23],
  .node 26407 46635 [],
  .node 26407 33307 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k88 : check cfg17 s88 f88 [r88] = true := by decide
private theorem c88 : ¬ Viable cfg17 r88 :=
  close_chunk cfg17 r88 s88 f88 k88
    (closed_cons c87 (closed_nil _))
private def r89 : St := ⟨3301,[43,607,751,3301],0,⟨2350699202524081784094720,1180707494377062681864835⟩⟩
private def f89 : List St := [r85,r88]
private def s89 : List Step := [
  .node 3301 18942 [e22,e71,e4],
  .node 5503 33245 [e71,e4,e8,e23],
  .node 10723 107851 [e8,e23],
  .node 23941 210796 [e23,e5,e21],
  .node 256487 2052393 [e0],
  .node 524287 5023768 [e1],
  .node 1048573 9644492 [],
  .node 131071 329795 [e21],
  .node 155383 418653 [],
  .node 155383 239236 [],
  .node 26407 155137 [e56,e5],
  .node 52813 245153 [e5],
  .node 131071 399948 [],
  .node 131071 220335 [],
  .ref,
  .node 19423 42294 [e23],
  .node 26407 52881 [e56],
  .node 52813 52903 [],
  .node 26407 36386 [],
  .ref,
  .node 8191 33304 [e2,e8,e23],
  .node 16381 41803 [e8,e23],
  .node 19423 53267 [e23],
  .node 26407 66727 [e56],
  .node 52813 71432 [],
  .node 26407 48936 [],
  .node 19423 40196 [e23],
  .node 26407 46232 [],
  .node 26407 35631 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k89 : check cfg17 s89 f89 [r89] = true := by decide
private theorem c89 : ¬ Viable cfg17 r89 :=
  close_chunk cfg17 r89 s89 f89 k89
    (closed_cons c85 (closed_cons c88 (closed_nil _)))
private def r90 : St := ⟨1663,[43,127,607,751,1663],0,⟨1184604322531820741591040,594824769206014916674105⟩⟩
private def f90 : List St := [r83,r81,r82]
private def s90 : List Step := [
  .node 6984 80588 [e4,e8,e70],
  .node 47427 569158 [e70,e5,⟨190753,1,0,[127,751]⟩,e77,e10,e0],
  .ref,
  .ref,
  .ref,
  .node 208807 613697 [e10,e0],
  .node 262111 801314 [e24,e0],
  .node 524221 923327 [e0],
  .node 524287 1384952 [e1],
  .node 1048573 1479902 [],
  .node 524287 1135058 [e1],
  .node 1048573 1154095 [],
  .node 524287 801284 [],
  .node 262111 694903 [e24,e0],
  .node 524221 743305 [e0,e72],
  .node 524287 1037483 [e72],
  .node 699007 885281 [],
  .node 699007 699007 [],
  .node 524287 891935 [e72],
  .node 699007 755237 [],
  .node 524287 694884 [],
  .node 19423 131071 [e5],
  .node 131071 137733 [],
  .node 52201 69950 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k90 : check cfg17 s90 f90 [r90] = true := by decide
private theorem c90 : ¬ Viable cfg17 r90 :=
  close_chunk cfg17 r90 s90 f90 k90
    (closed_cons c83 (closed_cons c81 (closed_cons c82 (closed_nil _))))
private def r91 : St := ⟨751,[13,43,127,607,751],0,⟨711901636136911503360,357681761398686059335⟩⟩
private def f91 : List St := [r90,r89]
private def s91 : List Step := [
  .node 1343 13788 [e18,e60,e22,e71,e4],
  .ref,
  .ref,
  .node 5503 18398 [e71,e4],
  .node 6007 26520 [e4,e8],
  .node 8191 47060 [e2,e8],
  .node 16381 61872 [e8],
  .node 19423 84232 [],
  .node 19423 58965 [],
  .node 19423 29186 [],
  .node 8191 28473 [e2,e8],
  .node 16381 33295 [e8],
  .node 19423 38844 [],
  .node 19423 31399 [],
  .node 6007 17896 [e4],
  .node 8191 27479 [e2,e8],
  .node 16381 31786 [e8],
  .node 19423 36673 [],
  .node 19423 29964 [],
  .node 8191 19895 [e2,e8],
  .node 16381 20787 [e8],
  .node 19423 21159 [],
  .node 19423 19992 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k91 : check cfg17 s91 f91 [r91] = true := by decide
private theorem c91 : ¬ Viable cfg17 r91 :=
  close_chunk cfg17 r91 s91 f91 k91
    (closed_cons c90 (closed_cons c89 (closed_nil _)))
private def r92 : St := ⟨607,[13,43,47,127,607],0,⟨946677707628871680,476273983220620585⟩⟩
private def f92 : List St := [r91]
private def s92 : List Step := [
  .node 607 5519 [e90,e58,e73,e18,e60,e22],
  .ref,
  .node 1117 8191 [e73,e4],
  .node 2808 23739 [e4],
  .node 8191 46531 [e2],
  .node 16381 64992 [],
  .node 8191 8725 [],
  .node 1213 8191 [e18,e60,e22,e4],
  .node 1663 15855 [e22,e4],
  .node 5503 22271 [e4],
  .node 8191 36706 [e2],
  .node 16381 45134 [],
  .node 8191 23593 [e2],
  .node 16381 25871 [],
  .node 3301 8611 [e22,e4],
  .node 5503 10609 [e4],
  .node 8191 15902 [],
  .node 8191 11682 [],
  .node 5503 9212 [e4],
  .node 8191 12407 [],
  .node 8191 10124 [],
  .node 1663 8191 [e22,e4],
  .node 5503 8191 [e4],
  .node 8191 9443 [],
  .node 8191 8260 [],
  .node 3301 4975 [],
  .node 5503 5523 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k92 : check cfg17 s92 f92 [r92] = true := by decide
private theorem c92 : ¬ Viable cfg17 r92 :=
  close_chunk cfg17 r92 s92 f92 k92
    (closed_cons c91 (closed_nil _))
private def r93 : St := ⟨103,[19,43,47,103],0,⟨1265091508961280,636358238811295⟩⟩
private def f93 : List St := [r67,r66]
private def s93 : List Step := [
  .node 525 4880 [e47,e90,e12,⟨3571,2,0,[19,47]⟩],
  .ref,
  .ref,
  .node 1452 11959 [⟨3571,2,0,[19,47]⟩,e22,e4],
  .node 3571 15426 [e22,e4],
  .node 5503 28952 [e4],
  .node 9593 93945 [e2],
  .node 23155 203199 [e5],
  .node 131071 315051 [],
  .node 8191 29978 [e2],
  .node 16381 38870 [],
  .node 5503 16419 [e4],
  .node 8191 27385 [e2],
  .node 16381 32883 [],
  .node 8191 18286 [e2],
  .node 16381 18834 [],
  .node 3571 3707 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k93 : check cfg17 s93 f93 [r93] = true := by decide
private theorem c93 : ¬ Viable cfg17 r93 :=
  close_chunk cfg17 r93 s93 f93 k93
    (closed_cons c67 (closed_cons c66 (closed_nil _)))
private def r94 : St := ⟨151,[43,103,127,151],1,⟨512783758298972160,259647700972004345⟩⟩
private def f94 : List St := []
private def s94 : List Step := [
  .node 151 1212 [e27,e79,e55,e126,e155,e12,⟨1031,3,1,[43]⟩],
  .node 303 3303 [e12],
  .node 823 5517 [e149,e22],
  .node 4831 5720 [e22],
  .node 5503 5797 [],
  .node 5503 5521 [],
  .node 257 1832 [e12],
  .node 823 2539 [],
  .node 383 1772 [e12,e76],
  .node 823 2258 [e76],
  .node 1531 2563 [],
  .node 1531 1845 [],
  .node 617 1198 [],
  .node 761 1067 [e12],
  .node 823 1253 [],
  .node 823 1374 [⟨1031,3,1,[43]⟩],
  .node 1031 1031 [],
  .node 1031 1031 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k94 : check cfg17 s94 f94 [r94] = true := by decide
private theorem c94 : ¬ Viable cfg17 r94 :=
  close_chunk cfg17 r94 s94 f94 k94
    (closed_nil _)
private def r95 : St := ⟨103,[19,43,103],1,⟨26356073103360,13539536995985⟩⟩
private def f95 : List St := [r94]
private def s95 : List Step := [
  .node 103 352 [e134,e7,e36,e27,e117,e79],
  .node 113 432 [e7],
  .node 158 1324 [e12],
  .node 823 1658 [],
  .node 127 673 [e36,e27,e117,e79,e55,e47,e126],
  .ref,
  .node 191 1038 [e47,e12],
  .node 607 1252 [e12,e73],
  .node 823 1441 [e73],
  .node 1213 1537 [],
  .node 1213 1263 [],
  .node 823 1111 [],
  .node 227 765 [],
  .node 257 729 [e47],
  .node 607 782 [],
  .node 383 816 [e47],
  .node 607 894 [e12],
  .node 823 920 [],
  .node 607 692 [e126],
  .node 617 617 [],
  .node 617 617 [],
  .node 151 497 [e27,e79,e55],
  .node 191 735 [],
  .node 257 481 [],
  .node 383 551 [],
  .node 191 457 [],
  .node 227 288 [],
  .node 257 268 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k95 : check cfg17 s95 f95 [r95] = true := by decide
private theorem c95 : ¬ Viable cfg17 r95 :=
  close_chunk cfg17 r95 s95 f95 k95
    (closed_cons c94 (closed_nil _))
private def r96 : St := ⟨47,[13,19,43,47],0,⟨12164341432320,6178235328265⟩⟩
private def f96 : List St := [r93,r92]
private def s96 : List Step := [
  .node 85 707 [e19,e7,e36,e47],
  .ref,
  .node 268 2891 [e47,e90,e58,e18],
  .ref,
  .node 751 4701 [e58,e18,e60],
  .node 1117 6491 [e71],
  .node 6007 6671 [],
  .node 1663 6553 [e22,e71],
  .node 5503 6881 [e71],
  .node 6007 7232 [],
  .node 6007 6705 [],
  .node 3301 3944 [],
  .node 1117 3121 [],
  .node 1663 3500 [],
  .node 200 1702 [e90,e58,e18],
  .node 751 2374 [e58,e18],
  .node 1117 2424 [],
  .node 1663 2768 [],
  .node 1117 1374 [],
  .node 1663 1715 [],
  .node 607 749 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k96 : check cfg17 s96 f96 [r96] = true := by decide
private theorem c96 : ¬ Viable cfg17 r96 :=
  close_chunk cfg17 r96 s96 f96 k96
    (closed_cons c93 (closed_cons c92 (closed_nil _)))
private def r97 : St := ⟨23,[11,13,19,23],0,⟨138231152640,70311436195⟩⟩
private def f97 : List St := [r0,r1,r20,r19]
private def s97 : List Step := [
  .node 76 625 [e19,e7,e36,e29,e46,e47],
  .node 294 2562 [e29,e47,e12,e42,e114],
  .ref,
  .ref,
  .node 823 4192 [e42,e114,e67],
  .node 1471 6512 [e67],
  .node 3343 6346 [],
  .node 1747 4491 [],
  .node 3343 3343 [],
  .node 1471 3274 [],
  .node 1747 2022 [],
  .ref,
  .node 154 1293 [e29,e46],
  .node 367 2310 [e46,e41,e18,e59],
  .ref,
  .node 733 3810 [e18,e59],
  .node 1663 5340 [e149],
  .node 4831 5534 [],
  .node 2287 3266 [],
  .node 1663 2654 [],
  .node 2287 2287 [],
  .node 571 1353 [],
  .node 367 794 [e46,e47,e41],
  .node 571 571 [],
  .node 607 886 [e41],
  .node 733 990 [],
  .node 733 818 [],
  .node 571 571 [],
  .node 607 632 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k97 : check cfg17 s97 f97 [r97] = true := by decide
private theorem c97 : ¬ Viable cfg17 r97 :=
  close_chunk cfg17 r97 s97 f97 k97
    (closed_cons c0 (closed_cons c1 (closed_cons c20 (closed_cons c19 (closed_nil _)))))
private def r98 : St := ⟨37,[11,13,37],1,⟨218865991680,113109701705⟩⟩
private def f98 : List St := [r55,r30,r56,r54]
private def s98 : List Step := [
  .node 37 278 [e45,e32,e49,e19,e7,e65,e27,e66],
  .ref,
  .node 126 1049 [e7,e46,e90,⟨1033,1,0,[11,47]⟩],
  .ref,
  .node 571 970 [e90],
  .node 751 1246 [],
  .node 751 1209 [],
  .node 1033 1033 [],
  .ref,
  .node 103 420 [e7,e65,e27,e66,e55],
  .ref,
  .node 131 525 [e153],
  .node 523 527 [],
  .node 191 580 [],
  .node 263 350 [],
  .node 383 435 [],
  .node 127 480 [e65,e27,e66,e100,e55,⟨443,2,1,[37]⟩],
  .node 131 604 [e153],
  .node 523 638 [],
  .node 191 640 [e46],
  .node 571 571 [],
  .node 263 453 [],
  .node 311 416 [],
  .node 383 512 [],
  .node 443 443 [],
  .node 131 284 [],
  .node 191 329 [],
  .node 263 263 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k98 : check cfg17 s98 f98 [r98] = true := by decide
private theorem c98 : ¬ Viable cfg17 r98 :=
  close_chunk cfg17 r98 s98 f98 k98
    (closed_cons c55 (closed_cons c30 (closed_cons c56 (closed_cons c54 (closed_nil _)))))
private def r99 : St := ⟨43,[13,19,43],1,⟨253423779840,131451815495⟩⟩
private def f99 : List St := [r96,r95]
private def s99 : List Step := [
  .node 43 247 [e32,e19,e134,e7,e36,e27,e117],
  .ref,
  .ref,
  .node 113 254 [e7],
  .node 127 509 [],
  .node 127 407 [e36,e27,e117,e79,e100,e55],
  .node 151 558 [e27,e79,e100,e55],
  .node 191 788 [],
  .node 257 570 [],
  .node 311 522 [],
  .node 383 630 [],
  .node 191 518 [],
  .node 227 382 [],
  .node 257 358 [],
  .node 311 331 [],
  .node 383 414 [],
  .node 151 310 [e27,e79],
  .node 191 389 [],
  .node 257 257 [],
  .node 191 274 [],
  .node 227 227 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k99 : check cfg17 s99 f99 [r99] = true := by decide
private theorem c99 : ¬ Viable cfg17 r99 :=
  close_chunk cfg17 r99 s99 f99 k99
    (closed_cons c96 (closed_cons c95 (closed_nil _)))
private def r100 : St := ⟨103,[11,19,103],1,⟨599001661440,314872953395⟩⟩
private def f100 : List St := []
private def s100 : List Step := [
  .node 103 167 [e134,e7,e65,e36],
  .node 113 127 [e7],
  .node 127 275 [],
  .node 127 264 [e65,e36,e27,e117,e66],
  .node 131 264 [e36],
  .node 151 338 [],
  .node 151 320 [e27,e66],
  .node 191 384 [],
  .node 263 263 [],
  .node 191 292 [],
  .node 227 227 [],
  .node 263 263 [],
  .node 131 131 [],
  .node 151 176 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k100 : check cfg17 s100 f100 [r100] = true := by decide
private theorem c100 : ¬ Viable cfg17 r100 :=
  close_chunk cfg17 r100 s100 f100 k100
    (closed_nil _)
private def r101 : St := ⟨2503,[23,43,127,823,2503],0,⟨33152033869480968947352207360,16646139711731458647558304465⟩⟩
private def f101 : List St := []
private def s101 : List Step := [
  .node 8720 104606 [e161,e53,e187],
  .node 19426 167862 [e53,⟨126583,3,0,[15823]⟩,e5],
  .node 652627 5224217 [⟨1685503,11,0,[823]⟩,⟨2562943,7,0,[20023]⟩,⟨5085841,1,0,[127,20023]⟩],
  .node 1685503 8528463 [⟨2562943,7,0,[20023]⟩,⟨5085841,1,0,[127,20023]⟩],
  .node 2562943 14602298 [],
  .node 5085841 7342323 [],
  .node 2562943 7010450 [],
  .node 5085841 5085841 [],
  .node 126583 188335 [e5],
  .node 131071 311249 [],
  .node 131071 246920 [],
  .node 20023 164166 [e187,e5,e139],
  .node 94207 198811 [e5,e139],
  .node 131071 281231 [e139],
  .node 160183 329429 [⟨283111,3,0,[43,823]⟩],
  .node 283111 283111 [],
  .node 160183 211566 [],
  .node 131071 219034 [e139],
  .node 160183 241188 [],
  .node 160183 165193 [],
  .node 94207 107575 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k101 : check cfg17 s101 f101 [r101] = true := by decide
private theorem c101 : ¬ Viable cfg17 r101 :=
  close_chunk cfg17 r101 s101 f101 k101
    (closed_nil _)
private def r102 : St := ⟨2503,[43,103,127,1471,2503],0,⟨59223050795966002779735982080,29752699290348694617932279305⟩⟩
private def f102 : List St := []
private def s102 : List Step := [
  .node 2503 15864 [e22,e4,e11],
  .node 5503 22289 [e4,e11,e53],
  .node 8191 36745 [e11,e2,e53,e80],
  .node 13183 47863 [e2,e53],
  .node 16381 63267 [e53],
  .node 20023 85880 [],
  .node 20023 59769 [],
  .node 16381 45194 [e53,e80],
  .node 20023 55663 [e80],
  .node 26161 56383 [⟨52321,1,0,[26161]⟩],
  .node 52321 57499 [],
  .node 26161 42311 [],
  .node 20023 43380 [e80],
  .node 26161 39938 [],
  .node 26161 31985 [],
  .node 13183 26824 [e53],
  .node 20023 29314 [],
  .node 20023 22938 [],
  .node 8191 23609 [e11,e2,e53],
  .node 13183 27751 [e2,e53],
  .node 16381 32224 [e53],
  .node 20023 36834 [],
  .node 20023 30072 [],
  .node 16381 25894 [e53],
  .node 20023 27943 [e80],
  .node 26161 26161 [],
  .node 20023 24486 [],
  .node 13183 16714 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k102 : check cfg17 s102 f102 [r102] = true := by decide
private theorem c102 : ¬ Viable cfg17 r102 :=
  close_chunk cfg17 r102 s102 f102 k102
    (closed_nil _)
private def r103 : St := ⟨733,[43,103,127,157,733],0,⟨13821744852897480604385280,6945100775931977248384795⟩⟩
private def f103 : List St := []
private def s103 : List Step := [
  .node 1198 12273 [⟨5023,5,0,[157]⟩,e22,e4],
  .node 5023 16242 [e22,e4,e11],
  .node 5503 23042 [e4,e11],
  .node 8191 38473 [e11,e2,e80],
  .node 13183 50837 [e2],
  .node 16381 68570 [],
  .node 16381 47836 [e80],
  .node 26161 45870 [],
  .node 26161 33977 [],
  .node 13183 27923 [],
  .node 8191 24311 [e11,e2],
  .node 13183 28725 [e2],
  .node 16381 33641 [],
  .node 16381 26917 [e80],
  .node 26161 26161 [],
  .node 13183 17242 [],
  .node 5503 15796 [e4,e11],
  .node 8191 23485 [e11,e2],
  .node 13183 27579 [e2],
  .node 16381 31946 [],
  .node 16381 25715 [],
  .node 13183 16620 [],
  .node 8191 17324 [e11,e2],
  .node 13183 18485 [e2],
  .node 16381 19099 [],
  .node 16381 17526 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k103 : check cfg17 s103 f103 [r103] = true := by decide
private theorem c103 : ¬ Viable cfg17 r103 :=
  close_chunk cfg17 r103 s103 f103 k103
    (closed_nil _)
private def r104 : St := ⟨313,[23,43,103,127,313],0,⟨16067512305302277980160,8080771949350431315985⟩⟩
private def f104 : List St := [r101,r102]
private def s104 : List Step := [
  .node 578 6825 [e12,e42,⟨2503,3,0,[313]⟩,e22],
  .node 1944 20200 [⟨2503,3,0,[313]⟩,e22,e4,e161],
  .ref,
  .node 5503 31914 [e4],
  .node 8191 62742 [e2,e174],
  .node 16381 92157 [e174],
  .node 40063 114012 [e187],
  .node 94207 119016 [],
  .node 40063 70753 [],
  .node 8191 32175 [e161,e2],
  .node 15823 32282 [e2],
  .node 16381 40206 [e174],
  .node 40063 40242 [],
  .node 16381 38472 [],
  .node 15823 16276 [],
  .node 1471 9710 [⟨2503,3,0,[313]⟩,e22,e4],
  .ref,
  .node 5503 11791 [e4],
  .node 8191 16528 [e11,e2],
  .node 13183 17412 [e2],
  .node 16381 17691 [],
  .node 16381 16558 [],
  .node 8191 12728 [],
  .node 2503 8191 [e22,e4],
  .node 5503 8452 [e4],
  .node 8191 11311 [],
  .node 8191 9383 [],
  .node 5503 7261 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k104 : check cfg17 s104 f104 [r104] = true := by decide
private theorem c104 : ¬ Viable cfg17 r104 :=
  close_chunk cfg17 r104 s104 f104 k104
    (closed_cons c101 (closed_cons c102 (closed_nil _)))
private def r105 : St := ⟨157,[23,43,103,127,157],0,⟨51170421354465853440,25817162777477416345⟩⟩
private def f105 : List St := [r104,r103]
private def s105 : List Step := [
  .node 202 2148 [e101,e29,e12,e42],
  .ref,
  .node 454 5170 [e41,e12,⟨5023,5,0,[157]⟩],
  .ref,
  .node 1016 10376 [⟨5023,5,0,[157]⟩,e22,e4],
  .node 5023 13077 [e22,e4,e20],
  .node 5503 17153 [e4,e20],
  .node 8191 26036 [e20,e2],
  .node 11743 31936 [e2],
  .node 16381 38131 [],
  .node 16381 29515 [],
  .node 11743 19386 [],
  .node 8191 18674 [e20,e2],
  .node 11743 21173 [e2],
  .node 16381 22844 [],
  .node 16381 19212 [],
  .node 11743 13459 [],
  .node 5503 12787 [e4,e20],
  .node 8191 18182 [e20,e2],
  .node 11743 20422 [e2],
  .node 16381 21765 [],
  .node 16381 18591 [],
  .node 11743 13077 [],
  .node 8191 13897 [e20],
  .node 11743 14565 [],
  .node 5023 5209 [],
  .node 823 2906 [e42],
  .node 1471 3621 [],
  .node 1471 2427 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k105 : check cfg17 s105 f105 [r105] = true := by decide
private theorem c105 : ¬ Viable cfg17 r105 :=
  close_chunk cfg17 r105 s105 f105 k105
    (closed_cons c104 (closed_cons c103 (closed_nil _)))
private def r106 : St := ⟨103,[23,43,79,103],0,⟨2530183017922560,1294807301142355⟩⟩
private def f106 : List St := [r105]
private def s106 : List Step := [
  .node 103 424 [e7,e43,e29],
  .node 127 908 [e43,e29,⟨631,3,0,[79]⟩,e12],
  .ref,
  .node 367 1207 [⟨631,3,0,[79]⟩,e41,e12],
  .node 631 1492 [e41,e12],
  .node 733 1873 [e12],
  .node 823 2426 [],
  .node 823 1823 [],
  .node 733 1440 [e12],
  .node 823 1752 [],
  .node 823 1366 [],
  .node 631 1021 [e12],
  .node 823 1110 [],
  .node 823 933 [],
  .node 157 640 [e101,e29],
  .node 313 859 [e29,e12],
  .node 367 1214 [e41,e12],
  .node 733 1531 [e12],
  .node 823 1995 [],
  .node 823 1443 [],
  .node 823 872 [],
  .node 367 818 [e41],
  .node 733 851 [e12],
  .node 823 866 [],
  .node 367 447 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k106 : check cfg17 s106 f106 [r106] = true := by decide
private theorem c106 : ¬ Viable cfg17 r106 :=
  close_chunk cfg17 r106 s106 f106 k106
    (closed_cons c105 (closed_nil _))
private def r107 : St := ⟨43,[5,13,23,43],0,⟨304108535808,159125881915⟩⟩
private def f107 : List St := [r106]
private def s107 : List Step := [
  .node 43 194 [e91,e19,e7],
  .node 79 280 [e19,e7,e43],
  .ref,
  .node 127 483 [e43,e29],
  .node 157 698 [e101,e29],
  .node 313 898 [e29],
  .node 367 1189 [e41,e58],
  .node 733 1409 [e58],
  .node 1117 1117 [],
  .node 1117 1117 [],
  .node 367 862 [e41],
  .node 733 902 [],
  .node 367 525 [],
  .node 157 361 [e101],
  .node 313 380 [e29],
  .node 367 387 [],
  .node 103 254 [e7,⟨229,1,0,[5,23]⟩],
  .node 127 424 [⟨229,1,0,[5,23]⟩,e29],
  .node 229 404 [],
  .node 367 441 [],
  .node 229 229 [],
  .node 127 300 [⟨229,1,0,[5,23]⟩],
  .node 229 240 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k107 : check cfg17 s107 f107 [r107] = true := by decide
private theorem c107 : ¬ Viable cfg17 r107 :=
  close_chunk cfg17 r107 s107 f107 k107
    (closed_cons c106 (closed_nil _))
private def r108 : St := ⟨19,[11,13,19],1,⟨5759631360,3057018965⟩⟩
private def f108 : List St := [r97,r98,r99,r100]
private def s108 : List Step := [
  .node 19 144 [e44,e88,e45,e32,e19,e134,e7,e65],
  .ref,
  .ref,
  .ref,
  .node 47 233 [e19,e7,e36],
  .node 103 324 [e7,e36],
  .node 127 595 [e36],
  .node 151 981 [e90,e12],
  .node 751 1063 [e12],
  .node 823 1178 [],
  .node 823 1031 [],
  .node 151 443 [],
  .node 127 378 [e36],
  .node 151 503 [],
  .node 151 285 [],
  .ref,
  .node 113 127 [e7],
  .node 127 182 [],
  .node 127 202 [e65,e36,e27],
  .node 131 164 [e36],
  .node 151 180 [],
  .node 151 227 [e27],
  .node 191 251 [],
  .node 191 206 [],
  .node 131 131 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k108 : check cfg17 s108 f108 [r108] = true := by decide
private theorem c108 : ¬ Viable cfg17 r108 :=
  close_chunk cfg17 r108 s108 f108 k108
    (closed_cons c97 (closed_cons c98 (closed_cons c99 (closed_cons c100 (closed_nil _)))))
private def r109 : St := ⟨43,[5,13,43],1,⟨12671188992,6918516605⟩⟩
private def f109 : List St := []
private def s109 : List Step := [
  .node 43 117 [e32,⟨59,2,1,[5]⟩,e91,e19],
  .node 47 127 [e91,e19,e7],
  .node 79 159 [e19,e7,e43],
  .node 103 196 [e7,e43],
  .node 127 307 [e43],
  .node 157 382 [e101],
  .node 313 404 [],
  .node 157 217 [],
  .node 127 233 [e43],
  .node 157 271 [],
  .node 157 160 [],
  .node 103 138 [e7],
  .node 127 215 [],
  .node 127 170 [],
  .node 59 117 [e19],
  .node 103 126 [],
  .node 79 127 [e19,e7],
  .node 103 127 [e7],
  .node 127 167 [e43],
  .node 157 172 [],
  .node 127 140 [],
  .node 103 123 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k109 : check cfg17 s109 f109 [r109] = true := by decide
private theorem c109 : ¬ Viable cfg17 r109 :=
  close_chunk cfg17 r109 s109 f109 k109
    (closed_nil _)
private def r110 : St := ⟨23,[5,11,13,23],0,⟨6911557632,3700601905⟩⟩
private def f110 : List St := [r107]
private def s110 : List Step := [
  .node 23 127 [e45,e91,e19,e132,e7],
  .ref,
  .node 79 154 [e19,e7],
  .node 103 187 [e7,e43],
  .node 127 294 [e43],
  .node 157 361 [e101],
  .node 313 376 [e29],
  .node 367 379 [],
  .node 157 206 [],
  .node 127 223 [e43],
  .node 157 258 [],
  .node 103 134 [e132,e7],
  .node 109 127 [e7],
  .node 127 189 [],
  .node 127 206 [],
  .node 109 127 [e7],
  .node 127 133 [],
  .node 127 165 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k110 : check cfg17 s110 f110 [r110] = true := by decide
private theorem c110 : ¬ Viable cfg17 r110 :=
  close_chunk cfg17 r110 s110 f110 k110
    (closed_cons c107 (closed_nil _))
private def r111 : St := ⟨37,[7,11,37],1,⟨15633285120,8700746285⟩⟩
private def f111 : List St := []
private def s111 : List Step := [
  .node 37 91 [e123,e45,e32,e49,e129],
  .node 41 95 [e45,e49],
  .node 43 127 [e49,e7],
  .node 73 141 [e7],
  .node 127 227 [⟨163,2,0,[41]⟩],
  .node 163 273 [],
  .node 127 150 [],
  .node 73 112 [],
  .node 43 124 [e32,e49,e129],
  .node 47 136 [e49,e7],
  .node 73 177 [e7],
  .node 127 268 [e116],
  .node 223 282 [],
  .node 127 186 [],
  .node 73 127 [e129,e7],
  .node 83 127 [e7],
  .node 127 151 [],
  .node 127 158 [],
  .node 83 100 [],
  .node 47 121 [e49],
  .node 73 127 [e7],
  .node 127 152 [],
  .node 73 100 [e129],
  .node 83 83 [],
  .node 83 83 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k111 : check cfg17 s111 f111 [r111] = true := by decide
private theorem c111 : ¬ Viable cfg17 r111 :=
  close_chunk cfg17 r111 s111 f111 k111
    (closed_nil _)
private def r112 : St := ⟨19,[7,11,19],1,⟨411402240,235155305⟩⟩
private def f112 : List St := [r111]
private def s112 : List Step := [
  .node 19 70 [e44,e88,e123,e45,e32],
  .node 23 112 [e88,e45],
  .node 37 132 [e45,e49,e7],
  .node 43 214 [e49,e7],
  .node 73 338 [e7,e116],
  .node 127 633 [e116,e29,⟨601,1,0,[7,43]⟩],
  .node 223 884 [e29],
  .node 367 1164 [e41],
  .node 733 1364 [],
  .node 367 765 [⟨601,1,0,[7,43]⟩,e41],
  .node 601 601 [],
  .node 733 773 [],
  .node 601 601 [],
  .node 223 409 [e29],
  .node 367 434 [],
  .node 127 340 [e116],
  .node 223 391 [e29],
  .node 367 400 [],
  .node 73 171 [e7],
  .node 127 257 [e116],
  .node 223 268 [],
  .node 127 179 [],
  .node 43 127 [e7],
  .node 127 166 [e36],
  .node 151 171 [],
  .ref,
  .node 41 61 [e45],
  .node 43 90 [],
  .node 43 88 [e32,e129],
  .node 47 114 [],
  .node 83 83 [],
  .node 47 84 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k112 : check cfg17 s112 f112 [r112] = true := by decide
private theorem c112 : ¬ Viable cfg17 r112 :=
  close_chunk cfg17 r112 s112 f112 k112
    (closed_cons c111 (closed_nil _))
private def r113 : St := ⟨23,[13,19,23],1,⟨11519262720,6391948745⟩⟩
private def f113 : List St := []
private def s113 : List Step := [
  .node 23 95 [e88,e32],
  .node 37 127 [e32,e49,e19,e7],
  .node 47 153 [e49,e19,e7],
  .node 73 207 [e19,e7],
  .node 103 277 [e7],
  .node 127 477 [e29],
  .node 367 515 [],
  .node 127 326 [],
  .node 103 183 [e7],
  .node 127 289 [],
  .node 127 220 [],
  .node 73 131 [e19,e7],
  .node 103 149 [e7,e113],
  .node 127 234 [e113,e27],
  .node 137 204 [],
  .node 191 253 [],
  .node 137 137 [],
  .node 127 182 [e113],
  .node 137 137 [],
  .node 103 127 [e7],
  .node 127 158 [e113],
  .node 137 137 [],
  .node 127 139 [e113],
  .node 137 137 [],
  .node 47 126 [e19],
  .node 103 127 [e7],
  .node 127 137 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k113 : check cfg17 s113 f113 [r113] = true := by decide
private theorem c113 : ¬ Viable cfg17 r113 :=
  close_chunk cfg17 r113 s113 f113 k113
    (closed_nil _)
private def r114 : St := ⟨11,[5,7,11],1,⟨20570112,12376595⟩⟩
private def f114 : List St := [r108,r110,r109,r112]
private def s114 : List Step := [
  .node 11 48 [e135,e115,e44,e97,e123,e45,e32],
  .node 13 88 [e115,e44,e97,e45,e32,⟨59,2,1,[5]⟩,e91],
  .ref,
  .ref,
  .node 29 105 [e45,e19],
  .node 43 127 [e19,e7],
  .node 103 131 [e7],
  .node 127 246 [],
  .node 127 176 [],
  .node 103 106 [],
  .ref,
  .node 47 114 [e91,e19,e132],
  .node 79 127 [e19,e7],
  .node 103 127 [e7],
  .node 127 158 [e43],
  .node 157 159 [],
  .node 127 134 [],
  .node 103 119 [e132],
  .node 109 109 [],
  .node 109 109 [],
  .node 59 70 [],
  .node 79 91 [],
  .ref,
  .node 23 65 [e45],
  .node 43 79 [e91],
  .node 79 79 [],
  .node 29 41 [],
  .node 41 41 [],
  .node 43 50 [e32],
  .node 47 52 [],
  .node 47 49 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k114 : check cfg17 s114 f114 [r114] = true := by decide
private theorem c114 : ¬ Viable cfg17 r114 :=
  close_chunk cfg17 r114 s114 f114 k114
    (closed_cons c108 (closed_cons c110 (closed_cons c109 (closed_cons c112 (closed_nil _)))))
private def r115 : St := ⟨7,[5,7],2,⟨1714176,1125145⟩⟩
private def f115 : List St := [r114,r113]
private def s115 : List Step := [
  .node 7 31 [e133,e135,e115,e44,e97],
  .ref,
  .node 13 44 [e115,e44,e97],
  .node 19 63 [e44,e88,e32],
  .ref,
  .node 37 80 [e32,⟨71,3,2,[]⟩,e49],
  .node 47 101 [e49],
  .node 73 116 [e19],
  .node 103 124 [],
  .node 71 71 [],
  .node 73 82 [],
  .node 47 71 [],
  .node 23 59 [e97,e32,⟨59,2,1,[5]⟩],
  .node 29 59 [],
  .node 47 64 [],
  .node 59 59 [],
  .node 29 36 [],
  .node 19 39 [e44,e88],
  .node 23 50 [e88,e123,e32],
  .node 37 57 [e123,e32],
  .node 41 41 [],
  .node 47 65 [],
  .node 41 41 [],
  .node 47 51 [],
  .node 37 40 [],
  .node 23 36 [e97],
  .node 29 31 [],
  .node 29 31 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k115 : check cfg17 s115 f115 [r115] = true := by decide
private theorem c115 : ¬ Viable cfg17 r115 :=
  close_chunk cfg17 r115 s115 f115 k115
    (closed_cons c114 (closed_cons c113 (closed_nil _)))
private def r116 : St := ⟨3,[],3,⟨35712,32147⟩⟩
private def f116 : List St := [r115]
private def s116 : List Step := [
  .node 3 11 [⟨5,1,1,[]⟩,⟨7,3,0,[]⟩,e133],
  .node 5 18 [⟨7,3,0,[]⟩,e133],
  .ref,
  .node 11 25 [e115,e44],
  .node 19 31 [e44],
  .node 23 31 [],
  .node 23 27 [],
  .node 7 21 [e133,e135],
  .node 11 28 [e135,e44],
  .node 13 31 [e44],
  .node 23 32 [],
  .node 23 30 [],
  .node 13 27 [e44],
  .node 23 28 [],
  .node 11 12 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k116 : check cfg17 s116 f116 [r116] = true := by decide
private theorem c116 : ¬ Viable cfg17 r116 :=
  close_chunk cfg17 r116 s116 f116 k116
    (closed_cons c115 (closed_nil _))
theorem root_closed : ¬ Viable cfg17 (init cfg17) := c116
end CertV2
namespace CertV3
open Core243Large Core243Preorder
private def e0 : Edge := ⟨4194271,5,0,[131071]⟩
private def e1 : Edge := ⟨1048573,1,0,[524287]⟩
private def e2 : Edge := ⟨524287,19,0,[]⟩
private def e3 : Edge := ⟨16381,1,0,[8191]⟩
private def e4 : Edge := ⟨131071,17,0,[]⟩
private def e5 : Edge := ⟨16777183,5,0,[524287]⟩
private def e6 : Edge := ⟨3405823,11,0,[1663]⟩
private def e7 : Edge := ⟨8191,13,0,[]⟩
private def e8 : Edge := ⟨33554167,3,0,[4194271]⟩
private def e9 : Edge := ⟨2096893,1,0,[1048447]⟩
private def e10 : Edge := ⟨13183,7,0,[103]⟩
private def e11 : Edge := ⟨1048447,7,0,[8191]⟩
private def e12 : Edge := ⟨9621943,3,0,[1202743]⟩
private def e13 : Edge := ⟨2147483647,31,0,[]⟩
private def e14 : Edge := ⟨262111,5,0,[8191]⟩
private def e15 : Edge := ⟨67108351,9,0,[131071]⟩
private def e16 : Edge := ⟨38273023,19,0,[73]⟩
private def e17 : Edge := ⟨11743,5,0,[367]⟩
private def e18 : Edge := ⟨1202743,3,0,[150343]⟩
private def e19 : Edge := ⟨823,3,0,[103]⟩
private def e20 : Edge := ⟨54493183,15,0,[1663]⟩
private def e21 : Edge := ⟨127,7,0,[]⟩
private def e22 : Edge := ⟨6267367,3,0,[783421]⟩
private def e23 : Edge := ⟨24481,1,0,[12241]⟩
private def e24 : Edge := ⟨26161,1,0,[103,127]⟩
private def e25 : Edge := ⟨1663,7,0,[13]⟩
private def e26 : Edge := ⟨524221,1,0,[262111]⟩
private def e27 : Edge := ⟨1572607,8,0,[6143]⟩
private def e28 : Edge := ⟨1566847,7,0,[12241]⟩
private def e29 : Edge := ⟨18541,1,0,[73,127]⟩
private def e30 : Edge := ⟨191,6,1,[]⟩
private def e31 : Edge := ⟨9343,7,0,[73]⟩
private def e32 : Edge := ⟨12241,1,0,[6121]⟩
private def e33 : Edge := ⟨751,4,0,[47]⟩
private def e34 : Edge := ⟨1471,6,0,[23]⟩
private def e35 : Edge := ⟨33548287,11,0,[16381]⟩
private def e36 : Edge := ⟨384303103,19,0,[733]⟩
private def e37 : Edge := ⟨367,4,0,[23]⟩
private def e38 : Edge := ⟨103,3,0,[13]⟩
private def e39 : Edge := ⟨149503,11,0,[73]⟩
private def e40 : Edge := ⟨783421,1,0,[391711]⟩
private def e41 : Edge := ⟨1568767,12,0,[383]⟩
private def e42 : Edge := ⟨786271,5,0,[24571]⟩
private def e43 : Edge := ⟨9187960021,1,0,[733,6267367]⟩
private def e44 : Edge := ⟨151,3,0,[19]⟩
private def e45 : Edge := ⟨19423,5,0,[607]⟩
private def e46 : Edge := ⟨4811263,9,0,[9397]⟩
private def e47 : Edge := ⟨49209343,13,0,[6007]⟩
private def e48 : Edge := ⟨6007,3,0,[751]⟩
private def e49 : Edge := ⟨733,1,0,[367]⟩
private def e50 : Edge := ⟨9771007,11,0,[13,367]⟩
private def e51 : Edge := ⟨1127311,4,0,[70457]⟩
private def e52 : Edge := ⟨383,7,1,[]⟩
private def e53 : Edge := ⟨54001663,19,0,[103]⟩
private def e54 : Edge := ⟨5978143,5,0,[127,1471]⟩
private def e55 : Edge := ⟨1213,1,0,[607]⟩
private def e56 : Edge := ⟨2496468991,11,0,[733,1663]⟩
private def e57 : Edge := ⟨786431,18,1,[]⟩
private def e58 : Edge := ⟨851863,3,0,[13,8191]⟩
private def e59 : Edge := ⟨12050431,13,0,[1471]⟩
private def e60 : Edge := ⟨14349463,3,0,[73,24571]⟩
private def e61 : Edge := ⟨24100861,1,0,[12050431]⟩
private def e62 : Edge := ⟨2474881,1,0,[1237441]⟩
private def e63 : Edge := ⟨25161727,12,0,[6143]⟩
private def e64 : Edge := ⟨30367,5,0,[13,73]⟩
private def e65 : Edge := ⟨52321,1,0,[26161]⟩
private def e66 : Edge := ⟨53995063,3,0,[6749383]⟩
private def e67 : Edge := ⟨71781223,3,0,[733,12241]⟩
private def e68 : Edge := ⟨9397,1,0,[37,127]⟩
private def e69 : Edge := ⟨1531,2,0,[383]⟩
private def e70 : Edge := ⟨2147477503,11,0,[1048573]⟩
private def e71 : Edge := ⟨3348481,1,0,[127,13183]⟩
private def e72 : Edge := ⟨1237441,1,0,[103,6007]⟩
private def e73 : Edge := ⟨37591,3,0,[37,127]⟩
private def e74 : Edge := ⟨47,4,1,[]⟩
private def e75 : Edge := ⟨9661,1,0,[4831]⟩
private def e76 : Edge := ⟨9770623,7,0,[76333]⟩
private def e77 : Edge := ⟨100646911,14,0,[6143]⟩
private def e78 : Edge := ⟨110202151,3,0,[733,18793]⟩
private def e79 : Edge := ⟨15241,1,0,[7621]⟩
private def e80 : Edge := ⟨38167,3,0,[13,367]⟩
private def e81 : Edge := ⟨393143,3,1,[16381]⟩
private def e82 : Edge := ⟨607,5,0,[19]⟩
private def e83 : Edge := ⟨73,1,0,[37]⟩
private def e84 : Edge := ⟨152671,5,0,[13,367]⟩
private def e85 : Edge := ⟨18793,1,0,[9397]⟩
private def e86 : Edge := ⟨3061,1,0,[1531]⟩
private def e87 : Edge := ⟨3301,1,0,[13,127]⟩
private def e88 : Edge := ⟨391711,5,0,[12241]⟩
private def e89 : Edge := ⟨50138623,9,0,[97927]⟩
private def e90 : Edge := ⟨536866807,3,0,[67108351]⟩
private def e91 : Edge := ⟨563663,4,1,[11743]⟩
private def e92 : Edge := ⟨97927,3,0,[12241]⟩
private def e93 : Edge := ⟨100278271,13,0,[12241]⟩
private def e94 : Edge := ⟨1212103,3,0,[103,1471]⟩
private def e95 : Edge := ⟨612223,7,0,[4783]⟩
private def e96 : Edge := ⟨887,3,1,[37]⟩
private def e97 : Edge := ⟨14105768437,1,0,[733,9621943]⟩
private def e98 : Edge := ⟨155383,3,0,[19423]⟩
private def e99 : Edge := ⟨19799071,5,0,[103,6007]⟩
private def e100 : Edge := ⟨23,3,1,[]⟩
private def e101 : Edge := ⟨24097921,1,0,[1471,8191]⟩
private def e102 : Edge := ⟨306151423,15,0,[9343]⟩
private def e103 : Edge := ⟨3847,3,0,[13,37]⟩
private def e104 : Edge := ⟨60733,1,0,[30367]⟩
private def e105 : Edge := ⟨6121,1,0,[3061]⟩
private def e106 : Edge := ⟨896927,5,1,[9343]⟩
private def e107 : Edge := ⟨109051903,23,0,[13]⟩
private def e108 : Edge := ⟨150343,3,0,[18793]⟩
private def e109 : Edge := ⟨210943,11,0,[103]⟩
private def e110 : Edge := ⟨2143,5,0,[67]⟩
private def e111 : Edge := ⟨281,1,1,[47]⟩
private def e112 : Edge := ⟨443,2,1,[37]⟩
private def e113 : Edge := ⟨70457,1,1,[11743]⟩
private def e114 : Edge := ⟨770047,14,0,[47]⟩
private def e115 : Edge := ⟨1073733343,5,0,[33554167]⟩
private def e116 : Edge := ⟨1127263,5,0,[35227]⟩
private def e117 : Edge := ⟨113,1,1,[19]⟩
private def e118 : Edge := ⟨13393927,3,0,[127,13183]⟩
private def e119 : Edge := ⟨13631383,3,0,[13,131071]⟩
private def e120 : Edge := ⟨137,1,1,[23]⟩
private def e121 : Edge := ⟨1743768583,3,0,[1663,131071]⟩
private def e122 : Edge := ⟨2161,1,0,[23,47]⟩
private def e123 : Edge := ⟨271,4,0,[17]⟩
private def e124 : Edge := ⟨311,3,1,[13]⟩
private def e125 : Edge := ⟨315495391,5,0,[9859231]⟩
private def e126 : Edge := ⟨37,1,0,[19]⟩
private def e127 : Edge := ⟨75181,1,0,[37591]⟩
private def e128 : Edge := ⟨8588877823,13,0,[1048447]⟩
private def e129 : Edge := ⟨9859231,5,0,[308101]⟩
private def e130 : Edge := ⟨1523,2,1,[127]⟩
private def e131 : Edge := ⟨17,1,2,[]⟩
private def e132 : Edge := ⟨19,2,0,[5]⟩
private def e133 : Edge := ⟨200555743,5,0,[6267367]⟩
private def e134 : Edge := ⟨24571,2,0,[6143]⟩
private def e135 : Edge := ⟨2478403,2,0,[47,13183]⟩
private def e136 : Edge := ⟨28031,7,1,[73]⟩
private def e137 : Edge := ⟨3079627,2,0,[47,16381]⟩
private def e138 : Edge := ⟨35227,2,0,[8807]⟩
private def e139 : Edge := ⟨3663763,2,0,[13,70457]⟩
private def e140 : Edge := ⟨388111,4,0,[127,191]⟩
private def e141 : Edge := ⟨41,1,1,[7]⟩
private def e142 : Edge := ⟨4831,5,0,[151]⟩
private def e143 : Edge := ⟨60727,3,0,[7591]⟩
private def e144 : Edge := ⟨761,1,1,[127]⟩
private def e145 : Edge := ⟨7621,1,0,[37,103]⟩
private def e146 : Edge := ⟨76333,1,0,[38167]⟩
private def e147 : Edge := ⟨98047,8,0,[383]⟩
private def e148 : Edge := ⟨1103,4,1,[23]⟩
private def e149 : Edge := ⟨1236727,3,0,[154591]⟩
private def e150 : Edge := ⟨1270531,2,0,[191,1663]⟩
private def e151 : Edge := ⟨154591,5,0,[4831]⟩
private def e152 : Edge := ⟨157,1,0,[79]⟩
private def e153 : Edge := ⟨1604445943,3,0,[200555743]⟩
private def e154 : Edge := ⟨1747,2,0,[19,23]⟩
private def e155 : Edge := ⟨243871,5,0,[7621]⟩
private def e156 : Edge := ⟨29,1,1,[5]⟩
private def e157 : Edge := ⟨3571,2,0,[19,47]⟩
private def e158 : Edge := ⟨67,2,0,[17]⟩
private def e159 : Edge := ⟨78691,2,0,[103,191]⟩
private def e160 : Edge := ⟨79,4,0,[5]⟩
private def e161 : Edge := ⟨108973063,3,0,[1663,8191]⟩
private def e162 : Edge := ⟨121453,1,0,[60727]⟩
private def e163 : Edge := ⟨12534271,9,0,[24481]⟩
private def e164 : Edge := ⟨15548311,3,0,[13,149503]⟩
private def e165 : Edge := ⟨1685503,11,0,[823]⟩
private def e166 : Edge := ⟨1689607,3,0,[127,1663]⟩
private def e167 : Edge := ⟨1755763231,5,0,[367,149503]⟩
private def e168 : Edge := ⟨216967,3,0,[37,733]⟩
private def e169 : Edge := ⟨242911,5,0,[7591]⟩
private def e170 : Edge := ⟨25100287,16,0,[383]⟩
private def e171 : Edge := ⟨308101,1,0,[127,1213]⟩
private def e172 : Edge := ⟨44578021,1,0,[367,60733]⟩
private def e173 : Edge := ⟨57251,2,1,[13,367]⟩
private def e174 : Edge := ⟨74167,3,0,[73,127]⟩
private def e175 : Edge := ⟨7591,3,0,[13,73]⟩
private def e176 : Edge := ⟨9018487,3,0,[1127311]⟩
private def e177 : Edge := ⟨9931,2,0,[13,191]⟩
private def r0 : St := ⟨127,[17,19,103,127],0,⟨870382958165360640,441916948011954415⟩⟩
private def f0 : List St := []
private def s0 : List Step := [
  .node 127 729 [e44,e123,e82],
  .node 215 1832 [e123,e19,⟨1087,6,0,[17]⟩],
  .node 1057 8638 [e142,e7],
  .node 4831 11125 [e7,e75],
  .node 8191 16750 [e75,e10,e3],
  .node 9661 20263 [e10,e3],
  .node 13183 23405 [e3],
  .node 16381 27067 [],
  .node 16381 21539 [],
  .node 13183 17965 [e3],
  .node 16381 18564 [],
  .node 16381 16845 [],
  .node 9661 11717 [],
  .node 8191 11732 [],
  .node 823 2539 [⟨1087,6,0,[17]⟩],
  .node 1087 3585 [],
  .node 1087 2321 [],
  .node 271 1098 [⟨541,1,0,[271]⟩,e82,e19],
  .node 541 1471 [e82,e19],
  .node 607 2110 [e19,e55],
  .node 823 3106 [e55],
  .node 1213 4567 [⟨4327,3,0,[541]⟩],
  .node 4327 4654 [],
  .node 1213 2697 [],
  .node 823 1895 [],
  .node 607 1419 [e19,e55],
  .node 823 1809 [e55],
  .node 1213 2163 [],
  .node 1213 1504 [],
  .node 823 1236 [],
  .node 607 782 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k0 : check cfg257 s0 f0 [r0] = true := by decide
private theorem c0 : ¬ Viable cfg257 r0 :=
  close_chunk cfg257 r0 s0 f0 k0
    (closed_nil _)
private def r1 : St := ⟨67,[13,19,67],0,⟨4446066793512960,2263468811008405⟩⟩
private def f1 : List St := []
private def s1 : List Step := [
  .node 71 439 [e38,e21,e44],
  .node 234 1502 [e82,e19],
  .node 607 2555 [e19,e55,e110],
  .node 823 5293 [e55,e110],
  .node 1745 10838 [e110,e7],
  .node 9420 68907 [],
  .node 8191 18539 [e3],
  .node 16381 19390 [],
  .node 2143 8191 [e7],
  .node 8191 8995 [],
  .node 1213 3937 [e110],
  .node 2143 5675 [],
  .node 2143 2827 [],
  .node 823 2158 [e110],
  .node 2143 2166 [],
  .node 164 1376 [e82],
  .node 607 1920 [e55,e25,⟨1741,1,0,[13,67]⟩],
  .node 1213 2383 [e25,⟨1741,1,0,[13,67]⟩,e110],
  .node 1663 2803 [e110],
  .node 2143 3315 [],
  .node 1741 1741 [],
  .node 2143 2490 [],
  .node 1663 2024 [],
  .node 1741 1741 [],
  .node 151 850 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k1 : check cfg257 s1 f1 [r1] = true := by decide
private theorem c1 : ¬ Viable cfg257 r1 :=
  close_chunk cfg257 r1 s1 f1 k1
    (closed_nil _)
private def r2 : St := ⟨19,[13,17,19],0,⟨65383335198720,33783116582215⟩⟩
private def f2 : List St := [r1,r0]
private def s2 : List Step := [
  .node 34 210 [e126,e158,e38,e21,e44],
  .node 483 3328 [⟨883,2,0,[13,17]⟩,⟨1087,6,0,[17]⟩,e25],
  .node 1070 5963 [],
  .node 1087 6794 [e25,e103],
  .node 1833 11403 [e7],
  .node 8191 19798 [e3],
  .node 16381 21278 [],
  .node 3847 5506 [],
  .node 1663 4993 [],
  .ref,
  .node 103 318 [e21,e44,e123],
  .ref,
  .node 151 491 [e123],
  .node 271 703 [⟨541,1,0,[271]⟩],
  .node 541 828 [e19],
  .node 823 834 [],
  .node 271 349 [],
  .node 127 387 [e44,e123],
  .node 151 570 [e123],
  .node 271 773 [⟨541,1,0,[271]⟩],
  .node 541 902 [],
  .node 271 452 [],
  .node 151 262 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k2 : check cfg257 s2 f2 [r2] = true := by decide
private theorem c2 : ¬ Viable cfg257 r2 :=
  close_chunk cfg257 r2 s2 f2 k2
    (closed_cons c1 (closed_cons c0 (closed_nil _)))
private def r3 : St := ⟨2096893,[13,73,367,131071,524287,786271,2096893],0,⟨13253379255543882412758633327575962543740316803981464190320640,6653961128414598503112176637218114928001442195772483413555645⟩⟩
private def f3 : List St := []
private def s3 : List Step := [
  .node 5672811 79843468 [e50,e119,e5,e16,e15],
  .node 13525240 164384704 [e5,e16,e15],
  .node 69778433 895874564 [⟨459182263,3,0,[73,786271]⟩],
  .node 459182263 885037657 [],
  .node 38273023 256019505 [e15],
  .node 67108351 375350086 [],
  .node 67108351 206546784 [],
  .node 13631383 117666717 [e5,e16],
  .node 23086934 283164466 [e16],
  .node 58185277 738455411 [⟨577122913,1,0,[367,786271]⟩],
  .node 577122913 625749504 [],
  .node 38273023 158196778 [],
  .node 16777183 120962525 [e16,e15,e107],
  .node 38273023 156232110 [e15,e107],
  .node 67108351 187393792 [e107],
  .node 109051903 212882612 [],
  .node 109051903 168372917 [],
  .node 67108351 138837859 [e107],
  .node 109051903 145459556 [],
  .node 109051903 123205267 [],
  .node 38273023 93824334 [e15],
  .node 67108351 100492017 [],
  .node 67108351 82451257 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k3 : check cfg257 s3 f3 [r3] = true := by decide
private theorem c3 : ¬ Viable cfg257 r3 :=
  close_chunk cfg257 r3 s3 f3 k3
    (closed_nil _)
private def r4 : St := ⟨1048447,[13,73,367,131071,524287,786271,1048447],0,⟨6320481271606424746677053455051119676884151895127490560,3173247813986979070039423393190837552512904662170403265⟩⟩
private def f4 : List St := [r3]
private def s4 : List Step := [
  .node 1530981 21464523 [e9,e0,e50,e119,e5],
  .ref,
  .node 4194271 33831248 [e50,e5,e8],
  .node 9771007 38526365 [e5,e8,e16],
  .node 16777183 47643578 [e8,e16],
  .node 33554167 52011510 [e16],
  .node 38273023 57139182 [],
  .node 38273023 50096656 [],
  .node 33554167 39703038 [e16],
  .node 38273023 40077396 [],
  .node 38273023 38577437 [],
  .node 16777183 39524147 [e8,e16],
  .node 33554167 40731991 [e16],
  .node 38273023 41262194 [],
  .node 38273023 39740664 [],
  .node 33554167 33877874 [],
  .node 9771007 21822330 [e5],
  .node 16777183 23218776 [],
  .node 13631383 19781659 [e5],
  .node 16777183 20708797 [],
  .node 16777183 22512825 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k4 : check cfg257 s4 f4 [r4] = true := by decide
private theorem c4 : ¬ Viable cfg257 r4 :=
  close_chunk cfg257 r4 s4 f4 k4
    (closed_cons c3 (closed_nil _))
private def r5 : St := ⟨1048447,[13,73,367,24571,131071,524287,1048447],0,⟨8038542987167830911792679193779149806789701140480,4035819474439447811300967978204509071952170005215⟩⟩
private def f5 : List St := []
private def s5 : List Step := [
  .node 1048447 7276263 [e1,e9,e0],
  .node 1048573 14427222 [e9,e0,e50,e119,e60],
  .node 2096893 28369265 [e0,e50,e119,e60],
  .node 4194271 54886595 [e50,e60,e8,e16],
  .node 9771007 78571160 [e60,e8,e16],
  .node 14349463 120425666 [e8],
  .node 33554167 187842039 [],
  .node 33554167 97620312 [e16],
  .node 38273023 123970563 [],
  .node 38273023 94786932 [],
  .node 14349463 64731075 [e8],
  .node 33554167 77130830 [],
  .node 33554167 61391666 [e16],
  .node 38273023 69359070 [],
  .node 38273023 59167146 [],
  .node 9771007 30678907 [e60],
  .node 14349463 31108146 [],
  .node 13631383 28562473 [e60],
  .node 14349463 28494732 [],
  .node 14349463 28239511 [],
  .node 4194271 19126536 [e50,e60],
  .node 9771007 18965250 [e60],
  .node 14349463 15467820 [],
  .node 14349463 16875094 [],
  .node 9771007 13059935 [],
  .node 13631383 13631383 [],
  .node 14349463 14349463 [],
  .node 2096893 9674064 [e0],
  .node 4194271 11582232 [e50],
  .node 9771007 9959556 [],
  .node 4194271 8291739 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k5 : check cfg257 s5 f5 [r5] = true := by decide
private theorem c5 : ¬ Viable cfg257 r5 :=
  close_chunk cfg257 r5 s5 f5 k5
    (closed_nil _)
private def r6 : St := ⟨786271,[13,73,367,8191,131071,524287,786271],0,⟨6028416546749504740985774645047841835631478046720,3026617286316789565938405463691381207169179426495⟩⟩
private def f6 : List St := [r4]
private def s6 : List Step := [
  .node 786271 8717146 [e58,e11,e1,e0],
  .node 2309097 27769213 [e0,e5],
  .node 5137448 61947375 [e5,e8,e16],
  .node 16777183 89480088 [e8,e16],
  .node 33554167 115046676 [e16],
  .node 38273023 153496993 [],
  .node 38273023 111131707 [],
  .node 33554167 73210796 [e16],
  .node 38273023 87093986 [],
  .node 38273023 70693020 [],
  .node 16777183 31956670 [],
  .ref,
  .node 1530713 21460752 [e0,e50,e119],
  .node 4194271 33821881 [e50,e8],
  .node 9771007 38512194 [e8,e16],
  .node 33554167 39684980 [e16],
  .node 38273023 40054398 [],
  .node 38273023 38560388 [],
  .node 33554167 33866916 [],
  .node 9771007 21817783 [],
  .node 13631383 19777175 [],
  .node 4194271 10236838 [e50],
  .node 9771007 9771007 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k6 : check cfg257 s6 f6 [r6] = true := by decide
private theorem c6 : ¬ Viable cfg257 r6 :=
  close_chunk cfg257 r6 s6 f6 k6
    (closed_cons c4 (closed_nil _))
private def r7 : St := ⟨262111,[13,367,24571,149503,262111],0,⟨4372102305764344756013643601133509992775680,2195051444193917809191558272961659733133505⟩⟩
private def f7 : List St := []
private def s7 : List Step := [
  .node 523124 5233813 [e26,e2,e42],
  .node 250093364 2504077800 [e167,e13],
  .node 1755763231 2147483647 [e13],
  .node 2147483647 3120031002 [],
  .node 2147483647 3265664872 [],
  .node 235924506 2834451431 [⟨384826657,1,0,[367,524287]⟩,⟨872413567,7,0,[13,524287]⟩,e167,e13,⟨2501063161,1,0,[13,367,262111]⟩],
  .node 609729539 6116017724 [e13],
  .node 2147483647 10261764213 [],
  .node 872413567 3238994302 [e167,e13],
  .node 1755763231 3079651612 [e13],
  .node 2147483647 4872905102 [⟨3511526461,1,0,[1755763231]⟩],
  .node 3511526461 5395885913 [],
  .node 2147483647 4577153431 [],
  .node 1755763231 2585217094 [e13],
  .node 2147483647 3659320241 [⟨3489654271,9,0,[13,524287]⟩,⟨3511526461,1,0,[1755763231]⟩],
  .node 3489654271 3489654271 [],
  .node 3511526461 3698233223 [],
  .node 2147483647 3633830022 [⟨2501063161,1,0,[13,367,262111]⟩,⟨3489654271,9,0,[13,524287]⟩],
  .node 2501063161 2501063161 [],
  .node 3489654271 3489654271 [],
  .node 2501063161 2501063161 [],
  .node 1563076 15653679 [e50,e164],
  .node 9771007 13820418 [],
  .node 15548311 15548311 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k7 : check cfg257 s7 f7 [r7] = true := by decide
private theorem c7 : ¬ Viable cfg257 r7 :=
  close_chunk cfg257 r7 s7 f7 k7
    (closed_nil _)
private def r8 : St := ⟨131071,[13,73,367,8191,24571,131071],0,⟨14623809646619643531285234884039147520,7342030106532675955952748457160835935⟩⟩
private def f8 : List St := [r6,r5]
private def s8 : List Step := [
  .node 208936 2507729 [e14,e2,e42,e58,e11],
  .node 1029895 12370678 [e0,e50],
  .node 4194271 16402062 [e50,e60],
  .node 9771007 15182336 [e60],
  .node 14349463 14349463 [],
  .node 14349463 14349463 [],
  .node 9771007 10452753 [],
  .node 524287 4864733 [e42,e58,e11,e1,e0],
  .ref,
  .node 851863 7042424 [e1,e0],
  .node 1331170 15993987 [e0,e60],
  .node 4194271 23443840 [e60],
  .node 14349463 21477461 [],
  .node 14349463 14349463 [],
  .node 4194271 8149177 [],
  .ref,
  .node 1048573 7275830 [e0],
  .node 4194271 8291083 [],
  .node 4194271 4997887 [],
  .node 786271 3415513 [e58,e11],
  .node 851863 4274447 [e0],
  .node 4194271 4294972 [],
  .node 1048447 4688251 [e9,e0],
  .node 2096893 5761769 [e0],
  .node 4194271 6227221 [],
  .node 4194271 4801347 [],
  .node 851863 2769079 [],
  .node 1048447 3132002 [e9],
  .node 2096893 3475090 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k8 : check cfg257 s8 f8 [r8] = true := by decide
private theorem c8 : ¬ Viable cfg257 r8 :=
  close_chunk cfg257 r8 s8 f8 k8
    (closed_cons c6 (closed_cons c5 (closed_nil _)))
private def r9 : St := ⟨149503,[13,367,8191,24571,149503],0,⟨16680282878175530902872221039607152640,8374510967467667549975232908812143455⟩⟩
private def f9 : List St := [r7]
private def s9 : List Step := [
  .node 174618 1746473 [e14,e2,e42,e58,e11],
  .ref,
  .node 524287 3142617 [e42,e58,e11,e1],
  .node 786271 4712077 [e58,e11,e1],
  .node 851863 7284646 [e1],
  .node 2380895 23862153 [],
  .node 1048447 7533637 [e1,e9],
  .node 1562216 18774070 [e9,e50,e164],
  .node 6126705 73944665 [e50,e164],
  .node 16426763 166833719 [],
  .node 15548311 102074305 [],
  .node 9771007 18412295 [],
  .node 15548311 15669433 [],
  .node 2096893 10753072 [e50],
  .node 9771007 9771007 [],
  .node 1048573 7533095 [],
  .node 851863 3781325 [e1],
  .node 1048573 5914013 [],
  .node 1048447 4188947 [e1,e9],
  .node 1048573 6279419 [e9],
  .node 2096893 8367565 [],
  .node 2096893 5025577 [],
  .node 1048573 4188779 [],
  .node 786271 2245174 [e58,e11],
  .node 851863 2438949 [],
  .node 1048447 2856974 [e9],
  .node 2096893 3141672 [],
  .node 851863 1757497 [],
  .node 1048447 2095206 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k9 : check cfg257 s9 f9 [r9] = true := by decide
private theorem c9 : ¬ Viable cfg257 r9 :=
  close_chunk cfg257 r9 s9 f9 k9
    (closed_cons c7 (closed_nil _))
private def r10 : St := ⟨152671,[73,8191,24571,152671],0,⟨17033739214849199044863734285095403520,8551968615440869230197847423939711935⟩⟩
private def f10 : List St := []
private def s10 : List Step := [
  .node 170486 1364112 [e14,e2,e42,e11],
  .node 487712 3903489 [e26,e2,e42],
  .node 7003087 56394498 [e60,e16],
  .node 14349463 83138428 [],
  .node 38273023 66963029 [],
  .node 6991330 70373993 [e60,e5,e16],
  .node 14349463 110483610 [e5],
  .node 72777488 624796486 [⟨312670207,11,0,[152671]⟩],
  .node 312670207 832820515 [],
  .node 16777183 121222133 [e16],
  .node 38273023 177414678 [],
  .node 38273023 86229284 [],
  .node 1284422 10287760 [],
  .node 524287 2526995 [e42,e11,e1],
  .node 786271 3723780 [e11,e1],
  .node 1048447 5774833 [e1,e9],
  .node 1283842 12853881 [e9],
  .node 3311087 33213856 [],
  .node 2096893 7969678 [],
  .node 1048573 5774451 [],
  .node 1048447 3329474 [e1,e9],
  .node 1048573 4878523 [e9],
  .node 2096893 6357665 [],
  .node 2096893 3903038 [],
  .node 1048573 3329347 [],
  .node 786271 1741859 [e11],
  .node 1048447 2198404 [e9],
  .node 2096893 2234462 [],
  .node 1048447 1516286 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k10 : check cfg257 s10 f10 [r10] = true := by decide
private theorem c10 : ¬ Viable cfg257 r10 :=
  close_chunk cfg257 r10 s10 f10 k10
    (closed_nil _)
private def r11 : St := ⟨60733,[367,6143,8191,60733],0,⟨8374486142891594739512668855845519360,4204490155852234306668360348860647385⟩⟩
private def f11 : List St := []
private def s11 : List Step := [
  .node 268975 2152350 [e2,e11,e27],
  .node 552347 5526338 [e11,e1,e27],
  .node 1167321 11685995 [e27,e9],
  .node 4529500 45487929 [e5,e172],
  .node 16777183 62408813 [e172],
  .node 44578021 52007210 [],
  .node 44578021 44578021 [],
  .node 2633203 26397122 [e5,e63],
  .node 16777183 30814308 [e63],
  .node 25161727 33308564 [],
  .node 25161727 26725161 [],
  .node 1167165 11684430 [e27],
  .node 4527150 45464227 [e172],
  .node 44578021 44578021 [],
  .node 1572607 8520574 [],
  .node 1048447 2895324 [e27,e9],
  .node 1572607 3760831 [e9],
  .node 2096893 4847623 [],
  .node 2096893 3316229 [],
  .node 1572607 2453894 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k11 : check cfg257 s11 f11 [r11] = true := by decide
private theorem c11 : ¬ Viable cfg257 r11 :=
  close_chunk cfg257 r11 s11 f11 k11
    (closed_nil _)
private def r12 : St := ⟨9770623,[73,6143,262111,524287,4194271,9770623],0,⟨9765020439666094465251296228664976540782852918639999523540760002560,4902603441325729696289452642891523761178251250984423292882971105135⟩⟩
private def f12 : List St := []
private def s12 : List Step := [
  .node 9770623 101040739 [e5,e63,e8,e16,e77],
  .node 16777183 202842443 [e63,e8,e16,e77],
  .node 49133625 618036880 [],
  .node 33554167 408765862 [e16,e77],
  .node 240099597 2884672466 [e115,e13],
  .node 1073733343 3716795368 [e13],
  .node 2147483647 5067091066 [],
  .node 2147483647 3716786901 [],
  .node 100646911 617889945 [],
  .node 38273023 363293410 [e77],
  .node 100646911 519583361 [],
  .node 100646911 243786038 [],
  .node 25161727 151858218 [e8,e16],
  .node 33554167 243810663 [e16],
  .node 41620191 519695233 [],
  .node 38273023 226873063 [],
  .node 33554167 134889934 [e16,e77],
  .node 38273023 190981365 [e77],
  .node 100646911 226853260 [],
  .node 100646911 144738809 [],
  .node 38273023 129539394 [e77],
  .node 100646911 137429722 [],
  .node 100646911 101119875 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k12 : check cfg257 s12 f12 [r12] = true := by decide
private theorem c12 : ¬ Viable cfg257 r12 :=
  close_chunk cfg257 r12 s12 f12 k12
    (closed_nil _)
private def r13 : St := ⟨524287,[73,6143,76333,131071,262111,524287],0,⟨238283661384076231173689785474551553920554709307883520,119632181378415493860281021338592924204896663441422095⟩⟩
private def f13 : List St := [r12]
private def s13 : List Step := [
  .node 2171701 26113523 [e0,e76,e5,e63],
  .node 4503531 54271239 [e76,e5,e63,e8,e16],
  .ref,
  .node 16777183 74300263 [e63,e8,e16],
  .node 25161727 98551351 [e8,e16],
  .node 33554167 130489569 [e16],
  .node 38273023 182278546 [],
  .node 38273023 125475936 [],
  .node 33554167 91113217 [e16],
  .node 38273023 113661971 [e77],
  .node 100646911 116679634 [],
  .node 38273023 88640193 [],
  .node 25161727 66163569 [e8,e16],
  .node 33554167 79173359 [e16],
  .node 38273023 95664737 [],
  .node 38273023 77299352 [],
  .node 33554167 61917022 [e16],
  .node 38273023 71915074 [],
  .node 38273023 59222247 [],
  .node 9770623 33596091 [e5,e63],
  .node 16777183 40325339 [e63,e16],
  .node 25161727 45851821 [e16],
  .node 38273023 48239931 [],
  .node 38273023 40762500 [],
  .node 25161727 36010263 [],
  .node 16777183 29383893 [e63],
  .node 25161727 30670531 [],
  .node 25161727 26312589 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k13 : check cfg257 s13 f13 [r13] = true := by decide
private theorem c13 : ¬ Viable cfg257 r13 :=
  close_chunk cfg257 r13 s13 f13 k13
    (closed_cons c12 (closed_nil _))
private def r14 : St := ⟨262111,[73,6143,76333,131071,262111],0,⟨454490015762474500987414904545882327881917399040,228180712812668431336807934086851141082835667185⟩⟩
private def f14 : List St := [r13]
private def s14 : List Step := [
  .node 422329 4224966 [e26,e2,e27,e0],
  .node 2172834 21772647 [e0,e76],
  .node 4508407 45275203 [e76,e63,e8,e16],
  .node 9770623 84371212 [e63,e8,e16],
  .node 25161727 126934255 [e8,e16],
  .node 33554167 204171707 [e16],
  .node 42040366 437630654 [],
  .node 38273023 189923148 [],
  .node 33554167 112712528 [e16,e77],
  .node 38273023 159761717 [e77],
  .node 100646911 187258164 [],
  .node 100646911 116194908 [],
  .node 38273023 108230056 [e77],
  .node 100646911 110307815 [],
  .node 25161727 55209406 [e8,e16],
  .node 33554167 65830922 [e16],
  .node 38273023 79873523 [],
  .node 38273023 62076894 [],
  .node 33554167 49607377 [e16],
  .node 38273023 55040716 [],
  .node 38273023 47445272 [],
  .node 9770623 28015578 [e63],
  .node 25161727 28833144 [],
  .ref,
  .node 1572607 5777021 [e0],
  .node 4194271 6378796 [],
  .node 4194271 4232711 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k14 : check cfg257 s14 f14 [r14] = true := by decide
private theorem c14 : ¬ Viable cfg257 r14 :=
  close_chunk cfg257 r14 s14 f14 k14
    (closed_cons c13 (closed_nil _))
private def r15 : St := ⟨131071,[73,6143,8191,76333,131071],0,⟨1733953484626703474039398823960300664913920,870549930421342222710256090308499609260335⟩⟩
private def f15 : List St := [r14]
private def s15 : List Step := [
  .node 161733 1617585 [e14,e2,e11,e27],
  .ref,
  .node 524287 2807213 [e11,e1,e27],
  .node 1048447 3613466 [e1,e27,e9],
  .node 1048573 5069206 [e27,e9,e0],
  .node 1572607 6931015 [e9,e0],
  .node 2096893 9565930 [e0],
  .node 4194271 11810656 [e76],
  .node 9770623 12325345 [],
  .node 4194271 7971258 [],
  .node 2096893 6348069 [e0],
  .node 4194271 7074649 [],
  .node 4194271 5289903 [],
  .node 1572607 4469232 [e9,e0],
  .node 2096893 5434466 [e0],
  .node 4194271 5776047 [],
  .node 4194271 4528608 [],
  .node 2096893 4219386 [e0],
  .node 4194271 4224446 [],
  .node 1048573 3613341 [e27],
  .node 1572607 4469042 [e0],
  .node 4194271 4528373 [],
  .node 1572607 3297776 [],
  .node 1048447 1871577 [e27],
  .node 1572607 1998204 [],
  .node 1572607 1629235 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k15 : check cfg257 s15 f15 [r15] = true := by decide
private theorem c15 : ¬ Viable cfg257 r15 :=
  close_chunk cfg257 r15 s15 f15 k15
    (closed_cons c14 (closed_nil _))
private def r16 : St := ⟨149503,[6143,8191,76333,149503],0,⟨1977790693402333650076189283579717945917440,992971948392717888181607039462517391972655⟩⟩
private def f16 : List St := []
private def s16 : List Step := [
  .node 149503 1123174 [e14,e2,e11],
  .node 302257 2418745 [e26,e2,e27],
  .node 713854 5714657 [e27],
  .node 1572607 10470898 [e76],
  .node 9770623 10727175 [],
  .node 713731 7142096 [e1,e27],
  .node 2235091 22397798 [e76],
  .node 9770623 29059222 [e63],
  .node 25161727 30229856 [],
  .node 1572607 13084510 [e76],
  .node 9770623 14296763 [],
  .node 1572607 2947351 [],
  .node 524287 1917428 [e11,e1,e27],
  .node 1048447 2346576 [e1,e27,e9],
  .node 1048573 3023110 [e27,e9],
  .node 1572607 3742564 [e9],
  .node 2096893 4555665 [],
  .node 2096893 3398384 [],
  .node 1572607 2675804 [e9],
  .node 2096893 2947009 [],
  .node 2096893 2418572 [],
  .node 1048573 2346512 [e27],
  .node 1572607 2675702 [],
  .node 1572607 2028631 [],
  .node 1048447 1150508 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k16 : check cfg257 s16 f16 [r16] = true := by decide
private theorem c16 : ¬ Viable cfg257 r16 :=
  close_chunk cfg257 r16 s16 f16 k16
    (closed_nil _)
private def r17 : St := ⟨131071,[73,6143,8191,38167,131071],0,⟨22715349446206192182243807791551610880,11404634043223012625080320311117073995⟩⟩
private def f17 : List St := []
private def s17 : List Step := [
  .node 131071 524287 [e39,e14,e2],
  .node 149503 794050 [e14,e2],
  .node 262111 1139148 [e26,e2],
  .node 524221 1455414 [e2],
  .node 524287 2417627 [e1,e27],
  .node 1048573 2992618 [e27],
  .node 1572607 3556630 [],
  .node 1572607 2708728 [],
  .node 524287 1746436 [e1,e27],
  .node 1048573 2014593 [e27],
  .node 1572607 2152535 [],
  .node 1572607 1785918 [],
  .node 524287 1122932 [e11,e1],
  .node 1048447 1139118 [e1],
  .node 1048573 1164251 [],
  .node 1048573 1139088 [],
  .node 262111 646525 [e26,e2],
  .node 524221 686571 [e2],
  .node 524287 1020746 [],
  .node 524287 858178 [],
  .node 524287 646506 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k17 : check cfg257 s17 f17 [r17] = true := by decide
private theorem c17 : ¬ Viable cfg257 r17 :=
  close_chunk cfg257 r17 s17 f17 k17
    (closed_nil _)
private def r18 : St := ⟨24571,[13,73,367,8191,24571],0,⟨111570813343960903406412009308160,56015671708712651585421248461985⟩⟩
private def f18 : List St := [r8,r9,r10]
private def s18 : List Step := [
  .node 80543 805501 [e4,e39,e84,e14,e2,e42],
  .ref,
  .ref,
  .ref,
  .node 262111 1162863 [e26,e2,e42],
  .node 524221 1494350 [e2,e42],
  .node 524287 2508089 [e42,e1],
  .node 786271 3416182 [e1],
  .node 1048573 4689301 [],
  .node 1048573 3132470 [],
  .node 786271 1845003 [],
  .node 524287 1793156 [e42,e1],
  .node 786271 2213906 [e1],
  .node 1048573 2686603 [],
  .node 1048573 2089971 [],
  .node 786271 1321046 [],
  .node 524287 1142065 [e42,e58,e11,e1],
  .node 786271 1255709 [e58,e11,e1],
  .node 851863 1068408 [e1],
  .node 1048573 1078609 [],
  .node 1048447 1320994 [e1],
  .node 1048573 1446239 [],
  .node 1048573 1320944 [],
  .node 851863 959672 [],
  .node 1048447 1162831 [e1],
  .node 1048573 1195396 [],
  .node 1048573 1162800 [],
  .node 786271 810456 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k18 : check cfg257 s18 f18 [r18] = true := by decide
private theorem c18 : ¬ Viable cfg257 r18 :=
  close_chunk cfg257 r18 s18 f18 k18
    (closed_cons c8 (closed_cons c9 (closed_cons c10 (closed_nil _))))
private def r19 : St := ⟨30367,[367,6143,8191,30367],0,⟨137887939916547481468578866135040,69229087248320259276972327216845⟩⟩
private def f19 : List St := [r11]
private def s19 : List Step := [
  .node 49545 488772 [e104,e4,e14],
  .ref,
  .node 131071 796633 [e14,e2],
  .node 262111 1144472 [e26,e2],
  .node 524221 1464116 [e2],
  .node 524287 2437682 [e1,e27],
  .node 1048573 3023406 [e27],
  .node 1572607 3600202 [],
  .node 1572607 2739023 [],
  .node 524287 1756877 [e1,e27],
  .node 1048573 2031304 [e27],
  .node 1572607 2171623 [],
  .node 1572607 1799037 [],
  .node 524287 1127240 [e11,e1],
  .node 1048447 1144441 [e1],
  .node 1048573 1171211 [],
  .node 1048573 1144411 [],
  .node 262111 524287 [e26,e2],
  .node 524221 524287 [e2],
  .node 524287 686720 [],
  .node 524287 637329 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k19 : check cfg257 s19 f19 [r19] = true := by decide
private theorem c19 : ¬ Viable cfg257 r19 :=
  close_chunk cfg257 r19 s19 f19 k19
    (closed_cons c11 (closed_nil _))
private def r20 : St := ⟨38167,[73,6143,8191,38167],0,⟨173304362840318238695097410519040,87011116442409172319432371089845⟩⟩
private def f20 : List St := [r15,r16,r17]
private def s20 : List Step := [
  .node 38167 346362 [e146,e4,e39,e14],
  .node 76333 579228 [e4,e39,e14,e2],
  .ref,
  .ref,
  .node 262111 800295 [e26,e2],
  .node 524221 970697 [e2],
  .node 524287 1617765 [e1,e27],
  .node 1048573 1871778 [e27],
  .node 1572607 1998509 [],
  .node 1572607 1629463 [],
  .node 524287 1236253 [e1],
  .node 1048573 1294162 [],
  .node 524287 800258 [],
  .ref,
  .node 149503 487555 [e14],
  .node 262111 524287 [e26,e2],
  .node 524221 524287 [e2],
  .node 524287 683525 [],
  .node 524287 635263 [],
  .node 262111 387927 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k20 : check cfg257 s20 f20 [r20] = true := by decide
private theorem c20 : ¬ Viable cfg257 r20 :=
  close_chunk cfg257 r20 s20 f20 k20
    (closed_cons c15 (closed_cons c16 (closed_cons c17 (closed_nil _))))
private def r21 : St := ⟨11743,[13,73,6143,11743],0,⟨6509328532163395383680040960,3268352206865354185763741555⟩⟩
private def f21 : List St := []
private def s21 : List Step := [
  .node 11743 112735 [e134,e64],
  .node 24571 175730 [e64,e4,e39],
  .node 60938 476407 [e4],
  .node 131071 911209 [e2,e42],
  .node 524287 1455140 [e42,e1],
  .node 786271 1785598 [e1],
  .node 1048573 2152071 [],
  .node 1048573 1611332 [],
  .node 786271 962172 [],
  .node 131071 263888 [e39],
  .node 149503 320451 [],
  .node 149503 186645 [],
  .node 30367 131071 [e104,e4],
  .node 60733 162926 [e4],
  .node 131071 274000 [],
  .node 131071 157758 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k21 : check cfg257 s21 f21 [r21] = true := by decide
private theorem c21 : ¬ Viable cfg257 r21 :=
  close_chunk cfg257 r21 s21 f21 k21
    (closed_nil _)
private def r22 : St := ⟨8191,[13,73,367,6143,8191],0,⟨4540567041509071439297249280,2279747332575501672110262035⟩⟩
private def f22 : List St := [r18,r19,r20]
private def s22 : List Step := [
  .node 18827 202850 [e134,e64,e80,e4,e39,e84],
  .ref,
  .ref,
  .ref,
  .node 131071 287990 [e39,e84,e14],
  .node 149503 343060 [e84,e14],
  .node 152671 351750 [e14],
  .node 262111 384636 [],
  .node 262111 365645 [],
  .node 152671 280033 [e14],
  .node 262111 286565 [],
  .node 262111 293791 [],
  .node 149503 222718 [e84],
  .node 152671 175286 [],
  .node 152671 165757 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k22 : check cfg257 s22 f22 [r22] = true := by decide
private theorem c22 : ¬ Viable cfg257 r22 :=
  close_chunk cfg257 r22 s22 f22 k22
    (closed_cons c18 (closed_cons c19 (closed_cons c20 (closed_nil _))))
private def r23 : St := ⟨9343,[13,367,6143,9343],0,⟨5179084281721284610448424960,2600375940453291676538417555⟩⟩
private def f23 : List St := []
private def s23 : List Step := [
  .node 14669 131071 [e134,e80,e4],
  .node 36406 338246 [e80,e4,e84],
  .node 789419 4740021 [],
  .node 131071 524287 [e84,e2],
  .node 152671 602106 [e2],
  .node 524287 844596 [e42],
  .node 786271 866009 [],
  .node 524287 624142 [],
  .node 152671 350848 [],
  .node 38167 157279 [e146,e4],
  .node 76333 239537 [e4],
  .node 131071 459272 [],
  .node 131071 262125 [],
  .node 131071 162965 [e84],
  .node 152671 152671 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k23 : check cfg257 s23 f23 [r23] = true := by decide
private theorem c23 : ¬ Viable cfg257 r23 :=
  close_chunk cfg257 r23 s23 f23 k23
    (closed_nil _)
private def r24 : St := ⟨16381,[367,7591,16381],1,⟨91914071928421258195729939169280,46147226297882525205006152430895⟩⟩
private def f24 : List St := []
private def s24 : List Step := [
  .node 43259 414499 [e143,e4,e169,e81],
  .node 150397 1203351 [e81,e2,⟨728723,2,1,[60727]⟩,e57],
  .node 393143 1461809 [e2],
  .node 524287 3641080 [e1],
  .node 1048573 6433590 [],
  .node 524287 2109370 [⟨728723,2,1,[60727]⟩,e57,e1],
  .node 728723 2374952 [e1],
  .node 1048573 3312887 [],
  .node 786431 2882522 [e1],
  .node 1048573 3975340 [],
  .node 1048573 2640560 [],
  .node 728723 1024701 [],
  .node 786431 1461644 [],
  .node 131071 645757 [e169,e81,e2],
  .node 242911 879588 [e81,e2,e57],
  .node 393143 906479 [e2],
  .node 524287 1445503 [e1],
  .node 1048573 1596598 [],
  .node 524287 1268283 [e57,e1],
  .node 786431 1445406 [e1],
  .node 1048573 1591676 [],
  .node 1048573 1323757 [],
  .node 786431 906431 [],
  .node 393143 577007 [e2],
  .node 524287 876484 [],
  .node 524287 856826 [e57],
  .node 786431 876439 [],
  .node 242911 524287 [e81,e2],
  .node 393143 393143 [],
  .node 524287 526881 [],
  .node 393143 393143 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k24 : check cfg257 s24 f24 [r24] = true := by decide
private theorem c24 : ¬ Viable cfg257 r24 :=
  close_chunk cfg257 r24 s24 f24 k24
    (closed_nil _)
private def r25 : St := ⟨16381,[13,73,8807,16381],0,⟨106635820013900743175446431006720,53539536557166565601434486162415⟩⟩
private def f25 : List St := []
private def s25 : List Step := [
  .node 24210 213406 [e64,e138,e4,e39],
  .node 119434 716688 [e4,e2],
  .node 1345256 10775627 [e0,⟨9018367,10,0,[8807]⟩],
  .node 4194271 15873149 [⟨9018367,10,0,[8807]⟩],
  .node 9018367 20350489 [],
  .node 9018367 11524133 [],
  .node 524287 1237530 [e1],
  .node 1048573 1316616 [],
  .node 77424 619441 [e4,e39,e2],
  .node 189164 1891988 [e2,e116],
  .node 524287 3552299 [e1,e116],
  .node 1048573 4949643 [e116,e0],
  .node 1127263 7805827 [e0],
  .node 4194271 9238639 [],
  .node 4194271 5134587 [],
  .node 1127263 4817362 [e0],
  .node 4194271 4964876 [],
  .node 1127263 2273585 [],
  .node 160590 1284921 [e2,e116],
  .node 524287 2315505 [e1,e116],
  .node 1048573 2971738 [e116],
  .node 1127263 4035626 [],
  .node 1127263 2914086 [],
  .node 1127263 1347753 [],
  .node 524287 879105 [],
  .node 131071 334922 [e39],
  .node 149503 431614 [],
  .node 149503 248865 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k25 : check cfg257 s25 f25 [r25] = true := by decide
private theorem c25 : ¬ Viable cfg257 r25 :=
  close_chunk cfg257 r25 s25 f25 k25
    (closed_nil _)
private def r26 : St := ⟨131071,[13,8191,9343,70457,131071],0,⟨748941670919859614619788444131611975352320,376012576354013167338840664186860462430235⟩⟩
private def f26 : List St := []
private def s26 : List Step := [
  .node 530603 5308677 [e58,e11,e51,e139,e0],
  .node 1406968 11270602 [e0],
  .node 4194271 16971056 [],
  .node 1074282 10753647 [e51,e9,e139,e0],
  .node 22837773 233368078 [e15,⟨109038487,3,0,[13,1048447]⟩,e107],
  .node 67108351 357788318 [⟨109038487,3,0,[13,1048447]⟩,e107,e102],
  .node 109038487 426021081 [e102],
  .node 306151423 489967970 [],
  .node 109051903 532494358 [e102],
  .node 306151423 644612986 [e90],
  .node 536866807 678664009 [],
  .node 306151423 373539017 [],
  .node 109038487 237531888 [],
  .node 109051903 296904914 [],
  .node 2202849 22074027 [e139,e0,e119],
  .node 5524432 44425267 [],
  .node 4639574 46598179 [e8],
  .node 33554167 51614387 [],
  .node 13631383 19588585 [],
  .node 3663763 12177048 [e0],
  .node 4194271 19113459 [],
  .node 4194271 14461387 [],
  .node 1127311 10033693 [e0,e176],
  .node 4194271 13188757 [e176],
  .node 9018487 14912718 [],
  .node 9018487 10324242 [],
  .node 3663763 4484903 [e0],
  .node 4194271 4645866 [],
  .node 4194271 5686392 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k26 : check cfg257 s26 f26 [r26] = true := by decide
private theorem c26 : ¬ Viable cfg257 r26 :=
  close_chunk cfg257 r26 s26 f26 k26
    (closed_nil _)
private def r27 : St := ⟨262111,[13,9343,11743,131071,262111],1,⟨2786150603879562907082545469190511767060480,1398825275000734423894728207710833312063405⟩⟩
private def f27 : List St := []
private def s27 : List Step := [
  .node 262111 978673 [e26,e2,e91,e57,e106],
  .node 524221 1158983 [e2,e91,e57,e106],
  .node 524287 1657481 [e91,e57,e106,e1],
  .node 563663 1798442 [e1],
  .node 1048573 2098355 [],
  .node 786431 1951223 [e1],
  .node 1048573 2250331 [],
  .node 896927 1608566 [e1],
  .node 1048573 1843563 [],
  .node 1048573 1835087 [],
  .node 563663 1165529 [],
  .node 786431 1280284 [],
  .node 896927 965177 [],
  .node 524287 1352116 [e91,e57,e106,e1],
  .node 563663 1398596 [e1],
  .node 1048573 1498648 [],
  .node 786431 1536293 [e1],
  .node 1048573 1672422 [],
  .node 896927 1230874 [e1],
  .node 1048573 1286804 [],
  .node 1048573 1420658 [],
  .node 563663 918139 [],
  .node 786431 1028980 [],
  .node 896927 896927 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k27 : check cfg257 s27 f27 [r27] = true := by decide
private theorem c27 : ¬ Viable cfg257 r27 :=
  close_chunk cfg257 r27 s27 f27 k27
    (closed_nil _)
private def r28 : St := ⟨70457,[13,8191,9343,70457],0,⟨5713971488341214100797946503689666560,2868770180696059138473351574237325285⟩⟩
private def f28 : List St := [r26]
private def s28 : List Step := [
  .node 105107 840942 [e4,e14,e2],
  .ref,
  .node 262111 1404010 [e26,e2,e51],
  .node 524221 2110611 [e2,e51],
  .node 530797 5310616 [e1,e51,e139],
  .node 1074944 10760278 [e51,e139],
  .node 23140622 236531284 [e107],
  .node 109051903 302043990 [],
  .node 3663763 12187679 [],
  .node 1127311 10040621 [e176],
  .node 9018487 10333412 [],
  .node 3663763 4487210 [],
  .node 1127311 2755480 [],
  .node 524287 2638097 [e1,e51],
  .node 1048573 3524931 [e51],
  .node 1127311 5128551 [],
  .node 1127311 3444065 [],
  .node 1127311 1529118 [],
  .node 524287 1314789 [e58,e11,e1,e51],
  .node 851863 1141121 [e1,e51],
  .node 1048573 1193804 [e51],
  .node 1127311 1268634 [],
  .node 1127311 1148154 [],
  .node 1048447 1403952 [e1,e51],
  .node 1048573 1582760 [e51],
  .node 1127311 1983427 [],
  .node 1127311 1529026 [],
  .node 1048573 1403896 [e51],
  .node 1127311 1528937 [],
  .node 1127311 1371824 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k28 : check cfg257 s28 f28 [r28] = true := by decide
private theorem c28 : ¬ Viable cfg257 r28 :=
  close_chunk cfg257 r28 s28 f28 k28
    (closed_cons c26 (closed_nil _))
private def r29 : St := ⟨38167,[9343,16381,38167],1,⟨4317755442909517025002609622416097280,2167808850195983519686938022219918945⟩⟩
private def f29 : List St := []
private def s29 : List Step := [
  .node 46262 449435 [e146,e4,e81],
  .node 117434 939585 [e4,e81,e2,e57,e106],
  .node 1128786 11299813 [⟨3587711,7,1,[9343]⟩,e0,⟨7327967,5,1,[76333]⟩,e76],
  .node 3587711 13196069 [e0,e76],
  .node 4194271 21749727 [e76],
  .node 9770623 30134881 [],
  .node 9770623 14942252 [],
  .node 4194271 15466709 [⟨7327967,5,1,[76333]⟩,e76],
  .node 7327967 15683616 [],
  .node 9770623 18105500 [],
  .node 7327967 9803227 [],
  .node 9770623 11759948 [],
  .node 393143 1004891 [e2],
  .node 524287 1968773 [e1],
  .node 1048573 2572540 [],
  .node 524287 1513536 [e57,e106,e1],
  .node 786431 1874246 [e1],
  .node 1048573 2282166 [],
  .node 896927 1370736 [e1],
  .node 1048573 1619529 [],
  .node 1048573 1702240 [],
  .node 786431 1004813 [],
  .node 896927 896927 [],
  .node 131071 715032 [e81,e2],
  .node 393143 674295 [e2],
  .node 524287 1048830 [e1],
  .node 1048573 1048895 [],
  .node 524287 983219 [e57,e106],
  .node 786431 1048779 [e1],
  .node 1048573 1048831 [],
  .node 896927 896927 [],
  .node 393143 393143 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k29 : check cfg257 s29 f29 [r29] = true := by decide
private theorem c29 : ¬ Viable cfg257 r29 :=
  close_chunk cfg257 r29 s29 f29 k29
    (closed_nil _)
private def r30 : St := ⟨11743,[13,8191,9343,11743],1,⟨81097554406046355286808403640320,40716609857020014171386115989005⟩⟩
private def f30 : List St := [r28,r27]
private def s30 : List Step := [
  .node 42181 502730 [e113,e4,⟨196583,3,1,[8191]⟩,e14],
  .ref,
  .node 131071 746423 [⟨196583,3,1,[8191]⟩,e14,e2,e91],
  .node 196583 909937 [e2],
  .node 524287 1321234 [e1],
  .node 1048573 1393716 [],
  .ref,
  .node 524287 978636 [e91,e57,e58,e106],
  .node 563663 918090 [e58],
  .node 851863 851863 [],
  .node 786431 1028931 [e58],
  .node 851863 851863 [],
  .node 851863 851863 [],
  .node 896927 896927 [],
  .node 563663 638547 [],
  .node 196583 524287 [e2],
  .node 524287 540376 [],
  .node 262111 524287 [e26,e2],
  .node 524221 524287 [e2],
  .node 524287 652473 [e91],
  .node 563663 563663 [],
  .node 524287 622037 [e91],
  .node 563663 563663 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k30 : check cfg257 s30 f30 [r30] = true := by decide
private theorem c30 : ¬ Viable cfg257 r30 :=
  close_chunk cfg257 r30 s30 f30 k30
    (closed_cons c28 (closed_cons c27 (closed_nil _)))
private def r31 : St := ⟨30367,[11743,16381,30367],1,⟨4317755442909517025002609622416097280,2167841677889569156050540582254581945⟩⟩
private def f31 : List St := []
private def s31 : List Step := [
  .node 30367 242841 [e104,e113,e4,⟨182201,1,1,[30367]⟩],
  .node 60733 485499 [e113,e4,e81],
  .node 163919 983668 [e2],
  .node 524287 1908275 [e1,e51],
  .node 1048573 2470210 [e51],
  .node 1127311 3402049 [],
  .node 1127311 2420428 [],
  .node 131071 789693 [e81,e2,e91,e57],
  .node 393143 790549 [e2],
  .node 524287 1217701 [e1],
  .node 1048573 1268866 [],
  .node 524287 1115677 [e91,e57,e1],
  .node 563663 1109943 [e1],
  .node 1048573 1130848 [],
  .node 786431 1217632 [e1],
  .node 1048573 1268772 [],
  .node 1048573 1130142 [],
  .node 563663 658260 [],
  .node 786431 790512 [],
  .node 393143 393143 [],
  .node 70457 319995 [e4],
  .node 131071 535634 [e2],
  .node 524287 719368 [],
  .node 131071 395041 [⟨182201,1,1,[30367]⟩,e81],
  .node 182201 403522 [],
  .node 393143 393143 [],
  .node 182201 182201 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k31 : check cfg257 s31 f31 [r31] = true := by decide
private theorem c31 : ¬ Viable cfg257 r31 :=
  close_chunk cfg257 r31 s31 f31 k31
    (closed_nil _)
private def r32 : St := ⟨8807,[13,73,8191,8807],0,⟨6509328532163395383680040960,3268392439849005897163450715⟩⟩
private def f32 : List St := [r25]
private def s32 : List Step := [
  .node 9770 96069 [e3,e64,e138],
  .ref,
  .node 30367 119183 [e138,e104],
  .node 35227 161226 [e104,e4],
  .node 60733 289166 [e4,e14],
  .node 131071 524287 [e14,e2],
  .node 262111 609782 [e26,e2],
  .node 524221 644867 [e2],
  .node 524287 1074750 [e1],
  .node 1048573 1081500 [],
  .node 524287 859778 [],
  .node 524287 609761 [],
  .node 262111 304902 [],
  .node 131071 270404 [e14],
  .node 262111 273287 [],
  .node 60733 131071 [e4],
  .node 131071 177109 [],
  .node 35227 131071 [e4],
  .node 131071 145757 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k32 : check cfg257 s32 f32 [r32] = true := by decide
private theorem c32 : ¬ Viable cfg257 r32 :=
  close_chunk cfg257 r32 s32 f32 k32
    (closed_cons c25 (closed_nil _))
private def r33 : St := ⟨11743,[13,73,8191,11743],1,⟨8679104709551193844906721280,4357980290808093136186034035⟩⟩
private def f33 : List St := [r31]
private def s33 : List Step := [
  .node 11743 89558 [e3,e136,e64,e113],
  .node 16381 151806 [e136,e64,e113,e4,e39],
  .node 29398 264909 [e4],
  .node 131071 443073 [],
  .ref,
  .node 70457 154798 [e4,e39],
  .node 131071 219651 [e39],
  .node 149503 260375 [],
  .node 149503 156647 [],
  .node 131071 197572 [e39],
  .node 149503 214842 [],
  .node 149503 152393 [],
  .node 28031 105284 [],
  .node 30367 101614 [e104,e113],
  .node 60733 128486 [e113],
  .node 70457 114865 [],
  .node 70457 79455 [],
  .node 70457 72052 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k33 : check cfg257 s33 f33 [r33] = true := by decide
private theorem c33 : ¬ Viable cfg257 r33 :=
  close_chunk cfg257 r33 s33 f33 k33
    (closed_cons c31 (closed_nil _))
private def r34 : St := ⟨8191,[13,73,367,8191],1,⟨739024583578950429573120,371113028255819904299245⟩⟩
private def f34 : List St := [r32,r30,r29,r33]
private def s34 : List Step := [
  .node 8191 50809 [⟨8807,3,1,[367]⟩,e31,e17,e3,e136,e64,e80],
  .ref,
  .node 9343 111375 [e17,e3,e80,e173],
  .ref,
  .node 20912 227270 [e80,e173,e4,e84],
  .ref,
  .node 57251 226128 [e4],
  .node 131071 423186 [⟨229003,2,0,[57251]⟩],
  .node 229003 524287 [e2],
  .node 524287 550303 [],
  .node 131071 329933 [e84],
  .node 152671 335334 [],
  .node 152671 194172 [],
  .node 38167 125814 [e146],
  .node 76333 131071 [e4],
  .node 131071 158462 [],
  .node 57251 72923 [],
  .ref,
  .node 16381 73655 [e136,e64,e80,e173],
  .node 28031 79925 [e80],
  .node 38167 81198 [e146],
  .node 76333 83870 [],
  .node 30367 77792 [e104],
  .node 60733 85828 [],
  .node 38167 71971 [],
  .node 57251 57251 [],
  .node 28031 47822 [e80],
  .node 38167 38167 [],
  .node 30367 45818 [],
  .node 38167 41548 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k34 : check cfg257 s34 f34 [r34] = true := by decide
private theorem c34 : ¬ Viable cfg257 r34 :=
  close_chunk cfg257 r34 s34 f34 k34
    (closed_cons c32 (closed_cons c30 (closed_cons c29 (closed_cons c33 (closed_nil _)))))
private def r35 : St := ⟨6143,[13,73,367,6143],0,⟨554268437684212822179840,278323444338359378843885⟩⟩
private def f35 : List St := [r22,r23,r21]
private def s35 : List Step := [
  .node 6143 51243 [e175,e7,e31,e17,e134,e64,e80],
  .node 23006 151328 [e134,e143,e4],
  .node 361394 2169103 [e2,e42],
  .node 1163187 9315650 [],
  .node 786271 4015271 [],
  .node 60727 258821 [e162,e4],
  .node 121453 401381 [e4],
  .node 131071 718542 [e2],
  .node 524287 1083858 [e1],
  .node 1048573 1093054 [],
  .node 131071 514385 [],
  .node 131071 246001 [e169],
  .node 242911 247576 [],
  .ref,
  .ref,
  .ref,
  .node 24571 69312 [e64,e80],
  .node 30367 72737 [e104],
  .node 60733 80713 [],
  .node 38167 63474 [],
  .node 30367 44318 [],
  .node 38167 38567 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k35 : check cfg257 s35 f35 [r35] = true := by decide
private theorem c35 : ¬ Viable cfg257 r35 :=
  close_chunk cfg257 r35 s35 f35 k35
    (closed_cons c22 (closed_cons c23 (closed_cons c21 (closed_nil _))))
private def r36 : St := ⟨1568767,[9343,131071,524287,612223,1048447,1568767],0,⟨2385404882159790429864522950194510666052979884722005957672960,1197611368849926247060704042576008882500777882404450449820755⟩⟩
private def f36 : List St := []
private def s36 : List Step := [
  .node 1742557 20944872 [e9,e0,e5],
  .node 10312149 124952300 [e5,⟨50200543,5,0,[1568767]⟩,e15],
  .node 26760699 329381786 [⟨50200543,5,0,[1568767]⟩,e15,e102],
  .node 57312741 726753697 [e15,e102],
  .node 392641573 4721005344 [e90,e13],
  .node 1461576609 17668570565 [e13],
  .node 4576001842 65570452758 [],
  .node 2147483647 6743185145 [],
  .node 306151423 905973099 [],
  .node 67108351 557345978 [e102,e90],
  .node 306151423 657021069 [e90],
  .node 536866807 687808256 [],
  .node 536866807 561630740 [],
  .node 306151423 334457423 [],
  .node 50200543 157652979 [e15],
  .node 67108351 196029522 [],
  .node 67108351 147900966 [],
  .node 4194271 35873135 [e5,e8],
  .node 16777183 43651061 [e8],
  .node 33554167 46446325 [],
  .node 33554167 36375931 [],
  .node 16777183 22039875 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k36 : check cfg257 s36 f36 [r36] = true := by decide
private theorem c36 : ¬ Viable cfg257 r36 :=
  close_chunk cfg257 r36 s36 f36 k36
    (closed_nil _)
private def r37 : St := ⟨612223,[383,8191,9343,131071,524287,612223],0,⟨1450295456004772144859883951675620841520512368640,728133451513577022057515650977938508089481654995⟩⟩
private def f37 : List St := [r36]
private def s37 : List Step := [
  .node 612223 5544858 [e11,e1,e41,e0],
  .node 1048447 9914277 [e1,e41,e9,e0],
  .node 3881453 46747341 [e0,e170],
  .node 52042665 656503254 [e102],
  .node 306151423 799344386 [],
  .node 25100287 55335518 [⟨50200573,1,0,[25100287]⟩],
  .node 50200573 56491199 [],
  .ref,
  .node 2096893 16360370 [e0],
  .node 4194271 24239519 [e5],
  .node 16777183 26606374 [e170],
  .node 25100287 27011566 [],
  .node 4194271 12346247 [],
  .node 1048573 9913338 [e41,e0],
  .node 1742209 20940683 [e0],
  .node 4194271 35860848 [e8],
  .node 33554167 36360772 [],
  .node 4194271 12344791 [],
  .node 1568767 7859967 [e0],
  .node 4194271 9314576 [],
  .node 4194271 5926537 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k37 : check cfg257 s37 f37 [r37] = true := by decide
private theorem c37 : ¬ Viable cfg257 r37 :=
  close_chunk cfg257 r37 s37 f37 k37
    (closed_cons c36 (closed_nil _))
private def r38 : St := ⟨524287,[383,4783,8191,9343,131071,524287],0,⟨2368896769817537608554849126587034878607360,1189327175740828132980165153837635155963565⟩⟩
private def f38 : List St := [r37]
private def s38 : List Step := [
  .node 524287 3159925 [e95,e11,e1,e41],
  .ref,
  .node 1048447 4219756 [e1,e41,e9,e0],
  .node 1048573 6348905 [e41,e9,e0],
  .node 1568767 9579718 [e9,e0],
  .node 2096893 15468891 [e0],
  .node 4194271 22332642 [],
  .node 4194271 11831682 [],
  .node 2096893 8491405 [e0],
  .node 4194271 10214738 [],
  .node 4194271 7075895 [],
  .node 1568767 5438913 [e9,e0],
  .node 2096893 6938714 [e0],
  .node 4194271 7983482 [],
  .node 4194271 5782077 [],
  .node 2096893 5069986 [e0],
  .node 4194271 5290923 [],
  .node 4194271 4224890 [],
  .node 1048573 4219586 [e41,e0],
  .node 1568767 5438630 [e0],
  .node 4194271 5781694 [],
  .node 4194271 4224686 [],
  .node 1568767 3797331 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k38 : check cfg257 s38 f38 [r38] = true := by decide
private theorem c38 : ¬ Viable cfg257 r38 :=
  close_chunk cfg257 r38 s38 f38 k38
    (closed_cons c37 (closed_nil _))
private def r39 : St := ⟨131071,[383,4783,8191,9343,131071],0,⟨4518312015185427872762392285512990720,2268465889371333130480376499584454995⟩⟩
private def f39 : List St := [r38]
private def s39 : List Step := [
  .node 175258 1752876 [e14,e2,e95,e11,e41],
  .node 528911 5291740 [e95,e41,e0],
  .node 3886763 39009613 [e0,e170],
  .node 53013879 557828969 [e102,⟨401554051,2,0,[383,262111]⟩],
  .node 306151423 682115022 [⟨401554051,2,0,[383,262111]⟩],
  .node 401554051 619858113 [],
  .node 401554051 463463903 [],
  .node 25100287 45283009 [],
  .node 1568767 7985342 [e0],
  .node 4194271 9863158 [],
  .node 4194271 5662127 [],
  .ref,
  .node 612223 2456086 [e11,e41],
  .node 1048447 3207465 [e41,e9],
  .node 1568767 4031797 [e9],
  .node 2096893 4991546 [e0],
  .node 4194271 5240588 [],
  .node 2096893 3696970 [],
  .node 1568767 2860585 [],
  .node 1048447 2104768 [e41,e9],
  .node 1568767 2301343 [e9],
  .node 2096893 2378651 [],
  .node 2096893 2106746 [],
  .node 1568767 1805860 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k39 : check cfg257 s39 f39 [r39] = true := by decide
private theorem c39 : ¬ Viable cfg257 r39 :=
  close_chunk cfg257 r39 s39 f39 k39
    (closed_cons c38 (closed_nil _))
private def r40 : St := ⟨9343,[383,4783,8191,9343],0,⟨34471984979136870367144716533760,17307153293797507690338644700845⟩⟩
private def f40 : List St := [r39]
private def s40 : List Step := [
  .node 74988 599955 [e147,e4,e14,e2],
  .node 318863 2551676 [e2,e95,e11],
  .node 813815 8144365 [e11,e1],
  .node 3636523 36489483 [e5],
  .node 16777183 46631612 [],
  .node 3635008 36474230 [],
  .node 665450 5326931 [e11],
  .node 1821665 14598231 [e9],
  .node 13878866 112492820 [],
  .node 1048447 3667366 [e9],
  .node 2096893 4693441 [],
  .ref,
  .node 262111 840410 [e26,e2,e95],
  .node 524221 1051031 [e2,e95],
  .node 524287 1753088 [e95,e1,e41],
  .node 612223 2456501 [e1,e41],
  .node 1048573 3208055 [e41],
  .node 1568767 4032729 [],
  .node 1568767 2861288 [],
  .node 1048573 2105022 [e41],
  .node 1568767 2301723 [],
  .node 1568767 1806140 [],
  .node 612223 1338199 [],
  .node 524287 1313747 [e95,e1],
  .node 612223 1672682 [e1,e41],
  .node 1048573 1965087 [e41],
  .node 1568767 2133414 [],
  .node 1568767 1700848 [],
  .node 1048573 1402412 [],
  .node 612223 959634 [],
  .node 524287 840369 [e95],
  .node 612223 959563 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k40 : check cfg257 s40 f40 [r40] = true := by decide
private theorem c40 : ¬ Viable cfg257 r40 :=
  close_chunk cfg257 r40 s40 f40 k40
    (closed_cons c39 (closed_nil _))
private def r41 : St := ⟨367,[13,73,367],1,⟨90212961862664847360,45307414022197522195⟩⟩
private def f41 : List St := [r35,r24,r34]
private def s41 : List Step := [
  .node 2958 25087 [⟨5693,1,1,[13,73]⟩,⟨6143,11,1,[]⟩,e175,e7,⟨8807,3,1,[367]⟩,e31,e17],
  .node 6159 27922 [e7,e17],
  .node 24845 164689 [e4],
  .node 131071 277750 [e14],
  .node 262111 283386 [],
  .node 12957 68849 [],
  .ref,
  .node 7591 32057 [e7,⟨8807,3,1,[367]⟩,e17],
  .node 11881 122914 [e3,e143],
  .ref,
  .node 60727 131071 [e162,e4],
  .node 121453 131071 [e4],
  .node 131071 186615 [],
  .node 131071 164544 [],
  .node 10787 54330 [e138],
  .node 35227 88422 [e143],
  .node 60727 131071 [e162,e4],
  .node 121453 131071 [e4],
  .node 131071 162562 [],
  .node 131071 139032 [],
  .node 11743 58817 [],
  .ref,
  .node 8807 29218 [e31],
  .node 9343 61022 [e138],
  .node 35227 85791 [],
  .node 9343 37760 [e17],
  .node 11743 63136 [],
  .node 11743 34226 [e136,e64],
  .node 28031 28031 [],
  .node 30367 30367 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k41 : check cfg257 s41 f41 [r41] = true := by decide
private theorem c41 : ¬ Viable cfg257 r41 :=
  close_chunk cfg257 r41 s41 f41 k41
    (closed_cons c35 (closed_cons c24 (closed_cons c34 (closed_nil _))))
private def r42 : St := ⟨383,[13,23,73,383],0,⟨94135264552345927680,47282669129432291555⟩⟩
private def f42 : List St := [r40]
private def s42 : List Step := [
  .node 2214 18500 [⟨4783,4,0,[13,23]⟩,e175,e7,e31],
  .node 4783 26861 [e7,e31],
  .node 8307 78983 [e31,e3],
  .ref,
  .node 16858 144140 [e147,e4],
  .node 98047 170925 [e4,e39],
  .node 131071 265443 [e39],
  .node 149503 322746 [],
  .node 149503 184116 [],
  .node 131071 198794 [e39],
  .node 149503 223340 [],
  .node 9343 51573 [],
  .node 7591 19954 [e7],
  .node 8191 44789 [e3],
  .node 16381 68045 [e143],
  .node 60727 70893 [],
  .node 8191 32222 [e31,e3,⟨26863,4,0,[23,73]⟩,e64],
  .node 9343 49185 [e3],
  .node 16381 70289 [],
  .node 16381 40113 [⟨26863,4,0,[23,73]⟩,e64],
  .node 26863 34316 [],
  .node 30367 32683 [],
  .node 26863 26863 [],
  .node 30367 30367 [],
  .node 9343 24585 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k42 : check cfg257 s42 f42 [r42] = true := by decide
private theorem c42 : ¬ Viable cfg257 r42 :=
  close_chunk cfg257 r42 s42 f42 k42
    (closed_cons c40 (closed_nil _))
private def r43 : St := ⟨16381,[7621,11743,12241,16381],0,⟨205614287912309656447812319688083999488618877817978880,103235382212723620261848497123573007904463635764400205⟩⟩
private def f43 : List St := []
private def s43 : List Step := [
  .node 19991 173147 [e23,e92,e4],
  .node 109030 872335 [e4,e155,e2],
  .node 648383 6487778 [⟨3901951,9,0,[7621]⟩,e0],
  .node 3901951 7776083 [e0],
  .node 4194271 9554226 [],
  .node 4194271 7515133 [],
  .node 243871 1577827 [⟨487741,1,0,[243871]⟩,e2],
  .node 487741 2649009 [e2],
  .node 898001 8987582 [e1],
  .node 6253671 62905062 [e163,e35],
  .node 12534271 126281032 [e35],
  .node 33548287 202508369 [],
  .node 33548287 77422189 [],
  .node 524287 3161642 [e1],
  .node 1048573 4526451 [],
  .node 524287 1376759 [e1],
  .node 1048573 1493630 [],
  .node 97927 222274 [e4],
  .node 131071 352582 [e155],
  .node 243871 396803 [],
  .node 131071 258528 [e155],
  .node 243871 263393 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k43 : check cfg257 s43 f43 [r43] = true := by decide
private theorem c43 : ¬ Viable cfg257 r43 :=
  close_chunk cfg257 r43 s43 f43 k43
    (closed_nil _)
private def r44 : St := ⟨11743,[6121,7621,8191,11743],0,⟨1025259951218118932140965998659575735669227520,514838790987767838980110086591255274980839105⟩⟩
private def f44 : List St := [r43]
private def s44 : List Step := [
  .node 11743 46062 [e32,e79,e3],
  .node 12241 86967 [e79,e3,e23],
  .node 22000 192135 [e23,e92,e4],
  .node 217114 1737274 [e14,e2,e11],
  .node 1264733 10129868 [],
  .node 524287 3707048 [e11,e1],
  .node 1048447 5734693 [e1,e9],
  .node 1264170 12656693 [e9,e163],
  .node 3183332 31928499 [e163],
  .node 12534271 42841496 [],
  .node 12534271 12687674 [],
  .node 2096893 7893429 [],
  .node 1048573 5734316 [],
  .node 1048447 2191106 [e9],
  .node 2096893 2224421 [],
  .node 97927 254568 [e4],
  .node 131071 420233 [e14],
  .node 262111 494866 [],
  .node 131071 294048 [e14],
  .node 262111 303287 [],
  .ref,
  .node 24481 131071 [e4],
  .node 131071 156428 [],
  .node 15241 74027 [e3],
  .node 16381 131071 [e4],
  .node 131071 170128 [],
  .node 16381 71026 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k44 : check cfg257 s44 f44 [r44] = true := by decide
private theorem c44 : ¬ Viable cfg257 r44 :=
  close_chunk cfg257 r44 s44 f44 k44
    (closed_cons c43 (closed_nil _))
private def r45 : St := ⟨7621,[367,6121,7621],0,⟨10656829243778144900256642839598858240,5352482733152771406439773013520615585⟩⟩
private def f45 : List St := [r44]
private def s45 : List Step := [
  .node 7621 15751 [e7,e17,e32,e79],
  .node 8191 30908 [e17,e32,e79,e3],
  .ref,
  .node 12241 45161 [e79,e3,e23],
  .node 15241 71728 [e3,e23],
  .node 16381 131071 [e23,e92,e4],
  .node 34824 321295 [e4],
  .node 131071 524287 [e2],
  .node 524287 579045 [],
  .node 97927 132383 [e4],
  .node 131071 198630 [],
  .node 131071 158455 [],
  .node 24481 113178 [],
  .node 16381 68907 [e23],
  .node 24481 106311 [],
  .node 24481 58696 [],
  .node 15241 41403 [e3],
  .node 16381 60524 [],
  .node 16381 40447 [],
  .node 11743 18993 [e32,e79],
  .node 12241 28028 [e79,e23],
  .node 15241 40415 [e23],
  .node 24481 55757 [],
  .node 24481 30218 [],
  .node 15241 24311 [],
  .node 12241 18388 [e79],
  .node 15241 23175 [],
  .node 15241 16020 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k45 : check cfg257 s45 f45 [r45] = true := by decide
private theorem c45 : ¬ Viable cfg257 r45 :=
  close_chunk cfg257 r45 s45 f45 k45
    (closed_cons c44 (closed_nil _))
private def r46 : St := ⟨8191,[37,103,367,6121,8191],0,⟨11453784461431456707281870656257392640,5752812763056600261140031590834190035⟩⟩
private def f46 : List St := []
private def s46 : List Step := [
  .node 8191 25638 [e17,e32,e10,e3],
  .node 11743 32799 [e32,e10,e3],
  .node 12241 44803 [e10,e3,e23],
  .node 13183 67868 [e3,e23],
  .node 16381 115875 [e23,e92],
  .node 24481 164713 [e4],
  .node 131071 220009 [],
  .node 97927 121439 [],
  .node 24481 93899 [],
  .node 16381 61670 [e23],
  .node 24481 82436 [],
  .node 24481 54839 [],
  .node 13183 43661 [e3],
  .node 16381 59527 [],
  .node 16381 41010 [],
  .node 12241 32430 [e10,e3,e23],
  .node 13183 43011 [e3,e23],
  .node 16381 58324 [e23],
  .node 24481 76566 [],
  .node 24481 52178 [],
  .node 16381 40435 [e23],
  .node 24481 48306 [],
  .node 24481 35296 [],
  .node 13183 31828 [e3],
  .node 16381 39503 [],
  .node 16381 29856 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k46 : check cfg257 s46 f46 [r46] = true := by decide
private theorem c46 : ¬ Viable cfg257 r46 :=
  close_chunk cfg257 r46 s46 f46 k46
    (closed_nil _)
private def r47 : St := ⟨3061,[37,103,367,3061],0,⟨228384032753116974450852495360,114741608527396009338073579685⟩⟩
private def f47 : List St := [r45,r46]
private def s47 : List Step := [
  .node 3061 11843 [e105,e145,e7,e17],
  .node 6121 15621 [e145,e7,e17,e32,e10],
  .ref,
  .ref,
  .node 11743 17553 [e32,e10],
  .node 12241 22419 [e10],
  .node 13183 29693 [e23],
  .node 24481 31961 [],
  .node 13183 21042 [],
  .node 12241 17205 [e10],
  .node 13183 20302 [],
  .node 13183 16647 [],
  .node 7621 9684 [e7],
  .node 8191 18948 [e17,e79,e3],
  .node 11743 23736 [e79,e3],
  .node 15241 29152 [e3],
  .node 16381 38026 [],
  .node 16381 27914 [],
  .node 15241 20621 [e3],
  .node 16381 23686 [],
  .node 16381 19993 [],
  .node 8191 18070 [e17,e10,e3],
  .node 11743 20883 [e10,e3],
  .node 13183 25273 [e3],
  .node 16381 29596 [],
  .node 16381 22989 [],
  .node 13183 19915 [e3],
  .node 16381 21459 [],
  .node 16381 18548 [],
  .node 11743 11877 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k47 : check cfg257 s47 f47 [r47] = true := by decide
private theorem c47 : ¬ Viable cfg257 r47 :=
  close_chunk cfg257 r47 s47 f47 k47
    (closed_cons c45 (closed_cons c46 (closed_nil _)))
private def r48 : St := ⟨733,[37,103,383,733],0,⟨35735334002586207765135360,17946773764839782861653655⟩⟩
private def f48 : List St := []
private def s48 : List Step := [
  .node 3216 27421 [e145,e7,e10],
  .node 7621 37375 [e7,e79],
  .node 17381 148935 [e147,e4],
  .node 98047 180093 [e4],
  .node 131071 278661 [e155,e14],
  .node 243871 288967 [e14],
  .node 262111 299186 [],
  .node 262111 283131 [],
  .node 131071 208032 [],
  .node 15241 63209 [],
  .node 8191 58940 [e10,e3],
  .node 13183 106597 [e3,e147],
  .node 19289 208223 [e147,e4],
  .node 98047 264367 [e4,e168],
  .node 131071 397394 [e168],
  .node 216967 381338 [],
  .node 216967 216967 [],
  .node 131071 297060 [e168],
  .node 216967 254794 [],
  .node 98047 108973 [],
  .node 16381 92065 [],
  .node 13183 37056 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k48 : check cfg257 s48 f48 [r48] = true := by decide
private theorem c48 : ¬ Viable cfg257 r48 :=
  close_chunk cfg257 r48 s48 f48 k48
    (closed_nil _)
private def r49 : St := ⟨383,[37,103,367,383],0,⟨48685741147937612759040,24484002407694110316035⟩⟩
private def f49 : List St := [r48,r47]
private def s49 : List Step := [
  .node 596 5670 [e49,e19,e69],
  .ref,
  .node 2174 18151 [e7,e17],
  .node 8191 31381 [e17,e3],
  .node 11743 42825 [e3],
  .node 16381 57983 [],
  .node 16381 38817 [],
  .node 11743 22187 [],
  .node 1531 8191 [e86,e145,e7],
  .ref,
  .node 7621 8072 [],
  .node 8191 10554 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k49 : check cfg257 s49 f49 [r49] = true := by decide
private theorem c49 : ¬ Viable cfg257 r49 :=
  close_chunk cfg257 r49 s49 f49 k49
    (closed_cons c48 (closed_cons c47 (closed_nil _)))
private def r50 : St := ⟨367,[37,103,367],1,⟨126785784239420866560,63926899236799243645⟩⟩
private def f50 : List St := [r49]
private def s50 : List Step := [
  .node 367 1990 [e52,e112,⟨617,1,1,[103]⟩,e49,e19,e96],
  .ref,
  .node 492 3402 [e49,e19],
  .node 1506 9309 [e7],
  .node 8191 14987 [e10],
  .node 13183 16088 [],
  .node 1230 8191 [e7],
  .node 8191 10922 [],
  .node 617 2501 [e49,⟨2467,2,0,[617]⟩],
  .node 769 5793 [⟨2467,2,0,[617]⟩],
  .node 2467 8191 [⟨4933,1,0,[2467]⟩,e7],
  .node 4933 8525 [e7],
  .node 8191 14027 [],
  .node 8191 9517 [],
  .node 2467 2518 [],
  .node 733 3013 [e19,e96],
  .node 823 5552 [e96,⟨4397,1,1,[733]⟩,⟨4937,1,1,[823]⟩],
  .node 1731 10748 [⟨3547,2,0,[887]⟩,e7],
  .node 3547 21713 [e7],
  .node 8191 51864 [e3],
  .node 16381 85833 [],
  .node 8191 18342 [e3],
  .node 16381 19105 [],
  .node 4397 4397 [],
  .node 4937 4937 [],
  .node 887 3925 [⟨3547,2,0,[887]⟩],
  .node 3547 4147 [],
  .node 823 2852 [e96],
  .node 887 3577 [⟨3547,2,0,[887]⟩],
  .node 3547 3592 [],
  .node 887 2074 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k50 : check cfg257 s50 f50 [r50] = true := by decide
private theorem c50 : ¬ Viable cfg257 r50 :=
  close_chunk cfg257 r50 s50 f50 k50
    (closed_cons c49 (closed_nil _))
private def r51 : St := ⟨131071,[37,127,191,1663,11743,16381,131071],0,⟨10298751436184211797227743044945601437368320,5170574050761360794189958832070525000130095⟩⟩
private def f51 : List St := []
private def s51 : List Step := [
  .node 690689 9675919 [e150,e166,e6,e0,⟨6758431,5,0,[127,1663]⟩],
  .node 1513419 18186812 [⟨2541061,1,0,[1270531]⟩,e0],
  .node 3742251 45064933 [e0,⟨33292033,1,0,[127,131071]⟩,e35],
  .node 34724213 430694059 [⟨66572383,5,0,[127,16381]⟩,⟨153976831,15,0,[37,127]⟩],
  .node 72584192 778770033 [],
  .node 153976831 467999999 [],
  .node 33292033 38795779 [e35],
  .node 33548287 40929806 [],
  .node 33548287 48387049 [],
  .node 4194271 28476619 [],
  .node 1689607 14034472 [e0],
  .node 4194271 19461024 [],
  .node 3405823 12139329 [e0],
  .node 4194271 15302958 [],
  .node 4194271 11584891 [⟨6758431,5,0,[127,1663]⟩],
  .node 6758431 10958377 [],
  .node 6758431 8688367 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k51 : check cfg257 s51 f51 [r51] = true := by decide
private theorem c51 : ¬ Viable cfg257 r51 :=
  close_chunk cfg257 r51 s51 f51 k51
    (closed_nil _)
private def r52 : St := ⟨11743,[37,127,191,1663,8191,11743],0,⟨4796315339148266930372425631662080,2408195492071251712123625694207845⟩⟩
private def f52 : List St := [r51]
private def s52 : List Step := [
  .node 14260 180978 [e3,e73,e4],
  .node 110165 1322122 [e4,e140,e2,e150],
  .ref,
  .node 388111 1538524 [e2,⟨776221,1,0,[388111]⟩],
  .node 524287 2613021 [⟨776221,1,0,[388111]⟩,e1],
  .node 776221 3631859 [e1,e6],
  .node 1048573 5105478 [e6],
  .node 3405823 5671549 [],
  .node 3405823 3680715 [],
  .node 1048573 3297873 [⟨3104887,3,0,[388111]⟩],
  .node 3104887 3339385 [],
  .node 776221 1918854 [],
  .node 524287 1952862 [e1,e150,e166],
  .node 1048573 2252510 [e150,e166],
  .node 1270531 2154641 [],
  .node 1689607 1961792 [],
  .node 1270531 1787367 [],
  .node 1689607 1689607 [],
  .node 1270531 1270531 [],
  .node 37591 251861 [e127,e4],
  .node 75181 378742 [e4,e14],
  .node 131071 531244 [e14,e2],
  .node 262111 639206 [e26,e2],
  .node 524221 668533 [e2],
  .node 524287 897392 [],
  .node 524287 802214 [],
  .node 524287 639190 [],
  .node 262111 426147 [],
  .node 131071 374124 [e14],
  .node 262111 409089 [],
  .node 131071 235076 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k52 : check cfg257 s52 f52 [r52] = true := by decide
private theorem c52 : ¬ Viable cfg257 r52 :=
  close_chunk cfg257 r52 s52 f52 k52
    (closed_cons c51 (closed_nil _))
private def r53 : St := ⟨1663,[37,127,191,367,1663],0,⟨49854198935488115465256960,25036623143017925028154565⟩⟩
private def f53 : List St := [r52]
private def s53 : List Step := [
  .node 3605 38717 [e7,e68,e17,e73],
  .node 8191 88105 [e68,e17,e3,e73],
  .node 20464 221984 [e4],
  .node 131071 320693 [e14],
  .node 262111 335699 [],
  .ref,
  .node 16381 132721 [e73,⟨108631,3,0,[37,367]⟩,e4],
  .node 37591 156707 [e127,e4],
  .node 75181 197971 [e4],
  .node 131071 279832 [],
  .node 131071 205954 [],
  .node 108631 131071 [e4],
  .node 131071 140980 [],
  .node 131071 159667 [],
  .node 37591 91241 [e127],
  .node 75181 96389 [],
  .node 9397 52677 [e17,e85],
  .node 11743 119915 [e85],
  .node 30694 278138 [e4,e108],
  .node 131071 473187 [e108],
  .node 150343 546551 [e2],
  .node 524287 690520 [],
  .node 150343 361806 [],
  .node 18793 81088 [],
  .node 11743 57761 [e73],
  .node 37591 50033 [],
  .node 37591 37591 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k53 : check cfg257 s53 f53 [r53] = true := by decide
private theorem c53 : ¬ Viable cfg257 r53 :=
  close_chunk cfg257 r53 s53 f53 k53
    (closed_cons c52 (closed_nil _))
private def r54 : St := ⟨367,[13,37,127,191,367],0,⟨29960456091038530928640,15055095095019798573755⟩⟩
private def f54 : List St := [r53]
private def s54 : List Step := [
  .node 1137 11635 [e25,e87,e103,e7,e68,e177],
  .ref,
  .node 3301 14374 [e7,e17],
  .node 8191 23017 [e17,e3],
  .node 11743 28628 [e3,⟨26407,3,0,[3301]⟩],
  .node 16381 34691 [⟨26407,3,0,[3301]⟩],
  .node 26407 37644 [],
  .node 26407 29244 [],
  .node 16381 25611 [],
  .node 11743 15535 [],
  .node 3847 13344 [e7,e17],
  .node 8191 20945 [e17,e3],
  .node 11743 25491 [e3],
  .node 16381 29609 [],
  .node 16381 22513 [],
  .node 11743 13979 [],
  .node 8191 16253 [e68,e177,e17,⟨15391,5,0,[13,37]⟩],
  .node 9397 14909 [e177,e17],
  .node 9931 9948 [],
  .node 11743 16939 [e3],
  .node 16381 17233 [],
  .node 9931 14497 [e17],
  .node 11743 16409 [e3],
  .node 16381 16423 [],
  .node 11743 17635 [⟨15391,5,0,[13,37]⟩,e3],
  .node 15391 15391 [],
  .node 16381 17980 [],
  .node 15391 15391 [],
  .node 9397 9397 [],
  .node 9931 9931 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k54 : check cfg257 s54 f54 [r54] = true := by decide
private theorem c54 : ¬ Viable cfg257 r54 :=
  close_chunk cfg257 r54 s54 f54 k54
    (closed_cons c53 (closed_nil _))
private def r55 : St := ⟨4194271,[733,9397,16381,524287,783421,3405823,4194271],0,⟨9775771280168945293800704518965759673313075316165507430935715452778876968356174411983749120,4908002041169117556453345350028374078164440454718429496001938938256181094353110883957941395⟩⟩
private def f55 : List St := []
private def s55 : List Step := [
  .node 4194271 41877945 [e46,e22,e5,e35,e8],
  .node 7849565 110707618 [e5,e35,e8],
  .node 16777183 209410085 [e35,e8],
  .node 33548287 377901530 [e8],
  .node 122242310 1932599094 [e36,e115],
  .node 384303103 2511958575 [e115,e13],
  .node 1073733343 3015934657 [e13],
  .node 2147483647 3772885437 [],
  .node 2147483647 3015929878 [],
  .node 1073733343 2147483647 [e13],
  .node 2147483647 2217716194 [],
  .node 33554167 377848254 [],
  .node 33548287 144850390 [e8],
  .node 33554167 209427558 [],
  .node 33554167 144842562 [],
  .node 6267367 80115267 [e5,e35,e8],
  .node 16777183 121587457 [e35,e8],
  .node 33548287 164057999 [e8],
  .node 33554167 252101822 [e133],
  .node 200555743 263384155 [],
  .node 33554167 164047957 [],
  .node 33548287 96591403 [e8],
  .node 33554167 121593348 [],
  .node 33554167 96587922 [],
  .node 16777183 50964674 [e35,e8],
  .node 33548287 55792021 [e8],
  .node 33554167 64317201 [],
  .node 33554167 55789311 [],
  .node 33548287 43685724 [e8],
  .node 33554167 46493428 [],
  .node 33554167 43684062 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k55 : check cfg257 s55 f55 [r55] = true := by decide
private theorem c55 : ¬ Viable cfg257 r55 :=
  close_chunk cfg257 r55 s55 f55 k55
    (closed_nil _)
private def r56 : St := ⟨4194271,[733,1663,9397,16381,524287,783421,4194271],0,⟨2870310174621162248489852828262928346653577905424798060890907883900893577694024826880,1441061981544289752125505450526458385583878097810258928899692948886709935998761792365⟩⟩
private def f56 : List St := []
private def s56 : List Step := [
  .node 4194271 22295848 [e46,e22,e5],
  .node 4811263 33327463 [e22,e5],
  .node 6267367 53739223 [e5,e35,e8],
  .node 16777183 69682044 [e35,e8,e20],
  .node 33548287 81821195 [e8,e20],
  .node 33554167 99078392 [e20],
  .node 54493183 113866191 [],
  .node 54493183 89283740 [],
  .node 33554167 81818697 [e20],
  .node 54493183 89280270 [],
  .node 54493183 73076822 [],
  .node 33548287 59730678 [e8,e20],
  .node 33554167 69683978 [e20],
  .node 54493183 73079305 [],
  .node 54493183 60901358 [],
  .node 33554167 59727572 [e20],
  .node 54493183 60897484 [],
  .node 16777183 38838268 [e35,e8],
  .node 33548287 39886502 [e8],
  .node 33554167 41451028 [],
  .node 33554167 39885117 [],
  .node 6267367 29891347 [e5],
  .node 16777183 34250077 [e35,e8],
  .node 33548287 34369906 [e8],
  .node 33554167 34537837 [],
  .node 33554167 34368878 [],
  .node 16777183 23589075 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k56 : check cfg257 s56 f56 [r56] = true := by decide
private theorem c56 : ¬ Viable cfg257 r56 :=
  close_chunk cfg257 r56 s56 f56 k56
    (closed_nil _)
private def r57 : St := ⟨783421,[733,1663,9397,16381,131071,524287,783421],0,⟨684340494517561628928656231227476030799523232023292256890089122474864190423040,343578653249704120722172089148855280353577081168636678197401395590964421707315⟩⟩
private def f57 : List St := [r55,r56]
private def s57 : List Step := [
  .node 1153034 16159936 [e6,e0,e46,e22],
  .node 3405823 24444530 [e0,e46,e22,e5],
  .ref,
  .node 4811263 38368815 [e22,e5,e35],
  .node 6267367 68185239 [e5,e35,e15],
  .node 16777183 96075803 [e35,e15],
  .node 33548287 120782855 [e15],
  .node 67108351 138601215 [],
  .node 67108351 103523490 [],
  .node 33548287 79765148 [e15],
  .node 67108351 82353837 [],
  .node 67108351 68368089 [],
  .node 16777183 45860305 [e35],
  .node 33548287 48848134 [],
  .node 33548287 39310224 [],
  .node 6267367 33884468 [e5,e35],
  .node 16777183 39596804 [e35],
  .node 33548287 40823502 [],
  .node 33548287 33941155 [],
  .node 16777183 26459941 [],
  .ref,
  .node 4811263 21260621 [e22,e5],
  .node 6267367 28059611 [e5],
  .node 16777183 31601546 [],
  .node 16777183 22251690 [],
  .node 6267367 19808049 [e5],
  .node 16777183 20422964 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k57 : check cfg257 s57 f57 [r57] = true := by decide
private theorem c57 : ¬ Viable cfg257 r57 :=
  close_chunk cfg257 r57 s57 f57 k57
    (closed_cons c55 (closed_cons c56 (closed_nil _)))
private def r58 : St := ⟨391711,[733,1663,9397,16381,131071,391711],0,⟨1666121077269085275507048451198122181953767928238494329153928560640,836492159992681223422969671971493520959969791248863762188984411345⟩⟩
private def f58 : List St := [r57]
private def s58 : List Step := [
  .node 391711 2962858 [e2,e40],
  .node 524287 6533531 [e40,e1,e6,e0,e46],
  .ref,
  .node 1048573 11773456 [e6,e0,e46],
  .node 3405823 15633711 [e0,e46],
  .node 4194271 21306375 [e46],
  .node 4811263 31164109 [],
  .node 4811263 20359042 [],
  .node 4194271 14726067 [e46],
  .node 4811263 18846348 [],
  .node 4811263 14267226 [],
  .node 3405823 7570934 [e0,e46],
  .node 4194271 8691565 [e46],
  .node 4811263 9979248 [],
  .node 4811263 8371200 [],
  .node 4194271 7203092 [e46],
  .node 4811263 7998336 [],
  .node 4811263 6948059 [],
  .node 783421 4326365 [e6,e0],
  .node 3405823 4573601 [e0],
  .node 4194271 4679402 [],
  .node 4194271 4353789 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k58 : check cfg257 s58 f58 [r58] = true := by decide
private theorem c58 : ¬ Viable cfg257 r58 :=
  close_chunk cfg257 r58 s58 f58 k58
    (closed_cons c57 (closed_nil _))
private def r59 : St := ⟨1048573,[733,1663,18793,97927,131071,1048447,1048573],0,⟨275432234977910849638618226694366550275258501621371869845349998269502877996909854720,138282907470252462308037670593177323279766160979284860010717541699997530276271253265⟩⟩
private def f59 : List St := []
private def s59 : List Step := [
  .node 2426546 34049018 [e6,e0],
  .node 8439280 119091000 [e89,e15,e78],
  .node 50138623 143424315 [e15,e78],
  .node 67108351 169263689 [e78],
  .node 110202151 154888153 [],
  .node 110202151 125843161 [],
  .node 67108351 136377955 [e78],
  .node 110202151 114932380 [],
  .node 110202151 110202151 [],
  .node 5757455 81041273 [e8,e89,e20],
  .node 33554167 97937078 [e89,e20],
  .node 50138623 113817233 [e20,e78],
  .node 54493183 133775045 [e78],
  .node 110202151 115600475 [],
  .node 110202151 110202151 [],
  .node 54493183 112361350 [e78],
  .node 110202151 110202151 [],
  .node 50138623 90319229 [e20],
  .node 54493183 103354776 [],
  .node 54493183 88203098 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k59 : check cfg257 s59 f59 [r59] = true := by decide
private theorem c59 : ¬ Viable cfg257 r59 :=
  close_chunk cfg257 r59 s59 f59 k59
    (closed_nil _)
private def r60 : St := ⟨524287,[733,1663,8191,18793,97927,131071,524287],0,⟨250535219122051994205609675696905411199941033348436515943839142625935360,125783405890957085256406949270799783542563028327596716072626579156612315⟩⟩
private def f60 : List St := [r59]
private def s60 : List Step := [
  .node 524287 6038023 [e11,e1,e6,e0],
  .node 1048447 10257548 [e1,e9,e6,e0],
  .ref,
  .node 2096893 15766608 [e6,e0],
  .node 3405823 23555627 [e0,e5],
  .node 4194271 39334971 [e5,e8],
  .node 16777183 47247396 [e8],
  .node 33554167 50695476 [e89],
  .node 50138623 50808335 [],
  .node 33554167 40497816 [],
  .node 16777183 25256336 [],
  .node 4194271 21553976 [e5],
  .node 16777183 22627736 [],
  .node 3405823 13069043 [e0],
  .node 4194271 16810489 [e5],
  .node 16777183 16816053 [],
  .node 4194271 12428667 [],
  .node 1048573 10256687 [e6,e0],
  .node 3405823 13067644 [e0],
  .node 4194271 16808176 [],
  .node 4194271 12427403 [],
  .node 3405823 6913495 [e0],
  .node 4194271 7751016 [],
  .node 4194271 6515369 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k60 : check cfg257 s60 f60 [r60] = true := by decide
private theorem c60 : ¬ Viable cfg257 r60 :=
  close_chunk cfg257 r60 s60 f60 k60
    (closed_cons c59 (closed_nil _))
private def r61 : St := ⟨1048447,[733,1663,97927,150343,524287,1048447],0,⟨301294952210322524485354932861965533823796161399400926053827130776258934210560,151267779103510342333540540443735693021815606120868739597866831468300403093565⟩⟩
private def f61 : List St := []
private def s61 : List Step := [
  .node 1048447 5121994 [e1,e18,e9,e6],
  .node 1048573 8638309 [e18,e9,e6],
  .node 1789982 21515856 [e9,e6,e12],
  .node 12229633 148455599 [e89,e20,⟨143560981,1,0,[733,97927]⟩],
  .node 50138623 197084640 [e20],
  .node 54493183 282109819 [],
  .node 54493183 192057370 [⟨143560981,1,0,[733,97927]⟩],
  .node 143560981 164778686 [],
  .node 143560981 143560981 [],
  .node 3772875 45435021 [e12],
  .node 9621943 74913691 [e89],
  .node 50138623 83129023 [],
  .node 9621943 26443420 [],
  .node 2096893 13154076 [e6],
  .node 3405823 19397075 [],
  .node 3405823 10953443 [],
  .node 1202743 7939633 [e9,e6],
  .node 2096893 11599707 [e6,e12],
  .node 3405823 16196646 [e12],
  .node 9621943 18760463 [e5],
  .node 16777183 19314137 [],
  .node 9621943 12097009 [],
  .node 3405823 9853915 [e12],
  .node 9621943 9901658 [],
  .node 2096893 6431070 [e6],
  .node 3405823 7632002 [],
  .node 3405823 5696033 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k61 : check cfg257 s61 f61 [r61] = true := by decide
private theorem c61 : ¬ Viable cfg257 r61 :=
  close_chunk cfg257 r61 s61 f61 k61
    (closed_nil _)
private def r62 : St := ⟨131071,[733,1663,8191,18793,97927,131071],0,⟨477858007663825977717608786958514044189340655037758857619932446720,239913264854854469510796470770398242837535602308652924967864126245⟩⟩
private def f62 : List St := [r60]
private def s62 : List Step := [
  .node 236578 2839571 [e14,e2,e11],
  .node 2428620 29209880 [e6,e0],
  .node 8464426 102384585 [e89,e15],
  .node 50138623 123380072 [e15,e78],
  .node 67108351 145703275 [e78],
  .node 110202151 121680596 [],
  .node 110202151 110202151 [],
  .node 67108351 114413081 [e78],
  .node 110202151 110202151 [],
  .node 5769147 69605785 [e8,e89,e20],
  .node 33554167 84153299 [e89,e20],
  .node 50138623 97363876 [e20],
  .node 54493183 115051318 [e78],
  .node 110202151 110202151 [],
  .node 54493183 94433105 [],
  .node 50138623 75465971 [e20],
  .node 54493183 83500146 [],
  .node 54493183 73693258 [],
  .ref,
  .node 1048447 3667258 [e9,e6],
  .node 2096893 4292915 [e6,e0],
  .node 3405823 4528834 [e0],
  .node 4194271 4620985 [],
  .node 4194271 4313204 [],
  .node 3405823 3724437 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k62 : check cfg257 s62 f62 [r62] = true := by decide
private theorem c62 : ¬ Viable cfg257 r62 :=
  close_chunk cfg257 r62 s62 f62 k62
    (closed_cons c60 (closed_nil _))
private def r63 : St := ⟨150343,[733,1663,8191,97927,150343],0,⟨548119234498674414016541866046835597683732844856237927932824125440,275188866935274664187056433574428996672975830335389267636957041085⟩⟩
private def f63 : List St := [r61]
private def s63 : List Step := [
  .node 192125 1921606 [e14,e2,e11,e18],
  .node 719555 7200416 [e18,e6],
  .node 1791111 17941204 [e6,e12],
  .node 3777893 37913049 [e12],
  .node 9621943 62565569 [e89],
  .node 50138623 66698397 [],
  .node 9621943 22053290 [],
  .node 3405823 9130803 [],
  .node 524287 3640082 [e11,e1,e18,e6],
  .ref,
  .node 1048573 5121744 [e18,e6],
  .node 1202743 7939031 [e6],
  .node 3405823 9852988 [e12],
  .node 9621943 9900535 [],
  .node 3405823 5695661 [],
  .node 1202743 4867767 [e6],
  .node 3405823 5324908 [],
  .node 3405823 3690855 [],
  .node 1048447 2352837 [e18,e9],
  .node 1202743 2925041 [e9],
  .node 2096893 3245484 [],
  .node 2096893 2426893 [],
  .node 1202743 2259176 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k63 : check cfg257 s63 f63 [r63] = true := by decide
private theorem c63 : ¬ Viable cfg257 r63 :=
  close_chunk cfg257 r63 s63 f63 k63
    (closed_cons c61 (closed_nil _))
private def r64 : St := ⟨524287,[733,1663,12241,131071,150343,524221,524287],0,⟨52850627581440106885744633680751462520353025090376130810220181664042813258381393920,26534064104291707532535140964786227298659324493324357232056858654413112607467358385⟩⟩
private def f64 : List St := []
private def s64 : List Step := [
  .node 6368758 89697518 [e5,e20,e15,e67],
  .node 16777183 145114764 [e20,e15,e67,e93],
  .node 54493183 179201268 [e15,e67,e93],
  .node 67108351 221437797 [e67,e93],
  .node 71781223 243447448 [],
  .node 100278271 262906246 [],
  .node 71781223 186935608 [],
  .node 100278271 205422577 [],
  .node 67108351 171623119 [e67,e93],
  .node 71781223 177402285 [],
  .node 100278271 194711660 [],
  .node 71781223 145376753 [],
  .node 100278271 156799480 [],
  .node 54493183 100520791 [e15,e67,e93],
  .node 67108351 111186618 [e67,e93],
  .node 71781223 97223778 [],
  .node 100278271 113659409 [],
  .node 71781223 87416553 [],
  .node 100278271 100569436 [],
  .node 67108351 95028748 [e67],
  .node 71781223 81288308 [],
  .node 71781223 77992360 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k64 : check cfg257 s64 f64 [r64] = true := by decide
private theorem c64 : ¬ Viable cfg257 r64 :=
  close_chunk cfg257 r64 s64 f64 k64
    (closed_nil _)
private def r65 : St := ⟨4194271,[733,1663,12241,262111,1048573,1202743,4194271],0,⟨533290418550402386315185776431450516896867582450122107427348167143782859925407497632794300907520,267742525661377387075671220241514279950607729635764022961024004075393780820364038017312260082265⟩⟩
private def f65 : List St := []
private def s65 : List Step := [
  .node 24344184 348768603 [e8,e20,e67,e93],
  .node 88691687 1354139281 [e93,e36,e115],
  .node 767598914 10787959339 [e115,e70,e13,e56],
  .node 2692270036 38208231686 [⟨24595328287,5,0,[733,1048573]⟩],
  .node 24595328287 35075789470 [],
  .node 2147477503 16825295165 [e13,e56],
  .node 2692226378 43665832703 [],
  .node 2496468991 27809015366 [],
  .node 2147483647 19228877972 [e56],
  .node 2496468991 32443751092 [],
  .node 2496468991 13375281807 [],
  .node 384303103 1809590288 [e115,⟨1604452351,17,0,[12241]⟩],
  .node 1073733343 2042936388 [⟨1604452351,17,0,[12241]⟩],
  .node 1604452351 2147483647 [e70,e13],
  .node 2147477503 2147483647 [e13],
  .node 2147483647 2161054088 [],
  .node 2147483647 2158779415 [],
  .node 1604452351 1848990873 [],
  .node 1073733343 1415760355 [],
  .node 54493183 642487451 [e67,e93,e36],
  .node 113695378 1526894511 [],
  .node 100278271 1184627716 [e36],
  .node 384303103 1519106114 [],
  .node 384303103 723498111 [],
  .node 71781223 457840376 [],
  .node 100278271 464052844 [e36],
  .node 384303103 480677709 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k65 : check cfg257 s65 f65 [r65] = true := by decide
private theorem c65 : ¬ Viable cfg257 r65 :=
  close_chunk cfg257 r65 s65 f65 k65
    (closed_nil _)
private def r66 : St := ⟨1566847,[733,1663,131071,262111,524287,1202743,1566847],0,⟨189991850345104489520621805041159699962720624493808093707991388561531614301072012943032320,95386911656235344876647888485445498006389255964881211673753541290015151858162380208971885⟩⟩
private def f66 : List St := []
private def s66 : List Step := [
  .node 1680811 23568466 [e6,e0,e12,e5],
  .node 3405823 46604636 [e0,e12,e5],
  .node 15894407 225883442 [e5,e8],
  .node 302073683 4235455007 [e36,e13,⟨2296997701,1,0,[733,1566847]⟩],
  .node 1411755740 19905668356 [e13],
  .node 4120711392 67324209255 [],
  .node 2147483647 5634261687 [⟨2296997701,1,0,[733,1566847]⟩,⟨4992936517,1,0,[733,3405823]⟩],
  .node 2296997701 5822615331 [],
  .node 4992936517 4992936517 [],
  .node 2296997701 4107234632 [],
  .node 33554167 435102715 [e36],
  .node 384303103 444904428 [],
  .node 9621943 71257630 [e5,e15],
  .node 16777183 102290259 [e15],
  .node 67108351 112083669 [],
  .node 67108351 71999581 [],
  .node 16777183 58140854 [],
  .node 4194271 39370785 [e12,e5,e8],
  .node 9621943 55629616 [e5,e8,e20],
  .node 16777183 72893983 [e8,e20],
  .node 33554167 86282772 [e20],
  .node 54493183 95575377 [],
  .node 54493183 77240999 [],
  .node 33554167 62480673 [e20],
  .node 54493183 64367646 [],
  .node 54493183 55823646 [],
  .node 16777183 47299078 [e8],
  .node 33554167 50764913 [],
  .node 33554167 40542115 [],
  .node 9621943 28566477 [e5],
  .node 16777183 32355879 [],
  .node 16777183 25273559 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k66 : check cfg257 s66 f66 [r66] = true := by decide
private theorem c66 : ¬ Viable cfg257 r66 :=
  close_chunk cfg257 r66 s66 f66 k66
    (closed_nil _)
private def r67 : St := ⟨1048573,[733,1663,12241,131071,150343,262111,1048573],0,⟨105714361407153798653266733401422077022362001081824229025481221253957347973938544640,53074758928065584252658650391473803447853298250048359825130157795727223301145643505⟩⟩
private def f67 : List St := [r65]
private def s67 : List Step := [
  .node 1048573 12612679 [e18,e28,e6,e0],
  .node 3577842 50258173 [e0,e12],
  .ref,
  .node 9621943 80168331 [e20,e15,e67],
  .node 54493183 87000205 [e15,e67],
  .node 67108351 92482847 [e67],
  .node 71781223 74751713 [],
  .node 71781223 72682164 [],
  .node 67108351 82855763 [e67],
  .node 71781223 71781223 [],
  .node 71781223 71781223 [],
  .node 2115478 29675482 [e6,e0],
  .node 5583736 78583179 [e15],
  .node 67108351 80888356 [],
  .node 4268289 59995844 [e8,e20],
  .node 33554167 68780204 [e20],
  .node 54493183 71923000 [],
  .node 54493183 61022848 [],
  .node 3405823 17148889 [e0],
  .node 4194271 24223173 [],
  .node 4194271 16062898 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k67 : check cfg257 s67 f67 [r67] = true := by decide
private theorem c67 : ¬ Viable cfg257 r67 :=
  close_chunk cfg257 r67 s67 f67 k67
    (closed_cons c65 (closed_nil _))
private def r68 : St := ⟨524221,[733,1663,12241,131071,150343,524221],0,⟨100804572260742391368378894196989941635805177860977422352257121399007441059840,50609807422827015608884334276429183440862208090844055320953711715936333739855⟩⟩
private def f68 : List St := [r64]
private def s68 : List Step := [
  .node 524221 5815557 [e2,e18,e28,e6,e0],
  .ref,
  .node 1202743 9740274 [e28,e6,e0,e12],
  .node 1681490 20209712 [e6,e0,e12],
  .node 3405823 39978790 [e0,e12],
  .node 15955305 194367456 [e8],
  .node 33554167 375749466 [],
  .node 9621943 61152713 [],
  .node 4194271 33769192 [e12,e8],
  .node 9621943 47728070 [e8],
  .node 33554167 52132410 [],
  .node 33554167 33812528 [],
  .node 9621943 24497555 [],
  .node 3405823 12787950 [e0,e12],
  .node 4194271 17143764 [e12],
  .node 9621943 20133085 [],
  .node 9621943 13688782 [],
  .node 4194271 12077565 [e12],
  .node 9621943 12727188 [],
  .node 9621943 9764291 [],
  .node 1566847 8419833 [e6,e0],
  .node 3405823 10604532 [e0],
  .node 4194271 13435274 [],
  .node 4194271 10111343 [],
  .node 3405823 6774145 [e0],
  .node 4194271 7734102 [],
  .node 4194271 6302826 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k68 : check cfg257 s68 f68 [r68] = true := by decide
private theorem c68 : ¬ Viable cfg257 r68 :=
  close_chunk cfg257 r68 s68 f68 k68
    (closed_cons c64 (closed_nil _))
private def r69 : St := ⟨524287,[733,1663,12241,131071,150343,262111,524287],0,⟨100817263642960629057431076301169089661160777476672346468137891320934285967360,50616179253199905254721083216403439195795903814086725316339594664107528327685⟩⟩
private def f69 : List St := [r67,r66]
private def s69 : List Step := [
  .node 524287 6784028 [e1,e18,e28,e6,e0],
  .ref,
  .node 1202743 11361439 [e28,e6,e0,e12],
  .ref,
  .node 3405823 14915458 [e0,e12],
  .node 4194271 19994199 [e12,e5],
  .node 9621943 23479140 [e5],
  .node 16777183 25153834 [],
  .node 16777183 20654274 [],
  .node 9621943 16421141 [],
  .node 4194271 14087088 [e12],
  .node 9621943 15267960 [],
  .node 9621943 11714402 [],
  .node 1566847 9821483 [e6,e0],
  .node 3405823 12369329 [e0],
  .node 4194271 15670273 [],
  .node 4194271 11794180 [],
  .node 3405823 7909354 [e0],
  .node 4194271 9140555 [],
  .node 4194271 7562247 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k69 : check cfg257 s69 f69 [r69] = true := by decide
private theorem c69 : ¬ Viable cfg257 r69 :=
  close_chunk cfg257 r69 s69 f69 k69
    (closed_cons c67 (closed_cons c66 (closed_nil _)))
private def r70 : St := ⟨16777183,[733,1663,131071,1048447,1202743,6267367,16777183],0,⟨15650744407555637920693902955321249920083309488956331737039202525902048974794183941102119676176046899047956480,7857575743341185602167964055256737139078054760512738547104534733533765529468271715710840184193236520849371185⟩⟩
private def f70 : List St := []
private def s70 : List Step := [
  .node 21719806 310389756 [e20,e15,e133],
  .node 54493183 523292845 [e15,e133,e36],
  .node 78193844 1181196648 [e133,e36,e90],
  .node 200555743 2038960973 [e36,e90,e153],
  .node 384303103 2694664436 [e90,e153,e13],
  .node 536866807 4200681298 [e153,e13],
  .node 1604445943 5166958086 [e13],
  .node 2147483647 7130559142 [],
  .node 2147483647 5580490621 [],
  .node 1604445943 3038808728 [e13],
  .node 2147483647 3845243868 [],
  .node 2147483647 3283202333 [],
  .node 536866807 2358925535 [e153,e13],
  .node 1604445943 2559525382 [e13],
  .node 2147483647 3193998148 [],
  .node 2147483647 2797995030 [],
  .node 1604445943 2135343013 [],
  .node 384303103 1513468611 [e90],
  .node 536866807 1895063551 [],
  .node 536866807 1401439589 [],
  .node 200555743 643160165 [e36],
  .node 384303103 724493667 [],
  .node 384303103 556859103 [],
  .node 67108351 463525413 [e133,e36],
  .node 200555743 555177476 [e36,e90],
  .node 384303103 599612175 [e90],
  .node 536866807 613963354 [],
  .node 536866807 558351382 [],
  .node 384303103 480017650 [],
  .node 200555743 341566107 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k70 : check cfg257 s70 f70 [r70] = true := by decide
private theorem c70 : ¬ Viable cfg257 r70 :=
  close_chunk cfg257 r70 s70 f70 k70
    (closed_nil _)
private def r71 : St := ⟨6267367,[733,1663,131071,524287,1048447,1202743,6267367],0,⟨932858840169818601303645650862579198039629862136359220775024135510586816881437548822383999375344926720,468348932198044546701789213079259917417486282441619582209035613042652364790219652233085863353414963695⟩⟩
private def f71 : List St := [r70]
private def s71 : List Step := [
  .node 9465601 133703448 [e12,e5,e20,e15],
  .node 582554646 8179688691 [e121,e13,e56,⟨6975114247,3,0,[1663,524287]⟩],
  .node 1743768583 10544018744 [e13,e128,e43],
  .node 2147483647 20820175061 [e128,e43,e97],
  .node 8588877823 25180080019 [e43,e97],
  .node 9187960021 26836213802 [],
  .node 14105768437 24142396279 [],
  .node 9187960021 21292201961 [],
  .node 14105768437 18845212997 [],
  .node 8588877823 11046956550 [e43],
  .node 9187960021 9187960021 [],
  .node 9187960021 9187960021 [],
  .node 2147483647 12842170684 [e56,⟨6975114247,3,0,[1663,524287]⟩,e128,e43],
  .node 2496468991 16561588671 [e128],
  .node 8588877823 19207027274 [],
  .node 6975114247 12510925717 [e128,e43],
  .node 8588877823 13768370768 [e43],
  .node 9187960021 11796483040 [],
  .node 9187960021 10789152870 [],
  .node 8588877823 13819844487 [e43],
  .node 9187960021 12572925708 [],
  .node 9187960021 11670664166 [],
  .node 2496468991 9153382176 [e128],
  .node 8588877823 9275306153 [],
  .node 6975114247 7018415989 [],
  .ref,
  .node 54493183 162115050 [e15],
  .node 67108351 195921618 [],
  .node 67108351 155888001 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k71 : check cfg257 s71 f71 [r71] = true := by decide
private theorem c71 : ¬ Viable cfg257 r71 :=
  close_chunk cfg257 r71 s71 f71 k71
    (closed_cons c70 (closed_nil _))
private def r72 : St := ⟨2096893,[733,1663,131071,150343,524287,783421,2096893],0,⟨259497999135125649140273140036890738891636705485571148060054618835181953030298605766516450263040,130283026809267484243104549754249314049842873179159228976868186667226004103035914729796118506835⟩⟩
private def f72 : List St := []
private def s72 : List Step := [
  .node 2096893 22624343 [e6,e0,e22,e5],
  .node 3405823 43052052 [e0,e22,e5],
  .node 11402031 161351065 [e5,e8],
  .node 35588573 515415286 [e36],
  .node 384303103 546489469 [],
  .node 33554167 245765954 [],
  .node 6267367 84525175 [e5,e15],
  .node 16777183 132042629 [e15],
  .node 67108351 153634964 [],
  .node 67108351 88346653 [],
  .node 16777183 52714219 [],
  .node 4194271 36805099 [e22,e5,e8],
  .node 6267367 63398491 [e5,e8,e20],
  .node 16777183 86837492 [e8,e20],
  .node 33554167 106530205 [e20],
  .node 54493183 123820162 [],
  .node 54493183 96370954 [],
  .node 33554167 73289647 [e20],
  .node 54493183 77759969 [],
  .node 54493183 65173609 [],
  .node 16777183 43643984 [e8],
  .node 33554167 45946698 [],
  .node 33554167 37409171 [],
  .node 6267367 30484759 [e5],
  .node 16777183 35031431 [],
  .node 16777183 24019553 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k72 : check cfg257 s72 f72 [r72] = true := by decide
private theorem c72 : ¬ Viable cfg257 r72 :=
  close_chunk cfg257 r72 s72 f72 k72
    (closed_nil _)
private def r73 : St := ⟨1202743,[733,1663,131071,524287,783421,1048447,1202743],0,⟨148843795381062449389224575748955414464194517082188124388902029609652220338974438523856266199040,74728180462073554445078645159803138609480868511708279124078039955638845593407830151495175462585⟩⟩
private def f73 : List St := [r71]
private def s73 : List Step := [
  .node 3770705 52976931 [e0,e22,e12,e5],
  .node 37338674 541679552 [e20,e36],
  .node 118610410 1868006668 [e36],
  .node 384303103 2403916419 [e13],
  .node 2147483647 2861518532 [],
  .node 384303103 581358351 [],
  .ref,
  .node 9621943 87316167 [e5,e20,e15],
  .node 16777183 138982512 [e20,e15],
  .node 54493183 169941729 [e15],
  .node 67108351 207469175 [],
  .node 67108351 163111566 [],
  .node 54493183 97059878 [e15],
  .node 67108351 106572917 [],
  .node 67108351 91929855 [],
  .node 16777183 68405734 [e20,e15],
  .node 54493183 71445851 [e15],
  .node 67108351 72381517 [],
  .node 67108351 68626857 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k73 : check cfg257 s73 f73 [r73] = true := by decide
private theorem c73 : ¬ Viable cfg257 r73 :=
  close_chunk cfg257 r73 s73 f73 k73
    (closed_cons c71 (closed_nil _))
private def r74 : St := ⟨2147205121,[733,1663,1048573,6267367,9621943,2147205121],0,⟨19275447978600748564125260439364223174275049464576269349930458347531706573252358489084751899390604949220116985785876480,9677385418108344868813856779717503814222612654949497194145845524993371294374431440533398091533614130421245676111285515⟩⟩
private def f74 : List St := []
private def s74 : List Step := [
  .node 2147205121 8820639746 [e70,e13,e56],
  .node 2147477503 13411074051 [e13,e56,e43],
  .node 2303392703 32624782664 [e56,e43,e97],
  .node 29782779283 420228803962 [⟨274842255487,7,0,[2147205121]⟩],
  .node 274842255487 469947542476 [],
  .node 9187960021 37466801517 [],
  .node 14105768437 33498158253 [],
  .node 2496468991 20234020220 [],
  .node 9187960021 11814976098 [],
  .node 2147483647 15646229763 [e56,e43,e97],
  .node 2496468991 24280758810 [],
  .node 9187960021 14768691064 [],
  .node 14105768437 14105768437 [],
  .node 2496468991 10417971308 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k74 : check cfg257 s74 f74 [r74] = true := by decide
private theorem c74 : ¬ Viable cfg257 r74 :=
  close_chunk cfg257 r74 s74 f74 k74
    (closed_nil _)
private def r75 : St := ⟨6267367,[733,1663,8191,131071,1048573,1202743,6267367],0,⟨932970948938075488763743108582951295634315524527464150406076560658113765226922552495576776111932047360,468405217318281386153744748686541913311980332471413786462906660875536024334253416148840659560359645005⟩⟩
private def f75 : List St := [r74]
private def s75 : List Step := [
  .node 9455343 133557261 [e12,e20,e15,e161],
  .node 546093630 7666329657 [e121,⟨2147205121,1,0,[8191,131071]⟩,e70,e13,e56],
  .node 1743768583 9579334389 [e70,e13,e43],
  .node 2147477503 15247117271 [e13,e43,e97],
  .node 3063788281 43563123372 [e43,e97],
  .node 9187960021 56461383097 [],
  .node 14105768437 47908064468 [],
  .node 9187960021 14050917326 [],
  .node 14105768437 14105768437 [],
  .node 2147483647 17788273371 [e43,e97],
  .node 9187960021 17563605560 [],
  .node 14105768437 15497883775 [],
  .node 9187960021 9187960021 [],
  .ref,
  .node 2147477503 10290299560 [e13,e56,e43],
  .node 2147483647 17880225039 [e56,e43,e97],
  .node 2496468991 28324166511 [],
  .node 9187960021 17720883298 [],
  .node 14105768437 15935041169 [],
  .node 2496468991 12500796267 [],
  .node 9187960021 9187960021 [],
  .node 2147483647 11760330838 [e56,e43],
  .node 2496468991 14584242071 [],
  .node 9187960021 10500251516 [],
  .node 2496468991 8417499736 [],
  .node 54493183 161900184 [e15],
  .node 67108351 195607881 [],
  .node 67108351 155689314 [e161],
  .node 108973063 139724289 [],
  .node 108973063 115645985 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k75 : check cfg257 s75 f75 [r75] = true := by decide
private theorem c75 : ¬ Viable cfg257 r75 :=
  close_chunk cfg257 r75 s75 f75 k75
    (closed_cons c74 (closed_nil _))
private def r76 : St := ⟨1202743,[733,1663,8191,131071,524287,783421,1202743],0,⟨141965834625143497235174825789123937919853456806811710632193518047296785666980564151828480,71275114967254953703028045442261877433461938001356557960562660731194657997407432279834055⟩⟩
private def f76 : List St := []
private def s76 : List Step := [
  .node 1202743 11493713 [e6,e0,e22,e12],
  .node 3405823 15144263 [e0,e22,e12],
  .node 4194271 20407508 [e22,e12,e5],
  .node 6267367 26592442 [e12,e5],
  .node 9621943 33133250 [e5],
  .node 16777183 38574772 [e8],
  .node 33554167 39561345 [],
  .node 16777183 29465507 [],
  .node 9621943 24051144 [e5],
  .node 16777183 25924457 [],
  .node 16777183 21171023 [],
  .node 6267367 18303386 [e12,e5],
  .node 9621943 21181418 [e5],
  .node 16777183 22150554 [],
  .node 16777183 18585164 [],
  .node 9621943 16746113 [],
  .node 4194271 14291011 [e22,e12],
  .node 6267367 17071502 [e12,e5],
  .node 9621943 19548949 [e5],
  .node 16777183 20102472 [],
  .node 16777183 17121563 [],
  .node 9621943 15548502 [],
  .node 6267367 13226256 [e12],
  .node 9621943 14106986 [],
  .node 9621943 11878848 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k76 : check cfg257 s76 f76 [r76] = true := by decide
private theorem c76 : ¬ Viable cfg257 r76 :=
  close_chunk cfg257 r76 s76 f76 k76
    (closed_nil _)
private def r77 : St := ⟨1048573,[733,1663,8191,131071,150343,783421,1048573],0,⟨123768385521960797534534537505075763487801575911204531192374841190582684040800434735022080,62138928371696554101121541920035172606315301536484893323329315448845660394876963314658605⟩⟩
private def f77 : List St := [r75]
private def s77 : List Step := [
  .node 1048573 12775901 [e18,e6,e0,e22],
  .node 3769076 52953965 [e0,e22,e12],
  .node 37179568 539288108 [e20,e161,e36],
  .node 117019643 1839870648 [e36],
  .node 384303103 2357521338 [e70,e13],
  .node 2147477503 2396589567 [e13],
  .node 2147483647 2944212615 [],
  .node 2147483647 2796019674 [],
  .node 108973063 714984954 [e36],
  .node 384303103 846175382 [],
  .node 384303103 578148190 [],
  .ref,
  .node 9621943 87253797 [e20,e15],
  .node 54493183 96969986 [e15],
  .node 67108351 106442903 [],
  .node 67108351 91849210 [],
  .node 3405823 17452043 [e0,e22],
  .node 4194271 24832475 [e22],
  .node 6267367 34634497 [e8],
  .node 33554167 34821352 [],
  .node 6267367 21785079 [],
  .node 4194271 16328575 [e22],
  .node 6267367 20062020 [],
  .node 6267367 14953168 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k77 : check cfg257 s77 f77 [r77] = true := by decide
private theorem c77 : ¬ Viable cfg257 r77 :=
  close_chunk cfg257 r77 s77 f77 k77
    (closed_cons c75 (closed_nil _))
private def r78 : St := ⟨9621943,[733,1663,131071,391711,1048573,2096893,9621943],0,⟨4019512275332154000711432555341101081347391790311431014042716251005594989705674324917878206407012197576212480,2018026753490080949625904754310267503689774863387156011390146365509309077161393837690789674096450883227883395⟩⟩
private def f78 : List St := []
private def s78 : List Step := [
  .node 139806456 2147483647 [e36,⟨802224127,11,0,[391711]⟩,e121,e70,e13],
  .node 384303103 3079893223 [⟨802224127,11,0,[391711]⟩,e121,e70,e13],
  .node 802224127 4243610273 [e121,e70,e13],
  .node 1743768583 4402688847 [e70,e13],
  .node 2147477503 5309864946 [e13],
  .node 2147483647 7802558716 [],
  .node 2147483647 6194838785 [],
  .node 2147477503 4941033920 [e13],
  .node 2147483647 6757459361 [],
  .node 2147483647 5646893254 [],
  .node 1743768583 2942326618 [e70,e13],
  .node 2147477503 3242350664 [e13],
  .node 2147483647 4604024867 [],
  .node 2147483647 3946305300 [],
  .node 2147477503 3320157021 [e13],
  .node 2147483647 4426874396 [],
  .node 2147483647 3873513669 [],
  .node 802224127 2372402681 [e121,e70,e13],
  .node 1743768583 2147483647 [e70,e13],
  .node 2147477503 2147483647 [e13],
  .node 2147483647 2766633017 [],
  .node 2147483647 2615796967 [],
  .node 2147477503 2414552415 [e13],
  .node 2147483647 2971368917 [e56],
  .node 2496468991 2496468991 [],
  .node 2147483647 2816976307 [e56],
  .node 2496468991 2496468991 [],
  .node 1743768583 1972596255 [],
  .node 2147477503 2147483647 [e13],
  .node 2147483647 2270544001 [],
  .node 2147483647 2252106498 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k78 : check cfg257 s78 f78 [r78] = true := by decide
private theorem c78 : ¬ Viable cfg257 r78 :=
  close_chunk cfg257 r78 s78 f78 k78
    (closed_nil _)
private def r79 : St := ⟨1048573,[733,1663,131071,150343,391711,1048447,1048573],0,⟨165638335742076115112273674696551378538333856671054129600117200559320562758269660792094720,83160105530130207203609013878151232368769102372827607314795813227365472847967526472182735⟩⟩
private def f79 : List St := [r78]
private def s79 : List Step := [
  .node 1048573 9869761 [e18,e9,e6,e0],
  .node 1700743 23848401 [e9,e6,e0,e12],
  .node 9002370 127104591 [e12,e20,e15],
  .ref,
  .node 54493183 152514433 [e15],
  .node 67108351 182070442 [],
  .node 67108351 146990524 [],
  .node 3405823 47712085 [e0,e12],
  .node 17875457 254516396 [e8],
  .node 38255451 555473512 [e36],
  .node 384303103 600015104 [],
  .node 9621943 73879564 [e15],
  .node 67108351 75143219 [],
  .node 4194271 40158220 [e12,e8],
  .node 9621943 57214803 [e8,e20],
  .node 33554167 64834444 [e20],
  .node 54493183 67344783 [],
  .node 54493183 57695059 [],
  .node 33554167 41520205 [],
  .node 9621943 28978766 [],
  .node 2096893 14868656 [e6,e0],
  .node 3405823 21606164 [e0],
  .node 4194271 34184460 [e8],
  .node 33554167 34291818 [],
  .node 4194271 19910189 [],
  .node 3405823 12446002 [e0],
  .node 4194271 15793533 [],
  .node 4194271 11863868 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k79 : check cfg257 s79 f79 [r79] = true := by decide
private theorem c79 : ¬ Viable cfg257 r79 :=
  close_chunk cfg257 r79 s79 f79 k79
    (closed_cons c78 (closed_nil _))
private def r80 : St := ⟨783421,[733,1663,8191,131071,150343,524287,783421],0,⟨118034955589172340277876942881547476370577160897756888109351215260518269612636241920,59260469582658102107456077850598072433979609942736360103997828905422569906794246385⟩⟩
private def f80 : List St := [r73,r72,r77,r76]
private def s80 : List Step := [
  .node 783421 6830968 [e11,e1,e18,e6,e0,e22],
  .node 1048447 12777238 [e1,e18,e9,e6,e0,e22],
  .node 6995051 98576383 [e20,e15],
  .node 54493183 113203647 [e15],
  .node 67108351 127838579 [],
  .node 67108351 106933481 [],
  .ref,
  .ref,
  .node 3405823 17454537 [e0,e22,e5],
  .node 4194271 24837524 [e22,e5],
  .node 6267367 34644320 [e5,e8],
  .node 16777183 40638384 [e8],
  .node 33554167 42120520 [],
  .node 33554167 34832937 [],
  .node 16777183 26999435 [],
  .node 6267367 21788965 [e5],
  .node 16777183 22930628 [],
  .node 16777183 17572783 [],
  .node 4194271 16330758 [e22],
  .node 6267367 20065315 [e5],
  .node 16777183 20742876 [],
  .node 6267367 14954999 [],
  .ref,
  .ref,
  .node 3405823 7973233 [e0,e22],
  .node 4194271 9225977 [e22],
  .node 6267367 10013842 [],
  .node 6267367 8352116 [],
  .node 4194271 7630438 [e22],
  .node 6267367 7977436 [],
  .node 6267367 6934907 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k80 : check cfg257 s80 f80 [r80] = true := by decide
private theorem c80 : ¬ Viable cfg257 r80 :=
  close_chunk cfg257 r80 s80 f80 k80
    (closed_cons c73 (closed_cons c72 (closed_cons c77 (closed_cons c76 (closed_nil _)))))
private def r81 : St := ⟨1048447,[733,1663,131071,150343,391711,524287,1048447],0,⟨157965327904445575717377767040334185797410441867769112718908918740423244099386081280,79307883695393842110762926260881438267787843452794995975288142291824673006044907195⟩⟩
private def f81 : List St := [r79]
private def s81 : List Step := [
  .node 1048447 5901817 [e1,e18,e9,e6,e0],
  .ref,
  .node 1202743 9086672 [e9,e6,e0],
  .node 2096893 13160095 [e6,e0,e12],
  .node 3405823 18176923 [e0,e12,e5],
  .node 4194271 26326333 [e12,e5],
  .node 9621943 32721150 [e5],
  .node 16777183 38017335 [e8],
  .node 33554167 38879248 [],
  .node 16777183 29085451 [],
  .node 9621943 21012242 [e5],
  .node 16777183 21935086 [],
  .node 16777183 18433241 [],
  .node 4194271 16961438 [e12,e5],
  .node 9621943 19404757 [e5],
  .node 16777183 19924848 [],
  .node 16777183 16992542 [],
  .node 9621943 14019283 [],
  .node 3405823 11226014 [e0,e12],
  .node 4194271 13879486 [e12],
  .node 9621943 14984553 [],
  .node 9621943 11546843 [],
  .node 4194271 10750230 [e12],
  .node 9621943 10964517 [],
  .node 2096893 7386870 [e6,e0],
  .node 3405823 8741041 [e0],
  .node 4194271 10269806 [],
  .node 4194271 8449850 [],
  .node 3405823 6722986 [e0],
  .node 4194271 7492063 [],
  .node 4194271 6331419 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k81 : check cfg257 s81 f81 [r81] = true := by decide
private theorem c81 : ¬ Viable cfg257 r81 :=
  close_chunk cfg257 r81 s81 f81 k81
    (closed_cons c79 (closed_nil _))
private def r82 : St := ⟨783421,[733,1663,8191,131071,150343,783421],0,⟨225133811167092018657449613345236733189729997439874435633375578423534907555840,113030591227053316422982217469817242147868648169297274401230297347488245763855⟩⟩
private def f82 : List St := []
private def s82 : List Step := [
  .node 783421 3032723 [e11,e18],
  .node 1048447 3995938 [e18,e9,e6],
  .node 1202743 5525837 [e9,e6,e0],
  .node 2096893 7080813 [e6,e0,e22],
  .node 3405823 8564664 [e0,e22],
  .node 4194271 10320935 [e22,e12],
  .node 6267367 11854352 [e12],
  .node 9621943 12574338 [],
  .node 9621943 10473100 [],
  .node 6267367 9242208 [],
  .node 4194271 8210992 [e22],
  .node 6267367 8793630 [],
  .node 6267367 7269517 [],
  .node 3405823 6311589 [e0,e22],
  .node 4194271 7136939 [e22],
  .node 6267367 7393390 [],
  .node 6267367 6322743 [],
  .node 4194271 5900486 [],
  .node 2096893 4750306 [e6,e0],
  .node 3405823 5157501 [e0],
  .node 4194271 5471647 [],
  .node 4194271 4879686 [],
  .node 3405823 4139382 [],
  .node 1202743 3839499 [e6],
  .node 3405823 3939833 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k82 : check cfg257 s82 f82 [r82] = true := by decide
private theorem c82 : ¬ Viable cfg257 r82 :=
  close_chunk cfg257 r82 s82 f82 k82
    (closed_nil _)
private def r83 : St := ⟨1048573,[733,1663,12241,131071,150343,1048447,1048573],0,⟨422857445628615194613066933605688308089448004327296916101924885015829391895754178560,212299643181146833261279396999704456522204131037493476861246718186023555243451234385⟩⟩
private def f83 : List St := []
private def s83 : List Step := [
  .node 1048573 3525229 [e18,e28,e9,e6],
  .node 1202743 4458682 [e28,e9,e6,e0],
  .node 1566847 5596157 [e9,e6,e0],
  .node 2096893 6914192 [e6,e0],
  .node 3405823 8086848 [e0],
  .node 4194271 9378441 [],
  .node 4194271 7752039 [],
  .node 3405823 6267997 [e0],
  .node 4194271 6931364 [],
  .node 4194271 5926289 [],
  .node 2096893 5257140 [e6,e0],
  .node 3405823 5780861 [e0],
  .node 4194271 6254009 [],
  .node 4194271 5488966 [],
  .node 3405823 4700884 [e0],
  .node 4194271 4817256 [],
  .node 4194271 4506027 [],
  .node 1566847 4200232 [e9,e6,e0],
  .node 2096893 4901526 [e6,e0],
  .node 3405823 5288618 [e0],
  .node 4194271 5579788 [],
  .node 4194271 5043262 [],
  .node 3405823 4370120 [e0],
  .node 4194271 4407075 [],
  .node 4194271 4201227 [],
  .node 2096893 3976695 [e6],
  .node 3405823 4114631 [],
  .node 3405823 3545948 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k83 : check cfg257 s83 f83 [r83] = true := by decide
private theorem c83 : ¬ Viable cfg257 r83 :=
  close_chunk cfg257 r83 s83 f83 k83
    (closed_nil _)
private def r84 : St := ⟨391711,[733,1663,8191,131071,150343,391711],0,⟨287372337216841011175904701865963341838408925763987270760044495078686720,144278224897026396309241413581991345838149153736365599596168978553661755⟩⟩
private def f84 : List St := [r80,r81,r82]
private def s84 : List Step := [
  .node 391711 2293011 [e2,e40,e11,e18],
  .node 524287 4209334 [e40,e11,e1,e18,e6,e0],
  .ref,
  .ref,
  .node 1048573 5901532 [e18,e6,e0],
  .node 1202743 9085996 [e6,e0],
  .node 3405823 11224983 [e0,e12],
  .node 4194271 13877909 [e12],
  .node 9621943 14982409 [],
  .node 9621943 11545570 [],
  .node 4194271 10749284 [e12],
  .node 9621943 10963369 [],
  .node 3405823 6722555 [e0],
  .node 4194271 7491527 [],
  .node 4194271 6331036 [],
  .node 1202743 5612326 [e6,e0],
  .node 3405823 6291683 [e0],
  .node 4194271 6960340 [],
  .node 4194271 5947459 [],
  .node 3405823 4381621 [e0],
  .node 4194271 4421118 [],
  .node 4194271 4211855 [],
  .ref,
  .node 1048447 2804065 [e18,e9],
  .node 1202743 3480209 [e9,e6],
  .node 2096893 4009178 [e6],
  .node 3405823 4194731 [e0],
  .node 4194271 4194846 [],
  .node 3405823 3495478 [],
  .node 2096893 3006877 [],
  .node 1202743 2726120 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k84 : check cfg257 s84 f84 [r84] = true := by decide
private theorem c84 : ¬ Viable cfg257 r84 :=
  close_chunk cfg257 r84 s84 f84 k84
    (closed_cons c80 (closed_cons c81 (closed_cons c82 (closed_nil _))))
private def r85 : St := ⟨262111,[733,1663,12241,131071,150343,262111],0,⟨192293669973298318972456123926485232660600237801880543648029120103710720,96542884437721906617408181428117498995389746101060536149741638957493755⟩⟩
private def f85 : List St := [r68,r69]
private def s85 : List Step := [
  .node 262111 3021892 [e88,e26,e2,e18,e28],
  .node 704692 8461895 [e40,e18,e6,e0],
  .node 7012318 84703992 [e20,e15],
  .node 54493183 95267139 [e15],
  .node 67108351 106431893 [],
  .node 67108351 89391645 [],
  .node 1701762 20453751 [e6,e0,e12],
  .node 3405823 40945194 [e0,e12],
  .node 17988651 219562022 [e8],
  .node 38777655 482864288 [e36],
  .node 384303103 508971182 [],
  .node 9621943 63443195 [],
  .node 4194271 34456123 [e12,e8],
  .node 9621943 49111913 [e8],
  .node 33554167 54131657 [],
  .node 33554167 34642365 [],
  .node 9621943 24857055 [],
  .node 3405823 10671341 [e0],
  .node 4194271 13542692 [],
  .node 4194271 10172064 [],
  .ref,
  .ref,
  .node 1202743 3822156 [e28,e6],
  .node 1566847 4797381 [e6,e0],
  .node 3405823 5224292 [e0],
  .node 4194271 5566015 [],
  .node 4194271 4939433 [],
  .node 3405823 3917943 [],
  .node 1566847 3600579 [e6],
  .node 3405823 3642234 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k85 : check cfg257 s85 f85 [r85] = true := by decide
private theorem c85 : ¬ Viable cfg257 r85 :=
  close_chunk cfg257 r85 s85 f85 k85
    (closed_cons c68 (closed_cons c69 (closed_nil _)))
private def r86 : St := ⟨524287,[733,1663,8191,12241,131071,150343,524287],0,⟨384634292374865054089210247150718355745485813227446078272409852738273280,193109710211322322431035260696435629163964518139592483018032797799815835⟩⟩
private def f86 : List St := [r83]
private def s86 : List Step := [
  .node 524287 2381421 [e11,e1,e18,e28],
  .node 1048447 2842610 [e1,e18,e28,e9],
  .ref,
  .node 1202743 3419958 [e28,e9,e6],
  .node 1566847 4051637 [e9,e6],
  .node 2096893 4700357 [e6,e0],
  .node 3405823 5018258 [e0],
  .node 4194271 5223495 [],
  .node 4194271 4796822 [],
  .node 3405823 4183861 [],
  .node 2096893 3821868 [e6],
  .node 3405823 3917580 [],
  .node 3405823 3422325 [],
  .node 1566847 3265819 [e9],
  .node 2096893 3600323 [e6],
  .node 3405823 3641920 [],
  .node 2096893 3021712 [],
  .node 1048573 2842544 [e18,e28],
  .node 1202743 3419862 [e28,e6],
  .node 1566847 4051503 [e6],
  .node 3405823 4183694 [],
  .node 3405823 3422213 [],
  .node 1566847 3265732 [],
  .node 1202743 2773700 [e28],
  .node 1566847 3175190 [],
  .node 1566847 2607339 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k86 : check cfg257 s86 f86 [r86] = true := by decide
private theorem c86 : ¬ Viable cfg257 r86 :=
  close_chunk cfg257 r86 s86 f86 k86
    (closed_cons c83 (closed_nil _))
private def r87 : St := ⟨391711,[733,1663,18793,131071,262111,391711],0,⟨501009272419123018686071497469080132602225831093028198753902933898690560,251537549510016999547777922187194173649475617986820295429460946885979635⟩⟩
private def f87 : List St := []
private def s87 : List Step := [
  .node 391711 1487070 [e26,e2,e40],
  .node 524221 1947430 [e2,e40],
  .node 524287 3290543 [e40,e1],
  .node 783421 4700883 [e1,e6,e0],
  .node 1048573 6915331 [e6,e0,e22],
  .node 3405823 8088407 [e0,e22],
  .node 4194271 9380536 [e22],
  .node 6267367 10227226 [],
  .node 6267367 8500034 [],
  .node 4194271 7753710 [e22],
  .node 6267367 8139790 [],
  .node 6267367 7036580 [],
  .node 3405823 5018958 [e0],
  .node 4194271 5224406 [],
  .node 4194271 4797461 [],
  .node 1048573 4241217 [e6,e0],
  .node 3405823 4421991 [e0],
  .node 4194271 4470535 [],
  .node 4194271 4249143 [],
  .node 783421 2456240 [],
  .node 524287 2271913 [e40,e1],
  .node 783421 2865473 [e1],
  .node 1048573 3560458 [e6],
  .node 3405823 3587606 [],
  .node 1048573 2687898 [],
  .node 783421 1766497 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k87 : check cfg257 s87 f87 [r87] = true := by decide
private theorem c87 : ¬ Viable cfg257 r87 :=
  close_chunk cfg257 r87 s87 f87 k87
    (closed_nil _)
private def r88 : St := ⟨262111,[733,1663,12241,18793,131071,262111],0,⟨1279024570141131797560635103007005485158039148897731493428597882880,642150844653372000142395598252778639480319975662721484536969722285⟩⟩
private def f88 : List St := [r87]
private def s88 : List Step := [
  .node 262111 1129682 [e88,e26,e2],
  .ref,
  .node 524221 1376957 [e2],
  .node 524287 2056550 [e1,e28],
  .node 1048573 2391593 [e28],
  .node 1566847 2621581 [],
  .node 1566847 2169563 [],
  .node 524287 1606406 [e1,e28],
  .node 1048573 1762696 [e28],
  .node 1566847 1807892 [],
  .node 1566847 1613194 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k88 : check cfg257 s88 f88 [r88] = true := by decide
private theorem c88 : ¬ Viable cfg257 r88 :=
  close_chunk cfg257 r88 s88 f88 k88
    (closed_cons c87 (closed_nil _))
private def r89 : St := ⟨391711,[733,1663,150343,262111,391711],0,⟨574674515171666192026815286373072688720314333723832943065313588669317120,288522326113209525852488927034884403483479280962169539224934937077452955⟩⟩
private def f89 : List St := []
private def s89 : List Step := [
  .node 391711 1105272 [e26,e2,e40],
  .node 524221 1400569 [e2,e40,e18],
  .node 524287 2293313 [e40,e1,e18],
  .node 783421 3033250 [e1,e18],
  .node 1048573 3996701 [e18,e6],
  .node 1202743 5527296 [e6],
  .node 3405823 6313873 [e22],
  .node 6267367 6325608 [],
  .node 3405823 4140364 [],
  .node 1202743 3840344 [e6],
  .node 3405823 3940901 [],
  .node 1048573 2804440 [e18],
  .node 1202743 3480787 [e6],
  .node 3405823 3496178 [],
  .node 1202743 2726546 [],
  .node 783421 1705465 [e18],
  .node 1202743 1904472 [],
  .node 1202743 1460629 [],
  .node 524287 1680626 [e40,e1,e18],
  .node 783421 2046474 [e1,e18],
  .node 1048573 2443958 [e18],
  .node 1202743 2942161 [],
  .node 1202743 2380455 [],
  .node 1048573 1911007 [e18],
  .node 1202743 2210602 [],
  .node 1202743 1825707 [],
  .node 783421 1231785 [e18],
  .node 1202743 1241779 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k89 : check cfg257 s89 f89 [r89] = true := by decide
private theorem c89 : ¬ Viable cfg257 r89 :=
  close_chunk cfg257 r89 s89 f89 k89
    (closed_nil _)
private def r90 : St := ⟨150343,[733,1663,8191,12241,150343],0,⟨5597165616561906850099479883657744441668703995345947307540480,2810142932340158119691774827927221263522581416109849864051355⟩⟩
private def f90 : List St := [r89]
private def s90 : List Step := [
  .node 150343 648692 [e14,e88,e2],
  .node 262111 862035 [e88,e26,e2],
  .ref,
  .node 524221 1027582 [e2],
  .node 524287 1541326 [e1,e18],
  .node 1048573 1701215 [e18,e28],
  .node 1202743 1897855 [e28],
  .node 1566847 2041625 [],
  .node 1566847 1738487 [],
  .node 1202743 1633282 [e28],
  .node 1566847 1650781 [],
  .node 524287 1237994 [e1,e18],
  .node 1048573 1284399 [e18],
  .node 1202743 1306575 [],
  .node 1202743 1245294 [],
  .node 391711 775959 [e2],
  .node 524287 1095353 [e40,e11,e1],
  .node 783421 1190127 [e11,e1],
  .node 1048447 1231740 [e1,e18],
  .node 1048573 1307895 [e18],
  .node 1202743 1367681 [],
  .node 1202743 1241719 [],
  .node 1048573 1231696 [e18],
  .node 1202743 1241660 [],
  .node 1048447 1105243 [e1],
  .node 1048573 1120381 [],
  .node 1048573 1105215 [],
  .node 524287 862001 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k90 : check cfg257 s90 f90 [r90] = true := by decide
private theorem c90 : ¬ Viable cfg257 r90 :=
  close_chunk cfg257 r90 s90 f90 k90
    (closed_cons c89 (closed_nil _))
private def r91 : St := ⟨131071,[733,1663,8191,12241,18793,131071],0,⟨4879687195325402108871913926134650398142928018929814329098240,2449919479355585992737411242766532650214298429530700674664435⟩⟩
private def f91 : List St := [r85,r84,r86,r88]
private def s91 : List Step := [
  .node 131071 831161 [e108,e14,e88,e2],
  .node 150343 1541189 [e14,e88,e2,e11,e18],
  .ref,
  .ref,
  .ref,
  .node 1048447 1701082 [e18,e28],
  .node 1202743 1897649 [e28],
  .node 1566847 2041306 [],
  .node 1566847 1738314 [],
  .node 1202743 1633099 [e28],
  .node 1566847 1650547 [],
  .ref,
  .node 391711 1009699 [e2,e40],
  .node 524287 1403174 [e40,e11,e1],
  .node 783421 1609024 [e11,e1],
  .node 1048447 1766435 [e1],
  .node 1048573 2046669 [],
  .node 1048573 1766376 [],
  .node 1048447 1487026 [e1],
  .node 1048573 1622734 [],
  .node 1048573 1486984 [],
  .node 783421 1071602 [e11],
  .node 1048447 1077551 [],
  .node 524287 1117293 [e11,e1],
  .node 1048447 1129657 [e1],
  .node 1048573 1147402 [],
  .node 1048573 1129632 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k91 : check cfg257 s91 f91 [r91] = true := by decide
private theorem c91 : ¬ Viable cfg257 r91 :=
  close_chunk cfg257 r91 s91 f91 k91
    (closed_cons c85 (closed_cons c84 (closed_cons c86 (closed_cons c88 (closed_nil _)))))
private def r92 : St := ⟨18793,[733,1663,8191,12241,18793],0,⟨37229058802226273413634597214772418198722290183485521920,18691544882968665782189891301405594297856111798419945485⟩⟩
private def f92 : List St := [r62,r63,r91,r90]
private def s92 : List Step := [
  .node 45314 524287 [e92,e4,e108,e14,e88,e2],
  .node 97927 843496 [e4,e108,e14,e2],
  .ref,
  .ref,
  .node 262111 1243743 [e26,e2],
  .node 524221 1630615 [e2],
  .node 524287 2840033 [e1],
  .node 1048573 3667901 [e6],
  .node 3405823 3725232 [],
  .node 524287 1956662 [e1],
  .node 1048573 2316952 [],
  .node 524287 1206264 [e11,e1],
  .node 1048447 1243706 [e1],
  .node 1048573 1304391 [],
  .node 1048573 1243671 [],
  .ref,
  .ref,
  .node 262111 547888 [e88,e26,e2],
  .node 391711 608546 [e26,e2],
  .node 524221 643025 [e2],
  .node 524287 991437 [e40],
  .node 783421 1071681 [e1],
  .node 1048573 1077618 [],
  .node 524287 841447 [e40],
  .node 783421 857323 [],
  .node 524221 554143 [e2],
  .node 524287 753154 [],
  .node 524287 692656 [],
  .node 391711 524287 [e2],
  .node 524287 608525 [],
  .node 524287 547874 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k92 : check cfg257 s92 f92 [r92] = true := by decide
private theorem c92 : ¬ Viable cfg257 r92 :=
  close_chunk cfg257 r92 s92 f92 k92
    (closed_cons c62 (closed_cons c63 (closed_cons c91 (closed_cons c90 (closed_nil _)))))
private def r93 : St := ⟨16381,[733,1663,9397,12241,16381],0,⟨32451124896140832769083855037373723259096975512709365760,16292566206987160867240600724116694524194166305002773745⟩⟩
private def f93 : List St := [r58]
private def s93 : List Step := [
  .node 70256 702618 [e92,e4,e88,e2],
  .node 248646 2487049 [e2],
  .node 524287 5677842 [e1,e6,e46],
  .node 1048573 10346591 [e6,e46],
  .node 3405823 13853813 [e46],
  .node 4811263 18227611 [],
  .node 4811263 12605616 [],
  .node 3405823 6552009 [e46],
  .node 4811263 7121630 [],
  .node 4811263 5890018 [],
  .node 151423 1817344 [e88,e2,e28],
  .ref,
  .node 524287 2981456 [e1,e28],
  .node 1048573 3741300 [e28,e6],
  .node 1566847 4510613 [e6,e0],
  .node 3405823 4768412 [e0],
  .node 4194271 4902633 [e46],
  .node 4811263 4926021 [],
  .node 4194271 4568035 [],
  .node 3405823 3803745 [],
  .node 1566847 3450428 [e6],
  .node 3405823 3457976 [],
  .node 1566847 1877372 [],
  .node 391711 856196 [e2,e40],
  .node 524287 1227971 [e40,e1],
  .node 783421 1385173 [e1],
  .node 1048573 1506036 [],
  .node 1048573 1271478 [],
  .node 783421 876552 [],
  .node 524287 959899 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k93 : check cfg257 s93 f93 [r93] = true := by decide
private theorem c93 : ¬ Viable cfg257 r93 :=
  close_chunk cfg257 r93 s93 f93 k93
    (closed_cons c58 (closed_nil _))
private def r94 : St := ⟨12241,[37,127,733,1663,8191,12241],0,⟨210779026150611798978027071203829355546578780160,105842443452168448795242446968842238986947136785⟩⟩
private def f94 : List St := []
private def s94 : List Step := [
  .node 12241 73794 [e3,e23,e73],
  .node 16381 118144 [e23,e73,e92],
  .node 24481 157932 [e73,e4],
  .node 37591 202510 [e127,e4],
  .node 75181 277169 [e4],
  .node 131071 421799 [],
  .node 131071 287420 [],
  .node 131071 197618 [],
  .node 37591 131071 [e127,e92,e4],
  .node 75181 131071 [e92,e4],
  .node 97927 138884 [e4],
  .node 131071 193968 [],
  .node 131071 162160 [],
  .node 97927 131071 [e4],
  .node 131071 146667 [],
  .node 131071 133389 [],
  .node 97927 123233 [],
  .node 24481 98548 [e73],
  .node 37591 105079 [e127],
  .node 75181 116680 [],
  .node 37591 73119 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k94 : check cfg257 s94 f94 [r94] = true := by decide
private theorem c94 : ¬ Viable cfg257 r94 :=
  close_chunk cfg257 r94 s94 f94 k94
    (closed_nil _)
private def r95 : St := ⟨8191,[37,127,733,1663,6121,8191],0,⟨17217695323526531529000740990347112853012480,8646552034324683342475487866092822399064385⟩⟩
private def f95 : List St := [r93,r92,r94]
private def s95 : List Step := [
  .node 8191 49119 [e68,e32,e3,e73],
  .node 9397 72520 [e32,e3,e85],
  .node 13283 139934 [e3,e85,e23,e92,e4],
  .ref,
  .ref,
  .node 29043 326636 [e4,e14],
  .node 131071 522065 [e14],
  .node 262111 524287 [e26,e2],
  .node 524221 524287 [e2],
  .node 524287 651241 [],
  .node 524287 625962 [],
  .node 262111 348057 [],
  .node 97927 156743 [e4],
  .node 131071 217430 [],
  .node 131071 177925 [],
  .node 16381 130126 [e85],
  .node 23411 257087 [e4,e108],
  .node 131071 383781 [e108],
  .node 150343 487480 [],
  .node 150343 310118 [],
  .node 18793 118087 [],
  .ref,
  .node 16381 65480 [e73],
  .node 37591 61512 [],
  .node 37591 41862 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k95 : check cfg257 s95 f95 [r95] = true := by decide
private theorem c95 : ¬ Viable cfg257 r95 :=
  close_chunk cfg257 r95 s95 f95 k95
    (closed_cons c93 (closed_cons c92 (closed_cons c94 (closed_nil _))))
private def r96 : St := ⟨1663,[37,127,733,1531,1663],0,⟨112120896905138319966591736872960,56340451673835302977002503939435⟩⟩
private def f96 : List St := [r95]
private def s96 : List Step := [
  .node 1663 11677 [e86,e7,e68],
  .node 3061 18877 [e105,e7,e68],
  .node 6121 27293 [e7,e68,e32],
  .ref,
  .node 9397 30772 [e32,e85],
  .node 12241 44872 [e85,e23],
  .node 18793 63963 [e23],
  .node 24481 94984 [],
  .node 24481 58209 [],
  .node 18793 38692 [],
  .node 12241 35125 [e23],
  .node 24481 39409 [e73],
  .node 37591 37591 [],
  .node 8191 29436 [e68,e3],
  .node 9397 33194 [e3,e85],
  .node 16381 41630 [e85],
  .node 18793 53476 [],
  .node 18793 40315 [],
  .node 16381 34620 [],
  .node 9397 18897 [e85],
  .node 18793 18933 [],
  .node 8191 16334 [e68],
  .node 9397 15023 [],
  .node 9397 9397 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k96 : check cfg257 s96 f96 [r96] = true := by decide
private theorem c96 : ¬ Viable cfg257 r96 :=
  close_chunk cfg257 r96 s96 f96 k96
    (closed_cons c95 (closed_nil _))
private def r97 : St := ⟨1531,[13,37,127,733,1531],0,⟨67380346697799471133769072640,33878804373923814177391764245⟩⟩
private def f97 : List St := [r96]
private def s97 : List Step := [
  .node 1531 8191 [e25,e86,e87,e103,e7],
  .ref,
  .node 3061 8842 [e87,e103,e105,e7],
  .node 3301 9661 [e105,e7],
  .node 6121 11970 [e7],
  .node 8191 18431 [e32,e3],
  .node 12241 21098 [e3],
  .node 16381 23339 [],
  .node 16381 19026 [],
  .node 8191 13702 [],
  .node 3847 9185 [e105,e7],
  .node 6121 11024 [e7],
  .node 8191 17078 [e32,e3],
  .node 12241 18950 [e3],
  .node 16381 19996 [],
  .node 16381 17262 [],
  .node 8191 12763 [],
  .node 6121 9948 [e7,e68],
  .node 8191 13824 [e68,e32],
  .node 9397 11522 [],
  .node 12241 14286 [],
  .node 9397 9397 [],
  .node 8191 11277 [e68],
  .node 9397 9397 [],
  .node 3301 8191 [e7],
  .node 8191 8786 [],
  .node 3847 8191 [e7],
  .node 8191 8390 [],
  .node 8191 8241 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k97 : check cfg257 s97 f97 [r97] = true := by decide
private theorem c97 : ¬ Viable cfg257 r97 :=
  close_chunk cfg257 r97 s97 f97 k97
    (closed_cons c96 (closed_nil _))
private def r98 : St := ⟨383,[13,37,127,367,383],0,⟨59920912182077061857280,30189012677448077768315⟩⟩
private def f98 : List St := [r97]
private def s98 : List Step := [
  .node 383 3096 [e49,e69,e25],
  .node 733 5358 [e69,e25,e87,e103],
  .ref,
  .node 1663 7904 [],
  .node 3301 4760 [],
  .node 3847 4456 [],
  .node 1531 3880 [e25,e86,e87,e103],
  .node 1663 5061 [e86],
  .node 3061 6050 [],
  .node 3061 4159 [e87,e103],
  .node 3301 3301 [],
  .node 3847 3847 [],
  .node 3301 3301 [],
  .node 3847 3847 [],
  .node 1663 3804 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k98 : check cfg257 s98 f98 [r98] = true := by decide
private theorem c98 : ¬ Viable cfg257 r98 :=
  close_chunk cfg257 r98 s98 f98 k98
    (closed_cons c97 (closed_nil _))
private def r99 : St := ⟨367,[13,37,127,367],1,⟨156044042140825681920,78822487408480620805⟩⟩
private def f99 : List St := [r98]
private def s99 : List Step := [
  .node 367 1713 [e52,e112,e49,e144,e96,e130,e25],
  .ref,
  .node 443 2233 [e49,e25],
  .node 733 3605 [e25,e87],
  .node 1663 4944 [],
  .node 3301 3301 [],
  .node 1663 2521 [],
  .node 733 2235 [e144,e96,e130,e25],
  .node 761 2531 [e25],
  .node 1663 3064 [],
  .node 887 2390 [e25],
  .node 1663 2797 [],
  .node 1523 1898 [e25],
  .node 1663 2042 [],
  .node 1663 2445 [],
  .node 761 1768 [e25],
  .node 1663 1806 [],
  .node 887 1674 [e25],
  .node 1663 1680 [],
  .node 1523 1523 [],
  .node 1663 1726 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k99 : check cfg257 s99 f99 [r99] = true := by decide
private theorem c99 : ¬ Viable cfg257 r99 :=
  close_chunk cfg257 r99 s99 f99 k99
    (closed_cons c98 (closed_nil _))
private def r100 : St := ⟨127,[13,23,37,127],1,⟨424032723208765440,214775170050355915⟩⟩
private def f100 : List St := [r54,r99]
private def s100 : List Step := [
  .node 127 1168 [e120,e30,e124,e37,e52,e112,e144,e96,e148],
  .node 645 6223 [e25,e87,e103],
  .node 1663 8615 [e7],
  .node 8191 11689 [e68],
  .node 9397 9397 [],
  .node 3301 5885 [],
  .node 3847 5224 [],
  .node 277 2997 [e37,e34,e25],
  .ref,
  .node 1471 3763 [e25,e87],
  .node 1663 4864 [],
  .node 3301 3301 [],
  .node 1663 3656 [],
  .node 311 1495 [e37,e34],
  .node 367 3045 [e49],
  .node 733 6331 [],
  .node 1471 1504 [],
  .ref,
  .node 383 1680 [e34,e69,e25],
  .node 1471 1742 [e69,e25],
  .node 1531 1826 [e25],
  .node 1663 1921 [],
  .node 1663 1770 [],
  .node 1531 1722 [e25],
  .node 1663 1743 [],
  .node 1663 1684 [],
  .node 443 1269 [],
  .node 761 1011 [],
  .node 887 951 [],
  .node 1103 1103 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k100 : check cfg257 s100 f100 [r100] = true := by decide
private theorem c100 : ¬ Viable cfg257 r100 :=
  close_chunk cfg257 r100 s100 f100 k100
    (closed_cons c54 (closed_cons c99 (closed_nil _)))
private def r101 : St := ⟨103,[23,37,103],1,⟨344526587607121920,174187736340052435⟩⟩
private def f101 : List St := [r50]
private def s101 : List Step := [
  .node 142 1187 [e30,e37,e52,e112,⟨617,1,1,[103]⟩,e19,e96,e148],
  .node 561 5271 [e19,e34],
  .node 1764 14613 [e7],
  .node 8191 23508 [e3],
  .node 16381 26378 [],
  .node 1471 8191 [e145,e7],
  .node 7621 7621 [],
  .node 8191 9546 [],
  .ref,
  .node 383 1936 [e19,e34,e69],
  .node 823 2741 [e34,e69],
  .node 1471 3574 [e69],
  .node 1531 5046 [e86],
  .node 3061 6356 [e105],
  .node 6121 6439 [],
  .node 1531 3532 [e86],
  .node 3061 3723 [],
  .node 1471 2164 [e69],
  .node 1531 2728 [],
  .node 1531 2123 [],
  .node 443 1337 [e19],
  .node 823 1834 [e34],
  .node 1471 2093 [],
  .node 617 1143 [],
  .node 823 1392 [e96,e148],
  .node 887 973 [],
  .node 1103 1103 [],
  .node 887 891 [],
  .node 1103 1103 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k101 : check cfg257 s101 f101 [r101] = true := by decide
private theorem c101 : ¬ Viable cfg257 r101 :=
  close_chunk cfg257 r101 s101 f101 k101
    (closed_cons c50 (closed_nil _))
private def r102 : St := ⟨770047,[127,11743,13183,16381,19423,131071,524287,770047],0,⟨266193939579555917729656285447171349484071657695423526307102720,133644804559383917000826478291363347840274999386400002802920965⟩⟩
private def f102 : List St := []
private def s102 : List Step := [
  .node 1208206 19353210 [e71,e0,e118,e5],
  .node 3348481 26510462 [e0,e5],
  .node 4194271 48330364 [e5,e35,e8],
  .node 16777183 60851520 [e35,e8],
  .node 33548287 69908970 [e8],
  .node 33554167 82131733 [],
  .node 33554167 69907147 [],
  .node 33548287 52160895 [e8],
  .node 33554167 58667444 [],
  .node 33554167 52158526 [],
  .node 16777183 29348186 [],
  .node 4194271 27196278 [e118,e5],
  .node 13393927 27255643 [e5],
  .node 16777183 30422448 [],
  .node 16777183 29843983 [],
  .node 13393927 17714404 [e5],
  .node 16777183 17914556 [],
  .node 16777183 19787239 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k102 : check cfg257 s102 f102 [r102] = true := by decide
private theorem c102 : ¬ Viable cfg257 r102 :=
  close_chunk cfg257 r102 s102 f102 k102
    (closed_nil _)
private def r103 : St := ⟨524287,[47,127,11743,13183,16381,19423,131071,524287],0,⟨345684865851941590303015247682185200771992989651844464640,173554087684756796664134109075632198866140637372004569595⟩⟩
private def f103 : List St := [r102]
private def s103 : List Step := [
  .node 524287 7528145 [e114,e1,e135,e137,e71,e0],
  .ref,
  .node 1048573 13655596 [e135,e137,e71,e0,e118],
  .node 2478403 18224532 [e0],
  .node 4194271 26426320 [],
  .node 3079627 16529584 [e71,e0,e118],
  .node 3348481 21884895 [e0],
  .node 4194271 38721797 [e8],
  .node 33554167 39952400 [],
  .node 4194271 23005663 [e118],
  .node 13393927 21775846 [],
  .node 13393927 14333941 [],
  .node 3348481 16035957 [e0],
  .node 4194271 22060530 [],
  .node 4194271 17144196 [e118],
  .node 13393927 15307313 [],
  .node 13393927 13393927 [],
  .node 2478403 8130686 [e0],
  .node 4194271 9437450 [],
  .node 3079627 7775001 [e71,e0],
  .node 3348481 7989347 [e0],
  .node 4194271 9496829 [],
  .node 4194271 8961592 [],
  .node 3348481 7664032 [e0],
  .node 4194271 8814488 [],
  .node 4194271 8479350 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k103 : check cfg257 s103 f103 [r103] = true := by decide
private theorem c103 : ¬ Viable cfg257 r103 :=
  close_chunk cfg257 r103 s103 f103 k103
    (closed_cons c102 (closed_nil _))
private def r104 : St := ⟨19423,[47,127,11743,13183,16381,19423],0,⟨5030376863606821138863091585258155839575818240,2525568457186095906752765042779761569805898235⟩⟩
private def f104 : List St := [r103]
private def s104 : List Step := [
  .node 85740 1028971 [e4,e98,e2,e114],
  .node 247914 3471612 [e2,e114,e135,e137,e71],
  .ref,
  .node 770047 5120539 [e71,e0],
  .node 3348481 4679893 [e0],
  .node 4194271 4819393 [],
  .node 4194271 5316213 [],
  .node 2478403 3100067 [],
  .node 3079627 3079627 [],
  .node 3348481 3348481 [],
  .node 191299 2296017 [e2,e114],
  .node 524287 4218021 [e114,e1,e135,e137,e71],
  .node 770047 6929080 [e1,e71],
  .node 1048573 13123439 [e71],
  .node 3348481 15621935 [],
  .node 3348481 6969340 [],
  .node 1048573 5918623 [e135,e137,e71],
  .node 2478403 6116428 [],
  .node 3079627 5827555 [e71],
  .node 3348481 5363369 [],
  .node 3348481 5655696 [],
  .node 2478403 3980701 [],
  .node 3079627 3745792 [e71],
  .node 3348481 3348481 [],
  .node 3348481 3674031 [],
  .node 770047 3055129 [],
  .node 524287 1435193 [e114,e1],
  .node 770047 1655597 [e1],
  .node 1048573 1832395 [],
  .node 1048573 1529163 [],
  .node 770047 1103157 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k104 : check cfg257 s104 f104 [r104] = true := by decide
private theorem c104 : ¬ Viable cfg257 r104 :=
  close_chunk cfg257 r104 s104 f104 k104
    (closed_cons c103 (closed_nil _))
private def r105 : St := ⟨16381,[47,103,127,607,11743,16381],0,⟨19643309471481727213340269174472048640,9863443986352456282871691986650181915⟩⟩
private def f105 : List St := []
private def s105 : List Step := [
  .node 16381 100062 [e45,e24],
  .node 19423 143369 [e24,e4],
  .node 26161 219897 [e65,e4,e98],
  .node 52321 379317 [e4,e98],
  .node 131071 532188 [e98,e2],
  .node 155383 744754 [e2],
  .node 524287 975768 [e114],
  .node 770047 1030848 [],
  .node 524287 640557 [],
  .node 155383 501821 [],
  .node 131071 317072 [e98],
  .node 155383 382036 [],
  .node 155383 245366 [],
  .node 131071 175333 [e98],
  .node 155383 179954 [],
  .node 26161 122397 [e65],
  .node 52321 131071 [e4],
  .node 131071 159774 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k105 : check cfg257 s105 f105 [r105] = true := by decide
private theorem c105 : ¬ Viable cfg257 r105 :=
  close_chunk cfg257 r105 s105 f105 k105
    (closed_nil _)
private def r106 : St := ⟨8191,[47,103,127,367,607,8191],0,⟨102101399419879660472846254080,51275406423793280939215510505⟩⟩
private def f106 : List St := [r104,r105]
private def s106 : List Step := [
  .node 8191 45091 [e17,e10,e3,e45,e24],
  .node 11743 66309 [e10,e3,e45,e24],
  .node 13183 114158 [e3,e45],
  .node 16381 202253 [e45,e4],
  .ref,
  .node 131071 270782 [],
  .node 19423 174185 [e4,e98],
  .node 131071 223742 [e98],
  .node 155383 245329 [],
  .node 155383 178506 [],
  .ref,
  .node 19423 92674 [e24],
  .node 26161 109575 [e65],
  .node 52321 131071 [e4],
  .node 131071 138602 [],
  .node 26161 70054 [e65],
  .node 52321 76540 [],
  .node 13183 63068 [e3,e45],
  .node 16381 92860 [e45],
  .node 19423 131071 [e4],
  .node 131071 154356 [],
  .node 19423 86463 [],
  .node 16381 58514 [e45,e24],
  .node 19423 78127 [e24],
  .node 26161 86677 [e65],
  .node 52321 103701 [],
  .node 26161 59932 [e65],
  .node 52321 62194 [],
  .node 19423 55907 [e24],
  .node 26161 56684 [e65],
  .node 52321 57891 [],
  .node 26161 42177 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k106 : check cfg257 s106 f106 [r106] = true := by decide
private theorem c106 : ¬ Viable cfg257 r106 :=
  close_chunk cfg257 r106 s106 f106 k106
    (closed_cons c104 (closed_cons c105 (closed_nil _)))
private def r107 : St := ⟨751,[19,103,127,367,751],0,⟨15415443091894351492546560,7745035832969877531704615⟩⟩
private def f107 : List St := []
private def s107 : List Step := [
  .node 1383 14212 [e48,e7,e17,e10],
  .node 6007 18616 [e7,e17,e10],
  .node 8191 28909 [e17,e10,e3,e24],
  .node 11743 36371 [e10,e3,e24],
  .node 13183 47229 [e3],
  .node 16381 62165 [],
  .node 16381 44628 [e24],
  .node 26161 41572 [],
  .node 26161 31560 [],
  .node 13183 35374 [e3],
  .node 16381 43136 [],
  .node 16381 33894 [e24],
  .node 26161 27708 [],
  .node 26161 26161 [],
  .node 11743 21807 [e10],
  .node 13183 26584 [],
  .node 13183 20754 [],
  .node 8191 20634 [e17,e10,e3],
  .node 11743 24174 [e10,e3],
  .node 13183 28535 [e3],
  .node 16381 33380 [⟨28537,1,0,[19,751]⟩],
  .node 28537 28537 [],
  .node 16381 26716 [e24],
  .node 26161 26161 [],
  .node 13183 23264 [e3],
  .node 16381 25996 [],
  .node 16381 21765 [],
  .node 11743 15000 [e10],
  .node 13183 15723 [],
  .node 13183 14495 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k107 : check cfg257 s107 f107 [r107] = true := by decide
private theorem c107 : ¬ Viable cfg257 r107 :=
  close_chunk cfg257 r107 s107 f107 k107
    (closed_nil _)
private def r108 : St := ⟨733,[19,47,103,127,733],0,⟨15046456422141561164267520,7559402484110413090199045⟩⟩
private def f108 : List St := []
private def s108 : List Step := [
  .node 1448 14903 [e157,e7,e10],
  .node 3571 20461 [e7,e10],
  .node 8191 37189 [e10,e3,e24],
  .node 13183 51802 [e3],
  .node 16381 75759 [],
  .node 16381 48112 [e24],
  .node 26161 45662 [],
  .node 26161 31178 [],
  .node 13183 25077 [],
  .node 8191 21862 [e10,e3],
  .node 13183 25177 [e3],
  .node 16381 28494 [],
  .node 16381 23430 [],
  .node 13183 15406 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k108 : check cfg257 s108 f108 [r108] = true := by decide
private theorem c108 : ¬ Viable cfg257 r108 :=
  close_chunk cfg257 r108 s108 f108 k108
    (closed_nil _)
private def r109 : St := ⟨9859231,[1471,6007,524287,6749383,9859231],0,⟨24078520388551678039053322801555861778929309402877736867688611840,12088805838465740226633672425820000114630373177375502950749385415⟩⟩
private def f109 : List St := []
private def s109 : List Step := [
  .node 9859231 89398650 [e59,e5,e47,e66],
  .node 33545480 346333164 [e47,e66,e125],
  .node 105385955 1169236831 [e125],
  .node 315495391 1857710924 [],
  .node 88573465 965836460 [e125],
  .node 315495391 1391962552 [],
  .node 315495391 355008141 [],
  .node 18800492 191373820 [e47,e66],
  .node 49209343 313161482 [e66],
  .node 69693507 745590076 [e125],
  .node 315495391 976316773 [],
  .node 53995063 296440873 [],
  .node 49209343 109245241 [e66],
  .node 53995063 136954490 [],
  .node 53995063 106926014 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k109 : check cfg257 s109 f109 [r109] = true := by decide
private theorem c109 : ¬ Viable cfg257 r109 :=
  close_chunk cfg257 r109 s109 f109 k109
    (closed_nil _)
private def r110 : St := ⟨12050431,[103,6007,8191,524287,9859231,12050431],0,⟨42990082147178998067898553526395654265394690206741648191594168320,21583501873997748900154789236874915796206172101689037264339846655⟩⟩
private def f110 : List St := []
private def s110 : List Step := [
  .node 12050431 67782972 [e5,e99,e61,e47,e53],
  .node 16777183 102187797 [e99,e61,e47,e53],
  .node 19799071 149424493 [e61],
  .node 37925500 393218713 [e125],
  .node 315495391 419025808 [],
  .node 24100861 158022488 [e47,e53],
  .node 49209343 215760535 [e53],
  .node 54001663 323456530 [e125],
  .node 315495391 325097215 [],
  .node 54001663 208984193 [],
  .node 49209343 123571834 [e53],
  .node 54001663 152688152 [],
  .node 54001663 121318853 [],
  .node 19799071 79033769 [e61],
  .node 24100861 117597391 [],
  .node 24100861 88532582 [e47,e53],
  .node 49209343 104146800 [e53],
  .node 54001663 124089972 [],
  .node 54001663 101515193 [],
  .node 49209343 73317587 [e53],
  .node 54001663 80517707 [],
  .node 54001663 71428716 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k110 : check cfg257 s110 f110 [r110] = true := by decide
private theorem c110 : ¬ Viable cfg257 r110 :=
  close_chunk cfg257 r110 s110 f110 k110
    (closed_nil _)
private def r111 : St := ⟨6749383,[1471,6007,308101,524287,6749383],0,⟨2442230833857208963036200264032316287813220076662942597120,1226140845920512484861514293135032551182782224838377653465⟩⟩
private def f111 : List St := [r109]
private def s111 : List Step := [
  .node 6749383 46885337 [e129,e59,e5],
  .ref,
  .node 12050431 76744960 [e5,e61,e47,e66],
  .node 16777183 141448808 [e61,e47,e66],
  .node 33177393 342411084 [e47,e66],
  .node 101836507 1125705510 [],
  .node 86052642 935939572 [],
  .node 49209343 198508759 [e66],
  .node 53995063 313918527 [],
  .node 53995063 191656270 [],
  .node 24100861 112600664 [e47,e66],
  .node 49209343 146010813 [e66],
  .node 53995063 200128616 [],
  .node 53995063 142269345 [],
  .node 49209343 89226933 [e66],
  .node 53995063 109337224 [],
  .node 53995063 85780497 [],
  .node 16777183 65069625 [e47,e66],
  .node 49209343 70772130 [e66],
  .node 53995063 78949006 [],
  .node 53995063 68586452 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k111 : check cfg257 s111 f111 [r111] = true := by decide
private theorem c111 : ¬ Viable cfg257 r111 :=
  close_chunk cfg257 r111 s111 f111 k111
    (closed_cons c109 (closed_nil _))
private def r112 : St := ⟨9859231,[103,1471,6007,8191,524287,9859231],0,⟨3567513774375806449752054824789323259564029754845440245760,1791097917908309578317554719567699760797449659824535509505⟩⟩
private def f112 : List St := [r110]
private def s112 : List Step := [
  .node 9859231 46150262 [e59,e5,e99,e101],
  .ref,
  .node 16777183 59875628 [e99,e101,e47,e53],
  .node 19799071 66707575 [e101],
  .node 24097921 73793482 [],
  .node 24097921 62925503 [e47,e53],
  .node 49209343 67638754 [e53],
  .node 54001663 73855705 [],
  .node 54001663 65637158 [],
  .node 49209343 62588898 [e53],
  .node 54001663 65180100 [],
  .node 54001663 61207176 [],
  .node 19799071 47729786 [e101],
  .node 24097921 47424058 [],
  .node 24097921 45191234 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k112 : check cfg257 s112 f112 [r112] = true := by decide
private theorem c112 : ¬ Viable cfg257 r112 :=
  close_chunk cfg257 r112 s112 f112 k112
    (closed_cons c110 (closed_nil _))
private def r113 : St := ⟨524287,[103,1471,6007,8191,308101,524287],0,⟨361844997092654524181199390052827974791954358599680,181667101410678944262240606753985149632608228757855⟩⟩
private def f113 : List St := [r111,r112]
private def s113 : List Step := [
  .node 2759500 33199798 [⟨6749383,3,0,[103,8191]⟩,e129,e59,e5,e99,e101],
  .ref,
  .ref,
  .node 12050431 43093635 [e5,e99,e61],
  .node 16777183 54829913 [e99,e61,e47,e53],
  .node 19799071 59399630 [e61],
  .node 24100861 78827722 [],
  .node 24100861 67656579 [e47,e53],
  .node 49209343 73140233 [e53],
  .node 54001663 80250576 [],
  .node 54001663 71260373 [],
  .node 49209343 56111701 [e53],
  .node 54001663 56665229 [],
  .node 54001663 54998621 [],
  .node 19799071 43868119 [e61],
  .node 24100861 53629746 [],
  .node 24100861 50639085 [e47],
  .node 49209343 50935062 [],
  .node 16777183 39755738 [e99,e101],
  .node 19799071 39787408 [e101],
  .node 24097921 33946156 [],
  .node 24097921 36554967 [],
  .node 19799071 30718057 [e101],
  .node 24097921 24097921 [],
  .node 24097921 28730135 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k113 : check cfg257 s113 f113 [r113] = true := by decide
private theorem c113 : ¬ Viable cfg257 r113 :=
  close_chunk cfg257 r113 s113 f113 k113
    (closed_cons c111 (closed_cons c112 (closed_nil _)))
private def r114 : St := ⟨1048573,[103,127,1213,1471,6007,1048447,1048573],0,⟨1291142079542559272840343898547491248385569665356325191680,648228813093935553542062975814013892368456387741222568505⟩⟩
private def f114 : List St := []
private def s114 : List Step := [
  .node 1048573 8236922 [e94,e72,e9,e54],
  .node 1212103 13719745 [e9],
  .node 2508200 30169262 [⟨24412447,5,0,[127,6007]⟩],
  .node 24412447 25330049 [],
  .node 1237441 13459783 [e9,e62,e54,e59],
  .node 2406244 28940148 [e62,e54,e59],
  .node 86764337 1133237631 [⟨228393343,7,0,[1213,1471]⟩,⟨532610821,1,0,[127,2096893]⟩,⟨635961343,19,0,[1213]⟩],
  .node 228393343 1610119757 [⟨532610821,1,0,[127,2096893]⟩],
  .node 532610821 1846221464 [⟨1827146743,3,0,[228393343]⟩],
  .node 1827146743 1852668517 [],
  .node 532610821 1147896613 [⟨635961343,19,0,[1213]⟩],
  .node 635961343 1400724363 [],
  .node 635961343 1330862830 [],
  .node 5978143 40424805 [],
  .node 12050431 36181162 [e61],
  .node 24100861 40212367 [],
  .node 2474881 24616138 [e54,e59],
  .node 5978143 31229597 [],
  .node 12050431 29666218 [e61],
  .node 24100861 31102660 [],
  .node 5978143 13807028 [],
  .node 12050431 13782160 [],
  .node 2096893 11449433 [e54],
  .node 5978143 11258524 [],
  .node 5978143 7325407 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k114 : check cfg257 s114 f114 [r114] = true := by decide
private theorem c114 : ¬ Viable cfg257 r114 :=
  close_chunk cfg257 r114 s114 f114 k114
    (closed_nil _)
private def r115 : St := ⟨524287,[103,127,1213,1471,6007,8191,524287],0,⟨1174432483699081876070909601537244077584547840,589634897032722854720499468531374937545182355⟩⟩
private def f115 : List St := [r114]
private def s115 : List Step := [
  .node 524287 3881200 [e11,e1,e94,e72],
  .node 1048447 5276367 [e1,e94,e72,e9],
  .ref,
  .node 1212103 6563372 [e9],
  .node 2096893 8879467 [],
  .node 1237441 6503284 [e9,e62,e54],
  .node 2096893 8769843 [e62,e54],
  .node 2474881 12444702 [e54,e59],
  .node 5978143 12547213 [],
  .node 12050431 12526673 [],
  .node 5978143 7738639 [],
  .node 2474881 8326616 [e54],
  .node 5978143 7229288 [],
  .node 5978143 5978143 [],
  .node 2096893 6432509 [e54],
  .node 5978143 5978143 [],
  .node 1048573 5276139 [e94,e72],
  .node 1212103 6562961 [],
  .node 1237441 6502880 [e62,e54],
  .node 2474881 8325954 [e54],
  .node 5978143 7228539 [],
  .node 5978143 5978143 [],
  .node 1212103 4313258 [],
  .node 1237441 4287226 [e62],
  .node 2474881 5010537 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k115 : check cfg257 s115 f115 [r115] = true := by decide
private theorem c115 : ¬ Viable cfg257 r115 :=
  close_chunk cfg257 r115 s115 f115 k115
    (closed_cons c114 (closed_nil _))
private def r116 : St := ⟨308101,[103,1471,6007,8191,308101],0,⟨690164560494717644083403377633720349868687360,346503158404993723403862019760141200587861665⟩⟩
private def f116 : List St := [r113]
private def s116 : List Step := [
  .node 440579 4407619 [e2,e11,e94,e72],
  .ref,
  .node 1048447 7604520 [e94,e72,e9],
  .node 2036943 16326691 [e9,e129],
  .node 71247537 610722945 [],
  .node 9859231 20588449 [],
  .node 1969183 15782572 [e9,e62,e129,e59],
  .node 32332514 266735352 [⟨158392447,7,0,[1237441]⟩],
  .node 158392447 337854351 [],
  .node 9637178 77799468 [e129,e59],
  .node 427894262 3430523819 [e13],
  .node 2147483647 5358068775 [],
  .node 48122663 403146838 [],
  .node 9859231 19730655 [e59],
  .node 12050431 24808059 [e61],
  .node 24100861 25053105 [],
  .node 12050431 17599485 [],
  .node 2096893 11931589 [e129],
  .node 9859231 12593353 [e59],
  .node 12050431 12785365 [],
  .node 1212103 5540985 [],
  .node 1237441 5476903 [e62],
  .node 2474881 7571314 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k116 : check cfg257 s116 f116 [r116] = true := by decide
private theorem c116 : ¬ Viable cfg257 r116 :=
  close_chunk cfg257 r116 s116 f116 k116
    (closed_cons c113 (closed_nil _))
private def r117 : St := ⟨6007,[103,127,1213,1471,6007],0,⟨273443871107669984007000364721111040,137302094957545342274664095461895315⟩⟩
private def f117 : List St := [r116,r115]
private def s117 : List Step := [
  .node 7836 92150 [e7,e10,e24],
  .node 181309 2176088 [e109,e14,e171,e2,e11,e94,e72],
  .node 1290634 15506356 [e54,e59],
  .node 5978143 16485323 [],
  .node 12050431 16449884 [],
  .node 588148 7061682 [e94,e72,e54],
  .node 1212103 11437724 [],
  .node 1237441 11220916 [e62,e54],
  .node 2474881 20528272 [e54,e59],
  .node 5978143 25011173 [],
  .node 12050431 24743381 [e61],
  .node 24100861 24909401 [],
  .node 5978143 10778944 [],
  .node 5978143 5978143 [],
  .ref,
  .ref,
  .node 1048447 2631180 [e94,e72,e9],
  .node 1212103 2676889 [e9],
  .node 2096893 2875746 [],
  .node 1237441 2664839 [e9,e62],
  .node 2096893 2858388 [e62],
  .node 2474881 3014075 [],
  .node 2474881 2716973 [],
  .node 2096893 2772464 [],
  .node 1212103 2070148 [],
  .node 1237441 2052206 [],
  .node 19326 208658 [e4],
  .node 131071 297798 [],
  .node 26161 113806 [e65],
  .node 52321 131071 [e4],
  .node 131071 156305 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k117 : check cfg257 s117 f117 [r117] = true := by decide
private theorem c117 : ¬ Viable cfg257 r117 :=
  close_chunk cfg257 r117 s117 f117 k117
    (closed_cons c116 (closed_cons c115 (closed_nil _)))
private def r118 : St := ⟨1213,[23,103,127,751,1213],0,⟨30919357422403053176267735040,15538420104886169203532214395⟩⟩
private def f118 : List St := [r117]
private def s118 : List Step := [
  .node 1213 10476 [e34,e48,e7],
  .node 3400 36366 [e48,e7,e10,e24],
  .ref,
  .node 8191 78482 [e10,e3,e24],
  .node 13183 131071 [e3,e4],
  .node 28508 383858 [e4,⟨190753,1,0,[127,751]⟩,e171],
  .node 131071 524287 [⟨190753,1,0,[127,751]⟩,e171,e2],
  .node 190753 540432 [e2],
  .node 524287 652538 [],
  .node 308101 524287 [e2],
  .node 524287 583406 [],
  .node 524287 592414 [],
  .node 190753 384332 [],
  .node 308101 322969 [],
  .node 131071 155748 [],
  .node 16381 130640 [e24],
  .node 26161 145159 [e65,e4],
  .node 52321 200895 [e4],
  .node 131071 284712 [],
  .node 131071 186459 [],
  .node 26161 87202 [e65],
  .node 52321 104643 [],
  .node 13183 50219 [],
  .node 26161 30222 [],
  .node 6007 12688 [e7],
  .node 8191 18017 [e10,e3],
  .node 13183 19443 [e3],
  .node 16381 20396 [],
  .node 16381 18384 [],
  .node 8191 14076 [e10],
  .node 13183 14319 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k118 : check cfg257 s118 f118 [r118] = true := by decide
private theorem c118 : ¬ Viable cfg257 r118 :=
  close_chunk cfg257 r118 s118 f118 k118
    (closed_cons c117 (closed_nil _))
private def r119 : St := ⟨751,[23,103,127,607,751],0,⟨25468992934434145944207360,12809909402214484091947415⟩⟩
private def f119 : List St := [r118]
private def s119 : List Step := [
  .node 751 6517 [e19,e55,e34,e48],
  .node 1713 17721 [e48,e7],
  .node 6007 25136 [e7,e45],
  .node 8191 43517 [e3,e45],
  .node 16381 55889 [e45,⟨55843,2,0,[23,607]⟩],
  .node 19423 73518 [],
  .node 55843 55843 [],
  .node 19423 53507 [],
  .node 19423 27131 [],
  .node 8191 27136 [e3,e45],
  .node 16381 31238 [e45],
  .node 19423 35945 [],
  .node 19423 29477 [],
  .ref,
  .node 1471 9098 [e48,e7],
  .node 6007 10442 [e7],
  .node 8191 14526 [e10],
  .node 13183 14905 [],
  .node 8191 11697 [],
  .node 6007 6658 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k119 : check cfg257 s119 f119 [r119] = true := by decide
private theorem c119 : ¬ Viable cfg257 r119 :=
  close_chunk cfg257 r119 s119 f119 k119
    (closed_cons c118 (closed_nil _))
private def r120 : St := ⟨367,[19,47,103,127,367],0,⟨20499259430710573793280,10312963825525802305865⟩⟩
private def f120 : List St := [r106,r108,r107]
private def s120 : List Step := [
  .node 486 5586 [e82,e49,e33,e19,e157],
  .node 2454 25759 [e7,e17,e10,e45],
  .ref,
  .node 11743 32998 [e10,e45,e24],
  .node 13183 44015 [e45],
  .node 19423 56911 [],
  .node 19423 39751 [e24],
  .node 26161 32355 [],
  .node 26161 26478 [],
  .node 13183 32015 [e45],
  .node 19423 38208 [],
  .node 19423 28047 [e24],
  .node 26161 26161 [],
  .ref,
  .ref,
  .node 1191 12195 [e157,e7,e17],
  .node 3571 14815 [e7,e17],
  .node 8191 23929 [e17,e3],
  .node 11743 30053 [e3],
  .node 16381 36806 [],
  .node 16381 27045 [],
  .node 11743 16231 [],
  .node 8191 17194 [e17,e3],
  .node 11743 18954 [e3],
  .node 16381 19729 [],
  .node 16381 17367 [],
  .node 11743 12314 [],
  .node 3571 4877 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k120 : check cfg257 s120 f120 [r120] = true := by decide
private theorem c120 : ¬ Viable cfg257 r120 :=
  close_chunk cfg257 r120 s120 f120 k120
    (closed_cons c106 (closed_cons c108 (closed_cons c107 (closed_nil _))))
private def r121 : St := ⟨607,[23,47,103,127,607],0,⟨33868341668130513223680,17057136354480005448665⟩⟩
private def f121 : List St := [r119]
private def s121 : List Step := [
  .node 607 3490 [e33,e19,e55,e34,e122],
  .ref,
  .node 823 6057 [e55,e34,e122],
  .node 1213 9337 [e34,e122,e7,⟨8647,3,0,[23,47]⟩],
  .node 2436 25554 [e7],
  .node 8191 44569 [e3],
  .node 16381 57637 [],
  .node 2161 13152 [e7],
  .node 8191 20568 [e3],
  .node 16381 21972 [],
  .node 8191 12095 [⟨8647,3,0,[23,47]⟩],
  .node 8647 10076 [],
  .node 8647 8647 [],
  .node 1471 8227 [e7],
  .node 8191 10296 [],
  .node 2161 6733 [],
  .node 1213 4899 [e34,e122],
  .node 1471 7344 [],
  .node 2161 5068 [],
  .node 1471 4575 [],
  .node 2161 3093 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k121 : check cfg257 s121 f121 [r121] = true := by decide
private theorem c121 : ¬ Viable cfg257 r121 :=
  close_chunk cfg257 r121 s121 f121 k121
    (closed_cons c119 (closed_nil _))
private def r122 : St := ⟨13183,[733,4831,6007,8191,13183],0,⟨42128857166489238793065635335530174983700480,21151758526150144271697176405709178901719835⟩⟩
private def f122 : List St := []
private def s122 : List Step := [
  .node 32789 374795 [e4,e151,e14],
  .node 131071 524785 [e151,e14,e2],
  .node 154591 731805 [e14,e2],
  .node 262111 953695 [e26,e2],
  .node 524221 1124117 [e2],
  .node 524287 1596771 [e1,e149],
  .node 1048573 1749185 [e149],
  .node 1236727 1907244 [],
  .node 1236727 1678199 [],
  .node 524287 1311440 [e1,e149],
  .node 1048573 1368624 [e149],
  .node 1236727 1398453 [],
  .node 1236727 1324779 [],
  .node 524287 953660 [],
  .node 262111 629878 [e26,e2],
  .node 524221 656335 [e2],
  .node 524287 875549 [],
  .node 524287 787577 [],
  .node 524287 629863 [],
  .node 154591 494742 [e14],
  .node 262111 524287 [e26,e2],
  .node 524221 524287 [e2],
  .node 524287 635820 [],
  .node 524287 609854 [],
  .node 262111 419929 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k122 : check cfg257 s122 f122 [r122] = true := by decide
private theorem c122 : ¬ Viable cfg257 r122 :=
  close_chunk cfg257 r122 s122 f122 k122
    (closed_nil _)
private def r123 : St := ⟨6007,[103,733,4831,6007],0,⟨390069990866292923798289209528156160,195882348286015388809435373017463195⟩⟩
private def f123 : List St := [r122]
private def s123 : List Step := [
  .node 6007 38213 [e7,e75,e10],
  .node 9402 114580 [e75,e10,e3],
  .node 351416 3515331 [e2,e11,e72],
  .node 1065793 12802301 [e72,⟨6749383,3,0,[103,8191]⟩,⟨8806261,1,0,[733,6007]⟩],
  .node 7683514 77391940 [e5],
  .node 16777183 143662349 [],
  .node 6749383 12480342 [⟨8806261,1,0,[733,6007]⟩],
  .node 8806261 9664242 [],
  .node 8806261 11264110 [],
  .node 1048447 5288513 [e72,e9],
  .node 1237441 7388445 [e9,e62],
  .node 2096893 13204027 [e62],
  .node 4932125 39640072 [],
  .node 2474881 11787033 [],
  .node 2096893 7072162 [],
  .node 1237441 3928187 [e62],
  .node 2474881 4884230 [],
  .ref,
  .node 22072 241027 [e4,e151,e109],
  .node 131071 354403 [e151,e109],
  .node 154591 438099 [e109],
  .node 210943 524287 [e2],
  .node 524287 529791 [],
  .node 210943 410198 [],
  .node 154591 280193 [e109],
  .node 210943 313243 [],
  .node 210943 249938 [],
  .node 9661 75579 [e10],
  .node 20378 176774 [e4],
  .node 131071 265774 [],
  .node 13183 59925 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k123 : check cfg257 s123 f123 [r123] = true := by decide
private theorem c123 : ¬ Viable cfg257 r123 :=
  close_chunk cfg257 r123 s123 f123 k123
    (closed_cons c122 (closed_nil _))
private def r124 : St := ⟨751,[103,151,733,751],0,⟨13436485584972414119690895360,6749951189768542951509148835⟩⟩
private def f124 : List St := [r123]
private def s124 : List Step := [
  .node 1661 13727 [e142,e48,e7,e10],
  .node 4831 21287 [e48,e7,e75,e10],
  .ref,
  .node 8191 39411 [e75,e10,e3],
  .node 9661 66564 [e10,e3],
  .node 13183 131071 [e3,e4],
  .node 30856 349751 [e4],
  .node 131071 524287 [e2],
  .node 524287 572456 [],
  .node 131071 134449 [],
  .node 16381 112126 [],
  .node 13183 56217 [e3],
  .node 16381 85589 [],
  .node 16381 51897 [],
  .node 9661 29378 [e10],
  .node 13183 40721 [],
  .node 13183 26670 [],
  .node 6007 19215 [e7,e10],
  .node 8191 33984 [e10,e3],
  .node 13183 45788 [e3],
  .node 16381 63551 [],
  .node 16381 42880 [],
  .node 13183 22674 [],
  .node 8191 21705 [e10,e3],
  .node 13183 25890 [e3],
  .node 16381 30445 [],
  .node 16381 23625 [],
  .node 13183 13918 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k124 : check cfg257 s124 f124 [r124] = true := by decide
private theorem c124 : ¬ Viable cfg257 r124 :=
  close_chunk cfg257 r124 s124 f124 k124
    (closed_cons c123 (closed_nil _))
private def r125 : St := ⟨4831,[367,751,823,4831],0,⟨72885941468102786024127300894720,36612849501727444627508314422935⟩⟩
private def f125 : List St := []
private def s125 : List Step := [
  .node 4831 15243 [e48,e7,e75,e17],
  .node 6007 22324 [e7,e75,e17],
  .node 8191 42324 [e75,e17,e3],
  .node 9661 75319 [e17,e3],
  .node 14994 159048 [e3,e4],
  .node 177142 1771724 [e2,e165],
  .node 524287 3211246 [e1,e165],
  .node 1048573 4311599 [e165],
  .node 1685503 5479713 [],
  .node 1685503 3817313 [],
  .node 1685503 1794676 [],
  .node 131071 210017 [],
  .node 16381 131071 [e4],
  .node 131071 139423 [],
  .node 11743 66173 [e3],
  .node 16381 111019 [],
  .node 16381 57068 [],
  .node 9661 31391 [e17],
  .node 11743 47144 [],
  .node 11743 29282 [],
  .node 8191 24830 [e75,e17,e3],
  .node 9661 33419 [e17,e3],
  .node 11743 46712 [e3],
  .node 16381 65347 [],
  .node 16381 41984 [],
  .node 11743 31488 [e3],
  .node 16381 38981 [],
  .node 16381 28506 [],
  .node 9661 18880 [e17],
  .node 11743 23798 [],
  .node 11743 16925 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k125 : check cfg257 s125 f125 [r125] = true := by decide
private theorem c125 : ¬ Viable cfg257 r125 :=
  close_chunk cfg257 r125 s125 f125 k125
    (closed_nil _)
private def r126 : St := ⟨367,[47,103,151,367],0,⟨24342870573968806379520,12261870375231465733745⟩⟩
private def f126 : List St := [r124,r125]
private def s126 : List Step := [
  .node 367 2637 [e49,e33,e19],
  .node 733 4792 [e33,e19],
  .ref,
  .node 1391 11442 [e142,e7],
  .node 4831 16255 [e7,e75],
  .node 8191 27021 [e75,e3],
  .node 9661 37513 [e3],
  .node 16381 48655 [],
  .node 16381 32260 [],
  .node 9661 20584 [],
  .node 8191 17329 [e3],
  .node 16381 17584 [],
  .node 751 4700 [e19],
  .node 1331 10932 [e142,e48,e7],
  .ref,
  .node 6007 14151 [e7,e17],
  .node 8191 22560 [e17,e3],
  .node 11743 27925 [e3],
  .node 16381 33664 [],
  .node 16381 24910 [],
  .node 11743 15189 [],
  .node 8191 16401 [e17,e3],
  .node 11743 18206 [e3],
  .node 16381 18909 [],
  .node 16381 16406 [],
  .node 823 4399 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k126 : check cfg257 s126 f126 [r126] = true := by decide
private theorem c126 : ¬ Viable cfg257 r126 :=
  close_chunk cfg257 r126 s126 f126 k126
    (closed_cons c124 (closed_cons c125 (closed_nil _)))
private def r127 : St := ⟨367,[19,47,103,367],0,⟨160150464302426357760,81204439571069309495⟩⟩
private def f127 : List St := []
private def s127 : List Step := [
  .node 367 830 [e82,e49,e33,e19],
  .node 607 946 [e49,e33,e19],
  .node 733 1108 [e33,e19],
  .node 751 1511 [e19,e55],
  .node 823 1961 [e55],
  .node 1213 2457 [],
  .node 1213 1646 [],
  .node 823 1414 [e55],
  .node 1213 1571 [],
  .node 751 1088 [e19],
  .node 823 1382 [e55],
  .node 1213 1551 [],
  .node 823 1023 [],
  .node 733 868 [e33,e19],
  .node 751 943 [e19],
  .node 823 1104 [],
  .node 823 893 [],
  .node 751 860 [e19],
  .node 823 881 [],
  .node 823 832 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k127 : check cfg257 s127 f127 [r127] = true := by decide
private theorem c127 : ¬ Viable cfg257 r127 :=
  close_chunk cfg257 r127 s127 f127 k127
    (closed_nil _)
private def r128 : St := ⟨103,[19,23,47,103],0,⟨435191479082680320,221265502918444985⟩⟩
private def f128 : List St := [r120,r121,r126,r127]
private def s128 : List Step := [
  .node 103 647 [e21,e44,e37,e82],
  .node 208 2216 [e37,e82,e33,e19,e34,e154,e122],
  .ref,
  .ref,
  .node 751 3144 [e19,e34,e154],
  .node 823 5085 [e34,e154],
  .node 1471 7772 [e48],
  .node 6007 8191 [e7],
  .node 8191 8388 [],
  .node 1747 5739 [],
  .node 1471 3998 [],
  .node 1747 2947 [],
  .node 823 3033 [e34,e154,e122],
  .node 1471 3820 [e157],
  .node 3571 3571 [],
  .node 1747 2788 [],
  .node 2161 2530 [],
  .node 1471 2538 [],
  .node 1747 1782 [],
  .node 2161 2161 [],
  .node 165 1390 [e37,e33,e19],
  .ref,
  .node 751 1808 [e19,e34],
  .node 823 2493 [e34],
  .node 1471 3163 [],
  .node 1471 1958 [],
  .node 823 1762 [e34],
  .node 1471 1886 [],
  .ref,
  .node 607 662 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k128 : check cfg257 s128 f128 [r128] = true := by decide
private theorem c128 : ¬ Viable cfg257 r128 :=
  close_chunk cfg257 r128 s128 f128 k128
    (closed_cons c120 (closed_cons c121 (closed_cons c126 (closed_cons c127 (closed_nil _)))))
private def r129 : St := ⟨47,[13,19,23,47],0,⟨4184533452718080,2148208766198495⟩⟩
private def f129 : List St := [r128]
private def s129 : List Step := [
  .node 47 363 [e38,e21,e44],
  .ref,
  .node 127 705 [e44,e37,e82],
  .node 151 1320 [e37,e33],
  .node 367 2061 [e49,e33,e25],
  .node 733 2866 [e33,e25],
  .node 751 4635 [e25,e87],
  .node 1663 6425 [e142,e48],
  .node 4831 7003 [e48],
  .node 6007 7414 [],
  .node 6007 6539 [],
  .node 3301 3867 [],
  .node 1663 3463 [],
  .node 751 2840 [e25],
  .node 1663 3425 [],
  .node 1663 2192 [],
  .node 751 1602 [e34],
  .node 1471 1638 [],
  .node 367 873 [e82,e49,e33],
  .node 607 980 [e49,e33],
  .node 733 1105 [e33],
  .node 751 1359 [e55],
  .node 1213 1446 [],
  .node 751 1092 [],
  .node 733 917 [e33],
  .node 751 990 [],
  .node 751 910 [],
  .node 607 735 [],
  .node 151 518 [e37],
  .node 367 602 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k129 : check cfg257 s129 f129 [r129] = true := by decide
private theorem c129 : ¬ Viable cfg257 r129 :=
  close_chunk cfg257 r129 s129 f129 k129
    (closed_cons c128 (closed_nil _))
private def r130 : St := ⟨103,[19,23,103],1,⟨9066489147555840,4707776657839255⟩⟩
private def f130 : List St := []
private def s130 : List Step := [
  .node 103 239 [e117,e21,e120,e44,e30,⟨227,2,1,[19]⟩],
  .node 113 243 [e21],
  .node 127 477 [e37],
  .node 367 530 [],
  .node 127 391 [e120,e44,e30,⟨227,2,1,[19]⟩,e37,e52],
  .node 137 437 [e44],
  .node 151 684 [⟨547,2,0,[137]⟩],
  .node 547 746 [],
  .node 151 527 [e30,e37,e52],
  .node 191 727 [e37],
  .node 367 907 [e49,e19],
  .node 733 964 [e19],
  .node 823 1023 [],
  .node 823 931 [],
  .node 367 591 [e52],
  .node 383 723 [],
  .node 383 582 [],
  .node 191 491 [e37],
  .node 367 537 [],
  .node 227 358 [],
  .node 367 397 [e52],
  .node 383 402 [],
  .node 383 393 [],
  .node 137 212 [e44],
  .node 151 307 [],
  .node 151 297 [e30],
  .node 191 367 [e37],
  .node 367 367 [],
  .node 191 261 [],
  .node 227 227 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k130 : check cfg257 s130 f130 [r130] = true := by decide
private theorem c130 : ¬ Viable cfg257 r130 :=
  close_chunk cfg257 r130 s130 f130 k130
    (closed_nil _)
private def r131 : St := ⟨37,[13,23,37],1,⟨3312755650068480,1691143071262645⟩⟩
private def f131 : List St := [r41,r42,r101,r100]
private def s131 : List Step := [
  .node 59 487 [e83,e38,e21,e120,e30,e124,e37,e52,e112],
  .node 326 2861 [e37,e52,e148,e34,e25,⟨2207,5,1,[23]⟩],
  .ref,
  .ref,
  .node 1103 3175 [e25],
  .node 1663 4656 [],
  .node 1471 3780 [e25],
  .node 1663 5280 [],
  .node 1663 3645 [⟨2207,5,1,[23]⟩],
  .node 2207 2911 [],
  .node 2207 2207 [],
  .ref,
  .ref,
  .node 137 657 [⟨547,2,0,[137]⟩],
  .node 547 730 [],
  .node 191 715 [e37],
  .node 367 945 [e49],
  .node 733 1047 [],
  .node 311 401 [e37],
  .node 367 442 [],
  .node 367 547 [e52,e112],
  .node 383 698 [],
  .node 443 443 [],
  .node 383 536 [],
  .node 443 443 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k131 : check cfg257 s131 f131 [r131] = true := by decide
private theorem c131 : ¬ Viable cfg257 r131 :=
  close_chunk cfg257 r131 s131 f131 k131
    (closed_cons c41 (closed_cons c42 (closed_cons c101 (closed_cons c100 (closed_nil _)))))
private def r132 : St := ⟨16381,[103,127,191,6007,9343,16381],0,⟨7099587498408697772258196025379624488796160,3564583558571668231217307241289740857268415⟩⟩
private def f132 : List St := []
private def s132 : List Step := [
  .node 19627 254600 [e24,e159,e4,e109],
  .node 78590 785965 [e4,e2],
  .node 196281 2355817 [e2],
  .node 524287 4393641 [e1,e0],
  .node 1048573 6270303 [e0],
  .node 4194271 6834079 [],
  .node 4194271 4428726 [],
  .node 524287 1109483 [e1],
  .node 1048573 1122524 [],
  .node 78691 290488 [e4],
  .node 131071 447839 [],
  .node 131071 354401 [e109],
  .node 210943 399707 [e140],
  .node 388111 388111 [],
  .node 210943 265594 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k132 : check cfg257 s132 f132 [r132] = true := by decide
private theorem c132 : ¬ Viable cfg257 r132 :=
  close_chunk cfg257 r132 s132 f132 k132
    (closed_nil _)
private def r133 : St := ⟨9343,[103,127,191,6007,8191,9343],0,⟨433377334782608825067647175276500090880,217604759085017290227538443397212676715⟩⟩
private def f133 : List St := [r132]
private def s133 : List Step := [
  .node 9343 129145 [e10,e3,e24,e159],
  .node 27669 371233 [e4,e14],
  .node 131071 524287 [e14,e140,e2],
  .node 262111 566921 [e140,e26,e2],
  .node 388111 524287 [e26,e2],
  .node 524221 524287 [e2],
  .node 524287 671606 [],
  .node 524287 635852 [],
  .node 524221 574723 [e2],
  .node 524287 703197 [],
  .node 524287 670495 [],
  .node 388111 511715 [],
  .node 524287 566910 [],
  .node 262111 404951 [e140],
  .node 388111 388111 [],
  .ref,
  .node 26161 142953 [e65,e4],
  .node 52321 196694 [e4],
  .node 131071 277707 [e14],
  .node 262111 281052 [],
  .node 131071 182835 [],
  .node 78691 118514 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k133 : check cfg257 s133 f133 [r133] = true := by decide
private theorem c133 : ¬ Viable cfg257 r133 :=
  close_chunk cfg257 r133 s133 f133 k133
    (closed_cons c132 (closed_nil _))
private def r134 : St := ⟨8191,[73,103,127,191,6007,8191],0,⟨46380279835467554052616350093803520,23290673133363725808363314074410005⟩⟩
private def f134 : List St := [r133]
private def s134 : List Step := [
  .node 8191 60016 [e31,e10,e3,e29,e24],
  .ref,
  .node 13183 96702 [e3,e29,e174],
  .node 16381 153244 [e29,e174,e4,e39],
  .node 35474 410283 [e4],
  .node 131071 583694 [e2],
  .node 524287 716674 [],
  .node 74167 154265 [e4],
  .node 131071 201756 [],
  .node 131071 190332 [e39],
  .node 149503 201329 [],
  .node 149503 154014 [],
  .node 18541 131071 [e4],
  .node 131071 142533 [],
  .node 74167 82367 [],
  .node 16381 86393 [e29,e24,e174,e159],
  .node 18541 117692 [e159],
  .node 78691 100753 [],
  .node 26161 99328 [e65],
  .node 52321 122604 [],
  .node 74167 74167 [],
  .node 78691 78691 [],
  .node 18541 68487 [],
  .node 26161 61835 [e65],
  .node 52321 64780 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k134 : check cfg257 s134 f134 [r134] = true := by decide
private theorem c134 : ¬ Viable cfg257 r134 :=
  close_chunk cfg257 r134 s134 f134 k134
    (closed_cons c133 (closed_nil _))
private def r135 : St := ⟨8191,[73,103,127,191,751,8191],0,⟨7719753634398727372273027645440,3877255390937860131240771445715⟩⟩
private def f135 : List St := []
private def s135 : List Step := [
  .node 8191 32750 [e31,e10,e3,e29,e24],
  .node 9343 46264 [e10,e3,e24],
  .node 13183 65386 [e3],
  .node 16381 97975 [],
  .node 16381 60504 [e24],
  .node 26161 62457 [e65],
  .node 52321 65636 [],
  .node 26161 43733 [],
  .node 13183 41300 [e3,e29],
  .node 16381 52286 [e29],
  .node 18541 56956 [],
  .node 18541 42262 [],
  .node 16381 39298 [e29,e24],
  .node 18541 39773 [],
  .node 26161 34948 [],
  .node 18541 30943 [],
  .node 26161 27590 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k135 : check cfg257 s135 f135 [r135] = true := by decide
private theorem c135 : ¬ Viable cfg257 r135 :=
  close_chunk cfg257 r135 s135 f135 k135
    (closed_nil _)
private def r136 : St := ⟨6007,[73,127,823,3061,6007],0,⟨43768793973127335241671330101813229649920,21991197390178062579671047897464918435995⟩⟩
private def f136 : List St := []
private def s136 : List Step := [
  .node 6007 13468 [e105,e7,e31],
  .node 6121 17267 [e7,e31,e32],
  .node 8191 26255 [e31,e32,e3,e29],
  .node 9343 34283 [e32,e3],
  .node 12241 44721 [e3,e23],
  .node 16381 57891 [e23],
  .node 24481 72098 [],
  .node 24481 52751 [],
  .node 16381 41526 [],
  .node 12241 31969 [e3,e29,e23],
  .node 16381 38178 [e29,e23],
  .node 18541 38405 [e23],
  .node 24481 44772 [],
  .node 24481 42989 [],
  .node 18541 29908 [e23],
  .node 24481 32294 [],
  .node 24481 34053 [],
  .node 16381 29854 [e29],
  .node 18541 26421 [],
  .node 18541 22911 [],
  .node 9343 21182 [e32],
  .node 12241 25614 [e23],
  .node 24481 25914 [],
  .node 12241 19242 [e29],
  .node 18541 18541 [],
  .node 8191 19342 [e31,e3,e29],
  .node 9343 23374 [e3],
  .node 16381 25556 [],
  .node 16381 20067 [e29],
  .node 18541 18541 [],
  .node 18541 18541 [],
  .node 9343 15139 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k136 : check cfg257 s136 f136 [r136] = true := by decide
private theorem c136 : ¬ Viable cfg257 r136 :=
  close_chunk cfg257 r136 s136 f136 k136
    (closed_nil _)
private def r137 : St := ⟨823,[73,127,383,751,823],0,⟨1552997313170056483093987983360,781182893574375114883640214635⟩⟩
private def f137 : List St := [r136]
private def s137 : List Step := [
  .node 823 6081 [e69,e48],
  .node 1531 8191 [e86,e48,e7],
  .node 3061 11001 [e48,e105,e7,e31],
  .ref,
  .node 6121 13412 [e7,e31,e32],
  .node 8191 19246 [e31,e32,e3,e29],
  .node 9343 23234 [e32,e3],
  .node 12241 27599 [e3,e23],
  .node 16381 31979 [e23],
  .node 24481 34240 [],
  .node 24481 28321 [],
  .node 16381 25355 [],
  .node 12241 21733 [e3,e29],
  .node 16381 23666 [e29],
  .node 18541 18541 [],
  .node 18541 18541 [],
  .node 16381 19943 [e29],
  .node 18541 18541 [],
  .node 18541 18541 [],
  .node 9343 15051 [e32],
  .node 12241 16298 [],
  .node 12241 13741 [],
  .node 8191 15042 [e31],
  .node 9343 17458 [e3],
  .node 16381 17749 [],
  .node 9343 11512 [],
  .node 6007 8862 [e7],
  .node 8191 12121 [e31],
  .node 9343 13095 [],
  .node 8191 10086 [e31],
  .node 9343 10291 [],
  .node 6007 6100 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k137 : check cfg257 s137 f137 [r137] = true := by decide
private theorem c137 : ¬ Viable cfg257 r137 :=
  close_chunk cfg257 r137 s137 f137 k137
    (closed_cons c136 (closed_nil _))
private def r138 : St := ⟨191,[47,73,103,127,191],0,⟨1253128641720828989276160,630300346038897248830115⟩⟩
private def f138 : List St := [r134,r135]
private def s138 : List Step := [
  .node 543 6349 [e33,e19],
  .node 1969 20471 [e48,e7,e31,e10,e29],
  .node 6007 31053 [e7,e31,e10,e29,e24],
  .ref,
  .node 9343 46512 [e10,e24],
  .node 13183 71868 [],
  .node 26161 43306 [],
  .node 13183 40622 [e29],
  .node 18541 41615 [],
  .node 18541 28017 [],
  .node 26161 26161 [],
  .ref,
  .node 9343 26215 [e10,e24],
  .node 13183 32722 [],
  .node 26161 26161 [],
  .node 13183 23755 [e29],
  .node 18541 18541 [],
  .node 18541 18541 [],
  .node 1602 16533 [e7,e31,⟨13723,2,0,[47,73]⟩],
  .node 8191 24857 [e31,⟨13723,2,0,[47,73]⟩,e3,e29],
  .node 9343 31938 [e3],
  .node 16381 38134 [],
  .node 13723 23738 [e3],
  .node 16381 27798 [],
  .node 16381 27727 [e29],
  .node 18541 23735 [],
  .node 18541 21340 [],
  .node 9343 20088 [],
  .node 13723 13723 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k138 : check cfg257 s138 f138 [r138] = true := by decide
private theorem c138 : ¬ Viable cfg257 r138 :=
  close_chunk cfg257 r138 s138 f138 k138
    (closed_cons c134 (closed_cons c135 (closed_nil _)))
private def r139 : St := ⟨127,[47,73,103,127],1,⟨6526711675629317652480,3300001811721975124765⟩⟩
private def f139 : List St := [r138,r137]
private def s139 : List Step := [
  .node 141 1471 [e30,e111,e52,⟨563,2,1,[47]⟩,⟨617,1,1,[103]⟩,e33,e144,e19],
  .ref,
  .node 284 2465 [e19,⟨1123,2,0,[281]⟩],
  .node 823 3940 [⟨1123,2,0,[281]⟩],
  .node 1123 7016 [],
  .node 1123 3397 [],
  .node 383 2386 [e33,e19,e69],
  .node 751 3498 [e19,e69],
  .ref,
  .node 1531 4533 [e86],
  .node 3061 5153 [],
  .node 823 3361 [e69],
  .node 1531 4306 [e86],
  .node 3061 4794 [],
  .node 1531 2774 [],
  .node 563 1592 [e19],
  .node 823 2100 [],
  .node 617 1545 [e33],
  .node 751 2079 [],
  .node 751 1829 [e144,e19,e130],
  .node 761 1926 [e19],
  .node 823 2722 [],
  .node 823 2351 [e130],
  .node 1523 2041 [],
  .node 1523 1523 [],
  .node 761 1439 [e19],
  .node 823 1873 [],
  .node 823 1791 [e130],
  .node 1523 1523 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k139 : check cfg257 s139 f139 [r139] = true := by decide
private theorem c139 : ¬ Viable cfg257 r139 :=
  close_chunk cfg257 r139 s139 f139 k139
    (closed_cons c138 (closed_cons c137 (closed_nil _)))
private def r140 : St := ⟨73,[13,47,73],1,⟨490287836210135040,252274429456614565⟩⟩
private def f140 : List St := [r139]
private def s140 : List Step := [
  .node 73 329 [e38,e21,e30,e111,e124],
  .node 103 546 [e21,e30,e111,e52],
  .ref,
  .node 191 849 [e33,e19],
  .node 751 888 [e19],
  .node 823 924 [],
  .node 823 858 [],
  .node 281 531 [],
  .node 383 637 [],
  .node 127 607 [e30,e111,e124,e52,⟨563,2,1,[47]⟩],
  .node 191 889 [e33],
  .node 751 933 [],
  .node 281 619 [],
  .node 311 598 [],
  .node 383 711 [],
  .node 563 563 [],
  .node 191 419 [],
  .node 281 281 [],
  .node 311 311 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k140 : check cfg257 s140 f140 [r140] = true := by decide
private theorem c140 : ¬ Viable cfg257 r140 :=
  close_chunk cfg257 r140 s140 f140 k140
    (closed_cons c139 (closed_nil _))
private def r141 : St := ⟨47,[13,37,47],1,⟨6625511300136960,3455814102145405⟩⟩
private def f141 : List St := [r140]
private def s141 : List Step := [
  .node 47 211 [e83,e38,e21,e30],
  .ref,
  .node 103 283 [e21,e30,e111],
  .node 127 490 [e30,e111,e52,e112],
  .node 191 658 [],
  .node 281 451 [],
  .node 383 526 [],
  .node 443 443 [],
  .node 191 337 [],
  .node 281 281 [],
  .node 127 332 [e30,e111,e124],
  .node 191 402 [],
  .node 281 281 [],
  .node 311 311 [],
  .node 191 218 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k141 : check cfg257 s141 f141 [r141] = true := by decide
private theorem c141 : ¬ Viable cfg257 r141 :=
  close_chunk cfg257 r141 s141 f141 k141
    (closed_cons c140 (closed_nil _))
private def r142 : St := ⟨37,[13,37],2,⟨138031485419520,73527959620115⟩⟩
private def f142 : List St := [r141]
private def s142 : List Step := [
  .node 37 135 [e74,⟨71,3,2,[]⟩,e83,e38,e21],
  .ref,
  .node 71 129 [e83,e38,e21],
  .node 73 191 [e38,e21],
  .node 103 276 [e21],
  .node 127 577 [⟨283,2,0,[71]⟩],
  .node 283 773 [],
  .node 127 340 [⟨283,2,0,[71]⟩],
  .node 283 364 [],
  .node 103 156 [e21],
  .node 127 291 [⟨283,2,0,[71]⟩],
  .node 283 294 [],
  .node 127 205 [],
  .node 73 176 [e38,e21],
  .node 103 224 [e21,e30],
  .node 127 359 [e30],
  .node 191 441 [e52],
  .node 383 459 [],
  .node 191 237 [],
  .node 127 266 [e30,⟨233,1,2,[13]⟩],
  .node 191 295 [],
  .node 233 233 [],
  .node 103 151 [e21],
  .node 127 238 [e30],
  .node 191 258 [],
  .node 127 185 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k142 : check cfg257 s142 f142 [r142] = true := by decide
private theorem c142 : ¬ Viable cfg257 r142 :=
  close_chunk cfg257 r142 s142 f142 k142
    (closed_cons c141 (closed_nil _))
private def r143 : St := ⟨23,[13,19,23],1,⟨87177780264960,45706569493585⟩⟩
private def f143 : List St := [r131,r129,r130]
private def s143 : List Step := [
  .node 23 185 [e126,e74,e38,e117,e21,e120,e44],
  .ref,
  .ref,
  .ref,
  .node 113 157 [e21],
  .node 127 302 [],
  .node 127 283 [e120,e44,e30,⟨227,2,1,[19]⟩],
  .node 137 286 [e44],
  .node 151 374 [],
  .node 151 349 [e30,e124],
  .node 191 427 [e37],
  .node 367 445 [],
  .node 311 311 [],
  .node 191 323 [],
  .node 227 227 [],
  .node 137 140 [],
  .node 151 201 [e30],
  .node 191 206 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k143 : check cfg257 s143 f143 [r143] = true := by decide
private theorem c143 : ¬ Viable cfg257 r143 :=
  close_chunk cfg257 r143 s143 f143 k143
    (closed_cons c131 (closed_cons c129 (closed_cons c130 (closed_nil _))))
private def r144 : St := ⟨19,[13,19],2,⟨3632407511040,1987242151895⟩⟩
private def f144 : List St := [r143,r142]
private def s144 : List Step := [
  .node 19 114 [e100,e126,e74,⟨71,3,2,[]⟩,e38,e117],
  .ref,
  .ref,
  .node 47 127 [e38,e117,e21],
  .node 103 132 [e117,e21],
  .node 113 127 [e21],
  .node 127 170 [],
  .node 127 204 [e44,e30],
  .node 151 231 [e30],
  .node 191 256 [],
  .node 191 209 [],
  .node 113 127 [e21],
  .node 127 128 [],
  .node 127 163 [e44],
  .node 151 168 [],
  .node 71 95 [],
  .node 103 118 [e117],
  .node 113 113 [],
  .node 113 113 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k144 : check cfg257 s144 f144 [r144] = true := by decide
private theorem c144 : ¬ Viable cfg257 r144 :=
  close_chunk cfg257 r144 s144 f144 k144
    (closed_cons c143 (closed_cons c142 (closed_nil _)))
private def r145 : St := ⟨23,[5,13,23],1,⟨4358889013248,2405608920715⟩⟩
private def f145 : List St := []
private def s145 : List Step := [
  .node 23 101 [e156,e74,⟨59,2,1,[5]⟩,e160],
  .node 29 127 [e38,e21],
  .node 103 127 [e21],
  .node 127 158 [],
  .node 127 134 [],
  .node 47 127 [e160,e38,e21],
  .node 79 127 [e38,e21],
  .node 103 139 [e21],
  .node 127 226 [e152],
  .node 157 262 [],
  .node 127 177 [e152],
  .node 157 186 [],
  .node 103 127 [e21],
  .node 127 157 [],
  .node 127 138 [],
  .node 59 89 [],
  .node 79 112 [e38],
  .node 103 118 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k145 : check cfg257 s145 f145 [r145] = true := by decide
private theorem c145 : ¬ Viable cfg257 r145 :=
  close_chunk cfg257 r145 s145 f145 k145
    (closed_nil _)
private def r146 : St := ⟨19,[7,19],2,⟨259457679360,152864780915⟩⟩
private def f146 : List St := []
private def s146 : List Step := [
  .node 19 55 [e100,e126,e141,e74],
  .node 23 78 [e126,e141,e74],
  .node 37 107 [e141,e74,e83,⟨83,2,1,[7]⟩],
  .node 41 118 [e83],
  .node 73 127 [e21],
  .node 127 161 [],
  .node 47 127 [e83,e21],
  .node 73 142 [e21],
  .node 127 199 [],
  .node 127 148 [],
  .node 73 126 [⟨83,2,1,[7]⟩],
  .node 83 85 [],
  .node 83 83 [],
  .node 41 75 [],
  .node 47 99 [],
  .node 37 66 [e141,e74],
  .node 41 48 [e74],
  .node 47 77 [e83],
  .node 73 85 [],
  .node 47 80 [e83],
  .node 73 84 [⟨83,2,1,[7]⟩],
  .node 83 83 [],
  .node 41 42 [],
  .node 47 59 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k146 : check cfg257 s146 f146 [r146] = true := by decide
private theorem c146 : ¬ Viable cfg257 r146 :=
  close_chunk cfg257 r146 s146 f146 k146
    (closed_nil _)
private def r147 : St := ⟨13,[5,13],2,⟨181620375552,104591692205⟩⟩
private def f147 : List St := [r2,r144,r145]
private def s147 : List Step := [
  .node 13 66 [e131,e132,e100,e156,e74,⟨59,2,1,[5]⟩],
  .node 17 93 [e132,e158,e160],
  .ref,
  .node 67 117 [e160,e38],
  .node 79 127 [e38,e21],
  .node 103 127 [e21],
  .node 127 222 [e152],
  .node 157 271 [],
  .node 127 163 [e152],
  .node 157 167 [],
  .node 103 127 [e21],
  .node 127 134 [],
  .node 79 103 [e38],
  .node 103 103 [],
  .ref,
  .ref,
  .node 29 68 [e74],
  .node 47 89 [],
  .node 47 76 [⟨59,2,1,[5]⟩],
  .node 59 59 [],
  .node 59 59 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k147 : check cfg257 s147 f147 [r147] = true := by decide
private theorem c147 : ¬ Viable cfg257 r147 :=
  close_chunk cfg257 r147 s147 f147 k147
    (closed_cons c2 (closed_cons c144 (closed_cons c145 (closed_nil _))))
private def r148 : St := ⟨3,[],3,⟨270268416,229871851⟩⟩
private def f148 : List St := [r147,r146]
private def s148 : List Step := [
  .node 3 13 [⟨5,1,1,[]⟩,⟨7,3,0,[]⟩],
  .node 5 22 [⟨7,3,0,[]⟩,e131,e132],
  .node 7 40 [⟨13,1,0,[7]⟩,e131,e132,e100,e156],
  .ref,
  .node 17 43 [e132],
  .node 19 69 [e126,e158],
  .node 37 99 [e158,e83],
  .node 67 127 [e83,e21],
  .node 73 127 [e21],
  .node 127 189 [],
  .node 127 131 [],
  .node 73 122 [],
  .node 67 70 [],
  .ref,
  .node 23 52 [e156,e141,e74],
  .node 29 47 [],
  .node 41 41 [],
  .node 47 54 [],
  .node 29 31 [],
  .node 17 17 [],
  .node 19 25 [e100],
  .node 23 27 [],
  .node 7 25 [⟨13,1,0,[7]⟩,e131,e100],
  .node 13 31 [e131,e100],
  .node 17 31 [e100],
  .node 23 31 [],
  .node 23 31 [],
  .node 17 20 [],
  .node 23 26 []
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem k148 : check cfg257 s148 f148 [r148] = true := by decide
private theorem c148 : ¬ Viable cfg257 r148 :=
  close_chunk cfg257 r148 s148 f148 k148
    (closed_cons c147 (closed_cons c146 (closed_nil _)))
theorem root_closed : ¬ Viable cfg257 (init cfg257) := c148
end CertV3
namespace Core243Low
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem simple_of_unique_three {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    3 ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self 3 two_ne_zero).trans ((hS 3).mpr rfl).2.2, fun r hr hr2 hr3 => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  exact hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn).mpr h2⟩)
theorem exclude_low_even_balance {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : 38 ≤ m) (heven : m % 2 = 0) (h16 : m % 16 ≠ 0) : False := by
  by_cases h1 : m % 4 = 2
  · exact Core243Small.exclude_balance_v2one_complete hP h3P E (by omega) h1
  by_cases h2 : m % 8 = 4
  · exact CertV2.root_closed ⟨_, Core243Large.initial17 hP h3P E hm h2⟩
  have h3 : m % 16 = 8 := by omega
  exact CertV3.root_closed ⟨_, Core243Large.initial257 hP h3P E hm h3⟩
theorem exclude_low_even {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 38 ≤ padicValNat 2 n)
    (heven : padicValNat 2 n % 2 = 0) (h16 : padicValNat 2 n % 16 ≠ 0) : False := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_three h.2.ne' hS
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  exact exclude_low_even_balance hP h3 E hm heven h16
end Core243Low

-- Exact target H2. The balance proof uses neither of the extra sieve assumptions.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hS he hm heven h16 _ _ => ?_⟩
  exact (Core243Low.exclude_low_even h hS he (by omega) heven h16).elim
