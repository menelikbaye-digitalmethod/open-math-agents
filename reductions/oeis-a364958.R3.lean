import OMAStatements.S_oeis_a364958

/-!
# A364958, reduction by prime-factor count and ternary exponent

At each factor count the candidate indices lie in an explicit finite window.
Factor counts one and two are handled directly, and the remaining work is split
between degrees through eight and all higher degrees. The recurrence and finite
91-term certificate use pieces of @jh005479-sudo's reduction in PR #162752.
Credit: @vavo
-/

/- Recurrence facts adapted from jh005479-sudo's public reduction PR #162752.
   The registered definitions are imported unchanged. -/
namespace Semiprime
open OMA.S_oeis_a364958 Finset

private def Eligible (n r p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 3 ∧ ∀ i, 0 < i → i < n → a i ≠ p * a r

theorem recurrenceFacts :
    (∀ n : ℕ, 0 < n → ((a n).primeFactorsList.filter (fun p => p ≠ 3)).length + 1 = (Nat.digits 3 n).sum) ∧
    (∀ n : ℕ, 0 < n → (3 ∣ a n ↔ 3 ∣ n)) ∧
    (∀ k : ℕ, a (3 ^ k) = 3 ^ k) ∧
    (∀ n r : ℕ, 0 < n → r = n - 3 ^ Nat.log 3 n → 0 < r →
      ∃ p, Eligible n r p ∧ a n = p * a r ∧ ∀ q, Eligible n r q → p ≤ q) := by
  classical
  let ds (n : ℕ) := (Nat.digits 3 n).sum

  have digit_div (n : ℕ) : ds n = n % 3 + ds (n/3) := by
    rcases Nat.eq_zero_or_pos n with rfl|h
    · decide
    · simp only [ds,Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h.ne',List.sum_cons]

  have leading (e r : ℕ) (h : r < 2*3^e) : ds (3^e+r)=ds r+1 := by
    induction e generalizing r with
    | zero =>
      have hr : r < 2 := by simpa using h
      interval_cases r <;> decide
    | succ e ih =>
      rw [pow_succ] at h ⊢
      have eq := ih (r/3) (by omega)
      rw [digit_div (3^e*3+r),digit_div r]
      have div : (3^e*3+r)/3=3^e+r/3 := by omega
      have md : (3^e*3+r)%3=r%3 := by omega
      rw [div,md,eq];omega

  have power_sum (e : ℕ) : ds (3^e)=1 := by simpa [ds] using leading e 0 (by positivity)

  let v (n : ℕ) : ℕ := step (seqList n)

  have history (k : ℕ) : seqList k=(List.range k).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change seqList k ++ [v k] = _
      rw [ih,List.range_succ,List.map_append];rfl

  have lookup (n r : ℕ) (hr : r < n) : (seqList n).getD r 0=v r := by
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)];simp

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a;simpa using lookup (n+1) n (by omega)

  have prefix_value (n r : ℕ) (hr : 0 < r) (le : r ≤ n) : (seqList n).getD (r-1) 0=a r := by
    obtain ⟨j,rfl⟩ : ∃ j,r=j+1:=⟨r-1,by omega⟩
    rw [original,Nat.add_sub_cancel,lookup _ _ (by omega)]

  have choose_prime (l : List ℕ) {x : ℕ} (hx : 0 < x) :
      ∃ p : ℕ,p.Prime ∧ p ≠ 3 ∧ p*x ∉ l := by
    obtain ⟨p,hp,hprime⟩:=Nat.exists_infinite_primes (l.sum+4)
    refine ⟨p,hprime,by omega,?_⟩
    intro hit
    have h:=List.le_sum_of_mem hit
    have b:=Nat.le_mul_of_pos_right p hx
    omega

  have decomposition (n : ℕ) (hn : 0 < n) :
      ∃ e : ℕ,∃ L : List ℕ,(∀ p∈L,p.Prime ∧ p ≠ 3) ∧ a n=3^e*L.prod ∧ L.length+1=ds n ∧ 0 < a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨j,rfl⟩ : ∃ j,n=j+1:=⟨n-1,by omega⟩
      let t:=Nat.log 3 (j+1)
      have ple : 3^t ≤ j+1 := Nat.pow_log_le_self 3 (by omega)
      have upper : j+1 < 3^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
      let r:= j+1-3^t
      have jr : 3^t+r=j+1:=by dsimp [r];omega
      have rlt : r < 2*3^t := by rw [pow_succ] at upper;omega
      have rr : r ≤ j := by
        have hpos : 0 < 3^t := by positivity
        omega
      have len : (seqList j).length=j := by simp [history]
      have form : a (j+1) = if r=0 then j+1 else
          sInf {x : ℕ | ∃ p : ℕ,p.Prime ∧ p ≠ 3 ∧ x=p*(seqList j).getD (r-1) 0 ∧ x∉seqList j} := by
        rw [original];simp only [v,step,len];rfl
      by_cases z : r=0
      · rw [if_pos z] at form
        have eq : j+1=3^t := by omega
        exact ⟨t,[],by simp,by rw [form,eq];simp,by simp [eq,power_sum],by omega⟩
      · obtain ⟨e,L,properties,value,digits,pos⟩:=ih r (by omega) (by omega)
        rw [if_neg z,prefix_value j r (by omega) rr] at form
        obtain ⟨p,hp,p3,un⟩:=choose_prime (seqList j) pos
        have non : {x : ℕ | ∃ p : ℕ,p.Prime ∧ p ≠ 3 ∧ x=p*a r ∧ x∉seqList j}.Nonempty:=
          ⟨p*a r,p,hp,p3,rfl,un⟩
        obtain ⟨q,hq,q3,eq,_⟩:=Nat.sInf_mem non
        have stepEq := form.trans eq
        refine ⟨e,q::L,?_,?_,?_,?_⟩
        · simpa [hq,q3] using properties
        · rw [stepEq,value,List.prod_cons];ring
        · rw [←jr,leading _ _ rlt,List.length_cons,digits]
        · rw [stepEq];exact Nat.mul_pos hq.pos pos

  have exact_weight (n : ℕ) (hn : 0 < n) :
      ((a n).primeFactorsList.filter (fun p => p ≠ 3)).length+1 = ds n := by
    obtain ⟨e,L,h,val,digit,_⟩:=decomposition n hn
    let W:=(List.replicate e 3)++L
    have prod : W.prod=a n := by simp [W,val]
    have pp : ∀ q∈W,q.Prime := by
      intro q hq
      rcases List.mem_append.mp hq with u|u
      · have z : q=3 := (List.mem_replicate.mp u).2
        rw [z];decide
      · exact (h q u).1
    have perm := (Nat.primeFactorsList_unique prod pp).filter (fun p => decide (p ≠ 3))
    have fl : L.filter (fun p => p ≠ 3)=L := List.filter_eq_self.mpr (fun a ha => by simpa using (h a ha).2)
    rw [←perm.length_eq]
    dsimp only [W]
    rw [List.filter_append,fl]
    simpa using digit

  have mem_prefix (j m : ℕ) :
      m ∈ seqList j ↔ ∃ i,0 < i ∧ i ≤ j ∧ a i=m := by
    rw [history,List.mem_map]
    constructor
    · rintro ⟨k,hk,e⟩
      exact ⟨k+1,by omega,by have := mem_range.mp hk;omega,(original k).trans e⟩
    · rintro ⟨i,hi,hj,e⟩
      obtain ⟨k,rfl⟩ : ∃ k,i=k+1:=⟨i-1,by omega⟩
      exact ⟨k,mem_range.mpr (by omega),(original k).symm.trans e⟩

  have head_formula (n : ℕ) (hn : 0 < n) :
      a n = if n-3^Nat.log 3 n=0 then n else
        sInf {x : ℕ | ∃ p,p.Prime ∧ p ≠ 3 ∧ x=p*a (n-3^Nat.log 3 n) ∧ x∉seqList (n-1)} := by
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1:=⟨n-1,by omega⟩
    have len : (seqList j).length=j:=by simp [history]
    have pivot : 0 < 3^Nat.log 3 (j+1) := by positivity
    rw [original]
    change step (seqList j)=_
    simp only [step,len,Nat.add_sub_cancel]
    split_ifs with z
    · rfl
    · rw [prefix_value j _ (by omega) (by omega)]

  have power_fixed (k : ℕ) : a (3^k)=3^k := by
    rw [head_formula _ (by positivity),Nat.log_pow (by decide : 1 < 3),Nat.sub_self,if_pos rfl]

  have choice (n : ℕ) (hn : 0 < n) (r : ℕ) (eq : r=n-3^Nat.log 3 n) (hr : 0 < r) :
      ∃ p,Eligible n r p ∧ a n=p*a r ∧ ∀ q,Eligible n r q → p ≤ q := by
    have f:=head_formula n hn
    rw [←eq,if_neg hr.ne'] at f
    obtain ⟨_,_,_,_,_,pos⟩:=decomposition r hr
    obtain ⟨q,hq,q3,un⟩:=choose_prime (seqList (n-1)) pos
    let S:={x : ℕ | ∃ p,p.Prime ∧ p ≠ 3 ∧ x=p*a r ∧ x∉seqList (n-1)}
    have non : S.Nonempty:=⟨q*a r,q,hq,q3,rfl,un⟩
    obtain ⟨p,hp,p3,z,unused⟩:=Nat.sInf_mem non
    have eqv:=f.trans z
    refine ⟨p,⟨hp,p3,?_⟩,eqv,?_⟩
    · intro i hi il h
      exact unused ((mem_prefix _ _).mpr ⟨i,hi,by omega,h.trans z.symm⟩)
    · intro b good
      have fresh : b*a r∉seqList (n-1) := by
        intro en
        obtain ⟨i,hi,il,h⟩:=(mem_prefix _ _).mp en
        exact good.2.2 i hi (by omega) h
      have bound:=Nat.sInf_le (show b*a r∈S from ⟨b,good.1,good.2.1,rfl,fresh⟩)
      rw [z] at bound
      exact Nat.le_of_mul_le_mul_right bound pos

  have preserves_three (n : ℕ) (hn : 0 < n) : 3 ∣ a n ↔ 3 ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let P:=3^Nat.log 3 n
      have bound : P ≤ n:=Nat.pow_log_le_self _ hn.ne'
      have pos : 0 < P:=by dsimp [P];positivity
      by_cases power : n=P
      · rw [power,power_fixed]
      have rem : 0 < n-P:=by omega
      have smaller : n-P < n:=by omega
      obtain ⟨q,good,val,_⟩:=choice n hn (n-P) rfl rem
      have nq : ¬3 ∣ q:=fun hd => good.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three good.1).mp hd).symm
      rw [val,Nat.Prime.dvd_mul Nat.prime_three,or_iff_right nq,ih _ smaller rem]
      by_cases z : Nat.log 3 n=0
      · have up:=Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
        rw [z] at up
        have pn : P=1:=by simp [P,z]
        have n2 : n=2:=by simp at up;omega
        rw [pn,n2];decide
      · have d : 3 ∣ P:=dvd_pow_self _ z
        constructor
        · intro h
          exact (Nat.sub_add_cancel bound) ▸ dvd_add h d
        · intro h;exact Nat.dvd_sub h d

  exact ⟨exact_weight, preserves_three, power_fixed, fun n r hn eq hr => choice n hn r eq hr⟩

end Semiprime

namespace A364958GreedyRows

/-- The used pairs immediately before position `f` in row `e`. The premises on
`row_least` restrict this to rows after the base row and positions in the row. -/
private def usedBefore (e f a b : Nat) : Prop :=
  a ≤ b ∧
    ((b < e ∧ (a + 1 ≠ e ∨ b + 1 ≠ e)) ∨
      (b = e ∧ a < f ∧ a + 2 ≤ e) ∨
      (f = e ∧ a + 1 = e ∧ b + 1 = e))

/-- The least unused partner according to the claimed ordering of each row. -/
private def partner (e f : Nat) : Nat :=
  if f + 1 < e then e else e - 1

theorem row_least (e f : Nat) (_he : 2 ≤ e) (hf : f ≤ e) :
    (∀ j, j < partner e f → usedBefore e f (min f j) (max f j)) ∧
    ¬ usedBefore e f (min f (partner e f)) (max f (partner e f)) := by
  by_cases h : f + 1 < e
  · simp only [partner, if_pos h, usedBefore]
    constructor
    · intro j hj
      by_cases hjf : f ≤ j
      · simp only [Nat.min_eq_left hjf, Nat.max_eq_right hjf]
        omega
      · have hjf' : j ≤ f := by omega
        simp only [Nat.min_eq_right hjf', Nat.max_eq_left hjf']
        omega
    · have hfe : f ≤ e := by omega
      simp only [Nat.min_eq_left hfe, Nat.max_eq_right hfe]
      omega
  · simp only [partner, if_neg h, usedBefore]
    constructor
    · intro j hj
      have hjf : j ≤ f := by omega
      simp only [Nat.min_eq_right hjf, Nat.max_eq_left hjf]
      omega
    · by_cases hf' : f ≤ e - 1
      · simp only [Nat.min_eq_left hf', Nat.max_eq_right hf']
        omega
      · have hf'' : e - 1 ≤ f := by omega
        simp only [Nat.min_eq_right hf'', Nat.max_eq_left hf'']
        omega

theorem row_step (e f a b : Nat) (_he : 2 ≤ e) (hf : f < e) :
    usedBefore e (f + 1) a b ↔
    usedBefore e f a b ∨ (a = min f (partner e f) ∧ b = max f (partner e f)) := by
  by_cases h : f + 1 < e
  · have hfe : f ≤ e := by omega
    simp only [usedBefore, partner, if_pos h, Nat.min_eq_left hfe, Nat.max_eq_right hfe]
    omega
  · have hfe : f = e - 1 := by omega
    simp only [usedBefore, partner, if_neg h, ← hfe, Nat.min_self, Nat.max_self]
    omega

theorem row_end (e a b : Nat) (_he : 2 ≤ e) :
    usedBefore (e + 1) 0 a b ↔
    usedBefore e e a b ∨ (a = min e (partner e e) ∧ b = max e (partner e e)) := by
  have h : ¬ e + 1 < e := by omega
  have he' : e - 1 ≤ e := by omega
  simp only [usedBefore, partner, if_neg h, Nat.min_eq_right he', Nat.max_eq_left he', true_and]
  omega

theorem initial_row (a b : Nat) : usedBefore 2 0 a b ↔ a = 0 ∧ (b = 0 ∨ b = 1) := by
  simp only [usedBefore]
  omega

end A364958GreedyRows

namespace Semiprime

open A364958GreedyRows

private def PairRow (x y : ℕ) : ℕ := if x = y then y + 1 else y
private def PairCol (x y : ℕ) : ℕ := if x + 1 = y then y else x
private def Pick (e f : ℕ) : ℕ := if e = 1 then 0 else partner e f

private def Before (e f e' f' : ℕ) : Prop := e < e' ∨ e = e' ∧ f < f'

theorem pair_row_valid (x y : ℕ) (h : x ≤ y) :
    1 ≤ PairRow x y ∧ PairCol x y ≤ PairRow x y := by
  unfold PairRow PairCol
  split_ifs <;> omega

theorem prior_iff_used (e f x y : ℕ) (h : x ≤ y) (hf : f ≤ e) :
    Before (PairRow x y) (PairCol x y) e f ↔ usedBefore e f x y := by
  unfold Before PairRow PairCol usedBefore
  split_ifs <;> omega

theorem pick_position (e f : ℕ) (he : 1 ≤ e) (hf : f ≤ e) :
    PairRow (min f (Pick e f)) (max f (Pick e f)) = e ∧
    PairCol (min f (Pick e f)) (max f (Pick e f)) = f := by
  unfold Pick partner PairRow PairCol
  simp only [Nat.min_def, Nat.max_def]
  split_ifs <;> omega

theorem pick_inverts (x y : ℕ) (h : x ≤ y) :
    min (PairCol x y) (Pick (PairRow x y) (PairCol x y)) = x ∧
    max (PairCol x y) (Pick (PairRow x y) (PairCol x y)) = y := by
  unfold Pick partner PairRow PairCol
  simp only [Nat.min_def, Nat.max_def]
  split_ifs <;> omega

theorem smaller_pick_is_prior (e f j : ℕ) (he : 1 ≤ e) (hf : f ≤ e)
    (hj : j < Pick e f) : Before (PairRow (min f j) (max f j)) (PairCol (min f j) (max f j)) e f := by
  by_cases h : e = 1
  · simp [Pick, h] at hj
  · have hj' : j < partner e f := by simpa [Pick, h] using hj
    exact (prior_iff_used _ _ _ _ (by omega) hf).mpr
      ((row_least e f (by omega) hf).1 j hj')

end Semiprime

namespace A364958TernaryWeight

private abbrev weight (n : ℕ) : ℕ := (Nat.digits 3 n).sum

private theorem weight_div (n : ℕ) : weight n = n % 3 + weight (n / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · simp only [weight, Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn.ne', List.sum_cons]

/-- Adding one copy of the largest place to this remainder raises its weight by one.
Adapted from public reduction PR #162752. -/
theorem weight_bump (e r : ℕ) (h : r < 2 * 3 ^ e) : weight (3 ^ e + r) = weight r + 1 := by
  induction e generalizing r with
  | zero =>
    have hr : r < 2 := by simpa using h
    interval_cases r <;> decide
  | succ e ih =>
    rw [pow_succ] at h ⊢
    have eq := ih (r / 3) (by omega)
    rw [weight_div (3 ^ e * 3 + r), weight_div r]
    have div : (3 ^ e * 3 + r) / 3 = 3 ^ e + r / 3 := by omega
    have md : (3 ^ e * 3 + r) % 3 = r % 3 := by omega
    rw [div, md, eq]
    omega

private theorem weight_zero (n : ℕ) : weight n = 0 → n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · have hq : weight (n / 3) = 0 := by have := weight_div n; omega
      have hz := ih (n / 3) (Nat.div_lt_self hn (by decide : 1 < 3)) hq
      have hr : n % 3 = 0 := by have := weight_div n; omega
      have hm := Nat.mod_add_div n 3
      omega

private theorem weight_one (n : ℕ) : weight n = 1 → ∃ e : ℕ, n = 3 ^ e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hw
    have hn : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      have hzero : weight 0 = 0 := by decide
      omega
    have split := weight_div n
    have hm := Nat.mod_add_div n 3
    by_cases h : n % 3 = 0
    · obtain ⟨e, he⟩ := ih (n / 3) (Nat.div_lt_self hn (by decide : 1 < 3)) (by omega)
      refine ⟨e + 1, ?_⟩
      rw [pow_succ]
      omega
    · have hq := weight_zero (n / 3) (by omega)
      exact ⟨0, by simp; omega⟩

private theorem weight_two (n : ℕ) : weight n = 2 →
    ∃ e f : ℕ, f ≤ e ∧ n = 3 ^ e + 3 ^ f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hw
    have hn : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      have hzero : weight 0 = 0 := by decide
      omega
    have split := weight_div n
    have hm := Nat.mod_add_div n 3
    by_cases h : n % 3 = 0
    · obtain ⟨e, f, hef, hf⟩ := ih (n / 3) (Nat.div_lt_self hn (by decide : 1 < 3)) (by omega)
      refine ⟨e + 1, f + 1, by omega, ?_⟩
      rw [pow_succ, pow_succ]
      omega
    · by_cases h' : n % 3 = 1
      · obtain ⟨e, he⟩ := weight_one (n / 3) (by omega)
        refine ⟨e + 1, 0, by omega, ?_⟩
        rw [pow_succ, pow_zero]
        omega
      · have hq := weight_zero (n / 3) (by omega)
        exact ⟨0, 0, le_rfl, by simp; omega⟩

/-- Primitive inputs of weight two are exactly the possible prime-producing indices. -/
theorem weight_two_index (n : ℕ) (hcore : ¬3 ∣ n) (hw : weight n = 2) :
    ∃ e : ℕ, n = 3 ^ e + 1 := by
  have split := weight_div n
  have hm := Nat.mod_add_div n 3
  have hr : n % 3 ≠ 0 := fun h => hcore (Nat.dvd_of_mod_eq_zero h)
  by_cases h : n % 3 = 1
  · obtain ⟨e, he⟩ := weight_one (n / 3) (by omega)
    refine ⟨e + 1, ?_⟩
    rw [pow_succ]
    omega
  · have hq := weight_zero (n / 3) (by omega)
    exact ⟨0, by simp; omega⟩

/-- The two index forms for the primitive greedy rows of weight three. -/
theorem weight_three (n : ℕ) (hcore : ¬3 ∣ n) (hw : weight n = 3) :
    ∃ e : ℕ, 1 ≤ e ∧ (n = 3 ^ e + 2 ∨
      ∃ f : ℕ, 1 ≤ f ∧ f ≤ e ∧ n = 3 ^ e + 3 ^ f + 1) := by
  have split := weight_div n
  have hm := Nat.mod_add_div n 3
  have hr : n % 3 ≠ 0 := fun h => hcore (Nat.dvd_of_mod_eq_zero h)
  by_cases h : n % 3 = 1
  · obtain ⟨e, f, hef, hf⟩ := weight_two (n / 3) (by omega)
    refine ⟨e + 1, by omega, Or.inr ⟨f + 1, by omega, by omega, ?_⟩⟩
    rw [pow_succ, pow_succ]
    omega
  · obtain ⟨e, he⟩ := weight_one (n / 3) (by omega)
    refine ⟨e + 1, by omega, Or.inl ?_⟩
    rw [pow_succ]
    omega

private theorem weight_three_sum (n : ℕ) : weight n = 3 →
    ∃ e f g : ℕ, g ≤ f ∧ f ≤ e ∧ n = 3 ^ e + 3 ^ f + 3 ^ g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hw
    have hn : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      have hz' : weight 0 = 0 := by decide
      omega
    have split := weight_div n
    have hm := Nat.mod_add_div n 3
    by_cases h : n % 3 = 0
    · obtain ⟨e, f, g, hgf, hfe, hq⟩ :=
        ih (n / 3) (Nat.div_lt_self hn (by decide : 1 < 3)) (by omega)
      refine ⟨e + 1, f + 1, g + 1, by omega, by omega, ?_⟩
      simp only [pow_succ]
      omega
    · by_cases h' : n % 3 = 1
      · obtain ⟨e, f, hfe, hq⟩ := weight_two (n / 3) (by omega)
        refine ⟨e + 1, f + 1, 0, by omega, by omega, ?_⟩
        simp only [pow_succ, pow_zero]
        omega
      · obtain ⟨e, hq⟩ := weight_one (n / 3) (by omega)
        refine ⟨e + 1, 0, 0, le_rfl, Nat.zero_le _, ?_⟩
        simp only [pow_succ, pow_zero]
        omega

/-- The nonzero high-place contributions of a primitive index of weight four. -/
theorem weight_four_primitive (n : ℕ) (hcore : ¬ 3 ∣ n) (hw : weight n = 4) :
    (∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ n = 3 ^ x + 3 ^ y + 3 ^ z + 1) ∨
    (∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ n = 3 ^ x + 3 ^ y + 2) := by
  have split := weight_div n
  have hm := Nat.mod_add_div n 3
  have hr : n % 3 ≠ 0 := fun h => hcore (Nat.dvd_of_mod_eq_zero h)
  by_cases h : n % 3 = 1
  · obtain ⟨e, f, g, _, _, hq⟩ := weight_three_sum (n / 3) (by omega)
    refine Or.inl ⟨e + 1, f + 1, g + 1, by omega, by omega, by omega, ?_⟩
    simp only [pow_succ]
    omega
  · obtain ⟨e, f, _, hq⟩ := weight_two (n / 3) (by omega)
    refine Or.inr ⟨e + 1, f + 1, by omega, by omega, ?_⟩
    simp only [pow_succ]
    omega

end A364958TernaryWeight

namespace Semiprime

private def primeSlot (f : ℕ) : ℕ := 3 ^ f + 1
private def pairSlot (e f : ℕ) : ℕ := 3 ^ e + primeSlot f

private theorem powers_mono : StrictMono (fun e : ℕ => (3 : ℕ) ^ e) :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) h

theorem primeSlot_mono : StrictMono primeSlot := by
  intro i j h
  exact Nat.add_lt_add_right (show (3 : ℕ) ^ i < 3 ^ j from powers_mono h) 1

theorem primeSlot_pos (f : ℕ) : 0 < primeSlot f := by unfold primeSlot; positivity

theorem primeSlot_log (f : ℕ) : Nat.log 3 (primeSlot f) = f := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · simp [primeSlot]
  · have h : 0 < (3 : ℕ) ^ f := by positivity
    simp only [primeSlot, pow_succ]
    omega

theorem pairSlot_bounds (e f : ℕ) (he : 1 ≤ e) (hf : f ≤ e) :
    3 ^ e < pairSlot e f ∧ pairSlot e f < 3 ^ (e + 1) := by
  have h : (3 : ℕ) ^ f ≤ 3 ^ e := powers_mono.monotone hf
  have he' : (3 : ℕ) ^ 1 ≤ 3 ^ e := powers_mono.monotone he
  norm_num at he'
  constructor
  · exact Nat.lt_add_of_pos_right (primeSlot_pos f)
  · simp only [pairSlot, primeSlot, pow_succ]
    omega

theorem pairSlot_log (e f : ℕ) (he : 1 ≤ e) (hf : f ≤ e) :
    Nat.log 3 (pairSlot e f) = e := by
  have h := pairSlot_bounds e f he hf
  exact Nat.log_eq_of_pow_le_of_lt_pow h.1.le h.2

theorem pairSlot_pos (e f : ℕ) : 0 < pairSlot e f := by unfold pairSlot primeSlot; positivity

theorem pairSlot_before {e f E F : ℕ} (he : 1 ≤ e) (hf : f ≤ e)
    (hE : 1 ≤ E) (hF : F ≤ E) : pairSlot e f < pairSlot E F ↔ Before e f E F := by
  have hlt : ∀ a b c d : ℕ, 1 ≤ a → b ≤ a → 1 ≤ c → d ≤ c → a < c →
      pairSlot a b < pairSlot c d := by
    intro a b c d ha hb hc hd ac
    exact (pairSlot_bounds a b ha hb).2.trans_le
      ((powers_mono.monotone (show a + 1 ≤ c by omega)).trans (pairSlot_bounds c d hc hd).1.le)
  unfold Before
  constructor
  · intro h
    rcases lt_trichotomy e E with heE | heE | heE
    · exact Or.inl heE
    · subst E
      right
      refine ⟨rfl, primeSlot_mono.lt_iff_lt.mp ?_⟩
      exact Nat.lt_of_add_lt_add_left h
    · exact (not_lt_of_ge (hlt E F e f hE hF he hf heE).le h).elim
  · rintro (h | ⟨rfl, h⟩)
    · exact hlt _ _ _ _ he hf hE hF h
    · exact Nat.add_lt_add_left (primeSlot_mono h) _

theorem weight_three_slot (n : ℕ) (hc : ¬ 3 ∣ n) (hw : (Nat.digits 3 n).sum = 3) :
    ∃ e f, 1 ≤ e ∧ f ≤ e ∧ n = pairSlot e f := by
  obtain ⟨e, he, h⟩ := A364958TernaryWeight.weight_three n hc hw
  rcases h with h | ⟨f, _, hf, h⟩
  · exact ⟨e, 0, he, by omega, by simpa [pairSlot, primeSlot] using h⟩
  · exact ⟨e, f, he, hf, by rw [h]; simp [pairSlot, primeSlot, Nat.add_assoc]⟩

end Semiprime

namespace Semiprime

private def GoodPrime (p : ℕ) : Prop := p.Prime ∧ p ≠ 3
private instance (p : ℕ) : Decidable (GoodPrime p) := by unfold GoodPrime; infer_instance

private noncomputable def q : ℕ → ℕ := Nat.nth GoodPrime

theorem goodPrimesInfinite : (Set.ofPred GoodPrime).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max a 3 + 1)
  exact ⟨p, ⟨hprime, by omega⟩, by omega⟩

theorem q_good (i : ℕ) : GoodPrime (q i) := Nat.nth_mem_of_infinite goodPrimesInfinite i

theorem q_strict : StrictMono q := Nat.nth_strictMono goodPrimesInfinite

theorem exists_q {p : ℕ} (h : GoodPrime p) : ∃ i, q i = p :=
  ⟨Nat.count GoodPrime p, Nat.nth_count h⟩

theorem q_of_count {p i : ℕ} (hp : GoodPrime p) (h : Nat.count GoodPrime p = i) : q i = p := by
  rw [← h]
  exact Nat.nth_count hp

theorem q_zero : q 0 = 2 := q_of_count (by decide) (by decide)

private theorem count_gap (n : ℕ) : Nat.count Nat.Prime n ≤ Nat.count GoodPrime n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : n = 3
    · subst n; decide
    · by_cases hp : n.Prime
      · have hg : GoodPrime n := ⟨hp, h⟩
        simp only [if_pos hp, if_pos hg]
        omega
      · have hg : ¬ GoodPrime n := fun g => hp g.1
        simpa [hp, hg] using ih

theorem q_le_nth (i : ℕ) : q i ≤ Nat.nth Nat.Prime (i + 1) := by
  let n := Nat.nth Nat.Prime (i + 1)
  have h := Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  change Nat.count Nat.Prime (n + 1) = i + 1 + 1 at h
  have h' := count_gap (n + 1)
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (show i < Nat.count GoodPrime (n + 1) by omega))

theorem eq_sorted_pair {x y u v : ℕ} (h : q x * q y = q u * q v) :
    min x y = min u v ∧ max x y = max u v := by
  have d : q x ∣ q u * q v := h ▸ dvd_mul_right (q x) (q y)
  rcases ((q_good x).1.dvd_mul).mp d with d | d
  · have he := q_strict.injective ((Nat.prime_dvd_prime_iff_eq (q_good x).1 (q_good u).1).mp d)
    subst u
    have he' : y = v := q_strict.injective (Nat.eq_of_mul_eq_mul_left (q_good x).1.pos h)
    subst v
    exact ⟨rfl, rfl⟩
  · have he := q_strict.injective ((Nat.prime_dvd_prime_iff_eq (q_good x).1 (q_good v).1).mp d)
    subst v
    rw [mul_comm (q u)] at h
    have he' : y = u := q_strict.injective (Nat.eq_of_mul_eq_mul_left (q_good x).1.pos h)
    subst u
    exact ⟨min_comm _ _, max_comm _ _⟩

theorem pair_mul_sort (x y : ℕ) : q (min x y) * q (max x y) = q x * q y := by
  rcases le_total x y with h | h
  · simp [Nat.min_eq_left h, Nat.max_eq_right h]
  · simp [Nat.min_eq_right h, Nat.max_eq_left h, mul_comm]

theorem pair_primitive (x y : ℕ) : ¬ 3 ∣ q x * q y := by
  rw [Nat.Prime.dvd_mul Nat.prime_three]
  rintro (hx | hy)
  · exact (q_good x).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (q_good x).1).mp hx).symm
  · exact (q_good y).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (q_good y).1).mp hy).symm

theorem pair_length (x y : ℕ) : (q x * q y).primeFactorsList.length = 2 := by
  have h := (Nat.perm_primeFactorsList_mul (q_good x).1.ne_zero (q_good y).1.ne_zero).length_eq
  simpa [Nat.primeFactorsList_prime (q_good x).1, Nat.primeFactorsList_prime (q_good y).1] using h

end Semiprime

namespace A364958PrimeBound

open scoped BigOperators

private theorem lcmUpto_le (n : ℕ) (hn : n ≠ 0) :
    Nat.lcmUpto n ≤ n ^ Nat.primeCounting n := by
  rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
  calc
    (∏ p ∈ Nat.primesLE n, p ^ Nat.log p n) ≤ ∏ _p ∈ Nat.primesLE n, n :=
      Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hn
    _ = _ := by simp

private theorem growth (j : ℕ) :
    (j + 9) * (2 * (j + 9) + 3) + (j + 9) ≤ 2 ^ (j + 9) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j + 1 + 9 = (j + 9) + 1 by omega, pow_succ]
    have step : (j + 9 + 1) * (2 * (j + 9 + 1) + 3) + (j + 9 + 1) ≤
        ((j + 9) * (2 * (j + 9) + 3) + (j + 9)) * 2 := by nlinarith
    exact step.trans (Nat.mul_le_mul_right 2 ih)

/-- The least-common-multiple estimate at dyadic cutoffs. -/
theorem dyadic_count (k : ℕ) : 2 ^ k ≤ (k + 1) + k * Nat.primeCounting (2 ^ k) := by
  have hn : 0 < (2 : ℕ) ^ k := by positivity
  have hcount : 2 ^ (2 ^ k) ≤ 2 ^ ((k + 1) + k * Nat.primeCounting (2 ^ k)) := calc
    _ ≤ (2 ^ k + 1) * Nat.lcmUpto (2 ^ k) := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ (2 ^ k + 1) * (2 ^ k) ^ Nat.primeCounting (2 ^ k) :=
      Nat.mul_le_mul_left _ (lcmUpto_le _ hn.ne')
    _ ≤ 2 ^ (k + 1) * (2 ^ k) ^ Nat.primeCounting (2 ^ k) :=
      Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
    _ = _ := by
      rw [pow_add (2 : ℕ) (k + 1) (k * Nat.primeCounting (2 ^ k)),
        pow_mul (2 : ℕ) k (Nat.primeCounting (2 ^ k))]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcount

/-- A coarse prime-count bound is enough for the late greedy pair rows. -/
theorem prime_counting_pow_two (k : ℕ) (hk : 9 ≤ k) :
    2 * k + 3 ≤ Nat.primeCounting (2 ^ k) := by
  have he := dyadic_count k
  have lower : k * (2 * k + 3) + k ≤ 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa [Nat.add_comm] using growth j
  by_contra! h
  have upper : k * Nat.primeCounting (2 ^ k) ≤ k * (2 * k + 2) :=
    Nat.mul_le_mul_left k (by omega)
  nlinarith

/-- For `e ≥ 18`, the `(e+2)`-nd prime is at most `2^(e/2)`. -/
theorem nth_prime_bound (e : ℕ) (he : 18 ≤ e) :
    Nat.nth Nat.Prime (e + 1) ≤ 2 ^ (e / 2) := by
  have hcount := prime_counting_pow_two (e / 2) (by omega)
  by_contra! h
  have hmono := Nat.monotone_primeCounting' (show 2 ^ (e / 2) + 1 ≤ Nat.nth Nat.Prime (e + 1) by omega)
  rw [Nat.primeCounting'_nth_eq] at hmono
  change Nat.primeCounting (2 ^ (e / 2)) ≤ e + 1 at hmono
  omega

private theorem nth_le_of_count (k x : ℕ) (hcount : k < Nat.primeCounting x) :
    Nat.nth Nat.Prime k ≤ x := by
  by_contra! h
  have hmono := Nat.monotone_primeCounting' (show x + 1 ≤ Nat.nth Nat.Prime k by omega)
  rw [Nat.primeCounting'_nth_eq] at hmono
  change Nat.primeCounting x ≤ k at hmono
  omega

/-- The uniform square bound for every greedy pair row from row six on. -/
theorem row_square_lt_radix (e : ℕ) (he : 6 ≤ e) :
    (Nat.nth Nat.Prime (e + 1)) ^ 2 < 3 ^ e := by
  by_cases large : 18 ≤ e
  · calc
      _ ≤ ((2 : ℕ) ^ (e / 2)) ^ 2 := Nat.pow_le_pow_left (nth_prime_bound e large) 2
      _ = 2 ^ ((e / 2) * 2) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      _ < 3 ^ e := Nat.pow_lt_pow_left (by decide) (by omega)
  · by_cases mid : 8 ≤ e
    · have hcnt : 19 ≤ Nat.primeCounting 67 := by decide
      have hp := nth_le_of_count (e + 1) 67 (by omega)
      calc
        _ ≤ 67 ^ 2 := Nat.pow_le_pow_left hp 2
        _ < 3 ^ 8 := by decide
        _ ≤ 3 ^ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr mid
    · have hcnt : 9 ≤ Nat.primeCounting 23 := by decide
      have hp := nth_le_of_count (e + 1) 23 (by omega)
      calc
        _ ≤ 23 ^ 2 := Nat.pow_le_pow_left hp 2
        _ < 3 ^ 6 := by decide
        _ ≤ 3 ^ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mpr he

end A364958PrimeBound

namespace Semiprime

open OMA.S_oeis_a364958

theorem weight_of_output {i : ℕ} (hi : 0 < i) (hcore : ¬ 3 ∣ a i) :
    (a i).primeFactorsList.length + 1 = (Nat.digits 3 i).sum := by
  have hfilter : ((a i).primeFactorsList.filter (fun p => p ≠ 3)) = (a i).primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p hp
    have h : p ≠ 3 := by
      intro h
      subst p
      exact hcore (Nat.dvd_of_mem_primeFactorsList hp)
    simpa using h
  have h := recurrenceFacts.1 i hi
  rwa [hfilter] at h

private theorem a_one : a 1 = 1 := by simpa using recurrenceFacts.2.2.1 0

/-- The greedy rule assigns primes other than 3 in increasing order at the weight-two indices. -/
theorem primeSlot_actual (e : ℕ) : a (primeSlot e) = q e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    have he : 0 < primeSlot e := primeSlot_pos _
    obtain ⟨p, hp, hv, hmin⟩ := recurrenceFacts.2.2.2 (primeSlot e) 1 he
      (by rw [primeSlot_log]; simp [primeSlot]) (by decide)
    rw [a_one, mul_one] at hv
    have fresh : Eligible (primeSlot e) 1 (q e) := by
      refine ⟨(q_good e).1, (q_good e).2, ?_⟩
      intro i hi hib hval
      rw [a_one, mul_one] at hval
      have hc : ¬ 3 ∣ a i := by
        rw [hval]
        intro hd
        exact (q_good e).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (q_good e).1).mp hd).symm
      have hci : ¬ 3 ∣ i := fun di => hc ((recurrenceFacts.2.1 i hi).mpr di)
      have hw := weight_of_output hi hc
      rw [hval, Nat.primeFactorsList_prime (q_good e).1] at hw
      have hw' : (Nat.digits 3 i).sum = 2 := by simpa using hw.symm
      obtain ⟨j, rfl⟩ := A364958TernaryWeight.weight_two_index i hci hw'
      change a (primeSlot j) = q e at hval
      have hj : j < e := primeSlot_mono.lt_iff_lt.mp hib
      rw [ih j hj] at hval
      exact (Nat.ne_of_lt hj) (q_strict.injective hval)
    obtain ⟨j, hj⟩ := exists_q ⟨hp.1, hp.2.1⟩
    have hle : j ≤ e := q_strict.le_iff_le.mp (by rw [hj]; exact hmin (q e) fresh)
    have hj' : ¬ j < e := by
      intro hlt
      apply hp.2.2 (primeSlot j) (primeSlot_pos _) (primeSlot_mono hlt)
      rw [a_one, mul_one, ih j hlt, hj]
    have eq : j = e := by omega
    simpa [eq] using hv.trans hj.symm

private theorem earlier_pair_position (i x y : ℕ) (hi : 0 < i) (hv : a i = q x * q y) :
    ∃ e f, 1 ≤ e ∧ f ≤ e ∧ i = pairSlot e f := by
  have hc : ¬ 3 ∣ a i := by rw [hv]; exact pair_primitive x y
  have hci : ¬ 3 ∣ i := fun dhi => hc ((recurrenceFacts.2.1 i hi).mpr dhi)
  have w := weight_of_output hi hc
  rw [hv, pair_length] at w
  exact weight_three_slot i hci w.symm

/-- Connect the abstract pair schedule to the actual registered greedy recurrence. -/
theorem pairSlot_actual (n : ℕ) : ∀ e f, 1 ≤ e → f ≤ e → pairSlot e f = n →
    a n = q f * q (Pick e f) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e f he hf hn
    subst n
    have hp := pairSlot_pos e f
    have hr : 0 < primeSlot f := primeSlot_pos _
    obtain ⟨p, hp', hv, hmin⟩ := recurrenceFacts.2.2.2 (pairSlot e f) (primeSlot f) hp
      (by rw [pairSlot_log e f he hf]; simp [pairSlot]) hr
    rw [primeSlot_actual] at hv
    have fresh : Eligible (pairSlot e f) (primeSlot f) (q (Pick e f)) := by
      refine ⟨(q_good _).1, (q_good _).2, ?_⟩
      intro i hi hib hval
      rw [primeSlot_actual, mul_comm (q (Pick e f))] at hval
      obtain ⟨E, F, hE, hF, rfl⟩ := earlier_pair_position i f (Pick e f) hi hval
      rw [ih _ hib E F hE hF rfl] at hval
      have keys := eq_sorted_pair hval
      have pos₁ := pick_position E F hE hF
      have pos₂ := pick_position e f he hf
      rw [keys.1, keys.2, pos₂.1] at pos₁
      have rows : E = e := pos₁.1.symm
      rw [pos₂.2] at pos₁
      have cols : F = f := pos₁.2.symm
      subst E
      subst F
      exact (Nat.lt_irrefl _ hib)
    obtain ⟨j, hj⟩ := exists_q ⟨hp'.1, hp'.2.1⟩
    have hle : j ≤ Pick e f := q_strict.le_iff_le.mp (by rw [hj]; exact hmin _ fresh)
    have hj' : ¬ j < Pick e f := by
      intro hlt
      let x := min f j
      let y := max f j
      have xy : x ≤ y := (min_le_left _ _).trans (le_max_left _ _)
      let E := PairRow x y
      let F := PairCol x y
      have valid : 1 ≤ E ∧ F ≤ E := pair_row_valid x y xy
      have prior : Before E F e f := smaller_pick_is_prior e f j he hf hlt
      have earlier := (pairSlot_before valid.1 valid.2 he hf).mpr prior
      apply hp'.2.2 (pairSlot E F) (pairSlot_pos E F) earlier
      rw [primeSlot_actual, ← hj, ih _ earlier E F valid.1 valid.2 rfl]
      have inv : min F (Pick E F) = x ∧ max F (Pick E F) = y := pick_inverts x y xy
      calc
        _ = q x * q y := by rw [← pair_mul_sort F (Pick E F), inv.1, inv.2]
        _ = q j * q f := (pair_mul_sort f j).trans (mul_comm _ _)
    have eq : j = Pick e f := by omega
    rw [← eq, hj, mul_comm]
    exact hv

private theorem q_one : q 1 = 5 := q_of_count (by decide) (by decide)
private theorem q_two : q 2 = 7 := q_of_count (by decide) (by decide)
private theorem q_three : q 3 = 11 := q_of_count (by decide) (by decide)
private theorem q_four : q 4 = 13 := q_of_count (by decide) (by decide)
private theorem q_five : q 5 = 17 := q_of_count (by decide) (by decide)

private theorem small_row (e f : ℕ) (he : 1 ≤ e) (hf : f ≤ e) (hb : e ≤ 5) :
    q f * q (Pick e f) = pairSlot e f → pairSlot e f = 91 := by
  interval_cases e <;> interval_cases f <;>
    norm_num [pairSlot, primeSlot, Pick, A364958GreedyRows.partner,
      q_zero, q_one, q_two, q_three, q_four, q_five]

private theorem late_row (e f : ℕ) (he : 6 ≤ e) (hf : f ≤ e) :
    q f * q (Pick e f) < pairSlot e f := by
  have p : Pick e f ≤ e := by unfold Pick A364958GreedyRows.partner; split_ifs <;> omega
  calc
    q f * q (Pick e f) ≤ (q e) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (q_strict.monotone hf) (q_strict.monotone p)
    _ ≤ (Nat.nth Nat.Prime (e + 1)) ^ 2 := Nat.pow_le_pow_left (q_le_nth e) 2
    _ < 3 ^ e := A364958PrimeBound.row_square_lt_radix e he
    _ ≤ pairSlot e f := Nat.le_add_right _ _

/-- The unique primitive fixed point with two prime factors counted with multiplicity. -/
theorem primitive_semiprime_fixed_iff (n : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n)
    (hs : n.primeFactorsList.length = 2) : a n = n ↔ n = 91 := by
  constructor
  · intro fixed
    have hw := weight_of_output hn (by rwa [fixed])
    rw [fixed, hs] at hw
    obtain ⟨e, f, he, hf, rfl⟩ := weight_three_slot n hc hw.symm
    have form := pairSlot_actual _ e f he hf rfl
    rw [fixed] at form
    by_cases h : e ≤ 5
    · exact small_row e f he hf h form.symm
    · exact ((late_row e f (by omega) hf).ne form.symm).elim
  · rintro rfl
    have h := pairSlot_actual 91 4 2 (by decide) (by decide) (by decide)
    norm_num [Pick, A364958GreedyRows.partner, q_two, q_four] at h
    exact h

end Semiprime


namespace Semiprime

open OMA.S_oeis_a364958 A364958TernaryWeight Finset

theorem parent_data (n : ℕ) (hn : 1 < n) (hc : ¬ 3 ∣ n) :
    let r := n - 3 ^ Nat.log 3 n
    0 < r ∧ r < n ∧ ¬ 3 ∣ r ∧ weight r + 1 = weight n := by
  let t := Nat.log 3 n
  let P := 3 ^ t
  let r := n - P
  change 0 < r ∧ r < n ∧ ¬ 3 ∣ r ∧ weight r + 1 = weight n
  have ppos : 0 < P := by dsimp [P]; positivity
  have base : P ≤ n := Nat.pow_log_le_self _ (by omega)
  have split : P + r = n := by dsimp [r]; omega
  have top : n < 3 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
  have rb : r < 2 * P := by
    rw [pow_succ] at top
    change n < P * 3 at top
    omega
  have hprim : ¬ 3 ∣ r := by
    intro h
    by_cases hz : t = 0
    · have hp : P = 1 := by simp [P, hz]
      have hn' : n < 3 := by simpa [hz] using top
      have he : r = 1 := by omega
      rw [he] at h
      exact (by decide : ¬ 3 ∣ (1 : ℕ)) h
    · have hd : 3 ∣ P := dvd_pow_self _ hz
      exact hc (split ▸ dvd_add hd h)
  have hr : r ≠ 0 := by
    intro h
    apply hprim
    rw [h]
    exact dvd_zero _
  have hw : weight (P + r) = weight r + 1 := weight_bump t r rb
  rw [split] at hw
  exact ⟨by omega, by omega, hprim, hw.symm⟩

end Semiprime



namespace Semiprime

open OMA.S_oeis_a364958 A364958TernaryWeight Finset

private theorem first_value : a 1 = 1 := by simpa using recurrenceFacts.2.2.1 0

private theorem prefix_ne_of_primitive {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hc : ¬ 3 ∣ j) : a i ≠ a j := by
  have j1 : 1 < j := by omega
  obtain ⟨hr, _, _, _⟩ := parent_data j j1 hc
  obtain ⟨p, hp, hv, _⟩ := recurrenceFacts.2.2.2 j _ (by omega) rfl hr
  rw [hv]
  exact hp.2.2 i hi hij

private theorem primitive_inj {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hci : ¬ 3 ∣ i)
    (hcj : ¬ 3 ∣ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (prefix_ne_of_primitive hi hij hcj h).elim
  · exact hij
  · exact (prefix_ne_of_primitive hj hij hci h.symm).elim

/-- A bound for the preceding degree propagates by at most one row's prime slots. -/
theorem propagate_prime_bound (e n L d : ℕ) (hn1 : 1 < n) (hu : n < 3 ^ (e + 1))
    (hc : ¬ 3 ∣ n) (hw : weight n = d + 1)
    (previous : ∀ i, 0 < i → i < n → ¬ 3 ∣ i → weight i = d →
      ∀ p ∈ (a i).primeFactorsList, p ≤ q L) :
    ∀ z ∈ (a n).primeFactorsList, z ≤ q (L + e + 1) := by
  classical
  intro z hz
  have hn : 0 < n := by omega
  let r := n - 3 ^ Nat.log 3 n
  have pn : 0 < r ∧ r < n ∧ ¬ 3 ∣ r ∧ weight r + 1 = weight n := parent_data n hn1 hc
  obtain ⟨hr, hrn, hrc, w⟩ := pn
  have wr : weight r = d := by omega
  let K := L + e + 1
  have primitive_y : ¬ 3 ∣ a r := fun g => hrc ((recurrenceFacts.2.1 r hr).mp g)
  have yne : a r ≠ 0 := by
    intro h
    apply primitive_y
    rw [h]
    exact dvd_zero _
  have wy : (a r).primeFactorsList.length + 1 = weight r := weight_of_output hr primitive_y
  have tbound : Nat.log 3 n < e + 1 := Nat.log_lt_of_lt_pow hn.ne' hu
  let pool := Icc (L + 1) K
  let target := (range (e + 1)).erase (Nat.log 3 n)
  have fresh : ∃ j ∈ pool, Eligible n r (q j) := by
    by_contra! h
    have blocker (j : ℕ) (hj : j ∈ pool) : ∃ i,
        0 < i ∧ i < n ∧ a i = q j * a r ∧ i = r + 3 ^ Nat.log 3 i := by
      have notAvoid : ¬ ∀ i, 0 < i → i < n → a i ≠ q j * a r :=
        fun avoid => h j hj ⟨(q_good j).1, (q_good j).2, avoid⟩
      push Not at notAvoid
      obtain ⟨i, hi, hin, val⟩ := notAvoid
      have pjprim : ¬ 3 ∣ q j := fun b =>
        (q_good j).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (q_good j).1).mp b).symm
      have pi : ¬ 3 ∣ a i := by
        rw [val, Nat.Prime.dvd_mul Nat.prime_three]
        exact not_or.mpr ⟨pjprim, primitive_y⟩
      have hic : ¬ 3 ∣ i := fun b => pi ((recurrenceFacts.2.1 i hi).mpr b)
      have hi1 : 1 < i := by
        by_contra! g
        have eq : i = 1 := by omega
        rw [eq, first_value] at val
        have b : q j ≤ q j * a r := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero yne)
        have prime := (q_good j).1.two_le
        omega
      have pl := (Nat.perm_primeFactorsList_mul (q_good j).1.ne_zero yne).length_eq
      rw [Nat.primeFactorsList_prime (q_good j).1, List.length_append, List.length_singleton] at pl
      have wi : (a i).primeFactorsList.length + 1 = weight i := weight_of_output hi pi
      rw [val, pl] at wi
      let ri := i - 3 ^ Nat.log 3 i
      have pd : 0 < ri ∧ ri < i ∧ ¬ 3 ∣ ri ∧ weight ri + 1 = weight i := parent_data i hi1 hic
      obtain ⟨hri, hrii, hric, wri⟩ := pd
      have eqw : weight ri = weight r := by omega
      have ri_ne : a ri ≠ 0 := by
        intro bz
        apply hric ((recurrenceFacts.2.1 ri hri).mp ?_)
        rw [bz]
        exact dvd_zero _
      obtain ⟨p, hp, vip, _⟩ := recurrenceFacts.2.2.2 i ri hi rfl hri
      have div : q j ∣ p * a ri := by
        rw [← vip, val]
        exact dvd_mul_right _ _
      have peq : q j = p := by
        rcases ((q_good j).1.dvd_mul).mp div with pdiv | cofactor
        · exact (Nat.prime_dvd_prime_iff_eq (q_good j).1 hp.1).mp pdiv
        · have mem := (Nat.mem_primeFactorsList ri_ne).mpr ⟨(q_good j).1, cofactor⟩
          have top := previous ri hri (hrii.trans hin) hric (eqw.trans wr) (q j) mem
          have small : L < j := (Finset.mem_Icc.mp hj).1
          exact (not_lt_of_ge top (q_strict small)).elim
      have same : a ri = a r := by
        rw [← peq] at vip
        exact Nat.eq_of_mul_eq_mul_left (q_good j).1.pos (vip.symm.trans val)
      have req : ri = r := primitive_inj hri hr hric hrc same
      have eqi : ri + 3 ^ Nat.log 3 i = i :=
        Nat.sub_add_cancel (Nat.pow_log_le_self _ hi.ne')
      exact ⟨i, hi, hin, val, by rw [← req]; exact eqi.symm⟩
    let ix (j : ℕ) : ℕ := if hj : j ∈ pool then (blocker j hj).choose else 0
    have spec {j : ℕ} (hj : j ∈ pool) :
        0 < ix j ∧ ix j < n ∧ a (ix j) = q j * a r ∧ ix j = r + 3 ^ Nat.log 3 (ix j) := by
      simpa [ix, dif_pos hj] using (blocker j hj).choose_spec
    let row (j : ℕ) : ℕ := Nat.log 3 (ix j)
    have cc : pool.card ≤ target.card :=
      Finset.card_le_card_of_injOn row (by
        intro j hj
        have sp := spec hj
        have hlt : row j < e + 1 := Nat.log_lt_of_lt_pow sp.1.ne' (sp.2.1.trans hu)
        have ne : row j ≠ Nat.log 3 n := by
          intro eq
          change Nat.log 3 (ix j) = Nat.log 3 n at eq
          have ie := sp.2.2.2
          rw [eq] at ie
          have ne' : n = r + 3 ^ Nat.log 3 n :=
            (Nat.sub_add_cancel (Nat.pow_log_le_self _ hn.ne')).symm
          omega
        exact Finset.mem_erase.mpr ⟨ne, Finset.mem_range.mpr hlt⟩) (by
        intro i hi j hj eq
        have ai := (spec hi).2.2.2
        have aj := (spec hj).2.2.2
        change Nat.log 3 (ix i) = Nat.log 3 (ix j) at eq
        rw [eq, ← aj] at ai
        have eqv := (spec hi).2.2.1.symm.trans ((congrArg a ai).trans (spec hj).2.2.1)
        exact q_strict.injective (Nat.mul_right_cancel (Nat.pos_of_ne_zero yne) eqv))
    have left : pool.card = e + 1 := by simp [pool, Nat.card_Icc, K]; omega
    have right : target.card = e := by
      rw [show target = (range (e + 1)).erase (Nat.log 3 n) from rfl,
        Finset.card_erase_of_mem (Finset.mem_range.mpr tbound), Finset.card_range]
      omega
    omega
  obtain ⟨j, hj, hj'⟩ := fresh
  obtain ⟨p, hp, val, least⟩ := recurrenceFacts.2.2.2 n r hn rfl hr
  have pbound : p ≤ q K := (least _ hj').trans (q_strict.monotone (Finset.mem_Icc.mp hj).2)
  rw [val] at hz
  rcases (Nat.mem_primeFactorsList_mul hp.1.ne_zero yne).mp hz with mz | mz
  · rw [Nat.primeFactorsList_prime hp.1, List.mem_singleton] at mz
    rwa [mz]
  · exact (previous r hr hrn hrc wr z mz).trans (q_strict.monotone (by omega))

/-- The prime-factor index grows by at most one row's number of possible parents
at each multiplication in the primitive exact recurrence. -/
theorem linear_prime_bound (e n : ℕ) : 0 < n → n < 3 ^ (e + 1) → ¬ 3 ∣ n →
    ∀ z ∈ (a n).primeFactorsList, z ≤ q ((weight n - 1) * (e + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hu hc z hz
    by_cases h1 : n = 1
    · subst n
      simp [first_value] at hz
    have hn1 : 1 < n := by omega
    obtain ⟨hr, _, _, hweight⟩ := parent_data n hn1 hc
    let d := weight (n - 3 ^ Nat.log 3 n)
    have wd : weight n = d + 1 := hweight.symm
    have dpos : 0 < d := by
      have hprim : ¬ 3 ∣ a (n - 3 ^ Nat.log 3 n) := by
        obtain ⟨_, _, hc', _⟩ := parent_data n hn1 hc
        exact fun h => hc' ((recurrenceFacts.2.1 _ hr).mp h)
      have w := weight_of_output hr hprim
      change (a (n - 3 ^ Nat.log 3 n)).primeFactorsList.length + 1 = d at w
      omega
    have out := propagate_prime_bound e n ((d - 1) * (e + 1)) d hn1 hu hc wd (by
      intro i hi hin hci wi p hp
      have cap := ih i hin hi (hin.trans hu) hci p hp
      rwa [wi] at cap) z hz
    have idx : (d - 1) * (e + 1) + e + 1 = (weight n - 1) * (e + 1) := calc
      _ = (d - 1 + 1) * (e + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = d * (e + 1) := by congr 1; omega
      _ = _ := by rw [wd, Nat.add_sub_cancel]
    rwa [idx] at out


end Semiprime



namespace Semiprime

open OMA.S_oeis_a364958 A364958TernaryWeight

private theorem product_le_power (l : List ℕ) (b : ℕ) (h : ∀ p ∈ l, p ≤ b) :
    l.prod ≤ b ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- Bound the exact primitive output by the linear prime envelope raised to its degree. -/
theorem primitive_output_pow_bound (n e : ℕ) (hn : 0 < n) (hu : n < 3 ^ (e + 1))
    (hc : ¬ 3 ∣ n) : a n ≤ q ((weight n - 1) * (e + 1)) ^ (weight n - 1) := by
  have out_prim : ¬ 3 ∣ a n := fun h => hc ((recurrenceFacts.2.1 n hn).mp h)
  have out_ne : a n ≠ 0 := by
    intro h
    exact out_prim (h ▸ dvd_zero 3)
  have count := weight_of_output hn out_prim
  change (a n).primeFactorsList.length + 1 = weight n at count
  have length_eq : (a n).primeFactorsList.length = weight n - 1 := by omega
  have bound := product_le_power (a n).primeFactorsList _ (linear_prime_bound e n hn hu hc)
  rwa [Nat.prod_primeFactorsList out_ne, length_eq] at bound

private theorem linear_multiplier (n e : ℕ) (hn : 1 < n) (hu : n < 3 ^ (e + 1))
    (hc : ¬ 3 ∣ n) : ∃ p, p.Prime ∧ p ≠ 3 ∧ a n = p * a (n - 3 ^ Nat.log 3 n) ∧
        p ≤ q ((weight n - 1) * (e + 1)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨hr, _, _, _⟩ := parent_data n hn hc
  obtain ⟨p, hp, val, _⟩ := recurrenceFacts.2.2.2 n _ hn0 rfl hr
  have out_ne : a n ≠ 0 := by
    intro h
    exact hc ((recurrenceFacts.2.1 n hn0).mp (h ▸ dvd_zero 3))
  have hdiv : p ∣ a n := by rw [val]; exact dvd_mul_right _ _
  exact ⟨p, hp.1, hp.2.1, val, linear_prime_bound e n hn0 hu hc p
    ((Nat.mem_primeFactorsList out_ne).mpr ⟨hp.1, hdiv⟩)⟩

private theorem fixed_weight (n d : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = d) (hf : a n = n) : weight n = d + 1 := by
  have hw := weight_of_output hn (by rwa [hf])
  rw [hf, hd] at hw
  exact hw.symm

/-- A fixed point is a small prime multiple of the exact output at its parent. -/
theorem fixed_child_candidate (n d : ℕ) (hn : 1 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = d) (hf : a n = n) :
    ∃ p, p.Prime ∧ p ≠ 3 ∧ n = p * a (n - 3 ^ Nat.log 3 n) ∧
      p ≤ q (d * (Nat.log 3 n + 1)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨p, prime, not_three, eq, cap⟩ := linear_multiplier n (Nat.log 3 n) hn
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _) hc
  rw [fixed_weight n d hn0 hc hd hf, Nat.add_sub_cancel] at cap
  rw [hf] at eq
  exact ⟨p, prime, not_three, eq, cap⟩

/-- A finite cap on one parent output suffices to exclude a fixed point in its row. -/
theorem fixed_excluded_by_parent (n d b : ℕ) (hn : 1 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = d) (hb : a (n - 3 ^ Nat.log 3 n) ≤ b)
    (h : q (d * (Nat.log 3 n + 1)) * b < 3 ^ Nat.log 3 n) : a n ≠ n := by
  intro hf
  have hn0 : 0 < n := by omega
  obtain ⟨p, _, _, hp, hq⟩ := linear_multiplier n (Nat.log 3 n) hn
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _) hc
  rw [fixed_weight n d hn0 hc hd hf, Nat.add_sub_cancel] at hq
  have upper := (Nat.mul_le_mul hq hb).trans_lt h
  rw [← hp, hf] at upper
  exact (not_lt_of_ge (Nat.pow_log_le_self _ hn0.ne')) upper

/-- Two applications of the prime envelope reduce the comparison to a grandparent cap. -/
theorem fixed_excluded_by_grandparent (n d b : ℕ) (hn : 1 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = d) (hd2 : 2 ≤ d)
    (hb : let r := n - 3 ^ Nat.log 3 n; a (r - 3 ^ Nat.log 3 r) ≤ b)
    (h : q (d * (Nat.log 3 n + 1)) * (q ((d - 1) * (Nat.log 3 n + 1)) * b) <
      3 ^ Nat.log 3 n) : a n ≠ n := by
  intro hf
  let r := n - 3 ^ Nat.log 3 n
  have hn0 : 0 < n := by omega
  have wh := fixed_weight n d hn0 hc hd hf
  have pd : 0 < r ∧ r < n ∧ ¬ 3 ∣ r ∧ weight r + 1 = weight n := parent_data n hn hc
  obtain ⟨hr, hrn, hrc, w⟩ := pd
  have wr : weight r = d := by omega
  have hr1 : 1 < r := by
    by_contra! hsmall
    have eq : r = 1 := by omega
    rw [eq, show weight 1 = 1 from by decide] at wr
    omega
  obtain ⟨p, _, _, hp, hq⟩ := linear_multiplier r (Nat.log 3 n) hr1
    (hrn.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)) hrc
  rw [wr] at hq
  have cap := Nat.mul_le_mul hq hb
  rw [← hp] at cap
  exact fixed_excluded_by_parent n d _ hn hc hd cap h hf

private theorem prime_le_dyadic (c k : ℕ) (h : k * (c + 2) + 1 < 2 ^ k) : q c ≤ 2 ^ k := by
  have hcnt : c + 2 ≤ Nat.primeCounting (2 ^ k) := by
    have hp := A364958PrimeBound.dyadic_count k
    by_contra! h'
    have hm := Nat.mul_le_mul_left k (show Nat.primeCounting (2 ^ k) ≤ c + 1 by omega)
    rw [Nat.mul_add] at hm h
    omega
  apply (q_le_nth _).trans
  apply Nat.le_of_lt_succ
  exact Nat.nth_lt_of_lt_count (show c + 1 < Nat.count Nat.Prime (2 ^ k + 1) from hcnt)

/-- A degree-independent exclusion using the dyadic prime-count lower bound. -/
theorem fixed_excluded_by_dyadic (n d k : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = d) (he : 0 < Nat.log 3 n)
    (hk : k * d ≤ Nat.log 3 n)
    (hcount : k * (d * (Nat.log 3 n + 1) + 2) + 1 < 2 ^ k) : a n ≠ n := by
  intro hf
  let e := Nat.log 3 n
  have cap := primitive_output_pow_bound n e hn (Nat.lt_pow_succ_log_self (by decide) _) hc
  rw [fixed_weight n d hn hc hd hf, Nat.add_sub_cancel] at cap
  have upper : a n < 3 ^ e := calc
    a n ≤ q (d * (e + 1)) ^ d := cap
    _ ≤ (2 ^ k) ^ d := Nat.pow_le_pow_left (prime_le_dyadic _ _ hcount) d
    _ = 2 ^ (k * d) := by rw [pow_mul]
    _ ≤ 2 ^ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr hk
    _ < 3 ^ e := Nat.pow_lt_pow_left (by decide) he.ne'
  rw [hf] at upper
  exact (not_lt_of_ge (Nat.pow_log_le_self _ hn.ne')) upper

private theorem quadratic_le_pow (c k₀ k : ℕ) (h₀ : 2 ≤ k₀) (hk : k₀ ≤ k)
    (base : c * (k₀ + 1) ^ 2 ≤ 2 ^ k₀) : c * (k + 1) ^ 2 ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simpa using base
  | succ j ih =>
    let k := k₀ + j
    have lower : 3 * (k + 1) ≤ (k + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by dsimp [k]; omega)
    have grows : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := calc
      _ = (k + 1) ^ 2 + 2 * (k + 1) + 1 := by ring
      _ ≤ _ := by omega
    change c * (k + 1 + 1) ^ 2 ≤ 2 ^ (k + 1)
    calc
      _ ≤ c * (2 * (k + 1) ^ 2) := Nat.mul_le_mul_left c grows
      _ = (c * (k + 1) ^ 2) * 2 := by ring
      _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (k + 1) := by rw [← pow_succ]

private theorem count_from_quadratic (c k b : ℕ) (hb : 2 ≤ b) (hlin : c + 2 ≤ b * (k + 1))
    (hpoly : b * (k + 1) ^ 2 ≤ 2 ^ k) : k * (c + 2) + 1 < 2 ^ k := by
  have positive : 1 < b * (k + 1) := by
    exact hb.trans (Nat.le_mul_of_pos_right _ (by omega))
  apply lt_of_lt_of_le _ hpoly
  calc
    _ ≤ k * (b * (k + 1)) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left k hlin) 1
    _ < k * (b * (k + 1)) + b * (k + 1) := Nat.add_lt_add_left positive _
    _ = _ := by ring

theorem seven_prime_envelope (e : ℕ) (he : 65 ≤ e) : q (7 * (e + 1)) ^ 7 < 3 ^ e := by
  let k := e / 5
  have hk : 13 ≤ k := by dsimp [k]; omega
  have hpoly := quadratic_le_pow 36 13 k (by decide) hk (by decide)
  have hlin : 7 * (e + 1) + 2 ≤ 36 * (k + 1) := by dsimp [k] at *; omega
  have hq : q (7 * (e + 1)) ≤ 2 ^ k :=
    prime_le_dyadic _ _ (count_from_quadratic _ _ 36 (by decide) hlin hpoly)
  apply (Nat.pow_le_pow_left hq 7).trans_lt
  by_contra! bad
  have squares := Nat.pow_le_pow_left bad 2
  apply not_lt_of_ge squares
  calc
    (((2 : ℕ) ^ k) ^ 7) ^ 2 = 2 ^ (14 * k) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ 2 ^ (3 * e) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by dsimp [k]; omega)
    _ = 8 ^ e := by rw [pow_mul]; rfl
    _ < 9 ^ e := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = (3 ^ e) ^ 2 := by change ((3 : ℕ) ^ 2) ^ e = _; rw [← pow_mul, ← pow_mul]; congr 1; omega

/-- The exact recurrence excludes primitive seven-factor fixed points above row 64. -/
theorem seven_factors_late (n : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = 7) (he : 65 ≤ Nat.log 3 n) : a n ≠ n := by
  intro hf
  have wh := fixed_weight n 7 hn hc hd hf
  have cap := primitive_output_pow_bound n (Nat.log 3 n) hn
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _) hc
  rw [wh] at cap
  have lt := cap.trans_lt (seven_prime_envelope _ he)
  rw [hf] at lt
  exact (not_lt_of_ge (Nat.pow_log_le_self _ hn.ne')) lt

/-- The exact recurrence excludes primitive eight-factor fixed points above row 111. -/
theorem eight_factors_late (n : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = 8) (he : 112 ≤ Nat.log 3 n) : a n ≠ n := by
  let e := Nat.log 3 n
  let k := e / 8
  have hk : 14 ≤ k := by dsimp [k, e]; omega
  have hpoly := quadratic_le_pow 65 14 k (by decide) hk (by decide)
  have hlin : 8 * (e + 1) + 2 ≤ 65 * (k + 1) := by dsimp [k]; omega
  apply fixed_excluded_by_dyadic n 8 k hn hc hd (by omega) (by dsimp [k, e]; omega)
  exact count_from_quadratic _ _ 65 (by decide) hlin hpoly

/-- Positive degrees each have an explicit finite window of possible fixed points. -/
theorem fixed_excluded_above_degree_cutoff (n d : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n)
    (hd : n.primeFactorsList.length = d) (hdpos : 0 < d)
    (he : d * (4 * (d.log2 + 1) + 5) ≤ Nat.log 3 n) : a n ≠ n := by
  let e := Nat.log 3 n
  let b := d.log2 + 1
  let k₀ := 4 * b + 5
  let k := e / d
  let c := d ^ 2 + 2
  have hpos : 0 < k₀ := by dsimp [k₀]; omega
  have hepos : 0 < e := (Nat.mul_pos hdpos hpos).trans_le he
  have hk : k₀ ≤ k := (Nat.le_div_iff_mul_le hdpos).mpr (by rw [Nat.mul_comm]; exact he)
  have hb : b ≤ d := (Nat.log2_lt hdpos.ne').mpr Nat.lt_two_pow_self
  have hbpow : d + 1 ≤ 2 ^ b := Nat.lt_log2_self
  have hlen : k₀ + 1 ≤ 5 * (d + 1) := by dsimp [k₀]; omega
  have hcbd : c ≤ (d + 1) ^ 2 := calc
    c ≤ d ^ 2 + (2 * d + 1) := Nat.add_le_add_left (by omega) _
    _ = _ := by ring
  have base : c * (k₀ + 1) ^ 2 ≤ 2 ^ k₀ := calc
    _ ≤ (d + 1) ^ 2 * (5 * (d + 1)) ^ 2 := Nat.mul_le_mul hcbd (Nat.pow_le_pow_left hlen 2)
    _ = 25 * (d + 1) ^ 4 := by ring
    _ ≤ 32 * (d + 1) ^ 4 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 32 * (2 ^ b) ^ 4 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hbpow 4)
    _ = 2 ^ (b * 4) * 2 ^ 5 := by
      rw [pow_mul]
      exact Nat.mul_comm _ _
    _ = 2 ^ (b * 4 + 5) := (pow_add _ _ _).symm
    _ = 2 ^ k₀ := by dsimp [k₀]; rw [Nat.mul_comm b 4]
  have cover : e + 1 ≤ d * (k + 1) := by
    have eq := Nat.div_add_mod e d
    have rem := Nat.mod_lt e hdpos
    rw [Nat.mul_add, Nat.mul_one]
    dsimp [k]
    omega
  have hlin : d * (e + 1) + 2 ≤ c * (k + 1) := calc
    _ ≤ d * (d * (k + 1)) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ cover) _
    _ ≤ d * (d * (k + 1)) + 2 * (k + 1) := by omega
    _ = _ := by dsimp [c]; ring
  have hpoly := quadratic_le_pow c k₀ k (by omega) hk base
  apply fixed_excluded_by_dyadic n d k hn hc hd hepos (Nat.div_mul_le_self e d)
  exact count_from_quadratic _ _ c (by omega) hlin hpoly


end Semiprime

namespace Semiprime

open OMA.S_oeis_a364958

private theorem dilation (n : ℕ) (hn : 0 < n) : a (3*n)=3*a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let t:=Nat.log 3 n
    let P:=3^t
    have ple : P ≤ n:=Nat.pow_log_le_self 3 hn.ne'
    have pos : 0 < P:=by dsimp [P];positivity
    have lg : Nat.log 3 (3*n)=t+1 := by rw [mul_comm,Nat.log_mul_base (by decide) hn.ne']
    have shift : 3^(t+1)=3*P:=by rw [pow_succ,mul_comm]
    by_cases base : n=P
    · rw [base,(recurrenceFacts.2.2.1),←shift,(recurrenceFacts.2.2.1)]
    let r:=n-P
    have hr : 0 < r:=by dsimp [r];omega
    have lr : r < n:=by dsimp [r];omega
    have eq : 3*r=3*n-3^Nat.log 3 (3*n):=by rw [lg,shift];dsimp [r];omega
    have small:=ih r lr hr
    have iff (q : ℕ) : Eligible (3*n) (3*r) q ↔ Eligible n r q := by
      constructor
      · rintro ⟨hp,hq,avoid⟩
        refine ⟨hp,hq,?_⟩
        intro i hi lt e
        have av:=avoid (3*i) (by omega) (by omega)
        apply av
        rw [ih i lt hi,small,e];ring
      · rintro ⟨hp,hq,avoid⟩
        refine ⟨hp,hq,?_⟩
        intro i hi lt e
        have dv : 3 ∣ a i := by rw [e,small];exact (dvd_mul_right 3 (a r)).trans (dvd_mul_left _ _)
        obtain ⟨j,rfl⟩:=(recurrenceFacts.2.1 i hi).mp dv
        rw [ih j (by omega) (by omega),small] at e
        apply avoid j (by omega) (by omega)
        nlinarith
    obtain ⟨p,e1,v1,m1⟩:=recurrenceFacts.2.2.2 n r hn rfl hr
    obtain ⟨q,e2,v2,m2⟩:=recurrenceFacts.2.2.2 (3*n) (3*r) (by omega) eq (by omega)
    have equal : p=q:=le_antisymm (m1 _ ((iff q).mp e2)) (m2 _ ((iff p).mpr e1))
    rw [v2,v1,small,equal];ring

end Semiprime

namespace Semiprime

open OMA.S_oeis_a364958 Finset

set_option maxHeartbeats 1500000 in
/-- The first 91 outputs, certified by checking each greedy selection. -/
private theorem small_cores (n : ℕ) (hn : 0 < n) (bound : n ≤ 91) (core : ¬ 3 ∣ n) :
    a n = n ↔ n ∈ ({1, 2, 8, 91} : Finset ℕ) := by
  let v (n : ℕ) : ℕ := step (seqList n)

  have history (k : ℕ) : seqList k=(List.range k).map v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change seqList k ++ [v k] = _
      rw [ih,List.range_succ,List.map_append];rfl

  have lookup (n r : ℕ) (hr : r < n) : (seqList n).getD r 0=v r := by
    rw [history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)];simp

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a;simpa using lookup (n+1) n (by omega)

  let verified_step (L : List ℕ) (z : ℕ) : Bool :=
    let n:=L.length+1
    let r:=n-3^Nat.log 3 n
    let y:=L.getD (r-1) 0
    let p:=z/y
    if r=0 then decide (z=n) else
      decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) &&
        (List.range p).all (fun q => decide (q.Prime → q≠3 → q*y∈L))

  have verified_step_sound (L : List ℕ) (z : ℕ) (h : verified_step L z=true) : step L=z := by
    let n:=L.length+1
    let r:=n-3^Nat.log 3 n
    let y:=L.getD (r-1) 0
    let p:=z/y
    change (if r=0 then decide (z=n) else decide (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) && (List.range p).all (fun q => decide (q.Prime → q≠3 → q*y∈L))) = true at h
    by_cases stop : r=0
    · have e : z=n := by simpa only [if_pos stop,decide_eq_true_eq] using h
      change (if r=0 then n else _) = z
      rw [if_pos stop,e]
    · have hh : (p.Prime ∧ p≠3 ∧ z=p*y ∧ z∉L) ∧ ∀ q < p,q.Prime → q≠3 → q*y∈L := by
        simpa only [if_neg stop,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] using h
      change (if r=0 then n else _) = z
      rw [if_neg stop]
      let S:= {x : ℕ | ∃ q : ℕ,q.Prime ∧ q≠3 ∧ x=q*y ∧ x∉L}
      have member : z∈S:=⟨p,hh.1⟩
      refine le_antisymm (Nat.sInf_le member) ?_
      obtain ⟨q,hq,q3,eq,un⟩:=Nat.sInf_mem (show S.Nonempty from ⟨z,member⟩)
      have le : p ≤ q := by
        by_contra! lo
        exact un (eq ▸ hh.2 q lo hq q3)
      rw [hh.1.2.2.1,eq];exact Nat.mul_le_mul_right _ le

  have take_next (l : List ℕ) (i : ℕ) (hi : i < l.length) :
      l.take (i+1)=l.take i ++ [l.getD i 0] := by
    induction l generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
        change x :: xs.take (i+1) = x :: (xs.take i ++ [xs.getD i 0])
        rw [ih i (by simpa using hi)]

  have certificate_sound (tab : List ℕ)
      (checked : (List.range tab.length).all (fun i => verified_step (tab.take i) (tab.getD i 0))=true) :
      seqList tab.length=tab := by
    have specs:=List.all_eq_true.mp checked
    have agree (k : ℕ) (hk : k ≤ tab.length) : seqList k=tab.take k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hi : k < tab.length:=by omega
        have good:=specs k (List.mem_range.mpr hi)
        rw [seqList,ih hi.le,verified_step_sound _ _ good,←take_next tab k hi]
    simpa only [List.take_length] using agree tab.length (le_refl _)

  let tab : List ℕ := [1, 2, 3, 5, 4, 6, 10, 8, 9, 7, 14, 15, 25, 20, 12, 50, 16, 18, 35, 28, 30, 125, 40, 24, 100, 32, 27, 11, 22, 21, 55, 44, 42, 70, 56, 45, 49, 98, 75, 175, 140, 60, 250, 80, 36, 245, 196, 150, 625, 200, 48, 500, 64, 54, 77, 110, 105, 275, 88, 84, 350, 112, 90, 343, 490, 375, 875, 280, 120, 1250, 160, 72, 1225, 392, 300, 3125, 400, 96, 1000, 128, 81, 13, 26, 33, 65, 52, 66, 130, 104, 63, 91]
  have checked : (List.range tab.length).all (fun i => verified_step (tab.take i) (tab.getD i 0))=true := by
    dsimp only [verified_step,tab]
    decide +kernel
  have valid:=certificate_sound tab checked
  have ln : tab.length=91 := rfl
  rw [ln] at valid
  have position : ∃ j,n=j+1:=⟨n-1,by omega⟩
  obtain ⟨j,rfl⟩:=position
  rw [original,←lookup 91 j (by omega),valid]
  have table_info : ∀ i : Fin 91, ¬3 ∣ i.val+1 →
      (tab.getD i.val 0=i.val+1 ↔ i.val+1 ∈ ({1,2,8,91}:Finset ℕ)) := by decide +kernel
  exact table_info ⟨j,by omega⟩ core

end Semiprime

namespace OMA.R_oeis_a364958_R3

open OMA.S_oeis_a364958 A364958TernaryWeight Semiprime

private theorem degree_at_least_three (n : ℕ) (hn : 91 < n) (hc : ¬ 3 ∣ n) (hf : a n = n) :
    3 ≤ n.primeFactorsList.length := by
  have hn0 : 0 < n := by omega
  by_contra! small
  interval_cases h : n.primeFactorsList.length
  · have empty : n.primeFactorsList = [] := List.length_eq_zero_iff.mp h
    have trivialN := (Nat.primeFactorsList_eq_nil n).mp empty
    omega
  · obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
    have pn := Nat.prod_primeFactorsList hn0.ne'
    rw [hp, List.prod_singleton] at pn
    have mem : p ∈ n.primeFactorsList := by simp [hp]
    have prime : n.Prime := pn ▸ Nat.prime_of_mem_primeFactorsList mem
    have w := weight_of_output hn0 (by rwa [hf])
    rw [hf, h] at w
    have parity := Nat.modEq_digits_sum 2 3 (by decide) n
    change n % 2 = (Nat.digits 3 n).sum % 2 at parity
    rw [← w] at parity
    have two : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using parity)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp two
    omega
  · have eq := (primitive_semiprime_fixed_iff n hn0 hc h).mp hf
    omega

private theorem window (n : ℕ) (hn : 0 < n) (hc : ¬ 3 ∣ n) (hf : a n = n)
    (hd : 0 < n.primeFactorsList.length) :
    let d := n.primeFactorsList.length
    Nat.log 3 n < d * (4 * (d.log2 + 1) + 5) := by
  change Nat.log 3 n < n.primeFactorsList.length * (4 * (n.primeFactorsList.length.log2 + 1) + 5)
  by_contra! large
  exact fixed_excluded_above_degree_cutoff n _ hn hc rfl hd large hf

/-- The remaining low degrees fit in a finite search window. The final hypothesis
is the necessary test against the exact output at the ternary parent. -/
def H1 : Prop := ∀ n : ℕ, 91 < n → ¬ 3 ∣ n →
    let d := n.primeFactorsList.length
    let e := Nat.log 3 n
    3 ≤ d → d ≤ 8 → e < (if d = 7 then 65 else if d = 8 then 112 else d * (4 * (d.log2 + 1) + 5)) →
    (Nat.digits 3 n).sum = d + 1 →
    (∃ p, p.Prime ∧ p ≠ 3 ∧ n = p * a (n - 3 ^ e) ∧ p ≤ Nat.nth Nat.Prime (d * (e + 1) + 1)) →
    a n ≠ n

/-- At each remaining degree it suffices to check finitely many ternary rows,
and only candidates having the necessary prime multiplier at their parent. -/
def H2 : Prop := ∀ n : ℕ, 91 < n → ¬ 3 ∣ n →
    let d := n.primeFactorsList.length
    let e := Nat.log 3 n
    9 ≤ d → e < d * (4 * (d.log2 + 1) + 5) →
    (Nat.digits 3 n).sum = d + 1 →
    (∃ p, p.Prime ∧ p ≠ 3 ∧ n = p * a (n - 3 ^ e) ∧ p ≤ Nat.nth Nat.Prime (d * (e + 1) + 1)) →
    a n ≠ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364958.main := by
  intro hlow hhigh n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hf
    have hn0 : 0 < n := by omega
    by_cases h3 : 3 ∣ n
    · obtain ⟨r, hr⟩ := h3
      have rpos : 0 < r := by omega
      rw [hr, dilation r rpos] at hf
      obtain ⟨k, hk, m, hm⟩ := ih r (by omega) rpos (by omega)
      exact ⟨k, hk, m + 1, by rw [hr, hm, pow_succ]; ring⟩
    · by_cases h91 : n ≤ 91
      · have hk := (small_cores n hn0 h91 h3).mp hf
        exact ⟨n, hk, 0, by simp⟩
      · let d := n.primeFactorsList.length
        let e := Nat.log 3 n
        have hd := degree_at_least_three n (by omega) h3 hf
        have wt := weight_of_output hn0 (by rwa [hf])
        rw [hf] at wt
        have win := window n hn0 h3 hf (by omega)
        obtain ⟨p, php, ph3, pv, pb⟩ := fixed_child_candidate n d (by omega) h3 rfl hf
        have child : ∃ p, p.Prime ∧ p ≠ 3 ∧ n = p * a (n - 3 ^ e) ∧ p ≤ Nat.nth Nat.Prime (d * (e + 1) + 1) :=
          ⟨p, php, ph3, pv, pb.trans (q_le_nth _)⟩
        by_cases dlo : d ≤ 8
        · have ewin : e < (if d = 7 then 65 else if d = 8 then 112 else d * (4 * (d.log2 + 1) + 5)) := by
            split_ifs with h7 h8
            · by_contra! large
              exact seven_factors_late n hn0 h3 h7 large hf
            · by_contra! large
              exact eight_factors_late n hn0 h3 h8 large hf
            · exact win
          exact (hlow n (by omega) h3 hd dlo ewin wt.symm child hf).elim
        · exact (hhigh n (by omega) h3 (by omega) win wt.symm child hf).elim

end OMA.R_oeis_a364958_R3
