import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1

/-! Finite searches in this proof are evaluated by the Lean kernel. A factor
tree prefix is reused only after its entire row has been certified. -/
/- DivisorChain -/
section
namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230
end

/- PrimePowerChain -/
section
namespace A340230.PrimePower

/-- The successive distinct prime powers of an integer with 2^k divisors. -/
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)

private theorem eq_one_of_card_one {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound

/-- Every integer in the specified divisor-count class is represented. -/
theorem chain_of_tau (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := eq_one_of_card_one hn (by simpa using ht)
      subst n
      exact .one lo
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have htau : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans htau⟩
    obtain ⟨v,hvk,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have hchild : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div hvk (by decide : 0 < 2), ← ht, htau, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have hrough (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqu.trans (Nat.ordCompl_dvd n p))
      have hne : q ≠ p := by rintro rfl; exact hnot hqu
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' hchild hrough
    have chain := Chain.step hp (rough p hp hpn) hvpos tail
    have hk' : v + (k-v) = k := by omega
    have he' : 2^v-1 = e := by omega
    rwa [hk', he', hm] at chain

/-- The exponent sum gives a cheap safe stop in every prime loop. -/
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega

private theorem odd_power_unit {p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have tab : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := tab ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have hpos : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)

/-- With an odd-prime terminal power, the target residue determines its prime residue. -/
theorem terminal_residue {base p v : ℕ} (hp : p.Prime) (hlo : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (odd_power_unit hp hlo hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have tab : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply tab ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h

/-- Walk an arithmetic progression, stopping as soon as its power exceeds the cap. -/
def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true

theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu

/-- Check one possible contribution v to the binary logarithm of the divisor count. -/
def inspect (bound : ℕ) (primeOK reject : ℕ → Bool) (recur : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let strt := (lo/24)*24 + (19*(base%24))%24
    scan (fun p => decide (p < lo) || !primeOK p || reject (base*p^ex)) cap ex 24 (bound+1) strt
  else
    scan (fun p => !primeOK p || recur remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo

/-- The initial depth is k. Each recursive factor consumes at least one unit. -/
def verify (bound : ℕ) (primeOK reject : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => reject base
  | depth+1, k, lo, base =>
    if k = 0 then reject base
    else (List.range k).all fun j => inspect bound primeOK reject
      (verify bound primeOK reject depth) k lo base (j+1)

theorem verify_sound (bound : ℕ) (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (hlo : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (hmod : (base*n)%24 = 19)
    (checked : verify bound primeOK reject depth k lo base = true) : reject (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have jlt : v-1 < v+k := by omega
      have hi := checked (v-1) jlt
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have hlower : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have hcap : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ hlower)).trans hbound
      have pbound : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (hcap.trans (Nat.div_le_self _ _))
      have hrem : v+k-v = k := by omega
      by_cases hk : k = 0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at hmod hbound ⊢
        have hr := terminal_residue hp (hlo.trans hlp) hv hmod
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have hidx : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [inspect,hrem,ite_true] at hi
        have hh := scan_mem _ _ _ _ _ start j hi hj
          (by simpa only [hidx,Nat.add_zero] using hcap)
        rw [hidx] at hh
        simpa [not_lt.mpr hlp,prime_ok p hp,e] using hh
      · simp only [inspect,hrem,if_neg hk] at hi
        have hidx : lo+(p-lo)*1 = p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [hidx] using hcap)
        rw [hidx] at hh
        simp only [prime_ok p hp,Bool.not_true,Bool.false_or] at hh
        have hnext :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using hmod) hh
        simpa only [Nat.mul_assoc] using hnext

/-- Reduce the prime-start branch to one reflected enumeration and a rejection rule. -/
theorem prime_start_bound (primeOK reject : ℕ → Bool)
    (prime_ok : ∀ p : ℕ, p.Prime → primeOK p = true)
    (checked : verify 213536830506 primeOK reject 7 7 7 1 = true)
    (reject_sound : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → reject (m+6) = false)
    (m : ℕ) (hp : m.Prime) (hres : m%24 = 13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (hrun : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have htq : (m+6).divisors.card = 2^7 := by
    simpa [ht] using hrun 6 (by decide)
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have hh30 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hh30⟩) hc
  have rep := chain_of_tau 7 (m+6) 7 (by omega) htq rough
  have yes := verify_sound 213536830506 primeOK reject prime_ok 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [reject_sound m small hp hres hh hc hrun] at yes

end A340230.PrimePower
end

/- ExactEnumeration -/
section
namespace A340230.ExactEnumeration

open PrimePower (scan scan_mem)

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t = 0 ∨ 2^(needed t-1) < t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t = 1) : n = 1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest = 1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p < lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo

def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t = 1) && reject base
  | depth+1, t, lo, base =>
    if t = 1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d

theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2 ≤ d → 0 < u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime ≤ p → p.Prime → 0 < e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0 < base) (hlo : minPrime ≤ lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p = true)
    (c : DivisorChain lo t n) (hbound : base*n ≤ bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base = true) :
    reject (base*n) = true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q = true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1) = t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p ≤ p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t = 1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus = p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1 = p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next

end A340230.ExactEnumeration
end

/- SquareFilter -/
section
namespace A340230

/-- A run of seven divisor counts, starting at `m`. -/
def Run (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card

theorem tau_le_two_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask

instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))

theorem rough_tau {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have hmin (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have hprod := q.primeFactorsList.pow_card_le_prod b hmin
  rw [Nat.prod_primeFactorsList hq] at hprod
  have hlength : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans hprod)) hu
  exact (tau_le_two_pow_length hq).trans (Nat.pow_le_pow_right (by decide) hlength)

/-- Counts divisors from the list of prime factors. Used only for small smooth parts. -/
def smallTau (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)

theorem smallTau_eq {d : ℕ} (hd : d ≠ 0) : smallTau d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [smallTau, Nat.primeFactorsList_count_eq, Nat.primeFactors]

/-- A rule selects one offset and bounds the divisor count there. -/
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset

def mkRule (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : smallTau d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg hcap
    obtain ⟨hqd, hqm⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [hqd.symm.card_divisors_mul, ← smallTau_eq hd, ht]
    exact (Nat.mul_le_mul_left td (rough_tau hq hb hc hqm hcap)).trans_lt hu

theorem square_three_divisors {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have hr2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt hr2, ne_of_lt (h1.trans hr2)] using hz

def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1

theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬Run (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,hcap⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg hcap
  rw [heq] at ht
  intro hrun
  rw [hrun w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (square_three_divisors hr)
  omega

/-- The interval is half-open so adjacent checked blocks compose directly. -/
def NoSquares (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬Run (r*r)

theorem NoSquares.join {a b c : ℕ} (hl : NoSquares a b) (hr : NoSquares b c) :
    NoSquares a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc

structure Cutoff where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask

structure Family where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : smallTau smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset

def Family.rule (f : Family) (c : Cutoff) : Rule :=
  mkRule f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit

/-- Read a unary index from the low bits. The fuel bounds work even on invalid data. -/
def popChoice : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match popChoice fuel (bits/2) with
      | (n, rest) => (n+1, rest)

def pickRule (families : ℕ → ℕ → Family) (cut : ℕ → ℕ → Cutoff)
    (r bits : ℕ) : Rule × ℕ :=
  match popChoice 64 bits with
  | (n, rest) =>
    let f := families (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (cut f.height q), rest)

def checkEncoded (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, rest) => w.accepts r && checkEncoded choose len (r+1) rest

theorem checkEncoded_sound (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (hstart : 2 ≤ start) (hc : checkEncoded choose len start bits = true) :
    NoSquares start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,hchoose⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [checkEncoded, hchoose, Bool.and_eq_true] at hc
    obtain ⟨hw,hrest⟩ := hc
    intro r hlo hhi
    by_cases heq : r = start
    · subst r
      exact w.sound hstart hw
    · exact ih (start+1) z (by omega) hrest r (by omega) (by omega)

end A340230
end

/- RoughSquareBound -/
section
namespace A340230.RoughSquareBound

open ExactEnumeration (needed needed_bound)

/-- A factor of three in the divisor count forces a square prime factor, with
room left for all other prime factors required by that divisor count. -/
theorem exists_prime_square {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(needed n.divisors.card - 2) ≤ n := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := DivisorChain.forced_power Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    rough q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have enough : needed n.divisors.card ≤ n.primeFactorsList.length := by
    rcases needed_bound n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := tau_le_two_pow_length hn
      have lowerpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ needed n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show needed n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm

/-- A squarefree mask covers every candidate for the forced square when the
numerical bound is small. Divisibility of the gcd by the mask remainder then
rules out a factor of three in the divisor count. -/
theorem mask_excludes_three {n r cut mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ cut → q ∣ mask)
    (small : n < (cut+1)^2 * r^(needed n.divisors.card - 2))
    (hit : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := exists_prime_square hn hr rough three
  have ple : p ≤ cut := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(needed n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : cut+1 ≤ p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp ple)
  have p2n : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd p2n ((Nat.dvd_mod_iff p2n).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff p2n).mp (pg.trans hit))

end A340230.RoughSquareBound
end

/- StripCounts -/
section
namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p = 0
    · have d : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card = t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0 < r ∧ r.divisors.card = t' ∧
      r ∣ n ∧ ∀ p∈ps, ¬p ∣ r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u ∣ n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p ∣ u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card = t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card = t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1) = 0 then stripList ps u (t/(e+1)) else none) = _
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = t) :
    ∃ r t', strip n t = some (r,t') ∧ 0 < r ∧ r.divisors.card = t' ∧
      (∀ p : ℕ, p.Prime → p ∣ r → 11 ≤ p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end

/- SmallSquarefreeMasks -/
section
namespace A340230.SmallSquarefreeMasks

/-- Inclusive cutoffs for the six squarefree masks. -/
def cut (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521

/-- Products of all primes up to the corresponding inclusive cutoff. -/
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

end A340230.SmallSquarefreeMasks

/-! Squarefree masks for the bounded divisor-chain search. A periodic binary word
marks all proper multiples of each eligible divisor. The word is proved correct for
the entire search interval. Numerical checks multiply disjoint slices of this word
in a balanced tree and identify each of the six constants with its primorial. -/


namespace A340230.SmallSquarefreeMasks.PeriodicBits

/-- A finite periodic mask, evaluated by a single geometric quotient. -/
def repeatBits (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)

private def bitSum (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)

private theorem bitSum_succ (d k : ℕ) :
    bitSum d (k + 1) = bitSum d k + 2 ^ (d * k) := by
  simp [bitSum, Finset.sum_range_succ]

private theorem bitSum_lt {d : ℕ} (hd : 0 < d) (k : ℕ) :
    bitSum d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    have hexp : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [bitSum_succ]
    calc
      bitSum d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) hexp

/-- The fast quotient is exactly the sum of separated one-bits. -/
theorem repeatBits_eq_sum {d : ℕ} (hd : 0 < d) (k : ℕ) :
    repeatBits d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [repeatBits, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm

private theorem bitSum_testBit {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (bitSum d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [bitSum]
  | succ k ih =>
    rw [bitSum_succ, ← Nat.or_two_pow_eq_add_of_lt (bitSum_lt hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)

/-- Bit n of the finite periodic mask is set exactly at the first k multiples
of d, including zero. No assertion is made for the degenerate period d = 0. -/
theorem testBit_repeatBits {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (repeatBits d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [repeatBits_eq_sum hd]
  change (bitSum d k).testBit n = true ↔ _
  rw [bitSum_testBit hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn

end A340230.SmallSquarefreeMasks.PeriodicBits

namespace A340230.SmallSquarefreeMasks

/-- The inclusive primorial after adjoining one more possible prime. -/
private theorem primorial_step (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]

/-- Product of the next n integers whose corresponding bitmap bit is zero. -/
def intervalProduct : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * intervalProduct k (a+1) (flags >>> 1)

theorem intervalProduct_correct (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * intervalProduct n a flags := by
  induction n generalizing a flags with
  | zero => simp [intervalProduct]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1) = a+1+k by omega, ih (a+1) (flags >>> 1) hs, primorial_step a, intervalProduct]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Setting every second and later multiple of d leaves the divisor itself unmarked. -/
def multiples (d : ℕ) : ℕ :=
  A340230.SmallSquarefreeMasks.PeriodicBits.repeatBits d (65521 / d + 1) <<< (2*d)

private theorem multiples_spec {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases hdn : 2*d ≤ n
  · simp only [hdn, decide_true, Bool.true_and, true_and]
    rw [A340230.SmallSquarefreeMasks.PeriodicBits.testBit_repeatBits hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left hdn hdiv)
  · simp [hdn]

/-- The wheel visits all primes as well as some harmless composite divisors. -/
def qualified (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)

private theorem qualified_two_le {d : ℕ} (h : qualified d = true) : 2 ≤ d := by
  simp only [qualified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

private theorem qualified_prime {d : ℕ} (hd : d.Prime) : qualified d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with hq' | rfl
      · omega
      · simp
    · simp [h]
  simp only [qualified, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]

/-- The bitmap begins with the two nonprimes 0 and 1. -/
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if qualified (k+1) then flags k ||| multiples (k+1) else flags k

private theorem flags_spec {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, qualified d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have tiny : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,qualified] using tiny
  | succ k ih =>
    rw [flags]
    by_cases p : qualified (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, multiples_spec (by have := qualified_two_le p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,hdk,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le hdk with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,hdk,hs,hv⟩)
        · exact Or.inl h
        · have hne : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩

theorem flags_prime {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [flags_spec hn]
  constructor
  · intro h
    by_contra nh
    have hn2 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,qualified_prime hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using hsq),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (qualified_two_le hd) (by have := qualified_two_le hd; omega) hv

end A340230.SmallSquarefreeMasks

namespace A340230.SmallSquarefreeMasks

/-- Split the bitmap before multiplying so both the extracted words and the product
    tree stay bounded by the size of their own interval. -/
def balancedProduct : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => intervalProduct n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    balancedProduct h a k (bits % 2^k) *
      balancedProduct h (a+k) (n-k) (bits >>> k)

theorem balancedProduct_correct (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * balancedProduct h a n bits := by
  induction h generalizing a n bits with
  | zero => exact intervalProduct_correct n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _

/-- Evaluate a checked slice of a given global nonprime bitmap. -/
def piece (bits depth start len : ℕ) : ℕ :=
  balancedProduct depth start len ((bits >>> (start+1)) % 2^len)

theorem primorial_piece (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * piece bits depth start len := by
  apply balancedProduct_correct
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this

end A340230.SmallSquarefreeMasks


namespace A340230.SmallSquarefreeMasks


private def window (a len : ℕ) := piece (flags 255) 9 a len

private theorem window_correct (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * window a len :=
  primorial_piece _ _ _ _ (fun _ hn => flags_prime hn) hr

private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (prior : primorial a = x) (step : x * window a len = y) :
    primorial (a + len) = y := by
  rw [window_correct a len hr, prior, step]

private theorem tier0 : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)

private theorem tier1 : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) tier0 (by decide +kernel)

private theorem tier2 : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) tier1 (by decide +kernel)

private theorem tier3 : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) tier2 (by decide +kernel)

private theorem tier4 : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) tier3 (by decide +kernel)

private theorem tier5 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) tier4 (by decide +kernel)


theorem value_eq_primorial (i : Fin 6) : value i = primorial (cut i) := by
  fin_cases i
  · exact tier0.symm
  · exact tier1.symm
  · exact tier2.symm
  · exact tier3.symm
  · exact tier4.symm
  · exact tier5.symm

theorem value_squarefree (i : Fin 6) : Squarefree (value i) := by
  rw [value_eq_primorial]
  exact squarefree_primorial _

theorem prime_dvd (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ cut i) :
    p ∣ value i := by
  rw [value_eq_primorial]
  exact hp.dvd_primorial_iff.mpr h

end A340230.SmallSquarefreeMasks
end

/- SquarefulExceptions -/
section
namespace A340230.SquarefulExceptions

/-- Starting value, initial divisor count, failing offset, and a factor that
contains complete prime powers of that neighbor. -/
private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := [
  (166746132844, 6, 4, 16), (170987977924, 6, 0, 268),
  (96821685724, 6, 0, 76), (137320744324, 6, 0, 76),
  (162304981924, 6, 5, 81), (143923896124, 6, 4, 64),
  (207599207524, 6, 0, 236), (98058948124, 6, 1, 625),
  (94718041324, 6, 4, 16), (202166259124, 6, 1, 17125),
  (135024109324, 6, 4, 16), (91046716924, 6, 4, 512),
  (99515376724, 6, 0, 14044), (201461821324, 6, 4, 16),
  (163100813324, 6, 4, 16), (99924284524, 6, 4, 16),
  (115744953724, 6, 0, 4916), (142986267124, 6, 1, 1625),
  (156605990524, 6, 2, 10602), (124554938524, 6, 5, 124554938529),
  (95207182324, 6, 2, 673542), (193804836219, 6, 0, 81),
  (140254818219, 6, 5, 16), (197555538759, 6, 1, 40),
  (204110183650, 12, 0, 1850), (62316197050, 12, 6, 64),
  (85148666950, 12, 1, 85148666951), (83563051450, 12, 6, 64),
  (188566884724, 6, 0, 1348), (171733314747, 6, 5, 64),
  (36583258630, 12, 0, 2890), (89251809250, 12, 0, 250),
  (99503447350, 12, 0, 2050), (197273879644, 12, 0, 306532),
  (206930977324, 6, 4, 16), (190029325450, 12, 6, 16),
  (201505107370, 12, 6, 16), (138793512580, 12, 2, 138793512582),
  (111222752020, 12, 3, 111222752023), (131206950520, 12, 0, 40),
  (172075334920, 12, 0, 40), (140254818220, 12, 4, 16),
  (126890919150, 12, 2, 16), (73248773319, 6, 1, 40),
  (99941522, 6, 4, 99941526), (1832424722, 6, 2, 640484),
  (2938224482, 6, 3, 35400295), (4237705922, 6, 1, 6171),
  (9228154658, 6, 5, 2401), (27527495522, 6, 1, 1539483),
  (32218895858, 6, 1, 252339), (59153552882, 6, 1, 1809),
  (64175830322, 6, 0, 146882), (72375666722, 6, 5, 8281),
  (167482726322, 6, 6, 167482726328), (193590064322, 6, 0, 354482),
  (182924541339, 6, 0, 123), (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144), (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237), (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370), (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130), (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980), (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850), (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150), (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257), (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239), (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489), (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170), (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237), (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872), (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830), (139513532890, 12, 0, 260830),
  (117209468084, 6, 0, 116)]

def knownBad (m K : ℕ) : Bool := witnesses.any (fun w => w.1 == m && w.2.1 == K)

private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := smallTau d
  let target := 2^j*w.2.1
  decide (j < 7 ∧ d ≠ 0 ∧ d*u = n ∧ d.gcd u = 1 ∧
    ((u = 1 ∧ t ≠ target) ∨ (1 < u ∧ (target%t ≠ 0 ∨ target < 2*t))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : witnesses.all valid = true := by decide +kernel

private theorem two_le_tau {u : ℕ} (h : 1 < u) : 2 ≤ u.divisors.card := by
  have subs : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card subs
  simpa [ne_of_lt h] using c

theorem knownBad_sound (m K : ℕ) (hk : knownBad m K = true) :
    ¬ (∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j < 7 ∧ d ≠ 0 ∧ d*u = a+j ∧ d.gcd u = 1 ∧
    ((u = 1 ∧ smallTau d ≠ 2^j*k) ∨ (1 < u ∧ (2^j*k%smallTau d ≠ 0 ∨ 2^j*k < 2*smallTau d)))) = true at hv
  obtain ⟨hj,hd,hm,co,bad⟩ := of_decide_eq_true hv
  have cop : d.Coprime u := co
  rw [smallTau_eq hd] at bad
  have val : d.divisors.card*u.divisors.card = 2^j*k :=
    (cop.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases bad with ⟨hu,wrong⟩|⟨hu,rem|below⟩
  · exact wrong (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have greater := Nat.mul_le_mul_left d.divisors.card (two_le_tau hu)
    rw [val] at greater
    omega

end A340230.SquarefulExceptions
end

/- ReducedCheck -/
section
namespace A340230.ReducedCheck
open ExactEnumeration

/-- The largest selected cutoff is 65,521. -/
def rows : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (SmallSquarefreeMasks.cut i, SmallSquarefreeMasks.value i)

private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p ≤ z.1 → p ∣ z.2

private theorem rows_valid (z : ℕ×ℕ) (h : z∈rows) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallSquarefreeMasks.value_squarefree i, fun _ hp h => SmallSquarefreeMasks.prime_dvd i hp h⟩

/-- Once the size inequality holds, exactly one gcd tests all squares up to the cutoff. -/
def testMask (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else testMask n weight rest

private theorem testMask_false {n : ℕ} (hn : n ≠ 0)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → 11 ≤ p) (h3 : 3 ∣ n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    testMask n (11^(needed n.divisors.card-2)) xs = false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [testMask]
    split
    · rename_i hsmall
      have hrow := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n) ∣ p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact RoughSquareBound.mask_excludes_three hn (by decide : 0 < 11) hr hrow.1 hrow.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])

def term (n t : ℕ) : Bool := match StripCounts.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u < 11^needed v) || ((v%3 == 0) && testMask u (11^(needed v-2)) rows)

theorem term_false {n t : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = t) : term n t = false := by
  obtain ⟨u,v,hs,hu,hv,rough⟩ := StripCounts.strip_sound hn ht
  simp only [term,hs]
  by_cases one : v = 1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := divisorChain_of_pos u 11 (by omega) rough
    have low := c.rough_power (by decide : 0 < 11) (needed_bound _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3 ∣ u.divisors.card
    · rw [←hv,testMask_false (by omega) rough div rows rows_valid,Bool.and_false]
    · have hmod : v%3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [hmod]

def runOffsets (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)

private theorem offsets_false {m K : ℕ} (hm : 0 < m) (h : ∀ i < 7, (m+i).divisors.card = 2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i < 7) : runOffsets m K is = false := by
  simp only [runOffsets,List.any_eq_false]
  intro i hmem yes
  simp [term_false (by omega : m+i ≠ 0) (h i (hi i hmem))] at yes

private theorem except_false {m K : ℕ} (h : ∀ i < 7, (m+i).divisors.card = 2^i*K) :
    SquarefulExceptions.knownBad m K = false := by
  by_contra! hn
  exact SquarefulExceptions.knownBad_sound m K (by simpa using hn) h

def alone (m K skip : ℕ) : Bool := runOffsets m K ([6,5,4,3,2,1,0].filter (·!=skip)) ||
  SquarefulExceptions.knownBad m K

def paired (l K : ℕ) : Bool := runOffsets l K [5,4,3,2,1] ||
  ((term l K || SquarefulExceptions.knownBad l K) &&
    (term (l+7) (128*K) || SquarefulExceptions.knownBad (l+1) (2*K)))

theorem alone_false {m K : ℕ} (hm : 0 < m) (h : ∀ i < 7, (m+i).divisors.card = 2^i*K) (skip : ℕ) : alone m K skip = false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i < 7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [alone,offsets_false hm h _ hi,except_false h]

theorem paired_left_false {l K : ℕ} (hl : 0 < l) (h : ∀ i < 7, (l+i).divisors.card = 2^i*K) : paired l K = false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i < 7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card = K := by simpa using h 0 (by decide)
  simp [paired,offsets_false hl h _ hi,term_false (by omega : l ≠ 0) start,except_false h]

theorem paired_right_false {l K : ℕ} (h : ∀ i < 7, (l+1+i).divisors.card = 2^i*(2*K)) : paired l K = false := by
  have common : runOffsets l K [5,4,3,2,1] = false := by
    simp only [runOffsets,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have hi1 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K) = 2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ = i by omega]
    rw [show l+1+(i-1) = l+i by omega,power] at eq
    simp [term_false (by omega : l+i ≠ 0) eq] at yes
  have last : (l+7).divisors.card = 128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [paired,common,term_false (by omega : l+7 ≠ 0) last,except_false h]

end A340230.ReducedCheck
end

/- RunFamilies -/
section
namespace A340230.SquarefulTrees

inductive Family where
  | left | right | paired | half
  deriving DecidableEq

def bound (f : Family) : ℕ := if f=.half then 106768415253 else 213536830506

def divisorCount (f : Family) (K : ℕ) : ℕ := match f with
  | .left | .paired => 64*K
  | .right | .half => 32*K

def lower (f : Family) : ℕ := if f=.half then 5 else 3

def allowed (f : Family) (q : ℕ) : Bool := if f=.half then q%4 == 1 else true

end A340230.SquarefulTrees
end

/- PrimeChecks -/
section
namespace A340230.PrimePower

theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p = true → g p = true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start = true) :
    scan g cap exp step fuel start = true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]

private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b = true → g k l b = true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v = 0
  · simpa only [inspect,if_pos hz] using h
  · simp only [inspect,if_neg hz] at h ⊢
    apply scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (hfg _ _ _)

def checkedTree (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => known 0 k lo base || reject base
  | depth+1, k, lo, base =>
    known (depth+1) k lo base ||
      (if k = 0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))

theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b = true → verify bound primeOK reject d k l b = true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base = true) :
    verify bound primeOK reject depth k lo base = true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k = 0
    · simpa only [verify,if_pos hz] using (show reject base = true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i = true

/-- Store an arithmetic interval and its proof as an ordinary checked data declaration. -/
structure RowCertificate (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : RowSpan ok first last

theorem RowSpan.join {ok : ℕ → Bool} {a b c : ℕ} (l : RowSpan ok a b) (r : RowSpan ok b c) :
    RowSpan ok a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact l i hlo h
  · exact r i (by omega) hhi

def rowBlock (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && rowBlock ok n (start+1)

theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start = true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i = start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)

def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i < size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base

theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b = true) :
    verify bound primeOK reject d k l b = true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h

end A340230.PrimePower
end

/- PrimeFilter -/
section
namespace A340230.PrimeFilter

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e = 0 then acc % modulus else
      powLoop modulus fuel (if e%2 = 1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)

theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2 = 1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1 = e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2) = e by omega]
      rw [eq] at hmod
      exact hmod

/-- A one-sided Fermat test. Its rejection proves compositeness. -/
def fermatTwo (n : ℕ) : Bool := powLoop n 38 1 2 (n-1) == 1

theorem fermatTwo_prime {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hhi : p ≤ 2^38) :
    fermatTwo p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [fermatTwo, powLoop_eq p 38 1 2 (p-1) (by omega),h]


/-- Product of the primes through 997. The sole mathematical fact used about
the stored integer is its verified divisibility into 997 factorial. -/
def smallMask : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

set_option maxRecDepth 4096 in
private theorem smallMask_dvd : smallMask ∣ (997 : ℕ).factorial := by decide +kernel

/-- The trial mask covers the small divisors needed for the factor enumeration.
For a large input, the test may pass composites. This is safe for enumeration. -/
def trialMask : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6

def possiblePrime (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd trialMask == 1

private theorem trialMask_dvd : trialMask ∣ (167 : ℕ).factorial := by decide +kernel
private theorem possiblePrime_small : ∀ n : Fin 168,
    n.val.Prime → possiblePrime n.val = true := by decide +kernel

theorem possiblePrime_prime (p : ℕ) (hp : p.Prime) : possiblePrime p = true := by
  by_cases h : p ≤ 167
  · exact possiblePrime_small ⟨p,by omega⟩ hp
  · have hno : ¬p ∣ trialMask := fun d => h (hp.dvd_factorial.mp (d.trans trialMask_dvd))
    simp [possiblePrime,h,hp.coprime_iff_not_dvd.mpr hno]

def viable (m : ℕ) : Bool :=
  let half := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*half).gcd smallMask == 1) &&
  fermatTwo m && fermatTwo half

theorem viable_of {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48 = 37 ∨ m%768 = 637)
    (h₃ : m%9 = 1 ∨ m%9 = 4 ∨ m%81 = 25 ∨ m%81 = 52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask = 1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997 < p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩

end A340230.PrimeFilter
end

/- PrimeGaps -/
section
namespace A340230.PrimeGaps

open PrimePower

private def word0 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]

private def word1 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]

private def word2 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]

private def word3 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]

private def word4 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]

private def word5 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]

private def word6 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]

private def word7 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]

private def word8 : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]

private def word9 : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]

private def word10 : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]

private def word11 : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]

private def word12 : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]

private def word13 : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]

private def word14 : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]

private def word15 : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]

private def word16 : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]

private def word17 : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]

private def word18 : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]

private def word19 : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]

private def word20 : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]

private def word21 : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]

private def word22 : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]

private def word23 : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]

private def word24 : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]

private def word25 : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]

private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then word0 else (if j < 2 then word1 else word2)) else (if j < 4 then word3 else (if j < 5 then word4 else word5))) else (if j < 9 then (if j < 7 then word6 else (if j < 8 then word7 else word8)) else (if j < 11 then (if j < 10 then word9 else word10) else (if j < 12 then word11 else word12)))) else (if j < 19 then (if j < 16 then (if j < 14 then word13 else (if j < 15 then word14 else word15)) else (if j < 17 then word16 else (if j < 18 then word17 else word18))) else (if j < 22 then (if j < 20 then word19 else (if j < 21 then word20 else word21)) else (if j < 24 then (if j < 23 then word22 else word23) else (if j < 25 then word24 else word25))))))[i%24]?.getD 0

def gap (n : ℕ) : ℕ := if n < 19968 then (word (n/32) >>> (6*(n%32)))%64 else 0

private def linked (n : ℕ) : Bool := gap n == 0 || (!PrimeFilter.possiblePrime n && gap n == gap (n+1)+1)

set_option maxRecDepth 4096 in
private def cert0 : RowCertificate linked 0 128 :=
  ⟨rowBlock_sound linked 128 0 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert128 : RowCertificate linked 128 256 :=
  ⟨rowBlock_sound linked 128 128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert256 : RowCertificate linked 256 384 :=
  ⟨rowBlock_sound linked 128 256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert384 : RowCertificate linked 384 512 :=
  ⟨rowBlock_sound linked 128 384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert512 : RowCertificate linked 512 640 :=
  ⟨rowBlock_sound linked 128 512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert640 : RowCertificate linked 640 768 :=
  ⟨rowBlock_sound linked 128 640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert768 : RowCertificate linked 768 896 :=
  ⟨rowBlock_sound linked 128 768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert896 : RowCertificate linked 896 1024 :=
  ⟨rowBlock_sound linked 128 896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1024 : RowCertificate linked 1024 1152 :=
  ⟨rowBlock_sound linked 128 1024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1152 : RowCertificate linked 1152 1280 :=
  ⟨rowBlock_sound linked 128 1152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1280 : RowCertificate linked 1280 1408 :=
  ⟨rowBlock_sound linked 128 1280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1408 : RowCertificate linked 1408 1536 :=
  ⟨rowBlock_sound linked 128 1408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1536 : RowCertificate linked 1536 1664 :=
  ⟨rowBlock_sound linked 128 1536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1664 : RowCertificate linked 1664 1792 :=
  ⟨rowBlock_sound linked 128 1664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1792 : RowCertificate linked 1792 1920 :=
  ⟨rowBlock_sound linked 128 1792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert1920 : RowCertificate linked 1920 2048 :=
  ⟨rowBlock_sound linked 128 1920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2048 : RowCertificate linked 2048 2176 :=
  ⟨rowBlock_sound linked 128 2048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2176 : RowCertificate linked 2176 2304 :=
  ⟨rowBlock_sound linked 128 2176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2304 : RowCertificate linked 2304 2432 :=
  ⟨rowBlock_sound linked 128 2304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2432 : RowCertificate linked 2432 2560 :=
  ⟨rowBlock_sound linked 128 2432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2560 : RowCertificate linked 2560 2688 :=
  ⟨rowBlock_sound linked 128 2560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2688 : RowCertificate linked 2688 2816 :=
  ⟨rowBlock_sound linked 128 2688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2816 : RowCertificate linked 2816 2944 :=
  ⟨rowBlock_sound linked 128 2816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert2944 : RowCertificate linked 2944 3072 :=
  ⟨rowBlock_sound linked 128 2944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3072 : RowCertificate linked 3072 3200 :=
  ⟨rowBlock_sound linked 128 3072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3200 : RowCertificate linked 3200 3328 :=
  ⟨rowBlock_sound linked 128 3200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3328 : RowCertificate linked 3328 3456 :=
  ⟨rowBlock_sound linked 128 3328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3456 : RowCertificate linked 3456 3584 :=
  ⟨rowBlock_sound linked 128 3456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3584 : RowCertificate linked 3584 3712 :=
  ⟨rowBlock_sound linked 128 3584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3712 : RowCertificate linked 3712 3840 :=
  ⟨rowBlock_sound linked 128 3712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3840 : RowCertificate linked 3840 3968 :=
  ⟨rowBlock_sound linked 128 3840 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert3968 : RowCertificate linked 3968 4096 :=
  ⟨rowBlock_sound linked 128 3968 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4096 : RowCertificate linked 4096 4224 :=
  ⟨rowBlock_sound linked 128 4096 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4224 : RowCertificate linked 4224 4352 :=
  ⟨rowBlock_sound linked 128 4224 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4352 : RowCertificate linked 4352 4480 :=
  ⟨rowBlock_sound linked 128 4352 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4480 : RowCertificate linked 4480 4608 :=
  ⟨rowBlock_sound linked 128 4480 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4608 : RowCertificate linked 4608 4736 :=
  ⟨rowBlock_sound linked 128 4608 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4736 : RowCertificate linked 4736 4864 :=
  ⟨rowBlock_sound linked 128 4736 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4864 : RowCertificate linked 4864 4992 :=
  ⟨rowBlock_sound linked 128 4864 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert4992 : RowCertificate linked 4992 5120 :=
  ⟨rowBlock_sound linked 128 4992 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5120 : RowCertificate linked 5120 5248 :=
  ⟨rowBlock_sound linked 128 5120 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5248 : RowCertificate linked 5248 5376 :=
  ⟨rowBlock_sound linked 128 5248 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5376 : RowCertificate linked 5376 5504 :=
  ⟨rowBlock_sound linked 128 5376 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5504 : RowCertificate linked 5504 5632 :=
  ⟨rowBlock_sound linked 128 5504 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5632 : RowCertificate linked 5632 5760 :=
  ⟨rowBlock_sound linked 128 5632 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5760 : RowCertificate linked 5760 5888 :=
  ⟨rowBlock_sound linked 128 5760 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert5888 : RowCertificate linked 5888 6016 :=
  ⟨rowBlock_sound linked 128 5888 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6016 : RowCertificate linked 6016 6144 :=
  ⟨rowBlock_sound linked 128 6016 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6144 : RowCertificate linked 6144 6272 :=
  ⟨rowBlock_sound linked 128 6144 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6272 : RowCertificate linked 6272 6400 :=
  ⟨rowBlock_sound linked 128 6272 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6400 : RowCertificate linked 6400 6528 :=
  ⟨rowBlock_sound linked 128 6400 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6528 : RowCertificate linked 6528 6656 :=
  ⟨rowBlock_sound linked 128 6528 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6656 : RowCertificate linked 6656 6784 :=
  ⟨rowBlock_sound linked 128 6656 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6784 : RowCertificate linked 6784 6912 :=
  ⟨rowBlock_sound linked 128 6784 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert6912 : RowCertificate linked 6912 7040 :=
  ⟨rowBlock_sound linked 128 6912 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7040 : RowCertificate linked 7040 7168 :=
  ⟨rowBlock_sound linked 128 7040 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7168 : RowCertificate linked 7168 7296 :=
  ⟨rowBlock_sound linked 128 7168 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7296 : RowCertificate linked 7296 7424 :=
  ⟨rowBlock_sound linked 128 7296 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7424 : RowCertificate linked 7424 7552 :=
  ⟨rowBlock_sound linked 128 7424 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7552 : RowCertificate linked 7552 7680 :=
  ⟨rowBlock_sound linked 128 7552 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7680 : RowCertificate linked 7680 7808 :=
  ⟨rowBlock_sound linked 128 7680 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7808 : RowCertificate linked 7808 7936 :=
  ⟨rowBlock_sound linked 128 7808 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert7936 : RowCertificate linked 7936 8064 :=
  ⟨rowBlock_sound linked 128 7936 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8064 : RowCertificate linked 8064 8192 :=
  ⟨rowBlock_sound linked 128 8064 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8192 : RowCertificate linked 8192 8320 :=
  ⟨rowBlock_sound linked 128 8192 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8320 : RowCertificate linked 8320 8448 :=
  ⟨rowBlock_sound linked 128 8320 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8448 : RowCertificate linked 8448 8576 :=
  ⟨rowBlock_sound linked 128 8448 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8576 : RowCertificate linked 8576 8704 :=
  ⟨rowBlock_sound linked 128 8576 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8704 : RowCertificate linked 8704 8832 :=
  ⟨rowBlock_sound linked 128 8704 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8832 : RowCertificate linked 8832 8960 :=
  ⟨rowBlock_sound linked 128 8832 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert8960 : RowCertificate linked 8960 9088 :=
  ⟨rowBlock_sound linked 128 8960 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9088 : RowCertificate linked 9088 9216 :=
  ⟨rowBlock_sound linked 128 9088 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9216 : RowCertificate linked 9216 9344 :=
  ⟨rowBlock_sound linked 128 9216 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9344 : RowCertificate linked 9344 9472 :=
  ⟨rowBlock_sound linked 128 9344 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9472 : RowCertificate linked 9472 9600 :=
  ⟨rowBlock_sound linked 128 9472 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9600 : RowCertificate linked 9600 9728 :=
  ⟨rowBlock_sound linked 128 9600 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9728 : RowCertificate linked 9728 9856 :=
  ⟨rowBlock_sound linked 128 9728 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9856 : RowCertificate linked 9856 9984 :=
  ⟨rowBlock_sound linked 128 9856 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert9984 : RowCertificate linked 9984 10112 :=
  ⟨rowBlock_sound linked 128 9984 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10112 : RowCertificate linked 10112 10240 :=
  ⟨rowBlock_sound linked 128 10112 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10240 : RowCertificate linked 10240 10368 :=
  ⟨rowBlock_sound linked 128 10240 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10368 : RowCertificate linked 10368 10496 :=
  ⟨rowBlock_sound linked 128 10368 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10496 : RowCertificate linked 10496 10624 :=
  ⟨rowBlock_sound linked 128 10496 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10624 : RowCertificate linked 10624 10752 :=
  ⟨rowBlock_sound linked 128 10624 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10752 : RowCertificate linked 10752 10880 :=
  ⟨rowBlock_sound linked 128 10752 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert10880 : RowCertificate linked 10880 11008 :=
  ⟨rowBlock_sound linked 128 10880 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11008 : RowCertificate linked 11008 11136 :=
  ⟨rowBlock_sound linked 128 11008 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11136 : RowCertificate linked 11136 11264 :=
  ⟨rowBlock_sound linked 128 11136 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11264 : RowCertificate linked 11264 11392 :=
  ⟨rowBlock_sound linked 128 11264 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11392 : RowCertificate linked 11392 11520 :=
  ⟨rowBlock_sound linked 128 11392 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11520 : RowCertificate linked 11520 11648 :=
  ⟨rowBlock_sound linked 128 11520 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11648 : RowCertificate linked 11648 11776 :=
  ⟨rowBlock_sound linked 128 11648 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11776 : RowCertificate linked 11776 11904 :=
  ⟨rowBlock_sound linked 128 11776 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert11904 : RowCertificate linked 11904 12032 :=
  ⟨rowBlock_sound linked 128 11904 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12032 : RowCertificate linked 12032 12160 :=
  ⟨rowBlock_sound linked 128 12032 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12160 : RowCertificate linked 12160 12288 :=
  ⟨rowBlock_sound linked 128 12160 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12288 : RowCertificate linked 12288 12416 :=
  ⟨rowBlock_sound linked 128 12288 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12416 : RowCertificate linked 12416 12544 :=
  ⟨rowBlock_sound linked 128 12416 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12544 : RowCertificate linked 12544 12672 :=
  ⟨rowBlock_sound linked 128 12544 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12672 : RowCertificate linked 12672 12800 :=
  ⟨rowBlock_sound linked 128 12672 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12800 : RowCertificate linked 12800 12928 :=
  ⟨rowBlock_sound linked 128 12800 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert12928 : RowCertificate linked 12928 13056 :=
  ⟨rowBlock_sound linked 128 12928 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13056 : RowCertificate linked 13056 13184 :=
  ⟨rowBlock_sound linked 128 13056 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13184 : RowCertificate linked 13184 13312 :=
  ⟨rowBlock_sound linked 128 13184 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13312 : RowCertificate linked 13312 13440 :=
  ⟨rowBlock_sound linked 128 13312 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13440 : RowCertificate linked 13440 13568 :=
  ⟨rowBlock_sound linked 128 13440 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13568 : RowCertificate linked 13568 13696 :=
  ⟨rowBlock_sound linked 128 13568 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13696 : RowCertificate linked 13696 13824 :=
  ⟨rowBlock_sound linked 128 13696 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13824 : RowCertificate linked 13824 13952 :=
  ⟨rowBlock_sound linked 128 13824 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert13952 : RowCertificate linked 13952 14080 :=
  ⟨rowBlock_sound linked 128 13952 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14080 : RowCertificate linked 14080 14208 :=
  ⟨rowBlock_sound linked 128 14080 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14208 : RowCertificate linked 14208 14336 :=
  ⟨rowBlock_sound linked 128 14208 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14336 : RowCertificate linked 14336 14464 :=
  ⟨rowBlock_sound linked 128 14336 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14464 : RowCertificate linked 14464 14592 :=
  ⟨rowBlock_sound linked 128 14464 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14592 : RowCertificate linked 14592 14720 :=
  ⟨rowBlock_sound linked 128 14592 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14720 : RowCertificate linked 14720 14848 :=
  ⟨rowBlock_sound linked 128 14720 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14848 : RowCertificate linked 14848 14976 :=
  ⟨rowBlock_sound linked 128 14848 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert14976 : RowCertificate linked 14976 15104 :=
  ⟨rowBlock_sound linked 128 14976 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15104 : RowCertificate linked 15104 15232 :=
  ⟨rowBlock_sound linked 128 15104 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15232 : RowCertificate linked 15232 15360 :=
  ⟨rowBlock_sound linked 128 15232 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15360 : RowCertificate linked 15360 15488 :=
  ⟨rowBlock_sound linked 128 15360 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15488 : RowCertificate linked 15488 15616 :=
  ⟨rowBlock_sound linked 128 15488 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15616 : RowCertificate linked 15616 15744 :=
  ⟨rowBlock_sound linked 128 15616 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15744 : RowCertificate linked 15744 15872 :=
  ⟨rowBlock_sound linked 128 15744 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert15872 : RowCertificate linked 15872 16000 :=
  ⟨rowBlock_sound linked 128 15872 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16000 : RowCertificate linked 16000 16128 :=
  ⟨rowBlock_sound linked 128 16000 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16128 : RowCertificate linked 16128 16256 :=
  ⟨rowBlock_sound linked 128 16128 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16256 : RowCertificate linked 16256 16384 :=
  ⟨rowBlock_sound linked 128 16256 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16384 : RowCertificate linked 16384 16512 :=
  ⟨rowBlock_sound linked 128 16384 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16512 : RowCertificate linked 16512 16640 :=
  ⟨rowBlock_sound linked 128 16512 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16640 : RowCertificate linked 16640 16768 :=
  ⟨rowBlock_sound linked 128 16640 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16768 : RowCertificate linked 16768 16896 :=
  ⟨rowBlock_sound linked 128 16768 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert16896 : RowCertificate linked 16896 17024 :=
  ⟨rowBlock_sound linked 128 16896 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17024 : RowCertificate linked 17024 17152 :=
  ⟨rowBlock_sound linked 128 17024 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17152 : RowCertificate linked 17152 17280 :=
  ⟨rowBlock_sound linked 128 17152 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17280 : RowCertificate linked 17280 17408 :=
  ⟨rowBlock_sound linked 128 17280 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17408 : RowCertificate linked 17408 17536 :=
  ⟨rowBlock_sound linked 128 17408 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17536 : RowCertificate linked 17536 17664 :=
  ⟨rowBlock_sound linked 128 17536 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17664 : RowCertificate linked 17664 17792 :=
  ⟨rowBlock_sound linked 128 17664 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17792 : RowCertificate linked 17792 17920 :=
  ⟨rowBlock_sound linked 128 17792 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert17920 : RowCertificate linked 17920 18048 :=
  ⟨rowBlock_sound linked 128 17920 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18048 : RowCertificate linked 18048 18176 :=
  ⟨rowBlock_sound linked 128 18048 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18176 : RowCertificate linked 18176 18304 :=
  ⟨rowBlock_sound linked 128 18176 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18304 : RowCertificate linked 18304 18432 :=
  ⟨rowBlock_sound linked 128 18304 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18432 : RowCertificate linked 18432 18560 :=
  ⟨rowBlock_sound linked 128 18432 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18560 : RowCertificate linked 18560 18688 :=
  ⟨rowBlock_sound linked 128 18560 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18688 : RowCertificate linked 18688 18816 :=
  ⟨rowBlock_sound linked 128 18688 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18816 : RowCertificate linked 18816 18944 :=
  ⟨rowBlock_sound linked 128 18816 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert18944 : RowCertificate linked 18944 19072 :=
  ⟨rowBlock_sound linked 128 18944 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19072 : RowCertificate linked 19072 19200 :=
  ⟨rowBlock_sound linked 128 19072 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19200 : RowCertificate linked 19200 19328 :=
  ⟨rowBlock_sound linked 128 19200 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19328 : RowCertificate linked 19328 19456 :=
  ⟨rowBlock_sound linked 128 19328 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19456 : RowCertificate linked 19456 19584 :=
  ⟨rowBlock_sound linked 128 19456 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19584 : RowCertificate linked 19584 19712 :=
  ⟨rowBlock_sound linked 128 19584 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19712 : RowCertificate linked 19712 19840 :=
  ⟨rowBlock_sound linked 128 19712 (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def cert19840 : RowCertificate linked 19840 19968 :=
  ⟨rowBlock_sound linked 128 19840 (by decide +kernel)⟩

private theorem table : RowSpan linked 0 19968 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert128.checked) (RowSpan.join cert256.checked cert384.checked)) (RowSpan.join (RowSpan.join cert512.checked cert640.checked) (RowSpan.join cert768.checked (RowSpan.join cert896.checked cert1024.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert1152.checked cert1280.checked) (RowSpan.join cert1408.checked (RowSpan.join cert1536.checked cert1664.checked))) (RowSpan.join (RowSpan.join cert1792.checked cert1920.checked) (RowSpan.join cert2048.checked (RowSpan.join cert2176.checked cert2304.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert2432.checked cert2560.checked) (RowSpan.join cert2688.checked (RowSpan.join cert2816.checked cert2944.checked))) (RowSpan.join (RowSpan.join cert3072.checked cert3200.checked) (RowSpan.join cert3328.checked (RowSpan.join cert3456.checked cert3584.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert3712.checked cert3840.checked) (RowSpan.join cert3968.checked (RowSpan.join cert4096.checked cert4224.checked))) (RowSpan.join (RowSpan.join cert4352.checked cert4480.checked) (RowSpan.join cert4608.checked (RowSpan.join cert4736.checked cert4864.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert4992.checked cert5120.checked) (RowSpan.join cert5248.checked cert5376.checked)) (RowSpan.join (RowSpan.join cert5504.checked cert5632.checked) (RowSpan.join cert5760.checked (RowSpan.join cert5888.checked cert6016.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert6144.checked cert6272.checked) (RowSpan.join cert6400.checked (RowSpan.join cert6528.checked cert6656.checked))) (RowSpan.join (RowSpan.join cert6784.checked cert6912.checked) (RowSpan.join cert7040.checked (RowSpan.join cert7168.checked cert7296.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert7424.checked cert7552.checked) (RowSpan.join cert7680.checked (RowSpan.join cert7808.checked cert7936.checked))) (RowSpan.join (RowSpan.join cert8064.checked cert8192.checked) (RowSpan.join cert8320.checked (RowSpan.join cert8448.checked cert8576.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert8704.checked cert8832.checked) (RowSpan.join cert8960.checked (RowSpan.join cert9088.checked cert9216.checked))) (RowSpan.join (RowSpan.join cert9344.checked cert9472.checked) (RowSpan.join cert9600.checked (RowSpan.join cert9728.checked cert9856.checked))))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert9984.checked cert10112.checked) (RowSpan.join cert10240.checked cert10368.checked)) (RowSpan.join (RowSpan.join cert10496.checked cert10624.checked) (RowSpan.join cert10752.checked (RowSpan.join cert10880.checked cert11008.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert11136.checked cert11264.checked) (RowSpan.join cert11392.checked (RowSpan.join cert11520.checked cert11648.checked))) (RowSpan.join (RowSpan.join cert11776.checked cert11904.checked) (RowSpan.join cert12032.checked (RowSpan.join cert12160.checked cert12288.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert12416.checked cert12544.checked) (RowSpan.join cert12672.checked (RowSpan.join cert12800.checked cert12928.checked))) (RowSpan.join (RowSpan.join cert13056.checked cert13184.checked) (RowSpan.join cert13312.checked (RowSpan.join cert13440.checked cert13568.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert13696.checked cert13824.checked) (RowSpan.join cert13952.checked (RowSpan.join cert14080.checked cert14208.checked))) (RowSpan.join (RowSpan.join cert14336.checked cert14464.checked) (RowSpan.join cert14592.checked (RowSpan.join cert14720.checked cert14848.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert14976.checked cert15104.checked) (RowSpan.join cert15232.checked cert15360.checked)) (RowSpan.join (RowSpan.join cert15488.checked cert15616.checked) (RowSpan.join cert15744.checked (RowSpan.join cert15872.checked cert16000.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert16128.checked cert16256.checked) (RowSpan.join cert16384.checked (RowSpan.join cert16512.checked cert16640.checked))) (RowSpan.join (RowSpan.join cert16768.checked cert16896.checked) (RowSpan.join cert17024.checked (RowSpan.join cert17152.checked cert17280.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert17408.checked cert17536.checked) (RowSpan.join cert17664.checked (RowSpan.join cert17792.checked cert17920.checked))) (RowSpan.join (RowSpan.join cert18048.checked cert18176.checked) (RowSpan.join cert18304.checked (RowSpan.join cert18432.checked cert18560.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert18688.checked cert18816.checked) (RowSpan.join cert18944.checked (RowSpan.join cert19072.checked cert19200.checked))) (RowSpan.join (RowSpan.join cert19328.checked cert19456.checked) (RowSpan.join cert19584.checked (RowSpan.join cert19712.checked cert19840.checked))))))))

private theorem gap_step {n : ℕ} (h : 0 < gap n) : PrimeFilter.possiblePrime n = false ∧ gap n = gap (n+1)+1 := by
  have low : n < 19968 := by by_contra! hx; simp [gap,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [linked,Nat.ne_of_gt h] using hl

/-- Skipping a composite interval keeps every possible prime in the enumeration. -/
theorem reach {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ p) : n+gap n ≤ p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n = p := by omega
    subst n
    by_cases hz : gap p = 0
    · simp [hz]
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).1
      simp [PrimeFilter.possiblePrime_prime p hp] at hc
  | succ d ih =>
    by_cases hz : gap n = 0
    · simpa [hz] using hn
    · have hc := (gap_step (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega

end A340230.PrimeGaps
end

/- FastChoices -/
section
namespace A340230.ExactEnumeration

private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t = key then xs else divisorChoices t

private theorem select_eq {k : ℕ} {xs : List ℕ} (hc : xs = divisorChoices k) (t : ℕ) : select k t xs = divisorChoices t := by
  unfold select; split <;> simp_all

private theorem list1 : [] = divisorChoices 1 := by decide +kernel

private theorem list2 : [2] = divisorChoices 2 := by decide +kernel

private theorem list3 : [3] = divisorChoices 3 := by decide +kernel

private theorem list4 : [2,4] = divisorChoices 4 := by decide +kernel

private theorem list6 : [2,3,6] = divisorChoices 6 := by decide +kernel

private theorem list8 : [2,4,8] = divisorChoices 8 := by decide +kernel

private theorem list9 : [3,9] = divisorChoices 9 := by decide +kernel

private theorem list12 : [2,3,4,6,12] = divisorChoices 12 := by decide +kernel

private theorem list16 : [2,4,8,16] = divisorChoices 16 := by decide +kernel

private theorem list18 : [2,3,6,9,18] = divisorChoices 18 := by decide +kernel

private theorem list24 : [2,3,4,6,8,12,24] = divisorChoices 24 := by decide +kernel

private theorem list32 : [2,4,8,16,32] = divisorChoices 32 := by decide +kernel

private theorem list36 : [2,3,4,6,9,12,18,36] = divisorChoices 36 := by decide +kernel

private theorem list48 : [2,3,4,6,8,12,16,24,48] = divisorChoices 48 := by decide +kernel

private theorem list64 : [2,4,8,16,32,64] = divisorChoices 64 := by decide +kernel

private theorem list72 : [2,3,4,6,8,9,12,18,24,36,72] = divisorChoices 72 := by decide +kernel

private theorem list96 : [2,3,4,6,8,12,16,24,32,48,96] = divisorChoices 96 := by decide +kernel

private theorem list128 : [2,4,8,16,32,64,128] = divisorChoices 128 := by decide +kernel

private theorem list144 : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = divisorChoices 144 := by decide +kernel

private theorem list192 : [2,3,4,6,8,12,16,24,32,48,64,96,192] = divisorChoices 192 := by decide +kernel

private theorem list256 : [2,4,8,16,32,64,128,256] = divisorChoices 256 := by decide +kernel

private theorem list288 : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = divisorChoices 288 := by decide +kernel

private theorem list384 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = divisorChoices 384 := by decide +kernel

private theorem list512 : [2,4,8,16,32,64,128,256,512] = divisorChoices 512 := by decide +kernel

private theorem list576 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = divisorChoices 576 := by decide +kernel

private theorem list768 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = divisorChoices 768 := by decide +kernel

private theorem list1152 : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = divisorChoices 1152 := by decide +kernel

private theorem list1536 : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = divisorChoices 1536 := by decide +kernel

def fastChoices (t : ℕ) : List ℕ :=
  (if t < 64 then (if t < 12 then (if t < 4 then (if t < 2 then select 1 t [] else (if t < 3 then select 2 t [2] else select 3 t [3])) else (if t < 8 then (if t < 6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t < 9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t < 24 then (if t < 16 then select 12 t [2,3,4,6,12] else (if t < 18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t < 36 then (if t < 32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t < 48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t < 288 then (if t < 128 then (if t < 72 then select 64 t [2,4,8,16,32,64] else (if t < 96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t < 192 then (if t < 144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t < 256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t < 576 then (if t < 384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t < 512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t < 1152 then (if t < 768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t < 1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))

theorem fastChoices_eq (t : ℕ) : fastChoices t = divisorChoices t := by
  unfold fastChoices
  exact (if h : t < 64 then by rw [if_pos h]; exact (if h : t < 12 then by rw [if_pos h]; exact (if h : t < 4 then by rw [if_pos h]; exact (if h : t < 2 then by rw [if_pos h]; exact select_eq list1 t else by rw [if_neg h]; exact (if h : t < 3 then by rw [if_pos h]; exact select_eq list2 t else by rw [if_neg h]; exact select_eq list3 t)) else by rw [if_neg h]; exact (if h : t < 8 then by rw [if_pos h]; exact (if h : t < 6 then by rw [if_pos h]; exact select_eq list4 t else by rw [if_neg h]; exact select_eq list6 t) else by rw [if_neg h]; exact (if h : t < 9 then by rw [if_pos h]; exact select_eq list8 t else by rw [if_neg h]; exact select_eq list9 t))) else by rw [if_neg h]; exact (if h : t < 24 then by rw [if_pos h]; exact (if h : t < 16 then by rw [if_pos h]; exact select_eq list12 t else by rw [if_neg h]; exact (if h : t < 18 then by rw [if_pos h]; exact select_eq list16 t else by rw [if_neg h]; exact select_eq list18 t)) else by rw [if_neg h]; exact (if h : t < 36 then by rw [if_pos h]; exact (if h : t < 32 then by rw [if_pos h]; exact select_eq list24 t else by rw [if_neg h]; exact select_eq list32 t) else by rw [if_neg h]; exact (if h : t < 48 then by rw [if_pos h]; exact select_eq list36 t else by rw [if_neg h]; exact select_eq list48 t)))) else by rw [if_neg h]; exact (if h : t < 288 then by rw [if_pos h]; exact (if h : t < 128 then by rw [if_pos h]; exact (if h : t < 72 then by rw [if_pos h]; exact select_eq list64 t else by rw [if_neg h]; exact (if h : t < 96 then by rw [if_pos h]; exact select_eq list72 t else by rw [if_neg h]; exact select_eq list96 t)) else by rw [if_neg h]; exact (if h : t < 192 then by rw [if_pos h]; exact (if h : t < 144 then by rw [if_pos h]; exact select_eq list128 t else by rw [if_neg h]; exact select_eq list144 t) else by rw [if_neg h]; exact (if h : t < 256 then by rw [if_pos h]; exact select_eq list192 t else by rw [if_neg h]; exact select_eq list256 t))) else by rw [if_neg h]; exact (if h : t < 576 then by rw [if_pos h]; exact (if h : t < 384 then by rw [if_pos h]; exact select_eq list288 t else by rw [if_neg h]; exact (if h : t < 512 then by rw [if_pos h]; exact select_eq list384 t else by rw [if_neg h]; exact select_eq list512 t)) else by rw [if_neg h]; exact (if h : t < 1152 then by rw [if_pos h]; exact (if h : t < 768 then by rw [if_pos h]; exact select_eq list576 t else by rw [if_neg h]; exact select_eq list768 t) else by rw [if_neg h]; exact (if h : t < 1536 then by rw [if_pos h]; exact select_eq list1152 t else by rw [if_neg h]; exact select_eq list1536 t)))))

theorem mem_fastChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ fastChoices (d*u) := fastChoices_eq (d*u) ▸ mem_divisorChoices d u hd hu

end A340230.ExactEnumeration
end

/- PrimeScan -/
section
namespace A340230.PrimeScan
open ExactEnumeration

/-- The next admissible integer is known to lie at or before the next prime. -/
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+PrimeGaps.gap lo
    if p^e ≤ cap then yes p && walk yes cap e fuel (p+1) else true

theorem walk_mem (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo ≤ p)
    (hc : p^e ≤ cap) (hf : p-lo < fuel) (hh : walk yes cap e fuel lo = true) : yes p = true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    have hx : x ≤ p := PrimeGaps.reach hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e ≤ cap then yes x && walk yes cap e fuel (x+1) else true) = true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases hxp : x = p
    · simpa [hxp] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2

private theorem walk_mono (f g : ℕ → Bool) (fg : ∀ p, f p = true → g p = true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo = true) : walk g cap e fuel lo = true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+PrimeGaps.gap lo
    by_cases hc : x^e ≤ cap
    · simp only [walk,show (lo+PrimeGaps.gap lo)^e ≤ cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+PrimeGaps.gap lo)^e ≤ cap from hc]

def branch (B : ℕ) (allowed reject : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u = 1 then walk (fun p => let q := b*p^e; !allowed q || reject q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+needed u) (B+1) lo

def tree (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => known 0 t lo b || (decide (t = 1) && reject b)
  | depth+1, t, lo, b => known (depth+1) t lo b ||
    (if t = 1 then reject b else (fastChoices t).all fun d =>
      branch B allowed reject (tree B allowed reject known depth) t lo b d)

def empty (_ _ _ _ : ℕ) : Bool := false

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih

private theorem tail_one {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t = 1) : n = 1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega

theorem tree_sound (B : ℕ) (allowed reject : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0 < b) (c : DivisorChain lo t n) (bound : b*n ≤ B) (valid : allowed (b*n) = true)
    (h : tree B allowed reject empty depth t lo b = true) : reject (b*n) = true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [tail_one c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg hne,List.all_eq_true] at h
      have br := h (e+1) (mem_fastChoices (e+1) t (by omega) ht)
      have rest : ((e+1)*t)/(e+1) = t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p ≤ p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases hone : t = 1
      · have hu := tail_one tail hone
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,rest,Nat.add_sub_cancel,if_pos hone] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := walk_mem _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,rest,Nat.add_sub_cancel,if_neg hone] at br
        have hh := walk_mem _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next

theorem expand (B : ℕ) (allowed reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, known d t lo b = true → tree B allowed reject empty d t lo b = true)
    (d t lo b : ℕ) (h : tree B allowed reject known d t lo b = true) :
    tree B allowed reject empty d t lo b = true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with hk' | h
    · exact hk _ _ _ _ hk'
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t = 1
    · simpa only [if_pos ht] using (show reject b = true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e = 1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact walk_mono _ _ (fun p => ih _ _ _) _ _ _ _ hh

end A340230.PrimeScan
end

/- ReducedRuns -/
section
namespace A340230.ReducedRuns
open SquarefulTrees

def reject (f : SquarefulTrees.Family) (K q : ℕ) : Bool := match f with
  | .left => ReducedCheck.alone (q-6) K 6
  | .right => ReducedCheck.alone (q-5) K 5
  | .paired => ReducedCheck.paired (q-6) K
  | .half => ReducedCheck.alone (2*q-6) K 6

def subtree (f : SquarefulTrees.Family) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  PrimeScan.tree (bound f) (allowed f) (reject f K) hint

def search (f : SquarefulTrees.Family) (K : ℕ) := subtree f K PrimeScan.empty 12 (divisorCount f K) (lower f) 1

theorem search_sound {f : SquarefulTrees.Family} {K q : ℕ} (hq : 0 < q) (small : q ≤ bound f)
    (ht : q.divisors.card = divisorCount f K) (hlo : ∀ p, p.Prime → p ∣ q → lower f ≤ p)
    (hres : allowed f q = true) (checked : search f K = true) : reject f K q = true := by
  have c := divisorChain_of_pos q (lower f) (by omega) hlo
  rw [ht] at c
  simpa using PrimeScan.tree_sound (bound f) (allowed f) (reject f K) 12 (divisorCount f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using hres) checked

end A340230.ReducedRuns
end

/- PrimeStart -/
section
/-!
Necessary conditions on a seven-term doubling run with prime initial value.
The two progressions and the odd anchor coprimality substantially reduce the
finite search for OEIS A340230(7).
-/

namespace A340230.PrimeStart

def Run (m : ℕ) : Prop :=
  ∀ i < 7, (m+i).divisors.card = 2^i*m.divisors.card

theorem prime_of_two {n : ℕ} (h : n.divisors.card = 2) : n.Prime := by
  have hn : 1 < n := by
    by_contra! hh
    interval_cases n <;> simp_all
  have hne : n ≠ 0 := by omega
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [hne]
  have eq := Finset.eq_of_subset_of_card_le subset (by simp [h, ne_of_lt hn])
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro a ha had
  have mem := Nat.mem_divisors.mpr ⟨had,hne⟩
  rw [←eq] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  omega

private theorem one_of_one {n : ℕ} (h : n.divisors.card = 1) : n = 1 := by
  have hn : n ≠ 0 := by intro f; simp_all
  by_contra f
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp [hn]
    · obtain rfl := Finset.mem_singleton.mp hd
      simp [hn]
  have := Finset.card_le_card subset
  simp [h, Ne.symm f] at this

private theorem tau_pow_mul {p e u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) :
    (p^e*u).divisors.card = (e+1)*u.divisors.card := by
  rw [((hp.coprime_iff_not_dvd.mpr hu).pow_left e).card_divisors_mul,
      Nat.divisors_prime_pow hp]
  simp

private theorem three_dvd_tau_four {n : ℕ} (h : n % 8 = 4) :
    3 ∣ n.divisors.card := by
  have eq : n = 2^2*(n/4) := by omega
  have odd : ¬2 ∣ n / 4 := by omega
  calc
    3 ∣ (2^2*(n/4)).divisors.card := by rw [tau_pow_mul Nat.prime_two odd]; simp
    _ = n.divisors.card := by rw [←eq]

/-- A factor with exact 2-adic valuation two would contribute three to its divisor count. -/
theorem mod_eight {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) : m % 8 = 5 := by
  have ex (i : ℕ) (hi : i < 7) : (m+i)%8 ≠ 4 := by
    intro hv
    have ht := three_dvd_tau_four hv
    rw [hr i hi, h] at ht
    interval_cases i <;> norm_num at ht
  have h0 := ex 0 (by decide)
  have h1 := ex 1 (by decide)
  have h2 := ex 2 (by decide)
  have h3 := ex 3 (by decide)
  have h4 := ex 4 (by decide)
  have h5 := ex 5 (by decide)
  have h6 := ex 6 (by decide)
  omega

/-- The first two required divisor counts give two simultaneous primes. -/
theorem two_primes {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m.Prime ∧ ((m+1)/2).Prime := by
  refine ⟨prime_of_two h, prime_of_two ?_⟩
  have hm := mod_eight hr h
  have odd : ¬2 ∣ (m+1)/2 := by omega
  have h₁ : (m+1).divisors.card = 4 := by simpa [h] using hr 1 (by decide)
  have eq : 2 ^ 1 * ((m+1)/2) = m+1 := by omega
  have hτ := tau_pow_mul (e:=1) Nat.prime_two odd
  rw [eq, h₁] at hτ
  omega

private theorem not_five (hr : Run 5) : False := by
  have t := hr 2 (by decide)
  exact (by decide : ¬((5+2).divisors.card = 2^2*(5:ℕ).divisors.card)) t

/-- The two primes omit two residue classes modulo three. -/
theorem mod_twenty_four {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 24 = 13 := by
  have hm := mod_eight hr h
  obtain ⟨p,q⟩ := two_primes hr h
  have p3 : ¬ 3 ∣ m := by
    intro hh
    have := (Nat.dvd_prime_two_le p (by decide : 2 ≤ 3)).mp hh
    omega
  have q3 : ¬ 3 ∣ (m+1)/2 := by
    intro hh
    have eq := (Nat.dvd_prime_two_le q (by decide : 2 ≤ 3)).mp hh
    have f : m = 5 := by omega
    exact not_five (f ▸ hr)
  omega

/-- The surviving 2-adic exponents of the fourth entry are three and seven. -/
theorem branch_mod_two {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 48 = 37 ∨ m % 768 = 637 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+3) (by omega) 2 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_two hu
  have ht : (m+3).divisors.card = 16 := by simpa [h] using hr 3 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 16 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 16) divides
  have p := (two_primes hr h).1
  have he' : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 7 ∨ e = 15 := by
    have : e ≤ 15 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7 | h15
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card = 1 := by omega
    rw [one_of_one uu] at he
    have mm : m = 32765 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 32765) (mm ▸ p))

/-- The surviving 3-adic exponents of the third entry are one and three. -/
theorem branch_mod_three {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 81 = 25 ∨ m % 81 = 52 := by
  have hm := mod_twenty_four hr h
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m+2) (by omega) 3 (by decide)
  have H := tau_pow_mul (e:=e) Nat.prime_three hu
  have ht : (m+2).divisors.card = 8 := by simpa [h] using hr 2 (by decide)
  rw [←he, ht] at H
  have divides : e+1 ∣ 8 := ⟨u.divisors.card,H⟩
  have bound := Nat.le_of_dvd (by decide : 0 < 8) divides
  have he' : e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 7 := by
    have : e ≤ 7 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card = 1 := by omega
    rw [one_of_one uu] at he
    have mm : m = 2185 := by norm_num at he; omega
    exact False.elim ((by norm_num : ¬Nat.Prime 2185) (mm ▸ (two_primes hr h).1))

/-- A prime square dividing one of the seven entries must divide it to at least the third power. -/
theorem square_implies_cube {m p i : ℕ} (hr : Run m) (h : m.divisors.card = 2)
    (hp : p.Prime) (hi : i < 7) (hs : p^2 ∣ m+i) : p^3 ∣ m+i := by
  obtain ⟨u, he⟩ := hs
  by_contra hcube
  have hu : ¬p ∣ u := by
    rintro ⟨a, rfl⟩
    exact hcube ⟨a, by rw [he]; ring⟩
  have ht := tau_pow_mul (e:=2) hp hu
  rw [←he, hr i hi, h] at ht
  have bad : 3 ∣ 2^i*2 := ⟨_,ht⟩
  interval_cases i <;> norm_num at bad

/-- The largest odd entry has neither 3 nor 5 as a prime factor. -/
theorem last_coprime_thirty {m : ℕ} (hr : Run m) (h : m.divisors.card = 2) :
    (m+6).Coprime 30 := by
  have hm := mod_twenty_four hr h
  have hq := (two_primes hr h).2
  have n5 : ¬5 ∣ m+6 := by
    intro h5
    have hh : 5 ∣ (m+1)/2 := by omega
    have := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 5)).mp hh
    omega
  have n3 : ¬3 ∣ m+6 := by omega
  have n2 : ¬2 ∣ m+6 := by omega
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr n2
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr n3
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  exact (h2.mul_left (h3.mul_left h5)).symm

end A340230.PrimeStart
end

/- SixStart -/
section
namespace A340230.SixStart

/-- Separate the complete power of a known prime divisor. -/
private theorem extract {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    ∃ e r : ℕ, 0 < e ∧ ¬p ∣ r ∧ n = p^e*r ∧ n.divisors.card = (e+1)*r.divisors.card := by
  let e := padicValNat p n
  let r := n.divMaxPow p
  have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hd)
  have hmul : p^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
  have hnr : ¬p ∣ r := Nat.not_dvd_divMaxPow hp.one_lt hn
  refine ⟨e,r,he,hnr,hmul.symm,?_⟩
  rw [← hmul, ((hp.coprime_iff_not_dvd.mpr hnr).pow_left e).card_divisors_mul,
    Nat.divisors_prime_pow hp]
  simp

theorem three_is_prime_square {n : ℕ} (h : n.divisors.card = 3) : ∃ p : ℕ, p.Prime ∧ n = p^2 := by
  have hn : n ≠ 0 := by intro he; simp [he] at h
  have hn1 : n ≠ 1 := by intro he; simp [he] at h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  obtain ⟨e,r,he,_,hm,ht⟩ := extract hp hn (Nat.minFac_dvd n)
  have hd : e+1 ∣ 3 := ⟨r.divisors.card,h.symm.trans ht⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
  have el : e ≤ 2 := by omega
  have he2 : e = 2 := by interval_cases e <;> first | rfl | norm_num at hd
  have hr : r.divisors.card = 1 := by rw [he2,h] at ht; omega
  refine ⟨p,hp,?_⟩
  simpa [he2,(Nat.divisors_card_eq_one_iff r).mp hr] using hm

/-- The three even shapes with exactly six divisors. -/
theorem even_six {m : ℕ} (heven : 2 ∣ m) (h : m.divisors.card = 6) :
    m = 32 ∨ (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4*p) ∨
      (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 2*p^2) := by
  have hn : m ≠ 0 := by intro he; simp [he] at h
  obtain ⟨e,r,he,hnr,hm,ht⟩ := extract Nat.prime_two hn heven
  have hd : e+1 ∣ 6 := ⟨r.divisors.card,h.symm.trans ht⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
  have el : e ≤ 5 := by omega
  have ed : e = 1 ∨ e = 2 ∨ e = 5 := by
    interval_cases e <;> first | decide | norm_num at hd
  rcases ed with rfl | rfl | rfl
  · right; right
    have h3 : r.divisors.card = 3 := by rw [h] at ht; omega
    obtain ⟨p,hp,rfl⟩ := three_is_prime_square h3
    refine ⟨p,hp,hp.odd_of_ne_two ?_,by simpa using hm⟩
    rintro rfl; norm_num at hnr
  · right; left
    have h2 : r.divisors.card = 2 := by rw [h] at ht; omega
    have hp := PrimeStart.prime_of_two h2
    exact ⟨r,hp,hp.odd_of_ne_two (by rintro rfl; norm_num at hnr),by simpa using hm⟩
  · left
    have h1 : r.divisors.card = 1 := by rw [h] at ht; omega
    simpa [(Nat.divisors_card_eq_one_iff r).mp h1] using hm

theorem even_run_shapes {m : ℕ} (he : 2 ∣ m)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*6) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4*p) ∨ (∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 2*p^2) := by
  rcases even_six he (by simpa using h 0 (by decide)) with rfl | h'
  · have h33 : (33 : ℕ).divisors.card = 12 := by simpa using h 1 (by decide)
    have hn : (33 : ℕ).divisors.card ≠ 12 := by decide +kernel
    exact (hn h33).elim
  · exact h'

end A340230.SixStart
end

/- CompositeRuns -/
section
namespace A340230.CompositeRuns
open ReducedRuns

abbrev Counts (m K : ℕ) : Prop := ∀ i < 7, (m+i).divisors.card = 2^i*K

private theorem odd_rough {n : ℕ} (h : n%2 = 1) (p : ℕ) (hp : p.Prime) (hn : p ∣ n) : 3 ≤ p := by
  have := hp.two_le
  by_contra! lt
  have eq : p = 2 := by omega
  rw [eq] at hn
  omega

theorem odd_left {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (odd : m%2 = 1)
    (h : Counts m K) (checked : search .left K = true) : False := by
  have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
  have a := search_sound (f:=.left) (K:=K) (q:=m+6) (by omega) (by change m+6 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.alone (m+6-6) K 6 = true at a
  simp [ReducedCheck.alone_false hm h] at a

theorem odd_paired {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (odd : m%2 = 1)
    (h : Counts m K) (checked : search .paired K = true) : False := by
  have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
  have a := search_sound (f:=.paired) (K:=K) (q:=m+6) (by omega) (by change m+6 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.paired (m+6-6) K = true at a
  simp [ReducedCheck.paired_left_false hm h] at a

theorem even_right {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (even : m%2 = 0)
    (h : Counts m K) (checked : search .right K = true) : False := by
  have ht : (m+5).divisors.card = 32*K := by simpa using h 5 (by decide)
  have a := search_sound (f:=.right) (K:=K) (q:=m+5) (by omega) (by change m+5 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.alone (m+5-5) K 5 = true at a
  simp [ReducedCheck.alone_false hm h] at a

theorem even_paired {m K : ℕ} (hm : 0 < m) (small : m < 213536830501) (even : m%2 = 0)
    (h : Counts m (2*K)) (checked : search .paired K = true) : False := by
  have ht : (m+5).divisors.card = 64*K := by simpa [←Nat.mul_assoc] using h 5 (by decide)
  have a := search_sound (f:=.paired) (K:=K) (q:=m+5) (by omega) (by change m+5 ≤ 213536830506; omega) ht
    (odd_rough (by omega)) (by rfl) checked
  change ReducedCheck.paired (m+5-6) K = true at a
  have he : m+5-6+1 = m := by omega
  have h' : Counts (m+5-6+1) (2*K) := he ▸ h
  rw [ReducedCheck.paired_right_false h'] at a
  exact Bool.noConfusion a

theorem four_prime {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : 4*p < 213536830501)
    (h : Counts (4*p) 6) (checked : search .half 6 = true) : False := by
  let q := 2*p+3
  have qodd : ¬2 ∣ q := by dsimp [q]; omega
  have eq : 2*q = 4*p+6 := by dsimp [q]; omega
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr qodd).card_divisors_mul
  have h6 := h 6 (by decide)
  rw [eq,h6,show (2:ℕ).divisors.card = 2 by decide] at hc
  have ht : q.divisors.card = 192 := by omega
  have p3 : p ≠ 3 := by
    rintro rfl
    have bad := h 1 (by decide)
    exact (by decide +kernel : (4*3+1:ℕ).divisors.card ≠ 2^1*6) bad
  have nr : ¬3 ∣ q := by
    intro hq
    have hd : 3 ∣ 2*p := (Nat.dvd_add_left (dvd_refl 3)).mp hq
    have hdp := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h1 <;> omega
  have lower (r : ℕ) (hr : r.Prime) (hd : r ∣ q) : 5 ≤ r := by
    by_contra! smallr
    have rh := hr.two_le
    interval_cases r <;> first | exact qodd hd | exact nr hd | norm_num at hr
  have hr : SquarefulTrees.allowed .half q = true := by
    obtain ⟨v,hv⟩ := odd
    change ((2*p+3)%4 == 1) = true
    simp only [beq_iff_eq]; omega
  have a := search_sound (f:=.half) (K:=6) (q:=q) (by dsimp [q]; omega)
    (by change 2*p+3 ≤ 106768415253; omega) ht lower hr checked
  change ReducedCheck.alone (2*q-6) 6 6 = true at a
  rw [eq,Nat.add_sub_cancel,ReducedCheck.alone_false (by have := hp.pos; omega) h] at a
  exact Bool.noConfusion a

def squareTest (a : ℕ) : Bool :=
  let p := 2*a+1
  !PrimeFilter.possiblePrime p || ReducedCheck.alone (2*p^2) 6 7

theorem twice_square {p : ℕ} (hp : p.Prime) (odd : Odd p) (small : 2*p^2 < 213536830501)
    (h : Counts (2*p^2) 6) (cover : PrimePower.RowSpan squareTest 0 163377) : False := by
  obtain ⟨a,ha⟩ := odd
  have hpa : p = 2*a+1 := by omega
  have bound : a < 163377 := by
    by_contra! large
    have low := Nat.pow_le_pow_left (by omega : 326755 ≤ p) 2
    norm_num at low
    omega
  have hc := cover a (by omega) bound
  simp [squareTest,←hpa,PrimeFilter.possiblePrime_prime p hp,
    ReducedCheck.alone_false (show 0 < 2*p^2 by have := hp.pos; positivity) h] at hc

end A340230.CompositeRuns
end

/- SmallCompositeRuns -/
section
namespace A340230.CompositeRuns

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem odd_eighteen_checked : ReducedRuns.search .left 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem odd_twenty_four_checked : ReducedRuns.search .left 24 = true := by decide +kernel

end A340230.CompositeRuns
end

/- AnchorClasses -/
section
namespace A340230.AnchorClasses

def Rough (p n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q

def Adjacent (p s : ℕ) : Prop := p < s ∧ ∀ t : Fin s, p < t.val → ¬t.val.Prime
instance (p s : ℕ) : Decidable (Adjacent p s) := inferInstanceAs
  (Decidable (p < s ∧ ∀ t : Fin s, p < t.val → ¬t.val.Prime))

def chain (p : ℕ) : List ℕ → Bool
 | [] => true
 | s::ss => decide (Adjacent p s) && chain s ss

/-- If the smallest prime is at least `p`, an exponent `e` consumes a
factor of at least `p^e` from the size budget. -/
def check (good : ℕ → Bool) (budget tau p : ℕ) : List ℕ → Bool
 | [] => (budget < p) && good tau
 | s::ss => good tau && (List.range (Nat.log p budget)).all fun j =>
      check good (budget / p^(j+1)) (tau*(j+2)) s ss

private theorem card_prime_pow (p e : ℕ) (hp : p.Prime) :
    (p^e).divisors.card = e + 1 := by simp [Nat.divisors_prime_pow hp]

theorem check_sound {good : ℕ → Bool} {ps : List ℕ} {p budget tau n : ℕ}
    (hp : 1 < p) (hc : chain p ps = true) (hq : Rough p n)
    (hn : n ≠ 0) (hnB : n ≤ budget) (h : check good budget tau p ps = true) :
    good (tau*n.divisors.card) = true := by
  induction ps generalizing p budget tau n with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hone : n = 1
    · simpa [hone] using h.2
    · have hsmall := hq _ (Nat.minFac_prime hone) (Nat.minFac_dvd n)
      have hlarge := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.minFac_dvd n)
      omega
  | cons s ss ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    by_cases hone : n = 1
    · simpa [hone] using h.1
    let a := n.minFac
    let e := padicValNat a n
    let r := n.divMaxPow a
    have ha : a.Prime := Nat.minFac_prime hone
    have hpa := hq _ ha (Nat.minFac_dvd n)
    have hre : a^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
    have hnr : r ≠ 0 := by intro z; simp [z] at hre; exact hn hre.symm
    have hnot : ¬ a ∣ r := Nat.not_dvd_divMaxPow ha.one_lt hn
    have hcop := (ha.coprime_iff_not_dvd.mpr hnot).pow_left e
    have ht : n.divisors.card = (e+1)*r.divisors.card := by
      rw [← hre, hcop.card_divisors_mul, card_prime_pow _ _ ha]
    have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat ha.ne_one hn).mp (by simpa [a] using Nat.minFac_dvd n)
    have hpow : p^e ≤ a^e := Nat.pow_le_pow_left hpa _
    have hbudget : p^e*r ≤ budget := (Nat.mul_le_mul_right r hpow).trans (hre.le.trans hnB)
    have hpr : p^e ≤ budget :=
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnr)).trans hbudget
    have her := Nat.le_log_of_pow_le hp hpr
    have hrough : Rough s r := by
      intro q hqpr hqd
      have hdn : q ∣ n := hre ▸ dvd_mul_of_dvd_right hqd _
      have ha_q : a ≤ q := Nat.minFac_le_of_dvd hqpr.two_le hdn
      have hne : a ≠ q := by rintro rfl; exact hnot hqd
      by_contra! hh
      exact hc.1.2 ⟨q,hh⟩ (lt_of_le_of_lt hpa (lt_of_le_of_ne ha_q hne)) hqpr
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    have hje : j+1 = e := by omega
    have hje2 : j+2 = e+1 := by omega
    rw [ht, ← Nat.mul_assoc, ← hje2]
    apply ih (budget := budget / p^e) (lt_trans hp hc.1.1) hc.2 hrough hnr
    · apply (Nat.le_div_iff_mul_le (pow_pos (Nat.zero_lt_of_lt hp) e)).mpr
      simpa [hje, Nat.mul_comm] using hbudget
    · simpa only [hje] using h.2 j (by omega)

def oddPrimes : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43]
def B : ℕ := 213536830507

def oddCandidate (tau : ℕ) : Bool := decide (
    (128 ∣ tau → tau/64 ∈ [2,4,6,8,10,12,14,16,18,20,24]) ∧
    (192 ∣ tau → tau/32 ∈ [6,12,18,24,30,36,42,48]) ∧
    (192 ∣ tau → tau/64 % 2 = 1 → tau/64 ∈ [3,9,15,21]) ∧
    (96 ∣ tau → tau/32 % 2 = 1 → tau/32 ∈ [3,9,15,21,27,45]))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem odd_anchor {n : ℕ} (hn : n ≠ 0) (hodd : ¬ 2 ∣ n) (hB : n ≤ B) :
    oddCandidate n.divisors.card = true := by
  have hR : Rough 3 n := by
    intro q hp hd
    have h2 := hp.two_le
    by_contra! hh
    have : q = 2 := by omega
    exact hodd (this ▸ hd)
  simpa using (@check_sound oddCandidate oddPrimes 3 B 1 n (by decide) (by decide)
    hR hn hB (by decide))

/-- Cases for a nonsquare odd start, using its odd last term. -/
theorem even_tau_odd_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 64*K) (hk : 2 ∣ K) :
    K ∈ [2,4,6,8,10,12,14,16,18,20,24] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.1 (by omega)

/-- Cases for a nonsquare even start. The offset five is odd and 3 divides K. -/
theorem even_tau_even_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 32*K) (hk : 6 ∣ K) :
    K ∈ [6,12,18,24,30,36,42,48] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.1 (by omega)

/-- Cases for odd divisor counts divisible by 3 at an odd start. -/
theorem odd_tau_odd_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 64*K) (hk : 3 ∣ K) (hk' : K%2 = 1) :
    K ∈ [3,9,15,21] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.2.1 (by omega) (by simpa using hk')

/-- Cases for odd divisor counts divisible by 3 at an even start. -/
theorem odd_tau_even_start {q K : ℕ} (hq : q ≠ 0) (ho : ¬2 ∣ q) (hB : q ≤ B)
    (hτ : q.divisors.card = 32*K) (hk : 3 ∣ K) (hk' : K%2 = 1) :
    K ∈ [3,9,15,21,27,45] := by
  have h := odd_anchor hq ho hB
  simp only [oddCandidate, decide_eq_true_eq, hτ] at h
  simpa using h.2.2.2 (by omega) (by simpa using hk')

end A340230.AnchorClasses

namespace A340230.AnchorClasses

/-- A number congruent to four modulo eight has three times an odd
cofactor's divisor count. -/
theorem three_dvd_tau_of_four_mod_eight {n : ℕ} (hn : n%8 = 4) :
    3 ∣ n.divisors.card := by
  let r := n/4
  have hnr : 4*r = n := by dsimp [r]; omega
  have hr : ¬2 ∣ r := by dsimp [r]; omega
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hr
  have hcop4 : Nat.Coprime 4 r := hcop.pow_left 2
  rw [← hnr, hcop4.card_divisors_mul]
  have h4 : (4:ℕ).divisors.card = 3 := by decide
  simp [h4]

theorem three_dvd_tau_start {m K : ℕ} (hm : m%8 ≠ 5)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i * K) : 3 ∣ K := by
  let i := (12 - m%8)%8
  have hres : (m+i)%8 = 4 := by dsimp [i]; omega
  have hi : i < 7 := by dsimp [i]; omega
  have hd := three_dvd_tau_of_four_mod_eight hres
  rw [h _ hi] at hd
  exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (fun hh =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh))

theorem square_of_odd_tau {n : ℕ} (hn : n ≠ 0) (hodd : n.divisors.card % 2 = 1) :
    ∃ r : ℕ, n = r*r := by
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      n.factorization p / 2 + n.factorization p / 2 = n.factorization p := by
    have hd := Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp
    rw [← Nat.card_divisors hn] at hd
    by_contra! h
    have h2 : 2 ∣ n.factorization p + 1 := by omega
    have := dvd_trans h2 hd
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  have hf := Nat.prod_factorization_pow_eq_self hn
  simp only [Finsupp.prod, Nat.support_factorization] at hf
  refine hf.symm.trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add, he p hp]

theorem square_ne_five_mod_eight (r : ℕ) : (r*r)%8 ≠ 5 := by
  rw [Nat.mul_mod]
  have h : r%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (r % 8) <;> decide

/-- The divisor count at the start of a seven-term run belongs to this
specific finite list. -/
theorem classes_of_run {m K : ℕ} (hm : 0 < m) (hB : m+6 ≤ B)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i * K) :
    K ∈ [2,3,4,6,8,9,10,12,14,15,16,18,20,21,24,27,30,36,42,45,48] := by
  have hK (hk : K%2 = 1) : m%8 ≠ 5 := by
    have ht : m.divisors.card = K := by simpa using h 0 (by decide)
    obtain ⟨r, hr⟩ := square_of_odd_tau (by omega : m ≠ 0) (ht ▸ hk)
    rw [hr]
    exact square_ne_five_mod_eight r
  by_cases hodd : m%2 = 1
  · have ho : ¬2 ∣ m+6 := by omega
    have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
    by_cases hk : 2 ∣ K
    · have := even_tau_odd_start (by omega) ho hB ht hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    · have hk' : K%2 = 1 := by omega
      have := odd_tau_odd_start (by omega) ho hB ht (three_dvd_tau_start (hK hk') h) hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
  · have ho : ¬2 ∣ m+5 := by omega
    have ht : (m+5).divisors.card = 32*K := by simpa using h 5 (by decide)
    have hd := three_dvd_tau_start (by omega : m%8 ≠ 5) h
    by_cases hk : 2 ∣ K
    · have := even_tau_even_start (by omega) ho (by omega) ht (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega
    · have := odd_tau_even_start (by omega) ho (by omega) ht hd (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      omega

end A340230.AnchorClasses
end

/- HighClassesCore -/
section
namespace A340230.HighClasses

private theorem tau_le_pow_length {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

theorem rough_power_le {n p : ℕ} (hn : n ≠ 0) (hp : 0 < p)
    (hr : ∀ a, a.Prime → a ∣ n → p ≤ a) : p ^ (Nat.clog 2 n.divisors.card) ≤ n := by
  have hlen : Nat.clog 2 n.divisors.card ≤ n.primeFactorsList.length :=
    Nat.clog_le_iff_le_pow (by decide) |>.mpr (tau_le_pow_length hn)
  have hs := n.primeFactorsList.pow_card_le_prod p
    (fun a ha => hr a (Nat.prime_of_mem_primeFactorsList ha) (Nat.dvd_of_mem_primeFactorsList ha))
  rw [Nat.prod_primeFactorsList hn] at hs
  exact (Nat.pow_le_pow_right hp hlen).trans hs

def allSmall (f : ℕ → Bool) (budget height : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p => if budget < p^height then true else f p && allSmall f budget height fuel (p+1)

theorem allSmall_sound {f : ℕ → Bool} {budget height x p fuel : ℕ} (hlo : p ≤ x)
    (hhi : x < p+fuel) (hpow : x^height ≤ budget)
    (h : allSmall f budget height fuel p = true) : f x = true := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    have hgood : ¬budget < p^height := not_lt_of_ge ((Nat.pow_le_pow_left hlo _).trans hpow)
    simp only [allSmall, if_neg hgood, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (by omega) (by omega) h.2

/-- Enumerate possible smallest prime factors only until their required power
exceeds the budget, then split off each possible positive exponent. -/
def enumerate (good : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, low, budget, t, acc =>
    if t == 1 then good acc else
    allSmall (fun p => if p.Prime then
      (List.range (Nat.log p budget)).all fun j =>
        if t%(j+2) == 0 then enumerate good fuel (p+1) (budget / p^(j+1)) (t/(j+2)) (acc*p^(j+1))
        else true
      else true) budget (Nat.clog 2 t) (budget+1-low) low

theorem enumerate_sound {good : ℕ → Bool} {fuel low budget t acc n : ℕ}
    (hn : n ≠ 0) (hnB : n ≤ budget) (ht : n.divisors.card = t)
    (rough : ∀ a, a.Prime → a ∣ n → low ≤ a)
    (h : enumerate good fuel low budget t acc = true) : good (acc*n) = true := by
  induction fuel generalizing low budget t acc n with
  | zero => simp [enumerate] at h
  | succ fuel ih =>
    by_cases h1 : t = 1
    · have heq : n = 1 := (Nat.divisors_card_eq_one_iff n).mp (ht.trans h1)
      simpa [enumerate,h1,heq] using h
    have hn1 : n ≠ 1 := by rintro rfl; simp_all
    let p := n.minFac
    let e := padicValNat p n
    let r := n.divMaxPow p
    have hp : p.Prime := Nat.minFac_prime hn1
    have hd : p ∣ n := Nat.minFac_dvd n
    have hlow : low ≤ p := rough _ hp hd
    have hpB : p ≤ budget := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hnB
    have hpow : p^(Nat.clog 2 t) ≤ budget := by
      rw [← ht]
      exact (rough_power_le hn hp.pos (fun a hq hd' => Nat.minFac_le_of_dvd hq.two_le hd')).trans hnB
    simp only [enumerate, beq_iff_eq, if_neg h1] at h
    have hprime := allSmall_sound hlow (by omega) hpow h
    simp only [hp, if_true, List.all_eq_true, List.mem_range] at hprime
    have hre : p^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
    have hnr : r ≠ 0 := by intro z; simp [z] at hre; exact hn hre.symm
    have hnot : ¬p ∣ r := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hcop := (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
    have htprod : (e+1)*r.divisors.card = t := by
      rw [← ht, ← hre, hcop.card_divisors_mul, Nat.divisors_prime_pow hp]
      simp
    have he : 1 ≤ e := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hn).mp (by simpa using hd)
    have hpE : p^e ≤ budget :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd).trans hnB
    have heB := Nat.le_log_of_pow_le hp.one_lt hpE
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
    have hje : j+1 = e := by omega
    have hje2 : j+2 = e+1 := by omega
    have hmod : t%(j+2) = 0 := Nat.mod_eq_zero_of_dvd ⟨r.divisors.card, hje2 ▸ htprod.symm⟩
    have hnext := hprime j (by omega)
    rw [if_pos hmod, hje, hje2] at hnext
    have hrt : r.divisors.card = t/(e+1) := by rw [← htprod, Nat.mul_div_cancel_left _ (by omega)]
    have hrB : r ≤ budget/p^e := by
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos e)).mpr
      simpa [Nat.mul_comm, hre] using (hre.le.trans hnB)
    have hrough (a : ℕ) (ha : a.Prime) (had : a ∣ r) : p+1 ≤ a := by
      have hpn : a ∣ n := hre ▸ dvd_mul_of_dvd_right had _
      have hpq : p ≤ a := Nat.minFac_le_of_dvd ha.two_le hpn
      have hne : p ≠ a := by rintro rfl; exact hnot had
      omega
    have out := ih hnr hrB hrt hrough hnext
    simpa only [Nat.mul_assoc, hre] using out

/-- Strip the chosen small primes and bound the number of prime factors of
the remaining integer by the size of its least possible prime. -/
def compatible (cut : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], n, t => if t == 1 then n == 1 else cut^(Nat.clog 2 t) ≤ n
  | p::ps, n, t =>
    let e := padicValNat p n
    (t % (e+1) == 0) && compatible cut ps (n.divMaxPow p) (t/(e+1))

theorem compatible_sound {cut n t : ℕ} {ps : List ℕ} (hn : n ≠ 0) (ht : n.divisors.card = t)
    (hpos : 0 < cut) (hp : ∀ a ∈ ps, Nat.Prime a)
    (hrough : ∀ a, a.Prime → a ∣ n → a ∈ ps ∨ cut ≤ a) : compatible cut ps n t = true := by
  induction ps generalizing n t with
  | nil =>
    by_cases hh : t = 1
    · simpa [compatible, hh] using (Nat.divisors_card_eq_one_iff n).mp (ht.trans hh)
    · simp only [compatible, beq_iff_eq, if_neg hh, decide_eq_true_eq]
      rw [← ht]
      exact rough_power_le hn hpos (fun a ha hd => by simpa using hrough a ha hd)
  | cons p ps ih =>
    have hp' : p.Prime := hp p (by simp)
    let e := padicValNat p n
    let r := n.divMaxPow p
    have hre : p^e*r = n := Nat.pow_padicValNat_mul_divMaxPow _ _
    have hnr : r ≠ 0 := by intro z; simp [z] at hre; exact hn hre.symm
    have hnot : ¬p ∣ r := Nat.not_dvd_divMaxPow hp'.one_lt hn
    have hcop := (hp'.coprime_iff_not_dvd.mpr hnot).pow_left e
    have htprod : (e+1)*r.divisors.card = t := by
      rw [← ht, ← hre, hcop.card_divisors_mul, Nat.divisors_prime_pow hp']
      simp
    have hmod := Nat.mod_eq_zero_of_dvd (show e+1 ∣ t from ⟨_,htprod.symm⟩)
    have hrt : r.divisors.card = t/(e+1) := by rw [← htprod, Nat.mul_div_cancel_left _ (by omega)]
    have hrough' (a : ℕ) (ha : a.Prime) (hd : a ∣ r) : a ∈ ps ∨ cut ≤ a := by
      have ha' : a ∣ n := hre ▸ dvd_mul_of_dvd_right hd _
      have hs := hrough a ha ha'
      have hne : a ≠ p := by rintro rfl; exact hnot hd
      simpa [hne] using hs
    change (t%(e+1) == 0 && compatible cut ps r (t/(e+1))) = true
    simp only [hmod, beq_self_eq_true, Bool.true_and]
    exact ih hnr hrt (fun a ha => hp a (by simp [ha])) hrough'

def primesBefore (cut : ℕ) : List ℕ := (List.range cut).filter fun p => decide p.Prime

def accepts (cut n t : ℕ) : Bool := compatible cut (primesBefore cut) n t

theorem accepts_of_tau {cut n t : ℕ} (hc : 0 < cut) (hn : n ≠ 0) (ht : n.divisors.card = t) :
    accepts cut n t = true := by
  apply compatible_sound hn ht hc
  · intro a ha
    simp only [primesBefore,List.mem_filter,decide_eq_true_eq] at ha
    exact ha.2
  · intro a ha _
    by_cases hh : a < cut
    · left; simp [primesBefore, hh, ha]
    · right; omega

def cutoff (K : ℕ) : ℕ := if 36 ≤ K then 13 else if 30 ≤ K then 17
  else if 14 ≤ K then 31 else if K = 12 then 43 else if 8 ≤ K then 67 else 509

/-- Test the later offsets first. The anchor itself is already known. -/
def reject (K off q : ℕ) : Bool :=
  let m := q-off
  [6,5,4,3,2,1,0].any fun i => i != off && !(accepts (cutoff K) (m+i) (2^i*K))

theorem reject_sound {m K off : ℕ} (hm : m ≠ 0)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*K) : reject K off (m+off) = false := by
  have hc : 0 < cutoff K := by unfold cutoff; split_ifs <;> decide
  simp only [reject, Nat.add_sub_cancel, List.any_eq_false]
  intro i hi
  have hi' : i < 7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
  simp [accepts_of_tau hc (by omega : m+i ≠ 0) (h i hi')]

def B : ℕ := 213536830507
def highExcluded (K off : ℕ) : Bool := enumerate (reject K off) 16 3 B (2^off*K) 1

theorem highExcluded_sound {m K off : ℕ} (hm : 0 < m) (hb : m+6 ≤ B) (hoff : off < 7)
    (hodd : ¬2 ∣ m+off) (h : ∀ i < 7, (m+i).divisors.card = 2^i*K) : highExcluded K off = false := by
  by_contra! hx
  have hR (a : ℕ) (ha : a.Prime) (had : a ∣ m+off) : 3 ≤ a := by
    have := ha.two_le
    by_contra! hh
    have heq : a = 2 := by omega
    exact hodd (heq ▸ had)
  have hp := enumerate_sound (show m+off ≠ 0 by omega) (show m+off ≤ B by omega) (h _ hoff) hR
    (show highExcluded K off = true by simpa using hx)
  simp only [Nat.one_mul, reject_sound (Nat.ne_of_gt hm) h] at hp
  contradiction

end A340230.HighClasses
end

/- CompositeClasses -/
section
namespace A340230.CompositeRuns

section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem odd14 : HighClasses.highExcluded 14 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem odd16 : HighClasses.highExcluded 16 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem odd20 : HighClasses.highExcluded 20 6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem even30 : ReducedRuns.search .right 30 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem even36 : ReducedRuns.search .right 36 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem even42 : ReducedRuns.search .right 42 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem even48 : ReducedRuns.search .right 48 = true := by decide +kernel

end

theorem survivor_class {m : ℕ} (hm : 1 < m) (small : m < 213536830501) (hp : ¬m.Prime)
    (hn : ¬IsSquare m) (h : Counts m m.divisors.card) :
    (m%2 = 0 ∧ m.divisors.card∈[6,12,18,24]) ∨
    (m%2 = 1 ∧ m.divisors.card∈[4,6,8,10,12]) := by
  generalize hk : m.divisors.card = K at h ⊢
  have he : 2 ∣ K := by
    by_contra hh
    have sq := AnchorClasses.square_of_odd_tau (show m ≠ 0 by omega) (show m.divisors.card%2 = 1 by omega)
    exact hn sq
  have small' : m+6 ≤ AnchorClasses.B := by change m+6 ≤ 213536830507; omega
  by_cases e : m%2 = 0
  · left; refine ⟨e,?_⟩
    have h3 := AnchorClasses.three_dvd_tau_start (by omega : m%8 ≠ 5) h
    have ht : (m+5).divisors.card = 32*K := by simpa using h 5 (by decide)
    have ks := AnchorClasses.even_tau_even_start (by omega) (show ¬2 ∣ m+5 by omega)
      (show m+5 ≤ AnchorClasses.B by omega) ht (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ks ⊢
    rcases ks with v|v|v|v|rfl|rfl|rfl|rfl
    · omega
    · omega
    · omega
    · omega
    · exact (even_right (by omega) small e h even30).elim
    · exact (even_right (by omega) small e h even36).elim
    · exact (even_right (by omega) small e h even42).elim
    · exact (even_right (by omega) small e h even48).elim
  · right
    have odd : m%2 = 1 := by omega
    refine ⟨odd,?_⟩
    have ho : ¬2 ∣ m+6 := by omega
    have ht : (m+6).divisors.card = 64*K := by simpa using h 6 (by decide)
    have ks := AnchorClasses.even_tau_odd_start (by omega) ho small' ht he
    have hx := HighClasses.highExcluded_sound (show 0 < m by omega) small' (by decide : 6 < 7) ho h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ks ⊢
    rcases ks with v|v|v|v|v|v|rfl|rfl|rfl|rfl|rfl
    · exact (hp (PrimeStart.prime_of_two (hk.trans v))).elim
    · omega
    · omega
    · omega
    · omega
    · omega
    · simp [odd14] at hx
    · simp [odd16] at hx
    · exact (odd_left (by omega) small odd h odd_eighteen_checked).elim
    · simp [odd20] at hx
    · exact (odd_left (by omega) small odd h odd_twenty_four_checked).elim

end A340230.CompositeRuns
end

/- CompositeSquareRuns -/
section
/-! Complete interval certificate for the even start 2p². The odd prime is
parametrized by p = 2a + 1, and the strict global bound gives a < 163377. -/

namespace A340230.CompositeRuns
open PrimePower

private def checked (start len : ℕ) (h : rowBlock squareTest len start = true) :
    RowCertificate squareTest start (start+len) :=
  ⟨rowBlock_sound squareTest len start h⟩

private def block0 := checked 0 1024 (by decide +kernel)
private def block1024 := checked 1024 1024 (by decide +kernel)
private def block2048 := checked 2048 1024 (by decide +kernel)
private def block3072 := checked 3072 1024 (by decide +kernel)
private def block4096 := checked 4096 1024 (by decide +kernel)
private def block5120 := checked 5120 1024 (by decide +kernel)
private def block6144 := checked 6144 1024 (by decide +kernel)
private def block7168 := checked 7168 1024 (by decide +kernel)
private def block8192 := checked 8192 1024 (by decide +kernel)
private def block9216 := checked 9216 1024 (by decide +kernel)
private def block10240 := checked 10240 1024 (by decide +kernel)
private def block11264 := checked 11264 1024 (by decide +kernel)
private def block12288 := checked 12288 1024 (by decide +kernel)
private def block13312 := checked 13312 1024 (by decide +kernel)
private def block14336 := checked 14336 1024 (by decide +kernel)
private def block15360 := checked 15360 1024 (by decide +kernel)
private def block16384 := checked 16384 1024 (by decide +kernel)
private def block17408 := checked 17408 1024 (by decide +kernel)
private def block18432 := checked 18432 1024 (by decide +kernel)
private def block19456 := checked 19456 1024 (by decide +kernel)
private def block20480 := checked 20480 1024 (by decide +kernel)
private def block21504 := checked 21504 1024 (by decide +kernel)
private def block22528 := checked 22528 1024 (by decide +kernel)
private def block23552 := checked 23552 1024 (by decide +kernel)
private def block24576 := checked 24576 1024 (by decide +kernel)
private def block25600 := checked 25600 1024 (by decide +kernel)
private def block26624 := checked 26624 1024 (by decide +kernel)
private def block27648 := checked 27648 1024 (by decide +kernel)
private def block28672 := checked 28672 1024 (by decide +kernel)
private def block29696 := checked 29696 1024 (by decide +kernel)
private def block30720 := checked 30720 1024 (by decide +kernel)
private def block31744 := checked 31744 1024 (by decide +kernel)
private def block32768 := checked 32768 1024 (by decide +kernel)
private def block33792 := checked 33792 1024 (by decide +kernel)
private def block34816 := checked 34816 1024 (by decide +kernel)
private def block35840 := checked 35840 1024 (by decide +kernel)
private def block36864 := checked 36864 1024 (by decide +kernel)
private def block37888 := checked 37888 1024 (by decide +kernel)
private def block38912 := checked 38912 1024 (by decide +kernel)
private def block39936 := checked 39936 1024 (by decide +kernel)
private def block40960 := checked 40960 1024 (by decide +kernel)
private def block41984 := checked 41984 1024 (by decide +kernel)
private def block43008 := checked 43008 1024 (by decide +kernel)
private def block44032 := checked 44032 1024 (by decide +kernel)
private def block45056 := checked 45056 1024 (by decide +kernel)
private def block46080 := checked 46080 1024 (by decide +kernel)
private def block47104 := checked 47104 1024 (by decide +kernel)
private def block48128 := checked 48128 1024 (by decide +kernel)
private def block49152 := checked 49152 1024 (by decide +kernel)
private def block50176 := checked 50176 1024 (by decide +kernel)
private def block51200 := checked 51200 1024 (by decide +kernel)
private def block52224 := checked 52224 1024 (by decide +kernel)
private def block53248 := checked 53248 1024 (by decide +kernel)
private def block54272 := checked 54272 1024 (by decide +kernel)
private def block55296 := checked 55296 1024 (by decide +kernel)
private def block56320 := checked 56320 1024 (by decide +kernel)
private def block57344 := checked 57344 1024 (by decide +kernel)
private def block58368 := checked 58368 1024 (by decide +kernel)
private def block59392 := checked 59392 1024 (by decide +kernel)
private def block60416 := checked 60416 1024 (by decide +kernel)
private def block61440 := checked 61440 1024 (by decide +kernel)
private def block62464 := checked 62464 1024 (by decide +kernel)
private def block63488 := checked 63488 1024 (by decide +kernel)
private def block64512 := checked 64512 1024 (by decide +kernel)
private def block65536 := checked 65536 1024 (by decide +kernel)
private def block66560 := checked 66560 1024 (by decide +kernel)
private def block67584 := checked 67584 1024 (by decide +kernel)
private def block68608 := checked 68608 1024 (by decide +kernel)
private def block69632 := checked 69632 1024 (by decide +kernel)
private def block70656 := checked 70656 1024 (by decide +kernel)
private def block71680 := checked 71680 1024 (by decide +kernel)
private def block72704 := checked 72704 1024 (by decide +kernel)
private def block73728 := checked 73728 1024 (by decide +kernel)
private def block74752 := checked 74752 1024 (by decide +kernel)
private def block75776 := checked 75776 1024 (by decide +kernel)
private def block76800 := checked 76800 1024 (by decide +kernel)
private def block77824 := checked 77824 1024 (by decide +kernel)
private def block78848 := checked 78848 1024 (by decide +kernel)
private def block79872 := checked 79872 1024 (by decide +kernel)
private def block80896 := checked 80896 1024 (by decide +kernel)
private def block81920 := checked 81920 1024 (by decide +kernel)
private def block82944 := checked 82944 1024 (by decide +kernel)
private def block83968 := checked 83968 1024 (by decide +kernel)
private def block84992 := checked 84992 1024 (by decide +kernel)
private def block86016 := checked 86016 1024 (by decide +kernel)
private def block87040 := checked 87040 1024 (by decide +kernel)
private def block88064 := checked 88064 1024 (by decide +kernel)
private def block89088 := checked 89088 1024 (by decide +kernel)
private def block90112 := checked 90112 1024 (by decide +kernel)
private def block91136 := checked 91136 1024 (by decide +kernel)
private def block92160 := checked 92160 1024 (by decide +kernel)
private def block93184 := checked 93184 1024 (by decide +kernel)
private def block94208 := checked 94208 1024 (by decide +kernel)
private def block95232 := checked 95232 1024 (by decide +kernel)
private def block96256 := checked 96256 1024 (by decide +kernel)
private def block97280 := checked 97280 1024 (by decide +kernel)
private def block98304 := checked 98304 1024 (by decide +kernel)
private def block99328 := checked 99328 1024 (by decide +kernel)
private def block100352 := checked 100352 1024 (by decide +kernel)
private def block101376 := checked 101376 1024 (by decide +kernel)
private def block102400 := checked 102400 1024 (by decide +kernel)
private def block103424 := checked 103424 1024 (by decide +kernel)
private def block104448 := checked 104448 1024 (by decide +kernel)
private def block105472 := checked 105472 1024 (by decide +kernel)
private def block106496 := checked 106496 1024 (by decide +kernel)
private def block107520 := checked 107520 1024 (by decide +kernel)
private def block108544 := checked 108544 1024 (by decide +kernel)
private def block109568 := checked 109568 1024 (by decide +kernel)
private def block110592 := checked 110592 1024 (by decide +kernel)
private def block111616 := checked 111616 1024 (by decide +kernel)
private def block112640 := checked 112640 1024 (by decide +kernel)
private def block113664 := checked 113664 1024 (by decide +kernel)
private def block114688 := checked 114688 1024 (by decide +kernel)
private def block115712 := checked 115712 1024 (by decide +kernel)
private def block116736 := checked 116736 1024 (by decide +kernel)
private def block117760 := checked 117760 1024 (by decide +kernel)
private def block118784 := checked 118784 1024 (by decide +kernel)
private def block119808 := checked 119808 1024 (by decide +kernel)
private def block120832 := checked 120832 1024 (by decide +kernel)
private def block121856 := checked 121856 1024 (by decide +kernel)
private def block122880 := checked 122880 1024 (by decide +kernel)
private def block123904 := checked 123904 1024 (by decide +kernel)
private def block124928 := checked 124928 1024 (by decide +kernel)
private def block125952 := checked 125952 1024 (by decide +kernel)
private def block126976 := checked 126976 1024 (by decide +kernel)
private def block128000 := checked 128000 1024 (by decide +kernel)
private def block129024 := checked 129024 1024 (by decide +kernel)
private def block130048 := checked 130048 1024 (by decide +kernel)
private def block131072 := checked 131072 1024 (by decide +kernel)
private def block132096 := checked 132096 1024 (by decide +kernel)
private def block133120 := checked 133120 1024 (by decide +kernel)
private def block134144 := checked 134144 1024 (by decide +kernel)
private def block135168 := checked 135168 1024 (by decide +kernel)
private def block136192 := checked 136192 1024 (by decide +kernel)
private def block137216 := checked 137216 1024 (by decide +kernel)
private def block138240 := checked 138240 1024 (by decide +kernel)
private def block139264 := checked 139264 1024 (by decide +kernel)
private def block140288 := checked 140288 1024 (by decide +kernel)
private def block141312 := checked 141312 1024 (by decide +kernel)
private def block142336 := checked 142336 1024 (by decide +kernel)
private def block143360 := checked 143360 1024 (by decide +kernel)
private def block144384 := checked 144384 1024 (by decide +kernel)
private def block145408 := checked 145408 1024 (by decide +kernel)
private def block146432 := checked 146432 1024 (by decide +kernel)
private def block147456 := checked 147456 1024 (by decide +kernel)
private def block148480 := checked 148480 1024 (by decide +kernel)
private def block149504 := checked 149504 1024 (by decide +kernel)
private def block150528 := checked 150528 1024 (by decide +kernel)
private def block151552 := checked 151552 1024 (by decide +kernel)
private def block152576 := checked 152576 1024 (by decide +kernel)
private def block153600 := checked 153600 1024 (by decide +kernel)
private def block154624 := checked 154624 1024 (by decide +kernel)
private def block155648 := checked 155648 1024 (by decide +kernel)
private def block156672 := checked 156672 1024 (by decide +kernel)
private def block157696 := checked 157696 1024 (by decide +kernel)
private def block158720 := checked 158720 1024 (by decide +kernel)
private def block159744 := checked 159744 1024 (by decide +kernel)
private def block160768 := checked 160768 1024 (by decide +kernel)
private def block161792 := checked 161792 1024 (by decide +kernel)
private def block162816 := checked 162816 561 (by decide +kernel)
private theorem span0 : RowSpan squareTest 0 16384 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block0.checked block1024.checked) (RowSpan.join block2048.checked block3072.checked)) (RowSpan.join (RowSpan.join block4096.checked block5120.checked) (RowSpan.join block6144.checked block7168.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block8192.checked block9216.checked) (RowSpan.join block10240.checked block11264.checked)) (RowSpan.join (RowSpan.join block12288.checked block13312.checked) (RowSpan.join block14336.checked block15360.checked))))

private theorem span16384 : RowSpan squareTest 16384 32768 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block16384.checked block17408.checked) (RowSpan.join block18432.checked block19456.checked)) (RowSpan.join (RowSpan.join block20480.checked block21504.checked) (RowSpan.join block22528.checked block23552.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block24576.checked block25600.checked) (RowSpan.join block26624.checked block27648.checked)) (RowSpan.join (RowSpan.join block28672.checked block29696.checked) (RowSpan.join block30720.checked block31744.checked))))

private theorem span32768 : RowSpan squareTest 32768 49152 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block32768.checked block33792.checked) (RowSpan.join block34816.checked block35840.checked)) (RowSpan.join (RowSpan.join block36864.checked block37888.checked) (RowSpan.join block38912.checked block39936.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block40960.checked block41984.checked) (RowSpan.join block43008.checked block44032.checked)) (RowSpan.join (RowSpan.join block45056.checked block46080.checked) (RowSpan.join block47104.checked block48128.checked))))

private theorem span49152 : RowSpan squareTest 49152 65536 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block49152.checked block50176.checked) (RowSpan.join block51200.checked block52224.checked)) (RowSpan.join (RowSpan.join block53248.checked block54272.checked) (RowSpan.join block55296.checked block56320.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block57344.checked block58368.checked) (RowSpan.join block59392.checked block60416.checked)) (RowSpan.join (RowSpan.join block61440.checked block62464.checked) (RowSpan.join block63488.checked block64512.checked))))

private theorem span65536 : RowSpan squareTest 65536 81920 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block65536.checked block66560.checked) (RowSpan.join block67584.checked block68608.checked)) (RowSpan.join (RowSpan.join block69632.checked block70656.checked) (RowSpan.join block71680.checked block72704.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block73728.checked block74752.checked) (RowSpan.join block75776.checked block76800.checked)) (RowSpan.join (RowSpan.join block77824.checked block78848.checked) (RowSpan.join block79872.checked block80896.checked))))

private theorem span81920 : RowSpan squareTest 81920 98304 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block81920.checked block82944.checked) (RowSpan.join block83968.checked block84992.checked)) (RowSpan.join (RowSpan.join block86016.checked block87040.checked) (RowSpan.join block88064.checked block89088.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block90112.checked block91136.checked) (RowSpan.join block92160.checked block93184.checked)) (RowSpan.join (RowSpan.join block94208.checked block95232.checked) (RowSpan.join block96256.checked block97280.checked))))

private theorem span98304 : RowSpan squareTest 98304 114688 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block98304.checked block99328.checked) (RowSpan.join block100352.checked block101376.checked)) (RowSpan.join (RowSpan.join block102400.checked block103424.checked) (RowSpan.join block104448.checked block105472.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block106496.checked block107520.checked) (RowSpan.join block108544.checked block109568.checked)) (RowSpan.join (RowSpan.join block110592.checked block111616.checked) (RowSpan.join block112640.checked block113664.checked))))

private theorem span114688 : RowSpan squareTest 114688 131072 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block114688.checked block115712.checked) (RowSpan.join block116736.checked block117760.checked)) (RowSpan.join (RowSpan.join block118784.checked block119808.checked) (RowSpan.join block120832.checked block121856.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block122880.checked block123904.checked) (RowSpan.join block124928.checked block125952.checked)) (RowSpan.join (RowSpan.join block126976.checked block128000.checked) (RowSpan.join block129024.checked block130048.checked))))

private theorem span131072 : RowSpan squareTest 131072 147456 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block131072.checked block132096.checked) (RowSpan.join block133120.checked block134144.checked)) (RowSpan.join (RowSpan.join block135168.checked block136192.checked) (RowSpan.join block137216.checked block138240.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block139264.checked block140288.checked) (RowSpan.join block141312.checked block142336.checked)) (RowSpan.join (RowSpan.join block143360.checked block144384.checked) (RowSpan.join block145408.checked block146432.checked))))

private theorem span147456 : RowSpan squareTest 147456 163377 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join block147456.checked block148480.checked) (RowSpan.join block149504.checked block150528.checked)) (RowSpan.join (RowSpan.join block151552.checked block152576.checked) (RowSpan.join block153600.checked block154624.checked))) (RowSpan.join (RowSpan.join (RowSpan.join block155648.checked block156672.checked) (RowSpan.join block157696.checked block158720.checked)) (RowSpan.join (RowSpan.join block159744.checked block160768.checked) (RowSpan.join block161792.checked block162816.checked))))

/-- Divisor-count growth is ruled out at every candidate in this branch. -/
theorem square_checked : RowSpan squareTest 0 163377 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join span0 span16384) (RowSpan.join span32768 span49152)) (RowSpan.join (RowSpan.join span65536 span81920) (RowSpan.join span98304 span114688))) (RowSpan.join span131072 span147456))

end A340230.CompositeRuns
end

/- TenStart -/
section
namespace A340230.TenStart

/-- Product of the primes up to the fourth root of the search bound. -/
def mask : ℕ := 0x654da4a2f879188de7122a1e61086e339efc568c635a55b71d3bc930668a8087a6fe6f4f6b6ba8f4f02fb38c7111f152fe500d8629885e94defdc75a0ee2a0505b3e01bcfb442dc4bac7961a3e9e8616ed63680cc767f175599934e434824663c81fcf168c54348f0f695eb4620e8ed6306caf12244e

private def covered (p : ℕ) : Bool := !PrimeFilter.possiblePrime p ||
  (mask % p == 0 && mask % (p^2) != 0)

private theorem block0 : PrimePower.RowSpan covered 0 85 :=
  PrimePower.rowBlock_sound covered 85 0 (by decide +kernel)

private theorem block85 : PrimePower.RowSpan covered 85 170 :=
  PrimePower.rowBlock_sound covered 85 85 (by decide +kernel)

private theorem block170 : PrimePower.RowSpan covered 170 255 :=
  PrimePower.rowBlock_sound covered 85 170 (by decide +kernel)

private theorem block255 : PrimePower.RowSpan covered 255 340 :=
  PrimePower.rowBlock_sound covered 85 255 (by decide +kernel)

private theorem block340 : PrimePower.RowSpan covered 340 425 :=
  PrimePower.rowBlock_sound covered 85 340 (by decide +kernel)

private theorem block425 : PrimePower.RowSpan covered 425 510 :=
  PrimePower.rowBlock_sound covered 85 425 (by decide +kernel)

private theorem block510 : PrimePower.RowSpan covered 510 595 :=
  PrimePower.rowBlock_sound covered 85 510 (by decide +kernel)

private theorem block595 : PrimePower.RowSpan covered 595 680 :=
  PrimePower.rowBlock_sound covered 85 595 (by decide +kernel)

private theorem cover : PrimePower.RowSpan covered 0 680 :=
  (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join block0 block85) (PrimePower.RowSpan.join block170 block255)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join block340 block425) (PrimePower.RowSpan.join block510 block595)))

def fourthFree (n : ℕ) : Bool := mask^3 % n.gcd (mask^4) == 0

private theorem fails_fourthFree {n : ℕ} (hn : n ≠ 0) (hB : n ≤ 213536830506)
    (ht : 5 ∣ n.divisors.card) : fourthFree n = false := by
  have chain := divisorChain_of_pos n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p,hp,hd⟩ := DivisorChain.forced_power (by decide : Nat.Prime 5) chain ht
  change p^4 ∣ n at hd
  have small : p ≤ 679 := by
    by_contra! large
    have h := (Nat.pow_le_pow_left (by omega : 680 ≤ p) 4).trans ((Nat.le_of_dvd (by omega) hd).trans hB)
    norm_num at h
  have hc := cover p (by omega) (by omega)
  have halves : mask % p = 0 ∧ mask % (p^2) ≠ 0 := by
    simpa [covered,PrimeFilter.possiblePrime_prime p hp] using hc
  have hpm := Nat.dvd_of_mod_eq_zero halves.1
  have hnot : ¬ p^2 ∣ mask := fun hh => halves.2 (Nat.mod_eq_zero_of_dvd hh)
  have hnmask : mask ≠ 0 := by decide
  have hc : p^4 ∣ n.gcd (mask^4) := Nat.dvd_gcd hd (pow_dvd_pow_of_dvd hpm 4)
  by_contra! h
  have hz : mask^3 % n.gcd (mask^4) = 0 := by simpa [fourthFree] using h
  have h4 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hnmask)).mp
    (hc.trans (Nat.dvd_of_mod_eq_zero hz))
  have h1 : ¬ 2 ≤ mask.factorization p := fun h => hnot ((hp.pow_dvd_iff_le_factorization hnmask).mpr h)
  simp [Nat.factorization_pow, Finsupp.smul_apply] at h4
  omega

def reject (q : ℕ) : Bool := fourthFree (q-6) || fourthFree (q-5)

theorem reject_sound {m : ℕ} (hm : 0 < m) (hB : m+6 ≤ 213536830506)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*10) : reject (m+6) = false := by
  have h0 : 5 ∣ m.divisors.card := by simpa using (h 0 (by decide) ▸ (by decide : 5 ∣ 2^0*10))
  have h1 : 5 ∣ (m+1).divisors.card := by rw [h 1 (by decide)]; decide
  have a := fails_fourthFree (by omega : m ≠ 0) (by omega) h0
  have b := fails_fourthFree (by omega : m+1 ≠ 0) (by omega) h1
  simp [reject,a,b,show m+6-5 = m+1 by omega]

def residues (base e : ℕ) : List ℕ :=
  (List.range 8).filter fun r => (base%8 * (r^e%8))%8 == 3

theorem mem_residues {base p e : ℕ} (h : (base*p^e)%8 = 3) : p%8 ∈ residues base e := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  rw [Nat.mul_mod, Nat.pow_mod] at h
  simpa using h

def search : Bool := ExactEnumeration.verify 213536830506 8 PrimeFilter.possiblePrime reject
  ExactEnumeration.divisorChoices residues 10 640 3 1

theorem exclude_of_search (checked : search = true) {m : ℕ} (hm : 0 < m)
    (hB : m < 213536830501) (h : ∀ i < 7, (m+i).divisors.card = 2^i*10) : False := by
  have res : m%8 = 5 := by
    by_contra hn
    have hh := AnchorClasses.three_dvd_tau_start hn h
    omega
  have even : ¬2 ∣ m+6 := by omega
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ m+6) : 3 ≤ p := by
    have := hp.two_le
    by_contra! lt
    have : p = 2 := by omega
    exact even (this ▸ hd)
  have t : (m+6).divisors.card = 640 := by simpa using h 6 (by decide)
  have chain := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [t] at chain
  have reject_ok := ExactEnumeration.verify_sound 213536830506 8 3 PrimeFilter.possiblePrime reject
    ExactEnumeration.divisorChoices residues (fun q => q%8 = 3) ExactEnumeration.mem_divisorChoices
    (fun _ _ _ _ _ _ hh => mem_residues hh) 10 3 640 (m+6) 1 (by decide) (by decide)
    (fun p hp _ => PrimeFilter.possiblePrime_prime p hp) chain (by simpa using (show m+6 ≤ 213536830506 by omega))
    (by simpa using (show (m+6)%8 = 3 by omega)) checked
  simp [reject_sound hm (by omega) h] at reject_ok

end A340230.TenStart
end

/- ExactChecks -/
section
namespace A340230.ExactEnumeration

private theorem inspect_mono (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (f g : ℕ → ℕ → ℕ → Bool)
    (fg : ∀ t l b, f t l b = true → g t l b = true) (t l b d : ℕ)
    (h : inspect bound modulus primes reject residues f t l b d = true) :
    inspect bound modulus primes reject residues g t l b d = true := by
  by_cases ht : t/d = 1
  · simpa only [inspect,if_pos ht] using h
  · simp only [inspect,if_neg ht] at h ⊢
    apply PrimePower.scan_mono _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (fg _ _ _)

/-- Reuse previously certified subtrees of the exact divisor-count enumeration. -/
def verifyWith (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, base => known 0 t lo base || (decide (t = 1) && reject base)
  | depth+1, t, lo, base => known (depth+1) t lo base ||
    (if t = 1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verifyWith bound modulus primes reject choices residues known depth) t lo base d)

theorem verifyWith_sound (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t l b, known d t l b = true → verify bound modulus primes reject choices residues d t l b = true)
    (d t l b : ℕ) (h : verifyWith bound modulus primes reject choices residues known d t l b = true) :
    verify bound modulus primes reject choices residues d t l b = true := by
  induction d generalizing t l b with
  | zero =>
    simp only [verifyWith,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [verifyWith,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases ht : t = 1
    · simpa only [verify,if_pos ht] using (show reject b = true by simpa only [if_pos ht] using h)
    · simp only [verify,if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      exact inspect_mono _ _ _ _ _ _ _ ih _ _ _ _ (h e he)

end A340230.ExactEnumeration
end

/- TenCertificate -/
section
namespace A340230.TenCertificate
open A340230.TenStart A340230.ExactEnumeration A340230.PrimePower

private def pack0 : Array ℕ := #[0xa019409, 0xe021409, 0x1e018a08, 0x2a020a08, 0x42030a08, 0xfa018a09, 0x17a020508, 0x252030508, 0x2ae020a09, 0x2ee018508, 0x4e2018809, 0x6f6030408, 0x762020287, 0x80a020508, 0x83a038408, 0xac2048408, 0xb9a030287, 0xdb6038287, 0x1116010509, 0x12c2020809, 0x1a5e018288, 0x2922038207, 0x35ca048207, 0x3846020408, 0x3996038207, 0x3c1e050207, 0x485a020288, 0x4b4e048207, 0x542a050207, 0x99c6010409, 0xa122030207, 0xbe6e038207]
private def pack1 : Array ℕ := #[0xd90e020208, 0xf906048207, 0x169c2020147, 0x1a4d2050106, 0x1fa76020208, 0x1fd6a060106, 0x24fae048106, 0x2824e078106, 0x2954a050106, 0x2ae9a080106, 0x32082060106, 0x33c5a048106, 0x34a46030208, 0x39dce050106, 0x3f156078106, 0x40452038107, 0x460b6060106, 0x53502038106, 0x540ba048107, 0x5deee050107, 0x6b1de038107, 0x6cf2a048106, 0x7270e018288, 0x79c3e050106, 0x8c136048107, 0x9c8e2050107, 0x10735e030107, 0x13a06a020107, 0x1707ea030107, 0x19de62060085, 0x1b2772038107, 0x1b995a078085]
private def pack2 : Array ℕ := #[0x1d809e080085, 0x209df6078085, 0x2194c2050085, 0x21d40a060085, 0x22ddd2080085, 0x23366a098085, 0x260406038107, 0x2704f20a8085, 0x28a69a060085, 0x28ec360b0085, 0x291882050086, 0x299d66098085, 0x2a1092048085, 0x2aa72e078085, 0x2d983a080085, 0x2e1d1e0a8085, 0x2f0376050085, 0x305cfa0b0085, 0x31bf5a060086, 0x33415e078085, 0x366b5e098085, 0x36ca4a080085, 0x38e93e060085, 0x394716038085, 0x39c7fe048086, 0x3c4d760a8085, 0x3c51ae030107, 0x3d487a048086, 0x3eb99e078086, 0x405f7e018148, 0x40943a050086, 0x41650e098085]
private def pack3 : Array ℕ := #[0x430d0a080086, 0x447e2e050086, 0x47c1ea078085, 0x4811a6048086, 0x49a48a038086, 0x4ae6ce048085, 0x4c2912030107, 0x4cb4ce080085, 0x4e2cb2060086, 0x508c32050086, 0x52e996060086, 0x53b6aa050085, 0x604d52048086, 0x61814a060086, 0x629166078086, 0x655662060085, 0x688ab2078086, 0x695da2080086, 0x6ba1b6050086, 0x6ccf5a030086, 0x732792030086, 0x7af0ee078086, 0x7fc5f6078085, 0x8097f6038086, 0x824a7e060086, 0xa8292e048086, 0xb0a3ba020087, 0xbbf1ca050086, 0xbe141e038086, 0xc11e7a018108, 0x12ab1e6038086, 0x166c992078044]
private def pack4 : Array ℕ := #[0x1741c6e060044, 0x17f8806080044, 0x19b442e030087, 0x19fe38a060044, 0x1a22c42038086, 0x1a90f46048086, 0x1b7c482060044, 0x1c40d96050045, 0x1c9c362098044, 0x1d52efa078044, 0x1de021e048045, 0x1eb8146060044, 0x1f58a7e080044, 0x1fb404a0a8044, 0x2037fc6038045, 0x20c61ae078044, 0x213febe0b0044, 0x2151f7e030086, 0x2163e9a050045, 0x22338de060045, 0x22a7d56078044, 0x2308bba080044, 0x23ae0e2050044, 0x2457ba60c0044, 0x250baf2080044, 0x2569d0a098044, 0x25e3a1a038045, 0x26bb942078044, 0x27ac716078044, 0x282bcbe060044, 0x286b792060045, 0x28fb7020d8044]
private def pack5 : Array ℕ := #[0x2967696080044, 0x29754120a8044, 0x29d09de098044, 0x2a21d3e048045, 0x2a68e32080044, 0x2a6da22038087, 0x2ad71a2030087, 0x2b1f9ca078045, 0x2b3103a060044, 0x2b7af960b0044, 0x2baa0a2050045, 0x2c373c6098044, 0x2d9f25e0f0044, 0x2e18f6e080045, 0x2e55df60a8044, 0x2ef27e6048045, 0x2f16bfa050045, 0x2f2b0d20f8044, 0x2f8669e0c0044, 0x30988020b0044, 0x30feefe0a8044, 0x316ae92098044, 0x318c222048045, 0x31cae32048045, 0x329e386098044, 0x32a686a078044, 0x32f6d06078045, 0x3362c9a0b0044, 0x33cec2e110044, 0x34786f2050045, 0x34db4fa060045, 0x351dc1a0c0044]
private def pack6 : Array ℕ := #[0x359792a0d8044, 0x3624c4e080044, 0x367573e078044, 0x367a982080045, 0x36c293a0a8044, 0x36e6916120044, 0x36ffe52038086, 0x370505a098045, 0x3760626050045, 0x37a6856050045, 0x38171be0a8044, 0x382a7d20c0044, 0x387278a128044, 0x3900972060045, 0x396e68e0b0044, 0x3a36eea080044, 0x3a8e56e048045, 0x3ad38da0b0044, 0x3ba8bb60f0044, 0x3be5a3e0d8044, 0x3cf7ba20a8045, 0x3dae73a0f8044, 0x3ec61360c0044, 0x3f560a60d8044, 0x3f8450a060045, 0x3ff11460b0045, 0x404c7120c0044, 0x409f7fa098044, 0x4105ef6098045, 0x4171e8a050045, 0x42a537e078045, 0x42ad8620f0044]
private def pack7 : Array ℕ := #[0x4308e2e060045, 0x435dc9e060045, 0x43bf9c6110044, 0x44f026e0f8044, 0x457b5ee098044, 0x45e3c8e0c0045, 0x468197a0f0044, 0x46c99320d8044, 0x473ddaa080045, 0x479bfc20a8044, 0x47df5a6078045, 0x480d7ee0a8045, 0x4881c660d8044, 0x48dd232030046, 0x48e57160f8044, 0x4b1a3a60b0044, 0x4b9146a0b0045, 0x4cd4462080045, 0x4cfe5460a8044, 0x4ecd12e0f0044, 0x4ecfd7a0d8045, 0x4f390c2060045, 0x501622e078045, 0x50b71ba0f0044, 0x50bfcf20b0044, 0x5178e820f8044, 0x5216b6e0c0044, 0x5298d620c0045, 0x5485a3a078045, 0x54f0b0a078045, 0x5507c2e098045, 0x559c13a080045]
private def pack8 : Array ℕ := #[0x561c9de038046, 0x57bbe660f0045, 0x5842c4a0c0044, 0x5a59e3e080045, 0x5acc52e080045, 0x5bb3096098045, 0x5c9171a0d8044, 0x5d242d60d8045, 0x5e390860a8045, 0x62d1ab20b0045, 0x638734e0d8044, 0x63e3c16078045, 0x659ce0e0a8045, 0x662de5e098045, 0x6a91cca0b0045, 0x6ac7532080045, 0x6bd6a4a098045, 0x6c02f0a0c0045, 0x6c5f39a098045, 0x709b936048046, 0x7139c760a8045, 0x747ba420c0045, 0x76bfb820b0045, 0x777f2520a8045, 0x78167e20a8045, 0x7d536560b0045, 0x7ddb0e2050046, 0x7df22060b0045, 0x7f72086098045, 0x81cb99a0c0045, 0x82add4a038045, 0x8d392be0a8045]
private def pack9 : Array ℕ := #[0x941cbda0b0045, 0x985a03a060046, 0xb3edd42030046, 0xc01873e078046, 0xcd57eea080046, 0xf9c262e050023, 0x1243a802048045, 0x128ff6ee038046, 0x12be1b6e030046, 0x12e57196060023, 0x148a174a048024, 0x151e8e02060023, 0x1595c68e048045, 0x160a92f2030046, 0x16f4b09e050024, 0x17d362b2078023, 0x19780866080023, 0x197fa576050045, 0x1aa0f5d6078023, 0x1b9e1c2a060023, 0x1bc9e346060024, 0x1c771872080023, 0x1d2b5f76038046, 0x1e04e6f6050024, 0x1e227dba050045, 0x1e65f982098023, 0x1eeff0e2038046, 0x203c1c1e078023, 0x20a395a6060023, 0x21af44ea0a8023, 0x21eb5c96048045, 0x21f98046098023]
private def pack10 : Array ℕ := #[0x2275388a080023, 0x22d27c8e078023, 0x2309af42078024, 0x2353ea9e0b0023, 0x2456c6be060024, 0x2461d9be038046, 0x2539475a080023, 0x25744896080024, 0x25a5c57e0a8023, 0x25cfed86038045, 0x269d36060c0023, 0x277be81a0b0023, 0x29208dce098023, 0x29274d62078023, 0x2b282d520c0023, 0x2b8b27220d8023, 0x2bfddff6080023, 0x2c6da7be098023, 0x2cb41492098024, 0x2d92c6a60a8023, 0x2dd1966a078024, 0x2fcbe3120b0023, 0x3079183e0f0023, 0x309d9f1a038046, 0x30aa95260d8023, 0x30fa864e080024, 0x313b3d560a8023, 0x3189473a0a8024, 0x321dbdf20f8023, 0x336e018a030046, 0x33a208220b0023, 0x33f3e08e0b0024]
private def pack11 : Array ℕ := #[0x343e1bea0c0023, 0x348197b2098023, 0x362cfcfa0f0023, 0x370baf0e110023, 0x38031f960f8023, 0x386f9dba0c0023, 0x38c913360c0024, 0x3a2ebcda0a8023, 0x3a54fa76120023, 0x3a7555fa098024, 0x3ae9712e0d8023, 0x3bf9a02a128023, 0x3d054f6e0b0023, 0x3d85876a110023, 0x3fa3fe1e0d8023, 0x4008df320d8024, 0x40c735c20a8024, 0x40e79146140023, 0x4131cca2120023, 0x4194c6720f0023, 0x42b274960c0023, 0x4307ef3e128023, 0x43cde2de0f8023, 0x43f025a60b0024, 0x4430dcae150023, 0x46d85e820f0023, 0x4748ab2e0f0024, 0x488a5712140023, 0x491ecdca168023, 0x493f294e0f8023, 0x49b344820f8024, 0x4a42056e0c0024]
private def pack12 : Array ℕ := #[0x4a793822110023, 0x4b362c520d8023, 0x4c369c4a150023, 0x4eeb70fa120023, 0x4fb1649a188023, 0x507389b2110023, 0x50f3107e110024, 0x51248d66128023, 0x51b9041e168023, 0x52fab002198023, 0x53b9e40e0f0023, 0x53bcd51a0d8024, 0x549f55b61a0023, 0x55411f4a120023, 0x55c84326120024, 0x569076a20f8023, 0x57a7ea16128023, 0x57cfe2aa140023, 0x57e8a11e1b0023, 0x5832dc7a128024, 0x59118e8e188023, 0x598d46d21b8023, 0x5c421b82150023, 0x5cbdd3c6198023, 0x5cd6923a1c8023, 0x5d37a4c60f0024, 0x5e93f6621a0023, 0x5edc4a7a140023, 0x5f142e5e110023, 0x5f72a876140024, 0x606094aa0f8024, 0x62403b9a1b0023]
private def pack13 : Array ℕ := #[0x62ed70c6168023, 0x63a9e012150023, 0x64165e361b8023, 0x6447db1e150024, 0x64c15386120023, 0x6797e61a128023, 0x67c2a36e1c8023, 0x68571a26200023, 0x69db6456110024, 0x6ade4076168023, 0x6b87a71a168024, 0x6ba0658e210023, 0x6bd1e276188023, 0x701b9dd6140023, 0x702d441e120024, 0x70441b4e198023, 0x708e56aa228023, 0x7232fc5e230023, 0x727d37ba1a0023, 0x73563402128024, 0x74796ba6188023, 0x749d95b2200023, 0x75320c6a188024, 0x75c8c2fe150023, 0x76ef70921b0023, 0x7849daea210023, 0x79288cfe1b8023, 0x7947013e198023, 0x7a073f12198024, 0x7a6a38e2258023, 0x7badcc0a1a0023, 0x7c0ede96260023]
private def pack14 : Array ℕ := #[0x7c71d8661a0024, 0x7cd103ae140024, 0x7d9ac5d61c8023, 0x7dcc42be228023, 0x7e4c7aba168023, 0x7fa2655a230023, 0x807b61a21b0023, 0x80fccfb2278023, 0x81470b0e1b0024, 0x82e22c6e1b8023, 0x8322e376150024, 0x83b1a4621b8024, 0x85eac0ce290023, 0x87afc2061c8023, 0x8886d70a1c8024, 0x89a6c50a188023, 0x8aa73502260023, 0x8c9db322168024, 0x8d2a8cca200023, 0x8f53ea32198023, 0x919cc5a2210023, 0x922a7cc61a0023, 0x97d7a1ee1b0023, 0x994172b2188024, 0x99710856200024, 0x9aae34821b8023, 0x9e463afe210024, 0x9f93527a198024, 0xa05b59aa1c8023, 0xa2bc425e1a0024, 0xa90e22261b0024, 0xac37120a1b8024]
private def pack15 : Array ℕ := #[0xb288f1d21c8024, 0xcc2f9c3a038025, 0xed6f881a048024, 0x14b7b66fe050024, 0x1544f59b6038025, 0x190345b2a038025, 0x1b179fcd6050024, 0x1c89b6832048025, 0x2004a595a050024, 0x21ba063de048025, 0x2270859a2030026, 0x2f15e472a050025]
def row (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 8 then (if j < 4 then (if j < 2 then (if j < 1 then pack0 else pack1) else (if j < 3 then pack2 else pack3)) else (if j < 6 then (if j < 5 then pack4 else pack5) else (if j < 7 then pack6 else pack7))) else (if j < 12 then (if j < 10 then (if j < 9 then pack8 else pack9) else (if j < 11 then pack10 else pack11)) else (if j < 14 then (if j < 13 then pack12 else pack13) else (if j < 15 then pack14 else pack15)))))[i%32]?.getD 0
def index (b : ℕ) : ℕ :=
  (if b < 41988375 then (if b < 6158565 then (if b < 847665 then (if b < 20625 then (if b < 1377 then (if b < 297 then (if b < 21 then (if b < 7 then 0 else (if b < 15 then 1 else 2)) else (if b < 125 then (if b < 33 then 3 else 4) else (if b < 189 then 5 else 6))) else (if b < 891 then (if b < 375 then (if b < 343 then 7 else 8) else (if b < 625 then 9 else 10)) else (if b < 1029 then (if b < 945 then 11 else 12) else (if b < 1053 then 13 else 14)))) else (if b < 6885 then (if b < 2187 then (if b < 1485 then 15 else (if b < 1755 then 16 else 17)) else (if b < 3375 then (if b < 2401 then 18 else 19) else (if b < 5265 then 20 else 21))) else (if b < 9261 then (if b < 7371 then (if b < 7203 then 22 else 23) else (if b < 7695 then 24 else 25)) else (if b < 10773 then (if b < 9639 then 26 else 27) else (if b < 19683 then 28 else 29))))) else (if b < 118503 then (if b < 65205 then (if b < 31875 then (if b < 24375 then 30 else (if b < 27783 then 31 else 32)) else (if b < 53865 then (if b < 46305 then 33 else 34) else (if b < 64827 then 35 else 36))) else (if b < 87885 then (if b < 82215 then (if b < 75735 then 37 else 38) else (if b < 84645 then 39 else 40)) else (if b < 106029 then (if b < 102465 then 41 else 42) else (if b < 107811 then 43 else 44)))) else (if b < 223125 then (if b < 170625 then (if b < 131625 then (if b < 129195 then 45 else 46) else (if b < 143451 then 47 else 48)) else (if b < 192375 then (if b < 172125 then 49 else 50) else (if b < 219375 then 51 else 52))) else (if b < 320625 then (if b < 249375 then (if b < 234375 then 53 else 54) else (if b < 286875 then 55 else 56)) else (if b < 643125 then (if b < 539055 then 57 else 58) else (if b < 754677 then 59 else 60)))))) else (if b < 2055375 then (if b < 1378377 then (if b < 1142505 then (if b < 966735 then (if b < 889785 then 61 else (if b < 904365 then 62 else 63)) else (if b < 1100385 then (if b < 1068795 then 64 else 65) else (if b < 1108485 then 66 else 67))) else (if b < 1332045 then (if b < 1245699 then (if b < 1153845 then 68 else 69) else (if b < 1278585 then 70 else 71)) else (if b < 1346625 then (if b < 1340955 then 72 else 73) else (if b < 1363635 then 74 else 75)))) else (if b < 1783215 then (if b < 1540539 then (if b < 1494045 then (if b < 1397655 then 76 else 77) else (if b < 1511055 then 78 else 79)) else (if b < 1630125 then (if b < 1584765 then 80 else 81) else (if b < 1679535 then 82 else 83))) else (if b < 1893375 then (if b < 1864863 then (if b < 1795365 then 84 else 85) else (if b < 1876875 then 86 else 87)) else (if b < 1976535 then (if b < 1975995 then 88 else 89) else (if b < 2008125 then 90 else 91))))) else (if b < 2743125 then (if b < 2361555 then (if b < 2142855 then (if b < 2109375 then 92 else (if b < 2116125 then 93 else 94)) else (if b < 2244375 then (if b < 2197125 then 95 else 96) else (if b < 2351349 then 97 else 98))) else (if b < 2513511 then (if b < 2454375 then (if b < 2413125 then 99 else 100) else (if b < 2495625 then 101 else 102)) else (if b < 2639385 then (if b < 2561625 then 103 else 104) else (if b < 2716875 then 105 else 106)))) else (if b < 3565485 then (if b < 3320625 then (if b < 3195045 then (if b < 3155625 then 107 else 108) else (if b < 3229875 then 109 else 110)) else (if b < 3452625 then (if b < 3425625 then 111 else 112) else (if b < 3526875 then 113 else 114))) else (if b < 4213755 then (if b < 4028535 then (if b < 3773385 then 115 else 116) else (if b < 4186875 then 117 else 118)) else (if b < 5510295 then (if b < 4269375 then 119 else 120) else (if b < 5788125 then 121 else 122))))))) else (if b < 26538435 then (if b < 19615365 then (if b < 15663375 then (if b < 13476375 then (if b < 9787635 then (if b < 6228495 then 123 else (if b < 6328125 then 124 else 125)) else (if b < 12193335 then (if b < 11756745 then 126 else 127) else (if b < 12567555 then 128 else 129))) else (if b < 14410305 then (if b < 13702689 then (if b < 13627845 then 130 else 131) else (if b < 13928355 then 132 else 133)) else (if b < 14999985 then (if b < 14812875 then 134 else 135) else (if b < 15374205 then 136 else 137)))) else (if b < 17469375 then (if b < 16621605 then (if b < 16105635 then 138 else (if b < 16434495 then 139 else 140)) else (if b < 17182935 then (if b < 16891875 then 141 else 142) else (if b < 17432415 then 143 else 144))) else (if b < 18367965 then (if b < 17931375 then (if b < 17506125 then 145 else 146) else (if b < 18169515 then 147 else 148)) else (if b < 19054035 then (if b < 18706545 then 149 else 150) else (if b < 19422585 then 151 else 152))))) else (if b < 22644765 then (if b < 21707595 then (if b < 20800395 then (if b < 19864845 then 153 else (if b < 20307105 then 154 else 155)) else (if b < 21191625 then (if b < 21061215 then 156 else 157) else (if b < 21486465 then 158 else 159))) else (if b < 22234905 then (if b < 21923055 then (if b < 21735945 then 160 else 161) else (if b < 22089375 then 162 else 163)) else (if b < 22460625 then (if b < 22244625 then 164 else 165) else (if b < 22609125 then 166 else 167)))) else (if b < 24688125 then (if b < 23918895 then (if b < 22892625 then (if b < 22796235 then 168 else 169) else (if b < 23181795 then 170 else 171)) else (if b < 24293115 then (if b < 24168375 then 172 else 173) else (if b < 24613875 then 174 else 175))) else (if b < 25687935 then (if b < 24916815 then (if b < 24729705 then 176 else 177) else (if b < 25478145 then 178 else 179)) else (if b < 25977105 then (if b < 25909065 then 180 else 181) else (if b < 26105625 then 182 else 183)))))) else (if b < 33206355 then (if b < 28846125 then (if b < 27848205 then (if b < 26941005 then (if b < 26555445 then 184 else (if b < 26719875 then 185 else 186)) else (if b < 27509625 then (if b < 27162135 then 187 else 188) else (if b < 27712125 then 189 else 190))) else (if b < 28562625 then (if b < 28386855 then (if b < 28097685 then 191 else 192) else (if b < 28552095 then 193 else 194)) else (if b < 28783755 then (if b < 28710045 then 195 else 196) else (if b < 28835625 then 197 else 198)))) else (if b < 30521205 then (if b < 29447145 then (if b < 29176875 then (if b < 29033235 then 199 else 200) else (if b < 29407455 then 201 else 202)) else (if b < 29885625 then (if b < 29594565 then 203 else 204) else (if b < 30110535 then 205 else 206))) else (if b < 31403295 then (if b < 30841965 then (if b < 30700215 then 207 else 208) else (if b < 31278555 then 209 else 210)) else (if b < 32338845 then (if b < 31964625 then 211 else 212) else (if b < 32911515 then 213 else 214))))) else (if b < 36965565 then (if b < 34941375 then (if b < 33710985 then (if b < 33301125 then 215 else (if b < 33523875 then 216 else 217)) else (if b < 34090875 then (if b < 33881085 then 218 else 219) else (if b < 34312005 then 220 else 221))) else (if b < 35519715 then (if b < 35145495 then (if b < 34958385 then 222 else 223) else (if b < 35319375 then 224 else 225)) else (if b < 36428535 then (if b < 36143415 then 226 else 227) else (if b < 36642375 then 228 else 229)))) else (if b < 38218635 then (if b < 37681875 then (if b < 37351125 then (if b < 37112985 then 230 else 231) else (if b < 37543905 then 232 else 233)) else (if b < 38014515 then (if b < 37776375 then 234 else 235) else (if b < 38201625 then 236 else 237))) else (if b < 40366755 then (if b < 39619125 then (if b < 39375315 then 238 else 239) else (if b < 40280625 then 240 else 241)) else (if b < 41320125 then (if b < 41314455 then 242 else 243) else (if b < 41535585 then 244 else 245)))))))) else (if b < 544458915 then (if b < 231673365 then (if b < 59362875 then (if b < 48076875 then (if b < 44533125 then (if b < 42714945 then (if b < 42318045 then 246 else (if b < 42335865 then 247 else 248)) else (if b < 43304625 then (if b < 43038135 then 249 else 250) else (if b < 44313885 then 251 else 252))) else (if b < 45997875 then (if b < 44884125 then (if b < 44580375 then 253 else 254) else (if b < 45147375 then 255 else 256)) else (if b < 47370015 then (if b < 46274085 then 257 else 258) else (if b < 47604375 then 259 else 260)))) else (if b < 53274375 then (if b < 49399875 then (if b < 48532365 then 261 else (if b < 48832875 then 262 else 263)) else (if b < 52181415 then (if b < 51809625 then 264 else 265) else (if b < 52370955 then 266 else 267))) else (if b < 56538405 then (if b < 55873125 then (if b < 53571375 then 268 else 269) else (if b < 55982745 then 270 else 271)) else (if b < 56818125 then (if b < 56629125 then 272 else 273) else (if b < 59038875 then 274 else 275))))) else (if b < 100713375 then (if b < 66031875 then (if b < 62650665 then (if b < 61070625 then 276 else (if b < 62258625 then 277 else 278)) else (if b < 65706795 then (if b < 62960625 then 279 else 280) else (if b < 65984625 then 281 else 282))) else (if b < 74041695 then (if b < 68050125 then (if b < 66818115 then 283 else 284) else (if b < 68513445 then 285 else 286)) else (if b < 79876125 then (if b < 77653485 then 287 else 288) else (if b < 94334625 then 289 else 290)))) else (if b < 177161985 then (if b < 155712375 then (if b < 130945815 then (if b < 107659125 then 291 else 292) else (if b < 153211905 then 293 else 294)) else (if b < 158513355 then (if b < 157224375 then 295 else 296) else (if b < 172297125 then 297 else 298))) else (if b < 199864665 then (if b < 184895865 then (if b < 181068615 then 299 else 300) else (if b < 192567375 then 301 else 302)) else (if b < 213897915 then (if b < 213648435 then 303 else 304) else (if b < 223378155 then 305 else 306)))))) else (if b < 374999625 then (if b < 293918625 then (if b < 259520625 then (if b < 244690875 then (if b < 233107875 then 307 else (if b < 238783545 then 308 else 309)) else (if b < 252788445 then (if b < 251818875 then 310 else 311) else (if b < 254999745 then 312 else 313))) else (if b < 284536395 then (if b < 273795795 then (if b < 270405135 then 314 else 315) else (if b < 282567285 then 316 else 317)) else (if b < 289053765 then (if b < 284999715 then 318 else 319) else (if b < 292109895 then 320 else 321)))) else (if b < 323918595 then (if b < 312255405 then (if b < 304833375 then (if b < 296351055 then 322 else 323) else (if b < 305196255 then 324 else 325)) else (if b < 315810495 then (if b < 314188875 then 326 else 327) else (if b < 317191875 then 328 else 329))) else (if b < 362026665 then (if b < 344999655 then (if b < 331215885 then 330 else 331) else (if b < 345220785 then 332 else 333)) else (if b < 369029115 then (if b < 365269905 then 334 else 335) else (if b < 372691935 then 336 else 337))))) else (if b < 440454105 then (if b < 410862375 then (if b < 400945545 then (if b < 382296915 then 338 else (if b < 384355125 then 339 else 340)) else (if b < 407818125 then (if b < 406621215 then 341 else 342) else (if b < 408242835 then 343 else 344))) else (if b < 431423685 then (if b < 415540125 then (if b < 412982955 then 345 else 346) else (if b < 420404985 then 347 else 348)) else (if b < 435810375 then (if b < 433128465 then 349 else 350) else (if b < 438242805 then 351 else 352)))) else (if b < 490384125 then (if b < 473419485 then (if b < 461756295 then (if b < 454459005 then 353 else 354) else (if b < 469864395 then 355 else 356)) else (if b < 488070765 then (if b < 476350875 then 357 else 358) else (if b < 489323835 then 359 else 360))) else (if b < 516080565 then (if b < 503107605 then (if b < 494188695 then 361 else 362) else (if b < 511879095 then 363 else 364)) else (if b < 537161625 then (if b < 533856015 then 365 else 366) else (if b < 543398625 then 367 else 368))))))) else (if b < 941007375 then (if b < 726154065 then (if b < 624729105 then (if b < 572026455 then (if b < 559495755 then (if b < 546891345 then 369 else (if b < 550134585 then 370 else 371)) else (if b < 568783215 then (if b < 562296735 then 372 else 373) else (if b < 569905875 then 374 else 375))) else (if b < 613377765 then (if b < 597972375 then (if b < 594292545 then 376 else 377) else (if b < 608512905 then 378 else 379)) else (if b < 618242625 then (if b < 614438055 then 380 else 381) else (if b < 622920375 then 382 else 383)))) else (if b < 680674995 then (if b < 662026365 then (if b < 630920745 then 384 else (if b < 639323685 then 385 else 386)) else (if b < 674874585 then (if b < 668512845 then 387 else 388) else (if b < 679053375 then 389 else 390))) else (if b < 702442125 then (if b < 696080385 then (if b < 685539855 then 391 else 392) else (if b < 702345735 then 393 else 394)) else (if b < 715165605 then (if b < 709864155 then 395 else 396) else (if b < 719593875 then 397 else 398))))) else (if b < 808471125 then (if b < 773918145 then (if b < 737431695 then (if b < 735311115 then 399 else (if b < 736620885 then 400 else 401)) else (if b < 747161415 then (if b < 739864125 then 402 else 403) else (if b < 751215465 then 404 else 405))) else (if b < 793377585 then (if b < 778783005 then (if b < 777972195 then 406 else 407) else (if b < 781963875 then 408 else 409)) else (if b < 797579055 then (if b < 795747645 then 410 else 411) else (if b < 800674875 then 412 else 413)))) else (if b < 870404535 then (if b < 839593755 then (if b < 829864035 then (if b < 824188365 then 414 else 415) else (if b < 836038665 then 416 else 417)) else (if b < 845195715 then (if b < 841215375 then 418 else 419) else (if b < 869004045 then 420 else 421))) else (if b < 902026125 then (if b < 887992875 then (if b < 875269395 then 422 else 423) else (if b < 896475195 then 424 else 425)) else (if b < 904458555 then (if b < 902836935 then 426 else 427) else (if b < 940429035 then 428 else 429)))))) else (if b < 1138221315 then (if b < 1026890865 then (if b < 978242265 then (if b < 957972015 then (if b < 941755815 then 430 else (if b < 944188245 then 431 else 432)) else (if b < 967514625 then (if b < 960404445 then 433 else 434) else (if b < 977057235 then 435 else 436))) else (if b < 1009053045 then (if b < 988045695 then (if b < 983107125 then 437 else 438) else (if b < 997701705 then 439 else 440)) else (if b < 1017348255 then (if b < 1016350335 then 441 else 442) else (if b < 1023647625 then 443 else 444)))) else (if b < 1070674605 then (if b < 1047036375 then (if b < 1040674635 then (if b < 1037493765 then 445 else 446) else (if b < 1043917875 then 447 else 448)) else (if b < 1055269215 then (if b < 1053647595 then 449 else 450) else (if b < 1059470685 then 451 else 452))) else (if b < 1097930295 then (if b < 1082025945 then (if b < 1077784785 then 453 else 454) else (if b < 1084458375 then 455 else 456)) else (if b < 1104728625 then (if b < 1100050875 then 457 else 458) else (if b < 1123377255 then 459 else 460))))) else (if b < 1345170645 then (if b < 1221485265 then (if b < 1163106945 then (if b < 1145269125 then 461 else (if b < 1154704005 then 462 else 463)) else (if b < 1184188005 then (if b < 1179572625 then 464 else 465) else (if b < 1202320665 then 466 else 467))) else (if b < 1287160875 then (if b < 1273745655 then (if b < 1226128995 then 468 else 469) else (if b < 1285601625 then 470 else 471)) else (if b < 1327701375 then (if b < 1297553985 then 472 else 473) else (if b < 1338616125 then 474 else 475)))) else (if b < 2854726875 then (if b < 1497659625 then (if b < 1418137875 then (if b < 1365123375 then 476 else 477) else (if b < 1444645125 then 478 else 479)) else (if b < 1991754765 then (if b < 1712836125 then 480 else 481) else (if b < 2780672895 then 482 else 483))) else (if b < 4297403565 then (if b < 3636264555 then (if b < 3357158805 then 484 else 485) else (if b < 3830297625 then 486 else 487)) else (if b < 4622396625 then (if b < 4526715375 then 488 else 489) else (if b < 6319711125 then 490 else 491)))))))))
abbrev subtree := verify 213536830506 8 PrimeFilter.possiblePrime reject divisorChoices residues
def ok (i : ℕ) : Bool :=
  let x := row i
  subtree (x%16) (x/16%1024) (x/16384%2048) (x/33554432)
def known (d t lo b : ℕ) : Bool :=
  let i := index b
  let x := row i
  decide (i < 492) && x%16 == d && x/16%1024 == t && x/16384%2048 == lo && x/33554432 == b
theorem known_sound (h : RowSpan ok 0 492) (d t lo b : ℕ)
    (hit : known d t lo b = true) : subtree d t lo b = true := by
  simp only [known,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := hit
  simpa only [ok,hd,ht,hl,hb] using h (index b) (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert0 : RowCertificate ok 0 9 :=
  ⟨rowBlock_sound ok 9 0 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert1 : RowCertificate ok 9 18 :=
  ⟨rowBlock_sound ok 9 9 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert2 : RowCertificate ok 18 20 :=
  ⟨rowBlock_sound ok 2 18 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert3 : RowCertificate ok 20 21 :=
  ⟨rowBlock_sound ok 1 20 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert4 : RowCertificate ok 21 23 :=
  ⟨rowBlock_sound ok 2 21 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert5 : RowCertificate ok 23 29 :=
  ⟨rowBlock_sound ok 6 23 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert6 : RowCertificate ok 29 32 :=
  ⟨rowBlock_sound ok 3 29 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert7 : RowCertificate ok 32 35 :=
  ⟨rowBlock_sound ok 3 32 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert8 : RowCertificate ok 35 38 :=
  ⟨rowBlock_sound ok 3 35 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert9 : RowCertificate ok 38 40 :=
  ⟨rowBlock_sound ok 2 38 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert10 : RowCertificate ok 40 47 :=
  ⟨rowBlock_sound ok 7 40 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert11 : RowCertificate ok 47 49 :=
  ⟨rowBlock_sound ok 2 47 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert12 : RowCertificate ok 49 53 :=
  ⟨rowBlock_sound ok 4 49 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert13 : RowCertificate ok 53 61 :=
  ⟨rowBlock_sound ok 8 53 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert14 : RowCertificate ok 61 63 :=
  ⟨rowBlock_sound ok 2 61 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert15 : RowCertificate ok 63 65 :=
  ⟨rowBlock_sound ok 2 63 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert16 : RowCertificate ok 65 66 :=
  ⟨rowBlock_sound ok 1 65 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert17 : RowCertificate ok 66 67 :=
  ⟨rowBlock_sound ok 1 66 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert18 : RowCertificate ok 67 72 :=
  ⟨rowBlock_sound ok 5 67 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert19 : RowCertificate ok 72 74 :=
  ⟨rowBlock_sound ok 2 72 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert20 : RowCertificate ok 74 76 :=
  ⟨rowBlock_sound ok 2 74 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert21 : RowCertificate ok 76 77 :=
  ⟨rowBlock_sound ok 1 76 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert22 : RowCertificate ok 77 82 :=
  ⟨rowBlock_sound ok 5 77 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert23 : RowCertificate ok 82 87 :=
  ⟨rowBlock_sound ok 5 82 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert24 : RowCertificate ok 87 88 :=
  ⟨rowBlock_sound ok 1 87 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert25 : RowCertificate ok 88 91 :=
  ⟨rowBlock_sound ok 3 88 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert26 : RowCertificate ok 91 97 :=
  ⟨rowBlock_sound ok 6 91 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert27 : RowCertificate ok 97 100 :=
  ⟨rowBlock_sound ok 3 97 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert28 : RowCertificate ok 100 101 :=
  ⟨rowBlock_sound ok 1 100 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert29 : RowCertificate ok 101 108 :=
  ⟨rowBlock_sound ok 7 101 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert30 : RowCertificate ok 108 115 :=
  ⟨rowBlock_sound ok 7 108 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert31 : RowCertificate ok 115 116 :=
  ⟨rowBlock_sound ok 1 115 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert32 : RowCertificate ok 116 122 :=
  ⟨rowBlock_sound ok 6 116 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert33 : RowCertificate ok 122 127 :=
  ⟨rowBlock_sound ok 5 122 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert34 : RowCertificate ok 127 128 :=
  ⟨rowBlock_sound ok 1 127 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert35 : RowCertificate ok 128 129 :=
  ⟨rowBlock_sound ok 1 128 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert36 : RowCertificate ok 129 131 :=
  ⟨rowBlock_sound ok 2 129 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert37 : RowCertificate ok 131 134 :=
  ⟨rowBlock_sound ok 3 131 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert38 : RowCertificate ok 134 135 :=
  ⟨rowBlock_sound ok 1 134 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert39 : RowCertificate ok 135 136 :=
  ⟨rowBlock_sound ok 1 135 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert40 : RowCertificate ok 136 137 :=
  ⟨rowBlock_sound ok 1 136 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert41 : RowCertificate ok 137 138 :=
  ⟨rowBlock_sound ok 1 137 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert42 : RowCertificate ok 138 139 :=
  ⟨rowBlock_sound ok 1 138 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert43 : RowCertificate ok 139 140 :=
  ⟨rowBlock_sound ok 1 139 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert44 : RowCertificate ok 140 142 :=
  ⟨rowBlock_sound ok 2 140 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert45 : RowCertificate ok 142 143 :=
  ⟨rowBlock_sound ok 1 142 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert46 : RowCertificate ok 143 146 :=
  ⟨rowBlock_sound ok 3 143 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert47 : RowCertificate ok 146 147 :=
  ⟨rowBlock_sound ok 1 146 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert48 : RowCertificate ok 147 149 :=
  ⟨rowBlock_sound ok 2 147 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert49 : RowCertificate ok 149 151 :=
  ⟨rowBlock_sound ok 2 149 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert50 : RowCertificate ok 151 154 :=
  ⟨rowBlock_sound ok 3 151 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert51 : RowCertificate ok 154 155 :=
  ⟨rowBlock_sound ok 1 154 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert52 : RowCertificate ok 155 157 :=
  ⟨rowBlock_sound ok 2 155 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert53 : RowCertificate ok 157 160 :=
  ⟨rowBlock_sound ok 3 157 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert54 : RowCertificate ok 160 163 :=
  ⟨rowBlock_sound ok 3 160 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert55 : RowCertificate ok 163 167 :=
  ⟨rowBlock_sound ok 4 163 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert56 : RowCertificate ok 167 170 :=
  ⟨rowBlock_sound ok 3 167 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert57 : RowCertificate ok 170 173 :=
  ⟨rowBlock_sound ok 3 170 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert58 : RowCertificate ok 173 176 :=
  ⟨rowBlock_sound ok 3 173 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert59 : RowCertificate ok 176 181 :=
  ⟨rowBlock_sound ok 5 176 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert60 : RowCertificate ok 181 183 :=
  ⟨rowBlock_sound ok 2 181 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert61 : RowCertificate ok 183 186 :=
  ⟨rowBlock_sound ok 3 183 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert62 : RowCertificate ok 186 190 :=
  ⟨rowBlock_sound ok 4 186 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert63 : RowCertificate ok 190 195 :=
  ⟨rowBlock_sound ok 5 190 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert64 : RowCertificate ok 195 201 :=
  ⟨rowBlock_sound ok 6 195 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert65 : RowCertificate ok 201 207 :=
  ⟨rowBlock_sound ok 6 201 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert66 : RowCertificate ok 207 216 :=
  ⟨rowBlock_sound ok 9 207 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert67 : RowCertificate ok 216 222 :=
  ⟨rowBlock_sound ok 6 216 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert68 : RowCertificate ok 222 233 :=
  ⟨rowBlock_sound ok 11 222 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert69 : RowCertificate ok 233 242 :=
  ⟨rowBlock_sound ok 9 233 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert70 : RowCertificate ok 242 256 :=
  ⟨rowBlock_sound ok 14 242 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert71 : RowCertificate ok 256 274 :=
  ⟨rowBlock_sound ok 18 256 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert72 : RowCertificate ok 274 293 :=
  ⟨rowBlock_sound ok 19 274 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert73 : RowCertificate ok 293 299 :=
  ⟨rowBlock_sound ok 6 293 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert74 : RowCertificate ok 299 307 :=
  ⟨rowBlock_sound ok 8 299 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert75 : RowCertificate ok 307 316 :=
  ⟨rowBlock_sound ok 9 307 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert76 : RowCertificate ok 316 326 :=
  ⟨rowBlock_sound ok 10 316 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert77 : RowCertificate ok 326 336 :=
  ⟨rowBlock_sound ok 10 326 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert78 : RowCertificate ok 336 348 :=
  ⟨rowBlock_sound ok 12 336 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert79 : RowCertificate ok 348 362 :=
  ⟨rowBlock_sound ok 14 348 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert80 : RowCertificate ok 362 379 :=
  ⟨rowBlock_sound ok 17 362 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert81 : RowCertificate ok 379 402 :=
  ⟨rowBlock_sound ok 23 379 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert82 : RowCertificate ok 402 438 :=
  ⟨rowBlock_sound ok 36 402 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert83 : RowCertificate ok 438 492 :=
  ⟨rowBlock_sound ok 54 438 (by decide +kernel)⟩
private theorem allRows : RowSpan ok 0 492 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert1.checked) (RowSpan.join cert2.checked (RowSpan.join cert3.checked cert4.checked))) (RowSpan.join (RowSpan.join cert5.checked cert6.checked) (RowSpan.join cert7.checked (RowSpan.join cert8.checked cert9.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert10.checked cert11.checked) (RowSpan.join cert12.checked (RowSpan.join cert13.checked cert14.checked))) (RowSpan.join (RowSpan.join cert15.checked (RowSpan.join cert16.checked cert17.checked)) (RowSpan.join cert18.checked (RowSpan.join cert19.checked cert20.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert21.checked cert22.checked) (RowSpan.join cert23.checked (RowSpan.join cert24.checked cert25.checked))) (RowSpan.join (RowSpan.join cert26.checked cert27.checked) (RowSpan.join cert28.checked (RowSpan.join cert29.checked cert30.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert31.checked cert32.checked) (RowSpan.join cert33.checked (RowSpan.join cert34.checked cert35.checked))) (RowSpan.join (RowSpan.join cert36.checked (RowSpan.join cert37.checked cert38.checked)) (RowSpan.join cert39.checked (RowSpan.join cert40.checked cert41.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert42.checked cert43.checked) (RowSpan.join cert44.checked (RowSpan.join cert45.checked cert46.checked))) (RowSpan.join (RowSpan.join cert47.checked cert48.checked) (RowSpan.join cert49.checked (RowSpan.join cert50.checked cert51.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert52.checked cert53.checked) (RowSpan.join cert54.checked (RowSpan.join cert55.checked cert56.checked))) (RowSpan.join (RowSpan.join cert57.checked (RowSpan.join cert58.checked cert59.checked)) (RowSpan.join cert60.checked (RowSpan.join cert61.checked cert62.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert63.checked cert64.checked) (RowSpan.join cert65.checked (RowSpan.join cert66.checked cert67.checked))) (RowSpan.join (RowSpan.join cert68.checked cert69.checked) (RowSpan.join cert70.checked (RowSpan.join cert71.checked cert72.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert73.checked cert74.checked) (RowSpan.join cert75.checked (RowSpan.join cert76.checked cert77.checked))) (RowSpan.join (RowSpan.join cert78.checked (RowSpan.join cert79.checked cert80.checked)) (RowSpan.join cert81.checked (RowSpan.join cert82.checked cert83.checked)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rootChecked : verifyWith 213536830506 8 PrimeFilter.possiblePrime reject divisorChoices residues known 10 640 3 1 = true := by decide +kernel
theorem search_checked : search = true :=
  verifyWith_sound _ _ _ _ _ _ known (known_sound allRows) _ _ _ _ rootChecked
theorem no_ten_divisors {m : ℕ} (hm : 0 < m) (small : m < 213536830501)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*10) : False :=
  exclude_of_search search_checked hm small h
end A340230.TenCertificate
end

/- ReducedFront -/
section
namespace A340230.ReducedRuns
open PrimePower

/-- A tree state packs a depth, a divisor count, the lower prime and the prefix product. -/
def packedCheck (f : SquarefulTrees.Family) (K : ℕ) (known : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K known (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)

def hit (atRow index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := atRow i
  decide (i < size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b

theorem hit_sound (f : SquarefulTrees.Family) (K : ℕ) (atRow index : ℕ → ℕ) (size : ℕ)
    (cert : RowSpan (fun i => packedCheck f K PrimeScan.empty (atRow i)) 0 size)
    (d t l b : ℕ) (h : hit atRow index size d t l b = true) : subtree f K PrimeScan.empty d t l b = true := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have hrow := cert (index b) (by omega) hi
  simpa only [packedCheck,hd,ht,hl,hb] using hrow

end A340230.ReducedRuns
end

/- R18Right -/
section
namespace A340230.R18Right
open ReducedRuns PrimePower
private def checkedBlock (test : ℕ → Bool) (start len : ℕ)
    (h : rowBlock test len start = true := by
      set_option maxRecDepth 32768 in
      set_option maxHeartbeats 0 in
      decide +kernel) : RowCertificate test start (start+len) :=
  ⟨rowBlock_sound test len start h⟩

private def p0 : Array ℕ := #[0x2720040130087, 0x54900c00f0087, 0x75600c0130067, 0x4fef00c0160046, 0x588c00c00f0047, 0x7bf7800c0310025, 0x14003120b, 0x1014004048a, 0x85390140160046, 0x6ebcc01402a0025, 0xce9c80140310025, 0xeaf0101404b0025, 0x1c004120b, 0x22d01c00700c9, 0x8ecd01c0060089, 0x9b08401c02a0025, 0xe2f0101c0390025, 0x5a02400a0108, 0x117f02400a0087, 0x59af02401e0046, 0x3ff9c0240130025, 0x2c006120b, 0x3d02c0090108, 0x286f02c00c0046, 0x3fd002c0160046, 0x5e9302c01b0047, 0x17fbc02c0090047, 0x62f7102c0310025, 0x34007120b, 0x4b80340090067, 0x1fca0340130046, 0x2fc903400c0046]
private def p1 : Array ℕ := #[0x63770340160047, 0x6fc503401b0047, 0x64f670340280025, 0x303c004030a, 0x9603c00a00c7, 0x372303c00c0047, 0x3fc003c01b0046, 0x7fbc03c0130046, 0x747ed03c0280026, 0x223edb03c0090027, 0x29920440130046, 0x3e7d04400c0046, 0x922904401b0047, 0xc4420440150047, 0x98f230440310025, 0x2e7604c0130046, 0x938f904c0280025, 0x54004090a, 0x335a0540130047, 0xbceef0540310026, 0xdaed105404c0026, 0x2ff1990540090027, 0x37e79b05400a0026, 0x7e705c0100088, 0x383e05c0130046, 0x42f6105c0160025, 0x4df5605c01f0025, 0x6ff3405c0240025, 0xc4edf05c0390026, 0x11ee8505c0450026, 0x640030c0b, 0x50640040249]
private def p2 : Array ℕ := #[0x6fe06400c0087, 0x6a4006401b0046, 0xbdede0640420026, 0x42606c00700c8, 0x2f9106c00f0047, 0x420606c0130047, 0x7f8c06c0240046, 0x4392906c0150026, 0x40740060249, 0x6f8507401e0046, 0x6507c00a0108, 0xbf07c00c00c8, 0x82107c0150067, 0x13f7007c0070047, 0x84006090a, 0x3a2308400f0046, 0x50b20840130047, 0x36f450840160025, 0x47f340840090037, 0x4b57150840090027, 0x4f1a8a08400a0027, 0x408c009030a, 0x559608c0130047, 0x22f5108c0100026, 0x109e6a08c0420026, 0x4f6709400c0046, 0x8ad109400f0047, 0x2ff3c0940180025, 0x66f050940240026, 0x9dece0940570025, 0x31509c00a0088, 0x47f1c09c00f0026]
private def p3 : Array ℕ := #[0x73ef009c0400025, 0x103bea09c0450026, 0x20950a400f0046, 0xa7ef0a40060048, 0xcde8e0a402a0026, 0x1ff340ac0090026, 0x849e30ac0240025, 0xc4e8f0ac0610025, 0xdae790ac0370025, 0x153e000ac0450026, 0x90b4004024a, 0x3b10b400c0087, 0x4f470b400f0047, 0x2cf1f0b40100026, 0x4af010b40160026, 0x3f1b5a0b400c0026, 0x51da2e0b400f0026, 0x10bc0090309, 0x4300bc0150087, 0x91c0bc00a0088, 0x2f410bc0070047, 0x1c54f0bc00a0047, 0xc40040c0b, 0x3ce0c40100087, 0x7070c400f0087, 0x5f360c401b0046, 0x6a490c40160046, 0x77d20c40130047, 0x3e79b0c40060048, 0x7debe0c40220026, 0xebe500c40600025, 0x6f0cc00a0108]
private def p4 : Array ℕ := #[0x6960cc00f0088, 0x59d90cc00f0046, 0x8f2b0cc0180047, 0xc1e720cc04f0025, 0x30d4003060b, 0xd0d40060189, 0x50dc00c0209, 0x1310dc00900c8, 0x6b6c0dc0160047, 0x867e0dc0130047, 0x36eed0dc0100026, 0x5b9730dc0160025, 0x6deb60dc02d0025, 0x72eb10dc01e0026, 0x7d2580dc0220025, 0x1650e40070109, 0x47b50e40100047, 0x51600e40090047, 0xc1860e40060088, 0x7aea10e40370026, 0xa97100e40400025, 0x8ec0ec0060068, 0x4c990ec01f0046, 0x19efa0ec00c0026, 0x5f060f40280046, 0x5deae0f401b0026, 0x9d5d10f402a0026, 0xd6e350f40360025, 0xece1f0f40450025, 0x9090fc00f0088, 0x13950fc0070089, 0x43ec0fc00a0047]
private def p5 : Array ℕ := #[0x6efd0fc00f0047, 0x3eec50fc0100026, 0xbb4700fc0400026, 0x58597e0fc00c0026, 0x1104006040a, 0x7ef41040160047, 0x40ebb1040100026, 0xc4e371040310026, 0x52a010c0180046, 0x973b210c0240025, 0x1e01140090109, 0x236d11400a0088, 0x2ee91140070047, 0xcd1d01140400025, 0xb3211c0060088, 0x3ee011c00c0047, 0xaed911c0150047, 0xa31f211c0330025, 0x171240040129, 0x43112400c0087, 0x463a12400c0047, 0x51e8a1240180026, 0xabe301240310026, 0x2ee12c00a0087, 0x54a43412c0090026, 0x713400c0188, 0x1ab13400900c8, 0x4ce7f1340100026, 0x823361340280026, 0x99e3213402d0025, 0x6813c00f0108, 0x7ebc13c01f0046]
private def p6 : Array ℕ := #[0x941013c0180046, 0x6e34213c01e0025, 0x3eb81440250046, 0x9d7714400a0047, 0x71e4a1440330026, 0xf0c901440400026, 0x439c14c0100047, 0x70ba14c0160046, 0x8d7014c01e0047, 0x36fb814c00f0026, 0x7ee3514c0460025, 0xc6cb214c04b0025, 0xb915400a0108, 0x4ea715401b0046, 0x7ea41540220046, 0xc2de91540600025, 0x1133c01540540026, 0x315c007030a, 0x9b715c0060068, 0x2ae7915c0180025, 0x98e0b15c0250026, 0x6ee2d16401e0026, 0x5bdd701640090027, 0x5f616c0150087, 0x99dfa16c0280026, 0x10e83016c0400025, 0x120d7316c0520026, 0x1e8a17400c0046, 0x87211740090048, 0x3be501740070037, 0x46e451740150025, 0xabde01740370025]
private def p7 : Array ℕ := #[0x10ad811740450026, 0x4617c00f0108, 0x4ab17c0130088, 0xa69017c0060089, 0x45bc817c0090048, 0xccdb717c0370026, 0x119d6a17c0520025, 0x23184006024a, 0x2e791840090047, 0x53cc18400a0046, 0x65d81840220046, 0xcedad1840340025, 0x18c006060a, 0x5e6e18c0100047, 0x82df118c02a0025, 0x35819400c0087, 0x5471940160087, 0x2bf319400a0047, 0x3e681940180046, 0xe97119400f0047, 0x392ad919400c0026, 0x6c855a19400a0027, 0x2619c0090189, 0x5be0819c01e0025, 0x8a67719c0250026, 0xc9d9a19c05a0026, 0x4e571a401e0046, 0x1a32e1a40100047, 0x281ac007020a, 0x9d1ac00700c8, 0x5e461b40240046, 0x51f1bc0090088]
private def p8 : Array ℕ := #[0x10f6e1bc0130047, 0x30e131bc0100025, 0xfdd461bc0520025, 0x59e1c40090067, 0xae311c401e0047, 0x9cd9f1c40400025, 0x76ca1cc0160046, 0x2ca561cc0090047, 0x2ee051cc00a0047, 0x57ca11cc0180025, 0xcad691cc0330025, 0x1d4007060a, 0x4921d400a0087, 0x2a781d40090047, 0x48de31d401e0025, 0x1031dc00a0108, 0x2b61dc00700c9, 0x6e1d1dc01b0046, 0x2fcb91dc00f0026, 0x55dce1dc0150026, 0xfad291dc0570026, 0x1e40060c0b, 0x921e400a00c8, 0x736a1e40100046, 0x1cdff1e40070048, 0x2bdf01e40160025, 0x107d141e40090026, 0x7831ec0100087, 0x7cd11ec0240046, 0x9bc11ec0180047, 0x784fe1ec0250026, 0xe8d2b1ec0520025]
private def p9 : Array ℕ := #[0x1f4003090b, 0x3e081f400a0046, 0x4e071f40130047, 0x742c1f40180046, 0xf4241f40160048, 0x2405e1f400a0026, 0x3add11f400f0026, 0x4fdbc1f40150026, 0xb3d581f40630025, 0xd4d371f404b0025, 0x12e1fc0060109, 0x2e011fc0100046, 0x44db1fc0090047, 0x71ae1fc01b0047, 0x98a51fc0150046, 0x505161fc0160025, 0x73d901fc0220025, 0x89d7a1fc04c0025, 0x3977ee20400a0027, 0x120c0060248, 0x6a20c00c00c8, 0x819d20c0180047, 0x1133820c0100046, 0x35dbe20c01e0025, 0x98d5b20c0360025, 0xa3d5020c0390026, 0x6221400f00c7, 0x6de52140220047, 0x54621c00a0067, 0x14be21c0070088, 0x640521c0180046, 0xa32f21c0130046]
private def p10 : Array ℕ := #[0x70d7321c0280025, 0xbdd2621c0330026, 0x7752240100087, 0x9dca22c0130047, 0x69d6a22c0250026, 0x4a1623401e0046, 0x13db82340160046, 0x34d972340130025, 0x3fd8c2340150025, 0x9b7db2340250025, 0xadd1e23402a0026, 0x11bcb023404c0026, 0x3e26382340090027, 0x33e823c0090047, 0xe8c923c0150048, 0x20da323c00c0025, 0x4cd7723c01b0026, 0x4972440090087, 0x53de2440180047, 0x1074172440520025, 0x24c004060a, 0x2a024c00c0087, 0x58c224c0280046, 0x6dad24c01e0046, 0xdd43924c0450025, 0x501d25400f0046, 0x3cb25c0150087, 0x84e25c00f0066, 0x628a25c0240047, 0x8d9b25c0130047, 0xe3bd25c00a0048, 0xb7cec25c0520026]
private def p11 : Array ℕ := #[0xc2ce125c0310025, 0x264009060a, 0x14d26400a00c8, 0x6d9526401f0046, 0x2f5a12640090047, 0x5f49f26401e0025, 0x8dd0e2640460025, 0xd721a2640330025, 0xa26c0060128, 0x3bb26c00c0088, 0x4eca26c00f0046, 0x8d8b26c0150046, 0xd6ab26c01b0047, 0xdccb726c02d0026, 0x3bd9d626c00a0026, 0x6b27400a00c7, 0x1bb274004018a, 0x2d8927401b0046, 0x152cc2740070047, 0x66d2527401e0026, 0x7bd1027401f0026, 0x110c7b2740570025, 0x927c003030a, 0x4d7f27c0150046, 0x7dd0627c0240026, 0x101c8227c0400026, 0x61928400f0088, 0x37512840100047, 0x5c3b2840160047, 0x76d0528401f0026, 0x8f09e2840310026, 0x4d628c00c0088]
private def p12 : Array ℕ := #[0x61128c0090067, 0x52c428c0090046, 0x29d4a28c0150025, 0x39e7528c0100025, 0x2940060489, 0x67229400a0087, 0x7b1b29401e0046, 0x84c62940150047, 0x25e8129400c0026, 0xcaddc2940360026, 0x9729c0070109, 0xd8622a40040069, 0x115e82a400f0047, 0x50d0b2a40160026, 0x6e6c62a40220026, 0x152ac0090209, 0x872ac0070189, 0x8672ac0130088, 0x11042ac0090088, 0x4fc52ac0240046, 0x72a22ac0130046, 0x8d4b2ac0220047, 0x94cbf2ac0520025, 0x12b400a0309, 0x942b40090108, 0x3b22b40070109, 0x4ae2b40150087, 0x54a92b401f0047, 0xa1caa2b40420025, 0x142bc0090189, 0x4d3f2bc0160046, 0x6d3d2bc0130047]
private def p13 : Array ℕ := #[0x40d032bc0240025, 0x77ccc2bc0310025, 0x5eba22c40240025, 0xa6a1f2c40390026, 0xf2c492c40450026, 0x42cc00a0209, 0xd332cc0070088, 0xd2132cc0130048, 0x156f72cc0100047, 0x23d102cc00f0025, 0x5acd92cc02d0025, 0x3d282d400f0047, 0x834b2d40160047, 0x1d3362d400c0048, 0x449b42d40070048, 0xd232dc00f0087, 0x29702dc00a0047, 0x4773572dc0090026, 0x4d172e40180047, 0x1c4622e40130047, 0xe4c372e405a0025, 0x11e49b2e404c0026, 0x82ec00a0209, 0x2af5f2ec00c0025, 0x43cd02ec0160025, 0x647c32ec01b0026, 0xc5c4e2ec0400025, 0x2f4004048a, 0x92f400a0188, 0x1d0a2f40070067, 0x2f772fc00a0047, 0x3d002fc0240046]
private def p14 : Array ℕ := #[0x80ad2fc01e0047, 0x287862fc00a0025, 0x5bca82fc0130026, 0xeec152fc0450026, 0x51d7e62fc0090027, 0x4430400a0108, 0x30c0070489, 0x330c006030a, 0x31b30c0180087, 0xf6930c00a0068, 0x9cea30c0150047, 0x2ccc730c00c0026, 0x8bc6830c0450025, 0x30b9e830c0070028, 0x7ff3140060088, 0x38563140090047, 0x458531400f0047, 0x7ce43140150047, 0x81d031401f0046, 0x1a1231c00300ca, 0x4cdf31c0130046, 0x509031c01b0046, 0xd7ea31c0060048, 0x5a66231c0090048, 0x10ebd531c0460026, 0x8d32400900c8, 0xf63240040189, 0x3cd83240150046, 0x54393240100046, 0x7e0f3240090047, 0x44c9732401f0026, 0x756a32c0180047]
private def p15 : Array ℕ := #[0x877632c0160046, 0x641c532c0180025, 0x27ca433400a0026, 0x347ab3340060038, 0xc33c0090188, 0x56133c0130087, 0x4cbf33c0090067, 0x769533c0160047, 0xb7e8233c0310026, 0xa453440130067, 0xb34c0090189, 0x38f34c00f0087, 0x3cb034c0130047, 0x1c04934c00a0026, 0x7ac3934c0240025, 0x38a92934c0090027, 0x21963540060068, 0x2f1f3540100046, 0x9fea35401f0046, 0x74c373540220026, 0x6488e35c01f0026, 0x5fc7e235c00a0027, 0xe3640060189, 0x53936400c0088, 0x38e73640150047, 0x474236400c0046, 0x632afb36400c0026, 0x23d36c0060109, 0x3dcb36c0090047, 0x7c8c36c0220046, 0x4bc4836c02a0025, 0x77c1c36c01e0026]
private def p16 : Array ℕ := #[0x50383740090047, 0x21c6a3740130025, 0x837c0090188, 0x5a837c00700c9, 0x2c8137c0130046, 0x479337c00a0047, 0x8b4037c0160047, 0x9c7a37c01b0047, 0xb65137c0090048, 0x9cbe737c0460026, 0xb2bd137c02d0025, 0xf591837c04b0026, 0x11768037c0570025, 0x2d3840040129, 0x4c7738402d0046, 0x3bc4038401b0026, 0x88bf33840360025, 0xa9bd23840370025, 0x1bcabf3840070027, 0x7c6c38c01e0047, 0x950838c0150047, 0x7fbf438c01f0026, 0xdb64338c0340025, 0x8639400900c7, 0x315539400c0047, 0xd01039401b0047, 0x34c373940090036, 0x518693940160026, 0x50139c0090088, 0x53c1039c0160026, 0x1f7a6c39c0090027, 0x4687fb39c00c0026]
private def p17 : Array ℕ := #[0x5803a400f0087, 0x6c553a40250046, 0xb0023a40100048, 0x4572a3a40160025, 0xc4b973a40330026, 0x53ac0090188, 0x3c503ac0070047, 0x6e963ac01b0046, 0x71be23ac02d0025, 0x7cbd73ac0330025, 0xb103b40100067, 0x4ebd3b40130046, 0x926a3b401b0046, 0x395eb3b40160025, 0x52bf93b40220025, 0x43bc0090309, 0xe053bc0060089, 0x2b063bc0100047, 0x3c403bc00f0046, 0x28c1b3bc00c0026, 0x1170823bc0420025, 0x4c373c40150046, 0x73973c401b0047, 0x7bbc03c40240026, 0x203a383c400a0026, 0x97e3cc00a0088, 0xfe43cc00c0088, 0x34ce3cc0180046, 0x1c3d40090189, 0x313d4004030a, 0x71113d40150047, 0xb6cb3d401e0046]
private def p18 : Array ℕ := #[0x5abd13d40240025, 0xa7b843d40310025, 0x2fcf563d400a0027, 0x23dc0090249, 0x14d4a3dc0150047, 0x25bfe3dc0130025, 0x93b903dc0420026, 0x2c64713dc0090027, 0xd7b443e40340026, 0x13ec0090309, 0x1003ec00900c8, 0x6be3ec0130087, 0xad83ec00a0088, 0x31cf3ec00a0046, 0x70f93ec0130047, 0xa4a73ec00f0048, 0x76b9d3ec0220026, 0xa8b6b3ec0360025, 0x9953f400f0067, 0x10ac03f40100047, 0x43bc03fc01b0025, 0xb6c883fc0450025, 0x56c4213fc00a0027, 0x384740400f0046, 0x7bf440400c0047, 0x9db5e40402d0026, 0xe040c0040109, 0x3cbb740c00f0026, 0x62ccc40c0220026, 0x244140060129, 0x69641400c0066, 0xae2a4140160047]
private def p19 : Array ℕ := #[0xeeafd4140400026, 0x50841c0150087, 0x26ed4240100046, 0x81294240150046, 0x65b6e42c0150026, 0xffad442c05a0025, 0x5e43400700c8, 0x62b43400600c9, 0x29534340090088, 0x8af143401b0046, 0x2db9e43400f0025, 0xf85e74340420026, 0x87b43c0060088, 0xd7aec43c04c0025, 0x7b44400900c8, 0x29b924440130026, 0xc3af84440450025, 0x4437784440070028, 0x145044c00c0068, 0x7bac44c00f0047, 0x7a64d44c02a0026, 0x103ab044c04b0026, 0x9bb104540370025, 0xa6b0545402a0025, 0x1245c0060189, 0x3645c00a0108, 0x1f845c00900c9, 0x492945c0150047, 0x764745c01e0046, 0x4394640130087, 0x32fb46400f0046, 0x5b964640150046]
private def p20 : Array ℕ := #[0x94b074640240026, 0xe946c00700c8, 0x2f646c00f0087, 0xf0da46c00f0046, 0x5fb3446c0220025, 0xb2247400a0087, 0x1c5c4740090088, 0x5b864740100047, 0x4bb4047401b0025, 0x1647c0070189, 0x5b647c00600c9, 0x5cb947c01f0046, 0x4978947c0060038, 0xe4840070189, 0x2de4840100087, 0xb7b4840070068, 0x2b7948400c0046, 0x23b5848400a0026, 0x648c0070188, 0xa3848c0040089, 0x22d448c0100046, 0x668148c0180047, 0xd5a9e48c0570025, 0xf6a7d48c0610025, 0xca649400f0067, 0xabac04940460025, 0x5f049c0130087, 0x47ae49c00f0046, 0xb8aab49c05b0025, 0x4a4006048a, 0x2da24a40070088, 0x20b3b4a400f0026]
private def p21 : Array ℕ := #[0x57b044a40240025, 0x89ad24a40280026, 0x12540f4a404f0025, 0x2878d44a40090027, 0x404ac00a00c7, 0x52c4ac0150088, 0x66bb4ac0100047, 0xcb474ac0070047, 0x2db264ac0130025, 0x4c4b4003048b, 0x534b4007020a, 0xa14b400700c7, 0x1464b400600c9, 0x3e94b40100088, 0xeb3d4b40130046, 0x71ada4b40250025, 0xa084bc00c0067, 0xa1aa24bc02a0026, 0xb5a8e4bc0640025, 0xeca574bc0390026, 0xfd90b4bc04f0025, 0x45104c400a0047, 0x62114c40180046, 0x82964c400c0048, 0x8b334c40220046, 0x16ed64c400f0047, 0x54ae74c402a0025, 0x6aad14c40160026, 0xd392d4c40420025, 0x59d59e4c400c0026, 0x7a4cc00c0108, 0x6474cc00a0067]
private def p22 : Array ℕ := #[0x61ad24cc0360025, 0xf0a434cc0310026, 0xf17cc4cc05b0025, 0x13d9f64cc0070027, 0x37af44d401f0025, 0x7f9714d40280025, 0x65f11b4d400c0027, 0x794dc0070108, 0x727f4dc01e0046, 0x2eaf54dc00c0026, 0x559934dc01b0025, 0xc8a5b4dc04f0025, 0x76a4e40090067, 0x9c4d4e40160047, 0xafa34e401b0047, 0x2b9b54e400c0026, 0x9ea7d4e40280025, 0xb4a674e402d0026, 0x101a1a4e404b0025, 0x30664ec0070067, 0x916d14ec0370025, 0xe1ca84ec0450026, 0xf44f400a0108, 0xe7d4f400f0088, 0x2b094f400f0046, 0x6b054f40100046, 0xd9a324f40610026, 0x2c4fc0060189, 0xb8824fc0180047, 0x78a8b4fc0360026, 0x5a65040100087, 0x1ed85040060089]
private def p23 : Array ℕ := #[0x55a150400c0046, 0x5ea75040100047, 0x66095040130047, 0x85a765040420025, 0xb1a4a5040460025, 0x1164f950404b0025, 0x4cc50c0060098, 0x315d650c0130025, 0xc12d050c0420026, 0x5ae651400c0046, 0x90a5b51402a0026, 0xd5951c00c0088, 0xbe8951c0100047, 0xcad751c01b0047, 0xe3a0051c04f0026, 0x6cf68a51c0090028, 0x75240090209, 0x4b452400f0088, 0xaea2d5240330025, 0x21ab252c00a0026, 0xc6a0d52c0450026, 0x1119c252c04f0026, 0x657053400c0046, 0x8ac35340180047, 0xa0175340160046, 0x7f0745340220026, 0x2ac153c00c0046, 0x5c81e53c0090048, 0x72a5153c01f0026, 0x115440070188, 0x24b54400600c9, 0x70a5440100088]
private def p24 : Array ℕ := #[0x5d2c54401b0046, 0x600b5440100046, 0x48a735440150026, 0xb6a0554405a0025, 0x954c0070188, 0x9c54c0060109, 0x397554c00c0047, 0x5aae54c0160047, 0x648654c0130046, 0x983454c0180047, 0xc55254c01b0046, 0x30fd854c00c0025, 0x69a4a54c0220025, 0x8ca2754c0310026, 0xc89eb54c0340026, 0x15540070248, 0x83555400c0067, 0x596b5540150047, 0x6be055400a0048, 0x83a285540340025, 0xaec735540420025, 0x55c004090b, 0x1aa255c0100046, 0x6a9d55c0070048, 0x3ce1855c0090037, 0xa69fd55c0360025, 0x42ef1255c00a0027, 0x8f75640130087, 0x9605640090088, 0x3a985640100046, 0x63335640280046, 0x7a9456401e0046]
private def p25 : Array ℕ := #[0x40a5b5640150025, 0x5ba4056401b0025, 0x246a56c00f0046, 0xc09d356c06a0025, 0x4645740160087, 0x5365740070087, 0xa8b5740070068, 0x5a8657401f0046, 0x4eb7857401e0025, 0x57c007048a, 0x11457c00600c8, 0x35a4e57c0130026, 0xbb658400a0088, 0x91d558401e0046, 0x42a395840250025, 0x46de65840160026, 0x1aa2aa5840090027, 0x3bae2358400c0026, 0xda58c0070109, 0x5e158c0100087, 0x2a7158c00a0046, 0x18a5b58c0090026, 0x869ed58c0370025, 0xbd9b658c0360026, 0xf05d258c0520026, 0x368fa5940130026, 0xffe585940450025, 0x608559c0090048, 0x2ac8259c0070048, 0x32a3159c0150025, 0x9205a40100088, 0x55a065a40220025]
private def p26 : Array ℕ := #[0xd7e705a40420026, 0x5ac006060a, 0x569fd5ac0070038, 0xa84565ac0280025, 0xdb9785ac0400025, 0x3bb5b400600c8, 0x5b95b400a0088, 0xb11c5b40130047, 0x7fa5bc0070088, 0x37f615bc0090047, 0x929b15bc0250025, 0x10b9385bc04c0026, 0x3a99105bc0090027, 0x361685c400a0048, 0x4de5cc0090066, 0x367f5cc0100046, 0xb4d35cc0150046, 0x107f535cc05a0026, 0x1fa0c5d40100025, 0x4e27b5d401b0026, 0x558c5dc0150046, 0x68e25dc00c0047, 0x639c05dc01b0026, 0xe3e955dc0360025, 0x36d5e400600c9, 0xa845e40100087, 0x2a195e40070047, 0x399e25e40130025, 0x6625ec00c0067, 0xa8ce5ec0160047, 0x8898b5ec0280025, 0x725f40070108]
private def p27 : Array ℕ := #[0x60ff5f40130046, 0x778e5f40220047, 0x279e45f40100025, 0x749975f40180026, 0x8a9815f402d0025, 0xc194a5f40340026, 0x10db745f40540025, 0x3dc5fc0090088, 0xba75fc00c0087, 0x69fd5fc01e0046, 0xfa9095fc0330026, 0x2360400c0108, 0x189e36040150047, 0x8e96d6040240025, 0x3476b46040090027, 0xc60c0070209, 0x50760c0100088, 0x9f360c0070088, 0x428d60c01b0046, 0x4c3860c00c0047, 0x8fbda60c02d0025, 0x3c461400a0067, 0xf94614004010a, 0x47716140180046, 0x748f6140130046, 0x5099b6140280025, 0xbe92d6140070027, 0x39e061c00a0047, 0x4c5561c0060048, 0x3bc1e61c0130025, 0x5d98661c02a0026, 0xcb91861c0700025]
private def p28 : Array ℕ := #[0x214656240070047, 0x17562c0090109, 0x49cf62c0070048, 0x3599e62c0100025, 0x7795c62c0420025, 0xbf7d962c0330026, 0xc563400600c8, 0xf78d463404f0025, 0x9c363c0070088, 0x239a063c0090026, 0x3cfae63c0130026, 0x164400a0309, 0x11e64400a00c8, 0x25964400c0087, 0x46664400700c8, 0x49b76440070047, 0x57406440150046, 0x896bc6440340025, 0x52164c00a0087, 0x2aec64c0040089, 0xce8e564c0420025, 0x51654004018a, 0x5a6540090108, 0x3e3a6540070068, 0x49a76540150046, 0x145e66540150048, 0x6b94065401b0026, 0x8192a6540400025, 0xa65c0070209, 0x5265c003018a, 0x16065c0060109, 0x2aa65c00600c8]
private def p29 : Array ℕ := #[0x39a065c0100046, 0x4556640090088, 0xa0f46640150047, 0x295c16640100025, 0x6f66c0070109, 0x36c66c0130087, 0x399066c0220046, 0xa43466c01b0046, 0xdf8b466c05b0025, 0x3e746740060048, 0x8bcc6740220046, 0x10288967405b0025, 0x1d96667c00f0025, 0x7c90767c0280025, 0x8b8f867c0390025, 0xee89567c0540025, 0x48f68400c0067, 0x1ad1268400c0048, 0x591c06840180026, 0x6191a6840280025, 0x4df49c68400c0027, 0x47868c003020a, 0x6e90568c0240025, 0xc68ad68c0460025, 0x52046940250046, 0x5391869401b0025, 0x7b8f069401e0026, 0x868e56940220025, 0x94efe6940330026, 0xff86c6940340026, 0x495f69c01f0046, 0x695d69c0240046]
private def p30 : Array ℕ := #[0x59566a40160046, 0x84676a401b0047, 0x2193a6a40090047, 0x70e406a401b0025, 0x8a8d16a40310025, 0x1038586a405a0026, 0xb6d26ac00c0048, 0x768dd6ac02a0025, 0x21e76b400a0047, 0x4190a6b40130026, 0xd31166b40390025, 0x3a75a46b40090027, 0x6f646bc0150046, 0x6c56c400c0088, 0x87e6c40090088, 0xea686c40090048, 0x3a9016c40150025, 0xc98726c40460026, 0xf6cc0070189, 0x1026cc006018a, 0x557d6cc0100047, 0x2690d6cc00a0026, 0x46b636cc01b0025, 0x688cb6cc01e0026, 0x76d40070209, 0x29296d40100046, 0x4c066d400f0046, 0x187d86d40060048, 0x4376dc00f0087, 0x486b6dc00300ca, 0x4b8d86dc0220026, 0x1327f16dc04c0026]
private def p31 : Array ℕ := #[0x242d6e400c0046, 0x39186e40160046, 0x3f3f6e400f0047, 0x43c26e40070067, 0x89136e40070048, 0x4e4686e40090048, 0x588c36e40310025, 0xcb98b6e40370025, 0xcc46ec0090088, 0x790c6ec0150047, 0x5b8b86ec0180026, 0xd38406ec0330026, 0x2bc916f400a0047, 0x331766f40100026, 0x728996f40280026, 0xcf6fc0090108, 0xa3e6fc0100067, 0x5b746fc0130046, 0x68fd6fc0180046, 0xb684d6fc0340026, 0xe28216fc0420025, 0x19970400600c8, 0x54a7040130087, 0x27be7040040069, 0x58f67040220046, 0x558a670401e0026, 0xe82be7040370025, 0x154170c00a0088, 0x2ca270c00c0046, 0x421b870c00a0047, 0x4e71400900c8, 0x68e57140280046]
private def p32 : Array ℕ := #[0x771c0060209, 0xcd71c00900c8, 0x4589e71c0130026, 0x58ca3271c00a0027, 0x3e72400f0108, 0x58d67240180046, 0x1b8c072400a0026, 0x5288972401b0025, 0x10ca457240520026, 0x3e2572c0100046, 0x328a172c00f0026, 0x4626672c0130026, 0x17340060249, 0x8873400c0109, 0x37673400a0087, 0x3a0373400a0047, 0xf3dff73404c0025, 0x123cfd7340450025, 0x4288173c01e0026, 0x8f83473c02a0025, 0xb081373c0570025, 0x58874400c0087, 0x5eb74400a0088, 0x48b774400a0047, 0xb38087440340026, 0xbca757440330025, 0xf47c774404f0025, 0x12b7907440070027, 0x474c007030a, 0x12474c0060109, 0x3c774c0130087, 0x2d9d74c00f0046]
private def p33 : Array ℕ := #[0x75e6574c0250025, 0x1017b274c0450026, 0x8ab7540130067, 0x91407540130047, 0x4be877540180025, 0xdbb8175404b0026, 0x5c475c0090087, 0x21ea975c00c0026, 0x24465f75c0090026, 0x6257640100067, 0x4ff976400f0047, 0x5d2876400c0047, 0xba7e176404c0025, 0x7a81976c01f0025, 0x38887740180046, 0x539a77400c0047, 0x74d37740160046, 0x6682577402a0025, 0xb52ea7740310025, 0x487f77c0090047, 0x8280177c0220026, 0x1a07840070109, 0xc86f7840180047, 0x10f76c78404f0025, 0x124b78c00f0068, 0x7f4778c01f0046, 0xaf7940060129, 0x923b79401f0047, 0xaad77940180047, 0x638087940370025, 0x9a7d17940450026, 0xdb1697940040049]
private def p34 : Array ℕ := #[0x279c0070309, 0x286179c0180046, 0x537279c0160046, 0x785c79c0220046, 0x829d79c0060068, 0xa61079c0150047, 0x816a779c0310025, 0xe827a400c0068, 0x58567a400f0047, 0x7a9d7a40130047, 0x8fb57a40220047, 0xbda57a40160046, 0x467ac006020a, 0x887ac0060128, 0x32297ac00c0047, 0xbfc7b400a0068, 0x370d7b40090047, 0x88437b401f0046, 0x767d57b401e0025, 0xba7917b40360026, 0x8437bc00c0087, 0xab97bc0090068, 0x3680d7bc00f0026, 0x837c07bc01b0026, 0x17c4007040a, 0x617c40060189, 0x34f7c400f0087, 0x4e5e7c40060068, 0x228197c40090026, 0x79b737c40040049, 0xbc77f7c40370025, 0x1097327c40360026]
private def p35 : Array ℕ := #[0x20c7cc0100087, 0x8337cc0070068, 0xa878b7cc02a0026, 0xba3c87cc0390026, 0x463d3f7cc00a0026, 0x6f07d40060068, 0x947977d40280026, 0xa63d47d402d0025, 0x12e6fd7d404b0026, 0x3a7dc0060189, 0x41f87dc0100046, 0xc3857dc01e0047, 0xd874b7dc0460025, 0x102c0d7dc04f0026, 0x177e4006024a, 0x46a7e40040099, 0x38187e400a0047, 0x66da7e401b0046, 0xfed447e40600025, 0x7ec007060a, 0x28117ec00a0047, 0x4d7c67ec0130026, 0x137f40060249, 0x72a7f400c0088, 0x58067f400c0047, 0xa6be7fc00f0047, 0x307d37fc0160026, 0xb0ca87fc02a0025, 0x28d5767fc00c0026, 0xaba280401b0047, 0x387c380400f0026, 0x3e54780400a0047]
private def p36 : Array ℕ := #[0x6979280401f0025, 0xbe80c0090109, 0x3c8280c00f0046, 0x6cd980c01f0047, 0xa2fd80c01e0046, 0x407b380c0130026, 0x4a7a980c0250025, 0xb8140090188, 0x13d8140090109, 0x76481400f0088, 0x2e108140150046, 0x643481400a0047, 0xff3e8140090048, 0xae81c00a0108, 0xa5981c00f0067, 0x407d81c0150046, 0xe0fa81c0180047, 0x68b2c81c0240026, 0x37d88240070047, 0x217ba82400a0047, 0x3eb4e8240180025, 0x869cb8240240026, 0x233f82c0070089, 0x57ce82c0250046, 0x655782c0150046, 0x92d683400c0047, 0x32a4a183400a0026, 0x2d783c0160087, 0x77bc83c0250047, 0x9872b83c0540025, 0x1066bd83c05b0026, 0x3a6f3083c00a0027]
private def p37 : Array ℕ := #[0xa57168440280026, 0x4239bf84400a0026, 0x37b084c0100046, 0xf66984c0100048, 0x3fa8540160087, 0x5358540090088, 0x1a79185400f0025, 0x4a68f8540090047, 0xd56d68540540025, 0x51cedd85400a0027, 0xc885c0070109, 0x10e69585c0370026, 0x12812685c0460025, 0x2953d385c0060028, 0xc86400a0189, 0x3986400900c7, 0x27998640070068, 0x6163fb86400a0027, 0x3186c00c0108, 0x578e86c01e0046, 0x4175286c01b0025, 0x5fab886c0090048, 0x4972fc86c0090027, 0x692e8a86c00a0027, 0x25138740090047, 0x52318740150046, 0x1777487400c0025, 0x857068740240026, 0x78387c0130087, 0x6da487c0280047, 0x4773c87c0150026, 0x926f187c0330026]
private def p38 : Array ℕ := #[0xb00ac87c0370025, 0xbe6c587c04b0025, 0x82f8840090088, 0x49ed8840180046, 0x13d8f8840100047, 0x860ce88402a0025, 0xb05908840360026, 0x10d66e8840570025, 0x5088c0090108, 0x8ae88c0090088, 0x33bf88c00f0047, 0x377088c0070068, 0x6a70988c01b0025, 0xb7608940160047, 0x321128940100025, 0x885a88940250025, 0xf8dd589404c0026, 0x3d8789c00a0047, 0x575e89c0180046, 0x5870b89c01f0026, 0x97e2e89c0340026, 0xd069389c0360026, 0x67558a40070048, 0xbd778a401b0047, 0x44ce48a400a0047, 0xa76b48a40420025, 0x474f8ac02a0046, 0x3b7188ac0150026, 0xe06738ac0640026, 0x168b400a0189, 0x528b400c0108, 0x47478b40070068]
private def p39 : Array ℕ := #[0x64cf8b40180047, 0x487038b40240025, 0x7f6cc8b40390026, 0x7438bc0100067, 0x6e188bc00c0047, 0x79b28bc0100047, 0x188c400a0189, 0x608c40070189, 0x4c58c400a0087, 0x6008c40130088, 0x48728c400f0047, 0x62498c40150047, 0x3dc538c400f0025, 0x626d98c40180026, 0x73a718cc01f0026, 0x906a38cc0390025, 0x17c008d40130047, 0xd978d8d40520025, 0xda48dc0090088, 0x7b368dc0180046, 0xa26818dc0340025, 0xb566e8dc0400025, 0x40f08e40090067, 0x7fb18e40180046, 0xa167a8e40390025, 0x535d8ec01b0046, 0xa36708ec05a0025, 0x70b8f40150066, 0x2300d8f40070048, 0x1f8fc00a0189, 0x61a88fc0100046, 0x63ca8fc0070089]
private def p40 : Array ℕ := #[0xb6f88fc01b0046, 0x6569e8fc0240025, 0x29040040249, 0x7cd90400c0087, 0x46f790401e0046, 0x601a90400f0047, 0x919d9040180046, 0x256d69040150025, 0x3e5290c0150046, 0x56ee90c01b0047, 0x286cb90c0070048, 0x3d6b690c0160025, 0xa065390c0340025, 0xd761c90c0600026, 0x17158290c0090026, 0x36e89140130046, 0x9a399140060069, 0x296c291400f0025, 0x409219140090048, 0xc36289140390025, 0x891c0070189, 0x8f91c0060109, 0x55a391c0100046, 0x156ce91c00a0026, 0xba62991c02d0026, 0x9240070309, 0x32a9240100087, 0x2ffd92400c0046, 0x71f0792401f0025, 0x48a92c0130087, 0x36d092c00f0046, 0x3f6d92c00c0047]
private def p41 : Array ℕ := #[0x51e292c01e0047, 0xa80492c0180047, 0xd45ff92c0390026, 0xf75dc92c0400026, 0x6cb93400f0067, 0x96e9340130088, 0x71d893400f0047, 0xa6c193401f0047, 0xaa6219340540025, 0x2e593c003010a, 0x4a793c00f0087, 0x17fd93c0060068, 0x4f5c93c0130047, 0x5baa93c0250046, 0x5f66493c0180026, 0xa675893c0330026, 0xee5d593c0610025, 0x9494400c00c8, 0x6529440150087, 0x1ce194400c0046, 0x7d8f9440100047, 0x4b67094401e0025, 0xe55d69440390026, 0xc39540090108, 0x9a89540100088, 0x5ccd95401e0046, 0x76a49540100047, 0xf0b109540390025, 0x4a5095c0100047, 0x96c3495c0390025, 0xdeab195c04c0026, 0x14696400700c8]
private def p42 : Array ℕ := #[0x42596400f0087, 0x2aa2296400f0048, 0x5e63d9640180025, 0x2e296c0040109, 0x3465f96c0150025, 0x11a7ef96c04b0026, 0x3797400c0108, 0xf2897400f0088, 0x46879740160047, 0x6d61e9740310026, 0x1125799740420026, 0xbd897c0070088, 0x268197c00f0046, 0x67b897c01e0046, 0x36b3997c0150025, 0x159840070189, 0x56769840150047, 0x62ff198401b0025, 0x925e998401e0026, 0xb598c00c00c7, 0x8bc98c00f0088, 0x367098c0150046, 0x11855b98c0390026, 0x17050398c00a0026, 0x59940070209, 0x766499401b0046, 0x1d64e99400c0025, 0x3363899400f0026, 0x6f5fc9940070038, 0x3f994d9940090027, 0x465f99c01b0046, 0xae5b599c0600025]
private def p43 : Array ℕ := #[0xf057399c0460025, 0xf643299c0540026, 0x65b9a40130066, 0xa399a400a0088, 0x2ef69a400a0046, 0x3c75a9a40150026, 0x2c9ac00f0108, 0x3c6179ac0100026, 0x64b9b40100087, 0x92919b40150047, 0x13ed59b400a0048, 0x3061b9b401b0025, 0xad59e9b402d0026, 0xd55769b40450025, 0x3df9ce9b400a0027, 0x3d4cb9bc00a0047, 0xa05a39bc0280026, 0x29c4006030a, 0x7d9c40040129, 0x86339c40240046, 0xaece9c400c0047, 0x6c3599c40220025, 0x815ba9c40250026, 0x7d8e9cc01e0046, 0x4237b9cc0150025, 0x5c5d79cc01b0026, 0xe59d400a00c8, 0x2209d40090109, 0x41e9d40090087, 0x2d5fe9d40070037, 0x645c79d402d0026, 0x4e89dc0160087]
private def p44 : Array ℕ := #[0xd859dc0100067, 0x1d849dc0090088, 0x10751c9dc0540025, 0x3b049e40180046, 0x7eb19e40240047, 0x124ce9e400a0048, 0xdd53e9e40400026, 0xec52f9e40520026, 0x1819ec00700c9, 0x8899ec00f0088, 0x193c9ec0060089, 0x460f9ec00c0047, 0x4d719ec0100047, 0x4207c9ec0100025, 0x5b5b9f400f0046, 0x88799f401e0047, 0x565b59f40160025, 0xe751c9fc05b0025, 0x25f9a040090046, 0x410ba040130046, 0x445b7a040220025, 0xe5165a040460026, 0x45efa0c0130046, 0x3e5b5a0c0090047, 0xf64fda0c0460026, 0x1095a140070088, 0x35e8a1400f0046, 0x4c950a140150025, 0x95556a140340026, 0x107895a140460026, 0x39aa1c00a0087, 0x5e3a1c00f0087]
private def p45 : Array ℕ := #[0x217ca1c0090089, 0x5d40a1c02a0046, 0x9364a1c01e0047, 0x4a599a1c0160025, 0x4dbbda1c0150026, 0x7dabba1c01e0025, 0x9754ca1c01f0026, 0x1da240090188, 0x6224a240060048, 0x6fada240240046, 0x6ba5ca240250026, 0x78563a2402a0026, 0x8c54fa2402d0025, 0xd050ba240520025, 0x849a2c00a0067, 0xbc517a2c0540026, 0xd1778a2c04f0025, 0x1a3430a2c0070027, 0xda3400a0188, 0x283fa3400f0047, 0x6beca340240046, 0x31cfca340090048, 0xc9502a340520025, 0x45bfa3c0180046, 0x52571a3c0150025, 0x6855ba3c0220025, 0x66a4400700c7, 0x6b7a4400600c9, 0x25b9a4400c0047, 0x3e57da440160026, 0x451c5a440130025, 0xd44e7a440370026]
private def p46 : Array ℕ := #[0x694a4c0150087, 0x8e6a4c0130087, 0x7a98a4c01b0047, 0x95aaa4c0220046, 0x4b568a4c01f0025, 0x56a540070108, 0x2aea54003018a, 0x5aba540070067, 0x2158aa5400c0026, 0x3a571a540130025, 0x58553a540180026, 0x8f51ca5404f0025, 0xe44c7a540420026, 0x5a3a5c00a0087, 0x3465a5c00a0047, 0x559ea5c00f0047, 0x1eaa6400f0087, 0x833dda6402d0026, 0x239362a6400a0026, 0x68a6c004018a, 0x4a7ba6c00c0047, 0x758ca6c0160047, 0x11582a6c00a0025, 0xb64dda6c0310026, 0x450a7400a0088, 0x7d4a7400f0087, 0x3adda7400a0046, 0x8c4ffa740220026, 0xa24e9a740400025, 0x57ba840070088, 0x5927a840240046, 0xa64d5a840520025]
private def p47 : Array ℕ := #[0x67b6a8c0070068, 0xbccaa8c00c0047, 0x6a6a940150088, 0x5566a940240046, 0xb425a9401e0047, 0x52519a940250026, 0xeed1aa9405a0025, 0x563a9c00c0067, 0x5144a9c0100046, 0x5a4aa9c00c0047, 0x8e7fa9c0160047, 0x8b4d8a9c0370025, 0x6aa40070188, 0x290aaa400c0047, 0x47cdaa40130046, 0x6cb7aa40180047, 0x362afaa400f0025, 0x553aac0100066, 0x9d6aac00f0087, 0x6a4e9aac01f0026, 0x92ae8aac02d0026, 0xb9ab40070109, 0x5b4ab40130087, 0x2549ab40100046, 0x9542ab40070048, 0x553bbab40090037, 0x8ec1fab40360025, 0x57abc00a00c8, 0xa98abc0130066, 0x110aabc00a0088, 0x453fabc0100046, 0x7fe6abc00f0046]
private def p48 : Array ℕ := #[0xbf10abc01e0047, 0x11532abc0070048, 0x67abac400f0047, 0x3ac63ac40100026, 0xd7464ac406a0025, 0x12f40cac404c0025, 0xc5acc0090109, 0x552eacc0150046, 0x4a4e9acc0130025, 0x8a4a9acc0240026, 0xe444facc0370026, 0x12ad40090189, 0x2b5ad40150087, 0xf03ad40090068, 0x38d9ad400c0046, 0x59b8ad40160046, 0x6525ad40130047, 0x6a7aad40070067, 0xa521ad40100046, 0xaadc003024a, 0x799adc00c0067, 0x895adc004010a, 0x4b46adc0220046, 0x2128cadc00f0048, 0x2fae40100108, 0x2d2ae400c0087, 0x6b3cae401f0046, 0xc50fae400f0047, 0x9d47eae40330025, 0x513aec0070088, 0x283baec003010a, 0x2e62aec0090088]
private def p49 : Array ℕ := #[0x5b35aec0180046, 0x5d4b6aec0250025, 0x734a0aec0390025, 0xaa469aec04c0026, 0x538d64aec00c0026, 0xa65a0af40340025, 0x29db0baf40090027, 0x2bf24caf400a0027, 0x49aafc00a0087, 0x5ed6afc0150047, 0xfb040090128, 0x30cb0400a0087, 0x4fbb0400f0066, 0xe01b040090087, 0x7143b040150046, 0x7a49b0401f0046, 0x5c7f33b0400a0026, 0x24f1b0c0160046, 0x8ffeb0c01b0046, 0xa744cb0c02d0026, 0x12b3c8b0c04b0025, 0xe040bb1404f0025, 0x2a24bfb1400a0026, 0x51b1c0070108, 0x3a8b1c00f0088, 0x1c4c7b1c0100025, 0x53490b1c0180026, 0x1129b2400c0088, 0x4a2cb240130046, 0x774ab2400a0047, 0x79462b240070038, 0xca060b240450026]
private def p50 : Array ℕ := #[0xce40db240540025, 0x1053d6b240460026, 0xbb2c006030a, 0x41b2c00c0108, 0x12c23b2c00f0047, 0x5747cb2c0160026, 0xcb340090209, 0x44c7b340130046, 0x9043bb340330025, 0xdd3eeb340370026, 0xf23d9b340460026, 0x8bb3c0090108, 0x4249b3c01e0046, 0x54beb3c0100047, 0x2f494b3c0130025, 0xc83fbb3c0400025, 0x10ab4400900c8, 0x704b440130087, 0x7e8cb4401e0047, 0x9863b4401f0047, 0x26495b440100025, 0x68453b440250025, 0x81ee4b4401f0025, 0x4b3b4c0160087, 0x5238b4c00c0047, 0x6723b4c0090047, 0x5445fb4c01e0025, 0x57f06b4c0090036, 0x4abb5400c0087, 0xcf49b540180046, 0x9f40cb540330025, 0x4a3b5c0070067]
private def p51 : Array ℕ := #[0x3f4ab5c0090046, 0x2c477b5c0100025, 0x81b6400c00c7, 0x5496b6400a0047, 0xa491b640160047, 0x18483b6400a0025, 0x88cb0b6402a0026, 0xc83d3b640390026, 0x122379b6404b0026, 0x1b6c0070249, 0x1cb6c006020a, 0xb9ddb6c01e0046, 0x30463b6c0100025, 0x51442b6c0180025, 0x8b740090188, 0x36d1b740090088, 0xbd923b7402d0025, 0xd14f5b740400026, 0x62be5fb7400c0026, 0x93b7c004020a, 0x483b7c0090087, 0x3c4bb7c00c0046, 0x6969b7c00f0047, 0x8205b7c0220046, 0x81402b7c02a0025, 0x70b8400a0109, 0x47bb840150087, 0x7474b840240047, 0x9472b840160046, 0x16465b840070048, 0xc9763b8404c0025, 0x473b8c00a0067]
private def p52 : Array ℕ := #[0x4820b8c0040089, 0x4a96b8c00a0047, 0x546eb8c0180046, 0x89c0b8c0130046, 0x1050b9400c0087, 0x3468b9401f0046, 0x3a431b940100026, 0x116355b9404f0026, 0x394cb9c0090047, 0x70abb9c0180047, 0x7f06b9c0150046, 0xc0a6b9c01b0047, 0x2443fb9c00c0025, 0x35b65db9c00a0026, 0x80cba400f0067, 0xaefbba40180046, 0x3e41dba40100025, 0x69668ba40280025, 0xa2bac00c0108, 0x4314bac00f0047, 0xa1d3bac01b0047, 0x3f68abac0160026, 0xcf384bac0720025, 0x3565e9bac00c0026, 0x118bb40070109, 0x44bbb40070067, 0xa53a6bb405b0025, 0x8300bbc01b0046, 0x117e3bbc0060048, 0x49e356bbc00a0027, 0x3bc40090209, 0x8433bc40100047]
private def p53 : Array ℕ := #[0x513eabc402d0025, 0xf6345bc40420026, 0x82bcc00900c8, 0xebbcc00a00c7, 0x3c46bcc0090089, 0x642dbcc01b0046, 0x2740cbcc0160025, 0x2e95abcc0070047, 0x3880abbcc00a0027, 0x7abd400a00c8, 0x1e2bd40070109, 0x9bdc00a0188, 0x1eccbdc0070088, 0x641dbdc00f0046, 0x1be40090248, 0x3418be400f0046, 0x6550be40250047, 0xe683be400f0048, 0x673b4be401b0026, 0xa6375be40220026, 0x4d33bec0130046, 0x640dbec01f0047, 0x3a3d9bec00f0025, 0x5700bbec01e0026, 0xe6d05bec0570025, 0xbf40090309, 0x40bbf40130087, 0x681bf400a0088, 0x7e38dbf40250025, 0x304fbfc0160046, 0x83fbbfc0240046, 0x3e3c5bfc01f0025]
private def p54 : Array ℕ := #[0x458aabfc00a0048, 0x7f384bfc0250026, 0x3fbc040090067, 0x3533c0400c0047, 0x42bcc040090047, 0x42c0c0100108, 0x3f3c0c00c0066, 0x33f0c0c00a0047, 0x86c0ac0c0330025, 0x8f364c0c0400026, 0xcea87c0c0370026, 0x175c1400400c9, 0x4f9c140100087, 0x23e9c1400a0046, 0x43e7c1400c0047, 0xb3e0c140180047, 0x2e3bdc140150026, 0x12a7c1c00c0068, 0x43dfc1c0280046, 0xa933ac1c0450025, 0x1f31f0c1c0070027, 0x3dbc2400a0087, 0x23d9c240090047, 0x53388c240150026, 0x7f35cc240340025, 0xe07e7c240460025, 0x4c2c0070249, 0x83cbc2c01e0046, 0x26b0fc2c00f0025, 0xb6809c2c0390025, 0xd92fac2c0360026, 0x33c8c340090047]
private def p55 : Array ℕ := #[0x58b2c340130047, 0x2b3a0c3400c0026, 0x576fc3c0060048, 0xb3b8c3c01e0047, 0x6284dc3c01f0025, 0x6f354c3c0370025, 0x8a7c4400400c9, 0xb1dc4400f0087, 0xefbc4400c0088, 0x33b8c440160046, 0x43b7c440090047, 0x3c7549c440090026, 0x89c4c00a00c8, 0x1b398c4c0070037, 0x8932ac4c0250026, 0x3abc540180087, 0xbdfc540060088, 0x1c5c0060309, 0xa6c5c00c00c8, 0x2752c5c0090047, 0x39bc640070067, 0x3c74c640060089, 0xb02ebc640610025, 0x24ccc6c0040089, 0x5e38c6c0180046, 0xdb2b8c6c0460025, 0x8e0c740100066, 0x35fec740160046, 0x144b2c740090047, 0x5c32fc740330025, 0x8e2fdc740250026, 0x117274c740460025]
private def p56 : Array ℕ := #[0x11c7c0090209, 0xa02e3c7c04f0025, 0xff284c7c0420026, 0x1e1a3fc7c00a0026, 0x12a8c840060088, 0xb22c9c840390025, 0x107274c8404c0026, 0x2e1bc8c00c0046, 0x636dc8c0220046, 0x4c327c8c0160026, 0x498ec9401b0047, 0x88b8c940100046, 0x363c9c0100087, 0x3360c9c00c0046, 0x921fc9c0220047, 0x35bca40160087, 0x3c31fca401e0025, 0x942c7ca40250026, 0x2351cac00a0046, 0x734ccac01f0046, 0x80d5cac00a0047, 0x4930acac0180025, 0x9dc8ecac0360026, 0x11a239cac0460026, 0x67ecb40070088, 0x602ebcb401f0025, 0x10cbc0070189, 0x343cbc00a0066, 0x433fcbc0150047, 0x113230cbc0450025, 0x8cc40070188, 0x2339cc40150046]
private def p57 : Array ℕ := #[0x30c2cc40100046, 0x8f81cc40180047, 0x2e30dcc400c0025, 0xde25dcc40630026, 0xccc0070309, 0x333ccc0150087, 0x46eccc0100087, 0x7575ccc00f0047, 0xeb248ccc04c0025, 0x32bcd400f0087, 0x8e9cd40090087, 0x4813cd40150046, 0x70aecd40100047, 0x75040cd40240026, 0xc126acd40370026, 0x1d8504cd40060028, 0x18ecdc00600c9, 0x4c7cdc0100087, 0x3e33cdc00f0047, 0x4874cdc00c0046, 0x631dcdc0180047, 0x9c3ecdc0220046, 0xce40060309, 0xa5ce400600c8, 0xe6bece400c0047, 0x6d2aece40360025, 0x54cf09ce400c0027, 0x9dcec00a00c8, 0x3badcec0160047, 0x1f2f4cec0070048, 0x3241ccec00c0047, 0xe822bcec0420026]
private def p58 : Array ℕ := #[0x11a0becec04c0025, 0x45c268cec0090027, 0x493e7fcec00a0027, 0x3308cf40070047, 0x82fbcfc0160047, 0x61653cfc0250025, 0xcb238cfc0310026, 0x85d0400f00c8, 0x40aed040100046, 0xbe5dd040180047, 0x2a2c9d0c0090026, 0x1261cdd0c04c0026, 0x2ebd140090066, 0x5421d140220046, 0x84267d140360025, 0xb023bd140240026, 0xf21f9d140540026, 0x21b0d0d140070027, 0x6dd1c00900c8, 0x2e3d1c0130087, 0x22e1d1c00f0046, 0x5a289d1c0250025, 0x7c7d240130088, 0x830d240070087, 0x32d8d240100047, 0x5de9d2400f0047, 0x8e40d2401f0046, 0x1159ad240060069, 0x302abd2400c0026, 0x67274d240390025, 0x4ac1e0d2400c0026, 0x684d2c0100088]
private def p59 : Array ℕ := #[0x3a32d2c0130046, 0x18810d2c0130046, 0x3d296d2c0220025, 0x7425fd2c0340026, 0xccf90d2c0460026, 0x4c9fd340100046, 0xa04bd3401e0046, 0x132b8d340090026, 0xb8213d340400026, 0x4dd3c00c00c7, 0x3fed3c00a0088, 0x8996d3c01e0046, 0x9b220d440360026, 0xdecf0d440540025, 0x178d4c00400c9, 0x592d4c00c0087, 0x32b0d4c01e0046, 0x5f4769d4c00c0026, 0x2b46d540040089, 0x52a6d540130046, 0x26285d5400a0025, 0xf71b4d540570025, 0x123188d540460026, 0xd5c00a0309, 0x2a3d5c00700c8, 0xa8bd3d5c02d0026, 0xb56dad5c0060048, 0xf0a50d5c04b0025, 0x52d6400f0108, 0x5ced6400700c8, 0x28c0d6400a0047, 0x415cd640160046]
private def p60 : Array ℕ := #[0x5c6ed640130047, 0x8509d6401f0047, 0x4ecf7d640130025, 0x6123ad640220026, 0x293d6c0070067, 0x2b2ed6c0060068, 0x9ca94d6c0310025, 0xbb1d8d6c0420025, 0x6285d7401b0046, 0x6636d740130046, 0x2ac39d7400f0026, 0x44247d740180026, 0x72ab6d740240025, 0xf4197d740600025, 0x283d7c00c0087, 0x931f0d7c0340025, 0x103a1dd7c0460025, 0x4dbb5ed7c0090027, 0x519d69d7c00a0027, 0x5d8400a0188, 0x956d840100088, 0x127ad840070088, 0x4277d840130046, 0x6b7bd840150046, 0x7b98d8401b0046, 0x1261ad840130048, 0x1eafad8400c0025, 0x32249d8400f0025, 0x7f1fcd8402d0025, 0xcc1afd8405b0026, 0x2ad8c0070129, 0x89ad8c0100067]
private def p61 : Array ℕ := #[0xcdd4d8c0160047, 0x10516ed8c04c0025, 0x26bd940100087, 0x478d9400f0087, 0x43a2d940160046, 0x588dd940090068, 0x57214d9401f0025, 0xdc18fd940390026, 0x107164d940420025, 0x530290d9400a0026, 0x2cd9c004020a, 0x1febd9c00c0047, 0x43220d9c0180025, 0x671fcd9c0070048, 0x901d3d9c0240026, 0xb3a4dd9c0370026, 0xdd186d9c0570025, 0xee175d9c04c0025, 0x13bda4006018a, 0x6edda400c0088, 0x2f22cda400a0026, 0xc9192da40360026, 0x116145da40450026, 0x64dac0090109, 0x3c28dac0100046, 0xb519edac0250026, 0x5467b7dac00a0026, 0xa241db40180046, 0x13b110db40400026, 0xcdbc00a0188, 0x243dbc00f0087, 0x65ddbc0090087]
private def p62 : Array ℕ := #[0x28a7dbc0070088, 0x337bdbc0150046, 0x9b1a8dbc02d0026, 0x12711cdbc04f0026, 0x8dcc0060209, 0x71fdcc0060088, 0x3230dcc0090047, 0x6d9adcc0180046, 0x977fdcc00c0046, 0xb2181dcc0340025, 0x5dcdd40150087, 0x27aa1dd400a0047, 0xe014bdd40360026, 0x11c10fdd40520026, 0x35eddc0090067, 0x778ddc0150087, 0xb7dddc00c0088, 0x2221ddc00c0046, 0x7d2fddc0150047, 0x9463ddc0100047, 0x9706ddc00a0048, 0x481dbddc0280025, 0xf4b07ddc0420025, 0x842de40060088, 0x6215de400c0047, 0xa838de401f0047, 0x1e1fdde40090026, 0x731a8de40250025, 0xc3158de40570026, 0x45cdec00c0087, 0x6762dec00a0046, 0xa5badec01f0046]
private def p63 : Array ℕ := #[0xe205dec01b0047, 0xaf164dec0450025, 0x481df40100087, 0x4f90df40150046, 0x70c9df401b0046, 0x12e47df40060048, 0x59f3bdf401f0026, 0xdd12edf405a0025, 0x14dfc00a0189, 0x5fdfc00900c7, 0x10c7dfc00a0068, 0x3f89dfc00c0046, 0x41ffdfc0070068, 0x6446dfc0160046, 0x25b02dfc0090047, 0x4a1b9dfc0180025, 0x5f7fe040090047, 0x261d5e040070037, 0x95c79e040280026, 0x6463e0c0100047, 0xed37ce0c0400025, 0x1040efe0c0540025, 0xb0e1400c00c8, 0x5f9ce140150046, 0x6947e1401e0047, 0x211cae1400a0026, 0x351b6e140160025, 0x4b1a0e140130026, 0x6c17fe1401f0026, 0xe4e1c003024a, 0x96c6e1c01f0046, 0xd1112e1c0340026]
private def p64 : Array ℕ := #[0x6c7e2400a0067, 0xff0dce240400025, 0x13d5f3e2404b0025, 0x157084e240070027, 0x5af2e2c00a0047, 0x93140e2c02a0026, 0x13809be2c04b0026, 0x51e340060189, 0x69162e340340025, 0xb9739e340460025, 0x3de3c0070189, 0x4b97e3c0160046, 0x1c693e3c0090047, 0x81142e3c0330025, 0x56ce440160088, 0x5648e440130046, 0x613d0e4401e0026, 0x5915ae4c0280026, 0x2e6e5400c0088, 0x31a8e540090046, 0x4cbae540160047, 0x61a5e540180046, 0xa6f6e5401b0046, 0x5963ee540220025, 0xa9c15e540340026, 0x635e5c00c0087, 0x82d6e5c01f0047, 0xe10c2e5c0400026, 0x11808be5c04b0026, 0x4197e6400a0046, 0x4de5e640040089, 0x6a131e6402a0025]
private def p65 : Array ℕ := #[0x58e6c0090108, 0x320e74003010a, 0x4cf4e7400a0047, 0x7f0de7401b0047, 0x9a0f1e7404c0025, 0xd10bae740730025, 0x108083e7404b0026, 0x156e7c0090109, 0x85ee7c0100087, 0x194de7c00a0088, 0xa2b4e7c01e0047, 0xdc9e840090068, 0x180ae8400400c9, 0x7660e8401f0046, 0xa171e8401b0047, 0x28153e8400c0026, 0x7d0fee840450025, 0x2adecde840090026, 0x2aee8c00f0087, 0x484ae8c0100046, 0x6ef6e8c0250046, 0x31ce56e8c00a0026, 0x3db6e9400f0046, 0x46bce9400a0046, 0x5d4be940060068, 0x7164e9401f0046, 0x970d4e940310025, 0x28e9c00a0108, 0x7f3e9c00a0087, 0x1441e9c0090088, 0x415fe9c0100047, 0x815be9c0070068]
private def p66 : Array ℕ := #[0x3612de9c01b0025, 0x49de6e9c0090047, 0xa90bae9c0310026, 0x3d1ea40090087, 0x43a0ea400f0046, 0x48113ea40130026, 0xaccfdea40360025, 0xb10aaea404f0026, 0xe8073ea404b0025, 0x4d7eac00a0088, 0x3150eac0150046, 0x6bf7eac00f0046, 0x95dceac0130047, 0xa149eac01e0047, 0x50103eac0240026, 0xf505eeac0070027, 0x1d2eb40090109, 0x5146eb40160046, 0x3c10feb40180025, 0xa0bbeeb40370026, 0xcb080eb40640025, 0x63c064eb400a0026, 0x3ef6ebc00a0047, 0x2ed63ebc00f0025, 0x76be0ebc02d0025, 0x8eb5febc0220025, 0xd806bebc04b0026, 0x2dec400a0108, 0xd2ec400900c7, 0x9132ec40070047, 0xe12dec40100047, 0x52e9fec40090047]
private def p67 : Array ℕ := #[0x3bdaecc00a0046, 0x5ff2ecc01f0046, 0x89c8ecc0240046, 0x4d0e6ecc0150026, 0x101032ecc0520025, 0x9afaed40220047, 0xa883ed401f0046, 0x390f2ed400c0026, 0x5a0d1ed40160026, 0x74aedc0090088, 0x3120edc0130046, 0x99b7edc0160047, 0x250feedc00f0025, 0x670bcedc0330025, 0x682c8edc0090047, 0x9e085edc0370026, 0xdcee400a0109, 0xd8043ee40450025, 0x144fd6ee40420026, 0x668ab2ee400a0027, 0x389eec0100087, 0x54beec0090088, 0x35a2eec00c0046, 0x410feec0090047, 0x8e94eec0220046, 0x81092eec02d0026, 0xb805beec04b0025, 0x84ef40060109, 0x5106ef400a0047, 0x6addef40060048, 0x87deef40150047, 0x80befc003012a]
private def p68 : Array ℕ := #[0x2c14efc00f0046, 0x50feefc01f0046, 0x8650efc0220046, 0x57598efc01b0026, 0xc7dc5efc0360025, 0xd63deefc0390026, 0x3a0c1f040180025, 0xa8053f0404b0026, 0x60edf0c0250046, 0x6714f0c0160047, 0x26be0f0c0090048, 0x9fdddf0c0310026, 0xb0043f0c0330026, 0x154f1400a00c8, 0x988f1400c0088, 0x90e2f1401b0047, 0x120d9f140150046, 0x349dbf1400a0047, 0xcd01ef140330026, 0x26792ef140090026, 0x416f1c0090087, 0x5633f1c0160046, 0x75c8f1c0220046, 0x2a0b9f1c00f0026, 0x9804bf1c04b0025, 0xb902af1c0360025, 0x4488f2401f0046, 0x140c7f240130047, 0x349f2c00c0087, 0x5bff2c00f0067, 0x628f2c00700c8, 0x8d19f2c01f0047]
private def p69 : Array ℕ := #[0x5d076f2c01e0025, 0x7b058f2c0280025, 0xc063af2c0340025, 0xef34004024a, 0x27a4f3400a0046, 0x40c7f3400f0046, 0x60c5f3401e0047, 0x6962f340220046, 0x88043f3404b0025, 0xf3c0070309, 0xff3c0060189, 0xc3f3c00700c8, 0x5dcf3c00c0088, 0x2616f3c00a0046, 0x5e065f3c0340025, 0xcbff7f3c0420025, 0x643a7ff3c00c0027, 0xe44f4400a0088, 0x70b4f440130047, 0x5cfcf4c0220047, 0x129a9df4c04f0026, 0x6cf5400c0108, 0x597f5400a0088, 0x80a3f5401f0047, 0x6fdc5f5401e0026, 0x32e9f5c0070089, 0x81d6f5c0180046, 0x6603df5c01e0025, 0xc8fdaf5c0630025, 0x41f65cf5c00c0027, 0x9bf6400700c8, 0x27fbf640060068]
private def p70 : Array ℕ := #[0x5096f640220046, 0x8444f640130047, 0x36065f640100026, 0x15f6c0090189, 0xedf6c00a0109, 0x6f9f6c00f0087, 0x57f0f6c0150047, 0x252f7bf6c00a0027, 0x9082f7400f0046, 0xc3fc7f740280026, 0xe7841f7404f0026, 0x10af7c003012a, 0x8a2f7c00600c9, 0x3080f7c00c0047, 0x807bf7c0180047, 0x2db69f7c0100026, 0x3b8bf8401b0046, 0x9bfdff8402a0026, 0x109f71f840400026, 0x73f8c00f00c7, 0x5b81f8c0160046, 0x9aabf8c01e0046, 0x43792f8c0060038, 0x87febf8c0220026, 0x6bf9400700c8, 0x4067f940100046, 0xc0faaf9404c0025, 0x63f9c00700c8, 0x72d2f9c0250046, 0x8bfd7f9c0280026, 0x5bfa400c00c7, 0x196fa400400c9]
private def p71 : Array ℕ := #[0xc3484fa40340026, 0x53fac00700c8, 0x4af9fac0090046, 0x51629fac01f0025, 0x6efe4fac01b0026, 0x4bfb400a00c7, 0x4cefb40040109, 0x666cfb40150047, 0x4d760fb40180026, 0x57549fb40150025, 0xb2f98fb40330026, 0xff1c2fb40570026, 0x43fbc00900c7, 0x38bfbc00c0087, 0x5dc7fbc0160047, 0x14db8fbc00c0048, 0x31012fbc0070037, 0x454eafbc0180026, 0x358dfc40090046, 0x5efdcfc401f0025, 0x34ffefcc0180026, 0x5c3baafcc00c0026, 0x4789fd40040069, 0xaff7bfd40390025, 0x570fe400a0066, 0x7014fe40150047, 0xacfec002030b, 0x600dfec0160046, 0x6ed1fec0100047, 0xbdf55fec0370026, 0xbff40070128, 0xc8ff40060109]
private def p72 : Array ℕ := #[0x1145ff400c0088, 0x427dff40100047, 0x413affc0180047, 0x14feeffc00c0025]
def atRow (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 36 then (if j < 18 then (if j < 9 then (if j < 4 then (if j < 2 then (if j < 1 then p0 else p1) else (if j < 3 then p2 else p3)) else (if j < 6 then (if j < 5 then p4 else p5) else (if j < 7 then p6 else (if j < 8 then p7 else p8)))) else (if j < 13 then (if j < 11 then (if j < 10 then p9 else p10) else (if j < 12 then p11 else p12)) else (if j < 15 then (if j < 14 then p13 else p14) else (if j < 16 then p15 else (if j < 17 then p16 else p17))))) else (if j < 27 then (if j < 22 then (if j < 20 then (if j < 19 then p18 else p19) else (if j < 21 then p20 else p21)) else (if j < 24 then (if j < 23 then p22 else p23) else (if j < 25 then p24 else (if j < 26 then p25 else p26)))) else (if j < 31 then (if j < 29 then (if j < 28 then p27 else p28) else (if j < 30 then p29 else p30)) else (if j < 33 then (if j < 32 then p31 else p32) else (if j < 34 then p33 else (if j < 35 then p34 else p35)))))) else (if j < 54 then (if j < 45 then (if j < 40 then (if j < 38 then (if j < 37 then p36 else p37) else (if j < 39 then p38 else p39)) else (if j < 42 then (if j < 41 then p40 else p41) else (if j < 43 then p42 else (if j < 44 then p43 else p44)))) else (if j < 49 then (if j < 47 then (if j < 46 then p45 else p46) else (if j < 48 then p47 else p48)) else (if j < 51 then (if j < 50 then p49 else p50) else (if j < 52 then p51 else (if j < 53 then p52 else p53))))) else (if j < 63 then (if j < 58 then (if j < 56 then (if j < 55 then p54 else p55) else (if j < 57 then p56 else p57)) else (if j < 60 then (if j < 59 then p58 else p59) else (if j < 61 then p60 else (if j < 62 then p61 else p62)))) else (if j < 68 then (if j < 65 then (if j < 64 then p63 else p64) else (if j < 66 then p65 else (if j < 67 then p66 else p67))) else (if j < 70 then (if j < 69 then p68 else p69) else (if j < 71 then p70 else (if j < 72 then p71 else p72))))))))[i%32]?.getD 0
private def offset0 : Array ℕ := #[0xc000c000600060001000100000000, 0x230023001c001c0015001500110011, 0x37003700310031002f002f002a002a, 0x4a004a0048004800430043003e003e, 0x5e005e0059005900550055004e004e, 0x710071006a006a0065006500620062, 0x86008600840084007f007f00760076, 0x9d009d0098009800950095008f008f, 0xae00ae00aa00aa00a800a800a400a4, 0xbe00be00b900b900b700b700b200b2, 0xd100d100cc00cc00c600c600c200c2, 0xe100e100db00db00d700d700d500d5, 0xf600f600ef00ef00ec00ec00e700e7, 0xff00ff00fe00fe00fc00fc00fa00fa, 0x10f010f010b010b0106010601030103, 0x12a012a01200120011b011b01150115, 0x13c013c013a013a0133013301320132, 0x14d014d014501450143014301420142, 0x15a015a015901590154015401510151, 0x1760176016f016f0168016801610161, 0x18a018a01840184017f017f017a017a, 0x19d019d01970197018f018f018b018b, 0x1af01af01ab01ab01a501a501a201a2, 0x1be01be01bb01bb01b601b601b201b2, 0x1d301d301ce01ce01c601c601c501c5, 0x1e401e401e201e201df01df01d901d9, 0x1f401f401f001f001ea01ea01e901e9, 0x20202020200020001fb01fb01f601f6, 0x21c021c0217021702130213020d020d, 0x22f022f022a022a0225022502200220, 0x2430243023c023c0239023902350235, 0x2540254025202520249024902480248]
private def offset1 : Array ℕ := #[0x2610261025d025d025a025a02570257, 0x26c026c026602660264026402620262, 0x27802780276027602720272026e026e, 0x28902890285028502810281027d027d, 0x29a029a0298029802920292028d028d, 0x2b002b002a902a902a402a4029d029d, 0x2c702c702c402c402be02be02b502b5, 0x2db02db02d602d602d302d302cc02cc, 0x2eb02eb02e902e902e602e602de02de, 0x2fa02fa02f602f602f302f302f002f0, 0x3150315030f030f0304030402fd02fd, 0x32903290324032403220322031b031b, 0x33b033b0339033903320332032c032c, 0x34803480345034503410341033e033e, 0x354035403520352034e034e034d034d, 0x3670367035f035f035c035c03580358, 0x37b037b03750375036f036f036b036b, 0x3880388038603860381038103800380, 0x39c039c0395039503920392038b038b, 0x3ac03ac03a903a903a403a403a103a1, 0x3be03be03b803b803b503b503b003b0, 0x3cc03cc03c803c803c603c603c003c0, 0x3dc03dc03d803d803d203d203cd03cd, 0x3ef03ef03ec03ec03e803e803e003e0, 0x400040003fe03fe03fb03fb03f503f5, 0x4120412040c040c0409040904040404, 0x426042604220422041c041c04150415, 0x4330433042e042e042d042d04290429, 0x4400440043a043a0438043804350435, 0x4540454044f044f044c044c04470447, 0x4690469046504650460046004580458, 0x47904790476047604730473046e046e]
private def offset2 : Array ℕ := #[0x48d048d0487048704810481047d047d, 0x49b049b049904990496049604920492, 0x4aa04aa04a404a404a204a204a004a0, 0x4bc04bc04b804b804b204b204ae04ae, 0x4d104d104cd04cd04c804c804c204c2, 0x4e304e304dd04dd04da04da04d604d6, 0x4f204f204f004f004ee04ee04e604e6, 0x4fd04fd04fb04fb04f904f904f604f6, 0x5140514050f050f0508050805020502, 0x529052905240524051d051d05190519, 0x53c053c053705370537053705310531, 0x54b054b0546054605430543053f053f, 0x55e055e0558055805530553054f054f, 0x56f056f056805680566056605620562, 0x57f057f057a057a0577057705710571, 0x5910591058e058e0588058805830583, 0x59e059e059905990596059605920592, 0x5b705b705b205b205ae05ae05a705a7, 0x5cd05cd05c505c505c005c005ba05ba, 0x5dd05dd05d805d805d305d305d005d0, 0x5e705e705e205e205e005e005dd05dd, 0x5fb05fb05f505f505f105f105ec05ec, 0x6130613060b060b0606060606020602, 0x628062806250625061d061d06180618, 0x63706370635063506310631062a062a, 0x64b064b0646064606420642063b063b, 0x65f065f065c065c0657065706500650, 0x6730673066e066e0669066906620662, 0x688068806840684067f067f06790679, 0x69b069b0698069806920692068e068e, 0x6ab06ab06a906a906a206a2069e069e, 0x6bd06bd06b906b906b406b406ae06ae]
private def offset3 : Array ℕ := #[0x6d106d106cb06cb06c506c506c206c2, 0x6e206e206df06df06da06da06d506d5, 0x6f106f106ef06ef06ec06ec06e606e6, 0x700070006fa06fa06f706f706f406f4, 0x70c070c070a070a0707070707040704, 0x71a071a0718071807120712070f070f, 0x73007300729072907240724071e071e, 0x744074407430743073b073b07360736, 0x7520752074c074c074a074a07470747, 0x769076907650765075f075f07560756, 0x777077707720772076e076e076c076c, 0x78e078e0788078807840784077c077c, 0x7aa07aa07a207a2079e079e07930793, 0x7bd07bd07bb07bb07b707b707b207b2, 0x7ce07ce07ca07ca07c407c407c407c4, 0x7e807e807e207e207dd07dd07d707d7, 0x7fd07fd07f607f607f307f307f007f0, 0x80a080a080708070804080408000800, 0x81908190812081208110811080e080e, 0x82708270821082108200820081d081d, 0x83b083b0836083608320832082b082b, 0x8560856085008500849084908430843, 0x86908690865086508600860085b085b, 0x87f087f087b087b0874087408700870, 0x8940894088d088d0888088808860886, 0x8a908a908a308a3089c089c089a089a, 0x8b908b908b508b508b308b308b108b1, 0x8cb08cb08c808c808c308c308be08be, 0x8db08db08d808d808d308d308d008d0, 0x8ec08ec08e508e508e108e108de08de, 0x8f808f808f608f608f408f408f208f2, 0x902090208fe08fe08fa08fa08f808f8]
private def offset4 : Array ℕ := #[0x904]
private def offsetWord (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 2 then (if j < 1 then offset0 else offset1) else (if j < 3 then offset2 else (if j < 4 then offset3 else offset4))))[i%32]?.getD 0
private def offsetAt (x : ℕ) := (offsetWord (x/8) >>> (16*(x%8)))%65536
private def seek (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2308
  | fuel+1, i => if atRow i/1073741824 = b then i else seek b fuel (i+1)
def index (b : ℕ) : ℕ :=
  let k := b%1024
  seek b (offsetAt (k+1)-offsetAt k) (offsetAt k)
def rowOK (i : ℕ) := packedCheck .right 18 PrimeScan.empty (atRow i)
def known := hit atRow index 2308
def b0 := checkedBlock rowOK 0 5
def b1 := checkedBlock rowOK 5 17
def b2 := checkedBlock rowOK 22 1
def b3 := checkedBlock rowOK 23 1
def b4 := checkedBlock rowOK 24 6
def b5 := checkedBlock rowOK 30 1
def b6 := checkedBlock rowOK 31 3
def b7 := checkedBlock rowOK 34 3
def b8 := checkedBlock rowOK 37 3
def b9 := checkedBlock rowOK 40 3
def b10 := checkedBlock rowOK 43 4
def b11 := checkedBlock rowOK 47 3
def b12 := checkedBlock rowOK 50 6
def b13 := checkedBlock rowOK 56 6
def b14 := checkedBlock rowOK 62 2
def b15 := checkedBlock rowOK 64 5
def b16 := checkedBlock rowOK 69 10
def b17 := checkedBlock rowOK 79 7
def b18 := checkedBlock rowOK 86 4
def b19 := checkedBlock rowOK 90 4
def b20 := checkedBlock rowOK 94 1
def b21 := checkedBlock rowOK 95 3
def b22 := checkedBlock rowOK 98 1
def b23 := checkedBlock rowOK 99 8
def b24 := checkedBlock rowOK 107 2
def b25 := checkedBlock rowOK 109 7
def b26 := checkedBlock rowOK 116 1
def b27 := checkedBlock rowOK 117 12
def b28 := checkedBlock rowOK 129 4
def b29 := checkedBlock rowOK 133 1
def b30 := checkedBlock rowOK 134 10
def b31 := checkedBlock rowOK 144 4
def b32 := checkedBlock rowOK 148 10
def b33 := checkedBlock rowOK 158 3
def b34 := checkedBlock rowOK 161 11
def b35 := checkedBlock rowOK 172 1
def b36 := checkedBlock rowOK 173 2
def b37 := checkedBlock rowOK 175 3
def b38 := checkedBlock rowOK 178 2
def b39 := checkedBlock rowOK 180 3
def b40 := checkedBlock rowOK 183 1
def b41 := checkedBlock rowOK 184 14
def b42 := checkedBlock rowOK 198 12
def b43 := checkedBlock rowOK 210 9
def b44 := checkedBlock rowOK 219 1
def b45 := checkedBlock rowOK 220 12
def b46 := checkedBlock rowOK 232 1
def b47 := checkedBlock rowOK 233 6
def b48 := checkedBlock rowOK 239 2
def b49 := checkedBlock rowOK 241 1
def b50 := checkedBlock rowOK 242 11
def b51 := checkedBlock rowOK 253 2
def b52 := checkedBlock rowOK 255 2
def b53 := checkedBlock rowOK 257 11
def b54 := checkedBlock rowOK 268 1
theorem group0 : RowSpan rowOK 0 269 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b0.checked (PrimePower.RowSpan.join b1.checked b2.checked)) (PrimePower.RowSpan.join b3.checked (PrimePower.RowSpan.join b4.checked b5.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b6.checked (PrimePower.RowSpan.join b7.checked b8.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b9.checked b10.checked) (PrimePower.RowSpan.join b11.checked b12.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b13.checked (PrimePower.RowSpan.join b14.checked b15.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b16.checked b17.checked) (PrimePower.RowSpan.join b18.checked b19.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b20.checked (PrimePower.RowSpan.join b21.checked b22.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b23.checked b24.checked) (PrimePower.RowSpan.join b25.checked b26.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b27.checked (PrimePower.RowSpan.join b28.checked b29.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b30.checked b31.checked) (PrimePower.RowSpan.join b32.checked b33.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b34.checked (PrimePower.RowSpan.join b35.checked b36.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b37.checked b38.checked) (PrimePower.RowSpan.join b39.checked b40.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b41.checked (PrimePower.RowSpan.join b42.checked b43.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b44.checked b45.checked) (PrimePower.RowSpan.join b46.checked b47.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b48.checked (PrimePower.RowSpan.join b49.checked b50.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b51.checked b52.checked) (PrimePower.RowSpan.join b53.checked b54.checked))))))
def b55 := checkedBlock rowOK 269 1
def b56 := checkedBlock rowOK 270 13
def b57 := checkedBlock rowOK 283 7
def b58 := checkedBlock rowOK 290 8
def b59 := checkedBlock rowOK 298 2
def b60 := checkedBlock rowOK 300 5
def b61 := checkedBlock rowOK 305 9
def b62 := checkedBlock rowOK 314 13
def b63 := checkedBlock rowOK 327 6
def b64 := checkedBlock rowOK 333 2
def b65 := checkedBlock rowOK 335 2
def b66 := checkedBlock rowOK 337 1
def b67 := checkedBlock rowOK 338 3
def b68 := checkedBlock rowOK 341 1
def b69 := checkedBlock rowOK 342 18
def b70 := checkedBlock rowOK 360 1
def b71 := checkedBlock rowOK 361 2
def b72 := checkedBlock rowOK 363 11
def b73 := checkedBlock rowOK 374 1
def b74 := checkedBlock rowOK 375 5
def b75 := checkedBlock rowOK 380 5
def b76 := checkedBlock rowOK 385 4
def b77 := checkedBlock rowOK 389 5
def b78 := checkedBlock rowOK 394 14
def b79 := checkedBlock rowOK 408 14
def b80 := checkedBlock rowOK 422 5
def b81 := checkedBlock rowOK 427 5
def b82 := checkedBlock rowOK 432 1
def b83 := checkedBlock rowOK 433 10
def b84 := checkedBlock rowOK 443 3
def b85 := checkedBlock rowOK 446 1
def b86 := checkedBlock rowOK 447 12
def b87 := checkedBlock rowOK 459 3
def b88 := checkedBlock rowOK 462 1
def b89 := checkedBlock rowOK 463 1
def b90 := checkedBlock rowOK 464 6
def b91 := checkedBlock rowOK 470 6
def b92 := checkedBlock rowOK 476 6
def b93 := checkedBlock rowOK 482 10
def b94 := checkedBlock rowOK 492 5
def b95 := checkedBlock rowOK 497 5
def b96 := checkedBlock rowOK 502 1
def b97 := checkedBlock rowOK 503 2
def b98 := checkedBlock rowOK 505 3
def b99 := checkedBlock rowOK 508 4
def b100 := checkedBlock rowOK 512 4
def b101 := checkedBlock rowOK 516 1
def b102 := checkedBlock rowOK 517 8
def b103 := checkedBlock rowOK 525 11
def b104 := checkedBlock rowOK 536 4
def b105 := checkedBlock rowOK 540 1
def b106 := checkedBlock rowOK 541 8
def b107 := checkedBlock rowOK 549 1
def b108 := checkedBlock rowOK 550 1
def b109 := checkedBlock rowOK 551 9
theorem group1 : RowSpan rowOK 269 560 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b55.checked (PrimePower.RowSpan.join b56.checked b57.checked)) (PrimePower.RowSpan.join b58.checked (PrimePower.RowSpan.join b59.checked b60.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b61.checked (PrimePower.RowSpan.join b62.checked b63.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b64.checked b65.checked) (PrimePower.RowSpan.join b66.checked b67.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b68.checked (PrimePower.RowSpan.join b69.checked b70.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b71.checked b72.checked) (PrimePower.RowSpan.join b73.checked b74.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b75.checked (PrimePower.RowSpan.join b76.checked b77.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b78.checked b79.checked) (PrimePower.RowSpan.join b80.checked b81.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b82.checked (PrimePower.RowSpan.join b83.checked b84.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b85.checked b86.checked) (PrimePower.RowSpan.join b87.checked b88.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b89.checked (PrimePower.RowSpan.join b90.checked b91.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b92.checked b93.checked) (PrimePower.RowSpan.join b94.checked b95.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b96.checked (PrimePower.RowSpan.join b97.checked b98.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b99.checked b100.checked) (PrimePower.RowSpan.join b101.checked b102.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b103.checked (PrimePower.RowSpan.join b104.checked b105.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b106.checked b107.checked) (PrimePower.RowSpan.join b108.checked b109.checked))))))
def b110 := checkedBlock rowOK 560 1
def b111 := checkedBlock rowOK 561 1
def b112 := checkedBlock rowOK 562 5
def b113 := checkedBlock rowOK 567 14
def b114 := checkedBlock rowOK 581 8
def b115 := checkedBlock rowOK 589 1
def b116 := checkedBlock rowOK 590 9
def b117 := checkedBlock rowOK 599 3
def b118 := checkedBlock rowOK 602 1
def b119 := checkedBlock rowOK 603 7
def b120 := checkedBlock rowOK 610 4
def b121 := checkedBlock rowOK 614 1
def b122 := checkedBlock rowOK 615 5
def b123 := checkedBlock rowOK 620 1
def b124 := checkedBlock rowOK 621 11
def b125 := checkedBlock rowOK 632 1
def b126 := checkedBlock rowOK 633 5
def b127 := checkedBlock rowOK 638 3
def b128 := checkedBlock rowOK 641 3
def b129 := checkedBlock rowOK 644 10
def b130 := checkedBlock rowOK 654 2
def b131 := checkedBlock rowOK 656 1
def b132 := checkedBlock rowOK 657 1
def b133 := checkedBlock rowOK 658 1
def b134 := checkedBlock rowOK 659 1
def b135 := checkedBlock rowOK 660 1
def b136 := checkedBlock rowOK 661 14
def b137 := checkedBlock rowOK 675 5
def b138 := checkedBlock rowOK 680 4
def b139 := checkedBlock rowOK 684 9
def b140 := checkedBlock rowOK 693 6
def b141 := checkedBlock rowOK 699 12
def b142 := checkedBlock rowOK 711 5
def b143 := checkedBlock rowOK 716 12
def b144 := checkedBlock rowOK 728 1
def b145 := checkedBlock rowOK 729 8
def b146 := checkedBlock rowOK 737 8
def b147 := checkedBlock rowOK 745 10
def b148 := checkedBlock rowOK 755 7
def b149 := checkedBlock rowOK 762 2
def b150 := checkedBlock rowOK 764 8
def b151 := checkedBlock rowOK 772 1
def b152 := checkedBlock rowOK 773 1
def b153 := checkedBlock rowOK 774 5
def b154 := checkedBlock rowOK 779 9
def b155 := checkedBlock rowOK 788 2
def b156 := checkedBlock rowOK 790 1
def b157 := checkedBlock rowOK 791 6
def b158 := checkedBlock rowOK 797 5
def b159 := checkedBlock rowOK 802 1
def b160 := checkedBlock rowOK 803 2
def b161 := checkedBlock rowOK 805 1
def b162 := checkedBlock rowOK 806 5
def b163 := checkedBlock rowOK 811 9
def b164 := checkedBlock rowOK 820 1
theorem group2 : RowSpan rowOK 560 821 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b110.checked (PrimePower.RowSpan.join b111.checked b112.checked)) (PrimePower.RowSpan.join b113.checked (PrimePower.RowSpan.join b114.checked b115.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b116.checked (PrimePower.RowSpan.join b117.checked b118.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b119.checked b120.checked) (PrimePower.RowSpan.join b121.checked b122.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b123.checked (PrimePower.RowSpan.join b124.checked b125.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b126.checked b127.checked) (PrimePower.RowSpan.join b128.checked b129.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b130.checked (PrimePower.RowSpan.join b131.checked b132.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b133.checked b134.checked) (PrimePower.RowSpan.join b135.checked b136.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b137.checked (PrimePower.RowSpan.join b138.checked b139.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b140.checked b141.checked) (PrimePower.RowSpan.join b142.checked b143.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b144.checked (PrimePower.RowSpan.join b145.checked b146.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b147.checked b148.checked) (PrimePower.RowSpan.join b149.checked b150.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b151.checked (PrimePower.RowSpan.join b152.checked b153.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b154.checked b155.checked) (PrimePower.RowSpan.join b156.checked b157.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b158.checked (PrimePower.RowSpan.join b159.checked b160.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b161.checked b162.checked) (PrimePower.RowSpan.join b163.checked b164.checked))))))
def b165 := checkedBlock rowOK 821 6
def b166 := checkedBlock rowOK 827 11
def b167 := checkedBlock rowOK 838 2
def b168 := checkedBlock rowOK 840 6
def b169 := checkedBlock rowOK 846 4
def b170 := checkedBlock rowOK 850 7
def b171 := checkedBlock rowOK 857 1
def b172 := checkedBlock rowOK 858 1
def b173 := checkedBlock rowOK 859 4
def b174 := checkedBlock rowOK 863 3
def b175 := checkedBlock rowOK 866 5
def b176 := checkedBlock rowOK 871 1
def b177 := checkedBlock rowOK 872 9
def b178 := checkedBlock rowOK 881 2
def b179 := checkedBlock rowOK 883 5
def b180 := checkedBlock rowOK 888 3
def b181 := checkedBlock rowOK 891 1
def b182 := checkedBlock rowOK 892 2
def b183 := checkedBlock rowOK 894 5
def b184 := checkedBlock rowOK 899 3
def b185 := checkedBlock rowOK 902 2
def b186 := checkedBlock rowOK 904 5
def b187 := checkedBlock rowOK 909 1
def b188 := checkedBlock rowOK 910 4
def b189 := checkedBlock rowOK 914 4
def b190 := checkedBlock rowOK 918 7
def b191 := checkedBlock rowOK 925 1
def b192 := checkedBlock rowOK 926 3
def b193 := checkedBlock rowOK 929 1
def b194 := checkedBlock rowOK 930 2
def b195 := checkedBlock rowOK 932 2
def b196 := checkedBlock rowOK 934 3
def b197 := checkedBlock rowOK 937 1
def b198 := checkedBlock rowOK 938 17
def b199 := checkedBlock rowOK 955 13
def b200 := checkedBlock rowOK 968 1
def b201 := checkedBlock rowOK 969 7
def b202 := checkedBlock rowOK 976 7
def b203 := checkedBlock rowOK 983 2
def b204 := checkedBlock rowOK 985 1
def b205 := checkedBlock rowOK 986 6
def b206 := checkedBlock rowOK 992 1
def b207 := checkedBlock rowOK 993 3
def b208 := checkedBlock rowOK 996 9
def b209 := checkedBlock rowOK 1005 10
def b210 := checkedBlock rowOK 1015 5
def b211 := checkedBlock rowOK 1020 2
def b212 := checkedBlock rowOK 1022 2
def b213 := checkedBlock rowOK 1024 1
def b214 := checkedBlock rowOK 1025 8
def b215 := checkedBlock rowOK 1033 3
def b216 := checkedBlock rowOK 1036 2
def b217 := checkedBlock rowOK 1038 1
def b218 := checkedBlock rowOK 1039 6
def b219 := checkedBlock rowOK 1045 2
theorem group3 : RowSpan rowOK 821 1047 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b165.checked (PrimePower.RowSpan.join b166.checked b167.checked)) (PrimePower.RowSpan.join b168.checked (PrimePower.RowSpan.join b169.checked b170.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b171.checked (PrimePower.RowSpan.join b172.checked b173.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b174.checked b175.checked) (PrimePower.RowSpan.join b176.checked b177.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b178.checked (PrimePower.RowSpan.join b179.checked b180.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b181.checked b182.checked) (PrimePower.RowSpan.join b183.checked b184.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b185.checked (PrimePower.RowSpan.join b186.checked b187.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b188.checked b189.checked) (PrimePower.RowSpan.join b190.checked b191.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b192.checked (PrimePower.RowSpan.join b193.checked b194.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b195.checked b196.checked) (PrimePower.RowSpan.join b197.checked b198.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b199.checked (PrimePower.RowSpan.join b200.checked b201.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b202.checked b203.checked) (PrimePower.RowSpan.join b204.checked b205.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b206.checked (PrimePower.RowSpan.join b207.checked b208.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b209.checked b210.checked) (PrimePower.RowSpan.join b211.checked b212.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b213.checked (PrimePower.RowSpan.join b214.checked b215.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b216.checked b217.checked) (PrimePower.RowSpan.join b218.checked b219.checked))))))
def b220 := checkedBlock rowOK 1047 7
def b221 := checkedBlock rowOK 1054 5
def b222 := checkedBlock rowOK 1059 4
def b223 := checkedBlock rowOK 1063 6
def b224 := checkedBlock rowOK 1069 6
def b225 := checkedBlock rowOK 1075 14
def b226 := checkedBlock rowOK 1089 7
def b227 := checkedBlock rowOK 1096 6
def b228 := checkedBlock rowOK 1102 2
def b229 := checkedBlock rowOK 1104 3
def b230 := checkedBlock rowOK 1107 9
def b231 := checkedBlock rowOK 1116 4
def b232 := checkedBlock rowOK 1120 1
def b233 := checkedBlock rowOK 1121 9
def b234 := checkedBlock rowOK 1130 6
def b235 := checkedBlock rowOK 1136 4
def b236 := checkedBlock rowOK 1140 1
def b237 := checkedBlock rowOK 1141 9
def b238 := checkedBlock rowOK 1150 8
def b239 := checkedBlock rowOK 1158 5
def b240 := checkedBlock rowOK 1163 7
def b241 := checkedBlock rowOK 1170 1
def b242 := checkedBlock rowOK 1171 15
def b243 := checkedBlock rowOK 1186 3
def b244 := checkedBlock rowOK 1189 1
def b245 := checkedBlock rowOK 1190 9
def b246 := checkedBlock rowOK 1199 1
def b247 := checkedBlock rowOK 1200 8
def b248 := checkedBlock rowOK 1208 1
def b249 := checkedBlock rowOK 1209 9
def b250 := checkedBlock rowOK 1218 6
def b251 := checkedBlock rowOK 1224 2
def b252 := checkedBlock rowOK 1226 7
def b253 := checkedBlock rowOK 1233 5
def b254 := checkedBlock rowOK 1238 13
def b255 := checkedBlock rowOK 1251 5
def b256 := checkedBlock rowOK 1256 2
def b257 := checkedBlock rowOK 1258 8
def b258 := checkedBlock rowOK 1266 16
def b259 := checkedBlock rowOK 1282 2
def b260 := checkedBlock rowOK 1284 5
def b261 := checkedBlock rowOK 1289 10
def b262 := checkedBlock rowOK 1299 2
def b263 := checkedBlock rowOK 1301 1
def b264 := checkedBlock rowOK 1302 4
def b265 := checkedBlock rowOK 1306 1
def b266 := checkedBlock rowOK 1307 3
def b267 := checkedBlock rowOK 1310 1
def b268 := checkedBlock rowOK 1311 10
def b269 := checkedBlock rowOK 1321 2
def b270 := checkedBlock rowOK 1323 8
def b271 := checkedBlock rowOK 1331 1
def b272 := checkedBlock rowOK 1332 11
def b273 := checkedBlock rowOK 1343 7
def b274 := checkedBlock rowOK 1350 6
theorem group4 : RowSpan rowOK 1047 1356 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b220.checked (PrimePower.RowSpan.join b221.checked b222.checked)) (PrimePower.RowSpan.join b223.checked (PrimePower.RowSpan.join b224.checked b225.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b226.checked (PrimePower.RowSpan.join b227.checked b228.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b229.checked b230.checked) (PrimePower.RowSpan.join b231.checked b232.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b233.checked (PrimePower.RowSpan.join b234.checked b235.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b236.checked b237.checked) (PrimePower.RowSpan.join b238.checked b239.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b240.checked (PrimePower.RowSpan.join b241.checked b242.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b243.checked b244.checked) (PrimePower.RowSpan.join b245.checked b246.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b247.checked (PrimePower.RowSpan.join b248.checked b249.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b250.checked b251.checked) (PrimePower.RowSpan.join b252.checked b253.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b254.checked (PrimePower.RowSpan.join b255.checked b256.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b257.checked b258.checked) (PrimePower.RowSpan.join b259.checked b260.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b261.checked (PrimePower.RowSpan.join b262.checked b263.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b264.checked b265.checked) (PrimePower.RowSpan.join b266.checked b267.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b268.checked (PrimePower.RowSpan.join b269.checked b270.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b271.checked b272.checked) (PrimePower.RowSpan.join b273.checked b274.checked))))))
def b275 := checkedBlock rowOK 1356 2
def b276 := checkedBlock rowOK 1358 9
def b277 := checkedBlock rowOK 1367 7
def b278 := checkedBlock rowOK 1374 6
def b279 := checkedBlock rowOK 1380 1
def b280 := checkedBlock rowOK 1381 15
def b281 := checkedBlock rowOK 1396 8
def b282 := checkedBlock rowOK 1404 1
def b283 := checkedBlock rowOK 1405 14
def b284 := checkedBlock rowOK 1419 3
def b285 := checkedBlock rowOK 1422 4
def b286 := checkedBlock rowOK 1426 1
def b287 := checkedBlock rowOK 1427 6
def b288 := checkedBlock rowOK 1433 5
def b289 := checkedBlock rowOK 1438 1
def b290 := checkedBlock rowOK 1439 9
def b291 := checkedBlock rowOK 1448 9
def b292 := checkedBlock rowOK 1457 6
def b293 := checkedBlock rowOK 1463 3
def b294 := checkedBlock rowOK 1466 1
def b295 := checkedBlock rowOK 1467 1
def b296 := checkedBlock rowOK 1468 1
def b297 := checkedBlock rowOK 1469 8
def b298 := checkedBlock rowOK 1477 1
def b299 := checkedBlock rowOK 1478 7
def b300 := checkedBlock rowOK 1485 1
def b301 := checkedBlock rowOK 1486 1
def b302 := checkedBlock rowOK 1487 1
def b303 := checkedBlock rowOK 1488 1
def b304 := checkedBlock rowOK 1489 5
def b305 := checkedBlock rowOK 1494 2
def b306 := checkedBlock rowOK 1496 2
def b307 := checkedBlock rowOK 1498 3
def b308 := checkedBlock rowOK 1501 1
def b309 := checkedBlock rowOK 1502 11
def b310 := checkedBlock rowOK 1513 3
def b311 := checkedBlock rowOK 1516 1
def b312 := checkedBlock rowOK 1517 1
def b313 := checkedBlock rowOK 1518 9
def b314 := checkedBlock rowOK 1527 1
def b315 := checkedBlock rowOK 1528 6
def b316 := checkedBlock rowOK 1534 5
def b317 := checkedBlock rowOK 1539 11
def b318 := checkedBlock rowOK 1550 4
def b319 := checkedBlock rowOK 1554 7
def b320 := checkedBlock rowOK 1561 1
def b321 := checkedBlock rowOK 1562 3
def b322 := checkedBlock rowOK 1565 1
def b323 := checkedBlock rowOK 1566 10
def b324 := checkedBlock rowOK 1576 3
def b325 := checkedBlock rowOK 1579 1
def b326 := checkedBlock rowOK 1580 6
def b327 := checkedBlock rowOK 1586 5
def b328 := checkedBlock rowOK 1591 1
def b329 := checkedBlock rowOK 1592 4
theorem group5 : RowSpan rowOK 1356 1596 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b275.checked (PrimePower.RowSpan.join b276.checked b277.checked)) (PrimePower.RowSpan.join b278.checked (PrimePower.RowSpan.join b279.checked b280.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b281.checked (PrimePower.RowSpan.join b282.checked b283.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b284.checked b285.checked) (PrimePower.RowSpan.join b286.checked b287.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b288.checked (PrimePower.RowSpan.join b289.checked b290.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b291.checked b292.checked) (PrimePower.RowSpan.join b293.checked b294.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b295.checked (PrimePower.RowSpan.join b296.checked b297.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b298.checked b299.checked) (PrimePower.RowSpan.join b300.checked b301.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b302.checked (PrimePower.RowSpan.join b303.checked b304.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b305.checked b306.checked) (PrimePower.RowSpan.join b307.checked b308.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b309.checked (PrimePower.RowSpan.join b310.checked b311.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b312.checked b313.checked) (PrimePower.RowSpan.join b314.checked b315.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b316.checked (PrimePower.RowSpan.join b317.checked b318.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b319.checked b320.checked) (PrimePower.RowSpan.join b321.checked b322.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b323.checked (PrimePower.RowSpan.join b324.checked b325.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b326.checked b327.checked) (PrimePower.RowSpan.join b328.checked b329.checked))))))
def b330 := checkedBlock rowOK 1596 11
def b331 := checkedBlock rowOK 1607 7
def b332 := checkedBlock rowOK 1614 10
def b333 := checkedBlock rowOK 1624 4
def b334 := checkedBlock rowOK 1628 4
def b335 := checkedBlock rowOK 1632 3
def b336 := checkedBlock rowOK 1635 9
def b337 := checkedBlock rowOK 1644 8
def b338 := checkedBlock rowOK 1652 1
def b339 := checkedBlock rowOK 1653 7
def b340 := checkedBlock rowOK 1660 6
def b341 := checkedBlock rowOK 1666 6
def b342 := checkedBlock rowOK 1672 2
def b343 := checkedBlock rowOK 1674 9
def b344 := checkedBlock rowOK 1683 6
def b345 := checkedBlock rowOK 1689 5
def b346 := checkedBlock rowOK 1694 8
def b347 := checkedBlock rowOK 1702 9
def b348 := checkedBlock rowOK 1711 5
def b349 := checkedBlock rowOK 1716 8
def b350 := checkedBlock rowOK 1724 6
def b351 := checkedBlock rowOK 1730 1
def b352 := checkedBlock rowOK 1731 1
def b353 := checkedBlock rowOK 1732 3
def b354 := checkedBlock rowOK 1735 4
def b355 := checkedBlock rowOK 1739 2
def b356 := checkedBlock rowOK 1741 1
def b357 := checkedBlock rowOK 1742 7
def b358 := checkedBlock rowOK 1749 1
def b359 := checkedBlock rowOK 1750 1
def b360 := checkedBlock rowOK 1751 8
def b361 := checkedBlock rowOK 1759 1
def b362 := checkedBlock rowOK 1760 2
def b363 := checkedBlock rowOK 1762 7
def b364 := checkedBlock rowOK 1769 1
def b365 := checkedBlock rowOK 1770 6
def b366 := checkedBlock rowOK 1776 3
def b367 := checkedBlock rowOK 1779 1
def b368 := checkedBlock rowOK 1780 7
def b369 := checkedBlock rowOK 1787 12
def b370 := checkedBlock rowOK 1799 3
def b371 := checkedBlock rowOK 1802 3
def b372 := checkedBlock rowOK 1805 5
def b373 := checkedBlock rowOK 1810 1
def b374 := checkedBlock rowOK 1811 5
def b375 := checkedBlock rowOK 1816 1
def b376 := checkedBlock rowOK 1817 5
def b377 := checkedBlock rowOK 1822 1
def b378 := checkedBlock rowOK 1823 1
def b379 := checkedBlock rowOK 1824 6
def b380 := checkedBlock rowOK 1830 4
def b381 := checkedBlock rowOK 1834 6
def b382 := checkedBlock rowOK 1840 3
def b383 := checkedBlock rowOK 1843 3
def b384 := checkedBlock rowOK 1846 1
theorem group6 : RowSpan rowOK 1596 1847 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b330.checked (PrimePower.RowSpan.join b331.checked b332.checked)) (PrimePower.RowSpan.join b333.checked (PrimePower.RowSpan.join b334.checked b335.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b336.checked (PrimePower.RowSpan.join b337.checked b338.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b339.checked b340.checked) (PrimePower.RowSpan.join b341.checked b342.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b343.checked (PrimePower.RowSpan.join b344.checked b345.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b346.checked b347.checked) (PrimePower.RowSpan.join b348.checked b349.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b350.checked (PrimePower.RowSpan.join b351.checked b352.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b353.checked b354.checked) (PrimePower.RowSpan.join b355.checked b356.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b357.checked (PrimePower.RowSpan.join b358.checked b359.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b360.checked b361.checked) (PrimePower.RowSpan.join b362.checked b363.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b364.checked (PrimePower.RowSpan.join b365.checked b366.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b367.checked b368.checked) (PrimePower.RowSpan.join b369.checked b370.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b371.checked (PrimePower.RowSpan.join b372.checked b373.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b374.checked b375.checked) (PrimePower.RowSpan.join b376.checked b377.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b378.checked (PrimePower.RowSpan.join b379.checked b380.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b381.checked b382.checked) (PrimePower.RowSpan.join b383.checked b384.checked))))))
def b385 := checkedBlock rowOK 1847 1
def b386 := checkedBlock rowOK 1848 11
def b387 := checkedBlock rowOK 1859 1
def b388 := checkedBlock rowOK 1860 8
def b389 := checkedBlock rowOK 1868 6
def b390 := checkedBlock rowOK 1874 2
def b391 := checkedBlock rowOK 1876 1
def b392 := checkedBlock rowOK 1877 3
def b393 := checkedBlock rowOK 1880 4
def b394 := checkedBlock rowOK 1884 9
def b395 := checkedBlock rowOK 1893 5
def b396 := checkedBlock rowOK 1898 4
def b397 := checkedBlock rowOK 1902 1
def b398 := checkedBlock rowOK 1903 5
def b399 := checkedBlock rowOK 1908 10
def b400 := checkedBlock rowOK 1918 1
def b401 := checkedBlock rowOK 1919 5
def b402 := checkedBlock rowOK 1924 4
def b403 := checkedBlock rowOK 1928 6
def b404 := checkedBlock rowOK 1934 1
def b405 := checkedBlock rowOK 1935 11
def b406 := checkedBlock rowOK 1946 8
def b407 := checkedBlock rowOK 1954 2
def b408 := checkedBlock rowOK 1956 7
def b409 := checkedBlock rowOK 1963 1
def b410 := checkedBlock rowOK 1964 12
def b411 := checkedBlock rowOK 1976 6
def b412 := checkedBlock rowOK 1982 1
def b413 := checkedBlock rowOK 1983 2
def b414 := checkedBlock rowOK 1985 3
def b415 := checkedBlock rowOK 1988 1
def b416 := checkedBlock rowOK 1989 1
def b417 := checkedBlock rowOK 1990 1
def b418 := checkedBlock rowOK 1991 10
def b419 := checkedBlock rowOK 2001 1
def b420 := checkedBlock rowOK 2002 5
def b421 := checkedBlock rowOK 2007 1
def b422 := checkedBlock rowOK 2008 5
def b423 := checkedBlock rowOK 2013 6
def b424 := checkedBlock rowOK 2019 6
def b425 := checkedBlock rowOK 2025 2
def b426 := checkedBlock rowOK 2027 5
def b427 := checkedBlock rowOK 2032 9
def b428 := checkedBlock rowOK 2041 11
def b429 := checkedBlock rowOK 2052 11
def b430 := checkedBlock rowOK 2063 3
def b431 := checkedBlock rowOK 2066 1
def b432 := checkedBlock rowOK 2067 1
def b433 := checkedBlock rowOK 2068 9
def b434 := checkedBlock rowOK 2077 3
def b435 := checkedBlock rowOK 2080 1
def b436 := checkedBlock rowOK 2081 1
def b437 := checkedBlock rowOK 2082 15
def b438 := checkedBlock rowOK 2097 2
def b439 := checkedBlock rowOK 2099 4
theorem group7 : RowSpan rowOK 1847 2103 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b385.checked (PrimePower.RowSpan.join b386.checked b387.checked)) (PrimePower.RowSpan.join b388.checked (PrimePower.RowSpan.join b389.checked b390.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b391.checked (PrimePower.RowSpan.join b392.checked b393.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b394.checked b395.checked) (PrimePower.RowSpan.join b396.checked b397.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b398.checked (PrimePower.RowSpan.join b399.checked b400.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b401.checked b402.checked) (PrimePower.RowSpan.join b403.checked b404.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b405.checked (PrimePower.RowSpan.join b406.checked b407.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b408.checked b409.checked) (PrimePower.RowSpan.join b410.checked b411.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b412.checked (PrimePower.RowSpan.join b413.checked b414.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b415.checked b416.checked) (PrimePower.RowSpan.join b417.checked b418.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b419.checked (PrimePower.RowSpan.join b420.checked b421.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b422.checked b423.checked) (PrimePower.RowSpan.join b424.checked b425.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b426.checked (PrimePower.RowSpan.join b427.checked b428.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b429.checked b430.checked) (PrimePower.RowSpan.join b431.checked b432.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b433.checked (PrimePower.RowSpan.join b434.checked b435.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b436.checked b437.checked) (PrimePower.RowSpan.join b438.checked b439.checked))))))
def b440 := checkedBlock rowOK 2103 4
def b441 := checkedBlock rowOK 2107 1
def b442 := checkedBlock rowOK 2108 7
def b443 := checkedBlock rowOK 2115 1
def b444 := checkedBlock rowOK 2116 5
def b445 := checkedBlock rowOK 2121 1
def b446 := checkedBlock rowOK 2122 7
def b447 := checkedBlock rowOK 2129 5
def b448 := checkedBlock rowOK 2134 5
def b449 := checkedBlock rowOK 2139 2
def b450 := checkedBlock rowOK 2141 3
def b451 := checkedBlock rowOK 2144 7
def b452 := checkedBlock rowOK 2151 3
def b453 := checkedBlock rowOK 2154 10
def b454 := checkedBlock rowOK 2164 1
def b455 := checkedBlock rowOK 2165 1
def b456 := checkedBlock rowOK 2166 1
def b457 := checkedBlock rowOK 2167 4
def b458 := checkedBlock rowOK 2171 1
def b459 := checkedBlock rowOK 2172 1
def b460 := checkedBlock rowOK 2173 3
def b461 := checkedBlock rowOK 2176 5
def b462 := checkedBlock rowOK 2181 15
def b463 := checkedBlock rowOK 2196 1
def b464 := checkedBlock rowOK 2197 7
def b465 := checkedBlock rowOK 2204 6
def b466 := checkedBlock rowOK 2210 2
def b467 := checkedBlock rowOK 2212 1
def b468 := checkedBlock rowOK 2213 5
def b469 := checkedBlock rowOK 2218 1
def b470 := checkedBlock rowOK 2219 2
def b471 := checkedBlock rowOK 2221 1
def b472 := checkedBlock rowOK 2222 13
def b473 := checkedBlock rowOK 2235 7
def b474 := checkedBlock rowOK 2242 11
def b475 := checkedBlock rowOK 2253 2
def b476 := checkedBlock rowOK 2255 9
def b477 := checkedBlock rowOK 2264 1
def b478 := checkedBlock rowOK 2265 2
def b479 := checkedBlock rowOK 2267 1
def b480 := checkedBlock rowOK 2268 5
def b481 := checkedBlock rowOK 2273 1
def b482 := checkedBlock rowOK 2274 3
def b483 := checkedBlock rowOK 2277 7
def b484 := checkedBlock rowOK 2284 1
def b485 := checkedBlock rowOK 2285 5
def b486 := checkedBlock rowOK 2290 1
def b487 := checkedBlock rowOK 2291 11
def b488 := checkedBlock rowOK 2302 3
def b489 := checkedBlock rowOK 2305 3
theorem group8 : RowSpan rowOK 2103 2308 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b440.checked (PrimePower.RowSpan.join b441.checked b442.checked)) (PrimePower.RowSpan.join b443.checked (PrimePower.RowSpan.join b444.checked b445.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b446.checked (PrimePower.RowSpan.join b447.checked b448.checked)) (PrimePower.RowSpan.join b449.checked (PrimePower.RowSpan.join b450.checked b451.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b452.checked (PrimePower.RowSpan.join b453.checked b454.checked)) (PrimePower.RowSpan.join b455.checked (PrimePower.RowSpan.join b456.checked b457.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b458.checked (PrimePower.RowSpan.join b459.checked b460.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b461.checked b462.checked) (PrimePower.RowSpan.join b463.checked b464.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b465.checked (PrimePower.RowSpan.join b466.checked b467.checked)) (PrimePower.RowSpan.join b468.checked (PrimePower.RowSpan.join b469.checked b470.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b471.checked (PrimePower.RowSpan.join b472.checked b473.checked)) (PrimePower.RowSpan.join b474.checked (PrimePower.RowSpan.join b475.checked b476.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b477.checked (PrimePower.RowSpan.join b478.checked b479.checked)) (PrimePower.RowSpan.join b480.checked (PrimePower.RowSpan.join b481.checked b482.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b483.checked (PrimePower.RowSpan.join b484.checked b485.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b486.checked b487.checked) (PrimePower.RowSpan.join b488.checked b489.checked))))))
private theorem allRows : RowSpan rowOK 0 2308 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join group0 group1) (PrimePower.RowSpan.join group2 group3)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join group4 group5) (PrimePower.RowSpan.join group6 (PrimePower.RowSpan.join group7 group8))))
theorem known_sound : ∀ d t l b, known d t l b = true → subtree .right 18 PrimeScan.empty d t l b = true := hit_sound _ _ atRow index 2308 allRows
def tier1At (i : ℕ) : ℕ :=
  (if i < 40 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 0x3c003090a else 0x9c007090a) else (if i < 3 then 0xfc004060a else (if i < 4 then 0x21c003048a else 0x2a40070c0b))) else (if i < 7 then (if i < 6 then 0x2ac00a060a else 0x5dc003048a) else (if i < 8 then 0x6e4004040a else (if i < 9 then 0x72c009048a else 0x7bc0060309)))) else (if i < 15 then (if i < 12 then (if i < 11 then 0x8340040309 else 0x102c00c0309) else (if i < 13 then 0x12fc003030a else (if i < 14 then 0x14ac004030a else 0x1a94004030a))) else (if i < 17 then (if i < 16 then 0x222c002048b else 0x26ac0060209) else (if i < 18 then 0x28a4009040a else (if i < 19 then 0x2db40070209 else 0x34bc003024a))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 0x36240060188 else 0x396c0040209) else (if i < 23 then 0x3e64006048a else (if i < 24 then 0x3ffc0070188 else 0x55140060209))) else (if i < 27 then (if i < 26 then 0x65f400f0209 else 0x6684002040b) else (if i < 28 then 0x74040060189 else (if i < 29 then 0x79ec009030a else 0x7b0c0040189)))) else (if i < 35 then (if i < 32 then (if i < 31 then 0xba0c004020a else 0xc15c0060189) else (if i < 33 then 0xf12c0040189 else (if i < 34 then 0xfdd400a0209 else 0x1069c004060b))) else (if i < 37 then (if i < 36 then 0x134f4007030a else 0x13fec0070108) else (if i < 38 then 0x191f40040189 else (if i < 39 then 0x1a25c0090108 else 0x1a70c00a0209)))))) else (if i < 60 then (if i < 50 then (if i < 45 then (if i < 42 then (if i < 41 then 0x1b774003020a else 0x1bfe40070108) else (if i < 43 then 0x1d39400a0108 else (if i < 44 then 0x1da9c003018a else 0x249b40090108))) else (if i < 47 then (if i < 46 then 0x2538c0060108 else 0x298740040109) else (if i < 48 then 0x32c1c00600c8 else (if i < 49 then 0x33fcc0070108 else 0x35d540040109)))) else (if i < 55 then (if i < 52 then (if i < 51 then 0x38e8c0130108 else 0x3bfc400700c8) else (if i < 53 then 0x414240060109 else (if i < 54 then 0x4494c009020a else 0x4b5dc0040109))) else (if i < 57 then (if i < 56 then 0x4d1fc0070109 else 0x4fc2c0060109) else (if i < 58 then 0xe219400400c9 else (if i < 59 then 0x11f9f40090087 else 0x133ecc0070087))))) else (if i < 70 then (if i < 65 then (if i < 62 then (if i < 61 then 0x14175c00a0087 else 0x1634c40060088) else (if i < 63 then 0x17d784003040b else (if i < 64 then 0x18522c00c0087 else 0x192abc0090087))) else (if i < 67 then (if i < 66 then 0x1a3e5c0070088 else 0x1c20b400a0087) else (if i < 68 then 0x220ca400c0087 else (if i < 69 then 0x22518c0090088 else 0x22e5340060088)))) else (if i < 75 then (if i < 72 then (if i < 71 then 0x265b2400a0088 else 0x30bcf40070088) else (if i < 73 then 0x380b4401b0087 else (if i < 74 then 0x5e752c00900c8 else 0x7f2e340040089))) else (if i < 77 then (if i < 76 then 0x96db2400700c9 else 0xe9b1640090046) else (if i < 78 then 0x1052fac00a0046 else (if i < 79 then 0x13c2c3c00c0046 else 0x18ea71400f0046)))))))
def tier1Ix (b : ℕ) : ℕ :=
  (if b < 28125 then (if b < 3465 then (if b < 525 then (if b < 171 then (if b < 63 then (if b < 39 then 0 else 1) else (if b < 135 then 2 else (if b < 169 then 3 else 4))) else (if b < 441 then (if b < 375 then 5 else 6) else (if b < 459 then 7 else (if b < 495 then 8 else 9)))) else (if b < 2187 then (if b < 1215 then (if b < 1035 then 10 else 11) else (if b < 1323 then 12 else (if b < 1701 then 13 else 14))) else (if b < 2601 then (if b < 2475 then 15 else 16) else (if b < 2925 then 17 else (if b < 3375 then 18 else 19))))) else (if b < 11907 then (if b < 6525 then (if b < 3993 then (if b < 3675 then 20 else 21) else (if b < 4095 then 22 else (if b < 5445 then 23 else 24))) else (if b < 7425 then (if b < 6561 then 25 else 26) else (if b < 7803 then 27 else (if b < 7875 then 28 else 29)))) else (if b < 19773 then (if b < 15435 then (if b < 12375 then 30 else 31) else (if b < 16245 then 32 else (if b < 16807 then 33 else 34))) else (if b < 25725 then (if b < 20475 then 35 else 36) else (if b < 26775 then 37 else (if b < 27075 then 38 else 39)))))) else (if b < 329175 then (if b < 58275 then (if b < 38115 then (if b < 29925 then (if b < 28665 then 40 else 41) else (if b < 30375 then 42 else (if b < 37485 then 43 else 44))) else (if b < 51975 then (if b < 42525 then 45 else 46) else (if b < 53235 then 47 else (if b < 55125 then 48 else 49)))) else (if b < 78975 then (if b < 66825 then (if b < 61425 then 50 else 51) else (if b < 70227 then 52 else (if b < 77175 then 53 else 54))) else (if b < 231525 then (if b < 81675 then 55 else 56) else (if b < 294525 then 57 else (if b < 315315 then 58 else 59))))) else (if b < 628425 then (if b < 429975 then (if b < 390625 then (if b < 363825 then 60 else 61) else (if b < 398475 then 62 else (if b < 412335 then 63 else 64))) else (if b < 557865 then (if b < 460845 then 65 else 66) else (if b < 562275 then 67 else (if b < 571725 then 68 else 69)))) else (if b < 2471625 then (if b < 918225 then (if b < 798525 then 70 else 71) else (if b < 1547595 then 72 else (if b < 2083725 then 73 else 74))) else (if b < 4279275 then (if b < 3828825 then 75 else 76) else (if b < 5180175 then 77 else (if b < 6531525 then 78 else 79)))))))
def tier1Ok (i : ℕ) := packedCheck .right 18 known (tier1At i)
def tier1Known := hit tier1At tier1Ix 80
def tier1Cert0 := checkedBlock tier1Ok 0 2
def tier1Cert2 := checkedBlock tier1Ok 2 2
def tier1Cert4 := checkedBlock tier1Ok 4 2
def tier1Cert6 := checkedBlock tier1Ok 6 2
def tier1Cert8 := checkedBlock tier1Ok 8 2
def tier1Cert10 := checkedBlock tier1Ok 10 2
def tier1Cert12 := checkedBlock tier1Ok 12 2
def tier1Cert14 := checkedBlock tier1Ok 14 2
theorem tier1Group0 : RowSpan tier1Ok 0 16 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert0.checked tier1Cert2.checked) (RowSpan.join tier1Cert4.checked tier1Cert6.checked)) (RowSpan.join (RowSpan.join tier1Cert8.checked tier1Cert10.checked) (RowSpan.join tier1Cert12.checked tier1Cert14.checked)))
def tier1Cert16 := checkedBlock tier1Ok 16 2
def tier1Cert18 := checkedBlock tier1Ok 18 2
def tier1Cert20 := checkedBlock tier1Ok 20 2
def tier1Cert22 := checkedBlock tier1Ok 22 2
def tier1Cert24 := checkedBlock tier1Ok 24 2
def tier1Cert26 := checkedBlock tier1Ok 26 2
def tier1Cert28 := checkedBlock tier1Ok 28 2
def tier1Cert30 := checkedBlock tier1Ok 30 2
theorem tier1Group1 : RowSpan tier1Ok 16 32 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert16.checked tier1Cert18.checked) (RowSpan.join tier1Cert20.checked tier1Cert22.checked)) (RowSpan.join (RowSpan.join tier1Cert24.checked tier1Cert26.checked) (RowSpan.join tier1Cert28.checked tier1Cert30.checked)))
def tier1Cert32 := checkedBlock tier1Ok 32 2
def tier1Cert34 := checkedBlock tier1Ok 34 2
def tier1Cert36 := checkedBlock tier1Ok 36 2
def tier1Cert38 := checkedBlock tier1Ok 38 2
def tier1Cert40 := checkedBlock tier1Ok 40 2
def tier1Cert42 := checkedBlock tier1Ok 42 2
def tier1Cert44 := checkedBlock tier1Ok 44 2
def tier1Cert46 := checkedBlock tier1Ok 46 2
theorem tier1Group2 : RowSpan tier1Ok 32 48 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert32.checked tier1Cert34.checked) (RowSpan.join tier1Cert36.checked tier1Cert38.checked)) (RowSpan.join (RowSpan.join tier1Cert40.checked tier1Cert42.checked) (RowSpan.join tier1Cert44.checked tier1Cert46.checked)))
def tier1Cert48 := checkedBlock tier1Ok 48 2
def tier1Cert50 := checkedBlock tier1Ok 50 2
def tier1Cert52 := checkedBlock tier1Ok 52 2
def tier1Cert54 := checkedBlock tier1Ok 54 2
def tier1Cert56 := checkedBlock tier1Ok 56 2
def tier1Cert58 := checkedBlock tier1Ok 58 2
def tier1Cert60 := checkedBlock tier1Ok 60 2
def tier1Cert62 := checkedBlock tier1Ok 62 2
theorem tier1Group3 : RowSpan tier1Ok 48 64 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert48.checked tier1Cert50.checked) (RowSpan.join tier1Cert52.checked tier1Cert54.checked)) (RowSpan.join (RowSpan.join tier1Cert56.checked tier1Cert58.checked) (RowSpan.join tier1Cert60.checked tier1Cert62.checked)))
def tier1Cert64 := checkedBlock tier1Ok 64 2
def tier1Cert66 := checkedBlock tier1Ok 66 2
def tier1Cert68 := checkedBlock tier1Ok 68 2
def tier1Cert70 := checkedBlock tier1Ok 70 2
def tier1Cert72 := checkedBlock tier1Ok 72 2
def tier1Cert74 := checkedBlock tier1Ok 74 2
def tier1Cert76 := checkedBlock tier1Ok 76 2
def tier1Cert78 := checkedBlock tier1Ok 78 2
theorem tier1Group4 : RowSpan tier1Ok 64 80 := (RowSpan.join (RowSpan.join (RowSpan.join tier1Cert64.checked tier1Cert66.checked) (RowSpan.join tier1Cert68.checked tier1Cert70.checked)) (RowSpan.join (RowSpan.join tier1Cert72.checked tier1Cert74.checked) (RowSpan.join tier1Cert76.checked tier1Cert78.checked)))
theorem tier1All : RowSpan tier1Ok 0 80 := (RowSpan.join (RowSpan.join tier1Group0 tier1Group1) (RowSpan.join tier1Group2 (RowSpan.join tier1Group3 tier1Group4)))
theorem tier1Known_sound : ∀ d t l b, tier1Known d t l b = true → subtree .right 18 PrimeScan.empty d t l b = true :=
  hit_sound _ _ tier1At tier1Ix 80 (fun i h₁ h₂ => PrimeScan.expand _ _ _ known known_sound _ _ _ _ (tier1All i h₁ h₂))
def tier1Combined (d t l b : ℕ) : Bool := tier1Known d t l b || known d t l b
theorem tier1Combined_sound (d t l b : ℕ) (h : tier1Combined d t l b = true) : subtree .right 18 PrimeScan.empty d t l b = true := by
  simp only [tier1Combined,Bool.or_eq_true] at h
  exact h.elim (tier1Known_sound d t l b) (known_sound d t l b)
def tier2At (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0x12c003060a else 0x3cc002060b) else (if i < 3 then 0x4ec0040309 else 0x1194003030a)) else (if i < 6 then (if i < 5 then 0x22740040209 else 0x49d40040189) else (if i < 7 then 0x204cc0040109 else 0xdbf240070087)))
def tier2Ix (b : ℕ) : ℕ :=
  (if b < 2205 then (if b < 315 then (if b < 243 then 0 else 1) else (if b < 1125 then 2 else 3)) else (if b < 33075 then (if b < 4725 then 4 else 5) else (if b < 225225 then 6 else 7)))
def tier2Ok (i : ℕ) := packedCheck .right 18 tier1Combined (tier2At i)
def tier2Known := hit tier2At tier2Ix 8
def tier2Cert0 := checkedBlock tier2Ok 0 2
def tier2Cert2 := checkedBlock tier2Ok 2 2
def tier2Cert4 := checkedBlock tier2Ok 4 2
def tier2Cert6 := checkedBlock tier2Ok 6 2
theorem tier2Group0 : RowSpan tier2Ok 0 8 := (RowSpan.join (RowSpan.join tier2Cert0.checked tier2Cert2.checked) (RowSpan.join tier2Cert4.checked tier2Cert6.checked))
theorem tier2All : RowSpan tier2Ok 0 8 := tier2Group0
theorem tier2Known_sound : ∀ d t l b, tier2Known d t l b = true → subtree .right 18 PrimeScan.empty d t l b = true :=
  hit_sound _ _ tier2At tier2Ix 8 (fun i h₁ h₂ => PrimeScan.expand _ _ _ tier1Combined tier1Combined_sound _ _ _ _ (tier2All i h₁ h₂))
def tier2Combined (d t l b : ℕ) : Bool := tier2Known d t l b || tier1Combined d t l b
theorem tier2Combined_sound (d t l b : ℕ) (h : tier2Combined d t l b = true) : subtree .right 18 PrimeScan.empty d t l b = true := by
  simp only [tier2Combined,Bool.or_eq_true] at h
  exact h.elim (tier2Known_sound d t l b) (tier1Combined_sound d t l b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rootCheck : subtree .right 18 tier2Combined 12 (SquarefulTrees.divisorCount .right 18) (SquarefulTrees.lower .right) 1 = true := by decide +kernel
theorem checked : search .right 18 = true := PrimeScan.expand _ _ _ tier2Combined tier2Combined_sound _ _ _ _ rootCheck
end A340230.R18Right
end

/- EighteenCertificate -/
section
namespace A340230.CompositeRuns

theorem no_eighteen_divisors {m : ℕ} (hm : 0 < m) (small : m < 213536830501)
    (h : Counts m 18) : False := by
  by_cases he : m%2 = 0
  · exact even_right hm small he h R18Right.checked
  · exact odd_left hm small (by omega) h odd_eighteen_checked

end A340230.CompositeRuns
end

/- R12Paired -/
section
namespace A340230.R12Paired
open ReducedRuns PrimePower
private def checkedBlock (test : ℕ → Bool) (start len : ℕ)
    (h : rowBlock test len start = true := by
      set_option maxRecDepth 32768 in
      set_option maxHeartbeats 0 in
      decide +kernel) : RowCertificate test start (start+len) :=
  ⟨rowBlock_sound test len start h⟩
private def p0 : Array ℕ := #[0x14003180b, 0x1c004180b, 0x2c006180b, 0x540040c0a, 0x64003100b, 0x840060c0a, 0xc4004100b, 0xfc004080a, 0x18c006080a, 0x1a40040609, 0x1d4007080a, 0x1f40030c0b, 0x24c004080a, 0x2940060609, 0x2f4004060a, 0x30c0070609, 0x4a4006060a, 0x55c0040c0b, 0x57c007060a, 0x5ac006080a, 0x7bc0060409, 0x9240070409, 0xb7c0040409, 0xbf40090409, 0xce40060409, 0xf3c0070409, 0x1014004060a, 0x13ec0090409, 0x14ac004040a, 0x17340060309, 0x1a94004040a, 0x1b6c0070309]
private def p1 : Array ℕ := #[0x1c5c0060409, 0x23dc0090309, 0x279c0070409, 0x29040040309, 0x29c4006040a, 0x303c004040a, 0x30d4003080b, 0x315c007040a, 0x330c006040a, 0x3ffc0070208, 0x40740060309, 0x474c007040a, 0x4c2c0070309, 0x50640040309, 0x53ac0090208, 0x5d8400a0208, 0x6aa40070208, 0x713400c0208, 0x74040060209, 0x891c0070209, 0x8b740090208, 0x90b4004030a, 0x927c003040a, 0x9bdc00a0208, 0xaadc003030a, 0xb34c0090209, 0xbff40070188, 0xc15c0060209, 0xd0d40060209, 0xe4840070209, 0xef34004030a, 0xf12c0040209]
private def p2 : Array ℕ := #[0xf6cc0070209, 0xfb040090188, 0xff3c0060209, 0x1188c00a0188, 0x11f1c0040209, 0x12ad40090209, 0x137f40060309, 0x142bc0090209, 0x1647c0070209, 0x177e4006030a, 0x191f40040209, 0x23184006030a, 0x244140060189, 0x2ad8c0070189, 0x2c4fc0060209, 0x2d3840040189, 0x313d4004040a, 0x3564c003020a, 0x3807c0090189, 0x398640090107, 0x3a7dc0060209, 0x3de3c0070209, 0x404ac00a0107, 0x4c4b4003060b, 0x4dd3c00c0107, 0x4e7140090108, 0x51654004020a, 0x5265c003020a, 0x53fac0070108, 0x57abc00a0108, 0x5fdfc0090107, 0x617c40060209]
private def p3 : Array ℕ := #[0x6221400f0107, 0x63f9c0070108, 0x68a6c004020a, 0x6a20c00c0108, 0x6b27400a0107, 0x6bf940070108, 0x6dd1c0090108, 0x7abd400a0108, 0x7d9c40040189, 0x81b6400c0107, 0x82bcc0090108, 0x83f7c00700c7, 0x8d3240090108, 0x921e400a0108, 0x9494400c0108, 0x9bf640070108, 0x9dcec00a0108, 0xac92c00900c7, 0xacfec002040b, 0xaf7940060189, 0xc0e0400a00c7, 0xe21940040109, 0xe4e1c003030a, 0xe97b400c00c7, 0xf63240040209, 0xfdc8c00600c8, 0x10ab440090108, 0x10af7c003018a, 0x12bed400700c8, 0x1464b40060109, 0x178d4c0040109, 0x1819ec0070109]
private def p4 : Array ℕ := #[0x18836400900c8, 0x18ecdc0060109, 0x196fa40040109, 0x1997040060108, 0x1b65ac00a00c8, 0x1bb274004020a, 0x1e76d40060189, 0x1f845c0090109, 0x22d01c0070109, 0x2a3d5c0070108, 0x2aa65c0060108, 0x2aea54003020a, 0x2dc8f4004018a, 0x343cbc00a0086, 0x36d5e40060109, 0x3c461400a0087, 0x3f3c0c00c0086, 0x3fbc040090087, 0x4666440070108, 0x46a7e400400c9, 0x473b8c00a0087, 0x48f68400c0087, 0x4b80340090087, 0x4cc50c00600c8, 0x4de5cc0090086, 0x4fbb0400f0086, 0x54621c00a0087, 0x553aac0100086, 0x563a9c00c0087, 0x570fe400a0086, 0x59e1c40090087, 0x5aba540070087]
private def p5 : Array ℕ := #[0x5b647c0060109, 0x5bff2c00f0087, 0x61128c0090087, 0x6257640100087, 0x62b4340060109, 0x6474cc00a0087, 0x65b9a40130086, 0x6625ec00c0087, 0x69641400c0086, 0x6b394c0070087, 0x6c7e2400a0087, 0x6cb93400f0087, 0x6f07d40060088, 0x70b8f40150086, 0x7438bc0100087, 0x75600c0130087, 0x76a4e40090087, 0x799adc00c0087, 0x80befc003018a, 0x80cba400f0087, 0x8337cc0070088, 0x83555400c0087, 0x849a2c00a0087, 0x84e25c00f0086, 0x89ad8c0100087, 0x8a7c440040109, 0x8ab7540130087, 0x8e0c740100086, 0x8ec0ec0060088, 0x9953f400f0087, 0xa084bc00c0087, 0xa3e6fc0100087]
private def p6 : Array ℕ := #[0xa5981c00f0087, 0xa8b5740070088, 0xab97bc0090088, 0xae7a040060088, 0xb103b40100087, 0xb75bec0090087, 0xbfc7b400a0088, 0xca649400f0087, 0xdc9e840090088, 0xe50a4c00a0087, 0xe827a400c0088, 0xf3b0c40070088, 0xf6930c00a0088, 0x12a7c1c00c0088, 0x14fa12c00c0087, 0x17fd93c0060088, 0x1a0b9a40090088, 0x1a1231c003010a, 0x1d0a2f40070087, 0x2088bc400a0088, 0x21963540060088, 0x27998640070088, 0x27be7040040089, 0x27fbf640060088, 0x2b2ed6c0060088, 0x2bd142c0090046, 0x30664ec0070087, 0x30f8f0400a0046, 0x377088c0070088, 0x378087c00a0045, 0x3b484b400c0046, 0x3d582a40090046]
private def p7 : Array ℕ := #[0x400a75400a0046, 0x41ffdfc0070088, 0x432fccc00c0045, 0x448fb6c00a0046, 0x47478b40070088, 0x49076f40090046, 0x4abf53c00f0046, 0x4d85ec400c0046, 0x4edf11c0090046, 0x4fe70140100046, 0x519ee5c00a0046, 0x52fecfc00c0046, 0x54b6b4400f0045, 0x571e8dc0070067, 0x58267d400a0046, 0x5a8e56c0100045, 0x5f5e09c0130046, 0x61bf1ec00f0046, 0x62cdd2c00c0046, 0x687cda40100046, 0x68a575400f0046, 0x69ad64c0150046, 0x6ab554400c0046, 0x6c153e40130045, 0x6ed51240160046, 0x6fdd01c0100046, 0x77c48340150045, 0x77f3e2c0060068, 0x79246d40180046, 0x7c9436400f0046, 0x7cb60cc0130046, 0x7d9c25c0160045]
private def p8 : Array ℕ := #[0x852bacc0100046, 0x8583a740130046, 0x868b96c00f0046, 0x889b75c01b0046, 0x894b6ac0180045, 0x8a3183c0150046, 0x8fd30240100046, 0x90ef3f40160046, 0x93f2c040150046, 0x98127e401e0046, 0x9a399140060089, 0x9ad252401b0045, 0x9b2a4cc0160046, 0x9d3a2bc01f0046, 0x9e6ab640180046, 0x9ef21040130046, 0xa99965c0180046, 0xaba944c0130046, 0xac5939c01e0045, 0xb020fd40150046, 0xb2a3e8c01b0046, 0xb8b873c0160046, 0xbe381bc0150046, 0xbf400b401b0046, 0xc6dd1b401e0046, 0xc77f8740160046, 0xc9e760c0180046, 0xd8622a40040089, 0xda0e5e40180046, 0x1b398c4c0070047, 0x261d5e040070047, 0x2d5fe9d40070047]
private def p9 : Array ℕ := #[0x31012fbc0070047, 0x347ab3340060048, 0x34c373940090046, 0x3be501740070047, 0x3ce1855c0090047, 0x43792f8c0060048, 0x47f340840090047, 0x49a9a51c00a0046, 0x553bbab40090047, 0x569fd5ac0070048, 0x57f06b4c0090046, 0x6577de440090047, 0x6d95f00c0090047, 0x6f5fc9940070048, 0x31773c5ac0090026, 0x450f0aca400a0026, 0x454087b240090026, 0x4e443f6dc00a0025, 0x5271649740090026, 0x5909d309c0090026, 0x5a4ebf57400a0026, 0x60aea8b4c00a0026]
def atRow (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then p0 else p1) else (if j < 3 then p2 else (if j < 4 then p3 else p4))) else (if j < 7 then (if j < 6 then p5 else p6) else (if j < 8 then p7 else (if j < 9 then p8 else p9)))))[i%32]?.getD 0
def index (b : ℕ) : ℕ :=
  (if b < 1396395 then (if b < 43875 then (if b < 3125 then (if b < 363 then (if b < 105 then (if b < 25 then (if b < 11 then (if b < 7 then 0 else 1) else (if b < 21 then 2 else 3)) else (if b < 49 then (if b < 33 then 4 else 5) else (if b < 63 then 6 else (if b < 99 then 7 else 8)))) else (if b < 189 then (if b < 125 then (if b < 117 then 9 else 10) else (if b < 147 then 11 else (if b < 165 then 12 else 13))) else (if b < 297 then (if b < 195 then 14 else 15) else (if b < 343 then 16 else (if b < 351 then 17 else 18))))) else (if b < 1323 then (if b < 765 then (if b < 585 then (if b < 495 then 19 else 20) else (if b < 735 then 21 else 22)) else (if b < 975 then (if b < 825 then 23 else 24) else (if b < 1029 then 25 else (if b < 1275 then 26 else 27)))) else (if b < 2295 then (if b < 1701 then (if b < 1485 then 28 else 29) else (if b < 1755 then 30 else (if b < 1815 then 31 else 32))) else (if b < 2625 then (if b < 2535 then 33 else 34) else (if b < 2673 then 35 else (if b < 3087 then 36 else 37)))))) else (if b < 11475 then (if b < 5985 then (if b < 4125 then (if b < 3267 then (if b < 3159 then 38 else 39) else (if b < 4095 then 40 else 41)) else (if b < 4875 then (if b < 4563 then 42 else 43) else (if b < 5145 then 44 else (if b < 5355 then 45 else 46)))) else (if b < 8925 then (if b < 7245 then (if b < 6825 then 47 else 48) else (if b < 7425 then 49 else (if b < 8775 then 50 else 51))) else (if b < 9375 then (if b < 9261 then 52 else 53) else (if b < 9975 then 54 else (if b < 10935 then 55 else 56))))) else (if b < 17955 then (if b < 15309 then (if b < 12375 then (if b < 12285 then 57 else 58) else (if b < 13365 then 59 else (if b < 14625 then 60 else 61))) else (if b < 15795 then (if b < 15435 then 62 else 63) else (if b < 16065 then 64 else (if b < 16335 then 65 else 66)))) else (if b < 22815 then (if b < 19125 then (if b < 18375 then 67 else 68) else (if b < 19965 then 69 else (if b < 20655 then 70 else 71))) else (if b < 25725 then (if b < 24057 then 72 else 73) else (if b < 35937 then 74 else (if b < 37125 then 75 else 76))))))) else (if b < 197505 then (if b < 100485 then (if b < 65835 then (if b < 54675 then (if b < 46305 then (if b < 45375 then 77 else 78) else (if b < 50421 then 79 else 80)) else (if b < 58905 then (if b < 57375 then 81 else 82) else (if b < 59895 then 83 else (if b < 63375 then 84 else 85)))) else (if b < 84375 then (if b < 79695 then (if b < 78125 then 86 else 87) else (if b < 80325 then 88 else (if b < 83349 then 89 else 90))) else (if b < 89775 then (if b < 85995 then 91 else 92) else (if b < 98175 then 93 else (if b < 99825 then 94 else 95))))) else (if b < 133875 then (if b < 110565 then (if b < 107163 then (if b < 102375 then 96 else 97) else (if b < 108675 then 98 else (if b < 109725 then 99 else 100))) else (if b < 125685 then (if b < 112455 then 101 else 102) else (if b < 128625 then 103 else (if b < 132825 then 104 else 105)))) else (if b < 159705 then (if b < 144585 then (if b < 135135 then 106 else 107) else (if b < 149625 then 108 else (if b < 152145 then 109 else 110))) else (if b < 176715 then (if b < 161595 then 111 else 112) else (if b < 177147 then 113 else (if b < 179685 then 114 else 115)))))) else (if b < 516375 then (if b < 334125 then (if b < 252105 then (if b < 234375 then (if b < 231525 then 116 else 117) else (if b < 239085 then 118 else 119)) else (if b < 273105 then (if b < 259875 then 120 else 121) else (if b < 273375 then 122 else (if b < 307125 then 123 else 124)))) else (if b < 416745 then (if b < 394875 then (if b < 385875 then 125 else 126) else (if b < 401625 then 127 else (if b < 408375 then 128 else 129))) else (if b < 448875 then (if b < 419265 then 130 else 131) else (if b < 453789 then 132 else (if b < 499125 then 133 else 134))))) else (if b < 1044225 then (if b < 750141 then (if b < 692055 then (if b < 570375 then 135 else 136) else (if b < 698775 then 137 else (if b < 703125 then 138 else 139))) else (if b < 898425 then (if b < 855855 then 140 else 141) else (if b < 987525 then 142 else (if b < 1036035 then 143 else 144)))) else (if b < 1237005 then (if b < 1157625 then (if b < 1153425 then 145 else 146) else (if b < 1167075 then 147 else (if b < 1195425 then 148 else 149))) else (if b < 1276275 then (if b < 1257795 then 150 else 151) else (if b < 1306305 then 152 else (if b < 1382535 then 153 else 154)))))))) else (if b < 20675655 then (if b < 2764125 then (if b < 1904175 then (if b < 1617165 then (if b < 1486485 then (if b < 1426425 then (if b < 1412775 then 155 else 156) else (if b < 1472625 then 157 else 158)) else (if b < 1507275 then (if b < 1497375 then 159 else 160) else (if b < 1590435 then 161 else (if b < 1611225 then 162 else 163)))) else (if b < 1756755 then (if b < 1666665 then (if b < 1645875 then 164 else 165) else (if b < 1673595 then 166 else (if b < 1726725 then 167 else 168))) else (if b < 1781325 then (if b < 1777545 then 169 else 170) else (if b < 1819125 then 171 else (if b < 1846845 then 172 else 173))))) else (if b < 2177175 then (if b < 2109375 then (if b < 1943865 then (if b < 1923075 then 174 else 175) else (if b < 1992375 then 176 else 177)) else (if b < 2149875 then (if b < 2110185 then 178 else 179) else (if b < 2151765 then 180 else (if b < 2172555 then 181 else 182)))) else (if b < 2338875 then (if b < 2268945 then (if b < 2255715 then 183 else 184) else (if b < 2272725 then 185 else (if b < 2327325 then 186 else 187))) else (if b < 2629935 then (if b < 2512125 then 188 else 189) else (if b < 2685375 then 190 else (if b < 2713095 then 191 else 192)))))) else (if b < 8804565 then (if b < 3803625 then (if b < 3004155 then (if b < 2858625 then (if b < 2811375 then 193 else 194) else (if b < 2900205 then 195 else 196)) else (if b < 3316005 then (if b < 3142125 then 197 else 198) else (if b < 3614625 then 199 else (if b < 3752595 then 200 else 201)))) else (if b < 6288975 then (if b < 4039875 then (if b < 3992625 then 202 else 203) else (if b < 4890375 then 204 else (if b < 5498955 then 205 else 206))) else (if b < 6834375 then (if b < 6827625 then 207 else 208) else (if b < 7612605 then 209 else (if b < 8528625 then 210 else 211))))) else (if b < 15540525 then (if b < 11486475 then (if b < 10418625 then (if b < 10380825 then 212 else 213) else (if b < 10481625 then 214 else (if b < 11320155 then 215 else 216))) else (if b < 12837825 then (if b < 12687675 then 217 else 218) else (if b < 14533155 then 219 else (if b < 14549535 then 220 else 221)))) else (if b < 17972955 then (if b < 16787925 then (if b < 16081065 then 222 else 223) else (if b < 17301375 then 224 else (if b < 17612595 then 225 else 226))) else (if b < 19144125 then (if b < 18685485 then 227 else 228) else (if b < 19594575 then 229 else (if b < 20322225 then 230 else 231))))))) else (if b < 41666625 then (if b < 31444875 then (if b < 25623675 then (if b < 22207185 then (if b < 21396375 then (if b < 20945925 then 232 else 233) else (if b < 21756735 then 234 else 235)) else (if b < 23108085 then (if b < 22837815 then 236 else 237) else (if b < 23738715 then 238 else (if b < 24999975 then 239 else 240)))) else (if b < 27972945 then (if b < 27390825 then (if b < 25900875 then 241 else 242) else (if b < 27432405 then 243 else (if b < 27702675 then 244 else 245))) else (if b < 29054025 then (if b < 28333305 then 246 else 247) else (if b < 29324295 then 248 else (if b < 31396365 then 249 else 250))))) else (if b < 36226575 then (if b < 34909875 then (if b < 32657625 then (if b < 31756725 then 251 else 252) else (if b < 32692275 then 253 else (if b < 32927895 then 254 else 255))) else (if b < 35270235 then (if b < 34999965 then 256 else 257) else (if b < 35810775 then 258 else (if b < 35990955 then 259 else 260)))) else (if b < 40429125 then (if b < 37993725 then (if b < 37702665 then 261 else 262) else (if b < 38783745 then 263 else (if b < 39864825 then 264 else 265))) else (if b < 40675635 then (if b < 40585545 then 266 else 267) else (if b < 41216175 then 268 else (if b < 41528025 then 269 else 270)))))) else (if b < 221306085 then (if b < 52130925 then (if b < 46171125 then (if b < 44999955 then (if b < 44459415 then 271 else 272) else (if b < 45180135 then 273 else 274)) else (if b < 48423375 then (if b < 46829475 then 275 else 276) else (if b < 49864815 then 277 else (if b < 50135085 then 278 else 279)))) else (if b < 114189075 then (if b < 52927875 then (if b < 52297245 then 280 else 281) else (if b < 56723625 then 282 else (if b < 57162105 then 283 else 284))) else (if b < 190315125 then (if b < 159864705 then 285 else 286) else (if b < 205540335 then 287 else (if b < 220114125 then 288 else 289))))) else (if b < 459635715 then (if b < 308963655 then (if b < 255353175 then (if b < 251215965 then 290 else 291) else (if b < 283003875 then 292 else (if b < 301781025 then 293 else 294))) else (if b < 363328875 then (if b < 357494445 then 295 else 296) else (if b < 368843475 then 297 else (if b < 425588625 then 298 else 299)))) else (if b < 5252382135 then (if b < 3319591275 then (if b < 467137125 then 300 else 301) else (if b < 4634454825 then 302 else (if b < 4647427785 then 303 else 304))) else (if b < 5975264295 then (if b < 5532652125 then 305 else 306) else (if b < 6060440925 then 307 else (if b < 6488236755 then 308 else 309)))))))))
def rowOK (i : ℕ) := packedCheck .paired 12 PrimeScan.empty (atRow i)
def known := hit atRow index 310
def b0 := checkedBlock rowOK 0 9
def b1 := checkedBlock rowOK 9 1
def b2 := checkedBlock rowOK 10 10
def b3 := checkedBlock rowOK 20 2
def b4 := checkedBlock rowOK 22 1
def b5 := checkedBlock rowOK 23 6
def b6 := checkedBlock rowOK 29 6
def b7 := checkedBlock rowOK 35 1
def b8 := checkedBlock rowOK 36 5
def b9 := checkedBlock rowOK 41 1
def b10 := checkedBlock rowOK 42 8
def b11 := checkedBlock rowOK 50 1
def b12 := checkedBlock rowOK 51 5
def b13 := checkedBlock rowOK 56 2
def b14 := checkedBlock rowOK 58 1
def b15 := checkedBlock rowOK 59 1
def b16 := checkedBlock rowOK 60 3
def b17 := checkedBlock rowOK 63 1
def b18 := checkedBlock rowOK 64 4
def b19 := checkedBlock rowOK 68 1
def b20 := checkedBlock rowOK 69 10
def b21 := checkedBlock rowOK 79 2
def b22 := checkedBlock rowOK 81 1
def b23 := checkedBlock rowOK 82 1
def b24 := checkedBlock rowOK 83 1
def b25 := checkedBlock rowOK 84 5
def b26 := checkedBlock rowOK 89 2
def b27 := checkedBlock rowOK 91 1
def b28 := checkedBlock rowOK 92 1
def b29 := checkedBlock rowOK 93 4
def b30 := checkedBlock rowOK 97 1
def b31 := checkedBlock rowOK 98 3
def b32 := checkedBlock rowOK 101 1
def b33 := checkedBlock rowOK 102 5
def b34 := checkedBlock rowOK 107 1
def b35 := checkedBlock rowOK 108 5
def b36 := checkedBlock rowOK 113 4
def b37 := checkedBlock rowOK 117 1
def b38 := checkedBlock rowOK 118 3
def b39 := checkedBlock rowOK 121 1
def b40 := checkedBlock rowOK 122 4
def b41 := checkedBlock rowOK 126 2
def b42 := checkedBlock rowOK 128 2
def b43 := checkedBlock rowOK 130 1
def b44 := checkedBlock rowOK 131 10
def b45 := checkedBlock rowOK 141 1
def b46 := checkedBlock rowOK 142 1
def b47 := checkedBlock rowOK 143 1
def b48 := checkedBlock rowOK 144 1
def b49 := checkedBlock rowOK 145 1
def b50 := checkedBlock rowOK 146 2
def b51 := checkedBlock rowOK 148 1
def b52 := checkedBlock rowOK 149 1
def b53 := checkedBlock rowOK 150 1
def b54 := checkedBlock rowOK 151 1
def b55 := checkedBlock rowOK 152 1
def b56 := checkedBlock rowOK 153 1
def b57 := checkedBlock rowOK 154 2
def b58 := checkedBlock rowOK 156 1
def b59 := checkedBlock rowOK 157 1
def b60 := checkedBlock rowOK 158 1
def b61 := checkedBlock rowOK 159 1
def b62 := checkedBlock rowOK 160 2
def b63 := checkedBlock rowOK 162 1
def b64 := checkedBlock rowOK 163 5
def b65 := checkedBlock rowOK 168 1
def b66 := checkedBlock rowOK 169 1
def b67 := checkedBlock rowOK 170 2
def b68 := checkedBlock rowOK 172 1
def b69 := checkedBlock rowOK 173 6
def b70 := checkedBlock rowOK 179 1
def b71 := checkedBlock rowOK 180 1
def b72 := checkedBlock rowOK 181 7
def b73 := checkedBlock rowOK 188 1
def b74 := checkedBlock rowOK 189 5
def b75 := checkedBlock rowOK 194 1
def b76 := checkedBlock rowOK 195 1
def b77 := checkedBlock rowOK 196 7
def b78 := checkedBlock rowOK 203 9
def b79 := checkedBlock rowOK 212 5
def b80 := checkedBlock rowOK 217 1
def b81 := checkedBlock rowOK 218 1
def b82 := checkedBlock rowOK 219 1
def b83 := checkedBlock rowOK 220 1
def b84 := checkedBlock rowOK 221 1
def b85 := checkedBlock rowOK 222 1
def b86 := checkedBlock rowOK 223 1
def b87 := checkedBlock rowOK 224 2
def b88 := checkedBlock rowOK 226 1
def b89 := checkedBlock rowOK 227 2
def b90 := checkedBlock rowOK 229 1
def b91 := checkedBlock rowOK 230 1
def b92 := checkedBlock rowOK 231 1
def b93 := checkedBlock rowOK 232 1
def b94 := checkedBlock rowOK 233 1
def b95 := checkedBlock rowOK 234 1
def b96 := checkedBlock rowOK 235 1
def b97 := checkedBlock rowOK 236 2
def b98 := checkedBlock rowOK 238 2
def b99 := checkedBlock rowOK 240 2
def b100 := checkedBlock rowOK 242 2
def b101 := checkedBlock rowOK 244 3
def b102 := checkedBlock rowOK 247 6
def b103 := checkedBlock rowOK 253 5
def b104 := checkedBlock rowOK 258 15
def b105 := checkedBlock rowOK 273 37
private theorem allRows : RowSpan rowOK 0 310 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b0.checked (PrimePower.RowSpan.join b1.checked b2.checked)) (PrimePower.RowSpan.join b3.checked (PrimePower.RowSpan.join b4.checked b5.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b6.checked (PrimePower.RowSpan.join b7.checked b8.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b9.checked b10.checked) (PrimePower.RowSpan.join b11.checked b12.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b13.checked (PrimePower.RowSpan.join b14.checked b15.checked)) (PrimePower.RowSpan.join b16.checked (PrimePower.RowSpan.join b17.checked b18.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b19.checked (PrimePower.RowSpan.join b20.checked b21.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b22.checked b23.checked) (PrimePower.RowSpan.join b24.checked b25.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b26.checked (PrimePower.RowSpan.join b27.checked b28.checked)) (PrimePower.RowSpan.join b29.checked (PrimePower.RowSpan.join b30.checked b31.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b32.checked (PrimePower.RowSpan.join b33.checked b34.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b35.checked b36.checked) (PrimePower.RowSpan.join b37.checked b38.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b39.checked (PrimePower.RowSpan.join b40.checked b41.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b42.checked b43.checked) (PrimePower.RowSpan.join b44.checked b45.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b46.checked (PrimePower.RowSpan.join b47.checked b48.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b49.checked b50.checked) (PrimePower.RowSpan.join b51.checked b52.checked)))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b53.checked (PrimePower.RowSpan.join b54.checked b55.checked)) (PrimePower.RowSpan.join b56.checked (PrimePower.RowSpan.join b57.checked b58.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b59.checked (PrimePower.RowSpan.join b60.checked b61.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b62.checked b63.checked) (PrimePower.RowSpan.join b64.checked b65.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b66.checked (PrimePower.RowSpan.join b67.checked b68.checked)) (PrimePower.RowSpan.join b69.checked (PrimePower.RowSpan.join b70.checked b71.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b72.checked (PrimePower.RowSpan.join b73.checked b74.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b75.checked b76.checked) (PrimePower.RowSpan.join b77.checked b78.checked))))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b79.checked (PrimePower.RowSpan.join b80.checked b81.checked)) (PrimePower.RowSpan.join b82.checked (PrimePower.RowSpan.join b83.checked b84.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b85.checked (PrimePower.RowSpan.join b86.checked b87.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b88.checked b89.checked) (PrimePower.RowSpan.join b90.checked b91.checked)))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join b92.checked (PrimePower.RowSpan.join b93.checked b94.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b95.checked b96.checked) (PrimePower.RowSpan.join b97.checked b98.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b99.checked (PrimePower.RowSpan.join b100.checked b101.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join b102.checked b103.checked) (PrimePower.RowSpan.join b104.checked b105.checked)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rootChecked : subtree .paired 12 known 12 (SquarefulTrees.divisorCount .paired 12) (SquarefulTrees.lower .paired) 1 = true := by decide +kernel
theorem checked : search .paired 12 = true := PrimeScan.expand _ _ _ known (hit_sound _ _ atRow index 310 allRows) _ _ _ _ rootChecked
end A340230.R12Paired
end

/- CompositeClassification -/
section
namespace A340230.CompositeRuns

/-- Necessary shapes of any counterexample below the proposed minimum. The
last two cases have the same odd anchor, of divisor count 384. -/
theorem small_composite_shapes {m : ℕ} (hm : 1 < m) (small : m < 213536830501)
    (hp : ¬m.Prime) (hn : ¬IsSquare m) (h : Counts m m.divisors.card) :
    (m%8 = 5 ∧ (m.divisors.card = 4 ∨ m.divisors.card = 8)) ∨
    (m.divisors.card = 6 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4*p) ∨
    (m%2 = 1 ∧ m.divisors.card = 6) ∨ (m%2 = 0 ∧ m.divisors.card = 12) := by
  have pos : 0 < m := by omega
  rcases survivor_class hm small hp hn h with ⟨even,ks⟩ | ⟨odd,ks⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ks
    rcases ks with h6 | h12 | h18 | h24
    · rw [h6] at h
      rcases SixStart.even_run_shapes (by omega : 2 ∣ m) h with shape | ⟨p,pr,po,rfl⟩
      · exact Or.inr (Or.inl ⟨h6,shape⟩)
      · exact (twice_square pr po small h square_checked).elim
    · exact Or.inr (Or.inr (Or.inr ⟨even,h12⟩))
    · exact (no_eighteen_divisors pos small (h18 ▸ h)).elim
    · exact (even_paired (K:=12) pos small even (show Counts m 24 from h24 ▸ h)
        R12Paired.checked).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ks
    rcases ks with h4 | h6 | h8 | h10 | h12
    · left; refine ⟨?_,Or.inl h4⟩
      by_contra fail
      have := AnchorClasses.three_dvd_tau_start fail h
      omega
    · exact Or.inr (Or.inr (Or.inl ⟨odd,h6⟩))
    · left; refine ⟨?_,Or.inr h8⟩
      by_contra fail
      have := AnchorClasses.three_dvd_tau_start fail h
      omega
    · exact (TenCertificate.no_ten_divisors pos small (h10 ▸ h)).elim
    · exact (odd_paired pos small odd (h12 ▸ h) R12Paired.checked).elim

end A340230.CompositeRuns
end

/- EightStart -/
section
namespace A340230.EightStart

open ExactEnumeration (needed)

private def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

/-- The common case skips both divisor-count divisions for a prime that does
not divide the current cofactor. -/
def trial : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [],n,t => some (n,t)
  | p::ps,n,t =>
    if n%p != 0 then trial ps n t else
      let er := StripCounts.stripPow p 48 n
      if t%(er.1+1) = 0 then trial ps er.2 (t/(er.1+1)) else none

private theorem trial_eq (ps : List ℕ) (n t : ℕ) :
    trial ps n t = StripCounts.stripList ps n t := by
  induction ps generalizing n t with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : n%p = 0
    · simp [trial,StripCounts.stripList,h,ih]
    · have er : StripCounts.stripPow p 48 n = (0,n) := by
        change (if n%p = 0 then _ else _) = _
        rw [if_neg h]
      simp [trial,StripCounts.stripList,h,er,ih,Nat.mod_one]

def rejectAt (n t : ℕ) : Bool :=
  match trial primes n t with
  | none => true
  | some (r,k) => if k = 1 then r != 1 else decide (r < 68^(needed k))

private theorem singleton {r : ℕ} (hr : 0 < r) (h : r.divisors.card = 1) : r = 1 := by
  by_contra ne
  have subs : ({1,r} : Finset ℕ) ⊆ r.divisors := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,hr.ne'⟩
    · exact ⟨dvd_rfl,hr.ne'⟩
  have k := Finset.card_le_card subs
  simp [h,Ne.symm ne] at k

theorem rejectAt_sound {n t : ℕ} (hn : n ≠ 0) (ht : n.divisors.card = t) : rejectAt n t = false := by
  have hp : ∀ p∈primes, Nat.Prime p := by decide
  have cover : ∀ p : Fin 68, p.val.Prime → p.val∈primes := by decide
  obtain ⟨r,k,ret,rpos,hk,_,excluded⟩ := StripCounts.stripList_sound primes n t hp hn ht
  have rough (p : ℕ) (hprime : p.Prime) (hd : p ∣ r) : 68 ≤ p := by
    by_contra! small
    exact excluded p (cover ⟨p,small⟩ hprime) hd
  have chain := divisorChain_of_pos r 68 rpos.ne' rough
  rw [hk] at chain
  have low := chain.rough_power (by decide) (ExactEnumeration.needed_bound k)
  rw [rejectAt,trial_eq,ret]
  change (if k = 1 then r != 1 else decide (r < 68^(needed k))) = false
  by_cases one : k = 1
  · simp [one,singleton rpos (hk.trans one)]
  · simp [one,not_lt_of_ge low]

def reject (q : ℕ) : Bool :=
  rejectAt (q-1) 256 || rejectAt (q-2) 128 || rejectAt (q-3) 64 ||
  rejectAt (q-5) 16 || rejectAt (q-6) 8 || rejectAt (q-4) 32

theorem reject_sound {m : ℕ} (hm : 0 < m) (counts : ∀ i < 7, (m+i).divisors.card = 2^i*8) :
    reject (m+6) = false := by
  have h (i : ℕ) (hi : i < 7) := rejectAt_sound (show m+i ≠ 0 by omega) (counts i hi)
  have q (i : ℕ) (hi : i < 7) : m+6-(6-i) = m+i := by omega
  simp only [reject,Bool.or_eq_false_iff]
  exact ⟨⟨⟨⟨⟨by simpa using h 5 (by decide),by simpa using h 4 (by decide)⟩,
    by simpa using h 3 (by decide)⟩,by simpa using h 1 (by decide)⟩,
    by simpa using h 0 (by decide)⟩,by simpa using h 2 (by decide)⟩


def residues (base e : ℕ) : List ℕ :=
  (List.range 8).filter fun r => (base%8*(r^e%8))%8 == 3

theorem mem_residues {base p e : ℕ} (h : (base*p^e)%8 = 3) : p%8 ∈ residues base e := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  rw [Nat.mul_mod, Nat.pow_mod] at h
  simpa using h

def search : Bool := ExactEnumeration.verify 213536830506 8 PrimeFilter.possiblePrime reject
  ExactEnumeration.divisorChoices residues 10 512 3 1

theorem exclude_of_search (checked : search = true) {m : ℕ} (hm : 0 < m)
    (hB : m < 213536830501) (res : m%8 = 5)
    (counts : ∀ i < 7, (m+i).divisors.card = 2^i*8) : False := by
  have even : ¬2 ∣ m+6 := by omega
  have rough (p : ℕ) (hp : p.Prime) (hd : p ∣ m+6) : 3 ≤ p := by
    have lower := hp.two_le
    by_contra! high
    have same : p = 2 := by omega
    exact even (same ▸ hd)
  have count : (m+6).divisors.card = 512 := by simpa using counts 6 (by decide)
  have chain := divisorChain_of_pos (m+6) 3 (by omega) rough
  rw [count] at chain
  have ok := ExactEnumeration.verify_sound 213536830506 8 3 PrimeFilter.possiblePrime reject
    ExactEnumeration.divisorChoices residues (fun q => q%8 = 3) ExactEnumeration.mem_divisorChoices
    (fun _ _ _ _ _ _ hh => mem_residues hh) 10 3 512 (m+6) 1 (by decide) (by decide)
    (fun p hp _ => PrimeFilter.possiblePrime_prime p hp) chain (by simpa using (show m+6 ≤ 213536830506 by omega))
    (by simpa using (show (m+6)%8 = 3 by omega)) checked
  simp [reject_sound hm counts] at ok

end A340230.EightStart
end

/- EightCertificate -/
section
namespace A340230.EightCertificate
open A340230.EightStart A340230.ExactEnumeration A340230.PrimePower

private def pack0 : Array ℕ := #[0xa019009, 0xe021009, 0x16031009, 0x2a020808, 0x42030808, 0x4e038808, 0x66048808, 0xfa018809, 0x14a030407, 0x186038407, 0x1fe048407, 0x23a050407, 0x252030408, 0x2ae020809, 0x2be038408, 0x396048408, 0x402050408, 0x80a020408, 0xaaa038206, 0xdb6038207, 0xdf2048206, 0xf96050206, 0x103e030207, 0x1116010409, 0x11ee048207, 0x12de060206, 0x1332038207, 0x140a050207, 0x17ca078206, 0x1842060207, 0x191a048207, 0x1c0e050207]
private def pack1 : Array ℕ := #[0x1e96078207, 0x1f32030408, 0x203a030207, 0x21f6060207, 0x2616038207, 0x2832020207, 0x31ce048207, 0x37aa050207, 0x485a020208, 0x7d82048106, 0x8c46050106, 0x96d2038106, 0x9966048105, 0x9bfa030207, 0xa9ce060106, 0xab72050105, 0xc53a048106, 0xcf8a060105, 0xd61a078106, 0xdc6e050106, 0xe196030106, 0xe4de080106, 0x10176038207, 0x105ae078105, 0x10a9a038106, 0x10ad6060106, 0x1112a098106, 0x117ba080105, 0x118c2030208, 0x1220a030107, 0x12eb20a8106, 0x14dde098105]
private def pack2 : Array ℕ := #[0x15072078106, 0x156c6038107, 0x15ca2048106, 0x167a6080106, 0x169c2020107, 0x185a6050106, 0x1ad42098106, 0x1c03e048107, 0x1cf6e038208, 0x1d7ae060106, 0x1f4fa050107, 0x252ba078106, 0x25e72060107, 0x2625a018409, 0x27bbe080106, 0x2fca6078107, 0x3ece2020107, 0x443d6030106, 0x56496048085, 0x57bca030107, 0x60702050085, 0x65f9a048085, 0x70a3a038106, 0x71f8e050085, 0x7270e018208, 0x74bda060085, 0x7ad4e030107, 0x7ca2e048084, 0x89f76060085, 0x8b4ca050084, 0x90d26038107, 0x9331e078085]
private def pack3 : Array ℕ := #[0x95f6a038086, 0x9d58a080085, 0xa8a02060084, 0xadf52078085, 0xb9f46080085, 0xbbcce098085, 0xc41b2048086, 0xcac02038107, 0xd01a60a8085, 0xd49d6078084, 0xda4120b0085, 0xdb2d6050086, 0xddf22098085, 0xe3472080084, 0xee8ea0c0085, 0xf3b6a030107, 0xf5f0a0a8085, 0xfbe32048106, 0x101efe0b0085, 0x10951e060086, 0x10d02e0d8085, 0x10f446098084, 0x119ee60c0085, 0x12b7720f0085, 0x12c97e0a8084, 0x1359de0f8085, 0x13b41a0b0084, 0x13dec20d8085, 0x143dae048107, 0x14e88a078086, 0x1589520c0084, 0x161e9e0f0085]
private def pack4 : Array ℕ := #[0x1659ae080086, 0x1849260d8084, 0x192486038107, 0x1aad1a098086, 0x1d8f620a8086, 0x1f00860b0086, 0x21e2ce0c0086, 0x2353f2020087, 0x266286030086, 0x3f5c0a038086, 0x405f7e018108, 0x461b9e048044, 0x4d707e038085, 0x4e5b1a050044, 0x5eda12060044, 0x6390a2038086, 0x67198e038045, 0x6a9fe6030086, 0x779886078044, 0x7fd802080044, 0x86d2a6048045, 0x8916ba030087, 0x8dafc2048086, 0x96af32050045, 0x989676098044, 0xa9156e0a8044, 0xad2c26048085, 0xafffaa038086, 0xb154ea0b0044, 0xb6684a060045, 0xc1d3e20c0044, 0xc5ceb6050086]
private def pack5 : Array ℕ := #[0xda92560d8044, 0xdea67a048086, 0xe248b6038087, 0xe5fdee078045, 0xf1c3c2050085, 0xf350ca0f0044, 0xf5da7a080045, 0xfb90460f8044, 0x1144eba110044, 0x124cdb2120044, 0x125701e098045, 0x12d0d2e128044, 0x136d71e050086, 0x14529360a8045, 0x145cba2140044, 0x15505c20b0045, 0x1564a9a150044, 0x16f090e168044, 0x174beda0c0045, 0x18992e2048086, 0x19006fe188044, 0x1a085f6198044, 0x1a4547e0d8045, 0x1a8c5721a0044, 0x1b9446a1b0044, 0x1c183e61b8044, 0x1d3ea220f0045, 0x1e3c6ae0f8045, 0x1fa05fe048087, 0x2135c52110045, 0x233156a120045, 0x242f1f6128045]
private def pack6 : Array ℕ := #[0x272879a140045, 0x29240b2150045, 0x2b8f46e038045, 0x3bf9f16030046, 0x6168d56048045, 0x62ffcfa038046, 0x731ecda048045, 0x87fe1d2050045, 0x8cb3dee048044, 0xa0b7f3e050045, 0xc46f0da050044, 0xdd629f2048046, 0xf13bd7a060045, 0x11d182d6060045, 0x13512fc6050046, 0x15c72e22060044, 0x440fdebe038025, 0x4f252d5e048024, 0x6e7e77aa050024, 0x9833cd66048025, 0xc4009f32060024, 0xd47d0d82050025, 0x178ed80ea060025, 0x188e41036078024]
def row (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 3 then (if j < 1 then pack0 else (if j < 2 then pack1 else pack2)) else (if j < 5 then (if j < 4 then pack3 else pack4) else (if j < 6 then pack5 else pack6))))[i%32]?.getD 0
def index (b : ℕ) : ℕ :=
  (if b < 454545 then (if b < 32955 then (if b < 2565 then (if b < 343 then (if b < 51 then (if b < 21 then (if b < 7 then 0 else (if b < 11 then 1 else 2)) else (if b < 33 then 3 else (if b < 39 then 4 else 5))) else (if b < 195 then (if b < 125 then 6 else (if b < 165 then 7 else 8)) else (if b < 285 then (if b < 255 then 9 else 10) else (if b < 297 then 11 else 12)))) else (if b < 1785 then (if b < 513 then (if b < 351 then 13 else (if b < 459 then 14 else 15)) else (if b < 1365 then (if b < 1029 then 16 else 17) else (if b < 1755 then 18 else 19))) else (if b < 2187 then (if b < 1995 then 20 else (if b < 2079 then 21 else 22)) else (if b < 2415 then (if b < 2295 then 23 else 24) else (if b < 2457 then 25 else 26))))) else (if b < 9261 then (if b < 3993 then (if b < 3213 then (if b < 3045 then 27 else (if b < 3105 then 28 else 29)) else (if b < 3591 then 30 else (if b < 3915 then 31 else 32))) else (if b < 4875 then (if b < 4125 then 33 else (if b < 4347 then 34 else 35)) else (if b < 6375 then (if b < 5145 then 36 else 37) else (if b < 7125 then 38 else 39)))) else (if b < 21945 then (if b < 19305 then (if b < 16065 then 40 else (if b < 17955 then 41 else 42)) else (if b < 19965 then (if b < 19635 then 43 else 44) else (if b < 21735 then 45 else 46))) else (if b < 27405 then (if b < 25245 then 47 else (if b < 26565 then 48 else 49)) else (if b < 28875 then (if b < 28215 then 50 else 51) else (if b < 29295 then 52 else 53)))))) else (if b < 139755 then (if b < 46035 then (if b < 35937 then (if b < 34155 then (if b < 33495 then 54 else (if b < 34125 then 55 else 56)) else (if b < 34965 then 57 else (if b < 35805 then 58 else 59))) else (if b < 42735 then (if b < 37125 then 60 else (if b < 38745 then 61 else 62)) else (if b < 43875 then (if b < 43065 then 63 else 64) else (if b < 44625 then 65 else 66)))) else (if b < 64125 then (if b < 54945 then (if b < 46305 then 67 else (if b < 49875 then 68 else 69)) else (if b < 59319 then (if b < 57375 then 70 else 71) else (if b < 60375 then 72 else 73))) else (if b < 78125 then (if b < 76125 then 74 else (if b < 77625 then 75 else 76)) else (if b < 97875 then (if b < 81375 then 77 else 78) else (if b < 128625 then 79 else 80))))) else (if b < 296595 then (if b < 233415 then (if b < 197505 then (if b < 176715 then 81 else (if b < 179685 then 82 else 83)) else (if b < 208845 then 84 else (if b < 230685 then 85 else 86))) else (if b < 251559 then (if b < 234375 then 87 else (if b < 239085 then 88 else 89)) else (if b < 282555 then (if b < 255255 then 90 else 91) else (if b < 285285 then 92 else 93)))) else (if b < 384615 then (if b < 322245 then (if b < 301455 then 94 else (if b < 307125 then 95 else 96)) else (if b < 356265 then (if b < 345345 then 97 else 98) else (if b < 380835 then 99 else 100))) else (if b < 426195 then (if b < 401625 then 101 else (if b < 415233 then 102 else 103)) else (if b < 446985 then (if b < 435435 then 104 else 105) else (if b < 448875 then 106 else 107))))))) else (if b < 7414875 then (if b < 1157625 then (if b < 634095 then (if b < 528255 then (if b < 499125 then (if b < 465465 then 108 else (if b < 488565 then 109 else 110)) else (if b < 503685 then 111 else (if b < 515865 then 112 else 113))) else (if b < 555555 then (if b < 543375 then 114 else (if b < 550935 then 115 else 116)) else (if b < 613305 then (if b < 577395 then 117 else 118) else (if b < 615615 then 119 else 120)))) else (if b < 732375 then (if b < 663255 then (if b < 645645 then 121 else (if b < 651105 then 122 else 123)) else (if b < 705705 then (if b < 685125 then 124 else 125) else (if b < 724815 then 126 else 127))) else (if b < 874125 then (if b < 795795 then 128 else (if b < 823875 then 129 else 130)) else (if b < 1015875 then (if b < 968625 then 131 else 132) else (if b < 1110375 then 133 else 134))))) else (if b < 4417875 then (if b < 2567565 then (if b < 2109375 then (if b < 1257795 then 135 else (if b < 2076165 then 136 else 137)) else (if b < 2297295 then 138 else (if b < 2537535 then 139 else 140))) else (if b < 3378375 then (if b < 3108105 then 141 else (if b < 3262545 then 142 else 143)) else (if b < 3918915 then (if b < 3493875 then 144 else 145) else (if b < 4189185 then 146 else 147)))) else (if b < 5767125 then (if b < 4937625 then (if b < 4492125 then 148 else (if b < 4642785 then 149 else 150)) else (if b < 5540535 then (if b < 4999995 then 151 else 152) else (if b < 5674515 then 153 else 154))) else (if b < 6351345 then (if b < 5810805 then 155 else (if b < 5977125 then 156 else 157)) else (if b < 7162155 then (if b < 6481755 then 158 else 159) else (if b < 7295805 then 160 else 161)))))) else (if b < 17411625 then (if b < 11174625 then (if b < 9054045 then (if b < 7972965 then (if b < 7536375 then 162 else (if b < 7922145 then 163 else 164)) else (if b < 8056125 then 165 else (if b < 8243235 then 166 else 167))) else (if b < 9864855 then (if b < 9594585 then 168 else (if b < 9615375 then 169 else 170)) else (if b < 10654875 then (if b < 10185615 then 171 else 172) else (if b < 10675665 then 173 else 174)))) else (if b < 13773375 then (if b < 12214125 then (if b < 11216205 then 175 else (if b < 12027015 then 176 else 177)) else (if b < 13108095 then (if b < 12896625 then 178 else 179) else (if b < 13648635 then 180 else 181))) else (if b < 14729715 then (if b < 13918905 then 182 else (if b < 14459445 then 183 else 184)) else (if b < 15852375 then (if b < 15332625 then 185 else 186) else (if b < 16581375 then 187 else 188))))) else (if b < 102987885 then (if b < 31444875 then (if b < 20530125 then (if b < 18451125 then 189 else (if b < 18970875 then 190 else 191)) else (if b < 21569625 then 192 else (if b < 22837815 then 193 else 194))) else (if b < 60356205 then (if b < 51070635 then 195 else (if b < 51904125 then 196 else 197)) else (if b < 73768695 then (if b < 71299305 then 198 else 199) else (if b < 84262815 then 200 else 201)))) else (if b < 663918255 then (if b < 149471595 then (if b < 116069625 then 202 else (if b < 126475965 then 203 else 204)) else (if b < 182687505 then (if b < 162043875 then 205 else 206) else (if b < 570945375 then 207 else 208))) else (if b < 1644187545 then (if b < 926890965 then 209 else (if b < 1276765875 then 210 else 211)) else (if b < 3161899125 then (if b < 1782482625 then 212 else 213) else (if b < 3295807515 then 214 else 215))))))))
abbrev subtree := verify 213536830506 8 PrimeFilter.possiblePrime reject divisorChoices residues
def ok (i : ℕ) : Bool :=
  let x := row i
  subtree (x%16) (x/16%1024) (x/16384%2048) (x/33554432)
def known (d t lo b : ℕ) : Bool :=
  let i := index b
  let x := row i
  decide (i < 216) && x%16 == d && x/16%1024 == t && x/16384%2048 == lo && x/33554432 == b
theorem known_sound (h : RowSpan ok 0 216) (d t lo b : ℕ)
    (hit : known d t lo b = true) : subtree d t lo b = true := by
  simp only [known,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := hit
  simpa only [ok,hd,ht,hl,hb] using h (index b) (by omega) hi
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert0 : RowCertificate ok 0 3 :=
  ⟨rowBlock_sound ok 3 0 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert1 : RowCertificate ok 3 7 :=
  ⟨rowBlock_sound ok 4 3 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert2 : RowCertificate ok 7 8 :=
  ⟨rowBlock_sound ok 1 7 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert3 : RowCertificate ok 8 9 :=
  ⟨rowBlock_sound ok 1 8 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert4 : RowCertificate ok 9 18 :=
  ⟨rowBlock_sound ok 9 9 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert5 : RowCertificate ok 18 19 :=
  ⟨rowBlock_sound ok 1 18 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert6 : RowCertificate ok 19 20 :=
  ⟨rowBlock_sound ok 1 19 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert7 : RowCertificate ok 20 22 :=
  ⟨rowBlock_sound ok 2 20 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert8 : RowCertificate ok 22 23 :=
  ⟨rowBlock_sound ok 1 22 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert9 : RowCertificate ok 23 24 :=
  ⟨rowBlock_sound ok 1 23 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert10 : RowCertificate ok 24 26 :=
  ⟨rowBlock_sound ok 2 24 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert11 : RowCertificate ok 26 30 :=
  ⟨rowBlock_sound ok 4 26 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert12 : RowCertificate ok 30 34 :=
  ⟨rowBlock_sound ok 4 30 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert13 : RowCertificate ok 34 35 :=
  ⟨rowBlock_sound ok 1 34 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert14 : RowCertificate ok 35 37 :=
  ⟨rowBlock_sound ok 2 35 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert15 : RowCertificate ok 37 38 :=
  ⟨rowBlock_sound ok 1 37 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert16 : RowCertificate ok 38 41 :=
  ⟨rowBlock_sound ok 3 38 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert17 : RowCertificate ok 41 42 :=
  ⟨rowBlock_sound ok 1 41 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert18 : RowCertificate ok 42 43 :=
  ⟨rowBlock_sound ok 1 42 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert19 : RowCertificate ok 43 44 :=
  ⟨rowBlock_sound ok 1 43 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert20 : RowCertificate ok 44 45 :=
  ⟨rowBlock_sound ok 1 44 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert21 : RowCertificate ok 45 47 :=
  ⟨rowBlock_sound ok 2 45 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert22 : RowCertificate ok 47 48 :=
  ⟨rowBlock_sound ok 1 47 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert23 : RowCertificate ok 48 49 :=
  ⟨rowBlock_sound ok 1 48 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert24 : RowCertificate ok 49 52 :=
  ⟨rowBlock_sound ok 3 49 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert25 : RowCertificate ok 52 53 :=
  ⟨rowBlock_sound ok 1 52 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert26 : RowCertificate ok 53 56 :=
  ⟨rowBlock_sound ok 3 53 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert27 : RowCertificate ok 56 57 :=
  ⟨rowBlock_sound ok 1 56 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert28 : RowCertificate ok 57 61 :=
  ⟨rowBlock_sound ok 4 57 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert29 : RowCertificate ok 61 62 :=
  ⟨rowBlock_sound ok 1 61 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert30 : RowCertificate ok 62 65 :=
  ⟨rowBlock_sound ok 3 62 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert31 : RowCertificate ok 65 66 :=
  ⟨rowBlock_sound ok 1 65 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert32 : RowCertificate ok 66 68 :=
  ⟨rowBlock_sound ok 2 66 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert33 : RowCertificate ok 68 69 :=
  ⟨rowBlock_sound ok 1 68 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert34 : RowCertificate ok 69 80 :=
  ⟨rowBlock_sound ok 11 69 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert35 : RowCertificate ok 80 81 :=
  ⟨rowBlock_sound ok 1 80 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert36 : RowCertificate ok 81 82 :=
  ⟨rowBlock_sound ok 1 81 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert37 : RowCertificate ok 82 83 :=
  ⟨rowBlock_sound ok 1 82 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert38 : RowCertificate ok 83 84 :=
  ⟨rowBlock_sound ok 1 83 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert39 : RowCertificate ok 84 85 :=
  ⟨rowBlock_sound ok 1 84 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert40 : RowCertificate ok 85 86 :=
  ⟨rowBlock_sound ok 1 85 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert41 : RowCertificate ok 86 87 :=
  ⟨rowBlock_sound ok 1 86 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert42 : RowCertificate ok 87 88 :=
  ⟨rowBlock_sound ok 1 87 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert43 : RowCertificate ok 88 89 :=
  ⟨rowBlock_sound ok 1 88 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert44 : RowCertificate ok 89 90 :=
  ⟨rowBlock_sound ok 1 89 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert45 : RowCertificate ok 90 91 :=
  ⟨rowBlock_sound ok 1 90 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert46 : RowCertificate ok 91 92 :=
  ⟨rowBlock_sound ok 1 91 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert47 : RowCertificate ok 92 93 :=
  ⟨rowBlock_sound ok 1 92 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert48 : RowCertificate ok 93 94 :=
  ⟨rowBlock_sound ok 1 93 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert49 : RowCertificate ok 94 96 :=
  ⟨rowBlock_sound ok 2 94 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert50 : RowCertificate ok 96 97 :=
  ⟨rowBlock_sound ok 1 96 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert51 : RowCertificate ok 97 98 :=
  ⟨rowBlock_sound ok 1 97 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert52 : RowCertificate ok 98 99 :=
  ⟨rowBlock_sound ok 1 98 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert53 : RowCertificate ok 99 101 :=
  ⟨rowBlock_sound ok 2 99 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert54 : RowCertificate ok 101 102 :=
  ⟨rowBlock_sound ok 1 101 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert55 : RowCertificate ok 102 103 :=
  ⟨rowBlock_sound ok 1 102 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert56 : RowCertificate ok 103 107 :=
  ⟨rowBlock_sound ok 4 103 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert57 : RowCertificate ok 107 109 :=
  ⟨rowBlock_sound ok 2 107 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert58 : RowCertificate ok 109 118 :=
  ⟨rowBlock_sound ok 9 109 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert59 : RowCertificate ok 118 135 :=
  ⟨rowBlock_sound ok 17 118 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert60 : RowCertificate ok 135 136 :=
  ⟨rowBlock_sound ok 1 135 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert61 : RowCertificate ok 136 139 :=
  ⟨rowBlock_sound ok 3 136 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert62 : RowCertificate ok 139 140 :=
  ⟨rowBlock_sound ok 1 139 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert63 : RowCertificate ok 140 141 :=
  ⟨rowBlock_sound ok 1 140 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert64 : RowCertificate ok 141 142 :=
  ⟨rowBlock_sound ok 1 141 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert65 : RowCertificate ok 142 144 :=
  ⟨rowBlock_sound ok 2 142 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert66 : RowCertificate ok 144 145 :=
  ⟨rowBlock_sound ok 1 144 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert67 : RowCertificate ok 145 147 :=
  ⟨rowBlock_sound ok 2 145 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert68 : RowCertificate ok 147 148 :=
  ⟨rowBlock_sound ok 1 147 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert69 : RowCertificate ok 148 151 :=
  ⟨rowBlock_sound ok 3 148 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert70 : RowCertificate ok 151 153 :=
  ⟨rowBlock_sound ok 2 151 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert71 : RowCertificate ok 153 157 :=
  ⟨rowBlock_sound ok 4 153 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert72 : RowCertificate ok 157 163 :=
  ⟨rowBlock_sound ok 6 157 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert73 : RowCertificate ok 163 170 :=
  ⟨rowBlock_sound ok 7 163 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert74 : RowCertificate ok 170 195 :=
  ⟨rowBlock_sound ok 25 170 (by decide +kernel)⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def cert75 : RowCertificate ok 195 216 :=
  ⟨rowBlock_sound ok 21 195 (by decide +kernel)⟩
private theorem allRows : RowSpan ok 0 216 :=
  (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert0.checked cert1.checked) (RowSpan.join cert2.checked cert3.checked)) (RowSpan.join (RowSpan.join cert4.checked cert5.checked) (RowSpan.join cert6.checked (RowSpan.join cert7.checked cert8.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert9.checked cert10.checked) (RowSpan.join cert11.checked (RowSpan.join cert12.checked cert13.checked))) (RowSpan.join (RowSpan.join cert14.checked cert15.checked) (RowSpan.join cert16.checked (RowSpan.join cert17.checked cert18.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert19.checked cert20.checked) (RowSpan.join cert21.checked cert22.checked)) (RowSpan.join (RowSpan.join cert23.checked cert24.checked) (RowSpan.join cert25.checked (RowSpan.join cert26.checked cert27.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert28.checked cert29.checked) (RowSpan.join cert30.checked (RowSpan.join cert31.checked cert32.checked))) (RowSpan.join (RowSpan.join cert33.checked cert34.checked) (RowSpan.join cert35.checked (RowSpan.join cert36.checked cert37.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert38.checked cert39.checked) (RowSpan.join cert40.checked cert41.checked)) (RowSpan.join (RowSpan.join cert42.checked cert43.checked) (RowSpan.join cert44.checked (RowSpan.join cert45.checked cert46.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert47.checked cert48.checked) (RowSpan.join cert49.checked (RowSpan.join cert50.checked cert51.checked))) (RowSpan.join (RowSpan.join cert52.checked cert53.checked) (RowSpan.join cert54.checked (RowSpan.join cert55.checked cert56.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join cert57.checked cert58.checked) (RowSpan.join cert59.checked cert60.checked)) (RowSpan.join (RowSpan.join cert61.checked cert62.checked) (RowSpan.join cert63.checked (RowSpan.join cert64.checked cert65.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join cert66.checked cert67.checked) (RowSpan.join cert68.checked (RowSpan.join cert69.checked cert70.checked))) (RowSpan.join (RowSpan.join cert71.checked cert72.checked) (RowSpan.join cert73.checked (RowSpan.join cert74.checked cert75.checked)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rootChecked : verifyWith 213536830506 8 PrimeFilter.possiblePrime reject divisorChoices residues known 10 512 3 1 = true := by decide +kernel
theorem search_checked : search = true :=
  verifyWith_sound _ _ _ _ _ _ known (known_sound allRows) _ _ _ _ rootChecked
theorem no_eight_divisors {m : ℕ} (hm : 0 < m) (small : m < 213536830501) (res : m%8 = 5)
    (h : ∀ i < 7, (m+i).divisors.card = 2^i*8) : False :=
  exclude_of_search search_checked hm small res h
end A340230.EightCertificate
end

/- SmallCompositeShapes -/
section
namespace A340230.CompositeRuns

/-- The remaining starts have either four divisors, six divisors with the
indicated parity and factorization, or twelve divisors with even parity. -/
theorem remaining_shapes {m : ℕ} (hm : 1 < m) (small : m < 213536830501)
    (hp : ¬m.Prime) (hn : ¬IsSquare m) (h : Counts m m.divisors.card) :
    (m % 8 = 5 ∧ m.divisors.card = 4) ∨
    (m.divisors.card = 6 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4*p) ∨
    (m % 2 = 1 ∧ m.divisors.card = 6) ∨ (m % 2 = 0 ∧ m.divisors.card = 12) := by
  rcases small_composite_shapes hm small hp hn h with ⟨res, count | count⟩ | shape
  · exact Or.inl ⟨res,count⟩
  · exact (EightCertificate.no_eight_divisors (by omega) small res (count ▸ h)).elim
  · exact Or.inr shape

end A340230.CompositeRuns
end

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1.H4 :=
  by
  intro m hm small hp hn good
  exact A340230.CompositeRuns.remaining_shapes hm small hp hn good
