import OMAReductions.R_oeis_a340230_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Factorial

/-!
Prime starts for the seven-term doubling pattern in OEIS A340230.
The prime-start numerical minimum was previously recorded in OEIS A100366.

The last term q has 128 divisors and is coprime to 30. Peeling its least
prime power consumes v units from log2 of the divisor count and has exponent
2^v−1. The complete tree scans only primes that can satisfy the size bound.
Its final prime lies in one residue class modulo 24.

Two congruence tests, small prime divisors, and base-2 Fermat rejection
eliminate most leaves. The sparse witnesses then compare a neighboring
divisor count with its required value. Each subtree is independently
kernel checked. The final check verifies that these subtrees cover the
full search; all arithmetic uses the Lean kernel.
-/

namespace A340230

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

end A340230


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
      by_cases hk : k=0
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
        have hidx : lo+(p-lo)*1=p := by omega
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
    (m : ℕ) (hp : m.Prime) (hres : m%24=13) (hh : ((m+1)/2).Prime)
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


namespace A340230.PrimePower

private theorem scan_mono (f g : ℕ → Bool) (hfg : ∀ p, f p=true → g p=true)
    (cap exp step fuel start : ℕ) (h : scan f cap exp step fuel start=true) :
    scan g cap exp step fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [scan,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨hfg start h.1,ih _ h.2⟩
    · simp [scan,hs]

private theorem inspect_mono (bound : ℕ) (primeOK reject : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (hfg : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : inspect bound primeOK reject f k lo base v = true) :
    inspect bound primeOK reject g k lo base v = true := by
  by_cases hz : k-v=0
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
      (if k=0 then reject base else (List.range k).all fun j =>
        inspect bound primeOK reject (checkedTree bound primeOK reject known depth) k lo base (j+1))

theorem checkedTree_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (known : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, known d k l b=true → verify bound primeOK reject d k l b=true)
    (depth k lo base : ℕ) (h : checkedTree bound primeOK reject known depth k lo base=true) :
    verify bound primeOK reject depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [checkedTree,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [checkedTree,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [verify,if_pos hz] using (show reject base=true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact inspect_mono _ _ _ _ _ ih _ _ _ _ (h j hj)

/-- One packed row represents a depth, remaining weight, prime lower bound and product. -/
def rowCheck (bound : ℕ) (primeOK reject : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound primeOK reject (row%8) (row/8%8) (row/64%32768) (row/2097152)

def RowSpan (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true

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

theorem rowBlock_sound (ok : ℕ → Bool) (len start : ℕ) (hh : rowBlock ok len start=true) :
    RowSpan ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [rowBlock,Bool.and_eq_true] at hh
    intro i hlo hhi
    by_cases hi : i=start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)

def recognizedBy (rowAt indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := rowAt i
  decide (i<size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base

theorem recognizedBy_sound (bound : ℕ) (primeOK reject : ℕ → Bool) (rowAt indexOf : ℕ → ℕ)
    (size : ℕ) (hRows : RowSpan (fun i => rowCheck bound primeOK reject (rowAt i)) 0 size)
    (d k l b : ℕ) (hit : recognizedBy rowAt indexOf size d k l b=true) :
    verify bound primeOK reject d k l b=true := by
  simp only [recognizedBy,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := hit
  have h := hRows (indexOf b) (by omega) hi
  simpa only [rowCheck,hd,hk,hl,hb] using h

end A340230.PrimePower


namespace A340230.PrimeFilter

/-- Modular binary exponentiation. The fuel counts exponent bits. -/
def powLoop (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e=0 then acc % modulus else
      powLoop modulus fuel (if e%2=1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)

theorem powLoop_eq (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    powLoop n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [powLoop,he]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [powLoop,hz]
    rw [powLoop,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have hsq : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2=1
    · rw [if_pos he]
      have hmod := (Nat.mod_modEq (acc*a) n).mul hsq
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1=e by omega]
      rw [eq] at hmod
      exact hmod
    · rw [if_neg he]
      have hmod := (Nat.ModEq.refl acc).mul hsq
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2)=e by omega]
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
    (h₂ : m%48=37 ∨ m%768=637)
    (h₃ : m%9=1 ∨ m%9=4 ∨ m%81=25 ∨ m%81=52) : viable m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd smallMask=1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have cop (p : ℕ) (hp : p.Prime) (big : 997<p) : p.Coprime smallMask :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans smallMask_dvd))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨cop m hm (by omega), cop _ hh (by omega)⟩)
  simp only [viable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,fermatTwo_prime hm (by omega) hu⟩,
    fermatTwo_prime hh (by omega) bound⟩

end A340230.PrimeFilter


namespace A340230.PrimeRejection

/-- The exact divisor count stored for a smooth part, including the out-of-range value zero. -/
def count (d : ℕ) : ℕ := if d = 0 then 0 else smallTau d

theorem count_eq (d : ℕ) : count d = d.divisors.card := by
  by_cases h : d=0
  · simp [count,h]
  · simp [count,h,smallTau_eq h]

private theorem two_le_tau {u : ℕ} (hu : 1 < u) : 2 ≤ u.divisors.card := by
  have hn : u ≠ 0 := by omega
  have sub : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [Nat.mem_divisors,hn]
  simpa [ne_of_lt hu] using Finset.card_le_card sub

/-- A single sparse witness checks the factor d and rejects one incompatible divisor count.
The final test handles a rough cofactor, the preceding one a separately certified prime. -/
def fails (rarePrime : ℕ → Bool) (primeCase : Bool) (m j d td cutoff mask : ℕ) : Bool :=
  let n := m+j
  let u := n/d
  let t := 2^(j+1)
  let h := Nat.log2 (t/td)-1
  decide (j<7 ∧ d*u=n ∧ d.Coprime u ∧
    (t%td ≠ 0 ∨ (u=1 ∧ td≠t) ∨ (1<u ∧ td=t) ∨
      (primeCase=true ∧ rarePrime u=true ∧ 2*td≠t) ∨
      (u<(cutoff+1)^(h+1) ∧ td*2^h<t ∧ u.Coprime mask)))

theorem fails_sound (rarePrime : ℕ → Bool) (rare_ok : ∀ x, rarePrime x=true → x.Prime)
    (primeCase : Bool) (m j d td cutoff mask : ℕ) (hmask : mask=cutoff.factorial)
    (hcount : count d = td) (hm : m.Prime)
    (hr : ∀ i : ℕ, i<7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    fails rarePrime primeCase m j d td cutoff mask = false := by
  let n := m+j
  let u := n/d
  let t := 2^(j+1)
  let h := Nat.log2 (t/td)-1
  change decide (j<7 ∧ d*u=n ∧ d.Coprime u ∧
    (t%td ≠ 0 ∨ (u=1 ∧ td≠t) ∨ (1<u ∧ td=t) ∨
      (primeCase=true ∧ rarePrime u=true ∧ 2*td≠t) ∨
      (u<(cutoff+1)^(h+1) ∧ td*2^h<t ∧ u.Coprime mask))) = false
  apply decide_eq_false
  rintro ⟨hj,he,hco,hbad⟩
  have ht2 : m.divisors.card=2 := by simp [hm.divisors,ne_of_lt hm.one_lt]
  have ht : t=n.divisors.card := by simpa [t,n,pow_succ,ht2] using (hr j hj).symm
  have hu : u ≠ 0 := by
    intro hz
    rw [hz,Nat.mul_zero] at he
    have := hm.pos
    dsimp [n] at he
    omega
  have eq : t=td*u.divisors.card := by
    rw [ht,←he,hco.card_divisors_mul,←count_eq,hcount]
  have htpos : 0<t := by dsimp [t]; positivity
  rcases hbad with hdiv | ⟨hone,hne⟩ | ⟨hbig,hne⟩ | ⟨_,hp,hne⟩ | ⟨hshort,ltarget,hg⟩
  · exact hdiv (Nat.mod_eq_zero_of_dvd ⟨_,eq⟩)
  · apply hne
    simpa [hone] using eq.symm
  · have hpos : 0<td := by omega
    have htwo := two_le_tau hbig
    have hh := Nat.mul_le_mul_left td htwo
    omega
  · have hprime := rare_ok u hp
    have hp2 : u.divisors.card=2 := by simp [hprime.divisors,ne_of_lt hprime.one_lt]
    exact hne (by simpa [hp2,Nat.mul_comm] using eq.symm)
  · have cov : Covers (cutoff+1) mask := by
      intro p hp
      rw [hmask]
      exact Nat.dvd_factorial hp.pos (by omega)
    have low := rough_tau hu (Nat.succ_pos _) cov hg hshort
    have le : t ≤ td*2^h := eq.trans_le (Nat.mul_le_mul_left td low)
    exact (not_lt_of_ge le) ltarget

end A340230.PrimeRejection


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
    have f : m=5 := by omega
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
  have he' : e=0 ∨ e=1 ∨ e=3 ∨ e=7 ∨ e=15 := by
    have : e ≤ 15 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7 | h15
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card=1 := by omega
    rw [one_of_one uu] at he
    have mm : m=32765 := by norm_num at he; omega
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
  have he' : e=0 ∨ e=1 ∨ e=3 ∨ e=7 := by
    have : e ≤ 7 := by omega
    interval_cases e <;> first | decide | norm_num at divides
  rcases he' with h0 | h1 | h3 | h7
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e; norm_num at he; omega
  · subst e
    have uu : u.divisors.card=1 := by omega
    rw [one_of_one uu] at he
    have mm : m=2185 := by norm_num at he; omega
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


/-! Checked lookup hints for the 7,695 prime-start anchors that survive both
base-two Fermat tests. Every recovered hint must be validated against the input;
out-of-table lookups use zero. The catalog stores exact small-part values and
their claimed divisor counts; the mathematical checker verifies those claims. -/

namespace A340230.PrimeWitness

def smoothCatalog : Array ℕ := #[
  1, 3, 5, 6, 7, 8, 9, 11, 13, 17, 19, 23, 25,
  29, 31, 35, 37, 41, 42, 43, 47, 49, 53, 54, 55, 59,
  61, 65, 66, 67, 71, 73, 77, 78, 79, 81, 83, 85, 89,
  95, 97, 101, 102, 103, 105, 107, 109, 113, 114, 115, 121, 125,
  127, 131, 135, 137, 138, 139, 145, 149, 151, 155, 157, 163, 165,
  167, 169, 173, 174, 179, 181, 185, 186, 187, 189, 191, 195, 205,
  215, 222, 231, 235, 243, 246, 255, 258, 265, 273, 280, 282, 285,
  289, 295, 297, 305, 318, 345, 351, 354, 355, 357, 361, 365, 366,
  375, 378, 391, 395, 399, 402, 407, 415, 426, 427, 429, 435, 438,
  440, 445, 459, 465, 469, 474, 485, 493, 498, 505, 513, 515, 520,
  529, 534, 535, 545, 553, 555, 561, 565, 582, 606, 611, 615, 616,
  618, 621, 625, 627, 635, 640, 642, 645, 651, 654, 655, 667, 678,
  680, 685, 695, 705, 729, 741, 745, 759, 760, 762, 783, 785, 786,
  795, 822, 834, 835, 837, 841, 885, 894, 896, 897, 903, 906, 915,
  920, 943, 955, 957, 961, 985, 999, 1000, 1002, 1005, 1023, 1027, 1029,
  1038, 1057, 1065, 1074, 1086, 1107, 1115, 1135, 1139, 1145, 1146, 1147, 1158,
  1159, 1160, 1165, 1185, 1195, 1209, 1221, 1240, 1247, 1266, 1269, 1285, 1302,
  1313, 1315, 1335, 1338, 1345, 1353, 1355, 1362, 1369, 1374, 1405, 1408, 1455,
  1457, 1465, 1479, 1480, 1506, 1517, 1535, 1561, 1593, 1599, 1626, 1635, 1640,
  1647, 1653, 1655, 1662, 1685, 1686, 1695, 1698, 1720, 1735, 1795, 1807, 1849,
  1878, 1880, 1885, 1895, 1902, 1943, 1945, 1971, 1985, 2005, 2024, 2045, 2082,
  2095, 2118, 2120, 2133, 2154, 2165, 2176, 2209, 2241, 2245, 2247, 2263, 2274,
  2296, 2298, 2305, 2337, 2360, 2392, 2397, 2403, 2407, 2409, 2440, 2454, 2455,
  2497, 2514, 2526, 2584, 2632, 2658, 2680, 2694, 2697, 2728, 2778, 2781, 2840,
  2874, 2920, 2922, 2943, 2944, 2946, 2968, 2985, 3021, 3125, 3128, 3149, 3256,
  3297, 3306, 3320, 3337, 3375, 3429, 3477, 3537, 3567, 3599, 3615, 3741, 3784,
  3880, 3944, 3999, 4017, 4023, 4120, 4351, 4387, 4401, 4489, 4503, 4623, 5037,
  5311, 5371, 5513, 5609, 5699, 6561, 6681, 6889, 6939, 7240, 7314, 8473, 9159,
  9617, 9881, 10648, 11595, 12123, 12445, 12680, 13747, 14634, 14755, 17697, 17999, 23155,
  29032, 37855, 38056, 43878, 45006, 47814, 53192, 55014, 58312, 60104, 61720, 68375, 76672,
  85902, 94449, 98935, 105185, 114755, 121295, 129208, 183198, 184398, 197907, 200181, 245944, 278296,
  302216, 353240, 359934, 384721, 416635, 687606, 781842, 962751
]

def smoothTauCatalog : Array ℕ := #[
  1, 2, 2, 4, 2, 4, 3, 2, 2, 2, 2, 2, 3, 2, 2, 4, 2, 2, 8, 2, 2, 3, 2, 8,
  4, 2, 2, 4, 8, 2, 2, 2, 4, 8, 2, 5, 2, 4, 2, 4, 2, 2, 8, 2, 8, 2, 2, 2,
  8, 4, 3, 4, 2, 2, 8, 2, 8, 2, 4, 2, 2, 4, 2, 2, 8, 2, 3, 2, 8, 2, 2, 4,
  8, 4, 8, 2, 8, 4, 4, 8, 8, 4, 6, 8, 8, 8, 4, 8, 16, 8, 8, 3, 4, 8, 4, 8,
  8, 8, 8, 4, 8, 3, 4, 8, 8, 16, 4, 4, 8, 8, 4, 4, 8, 4, 8, 8, 8, 16, 4, 8,
  8, 4, 8, 4, 4, 8, 4, 8, 4, 16, 3, 8, 4, 4, 4, 8, 8, 4, 8, 8, 4, 8, 16, 8,
  8, 5, 8, 4, 16, 8, 8, 8, 8, 4, 4, 8, 16, 4, 4, 8, 7, 8, 4, 8, 16, 8, 8, 4,
  8, 8, 8, 8, 4, 8, 3, 8, 8, 16, 8, 8, 8, 8, 16, 4, 4, 8, 3, 4, 8, 16, 8, 8,
  8, 4, 8, 8, 4, 8, 8, 8, 8, 4, 4, 4, 4, 8, 4, 8, 4, 16, 4, 8, 4, 8, 8, 16,
  4, 8, 8, 4, 16, 4, 4, 8, 8, 4, 8, 4, 8, 3, 8, 4, 16, 8, 4, 4, 8, 16, 8, 4,
  4, 4, 8, 8, 8, 8, 16, 8, 8, 4, 8, 4, 8, 8, 8, 16, 4, 4, 4, 3, 8, 16, 8, 4,
  8, 4, 4, 8, 4, 4, 16, 4, 8, 4, 8, 16, 8, 8, 4, 16, 3, 8, 4, 8, 4, 8, 16, 8,
  4, 8, 16, 16, 8, 8, 4, 8, 16, 8, 4, 4, 8, 8, 16, 16, 8, 16, 8, 8, 16, 8, 8, 16,
  8, 16, 8, 8, 16, 8, 16, 8, 8, 6, 16, 4, 16, 8, 16, 16, 4, 16, 8, 8, 8, 8, 4, 8,
  8, 16, 16, 16, 8, 8, 8, 16, 4, 4, 8, 3, 8, 8, 8, 4, 4, 4, 4, 4, 9, 8, 3, 8,
  16, 16, 4, 8, 4, 4, 16, 8, 8, 8, 16, 4, 16, 8, 8, 4, 8, 16, 8, 16, 16, 16, 16, 16,
  16, 16, 16, 16, 8, 16, 16, 8, 8, 8, 8, 8, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 8, 8,
  8, 8, 8
]
def smoothValue (i : ℕ) : ℕ := smoothCatalog[i]?.getD 0
def smoothTau (i : ℕ) : ℕ := smoothTauCatalog[i]?.getD 0

/-- Zero is the direct test; codes 1 through 8 are inclusive sieve cutoffs.
Code 9 is the separate list of certified prime remainders. -/
def cutoffValue (code : ℕ) : ℕ :=
  (#[0,67,97,127,191,251,499,997,1999] : Array ℕ)[code]?.getD 0

private def bucket0 : Array ℕ := #[
  55242987864117, 61594023952437, 84466110500868, 117165589725237, 117377290936324
]

private def bucket1 : Array ℕ := #[
  160960125534261, 162575497756725, 170274494021685, 178011276771381, 190138073948164, 190896468066589, 195093916753924, 200267516280885, 214918366953572,
  214955437797492, 216821145477124, 220955616673845, 223545444204597, 224498099617845, 235454000201781, 238019363414020, 249669623685124, 263874765602836,
  265779834191925
]

private def bucket2 : Array ℕ := #[
  283615913771061, 283788243050740, 289467567136964, 293176731189316, 304227582411037, 307770065379517, 318850952004245, 318939120476164, 320582832570444,
  328383561663234, 344933073092661, 345394608013365, 364260860035125, 364566300794884, 368984170651837, 376734275547228, 381428519608324, 382597478416437,
  395205414682677, 397467186823221, 398368601473458, 401368762483875, 402037898149941
]

private def bucket3 : Array ℕ := #[
  426126782169141, 435968355795042, 443587286991581, 450162135351325, 451749718196277, 456853205745949, 464056419549237, 473620628045877, 473818049216565,
  474255313289245, 477269335932981, 482280647376925, 489807908909308, 491355701444893, 495522233925661, 506517528457468, 517718072295858, 527827531415628,
  531074314346500, 532234666443037, 536863224562746, 542220603818269, 554835542474805, 555110947815477, 559097421955125
]

private def bucket4 : Array ℕ := #[
  568621796098101, 576431685574660, 577426289263322, 595251336774164, 595654877065220, 600470594978324, 601432091471876, 602057990680580, 606752234754077,
  626367468875780, 627486460936364, 628466669781045, 628700126838837, 636717159350372, 647196853358612, 649782805332021, 653396743490451, 658183031554101,
  673092948676637, 677935916449845, 678193023090741, 680987175092277, 682486039007252, 683995560607797, 686330848411933, 687336757854307, 696881720787042,
  701184777846837
]

private def bucket5 : Array ℕ := #[
  704314273890738, 716761133154357, 726324659040260, 730761135849572, 734417264508981, 734808624529461, 735985403625572, 742846193926197, 764592921469956,
  772425381511221, 773397899051107, 773586589253685, 776517256425684, 784632640135660, 786554135708683, 791443125526869, 796789705474755, 799786914218418,
  802245803986973, 802502212255842, 807896475173298, 811471063437341, 812374831071285, 816556494487605, 818899366653956, 834440665957013, 834467001991572,
  842136359206965, 843925646159876
]

private def bucket6 : Array ℕ := #[
  846879289716740, 849623962550325, 858315426574340, 866430404460642, 866723941777461, 866758129584973, 874324146466820, 874519552811580, 879586641117954,
  880413936123957, 885665013379076, 891728411951389, 895995906555957, 915668010729572, 919096528666677, 923378996948996, 923501406670877, 924262619369501,
  925449986982020, 926646558982197, 929307766227042, 940278275592212, 941359374204981, 943531304374292, 945091086856196, 955619918692412, 960661177454612,
  961998237683732, 964310237642805, 966338112324018, 968466750963765, 972890918552363, 973920358040213, 979093230923780, 984482407186717, 984537149161540
]

private def bucket7 : Array ℕ := #[
  986594817015907, 988216487006237, 989418475966493, 990341976768596, 1007739504111620, 1022221658816565, 1029709196099637, 1031881918984196, 1038825185554436,
  1039727216766980, 1046216318857220, 1048397761676186, 1049270285971460, 1049978946125994, 1051325089644642, 1053602849968157, 1058807938240532, 1062170649112828,
  1064366911475741, 1068166390939701, 1068282899279876, 1068509375954997, 1080069133631541, 1084527080067092, 1098021347196981, 1099968011763765, 1100080226193437,
  1101914687340642, 1103357234860052, 1108269097222316, 1110352160555061, 1111255865294901, 1111450532380772, 1113409408699276, 1115824594813213, 1121760221790307,
  1124601474789380
]

private def bucket8 : Array ℕ := #[
  1128324170207261, 1128665701904700, 1128894424613525, 1138345339715637, 1143637869801796, 1147313332109388, 1159725950107701, 1166260831977572, 1180518205566980,
  1185421001949906, 1191681821704245, 1193618092786938, 1199043029697242, 1199464978776117, 1199747027894372, 1205239154409572, 1205598456336413, 1207137088503861,
  1211131555938589, 1212136773321626, 1217415739015221, 1220256992014588, 1221809386770452, 1223198524506165, 1226413040160797, 1231527295516772, 1233853828780052,
  1236144513298436, 1242894971895907, 1243555266494517, 1255726874558517, 1257346738880915, 1258711937646765, 1264298285007594
]

private def bucket9 : Array ℕ := #[
  1269152703250485, 1275014937247842, 1275589001162756, 1278558389088260, 1283541723971637, 1283691053252661, 1283744584106418, 1284835789983773, 1285483246866452,
  1287797634433077, 1292202458939445, 1293458859569156, 1293859625316356, 1299677885181956, 1302055130722500, 1302385916575842, 1304676645154820, 1311930637287477,
  1312597714075701, 1314220837372338, 1316756649626380, 1322944516804668, 1325105040523317, 1326647988662276, 1329154976591876, 1332694725886005, 1335160605442101,
  1340234233741365, 1341138378912013, 1342227923796021, 1346643336822837, 1348998694391837, 1350804144062517, 1353067039227957, 1353712316121141, 1356266537156893,
  1358841258901938, 1360263115399188, 1360869948325941, 1360950673997877, 1362747822133277, 1364232527106077, 1373706556997685, 1373843175964772, 1374489277038645,
  1380046589329461, 1383242696175620, 1383557583548420, 1383622014353524, 1391629842474309, 1396335263285301, 1399679817035780, 1400199138967605, 1405033144594436,
  1406544361750581, 1406607911747637
]

private def bucket10 : Array ℕ := #[
  1408435485343842, 1409132666761220, 1409913656651780, 1414162213974020, 1415663786328117, 1416859345420821, 1420793984255458, 1423785414316061, 1425456739607165,
  1431193745313821, 1433445432229941, 1447854886027618, 1449068448121986, 1450493192384516, 1450806186017173, 1451954842329757, 1455491313774596, 1457848961400885,
  1458390567694340, 1459171730613852, 1460911119990837, 1470392551801005, 1471834684063797, 1472417346849708, 1485708016156772, 1486684167036948, 1492943159100435,
  1494816738988061, 1495024605528117, 1503916984041572, 1510486679683818, 1511376787013685, 1519243411259445, 1520895711182901, 1523630144684085, 1530371531014197,
  1534297802223620, 1536404596936733, 1538132932231573, 1538633316892772, 1538916429266997, 1542310474743861, 1546630487277621
]

private def bucket11 : Array ℕ := #[
  1550060579663876, 1554989535932420, 1559107293872181, 1559948043157557, 1562445100023907, 1564690246991925, 1566034816086020, 1566280428245021, 1566790545769260,
  1572004111777845, 1578860178767925, 1579474209144885, 1580733758656541, 1580969433452573, 1583128047714818, 1584103053525045, 1584706778497077, 1602267761041428,
  1607173882445877, 1607584204916290, 1611107552407556, 1613929185488900, 1614071853679546, 1615556461133877, 1617653576434098, 1619937236578604, 1622676756717597,
  1624486632423477, 1629422094057572, 1631459692206092, 1633863130636308, 1638065302614020, 1644141054459957, 1645458858115125, 1658739442254258, 1662331250212917,
  1662871679991861, 1666045467897860, 1668075522555957, 1673227426030469, 1676607517058260, 1677878516985860, 1678405237669941, 1682308982309634, 1683142398902372,
  1684379972349956, 1685563640600652
]

private def bucket12 : Array ℕ := #[
  1692093678028082, 1692399118790660, 1694902473392181, 1696142454883074, 1698901646860317, 1699342385360900, 1699632081732018, 1700844398117149, 1701951381385220,
  1702891166040498, 1706400706920980, 1714893219385412, 1715946880979020, 1717158712901685, 1717290393101397, 1718114517209156, 1725184619511907, 1725846455517618,
  1728981566705732, 1731161754386548, 1735828385235042, 1737296905437698, 1743306960338997, 1745983503007842, 1750660030333522, 1751351187695388, 1757266159796277,
  1766775516250204, 1769729159790645, 1771449413742596, 1772748929695842, 1776969631596642, 1778967107536035, 1794623582973956, 1795407775203381, 1795581985640508,
  1799177426911396, 1804599787466756, 1807862020636772, 1808242359599389, 1810944768017045, 1811421392994818, 1815346034704437, 1822381763670020, 1823148228161540,
  1823891483460018, 1824925767368757, 1826897446764642
]

private def bucket13 : Array ℕ := #[
  1830946700197941, 1830974027156220, 1834485748006965, 1839489308361138, 1839525157077045, 1854166208832228, 1858195027611716, 1860700121792565, 1862948417646596,
  1867020880275092, 1867668865614786, 1870011341406307, 1870051550101557, 1874824619819107, 1875767482581045, 1877371159011348, 1880147223052341, 1884093104730116,
  1887934730666037, 1888754406719541, 1891175648395317, 1893280945758228, 1898748205270282, 1900804463853621, 1901670128889860, 1904904253408010, 1915139304153117,
  1918636976177205, 1922548846256157, 1927577047072821, 1928481082114333, 1934737409769572, 1938344191418388, 1943116320550916, 1949898466095557, 1950553233643580,
  1951594784161845, 1955386754793572, 1962763707179028, 1964899788587107, 1965431551909917
]

private def bucket14 : Array ℕ := #[
  1970729278713860, 1971846159990837, 1974256655885316, 1981565918470173, 1983378425577572, 1985030047596597, 1986576349069365, 1990224198172725, 1994566583125003,
  1995309629267997, 1999933871423541, 2000026884309045, 2000903274692779, 2002075105570820, 2002241995890708, 2010262177263620, 2013766423871541, 2015766408527925,
  2017575073153309, 2019730840551858, 2023800594694197, 2024665852346421, 2024754505252917, 2029911149326340, 2041980782313525, 2043439855911076, 2045072734093365,
  2053404037439508, 2054856526987317, 2060468678754357, 2066864635839138, 2067947467767907, 2070003336306708, 2072978295292626, 2074555881054237, 2083759070076957,
  2084566150611042, 2085338524377108, 2088271945598115, 2091973160403042, 2092274593509380, 2092611972825141, 2093383767753138, 2093819721637908, 2094148173377540,
  2095936733667357, 2097535216452306, 2097636021305442, 2099444578975842, 2099768912982020, 2105770380034101, 2106647627628597
]

private def bucket15 : Array ℕ := #[
  2116181811724341, 2116598189719605, 2117240559960117, 2119628859572658, 2119858969575954, 2122449523769442, 2123536611868772, 2131869456622748, 2134721411362820,
  2135880196882485, 2142424393252917, 2144199521271907, 2144333348406435, 2145736171652236, 2150598891470901, 2150767345205301, 2151232651874372, 2152015025876996,
  2157582234615907, 2161669957157298, 2163971176727122, 2165551307358261, 2165556041679787, 2166865114390548, 2168731251441717, 2169457537122357, 2169947861757956,
  2172255017316356, 2176171489575076, 2180600501567541, 2184444990144820, 2187773635919972, 2190038402793572, 2191362823506708, 2192796089540628, 2197012761759804,
  2201621655924740, 2203042095235818, 2203479931826180, 2211308318163042, 2213625889251348, 2214621792108642, 2220440051974978, 2228799739199541, 2229289245933621,
  2229771023614005, 2230856526266653, 2231539831865442, 2238994074775556, 2239516171239477, 2242696291495940, 2244345156273379, 2247748780515357, 2250404734394388,
  2251146519052341
]

private def bucket16 : Array ℕ := #[
  2261823034976132, 2264602763788573, 2266715173618325, 2268369389289572, 2268852289994805, 2275272601321636, 2276567203667988, 2277223691927556, 2281000050311500,
  2281548791107652, 2282704912213348, 2283674280879204, 2286504633909252, 2287633009696797, 2289040446144652, 2289895904862228, 2290492231057507, 2295326853251076,
  2299020482142228, 2300745778675828, 2302242066202909, 2302743064297476, 2302766783070261, 2302976326303842, 2303069647495197, 2311561301132075, 2314658443363699,
  2317003413742933, 2320252776153141, 2320756298678372, 2322457020817428, 2327221508964405, 2329784978440245, 2330032899584149, 2330165705929172, 2334204852133908,
  2336964124308093, 2339661359547619, 2346835843436628, 2361855971115012, 2364897056473092, 2371148297470005, 2372335665086749, 2372621849280516, 2374596314231100,
  2376517809799221, 2378952902117419, 2386357357576853, 2386591343116341, 2392182324134595
]

private def bucket17 : Array ℕ := #[
  2402409170796642, 2403388800856532, 2411710514413572, 2417147944566837, 2419372439830581, 2420179168067637, 2422361579798532, 2427066283393309, 2432237572391197,
  2432784351822258, 2438564109549621, 2440725569142837, 2441191272169476, 2442255305236509, 2443427545038852, 2446725315510596, 2446957432471605, 2449860694069332,
  2451759464931348, 2452998425632788, 2454558571431139, 2454911685689442, 2455384104845316, 2459645369335812, 2460675621978644, 2461977989546037, 2463219075187627,
  2466455258595381, 2468319149621301, 2474246056665108, 2475891083669693, 2477593897665045, 2483897596854276, 2486758910132658, 2491702928169325, 2492982339765621,
  2496049585020948, 2501610429964308, 2502535053795357, 2512458850435604, 2515197159497757, 2518206998315107, 2518326655516725, 2518358144278548, 2521412265525252,
  2523238898532637, 2523939747883181, 2525129245131346, 2528604579364917, 2529059885744181, 2531548776300642, 2533129960751458
]

private def bucket18 : Array ℕ := #[
  2536881272849045, 2537024217875093, 2538498098397237, 2539212276195348, 2540604650881458, 2541091438149636, 2547933923442741, 2548813973880885, 2551634715148341,
  2551672942035042, 2553877439930388, 2554743380181045, 2561679380119605, 2562843736735842, 2563058983174429, 2564149924790372, 2567048892448821, 2568110349156405,
  2574087197753442, 2574517943862435, 2576684644237365, 2578246771884036, 2579064708358173, 2580230364151812, 2581064815673442, 2583328129220893, 2584571086569525,
  2589438570594477, 2589749651636277, 2593231613919285, 2597124071686978, 2599638326267980, 2601450337943556, 2602146525282357, 2607416881119285, 2608468494843957,
  2611742112415842, 2612834088976669, 2612935139222653, 2615665212743709, 2620945301438517, 2623621844108186, 2632242931893509, 2635448044945461, 2637022724030517,
  2639895223533621, 2640484062937092, 2649243657126020, 2651488804077621, 2652476185182307, 2653453823967285, 2656509253845045, 2660898211319884, 2663779430777124,
  2665801734381588, 2667898157596772, 2668077643402037, 2672499520913524, 2672807251738677, 2673393184489476, 2673663459131445
]

private def bucket19 : Array ℕ := #[
  2676296203845788, 2677341629906997, 2678909769024149, 2681396410384437, 2681775244136524, 2687320697012277, 2692575881003107, 2698470572622258, 2699654549143837,
  2699722699767861, 2701931427094548, 2705816895045636, 2706675458573227, 2707665283907637, 2711396699275317, 2716423755071541, 2718177193295925, 2720591410577780,
  2721224334204948, 2722332737734123, 2725719956979765, 2725742241317298, 2725812243218436, 2726092977430548, 2726946685518258, 2728241720418333, 2730004120797618,
  2732777254633476, 2733520686112788, 2735233673412852, 2735591918338581, 2737374907531986, 2738162575802538, 2742345629631276, 2744098964062212, 2744503869571357,
  2745143993790660, 2746444390531125, 2749333250966426, 2750761980854372, 2751994159366978, 2764338713280516, 2771892575100957, 2772754683854901, 2780854555984076,
  2781467485364253, 2783340162383972, 2785603057573908, 2786055042039907, 2788255730434101, 2789645833929218, 2791531660116021, 2793395132776452, 2800440550555701,
  2801026835628036, 2802730068017205, 2806632135983157, 2807733914657557, 2808284571173298, 2808444987596829
]

private def bucket20 : Array ℕ := #[
  2816484062199907, 2819145102721634, 2820301223845917, 2820508322848788, 2823550421106741, 2824786497200148, 2825247377784885, 2826985556099076, 2828040878620725,
  2835336369209397, 2838315203781620, 2843973729845980, 2844691673084476, 2845888245071972, 2852768534193453, 2857765796790276, 2859882698703787, 2866114914353205,
  2869557360021580, 2869656516517917, 2870613201600516, 2873253653336132, 2874665802072738, 2875550635589685, 2876951157736098, 2879093118533685, 2885033589932085,
  2885081417580597, 2885120062849077, 2885734093226754, 2887066639336954, 2893778320556085, 2896141161807876, 2896604864119218, 2897836073746485, 2900380649980418,
  2904635328888885, 2907870675550212, 2908887761748253, 2910050145993058, 2911782545588658, 2915803833500394, 2918938966687797, 2920688221110276, 2920975440216117,
  2922229539734426, 2922512938385412, 2922986480533557, 2925696449732637, 2927128328471189, 2936708061134901, 2937122587869618, 2937703391494197, 2938584503615541,
  2952568938102837, 2953474844852658, 2953516022431842, 2953588446528149
]

private def bucket21 : Array ℕ := #[
  2956152356421636, 2958619135639605, 2962323906692236, 2964663762116628, 2965132944277557, 2966559903121461, 2966609316216885, 2970717956276946, 2972528299147317,
  2975636012613636, 2977212596421269, 2978042721010195, 2979591735697428, 2981766194987107, 2983043738042421, 2985588028044004, 2995271299170357, 2997733233984149,
  2999408434823172, 3000211397623812, 3000844321251348, 3001203292831842, 3003135005753442, 3007275895840788, 3010169633718276, 3010303097503842, 3013501028876540,
  3013960591433748, 3014768068329572, 3015382671245316, 3016307713466388, 3016309585150005, 3017895472463972, 3018606545429533, 3020256401097237, 3025696201596957,
  3026149529288757, 3033157204639797, 3041658172801077, 3042935316365316, 3043126670999556, 3045177314459900, 3048592146915348, 3055854176387076, 3058459263829012,
  3059338284040245, 3065767975911938, 3070459171766372, 3070703295987765, 3075689900884108, 3078501602886962, 3078662922129524, 3084012374147076, 3086571958632501,
  3088779813024156, 3089828516921442, 3096138312516018, 3096173874991172
]

private def bucket22 : Array ℕ := #[
  3098467279007933, 3100999094568658, 3102761296789557, 3102842881245237, 3107099916321188, 3108844269666658, 3109014431531061, 3111269509578756, 3113067032018997,
  3113589745082397, 3118377321301155, 3123277970735157, 3132945871863907, 3134169638699107, 3136159462654005, 3137445039915012, 3138277487607861, 3143369855025156,
  3143963538833412, 3146488174281058, 3147389755654978, 3149785321898906, 3150617801080836, 3157864913502307, 3159253809037597, 3164843962728501, 3168103047036981,
  3171654976605106, 3173276646596628, 3175911174897717, 3179980356534276, 3180849687887972, 3183599777701917, 3185034827333685, 3187424086393493, 3190922087170101,
  3192002998632733, 3192712354005045, 3192853194539107, 3193401627050037, 3197036109984573, 3198275555098677, 3202630084132917, 3205306747912245, 3206487817797636,
  3206843354267652, 3208528772399157, 3209542797845364, 3212953028067381, 3215460808720437, 3218465029316628, 3218475337842741, 3228114282569748, 3228351659204628,
  3228644019995058, 3229733253496836
]

private def bucket23 : Array ℕ := #[
  3239377803870261, 3240336206528565, 3240533726789917, 3241192127660436, 3243738544145106, 3244346726637588, 3244406555230212, 3245742822735876, 3247011818831972,
  3249108153991221, 3250073955418252, 3250949914836996, 3257373617225781, 3258132782055709, 3259483362639876, 3260191859228676, 3261457706451042, 3262057566897315,
  3266527393153077, 3267934213046372, 3269028743954572, 3269762186149941, 3271219215007842, 3271503890833428, 3274923501641748, 3278468891214635, 3285357658059356,
  3286881096384516, 3290585688116434, 3291353355870228, 3294825748840452, 3295491702611988, 3295584484278276, 3296085974647458, 3296129955071458, 3296282554359828,
  3298790753394708, 3303117478887477, 3305110542942307, 3306306146075058, 3307350845513757, 3309513879519285, 3309910326181941, 3311184478142517, 3313780537360818,
  3314502664404996, 3317016720769429, 3318414084620292, 3325320014530858, 3325849311576469, 3325920722747925, 3325981935468597, 3326185096036780, 3328046696955957,
  3328298562838548, 3332255045599708, 3339078170536116, 3345841224613941, 3348794581909789, 3350464013468426, 3351229674242052, 3355528613556677, 3357689577684996,
  3357877981611770, 3358624793182212, 3364819486572642, 3365303983735298, 3367096122277941, 3368714070851637, 3369623093460996, 3369817607963285, 3370249840427107,
  3370695527186436, 3376770431255563, 3376882821824565
]

private def bucket24 : Array ℕ := #[
  3378942185242677, 3383044595212308, 3385302910189572, 3385510009192452, 3386896240308540, 3388609348698165, 3388675353935972, 3389991296892981, 3391171552043028,
  3393601403551842, 3394194360721428, 3396673493229588, 3401249951776821, 3405780608573469, 3406863006367842, 3409588719939804, 3410613038154322, 3413834568761442,
  3416072008695907, 3419225726861316, 3422541490905108, 3423142199099445, 3423599270232117, 3427953799266357, 3428360895791157, 3429173173093013, 3429609710510109,
  3430519944183861, 3431806049935420, 3436342145671197, 3436576021086307, 3437183753740308, 3437311404212277, 3439180866347028, 3440127950651445, 3441119845875765,
  3442462234984684, 3442927299411972, 3443242186768818, 3447209195145371, 3448568143372308, 3450401030094852, 3456181393358901, 3458094697480853, 3459202528510485,
  3460093263433804, 3460327975645484, 3463010816049156, 3463615399788642, 3467834890600452, 3471396266770485, 3474592373628948, 3477941321926123, 3479905492467997,
  3481154626453789, 3481667892887732, 3483724107415605, 3487868509708317, 3488079242027037, 3490884073766916, 3491493237686372, 3494885895913476, 3498889809969388,
  3500891766997148, 3503462062686307, 3507479816372277, 3507557932662837, 3507844480196628, 3510770642649141, 3511819702043058, 3518242061221941
]

private def bucket25 : Array ℕ := #[
  3524224921329693, 3529708909854844, 3531727718531316, 3533933471531107, 3535565160660996, 3535774990139445, 3543863097258437, 3545068285394997, 3547302444351700,
  3548367336177717, 3550403512434741, 3556379766518309, 3559891069001748, 3561161210150916, 3570113458169508, 3571010887155765, 3574660431822852, 3574823600734212,
  3579544334983197, 3582403226058756, 3586374242091012, 3587410794078237, 3591629998604596, 3593782573088772, 3601523473580085, 3604007934952085, 3605112126376138,
  3605182464872524, 3605583582921516, 3606921854255157, 3607276465881141, 3607832671510548, 3614783830687797, 3620098679717892, 3620249825656972, 3623742895505588,
  3624044668346397, 3624732368502837, 3626062888787988, 3631152437592117, 3633238071001092, 3636263820918955, 3638422702587957, 3638624526207019, 3638843925020676,
  3639340588285956, 3641495882236338, 3641899962032157, 3643511524753507, 3643796376715317, 3645533134716981, 3646007612735773, 3647235673489461, 3648805067751477,
  3649914219986997, 3657803598859123, 3657951290810388
]

private def bucket26 : Array ℕ := #[
  3660145190699107, 3661280100155445, 3662869831565676, 3669672852127797, 3670011477188628, 3674247196786692, 3676340713357365, 3677325220855964, 3678620497956948,
  3680385254490397, 3681229096050708, 3682040347844628, 3683322735321117, 3686297452085301, 3687078372794397, 3689199150236587, 3689991080994900, 3692973636911157,
  3693751562887188, 3694667158454372, 3697693675946418, 3697797138956292, 3699768333918228, 3706278509215797, 3710906472816669, 3714117751472181, 3714857868920234,
  3715336365604917, 3724049340121092, 3724868292657156, 3725513283272757, 3725714326749618, 3731116825182307, 3731955262373892, 3734742424551477, 3741371253604356,
  3744572513148948, 3744983011770372, 3745119987785757, 3745633479124876, 3747151726968885, 3751406714175652, 3752732632219701, 3754086405701685, 3755172767138077,
  3756555408965685, 3757669097357916, 3758426280378372, 3758937124589708, 3760806961021867, 3761369596522765, 3762692519845908, 3764291619194162, 3765529412829906,
  3768062032166916, 3772021245411381, 3779881737084957, 3783679234736181, 3784267501621324, 3789256176369717, 3790170318635107, 3790370151006261, 3792646267666485,
  3792760872828981, 3792951985266708, 3794192641491042, 3795947533058052, 3797962239725652, 3799316827930677
]

private def bucket27 : Array ℕ := #[
  3802511239248964, 3804706004226140, 3805192626336156, 3805626025836642, 3807081950543925, 3808733171499012, 3808838735843420, 3809852959449108, 3813836284690717,
  3814922646126645, 3824533008761252, 3828752499540021, 3830474933485860, 3831436750815285, 3833939144409954, 3836819914047492, 3839599510765732, 3839745504002052,
  3840402759811125, 3840538733903972, 3847374212133133, 3848921035767907, 3849997950583458, 3850434294515242, 3851219713590499, 3851420845175421, 3852315521671188,
  3854052731060946, 3854887578959972, 3856397188677636, 3857683901514435, 3860956031156277, 3865443626074116, 3865965889257572, 3867369141911716, 3868837662097507,
  3869357226283084, 3869523257786421, 3871675281784836, 3874332688974434, 3876845247987765, 3877119200022604, 3877547083497572, 3878117392974258, 3878448311001108,
  3881362818531989, 3882914148450738, 3885611712446517, 3887232237371445, 3889194161885268, 3889805285589045, 3891246192590901, 3893661929244026, 3901001832792498,
  3903280527376437, 3903850438918197, 3905029363401138, 3907546766835765, 3909744526557717, 3910760417419300, 3920162054668341, 3922062105864261, 3924620929097748,
  3928285535490156, 3928779908645586, 3931074701508612, 3932092237545572, 3934203127988738, 3934519446667317, 3935410005409845, 3936579955154973, 3936968389623907,
  3938049488273412, 3938209222033507, 3938524527812628, 3939046404087837, 3939555068305428
]

private def bucket28 : Array ℕ := #[
  3942307183919538, 3948556348751972, 3949587864420405, 3950517266632844, 3951709720903869, 3952005715001442, 3952456003944501, 3953299902128157, 3954289375117365,
  3954597687918645, 3956432172695556, 3959138772779107, 3964307361169461, 3966506278519986, 3968316880912669, 3968893124804661, 3972278164062307, 3975616542736437,
  3975795905855541, 3978421902967189, 3979113642262581, 3982531249266717, 3983473268949395, 3988678951780356, 3989811092981787, 3997912000053252, 4003152870985844,
  4006535906418708, 4010187741151236, 4013234215125045, 4013392766124036, 4016621440689789, 4017990363973034, 4027568665329717, 4033545800187957, 4037545200148509,
  4039854998110212, 4042189458571317, 4045368367710307, 4047899225423972, 4052039135608836, 4054408299741237, 4054909212909588, 4056519982907445, 4056818676073155,
  4072969699278852, 4073913011900459, 4074314718183477, 4074582781394997, 4074648621484538, 4075379446448941, 4078473930539107
]

private def bucket29 : Array ℕ := #[
  4085055076631843, 4086858522509316, 4087933631660085, 4089969609760788, 4091721968975972, 4092705265352757, 4093682990645301, 4094479369437618, 4094752638828597,
  4096148558774325, 4103392069353525, 4106178294120501, 4107706929184821, 4109053369974837, 4111273671984506, 4111511913693954, 4113935401443348, 4116224324338196,
  4116543813910581, 4117637199758698, 4118502413369442, 4123322889207907, 4125207818862645, 4131649930069003, 4134057849585717, 4135522075885572, 4135813049434276,
  4143791018303508, 4143820216926307, 4145504005587042, 4148650347020292, 4153143173252236, 4155531715108893, 4156081920213045, 4159570883314067, 4165383417983365,
  4166514865553412, 4169655867097092, 4174996511080452, 4178570328604772, 4179033213042741, 4179919191621636, 4180089054625845, 4182474932051988, 4185051541209141,
  4191020975325237, 4193520366321717, 4196518908854325, 4203667336659042, 4205190907101237, 4208402758303797, 4209152190251107, 4210783306842165, 4211482356809781,
  4212191095620194, 4214789962399842, 4215269119689138, 4215532656226573, 4216625920950516, 4217575064141877, 4218009972047925, 4219207755194388
]

private def bucket30 : Array ℕ := #[
  4225738277076996, 4226094930264117, 4227155028017205, 4230595570499637, 4231688679522357, 4238745305546805, 4243003155349557, 4243703174201442, 4246168775385108,
  4247138507358307, 4248531718848516, 4251860364623972, 4253171154878749, 4253398814392444, 4253748962213892, 4254154142974483, 4254744490738434, 4255749223678005,
  4258085688000516, 4259097599514676, 4262537050390581, 4263885913411676, 4264813983383556, 4265944307925653, 4267500820431133, 4268394979459125, 4272735107350581,
  4276087799088389, 4277342850211876, 4279763503636509, 4282892999655477, 4283701775761461, 4283920380280836, 4286268107870372, 4286557804249092, 4286907492794421,
  4288777760211042, 4290053780758557, 4292821813755957, 4292887040442372, 4294090809888932, 4296398034632757, 4299005302079541, 4300101110136885, 4302103837893908,
  4304799229739107, 4305316544729172, 4308531856212021, 4309145084428341, 4310437167038517, 4310653052059701, 4313543652081717, 4315228299526978, 4316189564796981,
  4316370371805237, 4318298979909636, 4318361878726123, 4320725783216181, 4326314757259925, 4327543544676405, 4328548935098388, 4329248659800117, 4329379492200501,
  4329398231318532, 4333705890578740, 4335553134419988, 4337863978319925, 4340556474549715, 4342924934070276, 4345479155089507, 4349594657554485, 4349813590786101,
  4351597791084642, 4353561664358587, 4359731331940356, 4360045646774372, 4360503378534429, 4361457156964564
]

private def bucket31 : Array ℕ := #[
  4363449072836637, 4365294042286818, 4366824775548981, 4371370141746170, 4378298400047157, 4379953399005858, 4383156530249781, 4383249124753507, 4385546040969659,
  4389108319977572, 4389802833829917, 4389918234837045, 4391692400279556, 4391840397344772, 4393088694550581, 4397113615777845, 4398431232278532, 4401230625046581,
  4403364372348981, 4405953407156277, 4407332856070978, 4410601386999907, 4410625851326997, 4415123411894372, 4415257393168818, 4416216643600994, 4418850885664821,
  4420384937672757, 4421112327503925, 4426260978270307, 4427371838660628, 4431692587270978, 4433222609625117, 4436147340791964, 4437504329187989, 4440081142841397,
  4440995527327842, 4443028488650805, 4444832066634013, 4444915544834052, 4446615055827042, 4454159757305068, 4456009720619028, 4456239467282436, 4457282990178738,
  4457820651716661, 4460012368519197, 4469044483391541, 4470533900666338, 4472165743920026, 4478366360748036, 4480680144338997, 4481850710622307, 4486584159896213,
  4489651858114226, 4491124143767556, 4491659980768618, 4491892424900661, 4496801805303907, 4497889377845301, 4502846784094484
]

private def bucket32 : Array ℕ := #[
  4504384293240885, 4506320564338692, 4507586697822261, 4510093685751861, 4510766195236900, 4512919744872501, 4515286905217053, 4517057541111907, 4517436374867988,
  4522453675738258, 4523407123899957, 4524130285847060, 4524529212940308, 4529100089393205, 4533054788534325, 4533234274336821, 4534397794189365, 4537020431679852,
  4541302899933618, 4541311135449141, 4542352553893908, 4543845978824733, 4543943991820341, 4544445233692725, 4544901820412220, 4545815478206898, 4547067276623972,
  4553979711915562, 4560440543346741, 4564464803971125, 4567478276131651, 4571373432946692, 4571636363915836, 4571682022555701, 4573618579898421, 4579520538149538,
  4580977497800757, 4583123437945117, 4583950519058436, 4585625235423285, 4593504686400861, 4594463155109892, 4596353205993572, 4596398391246852, 4597537997291716,
  4599441524457572, 4599486577590828, 4601344862937108, 4602565726240821, 4605787187659084, 4609387536252981, 4611415964598276, 4614574284955677, 4620933798756637,
  4621077722103907, 4621743301525557, 4624242780618756, 4624692739268637, 4625506293710901, 4626746377437237, 4630761191456772, 4636716834687371, 4639553746567341,
  4641262971609108, 4641504421972973, 4642968097718372, 4643208447090708, 4644285361897476
]

private def bucket33 : Array ℕ := #[
  4645482176135172, 4650995854045652, 4653460893663285, 4655155966050738, 4656884247887972, 4658142222942261, 4659283689684996, 4663246772199460, 4663361481146421,
  4664290398920733, 4664913875894372, 4667049869271069, 4671540845822164, 4680350976131076, 4682323998752772, 4682632588361781, 4690956930203652, 4693573471264797,
  4697400847040565, 4697422848278532, 4697561684967477, 4698959498641507, 4700171242528788, 4700234792517636, 4701393578033205, 4710779263320674, 4711896283050636,
  4712539864367157, 4713758346379986, 4714433963819061, 4716892334538756, 4717774591713340, 4721248922435637, 4724386653995061, 4728420933787677, 4729832201740308,
  4734740150812772, 4744314730774581, 4747672575213621, 4748633554223157, 4748660176539780, 4750069110341685, 4752075581518373, 4753587284673931, 4754116866433092,
  4755083328438276, 4756505166036996, 4759892209106997, 4760513924497507, 4762814363942916, 4766386331779125, 4769912211591324, 4772066761572405, 4772111468675316,
  4773265029136437, 4776726088056885, 4777879271047339, 4778108239151778, 4778347449745507, 4778452815921156, 4779937080475933
]

private def bucket34 : Array ℕ := #[
  4786129770053685, 4786640790422018, 4789942483615842, 4790587287076917, 4791945982050357, 4791977228566581, 4792090830267844, 4794832111993786, 4795726810513461,
  4796580881973252, 4797187063742517, 4800723225362436, 4804629403230228, 4805361153015907, 4806994493652996, 4808587537502300, 4812202444521525, 4812547851748139,
  4814660261601348, 4814727841277549, 4814829463994421, 4815465508175972, 4817656293819683, 4817905750048821, 4820717857866667, 4821472156254261, 4822196969734978,
  4823151078473781, 4823307388149789, 4823804037234741, 4824152420348796, 4827560470577205, 4828718287249428, 4833308895281205, 4835469538558996, 4838135841911053,
  4839284454129717, 4842315366203445, 4844495289647618, 4847408063935220, 4851934206558307, 4855380769988628, 4858797187885045, 4862250643554357, 4862453624836139,
  4862495407955988, 4865616339730485, 4874768143286325, 4875327310594101, 4878647974103354, 4879116253463306, 4881883871268980, 4884623391391842, 4885904256335925,
  4886264439066732, 4886608723247389, 4889727265866435, 4893663807889428, 4894952798224437, 4897558964687004, 4898391236214837, 4905271525311818, 4905310225629237,
  4908035717398581, 4911231374393397, 4912858009894965, 4916455917420597, 4918816284541589, 4924386572959797, 4924393666596956, 4924880288677941
]

private def bucket35 : Array ℕ := #[
  4926755730817077, 4928390487017843, 4928436534198276, 4930118076792885, 4930615841062965, 4933677405110325, 4934473563701533, 4934919901626372, 4937974758965301,
  4939420686549045, 4943451795447828, 4943519991660597, 4944600418705428, 4945824901169205, 4946460004778037, 4947894812214187, 4952994886647861, 4953646703509557,
  4957761708965892, 4958316483274053, 4959002937720885, 4959687696646978, 4960073554812957, 4960272418275381, 4973725067444626, 4977093459525636, 4980706186585532,
  4981624116281442, 4981674828562485, 4982111172517917, 4986481584308946, 4993822038380636, 4995573957214212, 5002823564214276, 5005477165072818, 5006035660768322,
  5008026057244772, 5009910779281461, 5011150708903946, 5013400215814197, 5015389819569443, 5021739402330165, 5022894015074412, 5024822876397588, 5026686404068515,
  5027333047779613, 5027883691753476, 5030904320426706, 5037060368564277, 5039112707596308, 5039839855181877, 5040020596129845, 5040174318420629, 5041201335697507,
  5045592363065373, 5045707175845908, 5045798493176020, 5046563669491716, 5046992642994813, 5047124169023517, 5047993015926837, 5048174439499058, 5048206236542525,
  5048236150816821, 5051032405737572, 5053302259277853, 5053434269728821, 5054305054425819, 5058730631328197, 5059224321851445, 5060367759399708, 5061986853019677,
  5063085567721476, 5063217776361572
]

private def bucket36 : Array ℕ := #[
  5066745285640245, 5069417886711907, 5075391850676754, 5082905988252068, 5084898917023797, 5085452260018786, 5087269160157237, 5090828356355083, 5091528011890692,
  5096104899862548, 5096479615811637, 5096907862667660, 5097051565785141, 5097269102313525, 5098494895018140, 5099275815698684, 5100588896026677, 5102656252739637,
  5111427077177442, 5111686426749636, 5112431810143453, 5114795887624245, 5115876248608788, 5117982547853316, 5119737439404036, 5123386222772578, 5124451919921437,
  5128524977078372, 5128706334588981, 5129291595733868, 5129347559800836, 5133071552807082, 5135562864001077, 5135870676631724, 5137241786220597, 5140517165424708,
  5141371985555845, 5142556842876948, 5148729119801442, 5149056646725636, 5150219439899138, 5150249783590965, 5151227560788021, 5152403183829045, 5159129057001572,
  5159246974615955, 5159312968859652, 5159543078846517, 5160558293368836, 5161186064269365, 5162907287110132, 5166450981171885, 5166935665476858, 5168371551920148,
  5172682360029618, 5174033513119842, 5174655558811701, 5178681250742372, 5180646103909642, 5181955793158978, 5183934912217092, 5186236257599541, 5187249049919508,
  5192995744473108, 5195005210349700, 5195781638914101, 5196780445302957, 5197959514488885, 5199740631974173, 5200158958747701, 5202973071966307, 5203044250353834,
  5203953098358837, 5204194281324642, 5206100509156549, 5206741150818333
]

private def bucket37 : Array ℕ := #[
  5207823548628996, 5213440412680245, 5214619060338973, 5215353959047188, 5217201136812036, 5221521149329507, 5222758898942380, 5223357184933941, 5223982247378997,
  5224091445035061, 5225013558591492, 5225911405969507, 5226468272201748, 5227273657212948, 5230813717950780, 5231805613172037, 5234885696094261, 5234947462479876,
  5236336269918307, 5236841631121507, 5238305788198965, 5238635520282780, 5239864439799907, 5239922550862836, 5241211748835348, 5244729802031157, 5248747038261252,
  5249240477139042, 5249736158938027, 5257217024155677, 5262845860840826, 5263674637484085, 5264224721502307, 5264237074776117, 5265199969566940, 5272819693453365,
  5274579671646307, 5276592528621621, 5278316900319285, 5284200622813484, 5284594058985572, 5289159199228338, 5289288303075348, 5289964452134916, 5291208389362098,
  5292398421434388, 5293546901536821, 5293982128734307, 5297283579707797, 5298505056473204, 5300922664812642, 5301912137826738, 5302828702302261, 5304581413863477,
  5305811456426037, 5308172098799027, 5309130501455972, 5309363958530052, 5311438449738763, 5321556628799541, 5321894890504245, 5322166838714397, 5324844482363922,
  5328099971104940, 5329475088375828, 5329872683206123, 5332458912022581, 5333702880723042, 5335070747066421, 5336433240506421, 5338725620619829, 5340564562838234,
  5342388487405572, 5343417442459677, 5343505787060509, 5345806517470106, 5347775153373618
]

private def bucket38 : Array ℕ := #[
  5355783069585516, 5357373250813956, 5357723018002485, 5359170861334581, 5359985328062517, 5360433713856516, 5360456724840501, 5361394362564612, 5361395573653789,
  5362474426237738, 5363372097470517, 5363491512452236, 5365033051291701, 5366581416378372, 5367221958934581, 5367642212483076, 5369137156804748, 5369165782908981,
  5369235784818717, 5370079925174325, 5370675788972317, 5371068561444980, 5371589446819869, 5372357595848780, 5373432956649525, 5373695316676716, 5373868850765860,
  5375441488273428, 5376896267927556, 5380850108268642, 5380920078696501, 5381642589503541, 5382917971476676, 5383556135870493, 5384231272005636, 5386093511528604,
  5388383359299973, 5388449243398978, 5390458467057717, 5394057629728821, 5395421092077597, 5396381498540085, 5398518234308637, 5399624838479972, 5400566351724597,
  5401498418374693, 5401666139127907, 5401799602929717, 5402077811114037, 5403110641713516, 5403952117669917, 5404219045249458, 5405286755663925, 5406278201049618,
  5406460316680725, 5406705510473748, 5412437605679538, 5417664736067637, 5417986616394435, 5420564848772236, 5420619227398978, 5422863526594970, 5423012492566548,
  5423304368914485, 5424124875440181, 5424469143912501, 5425265830985781, 5427150553022898, 5429338510671876, 5429766826713117, 5430446256775188, 5433723992080437,
  5435371576558603, 5436353554874421, 5439376220423306, 5446155745559843, 5446637523239197, 5447567894315107, 5449536490897507, 5449992527085853, 5452970767090434,
  5453649822810165, 5454279839776821, 5456918199623709, 5459365270863876, 5460123290633146, 5460827074946692, 5460835794879125, 5462332409577525, 5463187512819765,
  5465336019877941, 5465401661785266, 5465820792315933, 5466003096666165, 5468489848143876, 5470017910669973, 5470492041085100, 5476252680683709, 5481831383908356,
  5488160752222212
]

private def bucket39 : Array ℕ := #[
  5489000774852637, 5491632904556756, 5496660289060917, 5497462767445604, 5497861110980628, 5498389262983188, 5499645663592452, 5503272923889717, 5503908269748565,
  5506769274732642, 5508198004645908, 5508984364269621, 5509379316736029, 5511272230223972, 5511333996593205, 5512348462415972, 5516190918836277, 5519193299181597,
  5520409821380661, 5522279318093877, 5523282909135020, 5524414704349525, 5528385588256788, 5528766447812893, 5532472672191138, 5536463153988018, 5536931477413908,
  5537982628708796, 5541427782828036, 5542284562727197, 5544756428632804, 5545268120608788, 5548359951253938, 5549713655529572, 5552010145498275, 5554996323771781,
  5556183691378924, 5556597889392669, 5557097314598916, 5558645538095538, 5561650136154165, 5562371228254212, 5564024386961412, 5564606928584757, 5564660943909332,
  5565429357150307, 5570586189984381, 5571537599660844, 5573741811269917, 5574997475786805, 5575088494281218, 5575328843628642, 5575794876956676, 5578483288441117,
  5579542036676661, 5581201493131698, 5582281468755972, 5583242535829557, 5583269730664452, 5583780993237045, 5584464629137507, 5585090109964341, 5589416178040836,
  5589791620661301, 5592137081749557, 5593553555898732, 5594843988582476, 5599080798175236, 5603139410157597, 5607998408556642, 5609657072287797, 5611981733822517,
  5614570966810677, 5615354177585205, 5619713118503197, 5621010699870228, 5623148212609084, 5623490867314692, 5627040374669316, 5629478329581621
]

private def bucket40 : Array ℕ := #[
  5632238438531076, 5636110099898397, 5641882334593538, 5642267843560034, 5642378220864195, 5643753869754372, 5647196799844356, 5648020593656372, 5649253807095861,
  5649364590198837, 5649761920811107, 5650429052649525, 5651200383582307, 5656884673183842, 5657391641854005, 5657984202637365, 5666872614387765, 5670212402348564,
  5670347958059107, 5670355555008516, 5670802452865053, 5675436383887428, 5675858266898436, 5676024386486372, 5676373338948258, 5679821796098052, 5685330629558372,
  5687783602208772, 5689659362066436, 5690231245964226, 5693789231071236, 5695335812497461, 5696095175508021, 5696177530667107, 5696811983110978, 5698847709528117,
  5698969656819765, 5699145707487517, 5701365663465525, 5702913334919172, 5704219511963652, 5705125418697626, 5705126916096229, 5707291843837956, 5708264273281077,
  5708349579149316, 5708730879115698, 5709243176649138, 5710119082590307, 5710906750885908, 5711629417398276, 5713492460658717, 5713865723281461, 5716749122763860,
  5718907026079842, 5722165185568788, 5722304704893044, 5722680918233180, 5722966487401155, 5724495352102965, 5728854472327221, 5729914321567842, 5730840817107042,
  5731302005997621, 5732441050513461, 5733730184003637, 5735726173585507, 5737098338566197, 5739926484901908, 5740723436191842, 5741857316995125, 5744149410807907,
  5744242675353818, 5746137197903925, 5746259574587445, 5746977099440157, 5747620680761397, 5750505731719221, 5750818725363765, 5752125507985428, 5754005385592836,
  5757838291566645, 5761895130923107, 5763675196163083, 5764702109630898, 5764972912772236, 5765754075676772, 5767301504894115
]

private def bucket41 : Array ℕ := #[
  5770513961649282, 5770605123273058, 5771892992196612, 5772491564474388, 5773889917632516, 5778446943453618, 5778738214289412, 5779489132597356, 5781898109062266,
  5782448303194116, 5782581414674436, 5783587050422372, 5788098241445892, 5788414427988021, 5792056904188514, 5793013347057717, 5793611919327285, 5794505334415396,
  5800073408217141, 5802333330669853, 5802769989173301, 5804072720073138, 5805364374863925, 5808676823302314, 5809259399571709, 5810889789489156, 5812982909698101,
  5814693628960797, 5817460035641373, 5819187071762436, 5825540640145461, 5829188180967858, 5831584187613618, 5838758775308292, 5839047304610835, 5839675928019042,
  5840455014744117, 5842817915751042, 5843209587195957, 5846194961727492, 5850329432916021, 5850381960282165, 5850532535271477, 5853620005978116, 5856218685572236,
  5857972960559538, 5861381979701301, 5864788488568836, 5870923067097141, 5871692966723869, 5877605946033163, 5879603058640133, 5883393564934429, 5886976025387037,
  5887726602371076, 5889288025342005, 5890597472370741, 5892635762556981, 5896404612087907, 5896979997212676, 5899020467396628, 5899632207659107, 5900771120054325,
  5902814860214325, 5903488719208452, 5905733866160181, 5907906589032501, 5908238189682717, 5910075590508642
]

private def bucket42 : Array ℕ := #[
  5912486020317845, 5913803979686595, 5916118851751946, 5917338434758893, 5917745850568796, 5917748272759218, 5917817403301908, 5920659527630901, 5922967202234421,
  5926350511342099, 5926998639837237, 5929522319002667, 5930357045788725, 5932603205711069, 5932855357816836, 5934372872732676, 5935006368858165, 5941604140146708,
  5946423898759188, 5946644033634738, 5951795591082612, 5955007442255925, 5961140957545387, 5962165404762773, 5963203652313117, 5964335019655341, 5966390620807188,
  5966549517811716, 5966684038586397, 5970739951503914, 5971196701796036, 5972852109697100, 5975188573979826, 5975601847170252, 5979559783236354, 5981449988276885,
  5982679150035042, 5984376987516981, 5990060704612356, 5990431390916637, 5991846115999842, 5992257044022402, 5993052134638298, 5993477232607236, 5995812551876628,
  5997671532396642, 5998137565709242, 6003447249436772, 6004577012506708, 6011710145757354, 6015551079645794, 6018447492972642, 6019059167225428, 6022112804012085,
  6022336660324356, 6023533232324661, 6024927467733045, 6026100533321748, 6029012272611381, 6029123342000157, 6031086807876506, 6031789510033507, 6032130626486372,
  6032821837329036, 6033642343825461, 6037589077983517, 6038004597194805, 6038632081866756, 6038798972158613, 6040105754779677, 6040707916300341, 6041529045680181,
  6042530387525685, 6044652904579125, 6044760362647956, 6044920382685845, 6045119334252642, 6047127985389621, 6047644158476292
]

private def bucket43 : Array ℕ := #[
  6052403559989301, 6053995723046916, 6056141823623172, 6057446357008437, 6060041758793748, 6062585564299317, 6063881550784036, 6064230971932772, 6068332258853586,
  6069544002732036, 6076139768594436, 6079281751605252, 6081000177876996, 6081727281451140, 6083855358558261, 6085249704091677, 6086975165760675, 6087374643331818,
  6087553710751797, 6089714652902165, 6090815217287172, 6094787950886916, 6094951692304818, 6094994741608452, 6097453043089461, 6100173383753757, 6100381945496762,
  6101328579985507, 6102174349852772, 6104383956386322, 6106175423332356, 6107935357468772, 6109065230635124, 6109219239166005, 6110989324612612, 6112338539905309,
  6117016995561572, 6119320396709892, 6124022261301252, 6125527674601476, 6129158656324221, 6129267215368245, 6132447621873717, 6137036675966885, 6139935951880245,
  6140701854859317, 6140805767692341, 6141624717099428, 6145596657959197, 6146537400501186, 6147383626498578, 6148968253964292, 6149246202611018, 6149771580082619,
  6150713543164258, 6151351709139042, 6152022747971637, 6154202045432412, 6154916113088797, 6155222566764597, 6157269948105138, 6157664353189941, 6158264092524642,
  6159082799693877, 6164416022929437, 6165782744223876, 6166255934046307, 6169225894494261, 6170371512008757, 6170476808978796, 6171324167422005, 6172303224954909,
  6172397360865348, 6172583716937757, 6175929274155012, 6177135292776501, 6182362873004626, 6186608117877482, 6186657905311842, 6187029054054429, 6191511244587300
]

private def bucket44 : Array ℕ := #[
  6194611541968163, 6194712592220389, 6200491700322357, 6200499935838307, 6203790059061252, 6206732283609373, 6209097814458732, 6209974324363549, 6211760880844996,
  6213101728514052, 6220745013919842, 6220988776382898, 6221445098831925, 6225503282987107, 6226416730046517, 6226534823822044, 6234342456246276, 6234667219615842,
  6241599035736877, 6241605783322677, 6243554486345748, 6246505154019381, 6247841799012405, 6250441645711389, 6250483153567797, 6254383463071842, 6255870631165956,
  6258666831044628, 6260125659235026, 6262698669719556, 6265545890136117, 6267049375105077, 6267627625996317, 6269781213380661, 6270218862788661, 6270678884614978,
  6272520975761660, 6273489254433148, 6274174420713572, 6277789041508356, 6279077728289955, 6279566701829317, 6284061597958197, 6284127724306485, 6284896049512452,
  6288504658812948, 6290213528338485, 6290510733574197, 6291161735716893, 6291721948971012, 6293157835374645, 6296339629146165, 6298153523560452, 6299177513074692,
  6303102595190964, 6304437959852085, 6305558672638005, 6306048179372085, 6310190952153141, 6312932652310548, 6314785366560884, 6315097139643146, 6316686792409092,
  6320266048917620, 6321997940457572, 6322021997441741
]

private def bucket45 : Array ℕ := #[
  6336230649954658, 6336997556436996, 6337831039074357, 6338852000825397, 6338924667142805, 6340139440341045, 6340449624851178, 6342194755207221, 6345078182969442,
  6346342312640565, 6346362064666677, 6348804731895907, 6348860695969845, 6349353494708658, 6349533949394997, 6350150159761461, 6350210472828948, 6350405791055972,
  6350592801439797, 6352323124855394, 6353359346559229, 6353979256275042, 6354094729682973, 6356595904299012, 6360577225719907, 6362459591606372, 6362997564571701,
  6364473036857373, 6367704888598548, 6367799597027572, 6371131105411125, 6372455431733420, 6375461951832117, 6376134665765298, 6376903233200148, 6377596095496477,
  6378903098294372, 6380774167888204, 6382310752190517, 6382514856484893, 6383357213212772, 6385362076893237, 6385578380296970, 6387269083291677, 6387277907034284,
  6388332587864276, 6389259171463221, 6391359470239842, 6391363764158978, 6391459089174692, 6391721181774178, 6392234725044964, 6393211007991907, 6396156327952916,
  6397137851711541, 6397258764059058, 6398809705480245, 6400289389872378, 6400844846793138, 6401454759411765, 6405543142572036, 6408126650335236, 6410229701607858,
  6413550860568499, 6413708722659357, 6417822847271197, 6417927662927972, 6418134343565316, 6423288609439797, 6425822527971357, 6427470754152501, 6429961997713507,
  6430030127890485, 6434719461490692, 6436571847016452, 6437986417967538, 6438949852217397, 6442396415623221, 6442749419783306, 6444522764176403, 6445315421569077,
  6445650655535133, 6448615441252356, 6449548674924642, 6449677822788506, 6454518610591842, 6455436801409077, 6455674973929476, 6455933873619042, 6457126846947348,
  6461301526847508, 6462039332160266, 6463638267977757, 6464334618886978, 6464766464426338, 6471639269859348, 6472429371326517, 6472524839452772, 6473577687875637
]

private def bucket46 : Array ℕ := #[
  6474778177896501, 6475104978141237, 6475531727618052, 6475929630736818, 6476945858183172, 6477331187843076, 6479841126450106, 6483706203828941, 6485943159292189,
  6487062330687492, 6487172431151538, 6488615628243042, 6492135329824821, 6493332839292948, 6493559315955765, 6494056718496509, 6494701212094572, 6497048752488501,
  6497884415131701, 6499373634248796, 6504319017484341, 6504384857572138, 6506727113162805, 6508882704416772, 6514458390904836, 6515189931507765, 6515926008266805,
  6518898831327637, 6519582058283061, 6520861504503861, 6527058730246173, 6527578294411293, 6527604938719236, 6528518112085011, 6529213154420444, 6529232906436612,
  6529314777137205, 6529595026899042, 6530244983078916, 6534839443087389, 6535761974985626, 6537120835134965, 6541685006491677, 6541907123175477, 6549330593005572,
  6550135130247324, 6551593543221252, 6551855868608565, 6555705774137420, 6555730678841442, 6559229650100284, 6560216093753442, 6561009644535861, 6561898705911907,
  6563815014227988, 6566642737414197, 6567730948538421, 6568124645859357, 6569984485163107, 6570597282439188, 6570902402302546, 6574471557874197, 6580515463983500,
  6580884454727740, 6584246152658997, 6585298801344516, 6585534768693572, 6585576562845829, 6588521904799797, 6588982785409757, 6589187462201442, 6589219237199925,
  6590376283144245, 6591207035306498, 6592272598761572, 6593135786524725, 6594821523980292, 6596740035838613, 6596963484786708, 6601092488691765, 6602019122643042,
  6607100546056925, 6607289368379445, 6610113908113461, 6610782438248652, 6612230920163468, 6612586742874165
]

private def bucket47 : Array ℕ := #[
  6615269583290421, 6615748212097458, 6617943263363076, 6618481676714594, 6619652815519842, 6622304453476356, 6629612703121507, 6630995958366307, 6631087521071157,
  6633180090810372, 6641157619273836, 6641594167672836, 6642220066889748, 6643114985586741, 6645809364549636, 6648271959973917, 6649838271397941, 6651157297168437,
  6651779254779957, 6652485549386308, 6652512887308573, 6652993806204981, 6653928063828021, 6654628930453557, 6656073381118005, 6656191619596573, 6656768876429316,
  6659180177588277, 6659504355868772, 6659630916370485, 6660320519733252, 6666058626449412, 6667488501367298, 6667692258033717, 6669342492803076, 6671224100552757,
  6675012714692893, 6676060880729124, 6676213171683381, 6677587974381588, 6681476833412236, 6681616352740139, 6684837650592156, 6684879158444085, 6687206572515348,
  6691657868837149, 6692268992561205, 6695871304126668, 6697021092855907, 6697575087013941, 6701345188545290, 6701680976134978, 6702228153500181, 6703690816357013,
  6707861246379066, 6708179455664148, 6712006254198837, 6712469017526372, 6714197749203042, 6714547274211348, 6716411407435451, 6716609236009149, 6717065646506269,
  6717945635602485, 6724525812826116, 6724841272729660, 6726276828823605, 6726431123652884, 6727457656472213, 6730131050266677, 6732972234063876, 6735666770280501,
  6737452181684277, 6739253623734548, 6740711265992757, 6741696863485956, 6744898695528501, 6753741305495556
]

private def bucket48 : Array ℕ := #[
  6755806548287508, 6760218538754052, 6760429667418165, 6761405421932684, 6762299217609626, 6766748126347317, 6766880696778756, 6768408759337276, 6769602909110372,
  6769932814188642, 6770265868140642, 6771600396058677, 6772416306675765, 6775909376524341, 6776589247004676, 6776995737976836, 6777984968782277, 6781206681837588,
  6784161000128565, 6785100652699677, 6785796597833748, 6788652868501557, 6791308337963028, 6796246498607157, 6797447672823861, 6799422016651317, 6800974930444995,
  6802919688716292, 6804279870050420, 6804897379606548, 6805058500624818, 6806091859689572, 6807760784785507, 6809156088168850, 6809625751666692, 6811257774211125,
  6812319353602755, 6817191111098421, 6819457727689972, 6820114410962997, 6821568495419986, 6823104938196996, 6827690355785781, 6830558080076235, 6836179788562963,
  6836969429205277, 6838760653914165, 6840356285145117, 6841294251557218, 6842197912256565, 6843163506049077, 6843381152678827, 6844500566278197, 6844588492521572,
  6847593486942307, 6847668487389237, 6848043775909908, 6849513617293365, 6849793096351842, 6850473385198507, 6851113927770165, 6853419872247828, 6853809848124053,
  6854301876174852, 6854947560423858, 6856596403191861, 6860466853472012, 6862462754947125, 6862887566659796, 6864839868350517, 6867406200439218, 6870719300042805,
  6875814592970925, 6883573971484725, 6884677772836917, 6884838365397045, 6887347775561748, 6889804381487157, 6891498233331765, 6892216505270372, 6893718925410357,
  6893929163874333
]

private def bucket49 : Array ℕ := #[
  6898942170824989, 6900283833274500, 6901669095497757, 6903442197643317, 6906198352416932, 6906962065948772, 6908540180169314, 6912922597675244, 6914692110582029,
  6915179899731972, 6917967786999907, 6920071399825428, 6920086857928820, 6920726079275061, 6921062766559236, 6921998674100394, 6923765590212884, 6925255370801205,
  6927348160725045, 6928678989267042, 6929152179126276, 6929810579997092, 6930768806494212, 6931596993298485, 6932154487080722, 6934875522924597, 6935480352071716,
  6937326941585412, 6938541988446307, 6939362159951972, 6941740272123957, 6942624073842741, 6945425558536245, 6947576525570052, 6948058303250876, 6948791264149557,
  6948911934291972, 6953090203451445, 6957673268068356, 6960751809593442, 6962437888344498, 6963243669717045, 6964882285723701, 6967297921712413, 6968122354126964,
  6973831262178403, 6974568428945412, 6975748353769476, 6976067292823605, 6977246843306498, 6980865069113373, 6982000497590325, 6983331986755692, 6983738675888181,
  6984830850629685, 6985429136667572, 6986958762636332, 6989386742431842, 6989607934296674, 6990074952220725, 6990751217681106, 6995268640374837, 6995578198884405,
  6996121362325533, 7002684105904284, 7009477085298741, 7009655117800972, 7010737922986164, 7014927631608156, 7015280459603988, 7016348377612882, 7025274984808452,
  7026197604794421, 7027940935794741, 7029254874923061, 7029674688053301, 7031718791569428, 7035114070171677, 7036116557037621
]

private def bucket50 : Array ℕ := #[
  7040337847214116, 7040664015142965, 7041132712886325, 7044540366782517, 7044881325973533, 7049793877270548, 7054191862956036, 7055921398349877, 7056672404734005,
  7057611253547061, 7059522135482397, 7062907174715445, 7065278706024501, 7065461395750965, 7067390025859125, 7068012357828612, 7068464487006261, 7070028352667652,
  7072597833637908, 7074090520870965, 7074375372832821, 7074838257270837, 7076511762546741, 7078505345673389, 7082758401359972, 7084347855929442, 7094948660445237,
  7095382270738603, 7096927606474106, 7099734398009397, 7099871803424772, 7101611677278237, 7101803031887972, 7102960121872437, 7105109591523381, 7108156490186805,
  7110509148700772, 7110570993740116, 7113380339580981, 7113563106394116, 7115641693364284, 7119077026521108, 7119262325628948, 7120837004689507, 7120936315322421,
  7120946595561572, 7123799720526258, 7123983629221941, 7125472146817077, 7127294199660642, 7127412865957941, 7128098880028772, 7128930821292036, 7131324207546372,
  7133863895303306, 7133983552503861, 7134559796396844, 7135610170703972, 7141342470406197, 7141578635935797, 7142253639958581, 7144131645866754, 7144731869671892,
  7145600232130402, 7146508197757658, 7149527846576148, 7152793228628100, 7155298697150517, 7155946946756661, 7157441623687341, 7158661275910978, 7161914062487556,
  7163291019968565, 7164767514591636, 7167897164776034, 7168243644694581, 7168353918189621, 7169637853388860, 7171252763164772, 7172031393783837, 7173690850240340,
  7174249100542005, 7174914412576821, 7176645066317853
]

private def bucket51 : Array ℕ := #[
  7178729488580661, 7178952168374372, 7180206319796578, 7182627353883316, 7186056477343842, 7186632589139997, 7188496612263347, 7188937696829469, 7189888449052725,
  7190779545731076, 7195022047526916, 7197648415834540, 7199517912531042, 7199974499221938, 7202747798216780, 7207614151327797, 7207658200981533, 7209395202752565,
  7209867974242973, 7215766100984140, 7216214936584245, 7218815069519925, 7218980385415188, 7219740948512772, 7219780914971706, 7222592859209781, 7225481685041205,
  7226832938795061, 7227357589603658, 7229685333966852, 7229959076773941, 7232131247570997, 7232701316423709, 7233777658692506, 7234147772465684, 7235560163442741,
  7235863112794116, 7240110285980426, 7240336762667107, 7240883213369442, 7241523888062517, 7241590619993213, 7245957052432437, 7257166039416885, 7258053603446964,
  7260760842108981, 7261837272506397, 7262285987012628, 7263430111854645, 7265711510216733, 7269347908846586, 7270862844285172, 7271192290066485, 7274476851626794,
  7274520517479419, 7275053954326548, 7276287454020666, 7279190161948725, 7280046923014173, 7280379536566292, 7281798269337900, 7286100159300194, 7287765098758978,
  7288350789271605, 7288599550312452, 7290025747874077, 7290079520948277, 7293279987790220, 7293921146896818, 7296888285642756, 7297079467245621, 7298376803242092,
  7299686008029237, 7299994949992932, 7301281639251972, 7303452061007972, 7303563482693917, 7304532851359797, 7309229275439180, 7310161584259125, 7310520659673141,
  7311359037104148, 7314150568689717, 7316759355524357
]

private def bucket52 : Array ℕ := #[
  7324059017347125, 7326338801926978, 7328127362220036, 7328200011219042, 7329487675670532, 7330173887905845, 7331171508379677, 7334181071945781, 7339121533739028,
  7340806423381643, 7342023137517597, 7345150900240818, 7347801525280788, 7348950864167197, 7352560373137507, 7353228179736899, 7353542164307988, 7353968715563107,
  7354102179381252, 7360733949673476, 7361201782349860, 7365193654534317, 7365275484356661, 7366041601246538, 7369642972217442, 7383175972716597, 7383340613828661,
  7389130492962365, 7390704929800245, 7390765277446315, 7392171578294372, 7392724326744117, 7394277592858677, 7394336704233572, 7394845698777117, 7396640116400148,
  7397858598387765, 7401250507931652, 7402015684247556, 7403592301084772, 7406043578200781, 7406185242886978, 7410219105845301, 7411326661623907, 7415987963625572,
  7415990958358581, 7416500062994436, 7417998365360413, 7418182970835042, 7418884927457898, 7423815337050165, 7427616191217717, 7429109493465141, 7429835983634436,
  7433463354048516, 7434251431247972, 7435580255977476, 7436632177967538, 7437856165019652, 7438816571490965, 7439096446911594, 7440920591663157, 7441073719410741,
  7444393942515765, 7444629392394178, 7445340465348612, 7446431406948405, 7447792436053155, 7451755007377507, 7452409532710965, 7453958415253557, 7456680132149301,
  7457513614802997
]

private def bucket53 : Array ℕ := #[
  7461287418876020, 7466080489138012, 7466525310782107, 7469370093289476, 7470943671353442, 7473328348659765, 7473687683596573, 7476784627648330, 7477262866383380,
  7478104395833404, 7478627782033507, 7478841046663221, 7479041242366237, 7479153952243716, 7480137788126629, 7481244319940893, 7483001853902901, 7484399667603845,
  7484437454086228, 7485262908817461, 7489703339819061, 7492934260425218, 7494016327958532, 7494909463060509, 7496727750443107, 7497420502663221, 7498142211310507,
  7501309119529301, 7501687413736626, 7503343578202116, 7504732187459637, 7506117449695236, 7508637517545572, 7509275770052637, 7510300849538378, 7515685423636509,
  7516000068784236, 7517120473268277, 7519178977902645, 7524774526518499, 7527073204355076, 7528118630417154, 7528798787166237, 7532668752953397, 7534818861194445,
  7535941005303837, 7539120068559133, 7539360395886645, 7539848185069572, 7541871941976117, 7542342542885218, 7544014145011716, 7544602301775876, 7544888673109283,
  7545518856798261, 7546427305295972, 7552673305526372, 7556319657263157, 7562428758556772, 7565199040776778, 7569305656557621, 7569361719738372, 7569816743002116,
  7571316884046258, 7573472739524893, 7573897815460259, 7580651290822123, 7581028296900612, 7581077247582237, 7581423337406868, 7581896549269557, 7582641379018058,
  7586031366504501, 7588966321308068, 7590297337004085, 7590398854389789, 7595299851403317, 7596228526932021, 7596246935765261, 7596705183367762, 7598630390939652
]

private def bucket54 : Array ℕ := #[
  7602903031939125, 7603903024267317, 7604015031059858, 7606104848293908, 7607043697107012, 7607276858442435, 7609441443315765, 7609753181814837, 7610794600235107,
  7612391938015236, 7613074671091716, 7617782567616516, 7618264587517956, 7619727360461963, 7624255925321781, 7628793694585986, 7629364367392821, 7630985178579042,
  7631379646595076, 7634140228943925, 7634635295753685, 7635190233628725, 7635491789406261, 7643313635789090, 7643466046309154, 7645749825963946, 7646177103906227,
  7646242330591236, 7648417057292292, 7649586434474418, 7650168976130052, 7650263200104501, 7651507247468836, 7652643132096516, 7654390613868597, 7655822415581316,
  7656129119346708, 7656760427610397, 7658775090233442, 7659036204531765, 7659697468015877, 7660042875256836, 7662324597604356, 7664600264410403, 7665458585731733,
  7665629946118197, 7666491152089092, 7666973920657507, 7670457169543221, 7670483052593682, 7674163151700021, 7675238260869771, 7675903862309298, 7676553675341877,
  7678071146217525, 7678499150823477, 7678576969859076, 7678859575755037, 7679178580885557, 7680956329295972, 7683439975948317, 7683453188005917, 7683513853370388,
  7684449414874339, 7687047297061076, 7688273210835042, 7691774802460772, 7692438311993442, 7692478939095069, 7693225376284725, 7693884790079541, 7694558406836277,
  7694640519774307, 7695295485534228, 7696954941964341, 7699852560105572, 7703275700436996, 7707645818110005, 7710267279081572, 7713212577022005, 7713943115728523,
  7715369555550228, 7715767213293621, 7715782507823458, 7717725397532676, 7719856172122116, 7720722640863285, 7722265035368172, 7722801381966258, 7724641414234116,
  7727224778850738, 7728715209048117, 7730645641658421, 7732779678367842, 7733677107396612, 7733865797582901, 7735532939051107, 7735994228605635, 7736012464390197,
  7737767208108036, 7738771985088516, 7739264904945732, 7739730211586052
]

private def bucket55 : Array ℕ := #[
  7742711468353268, 7746241840247356, 7746889495298052, 7747360791420948, 7749201054859698, 7754180635353108, 7755054634958901, 7756585163768156, 7757219540713476,
  7760308101398532, 7760531671441428, 7763242367270916, 7764492910547076, 7765566147985461, 7766097911313389, 7767079236886557, 7767862976119316, 7769961997729845,
  7771919606300676, 7772178100215828, 7775023999418421, 7776977842537699, 7784212291846197, 7785066726641828, 7785351699693621, 7785498449502228, 7789775570045908,
  7799307430985781, 7799451640623572, 7800041801213556, 7800777184313442, 7804299597529092, 7805325721443237, 7805549577715716, 7807282030772277, 7807950230585442,
  7808319705776181, 7809203702530987, 7811218981716907, 7815040128991580, 7816485946458165, 7817111119020036, 7819228020934123, 7819993362423828, 7822273422229557,
  7826391368925618, 7829436647555076, 7830161470455907, 7831645766484922, 7831741513007157, 7832567936647221, 7836233260285956, 7837296368517516, 7837817804357685,
  7838103449043042, 7838276394876981, 7838465569522274, 7841450063233077, 7841944590550389, 7843458406089218, 7844992942538805, 7847779695788085, 7848047834497077,
  7849452033999253, 7849874354274357, 7849896707817572, 7851070268858388, 7854400389972021, 7854542127041402, 7856114764562892, 7858388251378325, 7859430440521884,
  7860505263407635, 7861919834374805, 7862185066430517, 7862494668996612, 7863130455212085, 7866819360785058, 7868642988064821, 7868698390642692, 7870497278329564,
  7871739476000772, 7871889653039157, 7875004285518258, 7875282685616148, 7875808475152818, 7880008132132917
]

private def bucket56 : Array ℕ := #[
  7881978160046109, 7889357424492642, 7890841997369420, 7891082148511842, 7891174610911236, 7893017990201442, 7893189317558372, 7893627297292317, 7893977967321108,
  7898060052694738, 7898772556939549, 7903213470834717, 7904331218776716, 7911657461997588, 7911860729503852, 7912023127687453, 7913114327285884, 7913361288937476,
  7914503614455837, 7914539694358581, 7916207584510005, 7916293790056452, 7919406520926261, 7922522089259061, 7922901935915061, 7924531070697572, 7925764460314677,
  7927317097284018, 7928168601813045, 7928311172497507, 7929130848552066, 7929332376469557, 7930721029783605, 7932506441187381, 7933026005352501, 7934191088631907,
  7936237856555107, 7936295130841092, 7937629658759172, 7939386730283107, 7940038547169309, 7942295562969108, 7943313375821877, 7945799290549044, 7946318128021789,
  7949656453242909, 7949764691427613, 7951615810818340, 7955821847315178, 7958115504554037, 7959266417902755, 7960875899748757, 7964905687441428, 7967700257800477,
  7967944152383541, 7970885684887605, 7971343647834165, 7971539021135972, 7973240756175802, 7974847452480523, 7975891623413204, 7978550439927837, 7978883053477917,
  7979859688751916, 7981689558745092, 7984447113355293, 7984566770532405, 7985220591223218, 7985762505785442, 7986235396784181, 7988689857347637, 7991012515074300,
  7991785650061365, 7992344488665108, 7992391721771037, 7992721730658333, 7993684804700474, 7996045185974372, 7996740074143842, 7997010669687092, 7998393094441765,
  7998453303672885, 8001608717369442, 8001980042272788, 8002404853940658, 8002508678692917, 8006730547660890, 8007044576247861, 8012593442258997, 8016460016975925,
  8018162104357028, 8020135303119892, 8021298382569572
]

private def bucket57 : Array ℕ := #[
  8024362412867637, 8026068926291988, 8026080949239907, 8032427559318333, 8033653418057748, 8037938242469892, 8038344135737442, 8039574115385442, 8039862204301365,
  8041217012727907, 8041292156305507, 8041339884864427, 8046170763640836, 8052913074798877, 8054758539722805, 8057954851053597, 8058578798313572, 8059894127853621,
  8060549093613588, 8061705941368836, 8062704497655907, 8063274432790581, 8064727199187042, 8064844157370372, 8065422823473156, 8067671845986333, 8068005912838978,
  8069893651652628, 8070187223564292, 8070852208427107, 8070941830242333, 8074072504336818, 8075125230100509, 8079007262916612, 8081274115391773, 8082570620924693,
  8082588060827652, 8082776993235042, 8083195343618052, 8083613019226116, 8085059992748317, 8089377274810508, 8090191467864093, 8097888680476772, 8097923975571540,
  8098757527404597, 8102165533622372, 8103420888285237, 8104007668793442, 8105014097281077, 8105447761052052, 8107023320940597, 8107519207211107, 8108091361689796,
  8108386333442052, 8110331928461316, 8112106175689285, 8118548648644812, 8118861280512434, 8119752103518228, 8120425169748253, 8129680713151813, 8130427930476642,
  8132520201355618, 8132922807353442, 8133760892207157, 8134039116136452, 8134202703429636, 8134729534210101, 8135599350022197, 8139145466282037, 8140697618808885,
  8142006713545157, 8142782250303492, 8144557653557533, 8150116076313500, 8152776522268772, 8153603068608892, 8154113582522397, 8154784116441141, 8156385065500772,
  8161789017260085, 8161861925814276, 8162351454552117, 8162549833596981
]

private def bucket58 : Array ℕ := #[
  8164641412431876, 8165120491082036, 8165382366625845, 8166634649509908, 8167103831670837, 8167235842146738, 8167587062693892, 8169335524384797, 8169694385864757,
  8172198048759907, 8172242397233205, 8172587804459107, 8175594890788917, 8177806576672788, 8185089020346372, 8185691633303556, 8193162743579156, 8194274736438452,
  8201469535387821, 8202553852102123, 8202900580532277, 8203205955223957, 8205289540747669, 8207188994244612, 8207492739448836, 8207828215595061, 8211061459353916,
  8211361251942492, 8215700399915107, 8218070896279605, 8218084547166261, 8218855571415069, 8219123335757877, 8219647149801572, 8219897848619028, 8222097766285365,
  8222257566122037, 8224287378588028, 8226330028761108, 8228915980730421, 8231566847967285, 8232354066423828, 8233145160368181, 8233280561963037, 8235239403618357,
  8236445180064645, 8237872519512117, 8238151869595701, 8238284122308612, 8239047294779794, 8239111307199386, 8239840150372356, 8239973614182468, 8241280154533941,
  8243195220287508, 8243723966808469, 8245511514161205, 8245683975553698, 8245714319245597, 8249843187908779, 8252995946610741, 8254303411830837, 8257193558868021,
  8257320032862307, 8258539252548018, 8259434424501306, 8259759441133572, 8260038341361717, 8260692080287804, 8261997431570436, 8263264310607876, 8263957132017717,
  8265143772971107, 8270479352333034, 8270632502124573, 8271268002103685, 8271394529542197, 8275743737577572, 8276212306346037, 8276939696177813, 8280260656979988,
  8281539474033154, 8283282427543605, 8285431129661524, 8286183457251348, 8288373542961156, 8291802380197908, 8294657990262837, 8297723473911828, 8302316469580757,
  8303460964057092
]

private def bucket59 : Array ℕ := #[
  8306720775036948, 8308151332569141, 8309055059329458, 8309936743972917, 8310692473667869, 8311196743303762, 8312919729324036, 8313674170826805, 8315326889132565,
  8315535199269501, 8316277716901908, 8318830286430237, 8320346634272772, 8320798905009379, 8321846234251618, 8323647666847842, 8326395180310548, 8333679251898372,
  8337233361436772, 8338069508522037, 8338144354828341, 8342769477812898, 8343391523520516, 8343745056145507, 8346606952988676, 8349302510018589, 8351901541924917,
  8352298542260253, 8353110951657572, 8356115835978667, 8357897239724085, 8358868788379701, 8359751926366212, 8360745583182258, 8360791054700820, 8364837313404948,
  8366838119071842, 8367763145556021, 8368450084497276, 8368493772341301, 8368602441515061, 8368944215441412, 8369463779590978, 8371122509381685, 8372630247391236,
  8373793653997572, 8377385619226677, 8379150199635972, 8379912425242677, 8383047162093597, 8384093446930485, 8384915501154357, 8388102378422372, 8390170046586909,
  8395332849958965, 8396270383858338, 8397327436547299, 8397496022401077, 8398515894157365, 8403393334427996, 8403600851796907, 8403796918730805, 8404034537586741,
  8406059263418388, 8406851920805892, 8407707024031842, 8407824086007907, 8408306986713141, 8408495142166557, 8410877040227453, 8413119038308356, 8421187352461485,
  8421443570434333, 8422283512840245, 8424373971795972, 8424409549963317, 8426036687224836, 8428137272246372, 8433260357708205, 8433630075093045, 8434663632339042,
  8434961795475429, 8436146025202586, 8437113698320437, 8439537758584836, 8441064433844277
]

private def bucket60 : Array ℕ := #[
  8444934256549917, 8446009024397316, 8451121376591925, 8453592965646187, 8454465930354708, 8456257155065717, 8456467160711172, 8457596879700021, 8459464567620018,
  8461787854472203, 8463774969954357, 8465853226615069, 8469189437883075, 8470549892915268, 8476302989025316, 8476499568689205, 8478332213198901, 8478793748119605,
  8480857609929474, 8481793111703556, 8482865545428996, 8483896273076277, 8485237416460458, 8486794448027652, 8487147936636957, 8487224918868021, 8488720061366325,
  8489101361348661, 8489277081714741, 8490329730383972, 8493228389777836, 8494946948153442, 8495430597541941, 8498579471286812, 8503487420387484, 8503572439958274,
  8504011278471412, 8505044538425442, 8506042302021636, 8511738372358197, 8511824801235042, 8512703381065940, 8515871940768509, 8518467999957045, 8519282457247797,
  8521751460511797, 8522423642841108, 8524052285292642, 8525903148310548, 8529745604722692, 8530562581725237, 8531100312485892, 8535358074191972, 8536835424453013,
  8537589722857476, 8540803577872437, 8542305304379796, 8543643289452642, 8545323929264148, 8545954276532253, 8552328537505964, 8558319903653892, 8559036393545757,
  8560275838664757, 8562227655934005, 8562435931439458, 8562618842963997, 8564734148411445, 8565519924527538, 8568972543459381, 8572057989874396, 8577698314780725,
  8583814569484308, 8584799927861301
]

private def bucket61 : Array ℕ := #[
  8585550504869892, 8586272741982261, 8586522912292917, 8587197255712821, 8594865732124725, 8595981600489572, 8597389036945507, 8598468043694109, 8599475683283188,
  8600799069012021, 8601944686526517, 8602127321203093, 8603037631995964, 8605789175087874, 8608083008487477, 8609449311428637, 8609761663320237, 8611476041039972,
  8611952524484628, 8612383124291754, 8612419844390916, 8614819286175924, 8615108145799188, 8617281848565852, 8617524190732317, 8617910037839925, 8618945169539076,
  8621911408574517, 8624287700943509, 8628376905122195, 8629555420684317, 8630164485521412, 8633242267353141, 8635021969260642, 8635138175627756, 8636578862420108,
  8636966658310978, 8638157347831812, 8638715598143541, 8639579739062372, 8640766864474116, 8640946350260277, 8648027881013301, 8648721161716242, 8650317398507836,
  8652828625297428, 8656064577470517, 8657842341609572, 8661543133339677, 8663202589769781, 8663416592072757, 8665082917225250, 8665650123440181, 8665688020025442,
  8666131042353156, 8667595718483988, 8671920471629860, 8672437950169092, 8672740978130997, 8673486525105413, 8674481855463477, 8674588058411028, 8677041889804573,
  8679028379287605, 8679826393874436, 8681484500795445, 8685883200569397, 8692151743111197, 8692619368136757, 8693685313798978, 8695635130385058, 8696989432348772,
  8697725145777443, 8698019686580658, 8702617042224026, 8704200925708341, 8706141920124957, 8709894573867012, 8710983467597877, 8711455204114717, 8714236386295812,
  8722020798497803, 8722129159389237, 8725332290633781
]

private def bucket62 : Array ℕ := #[
  8727933744791556, 8728148969193572, 8728184201376941, 8728724838744498, 8734484094189621, 8736753982345226, 8739667835551842, 8739798943219716, 8739876557750325,
  8740133623513092, 8740913071980597, 8741326146961461, 8741919934603300, 8742859648467042, 8743365395038212, 8744445645881397, 8745114242085924, 8745338711769261,
  8747376828942634, 8748229132486123, 8749130924621877, 8750347220353458, 8753921641873507, 8754295212831173, 8754848137428996, 8755629058097205, 8757274619904189,
  8759352590271666, 8760764144508948, 8763314905219245, 8765330011390005, 8768275419455508, 8769733590188085, 8770752371949621, 8772617386021108, 8773885501325316,
  8782717123231842, 8783395430293533, 8783485272262123, 8787825565327389, 8788127857180772, 8789058470478485, 8790412001763348, 8790736269672733, 8791304828571788,
  8792459980767285, 8793229384962260, 8798024040644661, 8800026305978388, 8802645964426267, 8802874759528452, 8804577573535842, 8805076548911826, 8805218611576836,
  8805858957525163, 8806270808817717, 8807568342999069, 8807839806718005, 8808221679243540, 8810182568771869, 8810916706189365, 8811559771660317, 8812067325412035,
  8818007520002052, 8822608024502372, 8822725743951876, 8823376186114101, 8825294586314805, 8825735142375477, 8825956972822813, 8826350339817572, 8829253359203060,
  8830193661329412, 8832550818242596, 8836729864404996, 8836762696351842, 8837162118897748, 8837253886050357, 8838435838316708, 8838630393708597, 8838668095259234,
  8839420147599954, 8840291372720148, 8842247549943907, 8842565872452018, 8843410629394485, 8843704059756597, 8843907006414852, 8845224688959836, 8845994709680181,
  8846060968149045, 8846991867736924, 8847356520521748, 8849795400290460, 8850718020272181, 8850781239967797, 8854230225600516, 8854257068081205, 8855185545429045,
  8860870847955042, 8861772460802052, 8862074554507293, 8862404085219381, 8864806981009461, 8865929502589658
]

private def bucket63 : Array ℕ := #[
  8868230602620981, 8869560638455812, 8870279000031285, 8874227234702178, 8877671806861365, 8879951987802643, 8880960288022548, 8881930515447861, 8884020332658741,
  8884688070082749, 8886711100310274, 8887081214085651, 8888054665904722, 8889653843935236, 8890785148371042, 8891309006471172, 8893263598272516, 8896408618467381,
  8897563814723637, 8898706855886901, 8898792844378116, 8899676422733877, 8906102210756661, 8908798996209693, 8911693097435365, 8911817621047339, 8914318421327925,
  8915317164802859, 8917307252998429, 8918834906595381, 8919431393247285, 8921624072618754, 8921699689648268, 8924969035302314, 8925261550272516, 8927132188884996,
  8927695101165853, 8927922678857781, 8928001257570357, 8928164569629116, 8928734740676780, 8929149088104501, 8930542419117586, 8931864804548637, 8932932933345309,
  8933731328524995, 8934021144461316, 8934634646355972, 8935579198357557, 8936054502129717, 8936626562204683, 8938583620255797, 8940355863666717, 8942239066292277,
  8944369818877956, 8946811957608501, 8950055297564676, 8950670469863141, 8950902136963357, 8952105698787381, 8953532380836293, 8954490295877685, 8955046504628277,
  8956954435846978, 8956965291753525, 8958399207391236, 8959161874972772, 8962648172096204, 8963301398216757, 8968517386452996, 8969073592041572, 8971256906580021,
  8971916197691445, 8973862599591075, 8977396880064516, 8980592293273668, 8980918190669877, 8983614055973826, 8984551451460980, 8986484001144885, 8987511392764338,
  8989202095736234, 8989217959657476, 8989241269501956, 8990920323826197, 8991204449151309, 8991610984137666, 8993576123588637, 8994778993328181, 8995904040951828,
  8997180064620573, 8999115598020612, 9000209347182645, 9000950785835107, 9004203572397778, 9005139360415797
]

private def bucket64 : Array ℕ := #[
  9008596251248802, 9009306131955765, 9009736143552516, 9011448558346348, 9011639758815517, 9012501546729572, 9012744286830645, 9013080247459869, 9013463264986403,
  9014825780445237, 9018037474361442, 9018285335724036, 9020134583370389, 9020259679551492, 9021879713726636, 9026418766446645, 9026616286708373, 9027732815699988,
  9029520561209397, 9031050583572876, 9031067098611765, 9032143038251107, 9032870918815842, 9036739739598852, 9037239705862197, 9038617921667076, 9044327380222005,
  9044924184616989, 9045240144658485, 9048498779127907, 9049580296159236, 9049616629301301, 9053023996965852, 9055747486474316, 9056382209425507, 9062351819702372,
  9063432918351876, 9063795762331701, 9064173872545845, 9064340883988509, 9065391033352245, 9066611100811317, 9066953601400836, 9068920678580946, 9070399438127714,
  9071979930518634, 9073427597713428, 9074427332083716, 9074499756196029, 9075693740843037, 9076820925939765, 9077586136875012, 9077612979372636, 9078491559195453,
  9081813413330997, 9082182281413164, 9082236847218708, 9084427428381172, 9084437304377397, 9090003633897525, 9091874514731107, 9094903731257397, 9095686226403348,
  9096087707803677, 9096284391276642, 9098260430680613, 9099965666885685, 9101336880283701, 9107743737315381, 9110068707155988, 9111582742888452, 9116016929603637,
  9116029150757786, 9116077903249507, 9116629814936365, 9117536382287925, 9119411415483178, 9119664536486619, 9121183372607541, 9122204466479765, 9122481117528117,
  9125186493966212, 9126004430430228, 9126019551920181, 9126156303007842, 9126802271961141, 9129422609937244, 9130844689727541, 9131597106987012, 9132505885786116,
  9132740078927972, 9133128636121092, 9133761229424923, 9137763051569813, 9138093683310645, 9138367635324981, 9139515234648117, 9141919256609170, 9142103344611381,
  9143426730360885, 9143575630250037, 9143745911682092, 9144611851927605, 9144694622323939, 9145112522850357, 9146178053305149, 9146930568036405
]

private def bucket65 : Array ℕ := #[
  9149433636405252, 9149586103554252, 9152263880902027, 9152588848758957, 9153469875945572, 9154814202806325, 9155382783705141, 9156982015197698, 9157547909644341,
  9158508125831172, 9160283796471861, 9160880141595420, 9162411466227765, 9167491282198557, 9168956081000588, 9169739137640676, 9173707445174325, 9174674149410083,
  9175806885167778, 9177005174751285, 9177754232356917, 9179398671122436, 9179530612375605, 9180595485343842, 9180706664824836, 9181447861239907, 9182382592319508,
  9183006191976619, 9184711184417955, 9185248551845892, 9185366415966261, 9188207722446852, 9189058975302037, 9189463264293892, 9191559379222581, 9192962358181941,
  9194085502640157, 9194710432964628, 9196610034270307, 9196712389967972, 9196782634074165, 9196873709207556, 9198839773478916, 9199607173824516, 9202099870716060,
  9202302817337442, 9207517761175837, 9207624448540725, 9215643176624148, 9217273324331028, 9220954807549956, 9221822235762717, 9222971574648885, 9228544794886978,
  9229806634467381, 9232393618280628, 9233019388494554, 9234566938820661, 9235017816039460, 9235734532394042, 9237588073971765, 9238120563933906, 9241493007695972,
  9242147356868661, 9242366456823907, 9242855985594372, 9246010776444957, 9246508436881507, 9246715535900676, 9247773862592565, 9247932696707076, 9248217306431541,
  9249884998402101, 9250047947113986, 9250420306935907, 9250719449964573, 9253073266081845, 9254782189109301, 9259833599131818, 9260968505458692, 9261608255324349,
  9262973853564981, 9264829839376818, 9265256214519828, 9268314497548573, 9269081985974325, 9269331297501237, 9269691414167556, 9270484930331058, 9271281595383861,
  9271312634282796, 9273538523127828, 9275326995300405, 9276393252389634, 9279282795446372, 9279368145354756, 9279487802540085, 9285212939436036, 9285770708476020,
  9286767756402708, 9287882215456821, 9287900624283956
]

private def bucket66 : Array ℕ := #[
  9289139584983069, 9291608802156573, 9292343839244292, 9293206344368181, 9293325715308642, 9295298055331869, 9296456840839221, 9302605016794275, 9302967390527508,
  9303855405925083, 9306841826420740, 9312260751843348, 9313265528823828, 9313842389254978, 9314708197425156, 9320691718111236, 9324414545641476, 9324944987747044,
  9326495092375954, 9326784128155701, 9327185422409748, 9327479544807477, 9328371534880788, 9329853068951556, 9334988463628317, 9335590316868018, 9337889721352245,
  9339187057348860, 9340216628936757, 9344770010447972, 9345462312829635, 9346520101617717, 9347521883881476, 9347984030629941, 9349603245375492, 9349760887226653,
  9355488776618037, 9358052246093877, 9361647973662909, 9361887684395107, 9365272811757588, 9365977675030548, 9370212910171130, 9370278750290109, 9370338578858716,
  9370383644559739, 9370937151153789, 9371453566419042, 9373327146287917, 9374248907506949, 9375255831445557, 9375265883636084, 9377944008589365, 9378258282569757,
  9378347452923957, 9378840824184885, 9381327575646307, 9381890937782372, 9382641514795252, 9383650293145636, 9383750645014548, 9385415386284036, 9385417471909917,
  9389711705178165, 9390658789509802, 9390860075206123, 9391500421170571, 9391503304245252, 9393529989824565, 9394613532688818, 9397003241586973, 9397625859801141,
  9399223913234436, 9399483144798261, 9400001255637045, 9400019422216245, 9401556557062173, 9401646767112533, 9402991606693941, 9403461867888669, 9405738701750372,
  9407216052011107, 9408112181854212, 9409214617944117, 9410778110853340, 9414336932691972, 9414747145060356, 9418367667208245, 9419151846867042, 9422307877126978,
  9426174451867677, 9427228597879069
]

private def bucket67 : Array ℕ := #[
  9430548633837588, 9434795860492341, 9436016498901045, 9439636579090485, 9440028942614532, 9441541197877388, 9441875462930436, 9442123739496501, 9443460007031476,
  9443846173450269, 9444246146449507, 9444664880594997, 9449948690735133, 9450224822738973, 9450428420522594, 9453874785747042, 9454876678094901, 9456743510377155,
  9463381336195125, 9463571202916860, 9465600773160124, 9466694973748253, 9467685569757237, 9467717162328093, 9468658889458018, 9469433921339445, 9470015846416994,
  9470967422847730, 9472493052166978, 9472771000844292, 9473781392957469, 9477996435704908, 9481673593521146, 9482826290495541, 9485068079399197, 9486174302978052,
  9487026678874116, 9487111456227381, 9490795880710978, 9491767627563012, 9496358694903828, 9499433483567157, 9499836297207837, 9502892400246837, 9503567712575517,
  9507154279727157, 9508684632358965, 9509330151497748, 9509930859725196, 9510513885790212, 9510794377756772, 9510900866970237, 9511107327361077, 9512888378785845,
  9513400918557276, 9513885602873442, 9515640494440452, 9517426026938421, 9517478087163957, 9517603541942372, 9519042835210269, 9519656969371818, 9519768667881572,
  9522410572939317, 9524166785695842, 9529545470967907, 9538166291365941, 9538564295163957, 9538920394719403, 9538995404603445, 9539515739471972, 9540452269883677,
  9543999251248629, 9546131038732341, 9547093244575797, 9548287152162053, 9548731149647972, 9552491763679236, 9553794065170485, 9554319296364642, 9555722058268725,
  9556081479729156, 9561434565050421, 9563696667492405, 9564646416253213
]

private def bucket68 : Array ℕ := #[
  9575221479276597, 9576250874753813, 9578655028805917, 9579707721515107, 9583458932949277, 9583671911317557, 9585202263949365, 9585309325672828, 9585627604140036,
  9587374986854589, 9594610129796205, 9598062264279124, 9598890990567828, 9599347004751876, 9600105927360516, 9600653214840109, 9600759499551628, 9600790972530741,
  9607568160391700, 9607986787582237, 9610736481009717, 9614439556540524, 9616166038995042, 9617674903179468, 9617720440741908, 9618094253867107, 9618204079095907,
  9618984107966517, 9621426665119773, 9623847664549941, 9624458964435042, 9624896723943858, 9624907183505412, 9627174812975538, 9629443939856965, 9630136405786677,
  9630320226402738, 9634052195418165, 9635454258973851, 9637976947228772, 9639152765307706, 9641998499402020, 9646827044036637, 9649072014820074, 9652979623985205,
  9654899435044917, 9655167089311842, 9657592448745572, 9657807133671858, 9658876462579716, 9659036605308957, 9660198989529141, 9663825479172365, 9665313244905525,
  9665459612499972, 9666798302199907, 9668257816182837, 9668984347230261, 9669764299046916, 9670048666550372, 9671951445066667, 9673261662798338, 9674730183016452,
  9675899560214532, 9676280287659338, 9678107493204907, 9678130372108317, 9679002918417076, 9679227787608117, 9679943638933533, 9680405416080436, 9680751115845636,
  9681273674728085, 9683749900607517, 9686092178194485, 9692475848065538, 9695433312108642, 9695475821903972, 9696534570160308, 9697501032177693, 9697549784646676,
  9697655415046978, 9703229890429963, 9705834779705442, 9707028004667445, 9707126204859075, 9708571415240733, 9710445567606837
]

private def bucket69 : Array ℕ := #[
  9711035265802269, 9712583099220021, 9714108997500981, 9715469485555716, 9717274858160938, 9719177394475372, 9723250341527556, 9725309826039861, 9725988408352788,
  9728090710954348, 9728839592378421, 9729690911309877, 9731180901105717, 9732082690097437, 9733932290097156, 9736738663251972, 9737168709419061, 9737654985515037,
  9737697065910276, 9738859396662283, 9739196964749316, 9739887713124405, 9745143844003908, 9749809638080565, 9749841126842397, 9750866052221957, 9751213793558532,
  9751386552206058, 9751415563681845, 9753342674403381, 9755384943962565, 9757583062294548, 9759108383309877, 9760231683477636, 9762862930812948, 9762949029363765,
  9763465620815972, 9763554471903285, 9763635197575221, 9765457118322708, 9768766342381572, 9771234574925877, 9771921998312244, 9772957908533301, 9774109254418485,
  9774270988877877, 9776961572503605, 9779986440060981, 9783543764574228, 9784479310348692, 9786805755531572, 9786848980959517, 9789891651780612, 9793295584291069,
  9793407594225700, 9793512856567812, 9797097243738165, 9797141258764341, 9802779749711972, 9806489078940132, 9807400600797237, 9808985563294189, 9816997156831236,
  9818456780898357, 9818735335114100, 9819700343799907, 9819868929671172, 9821594512457781, 9821714515689572, 9822326262267957, 9824611706013034, 9827647616647221,
  9831192279580725, 9840141378732036, 9840900983947698, 9841153862754333, 9842424312168501, 9843091631202333, 9843683342615987, 9844751285829636, 9844975142109714,
  9845314978250805, 9845729770799157, 9846394755678307, 9847761653137507, 9849710563754645, 9851074554585108, 9851347666665572, 9851440022093877
]

private def bucket70 : Array ℕ := #[
  9851695323103236, 9852226998304821, 9852751649128452, 9852772359036948, 9856792622989365, 9858316677898324, 9859922603475042, 9860727919296516, 9861242708230876,
  9861423614328885, 9863286811721781, 9865288038940772, 9866370638086978, 9868833541808157, 9869588665925685, 9870361119899652, 9871967045484642, 9873022368038916,
  9875863061070258, 9877685113913397, 9878992182796308, 9879398387482677, 9881242405388292, 9882720757547107, 9883719501037572, 9884590326636612, 9885466388267061,
  9886439269165013, 9887003776319541, 9887362584347138, 9887941281923076, 9889820200075317, 9892127026921476, 9893341600350261, 9893861164515381, 9894295709114388,
  9895016228651061, 9896067556143964, 9896426527740212, 9896918412623972, 9898395992547348, 9898840866111996, 9899571085529364, 9900014271414276, 9900874605985965,
  9902826215637045, 9903055010725941, 9903694238400516, 9904126735089717, 9907603299303594, 9909876248240148, 9912261178753538, 9915311742205956, 9915611646484572,
  9918495212635251, 9920226684239972, 9920395270094901, 9922094866039706, 9923070293377538, 9923513104924772, 9926717239656501, 9927371478745092, 9927489286242357,
  9930161072594973, 9931141580259989, 9931271358865437, 9931328938246978, 9932020669698252, 9933662928453636, 9935048432893956, 9939299170213908, 9940744459190372,
  9941857564033077, 9941928721989636, 9945971303317557, 9946356214596098, 9952012516655714, 9953071849996995, 9953442127347765, 9954112198893588, 9963553094828436,
  9966869013004341, 9967810460188772, 9969969684758532, 9971750736196204, 9971843022389301, 9974836874641461, 9975540086407221, 9975916315500573, 9976084555317252,
  9976463389048836, 9980225324253906, 9981917414514708, 9982096481931468, 9983555379333644, 9986001258348642, 9986334139285557, 9987175338410154, 9989193074409572,
  9990707198230581, 9992107478155938
]

private def bucket71 : Array ℕ := #[
  9993448017559956, 9994937312149557, 9995585530314756, 9996932521590837, 9998261500444772, 9999778134556725, 10000709034150948, 10005250150449156, 10006624132071477,
  10006717248766005, 10007103824134429, 10007202584264757, 10009397217132642, 10010329006948356, 10012772655628341, 10013696156459037, 10013918273159172, 10014491081900085,
  10016230999785572, 10017795747807285, 10018177730412642, 10021013544460308, 10022970712588341, 10023797148811698, 10024548870881580, 10025087086034997, 10025332940408234,
  10025859639083107, 10026356497399812, 10028837636882436, 10028992900563042, 10029444244922388, 10030632494891107, 10030798935360195, 10031490485936148, 10036545629913795,
  10037097374875701, 10037352675868772, 10037497489457322, 10038798735597597, 10038989671825461, 10040359815676258, 10041929684942901, 10042026331144245, 10042661434753634,
  10043824701390852, 10045221711315042, 10045374861082677, 10045514798793138, 10046124381110325, 10050163020857442, 10050848264249476, 10050996261290037, 10054025103491076,
  10054264896028772, 10054857264939012, 10056380835364917, 10057807275163701, 10058318361591907, 10060247410114876, 10062957863698485, 10063204281156018, 10066819638037170,
  10067203800645636, 10069450841341956, 10070399552012292, 10070519278404018, 10071833327632437, 10076714667040788, 10076761245810741, 10078655241454853, 10080284420276277,
  10085534561665077, 10086184793079861, 10088180342259765, 10088427209556021, 10089217290600733, 10090533519848213, 10092154331005213, 10094120086995042, 10099008471237771,
  10100300467356076, 10103916233162805, 10107471707987988, 10113228168430755, 10113695346786709, 10114695070156178, 10115189201133588, 10117123059437708, 10117710722302485,
  10119409297481748, 10119741019193442, 10120743814368203, 10121034451345437, 10122088833286197, 10123776179789853, 10124793265979445, 10130910382604292, 10130924233229323,
  10132435582533636
]

private def bucket72 : Array ℕ := #[
  10133529783109034, 10136312132337717, 10136979407306805, 10139332739006517, 10139948861292642, 10145682894291042, 10149917887235507, 10152219592835076, 10153190381811253,
  10153212854861877, 10153621315084308, 10154195753320452, 10155313911758901, 10156796414738436, 10157846134743156, 10163442542117826, 10163546454966276, 10166237288690349,
  10166432276612236, 10169567101518258, 10171056276594708, 10171472170139652, 10174167329210421, 10174560488603652, 10175968761831453, 10176399067512885, 10177505412186165,
  10177791233032924, 10177964861490546, 10178123868602421, 10178625838727172, 10178778195755107, 10179583219008195, 10181404617539757, 10185697812742197, 10190062393950307,
  10190428456050708, 10190573238181908, 10190618049052725, 10191127153696797, 10192393000935453, 10193070118879236, 10195127654613045, 10197561557860356, 10201035800531124,
  10201964167785316, 10202679083205419, 10210446230094178, 10210667060215812, 10210694541303837, 10211985579507997, 10213313831723037, 10215343886368821, 10217896896299107,
  10219001842696245, 10220879276081205, 10224232276123677, 10226693175967842, 10229676238389676, 10230225067247027, 10231939992338908, 10233031261094061, 10236510807482397,
  10239032114742187, 10240389103173636, 10241968076161986, 10244946640175276, 10249622371631157, 10252065589379076, 10253310825812108, 10254070276882717, 10257091621225635,
  10258420126646372, 10258533442060341, 10264328911155788, 10265418817798978, 10265976763023660, 10267391466078261, 10268939500847714, 10269001993904148, 10271574865936437,
  10271718987481092, 10272663077060661, 10273369723961442, 10273651773079605
]

private def bucket73 : Array ℕ := #[
  10275162332807172, 10276301325426717, 10276987043774517, 10278237023977916, 10278266222624772, 10278602007054532, 10278765594345572, 10279185451517306, 10281257960951964,
  10281991945781301, 10282433393655861, 10282994481430581, 10284016066035765, 10284461026131972, 10287745024589994, 10289831793590372, 10289854804623756, 10292389780062307,
  10297284274880565, 10298547942129717, 10298710890856452, 10299397345312821, 10300706792341789, 10301215664203916, 10302223426453938, 10303120282959876, 10303886912606388,
  10304802926559285, 10304817812164844, 10304905121824821, 10305367229292573, 10306915125625698, 10308880299655221, 10311084684279861, 10312780066537476, 10312932746027037,
  10313979911692317, 10314492198207492, 10316639608963125, 10316988121038852, 10318007299166540, 10319192420713258, 10321438508277789, 10321450163176194, 10322962235998212,
  10323484049342517, 10323509240349212, 10324955982660666, 10326026332340277, 10327314621202485, 10337594725040181, 10337827169189892, 10338201394414507, 10338215768834052,
  10338509902266372, 10339433821462557, 10339505968712667, 10340511878185356, 10341391077670965, 10341681875079332, 10346196875567133, 10349982548426805, 10350214388580523,
  10351252997865572, 10353344818921476, 10355067252834978, 10355697996465163, 10358278014066708, 10358326337159172, 10363396750532628, 10364879143400452, 10365186424373955,
  10365299088621853, 10365946611564597, 10366270945574916, 10366934662733853, 10369434991132725, 10369923396886548, 10370227626509539, 10370822191145028, 10372135117324819,
  10372696938055570, 10374590269947957, 10375610791297458, 10378087347478557, 10381387961664442, 10381646895972405, 10382952709685301, 10384559604195348, 10386320683369387,
  10386792155644338, 10390510975516772, 10391761320607797, 10392423708688994, 10395061098078228, 10395609970967563, 10398439458930860, 10399938703478964, 10400018324979885,
  10402365516218421, 10406216831008821, 10406974187045298, 10407325961248788, 10407505447043076, 10408009716662325, 10408148962312477, 10408348486418436, 10410110292262965,
  10411913351200938, 10412116297842741, 10412723130794418, 10413411038593794, 10413572754198684, 10413966693695541
]

private def bucket74 : Array ℕ := #[
  10416302827701354, 10418187153375285, 10418225285891507, 10419974744768565, 10421811264835836, 10424566044918252, 10424859176403042, 10425101353443348, 10431695095005237,
  10432688322469908, 10434469737202434, 10439322966360498, 10439628803473507, 10440647012713226, 10441909182597491, 10442688297631842, 10445051890696245, 10445196012249117,
  10445888213942325, 10446337357840437, 10446741382561845, 10447213767123004, 10449919322846117, 10450549097562165, 10451926674767972, 10452698082771042, 10453532534309298,
  10454981016223797, 10459164623700253, 10459701750464797, 10463085798848029, 10463206531858485, 10463665160126517, 10468552661991858, 10469727191892021, 10470389578399797,
  10470700228477635, 10470862585791186, 10471229204660277, 10472208504414237, 10474375413972996, 10475693735113356, 10475947428630684, 10476658105188637, 10478203959967842,
  10480777558687797, 10482431774359605, 10482754082504757, 10482832804364292, 10483040630038557, 10483128103275155, 10483963822578628, 10487658574479580, 10487935719374901,
  10487949570051061, 10488228828872757, 10488590354833437, 10489407652708356, 10489946682646557, 10490068916191236, 10490945998643229, 10491051364794372, 10492389636112437,
  10493810262622212, 10495188535017525, 10496256453066756, 10496346317062197, 10496981818606755, 10497022113808437, 10499780637319188, 10501898662264836, 10505998826143842,
  10506074641334372, 10506398248665141, 10507625686564917, 10508200703623221, 10510533065900085, 10514116050116637, 10515527560282116, 10516427688337428, 10516595314721053,
  10517958940639236, 10518245038293045, 10518648578593060, 10519075328049156, 10520504564383797, 10521107364511797, 10524633530565269, 10529406221222173, 10530197590442037,
  10535211896602677, 10535374911397908, 10537540191453237, 10537726445289572, 10541592637800981, 10543127438491701, 10543828668448821, 10544425208611076, 10545667434569748,
  10547085572767797, 10550203652965890, 10550689888141365, 10551726153883677, 10551784176812085, 10553778348163357
]

private def bucket75 : Array ℕ := #[
  10556081618748898, 10557598076698677, 10557698136015787, 10559241436483956, 10559834393632797, 10564849822810116, 10565635138060995, 10566992179953717, 10568841570746421,
  10568881834491957, 10568914424234387, 10572173549453316, 10573845274230837, 10574481632985141, 10576153068388356, 10577017744064683, 10577255504478307, 10580191256709930,
  10580313875612562, 10581963786355349, 10585441144885556, 10585989907677906, 10586291472908292, 10590915472851042, 10592262083510372, 10594046730518532, 10594469824626741,
  10594812325199972, 10595200363356189, 10598277781848786, 10601057268482052, 10603030048866357, 10604162057961525, 10605611750981685, 10606755175923882, 10607851569111069,
  10607874580086837, 10608269521551549, 10609767537639477, 10611924031725597, 10613003809153053, 10616089705381941, 10616848870212245, 10618369776222261, 10619183638971029,
  10620007190577156, 10620384813220029, 10621328264229413, 10624866144944181, 10626787200139698, 10628330874953748, 10628700085880058, 10629819323318372, 10631872917495828,
  10632286344802853, 10632290088214548, 10633328137535541, 10635364556029956, 10636447944738083, 10637733015519762, 10639244805234708, 10639546401882165, 10640134791430197,
  10641545685065757, 10642437190647907, 10643858314166372, 10647843234316341, 10648190623367172, 10650808020041781, 10651426652643348, 10652163489071778, 10652438299885572,
  10654461594390708, 10654519617323061, 10654637534937141, 10654884688527701, 10656441112920117, 10657099954192818, 10658537051742228, 10660023562358948, 10663008936869892,
  10664476035187733, 10665881194160148, 10670973268983907, 10674212802593053, 10676282716807188, 10677246967349955, 10680229400625156, 10681520438853636, 10681605908267107,
  10685137768087605, 10685991267008565, 10687047284782797, 10687134880694372, 10687799414161507, 10688580213760029, 10688879356739637, 10688994411770405, 10689232889381634,
  10689399647567925, 10690514521883058, 10691218969944093, 10692503260561507, 10693397990563869, 10693459382566965, 10695925963644948
]

private def bucket76 : Array ℕ := #[
  10698108705636405, 10698451932889092, 10699018730143842, 10699791173092363, 10702019056320516, 10704030283792437, 10707794927484981, 10709635279052829, 10710956110446645,
  10713883836350517, 10714252540838842, 10714605655097442, 10717974949986357, 10719234257277308, 10720670385897572, 10723107614163042, 10724139994907754, 10725717876342837,
  10725730625994756, 10725815645585412, 10726410056040501, 10728438415187997, 10729178192871858, 10732283674460349, 10734205170024501, 10735992078827789, 10737534473273442,
  10737797110128724, 10738330414810811, 10740939025498116, 10745874421056082, 10747994726662197, 10749172416446517, 10749518913691677, 10750035637239907, 10750140695117877,
  10751031253860405, 10751737460359573, 10756984056537117, 10757065971294228, 10760332146049077, 10761701906120757, 10764269310902325, 10764405093105717, 10764969886564356,
  10767577341165621, 10771240329101316, 10771841279526066, 10772716666421301, 10774488271225117, 10776126775558978, 10777009584799842, 10778040002609205, 10778240604110901,
  10782929917247541, 10783632116113428, 10783647860457525, 10784460996542517, 10785877835606445, 10786503888945156, 10788223460245557, 10788695989485621, 10789733283880996,
  10791589769838645, 10791636144160821, 10791652297490436, 10791655930810548, 10793750347071492, 10794193438572642, 10798631787102261, 10799861411283042, 10803945379422228,
  10809465476153397, 10810998735454212, 10812487045415084, 10814182489027389, 10814186804936757, 10815458924757522, 10816796054192181, 10817054261854212, 10817331362727042,
  10818591362080797, 10819046816284772, 10820801421574197, 10821107346767972, 10821150660297378, 10821305571672468, 10824989423649228, 10827033942387316, 10827089436177124,
  10831721715679236, 10832529585800107, 10832997009524084, 10833131332109227, 10833636473110581, 10836108096790548
]

private def bucket77 : Array ℕ := #[
  10837031289320005, 10838962121408565, 10841213147742307, 10841528311968325, 10841987649568821, 10842160232071221, 10842615939530805, 10843955090096181, 10849827497381011,
  10849980228764587, 10852598748479541, 10852734150074388, 10854632298078237, 10857715668303876, 10858455653613621, 10859060237369397, 10862160556802052, 10868884723400757,
  10871688120697565, 10871790441791541, 10873607791788036, 10879111296385986, 10879436599263285, 10882065908852885, 10883401930965165, 10884235482824989, 10885097305342005,
  10887724104630276, 10889913871065117, 10890322255757316, 10892288052625507, 10893653764145205, 10895039268585572, 10895458795454517, 10901629134635107, 10901966790787125,
  10903229202890805, 10903299336921117, 10906014304632885, 10906158426185748, 10906652557116818, 10908293777809428, 10908336103584293, 10908550843531698, 10908569978994741,
  10910729137487972, 10911789295009845, 10913586377080836, 10917065190474013, 10919487234310197, 10921483223916573, 10922392962138165, 10922972354928780, 10924914637471842,
  10925124819288117, 10927133162143842, 10927488412353666, 10928344906027164, 10931366966022516, 10931749124767842, 10933600089997365, 10934231009804292, 10936704064765956,
  10937146008078795, 10937177496834412, 10938047070404661, 10939914726866997, 10939959097360898, 10939986292179042, 10940004735582307, 10941604086612253, 10942970015186997,
  10951130640760836, 10951539060047972, 10954909531455492, 10956615494361108, 10959809871020626, 10961718486433845, 10963378416350284, 10963909144694948, 10964550656164029,
  10966557699801141, 10967116538380995, 10967164548497412, 10967271283033146, 10967696821403652, 10970955465294109, 10972568173084772, 10973043168575541, 10973813563654197,
  10974533730894338, 10975237933580292, 10976957391634485
]

private def bucket78 : Array ℕ := #[
  10977649001971716, 10977737412665428, 10978031843344437, 10978855539638325, 10979145685893436, 10979239293288501, 10979495937507381, 10980391494836253, 10984111459729507,
  10985654738182204, 10987629201539076, 10988638989647972, 10990676619255828, 10994543678390325, 10998288404906037, 10999424146423812, 11002457040289845, 11002601646260277,
  11003742022991972, 11004800009961525, 11005441688158212, 11006838784590258, 11007287170368218, 11010370644426756, 11012572433809507, 11012753328898101, 11015890311774307,
  11016215086170165, 11017913540239476, 11019878789772332, 11020518495567876, 11023340128657428, 11023482312393378, 11025788014624821, 11026483992789045, 11027470482079842,
  11028362582229045, 11028912908484612, 11031054142603317, 11031096090886197, 11031315256926228, 11031938007237771, 11032210056101892, 11034513059283042, 11034625692074037,
  11034747771486261, 11035150188741012, 11040320082632740, 11041295456470546, 11041900317048885, 11043465065097476, 11046443415175221, 11046801660141588, 11047671475945476,
  11047756495519842, 11048089307250741, 11048748390744349, 11049504406730204, 11052512153633707, 11053175707230228, 11053677104792938, 11055419995419572, 11056133726471098,
  11056591376418811, 11056902378816195, 11057675447763042, 11058095459074101, 11060171051303444, 11060936712077316, 11064756814962717, 11066243860332642, 11071026672370866,
  11071073905496268, 11071553018725306, 11071936740917533, 11072258124218421, 11074775648763957, 11075741593329724, 11079734167011989, 11079824175751188, 11084710818807861,
  11087677916643381, 11089687470604341, 11093814388916277, 11093989955170941, 11095446914793572, 11096378254753845, 11097026196103188, 11098795344070123, 11099751667417092,
  11102786212790372, 11103012931723293, 11105532030681141, 11105824875940698, 11106344715390044, 11107500076781780, 11108740160503812, 11109767519076405, 11111453784998290,
  11115824553852981, 11117362349293572, 11117647927902307
]

private def bucket79 : Array ℕ := #[
  11119277106725474, 11119428010467348, 11122803603103773, 11124000175095861, 11125387573264437, 11125651153813557, 11131007277960245, 11131486259052597, 11131723912512195,
  11135106252734898, 11135267087515701, 11136283072749597, 11136525536002101, 11137986364899381, 11138597627036181, 11138790434996658, 11139171448717365, 11139739699314741,
  11140327085391876, 11140493249020674, 11142644260102204, 11143806590861316, 11144823677092252, 11146453934891028, 11148091481355092, 11148600035443349, 11151300910317621,
  11153512278458421, 11154721159708772, 11156965491957789, 11157142071083107, 11159394484682805, 11159568993968148, 11160038792693218, 11161702179734018, 11161912614805533,
  11165548941107229, 11165667283394589, 11167668998193156, 11171240129267194, 11171373405921309, 11171452843409412, 11176059117174837, 11176438369288245, 11177122996109316,
  11177452504809572, 11179179688788140, 11179294397776300, 11182008154415133, 11183057751703605, 11184100724113507, 11184181207580676, 11186080670482485, 11191776144719972,
  11192052489084948, 11192592664064637, 11194960286777442, 11195070255161373, 11195828847444021, 11196336829063188, 11197726759518261, 11201203952904621, 11203915749720117,
  11204238630412308, 11205332258485013, 11208522243732901, 11209580837798620, 11211790532411445, 11212443208081428, 11213717885355381, 11213778286477365, 11216895671468085,
  11218344480539058, 11219362957164597, 11223321085149618, 11223933668491317, 11224629943943172, 11228204278956036, 11228952136450101, 11229120171803138, 11229935034908676,
  11230167151894548, 11230195369074708, 11230608928473141, 11231209306406916, 11233851497709853, 11240420334567477, 11247114390274755, 11249609440166586, 11250637284769845,
  11251364487430978, 11252710146509234, 11253900662997277, 11255320232526555, 11256274913804292, 11256391708378763, 11258385558863972
]

private def bucket80 : Array ℕ := #[
  11259033327198228, 11259187908276796, 11259370706526237, 11264448421117956, 11268781667729412, 11268823781163012, 11269265592352821, 11270520704811012, 11272266788307042,
  11272832141713437, 11276129289306165, 11281602163990548, 11282141786866018, 11283811814555652, 11286898679677963, 11286935926671843, 11290161815683357, 11290426739474436,
  11294963121455618, 11296611380690997, 11296693061108212, 11297106117199178, 11300439078928669, 11301043178258436, 11305091903193141, 11305381709676642, 11309201954127876,
  11311002789019701, 11313272390893572, 11313334685749572, 11319748335960349, 11320641041662237, 11320745527017572, 11320876920946692, 11323408901668917, 11323418348306436,
  11324884996808820, 11325031471346724, 11325497045368836, 11327570363222011, 11328985557065748, 11331234579570708, 11332171534630965, 11333205047836725, 11336497662460076,
  11337251350601757, 11337778071273525, 11338854303465572, 11340113676812292, 11340207570485301, 11341622559863901, 11343920951394589, 11344600821874692, 11346593816740029,
  11347413008319074, 11348305901207556, 11351321002860628, 11351720425357365, 11351938666529803, 11355931020035507, 11358647947583517, 11359596044828676, 11360392423604277,
  11361516967886901, 11362794772037685, 11366402519421204, 11368150279585845, 11372361292668948, 11372509289734220, 11374770753571387, 11375086213464117, 11375411758563381,
  11376833904443445, 11376986988151218, 11384908827787986, 11385948682780772, 11389009183572021, 11391099425456181, 11393695726895157, 11396828041510965, 11398543208824836
]

private def bucket81 : Array ℕ := #[
  11400375853318978, 11403332007198909, 11403772629286965, 11405385711443988, 11407034267942916, 11407719995736117, 11409222294781956, 11412113124450333, 11412210289701581,
  11415440461595298, 11418938904347058, 11419169300611125, 11422318174374885, 11424377537778028, 11424746242245013, 11426984805220356, 11427419349803028, 11429773738469588,
  11430119733919842, 11430875954372628, 11432659075661877, 11432768856851178, 11433279359766740, 11434088950595637, 11434407999791133, 11435076787830956, 11435627604828189,
  11436302168424733, 11437447653834756, 11437497441280068, 11440294521946116, 11442140507471972, 11442774535258588, 11442871115383394, 11442897957879861, 11444588220465156,
  11445788734087188, 11446682809729196, 11448099214655541, 11448810794058130, 11450134179836796, 11450493261513138, 11450919460470837, 11450936038457442, 11451158279455020,
  11451916626378756, 11452591446360349, 11454213116330418, 11454767318135676, 11456150082617442, 11458227357827076, 11458697949282738, 11459105670234165, 11459976766382196,
  11461266593497092, 11466059994038372, 11467438835826741, 11468642587968675, 11469060055958314, 11469801373499677, 11471728051683501, 11473256639564219, 11474330411795242,
  11478092919538098, 11482068053327972, 11482747780662435, 11484392648818692, 11486959949799453, 11487215603089507, 11487462316245770, 11489234163269685, 11489767379894372,
  11490447690760245, 11492159907364917, 11492961582006276, 11494866045059076, 11495699703857898, 11496112602678645, 11500197261303828, 11500942402454274, 11502923616575517,
  11503305898016772, 11506121727229956, 11506445180403765, 11507233852178860, 11507778607317045, 11510467745481138, 11512446465015861, 11516778988126212, 11517252423349404,
  11519001193283637, 11519183464629626, 11519286702733020, 11520107633917956, 11521433784746154, 11525191879057428, 11529084613623907, 11533778857709916, 11534310731087972,
  11535778965029786, 11535933942491100, 11536501578072349, 11539113225969693
]

private def bucket82 : Array ℕ := #[
  11540828459303445, 11542477434191925, 11545175358390276, 11546855680443075, 11548885579399221, 11549769983525298, 11551137937948725, 11551663007138746, 11553096174076578,
  11553855107719197, 11554421178319356, 11555333470879842, 11556183094263861, 11558743701151773, 11559532350865461, 11561479499874738, 11564234764415645, 11567331560587317,
  11570211568943714, 11571470876237853, 11573177565774746, 11578374176310283, 11579197970120757, 11579478462103605, 11580564823539765, 11585669978349597, 11587190053879812,
  11587997376667677, 11590283106648498, 11591467435515933, 11591529651701146, 11592302679752757, 11592958548312498, 11593988185997316, 11596566430941618, 11596731141283869,
  11597419395112989, 11597756099658915, 11598516750860292, 11599355606401077, 11601090082197828, 11604255694323997, 11605937589256245, 11606857919169245, 11609834034233442,
  11610847784403042, 11611058516721717, 11611070143362052, 11611838864908308, 11613539829235716, 11613753952657437, 11618769381818901, 11619185759838228, 11620857085100565,
  11622532285939716, 11625069551486243, 11625251349413892, 11625443287580676, 11629855839551541, 11630134393782276, 11630997839503389, 11634635829903580, 11636724986478645,
  11636992640745572, 11638743128303956, 11640842017767858, 11642272333127788, 11643393574371381, 11643411630850781, 11644495957024788, 11649548774735925, 11649897624961309,
  11650154932953108, 11650233654796308, 11651034368401428, 11652064295452772, 11652308938719285, 11653672224882741, 11653745860108308, 11655414288154978, 11656696112570388,
  11657069287113906, 11657747726286852, 11661503577653420, 11661568983630434, 11663109399445557, 11663591177125941, 11666590990532780, 11668345976471556, 11669281191977068,
  11672226902012837, 11673214751801442, 11675456683837914, 11675657277472821, 11680396716212277
]

private def bucket83 : Array ℕ := #[
  11682462377402397, 11682618962310565, 11682740623311594, 11685314970714165, 11685948180619293, 11688045814956036, 11688794476216636, 11689969292345442, 11690481259577442,
  11691697495566293, 11693733770888355, 11694068883718978, 11695872527761507, 11696473025216565, 11697099245289572, 11697236452532380, 11697297205954490, 11698453613330436,
  11699519826378756, 11699670972325908, 11699811944976756, 11705069716309155, 11707700600332317, 11708049883070517, 11708066266021941, 11710644797243445, 11713520864002101,
  11714124302737428, 11714645320220676, 11715936116212866, 11716724105349386, 11716901499241387, 11717773847364018, 11718509714956308, 11720761842270307, 11720996356308996,
  11721442735095907, 11723867817705572, 11725751086415925, 11726704053256245, 11729336797970436, 11732904185627346, 11736453825104419, 11739542011445301, 11740047835086852,
  11740500414103605, 11743178960601141, 11744495189852613, 11744975712370692, 11748154630930485, 11748522599317938, 11749106385117276, 11751362310897717, 11751563684676018,
  11752464262562325, 11754807751305164, 11755522545639500, 11755862623977572, 11756873126182965, 11757717310603317, 11758223750807556, 11758237601431605, 11758529509290917,
  11759102572838916, 11760347677155357, 11760671923068948, 11760720609476661, 11762742913073437, 11765773340721156, 11770014631395381, 11772250221642667, 11774142981014018,
  11774320871948292, 11776224937079365, 11776462555922436, 11777839922372628, 11782099898662965, 11783014393274388, 11783183221325877, 11783926839967842, 11784591857909949,
  11785466330939677, 11787440983072797, 11787836287827972, 11795290927104396, 11796086509994754, 11796643973919716, 11797393978359861, 11800510504566837, 11800666803232788,
  11801857200160821, 11803071992234037, 11803399166844948, 11806716208021557, 11806770915377813, 11807026537261180, 11808228966599179, 11816574708834333, 11819718634324572,
  11820248658034692, 11820606902960181, 11820827487699042, 11820946695062466
]

private def bucket84 : Array ℕ := #[
  11822392512544821, 11824665096573260, 11824675137716738, 11826193863737442, 11828106784079972, 11829039300542517, 11829693297393717, 11830501104615858, 11831280131571765,
  11834551404003381, 11835549718110237, 11835735259430916, 11835822370914357, 11841313610334307, 11844700653420642, 11845364118913309, 11849930382204957, 11850759989330109,
  11851576239653149, 11853846127771701, 11857308809887797, 11858106308558901, 11859114357112836, 11859596213420085, 11860179657883701, 11860562675433525, 11863319151075357,
  11866983339065397, 11867595255513373, 11868828468969525, 11870566647267381, 11871359018402836, 11872910378221572, 11876675462316036, 11879141602951221, 11879338110287972,
  11881344955806573, 11882254605959172, 11882627075867234, 11884616921858052, 11886947088400437, 11887150620147765, 11887959572439108, 11888741946425442, 11889340232466773,
  11889886308794421, 11890863142273077, 11891238430769813, 11892802132860957, 11893518545674269, 11893801900269588, 11895404104466908, 11896250865246237, 11896316749348917,
  11896396858482708, 11896718043594756, 11899161692274741, 11902641801748509, 11903048214053218, 11903772379537428, 11904158832222228, 11906308544094228, 11907927757226338,
  11908075788894307, 11909111283910123, 11912538469660244, 11913897571975221, 11915784474001507, 11918930648694837, 11921178979155972, 11921729679720501, 11923624062287925,
  11925842945573298, 11930428311273572, 11930844810379317, 11933574894912675, 11933806689482484, 11936044151433316, 11936395636179042, 11940478228062228, 11940540346728501,
  11942365262184501, 11943938432909316, 11944414033957244, 11944717250659074, 11946472538595348, 11952566018179125, 11954710851027042, 11957509473108501, 11957790009131061,
  11958262780592858, 11959169656226834, 11960584469414923, 11960626235244642, 11961417379545141, 11961526158835716, 11962363340873757
]

private def bucket85 : Array ℕ := #[
  11962896777699357, 11967519896830005, 11973573054513156, 11974739075203986, 11975515753873461, 11977228447055925, 11978480619847869, 11982544472572338, 11983999538511876,
  11985727257247842, 11986746083049525, 11989467011940405, 11990611644858372, 11995390700879972, 11995912960934666, 11996830186012772, 11998793733701804, 11999522473050773,
  11999693040713781, 12000070377078837, 12000826106794236, 12002523393753141, 12003312461897748, 12004777370779701, 12005738349789237, 12006953418686898, 12012608517505197,
  12013054117740642, 12017178208043107, 12017629642031506, 12019042671616029, 12024587058086595, 12025091327721572, 12025689613729845, 12026360037588996, 12026383081603125,
  12026755078096018, 12028168107656661, 12029176437760068, 12033107633594388, 12034609404117277, 12035889124016181, 12037297016627229, 12042083134799925, 12042165489983508,
  12042201162539037, 12042478439563317, 12042612560822325, 12048580956864516, 12049363330859107, 12049736549490708, 12049838326376917, 12051957518385156, 12056167320338436,
  12058259559743890, 12061187766943842, 12063961025021034, 12064616094588957, 12066357317926965, 12066836519256117, 12068678236069917, 12071123567706165, 12072671954796597,
  12073488900358978, 12073996935430197, 12074031123203507, 12074521048318237, 12075423202214595, 12075770512605237, 12080689669931107, 12081602711191605, 12084243405160452,
  12089821271621685, 12096705467727876, 12098927018574546, 12099366234570756, 12101073650778165, 12103358314405908
]

private def bucket86 : Array ℕ := #[
  12107673403850805, 12108346139804053, 12108905758523445, 12110854779256836, 12111739458617442, 12114617441148948, 12115535701147701, 12118531110535221, 12121571959963933,
  12121894003884036, 12122199730880565, 12123302277111828, 12123424598745108, 12123709450706973, 12129256070680586, 12129388323357196, 12129649129381908, 12131109061746708,
  12131664959070228, 12133995698129555, 12137580151373877, 12137656120705309, 12138195723157938, 12141216550051869, 12143124610257741, 12144615417929748, 12145344723484772,
  12146070197570235, 12146475400364085, 12146505733046372, 12148569610584117, 12151031743602708, 12151542213444018, 12157822653128733, 12159788519195058, 12161497250332772,
  12161697221132292, 12164252653256757, 12167198061322269, 12167370038247477, 12169021847437365, 12169298646351876, 12169498676914413, 12169633628643357, 12169957983060021,
  12183526909370397, 12183696948543492, 12193340649570357, 12193814279831556, 12195439671205917, 12197817753468981, 12198962688376836, 12199299721658421, 12201888718717213,
  12202153069969507, 12202646870622307, 12204664572018741, 12207493713969156, 12207914936369205, 12208896504193053, 12212488124956772, 12214063541715042, 12214439644954677,
  12214926024865117, 12215720752119907, 12216764416590338, 12217715993034756, 12221337858408501, 12224200911323325, 12224755685589045, 12226672777183756, 12228291090645045,
  12228591410151709, 12228953011585378, 12230964692058165, 12231751910514717, 12232017626988597, 12232347333910548, 12234252116230197, 12234579312836661, 12236171035477003,
  12242775390748772, 12243770589011988, 12244009617129525
]

private def bucket87 : Array ℕ := #[
  12244731567999547, 12245150610423907, 12246029803652236, 12246992459358228, 12249169476124772, 12249590852706364, 12249897624100893, 12250750519017572, 12251481608249373,
  12253965276873426, 12254357674999812, 12256097240548242, 12256668662040851, 12257856646217781, 12259978414604292, 12260359978814114, 12263147029333155, 12264045614400947,
  12264469192966978, 12270747562754052, 12273549047431701, 12274221629243445, 12276462526332981, 12278867158564917, 12280020259766325, 12280740738457636, 12283684347142173,
  12286116765564981, 12286404247379988, 12286472443592757, 12287137969537555, 12289487123734548, 12291328601423925, 12291742799429685, 12292389875703837, 12292681648242741,
  12294171175616565, 12294578811634434, 12294836733042708, 12296744377975218, 12301849274826756, 12305405520335052, 12305866174455837, 12305939600441442, 12307032034705507,
  12307781466652772, 12308167633076277, 12308362180625154, 12308644707909636, 12308733285302372, 12310341787275500, 12312375673421877, 12317128325791842, 12317397554511876,
  12323134229905507, 12328074479337572, 12328982547226653, 12330532651861643, 12332426247996898, 12332555801657442, 12332725391024157, 12333378947449117, 12336934312149277,
  12338703406661685, 12338717059145757, 12339953509548036, 12340318492639236, 12340922503856413, 12341494883221557, 12342401758855221, 12342992414900834, 12343439312748642,
  12347038233198645, 12352750982201442, 12352990705573917, 12354208460914692, 12354530075435028, 12358966409101365, 12359570134073442, 12360575241355317, 12365664063520821,
  12366957391839285, 12368538985259037, 12368613104902173, 12370371387523357, 12371794920685572, 12372699263991907, 12375489760657507, 12377182643642388, 12378034050654228,
  12378627976659042, 12378924665995317, 12382434515187516
]

private def bucket88 : Array ℕ := #[
  12385236493754397, 12385690900430901, 12387955676742226, 12388185667207571, 12389580970590307, 12392323045065138, 12392819378028642, 12395184996942434, 12395200256892948,
  12395426645505365, 12395722925867107, 12399464523956394, 12399710412931125, 12400044833701941, 12400068371612381, 12400118467330101, 12400720386654307, 12403882393796661,
  12405182428823556, 12407451071234052, 12408542277074997, 12410083771899972, 12410148929339445, 12412437191655477, 12413737918726978, 12414354657599508, 12414707661734827,
  12415774953766965, 12416380723479068, 12416840286035988, 12416889324765237, 12419919157854307, 12420532230358851, 12420847720157644, 12421052752412676, 12427529985654837,
  12427641165119541, 12429527516643381, 12433118111924578, 12433780500005298, 12433927352041476, 12434825199448804, 12435534907113525, 12436960620249141, 12441270943942004,
  12441971205034276, 12442813044318228, 12443103346253853, 12443353076170941, 12443708121874485, 12445574001001483, 12446446128939012, 12447156465786909, 12448334021853237,
  12452132136108036, 12452762483359842, 12459874974367842, 12460348714737693, 12460783908880437, 12462982868717780, 12463527746551812, 12463707109654581, 12465377752342548,
  12465451629764628, 12467059008667701, 12469326458880149, 12472448669384757, 12475071372919298, 12475861598666805, 12477198970323042, 12478063111266333, 12478536895643652,
  12479549379641442, 12481045094678532, 12481644239454307, 12484164901879812, 12487258064748642, 12487333681758307, 12489897764651107, 12490479604793442, 12490856985223188,
  12491841856012341, 12492446439768349, 12492874063765540, 12493120281445506, 12495045229502493, 12499212642746900, 12499778439676418, 12500054272835637, 12500933381152788,
  12501386818945698, 12505763180920836, 12507457847508996, 12508328632213572, 12509484599148642, 12512270537654325, 12513204431945781, 12515003892172147, 12517155928735842,
  12517729473593442, 12517823367282741, 12517903786246197, 12518599047184437, 12519058012069908, 12519225188630532, 12520521797926965, 12522985230123012
]

private def bucket89 : Array ℕ := #[
  12525875896189333, 12526138706034741, 12527171855908917, 12527468940050436, 12529037959979028, 12530676292845853, 12531928644911157, 12533957664637101, 12535149329317941,
  12535555247792148, 12540577701363765, 12542314841571381, 12543278085505077, 12544409015615660, 12544668088336669, 12545502539898909, 12548239307538621, 12548528832471069,
  12550147128623157, 12558169600099074, 12560943471612236, 12562350728740917, 12565430616670212, 12566596118315107, 12567685578293652, 12567933178568733, 12568303776759907,
  12571108894793757, 12572671022400947, 12574669103891243, 12575409262231605, 12575548410380292, 12577559946154348, 12578055596490756, 12579539839061109, 12579586433548341,
  12580015407039138, 12580068585586692, 12583899972190212, 12586502536773636, 12587414907978667, 12588409093325100, 12588801843724341, 12589911106084893, 12593140881621045,
  12593457637572612, 12594567563665428, 12596633951469621, 12597480756281442, 12600906973139324, 12601731735814978, 12607063021256757, 12611895538945035, 12613014392602677,
  12615350262366307, 12618288756097755, 12618357745057845, 12618681770770485, 12619023126299058, 12620023785545748, 12620751659819037, 12622843480858780, 12623949981237252,
  12626819781689442, 12627901408804917, 12629093114380692, 12633681662005484, 12634767384838197, 12637332694564917, 12639470452670749, 12642473075228676, 12643104666615907,
  12646243576250421, 12647026831085748, 12648174430404612, 12649041141367506, 12652649684599298, 12653109001797636, 12653141676474372, 12655572116267037, 12657815599136772,
  12658377067528245, 12658603786436661, 12659458584567828, 12663130897989636, 12664189646209077, 12665290056491028, 12665617227907125, 12665670860998843, 12666139041292308
]

private def bucket90 : Array ℕ := #[
  12667845973049442, 12668167642638245, 12669988418289717, 12670322914558005, 12672192035356772, 12680774720094307, 12681304466981218, 12682686372732948, 12683527672496789,
  12686516372045877, 12687154624544772, 12687936998563956, 12690196436574228, 12691981847953507, 12696208076898589, 12698086941614109, 12698991483093770, 12699829391786418,
  12701560721850372, 12701578756308996, 12702018607710261, 12703769881674979, 12708578211857306, 12708819272140354, 12708992063832117, 12709201688884029, 12712895317737572,
  12715789513351188, 12716899986767972, 12717384671101867, 12718115496094101, 12718234008223842, 12719386496038509, 12719608921014276, 12721105054425108, 12721164673835037,
  12723440670933045, 12725066822008836, 12725214819074052, 12726962728666275, 12727171370672148, 12728043960991842, 12728880350327453, 12731049924296757, 12731604126108764,
  12732230036307972, 12733348602118978, 12733920589840994, 12734022945554436, 12734881531117572, 12735361415053365, 12738317282639925, 12740136328167477, 12740685477904437,
  12742804262576148, 12744782162649117, 12745356832079972, 12745993818406965, 12747411472211988, 12747961192874037, 12753453281640619, 12757437212459107, 12757568285532189,
  12758450073961763, 12760384831976325, 12763460422795317, 12765852003418116, 12766764736397316, 12767390635590037, 12768871046644866, 12770110353375285, 12770685697592483,
  12775940268163125, 12776554904092772, 12781297229038229, 12781878031089717, 12782675378766109, 12784673689895554, 12784836574117941, 12785764754194485, 12786221340909588,
  12787142023135236, 12788220875702372, 12788455103480332, 12791694325645365, 12791974333187771, 12792120980734005, 12793273959252021, 12798474467346460, 12798571829198901,
  12799517339091042, 12801176311104523, 12802284890817818, 12802703404761141, 12803571877363716, 12804633521242116, 12804919066820661
]

private def bucket91 : Array ℕ := #[
  12807156198473781, 12808316745613365, 12808546855617466, 12809601237583274, 12811197965075093, 12812338099605684, 12813310132707348, 12813433907642421, 12815379030827037,
  12816313277415477, 12820486415933532, 12820918207971381, 12823757126852637, 12824250861420642, 12825195523539042, 12826808385486852, 12829658462254028, 12830201660244021,
  12830369123074101, 12831809765867709, 12836023553425461, 12836638684823556, 12837239635247714, 12837455356715028, 12839513166143508, 12839999605792797, 12840560596025442,
  12842451747930165, 12843685137548306, 12844038956474388, 12844985622413316, 12845048599892148, 12845183715180642, 12846238874140772, 12846837160149045, 12847552473531075,
  12849965586645045, 12851732800036893, 12852004175699997, 12852260379492405, 12852587289853956, 12855194557317349, 12856032300843012, 12856960668074037, 12857365848850485,
  12858579310280757, 12858743337975907, 12860313370822123, 12860811002994708, 12860846949220356, 12861439698731107, 12862872271126581, 12866238351081572, 12869030851575907,
  12871193698459677, 12871729006968885, 12872560309649412, 12872607542738997, 12872767408636634, 12873071153840181, 12873217389298178, 12873911903142388, 12875338585145442,
  12876497370678283, 12878916740645826, 12880867038554884, 12882277447696437, 12882610369527907, 12889330110103605, 12889738315497572, 12890456812371972, 12891271886209077,
  12893503711019107, 12896816634462307, 12898815618801780, 12899360087695389, 12904201646202909, 12904503384432772, 12904550004097077, 12904666798686307, 12906964904018109,
  12910885251776565, 12912950010118674, 12914040423252021, 12917212550201442, 12917630711825514, 12919068271771701, 12921940705214517, 12924230420889789, 12924875411505156,
  12925298096668725, 12927991508303972, 12929542328614965, 12929747049447477, 12930446738014212, 12930817336214426, 12931588810276917, 12932148869398581, 12933649792172085,
  12937006942978860, 12938696104542261, 12939281971216898, 12939579363622965, 12941587893649507, 12942978572813603, 12943216918361684, 12943856866361442, 12944656922542380,
  12946201015681077, 12947207510231773
]

private def bucket92 : Array ℕ := #[
  12948239890972772, 12951951409635357, 12952339724566581, 12952628351402269, 12952663539539988, 12955509636923445, 12956584569929781, 12956642844541867, 12956658425331765,
  12956819876675869, 12957646026637365, 12960813221086714, 12962444007375626, 12962920390156308, 12964115024396292, 12964423614005301, 12964460189401092, 12965477275598901,
  12965659910275802, 12966199786405941, 12967931085021252, 12970761085739028, 12970888251793428, 12971519810142261, 12971550197874741, 12972569923354677, 12973075507929117,
  12974017021149469, 12974726486622307, 12975707239678005, 12980544878608994, 12980964889935876, 12981369927595012, 12982556810740117, 12985070294597685, 12986338564063236,
  12987848570134557, 12991622374163386, 12993112275877941, 12995958373302276, 12997725177708642, 12999567743844637, 12999903912096533, 13002604296209154, 13004597291090044,
  13006572852281397, 13008289689976836, 13008390699311164, 13008845986791477, 13010415094793482, 13010475539958914, 13010716902229354, 13010738900303972, 13011413089583157,
  13011955101687828, 13014615207927828, 13018632267972612, 13019663579152818, 13022357181128740, 13022497081065525, 13027425552908292, 13027982419116036, 13029015249682485,
  13030103410475107, 13031808058482708, 13032069657228461, 13034413388152836, 13035611281375236, 13035865833668661, 13038518792839188, 13041012683506098, 13046741313716658,
  13047267817381917, 13049740271509540, 13052253937795125, 13053011536052277, 13056122796310581, 13056322855174197, 13059660538667028, 13060615893091026, 13060692919410708,
  13061359621832757, 13061920980164628, 13064711851147317, 13065273561792516, 13065328634038906, 13065805998260277, 13065930333184068, 13068118360014852, 13068381896507445,
  13069237641478197, 13070920253636661, 13071254241886748, 13072781445648804, 13073219381297682, 13073713754472501, 13073720329044675, 13075729552704195, 13076021702770692,
  13076146864996356, 13076252231163933, 13076553346514997, 13076664579481629, 13077882621083652, 13081084298985525, 13082331737423972, 13084124138635317
]

private def bucket93 : Array ℕ := #[
  13089250055225442, 13089282512846901, 13090013227713258, 13090431782551605, 13093530274300189, 13095849698222140, 13096168580644917, 13096989744652308, 13097252488413237,
  13098144478486557, 13100606897717301, 13101016251318276, 13101913680335100, 13102246712246325, 13102768170156036, 13106750647631972, 13107953015652524, 13108506317750372,
  13109091108585572, 13109941304516637, 13111130004324405, 13111279575851028, 13113489776903306, 13116380301427395, 13116866577522708, 13118607577538589, 13119658299441156,
  13119674186953757, 13119977991897260, 13120157219766276, 13121412365238276, 13122461267329458, 13123168269697077, 13123912857224554, 13124501696610589, 13128129067024437,
  13130829542391907, 13131913859105429, 13132399071920181, 13132453461558187, 13134421749858914, 13135567983935541, 13135573015528098, 13136344160862307, 13137462460874805,
  13138096243277877, 13138624395280437, 13141045350719508, 13141755102445572, 13142212761813045, 13142869077090333, 13143168220069941, 13143183964454916, 13144143402041442,
  13146550837116981, 13157907811729507, 13160210893586436, 13160997869805588, 13161613872529507, 13162393492471812, 13162681218039907, 13166472506048565, 13166778475307037,
  13169719973183773, 13171586805481476, 13172561503019037, 13175261298884661, 13175732969340981, 13176392228996778, 13179629478805557, 13180583688232989, 13181330389663797,
  13181693236830237, 13183994336837685, 13186282599178324, 13186453364998197, 13189703729348661, 13189978272759907, 13194554117915826, 13194915357590906, 13198248605605908,
  13198650311901237, 13198819278405636, 13199135575077724, 13200777723731997, 13201865406376293, 13204911336128565, 13207868128559157, 13208174295990276, 13209892854366307,
  13213273952027138, 13215189259993092, 13216323955524194, 13217681714642997, 13218715998552986, 13218782124924948, 13220725838774372, 13221833141321781, 13222650329104818,
  13223439177039876, 13225606184140989, 13228172066373636
]

private def bucket94 : Array ℕ := #[
  13229616826876189, 13230945365327925, 13231295749095477, 13232176084252453, 13234160981966901, 13236872404492308, 13236941921910837, 13237330136203778, 13238301552754692,
  13238525890330797, 13238757126529092, 13239576571346997, 13239593031385092, 13242417328881949, 13245547551612948, 13245654613295389, 13246192344039477, 13247213503971613,
  13248693276443058, 13250473116762165, 13251480998576181, 13253548701343773, 13255364044325298, 13256791034642436, 13257877087780917, 13258094893269164, 13263373083557892,
  13267064705450037, 13267157303099445, 13267555030073442, 13269329645339754, 13269535548965218, 13269837963526197, 13269852562849845, 13271079049168035, 13271531815370805,
  13276954175930421, 13277035430084661, 13281410360739282, 13281470629740642, 13288179580490092, 13290560251691107, 13290588468892028, 13290913617609234, 13292320921944117,
  13295479242309636, 13297085167919133, 13299308436354124, 13300662002209116, 13301610099442386, 13302676708885029, 13303696789832148, 13304293336220683, 13304456923512885,
  13305124242546708, 13310225417961572, 13313679732441141, 13314998538038100, 13322710702317588, 13325200096190493, 13328351304040452, 13328600989894123, 13333024959299637,
  13333486148190307, 13334521841385572, 13334947952279556, 13335259448541237, 13336254492676106, 13336755163578372, 13339558321782837, 13340474357792772, 13341337985941557,
  13341367779131445, 13341540967211028, 13341912257462325, 13343464642797597, 13349080393253149, 13349252316741636, 13350121648096562, 13350301788233757, 13351350479552565,
  13351752896807445, 13351813165809949, 13351832631599133, 13352330263748628, 13354514040684597, 13357555566444642, 13359806295507042, 13361872795009195, 13364607920586756,
  13365795882729525, 13367289307676676
]

private def bucket95 : Array ℕ := #[
  13372739281436676, 13376179062636642, 13378658195161092, 13378913253916772, 13382700181946421, 13386294559965237, 13387693150634037, 13388217622134837, 13389845366505525,
  13391760658756949, 13394208027271197, 13394740902559842, 13396713283469316, 13396973740294978, 13397264603742307, 13397374506041442, 13398700776444084, 13399409603313717,
  13403643054874653, 13405899101790228, 13406505173453299, 13407002352615938, 13407920452206645, 13409722561137538, 13410269980721684, 13411132772147229, 13411345772511285,
  13411711196028957, 13414697605464117, 13415450362445877, 13415595452874756, 13417058115745589, 13417602012086325, 13419610543710228, 13421540578361397, 13424385654996996,
  13425110501507076, 13425427447758852, 13426521912598548, 13426593499907002, 13428223889858589, 13429862273056821, 13430203804778685, 13431661733306388, 13432209395089507,
  13434169932316725, 13434956313985077, 13438282326802485, 13440580797022212, 13440874501046372, 13442437179179061, 13443302669635764, 13444976316449170, 13445054135469978,
  13445623839391842, 13445922652094517, 13446234271055972, 13450040421081108, 13450959727034900, 13451005837145117, 13451327660843037, 13452548498997252, 13453422250123300,
  13454521587663133, 13454639064875107, 13455198837735477, 13456483578216733, 13460422973411652, 13461321943810579, 13464110877073428, 13465109070020661, 13465484676235618,
  13466307051352997, 13466466520859394, 13466698282369077, 13466774443614237, 13468425076301853, 13469415209893941, 13471790407548981, 13473097190170653, 13473521099014978,
  13473752728404021, 13476211029901365, 13477485002557555, 13480701610098741, 13481377847271453, 13483272015904821, 13483440667820085, 13484358179160117, 13485147665662237,
  13485299648364642, 13485438769758261, 13488924002025572, 13491554522693685, 13494635728667058, 13495493452300341, 13497311148310581, 13498522495812258, 13499258847822434,
  13502131105103925, 13502627658268772, 13502770810929156, 13503940738614563, 13504804344758372, 13505343129321572, 13507515921399907, 13508610650473387
]

private def bucket96 : Array ℕ := #[
  13511092073095197, 13513195212439837, 13514703831236661, 13514969966117378, 13517450618011701, 13518874081951842, 13520595946504245, 13521310168342548, 13521960663974827,
  13526277169020981, 13527360299795914, 13529719665000501, 13536853493481572, 13537785075687453, 13538036985561749, 13538805795192885, 13542703616426037, 13543915932811986,
  13544139502846005, 13544221823402037, 13546026577916700, 13546453638791172, 13546936594557468, 13547310418706436, 13547707463041946, 13551264954253365, 13551486724947972,
  13552645205327972, 13556104496349618, 13556905036955652, 13557872886243357, 13560752883564642, 13560978710692252, 13561678443249717, 13561959878951085, 13562353557373963,
  13563242816954388, 13563605840248836, 13563698016374988, 13563722348560437, 13565509455514202, 13565907490766901, 13566934199762997, 13567283966967907, 13568873190326372,
  13569289689448452, 13569583613673572, 13570969492455827, 13571568196870300, 13571763206815842, 13575540313883234, 13580142029504565, 13583304908029956, 13585588414013596,
  13586069663187042, 13586880619309180, 13588390339085306, 13588735669239907, 13589031454195716, 13589625556369507, 13590727089654482, 13591753049964597, 13594193757405954,
  13594716712698045, 13596543918212236, 13598914161369108, 13599617259880452, 13600617459831036, 13602374201073693, 13603013994959324, 13603599927673610, 13611846585745507,
  13611975931819645, 13615243493864764, 13616149642805301, 13623887142780981, 13627905841758307, 13628051835011076, 13629547550016234, 13631832937152516, 13632493750780189,
  13634025556738101, 13635150101020725, 13639699584998332, 13640753488789938, 13642112106694123, 13643067426537525, 13643373395795988, 13645188071907357, 13647271172964405,
  13648155798863972, 13649170186067988, 13649630923523235, 13650357311438901
]

private def bucket97 : Array ℕ := #[
  13653155933519972, 13653828096950372, 13654545886020018, 13658969833422852, 13659909644815035, 13660053552461221, 13663315785637908, 13663953698357301, 13669930281140277,
  13670413457113092, 13674542951759972, 13675279193694237, 13676225309130756, 13677554825887842, 13677889059487842, 13678031309308338, 13679027183878978, 13682044427788317,
  13682639851159837, 13684524595232772, 13684992673251381, 13685071882683114, 13685689964781588, 13687057434738741, 13687356159377412, 13688449236942852, 13689375358124085,
  13690752507510837, 13691160417206372, 13691913447882756, 13692672361039226, 13693044343374746, 13693551326199861, 13693890909110325, 13695018149311564, 13697385740582916,
  13698298913947933, 13698959814098997, 13699546594607157, 13703043694133301, 13703267550430538, 13703646999150645, 13703881867091988, 13708483098247221, 13708526248198922,
  13709068062097507, 13718539874295828, 13719852382117917, 13720354934161461, 13722929404264452, 13724211964764189, 13724536540954677, 13725756123987972, 13725852008906805,
  13727400232440044, 13727550981996642, 13727852437111445, 13728112450428948, 13728350311481442, 13731315427508946, 13732688663609397, 13733084522037252, 13733752809914421,
  13735556387897397, 13740444298707042, 13743619354345476, 13745541466513428, 13745734692831634, 13747090712363061, 13748523449925636, 13750179999735828, 13752450095464452,
  13752949797486645, 13753271951492236, 13753957150818357, 13754238413529117, 13757408446971957, 13757888486658340, 13757929135751172, 13762770650202165, 13763112424128516,
  13763256732827652, 13766754581020725, 13767218599494037, 13768601395463637, 13770536367358005, 13772077267615842, 13774816545538333, 13774974561746997, 13775416405983285,
  13777811696975972, 13778051649978372, 13779334339461340, 13779747395559453, 13781617254006837, 13782030527170588, 13782180584686275, 13783361443790901, 13785792660570165,
  13786286042865693, 13786422325244972, 13787860149403701, 13788904883421355, 13789159665393693, 13789583904559396, 13790576208707637, 13790709637908269, 13792094415683637
]

private def bucket98 : Array ℕ := #[
  13793799409721436, 13796484109238372, 13798779232411677, 13803658048913412, 13803754695114756, 13807323514077618, 13807585333035012, 13808609157382429, 13808919706828989,
  13811759990899627, 13812216687690763, 13812690229854261, 13817428602191972, 13819131416240148, 13823055000985629, 13823124870750228, 13823261967859716, 13823446401876021,
  13823952429998244, 13824072087175221, 13825078295478276, 13828627076153397, 13830005159845908, 13832041027827309, 13832859008303874, 13833654220054548, 13833905161060356,
  13834345034506269, 13834623104254005, 13836923235426333, 13837767452852946, 13839587909263389, 13841708070142005, 13842432795557892, 13843388115386653, 13843585943929234,
  13844759328786074, 13846655104933917, 13846672027354275, 13848523443994677, 13848794835387619, 13850540660950386, 13851493195284933, 13852765426745442, 13853290200236436,
  13853684136607842, 13854072243945572, 13854341351555076, 13856159881183236, 13856539144306692, 13860526598324627, 13861624246632501, 13862976289994029, 13863140449809069,
  13865870380171317, 13866320283762741, 13866600599601156, 13867062801399907, 13867190841999484, 13867582365564981, 13868807035240452, 13870308145168437, 13872517982937108,
  13873358974418997, 13873725884268642, 13874175820914708, 13878461724311556, 13878599548100628, 13879330527182901, 13879554383479506, 13880388835017138, 13881209722200156,
  13881572811568716, 13882060600705077, 13883072125272117, 13884347938177555, 13884999358709949, 13886588240724021, 13890370962931716, 13891452627779637, 13892017175875828,
  13892613907875330, 13893551985983541, 13895544118902837, 13899314006548509, 13900725733789739, 13901808332898357, 13902060551078173, 13902678362644509, 13903327829623186,
  13904509207773237, 13905019775156578, 13905285647368477, 13909436622635107, 13910292841038258, 13911184214548509, 13911362887155765, 13911541501616148, 13913107923142123,
  13915142668115988, 13916487142801507, 13916604031787028, 13916862239424516, 13917281281835107, 13917777592808093, 13919660169453588, 13919717122859028, 13920999617286380,
  13921674290987107, 13923288231903285, 13924054993666101, 13925163475861557, 13925791586517045, 13926004564886018, 13926359815094372, 13927295669174372, 13927801911205908,
  13929475278045858, 13930141039935492, 13931016999338388
]

private def bucket99 : Array ℕ := #[
  13933504037062123, 13936499232555012, 13938705976460226, 13939117752254898, 13940126602952757, 13940499381157941, 13940907468587107, 13942221918926597, 13942298841407508,
  13943311982854978, 13943955598802997, 13944172594266645, 13944862024597938, 13945764298032066, 13945800388968501, 13947350861676597, 13948151452598372, 13948874966892597,
  13949238959079477, 13949499346715298, 13952653791558829, 13954619934441572, 13955033173000245, 13955194624344578, 13956922660815442, 13957287480328245, 13958371904012292,
  13958384741711972, 13960849306354018, 13961110662889476, 13961187481550901, 13963452525250803, 13967405934674140, 13968076179177572, 13969575871987716, 13970808744116898,
  13970960748868373, 13974213617190890, 13977147118649442, 13977292759580676, 13979626559439883, 13980027677507869, 13980507621228642, 13981043585646645, 13985313823326307,
  13985839529541636, 13988633791644172, 13991003924660956, 13993548897255477
]

private def buckets : Array (Array ℕ) := #[
  bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9,
  bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19,
  bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29,
  bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39,
  bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49,
  bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59,
  bucket60, bucket61, bucket62, bucket63, bucket64, bucket65, bucket66, bucket67, bucket68, bucket69,
  bucket70, bucket71, bucket72, bucket73, bucket74, bucket75, bucket76, bucket77, bucket78, bucket79,
  bucket80, bucket81, bucket82, bucket83, bucket84, bucket85, bucket86, bucket87, bucket88, bucket89,
  bucket90, bucket91, bucket92, bucket93, bucket94, bucket95, bucket96, bucket97, bucket98, bucket99
]

private def search (xs : Array ℕ) (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if hi ≤ lo then 0 else
      let mid := (lo+hi)/2
      let row := xs[mid]?.getD 0
      let key := row / 65536
      if q < key then search xs q fuel lo mid
      else if key < q then search xs q fuel (mid+1) hi
      else row % 65536

/-- The code is j + 8 * (smallPartIndex + 512 * cutoffCode). -/
def witnessCode (q : ℕ) : ℕ :=
  let arr := buckets[q / 2147483648]?.getD #[]
  search arr q 16 0 arr.size

end A340230.PrimeWitness


/-! Lucas certificates for the fourteen large prime remainders at the
edge of the A340230 sparse sieve. All modular powers use binary exponentiation. -/
namespace A340230.PrimeWitness

open A340230.PrimeFilter

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (hp : ∀ r ∈ xs, r.Prime) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => simp at hd; exact (hq.ne_one hd).elim
  | cons a xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp a (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem a hr)) h))

private theorem certifyLucas (n g : ℕ) (factors : List ℕ) (hn : 1 < n)
    (hbound : n < 2^38) (hf : factors.prod = n-1) (hpf : ∀ p ∈ factors, p.Prime)
    (ha : powLoop n 38 1 g (n-1) = 1)
    (hb : factors.all (fun p => powLoop n 38 1 g ((n-1)/p) != 1) = true) : n.Prime := by
  have equiv (e : ℕ) (he : e < 2^38) : (g : ZMod n)^e = 1 ↔ powLoop n 38 1 g e = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn, powLoop_eq _ _ _ _ _ he, one_mul] using ZMod.natCast_eq_natCast_iff' (g^e) 1 n
  apply lucas_primality n (g : ZMod n)
  · exact (equiv _ (by omega)).mpr ha
  · intro p hp hd
    have hm := prime_mem_factors hp factors hpf (hf.symm ▸ hd)
    have hh := List.all_eq_true.mp hb p hm
    have hle := Nat.div_le_self (n-1) p
    exact fun h => (bne_iff_ne.mp hh) ((equiv _ (by omega)).mp h)

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime181 : Nat.Prime 181 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime281 : Nat.Prime 281 := by norm_num
private theorem prime347 : Nat.Prime 347 := by norm_num
private theorem prime877 : Nat.Prime 877 := by norm_num
private theorem prime883 : Nat.Prime 883 := by norm_num
private theorem prime1061 : Nat.Prime 1061 := by norm_num
private theorem prime1069 : Nat.Prime 1069 := by norm_num
private theorem prime1163 : Nat.Prime 1163 := by norm_num
private theorem prime1777 : Nat.Prime 1777 := by norm_num
private theorem prime1993 : Nat.Prime 1993 := by norm_num
private theorem prime2311 : Nat.Prime 2311 := by norm_num
private theorem prime2531 : Nat.Prime 2531 := by norm_num
private theorem prime5471 : Nat.Prime 5471 := by norm_num
private theorem prime9661 : Nat.Prime 9661 := by norm_num

private theorem prime10267 : Nat.Prime 10267 := by
  apply certifyLucas 10267 2 [2, 3, 29, 59] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime3, prime29, prime59, (by simp)⟩

private theorem prime10597 : Nat.Prime 10597 := by
  apply certifyLucas 10597 5 [2, 2, 3, 883] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime3, prime883, (by simp)⟩

private theorem prime23977 : Nat.Prime 23977 := by
  apply certifyLucas 23977 5 [2, 2, 2, 3, 3, 3, 3, 37] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime3, prime3, prime3, prime3, prime37, (by simp)⟩

private theorem prime67763 : Nat.Prime 67763 := by
  apply certifyLucas 67763 2 [2, 17, 1993] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime17, prime1993, (by simp)⟩

private theorem prime115933 : Nat.Prime 115933 := by
  apply certifyLucas 115933 2 [2, 2, 3, 9661] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime3, prime9661, (by simp)⟩

private theorem prime124231 : Nat.Prime 124231 := by
  apply certifyLucas 124231 3 [2, 3, 5, 41, 101] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime3, prime5, prime41, prime101, (by simp)⟩

private theorem prime169553 : Nat.Prime 169553 := by
  apply certifyLucas 169553 3 [2, 2, 2, 2, 10597] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime2, prime10597, (by simp)⟩

private theorem prime339107 : Nat.Prime 339107 := by
  apply certifyLucas 339107 2 [2, 169553] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime169553, (by simp)⟩

private theorem prime406579 : Nat.Prime 406579 := by
  apply certifyLucas 406579 10 [2, 3, 67763] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime3, prime67763, (by simp)⟩

private theorem prime1193239 : Nat.Prime 1193239 := by
  apply certifyLucas 1193239 3 [2, 3, 3, 3, 19, 1163] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime3, prime3, prime3, prime19, prime1163, (by simp)⟩

private theorem prime1313041 : Nat.Prime 1313041 := by
  apply certifyLucas 1313041 19 [2, 2, 2, 2, 3, 5, 5471] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime2, prime3, prime5, prime5471, (by simp)⟩

private theorem prime6908771 : Nat.Prime 6908771 := by
  apply certifyLucas 6908771 2 [2, 5, 11, 181, 347] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime5, prime11, prime181, prime347, (by simp)⟩

private theorem prime8138569 : Nat.Prime 8138569 := by
  apply certifyLucas 8138569 7 [2, 2, 2, 3, 339107] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime3, prime339107, (by simp)⟩

private theorem prime24640801 : Nat.Prime 24640801 := by
  apply certifyLucas 24640801 7 [2, 2, 2, 2, 2, 3, 5, 5, 10267] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime2, prime2, prime3, prime5, prime5, prime10267, (by simp)⟩

private theorem prime34476749 : Nat.Prime 34476749 := by
  apply certifyLucas 34476749 3 [2, 2, 17, 37, 71, 193] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime17, prime37, prime71, prime193, (by simp)⟩

private theorem prime71645087 : Nat.Prime 71645087 := by
  apply certifyLucas 71645087 5 [2, 19, 1061, 1777] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime19, prime1061, prime1777, (by simp)⟩

private theorem prime104897383 : Nat.Prime 104897383 := by
  apply certifyLucas 104897383 3 [2, 3, 43, 406579] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime3, prime43, prime406579, (by simp)⟩

private theorem prime176599373 : Nat.Prime 176599373 := by
  apply certifyLucas 176599373 2 [2, 2, 37, 1193239] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime37, prime1193239, (by simp)⟩

private theorem prime490183537 : Nat.Prime 490183537 := by
  apply certifyLucas 490183537 5 [2, 2, 2, 2, 3, 41, 233, 1069] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime2, prime3, prime41, prime233, prime1069, (by simp)⟩

private theorem prime1325676511 : Nat.Prime 1325676511 := by
  apply certifyLucas 1325676511 11 [2, 3, 3, 3, 5, 101, 173, 281] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime3, prime3, prime3, prime5, prime101, prime173, prime281, (by simp)⟩

private theorem prime7770372413 : Nat.Prime 7770372413 := by
  apply certifyLucas 7770372413 2 [2, 2, 11, 176599373] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime11, prime176599373, (by simp)⟩

private theorem prime9274394273 : Nat.Prime 9274394273 := by
  apply certifyLucas 9274394273 6 [2, 2, 2, 2, 2, 11, 13, 877, 2311] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime2, prime2, prime2, prime11, prime13, prime877, prime2311, (by simp)⟩

private theorem prime13256765111 : Nat.Prime 13256765111 := by
  apply certifyLucas 13256765111 7 [2, 5, 1325676511] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime5, prime1325676511, (by simp)⟩

private theorem prime25488030541 : Nat.Prime 25488030541 := by
  apply certifyLucas 25488030541 2 [2, 2, 3, 5, 7, 2531, 23977] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime3, prime5, prime7, prime2531, prime23977, (by simp)⟩

private theorem prime26513530223 : Nat.Prime 26513530223 := by
  apply certifyLucas 26513530223 5 [2, 13256765111] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime13256765111, (by simp)⟩

private theorem prime30090936541 : Nat.Prime 30090936541 := by
  apply certifyLucas 30090936541 11 [2, 2, 3, 5, 7, 71645087] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime3, prime5, prime7, prime71645087, (by simp)⟩

private theorem prime44437428701 : Nat.Prime 44437428701 := by
  apply certifyLucas 44437428701 3 [2, 2, 5, 5, 7, 7, 73, 124231] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime5, prime5, prime7, prime7, prime73, prime124231, (by simp)⟩

private theorem prime61692586621 : Nat.Prime 61692586621 := by
  apply certifyLucas 61692586621 10 [2, 2, 3, 5, 7, 7, 181, 115933] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime3, prime5, prime7, prime7, prime181, prime115933, (by simp)⟩

private theorem prime67831698061 : Nat.Prime 67831698061 := by
  apply certifyLucas 67831698061 2 [2, 2, 3, 3, 5, 7, 41, 1313041] (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨prime2, prime2, prime3, prime3, prime5, prime7, prime41, prime1313041, (by simp)⟩

private def rarePrimes : List ℕ := [6908771, 8138569, 24640801, 34476749, 104897383, 490183537, 7770372413, 9274394273, 25488030541, 26513530223, 30090936541, 44437428701, 61692586621, 67831698061]

def isRarePrime (r : ℕ) : Bool := rarePrimes.contains r

theorem isRarePrime_sound (r : ℕ) (h : isRarePrime r = true) : r.Prime := by
  have hm : r ∈ rarePrimes := by simpa [isRarePrime] using h
  have hp : ∀ x ∈ rarePrimes, Nat.Prime x := by
    unfold rarePrimes
    simp only [List.forall_mem_cons]
    exact ⟨prime6908771, prime8138569, prime24640801, prime34476749, prime104897383, prime490183537, prime7770372413, prime9274394273, prime25488030541, prime26513530223, prime30090936541, prime44437428701, prime61692586621, prime67831698061, (by simp)⟩
  exact hp r hm

end A340230.PrimeWitness


namespace A340230.PrimeInstance

open A340230.PrimeWitness

/-- Precomputed factorials keep each sparse gcd to a single closed operand. -/
def cutoffMask (c : ℕ) : ℕ :=
  (#[0x1,
  0x45f0025cc534351d9eca1b12a7b1294a77c082c2962623dfe3152bcbff89f410000000000000000,
  0x1d62e2fafb0a77f4532ed8bb69daa20ab918234f3e3d5c3f57bf161ef9d44bcca00bb5613559f1afe74c03bcb0e1818c63bc975c00000000000000000000000,
  0x23cbbf8281c3ca6187010d0690cc2d63279729dcd7bcdf9aa63e53e877dfb01a33d1cc47e83be86a1f1c518a37fa8effa09720a71bb92a21b87aed6d051c711c6d004703f53ac514a98b000000000000000000000000000000,
  0x1cd32eb4f35ba5440e2ca7ae8386f9d6e6c798910e6ee506e0752dbec21a097042ec3d9490923cc1ba9a26dab3d1f50cf1231562abf4bdd8d2117f14f31bb5feb0ee6cb4528e39f19a7a3bf44726cb2d929769788b53d83230f7d7d58ef0ec72aff31766342db91e9009d88aa3a4c4ef1f87df2ffb7a4a9bc454e457d0000000000000000000000000000000000000000000000,
  0x109933405b82112e86fd94a0fe93fa2e59c1c561dfa9786313f461eca2711bcf3eb55bb56a2bc6720aaebda24d62e9d4b68ccf8462a9184131250b9e5da573f13f826701310ede2fc40ff1c01295ca280fbb3ed87403fba86dbb3875e27d3bce78a44e6f0b578aae4747f2141c2516d764d600933c121c4e4917982988439b95c80286837361ebd82826dbc311c9c69a0f4e4f4d15924e58ec1344182a534a308e189afba6a6bb2ea6091880c2b9d990000000000000000000000000000000000000000000000000000000000000,
  0x53bb8e7cf449038b401d67f1ef96ee975ceb533e711160044731fd3f1cc9857623cd8cb477db9adea03f41cffbc3a956064a8ad82bee0722c8844ac0dcb523c0c9bf6e87268ecddf8b57af2eaeb7a4b7a5eca0ee90b24a65c479943ac56dff846c167b78e11b61e98acd0a7651a4c4428208c2517c5eb79abcdb616510b8ae7edaa53cfe892b54dd0d7786dd11f92a18354fe5c0ee977f61951c66c56a68f363b51a3ea67f1dade8dfd11d05a23cb4af44dfee293bf29610ede9d4e3c022af8717745717a4011526e1d8647623438fa86f61475c87132e408c2c8e53eb00561797d24199c64c9d8097d4278a1d50a5e07a55f190c9dbfa74dd3dbfeaa2738c0bc8e1a9183b8323fb49afbb3b4b75c8a6e84b80282358a02b0594de1cb99bf3074acc51a89bc2d4bf1ef8c4e8e5621d1fa584be7454e95fcde06e995e426f2fce7f66f9673b03bd974057e541299e663c6b702d74b2866041a7b0c415bfb7027b2c7618d0845e17f76cb0e17462ed80eb37d0626476b81795d4f034abccc527875bc635bda64d080c6425ed281f984aa0976b2e30be804d9f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xb5a549a6a57b292aeb01c3f8e80c3042a152bc39b798f644f4b02e6cd69d46c28cb7f101bbb5c222196939aa540890a7a4fb76667ef6ba95c7c7626e728717de3398aef12b289c1c683fe1df011c277e55395b43508ffdaf99dbbbe5906f3f47baa48e77eb3314828ea649c6816e39dbc2023da1117a766aa5f4b25fa68fe97ca6a133e921ee08778cb0c29f7a699cd16fb36e31680756bc7c1a829affae91c69929e778b0ecaa4be1e3a6ea9472baf87b02304c5a64107708c02df13af397fad5e78ea48cf00576f1dbb4fd6ae62907388b4eb5ac90ae3050517bbd1cd377b73edc9a2269e4b52890aec15c4a6da186c88c8e7c50460323947f7d13a98bbbc1d835f3367cc7ad4e3ee25792e55e4151fad7d426a7332a98579615762c8f61282fa6d87ab06aec30c4bc7e9f24505377df967bcc201c1a64900b8bd543ea3028696ec8e5911c22a2a16bcc12c7c393d47f31ef5f8d0e4b299ae1c865be12a27a58d5a5e2bf1312066f02ce64770ff1cce4c21e292eca5fc29b0c084e86c3564ef054119d123a390d4179613abe59198de781685f16eb241b0237536b76358374d3dc34b745aeeb71ae0f65cddc6fafc5320b863c3d3d68d0563b760dfc4df81b6396f2d6c280374ef7fc2a4b25e97c051260b86cfb6e5586cf904b5064101801a1f843d7c46f68e75cda339602ce17d069592deae1b6e6e83d9f17085c8aaa60b630f6a8e1e21248a30e12d0a7dfadb22348c35105023636429e2fb1abc12b30b9d2f48f404de52acc0f4926a61d93d4ea2bbc39348129439e26cdb72fcbb04f28d23987e17357a34b7f2f238e281093e8de1e80369c2065edfbe018201992c35ddd5f5b953809006129bf263e9e6b94871c34c58168e9a892a69084c8593a2f1f8863f5e07d9d54c64bf3af3a95a47e652fa3feaa9cd833369041109e74304b0fa57f36af4c1e8e2ee43b1aaffe1bb797bf6e45f62f05c40fe5d22c9fe5d02774a52e01e95bb9edc3f63443deb562421a2064e7652e8fad51cfb92c2b507b5e114ad0ab59b41291307d5f6bbad651c7b85c5625aae1adc3429fb71e400e49e49bb3fadddc2b80d734d1822d08b8c9813c68459f509f0b5b3a03e42b7093f63f9f61a29b91fbcbf9f532b01176ffa177f58bc9f365009bf795a8e0ef95de2d54da5332773fe27a33d2b09f1efd6d7e81d450bcc5e8c6a1eeef3d812115113688620d4ce2aa804753e91b241b5ecb971e0c22a6f11740a32450e4df3df88ab9e5afada0d09001fb857088f0af8f6b364f0e319d9739b136d8d70bc5e9c3995821c7694673576ee6930caae40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x40f4e1ddee91b9e61e0f49ab7c5119a0d393cd6df34074e2e121a5ecda37db9ce130216e527c05846cf6bd154e727259c76a12b5b7fdfad8a80aa283a68cfe09e624d275ee3b96fcb095534562e1d9b3d9fc0083914015dd7133096bb22360f19c54ddd5c17fd15001834e89ba4a9fdea11f92b19ef1c021aea12317a9a84bb63ec7bb1df5a31d54bd11213b16a8580fd0755be5c485f01998e9461d55a2befd14a7fa97d94461abc776c8f73e2edcae9ae82dd084938c11c919dc6b379c55c5f815647d192fc6235cad156a8de9645d1a9178125ae733a5f6135f2d7bee3e514dc7ec28d8da1cd01f9e99dccc1dc72cd939ac378858ec0fa6c3a77bc3432196269b45d549019315554ad53da14d0add38552426e5e214380edf454144c3f909e9e85443a2363c0cfa0f7239610bbbe5d1ff55433af9b890a63aec77c15ea11688ba293e167489b9b9b61a56f7cb8a3eb9d7256466bf17d8134e8410835b9103603a6a324157e9bfdb5015208736073b34a46af3a410b6c3e6c90fb87fa862f713ba97c64781f404feb9ae2b63712bfc0e3bd3dbae604420aaee4a41e964c6dd3ca40ce460920af417b5d08aecb1d900a239d06f198d21bf9cb5cdc4e21bfdfbc909939cb7546437d44b15fdd37866e04ab2de55e8110083cbb6130bb9d68994c3688513fd81aef54d06610f86a25ab8fb8ed5331eaefd28c208afbe3659227a480b913ff4d49fae159d14f5c840fd25ae7004fa028bc66a4a4a31b70feda8a431a150246b7218d279612498283685ef12a89d79cb38795e3be4cd8764034f4d76f2a6d6e29fffc65eb167bc78c3a3d5a2f9f1b4113df7aea834d5ad72367a09107ae5d8552c5a1dd85f35927656aaf3c6f5d84287c462e069ce82b2db5391117be9bf25390b210d9712768cc697eebf6ca1e821e0dd35bf2465cf118b83d44b4ffdab920e9c439cde1d39450d9f8b52ba3451ac8782c7a1a18c5f0ce5ad1b55c247b7b299360c1de50ae08be6614a6c07f69de37c9878da08027a10f8a0d1e6a63c130a4d8057e9a11161c77b02b51528505f3474ed20d5b4e97ade0624f89504bb42ba7431151eaebfcb408d5fb7fafaaaccf7216b981abf9b3ae5bdbf919b8c199a4038165f96050a41972fee605368f073d14a60474614ebdaebd3ec9cecc0f9a54fed76cd77335363fc3677456fb6c1bf9bfeaaccbe65465978d0527dcda703da949b66ad457bc713d9481632d36a0e77ad549062cb7efe004ee9cd62b65de80bc3ee214db84922306af014b907f082617887e46bf7e4ac4e55e90c4360c0af1849f5faf455a43a4473200548aec5b9ff8cc055e24182800efc2cded3d1f9f06d7261c05c84b457f889dde30fc025145c49a37d79a4ca7e118375c06e6e0df69cd622a665632dbaeb8ef5ce535f5de9c96a876fadc54f64acb14e0d305c5cfc2537c5d183f8dc15919ee9f649974532be8f2264d921e15b3abd2664a9db0c4f2ff07ee66ee428f8a474fff8d3846159630fa5c523d5a98a91469a58f4f6806f422b0650bdc7d06338c9e194a479668a1c9af3cc186990a9e5e99909936fa0d1d612c344d8f532cdf5275a3a6dbb6276e42b0695b77e496fbc81c8dce8db768d7a915565420bf01bbdf782fb493ac43fbd8c3f73ab970d319707ec095eb2995206eee153a4ff91349f70feed3bd0c3dbeb24cd69704675d79484a43f28fb5e3a982da17d141a3f753a3f6875db6082c91f315dc18279f090ef43c0ef3dc6c722cc1cb70ba8b23ba3097c67c4f10f6e7c0a9f53ac3ca0a8f8f459115e5f7ede35867a80ef8f707a7d4b3a4af088093d70405e7e685c2abab5adc0c62f3ff6f38539ea42b01a0d1e27bb8aa62b343a4f0ec15e8c47001ac811d0a6b03f934e3d12bf3e4ee1fe8fa2f130b2feb1bb0243a8d0f4b0adaf99d60d0a2b2a8eba2ad2512712bfe7a9353136a228e516c82f7acf3c4a8ca39fa9dfaa8189cf745afd941b079846b6f251b28fcc6d6523a149ba90ecbfc25275310c038eedf6295882e28b082d1dc4aa73d720df99587e48f3ba346f6fa6f2f59e3930ab1a5f04205b9fcb4a53ddc52b54b2ad54a23b40341782c445b60b90274d83d17c3c6fbb6838dbdad5d245e0de5729ad3cc5a7a6c81e00ad06a1aac27459f41edbcd99cca4d3426c81f4f077e33899700ec61c8e819a7363f8853421d5b969e28662948a8c9d89b9e4e37e64a6df1183139cb34965d15ac4a3682180520a26c15d6cf8a42ca41d92548e7fc1f44fed0425bbe2a0db5229fa471ecaa643c42ff63e46f949ab45b6c335344c0831fdc1b21dba04ca05697298349ddaa492be1d222ffe3e7a9eed45be2720089e3e4160e2080b0107bc3edecfa3d7b7943dfca1793005e6f2bf246eae4cf3c368d3c5ea15f668190e919a6e3bcb1911c6a097ee1907a578917210c4b5e8f16fbec6812367d5a6a842361b31527fc102c604c8f625ff5da4f2c1811bd262cf259ed6c4189432f4b934e1ab1596400d1b46b54562095dccaa7e03f5a95b1d50e4a82e74cd8ecf72bfd3f68134d9574152488fc5d42621d86d4d2a1a6fd9ace21b49c21da82233feaa2bbd90cb477dbc13598e73797e94cf47939d3cb5c0c4cd49947c52b4394931b6457f4e610eec7a55a0d0853adefa857a53e52720dfc6629fcdf33d8c47b5be0e14c17fd9775e2911f0afed38ae86c41c24531f06c565037183b8b77c01ed91f6e84ef627cee165a9ffcdf5b7287dfc5ad438c13e66f4fa05ec2bdef2db2cd53f1d851d8650efe51f168f1833203152f6e24617e050c20cd748fc704647dbbbbfa43b9013d06801e5dfa2904c5a9a85b05d008c1150111a2e42f04db2b6d37e286a70d5b6c2ac11d4062b0e769cf98556576e6ae24107de22dc27da05186592e60671b9e9294919e46e96bbe9425082d2dcf5d55f8c78d8c839502a807aecfd1015932410165f13a3e91d8467aef7872c63a7a438e256207ddf5ab94343dc22645114ac203ac5b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000] : Array ℕ)[c]?.getD 1

set_option maxRecDepth 4096 in
private theorem mask_ok : ∀ c : Fin 16, cutoffMask c.val = (cutoffValue c.val).factorial := by
  decide +kernel

private def countAt (i : ℕ) := decide (PrimeRejection.count (smoothValue i) = smoothTau i)

set_option maxRecDepth 4096 in
private def counts0 : PrimePower.RowCertificate countAt 0 32 :=
  ⟨PrimePower.rowBlock_sound countAt 32 0 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts32 : PrimePower.RowCertificate countAt 32 64 :=
  ⟨PrimePower.rowBlock_sound countAt 32 32 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts64 : PrimePower.RowCertificate countAt 64 96 :=
  ⟨PrimePower.rowBlock_sound countAt 32 64 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts96 : PrimePower.RowCertificate countAt 96 128 :=
  ⟨PrimePower.rowBlock_sound countAt 32 96 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts128 : PrimePower.RowCertificate countAt 128 160 :=
  ⟨PrimePower.rowBlock_sound countAt 32 128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts160 : PrimePower.RowCertificate countAt 160 192 :=
  ⟨PrimePower.rowBlock_sound countAt 32 160 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts192 : PrimePower.RowCertificate countAt 192 224 :=
  ⟨PrimePower.rowBlock_sound countAt 32 192 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts224 : PrimePower.RowCertificate countAt 224 256 :=
  ⟨PrimePower.rowBlock_sound countAt 32 224 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts256 : PrimePower.RowCertificate countAt 256 288 :=
  ⟨PrimePower.rowBlock_sound countAt 32 256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts288 : PrimePower.RowCertificate countAt 288 320 :=
  ⟨PrimePower.rowBlock_sound countAt 32 288 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts320 : PrimePower.RowCertificate countAt 320 352 :=
  ⟨PrimePower.rowBlock_sound countAt 32 320 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts352 : PrimePower.RowCertificate countAt 352 384 :=
  ⟨PrimePower.rowBlock_sound countAt 32 352 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts384 : PrimePower.RowCertificate countAt 384 416 :=
  ⟨PrimePower.rowBlock_sound countAt 32 384 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts416 : PrimePower.RowCertificate countAt 416 448 :=
  ⟨PrimePower.rowBlock_sound countAt 32 416 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts448 : PrimePower.RowCertificate countAt 448 480 :=
  ⟨PrimePower.rowBlock_sound countAt 32 448 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def counts480 : PrimePower.RowCertificate countAt 480 512 :=
  ⟨PrimePower.rowBlock_sound countAt 32 480 (by decide +kernel)⟩

private theorem count_ok (c : Fin 512) :
    PrimeRejection.count (smoothValue c.val) = smoothTau c.val := by
  have all : PrimePower.RowSpan countAt 0 512 := (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join counts0.checked counts32.checked) (PrimePower.RowSpan.join counts64.checked counts96.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join counts128.checked counts160.checked) (PrimePower.RowSpan.join counts192.checked counts224.checked))) (PrimePower.RowSpan.join (PrimePower.RowSpan.join (PrimePower.RowSpan.join counts256.checked counts288.checked) (PrimePower.RowSpan.join counts320.checked counts352.checked)) (PrimePower.RowSpan.join (PrimePower.RowSpan.join counts384.checked counts416.checked) (PrimePower.RowSpan.join counts448.checked counts480.checked))))
  exact of_decide_eq_true (all c.val (by omega) c.isLt)

def rejects (rarePrime : ℕ → Bool) (q : ℕ) : Bool :=
  let m := q-6
  !PrimeFilter.viable m ||
    let code := witnessCode q
    let i := (code/8) % 512
    let c := (code/4096) % 16
    PrimeRejection.fails rarePrime (c == 9) m (code % 8) (smoothValue i) (smoothTau i)
      (cutoffValue c) (cutoffMask c)

theorem rejects_sound (rarePrime : ℕ → Bool) (rare_ok : ∀ x, rarePrime x=true → x.Prime)
    (m : ℕ) (small : m < 213536830501) (hp : m.Prime) (_ : m%24=13)
    (half : ((m+1)/2).Prime) (_ : (m+6).Coprime 30)
    (run : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    rejects rarePrime (m+6) = false := by
  have count : m.divisors.card=2 := by simp [hp.divisors,ne_of_lt hp.one_lt]
  have hv := PrimeFilter.viable_of hp half (by omega)
    (PrimeStart.branch_mod_two run count) (PrimeStart.branch_mod_three run count)
  simp only [rejects,Nat.add_sub_cancel,hv,Bool.not_true,Bool.false_or]
  apply PrimeRejection.fails_sound rarePrime rare_ok
  · exact mask_ok ⟨_,Nat.mod_lt _ (by decide)⟩
  · exact count_ok ⟨_,Nat.mod_lt _ (by decide)⟩
  · exact hp
  · exact run

end A340230.PrimeInstance


namespace A340230.PrimeFrontier
open A340230.PrimePower A340230.PrimeFilter A340230.PrimeInstance A340230.PrimeWitness
private def rowAtPart0 : Array ℕ := #[0x2b8020169b, 0x35400200b12, 0x60900201b92, 0x7d000201a12, 0xdc980202312, 0xfcf80200394, 0x449900200f89, 0x192ea80206009, 0x42400600c12, 0xc5780601112, 0x8eee00602109, 0x1048900605789, 0x20e6d0060530a, 0x300a00b24, 0x2380a00c1b, 0x55180a00992, 0xc26700a03a89, 0x1101280a03509, 0xe538600a0098a, 0x2fe80e00992, 0x5a200e01512, 0xe1f80e01c92, 0x2288580e09309, 0x2ad7780e06c0a, 0x4901200d9b, 0xd1501201c92, 0x48901600d92, 0x84481601b92, 0x8da01601512, 0xd4c81602012, 0x55f001601a09, 0x97a881602309, 0xb3c801603009, 0x2002501607f89, 0x58f81a00992, 0x77901a01292, 0xdf081a02593, 0xfb781a02012, 0x2b4401a00b09, 0xb33b81a02309, 0x14e9281a06489, 0x8681e00f1b, 0x3ab81e00992, 0x67581e03212, 0x90401e02792, 0x25cb681e09689, 0x11582200f9c, 0x2e382201692, 0x4d802200f12, 0x669902201b89, 0x84d002201a09, 0xca4e82204409, 0x1821582205c09, 0x1b58482206489, 0x2600536, 0x7b0260129b, 0x33a82601692, 0x55c82601412, 0xc1a02602112, 0xd0102602313, 0xf4a02601512, 0x72ab02601b89, 0xe21b82604409, 0x4282a00f9b]
private def rowAtPart1 : Array ℕ := #[0x63502a00a92, 0x7c782a00c13, 0x1cfc02a00c09, 0x566482a01109, 0xe46702a03909, 0x1210282a04089, 0x1abd202a0438a, 0x1dabe02a08e89, 0x2e00636, 0x3e882e01692, 0x5dd02e01512, 0x77682e01292, 0x5be302e02589, 0x8acf02e01b89, 0x1aa3482e05f09, 0x7ae1882e0060b, 0x3a83200d9b, 0x6f483201212, 0x90f83203012, 0x27f903200809, 0x9aca03203f09, 0xcf9383202909, 0x179ab03205a09, 0x1be3f03206689, 0x203600824, 0xf50360079c, 0x32a83600992, 0x68b03602592, 0x98203600f92, 0xa9a83602292, 0x6a4083601989, 0xd9b103605889, 0x16e4703606e09, 0x3a007b6, 0x4ed83a01692, 0x5d103a00c12, 0x99703a02a12, 0x9f483a01c92, 0xbae83a01b12, 0x1591c83a04409, 0x1e00303a0a109, 0x3e00836, 0x5883e00c1b, 0x37683e01292, 0x54483e01692, 0x901403e03089, 0x1577f03e08b89, 0x87384201292, 0x8f504201112, 0x196660420a509, 0x1e2a584205f09, 0x1fa1b84207e09, 0x94184601b12, 0xa0904602d12, 0xd6984601513, 0x253a84600989, 0xaa2c84601b0a, 0xb1d804602909, 0xd66384600814, 0xeca584604f89, 0x1d54d0460be89, 0x1fa7284609809, 0x2276a04606c89, 0x9304a00d9b]
private def rowAtPart2 : Array ℕ := #[0x64984a01692, 0xa3284a01b93, 0x26c2e84a07a09, 0x284e01124, 0x7b84e00f9b, 0x106704e01213, 0x955904e02d09, 0x1743a04e05309, 0x1ce2904e07b09, 0x3305200f1b, 0x6f785201692, 0x71e05200b13, 0x9a205202012, 0xa9385201992, 0x1a8485200b09, 0x5305600a9b, 0x4d185601212, 0x74e85601692, 0x9ee85600c13, 0xd9f85601b92, 0x130985600f13, 0x1e84185604d0a, 0x5185a00f9b, 0x6285a0151b, 0xba85a00a9c, 0x3bc85a01a12, 0x69805a02312, 0xf6d05a01293, 0x180fa05a06689, 0x7205e0121b, 0x68285e00b12, 0x9f105e02012, 0xb8a85e00f13, 0xffc05e02112, 0xd73985e05789, 0x1218485e05709, 0x13aef05e04e89, 0x5406200f9b, 0x49106200f12, 0x85386201693, 0xb26b06203c09, 0x1d86e86206c89, 0xc34d06602d09, 0x4c06a00f1b, 0xa086a0051c, 0x21306a00992, 0x51886a02792, 0x6c006a00f12, 0x18686e00c12, 0x43106e00a92, 0x48c06e01112, 0x76406e01413, 0x93206e02012, 0xa9706e01892, 0x13e3f86e04709, 0x1d2d586e0bd89, 0x82e87201c92, 0x16b8e07207a09, 0x8d0760081c, 0x6de07601b12, 0x1b9f07600989, 0x711607600793, 0x4f87a0111b, 0x28b87a00b12]
private def rowAtPart3 : Array ℕ := #[0xa8b07a02312, 0xd5f87a01b12, 0xdd307a01c93, 0x6207e00b1b, 0x52407e01212, 0x98087e01892, 0xafc07e01a12, 0x996d07e02909, 0x25f0107e09089, 0xe8dc007e0080a, 0x72288201992, 0xade08202012, 0xb1108201212, 0x1e9e388207089, 0x3008600c1b, 0x31d08600b12, 0x58508600f13, 0x99f08601892, 0x402c08600f89, 0x9a6288600813, 0xd83788600614, 0x4608a00f1b, 0x4b88a00a9c, 0x64888a00c12, 0xe8488a01992, 0x7f1308a01c89, 0x134e588a04d09, 0x2808e00d9b, 0x63308e03012, 0xfac88e02292, 0x17cb88e01a13, 0x1315388e06689, 0x2569688e08e89, 0xb5afa08e0078a, 0xd78ea08e0080a, 0xdc63a88e0078b, 0x3909200a9b, 0x52f89201112, 0xa4589201512, 0x13cb89202012, 0x1472c09204e09, 0x1f29e09207289, 0x6d0960129b, 0x72e09601512, 0xd4d89602612, 0xf3b89602592, 0x37c189600d89, 0x84010960150a, 0x21aa909607809, 0x73809a03212, 0xa1389a02792, 0x3df609a01509, 0x1269d89a04e89, 0x1ee0889a07b09, 0x2b89e00525, 0x5189e00c1b, 0x40109e00f12, 0x78f09e01b12, 0x610a20169b, 0x4708a200b12, 0x63e8a200f92, 0x8138a201412, 0xaf88a201292, 0xb740a202612]
private def rowAtPart4 : Array ℕ := #[0x116d8a201a12, 0xf4768a204989, 0x1e0a600c1b, 0x598a60111b, 0x918a60141c, 0x4e30a600a92, 0x5ed8a600a93, 0x547c8a602289, 0xe6370a603509, 0x1c2160a60470a, 0x281af0a60050b, 0x18aa00aa4, 0x330aa00b1b, 0x2b68aa00793, 0x9548aa01992, 0x96a8aa01412, 0xb6c0aa01413, 0x93638aa03c09, 0xf7190aa05309, 0x838ae00d9b, 0x48e8ae01212, 0x5020ae00f92, 0x87ff8ae02909, 0x261208ae0600a, 0x28e0b200792, 0x83b8b201512, 0xc0d0b201c92, 0x8c3f8b202589, 0x111318b206f09, 0x180a20b207389, 0x269a48b207809, 0x38b600fa4, 0x1c70b600513, 0x87b0b600f12, 0xbe88b602792, 0x26ec8b600989, 0x1b3ce0b607409, 0x1e4ae8b606c09, 0x18e8ba0051c, 0x5578ba00792, 0x7fb8ba01c92, 0x18eff8ba0a209, 0x23b390ba06f09, 0x180be009a5, 0x390be00b1b, 0x1570be0049c, 0x2a28be00c12, 0xa6d8be01992, 0xc3b8be02592, 0xcc40be01413, 0xfe20be02012, 0x3f108be01109, 0x1142b0be05309, 0x4c08c202112, 0xcdf8c201a12, 0x12428c201c93, 0x4b228c200f09, 0x864a28c20078a, 0x9f5328c20080a, 0xb0c6004a5, 0x3230c600d92, 0x4ca8c601992, 0x71d8c600c12, 0x8fe70c601c89]
private def rowAtPart5 : Array ℕ := #[0xf7ac0c603909, 0x6a0ca0121b, 0x5218ca00813, 0xc5d0ca02912, 0x131e0ca00809, 0xd4ab8ca02a09, 0x96ac78ca0080a, 0x350ce0151b, 0x78c8ce00f92, 0x9c500ce02309, 0x1a0568ce07d09, 0x244908ce09089, 0x658d20129b, 0x3518d20061c, 0x6778d200d92, 0xa058d202d92, 0x692d8d200793, 0x240fe8d209989, 0x30d600c24, 0x490d60111b, 0x6738d601b92, 0x3b3d0d601209, 0xcfd30d605489, 0x1aeb40d606009, 0x648da0129b, 0x4d60da02592, 0x677a8da00614, 0x10eba0da06e09, 0x1e7bd8da06009, 0x29d900da0698a, 0x890de0141b, 0x14da10de08789, 0x408e20199b, 0x4ce0e200c12, 0x6c28e201412, 0x7ec0e202a12, 0x11d178e204409, 0x1531f8e204209, 0x18c880e20a109, 0x271468e207b09, 0x450e600b1b, 0x3308e600c12, 0x51a8e600f12, 0xc9f8e601992, 0xf740e601413, 0x133a0e602012, 0x5dd58e600f0a, 0xc7688e603c09, 0xa408b0e60080a, 0x5a98ea01992, 0x98c0ea01212, 0xac138ea00a93, 0x124b40ea03909, 0x1a6a08ea07089, 0x61d4b8ea0078a, 0x508ee0099c, 0x2530ee00513, 0x224178ee08289, 0x3f8f20081b, 0x618f20129b, 0x66c8f201512, 0x7d18f200993, 0xda10f202592, 0x148f8f201693]
private def rowAtPart6 : Array ℕ := #[0x31e30f200d89, 0x5af18f201b89, 0xf6488f203009, 0x114ad0f204209, 0x1e1f58f207809, 0x488f60121b, 0x958f600c1c, 0x111db8f603f09, 0x159718f605c09, 0x42fe50f60060a, 0x6717b0f60080a, 0x3a50fa01512, 0x8280fa01412, 0xb3c8fa00f92, 0xc880fa02292, 0x12ce8fa01693, 0x198588fa08909, 0x201eb8fa07289, 0x23e870fa08f09, 0xee80c0fa00a8a, 0x540fe00a9b, 0x2eb0fe00b12, 0x87f0fe01512, 0xbfb8fe02112, 0xc5a0fe01292, 0x197d8fe01413, 0x48698fe01889, 0x23af50fe05a0a, 0x3c90200c1b, 0x25e90201292, 0x56090200c12, 0xa5e10200d93, 0xc2190201892, 0x21f390200613, 0xe71d10204589, 0x389060111b, 0xd0b10601892, 0xc63790603189, 0x233d110609609, 0x484f51060078a, 0x75090a01112, 0xa5610a01c92, 0x6b0610a01509, 0x6aebc10a0080a, 0x5e10e0129b, 0x5e710e01112, 0x85a10e01292, 0x94110e02112, 0x9c990e01b12, 0x305b10e00b09, 0x4dae90e00f89, 0xbae310e00813, 0x2c91200f1b, 0x8b11200f9b, 0x52011200b12, 0x63791200b13, 0x86411201892, 0x93d11201992, 0xb3f91202312, 0x3c9a91200c09, 0x9a451120188a, 0x2387211208289, 0x289160151b, 0x441160079b]
private def rowAtPart7 : Array ℕ := #[0x529160079c, 0x7d11600f9b, 0x9ef11600b13, 0xe2511602292, 0xe9891602592, 0x82411a01692, 0xace91a01c92, 0xe2f11a00609, 0x11bfc11a03809, 0x1394f91a0318a, 0x1cbf111a06689, 0x79791e01512, 0x160c091e04589, 0x1baaf91e09489, 0x5712200b1b, 0x919220121b, 0x40592200c12, 0x8bfd12203909, 0xfb6d92203c09, 0x1a58512205309, 0x1ff7412209989, 0x2412c9220060a, 0x512600c24, 0x461260151b, 0x37912601b12, 0x4601260081c, 0x67e92601212, 0x89612602d92, 0xc0112601892, 0x101792602312, 0x112a003ae, 0x2e92a0079b, 0x50412a00a93, 0x9ad92a02292, 0x106192a01b92, 0x109cb12a06c09, 0x14c4412a05889, 0x22f0e12a06e09, 0x2776492a0638a, 0x492e007a4, 0x56592e00f12, 0x68f12e01212, 0x81012e01a12, 0xc1f92e01892, 0xe3a92e02312, 0x22e5412e06c89, 0x2193200c1b, 0x641320111b, 0x4d913200d92, 0x6a013200a93, 0xc02e13203009, 0x2b93600f9b, 0x5213600f1b, 0x41113600a92, 0x44c93600c12, 0xf7f13602012, 0xff1513604409, 0x10cc493603c09, 0x134c593604709, 0x1ffe893606389, 0x5c13a0141b, 0x3c013a00a92, 0x44893a00992, 0x7f713a00d92]
private def rowAtPart8 : Array ℕ := #[0xadc13a01692, 0xe5893a02292, 0x119d13a01b93, 0x1fa413a00789, 0x11cbf93a04709, 0x1268613a05889, 0x2e13e00f9b, 0x3f93e0169b, 0x6993e0141b, 0x70413e01112, 0x8d213e01b92, 0x4994201a1b, 0x2a714200812, 0x32514200613, 0xea9894203809, 0x314600da4, 0x21a94600812, 0x86114601112, 0x901d14600494, 0xba0f14603809, 0xdf9d14600793, 0x1d97494607e09, 0x5c794a00f12, 0xc6594a02612, 0x285e94a00989, 0x898594a03809, 0xa54794a00793, 0xc41794a00813, 0x1b2b194a08289, 0x1d5e294a07509, 0x7f014e01512, 0x13d514e02112, 0x527414e00613, 0x64b714e01b09, 0x7ee214e00813, 0xe9a914e04e89, 0x1cb795201693, 0x18c4595206989, 0x2956009a4, 0x551560129b, 0x56b15600d92, 0x578f15600614, 0xd6ca15603009, 0x9a95a0121c, 0x5a295a00f92, 0x74695a00b12, 0xdc515a01a12, 0x141415a01b92, 0x15ffc15a04e89, 0x1852195a09e09, 0x45215e01292, 0x64695e02b92, 0x1c40895e0b789, 0x4724415e0060b, 0xcc57395e00a8a, 0x2996200625, 0x311620099b, 0x65096201292, 0x80616200d92, 0xa8696202592, 0x74199620128a, 0x2726016208b89, 0x67f9e9620060b, 0x4516600a9b]
private def rowAtPart9 : Array ℕ := #[0x5696600c1c, 0x3c196601112, 0xfbe16601992, 0x76ed96600813, 0xe96396602d89, 0x116b616604589, 0x14ef516604d09, 0x216a00c24, 0x66496a01412, 0x39d396a00d89, 0x7f5216a00793, 0xf1e796a04089, 0x1132416a02b8a, 0xbb916e02292, 0x131616e02012, 0x6d4c96e02109, 0x1e0c396e07289, 0x2197616e08f09, 0x4e1720111b, 0x18d17200c1c, 0x52197200c12, 0x143d17200513, 0xd15917203209, 0x10c0017205a09, 0x26cd117208e89, 0x8c8c97601b89, 0x1cfd917607389, 0x5097a0129b, 0x44b17a00a92, 0x6b317a00793, 0x428e17a00f89, 0x2513917a05d8a, 0xaab97e01212, 0x5e2117e01289, 0x1d85917e07089, 0x4f9820129b, 0x37818201412, 0x51198200d92, 0x84818201b12, 0x9e498201512, 0xc0018201513, 0xc8ee98203009, 0x1c52318209809, 0x23c6598207f89, 0x6d498600f12, 0x74498601212, 0x2fb598600989, 0x753418602789, 0xc35498600793, 0x42618a00d92, 0x4a098a00992, 0x61a98a02312, 0x99018a02592, 0xb5e18a02792, 0xe4798a01293, 0xb41b18a02d09, 0x4718e00f9b, 0xd1c598e04689, 0x185a398e07509, 0x8bd19203212, 0xb3319200d93, 0x110ac99204409, 0x196007ad, 0x4a99600b1b]
private def rowAtPart10 : Array ℕ := #[0x6b9960111b, 0x3f719600793, 0x10b199601413, 0x12b419601c93, 0x18b819601b13, 0x45af99601c89, 0x14f939960350a, 0x1692499605309, 0x75019a01992, 0x23e699a00613, 0x2e9099a00793, 0x1192c99a05489, 0x68f19e00d92, 0xa0499e01992, 0xc37d99e04f89, 0x18ae899e0060a, 0x1c78419e06c89, 0x1ee9e19e04e0a, 0x5491a201292, 0xb189a201512, 0x103e1a201c92, 0x3af99a201409, 0x102649a206909, 0x2066b1a207389, 0x20c489a208b89, 0x411a60081b, 0x4e9a600f9b, 0x1389a60099c, 0x4459a600f12, 0x6fa9a600f92, 0x9319a600c13, 0x1414b9a608289, 0x1e77a1a60a389, 0x4a9aa0129b, 0x561aa00a9b, 0x4e99aa01512, 0x5fa9aa00993, 0xdd99aa01a12, 0x226611aa08909, 0x1579ae00992, 0x23e9ae00812, 0xb791ae01213, 0xdc4f9ae02b89, 0x1b20082d, 0x801b200f9b, 0x3c99b200a92, 0x43d1b200813, 0x5979b201992, 0xafaf1b202a09, 0x121141b203909, 0x951b60121b, 0x2331b600792, 0xbcc1b602a12, 0xd001b602012, 0x34da9b600c09, 0x4a5c1b601409, 0xae119b602b89, 0x165d89b604689, 0x17a999b605709, 0x83a1ba02312, 0xce39ba02592, 0xe179ba00f93, 0xecf89ba0258a, 0xb1f9be01692]
private def rowAtPart11 : Array ℕ := #[0xced9be01c92, 0x120a9be01b93, 0x43381be01b89, 0x1ef619be06189, 0x329c20111b, 0xc21c200f9c, 0x7409c201c92, 0xcd11c202293, 0xd601c201692, 0x821f1c203509, 0xda711c200993, 0x234261c206f09, 0x391c60081c, 0x4e29c600992, 0x93f1c602a12, 0x10621c602112, 0xc1061c604e89, 0x124bb9c604e09, 0x6081ca00f12, 0x7549ca01212, 0xfe71ca02312, 0x6e329ca01989, 0x22b0d9ca0578a, 0x269ce0141b, 0x5b1ce00f9b, 0x6e1ce0151b, 0x6041ce02292, 0x79d9ce01692, 0xa349ce01212, 0xbe19ce02013, 0xa2249ce00494, 0x1ae449ce06689, 0x1c3c61ce07089, 0x229d200a9b, 0xf11d200d9c, 0x6349d200c12, 0x9eda1d202609, 0xd78c9d203989, 0x17dbb1d209b09, 0x2ca181d20708a, 0x6f1d600f1b, 0x5311d600d92, 0x7729d602792, 0x8a69d603192, 0x116739d605d89, 0x220579d608789, 0x551da00d9b, 0x76ed1da01b89, 0x19de00b24, 0x2dd1de00992, 0x31c1de00a92, 0x56b9de02a12, 0xd171de01b13, 0xf0f1de01692, 0xec1e9de04709, 0x1a5da1de06489, 0x321e200b1b, 0x23161e200c09, 0xa8081e202a09, 0x1b1ec1e207389, 0x2309e600992, 0x7581e602112, 0xa029e601b13, 0xa761e602912]
private def rowAtPart12 : Array ℕ := #[0x223a81e607a09, 0x41ea00f24, 0x851ea0141b, 0x59a1ea00c12, 0x6cb9ea00c13, 0x8d89ea01112, 0xc39ee00b1c, 0x1921ee00226, 0x62d9ee00f12, 0x63f1ee01292, 0x164bd1ee05f09, 0xc69141ee0080a, 0x29f200f24, 0x5d9f200b1c, 0x3909f200c12, 0x9131f201893, 0xbbd9f202b92, 0x157d1f202012, 0x55529f201109, 0x73d9f601292, 0xb039f601692, 0x19d839f605f09, 0x1fa0062d, 0x21c9fa0061c, 0x42b1fa00812, 0x52179fa01289, 0x138ca9fa06909, 0x1bdbc9fa06f09, 0x2b1fe0099b, 0x62f1fe01412, 0x8ee9fe00f12, 0x9ea9fe01892, 0xd4b1fe02312, 0x123a01fe03989, 0x204759fe09b09, 0x5820200f1b, 0x4bf20200a92, 0x859aa0202009, 0x1647ba0204f89, 0x16864a0204709, 0x206009ad, 0x292060081b, 0x3f2060129b, 0x40520600d92, 0x50f20600993, 0x8d1a0602592, 0x1014a0601b12, 0x9f5c20603009, 0x1ad2920605489, 0x1edada0606e09, 0x3a0a00624, 0xca1a0a01992, 0x506e20a00793, 0x8fa0e0049c, 0x60a20e00f12, 0xccea0e01892, 0xd1420e01212, 0xece20e01a12, 0x10b7a0e01993, 0x3e4920e01989, 0x242f5a0e07089, 0x3212007a4, 0x3da120129b, 0x4721200a9b]
private def rowAtPart13 : Array ℕ := #[0x27821200b12, 0xa23a1202112, 0xf40a1202592, 0x32e521200f89, 0x27b76a1207d09, 0x5bc21600c12, 0x644a1601113, 0x12b87a1605a09, 0x35a1a0121b, 0x479a1a00f12, 0xe20a1a01b12, 0x5ba1e0151b, 0x309a1e00b12, 0x826a1e02012, 0xadba1e00c13, 0xbeca1e01a12, 0x139e521e07f89, 0x360a2200f92, 0x5da22200f12, 0x7bd22201412, 0xb0c22201b12, 0xbf10a2203989, 0xc93222200514, 0x12e8122204389, 0x68a260061c, 0x283a2600d92, 0x5892260079c, 0xac922601a12, 0xad3a2601113, 0xb1622602292, 0x66a2a0099b, 0xa5fa2a01512, 0x105222a01993, 0x67c422a02309, 0xa291a2a02589, 0x4122e00f1b, 0x5622e0141b, 0x30b22e00d92, 0x38222e00a92, 0x465a2e00c13, 0x91622e00b13, 0xd1b22e01113, 0xd6ba2e02292, 0xd80a2e01992, 0x10a60a2e04709, 0x4b2320169b, 0x2a1a3200a92, 0x2c823200c12, 0x5bfa3200b12, 0x84aa3201112, 0x93c23200f92, 0xa6ca3201b92, 0xb2923201512, 0x10c4a3202012, 0x6c5b23201a09, 0xc455a3204209, 0x14b3c23206389, 0x4a3600f24, 0x26923600b12, 0x70823602012, 0x8afa3601213, 0x100e23601893, 0x3bd1a3601889, 0x1033ca360290a]
private def rowAtPart14 : Array ℕ := #[0x15adc23604389, 0xf0201a360098a, 0x77a3a0121b, 0x37623a00993, 0x8c4a3a00f92, 0x9fba3a00f12, 0x7ab8a3a03209, 0xab4c23a02789, 0x23e00aad, 0x4a3e00b24, 0x3f23e0079c, 0x41a23e00d92, 0x532a3e00f12, 0x59b23e00a93, 0x1216a3e02292, 0x12c70a3e03a89, 0x1735b23e05889, 0x1a24723e0420a, 0x61a4200d9c, 0x562a4201212, 0x618a4201a12, 0xac224202312, 0x372460129b, 0x3162460061c, 0x2d89a4600f89, 0xfe0524603189, 0x1c92824606909, 0x28a4a00c1b, 0x2dda4a01412, 0x80524a00a93, 0x60b5a4a00993, 0x724e24a02289, 0x17654a4a09809, 0x1979124a06c89, 0x1a4e009a4, 0x69a4e0169b, 0x334a4e01292, 0x8e124e01212, 0xea824e01b92, 0x1069a4e01892, 0x12f924e01a12, 0x1b53ba4e0b189, 0x7ea520129b, 0x58025201112, 0x8a8a5201b12, 0xaa7a5202792, 0x22d3a5200989, 0x1b1a9a5206c09, 0x11476025200a8a, 0x2560062d, 0x62a560081c, 0xb8e25601992, 0x25a00b2d, 0x1425a00825, 0x2a25a00f1b, 0x42a5a0099b, 0x24525a00a92, 0x3f225a00992, 0x5e125a00b13, 0x8bca5a01992, 0x235b25a00494, 0xa0a1a5a0198a, 0xbcc125a02b89, 0x20e3b25a08309]
private def rowAtPart15 : Array ℕ := #[0x2a5e007a4, 0x3425e0129b, 0x879a5e03092, 0x124025e01413, 0x72c2a5e01689, 0x1433e25e06c89, 0x1628625e05489, 0xa6a620121b, 0xca2620121c, 0x49aa6200c12, 0x57026201892, 0xe87a6202012, 0x531ba6201409, 0xc28c26202b89, 0xfd3326204389, 0x6772b2620078a, 0xaf493a620098a, 0x2266009a4, 0x482660199b, 0x6b26600c1b, 0x2bb26600812, 0x43126601292, 0x53ea6601112, 0x78e26601412, 0x445726600d89, 0x95eba6602589, 0x19fcfa6608b89, 0x74a6a00c1b, 0x32da6a01112, 0x64ba6a01512, 0x4fe0a6a01b09, 0x64a1a6a00813, 0xc57ba6a02d89, 0x2698626a09309, 0x56a6e0129b, 0x4b8a6e00f92, 0x4d9a6e0061c, 0x5eca6e01b12, 0xf27d26e03c89, 0xbd28526e00a8a, 0xf55db26e0060b, 0xa8a7200d9c, 0x44f27200f92, 0x643a7203092, 0x9dfa7201412, 0xa87a7201a12, 0x4ab127201209, 0x27dc12720648a, 0x2b1a7601512, 0x48527600792, 0x1e357a7606f09, 0x31327a00812, 0xb35a7a02112, 0x216d0a7a0a089, 0x27e007ad, 0x2e427e0051c, 0x6c027e01692, 0xa20a7e01512, 0x18a63a7e06909, 0x4c428201512, 0x99428202b92, 0xa1ca8202592, 0x1659528207809, 0x23610a8206e09]
private def rowAtPart16 : Array ℕ := #[0x7fa860049c, 0x7f6a8601892, 0xc0628602312, 0xebb28601693, 0x15a628600789, 0x36e2a8601689, 0xdd112860230a, 0x2ea8a0129b, 0x2f8a8a00d92, 0xcbf28a01a12, 0xd1a28a02292, 0x5a6aa8a01209, 0x75c9a8a03009, 0xd6f0a8a03189, 0x13d34a8a05489, 0x258b128a08f09, 0x54a8e00c1b, 0x4bba8e01112, 0x50328e00c12, 0x6b028e01c92, 0x87728e02612, 0xce1a8e01a12, 0x454028e01509, 0xb4b0a8e04989, 0x14946a8e04e89, 0x17c1ba8e03c0a, 0x22827a8e07b09, 0x29200c2d, 0x31e29201212, 0x520a9200a92, 0x66d29200c13, 0xe3f3a9202d09, 0x1d939a9205c09, 0x8d3a22920080a, 0xa3a9600f1b, 0x4cfa9600c12, 0x1e60a9600613, 0xcec929604589, 0x128b829603a89, 0x2a9a00aa4, 0x5829a00b1b, 0x4afa9a00793, 0x5c0a9a02112, 0x88ba9a01892, 0xc3829a02612, 0xe0629a02292, 0x161aa9a01c93, 0x17165a9a09609, 0x1aace29a05309, 0x2179429a08e89, 0x25046a9a08d09, 0xa28faa9a0078a, 0x329e00824, 0x4f29e00d9b, 0x4f9a9e00992, 0xa00a9e00813, 0xd16ba9e03f09, 0x12b5aa9e06489, 0x1b04ca9e0af89, 0x22a200824, 0x362a200d9b, 0x442a20099c, 0x8632a203012, 0xfacaa201893]
private def rowAtPart17 : Array ℕ := #[0x3171aa200c09, 0xa2d6aa202b89, 0x6caa600d9b, 0x7a92a601992, 0xdfc92a603209, 0x1ca652a607a09, 0x1fd872a607509, 0x23bca2a607089, 0x2aa0082d, 0x42aa00da4, 0x3cdaaa00c12, 0x5282aa01292, 0xb562aa01112, 0x1a596aaa06909, 0x2808eaaa07e09, 0x557502aa0078a, 0x30aae00a9b, 0x4a8aae00812, 0x726aae01292, 0x15d972ae06909, 0x1f22d2ae06f09, 0x5ab200c24, 0x87ab20111b, 0x3e1ab201b12, 0x7422b201212, 0x948eab203209, 0x11f8bab203809, 0x2ab601224, 0x5ffab601b12, 0x97c2b602112, 0x5f2ba00c1b, 0x5ea2ba01a12, 0x81daba01b12, 0xa6d2ba02012, 0xcd52ba02112, 0x1b88b2ba0458a, 0x23f71aba08909, 0x95abe0129b, 0x4e6abe02612, 0x7752be01a12, 0x827abe00f92, 0xa3babe01b12, 0x89d8abe02289, 0x1e9c2abe09309, 0x154ac200a92, 0x671ac201692, 0x209cac200809, 0xc2b4ac202609, 0x1219442c20098a, 0x46ac60081b, 0x594ac601412, 0xa8b2c601a12, 0xa9bac601692, 0xcde2c601693, 0xa9ceac602609, 0xe66a2c603989, 0x3baca0141b, 0x3f72ca01112, 0x46aaca00f92, 0x94c2ca02292, 0xf232ca02012, 0x125caca02013, 0xe2d82ca03c89, 0xf9daaca03989]
private def rowAtPart18 : Array ℕ := #[0x17d4baca07289, 0x1aa432ca08f09, 0x7b2ce0121b, 0x3672ce00c12, 0x8922ce01c92, 0xa24ace01112, 0xc77ace00f13, 0x1279cace04689, 0x8ead20051c, 0x9212d201292, 0xbeead200f93, 0xc9dad202912, 0x18322d200789, 0x65ddad201409, 0xd6d95ad20098a, 0x12236c2d20080a, 0x2fad60099b, 0x8f2d600f9b, 0xadad600f9c, 0x1602d600792, 0x43bad600a92, 0x67d2d601c92, 0xbf7ad601692, 0x5cf6ad601289, 0x217b6ad607b09, 0x71a2da01512, 0x37722da00b09, 0xa1bb2da02009, 0x27ade00c1b, 0x3b5ade01112, 0x91fade01292, 0xe67fade02d89, 0x97317ade0078a, 0x23ae20129b, 0x1133ae202312, 0x1169ae20051d, 0xa45dae203189, 0x7e2e60111b, 0xb52e60129b, 0x463ae600513, 0x73f2e600d93, 0xa412e602112, 0xb24ae601b92, 0xbee2e601512, 0xc632e601b12, 0x73d42e601a09, 0x220712e607d09, 0x45aea0099b, 0x39caea00a92, 0xa982ea02d12, 0x10c2aea02293, 0x2019aea00b09, 0x83cf2ea02109, 0x226322ea08309, 0x4042ee00a92, 0x53f2ee00b12, 0xa2eaee01692, 0xce3aee02792, 0x37e6aee01109, 0x186382ee05709, 0x1cc9a2ee09a89, 0x1f991aee06389, 0x2f2007ad, 0x42f200aa4]
private def rowAtPart19 : Array ℕ := #[0x252f200b1b, 0xd3aaf200a93, 0x7cab2f202a09, 0xe060af203809, 0x585372f20080a, 0x78af60111b, 0x7252f601112, 0xa14962f600b0a, 0x52fa00b24, 0x1f2fa004a5, 0x495afa00d92, 0x5bbafa01112, 0x544aafa00d8a, 0x98ffafa00793, 0x8e4cafe00793, 0xd5aaafe03909, 0x10e5d2fe04089, 0x74d30200f12, 0x8dfb0201212, 0x1668b0201893, 0x6e6330202d09, 0x1fd3930208789, 0x493060061c, 0x57b30600a92, 0x642b0600992, 0x9aa30601413, 0xad4a30604689, 0x4030a0099b, 0x389b0a01b92, 0x9efb0a02112, 0xdc3b0a02592, 0xec3130a06009, 0x1f61530a07d09, 0x30e0062d, 0x1ec30e00d92, 0x43bb0e0079c, 0xe8e30e02312, 0x4270b0e01689, 0x531200825, 0x5e4b1200a92, 0x169ff31209309, 0x1d96fb1206989, 0x2316a3120588a, 0xf17e5b1200a8a, 0x5e3160121b, 0x29a31600c12, 0x560b1600b12, 0x7c1b1601112, 0x988b1600f13, 0x23aa0b1608309, 0x20a31a00b12, 0x2f131a01112, 0x6da31a01892, 0x1257f31a04389, 0x20cf2b1a07d09, 0xcb2edb1a0098a, 0x3b1e00c24, 0x42b1e0141b, 0x6cb1e00f1c, 0x4efb1e00f92, 0x96d31e01b12, 0xa6431e02292, 0x1485b1e02013, 0xfb93b1e05489]
private def rowAtPart20 : Array ℕ := #[0xfd8831e03c89, 0x1dc6931e08f09, 0x3eb220151b, 0x593b2202012, 0x3260082d, 0x6326009a5, 0x47eb2600c12, 0xc1532601293, 0x2d04b2601289, 0x1582532607389, 0x4f32a00c1b, 0x641b2a01c92, 0x12e39b2a04589, 0x2048832a07b09, 0x32e009ad, 0x65132e00d92, 0x7a9b2e00d93, 0x131eb2e01c92, 0xaad2b2e04589, 0xf51db2e03a89, 0x11a4332e03f09, 0x12fc4b2e0300a, 0x1937a32e06489, 0x417b3201292, 0xe9b9b3205f09, 0x1a37533205d89, 0x3b3600da4, 0x35db3600b12, 0x52bb3601b92, 0x746b3601a12, 0xa11b3601112, 0xabfb3601212, 0xcd733602312, 0x1037b33604e09, 0x733a00b25, 0x4633a00c1b, 0x69033a01112, 0x81133a00f13, 0xa70b33a00993, 0x3179a33a0078a, 0x22b3e0121b, 0xd533e0111c, 0x49433e00992, 0x9e933e02d12, 0x14ee33e01b13, 0x21d2b3e00809, 0x623eb3e00813, 0x7b4e33e02109, 0x2cb4200a9b, 0x4db420099b, 0x26e34201112, 0x5c834200b12, 0xc5b34201993, 0x11de34201892, 0x970434202d89, 0x11deab4206009, 0x5d3460111b, 0x62b4600c1b, 0x553b4601512, 0x6f5b4601412, 0xb4d34602592, 0xd6f34602792, 0x1250b4602292, 0x18fa6b4607809]
private def rowAtPart21 : Array ℕ := #[0x254d034608909, 0x28234a00812, 0x85fb4a01112, 0xa8fb4a01412, 0xbd534a01c92, 0xefa34a02612, 0x2e1f34a0078a, 0xd44db4a03509, 0x13faeb4a04989, 0x8cb4e0111b, 0x480b4e00b12, 0x567b4e02592, 0xc5634e01c92, 0x7b335201b92, 0xa7e35201292, 0x112235202292, 0x1232fb5205789, 0x1d70db5209e09, 0x22cb5601112, 0x85735600f93, 0x9a3b5601412, 0x871eb5602d89, 0x962dc3560098a, 0xa935a00f9b, 0x1a035a00792, 0x500b5a00a92, 0x7ab35a01c92, 0x93235a00f12, 0xc4a35a02792, 0x1087eb5a04689, 0x16c3435a0398a, 0x1eb48b5a07509, 0x2791db5a07b09, 0x27fdeb5a08e89, 0x2b5e00fa4, 0x25b5e00f1b, 0x542b5e00b13, 0x71eb5e02012, 0x7d135e01992, 0x3347b5e00c09, 0x95c36202912, 0xa4db6201692, 0x14d0b6201c92, 0x1ea0236207a09, 0x4dc36600613, 0x132cb6601513, 0xbb4fb6603209, 0x2664536608d09, 0x9c42b36600a8a, 0xacb6a0061c, 0x5d436a01212, 0xb0d36a01292, 0x1fcdb6a00513, 0x4a41b6a01689, 0x21c46b6a06909, 0x85b6e0121b, 0x71b2b6e01c89, 0x4d37200a9b, 0x765b7201b92, 0x1557b7201993, 0x4ce437201a09, 0xa6d337202109, 0x1378037204589, 0x1eddb37206009]
private def rowAtPart22 : Array ℕ := #[0x573760141b, 0x5cbb7601112, 0x6d937603512, 0xd96b7602292, 0x6a8eb760110a, 0x195af37606c09, 0x26effb7608f09, 0x1eb7a00b1b, 0xb037a0121b, 0xb8b7a0049c, 0x34737a01992, 0x7ca37a00f12, 0x66fcb7a02a09, 0xa975b7a03909, 0xd66d37a04089, 0x1305c37a03c09, 0x159de37a04f89, 0x1bf6fb7a05709, 0x249e437a08289, 0xfa5e1b7a0080a, 0x237e00f24, 0x4f37e00b1c, 0x30437e00c12, 0x9ef37e02b92, 0xa5e3b7e04389, 0xcb0937e03089, 0x1099937e02a0a, 0x17520b7e04989, 0x72d7b37e0098a, 0x5b8200da4, 0x32b820121b, 0x5e9b8202912, 0xb3eb8201a12, 0x1488038205789, 0x1910438204e09, 0x1b9e538205709, 0x38600aad, 0x4a738601512, 0xbaab8601c92, 0x4a6138600813, 0x69f638602009, 0x1876738606189, 0x1fea9b8606489, 0x1c7b8a00812, 0x52bb8a0081c, 0x88c38a00993, 0xa25b8a02d92, 0xe0b38a01512, 0x1d20938a06f09, 0x86fb8e01b92, 0x4d7738e01209, 0x7853b8e01b09, 0x1a17fb8e0a989, 0x247ae38e05c0a, 0x28832b8e07f89, 0xae30db8e0080b, 0x339200aa4, 0x6ab9200b1b, 0x5ac39200793, 0x7e339200f12, 0xa5839201892, 0xa6e39201412, 0xbc8b9201a12, 0xe61b9201693]
private def rowAtPart23 : Array ℕ := #[0xecab9202612, 0x10185b9203989, 0x1342d39203c09, 0x1bf2a39209609, 0x206b9600612, 0x908b9601292, 0xd61b9601b12, 0x6f3b39602589, 0x40ab9a01292, 0x87c39a01512, 0x13aeb9a00f93, 0x4c48b9a00514, 0x6ba939a01b09, 0x1eec439a09489, 0x26d39e00a92, 0x84ab9e01992, 0xa18b9e00f93, 0xbc039e01692, 0x259e39e00f89, 0x5631b9e01409, 0x1d5b0b9e07d09, 0xb5cb9b9e0098a, 0x403a200b1b, 0x35e3a201212, 0x639ba201892, 0x6daba201992, 0xf9d3a202112, 0x12f0ba202113, 0x64853a202909, 0xc83aba203209, 0xd7563a202a09, 0x433a60169b, 0x25aba600a92, 0x8f8ba602012, 0x953ba601b92, 0x60f33a601a09, 0x1285e3a606389, 0x1824d3a607409, 0x49baa00d9b, 0x9293aa01113, 0xb913aa01c92, 0xa8eabaa02109, 0xe2533aa05c09, 0x438b1baa0080a, 0x3b3ae00b1b, 0x5bdbae01892, 0x7b23ae02312, 0xc0ebae02592, 0x42593ae00f09, 0x184efbae08289, 0x3b200b2d, 0x2bb200c24, 0x71bb200a9b, 0x7ae3b202292, 0x10363b202112, 0x3500bb201209, 0x3a55bb200514, 0xcb8b3b202d89, 0x160213b208f09, 0x1815dbb206009, 0x4d3b600625, 0x67bb60169b, 0x79fbb600f92, 0x8603b601b12]
private def rowAtPart24 : Array ℕ := #[0xe643b601b92, 0x19f083b60a889, 0x20e78bb609e09, 0x6953ba01892, 0xa11bba01b92, 0x4c13bba00f09, 0x649abba01409, 0x17cc83ba05789, 0x1b8c9bba06909, 0x603be00a9b, 0x74bbe00a9c, 0x67fbbe02292, 0xdb7bbe02112, 0xf7abbe01a12, 0x315c3be00514, 0x267213be08909, 0x3c2009ad, 0x753c20129b, 0x57c3c200493, 0x6633c200f92, 0x7f5bc20061d, 0x50bc60141b, 0x743c60111b, 0x1ea3c600f12, 0x3b83c600b12, 0x5f9bc600f92, 0xb693c601b12, 0x44633c600b0a, 0x659fbc601989, 0x132e83c603c89, 0x343ca0081b, 0x317bca00792, 0x7d73ca01692, 0x3ce83ca01289, 0x14ab53ca06f09, 0x7103ce00c12, 0xacfbce01b92, 0x70613ce01a09, 0xc2313ce03089, 0x1bc713ce05789, 0x3bd200824, 0x60bd20151b, 0x75bd20099c, 0x2ef3d200d92, 0xac13d202112, 0x3d3d600a9b, 0x40bd600c1b, 0x7ebbd600b12, 0x8163d601412, 0x9d9bd601a12, 0xcf7bd601892, 0x11623d602312, 0x245fa3d607289, 0x3da007ad, 0x3ea3da00f92, 0x75fbda00f12, 0x53c5bda01689, 0xc913bda03c89, 0x203d83da0ad09, 0x380bde00f92, 0x3f43de01b92, 0x8383de01212, 0x9d1bde02312, 0xf623de02592]
private def rowAtPart25 : Array ℕ := #[0xb3e93de03c89, 0x20f61bde06689, 0x23126bde07d09, 0x9b53e201213, 0x13c1be201993, 0x8bcfe3e200a8a, 0x3be600aa4, 0x2adbe600f92, 0x8f7be600d92, 0x1e0f63e605d89, 0x2c08d3e606f0a, 0x2cbea00d9b, 0x60a3ea01692, 0x6edbea03012, 0x90fbea01512, 0x1553f3ea06689, 0x196f7bea05d89, 0xf65143ea0078b, 0x333ee00c1b, 0x98bee0111b, 0xbbbee00f1c, 0x5503ee00613, 0x8c5bee00d93, 0xd7d3ee01b92, 0x16e8bee01213, 0x20af3ee00d89, 0x47f6bee00793, 0x901fbee02289, 0x1b28abee05489, 0x38c3f200793, 0x55fbf200f92, 0xc503f201412, 0x20bf60111b, 0x5fe3f601292, 0x7f2bf602d92, 0xade3f600f12, 0x8d583f600993, 0x9e7d3f604089, 0xe0f63f603c09, 0x1c99dbf609989, 0x413bfa01212, 0x47cbfa0051d, 0x6553fa01b12, 0x79aebfa02909, 0xdd643fa05a09, 0x11fdd3fa02d8a, 0x1e16abfa09089, 0xb8ae7bfa0080a, 0x34bfe00f9b, 0x9fb3fe01293, 0x8a90bfe02009, 0x11c4b3fe07389, 0x2bf40200513, 0x729c0202612, 0x7c5140202589, 0x93c740202789, 0x15b3240208d09, 0x1bee7c020468a, 0x11d5a740200b0a, 0x5ec0600f1b, 0x17cc0600a92, 0x53840600f92, 0x733c0601692, 0xbf5c0601412]
private def rowAtPart26 : Array ℕ := #[0x1274840603989, 0x52c0a0121b, 0x6fb40a01292, 0x9a5c0a02912, 0x175540a01993, 0x18eb540a05f09, 0x1a86cc0a06189, 0xddeda40a0080a, 0x396c0e00812, 0x41f40e02012, 0x91940e01692, 0xf8dcc0e03089, 0x838c1201692, 0xd55c1201b93, 0x299bc1200989, 0x1087cc1204f89, 0x16e26c1206189, 0x1d1dc41207409, 0xaaac1602612, 0x1e37c160050a, 0xca7141602789, 0x6241a0169b, 0x3a341a00c12, 0xd1cc1a02012, 0xda1c1a01b92, 0x5d1ec1a02609, 0x13bffc1a04689, 0x1b12741a06389, 0x1ebf4c1a0a509, 0x41e0082d, 0x5e0c1e00c12, 0x7f841e01292, 0xd94c1e01992, 0x598cc1e01689, 0x76e041e01c89, 0x120f7c1e04d09, 0xd30c2202912, 0x442600fa4, 0x65c2600a9b, 0xb3042602012, 0xb61e42602d89, 0x119d3c2607289, 0x42a00aad, 0x9d42a0111b, 0xbec2a0111c, 0x29742a00f12, 0x79e42a00d92, 0x874c2a01a12, 0xdc9c2a01c92, 0x57e742a00813, 0x5c642e01a12, 0xc8742e02112, 0xd8b42e02012, 0x79e3c2e00514, 0xa4c042e02609, 0x15528c2e07289, 0x197a1c2e0a589, 0x48c320081b, 0x584320081c, 0x4c643200f12, 0xa56c3201992, 0xb1743202792, 0xf9a43202592, 0x220d3c320a389]
private def rowAtPart27 : Array ℕ := #[0x39c43600f92, 0x845c3601412, 0x29a61c360690a, 0x2d43a00a9b, 0x4da43a00c12, 0x7dc43a02d12, 0x1113c3a02012, 0x61cb43a02109, 0x1060543a03a89, 0x1ae2843a07289, 0x3743e0099b, 0x41cc3e00b12, 0x74c43e01412, 0xddf43e01692, 0x124143e02012, 0x660b43e01889, 0x1b45cc3e08309, 0x1cbd2c3e07289, 0x44c4200f1b, 0xcfbc4202012, 0x396ac4200f89, 0x8a2244200813, 0x1c4600c24, 0x5944600a9c, 0x4f844602292, 0x69fc4600d92, 0x8fc4a0121b, 0x4f444a01292, 0xd94c4a02792, 0x538344a01509, 0xf9b1c4a0278a, 0x11aee44a05f09, 0x16d0b44a05709, 0x1cb56c4a06989, 0x5144e00f1b, 0x62c4e0121b, 0xd9c4e0079c, 0x5ccc4e01992, 0xb83c4e02912, 0x1006c4e02113, 0x5da0c4e01689, 0xb63544e02a09, 0x130c520051c, 0x23ac5200c12, 0x6a545201112, 0xacd45201413, 0xcebc5202612, 0x69b2c5201509, 0x113ca45204989, 0x1777fc5207e09, 0x198bc4520408a, 0x494560189b, 0x34ec5600f12, 0x45fc5601412, 0xa3d45602b92, 0xa5245600f92, 0xc7945601512, 0x13b5c5601b12, 0x2790c5600d89, 0xae7745602289, 0xdb6ec5604209, 0x23b58c5609809, 0x3ec5a0081b, 0x622c5a00d92]
private def rowAtPart28 : Array ℕ := #[0x8cd45a02792, 0xf33bc5a03009, 0x45e00b2d, 0x3dc5e00d9b, 0x4e45e00f1b, 0x6dbc5e01112, 0x9e145e01412, 0xb11c5e01c92, 0xc69b45e03509, 0x1593cc5e04d09, 0x47c620151b, 0x5dc620141b, 0x9a8c6201992, 0xe9c46202292, 0x16937c6205a09, 0x2d6d14620728a, 0x6a46600f1b, 0x64ac6600f12, 0x6c946600a93, 0x1948c6600a89, 0x1679a46606c09, 0x1c18946605889, 0x3c6a009a4, 0x3546a01b9b, 0x8ee46a01293, 0xbf046a00993, 0x15c3646a05309, 0x55c46e01c92, 0xc90c6e01512, 0x4ccbc6e01289, 0x1a0fac6e06f09, 0x24b1246e07389, 0x544720121b, 0x58cc7200d92, 0x70847200f12, 0x887c7200f13, 0xd5fdc7205709, 0x7747600b1b, 0x64147601212, 0xb8fc7601892, 0xe0647601893, 0x2c3d47600c09, 0x114e4c7607089, 0x1f3c5c7609609, 0x36c7a00c1b, 0x57a47a02612, 0x6b3c7a00b12, 0x855c7a01a12, 0x9a1047a02289, 0xda361c7a00b0a, 0x35c7e0081b, 0x94c7e0141b, 0x541c7e00d92, 0x79847e00c13, 0xb8847e02592, 0xd064c7e03009, 0x192b2c7e0a389, 0x1f66847e0a889, 0x348200c24, 0x6c8200b24, 0x5c4820079c, 0x433c8201212, 0x655c8201c92, 0xa67948203809]
private def rowAtPart29 : Array ℕ := #[0xc81348200793, 0x5c948600d92, 0x67f48601512, 0x235a648607e09, 0x87dc8a02d12, 0xb5948a01513, 0xe4d48a02112, 0x223548a00a89, 0x1030ac8a05709, 0x22e2b48a09489, 0x31c8e0081b, 0x34448e00f12, 0x61fc8e00993, 0x16d148e00989, 0xd91f48e03209, 0x1632e48e05889, 0x2724920051c, 0x423c9200f92, 0x5b649201692, 0x78449202012, 0x891c9201512, 0x978c9200a93, 0xd61c9202912, 0x55b849202309, 0xb96dc9203189, 0x2fc9600a9b, 0x2e4c9600f92, 0x57349600f12, 0x62e49600b12, 0x6ca49601212, 0x949f49603c89, 0x39c9a00d9b, 0xe8c9a0081c, 0x8e849a01292, 0xf2dc9a01992, 0x277a49a00809, 0x6415c9a01689, 0x142f6c9a04d09, 0x1f6fb49a07389, 0x5c49e0111b, 0x66c9e00f9b, 0x3c9c9e00b12, 0xed47c9e03509, 0x37ca200c1b, 0xa64a20111b, 0x302ca201512, 0x5524a200b12, 0x620ca200793, 0x785ca202112, 0x47704a201209, 0xb1034a202309, 0x151544a208909, 0x17290ca203a8a, 0x46f004a20048b, 0x1654a600b12, 0x5e84a601292, 0x41e9ca601409, 0xc8d04a604389, 0xf5c7ca603089, 0x249f6ca608b89, 0x8b051ca60098a, 0xe3c9bca60080b, 0x44aa00c24, 0x3b4aa0151b]
private def rowAtPart30 : Array ℕ := #[0x57ecaa01212, 0xa284aa01892, 0xc11caa02292, 0xd9dcaa02312, 0x574ecaa00494, 0xa401caa02909, 0x2cae00b24, 0x10cae004a5, 0x454ae0189b, 0x4c4ae0199b, 0x4f24ae00992, 0x95ccae02a12, 0xc26cae02792, 0x169c4ae01b13, 0x2b21cae00a89, 0x52624ae00793, 0x1469e4ae05709, 0x24b200fa4, 0x36cb200a9b, 0x53ecb200812, 0x5dfcb200c12, 0x6064b202012, 0x8d04b201a12, 0x2b0a5cb206c8a, 0x444b600d9b, 0x854b60151b, 0x6104b600d92, 0x8ebcb602312, 0x208d9cb606689, 0x2526ecb607389, 0x16b4ba00b1c, 0x4b1cba00b12, 0x91c4ba01692, 0xc98cba02012, 0x2e1b4ba00a89, 0x32044ba01109, 0x15d24cba05709, 0x24d9e4ba07409, 0x4cbe00c24, 0x3c4be00f1b, 0x6244be01212, 0x8694be00b13, 0xc7fcbe01992, 0xf2a4be00c13, 0x70eb4be0120a, 0xb74d4be02909, 0xf34ecbe03809, 0x1de84cbe0a089, 0x65cc20141b, 0x398cc200d92, 0x486cc200993, 0x909cc201412, 0xe634c201b12, 0xfdc4c202292, 0x8e95cc203009, 0x1b9b64c206e09, 0x344c601b1b, 0x61cc60121b, 0x842cc600d92, 0x1f597cc606189, 0x23921cc608789, 0x366cca00d92, 0x3ebcca00a92, 0x6d0cca00992]
private def rowAtPart31 : Array ℕ := #[0x77d4ca0079c, 0x129b74ca04709, 0xbcce003a5, 0x8e4ce0141b, 0x64c4ce00f92, 0x86ccce01412, 0x927cce03092, 0x1af004ce0440a, 0x1c72c4ce05889, 0x37acd200b12, 0x99a4d201b92, 0x10dd4d201293, 0x5f114d201989, 0x147b8cd206e09, 0x244d600b1b, 0x82cd60121c, 0xda4d60049c, 0x384cd601892, 0x10fd4d601b92, 0x9df84d602789, 0x198c0cd604f89, 0x42efdcd60078a, 0x2e4da0081b, 0x4dcda01a1b, 0x3534da00613, 0x3dbcda00c12, 0x61d4da01412, 0x8abcda02612, 0xefccda02112, 0x121acda01b12, 0x1a44a4da08d09, 0x5a4de00b1b, 0x4cccde00793, 0x7454de00f92, 0x81bcde02292, 0x8d1cde00f93, 0xc2b4de01693, 0x11e24de00789, 0x545b4de01c89, 0x104c3cde03c09, 0x16a554de04689, 0x6f4e200d9b, 0x67e4e202d12, 0x50c94e202109, 0x68ce60141b, 0x76f4e601212, 0xb354e601c92, 0x10544e602292, 0x8fb04e603a89, 0x193b6ce605a09, 0x4ea009ad, 0x994ea0129b, 0x96dcea01b92, 0x9c34ea00d92, 0xa7b4ea01b12, 0x2096cea01993, 0xad5acea01b8a, 0x594ee00d9b, 0x58ecee01212, 0x69c4ee01a12, 0xec41cee03f09, 0x1b3accee06c89, 0x6134f201212, 0xb3acf201892]
private def rowAtPart32 : Array ℕ := #[0x31cf600f1b, 0x253cf600d92, 0x6f2cf600b13, 0xa534f601992, 0xbcd4f602912, 0x29c8cf600494, 0xdf12cf602b89, 0x18b4c4f60a089, 0x324fa0079b, 0x55fcfa00b12, 0x8884fa01b92, 0x9c6cfa01412, 0xac9cfa02592, 0x3b5d4fa00f09, 0xa1074fa03089, 0x1ca334fa0ba09, 0x22b5a4fa07f89, 0x3ecfe00c1b, 0x84cfe00f9c, 0x46dcfe01412, 0x4f64fe01c92, 0x569cfe00a92, 0x737cfe00f13, 0x4b584fe01109, 0x9575cfe00993, 0xb0a74fe02289, 0xc9e34fe00813, 0x199a9cfe07b09, 0x25d020099b, 0x4650200d9b, 0x97dd0201692, 0xd4cd0201b92, 0x97eed0202609, 0x28a7a5020668a, 0x798d0602b92, 0x7bf50601b12, 0x8a9d0601212, 0x823bd0601989, 0x15dbc50604e09, 0x21777d0607f89, 0xf75c1d0600a8a, 0x1dd0a00f9b, 0x4450a0141b, 0x63d0a00d9b, 0x2c850a00a92, 0xd7950a01692, 0x150550a02013, 0x4e51d0a02009, 0xd343d0a04709, 0x1080d50a03f09, 0x1797250a06489, 0x1e6ee50a06c89, 0x410d0e00c12, 0x5b850e01412, 0x4abfd0e00c0a, 0x8d38d0e03989, 0x11ef350e04209, 0x225d550e0a509, 0x6e51200c1b, 0x85d1200c1c, 0xa9251201c93, 0xcc1fd1205309, 0x3bd1600b1b, 0x6cd160141b]
private def rowAtPart33 : Array ℕ := #[0x93d160129b, 0xd5d1600c1c, 0x70051603092, 0x80dd1600f92, 0xf6151601b12, 0x10f451602292, 0x2564d1600789, 0x10b06d1606c89, 0x2add1a00992, 0x1b95e51a0060a, 0x6b51e00d9b, 0x1aa51e00792, 0x438d1e01692, 0x51fd1e00a92, 0x9a2d1e01a13, 0x110151e02313, 0x127add1e04409, 0xc25220061c, 0x282d2200992, 0x4ab52200d92, 0x95fd2201212, 0xe21d2201c92, 0x5444d2201989, 0x1c7bbd220b909, 0x273f552207a09, 0x1d2600aa4, 0x44cd2601112, 0x85c52602612, 0xa03d2601892, 0xb06d2601992, 0x3553d2600d89, 0x127c1d2604209, 0x227df5260570a, 0xe35d2a02312, 0x1168d2a01693, 0x2ad2e0111b, 0x54d2e0151b, 0x833d2e00f92, 0xa64d2e02d92, 0xd29d1d2e00c0a, 0xa85320099c, 0x18f53200b12, 0x96153200493, 0xe07053204389, 0xfe962d320080b, 0x5cf53602d12, 0x7c3d3601513, 0xda153600f13, 0xf1b53601c92, 0x7156d3601689, 0x69d3a00f9b, 0x44b653a01289, 0xeecdd3a03909, 0x1e8b2d3a05f09, 0x24e4453a08789, 0x7253e0151b, 0x73f953e02309, 0xfadfd3e03189, 0x1aebdd3e09089, 0x78d4200d9b, 0x6d454201293, 0x8c8d4201b12, 0xa7054201c92, 0x5eced4202009]
private def rowAtPart34 : Array ℕ := #[0x13fa454203f09, 0x4054600f1b, 0x1c154600992, 0xc2554602012, 0xd55d4601992, 0xf00d4601213, 0x1a799d4606989, 0x2d4a00824, 0x46d4a00d9b, 0x6654a00c1c, 0x129ad4a01992, 0x147f54a01893, 0xbb6054a03f09, 0x17af954a05489, 0x18bdbd4a04d09, 0x1c92d54a05a09, 0x3d4e00f24, 0x2dd4e00d9b, 0x34d4e00a9b, 0x5bd4e0099b, 0x88d4e00b1c, 0x336d4e0049d, 0xc09d4e01992, 0xd4354e01893, 0xe9a54e01993, 0x10024d4e04d09, 0x246a454e09b09, 0x1f7d5200792, 0x4fd55201692, 0x109155202312, 0x2cbbd5200a89, 0x2f4a55200c09, 0x15d7055204409, 0x252b655207509, 0x41d5601a1b, 0x2d055600613, 0x49e55600f12, 0xd1e6d5603809, 0x2977ad5608289, 0x5655a0111b, 0x4f555a00d93, 0x7aa55a01112, 0x951d5a01692, 0x8bdbd5a02309, 0xddf8d5a03509, 0x1748355a07d09, 0x25fb955a08b89, 0x5d5e009a4, 0x1fd55e00812, 0x357d5e01a12, 0x593d5e0039d, 0x740d5e02112, 0xb60d5e01292, 0x249455e0060a, 0x4e2d6201a12, 0x73cd6200993, 0x797d6201892, 0xa99d6202112, 0x1009956203209, 0x1cd6600f1b, 0x405d6600b13, 0x5fa56601992, 0xa6156601512, 0xf31d6601c92]
private def rowAtPart35 : Array ℕ := #[0x159e56601113, 0x2736d6600c09, 0x8125d6602b89, 0xbbccd6602a09, 0x1e4f8d6607389, 0x4d56a0049c, 0x43656a00b12, 0x70ad6a01212, 0x7f8d6a01a12, 0xaf056a01b12, 0xb9fd6a01b92, 0x114bd6a02112, 0xd22dd6a02909, 0xfd5e56a00814, 0x4d6e00da4, 0x34e56e00812, 0x466d6e00b12, 0x92556e01412, 0x983d6e01a12, 0xab7d6e02a12, 0xd0e56e01b12, 0x3788d6e00f09, 0x1535256e04e09, 0x162a956e0380a, 0x2187bd6e0a109, 0x57200aad, 0x24d7200525, 0x3e57200f9b, 0x36357200f12, 0x50ad7202312, 0xbcbd7201293, 0xa3c257202009, 0x15f1757205d89, 0x3c857600992, 0x94ad7602792, 0x9e4d7601992, 0xb3f57602292, 0xc99d7601a13, 0x114a57601b13, 0x13a48d7606989, 0x2857a0099b, 0x946d7a01892, 0xe25dd7a00514, 0x3257e01a1b, 0xab57e0129b, 0x115d7e0099c, 0x226d7e00613, 0x2940d7e00a89, 0x2f1e57e00989, 0x41d8200a9b, 0x4358200f9b, 0x47258202292, 0xdf158201892, 0x358600824, 0x56d860099b, 0x695860099c, 0x4c958601b92, 0x67658600b12, 0xdcf58601993, 0x13f8dd8606009, 0x60d8a0129b, 0x546d8a00f92, 0x6103d8a00f8a, 0xfd6bd8a03209]
private def rowAtPart36 : Array ℕ := #[0x10f0458a03c89, 0x12d8e007a5, 0x3e58e0099b, 0x76bd8e00613, 0x82c58e01992, 0x281fd8e00613, 0x103a058e06989, 0x1ec47d8e08309, 0xc59200525, 0x28d920099b, 0x7f3d9200c12, 0x270ad9200394, 0x4fa5d9201289, 0x1428759208309, 0x186f4d9204d09, 0x12ec44d920098a, 0x35960052e, 0x4ed9600f1b, 0x778a59602009, 0x13ef559604f89, 0x4159a00625, 0x29359a01212, 0x67c59a01412, 0xbc4ed9a02d09, 0x15c9fd9a07509, 0x1c05559a0b609, 0x578d9e00d92, 0x9ab59e01c92, 0x19b86d9e06689, 0x3da200625, 0x49da200a9b, 0x545a20099b, 0x45f5a200a92, 0xe155a201a13, 0x15f425a206989, 0x29a06da208309, 0x3e5a600c1b, 0xb9da60111b, 0x8685a602112, 0x4fd7da601209, 0x151e9da605a09, 0xed96e5a60078a, 0x119e1e5a60080a, 0x1fadaa00f92, 0x4895aa01412, 0x6a0daa00d92, 0xcefdaa01512, 0xd909daa03089, 0x2dd2ddaa0738a, 0x25ae00da4, 0x6685ae01112, 0xcf6cdae00794, 0x254a9dae09489, 0x62fdb20079c, 0xdd4db202792, 0x15525b201b93, 0x611adb201689, 0x7fc8db202009, 0x104badb204589, 0x4db6007a5, 0x665b600f1b, 0x5835b600a92, 0x122655b606189, 0x1bae45b606989]
private def rowAtPart37 : Array ℕ := #[0x54dba00f9b, 0x5bedba01212, 0xbb15ba01992, 0xc46dba01a12, 0xee45ba01a13, 0xab79dba02909, 0x3addbe00c12, 0x5b5dbe00812, 0x84cdbe01892, 0x173adbe00613, 0x13c7ddbe0320a, 0x2105c200c12, 0x443dc200b12, 0x7c05c201212, 0x9e25c202a12, 0xc70dc202012, 0x11835c202112, 0x69d55c201889, 0x138ebdc204e09, 0x1df1a5c207f89, 0x25dc600d9b, 0x4bdc60099b, 0x51c5c601692, 0x7aadc601512, 0x9c25c601292, 0x19dd5c600809, 0xa0b0c5c60060b, 0xd06c25c60078b, 0x2fdca0111b, 0x4b2dca01b12, 0x8c95ca01212, 0x92adca00f92, 0x6a5cdca01c89, 0xeb644dca00c0a, 0x2dce00aa4, 0x8325ce01113, 0x8f2dce01b92, 0xb345ce01b12, 0x103c5ce01513, 0x187b15ce05a09, 0x3c6efdce0080a, 0x605d200c1b, 0x3dfdd200992, 0x7555d202a12, 0x9025d201112, 0xcfe5d202112, 0x11b5dd201b13, 0x41fc5d201b09, 0x53215d200813, 0xe82add204e09, 0x1b5735d206189, 0xa1dd60121b, 0x1d2ddd600809, 0xa608dd603209, 0x315da0199b, 0x3335da00992, 0x60edda02a12, 0xea15da01b13, 0xeaf5da01892, 0x3ad85da0098a, 0xbfca5da04e09, 0xeba3dda00813, 0x24ea05da09309, 0x6dde00aa5]
private def rowAtPart38 : Array ℕ := #[0x82cdde01112, 0x8a85de00c12, 0xb8d5de01c92, 0x1906bdde05c09, 0x777ff5de0080a, 0x389de200992, 0x8b15e202792, 0xbd9de202292, 0xce3de200f93, 0x7b4a5e201c89, 0xd9e2de20228a, 0x3515e600a92, 0x5c45e600992, 0x515ede601b89, 0xf78d5e604209, 0x132345e605c09, 0x17c7f5e609a89, 0x1a1a4de606389, 0x895ea0111b, 0x4655ea00b12, 0x636dea02112, 0x70fdea00f92, 0x17e0dea01c93, 0x6d14dea01889, 0x923a5ea02309, 0x1bb665ea0b409, 0x1fddf5ea0ab09, 0x21f1bdea09089, 0x7edee0141b, 0x2e05ee00792, 0x10a4dee01a13, 0xadf05ee03a89, 0x7df200c25, 0x6be5f201292, 0x386a5f200613, 0xaa5e5f202d89, 0x217f7df20548a, 0x32c5f600a92, 0x39fdf600992, 0x6a8df600f92, 0x9305f601692, 0xee75f601b93, 0x18f73df606389, 0x1993a5f606189, 0x208aadf607409, 0x61c5fa01b92, 0x9d45fa02012, 0xf2cdfa02312, 0x110c5fa01a13, 0x3f84dfa01a09, 0x89cfdfa02109, 0x825fe00c1b, 0x6425fe01b92, 0x7295fe00813, 0x59465fe01b09, 0x1a1e0dfe06009, 0x21e0200d9b, 0x91e020111c, 0x8e5e0201992, 0xb6960202312, 0x172460200809, 0xbd52e0204d09, 0x28896e0207e09, 0x6313fe020048b]
private def rowAtPart39 : Array ℕ := #[0xb664fe020080a, 0xba7bb6020078b, 0x3ee60601212, 0x61060600813, 0xed2e0602312, 0xfc39e0606689, 0xb211a6060080a, 0x6de0a00f9b, 0x68160a00f92, 0xae360a01693, 0xc3de0a01b12, 0x25a2b60a07509, 0x360e009a4, 0x690e0e02d92, 0x715e0e00d92, 0xbdf60e01412, 0xec73e0e00793, 0x1378ee0e05309, 0x17a07e0e09989, 0x7061200f9c, 0x3bf61201412, 0x7e7761200993, 0x9579e1202289, 0x1497e61204989, 0x22bbfe1206c09, 0x361600b24, 0x2d6160121b, 0x53e160189b, 0x133e1600a9c, 0x3c961600f12, 0x54a61602912, 0xb5561602a12, 0x343661600a89, 0x807961600813, 0x1886561605d89, 0x72e1a00f9b, 0x1b861a00d92, 0x795e1a02292, 0x192e61a01b93, 0x261e00aa4, 0x3a61e0081b, 0x4161e00c1b, 0x101e1e0051c, 0x374e1e00792, 0x43161e00793, 0xaeee1e02612, 0xe8d61e01412, 0xbdbf61e02589, 0x1719d61e06f09, 0x211ee61e08d09, 0x7fc62201112, 0x9afe2201113, 0x9eb62202292, 0xd3de2201b12, 0x1cee8e2205a09, 0xb442f62200b0a, 0x2ee2600b1b, 0x4e6260121b, 0x3cae2600813, 0x92362602912, 0x9d30e2602a09, 0x1474862604089, 0x38e2a0169b, 0x66e62a01292]
private def rowAtPart40 : Array ℕ := #[0x7e462a01b92, 0xa3762a01a12, 0x709062a01b09, 0x1052662a04e89, 0x18c0ce2a04e09, 0x58e2e0111b, 0x5ee2e0121b, 0xb0fe2e02912, 0xf7362e01c93, 0x86d0362e0080a, 0x563200f24, 0x5b6e3201292, 0x6eae3201112, 0x75363200c12, 0x9c663201c92, 0xb3b763201c8a, 0x21595e3206909, 0x116e746320098a, 0x463600b24, 0x1a636004a5, 0x33e3600c1b, 0x41963601c92, 0x4d9e3601112, 0x99be3601512, 0xddfe3600b13, 0x6dac63601b89, 0x19cb5e3605c09, 0x4e3a00824, 0x3d663a00d92, 0x664e3a03192, 0x6fee3a01b92, 0xfe3e3a02592, 0x115f63a02312, 0x143a663a03f09, 0x4463e01b1b, 0x7fe3e0121b, 0x79263e01212, 0x14f2fe3e07089, 0x51e420189b, 0xf4a64201992, 0x100de4201a12, 0x2c3864200d89, 0x615ce4200793, 0x12a6164204f89, 0x1f1cc64204e8a, 0x664600da4, 0xc9164601a12, 0xdcfe4602612, 0x126cf64604989, 0x16f25e4605789, 0x3664a00a9b, 0x1e364a00b12, 0x4e564a00d92, 0x7c0e4a02112, 0xba9e4a02592, 0xe6cf64a02d09, 0x7364e00d9c, 0xcb6e4e02312, 0x797ce4e03189, 0x485e5201a12, 0x56ce5200d92, 0x7fb65202312, 0xe93e5201892, 0xdd8965203189]
private def rowAtPart41 : Array ℕ := #[0x8d3e5601692, 0xb9de5602012, 0x1425e5601a13, 0xf74ae5606489, 0x63090e560050b, 0x3d65a0121b, 0x651e5a00c12, 0x72865a02912, 0x5750e5a01509, 0x89f865a01b09, 0xadd165a00813, 0x13631e5a07e09, 0x6de5e0141b, 0x9765e00f9b, 0x15a65e00a9c, 0x479e5e00a92, 0x50265e00813, 0xc3ee5e02312, 0xd0fe5e02612, 0x111f65e02292, 0xf026e5e0260a, 0x1b791e5e07509, 0x1d63fe5e06c09, 0x23c83e5e08e89, 0x2662004ae, 0x70e620111b, 0x142e6200b1c, 0x3ed66200493, 0x62966200a92, 0x67be6200d93, 0x9f866201b92, 0x1f4c66201893, 0x36c266200b09, 0x5b8ce6201209, 0x67a2e6201a09, 0x1448f66206189, 0x7c66600d9b, 0x96e6600d9c, 0x4fa66600b12, 0x96be6601a12, 0x42d466601209, 0x7b86e6601889, 0x18f3166603f0a, 0x29e6a00a9b, 0x49b66a02012, 0x8df66a01892, 0xbe4e6a02312, 0xc04b66a02609, 0x1ce1866a09b09, 0x88e66e02592, 0x1defa66e06e09, 0x2aa1d66e0060a, 0x374bb66e0078a, 0x2672009a4, 0x3ce720079b, 0x4af67201292, 0xca7e7202292, 0xa78ee7202589, 0x1d0bae7208b89, 0x1b767600812, 0x3f8e7600b12, 0x739e7601412, 0x9d0e7601292, 0xa3f67602612]
private def rowAtPart42 : Array ℕ := #[0xf97e7601a12, 0x770567603089, 0xdabae7604989, 0x130c0e7604409, 0x18e98e7604e89, 0x19e7a00d9b, 0x6ad67a01292, 0x9b2e7a02b92, 0x467be7a01109, 0x17d5767a05f09, 0x1d35d67a05c09, 0x6df2367a0060b, 0x8e9ad67a0078b, 0x7be7e00f1b, 0x1f1e7e00a92, 0x459e7e00d92, 0x620e7e01112, 0xe2067e02613, 0xf4d367e06389, 0x21821e7e06989, 0x24d4667e07289, 0x30968200812, 0x59468200f92, 0x5bb6820061c, 0x7b2e8201692, 0xb2868201b92, 0x8d8be820168a, 0xd29368203089, 0x133ba68207d09, 0x4868600f9b, 0x1116e8601992, 0x15c3e8601a13, 0x14d7be8604f89, 0x172a168609689, 0x193dde8608789, 0x21edae8606989, 0x2e8a009a4, 0x568a00da4, 0x3768a00b1b, 0x3b1e8a00812, 0x47b68a00813, 0x4eb68a00b12, 0x55ee8a01892, 0xaa268a01a12, 0xbafe8a02612, 0x1119e8a00d93, 0x3e1168a00f09, 0x2367a68a08d09, 0x10c68e00f1c, 0x1cce8e00a92, 0x3eee8e00b12, 0x8b7e8e01692, 0x119ce8e01c92, 0x619968e01889, 0x82d5e8e02309, 0x1e9200b24, 0x2f6920189b, 0x105e920081c, 0x223e9200f12, 0x36269200992, 0xcc0e9201b12, 0xf7869201b13, 0x719469201989, 0x1cba0e920048b]
private def rowAtPart43 : Array ℕ := #[0x3ee9600d9b, 0x46f69601992, 0xbe669601b92, 0xc4169602113, 0x8b55e9602a09, 0xfac669603809, 0x1c203e9605789, 0x769a00c24, 0x4c669a00f92, 0x51369a01b12, 0x5ad69a00b12, 0x97de9a01212, 0xfaae9a01b92, 0x26aab69a0618a, 0x4d69e0121b, 0x1bce9e00812, 0x90669e02912, 0xbbb69e02012, 0xdb2969e00813, 0x11abc69e04689, 0x1939869e04e89, 0x1f929e9e07409, 0x20d2a69e07509, 0x1edeea200989, 0x6171ea200613, 0x7e63ea200793, 0x95f3ea200813, 0x159a36a207409, 0x6ff6a600d92, 0x8ddea600f12, 0x34786a600613, 0x440e6a600793, 0x1652cea604589, 0x1774dea605d89, 0xdeeaa0031d, 0x25feaa00992, 0x77eeaa0061c, 0x927eaa01b12, 0x2d3c6aa00b09, 0x1b634eaa09309, 0x2906ae01412, 0x60ceae00f92, 0x74feae01512, 0xafc6ae02012, 0x10f5eae02312, 0x6645eae02289, 0xc9fb6ae0200a, 0x136c16ae03c89, 0x636b200f1b, 0x6d06b201512, 0xab96b202292, 0xc52eb201992, 0x3b99eb200d89, 0x2beb60099b, 0x5a66b601292, 0x834eb602b92, 0xe70eb602612, 0x1343c6b604989, 0x16905eb60390a, 0x1a3aceb607e09, 0x23070eb608b89, 0x5d0806b60060b, 0x3b6ba0099b, 0x7a4eba01292]
private def rowAtPart44 : Array ℕ := #[0x972eba01993, 0xb1a6ba02b92, 0x1ea65eba08289, 0x4aebe0099b, 0x96eebe02312, 0x9a36be01292, 0xec76be02592, 0x1d72febe06909, 0x20a9eebe07809, 0xa476c202d12, 0xdbcec201513, 0x332f6c201509, 0x13735ec205d89, 0x26061ec208789, 0x6eec60151b, 0x2a5ec601292, 0x9a16c601112, 0x17bfa6c607f89, 0x19d36ec606e09, 0x46ca00aa4, 0xa66ca0129b, 0x1deeca0051c, 0xa716ca01112, 0xaf56ca01512, 0x105f6ca02112, 0x2c0b6ca00f09, 0xebba06ca00b0a, 0x21fece00992, 0x73cece03812, 0x8b2ece0079c, 0xeb3ece02012, 0x28796ce00b09, 0x7d136ce01889, 0xefe46ce06189, 0x213596ce07a09, 0xafad1ece0060b, 0x3ed200b24, 0x356d20079c, 0x50ed200f9b, 0x3aaed201c92, 0x78d6d200a92, 0xfe37ed203a89, 0x12ecb6d207b09, 0x171446d205c09, 0x1c3616d208789, 0x3dfb16d20050b, 0x512ed600a92, 0x4ea7ed600f89, 0x8ed16d602009, 0x123676d604589, 0x16db26d609489, 0x36da00f24, 0x64eda00b1b, 0x7a6da00b1c, 0x4a96da00c12, 0x9db6da00f93, 0xac56da01992, 0xbddeda01893, 0x5e47eda01c89, 0xe52e6da04d09, 0xb17be6da0098a, 0x296de0081b, 0x6a46de01213, 0xd68ede02112]
private def rowAtPart45 : Array ℕ := #[0xe926de01b92, 0x1032ede01b12, 0x83ee20079c, 0x8efee202612, 0xc036e201212, 0xd206e202592, 0xd996e201a12, 0xe59ee202312, 0x106f26e203c89, 0x141bfee206c09, 0x946ee601c92, 0x11afcee604389, 0x739e4ee60078a, 0x2b2eea00c12, 0x5b4eea00f93, 0xd136ea01413, 0x30b7eea01409, 0xb5a9eea03089, 0xea736ea04689, 0x66c0feea0098a, 0x7b6ee0111c, 0x8e3eee02112, 0xeeb6ee01c92, 0x38e0eee00813, 0x6f9eeee02d89, 0x224ce6ee07e09, 0x386f20141b, 0x926f200f1b, 0x24c6f200a92, 0x8caef202292, 0xb216f201692, 0x115d6f202013, 0xae85ef204709, 0x38ef600525, 0x4ebef600c12, 0x7caef602312, 0x9e26f601b12, 0x12716f601b92, 0x58d6ef601409, 0x7dfc6f602609, 0xaaf3ef603989, 0x10ea96f604389, 0xbb5feef60098a, 0x1336fa00992, 0x160efa00c1c, 0x8766fa01212, 0xa43efa01213, 0x12f96fa01893, 0x3bda6fa00c09, 0x12c53efa07a09, 0x1769eefa07089, 0x26fe00824, 0x566fe0051c, 0x7206fe00d92, 0x8e8efe01a12, 0x9b76fe01692, 0xcfdefe01b92, 0xfc26fe01b93, 0x809eefe01989, 0xa3cfefe01a0a, 0x107856fe05889, 0x39f020111b, 0x3d5f0200a93, 0x61770200f12]
private def rowAtPart46 : Array ℕ := #[0x1186770204089, 0x1aa21f020ad09, 0x9ef060129c, 0x62170600513, 0x89e70602012, 0x4cf0a0081b, 0x50c70a00f12, 0x9edf0a01892, 0x14eec70a04209, 0x202ca70a09a89, 0x3bf0e0121b, 0x2e670e00813, 0x193b0f0e04f89, 0x1c0a870e09689, 0x371200da4, 0x259f1200812, 0xd7271201292, 0xfdf71202012, 0x108071201b92, 0x4f7cf1201409, 0x70b971202609, 0x21127f1207e09, 0x19ff1600992, 0x520f160061c, 0x6a6f160079c, 0x6e371601692, 0x924f1601c92, 0xde371601213, 0x1965371607a09, 0x1771a00525, 0x5071a0079b, 0x5dff1a02d92, 0x82171a01512, 0x8a9f1a00a93, 0xa9f71a01412, 0x10b771a02292, 0x261fe71a07809, 0x4f1e00aa4, 0x2bf1e00b1b, 0x24df1e01212, 0x44271e01892, 0xe2871e01113, 0x3139f1e00f09, 0xa87c71e02d09, 0x68629f1e0080a, 0x27f220081b, 0x38bf2200a92, 0x3d8f2201112, 0x77172200f92, 0x8f5f2201892, 0x4134f2200a8a, 0x1089ff2204209, 0x1be7272206389, 0x2ce72600992, 0x4b172600812, 0x6e4f2602792, 0xbe5f2601692, 0xcc272602912, 0xef2a00625, 0x3172a0099b, 0x5bf2a00d9b, 0x3adf2a00b12, 0x67b72a01992, 0x11e972a02113]
private def rowAtPart47 : Array ℕ := #[0x5b4d72a01889, 0x1866df2a08309, 0xc4f2e0121b, 0x3a9f2e01992, 0x570f2e00c12, 0x367ef2e01289, 0xbd6572e03909, 0x117d2972e0080a, 0x20c73200992, 0x77673200f93, 0x89ff3201412, 0x1064f3201692, 0x178df3201293, 0x13296f3204689, 0x17f49f3203c8a, 0x1e2ff7320a209, 0x20052f3207a09, 0x1c97360061c, 0x760f3600f12, 0x931073603189, 0xf0e873603989, 0x6af3a0151b, 0x342f3a00b12, 0x456f3a0061c, 0x97ef3a01512, 0xbc073a01213, 0xd6473a02112, 0x2bc8f3a01209, 0x50ee73a01889, 0x6eff3e00a92, 0xc1773e02a12, 0x497373e01289, 0x6aaff3e02b89, 0xff45f3e03909, 0x6b774201512, 0xa9cf4201b12, 0xe3ff4202592, 0x18877f4205789, 0x1f7e874207809, 0x2374600a9b, 0x4d74600b1b, 0x16ff460039d, 0x495f4600b12, 0x5b3f4601a12, 0x63c74600f92, 0x781f4601892, 0xa1074602312, 0xc7874601b92, 0xf7a74601113, 0x12d474602112, 0x5af4a0169b, 0x3eff4a01512, 0x85a74a02592, 0xc9e74a01b92, 0x832af4a01a09, 0x12764f4a07809, 0x3b774e00613, 0x6d574e01412, 0x9b0f4e02612, 0x7da474e0140a, 0xc7ef74e02789, 0x1029674e04089, 0x1a8c4f4e08e89, 0x1d5bc74e08d09]
private def rowAtPart48 : Array ℕ := #[0x4875200b1b, 0x8075200f1c, 0x4d4f5200812, 0x5d575200f92, 0x705f5201892, 0xd5df5201412, 0x119d75202112, 0x10cb3f5203509, 0x1a532f520ab09, 0x3b7560079b, 0x60275601512, 0xcbff5602592, 0x2eea75600b09, 0x11caef5602d0a, 0x15f27f5605789, 0x1c2dd75607809, 0x2905375607f89, 0x2f5a007a4, 0x37df5a00f12, 0x95b75a00793, 0x1694575a06c89, 0xcb475e02792, 0x4e1ff5e01509, 0x9b8575e00813, 0xc94b75e02d09, 0x1db0175e05d89, 0x3f6200fa4, 0x2f7f6200a92, 0xb16f6201113, 0x295176201109, 0x111f8f6205c09, 0x175ae76206389, 0x1e71376207409, 0x51c357620080a, 0x4766009a4, 0x4cf660169b, 0x737660151b, 0x482f6602312, 0x71176602592, 0x8b376601292, 0xa8df6601293, 0xaad76601b92, 0x973cf6600614, 0x25ac3f6605f0a, 0x61f6a00f9b, 0x2e576a00a92, 0x10fa76a02012, 0x4369f6a01109, 0xa71f76a04409, 0x16e8a76a07b09, 0x1f570f6a09689, 0x449f6e00d92, 0x72576e03192, 0xa2776e01513, 0x1e9b76e00a89, 0xe60676e05d89, 0x20510f6e06489, 0x32f720099b, 0x17877200812, 0xccaf7201692, 0x10fb77201c92, 0x905777202b89, 0x15580f7204e89, 0x677600aa4]
private def rowAtPart49 : Array ℕ := #[0x3977600b1b, 0x4a077600f92, 0x591f7601892, 0xdf877602112, 0x405f77600f09, 0xcf3e77603189, 0x163d477609089, 0x8a5277760050b, 0x5f77a00d9b, 0x78f7a00f1b, 0x8277a00a9c, 0x5a6f7a00d92, 0x111b77a01c92, 0xdb5077a03a89, 0xfc8cf7a03f09, 0x49f7e0111b, 0x49877e01512, 0x742f7e01b12, 0x12bb77e02293, 0x23e077e00b09, 0x9350f7e02109, 0x202def7e08909, 0x7778200f1b, 0x2c2f820061c, 0x34278200992, 0x394f820079c, 0x8d878201c92, 0x1ef8600a9b, 0x2f6f8600812, 0x351f8600c12, 0xc78f860049d, 0xd1878600513, 0xdfbf8601c92, 0x1ac7f8601513, 0x4919f8601109, 0x8e2178602609, 0x179ce78604989, 0x5d78a00a9b, 0x1b478a00c12, 0x514f8a01112, 0x59d78a02b92, 0xa46f8a02012, 0xbd5f8a01892, 0x1f828f8a04f8a, 0x16f8e00c1b, 0x2f78e00b1b, 0x4478e0111b, 0x499f8e01892, 0x732f8e00f12, 0xb8a78e02112, 0xbd1f8e02612, 0xb00bf8e03509, 0x14b62f8e04089, 0x57886f8e0078a, 0x7bf920151b, 0x624f9201b12, 0x83ff9202592, 0x1a8ae79207f89, 0x1cdd3f9206e09, 0x6fd79601a12, 0x78979601292, 0xf2a79602112, 0x3d6079600f89, 0x3f0d79600613]
private def rowAtPart50 : Array ℕ := #[0xbe6979602d89, 0x16880f9606009, 0x1ed72f960a589, 0x3879a00a9b, 0x1dc79a00792, 0x36b79a00f92, 0x670f9a00f12, 0x7d5f9a01412, 0x9d83f9a03509, 0x47f9e0079b, 0x58979e01292, 0x663f9e00a92, 0x6c179e00c12, 0xef4f9e02292, 0x5d5679e01509, 0x13c3779e05f09, 0x3471ff9e0050b, 0x2fa201124, 0x3be7a200d92, 0x7a77a203512, 0x7eefa200f12, 0xb69fa201b92, 0x3ce47a200793, 0x16fb07a205489, 0x1c5697a206c09, 0x6307a601112, 0x8befa601c92, 0x5a8efa601509, 0xb5fefa602b89, 0xc0207a602589, 0x7bb7aa02912, 0x882faa01692, 0xc3e7aa00d93, 0x1f8ec7aa07089, 0x4b7ae00c1b, 0xe017ae02292, 0xf1e7ae01892, 0x91b4fae01c89, 0x15314fae05489, 0x1c862fae08909, 0x207b200b1b, 0x897b20129b, 0x325fb201892, 0x5fdfb201412, 0x9c3fb200f13, 0xd867b202112, 0xe4dfb201b12, 0x24627b200f09, 0xca35fb200993, 0x50fb600b1b, 0x68cfb600813, 0x7d97b601892, 0x8a47b601992, 0x912fb601a12, 0x13affb602112, 0x8a7ba00f1b, 0xa7fba00f1c, 0x6d97ba01112, 0x7a0fba00f92, 0x80f3fba02289, 0xa2307ba04209, 0x1b7be00b1b, 0x2367be00f92, 0x42afbe00f12]
private def rowAtPart51 : Array ℕ := #[0x511fbe01412, 0x1189fbe01513, 0x34ddfbe00a89, 0xab19fbe00993, 0xbfdafbe04089, 0x20c37fbe08289, 0x417c20061c, 0x599fc200992, 0x17087c201b93, 0x83967c200a93, 0xb08dfc202789, 0x11ffe7c207509, 0x181257c205889, 0x5bffc600c13, 0xab67c602d92, 0xa529fc602789, 0x15ee57c608e89, 0x7e5c6fc60080a, 0x867ca0129c, 0x74afca02012, 0x8907ca00d93, 0x1c2f1fca06489, 0x2836e7ca07d09, 0x468fce00992, 0x5597ce00993, 0xdf2fce02612, 0x1dcb37ce0c189, 0x24c23fce08309, 0x26fd200f9b, 0x5b7d20121b, 0x81f7d201212, 0xddd7d202012, 0x82fdfd202789, 0xf079fd203c09, 0x132f2fd20308a, 0x25502fd207409, 0x4407d602112, 0xd77fd601c92, 0x10567d601c93, 0x74be7d601b09, 0x9cbf7d602589, 0x85a07da02d09, 0x14d0b7da05309, 0x1d1fd7da0498a, 0x235b2fda09689, 0x55fde0081b, 0x18dfde00d9c, 0x5a47de00f12, 0x8b0fde01512, 0xb18fde01892, 0xb5afde01412, 0x437e7de00d89, 0x60d1fde02789, 0x1fe200da4, 0x3fe2009a4, 0x837e20129b, 0x15c7e200812, 0x56bfe201112, 0x7c8fe201292, 0x7a937e201b89, 0x87517e200614, 0x8842fe201b09, 0xaf837e200794, 0x327e60141b]
private def rowAtPart52 : Array ℕ := #[0x7ddfe602292, 0xf897e602013, 0xde9ffe60050a, 0x437ea0081c, 0x7e7fea01992, 0x11d86fea07409, 0x18cf77ea05889, 0x64fee00625, 0x2617ee00b12, 0x3fafee01212, 0x75b7ee01892, 0xaf3fee01b12, 0xb40fee01b92, 0x314d7ee0080a, 0x156907ee04389, 0x4acff201412, 0x6a17f202612, 0xa16ff201a12, 0x37f6007a4, 0x5a7f60151b, 0x2c27f600b12, 0x503ff601212, 0xae17f602312, 0xb54ff602112, 0x4b65ff601989, 0xd057ff60210a, 0x27fa00b24, 0x337fa00f9b, 0x3dffa0189b, 0x75ffa0141b, 0x2cc7fa00f12, 0x10ad7fa01b12, 0x26977fa00a89, 0x16ce97fa04709, 0x224ddffa06c09, 0x3e07fe00812, 0x4577fe00c12, 0x5b1ffe02792, 0x111fffe00513, 0xea707fe03a89]
private def rowAt (i : ℕ) : ℕ :=
  let n := i/64
  ((if n<26 then (if n<13 then (if n<6 then (if n<3 then (if n<1 then rowAtPart0 else (if n<2 then rowAtPart1 else rowAtPart2)) else (if n<4 then rowAtPart3 else (if n<5 then rowAtPart4 else rowAtPart5))) else (if n<9 then (if n<7 then rowAtPart6 else (if n<8 then rowAtPart7 else rowAtPart8)) else (if n<11 then (if n<10 then rowAtPart9 else rowAtPart10) else (if n<12 then rowAtPart11 else rowAtPart12)))) else (if n<19 then (if n<16 then (if n<14 then rowAtPart13 else (if n<15 then rowAtPart14 else rowAtPart15)) else (if n<17 then rowAtPart16 else (if n<18 then rowAtPart17 else rowAtPart18))) else (if n<22 then (if n<20 then rowAtPart19 else (if n<21 then rowAtPart20 else rowAtPart21)) else (if n<24 then (if n<23 then rowAtPart22 else rowAtPart23) else (if n<25 then rowAtPart24 else rowAtPart25))))) else (if n<39 then (if n<32 then (if n<29 then (if n<27 then rowAtPart26 else (if n<28 then rowAtPart27 else rowAtPart28)) else (if n<30 then rowAtPart29 else (if n<31 then rowAtPart30 else rowAtPart31))) else (if n<35 then (if n<33 then rowAtPart32 else (if n<34 then rowAtPart33 else rowAtPart34)) else (if n<37 then (if n<36 then rowAtPart35 else rowAtPart36) else (if n<38 then rowAtPart37 else rowAtPart38)))) else (if n<46 then (if n<42 then (if n<40 then rowAtPart39 else (if n<41 then rowAtPart40 else rowAtPart41)) else (if n<44 then (if n<43 then rowAtPart42 else rowAtPart43) else (if n<45 then rowAtPart44 else rowAtPart45))) else (if n<49 then (if n<47 then rowAtPart46 else (if n<48 then rowAtPart47 else rowAtPart48)) else (if n<51 then (if n<50 then rowAtPart49 else rowAtPart50) else (if n<52 then rowAtPart51 else rowAtPart52)))))))[i%64]?.getD 0
private def offsetWordPart0 : Array ℕ := #[0x130013000d000d0008000800000000, 0x29002900220022001a001a00180018, 0x480048003f003f00360036002e002e, 0x690069006100610058005800500050, 0x830083007f007f00740074006f006f, 0x9d009d00960096008f008f00890089, 0xb000b000ab00ab00aa00aa00a500a5, 0xc300c300be00be00ba00ba00b800b8, 0xdb00db00d500d500ce00ce00ca00ca, 0xf600f600f100f100ea00ea00e400e4, 0x1130113010b010b0102010200fa00fa, 0x12b012b01260126011f011f01180118, 0x147014701410141013b013b01350135, 0x15e015e0158015801520152014c014c, 0x1770177017101710168016801600160, 0x1940194018b018b01850185017a017a, 0x1ac01ac01a801a801a301a3019c019c, 0x1cb01cb01c501c501be01be01b401b4, 0x1e701e701de01de01d601d601ce01ce, 0x206020601fc01fc01f301f301ee01ee, 0x21e021e02160216020f020f020b020b, 0x2320232022b022b0226022602240224, 0x24d024d02470247023f023f02370237, 0x2600260025b025b0259025902520252, 0x278027802710271026c026c02630263, 0x28c028c02880288027e027e027b027b, 0x2a702a702a102a10299029902920292, 0x2bf02bf02bb02bb02b202b202ab02ab, 0x2d702d702d202d202cc02cc02c402c4, 0x2f002f002ee02ee02e802e802e102e1, 0x30603060301030102fc02fc02f802f8, 0x31c031c0316031603130313030c030c]
private def offsetWordPart1 : Array ℕ := #[0x3350335033203320328032803230323, 0x34b034b0348034803450345033d033d, 0x3630363035e035e0358035803510351, 0x38803880382038203790379036d036d, 0x3a203a2039b039b0396039603920392, 0x3c003c003b403b403b103b103aa03aa, 0x3e203e203db03db03d103d103c703c7, 0x3f603f603f303f303f003f003e903e9, 0x4100410040704070400040003fb03fb, 0x43404340427042704220422041b041b, 0x45004500448044804420442043b043b, 0x4650465045e045e045b045b04550455, 0x48204820478047804710471046c046c, 0x49c049c049904990490049004880488, 0x4b604b604af04af04a504a504a104a1, 0x4ce04ce04c804c804c504c504be04be, 0x4e104e104db04db04d604d604d104d1, 0x4f804f804f204f204ec04ec04e604e6, 0x50e050e050a050a0504050405020502, 0x528052805220522051a051a05170517, 0x5490549054105410538053805300530, 0x56205620557055705520552054d054d, 0x577057705710571056c056c05680568, 0x5940594058705870580058005790579, 0x5b105b105ab05ab05a405a4059d059d, 0x5ce05ce05c805c805c405c405b805b8, 0x5ec05ec05e605e605df05df05d605d6, 0x60906090603060305fc05fc05f205f2, 0x6230623061e061e0615061506100610, 0x63b063b06350635062d062d06280628, 0x6520652064b064b0646064606430643, 0x67006700668066806600660065d065d]
private def offsetWordPart2 : Array ℕ := #[0x688068806810681067b067b06740674, 0x69d069d0695069506920692068c068c, 0x6b206b206aa06aa06a506a506a406a4, 0x6ca06ca06c306c306c006c006b906b9, 0x6e206e206da06da06d606d606d206d2, 0x702070206fe06fe06f306f306ea06ea, 0x71b071b0716071607100710070a070a, 0x7320732072c072c0725072507200720, 0x74a074a0744074407410741073a073a, 0x7670767075f075f0759075907500750, 0x7860786077e077e07760776076b076b, 0x7a607a6079e079e0798079807910791, 0x7c207c207bd07bd07b807b807b007b0, 0x7df07df07d607d607ce07ce07c907c9, 0x7f907f907f207f207ec07ec07e907e9, 0x8110811080808080800080007fe07fe, 0x83408340829082908220822081c081c, 0x84a084a08480848083e083e083a083a, 0x8630863086108610859085908510851, 0x877087708720872086d086d08680868, 0x89008900887088708810881087b087b, 0x8af08af08a708a708a208a2089b089b, 0x8ce08ce08c508c508bb08bb08b608b6, 0x8eb08eb08e808e808e108e108d908d9, 0x901090108fc08fc08f508f508f108f1, 0x91a091a091409140910091009080908, 0x9310931092b092b09240924091d091d, 0x946094609400940093b093b09350935, 0x9620962095c095c09540954094b094b, 0x97f097f097609760973097309690969, 0x99c099c09920992098b098b09850985, 0x9b309b309ad09ad09a509a509a009a0]
private def offsetWordPart3 : Array ℕ := #[0x9cc09cc09c709c709c209c209b809b8, 0x9e709e709e309e309d909d909d309d3, 0xa050a0509fe09fe09f809f809f209f2, 0xa220a220a1b0a1b0a120a120a0a0a0a, 0xa380a380a320a320a2d0a2d0a260a26, 0xa4c0a4c0a450a450a400a400a3b0a3b, 0xa710a710a6b0a6b0a640a640a580a58, 0xa8d0a8d0a850a850a7b0a7b0a750a75, 0xab00ab00aa40aa40a9d0a9d0a950a95, 0xace0ace0ac70ac70ac00ac00ab70ab7, 0xae80ae80ae20ae20adc0adc0ad70ad7, 0xb030b030afe0afe0af50af50af00af0, 0xb1b0b1b0b130b130b0e0b0e0b090b09, 0xb3d0b3d0b330b330b2e0b2e0b240b24, 0xb540b540b4d0b4d0b4a0b4a0b420b42, 0xb730b730b6b0b6b0b610b610b5a0b5a, 0xb8a0b8a0b850b850b820b820b7d0b7d, 0xba50ba50b9d0b9d0b960b960b8e0b8e, 0xbc20bc20bba0bba0bb50bb50bad0bad, 0xbdd0bdd0bd50bd50bd10bd10bc80bc8, 0xbf80bf80bf20bf20be70be70be20be2, 0xc150c150c110c110c090c090c000c00, 0xc330c330c2c0c2c0c220c220c1a0c1a, 0xc4f0c4f0c480c480c3f0c3f0c390c39, 0xc6c0c6c0c650c650c5b0c5b0c560c56, 0xc890c890c830c830c7b0c7b0c760c76, 0xca20ca20c9e0c9e0c990c990c910c91, 0xcbd0cbd0cb70cb70cb10cb10ca80ca8, 0xcd70cd70cd20cd20ccd0ccd0cc60cc6, 0xced0ced0ce90ce90ce40ce40cdc0cdc, 0xd070d070d030d030cff0cff0cf50cf5, 0xd230d230d1a0d1a0d120d120d0f0d0f]
private def offsetWordPart4 : Array ℕ := #[0xd28]
private def offsetWord (i : ℕ) : ℕ :=
  let n := i/32
  ((if n<2 then (if n<1 then offsetWordPart0 else offsetWordPart1) else (if n<3 then offsetWordPart2 else (if n<4 then offsetWordPart3 else offsetWordPart4))))[i%32]?.getD 0
private def offset (i : ℕ) : ℕ := (offsetWord (i/8) >>> (16*(i%8)))%65536
private def search (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 3368
  | fuel+1, i => if rowAt i / 2097152 = q then i else search q fuel (i+1)
private def indexOf (q : ℕ) : ℕ :=
  let b := q%1024
  search q (offset (b+1)-offset b) (offset b)
private def ok (i : ℕ) := rowCheck 213536830506 possiblePrime (rejects isRarePrime) (rowAt i)
private def known := recognizedBy rowAt indexOf 3368
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b0 : RowCertificate ok 0 14 := ⟨rowBlock_sound ok 14 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b1 : RowCertificate ok 14 20 := ⟨rowBlock_sound ok 6 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b2 : RowCertificate ok 20 42 := ⟨rowBlock_sound ok 22 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b3 : RowCertificate ok 42 54 := ⟨rowBlock_sound ok 12 42 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b4 : RowCertificate ok 54 66 := ⟨rowBlock_sound ok 12 54 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b5 : RowCertificate ok 66 88 := ⟨rowBlock_sound ok 22 66 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b6 : RowCertificate ok 88 90 := ⟨rowBlock_sound ok 2 88 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b7 : RowCertificate ok 90 109 := ⟨rowBlock_sound ok 19 90 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b8 : RowCertificate ok 109 143 := ⟨rowBlock_sound ok 34 109 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b9 : RowCertificate ok 143 166 := ⟨rowBlock_sound ok 23 143 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b10 : RowCertificate ok 166 173 := ⟨rowBlock_sound ok 7 166 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b11 : RowCertificate ok 173 176 := ⟨rowBlock_sound ok 3 173 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b12 : RowCertificate ok 176 181 := ⟨rowBlock_sound ok 5 176 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b13 : RowCertificate ok 181 202 := ⟨rowBlock_sound ok 21 181 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b14 : RowCertificate ok 202 214 := ⟨rowBlock_sound ok 12 202 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b15 : RowCertificate ok 214 228 := ⟨rowBlock_sound ok 14 214 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b16 : RowCertificate ok 228 251 := ⟨rowBlock_sound ok 23 228 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b17 : RowCertificate ok 251 261 := ⟨rowBlock_sound ok 10 251 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b18 : RowCertificate ok 261 268 := ⟨rowBlock_sound ok 7 261 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b19 : RowCertificate ok 268 277 := ⟨rowBlock_sound ok 9 268 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b20 : RowCertificate ok 277 288 := ⟨rowBlock_sound ok 11 277 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b21 : RowCertificate ok 288 295 := ⟨rowBlock_sound ok 7 288 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b22 : RowCertificate ok 295 307 := ⟨rowBlock_sound ok 12 295 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b23 : RowCertificate ok 307 322 := ⟨rowBlock_sound ok 15 307 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b24 : RowCertificate ok 322 354 := ⟨rowBlock_sound ok 32 322 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b25 : RowCertificate ok 354 375 := ⟨rowBlock_sound ok 21 354 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b26 : RowCertificate ok 375 378 := ⟨rowBlock_sound ok 3 375 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b27 : RowCertificate ok 378 397 := ⟨rowBlock_sound ok 19 378 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b28 : RowCertificate ok 397 413 := ⟨rowBlock_sound ok 16 397 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b29 : RowCertificate ok 413 436 := ⟨rowBlock_sound ok 23 413 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b30 : RowCertificate ok 436 447 := ⟨rowBlock_sound ok 11 436 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b31 : RowCertificate ok 447 453 := ⟨rowBlock_sound ok 6 447 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b32 : RowCertificate ok 453 478 := ⟨rowBlock_sound ok 25 453 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b33 : RowCertificate ok 478 479 := ⟨rowBlock_sound ok 1 478 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b34 : RowCertificate ok 479 480 := ⟨rowBlock_sound ok 1 479 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b35 : RowCertificate ok 480 494 := ⟨rowBlock_sound ok 14 480 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b36 : RowCertificate ok 494 500 := ⟨rowBlock_sound ok 6 494 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b37 : RowCertificate ok 500 511 := ⟨rowBlock_sound ok 11 500 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b38 : RowCertificate ok 511 525 := ⟨rowBlock_sound ok 14 511 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b39 : RowCertificate ok 525 534 := ⟨rowBlock_sound ok 9 525 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b40 : RowCertificate ok 534 562 := ⟨rowBlock_sound ok 28 534 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b41 : RowCertificate ok 562 575 := ⟨rowBlock_sound ok 13 562 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b42 : RowCertificate ok 575 597 := ⟨rowBlock_sound ok 22 575 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b43 : RowCertificate ok 597 620 := ⟨rowBlock_sound ok 23 597 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b44 : RowCertificate ok 620 638 := ⟨rowBlock_sound ok 18 620 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b45 : RowCertificate ok 638 641 := ⟨rowBlock_sound ok 3 638 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b46 : RowCertificate ok 641 665 := ⟨rowBlock_sound ok 24 641 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b47 : RowCertificate ok 665 675 := ⟨rowBlock_sound ok 10 665 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b48 : RowCertificate ok 675 679 := ⟨rowBlock_sound ok 4 675 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b49 : RowCertificate ok 679 680 := ⟨rowBlock_sound ok 1 679 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b50 : RowCertificate ok 680 685 := ⟨rowBlock_sound ok 5 680 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b51 : RowCertificate ok 685 691 := ⟨rowBlock_sound ok 6 685 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b52 : RowCertificate ok 691 716 := ⟨rowBlock_sound ok 25 691 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b53 : RowCertificate ok 716 728 := ⟨rowBlock_sound ok 12 716 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b54 : RowCertificate ok 728 739 := ⟨rowBlock_sound ok 11 728 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b55 : RowCertificate ok 739 753 := ⟨rowBlock_sound ok 14 739 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b56 : RowCertificate ok 753 760 := ⟨rowBlock_sound ok 7 753 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b57 : RowCertificate ok 760 771 := ⟨rowBlock_sound ok 11 760 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b58 : RowCertificate ok 771 790 := ⟨rowBlock_sound ok 19 771 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b59 : RowCertificate ok 790 792 := ⟨rowBlock_sound ok 2 790 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b60 : RowCertificate ok 792 798 := ⟨rowBlock_sound ok 6 792 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b61 : RowCertificate ok 798 809 := ⟨rowBlock_sound ok 11 798 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b62 : RowCertificate ok 809 811 := ⟨rowBlock_sound ok 2 809 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b63 : RowCertificate ok 811 818 := ⟨rowBlock_sound ok 7 811 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b64 : RowCertificate ok 818 821 := ⟨rowBlock_sound ok 3 818 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b65 : RowCertificate ok 821 829 := ⟨rowBlock_sound ok 8 821 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b66 : RowCertificate ok 829 832 := ⟨rowBlock_sound ok 3 829 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b67 : RowCertificate ok 832 844 := ⟨rowBlock_sound ok 12 832 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b68 : RowCertificate ok 844 856 := ⟨rowBlock_sound ok 12 844 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b69 : RowCertificate ok 856 867 := ⟨rowBlock_sound ok 11 856 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b70 : RowCertificate ok 867 878 := ⟨rowBlock_sound ok 11 867 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b71 : RowCertificate ok 878 890 := ⟨rowBlock_sound ok 12 878 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b72 : RowCertificate ok 890 906 := ⟨rowBlock_sound ok 16 890 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b73 : RowCertificate ok 906 909 := ⟨rowBlock_sound ok 3 906 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b74 : RowCertificate ok 909 924 := ⟨rowBlock_sound ok 15 909 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b75 : RowCertificate ok 924 930 := ⟨rowBlock_sound ok 6 924 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b76 : RowCertificate ok 930 936 := ⟨rowBlock_sound ok 6 930 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b77 : RowCertificate ok 936 946 := ⟨rowBlock_sound ok 10 936 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b78 : RowCertificate ok 946 952 := ⟨rowBlock_sound ok 6 946 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b79 : RowCertificate ok 952 960 := ⟨rowBlock_sound ok 8 952 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b80 : RowCertificate ok 960 969 := ⟨rowBlock_sound ok 9 960 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b81 : RowCertificate ok 969 980 := ⟨rowBlock_sound ok 11 969 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b82 : RowCertificate ok 980 989 := ⟨rowBlock_sound ok 9 980 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b83 : RowCertificate ok 989 1011 := ⟨rowBlock_sound ok 22 989 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b84 : RowCertificate ok 1011 1024 := ⟨rowBlock_sound ok 13 1011 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b85 : RowCertificate ok 1024 1032 := ⟨rowBlock_sound ok 8 1024 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b86 : RowCertificate ok 1032 1052 := ⟨rowBlock_sound ok 20 1032 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b87 : RowCertificate ok 1052 1065 := ⟨rowBlock_sound ok 13 1052 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b88 : RowCertificate ok 1065 1079 := ⟨rowBlock_sound ok 14 1065 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b89 : RowCertificate ok 1079 1085 := ⟨rowBlock_sound ok 6 1079 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b90 : RowCertificate ok 1085 1104 := ⟨rowBlock_sound ok 19 1085 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b91 : RowCertificate ok 1104 1118 := ⟨rowBlock_sound ok 14 1104 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b92 : RowCertificate ok 1118 1132 := ⟨rowBlock_sound ok 14 1118 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b93 : RowCertificate ok 1132 1137 := ⟨rowBlock_sound ok 5 1132 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b94 : RowCertificate ok 1137 1155 := ⟨rowBlock_sound ok 18 1137 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b95 : RowCertificate ok 1155 1168 := ⟨rowBlock_sound ok 13 1155 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b96 : RowCertificate ok 1168 1171 := ⟨rowBlock_sound ok 3 1168 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b97 : RowCertificate ok 1171 1172 := ⟨rowBlock_sound ok 1 1171 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b98 : RowCertificate ok 1172 1185 := ⟨rowBlock_sound ok 13 1172 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b99 : RowCertificate ok 1185 1200 := ⟨rowBlock_sound ok 15 1185 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b100 : RowCertificate ok 1200 1215 := ⟨rowBlock_sound ok 15 1200 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b101 : RowCertificate ok 1215 1227 := ⟨rowBlock_sound ok 12 1215 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b102 : RowCertificate ok 1227 1239 := ⟨rowBlock_sound ok 12 1227 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b103 : RowCertificate ok 1239 1249 := ⟨rowBlock_sound ok 10 1239 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b104 : RowCertificate ok 1249 1255 := ⟨rowBlock_sound ok 6 1249 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b105 : RowCertificate ok 1255 1266 := ⟨rowBlock_sound ok 11 1255 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b106 : RowCertificate ok 1266 1283 := ⟨rowBlock_sound ok 17 1266 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b107 : RowCertificate ok 1283 1307 := ⟨rowBlock_sound ok 24 1283 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b108 : RowCertificate ok 1307 1322 := ⟨rowBlock_sound ok 15 1307 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b109 : RowCertificate ok 1322 1329 := ⟨rowBlock_sound ok 7 1322 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b110 : RowCertificate ok 1329 1345 := ⟨rowBlock_sound ok 16 1329 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b111 : RowCertificate ok 1345 1362 := ⟨rowBlock_sound ok 17 1345 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b112 : RowCertificate ok 1362 1368 := ⟨rowBlock_sound ok 6 1362 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b113 : RowCertificate ok 1368 1379 := ⟨rowBlock_sound ok 11 1368 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b114 : RowCertificate ok 1379 1394 := ⟨rowBlock_sound ok 15 1379 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b115 : RowCertificate ok 1394 1415 := ⟨rowBlock_sound ok 21 1394 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b116 : RowCertificate ok 1415 1418 := ⟨rowBlock_sound ok 3 1415 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b117 : RowCertificate ok 1418 1448 := ⟨rowBlock_sound ok 30 1418 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b118 : RowCertificate ok 1448 1465 := ⟨rowBlock_sound ok 17 1448 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b119 : RowCertificate ok 1465 1476 := ⟨rowBlock_sound ok 11 1465 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b120 : RowCertificate ok 1476 1486 := ⟨rowBlock_sound ok 10 1476 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b121 : RowCertificate ok 1486 1496 := ⟨rowBlock_sound ok 10 1486 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b122 : RowCertificate ok 1496 1516 := ⟨rowBlock_sound ok 20 1496 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b123 : RowCertificate ok 1516 1545 := ⟨rowBlock_sound ok 29 1516 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b124 : RowCertificate ok 1545 1559 := ⟨rowBlock_sound ok 14 1545 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b125 : RowCertificate ok 1559 1566 := ⟨rowBlock_sound ok 7 1559 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b126 : RowCertificate ok 1566 1569 := ⟨rowBlock_sound ok 3 1566 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b127 : RowCertificate ok 1569 1581 := ⟨rowBlock_sound ok 12 1569 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b128 : RowCertificate ok 1581 1592 := ⟨rowBlock_sound ok 11 1581 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b129 : RowCertificate ok 1592 1611 := ⟨rowBlock_sound ok 19 1592 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b130 : RowCertificate ok 1611 1626 := ⟨rowBlock_sound ok 15 1611 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b131 : RowCertificate ok 1626 1641 := ⟨rowBlock_sound ok 15 1626 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b132 : RowCertificate ok 1641 1660 := ⟨rowBlock_sound ok 19 1641 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b133 : RowCertificate ok 1660 1672 := ⟨rowBlock_sound ok 12 1660 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b134 : RowCertificate ok 1672 1695 := ⟨rowBlock_sound ok 23 1672 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b135 : RowCertificate ok 1695 1721 := ⟨rowBlock_sound ok 26 1695 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b136 : RowCertificate ok 1721 1729 := ⟨rowBlock_sound ok 8 1721 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b137 : RowCertificate ok 1729 1738 := ⟨rowBlock_sound ok 9 1729 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b138 : RowCertificate ok 1738 1750 := ⟨rowBlock_sound ok 12 1738 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b139 : RowCertificate ok 1750 1771 := ⟨rowBlock_sound ok 21 1750 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b140 : RowCertificate ok 1771 1790 := ⟨rowBlock_sound ok 19 1771 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b141 : RowCertificate ok 1790 1808 := ⟨rowBlock_sound ok 18 1790 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b142 : RowCertificate ok 1808 1829 := ⟨rowBlock_sound ok 21 1808 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b143 : RowCertificate ok 1829 1842 := ⟨rowBlock_sound ok 13 1829 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b144 : RowCertificate ok 1842 1852 := ⟨rowBlock_sound ok 10 1842 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b145 : RowCertificate ok 1852 1866 := ⟨rowBlock_sound ok 14 1852 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b146 : RowCertificate ok 1866 1869 := ⟨rowBlock_sound ok 3 1866 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b147 : RowCertificate ok 1869 1882 := ⟨rowBlock_sound ok 13 1869 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b148 : RowCertificate ok 1882 1897 := ⟨rowBlock_sound ok 15 1882 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b149 : RowCertificate ok 1897 1907 := ⟨rowBlock_sound ok 10 1897 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b150 : RowCertificate ok 1907 1925 := ⟨rowBlock_sound ok 18 1907 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b151 : RowCertificate ok 1925 1939 := ⟨rowBlock_sound ok 14 1925 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b152 : RowCertificate ok 1939 1959 := ⟨rowBlock_sound ok 20 1939 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b153 : RowCertificate ok 1959 1981 := ⟨rowBlock_sound ok 22 1959 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b154 : RowCertificate ok 1981 1986 := ⟨rowBlock_sound ok 5 1981 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b155 : RowCertificate ok 1986 1994 := ⟨rowBlock_sound ok 8 1986 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b156 : RowCertificate ok 1994 2005 := ⟨rowBlock_sound ok 11 1994 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b157 : RowCertificate ok 2005 2008 := ⟨rowBlock_sound ok 3 2005 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b158 : RowCertificate ok 2008 2017 := ⟨rowBlock_sound ok 9 2008 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b159 : RowCertificate ok 2017 2048 := ⟨rowBlock_sound ok 31 2017 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b160 : RowCertificate ok 2048 2056 := ⟨rowBlock_sound ok 8 2048 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b161 : RowCertificate ok 2056 2061 := ⟨rowBlock_sound ok 5 2056 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b162 : RowCertificate ok 2061 2076 := ⟨rowBlock_sound ok 15 2061 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b163 : RowCertificate ok 2076 2084 := ⟨rowBlock_sound ok 8 2076 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b164 : RowCertificate ok 2084 2100 := ⟨rowBlock_sound ok 16 2084 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b165 : RowCertificate ok 2100 2120 := ⟨rowBlock_sound ok 20 2100 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b166 : RowCertificate ok 2120 2123 := ⟨rowBlock_sound ok 3 2120 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b167 : RowCertificate ok 2123 2129 := ⟨rowBlock_sound ok 6 2123 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b168 : RowCertificate ok 2129 2137 := ⟨rowBlock_sound ok 8 2129 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b169 : RowCertificate ok 2137 2153 := ⟨rowBlock_sound ok 16 2137 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b170 : RowCertificate ok 2153 2172 := ⟨rowBlock_sound ok 19 2153 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b171 : RowCertificate ok 2172 2183 := ⟨rowBlock_sound ok 11 2172 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b172 : RowCertificate ok 2183 2194 := ⟨rowBlock_sound ok 11 2183 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b173 : RowCertificate ok 2194 2203 := ⟨rowBlock_sound ok 9 2194 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b174 : RowCertificate ok 2203 2211 := ⟨rowBlock_sound ok 8 2203 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b175 : RowCertificate ok 2211 2224 := ⟨rowBlock_sound ok 13 2211 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b176 : RowCertificate ok 2224 2232 := ⟨rowBlock_sound ok 8 2224 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b177 : RowCertificate ok 2232 2245 := ⟨rowBlock_sound ok 13 2232 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b178 : RowCertificate ok 2245 2246 := ⟨rowBlock_sound ok 1 2245 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b179 : RowCertificate ok 2246 2267 := ⟨rowBlock_sound ok 21 2246 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b180 : RowCertificate ok 2267 2280 := ⟨rowBlock_sound ok 13 2267 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b181 : RowCertificate ok 2280 2286 := ⟨rowBlock_sound ok 6 2280 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b182 : RowCertificate ok 2286 2290 := ⟨rowBlock_sound ok 4 2286 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b183 : RowCertificate ok 2290 2297 := ⟨rowBlock_sound ok 7 2290 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b184 : RowCertificate ok 2297 2312 := ⟨rowBlock_sound ok 15 2297 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b185 : RowCertificate ok 2312 2320 := ⟨rowBlock_sound ok 8 2312 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b186 : RowCertificate ok 2320 2333 := ⟨rowBlock_sound ok 13 2320 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b187 : RowCertificate ok 2333 2335 := ⟨rowBlock_sound ok 2 2333 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b188 : RowCertificate ok 2335 2347 := ⟨rowBlock_sound ok 12 2335 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b189 : RowCertificate ok 2347 2363 := ⟨rowBlock_sound ok 16 2347 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b190 : RowCertificate ok 2363 2375 := ⟨rowBlock_sound ok 12 2363 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b191 : RowCertificate ok 2375 2388 := ⟨rowBlock_sound ok 13 2375 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b192 : RowCertificate ok 2388 2397 := ⟨rowBlock_sound ok 9 2388 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b193 : RowCertificate ok 2397 2422 := ⟨rowBlock_sound ok 25 2397 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b194 : RowCertificate ok 2422 2443 := ⟨rowBlock_sound ok 21 2422 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b195 : RowCertificate ok 2443 2461 := ⟨rowBlock_sound ok 18 2443 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b196 : RowCertificate ok 2461 2470 := ⟨rowBlock_sound ok 9 2461 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b197 : RowCertificate ok 2470 2488 := ⟨rowBlock_sound ok 18 2470 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b198 : RowCertificate ok 2488 2506 := ⟨rowBlock_sound ok 18 2488 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b199 : RowCertificate ok 2506 2532 := ⟨rowBlock_sound ok 26 2506 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b200 : RowCertificate ok 2532 2536 := ⟨rowBlock_sound ok 4 2532 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b201 : RowCertificate ok 2536 2539 := ⟨rowBlock_sound ok 3 2536 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b202 : RowCertificate ok 2539 2552 := ⟨rowBlock_sound ok 13 2539 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b203 : RowCertificate ok 2552 2572 := ⟨rowBlock_sound ok 20 2552 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b204 : RowCertificate ok 2572 2587 := ⟨rowBlock_sound ok 15 2572 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b205 : RowCertificate ok 2587 2611 := ⟨rowBlock_sound ok 24 2587 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b206 : RowCertificate ok 2611 2625 := ⟨rowBlock_sound ok 14 2611 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b207 : RowCertificate ok 2625 2651 := ⟨rowBlock_sound ok 26 2625 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b208 : RowCertificate ok 2651 2667 := ⟨rowBlock_sound ok 16 2651 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b209 : RowCertificate ok 2667 2677 := ⟨rowBlock_sound ok 10 2667 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b210 : RowCertificate ok 2677 2679 := ⟨rowBlock_sound ok 2 2677 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b211 : RowCertificate ok 2679 2685 := ⟨rowBlock_sound ok 6 2679 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b212 : RowCertificate ok 2685 2702 := ⟨rowBlock_sound ok 17 2685 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b213 : RowCertificate ok 2702 2709 := ⟨rowBlock_sound ok 7 2702 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b214 : RowCertificate ok 2709 2726 := ⟨rowBlock_sound ok 17 2709 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b215 : RowCertificate ok 2726 2730 := ⟨rowBlock_sound ok 4 2726 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b216 : RowCertificate ok 2730 2743 := ⟨rowBlock_sound ok 13 2730 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b217 : RowCertificate ok 2743 2752 := ⟨rowBlock_sound ok 9 2743 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b218 : RowCertificate ok 2752 2767 := ⟨rowBlock_sound ok 15 2752 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b219 : RowCertificate ok 2767 2786 := ⟨rowBlock_sound ok 19 2767 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b220 : RowCertificate ok 2786 2792 := ⟨rowBlock_sound ok 6 2786 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b221 : RowCertificate ok 2792 2805 := ⟨rowBlock_sound ok 13 2792 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b222 : RowCertificate ok 2805 2814 := ⟨rowBlock_sound ok 9 2805 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b223 : RowCertificate ok 2814 2831 := ⟨rowBlock_sound ok 17 2814 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b224 : RowCertificate ok 2831 2847 := ⟨rowBlock_sound ok 16 2831 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b225 : RowCertificate ok 2847 2856 := ⟨rowBlock_sound ok 9 2847 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b226 : RowCertificate ok 2856 2877 := ⟨rowBlock_sound ok 21 2856 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b227 : RowCertificate ok 2877 2882 := ⟨rowBlock_sound ok 5 2877 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b228 : RowCertificate ok 2882 2908 := ⟨rowBlock_sound ok 26 2882 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b229 : RowCertificate ok 2908 2923 := ⟨rowBlock_sound ok 15 2908 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b230 : RowCertificate ok 2923 2927 := ⟨rowBlock_sound ok 4 2923 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b231 : RowCertificate ok 2927 2932 := ⟨rowBlock_sound ok 5 2927 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b232 : RowCertificate ok 2932 2942 := ⟨rowBlock_sound ok 10 2932 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b233 : RowCertificate ok 2942 2950 := ⟨rowBlock_sound ok 8 2942 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b234 : RowCertificate ok 2950 2959 := ⟨rowBlock_sound ok 9 2950 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b235 : RowCertificate ok 2959 2966 := ⟨rowBlock_sound ok 7 2959 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b236 : RowCertificate ok 2966 2974 := ⟨rowBlock_sound ok 8 2966 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b237 : RowCertificate ok 2974 2982 := ⟨rowBlock_sound ok 8 2974 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b238 : RowCertificate ok 2982 2989 := ⟨rowBlock_sound ok 7 2982 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b239 : RowCertificate ok 2989 2990 := ⟨rowBlock_sound ok 1 2989 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b240 : RowCertificate ok 2990 2998 := ⟨rowBlock_sound ok 8 2990 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b241 : RowCertificate ok 2998 3005 := ⟨rowBlock_sound ok 7 2998 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b242 : RowCertificate ok 3005 3016 := ⟨rowBlock_sound ok 11 3005 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b243 : RowCertificate ok 3016 3030 := ⟨rowBlock_sound ok 14 3016 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b244 : RowCertificate ok 3030 3047 := ⟨rowBlock_sound ok 17 3030 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b245 : RowCertificate ok 3047 3049 := ⟨rowBlock_sound ok 2 3047 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b246 : RowCertificate ok 3049 3064 := ⟨rowBlock_sound ok 15 3049 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b247 : RowCertificate ok 3064 3081 := ⟨rowBlock_sound ok 17 3064 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b248 : RowCertificate ok 3081 3089 := ⟨rowBlock_sound ok 8 3081 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b249 : RowCertificate ok 3089 3096 := ⟨rowBlock_sound ok 7 3089 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b250 : RowCertificate ok 3096 3117 := ⟨rowBlock_sound ok 21 3096 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b251 : RowCertificate ok 3117 3129 := ⟨rowBlock_sound ok 12 3117 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b252 : RowCertificate ok 3129 3130 := ⟨rowBlock_sound ok 1 3129 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b253 : RowCertificate ok 3130 3136 := ⟨rowBlock_sound ok 6 3130 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b254 : RowCertificate ok 3136 3153 := ⟨rowBlock_sound ok 17 3136 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b255 : RowCertificate ok 3153 3163 := ⟨rowBlock_sound ok 10 3153 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b256 : RowCertificate ok 3163 3164 := ⟨rowBlock_sound ok 1 3163 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b257 : RowCertificate ok 3164 3174 := ⟨rowBlock_sound ok 10 3164 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b258 : RowCertificate ok 3174 3180 := ⟨rowBlock_sound ok 6 3174 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b259 : RowCertificate ok 3180 3181 := ⟨rowBlock_sound ok 1 3180 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b260 : RowCertificate ok 3181 3203 := ⟨rowBlock_sound ok 22 3181 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b261 : RowCertificate ok 3203 3205 := ⟨rowBlock_sound ok 2 3203 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b262 : RowCertificate ok 3205 3211 := ⟨rowBlock_sound ok 6 3205 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b263 : RowCertificate ok 3211 3240 := ⟨rowBlock_sound ok 29 3211 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b264 : RowCertificate ok 3240 3249 := ⟨rowBlock_sound ok 9 3240 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b265 : RowCertificate ok 3249 3261 := ⟨rowBlock_sound ok 12 3249 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b266 : RowCertificate ok 3261 3262 := ⟨rowBlock_sound ok 1 3261 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b267 : RowCertificate ok 3262 3270 := ⟨rowBlock_sound ok 8 3262 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b268 : RowCertificate ok 3270 3283 := ⟨rowBlock_sound ok 13 3270 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b269 : RowCertificate ok 3283 3309 := ⟨rowBlock_sound ok 26 3283 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b270 : RowCertificate ok 3309 3320 := ⟨rowBlock_sound ok 11 3309 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b271 : RowCertificate ok 3320 3323 := ⟨rowBlock_sound ok 3 3320 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b272 : RowCertificate ok 3323 3337 := ⟨rowBlock_sound ok 14 3323 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b273 : RowCertificate ok 3337 3348 := ⟨rowBlock_sound ok 11 3337 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b274 : RowCertificate ok 3348 3360 := ⟨rowBlock_sound ok 12 3348 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private def b275 : RowCertificate ok 3360 3368 := ⟨rowBlock_sound ok 8 3360 (by decide +kernel)⟩
private theorem s0_20 : RowSpan ok 0 20 := RowSpan.join b0.checked b1.checked
private theorem s20_54 : RowSpan ok 20 54 := RowSpan.join b2.checked b3.checked
private theorem s0_54 : RowSpan ok 0 54 := RowSpan.join s0_20 s20_54
private theorem s54_88 : RowSpan ok 54 88 := RowSpan.join b4.checked b5.checked
private theorem s88_109 : RowSpan ok 88 109 := RowSpan.join b6.checked b7.checked
private theorem s54_109 : RowSpan ok 54 109 := RowSpan.join s54_88 s88_109
private theorem s0_109 : RowSpan ok 0 109 := RowSpan.join s0_54 s54_109
private theorem s109_166 : RowSpan ok 109 166 := RowSpan.join b8.checked b9.checked
private theorem s166_176 : RowSpan ok 166 176 := RowSpan.join b10.checked b11.checked
private theorem s109_176 : RowSpan ok 109 176 := RowSpan.join s109_166 s166_176
private theorem s176_202 : RowSpan ok 176 202 := RowSpan.join b12.checked b13.checked
private theorem s214_251 : RowSpan ok 214 251 := RowSpan.join b15.checked b16.checked
private theorem s202_251 : RowSpan ok 202 251 := RowSpan.join b14.checked s214_251
private theorem s176_251 : RowSpan ok 176 251 := RowSpan.join s176_202 s202_251
private theorem s109_251 : RowSpan ok 109 251 := RowSpan.join s109_176 s176_251
private theorem s0_251 : RowSpan ok 0 251 := RowSpan.join s0_109 s109_251
private theorem s251_268 : RowSpan ok 251 268 := RowSpan.join b17.checked b18.checked
private theorem s268_288 : RowSpan ok 268 288 := RowSpan.join b19.checked b20.checked
private theorem s251_288 : RowSpan ok 251 288 := RowSpan.join s251_268 s268_288
private theorem s288_307 : RowSpan ok 288 307 := RowSpan.join b21.checked b22.checked
private theorem s307_354 : RowSpan ok 307 354 := RowSpan.join b23.checked b24.checked
private theorem s288_354 : RowSpan ok 288 354 := RowSpan.join s288_307 s307_354
private theorem s251_354 : RowSpan ok 251 354 := RowSpan.join s251_288 s288_354
private theorem s354_378 : RowSpan ok 354 378 := RowSpan.join b25.checked b26.checked
private theorem s378_413 : RowSpan ok 378 413 := RowSpan.join b27.checked b28.checked
private theorem s354_413 : RowSpan ok 354 413 := RowSpan.join s354_378 s378_413
private theorem s413_447 : RowSpan ok 413 447 := RowSpan.join b29.checked b30.checked
private theorem s453_479 : RowSpan ok 453 479 := RowSpan.join b32.checked b33.checked
private theorem s447_479 : RowSpan ok 447 479 := RowSpan.join b31.checked s453_479
private theorem s413_479 : RowSpan ok 413 479 := RowSpan.join s413_447 s447_479
private theorem s354_479 : RowSpan ok 354 479 := RowSpan.join s354_413 s413_479
private theorem s251_479 : RowSpan ok 251 479 := RowSpan.join s251_354 s354_479
private theorem s0_479 : RowSpan ok 0 479 := RowSpan.join s0_251 s251_479
private theorem s479_494 : RowSpan ok 479 494 := RowSpan.join b34.checked b35.checked
private theorem s494_511 : RowSpan ok 494 511 := RowSpan.join b36.checked b37.checked
private theorem s479_511 : RowSpan ok 479 511 := RowSpan.join s479_494 s494_511
private theorem s511_534 : RowSpan ok 511 534 := RowSpan.join b38.checked b39.checked
private theorem s534_575 : RowSpan ok 534 575 := RowSpan.join b40.checked b41.checked
private theorem s511_575 : RowSpan ok 511 575 := RowSpan.join s511_534 s534_575
private theorem s479_575 : RowSpan ok 479 575 := RowSpan.join s479_511 s511_575
private theorem s575_620 : RowSpan ok 575 620 := RowSpan.join b42.checked b43.checked
private theorem s620_641 : RowSpan ok 620 641 := RowSpan.join b44.checked b45.checked
private theorem s575_641 : RowSpan ok 575 641 := RowSpan.join s575_620 s620_641
private theorem s641_675 : RowSpan ok 641 675 := RowSpan.join b46.checked b47.checked
private theorem s679_685 : RowSpan ok 679 685 := RowSpan.join b49.checked b50.checked
private theorem s675_685 : RowSpan ok 675 685 := RowSpan.join b48.checked s679_685
private theorem s641_685 : RowSpan ok 641 685 := RowSpan.join s641_675 s675_685
private theorem s575_685 : RowSpan ok 575 685 := RowSpan.join s575_641 s641_685
private theorem s479_685 : RowSpan ok 479 685 := RowSpan.join s479_575 s575_685
private theorem s685_716 : RowSpan ok 685 716 := RowSpan.join b51.checked b52.checked
private theorem s716_739 : RowSpan ok 716 739 := RowSpan.join b53.checked b54.checked
private theorem s685_739 : RowSpan ok 685 739 := RowSpan.join s685_716 s716_739
private theorem s739_760 : RowSpan ok 739 760 := RowSpan.join b55.checked b56.checked
private theorem s771_792 : RowSpan ok 771 792 := RowSpan.join b58.checked b59.checked
private theorem s760_792 : RowSpan ok 760 792 := RowSpan.join b57.checked s771_792
private theorem s739_792 : RowSpan ok 739 792 := RowSpan.join s739_760 s760_792
private theorem s685_792 : RowSpan ok 685 792 := RowSpan.join s685_739 s739_792
private theorem s792_809 : RowSpan ok 792 809 := RowSpan.join b60.checked b61.checked
private theorem s809_818 : RowSpan ok 809 818 := RowSpan.join b62.checked b63.checked
private theorem s792_818 : RowSpan ok 792 818 := RowSpan.join s792_809 s809_818
private theorem s818_829 : RowSpan ok 818 829 := RowSpan.join b64.checked b65.checked
private theorem s832_856 : RowSpan ok 832 856 := RowSpan.join b67.checked b68.checked
private theorem s829_856 : RowSpan ok 829 856 := RowSpan.join b66.checked s832_856
private theorem s818_856 : RowSpan ok 818 856 := RowSpan.join s818_829 s829_856
private theorem s792_856 : RowSpan ok 792 856 := RowSpan.join s792_818 s818_856
private theorem s685_856 : RowSpan ok 685 856 := RowSpan.join s685_792 s792_856
private theorem s479_856 : RowSpan ok 479 856 := RowSpan.join s479_685 s685_856
private theorem s0_856 : RowSpan ok 0 856 := RowSpan.join s0_479 s479_856
private theorem s856_878 : RowSpan ok 856 878 := RowSpan.join b69.checked b70.checked
private theorem s878_906 : RowSpan ok 878 906 := RowSpan.join b71.checked b72.checked
private theorem s856_906 : RowSpan ok 856 906 := RowSpan.join s856_878 s878_906
private theorem s906_924 : RowSpan ok 906 924 := RowSpan.join b73.checked b74.checked
private theorem s924_936 : RowSpan ok 924 936 := RowSpan.join b75.checked b76.checked
private theorem s906_936 : RowSpan ok 906 936 := RowSpan.join s906_924 s924_936
private theorem s856_936 : RowSpan ok 856 936 := RowSpan.join s856_906 s906_936
private theorem s936_952 : RowSpan ok 936 952 := RowSpan.join b77.checked b78.checked
private theorem s952_969 : RowSpan ok 952 969 := RowSpan.join b79.checked b80.checked
private theorem s936_969 : RowSpan ok 936 969 := RowSpan.join s936_952 s952_969
private theorem s969_989 : RowSpan ok 969 989 := RowSpan.join b81.checked b82.checked
private theorem s1011_1032 : RowSpan ok 1011 1032 := RowSpan.join b84.checked b85.checked
private theorem s989_1032 : RowSpan ok 989 1032 := RowSpan.join b83.checked s1011_1032
private theorem s969_1032 : RowSpan ok 969 1032 := RowSpan.join s969_989 s989_1032
private theorem s936_1032 : RowSpan ok 936 1032 := RowSpan.join s936_969 s969_1032
private theorem s856_1032 : RowSpan ok 856 1032 := RowSpan.join s856_936 s936_1032
private theorem s1032_1065 : RowSpan ok 1032 1065 := RowSpan.join b86.checked b87.checked
private theorem s1065_1085 : RowSpan ok 1065 1085 := RowSpan.join b88.checked b89.checked
private theorem s1032_1085 : RowSpan ok 1032 1085 := RowSpan.join s1032_1065 s1065_1085
private theorem s1085_1118 : RowSpan ok 1085 1118 := RowSpan.join b90.checked b91.checked
private theorem s1118_1137 : RowSpan ok 1118 1137 := RowSpan.join b92.checked b93.checked
private theorem s1085_1137 : RowSpan ok 1085 1137 := RowSpan.join s1085_1118 s1118_1137
private theorem s1032_1137 : RowSpan ok 1032 1137 := RowSpan.join s1032_1085 s1085_1137
private theorem s1137_1168 : RowSpan ok 1137 1168 := RowSpan.join b94.checked b95.checked
private theorem s1168_1172 : RowSpan ok 1168 1172 := RowSpan.join b96.checked b97.checked
private theorem s1137_1172 : RowSpan ok 1137 1172 := RowSpan.join s1137_1168 s1168_1172
private theorem s1172_1200 : RowSpan ok 1172 1200 := RowSpan.join b98.checked b99.checked
private theorem s1215_1239 : RowSpan ok 1215 1239 := RowSpan.join b101.checked b102.checked
private theorem s1200_1239 : RowSpan ok 1200 1239 := RowSpan.join b100.checked s1215_1239
private theorem s1172_1239 : RowSpan ok 1172 1239 := RowSpan.join s1172_1200 s1200_1239
private theorem s1137_1239 : RowSpan ok 1137 1239 := RowSpan.join s1137_1172 s1172_1239
private theorem s1032_1239 : RowSpan ok 1032 1239 := RowSpan.join s1032_1137 s1137_1239
private theorem s856_1239 : RowSpan ok 856 1239 := RowSpan.join s856_1032 s1032_1239
private theorem s1239_1255 : RowSpan ok 1239 1255 := RowSpan.join b103.checked b104.checked
private theorem s1255_1283 : RowSpan ok 1255 1283 := RowSpan.join b105.checked b106.checked
private theorem s1239_1283 : RowSpan ok 1239 1283 := RowSpan.join s1239_1255 s1255_1283
private theorem s1283_1322 : RowSpan ok 1283 1322 := RowSpan.join b107.checked b108.checked
private theorem s1322_1345 : RowSpan ok 1322 1345 := RowSpan.join b109.checked b110.checked
private theorem s1283_1345 : RowSpan ok 1283 1345 := RowSpan.join s1283_1322 s1322_1345
private theorem s1239_1345 : RowSpan ok 1239 1345 := RowSpan.join s1239_1283 s1283_1345
private theorem s1345_1368 : RowSpan ok 1345 1368 := RowSpan.join b111.checked b112.checked
private theorem s1368_1394 : RowSpan ok 1368 1394 := RowSpan.join b113.checked b114.checked
private theorem s1345_1394 : RowSpan ok 1345 1394 := RowSpan.join s1345_1368 s1368_1394
private theorem s1394_1418 : RowSpan ok 1394 1418 := RowSpan.join b115.checked b116.checked
private theorem s1448_1476 : RowSpan ok 1448 1476 := RowSpan.join b118.checked b119.checked
private theorem s1418_1476 : RowSpan ok 1418 1476 := RowSpan.join b117.checked s1448_1476
private theorem s1394_1476 : RowSpan ok 1394 1476 := RowSpan.join s1394_1418 s1418_1476
private theorem s1345_1476 : RowSpan ok 1345 1476 := RowSpan.join s1345_1394 s1394_1476
private theorem s1239_1476 : RowSpan ok 1239 1476 := RowSpan.join s1239_1345 s1345_1476
private theorem s1476_1496 : RowSpan ok 1476 1496 := RowSpan.join b120.checked b121.checked
private theorem s1496_1545 : RowSpan ok 1496 1545 := RowSpan.join b122.checked b123.checked
private theorem s1476_1545 : RowSpan ok 1476 1545 := RowSpan.join s1476_1496 s1496_1545
private theorem s1545_1566 : RowSpan ok 1545 1566 := RowSpan.join b124.checked b125.checked
private theorem s1569_1592 : RowSpan ok 1569 1592 := RowSpan.join b127.checked b128.checked
private theorem s1566_1592 : RowSpan ok 1566 1592 := RowSpan.join b126.checked s1569_1592
private theorem s1545_1592 : RowSpan ok 1545 1592 := RowSpan.join s1545_1566 s1566_1592
private theorem s1476_1592 : RowSpan ok 1476 1592 := RowSpan.join s1476_1545 s1545_1592
private theorem s1592_1626 : RowSpan ok 1592 1626 := RowSpan.join b129.checked b130.checked
private theorem s1626_1660 : RowSpan ok 1626 1660 := RowSpan.join b131.checked b132.checked
private theorem s1592_1660 : RowSpan ok 1592 1660 := RowSpan.join s1592_1626 s1626_1660
private theorem s1660_1695 : RowSpan ok 1660 1695 := RowSpan.join b133.checked b134.checked
private theorem s1721_1738 : RowSpan ok 1721 1738 := RowSpan.join b136.checked b137.checked
private theorem s1695_1738 : RowSpan ok 1695 1738 := RowSpan.join b135.checked s1721_1738
private theorem s1660_1738 : RowSpan ok 1660 1738 := RowSpan.join s1660_1695 s1695_1738
private theorem s1592_1738 : RowSpan ok 1592 1738 := RowSpan.join s1592_1660 s1660_1738
private theorem s1476_1738 : RowSpan ok 1476 1738 := RowSpan.join s1476_1592 s1592_1738
private theorem s1239_1738 : RowSpan ok 1239 1738 := RowSpan.join s1239_1476 s1476_1738
private theorem s856_1738 : RowSpan ok 856 1738 := RowSpan.join s856_1239 s1239_1738
private theorem s0_1738 : RowSpan ok 0 1738 := RowSpan.join s0_856 s856_1738
private theorem s1738_1771 : RowSpan ok 1738 1771 := RowSpan.join b138.checked b139.checked
private theorem s1771_1808 : RowSpan ok 1771 1808 := RowSpan.join b140.checked b141.checked
private theorem s1738_1808 : RowSpan ok 1738 1808 := RowSpan.join s1738_1771 s1771_1808
private theorem s1808_1842 : RowSpan ok 1808 1842 := RowSpan.join b142.checked b143.checked
private theorem s1842_1866 : RowSpan ok 1842 1866 := RowSpan.join b144.checked b145.checked
private theorem s1808_1866 : RowSpan ok 1808 1866 := RowSpan.join s1808_1842 s1842_1866
private theorem s1738_1866 : RowSpan ok 1738 1866 := RowSpan.join s1738_1808 s1808_1866
private theorem s1866_1882 : RowSpan ok 1866 1882 := RowSpan.join b146.checked b147.checked
private theorem s1882_1907 : RowSpan ok 1882 1907 := RowSpan.join b148.checked b149.checked
private theorem s1866_1907 : RowSpan ok 1866 1907 := RowSpan.join s1866_1882 s1882_1907
private theorem s1907_1939 : RowSpan ok 1907 1939 := RowSpan.join b150.checked b151.checked
private theorem s1959_1986 : RowSpan ok 1959 1986 := RowSpan.join b153.checked b154.checked
private theorem s1939_1986 : RowSpan ok 1939 1986 := RowSpan.join b152.checked s1959_1986
private theorem s1907_1986 : RowSpan ok 1907 1986 := RowSpan.join s1907_1939 s1939_1986
private theorem s1866_1986 : RowSpan ok 1866 1986 := RowSpan.join s1866_1907 s1907_1986
private theorem s1738_1986 : RowSpan ok 1738 1986 := RowSpan.join s1738_1866 s1866_1986
private theorem s1986_2005 : RowSpan ok 1986 2005 := RowSpan.join b155.checked b156.checked
private theorem s2005_2017 : RowSpan ok 2005 2017 := RowSpan.join b157.checked b158.checked
private theorem s1986_2017 : RowSpan ok 1986 2017 := RowSpan.join s1986_2005 s2005_2017
private theorem s2017_2056 : RowSpan ok 2017 2056 := RowSpan.join b159.checked b160.checked
private theorem s2056_2076 : RowSpan ok 2056 2076 := RowSpan.join b161.checked b162.checked
private theorem s2017_2076 : RowSpan ok 2017 2076 := RowSpan.join s2017_2056 s2056_2076
private theorem s1986_2076 : RowSpan ok 1986 2076 := RowSpan.join s1986_2017 s2017_2076
private theorem s2076_2100 : RowSpan ok 2076 2100 := RowSpan.join b163.checked b164.checked
private theorem s2100_2123 : RowSpan ok 2100 2123 := RowSpan.join b165.checked b166.checked
private theorem s2076_2123 : RowSpan ok 2076 2123 := RowSpan.join s2076_2100 s2100_2123
private theorem s2123_2137 : RowSpan ok 2123 2137 := RowSpan.join b167.checked b168.checked
private theorem s2153_2183 : RowSpan ok 2153 2183 := RowSpan.join b170.checked b171.checked
private theorem s2137_2183 : RowSpan ok 2137 2183 := RowSpan.join b169.checked s2153_2183
private theorem s2123_2183 : RowSpan ok 2123 2183 := RowSpan.join s2123_2137 s2137_2183
private theorem s2076_2183 : RowSpan ok 2076 2183 := RowSpan.join s2076_2123 s2123_2183
private theorem s1986_2183 : RowSpan ok 1986 2183 := RowSpan.join s1986_2076 s2076_2183
private theorem s1738_2183 : RowSpan ok 1738 2183 := RowSpan.join s1738_1986 s1986_2183
private theorem s2183_2203 : RowSpan ok 2183 2203 := RowSpan.join b172.checked b173.checked
private theorem s2203_2224 : RowSpan ok 2203 2224 := RowSpan.join b174.checked b175.checked
private theorem s2183_2224 : RowSpan ok 2183 2224 := RowSpan.join s2183_2203 s2203_2224
private theorem s2224_2245 : RowSpan ok 2224 2245 := RowSpan.join b176.checked b177.checked
private theorem s2245_2267 : RowSpan ok 2245 2267 := RowSpan.join b178.checked b179.checked
private theorem s2224_2267 : RowSpan ok 2224 2267 := RowSpan.join s2224_2245 s2245_2267
private theorem s2183_2267 : RowSpan ok 2183 2267 := RowSpan.join s2183_2224 s2224_2267
private theorem s2267_2286 : RowSpan ok 2267 2286 := RowSpan.join b180.checked b181.checked
private theorem s2286_2297 : RowSpan ok 2286 2297 := RowSpan.join b182.checked b183.checked
private theorem s2267_2297 : RowSpan ok 2267 2297 := RowSpan.join s2267_2286 s2286_2297
private theorem s2297_2320 : RowSpan ok 2297 2320 := RowSpan.join b184.checked b185.checked
private theorem s2333_2347 : RowSpan ok 2333 2347 := RowSpan.join b187.checked b188.checked
private theorem s2320_2347 : RowSpan ok 2320 2347 := RowSpan.join b186.checked s2333_2347
private theorem s2297_2347 : RowSpan ok 2297 2347 := RowSpan.join s2297_2320 s2320_2347
private theorem s2267_2347 : RowSpan ok 2267 2347 := RowSpan.join s2267_2297 s2297_2347
private theorem s2183_2347 : RowSpan ok 2183 2347 := RowSpan.join s2183_2267 s2267_2347
private theorem s2347_2375 : RowSpan ok 2347 2375 := RowSpan.join b189.checked b190.checked
private theorem s2375_2397 : RowSpan ok 2375 2397 := RowSpan.join b191.checked b192.checked
private theorem s2347_2397 : RowSpan ok 2347 2397 := RowSpan.join s2347_2375 s2375_2397
private theorem s2397_2443 : RowSpan ok 2397 2443 := RowSpan.join b193.checked b194.checked
private theorem s2461_2488 : RowSpan ok 2461 2488 := RowSpan.join b196.checked b197.checked
private theorem s2443_2488 : RowSpan ok 2443 2488 := RowSpan.join b195.checked s2461_2488
private theorem s2397_2488 : RowSpan ok 2397 2488 := RowSpan.join s2397_2443 s2443_2488
private theorem s2347_2488 : RowSpan ok 2347 2488 := RowSpan.join s2347_2397 s2397_2488
private theorem s2488_2532 : RowSpan ok 2488 2532 := RowSpan.join b198.checked b199.checked
private theorem s2532_2539 : RowSpan ok 2532 2539 := RowSpan.join b200.checked b201.checked
private theorem s2488_2539 : RowSpan ok 2488 2539 := RowSpan.join s2488_2532 s2532_2539
private theorem s2539_2572 : RowSpan ok 2539 2572 := RowSpan.join b202.checked b203.checked
private theorem s2587_2625 : RowSpan ok 2587 2625 := RowSpan.join b205.checked b206.checked
private theorem s2572_2625 : RowSpan ok 2572 2625 := RowSpan.join b204.checked s2587_2625
private theorem s2539_2625 : RowSpan ok 2539 2625 := RowSpan.join s2539_2572 s2572_2625
private theorem s2488_2625 : RowSpan ok 2488 2625 := RowSpan.join s2488_2539 s2539_2625
private theorem s2347_2625 : RowSpan ok 2347 2625 := RowSpan.join s2347_2488 s2488_2625
private theorem s2183_2625 : RowSpan ok 2183 2625 := RowSpan.join s2183_2347 s2347_2625
private theorem s1738_2625 : RowSpan ok 1738 2625 := RowSpan.join s1738_2183 s2183_2625
private theorem s2625_2667 : RowSpan ok 2625 2667 := RowSpan.join b207.checked b208.checked
private theorem s2667_2679 : RowSpan ok 2667 2679 := RowSpan.join b209.checked b210.checked
private theorem s2625_2679 : RowSpan ok 2625 2679 := RowSpan.join s2625_2667 s2667_2679
private theorem s2679_2702 : RowSpan ok 2679 2702 := RowSpan.join b211.checked b212.checked
private theorem s2702_2726 : RowSpan ok 2702 2726 := RowSpan.join b213.checked b214.checked
private theorem s2679_2726 : RowSpan ok 2679 2726 := RowSpan.join s2679_2702 s2702_2726
private theorem s2625_2726 : RowSpan ok 2625 2726 := RowSpan.join s2625_2679 s2679_2726
private theorem s2726_2743 : RowSpan ok 2726 2743 := RowSpan.join b215.checked b216.checked
private theorem s2743_2767 : RowSpan ok 2743 2767 := RowSpan.join b217.checked b218.checked
private theorem s2726_2767 : RowSpan ok 2726 2767 := RowSpan.join s2726_2743 s2743_2767
private theorem s2767_2792 : RowSpan ok 2767 2792 := RowSpan.join b219.checked b220.checked
private theorem s2805_2831 : RowSpan ok 2805 2831 := RowSpan.join b222.checked b223.checked
private theorem s2792_2831 : RowSpan ok 2792 2831 := RowSpan.join b221.checked s2805_2831
private theorem s2767_2831 : RowSpan ok 2767 2831 := RowSpan.join s2767_2792 s2792_2831
private theorem s2726_2831 : RowSpan ok 2726 2831 := RowSpan.join s2726_2767 s2767_2831
private theorem s2625_2831 : RowSpan ok 2625 2831 := RowSpan.join s2625_2726 s2726_2831
private theorem s2831_2856 : RowSpan ok 2831 2856 := RowSpan.join b224.checked b225.checked
private theorem s2856_2882 : RowSpan ok 2856 2882 := RowSpan.join b226.checked b227.checked
private theorem s2831_2882 : RowSpan ok 2831 2882 := RowSpan.join s2831_2856 s2856_2882
private theorem s2882_2923 : RowSpan ok 2882 2923 := RowSpan.join b228.checked b229.checked
private theorem s2923_2932 : RowSpan ok 2923 2932 := RowSpan.join b230.checked b231.checked
private theorem s2882_2932 : RowSpan ok 2882 2932 := RowSpan.join s2882_2923 s2923_2932
private theorem s2831_2932 : RowSpan ok 2831 2932 := RowSpan.join s2831_2882 s2882_2932
private theorem s2932_2950 : RowSpan ok 2932 2950 := RowSpan.join b232.checked b233.checked
private theorem s2950_2966 : RowSpan ok 2950 2966 := RowSpan.join b234.checked b235.checked
private theorem s2932_2966 : RowSpan ok 2932 2966 := RowSpan.join s2932_2950 s2950_2966
private theorem s2966_2982 : RowSpan ok 2966 2982 := RowSpan.join b236.checked b237.checked
private theorem s2989_2998 : RowSpan ok 2989 2998 := RowSpan.join b239.checked b240.checked
private theorem s2982_2998 : RowSpan ok 2982 2998 := RowSpan.join b238.checked s2989_2998
private theorem s2966_2998 : RowSpan ok 2966 2998 := RowSpan.join s2966_2982 s2982_2998
private theorem s2932_2998 : RowSpan ok 2932 2998 := RowSpan.join s2932_2966 s2966_2998
private theorem s2831_2998 : RowSpan ok 2831 2998 := RowSpan.join s2831_2932 s2932_2998
private theorem s2625_2998 : RowSpan ok 2625 2998 := RowSpan.join s2625_2831 s2831_2998
private theorem s2998_3016 : RowSpan ok 2998 3016 := RowSpan.join b241.checked b242.checked
private theorem s3016_3047 : RowSpan ok 3016 3047 := RowSpan.join b243.checked b244.checked
private theorem s2998_3047 : RowSpan ok 2998 3047 := RowSpan.join s2998_3016 s3016_3047
private theorem s3047_3064 : RowSpan ok 3047 3064 := RowSpan.join b245.checked b246.checked
private theorem s3064_3089 : RowSpan ok 3064 3089 := RowSpan.join b247.checked b248.checked
private theorem s3047_3089 : RowSpan ok 3047 3089 := RowSpan.join s3047_3064 s3064_3089
private theorem s2998_3089 : RowSpan ok 2998 3089 := RowSpan.join s2998_3047 s3047_3089
private theorem s3089_3117 : RowSpan ok 3089 3117 := RowSpan.join b249.checked b250.checked
private theorem s3117_3130 : RowSpan ok 3117 3130 := RowSpan.join b251.checked b252.checked
private theorem s3089_3130 : RowSpan ok 3089 3130 := RowSpan.join s3089_3117 s3117_3130
private theorem s3130_3153 : RowSpan ok 3130 3153 := RowSpan.join b253.checked b254.checked
private theorem s3163_3174 : RowSpan ok 3163 3174 := RowSpan.join b256.checked b257.checked
private theorem s3153_3174 : RowSpan ok 3153 3174 := RowSpan.join b255.checked s3163_3174
private theorem s3130_3174 : RowSpan ok 3130 3174 := RowSpan.join s3130_3153 s3153_3174
private theorem s3089_3174 : RowSpan ok 3089 3174 := RowSpan.join s3089_3130 s3130_3174
private theorem s2998_3174 : RowSpan ok 2998 3174 := RowSpan.join s2998_3089 s3089_3174
private theorem s3174_3181 : RowSpan ok 3174 3181 := RowSpan.join b258.checked b259.checked
private theorem s3181_3205 : RowSpan ok 3181 3205 := RowSpan.join b260.checked b261.checked
private theorem s3174_3205 : RowSpan ok 3174 3205 := RowSpan.join s3174_3181 s3181_3205
private theorem s3205_3240 : RowSpan ok 3205 3240 := RowSpan.join b262.checked b263.checked
private theorem s3249_3262 : RowSpan ok 3249 3262 := RowSpan.join b265.checked b266.checked
private theorem s3240_3262 : RowSpan ok 3240 3262 := RowSpan.join b264.checked s3249_3262
private theorem s3205_3262 : RowSpan ok 3205 3262 := RowSpan.join s3205_3240 s3240_3262
private theorem s3174_3262 : RowSpan ok 3174 3262 := RowSpan.join s3174_3205 s3205_3262
private theorem s3262_3283 : RowSpan ok 3262 3283 := RowSpan.join b267.checked b268.checked
private theorem s3283_3320 : RowSpan ok 3283 3320 := RowSpan.join b269.checked b270.checked
private theorem s3262_3320 : RowSpan ok 3262 3320 := RowSpan.join s3262_3283 s3283_3320
private theorem s3320_3337 : RowSpan ok 3320 3337 := RowSpan.join b271.checked b272.checked
private theorem s3348_3368 : RowSpan ok 3348 3368 := RowSpan.join b274.checked b275.checked
private theorem s3337_3368 : RowSpan ok 3337 3368 := RowSpan.join b273.checked s3348_3368
private theorem s3320_3368 : RowSpan ok 3320 3368 := RowSpan.join s3320_3337 s3337_3368
private theorem s3262_3368 : RowSpan ok 3262 3368 := RowSpan.join s3262_3320 s3320_3368
private theorem s3174_3368 : RowSpan ok 3174 3368 := RowSpan.join s3174_3262 s3262_3368
private theorem s2998_3368 : RowSpan ok 2998 3368 := RowSpan.join s2998_3174 s3174_3368
private theorem s2625_3368 : RowSpan ok 2625 3368 := RowSpan.join s2625_2998 s2998_3368
private theorem s1738_3368 : RowSpan ok 1738 3368 := RowSpan.join s1738_2625 s2625_3368
private theorem s0_3368 : RowSpan ok 0 3368 := RowSpan.join s0_1738 s1738_3368
theorem known_sound : ∀ d k l b, known d k l b=true → verify 213536830506 possiblePrime (rejects isRarePrime) d k l b=true :=
  recognizedBy_sound _ _ _ rowAt indexOf 3368 s0_3368
def midAt (i : ℕ) : ℕ :=
  (if i < 39 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1a003b6 else 0x22004b6) else (if i < 3 then 0x4a009b6 else 0x10a0052d)) else (if i < 6 then (if i < 5 then 0x1420062d else 0x176004ad) else (if i < 7 then 0x1a20052d else (if i < 8 then 0xa660032e else 0xd8200524)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0xdd600624 else 0x105a00624) else (if i < 12 then 0x1172007a4 else (if i < 13 then 0x11aa00524 else 0x12a600824))) else (if i < 16 then (if i < 15 then 0x12fe004a4 else 0x149e007a4) else (if i < 17 then 0x153a00524 else (if i < 18 then 0x156200624 else 0x160a00824))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then 0x1642009a4 else 0x19b200624) else (if i < 22 then 0x1af6007a4 else (if i < 23 then 0x1cd200824 else 0x2066007a4))) else (if i < 26 then (if i < 25 then 0x22d6003a5 else 0x2d8e004a5) else (if i < 27 then 0x327a01224 else (if i < 28 then 0x32ea00525 else 0x3e4a01124)))) else (if i < 34 then (if i < 31 then (if i < 30 then 0x48ca00325 else 0x7826003a5) else (if i < 32 then 0xb3de0061b else (if i < 33 then 0xe2ca0079b else 0xe5a20051b))) else (if i < 36 then (if i < 35 then 0xeb360061b else 0xf26e0081b) else (if i < 37 then 0x106e20061b else (if i < 38 then 0x115fa0061b else 0x1215a0099b)))))) else (if i < 59 then (if i < 49 then (if i < 44 then (if i < 41 then (if i < 40 then 0x128920079b else 0x13d060081b) else (if i < 42 then 0x140a200a9b else (if i < 43 then 0x14b760079b else 0x1504600b1b))) else (if i < 46 then (if i < 45 then 0x15e7e0079b else 0x162520081b) else (if i < 47 then 0x176aa0081b else (if i < 48 then 0x17a620099b else 0x17f320039c)))) else (if i < 54 then (if i < 51 then (if i < 50 then 0x1a34a00a9b else 0x1a6e60099b) else (if i < 52 then 0x1bf2e0099b else (if i < 53 then 0x1d49e00a9b else 0x1f51a0049c))) else (if i < 56 then (if i < 55 then 0x2300e0051c else 0x2a5f60061c) else (if i < 57 then 0x373b201c9b else (if i < 58 then 0x45ab201b9b else 0x4c6fa01b1b))))) else (if i < 69 then (if i < 64 then (if i < 61 then (if i < 60 then 0x529a20039c else 0x535c6007a5) else (if i < 62 then 0x9ddf600512 else (if i < 63 then 0xbf1be00612 else 0xd597a00612))) else (if i < 66 then (if i < 65 then 0xf0f6a00792 else 0x10194e00812) else (if i < 67 then 0x10d4fe00792 else (if i < 68 then 0x11750200612 else 0x11fe2a00812)))) else (if i < 74 then (if i < 71 then (if i < 70 then 0x6c30520081c else 0x75e29603912) else (if i < 72 then 0x76ec7a03992 else (if i < 73 then 0x95860603192 else 0x970aa203212))) else (if i < 76 then (if i < 75 then 0x97cc99600b13 else 0xc05217e00a93) else (if i < 77 then 0x12e02734a00d8a else (if i < 78 then 0x133d1ef9200c0a else 0x1518a449e00d8a)))))))
def midIndex (b : ℕ) : ℕ :=
  (if b < 37961 then (if b < 2849 then (if b < 1771 then (if b < 161 then (if b < 37 then (if b < 17 then 0 else 1) else (if b < 133 then 2 else 3)) else (if b < 209 then (if b < 187 then 4 else 5) else (if b < 1331 then 6 else (if b < 1729 then 7 else 8)))) else (if b < 2431 then (if b < 2233 then (if b < 2093 then 9 else 10) else (if b < 2261 then 11 else (if b < 2387 then 12 else 13))) else (if b < 2717 then (if b < 2639 then 14 else 15) else (if b < 2737 then 16 else (if b < 2821 then 17 else 18))))) else (if b < 9317 then (if b < 4459 then (if b < 3451 then (if b < 3289 then 19 else 20) else (if b < 3689 then 21 else (if b < 4147 then 22 else 23))) else (if b < 6461 then (if b < 5831 then 24 else 25) else (if b < 6517 then 26 else (if b < 7973 then 27 else 28)))) else (if b < 30107 then (if b < 23023 then (if b < 15379 then 29 else 30) else (if b < 29029 then 31 else (if b < 29393 then 32 else 33))) else (if b < 33649 then (if b < 31031 then 34 else 35) else (if b < 35581 then 36 else (if b < 37037 then 37 else 38)))))) else (if b < 169169 then (if b < 53669 then (if b < 44863 then (if b < 41041 then (if b < 40579 then 39 else 40) else (if b < 42427 then 41 else (if b < 43043 then 42 else 43))) else (if b < 47957 then (if b < 45353 then 44 else 45) else (if b < 48433 then 46 else (if b < 49049 then 47 else 48)))) else (if b < 71687 then (if b < 57239 then (if b < 54131 then 49 else 50) else (if b < 59983 then 51 else (if b < 64141 then 52 else 53))) else (if b < 113113 then (if b < 86779 then 54 else 55) else (if b < 142681 then 56 else (if b < 156541 then 57 else 58))))) else (if b < 3545129 then (if b < 493493 then (if b < 323323 then (if b < 170723 then 59 else 60) else (if b < 391391 then 61 else (if b < 437437 then 62 else 63))) else (if b < 551551 then (if b < 527527 then 64 else 65) else (if b < 572033 then 66 else (if b < 589589 then 67 else 68)))) else (if b < 79586507 then (if b < 3896893 then (if b < 3862859 then 69 else 70) else (if b < 4899587 then 71 else (if b < 4949329 then 72 else 73))) else (if b < 2533439909 then (if b < 100831423 then 74 else 75) else (if b < 2582181833 then 76 else (if b < 2831491663 then 77 else 78)))))))
def midOk (i : ℕ) : Bool :=
  let r := midAt i
  checkedTree 213536830506 possiblePrime (rejects isRarePrime) known (r%8) (r/8%8) (r/64%32768) (r/2097152)
def midKnown := recognizedBy midAt midIndex 79
theorem midRow (i : ℕ) (h : midOk i=true) : rowCheck 213536830506 possiblePrime (rejects isRarePrime) (midAt i)=true :=
  checkedTree_sound _ _ _ known known_sound _ _ _ _ h
private abbrev MidCertificate (a b : ℕ) := RowCertificate midOk a b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid0 : MidCertificate 0 1 :=
  ⟨rowBlock_sound midOk 1 0 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid1 : MidCertificate 1 2 :=
  ⟨rowBlock_sound midOk 1 1 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid2 : MidCertificate 2 3 :=
  ⟨rowBlock_sound midOk 1 2 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid3 : MidCertificate 3 4 :=
  ⟨rowBlock_sound midOk 1 3 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid4 : MidCertificate 4 5 :=
  ⟨rowBlock_sound midOk 1 4 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid5 : MidCertificate 5 6 :=
  ⟨rowBlock_sound midOk 1 5 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid6 : MidCertificate 6 7 :=
  ⟨rowBlock_sound midOk 1 6 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid7 : MidCertificate 7 8 :=
  ⟨rowBlock_sound midOk 1 7 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid8 : MidCertificate 8 9 :=
  ⟨rowBlock_sound midOk 1 8 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid9 : MidCertificate 9 10 :=
  ⟨rowBlock_sound midOk 1 9 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid10 : MidCertificate 10 11 :=
  ⟨rowBlock_sound midOk 1 10 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid11 : MidCertificate 11 12 :=
  ⟨rowBlock_sound midOk 1 11 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid12 : MidCertificate 12 13 :=
  ⟨rowBlock_sound midOk 1 12 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid13 : MidCertificate 13 14 :=
  ⟨rowBlock_sound midOk 1 13 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid14 : MidCertificate 14 15 :=
  ⟨rowBlock_sound midOk 1 14 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid15 : MidCertificate 15 16 :=
  ⟨rowBlock_sound midOk 1 15 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid16 : MidCertificate 16 17 :=
  ⟨rowBlock_sound midOk 1 16 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid17 : MidCertificate 17 18 :=
  ⟨rowBlock_sound midOk 1 17 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid18 : MidCertificate 18 19 :=
  ⟨rowBlock_sound midOk 1 18 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid19 : MidCertificate 19 20 :=
  ⟨rowBlock_sound midOk 1 19 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid20 : MidCertificate 20 21 :=
  ⟨rowBlock_sound midOk 1 20 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid21 : MidCertificate 21 22 :=
  ⟨rowBlock_sound midOk 1 21 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid22 : MidCertificate 22 23 :=
  ⟨rowBlock_sound midOk 1 22 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid23 : MidCertificate 23 24 :=
  ⟨rowBlock_sound midOk 1 23 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid24 : MidCertificate 24 25 :=
  ⟨rowBlock_sound midOk 1 24 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid25 : MidCertificate 25 26 :=
  ⟨rowBlock_sound midOk 1 25 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid26 : MidCertificate 26 27 :=
  ⟨rowBlock_sound midOk 1 26 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid27 : MidCertificate 27 28 :=
  ⟨rowBlock_sound midOk 1 27 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid28 : MidCertificate 28 29 :=
  ⟨rowBlock_sound midOk 1 28 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid29 : MidCertificate 29 30 :=
  ⟨rowBlock_sound midOk 1 29 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid30 : MidCertificate 30 31 :=
  ⟨rowBlock_sound midOk 1 30 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid31 : MidCertificate 31 32 :=
  ⟨rowBlock_sound midOk 1 31 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid32 : MidCertificate 32 33 :=
  ⟨rowBlock_sound midOk 1 32 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid33 : MidCertificate 33 34 :=
  ⟨rowBlock_sound midOk 1 33 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid34 : MidCertificate 34 35 :=
  ⟨rowBlock_sound midOk 1 34 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid35 : MidCertificate 35 36 :=
  ⟨rowBlock_sound midOk 1 35 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid36 : MidCertificate 36 37 :=
  ⟨rowBlock_sound midOk 1 36 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid37 : MidCertificate 37 38 :=
  ⟨rowBlock_sound midOk 1 37 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid38 : MidCertificate 38 39 :=
  ⟨rowBlock_sound midOk 1 38 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid39 : MidCertificate 39 40 :=
  ⟨rowBlock_sound midOk 1 39 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid40 : MidCertificate 40 41 :=
  ⟨rowBlock_sound midOk 1 40 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid41 : MidCertificate 41 42 :=
  ⟨rowBlock_sound midOk 1 41 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid42 : MidCertificate 42 43 :=
  ⟨rowBlock_sound midOk 1 42 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid43 : MidCertificate 43 44 :=
  ⟨rowBlock_sound midOk 1 43 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid44 : MidCertificate 44 45 :=
  ⟨rowBlock_sound midOk 1 44 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid45 : MidCertificate 45 46 :=
  ⟨rowBlock_sound midOk 1 45 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid46 : MidCertificate 46 47 :=
  ⟨rowBlock_sound midOk 1 46 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid47 : MidCertificate 47 48 :=
  ⟨rowBlock_sound midOk 1 47 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid48 : MidCertificate 48 49 :=
  ⟨rowBlock_sound midOk 1 48 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid49 : MidCertificate 49 50 :=
  ⟨rowBlock_sound midOk 1 49 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid50 : MidCertificate 50 51 :=
  ⟨rowBlock_sound midOk 1 50 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid51 : MidCertificate 51 52 :=
  ⟨rowBlock_sound midOk 1 51 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid52 : MidCertificate 52 53 :=
  ⟨rowBlock_sound midOk 1 52 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid53 : MidCertificate 53 54 :=
  ⟨rowBlock_sound midOk 1 53 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid54 : MidCertificate 54 55 :=
  ⟨rowBlock_sound midOk 1 54 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid55 : MidCertificate 55 56 :=
  ⟨rowBlock_sound midOk 1 55 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid56 : MidCertificate 56 57 :=
  ⟨rowBlock_sound midOk 1 56 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid57 : MidCertificate 57 58 :=
  ⟨rowBlock_sound midOk 1 57 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid58 : MidCertificate 58 59 :=
  ⟨rowBlock_sound midOk 1 58 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid59 : MidCertificate 59 60 :=
  ⟨rowBlock_sound midOk 1 59 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid60 : MidCertificate 60 61 :=
  ⟨rowBlock_sound midOk 1 60 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid61 : MidCertificate 61 62 :=
  ⟨rowBlock_sound midOk 1 61 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid62 : MidCertificate 62 63 :=
  ⟨rowBlock_sound midOk 1 62 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid63 : MidCertificate 63 64 :=
  ⟨rowBlock_sound midOk 1 63 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid64 : MidCertificate 64 65 :=
  ⟨rowBlock_sound midOk 1 64 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid65 : MidCertificate 65 66 :=
  ⟨rowBlock_sound midOk 1 65 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid66 : MidCertificate 66 67 :=
  ⟨rowBlock_sound midOk 1 66 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid67 : MidCertificate 67 68 :=
  ⟨rowBlock_sound midOk 1 67 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid68 : MidCertificate 68 69 :=
  ⟨rowBlock_sound midOk 1 68 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid69 : MidCertificate 69 70 :=
  ⟨rowBlock_sound midOk 1 69 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid70 : MidCertificate 70 71 :=
  ⟨rowBlock_sound midOk 1 70 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid71 : MidCertificate 71 72 :=
  ⟨rowBlock_sound midOk 1 71 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid72 : MidCertificate 72 73 :=
  ⟨rowBlock_sound midOk 1 72 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid73 : MidCertificate 73 74 :=
  ⟨rowBlock_sound midOk 1 73 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid74 : MidCertificate 74 75 :=
  ⟨rowBlock_sound midOk 1 74 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid75 : MidCertificate 75 76 :=
  ⟨rowBlock_sound midOk 1 75 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid76 : MidCertificate 76 77 :=
  ⟨rowBlock_sound midOk 1 76 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid77 : MidCertificate 77 78 :=
  ⟨rowBlock_sound midOk 1 77 (by decide +kernel)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def mid78 : MidCertificate 78 79 :=
  ⟨rowBlock_sound midOk 1 78 (by decide +kernel)⟩
private theorem allMiddle : RowSpan midOk 0 79 := (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join mid0.checked mid1.checked) (RowSpan.join mid2.checked mid3.checked)) (RowSpan.join (RowSpan.join mid4.checked mid5.checked) (RowSpan.join mid6.checked (RowSpan.join mid7.checked mid8.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join mid9.checked mid10.checked) (RowSpan.join mid11.checked (RowSpan.join mid12.checked mid13.checked))) (RowSpan.join (RowSpan.join mid14.checked mid15.checked) (RowSpan.join mid16.checked (RowSpan.join mid17.checked mid18.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join mid19.checked mid20.checked) (RowSpan.join mid21.checked (RowSpan.join mid22.checked mid23.checked))) (RowSpan.join (RowSpan.join mid24.checked mid25.checked) (RowSpan.join mid26.checked (RowSpan.join mid27.checked mid28.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join mid29.checked mid30.checked) (RowSpan.join mid31.checked (RowSpan.join mid32.checked mid33.checked))) (RowSpan.join (RowSpan.join mid34.checked mid35.checked) (RowSpan.join mid36.checked (RowSpan.join mid37.checked mid38.checked)))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join mid39.checked mid40.checked) (RowSpan.join mid41.checked (RowSpan.join mid42.checked mid43.checked))) (RowSpan.join (RowSpan.join mid44.checked mid45.checked) (RowSpan.join mid46.checked (RowSpan.join mid47.checked mid48.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join mid49.checked mid50.checked) (RowSpan.join mid51.checked (RowSpan.join mid52.checked mid53.checked))) (RowSpan.join (RowSpan.join mid54.checked mid55.checked) (RowSpan.join mid56.checked (RowSpan.join mid57.checked mid58.checked))))) (RowSpan.join (RowSpan.join (RowSpan.join (RowSpan.join mid59.checked mid60.checked) (RowSpan.join mid61.checked (RowSpan.join mid62.checked mid63.checked))) (RowSpan.join (RowSpan.join mid64.checked mid65.checked) (RowSpan.join mid66.checked (RowSpan.join mid67.checked mid68.checked)))) (RowSpan.join (RowSpan.join (RowSpan.join mid69.checked mid70.checked) (RowSpan.join mid71.checked (RowSpan.join mid72.checked mid73.checked))) (RowSpan.join (RowSpan.join mid74.checked mid75.checked) (RowSpan.join mid76.checked (RowSpan.join mid77.checked mid78.checked)))))))
private theorem middle_sound : ∀ d k l b, midKnown d k l b=true → verify 213536830506 possiblePrime (rejects isRarePrime) d k l b=true :=
  recognizedBy_sound _ _ _ midAt midIndex 79 (fun i h1 h2 => midRow i (allMiddle i h1 h2))
private def both (d k l b : ℕ) : Bool := midKnown d k l b || known d k l b
private theorem both_sound (d k l b : ℕ) (h : both d k l b=true) : verify 213536830506 possiblePrime (rejects isRarePrime) d k l b=true := by
  simp only [both, Bool.or_eq_true] at h
  exact h.elim (middle_sound d k l b) (known_sound d k l b)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem top_checked : checkedTree 213536830506 possiblePrime (rejects isRarePrime) both 7 7 7 1=true := by decide +kernel
theorem complete : verify 213536830506 possiblePrime (rejects isRarePrime) 7 7 7 1=true :=
  checkedTree_sound _ _ _ both both_sound _ _ _ _ top_checked
end A340230.PrimeFrontier

theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1.H2 := by
  exact A340230.PrimePower.prime_start_bound _ _ A340230.PrimeFilter.possiblePrime_prime
    A340230.PrimeFrontier.complete
    (A340230.PrimeInstance.rejects_sound _ A340230.PrimeWitness.isRarePrime_sound)
