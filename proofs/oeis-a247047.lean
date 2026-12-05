import OMAStatements.S_oeis_a247047

/-!
# Three-power decimal digit conjecture in A247047

Exhaustive suffix lifting forces the square of a large normalized root to be
t² times a decimal number with digits 0 and 1, for t = 1, 2 or 3. Expanding
the cube at its first nonconstant decimal place produces a fourth distinct
digit in every remaining case.
-/

namespace ThreePowerDigits

def ds (n : ℕ) := (Nat.digits 10 n).toFinset
def digit (n i : ℕ) := n / 10^i % 10

theorem digit_mem {n i : ℕ} (h : 10^i ≤ n) : digit n i ∈ ds n := by
  induction i generalizing n with
  | zero =>
    have hn : n ≠ 0 := by simp at h; omega
    simp [ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn, digit]
  | succ i ih =>
    have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) h)
    have hh : 10^i ≤ n/10 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using h)
    have hi := ih hh
    have de : digit n (i+1) = digit (n/10) i := by
      simp [digit, Nat.div_div_eq_div_mul, pow_succ']
    rw [de]
    simpa [ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn] using
      (show digit (n/10) i = n%10 ∨ digit (n/10) i ∈ ds (n/10) from Or.inr hi)

def low : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | j+1, n => insert (n%10) (low j (n/10))

theorem low_subset {j n : ℕ} (h : 10^j ≤ 10*n) (hn : 0 < n) : low j n ⊆ ds n := by
  induction j generalizing n with
  | zero => simp [low]
  | succ j ih =>
    rw [low, ds, Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn.ne', List.toFinset_cons]
    apply Finset.insert_subset_insert
    cases j with
    | zero => simp [low]
    | succ j =>
      apply ih
      · rw [pow_succ'] at h
        have he : 10^(j+1) ≤ n := by omega
        rw [pow_succ']
        exact Nat.mul_le_mul_left 10 ((Nat.le_div_iff_mul_le (by decide)).2
          (by simpa [pow_succ] using he))
      · have hpow : 100 ≤ 10^(j+1+1) := by
          exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ j+1+1)
        omega

theorem low_mod (j n : ℕ) : low j (n % 10^j) = low j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', low, low]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 10 (10^j)), Nat.mod_mul_right_div_self, ih]

def ok (j x : ℕ) : Bool :=
  (low j (x^2)).card ≤ 2 && (low j (x^3)).card ≤ 3 && (low j (x^4)).card ≤ 4

theorem ok_mod (j x : ℕ) : ok j (x % 10^j) = ok j x := by
  have hp (p : ℕ) : low j ((x % 10^j)^p) = low j (x^p) := by
    rw [← low_mod j ((x % 10^j)^p), ← Nat.pow_mod, low_mod]
  simp only [ok, hp]

def roots : ℕ → List ℕ
  | 0 => [0]
  | j+1 => ((roots j).flatMap (fun r => (List.range 10).map (fun d => r+d*10^j))).filter
      (fun r => r%10 != 0 && ok (j+1) r)

theorem root_mem (n j : ℕ) (hn : n%10 ≠ 0) (h : ∀ i ≤ j, ok i n = true) :
    n % 10^j ∈ roots j := by
  induction j with
  | zero => simp [roots, Nat.mod_one]
  | succ j ih =>
    have hmod : n % 10^(j+1) % 10 = n%10 :=
      Nat.mod_mod_of_dvd _ (show 10 ∣ 10^(j+1) by rw [pow_succ']; exact dvd_mul_right ..)
    have split : n % 10^(j+1) = n % 10^j + (n / 10^j % 10)*10^j := by
      rw [pow_succ, Nat.mod_mul, Nat.mul_comm (10^j)]
    simp only [roots, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
      Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨_, ih (fun i hi => h i (by omega)), _, Nat.mod_lt _ (by decide), split.symm⟩,
      hmod ▸ hn, (ok_mod ..).trans (h _ le_rfl)⟩


def padded (z : Bool) (n : ℕ) := if z then insert 0 (ds n) else ds n

def good (z : Bool) (x : ℕ) : Prop :=
  (padded z (x^2)).card = 2 ∧ (padded z (x^3)).card = 3 ∧ (padded z (x^4)).card = 4

instance (z : Bool) (x : ℕ) : Decidable (good z x) := by unfold good; infer_instance

theorem card_le_of_good {z x} (h : good z x) :
    (ds (x^2)).card ≤ 2 ∧ (ds (x^3)).card ≤ 3 ∧ (ds (x^4)).card ≤ 4 := by
  have hp (n : ℕ) : (ds n).card ≤ (padded z n).card := by
    cases z <;> simp [padded, Finset.card_le_card]
  obtain ⟨ha,hb,hc⟩ := h
  exact ⟨(hp _).trans_eq ha, (hp _).trans_eq hb, (hp _).trans_eq hc⟩

theorem ok_of_good {z x j} (h : good z x) (hx : 0 < x) (hj : 10^j ≤ 10*x^2) :
    ok j x = true := by
  have h' := card_le_of_good h
  have hp2 := low_subset hj (pow_pos hx 2)
  have hg (p : ℕ) (hh : 2 ≤ p) : low j (x^p) ⊆ ds (x^p) := by
    apply low_subset _ (pow_pos hx _)
    exact hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx hh))
  simpa [ok] using And.intro (And.intro ((Finset.card_le_card hp2).trans h'.1)
    ((Finset.card_le_card (hg 3 (by decide))).trans h'.2.1))
    ((Finset.card_le_card (hg 4 (by decide))).trans h'.2.2)

theorem core_mem {z x j} (h : good z x) (hx : x%10 ≠ 0) (hj : 10^j ≤ 10*x^2) :
    x % 10^j ∈ roots j := by
  apply root_mem _ _ hx
  intro i hi
  apply ok_of_good h (by by_contra! hz; simp [show x=0 by omega] at hx)
  exact (Nat.pow_le_pow_right (by decide : 0<10) hi).trans hj

def claimed (z : Bool) (x : ℕ) : Prop := z = false ∧ x ∈ ([6,8,15] : List ℕ)

instance (z : Bool) (x : ℕ) : Decidable (claimed z x) := by unfold claimed; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_check : ∀ j ∈ ([1,2,3,4] : List ℕ), ∀ x ∈ roots j,
    ∀ z : Bool, good z x → claimed z x := by decide +kernel

def tOf (x : ℕ) := if x^2%10=1 then 1 else if x^2%10=4 then 2 else 3

def suffixOK (x : ℕ) : Prop :=
  let t := tOf x
  low 8 (x^2) = {0,t^2} ∧ x^2 % 100000 = t^2 ∧ (x%10000 = t ∨ x%10000 = 10000-t)

instance (x : ℕ) : Decidable (suffixOK x) := by unfold suffixOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem suffix_check : ∀ x ∈ roots 8, suffixOK x := by decide +kernel


theorem small_core {z x} (h : good z x) (hunit : x%10 ≠ 0) (hx : x < 10000) : claimed z x := by
  have hpos : 0 < x := by by_contra! hh; simp [show x=0 by omega] at hunit
  have hex : ∃ j ∈ ([1,2,3,4] : List ℕ), x < 10^j ∧ 10^j ≤ 10*x^2 := by
    by_cases h1 : x < 10
    · exact ⟨1, by decide, h1, by nlinarith [Nat.one_le_pow 2 x hpos]⟩
    by_cases h2 : x < 100
    · exact ⟨2, by decide, h2, by nlinarith⟩
    by_cases h3 : x < 1000
    · exact ⟨3, by decide, h3, by nlinarith⟩
    exact ⟨4, by decide, hx, by nlinarith⟩
  obtain ⟨j,hj,hxj,hs⟩ := hex
  have hm := core_mem h hunit hs
  rw [Nat.mod_eq_of_lt hxj] at hm
  exact small_check j hj x hm z h

theorem large_core {z x} (h : good z x) (hunit : x%10 ≠ 0) (hx : 10000 ≤ x) :
    ∃ t ∈ ([1,2,3] : List ℕ), ds (x^2) = {0,t^2} ∧ x^2 % 100000 = t^2 ∧
      (x%10000=t ∨ x%10000=10000-t) := by
  let r := x%10^8
  have hxs : 10^8 ≤ 10*x^2 := by nlinarith
  have hr : r ∈ roots 8 := core_mem h hunit hxs
  obtain ⟨hs,hv,hq⟩ := suffix_check r hr
  let t := tOf r
  have ht : t ∈ ([1,2,3] : List ℕ) := by simp only [t,tOf]; split <;> first | decide | split <;> decide
  have ht0 : t ≠ 0 := by simpa using (show t=1 ∨ t=2 ∨ t=3 by simpa using ht) |>.elim (by omega) (by omega)
  have hsame : low 8 (r^2) = low 8 (x^2) := by
    change low 8 ((x % 10^8)^2) = _
    rw [← low_mod 8 ((x%10^8)^2), ← Nat.pow_mod, low_mod]
  have hsub : ({0,t^2} : Finset ℕ) ⊆ ds (x^2) := by
    rw [← hs, hsame]
    exact low_subset hxs (by positivity)
  have hcard : ({0,t^2} : Finset ℕ).card = 2 := by
    have ht' : t=1 ∨ t=2 ∨ t=3 := by simpa using ht
    rcases ht' with he|he|he <;> rw [he] <;> decide
  refine ⟨t,ht,(Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact (card_le_of_good h).1)).symm,?_,?_⟩
  · have hp : r^2 % 100000 = x^2 % 100000 := by
      change (x%10^8)^2 % _ = _
      have hr1 := Nat.mod_mod_of_dvd (x^2) (show 100000 ∣ 10^8 by decide)
      rw [← hr1, Nat.pow_mod x 2 (10^8), Nat.mod_mod_of_dvd _ (by decide : 100000 ∣ 10^8)]
    exact hp ▸ hv
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 10000 ∣ 10^8)] using hq

theorem strip_zero (p x : ℕ) (hp : 0 < p) (hx : 0 < x) :
    ds ((10*x)^p) = insert 0 (ds (x^p)) := by
  rw [mul_pow, ds, Nat.digits_base_pow_mul (by decide : 1<10) (pow_pos hx _)]
  ext d
  simp [ds, hp.ne', List.mem_replicate]

theorem good_strip {z x} (h : good z (10*x)) (hx : 0 < x) : good true x := by
  cases z <;> simpa [good, padded, strip_zero _ x (by decide : 0<2) hx,
    strip_zero _ x (by decide : 0<3) hx, strip_zero _ x (by decide : 0<4) hx] using h



def BinaryDigits (m : ℕ) : Prop := ∀ i, digit m i ≤ 1

theorem digit_succ (m i : ℕ) : digit m (i+1) = digit (m/10) i := by
  simp [digit, pow_succ', Nat.div_div_eq_div_mul]

theorem read_binary_list (l : List ℕ) (d : ℕ) (h : ∀ a ∈ l, a=0 ∨ a=d) :
    ∃ m, Nat.ofDigits 10 l = d*m ∧ BinaryDigits m := by
  induction l with
  | nil => exact ⟨0, by simp, fun i => by simp [digit]⟩
  | cons a l ih =>
    obtain ⟨m,hm,hb⟩ := ih (by intro b hh; exact h b (by simp [hh]))
    obtain ha|ha := h a (by simp)
    · refine ⟨10*m, ?_, ?_⟩
      · rw [Nat.ofDigits_cons, ha, hm]; ring
      · intro i; cases i with
        | zero => simp [digit]
        | succ i => simpa only [digit_succ, Nat.mul_div_cancel_left _ (by decide : 0<10)] using hb i
    · refine ⟨10*m+1, ?_, ?_⟩
      · rw [Nat.ofDigits_cons, ha, hm]; ring
      · intro i; cases i with
        | zero => simp [digit]
        | succ i =>
          rw [digit_succ, show (10*m+1)/10=m by omega]; exact hb i

theorem bin_rem {m : ℕ} (h : BinaryDigits m) (i : ℕ) :
    9*(m%10^i) < 10^i := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hb := h i
    unfold digit at hb
    rw [pow_succ, Nat.mod_mul]
    have hv := Nat.mul_le_mul_left (10^i) hb
    simp only [Nat.mul_one] at hv
    omega

theorem normalized {x t : ℕ} (hx : 10000 ≤ x) (ht : t ∈ ([1,2,3] : List ℕ))
    (hds : ds (x^2) = {0,t^2}) (hmod : x^2%100000=t^2) :
    ∃ u e a : ℕ, x=t*u ∧ u^2=1+10^(e+5)*a ∧ BinaryDigits a ∧ a%10=1 := by
  have ht' : t=1 ∨ t=2 ∨ t=3 := by simpa using ht
  have ht0 : 0<t := by omega
  have hd (d) (hh : d ∈ Nat.digits 10 (x^2)) : d=0 ∨ d=t^2 := by
    have hc : d ∈ ds (x^2) := by simpa [ds] using hh
    simpa [hds] using hc
  obtain ⟨m,hm,hb⟩ := read_binary_list _ _ hd
  rw [Nat.ofDigits_digits] at hm
  have hdvd : t ∣ x := by
    rcases ht' with rfl|rfl|rfl
    · simp
    · exact Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x^2 by rw [hm]; exact ⟨2*m, by ring⟩)
    · exact Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x^2 by rw [hm]; exact ⟨3*m, by ring⟩)
  obtain ⟨u,hu⟩ := hdvd
  have hum : u^2=m := by rw [hu,mul_pow] at hm; exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
  have hrem := bin_rem hb 5
  change 9*(m%100000)<100000 at hrem
  have hs : t^2*(m%100000) < 100000 := by
    rcases ht' with rfl|rfl|rfl <;> norm_num <;> omega
  have hv : t^2*(m%100000)=t^2*1 := by
    have hs2 : t^2<100000 := by rcases ht' with rfl|rfl|rfl <;> decide
    have out := hmod
    rw [hm, Nat.mul_mod, Nat.mod_eq_of_lt hs2, Nat.mod_eq_of_lt hs] at out
    simpa only [mul_one] using out
  have hm1 : m%100000=1 := Nat.eq_of_mul_eq_mul_left (by positivity) hv
  have hbig : 1 < m := by
    rcases ht' with rfl|rfl|rfl <;> nlinarith
  have hq : m/100000≠0 := by omega
  obtain ⟨e,a,ha,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq 10 (by decide)
  have hform : m = 1+10^(e+5)*a := by
    have hh := Nat.mod_add_div m 100000
    rw [hm1,he] at hh
    rw [pow_add]; norm_num; nlinarith [hh]
  have hdiv : m / 10^(e+5) = a := by
    rw [hform, Nat.add_mul_div_left _ _ (by positivity)]
    have hp : 1 < 10^(e+5) := by exact one_lt_pow₀ (by decide) (by omega)
    rw [Nat.div_eq_of_lt hp, zero_add]
  have hab : BinaryDigits a := by
    intro i
    have h := hb (e+5+i)
    rw [← hdiv]
    simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add] using h
  refine ⟨u,e,a,hu,hum.trans hform,hab,?_⟩
  have h1 := hab 0
  simp [digit] at h1
  have h0 : a%10 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using ha
  omega


/-- Integer expansion of the signed cube to the first two quadratic-correction digits. -/
theorem expansion (e : ℕ) (v a : ℤ)
    (hmod : v % 100 = 1) (ha : a % 10 = 1)
    (h : v^2 = 1 + 100000*(10:ℤ)^e*a) :
    ∃ k z : ℤ, v = 1+50000*(10:ℤ)^e*k ∧
    v^3 = 1+150000*(10:ℤ)^e*a+750000000*((10:ℤ)^e)^2+1000000000*((10:ℤ)^e)^2*z := by
  let P := (10:ℤ)^e
  change v^2 = 1+100000*P*a at h
  obtain ⟨w,hw⟩ : ∃ w : ℤ, v=1+100*w := ⟨v/100, by omega⟩
  have hc : IsCoprime (10:ℤ) (1+50*w) := ⟨-5*w,1, by ring⟩
  have hc' : IsCoprime ((10:ℤ)^(e+5)) (1+50*w) := hc.pow_left
  have hd : (10:ℤ)^(e+5) ∣ (2*(v-1))*(1+50*w) := by
    refine ⟨a,?_⟩
    rw [pow_add]
    change 2*(v-1)*(1+50*w)=P*100000*a
    have h2 : 2*(1+50*w)=v+1 := by omega
    nlinarith [show 2*(v-1)*(1+50*w)=(v-1)*(2*(1+50*w)) by ring,
      congrArg (fun n : ℤ => (v-1)*n) h2]
  obtain ⟨k,hk⟩ := hc'.dvd_of_dvd_mul_right hd
  rw [pow_add] at hk
  change 2*(v-1)=P*100000*k at hk
  have hv : v=1+50000*P*k := by linarith
  obtain ⟨d,hodd⟩ : ∃ d : ℤ, a=2*d+1 := ⟨a/2, by omega⟩
  refine ⟨k, 15*d*(d+1)+3-15625*P*k^3*(3*v+1), hv, ?_⟩
  change v^3=1+150000*P*a+750000000*P^2+1000000000*P^2*_
  have hid : 8*v^3 - (8+12*(v^2-1)+3*(v^2-1)^2) = -(v-1)^3*(3*v+1) := by ring
  have hY : v^2-1=100000*P*a := by linarith
  rw [hY, show v-1=50000*P*k by linarith] at hid
  rw [hodd] at hid ⊢
  linarith only [hid]



def rd (z w : ℤ) := z/w%10

theorem rd_scale {r w b : ℤ} (hr : 0 ≤ r) (hw : r < w) (q : ℤ) (_hq : 0 < q) :
    rd (r+w*b) (w*q) = rd b q := by
  have hpos : 0<w := by omega
  unfold rd
  rw [← Int.ediv_ediv_of_nonneg (by omega : 0≤w),
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hr hw, zero_add]

theorem rd_neg {z w : ℤ} (hw : 0 < w) (h : ¬ w ∣ z) :
    rd (-z) w = 9-rd z w := by
  have hh := Int.emod_add_ediv_mul z w
  have hm := Int.emod_nonneg z hw.ne'
  have hlt := Int.emod_lt_of_pos z hw
  have hn : z%w ≠ 0 := fun hz => h (Int.dvd_of_emod_eq_zero hz)
  have eq : -z=(w-z%w)+(-1-z/w)*w := by linarith only [hh]
  rw [rd,eq,Int.add_mul_ediv_right _ _ hw.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  unfold rd
  omega

theorem linear_digits {a : ℕ} (hb : BinaryDigits a) (i : ℕ) :
    digit (15*a) (i+1) ∈ ([0,1,5,6] : List ℕ) := by
  let Q := 10^i
  let d := a/Q%10
  let v := a/Q/10
  have hd : d≤1 := hb i
  have hq : 0<Q := by dsimp [Q]; positivity
  have ha : a=a%Q + Q*(d+10*v) := by
    dsimp [v,d]; rw [Nat.mod_add_div, Nat.mod_add_div]
  have hb0 := bin_rem hb i
  change 9*(a%Q)<Q at hb0
  have hrem : 15*(a%Q)+5*Q*d < 10*Q := by
    have hh := Nat.mul_le_mul_left (5*Q) hd
    simp only [Nat.mul_one] at hh
    omega
  have hdv : v%10≤1 := by
    have hh := hb (i+1)
    simpa only [v,Q,digit,pow_succ,Nat.div_div_eq_div_mul] using hh
  have eq : 15*a = (15*(a%Q)+5*Q*d) + (10*Q)*(d+15*v) := by
    calc
      15*a = 15*(a%Q+Q*(d+10*v)) := congrArg (15*·) ha
      _ = _ := by ring
  change 15*a/10^(i+1)%10 ∈ _
  rw [pow_succ', eq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem, zero_add]
  simp only [List.mem_cons]
  omega

theorem rd_cast (n i : ℕ) : rd (n:ℤ) ((10:ℤ)^i) = (digit n i : ℤ) := by
  unfold rd digit
  push_cast
  rfl

/-- The tens place at the start of the quadratic correction can never be 0, 1, 5 or 6. -/
theorem critical {a : ℕ} (hb : BinaryDigits a) (e : ℕ) (z : ℤ) :
    let P := (10:ℤ)^e
    rd (15*(a:ℤ)+75000*P+100000*P*z) (10000*P) ∉ ([0,1,5,6] : List ℤ) := by
  let P := (10:ℤ)^e
  let Q := 1000*P
  let L := 15*(a:ℤ)
  have hp : 0<P := by dsimp [P]; positivity
  have hq : 0<Q := by dsimp [Q]; positivity
  have hh (i : ℕ) : rd L ((10:ℤ)^(i+1)) ∈ ([0,1,5,6]: List ℤ) := by
    have hv := linear_digits hb i
    have eq : L=((15*a:ℕ):ℤ) := by dsimp [L]
    rw [eq,rd_cast]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    omega
  have hd := hh (e+2)
  have ht := hh (e+3)
  have E1 : (10:ℤ)^(e+2+1)=Q := by dsimp [Q,P]; ring
  have E2 : (10:ℤ)^(e+3+1)=Q*10 := by dsimp [Q,P]; ring
  rw [E1] at hd
  rw [E2] at ht
  have HE : L+75000*P+100000*P*z = L%Q+Q*(L/Q+75+100*z) := by
    have hv := Int.emod_add_mul_ediv L Q
    dsimp [Q] at hv ⊢
    linarith only [hv]
  change rd (L+75000*P+100000*P*z) (10000*P) ∉ _
  rw [HE,show 10000*P=Q*10 by dsimp [Q]; ring,
    rd_scale (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq) _ (by decide)]
  unfold rd at hd ht ⊢
  rw [← Int.ediv_ediv_of_nonneg hq.le] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ht ⊢
  omega


theorem four_impossible {C : Finset ℤ} (hc : C.card  ≤  3) {a b c d : ℤ}
    (ha : a  ∈  C) (hb : b  ∈  C) (hcm : c  ∈  C) (hd : d  ∈  C)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have hs : ({a,b,c,d} : Finset ℤ) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have hh := Finset.card_le_card hs
  simp [hab,hac,had,hbc,hbd,hcd] at hh
  omega

/-- Check the signed digits relative to a common alphabet of size three. Only the
units position has a different reflection rule for a negative cube. -/
theorem table_impossible {C : Finset ℤ} (hc : C.card  ≤  3) (t : ℕ) (ht : t  ∈  ([1,2,3]:List ℕ))
    (a e : ℕ) (ha : a%10=1) (hb : BinaryDigits a) (z D : ℤ)
    (heq : let P := (10:ℤ)^e
      D = (t:ℤ)^3 + (10000*P)*((t:ℤ)^3*(15*a+75000*P+100000*P*z)))
    (hu : rd D 1  ∈  C ∨ rd D 1-1  ∈  C)
    (hh : ∀ i : ℕ, 1 ≤ i → i ≤ 2*e+8 → rd D ((10:ℤ)^i)  ∈  C) : False := by
  let P := (10:ℤ)^e
  let S := 10000*P
  let B := 15*(a:ℤ)+75000*P+100000*P*z
  change D=(t:ℤ)^3+S*((t:ℤ)^3*B) at heq
  have hP : 0<P := by dsimp [P]; positivity
  have ht' : t=1 ∨ t=2 ∨ t=3 := by simpa using ht
  have htlo : 0 ≤ (t:ℤ)^3 := by positivity
  have hts : (t:ℤ)^3<S := by
    dsimp [S]; rcases ht' with rfl|rfl|rfl <;> norm_num <;> omega
  have scale (q : ℤ) (hq : 0<q) : rd D (S*q) = rd ((t:ℤ)^3*B) q := by
    rw [heq]; exact rd_scale htlo hts _ hq
  obtain ⟨k,hk⟩ : ∃ k : ℤ, D = (t:ℤ)^3+10000*k := by
    refine ⟨P*((t:ℤ)^3*B),?_⟩; rw [heq]; dsimp [S]; ring
  obtain ⟨j,hj⟩ : ∃ j : ℤ, B=15*(a:ℤ)+1000*j := by
    refine ⟨75*P+100*P*z,?_⟩; dsimp [B]; ring
  have ha2 := hb 1
  change a/10%10 ≤ 1 at ha2
  have ha' : (a:ℤ)%100=1 ∨ (a:ℤ)%100=11 := by omega
  have h10 := hh 1 (by decide) (by omega)
  have h100 := hh 2 (by decide) (by omega)
  change rd D 10  ∈  C at h10
  change rd D 100  ∈  C at h100
  have hx1 := hh (e+4) (by omega) (by omega)
  have hx2 := hh (e+5) (by omega) (by omega)
  have hx3 := hh (e+6) (by omega) (by omega)
  have hx4 := hh (2*e+8) (by omega) (by omega)
  rw [show (10:ℤ)^(e+4)=S*1 by dsimp [S,P]; ring,scale _ (by decide)] at hx1
  rw [show (10:ℤ)^(e+5)=S*10 by dsimp [S,P]; ring,scale _ (by decide)] at hx2
  rw [show (10:ℤ)^(e+6)=S*100 by dsimp [S,P]; ring,scale _ (by decide)] at hx3
  rw [show (10:ℤ)^(2*e+8)=S*(10000*P) by dsimp [S,P]; rw [pow_add,pow_mul']; ring,
    scale _ (by dsimp [P]; positivity)] at hx4
  rcases ht' with rfl|rfl|rfl
  · norm_num at hk hx1 hx2 hx4
    have hcrit := critical hb e z
    change rd B (10000*P) ∉ ([0,1,5,6]:List ℤ) at hcrit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hcrit
    have hd0 : rd D 10 = 0 := by unfold rd; omega
    have hd5 : rd B 1 = 5 := by unfold rd; omega
    have hd16 : rd B 10 = 1 ∨ rd B 10 = 6 := by unfold rd; omega
    rw [hd0] at h10
    rw [hd5] at hx1
    exact four_impossible hc h10 hx1 hx2 hx4 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · norm_num at hk hx2 hx3
    have hd0 : rd D 10=0 := by unfold rd; omega
    have hu8 : rd D 1=8 := by unfold rd; omega
    have h2 : rd (8*B) 10=2 := by unfold rd; omega
    have h13 : rd (8*B) 100=1 ∨ rd (8*B) 100=3 := by unfold rd; omega
    rw [hd0] at h10; rw [hu8] at hu; rw [h2] at hx2
    rcases hu with hu|hu <;> exact four_impossible hc h10 hu hx2 hx3 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  · norm_num at hk hx1
    have hd0 : rd D 100=0 := by unfold rd; omega
    have hu7 : rd D 1=7 := by unfold rd; omega
    have hd2 : rd D 10=2 := by unfold rd; omega
    have hd5 : rd (27*B) 1=5 := by unfold rd; omega
    rw [hd0] at h100; rw [hu7] at hu; rw [hd2] at h10; rw [hd5] at hx1
    rcases hu with hu|hu <;> exact four_impossible hc h100 hu h10 hx1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)


theorem signed_access (n e : ℕ) (D : ℤ) (hsign : D=(n:ℤ) ∨ D=-(n:ℤ))
    (hd : ¬ (10:ℤ)  ∣  D) (hn : 10^(2*e+8)  ≤  n) (hcard : (ds n).card ≤ 3) :
    ∃ C : Finset ℤ, C.card ≤ 3 ∧ (rd D 1 ∈ C ∨ rd D 1-1 ∈ C) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 2*e+8 → rd D ((10:ℤ)^i) ∈ C := by
  let A : Finset ℤ := (ds n).image (fun d : ℕ => (d:ℤ))
  have hc : A.card ≤ 3 := Finset.card_image_le.trans hcard
  have hm (i : ℕ) (hi : i ≤ 2*e+8) : rd (n:ℤ) ((10:ℤ)^i) ∈ A := by
    rw [rd_cast]
    exact Finset.mem_image_of_mem _ (digit_mem ((Nat.pow_le_pow_right (by decide : 0<10) hi).trans hn))
  have h0 : rd (n:ℤ) 1 ∈ A := by simpa using hm 0 (by omega)
  rcases hsign with h|h
  · exact ⟨A,hc, Or.inl (h ▸ h0), fun i _ hi => h ▸ hm i hi⟩
  · subst D
    let C := A.image (fun d : ℤ => 9-d)
    have hnd : ¬(10:ℤ) ∣ (n:ℤ) := fun hh => hd (dvd_neg.mpr hh)
    have hunit : (n:ℤ)%10 ≠ 0 := fun hh => hnd (Int.dvd_of_emod_eq_zero hh)
    refine ⟨C,Finset.card_image_le.trans hc,Or.inr ?_,?_⟩
    · have hh := Finset.mem_image_of_mem (fun d : ℤ => 9-d) h0
      have he : rd (-(n:ℤ)) 1-1 = 9-rd (n:ℤ) 1 := by unfold rd; simp only [Int.ediv_one]; omega
      exact he ▸ hh
    · intro i hi hj
      have hw : ¬ (10:ℤ)^i  ∣  (n:ℤ) := fun hn =>
        hnd ((dvd_pow_self (10:ℤ) (by omega : i ≠ 0)).trans hn)
      rw [rd_neg (by positivity) hw]
      exact Finset.mem_image_of_mem _ (hm i hj)

theorem enough_places (x u t e : ℕ) (hu : x=t*u) (ht : 0<t) (v k : ℤ)
    (hsign : v=(u:ℤ) ∨ v=-(u:ℤ)) (hk : v=1+50000*(10:ℤ)^e*k) (hn : k ≠ 0) :
    10^(2*e+8) ≤ x^3 := by
  let P : ℤ := 10^e
  have hp : 0<P := by dsimp [P]; positivity
  change v=1+50000*P*k at hk
  have hbig : 10000*P  ≤  (u:ℤ) := by
    by_cases hkpos : 0<k
    · have hge := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ 50000*P by positivity)
      rcases hsign with he|he <;> simp only [mul_one] at hge <;> omega
    · have hle := mul_le_mul_of_nonneg_left (show k ≤  -1 by omega) (show 0 ≤ 50000*P by positivity)
      rcases hsign with he|he <;> simp only [mul_neg_one] at hle <;> omega
  have hux : u ≤ x := by rw [hu]; simpa using Nat.mul_le_mul_right u ht
  have hh : 10000*(10:ℕ)^e  ≤  u := by dsimp [P] at hbig; exact_mod_cast hbig
  have xpos : 0<x := by
    have hpp : 0<(10:ℕ)^e := by positivity
    omega
  calc
    10^(2*e+8) = (10000*10^e)^2 := by rw [pow_add,pow_mul']; ring
    _  ≤  x^2 := Nat.pow_le_pow_left (hh.trans hux) _
    _  ≤  x^3 := Nat.pow_le_pow_right xpos (by decide)



theorem choose_sign {t u x : ℕ} (ht : t ∈ ([1,2,3]:List ℕ)) (hu : x=t*u)
    (hm : x%10000=t ∨ x%10000=10000-t) :
    ∃ v : ℤ, (v=(u:ℤ) ∨ v=-(u:ℤ)) ∧ v%100=1 := by
  have ht' : t=1 ∨ t=2 ∨ t=3 := by simpa using ht
  rcases hm with hm|hm
  · refine ⟨u,Or.inl rfl,?_⟩
    rcases ht' with rfl|rfl|rfl <;> omega
  · refine ⟨-(u:ℤ),Or.inr rfl,?_⟩
    rcases ht' with rfl|rfl|rfl <;> omega

theorem no_large {z x} (hg : good z x) (hunit : x%10≠0) (hx : 10000 ≤ x) : False := by
  obtain ⟨t,ht,hd,hm,hs⟩ := large_core hg hunit hx
  obtain ⟨u,e,a,hu,hua,hb,ha⟩ := normalized hx ht hd hm
  obtain ⟨v,hv,hvm⟩ := choose_sign ht hu hs
  have he : v^2=1+100000*(10:ℤ)^e*a := by
    have h : (u:ℤ)^2=1+(10:ℤ)^(e+5)*a := by exact_mod_cast hua
    rw [pow_add] at h
    rcases hv with hsign|hsign <;> rw [hsign] <;> nlinarith only [h]
  have ha' : (a:ℤ)%10=1 := by omega
  obtain ⟨k,w,hk,hw⟩ := expansion e v a hvm ha' he
  let D := (t:ℤ)^3*v^3
  let P := (10:ℤ)^e
  have hD : D = (t:ℤ)^3 + (10000*P)*((t:ℤ)^3*(15*a+75000*P+100000*P*w)) := by
    dsimp [D,P]; rw [hw]; ring
  have hsign : D=((x^3:ℕ):ℤ) ∨ D=-((x^3:ℕ):ℤ) := by
    rw [hu]
    rcases hv with hh|hh
    · left; dsimp [D]; rw [hh]; ring
    · right; dsimp [D]; rw [hh]; ring
  have ht' : t=1 ∨ t=2 ∨ t=3 := by simpa using ht
  have hnd : ¬ (10:ℤ) ∣ D := by
    obtain ⟨m,h⟩ : ∃ m : ℤ, D=(t:ℤ)^3+10*m := by
      refine ⟨1000*P*((t:ℤ)^3*(15*a+75000*P+100000*P*w)),?_⟩
      rw [hD]; ring
    rcases ht' with rfl|rfl|rfl <;> norm_num at h <;> omega
  have hkn : k≠0 := by
    intro hh
    rw [hh] at hk; simp at hk
    rw [hk] at he
    have hpos : 0<100000*(10:ℤ)^e*(a:ℤ) := by
      have hap : 0 < (a:ℤ) := by omega
      positivity
    linarith
  have hsize := enough_places x u t e hu (by omega) v k hv hk hkn
  obtain ⟨C,hc,h0,hi⟩ := signed_access (x^3) e D hsign hnd hsize (card_le_of_good hg).2.1
  exact table_impossible hc t ht a e ha hb w D hD h0 hi

theorem all_cores (x : ℕ) (hpos : 0<x) : ∀ z, good z x → claimed z x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro z hz
    by_cases h : x%10=0
    · have he : x=10*(x/10) := by omega
      rw [he] at hz
      have hy : 0<x/10 := by omega
      obtain ⟨hh,_⟩ := ih (x/10) (Nat.div_lt_self hpos (by decide)) hy true (good_strip hz hy)
      contradiction
    · by_cases small : x<10000
      · exact small_core hz h small
      · exact (no_large hz h (by omega)).elim

end ThreePowerDigits

open ThreePowerDigits OMA.S_oeis_a247047 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247047.main := by
  ext k
  change (0<k ∧ distinctDigits (k^2)=2 ∧ distinctDigits (k^3)=3 ∧ distinctDigits (k^4)=4) ↔ _
  constructor
  · rintro ⟨hp,hg⟩
    have hc := all_cores k hp false (by simpa [good,padded,ds,distinctDigits] using hg)
    simpa [claimed] using hc
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl|rfl) <;> decide +kernel
