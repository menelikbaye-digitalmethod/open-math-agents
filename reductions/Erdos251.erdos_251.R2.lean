import FormalConjectures.ErdosProblems.«251»

/-!
This reduction compares two finite words in the prime gaps. At offset k the
two gaps need only agree modulo 2^(k+1). The first word is followed by r
small gaps, while the second is followed by one large gap. If the discounted
prime sum were rational, the resulting two terminal carries would differ
by a multiple of 2^r. The bounds make that difference positive and smaller
than 2^r.

Independently the first 1700 terms exclude every positive denominator through
10^252. The Chebyshev, enclosure and generic Farey lemmas are from R1 by
Ico-NLE, which credits OrangeHeadz for the prime-growth bounds. The longer
certificate verifies a prime trial-divisor list, then computes the numerator
while scanning the primes.
-/

namespace OMA.R_Erdos251_erdos_251_R2

/-- Finite prime-gap patterns with overlapping low binary digits and different continuations.
The slack in the dyadic length is measured against the bit length of the indices. -/
def H1 : Prop := ∀ A : ℕ, ∃ i j r t M : ℕ,
  let g (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n
  0 < M ∧ max i j + 2*r + 2 ≤ 2^t ∧ A*(t+1)^2 < 2^r ∧
  (∀ k < r, (2 : ℤ)^(k+1) ∣ (g (i+k) : ℤ) - (g (j+k) : ℤ)) ∧
  (∀ k < r, g (i+r+k) ≤ M) ∧ 4*M ≤ g (j+r)

/-- A Cramér-type upper bound on prime gaps, in dyadic index ranges. -/
def H2 : Prop := ∃ C : ℕ, ∀ t n : ℕ, n+2 ≤ 2^t →
  Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n ≤ C*(t+1)^2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem partial_sum_1700 :
    (∑ i ∈ Finset.range 1700, (Nat.nth Nat.Prime i : ℝ) / 2 ^ i) =
      2 * (207113255759659985415576806489031974366479318172494527797244257480989223541979370401822143295129118188015734349846563018779523403393810371550868502754892005482166039426943604477099189098035597427544659161761782325795477580930641036444620382390217551107982545608661044879830837102175744989195207634891329663824100313024399772746553295272929153213852323032797680808825156521801637062484232563711402696095975657963612938462495047951625017930674326492413791514882028568211471573613084984257763261054669975062884070929 : ℕ) / (2 : ℝ) ^ 1700 := by
  let small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
  have hsmall : ∀ d : Fin 121, d.val.Prime → d.val ∈ small := by decide +kernel
  let trialPrime (k : ℕ) : Bool := decide (2 ≤ k) &&
    small.all (fun d => decide (k = d ∨ k % d ≠ 0))
  have trialPrime_iff {k : ℕ} (hk : k < 14520) : trialPrime k = true ↔ k.Prime := by
    simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨h2, hall⟩
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < k) hn
      have hs : k.minFac < 121 := by
        by_contra! hge
        have := Nat.pow_le_pow_left hge 2
        omega
      have hp := Nat.minFac_prime (by omega : k ≠ 1)
      have he := hall k.minFac (hsmall ⟨k.minFac, hs⟩ hp)
      have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hn
      have hd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k)
      omega
    · intro hp
      refine ⟨hp.two_le, fun d hd => ?_⟩
      by_cases he : k = d
      · exact Or.inl he
      · refine Or.inr (fun hz => ?_)
        have hdv := Nat.dvd_of_mod_eq_zero hz
        have h1 := hp.eq_one_or_self_of_dvd d hdv
        have hone : 1 ∉ small := by decide
        rcases h1 with rfl | rfl <;> contradiction
  let scan : ℕ → ℕ × ℕ := Nat.rec (0, 0) (fun k state =>
    if trialPrime k then (state.1 + 1, 2 * state.2 + k) else state)
  have scan_succ (k : ℕ) : scan (k + 1) =
      (if trialPrime k then ((scan k).1 + 1, 2 * (scan k).2 + k) else scan k) := rfl
  have spec (k : ℕ) (hk : k ≤ 14520) :
      (scan k).1 = Nat.count Nat.Prime k ∧
      (∑ i ∈ Finset.range (scan k).1, (Nat.nth Nat.Prime i : ℝ) / 2 ^ i) =
        2 * ((scan k).2 : ℝ) / 2 ^ (scan k).1 := by
    induction k with
    | zero => simp [scan]
    | succ k ih =>
      obtain ⟨hc, hv⟩ := ih (by omega)
      rw [scan_succ, Nat.count_succ]
      by_cases hp : k.Prime
      · rw [if_pos hp, if_pos ((trialPrime_iff (by omega)).mpr hp)]
        simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, pow_succ]
        constructor
        · omega
        · rw [hv, hc, Nat.nth_count hp]
          ring
      · rw [if_neg hp, if_neg (fun h => hp ((trialPrime_iff (by omega)).mp h))]
        simpa using And.intro hc hv
  have value : scan 14520 = (1700, 207113255759659985415576806489031974366479318172494527797244257480989223541979370401822143295129118188015734349846563018779523403393810371550868502754892005482166039426943604477099189098035597427544659161761782325795477580930641036444620382390217551107982545608661044879830837102175744989195207634891329663824100313024399772746553295272929153213852323032797680808825156521801637062484232563711402696095975657963612938462495047951625017930674326492413791514882028568211471573613084984257763261054669975062884070929) := by decide +kernel
  simpa only [value] using (spec 14520 (by decide)).2

/-- `π (p_n) = n + 1` for the `n`-th prime (zero indexed). -/
theorem pi_nth (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (Nat.prime_nth_prime n)]
  have := Nat.primeCounting'_nth_eq n
  rw [Nat.primeCounting'] at this
  rw [this]

theorem log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-- A polynomial bound for the `n`-th prime, from Chebyshev's lower bound for `π`. -/
theorem nth_prime_le (n : ℕ) : (Nat.nth Nat.Prime n : ℝ) ≤ 17 * ((n : ℝ) + 2) ^ 2 := by
  set p : ℕ := Nat.nth Nat.Prime n with hp
  have hp2 : 2 ≤ p := by
    have := Nat.add_two_le_nth_prime n
    omega
  have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge p
  rw [pi_nth n] at hpi
  rw [div_le_iff₀ hlogp] at hpi
  push_cast at hpi
  have hL : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog1 : Real.log (p : ℝ) ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log ((p : ℝ) + 1) ≤ 2 * Real.sqrt ((p : ℝ) + 1) :=
    log_le_two_sqrt _ (by linarith)
  set s : ℝ := Real.sqrt ((p : ℝ) + 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (p : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  -- p * log 2 ≤ 2 * (n + 2) * s
  have h1 : (p : ℝ) * Real.log 2 ≤ 2 * ((n : ℝ) + 2) * s := by
    have h2 : ((n : ℝ) + 1) * Real.log (p : ℝ) ≤ ((n : ℝ) + 1) * (2 * s) :=
      mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (by linarith)
    nlinarith
  -- hence 0.69 * p ≤ 2 * (n + 2) * s
  have h3 : 0.69 * (p : ℝ) ≤ 2 * ((n : ℝ) + 2) * s := by
    have : 0.69 * (p : ℝ) ≤ (p : ℝ) * Real.log 2 := by nlinarith
    linarith
  -- square
  have h4 : (0.69 * (p : ℝ)) ^ 2 ≤ (2 * ((n : ℝ) + 2) * s) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (2 * ((n : ℝ) + 2) * s) ^ 2 = 4 * ((n : ℝ) + 2) ^ 2 * ((p : ℝ) + 1) := by
    rw [← hs2]; ring
  rw [h5] at h4
  by_contra hcon
  rw [not_le] at hcon
  have hm : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
  -- 4 (n+2)^2 (p+1) < (4/17) p (p+1) ≤ (6/17) p^2 < 0.4761 p^2
  have h6 : 4 * ((n : ℝ) + 2) ^ 2 * ((p : ℝ) + 1) ≤ 4 / 17 * (p : ℝ) * ((p : ℝ) + 1) := by
    have : 4 * ((n : ℝ) + 2) ^ 2 ≤ 4 / 17 * (p : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  nlinarith

theorem enclosure (n : ℕ) :
    let f := fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / 2 ^ i
    let e := 34 * (((n : ℝ) + 2)^2 + 2 * (n + 2) + 3) / 2 ^ n
    (∑ i ∈ Finset.range n, f i) ≤ ∑' i, f i ∧
      (∑' i, f i) ≤ (∑ i ∈ Finset.range n, f i) + e := by
  let f := fun i : ℕ => (Nat.nth Nat.Prime i : ℝ) / 2 ^ i
  let E := fun i : ℕ => 34 * (((i : ℝ) + 2)^2 + 2 * (i + 2) + 3) / 2 ^ i
  change _ ≤ ∑' i, f i ∧ (∑' i, f i) ≤ _ + E n
  have step (i : ℕ) : f i + E (i + 1) ≤ E i := by
    have hp := nth_prime_le i
    dsimp [f, E]
    push_cast
    rw [pow_succ (2 : ℝ) i, ← div_div, div_right_comm, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have bound (a k : ℕ) :
      (∑ i ∈ Finset.range k, f (i + a)) + E (k + a) ≤ E a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.succ_add]
      rw [add_assoc]
      exact (add_le_add (le_refl _) (step (k + a))).trans ih
  have blocks (a k : ℕ) : (∑ i ∈ Finset.range k, f (i + a)) ≤ E a := by
    have : 0 ≤ E (k + a) := by dsimp [E]; positivity
    linarith [bound a k]
  have nonneg (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have conv : Summable f := by
    apply summable_of_sum_range_le (c := E 0) nonneg
    simpa using blocks 0
  have split := conv.sum_add_tsum_nat_add n
  have lo : 0 ≤ ∑' i, f (i + n) := tsum_nonneg fun i => nonneg (i + n)
  have hi := Real.tsum_le_of_sum_range_le (fun i => nonneg (i + n)) (blocks n)
  constructor <;> linarith

/-- A finite interval between Farey neighbours excludes every denominator below b+d. -/
theorem farey_denominator {x : ℝ} {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hdet : b * c = a * d + 1)
    (hl : (a : ℝ) / b < x) (hr : x < (c : ℝ) / d)
    (u : ℤ) (q : ℕ) (hq : 0 < q) (hx : x = (u : ℝ) / q) : b + d ≤ q := by
  rw [hx, div_lt_div_iff₀ (by positivity) (by positivity)] at hl
  rw [hx, div_lt_div_iff₀ (by positivity) (by positivity)] at hr
  have h₁ : (a : ℤ) * q < u * b := by exact_mod_cast hl
  have h₂ : u * d < (c : ℤ) * q := by exact_mod_cast hr
  have h₃ : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hdet
  have left : (1 : ℤ) ≤ u * b - a * q := by omega
  have right : (1 : ℤ) ≤ c * q - u * d := by omega
  have identity : (d : ℤ) * (u * b - a * q) + b * (c * q - u * d) = q := by
    linear_combination (q : ℤ) * h₃
  have hb' := mul_le_mul_of_nonneg_left right (show (0 : ℤ) ≤ b by positivity)
  have hd' := mul_le_mul_of_nonneg_left left (show (0 : ℤ) ≤ d by positivity)
  exact_mod_cast (show (b : ℤ) + d ≤ q by linarith)

/-- Apply a Farey interval to the enclosure of the prime series. -/
theorem denominator_certificate {n A a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hdet : b * c = a * d + 1)
    (hsum : (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ) / 2 ^ i) =
      2 * (A : ℝ) / 2 ^ n)
    (hl : a * 2 ^ n < 2 * A * b)
    (hr : (2 * A + 34 * ((n + 2)^2 + 2 * (n + 2) + 3)) * d < c * 2 ^ n)
    (u : ℤ) (q : ℕ) (hq : 0 < q)
    (hx : (∑' i : ℕ, (Nat.nth Nat.Prime i : ℝ) / 2 ^ i) = (u : ℝ) / q) : b + d ≤ q := by
  obtain ⟨h₁, h₂⟩ := enclosure n
  dsimp only at h₁ h₂
  rw [hsum] at h₁ h₂
  apply farey_denominator hb hd hdet _ _ u q hq hx
  · apply lt_of_lt_of_le _ h₁
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hl
  · apply lt_of_le_of_lt h₂
    rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hr

set_option maxRecDepth 8192 in
/-- Every positive denominator of the zero-indexed series exceeds 10^252. -/
theorem denominator_gt (u : ℤ) (q : ℕ) (hq : 0 < q)
    (hx : (∑' n : ℕ, (Nat.nth Nat.Prime n : ℝ) / 2 ^ n) = (u : ℝ) / q) :
    10 ^ 252 < q := by
  let a : ℕ := 407997835531747283004850586507550947850482936002567804905514799284373910120231420204846511224469481627469005169394625049634879535379567858200038783591382489836370295488167881858545171635020228833418788481840160744666024972325175726329160635601850188488
  let b : ℕ := 55515287917078364667542154226987236748157969340055094067602580595166777233044620305869421374264154068225402371840910768103424294290014659337629887258824352935616575346450560734830656662178448705440807415103823875021279302917412431391951011553109527609
  let c : ℕ := 23191157928471835593615439586678627041137585607758691078808375177502049280035039211298533309525389830816994890679501797248105411934763923833805788780904318259783945255035628456801753932740945078687276961088707962413702488801682477246044477913670069537625
  let d : ℕ := 3155565293260895223010549645997703029492583079878559338570675334097864737222655320855079211166212423693373498524756039479645178362144732837776051057871637077795562465728024926799726163171732873301592746691029347678095187269013745094722504633537554398698
  have h := denominator_certificate (a := a) (b := b) (c := c) (d := d)
    (by decide) (by decide) (by decide +kernel) partial_sum_1700
    (by decide +kernel) (by decide +kernel) u q hq hx
  exact lt_of_lt_of_le (by decide +kernel : 10 ^ 252 < b + d) h

theorem dyadic_gap_initial (p g : ℕ → ℕ) (hg : ∀ n, p (n+1)=p n + g n)
    (hs : Summable (fun n => (p n : ℝ)/2^n)) :
    Summable (fun n => (g n : ℝ)/2^(n+1)) ∧
    (∑' n, (g n : ℝ)/2^(n+1)) = (∑' n, (p n : ℝ)/2^n)/2 - p 0 := by
  let f (n : ℕ) := (p n : ℝ)/2^n
  change Summable f at hs
  have hf : (fun n => (g n : ℝ)/2^(n+1)) = (fun n => f (n+1)-f n/2) := by
    funext n
    simp only [f, hg, Nat.cast_add, pow_succ]
    field_simp
    ring
  rw [hf]
  have hl := (summable_nat_add_iff 1).mpr hs
  have hr := hs.div_const 2
  refine ⟨hl.sub hr, ?_⟩
  rw [hl.tsum_sub hr, tsum_div_const]
  have hsplit := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  change (∑' i, f (i+1)) - (∑' i, f i)/2 = (∑' i, f i)/2-p 0
  have h0 : f 0 = p 0 := by simp [f]
  linarith

theorem dyadic_gap_rec (g : ℕ → ℕ) (hs : Summable (fun n => (g n : ℝ)/2^(n+1)))
    (T : ℕ → ℝ) (hT : ∀ n, T n = ∑' j : ℕ, (g (n+j) : ℝ)/2^(j+1)) :
    ∀ n, T (n+1) = 2*T n - g n := by
  let f (n : ℕ) := (g n : ℝ)/2^(n+1)
  change Summable f at hs
  have hx (n : ℕ) : T n = 2^n * (∑' j, f (j+n)) := by
    rw [hT, ← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp only [f]
    rw [Nat.add_comm n j, show j+n+1 = j+1+n by omega, pow_add]
    field_simp <;> simp only [pow_add, pow_one] <;> ring
  intro n
  have h := ((summable_nat_add_iff n).mpr hs).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add] at h
  have hr : (∑' j, f (j+(n+1))) = (∑' j, f (j+n))-f n := by
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using eq_sub_of_add_eq' h
  rw [hx, hx, hr, pow_succ]
  dsimp only [f]
  rw [pow_succ]
  field_simp

theorem dyadic_gap_carries (p g : ℕ → ℕ) (hg : ∀ n, p (n+1)=p n+g n)
    (hs : Summable (fun n => (p n : ℝ)/2^n))
    (T : ℕ → ℝ) (hT : ∀ n, T n = ∑' j : ℕ, (g (n+j) : ℝ)/2^(j+1))
    (q : ℕ) (u : ℤ) (hQ : (q:ℝ)*(∑' n, (p n : ℝ)/2^n) = u) :
    ∃ c : ℕ → ℤ, (∀ n, (c n:ℝ) = 2*(q:ℝ)*T n) ∧
      ∀ n, c (n+1) = 2*c n-2*(q:ℤ)*g n := by
  let c : ℕ → ℤ := Nat.rec (u-2*(q:ℤ)*p 0) (fun n z => 2*z-2*(q:ℤ)*g n)
  have hrec (n : ℕ) : c (n+1) = 2*c n-2*(q:ℤ)*g n := rfl
  obtain ⟨hG,hinit⟩ := dyadic_gap_initial p g hg hs
  have hrt := dyadic_gap_rec g hG T hT
  refine ⟨c,?_,hrec⟩
  intro n
  induction n with
  | zero =>
    have ht0 : T 0 = (∑' n, (p n : ℝ)/2^n)/2 - p 0 := by simpa only [hT,zero_add] using hinit
    rw [ht0]
    change ((u-2*(q:ℤ)*p 0 : ℤ):ℝ) = _
    push_cast
    linarith only [hQ]
  | succ n ih =>
    rw [hrec, hrt]
    push_cast
    linarith only [ih]

/-- A dyadic carry after two histories agrees modulo 2^r if the kth local digits agree to
k+1 binary digits. This is weaker than equality of the r-tuples. -/
theorem dyadic_carry_comparison (T g : ℕ → ℤ) (hT : ∀ n, T (n+1)=2*T n-g n)
    (i j r : ℕ)
    (h : ∀ k < r, (2:ℤ)^(k+1) ∣ g (i+k)-g (j+k)) :
    (2:ℤ)^r ∣ T (i+r)-T (j+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨b,hb⟩ := h r (by omega)
    refine ⟨a-b,?_⟩
    simp only [Nat.add_succ, hT, pow_succ] at *
    linear_combination 2*ha-hb

theorem dyadic_carry_separation (T g : ℕ → ℤ) (hT : ∀ n, T (n+1)=2*T n-g n)
    (i j r : ℕ) (h : ∀ k < r, (2:ℤ)^(k+1) ∣ g (i+k)-g (j+k)) :
    T (i+r) = T (j+r) ∨ (2:ℤ)^r ≤ |T (i+r)-T (j+r)| := by
  by_cases he : T (i+r)=T (j+r)
  · exact Or.inl he
  refine Or.inr ?_
  have hd := dyadic_carry_comparison T g hT i j r h
  apply Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he))
  exact (dvd_abs _ _).mpr hd

lemma gap_tail_of_dyadic_bound (g : ℕ → ℕ) (C : ℕ)
    (hg : ∀ t n : ℕ, n+2 ≤ 2^t → g n ≤ C*(t+1)^2)
    (t n : ℕ) (hn : n+2 ≤ 2^t) :
    Summable (fun h : ℕ => (g (n+h) : ℝ)/2^(h+1)) ∧
    (∑' h : ℕ, (g (n+h) : ℝ)/2^(h+1)) ≤ 6*(C:ℝ)*((t:ℝ)+1)^2 := by
  let f (h : ℕ) : ℝ := (g (n+h) : ℝ)/2^(h+1)
  let E (h : ℕ) : ℝ := (C:ℝ)*(((t:ℝ)+h+1)^2 + 2*(t+h+1)+3)/2^h
  have dyad (h : ℕ) : n+h+2 ≤ 2^(t+h) := by
    induction h with
    | zero => simpa using hn
    | succ h ih => rw [show t+(h+1) = (t+h)+1 by omega, pow_succ (2:ℕ) (t+h)]; omega
  have step (h : ℕ) : f h + E (h+1) ≤ E h := by
    have hg' : (g (n+h):ℝ) ≤ C*(((t:ℝ)+h)+1)^2 := by exact_mod_cast hg (t+h) (n+h) (dyad h)
    dsimp [f,E]
    push_cast
    rw [← add_div, pow_succ (2:ℝ) h, ← div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hg']
  have block (u : ℕ) : (∑ h ∈ Finset.range u, f h) + E u ≤ E 0 := by
    induction u with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ, add_assoc]; exact (add_le_add (le_refl _) (step u)).trans ih
  have hnon (h : ℕ) : 0 ≤ f h := by dsimp [f]; positivity
  have hbound (u : ℕ) : (∑ h ∈ Finset.range u, f h) ≤ E 0 := by
    have he : 0 ≤ E u := by dsimp [E]; positivity
    linarith only [he, block u]
  constructor
  · exact summable_of_sum_range_le hnon hbound
  · have hu : (∑' h, f h) ≤ E 0 := Real.tsum_le_of_sum_range_le hnon hbound
    apply hu.trans
    dsimp [E]
    push_cast
    have ht : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
    have hc : 0 ≤ (C:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hc ht, mul_nonneg hc (sq_nonneg (t:ℝ))]

/-- Iterating the affine tail recurrence when the intervening gaps are small. -/
lemma short_gap_run (T : ℕ → ℝ) (g : ℕ → ℕ)
    (hrec : ∀ n, T (n+1) = 2*T n - g n)
    (i r M : ℕ) (h : ∀ k < r, g (i+k) ≤ M) :
    (2:ℝ)^r*(T i-M) ≤ T (i+r)-M := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlim := ih (fun k hk => h k (by omega))
    have hg : (g (i+r) : ℝ) ≤ M := by exact_mod_cast h r (by omega)
    rw [show i+(r+1) = (i+r)+1 by omega, hrec (i+r), pow_succ]
    linarith

lemma terminal_carry_conflict (T : ℕ → ℝ) (g : ℕ → ℕ) (c : ℕ → ℤ) (q : ℕ)
    (hq : 0 < q) (hpos : ∀ n, 0 ≤ T n) (hrec : ∀ n, T (n+1) = 2*T n - g n)
    (hc : ∀ n, (c n : ℝ) = 2*(q:ℝ)*T n)
    (hcrec : ∀ n, c (n+1) = 2*c n - 2*(q:ℤ)*g n)
    (i j r M : ℕ) (E : ℝ) (hM : 0 < M)
    (hb : 2*(q:ℝ)*E < (2:ℝ)^r) (hlast : T (i+r+r) ≤ E)
    (hright : T (j+r) ≤ E)
    (hmod : ∀ k < r, (2 : ℤ)^(k+1) ∣ (g (i+k) : ℤ) - (g (j+k) : ℤ))
    (hsmall : ∀ k < r, g (i+r+k) ≤ M) (hlarge : 4*M ≤ g (j+r)) : False := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hE : 0 ≤ E := (hpos _).trans hright
  have hE' : E < (2:ℝ)^r := by nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hE]
  have hleft : T (i+r) < (M:ℝ)+1 := by
    have h := short_gap_run T g hrec (i+r) r M hsmall
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ T (i+r) - M by linarith)
      (show 0 ≤ (2:ℝ)^r by positivity)
    linarith
  have hright' : (2:ℝ)*M ≤ T (j+r) := by
    have hg : 4*(M:ℝ) ≤ g (j+r) := by exact_mod_cast hlarge
    linarith [hrec (j+r), hpos (j+r+1)]
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hdiff : T (i+r) < T (j+r) := by linarith
  have hmod' (k : ℕ) (hk : k < r) :
      (2:ℤ)^(k+1) ∣ (2*(q:ℤ)*g (i+k)) - (2*(q:ℤ)*g (j+k)) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hmod k hk) _
  have hgap := dyadic_carry_separation c (fun n => 2*(q:ℤ)*g n) hcrec i j r hmod'
  have hcl : (c (i+r) : ℝ) < c (j+r) := by
    rw [hc,hc]; exact mul_lt_mul_of_pos_left hdiff (by positivity)
  have hcli : c (i+r) < c (j+r) := by exact_mod_cast hcl
  rcases hgap with h | h
  · exact hcli.ne h
  · rw [abs_of_neg (sub_neg.mpr hcli)] at h
    have hreal : (2:ℝ)^r ≤ -((c (i+r) : ℝ) - c (j+r)) := by exact_mod_cast h
    rw [hc,hc] at hreal
    have hlow := mul_nonneg (show 0 ≤ 2*(q:ℝ) by positivity) (hpos (i+r))
    have hhi := mul_le_mul_of_nonneg_left hright (show 0 ≤ 2*(q:ℝ) by positivity)
    linarith

theorem main : H1 → H2 → type_of% @Erdos251.erdos_251 := by
  intro hwords hgap
  rintro ⟨rat, he⟩
  let p := Nat.nth Nat.Prime
  let g (n : ℕ) := p (n+1) - p n
  let f (n : ℕ) := (p n : ℝ)/2^n
  let T (n : ℕ) := ∑' h : ℕ, (g (n+h):ℝ)/2^(h+1)
  let q := rat.den
  have hq : 0 < q := rat.den_pos
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx : (∑' n, f n) = (rat.num : ℝ)/q := by
    change (rat : ℝ) = ∑' n, f n at he
    rw [← he, Rat.cast_def]
  have hX : (q:ℝ)*(∑' n, f n) = (rat.num:ℝ) := by rw [hx]; field_simp
  have hpf : ∀ n, 0 ≤ f n := by intro n; dsimp [f]; positivity
  have hs : Summable f := summable_of_sum_range_le (c := ∑' n, f n) hpf (fun n => (enclosure n).1)
  have hg (n : ℕ) : p (n+1) = p n + g n := by
    have hle : p n ≤ p (n+1) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    dsimp [g]; omega
  obtain ⟨c, hc, hcrec⟩ := dyadic_gap_carries p g hg hs T (fun _ => rfl) q rat.num hX
  have hpos (n : ℕ) : 0 ≤ T n := tsum_nonneg (fun _ => by positivity)
  have hrec (n : ℕ) : T (n+1) = 2*T n - g n := by
    have e := congrArg (fun z : ℤ => (z:ℝ)) (hcrec n)
    push_cast at e
    change (c (n+1) : ℝ) = 2*(c n : ℝ) - 2*(q:ℝ)*(g n : ℝ) at e
    rw [hc,hc] at e
    apply (mul_left_cancel₀ (show (2*(q:ℝ)) ≠ 0 by positivity))
    linarith
  obtain ⟨C,hC⟩ := hgap
  have hcg : ∀ t n : ℕ, n+2 ≤ 2^t → g n ≤ C*(t+1)^2 := hC
  obtain ⟨i,j,r,t,M,hM,hindex,hslack,hmod,hsmall,hlarge⟩ := hwords (12*q*C)
  let E : ℝ := 6*(C:ℝ)*((t:ℝ)+1)^2
  have hB (n : ℕ) (hn : n+2 ≤ 2^t) : T n ≤ E := (gap_tail_of_dyadic_bound g C hcg t n hn).2
  have hi := le_max_left i j
  have hj := le_max_right i j
  have hpower : 2*(q:ℝ)*E < (2:ℝ)^r := by
    have hR : (12:ℝ)*q*C*((t:ℝ)+1)^2 < (2:ℝ)^r := by exact_mod_cast hslack
    dsimp [E]
    linarith
  exact terminal_carry_conflict T g c q hq hpos hrec hc hcrec i j r M E hM hpower
    (hB _ (by omega)) (hB _ (by omega)) hmod hsmall hlarge

end OMA.R_Erdos251_erdos_251_R2
