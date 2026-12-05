import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R3
import Mathlib

-- Credit: @Rexarrior
-- Uses: @artemmaksov PR #52639, including its digit boxes, prime-shell,
-- square and fixed-prime budgets and its ancestor's maximal-block estimate.
/-!
Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high
This proof uses the estimates of #52639 and its cited antecedents #45569,
#44525, @kaleidoKurt's maximal-block and budget lemmas, and Ford–Konyagin, Proposition 1. The change of scale, shifted index
and the assembly for all primes first give the shifted estimate for the child
of @sn31122. Taking successors of the exceptional indices gives the finite
exceptional set with the right endpoint included in this reduction.
-/
namespace ShiftedPrimeTail
open Finset Filter
open scoped Classical

/-- Reducing one less than a multiple gives the largest available residue. -/
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

/-- A high digit of the cofactor forces a carry one place further up in the multiple. -/
private theorem high_digit {p x : ℕ} (hp : p.Prime) (i : ℕ)
    (hi : p ≤ 2*((x/p/p^i)%p)) : p ∣ x.centralBinom := by
  have dig : p ≤ 2*((x/p^(i+1))%p) := by simpa [Nat.div_div_eq_div_mul, pow_succ'] using hi
  let k := i+1+1
  have carry : p^k ≤ 2*(x % p^k) := by
    dsimp [k]; rw [pow_succ p (i+1), Nat.mod_mul]
    nlinarith only [Nat.mul_le_mul_left (p^(i+1)) dig, Nat.zero_le (x % p^(i+1))]
  have hk := Nat.le_log_of_pow_le hp.one_lt (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x _)))
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (x+x))), card_pos]
  rw [two_mul] at hk
  exact ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [k]; omega, by omega⟩, by simpa [two_mul] using carry⟩⟩

-- Adapted from the smallDigitBox recursion in public proposal 45569:
-- allow an arbitrary final quotient, while each successive low digit is small.
private def box (p top : ℕ) : ℕ → Finset ℕ
  | 0 => range top
  | s+1 => ((range ((p+1)/2)) ×ˢ box p top s).image fun z => z.1+p*z.2

private lemma box_size (p top s : ℕ) : (box p top s).card ≤ ((p+1)/2)^s * top := by
  induction s with
  | zero => simp [box]
  | succ s ih =>
    calc
      _ ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by simp [card_range, pow_succ']; ring

private lemma in_box (p n top s : ℕ) (ht : n / p^s < top)
    (h : ∀ k : ℕ, 2*((n/p^k)%p) < p) : n ∈ box p top s := by
  induction s generalizing n with
  | zero => simpa [box] using ht
  | succ s ih =>
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    refine mem_image.mpr ⟨(n%p,n/p), mem_product.mpr ⟨mem_range.mpr (by omega), ih (n/p) ?_ ?_⟩,
      Nat.mod_add_div ..⟩
    · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht
    · intro k
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (k+1)

/-- The free quotient costs at most twice its average block count once `p^j ≤ X`. -/
private theorem digit_tail (X p j : ℕ) (hp : p.Prime) (hb : 17 < p) (hj : 2 ≤ j) (hc : p^j ≤ X) :
    ((((Finset.range X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card : ℕ) : ℝ) ≤
      (2*(X:ℝ)/(p:ℝ))*(10/19:ℝ)^(j-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p^(s+1)
  let top := X/q+1
  have hc' : q ≤ X := hc
  have hnat : ((range X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card ≤ ((p+1)/2)^s * top := by
    refine (card_le_card_of_injOn (t := box p top s) (fun x => x/p) ?_ ?_).trans (box_size ..)
    · intro x hx
      obtain ⟨hr, hd, hn⟩ := mem_filter.mp hx
      apply in_box
      · rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hr).le)
      · intro k
        exact lt_of_not_ge fun hk => hn (high_digit hp k hk)
    · intro x hx y hy eq
      have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2.1
      have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2.1
      change x/p = y/p at eq
      rw [eq] at hx'
      exact hx'.symm.trans hy'
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top*q ≤ 2*X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top:ℝ)*(p:ℝ)^(s+1) ≤ 2*(X:ℝ) := by exact_mod_cast htopN
  have h19 : 19 ≤ p := by
    by_contra! h
    have : p = 18 := by omega
    subst p; exact (by decide : ¬ Nat.Prime 18) hp
  have hbaseN : 19*((p+1)/2) ≤ 10*p := by omega
  have hbase : (((p+1)/2 : ℕ):ℝ) ≤ (10/19:ℝ)*p := by
    have : (19:ℝ)*(((p+1)/2 : ℕ):ℝ) ≤ 10*p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p+1)/2 : ℕ):ℝ)^s * (top:ℝ) := by exact_mod_cast hnat
    _ ≤ ((10/19:ℝ)*p)^s * top := by gcongr
    _ = (top*(p:ℝ)^(s+1)) * ((10/19:ℝ)^s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2*(X:ℝ)) * ((10/19:ℝ)^s / p) := by gcongr
    _ = _ := by ring

/-- First-power terms in Legendre's formula, weighted by `log p`.
Adapted from `prime_budget` in lefttosolve2/open-math-agents PR #45569. -/
private lemma factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ) * Real.log p ≤ (N:ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl, Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N/p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N+2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f:ℝ) = ∏ p ∈ f.primeFactors, (p:ℝ)^(f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p:ℝ)*Real.log p := sum_le_sum_of_subset_of_nonneg hP
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N:ℝ)^N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

/-- The reciprocal mass of primes on one integer-logarithm level is bounded uniformly. -/
private theorem prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 2 ≤ j) :
    ∑ p ∈ (Finset.range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j),
      (1:ℝ)/(p:ℝ) ≤ 4 := by
  classical
  let P := (range (X+1)).filter (fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1:ℝ)/p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) : (1:ℝ)/p * (Z * Real.log Z) ≤ 4 * (((Z/p : ℕ):ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p^2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z^j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p^(j+1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p^2)^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z:ℝ) ≤ (p:ℝ)^2))
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z:ℝ)/p ≤ 2 * ((Z/p : ℕ):ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z/p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z:ℝ)/p) * Real.log Z := by ring
      _ ≤ (2 * ((Z/p : ℕ):ℝ)) * (2 * Real.log p) := mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z/p : ℕ):ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
private theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

private theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Specialized to a single positive site: the large-square tail costs at most X/T. -/
private theorem square_sites (X T : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ X/T ∧ ∀ x < X, 0 < x → ∀ p > T, p^2 ∣ x → x ∈ E := by
  let line := fun j : ℕ => (Icc 1 (X/(T+j+1)^2)).image ((T+j+1)^2 * ·)
  refine ⟨(range X).biUnion line, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ range X, (line j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range X, X/(T+j+1)^2 := sum_le_sum fun j _ => by
        simpa [line, Nat.card_Icc] using
          (card_image_le (s := Icc 1 (X/(T+j+1)^2)) (f := ((T+j+1)^2 * ·)))
      _ ≤ X/T := (Nat.le_add_right _ _).trans (square_telescope X T X hT)
  · intro x hx hpos p hp hd
    have pp := Nat.le_of_dvd hpos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
    let j := p-(T+1)
    have ej : T+j+1 = p := by dsimp [j]; omega
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by dsimp [j]; omega), ?_⟩
    dsimp [line]; rw [ej]
    exact mem_image.mpr ⟨x/p^2, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos (by omega : 0 < p) 2),
      Nat.div_le_div_right hx.le⟩, (Nat.mul_comm ..).trans (Nat.div_mul_cancel hd)⟩

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

private theorem few_carries {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) = (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

private def Failure (p x : ℕ) : Prop :=
  0 < x ∧ p.Prime ∧ x.centralBinom.factorization p < x.factorization p

private theorem fixed_rare (p C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (Failure p)).card ≤ X := by
  by_cases hp : p.Prime
  · let k := 2*C+1
    let q := p^k
    have hq : 2*C ≤ q := (show 2*C ≤ k by dsimp [k]; omega).trans (Nat.lt_pow_self hp.one_lt).le
    obtain ⟨L,low⟩ := few_carries hp k (2*C) (by dsimp [k]; omega)
    refine ⟨L, fun X hX => ?_⟩
    let high := (Icc 1 (X/q)).image (q*·)
    have budget : 2*C*high.card ≤ X := calc
      _ ≤ 2*C*(X/q) := Nat.mul_le_mul_left _ (by simpa [high, Nat.card_Icc] using
            (card_image_le (s := Icc 1 (X/q)) (f := (q*·))))
      _ ≤ q*(X/q) := Nat.mul_le_mul_right _ hq
      _ ≤ X := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self X q
    apply double_bound _ budget (low X hX)
    apply (card_le_card ?_).trans (card_union_le high _)
    intro x hx
    obtain ⟨hr,hpos,_,hfail⟩ := mem_filter.mp hx
    by_cases hv : k ≤ x.factorization p
    · have hd : q ∣ x := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hv
      have hm := Nat.div_mul_cancel hd
      apply mem_union_left _ (mem_image.mpr ⟨x/q,mem_Icc.mpr ⟨?_,?_⟩,?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos hp.pos k)
      · exact Nat.div_le_div_right (mem_range.mp hr).le
      · exact (Nat.mul_comm ..).trans hm
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega⟩)
  · refine ⟨0,fun X _ => ?_⟩
    have he : (range X).filter (Failure p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hp (mem_filter.mp hx).2.2.1
    simp [he]

private theorem bounded_rare (b C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (fun x => ∃ p < b, Failure p x)).card ≤ X := by
  induction b generalizing C with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨L,hL⟩ := ih (2*C)
    obtain ⟨M,hM⟩ := fixed_rare b (2*C)
    refine ⟨max L M, fun X hX => ?_⟩
    apply double_bound _ (hL X ((le_max_left ..).trans hX)) (hM X ((le_max_right ..).trans hX))
    apply (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hr,p,hp,h⟩ := mem_filter.mp hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,hlt,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

/-- Endpoints with a deficient repeated prime above 17 have upper density zero. -/
private theorem repeated_rare (C : ℕ) : ∃ L : ℕ, ∀ X ≥ L,
    C * ((range X).filter (fun x => 0 < x ∧ ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p^2 ∣ x ∧
      x.centralBinom.factorization p < x.factorization p)).card ≤ X := by
  let T := 2*C+1
  obtain ⟨L,bounded⟩ := bounded_rare (T+1) (2*C)
  refine ⟨L,fun X hX => ?_⟩
  obtain ⟨E,hcard,cover⟩ := square_sites X T (by dsimp [T]; omega)
  have budget : 2*C*E.card ≤ X := calc
    _ ≤ 2*C*(X/T) := Nat.mul_le_mul_left _ hcard
    _ ≤ T*(X/T) := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
    _ ≤ X := by simpa only [Nat.mul_comm T] using Nat.div_mul_le_self X T
  apply double_bound _ (bounded X hX) budget
  apply (card_le_card ?_).trans (card_union_le _ E)
  intro x hx
  obtain ⟨hr,hpos,p,hp,_,hsq,hfail⟩ := mem_filter.mp hx
  by_cases hcut : p ≤ T
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,by omega,hpos,hp,hfail⟩)
  · exact mem_union_right _ (cover x (mem_range.mp hr) hpos p (by omega) hsq)

private noncomputable def smallTail (X h : ℕ) := (range X).filter fun x => ∃ p : ℕ,
  p.Prime ∧ 17 < p ∧ p^h ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom
private noncomputable def repeatTail (X : ℕ) := (range X).filter fun x => 0 < x ∧ ∃ p : ℕ,
  p.Prime ∧ 17 < p ∧ p^2 ∣ x ∧ x.centralBinom.factorization p < x.factorization p

/-- Sum the digit-box bound over disjoint logarithm levels. -/
private theorem small_tail_bound (X h : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h) :
    ((smallTail X h).card : ℝ) ≤ (152/9:ℝ)*X*(10/19:ℝ)^(h-1) := by
  let P := fun j => (range (X+1)).filter fun p => p.Prime ∧ 17 < p ∧ Nat.log p X = j
  let M := fun p => (range X).filter fun x => p ∣ x ∧ ¬p ∣ x.centralBinom
  let K := range (X+1)
  let U := fun k => (P (h+k)).biUnion M
  have incl : smallTail X h ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX,p,hp,hb,hpow,hd,hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X-h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hb,by omega⟩,mem_filter.mpr ⟨hxX,hd,hno⟩⟩⟩
  let r : ℝ := 10/19
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8*X*r^(h-1)*r^k := by
    let j := h+k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=P j) (t:=M))
      _ ≤ ∑ p ∈ P j, (2*(X:ℝ)*r^(j-1))*(1/(p:ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_,hp,hb,he⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2*(X:ℝ)/p)*r^(j-1) := digit_tail X p j hp hb hj hpow
          _ = _ := by ring
      _ = (2*(X:ℝ)*r^(j-1)) * ∑ p ∈ P j, (1:ℝ)/p := (mul_sum ..).symm
      _ ≤ (2*(X:ℝ)*r^(j-1))*4 := mul_le_mul_of_nonneg_left (prime_shell X j hX hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j-1 = h-1+k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)).sum_le_tsum K
    (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc ((smallTail X h).card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s:=K) (t:=U))
    _ ≤ ∑ k ∈ K, 8*X*r^(h-1)*r^k := sum_le_sum fun k _ => shell k
    _ = 8*X*r^(h-1)* ∑ k ∈ K, r^k := (mul_sum ..).symm
    _ ≤ 8*X*r^(h-1)*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by dsimp [r]; ring

/-- Each exceptional index goes into one of the three single-integer sets. -/
private theorem shifted_bound (X r b₀ : ℕ) (hb₀ : 17 < b₀) :
    ((range X).filter (fun b => ∃ p : ℕ, p.Prime ∧ p^(r+1) ≤ 2*X ∧
      (b+1).centralBinom.factorization p < (b+1).factorization p)).card ≤
    ((range (2*X)).filter (fun x => ∃ p < b₀, Failure p x)).card +
      (smallTail (2*X) (r+1)).card + (repeatTail (2*X)).card := by
  classical
  let A := (range (2*X)).filter fun x => ∃ p < b₀, Failure p x
  let B := smallTail (2*X) (r+1)
  let C := repeatTail (2*X)
  have bound : (A ∪ B ∪ C).card ≤ A.card+B.card+C.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  apply le_trans _ bound
  apply card_le_card_of_injOn (fun b => b+1)
  · intro b hb
    obtain ⟨hb,p,hp,hcut,hfail⟩ := mem_filter.mp hb
    have hx := mem_range.mp hb
    have hr : b+1 ∈ range (2*X) := mem_range.mpr (by omega)
    by_cases hl : p < b₀
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,p,hl,Nat.succ_pos b,hp,hfail⟩))
    by_cases hsq : p^2 ∣ b+1
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,Nat.succ_pos b,p,hp,by omega,hsq,hfail⟩)
    have hv : (b+1).factorization p < 2 := lt_of_not_ge (fun h =>
      hsq ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero b)).mpr h))
    have hd : p ∣ b+1 := (hp.dvd_iff_one_le_factorization (by omega : b+1 ≠ 0)).mpr (by omega)
    have hno : ¬p ∣ (b+1).centralBinom := fun h => by
      have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero (b+1)) h
      omega
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,p,hp,by omega,hcut,hd,hno⟩))
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

end ShiftedPrimeTail

open ShiftedPrimeTail Finset Filter
open scoped Classical

private theorem shifted_estimate :
  ∀ D : ℕ, ∃ r M : ℕ, 2 ≤ r ∧ ∀ X ≥ M, D *
    ((range X).filter fun b => ∃ p : ℕ, p.Prime ∧ p ^ (r + 1) ≤ 2 * X ∧
      (b + 1).centralBinom.factorization p < (b + 1).factorization p).card ≤ X := by
  classical
  intro D
  let C := 6*D
  have hz : Tendsto (fun j : ℕ => ((C:ℝ)*(152/9))*(10/19:ℝ)^j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 10/19)
      (by norm_num : (10/19:ℝ) < 1)).const_mul ((C:ℝ)*(152/9))
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hz.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  obtain ⟨L,hL⟩ := bounded_rare 18 C
  obtain ⟨W,hW⟩ := repeated_rare C
  refine ⟨j+2,max 2 (max L W),by omega,?_⟩
  intro X hX
  let Y := 2*X
  have hY : 2 ≤ Y := by dsimp [Y]; omega
  have ha := hL Y (by dsimp [Y]; omega)
  have hc := hW Y (by dsimp [Y]; omega)
  change C*(repeatTail Y).card ≤ Y at hc
  have small := small_tail_bound Y (j+2+1) hY (by omega)
  have coef : ((C:ℝ)*(152/9))*(10/19:ℝ)^((j+2+1)-1) ≤ 1 := (hj (j+2) (by omega)).le
  have hb : C*(smallTail Y (j+2+1)).card ≤ Y := by
    exact_mod_cast (show (C:ℝ)*(smallTail Y (j+2+1)).card ≤ Y by
      calc _ ≤ (C:ℝ)*((152/9:ℝ)*Y*(10/19:ℝ)^((j+2+1)-1)) := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg C)
           _ = (((C:ℝ)*(152/9))*(10/19:ℝ)^((j+2+1)-1))*Y := by ring
           _ ≤ 1*(Y:ℝ) := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg Y)
           _ = _ := one_mul _)
  have h := Nat.mul_le_mul_left C (shifted_bound X (j+2) 18 (by decide))
  rw [Nat.mul_add,Nat.mul_add] at h
  have total := h.trans (Nat.add_le_add (Nat.add_le_add ha hb) hc)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<6)
  simpa only [C,Y,Nat.mul_assoc,show 2*X+2*X+2*X=6*X by omega] using total

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3.H2 := by
  classical
  intro D
  obtain ⟨r,M,_,h⟩ := shifted_estimate D
  refine ⟨r+1,by omega,M,?_⟩
  intro N hN
  let F := (range N).filter fun b => ∃ p : ℕ, p.Prime ∧ p^(r+1) ≤ 2*N ∧
    (b+1).centralBinom.factorization p < (b+1).factorization p
  refine ⟨F.image (fun b => b+1), (Nat.mul_le_mul_left D card_image_le).trans (h N hN),?_⟩
  intro m hm hmN hout p hp hpow
  by_contra! hfail
  apply hout
  have heq : m-1+1=m := by omega
  refine mem_image.mpr ⟨m-1,mem_filter.mpr ⟨mem_range.mpr (by omega),p,hp,by omega,?_⟩,heq⟩
  simpa only [heq] using hfail
