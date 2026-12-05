import FormalConjectures.ErdosProblems.«396»
import Mathlib

/-!
The polynomial cutoff can be paired with a density threshold of order
`w / 2^(d-1)` on the primes above it. The factorial log budget and the carry
boxes adapt @mijuny's eighteen-term proof. A factorial at the smaller prime cutoff
removes the extra factor of d from the sufficient density. Prime factors near the upper edge of the cutoff lie in one multiplicative
band, whose log-weighted reciprocal sum is bounded using Chebyshev's
estimate. Away from that band, full blocks or an extra digit lower the
sufficient density. When d is at least 128, a dyadic estimate on three
levels of primes and the extra carry decay at deeper levels reduces
the coefficient further. The square cover and offset lemmas follow @physbuzz.
-/

namespace OMA.R_Erdos396_erdos_396_R12

open Finset Filter
open scoped Classical Topology

private noncomputable def fixedBad (w N p : ℕ) := (range N).filter (fun n => w ≤ n ∧
    n.centralBinom.factorization p < (n.descFactorial w).factorization p)

private noncomputable def smallBad (w N d : ℕ) := (range N).filter (fun n => w ≤ n ∧
    ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p)

private noncomputable def largeGood (w N d : ℕ) := (range N).filter (fun n => w ≤ n ∧
    ∀ p : ℕ, p.Prime → N < p^d → p ∣ n.descFactorial w → p ∣ n.centralBinom)

private def densityMultiplier (d : ℕ) : ℕ := if 128≤d then 14 else 51

/-- Failures at a fixed prime have density zero, for each fixed width. -/
def H1 : Prop := ∀ w p K : ℕ, p.Prime → 0 < K → ∃ L, ∀ N ≥ L, K*(fixedBad w N p).card ≤ N

/-- For each width, one cutoff exponent d at least five suffices if the
upper-prime density condition holds at arbitrarily large cutoffs. -/
def H2 : Prop := ∀ w : ℕ, 0 < w → ∃ d ≥ 5, ∀ L : ℕ, ∃ N ≥ L,
    (densityMultiplier d*w+24)*N < 32*2^(d-1)*(largeGood w N d).card

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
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

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
private theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

private theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
private theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

private lemma kummer_carry_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      n.centralBinom.factorization p := by
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]

private lemma mod_hit_bound (N q c : ℕ) :
    ((Finset.range N).filter (fun n => n % q = c)).card ≤ N / q + 1 := by
  refine (Finset.card_le_card_of_injOn (fun n => n / q)
    (s := (Finset.range N).filter (fun n => n % q = c))
    (t := Finset.range (N / q + 1)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro n hn
    dsimp only
    have hlt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
  · intro a ha b hb hdiv
    have hma := (Finset.mem_filter.mp ha).2
    have hmb := (Finset.mem_filter.mp hb).2
    have ea := (Nat.div_add_mod a q).symm
    have eb := (Nat.div_add_mod b q).symm
    dsimp only at hdiv
    rw [hdiv, hma, ← hmb] at ea
    exact ea.trans eb.symm

private def smallDigitBox (p : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 => ((range (p/2+1)) ×ˢ smallDigitBox p s).image (fun z => z.1 + p*z.2)

private lemma box_size (p s : ℕ) : (smallDigitBox p s).card ≤ (p/2+1)^s := by
  induction s with
  | zero => simp [smallDigitBox]
  | succ s ih =>
    calc
      _ ≤ _ := card_image_le
      _ = (p/2+1) * (smallDigitBox p s).card := by rw [card_product,card_range]
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

private lemma no_carries {p n : ℕ} (hp : p.Prime) (h : ¬p ∣ n.centralBinom) (j : ℕ) :
    2*(n % p^(j+1)) < p^(j+1) := by
  by_contra! hc
  have hpow := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  have hmem : j+1 ∈ (Icc 1 (Nat.log p (2*n))).filter (fun u => p^u ≤ 2*(n%p^u)) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.le_log_of_pow_le hp.one_lt hpow⟩,hc⟩
  exact h (Nat.dvd_of_factorization_pos (lt_of_lt_of_le (card_pos.mpr ⟨_,hmem⟩)
    (kummer_carry_le_centralBinom hp)).ne')

private lemma drop_digit {p n : ℕ} (_hp : 0 < p) (h : ∀ j : ℕ, 2*(n%p^(j+1)) < p^(j+1)) :
    ∀ j : ℕ, 2*((n/p)%p^(j+1)) < p^(j+1) := by
  intro j
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  have hh := h (j+1)
  rw [pow_succ' p (j+1),Nat.mod_mul] at hh
  nlinarith only [hh,Nat.zero_le (n%p)]

private lemma in_box {p n : ℕ} (hp : 0 < p) (h : ∀ j : ℕ, 2*(n%p^(j+1)) < p^(j+1)) (s : ℕ) :
    n%p^s ∈ smallDigitBox p s := by
  induction s generalizing n with
  | zero => simp [smallDigitBox, Nat.mod_one]
  | succ s ih =>
    have h0 := h 0
    simp only [zero_add,pow_one] at h0
    rw [pow_succ',Nat.mod_mul]
    exact mem_image.mpr ⟨(n%p,n/p%p^s),mem_product.mpr
      ⟨mem_range.mpr (by omega),ih (drop_digit hp h)⟩,rfl⟩

private def hit (N p i : ℕ) := (range N).filter (fun n => n%p=i ∧ ¬ p ∣ n.centralBinom)

/-- A partial block with at most h+1 admissible top digits costs at most
four thirds of its proportional share of a full block, with rounding. -/
private theorem block_ratio (p c h blocks : ℕ) (hc : p ≤ 2*c) (hb : 1 ≤ blocks) :
    3*p*(blocks*c + min c (h+1)) ≤ 4*c*(blocks*p+h) + 6*c := by
  have contribution : p * min c (h+1) ≤ c*min p (2*h)+2*c := by
    by_cases hh : 2*h ≤ p
    · rw [min_eq_right hh]
      calc
        _ ≤ p*(h+1) := Nat.mul_le_mul_left _ (min_le_right _ _)
        _ ≤ (2*c)*(h+1) := Nat.mul_le_mul_right _ hc
        _ = _ := by ring
    · rw [min_eq_left (by omega : p ≤ 2*h)]
      calc
        _ ≤ p*c := Nat.mul_le_mul_left _ (min_le_left _ _)
        _ ≤ _ := by rw [mul_comm]; omega
  have slope : 3*min p (2*h) ≤ p+4*h := by
    by_cases hh : 2*h ≤ p
    · rw [min_eq_right hh]
      omega
    · rw [min_eq_left (by omega : p ≤ 2*h)]
      omega
  calc
    _ = 3*(c*(blocks*p) + p*min c (h+1)) := by ring
    _ ≤ 3*(c*(blocks*p) + (c*min p (2*h)+2*c)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left contribution _)
    _ = c*(3*(blocks*p)+3*min p (2*h))+6*c := by ring
    _ ≤ c*(3*(blocks*p)+(p+4*h))+6*c :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left slope _)) _
    _ ≤ c*(4*(blocks*p+h))+6*c := by
      gcongr
      have hbp : p ≤ blocks*p := by
        simpa only [one_mul] using Nat.mul_le_mul_right p hb
      omega
    _ = _ := by ring

/-- Count endpoints with a prescribed units digit and s+1 low-half digits
above it, including the incomplete final block in the interval. -/
private theorem count_partial (p s N i : ℕ) (hp : 2 ≤ p) (hN : p^(s+2) ≤ N) :
    let c := p/2+1
    let W := p^(s+1)
    let good := (range N).filter (fun n => n%p=i ∧
      n/p%p^s ∈ smallDigitBox p s ∧ n/W%p<c)
    3*p^(s+2)*good.card ≤ (4*N+6*W)*c^(s+1) := by
  intro c W good
  have hc : 0 < c := by dsimp [c]; omega
  have hW : 0 < W := pow_pos (by omega) _
  have hcp : p ≤ 2*c := by dsimp [c]; omega
  have hpow : p^(s+2) = W*p := by dsimp [W]; rw [pow_succ]
  let blocks := N/W/p
  let last := N/W%p
  let slots := blocks*c + min c (last+1)
  let rank := fun n => (c*(n/W/p) + n/W%p, n/p%p^s)
  have ndiv : N/W = p*blocks+last := by
    exact (Nat.div_add_mod (N/W) p).symm
  have hblocks : 1 ≤ blocks := by
    change 0 < N/W/p
    rw [Nat.div_div_eq_div_mul,←hpow]
    exact Nat.div_pos hN (pow_pos (by omega) _)
  have hpay : W*(blocks*p+last) ≤ N := by
    rw [mul_comm blocks p,←ndiv,mul_comm]
    exact Nat.div_mul_le_self ..
  have hcard : good.card ≤ slots*c^s := by
    refine le_trans (b := (range slots ×ˢ smallDigitBox p s).card) ?_ ?_
    · apply Finset.card_le_card_of_injOn rank
      · intro n hn
        obtain ⟨hnN,_,hd,hTop⟩ := mem_filter.mp hn
        refine mem_product.mpr ⟨mem_range.mpr ?_,hd⟩
        dsimp [rank]
        have hquot : n/W ≤ N/W := Nat.div_le_div_right (mem_range.mp hnN).le
        have hsub : n/W/p ≤ blocks := Nat.div_le_div_right hquot
        by_cases hlt : n/W/p < blocks
        · have hl : c*(n/W/p+1) ≤ c*blocks := Nat.mul_le_mul_left c (by omega)
          dsimp [slots]
          rw [Nat.mul_add,Nat.mul_one] at hl
          rw [mul_comm blocks c]
          omega
        · have he : n/W/p=blocks := le_antisymm hsub (by omega)
          have left : p*blocks+n/W%p = n/W := by
            rw [←he]
            exact Nat.div_add_mod ..
          have hdigit : n/W%p < min c (last+1) := lt_min hTop (by omega)
          rw [he]
          simpa only [slots,mul_comm blocks c,Nat.add_lt_add_iff_left] using
            Nat.add_lt_add_left hdigit (c*blocks)
      · intro x hx y hy eq
        obtain ⟨_,xunit,xlow,xtop⟩ := mem_filter.mp hx
        obtain ⟨_,yunit,ylow,ytop⟩ := mem_filter.mp hy
        have eqFirst : c*(x/W/p)+x/W%p = c*(y/W/p)+y/W%p := congrArg Prod.fst eq
        have hsameTop : x/W%p=y/W%p := by
          have := congrArg (· % c) eqFirst
          rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt xtop, Nat.mod_eq_of_lt ytop] at this
        have hsameBlock : x/W/p=y/W/p := by
          have := congrArg (· / c) eqFirst
          rwa [Nat.mul_add_div hc,Nat.mul_add_div hc,Nat.div_eq_of_lt xtop,
            Nat.div_eq_of_lt ytop,Nat.add_zero,Nat.add_zero] at this
        have hsameQuot : x/W=y/W := by
          calc
            _ = p*(x/W/p)+x/W%p := (Nat.div_add_mod _ _).symm
            _ = p*(y/W/p)+y/W%p := by rw [hsameBlock,hsameTop]
            _ = _ := Nat.div_add_mod _ _
        have hsameLow : x%W=y%W := by
          have h := congrArg Prod.snd eq
          change x/p%p^s=y/p%p^s at h
          change x%(p^(s+1))=y%(p^(s+1))
          rw [pow_succ',Nat.mod_mul,Nat.mod_mul,xunit,yunit,h]
        calc
          _ = W*(x/W)+x%W := (Nat.div_add_mod _ _).symm
          _ = W*(y/W)+y%W := by rw [hsameQuot,hsameLow]
          _ = _ := Nat.div_add_mod _ _
    · rw [card_product,card_range]
      exact Nat.mul_le_mul_left _ (box_size p s)
  calc
    _ ≤ 3*p^(s+2)*(slots*c^s) := Nat.mul_le_mul_left _ hcard
    _ = (3*p*slots)*(W*c^s) := by rw [hpow]; ring
    _ ≤ (4*c*(blocks*p+last)+6*c)*(W*c^s) :=
      Nat.mul_le_mul_right _ (block_ratio p c last blocks hcp hblocks)
    _ = (4*(W*(blocks*p+last))+6*W)*c^(s+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpay) _)

/-- Legendre’s formula bounds the first-power contributions by the log of the factorial. -/
private lemma prime_budget (N : ℕ) (_hN : 0 < N) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N/p : ℕ):ℝ)*Real.log p ≤ (N:ℝ)*Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) : ((N/p : ℕ):ℝ)*Real.log p ≤ (f.factorization p : ℝ)*Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N/p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl,Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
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


/-- Use the factorial of a fixed multiple of the largest prime in the
cutoff. The rounding and change of logarithm each cost a factor at most 17/16. -/
private theorem cutoff_prime_budget (N d : ℕ) (hN : 2 ≤ N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 16^16 ≤ p ∧ p^d ≤ N) :
    256*(d:ℝ)*(∑ p ∈ P, ((N:ℝ)/p)*Real.log p) ≤ 289*(N:ℝ)*Real.log N := by
  classical
  by_cases hempty : P = ∅
  · subst P
    simp only [sum_empty, mul_zero]
    positivity
  have hnP : P.Nonempty := nonempty_iff_ne_empty.mpr hempty
  let X := P.max' hnP
  let M := 16*X
  have hXmem : X ∈ P := max'_mem P hnP
  have hX16 : 16^16 ≤ X := (hP X hXmem).2.1
  have hXpos : 0 < X := (hP X hXmem).1.pos
  have mpos : 0 < M := by dsimp [M]; omega
  have subset : P ⊆ M.factorial.primeFactors := by
    intro p hp
    have hpx : p ≤ X := le_max' P p hp
    have hpm : p ≤ M := by dsimp [M]; omega
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1,
      Nat.dvd_factorial (hP p hp).1.pos hpm, Nat.factorial_ne_zero _⟩
  have each (p : ℕ) (hp : p ∈ P) :
      (16*(M:ℝ))*(((N:ℝ)/p)*Real.log p) ≤
        (17*(N:ℝ))*(((M/p : ℕ):ℝ)*Real.log p) := by
    have hpp := (hP p hp).1
    have hpx : p ≤ X := le_max' P p hp
    have sixteen : 16 ≤ M/p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by
      dsimp [M]
      omega)
    have hround : 16*M ≤ 17*(p*(M/p)) := by
      have hm : M ≤ p*(M/p)+p := by
        have ht := Nat.mod_lt M hpp.pos
        have he := Nat.div_add_mod M p
        omega
      calc
        16*M ≤ 16*(p*(M/p)+p) := by omega
        _ = p*(16*(M/p)+16) := by ring
        _ ≤ p*(17*(M/p)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hcast : (16*(M:ℝ))*((N:ℝ)/p) ≤ (17*(N:ℝ))*((M/p:ℕ):ℝ) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by exact_mod_cast hpp.pos : (0:ℝ)<p)).mpr
      exact_mod_cast (calc
        (16*M)*N ≤ (17*(p*(M/p)))*N := Nat.mul_le_mul_right _ hround
        _ = (17*N)*(M/p)*p := by ring)
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcast hl
  have sums : (16*(M:ℝ))*(∑ p ∈ P, ((N:ℝ)/p)*Real.log p) ≤
      (17*(N:ℝ))*((M:ℝ)*Real.log M) := calc
    _ = ∑ p ∈ P, (16*(M:ℝ))*(((N:ℝ)/p)*Real.log p) := mul_sum ..
    _ ≤ ∑ p ∈ P, (17*(N:ℝ))*(((M/p:ℕ):ℝ)*Real.log p) := sum_le_sum each
    _ = (17*(N:ℝ))*(∑ p ∈ P, ((M/p:ℕ):ℝ)*Real.log p) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_budget M mpos P subset) (by positivity)
  have cancel : 16*(∑ p ∈ P, ((N:ℝ)/p)*Real.log p) ≤ 17*(N:ℝ)*Real.log M := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast mpos : (0:ℝ) < M)
    calc
      _ = (16*(M:ℝ))*(∑ p ∈ P, ((N:ℝ)/p)*Real.log p) := by ring
      _ ≤ (17*(N:ℝ))*((M:ℝ)*Real.log M) := sums
      _ = _ := by ring
  have hXReal : (0:ℝ) < X := by exact_mod_cast hXpos
  have logX : 16*Real.log (16:ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < 16^16)
      (show (16:ℝ)^16 ≤ X by exact_mod_cast hX16)
    simpa [Real.log_pow] using h
  have logM : 16*Real.log M ≤ 17*Real.log X := by
    have hm : (M:ℝ) = 16*X := by dsimp [M]; push_cast; rfl
    rw [hm, Real.log_mul (by norm_num) hXReal.ne']
    linarith
  have cut : (d:ℝ)*Real.log X ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hXReal _) (by exact_mod_cast (hP X hXmem).2.2)
  calc
    _ = (16*(d:ℝ))*(16*(∑ p ∈ P, ((N:ℝ)/p)*Real.log p)) := by ring
    _ ≤ (16*(d:ℝ))*(17*(N:ℝ)*Real.log M) := mul_le_mul_of_nonneg_left cancel (by positivity)
    _ = (17*(N:ℝ)*(d:ℝ))*(16*Real.log M) := by ring
    _ ≤ (17*(N:ℝ)*(d:ℝ))*(17*Real.log X) := mul_le_mul_of_nonneg_left logM (by positivity)
    _ = (289*(N:ℝ))*((d:ℝ)*Real.log X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cut (by positivity)

private theorem carry_decay {p d s : ℕ} (hd : 2 ≤ d) (hp : 64*d+6 ≤ p)
    (hs : d-1 ≤ s) :
    16*2^(d-1)*(s+2)*(p/2+1)^s ≤ 17*(d+1)*p^s := by
  let r : ℝ := ((p/2+1:ℕ):ℝ)/p
  have ppos : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
  have rr : 0 ≤ r := by dsimp [r]; positivity
  have twoC : (2:ℝ)*((p/2+1:ℕ):ℝ) ≤ (p:ℝ)+2 := by
    exact_mod_cast (show 2*(p/2+1)≤p+2 by omega)
  have rq : r ≤ 2/3 := by
    apply (div_le_iff₀ ppos).mpr
    have large : (6:ℝ) ≤ p := by exact_mod_cast (show 6≤p by omega)
    linarith
  have rt : 2*r ≤ 1+2/(p:ℝ) := by
    dsimp [r]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ppos).mpr
    have eq : (1+2/(p:ℝ))*(p:ℝ) = (p:ℝ)+2 := by field_simp
    rwa [eq]
  have step (j : ℕ) : ((j+1:ℕ):ℝ)+2 = (j:ℝ)+3 := by push_cast; ring
  have decay : Antitone (fun j : ℕ => ((j:ℝ)+2)*r^j) := by
    apply antitone_nat_of_succ_le
    intro j
    change (((j+1:ℕ):ℝ)+2)*r^(j+1) ≤ ((j:ℝ)+2)*r^j
    rw [step, pow_succ]
    calc
      _ = (((j:ℝ)+3)*r)*r^j := by ring
      _ ≤ (((j:ℝ)+2))*r^j := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg rr _)
        calc
          _ ≤ ((j:ℝ)+3)*(2/3) := mul_le_mul_of_nonneg_left rq (by positivity)
          _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have exp_bound : Real.exp (1/32:ℝ) ≤ 17/16 := by
    have lower : (31/32:ℝ) ≤ Real.exp (-1/32) := by
      have h := Real.add_one_le_exp (-1/32:ℝ)
      linarith
    have scaled := mul_le_mul_of_nonneg_right lower (Real.exp_pos (1/32:ℝ)).le
    have both : Real.exp (-1/32:ℝ)*Real.exp (1/32:ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [both] at scaled
    linarith
  have exponent : (((d-1:ℕ):ℝ)*(2/(p:ℝ))) ≤ 1/32 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ppos).mpr
    have hp' : (64:ℝ)*(d:ℝ)+6 ≤ p := by exact_mod_cast hp
    have hle : ((d-1:ℕ):ℝ) ≤ d := by exact_mod_cast (Nat.sub_le d 1)
    linarith
  have branch : (2*r)^(d-1) ≤ 17/16 := calc
    _ ≤ (1+2/(p:ℝ))^(d-1) := pow_le_pow_left₀ (by positivity) rt _
    _ ≤ (Real.exp (2/(p:ℝ)))^(d-1) := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp (2/(p:ℝ))) _
    _ = Real.exp (((d-1:ℕ):ℝ)*(2/(p:ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1/32) := Real.exp_le_exp.mpr exponent
    _ ≤ 17/16 := exp_bound
  have dcast : ((d-1:ℕ):ℝ)+2=(d:ℝ)+1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    ring
  have compare : (2:ℝ)^(d-1)*((s:ℝ)+2)*r^s ≤ (17/16)*((d:ℝ)+1) := calc
    _ = 2^(d-1)*(((s:ℝ)+2)*r^s) := by ring
    _ ≤ 2^(d-1)*(((((d-1:ℕ):ℝ))+2)*r^(d-1)) :=
      mul_le_mul_of_nonneg_left (decay hs) (by positivity)
    _ = ((d:ℝ)+1)*(2*r)^(d-1) := by rw [dcast,mul_pow]; ring
    _ ≤ ((d:ℝ)+1)*(17/16) := mul_le_mul_of_nonneg_left branch (by positivity)
    _ = _ := mul_comm ..
  dsimp [r] at compare
  rw [div_pow, ← mul_div_assoc] at compare
  have cleared := (div_le_iff₀ (pow_pos ppos s)).mp compare
  have out : (16:ℝ)*2^(d-1)*((s:ℝ)+2)*((p/2+1:ℕ):ℝ)^s ≤
      17*((d:ℝ)+1)*(p:ℝ)^s := by linarith
  exact_mod_cast out

private lemma hit_partial {p N : ℕ} (hp : p.Prime) (s i : ℕ) (hs : 1 ≤ s)
    (hcut : p^(s+1) ≤ N) :
    3*p^(s+1)*(hit N p i).card ≤ (4*N+6*p^s)*(p/2+1)^s := by
  obtain ⟨l,hl⟩ : ∃ l, s=l+1 := ⟨s-1,by omega⟩
  subst s
  let low := (range N).filter (fun n =>
    n%p=i ∧ n/p%p^l ∈ smallDigitBox p l ∧ n/p^(l+1)%p < p/2+1)
  have cover : hit N p i ⊆ low := by
    intro n hn
    obtain ⟨hr,hu,hnd⟩ := mem_filter.mp hn
    have hc := no_carries hp hnd
    have top : n/p^(l+1)%p < p/2+1 := by
      have h := hc (l+1)
      rw [pow_succ, Nat.mod_mul] at h
      have scaled : p^(l+1)*(2*(n/p^(l+1)%p)) < p^(l+1)*p := by
        nlinarith only [h,Nat.zero_le (n%p^(l+1))]
      have small := Nat.lt_of_mul_lt_mul_left scaled
      omega
    exact mem_filter.mpr ⟨hr,hu,in_box hp.pos (drop_digit hp.pos hc) l,top⟩
  exact (Nat.mul_le_mul_left _ (card_le_card cover)).trans
    (count_partial p l N i hp.two_le hcut)

private theorem hit_scaled {p N d : ℕ} (hp : p.Prime) (hd : 2 ≤ d)
    (side : 64*d+6 ≤ p) (hcut : p^d ≤ N) (i : ℕ) :
    (768:ℝ)*2^(d-1)*(hit N p i).card*Real.log N ≤
      (1105*(d+1):ℝ)*((N:ℝ)/p)*Real.log p := by
  let s := Nat.log p N - 1
  let K : ℕ := 2^(d-1)
  let c := p/2+1
  let A := (hit N p i).card
  have hdlog := Nat.le_log_of_pow_le hp.one_lt hcut
  have hslog : Nat.log p N = s+1 := by dsimp [s]; omega
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hNpos : 0 < N := (pow_pos hp.pos d).trans_le hcut
  have hpow : p^(s+1) ≤ N := hslog ▸ Nat.pow_log_le_self p hNpos.ne'
  have hstep : 16*K*(s+2)*c^s ≤ 17*(d+1)*p^s :=
    carry_decay hd side (show d-1 ≤ s by dsimp [s]; omega)
  have count : 3*p^(s+1)*A ≤ (4*N+6*p^s)*c^s := hit_partial hp s i hs hpow
  have sexp : 96*p^s ≤ N := by
    calc
      _ ≤ p*p^s := Nat.mul_le_mul_right _ (by omega)
      _ = p^(s+1) := by rw [pow_succ']
      _ ≤ N := hpow
  have rounded : 16*(4*N+6*p^s) ≤ 65*N := by omega
  have sharp : 48*p^(s+1)*A ≤ 65*N*c^s := calc
    _ = 16*(3*p^(s+1)*A) := by ring
    _ ≤ 16*((4*N+6*p^s)*c^s) := Nat.mul_le_mul_left _ count
    _ = (16*(4*N+6*p^s))*c^s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ rounded
  have scaled : 768*K*(s+2)*A*p ≤ 1105*(d+1)*N := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos s)
    calc
      _ = (16*K*(s+2))*(48*p^(s+1)*A) := by rw [pow_succ]; ring
      _ ≤ (16*K*(s+2))*(65*N*c^s) := Nat.mul_le_mul_left _ sharp
      _ = (65*N)*(16*K*(s+2)*c^s) := by ring
      _ ≤ (65*N)*(17*(d+1)*p^s) := Nat.mul_le_mul_left _ hstep
      _ = _ := by ring
  have hupper : N < p^(s+2) := by
    simpa [hslog] using (Nat.lt_pow_succ_log_self hp.one_lt N)
  have hlog : Real.log N ≤ ((s:ℝ)+2)*Real.log p := by
    have := Real.log_le_log (by exact_mod_cast hNpos)
      (show (N:ℝ) ≤ (p:ℝ)^(s+2) by exact_mod_cast hupper.le)
    simpa [Real.log_pow] using this
  have hc : (768:ℝ)*(K:ℝ)*((s:ℝ)+2)*(A:ℝ) ≤ (1105*(d+1):ℝ)*((N:ℝ)/p) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
    exact_mod_cast scaled
  have hK : (K:ℝ) = (2:ℝ)^(d-1) := by dsimp [K]; push_cast; rfl
  rw [← hK]
  change (768:ℝ)*(K:ℝ)*(A:ℝ)*Real.log N ≤ _
  calc
    _ ≤ (768:ℝ)*(K:ℝ)*(A:ℝ)*(((s:ℝ)+2)*Real.log p) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 768) (Nat.cast_nonneg K)) (Nat.cast_nonneg A))
    _ = (768:ℝ)*(K:ℝ)*((s:ℝ)+2)*(A:ℝ)*Real.log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hp.one_le))

private theorem full_blocks {p N : ℕ} (hp : p.Prime) (s i : ℕ) :
    (hit N p i).card ≤ (N/p^(s+1)+1)*(p/2+1)^s := by
  let f := fun n : ℕ => (n/p^(s+1),(n/p)%p^s)
  let R := (range (N/p^(s+1)+1)) ×ˢ smallDigitBox p s
  have val {n : ℕ} (hn : n ∈ hit N p i) :
      n = p*(p^s*(f n).1+(f n).2)+i := by
    obtain ⟨_,hm,_⟩ := mem_filter.mp hn
    dsimp [f]
    rw [pow_succ' p s, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    exact (Nat.div_add_mod n p).symm.trans (by rw [hm])
  calc
    _ ≤ R.card := by
      refine card_le_card_of_injOn f (fun n hn => ?_) (fun a ha b hb eq => ?_)
      · obtain ⟨hr,_,hnd⟩ := mem_filter.mp hn
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_range.mp hr).le)),
          in_box hp.pos (drop_digit hp.pos (no_carries hp hnd)) s⟩
      · rw [val ha,val hb,eq]
    _ = (N/p^(s+1)+1)*(smallDigitBox p s).card := by simp [R]
    _ ≤ _ := Nat.mul_le_mul_left _ (box_size p s)

/-- Away from the upper edge, complete blocks or one extra digit
remove the partial-block factor from the weighted bound. -/
private theorem hit_away_from_edge {p N d : ℕ} (hp : p.Prime) (hd : 5≤d)
    (side : 64*(d+1)+6 ≤ p) (hcut : 16*p^d≤N) (i : ℕ) :
    (256:ℝ)*2^(d-1)*(hit N p i).card*Real.log N ≤
      (289*((d:ℝ)+1))*((N:ℝ)/p)*Real.log p := by
  let s := d-1
  let K : ℕ := 2^s
  let c := p/2+1
  let A := (hit N p i).card
  have ds : s+1=d := by dsimp [s]; omega
  have ppos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have logp := Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p)
  have Npos : 0<N := (Nat.mul_pos (by decide) (pow_pos hp.pos _)).trans_le hcut
  have logN := Real.log_nonneg (by exact_mod_cast Npos : (1:ℝ) ≤ N)
  have kc : (K:ℝ) = (2:ℝ)^(d-1) := by dsimp [K,s]; push_cast; rfl
  rw [← kc]
  change (256:ℝ)*(K:ℝ)*(A:ℝ)*Real.log N ≤ _
  by_cases short : N<p^(d+1)
  · have count : p^d*A ≤ (N+p^d)*c^s := calc
      _ ≤ p^d*((N/p^d+1)*c^s) := Nat.mul_le_mul_left _ (by
        simpa only [ds] using full_blocks (N:=N) hp s i)
      _ = ((N/p^d)*p^d+p^d)*c^s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self ..) _)
    have box : 16*p^d*A ≤ 17*N*c^s := calc
      _ = 16*(p^d*A) := by ring
      _ ≤ 16*((N+p^d)*c^s) := Nat.mul_le_mul_left _ count
      _ = (16*N+16*p^d)*c^s := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have descent := carry_decay (p:=p) (d:=d) (s:=s) (by omega) (by omega) (by rfl)
    have factor : 16*K*c^s≤17*p^s := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<d+1)
      calc
        _ = 16*2^(d-1)*(s+2)*(p/2+1)^s := by dsimp [K,c,s]; rw [show d-1+2=d+1 by omega]; ring
        _ ≤ _ := by simpa only [show s+2=d+1 by omega, mul_assoc, mul_left_comm, mul_comm] using descent
    have strong : 256*K*A*p ≤ 289*N := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos s)
      calc
        _ = (16*K)*(16*p^d*A) := by rw [← ds,pow_succ]; ring
        _ ≤ (16*K)*(17*N*c^s) := Nat.mul_le_mul_left _ box
        _ = (17*N)*(16*K*c^s) := by ring
        _ ≤ (17*N)*(17*p^s) := Nat.mul_le_mul_left _ factor
        _ = _ := by ring
    have realBound : (256:ℝ)*(K:ℝ)*(A:ℝ) ≤ 289*((N:ℝ)/p) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ ppos).mpr
      exact_mod_cast strong
    have logBound : Real.log N ≤ ((d:ℝ)+1)*Real.log p := by
      have le := Real.log_le_log (by exact_mod_cast Npos) (show (N:ℝ) ≤ (p:ℝ)^(d+1) by exact_mod_cast short.le)
      simpa [Real.log_pow] using le
    calc
      _ ≤ (256:ℝ)*(K:ℝ)*(A:ℝ)*(((d:ℝ)+1)*Real.log p) :=
        mul_le_mul_of_nonneg_left logBound (by positivity)
      _ ≤ 289*((N:ℝ)/p)*(((d:ℝ)+1)*Real.log p) :=
        mul_le_mul_of_nonneg_right realBound (by positivity)
      _ = _ := by ring
  · have larger := hit_scaled (p:=p) (N:=N) (d:=d+1) hp (by omega) side (by omega) i
    have rise : (2:ℝ)^(d+1-1)=2*(K:ℝ) := by
      rw [kc,show d+1-1=d by omega,← pow_succ',show d-1+1=d by omega]
    rw [rise] at larger
    have coeff : (1105:ℝ)*((d:ℝ)+1+1) ≤ 6*289*((d:ℝ)+1) := by
      have hd' : (5:ℝ)≤d := by exact_mod_cast hd
      linarith
    have weighted := mul_le_mul_of_nonneg_right coeff (show 0≤((N:ℝ)/p)*Real.log p by positivity)
    push_cast at larger
    change (768:ℝ)*(2*(K:ℝ))*(A:ℝ)*Real.log N ≤ _ at larger
    nlinarith only [larger,weighted]

/-- The primes at the upper edge occupy one multiplicative band, so their
log-weighted reciprocals have a bounded sum. -/
private theorem edge_weight (N d : ℕ) (hd : 0<d) (P : Finset ℕ)
    (good : ∀ p∈P, p.Prime ∧ p^d≤N ∧ N<16*p^d) :
    (∑ p∈P, ((N:ℝ)/p)*Real.log p) ≤ 16*Real.log 4*N := by
  by_cases empty : P=∅
  · subst P
    simp only [sum_empty]
    positivity
  have ne := nonempty_iff_ne_empty.mpr empty
  let X := P.max' ne
  have Xin : X∈P := max'_mem P ne
  have Xpos : 0<X := (good X Xin).1.pos
  have Xreal : (0:ℝ)<X := by exact_mod_cast Xpos
  have primeSub : P ⊆ Nat.primesLE X := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨le_max' P p h,(good p h).1⟩
  have bound (p : ℕ) (h : p∈P) : X ≤ 16*p := by
    by_contra! excess
    have high := Nat.pow_lt_pow_left excess hd.ne'
    have low : 16*p^d ≤ (16*p)^d := by
      rw [mul_pow]
      apply Nat.mul_le_mul_right
      simpa using (Nat.pow_le_pow_right (by decide : 0<(16:ℕ)) (show 1≤d by omega))
    have le := (good X Xin).2.1
    have lt := (good p h).2.2
    omega
  have each (p : ℕ) (h : p∈P) :
      ((N:ℝ)/p)*Real.log p ≤ (16*(N:ℝ)/X)*Real.log p := by
    have pp := (good p h).1
    have pr : (0:ℝ)<p := by exact_mod_cast pp.pos
    have l : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast pp.one_le)
    apply mul_le_mul_of_nonneg_right _ l
    apply (div_le_div_iff₀ pr Xreal).mpr
    have hc : (X:ℝ) ≤ 16*(p:ℝ) := by exact_mod_cast bound p h
    calc
      _ ≤ (N:ℝ)*(16*p) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p∈P,(16*(N:ℝ)/X)*Real.log p := sum_le_sum each
    _ ≤ ∑ p∈Nat.primesLE X,(16*(N:ℝ)/X)*Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg primeSub
      intro p h _
      have p1 := (Nat.mem_primesLE.mp h).2.one_le
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast p1))
    _ = (16*(N:ℝ)/X)*Chebyshev.theta X := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
    _ ≤ (16*(N:ℝ)/X)*(Real.log 4*X) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x Xreal.le) (by positivity)
    _ = _ := by field_simp


/-- A dyadic interval has a bounded log-weighted reciprocal prime sum. -/
private theorem dyadic_weight (N j : ℕ) (S : Finset ℕ)
    (props : ∀ p∈S, p.Prime ∧ 2^j≤p ∧ p<2^(j+1)) :
    (∑ p∈S, ((N:ℝ)/p)*Real.log p) ≤ 4*Real.log 2*N := by
  have sub : S ⊆ Nat.primesLE (2^(j+1)) := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(props p hp).2.2.le,(props p hp).1⟩
  have each (p : ℕ) (hp : p∈S) :
      ((N:ℝ)/p)*Real.log p ≤ ((N:ℝ)/(2:ℝ)^j)*Real.log p := by
    have ppos : (0:ℝ)<p := by exact_mod_cast (props p hp).1.pos
    have low : (2:ℝ)^j≤p := by exact_mod_cast (props p hp).2.1
    have hlog : 0≤Real.log p := Real.log_nonneg (by exact_mod_cast (props p hp).1.one_le)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) low) hlog
  calc
    _ ≤ ∑ p∈S, ((N:ℝ)/(2:ℝ)^j)*Real.log p := sum_le_sum each
    _ ≤ ∑ p∈Nat.primesLE (2^(j+1)), ((N:ℝ)/(2:ℝ)^j)*Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      exact mul_nonneg (by positivity) (Real.log_nonneg (by
        exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))
    _ = ((N:ℝ)/(2:ℝ)^j)*Chebyshev.theta (↑(2^(j+1):ℕ)) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log,mul_sum]
    _ ≤ ((N:ℝ)/(2:ℝ)^j)*(Real.log 4*↑(2^(j+1):ℕ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (by positivity)
    _ = _ := by
      push_cast
      rw [pow_succ,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      field_simp
      ring

/-- The log interval of the shallow primes controls the number of dyadic bands. -/
private theorem slab_weight (N d : ℕ) (hN : 0<N) (P : Finset ℕ)
    (props : ∀ p∈P, p.Prime ∧ p^d≤N ∧ N<p^(d+3)) :
    (d:ℝ)*((d:ℝ)+3)*(∑ p∈P, ((N:ℝ)/p)*Real.log p) ≤
      (N:ℝ)*(12*Real.log N+8*(d:ℝ)*((d:ℝ)+3)*Real.log 2) := by
  by_cases empty : P=∅
  · subst P
    simp only [sum_empty,mul_zero]
    have hl : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hN : (1:ℝ)≤N)
    positivity
  have ne := nonempty_iff_ne_empty.mpr empty
  let low := P.min' ne
  let high := P.max' ne
  let a := Nat.log 2 low
  let b := Nat.log 2 high
  let I := Icc a b
  let row (j : ℕ) := P.filter (fun p => Nat.log 2 p=j)
  have lowmem : low∈P := min'_mem P ne
  have highmem : high∈P := max'_mem P ne
  have ab : a≤b := Nat.log_mono_right (min'_le P high highmem)
  have part : P = I.biUnion row := by
    ext p
    constructor
    · intro h
      refine mem_biUnion.mpr ⟨Nat.log 2 p,mem_Icc.mpr ?_,mem_filter.mpr ⟨h,rfl⟩⟩
      exact ⟨Nat.log_mono_right (min'_le P p h),Nat.log_mono_right (le_max' P p h)⟩
    · intro h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hj).1
  have sep : (I:Set ℕ).PairwiseDisjoint row := by
    intro j _ k _ ne
    apply Finset.disjoint_left.mpr
    intro p hj hk
    exact ne ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)
  have each (j : ℕ) : (∑ p∈row j, ((N:ℝ)/p)*Real.log p) ≤ 4*Real.log 2*N := by
    apply dyadic_weight
    intro p hp
    obtain ⟨pP,eq⟩ := mem_filter.mp hp
    have prime := (props p pP).1
    exact ⟨prime,eq ▸ Nat.pow_log_le_self 2 prime.ne_zero,
      eq ▸ Nat.lt_pow_succ_log_self (by decide) p⟩
  have mass : (∑ p∈P, ((N:ℝ)/p)*Real.log p) ≤ I.card*(4*Real.log 2*N) := calc
    _ = ∑ p∈I.biUnion row, ((N:ℝ)/p)*Real.log p :=
      congrArg (fun S : Finset ℕ => ∑ p∈S, ((N:ℝ)/p)*Real.log p) part
    _ = ∑ j∈I, ∑ p∈row j, ((N:ℝ)/p)*Real.log p := sum_biUnion sep
    _ ≤ ∑ _j∈I, 4*Real.log 2*N := sum_le_sum (fun j _ => each j)
    _ = _ := by simp [nsmul_eq_mul]
  have below : (2:ℝ)^(b*d)≤N := by
    exact_mod_cast ((calc
      (2:ℕ)^(b*d) = (2^b)^d := by rw [pow_mul]
      _ ≤ high^d := Nat.pow_le_pow_left
        (Nat.pow_log_le_self 2 (props high highmem).1.ne_zero) _
      _ ≤ N := (props high highmem).2.1))
  have above : (N:ℝ)≤(2:ℝ)^((a+1)*(d+3)) := by
    exact_mod_cast ((calc
      N ≤ low^(d+3) := (props low lowmem).2.2.le
      _ ≤ (2^(a+1))^(d+3) := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) low).le _
      _ = (2:ℕ)^((a+1)*(d+3)) := by rw [pow_mul]))
  have lH := Real.log_le_log (by positivity) below
  have lL := Real.log_le_log (by exact_mod_cast hN) above
  rw [Real.log_pow] at lH lL
  push_cast at lH lL
  have openHigh := mul_le_mul_of_nonneg_left lH (show 0≤(d:ℝ)+3 by positivity)
  have openLow := mul_le_mul_of_nonneg_left lL (show 0≤(d:ℝ) by positivity)
  have size : (I.card:ℝ) = (b:ℝ)+1-a := by
    dsimp [I]
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have span : (d:ℝ)*((d:ℝ)+3)*(I.card:ℝ)*Real.log 2 ≤
      3*Real.log N+2*(d:ℝ)*((d:ℝ)+3)*Real.log 2 := by
    rw [size]
    nlinarith only [openHigh,openLow]
  have top := mul_le_mul_of_nonneg_left mass (show 0≤(d:ℝ)*((d:ℝ)+3) by positivity)
  have close := mul_le_mul_of_nonneg_left span (show 0≤4*(N:ℝ) by positivity)
  nlinarith only [top,close]


private noncomputable def below (w N T : ℕ) := (range N).filter (fun n => w ≤ n ∧ ∃ p : ℕ,
    p.Prime ∧ p ≤ T ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p)

private theorem finite_cutoff (fixed : H1) (w T K : ℕ) (hK : 0 < K) :
    ∃ L, ∀ N ≥ L, K * (below w N T).card ≤ N := by
  let P := (range (T+1)).filter Nat.Prime
  let J := K*(T+1)
  have hJ : 0 < J := by dsimp [J]; positivity
  let lim := fun p : ℕ => if hp : p.Prime then (fixed w p J hp hJ).choose else 0
  refine ⟨P.sup lim,?_⟩
  intro N hN
  have each (p) (hpP : p ∈ P) : J*(fixedBad w N p).card ≤ N := by
    have hp := (mem_filter.mp hpP).2
    have hl := (le_sup (f := lim) hpP).trans hN
    simp only [lim,dif_pos hp] at hl
    exact (fixed w p J hp hJ).choose_spec N hl
  have cov : below w N T ⊆ P.biUnion (fixedBad w N) := by
    intro n hn
    obtain ⟨hnN,hw,p,hp,hT,hbad⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,mem_filter.mpr ⟨hnN,hw,hbad⟩⟩
  have total : (K*(below w N T).card)*(T+1) ≤ N*(T+1) := calc
    _ = J*(below w N T).card := by dsimp [J]; ring
    _ ≤ J * ∑ p ∈ P, (fixedBad w N p).card := Nat.mul_le_mul_left _ ((card_le_card cov).trans card_biUnion_le)
    _ = ∑ p ∈ P, J*(fixedBad w N p).card := mul_sum ..
    _ ≤ ∑ _p ∈ P, N := sum_le_sum each
    _ = N*P.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left N ((card_filter_le ..).trans_eq (card_range ..))
  exact Nat.le_of_mul_le_mul_right total (by omega)

private theorem few_small_failures (fixed : H1) (w d : ℕ) (hw : 0<w) (hd : 5≤d) :
    ∃ L, ∀ N ≥ L, 32*2^(d-1)*(smallBad w N d).card ≤ (densityMultiplier d*w+16)*N := by
  let K : ℕ := 2^(d-1)
  let T := max (64*(d+3)+6) (max (16^16) (4*K*w))
  have hK : 0<K := by dsimp [K]; positivity
  have twoK : 2 ≤ K := by
    change 2^1 ≤ 2^(d-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hT : w < T := by
    have hh : 4*K*w ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  obtain ⟨L, hsmall⟩ := finite_cutoff fixed w T (4*K) (by omega)
  refine ⟨max (max L 2) (4^(1024*(d+1))),?_⟩
  intro N hN
  have hN₂ : 2 ≤ N := by omega
  have logpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨E,he,hE⟩ := square_cover N T w (by omega)
  have eBudget : 4*K*E.card ≤ N := calc
    _ ≤ (4*K)*(w*(N/T)) := Nat.mul_le_mul_left _ he
    _ = (N/T)*(4*K*w) := by ring
    _ ≤ (N/T)*T := Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _))
    _ ≤ _ := Nat.div_mul_le_self ..
  let P := N.factorial.primeFactors.filter (fun p => T < p ∧ p^d ≤ N)
  let U := fun i => P.biUnion (fun p => hit N p i)
  let B := (range w).biUnion U
  let Good := P.filter (fun p => 16*p^d≤N)
  let Edge := P.filter (fun p => N<16*p^d)
  let goodLines := fun i => Good.biUnion (fun p => hit N p i)
  let edgeLines := fun i => Edge.biUnion (fun p => hit N p i)
  have side (p : ℕ) (pP : p∈P) : 64*(d+3)+6≤p :=
    (le_max_left (64*(d+3)+6) (max (16^16) (4*K*w))).trans (mem_filter.mp pP).2.1.le
  have hKcast : (K:ℝ) = (2:ℝ)^(d-1) := by dsimp [K]; push_cast; rfl
  have sumBound (S : Finset ℕ) (i : ℕ) (L M : ℝ) (Lpos : 0≤L)
      (each : ∀ p∈S, L*(hit N p i).card*Real.log N ≤ M*(((N:ℝ)/p)*Real.log p)) :
      L*(S.biUnion (fun p => hit N p i)).card*Real.log N ≤
        M*(∑ p∈S, ((N:ℝ)/p)*Real.log p) := by
    have hcard : ((S.biUnion (fun p => hit N p i)).card:ℝ) ≤ ∑ p∈S, ((hit N p i).card:ℝ) := by
      exact_mod_cast card_biUnion_le
    calc
      _ ≤ L*(∑ p∈S, ((hit N p i).card:ℝ))*Real.log N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard Lpos) logpos.le
      _ = ∑ p∈S, L*(hit N p i).card*Real.log N := by rw [mul_sum,sum_mul]
      _ ≤ ∑ p∈S, M*(((N:ℝ)/p)*Real.log p) := sum_le_sum each
      _ = _ := (mul_sum ..).symm
  have goodBudget := cutoff_prime_budget N d hN₂ Good (fun p hpG => by
    have bits := mem_filter.mp (mem_filter.mp hpG).1
    exact ⟨Nat.prime_of_mem_primeFactors bits.1,
      ((le_max_left _ _).trans (le_max_right (64*(d+3)+6) (max (16^16) (4*K*w)))).trans bits.2.1.le,
      bits.2.2⟩)
  have edgeBudget := edge_weight N d (by omega) Edge (fun p hpE => by
    obtain ⟨pP,above⟩ := mem_filter.mp hpE
    obtain ⟨fact,_,under⟩ := mem_filter.mp pP
    exact ⟨Nat.prime_of_mem_primeFactors fact,under,above⟩)
  have perGood (i : ℕ) : 32*K*(goodLines i).card ≤ 50*N := by
    have raw := sumBound Good i (256*(K:ℝ)) (289*((d:ℝ)+1)) (by positivity) (fun p hpG => by
      rw [hKcast]
      obtain ⟨pP,which⟩ := mem_filter.mp hpG
      simpa only [mul_assoc] using hit_away_from_edge (Nat.prime_of_mem_primeFactors (mem_filter.mp pP).1) hd
        (by have := side p pP; omega) which i)
    have left := mul_le_mul_of_nonneg_left raw (show 0≤256*(d:ℝ) by positivity)
    have right := mul_le_mul_of_nonneg_left goodBudget (show 0≤289*((d:ℝ)+1) by positivity)
    change (256*(d:ℝ))*(256*(K:ℝ)*(goodLines i).card*Real.log N) ≤ _ at left
    have joined : (65536:ℝ)*(d:ℝ)*((K:ℝ)*(goodLines i).card)*Real.log N ≤
        (83521:ℝ)*((d:ℝ)+1)*N*Real.log N := by nlinarith only [left,right]
    have noLog := le_of_mul_le_mul_right joined logpos
    have dc : (5:ℝ)≤d := by exact_mod_cast hd
    have coeff : (32*83521:ℝ)*((d:ℝ)+1) ≤ 50*65536*(d:ℝ) := by linarith only [dc]
    have scaled := mul_le_mul_of_nonneg_left noLog (by norm_num : (0:ℝ)≤32)
    have limit := mul_le_mul_of_nonneg_right coeff (show 0≤(N:ℝ) by positivity)
    have out : (32:ℝ)*(K:ℝ)*(goodLines i).card ≤ 50*N := by
      apply le_of_mul_le_mul_left _ (show 0<(65536:ℝ)*(d:ℝ) by positivity)
      nlinarith only [scaled,limit]
    exact_mod_cast out
  have logBig : (1024:ℝ)*((d:ℝ)+1)*Real.log 4 ≤ Real.log N := by
    have q : (4:ℝ)^(1024*(d+1)) ≤ N := by
      exact_mod_cast (le_max_right (max L 2) (4^(1024*(d+1)))).trans hN
    have rl := Real.log_le_log (by positivity) q
    rw [Real.log_pow] at rl
    push_cast at rl
    exact rl
  have perEdge (i : ℕ) : 32*K*(edgeLines i).card ≤ N := by
    have raw := sumBound Edge i (768*(K:ℝ)) (1105*((d:ℝ)+1)) (by positivity) (fun p hpE => by
      rw [hKcast]
      obtain ⟨pP,_⟩ := mem_filter.mp hpE
      obtain ⟨fact,_,under⟩ := mem_filter.mp pP
      simpa only [mul_assoc] using hit_scaled (Nat.prime_of_mem_primeFactors fact) (by omega) (by have := side p pP; omega) under i)
    have size := mul_le_mul_of_nonneg_left edgeBudget (show 0≤1105*((d:ℝ)+1) by positivity)
    change (768*(K:ℝ))*(edgeLines i).card*Real.log N ≤ _ at raw
    have combine : (768:ℝ)*(K:ℝ)*(edgeLines i).card*Real.log N ≤
        (1105:ℝ)*((d:ℝ)+1)*(16*Real.log 4*N) := raw.trans size
    have scaled := mul_le_mul_of_nonneg_left combine (by norm_num : (0:ℝ)≤32)
    have want := mul_le_mul_of_nonneg_right logBig (show 0≤(N:ℝ) by positivity)
    have num : (32*1105*16:ℝ)≤768*1024 := by norm_num
    have mono := mul_le_mul_of_nonneg_right num (show 0≤((d:ℝ)+1)*Real.log 4*N by positivity)
    have out : (32:ℝ)*(K:ℝ)*(edgeLines i).card*Real.log N ≤ N*Real.log N := by
      nlinarith only [scaled,want,mono]
    exact_mod_cast (le_of_mul_le_mul_right out logpos)
  have perBand (i : ℕ) : 32*K*(U i).card ≤ 51*N := by
    have incl : U i ⊆ goodLines i ∪ edgeLines i := by
      intro n hn
      obtain ⟨p,pP,nhit⟩ := mem_biUnion.mp hn
      by_cases which : 16*p^d≤N
      · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pP,which⟩,nhit⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pP,by omega⟩,nhit⟩)
    have cover := (card_le_card incl).trans (card_union_le ..)
    have scale := Nat.mul_le_mul_left (32*K) cover
    rw [Nat.mul_add] at scale
    nlinarith only [scale,perGood i,perEdge i]
  have perDeep (deep : 128≤d) (i : ℕ) : 32*K*(U i).card ≤ 14*N := by
    let Far := P.filter (fun p => p^(d+3)≤N)
    let Slab := P.filter (fun p => N<p^(d+3))
    let farLines := Far.biUnion (fun p => hit N p i)
    let slabLines := Slab.biUnion (fun p => hit N p i)
    have dc : (128:ℝ)≤d := by exact_mod_cast deep
    have farBudget := cutoff_prime_budget N (d+3) hN₂ Far (fun p hpF => by
      obtain ⟨pP,upper⟩ := mem_filter.mp hpF
      have bits := mem_filter.mp pP
      exact ⟨Nat.prime_of_mem_primeFactors bits.1,
        ((le_max_left _ _).trans (le_max_right (64*(d+3)+6) (max (16^16) (4*K*w)))).trans bits.2.1.le,
        upper⟩)
    have farBound : 32*K*farLines.card ≤ 8*N := by
      have rise : (2:ℝ)^(d+3-1)=8*(K:ℝ) := by
        rw [hKcast,show d+3-1=(d-1)+3 by omega,pow_add]
        ring
      have raw := sumBound Far i (768*(8*(K:ℝ))) (1105*((d:ℝ)+4)) (by positivity) (fun p hpF => by
        obtain ⟨pP,upper⟩ := mem_filter.mp hpF
        have h := hit_scaled (p:=p) (N:=N) (d:=d+3)
          (Nat.prime_of_mem_primeFactors (mem_filter.mp pP).1) (by omega) (side p pP) upper i
        rw [rise] at h
        push_cast at h
        simpa only [mul_assoc,add_assoc,show (3:ℝ)+1=4 by norm_num] using h)
      push_cast at farBudget
      have left := mul_le_mul_of_nonneg_left raw (show 0≤256*((d:ℝ)+3) by positivity)
      have right := mul_le_mul_of_nonneg_left farBudget (show 0≤1105*((d:ℝ)+4) by positivity)
      change (256*((d:ℝ)+3))*(768*(8*(K:ℝ))*farLines.card*Real.log N) ≤ _ at left
      have together : (196608:ℝ)*((d:ℝ)+3)*(8*(K:ℝ)*farLines.card)*Real.log N ≤
          (319345:ℝ)*((d:ℝ)+4)*N*Real.log N := by nlinarith only [left,right]
      have noLog := le_of_mul_le_mul_right together logpos
      have coeff : (319345:ℝ)*((d:ℝ)+4) ≤ 393216*((d:ℝ)+3) := by linarith only [dc]
      have scaled := mul_le_mul_of_nonneg_right coeff (show 0≤(N:ℝ) by positivity)
      have out : (8:ℝ)*(K:ℝ)*farLines.card ≤ 2*N := by
        apply le_of_mul_le_mul_left _ (show 0<(196608:ℝ)*((d:ℝ)+3) by positivity)
        nlinarith only [noLog,scaled]
      exact_mod_cast (show (32:ℝ)*(K:ℝ)*farLines.card ≤ 8*N by linarith only [out])
    have slabBound : 32*K*slabLines.card ≤ 6*N := by
      let D : ℝ := (d:ℝ)*((d:ℝ)+3)
      have Dpos : 0<D := by dsimp [D]; positivity
      have budget := slab_weight N d (by omega) Slab (fun p hpS => by
        obtain ⟨pP,bottom⟩ := mem_filter.mp hpS
        obtain ⟨fact,_,upper⟩ := mem_filter.mp pP
        exact ⟨Nat.prime_of_mem_primeFactors fact,upper,bottom⟩)
      have budget' : D*(∑ p∈Slab, ((N:ℝ)/p)*Real.log p) ≤
          (N:ℝ)*(12*Real.log N+8*D*Real.log 2) := by
        simpa only [D,mul_assoc] using budget
      have raw := sumBound Slab i (768*(K:ℝ)) (1105*((d:ℝ)+1)) (by positivity) (fun p hpS => by
        rw [hKcast]
        obtain ⟨pP,_⟩ := mem_filter.mp hpS
        obtain ⟨fact,_,upper⟩ := mem_filter.mp pP
        simpa only [mul_assoc] using hit_scaled (Nat.prime_of_mem_primeFactors fact)
          (by omega) (by have := side p pP; omega) upper i)
      change (768*(K:ℝ))*slabLines.card*Real.log N ≤ _ at raw
      have t1 := mul_le_mul_of_nonneg_left raw (show 0≤32*D by positivity)
      have t2 := mul_le_mul_of_nonneg_left budget' (show 0≤32*1105*((d:ℝ)+1) by positivity)
      have logTwo : (1024:ℝ)*((d:ℝ)+1)*Real.log 2 ≤ Real.log N := by
        have l : Real.log 2≤Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        exact (mul_le_mul_of_nonneg_left l (by positivity)).trans logBig
      have primary : (32*1105*12:ℝ)*((d:ℝ)+1) ≤ (5*768)*D := calc
        _ ≤ ((5*768)*(d:ℝ))*((d:ℝ)+1) :=
          mul_le_mul_of_nonneg_right (by linarith only [dc]) (by positivity)
        _ ≤ ((5*768)*(d:ℝ))*((d:ℝ)+3) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by dsimp [D]; ring
      have secondary : (32*1105*8:ℝ)*((d:ℝ)+1)*Real.log 2 ≤ 768*Real.log N := calc
        _ ≤ (768*1024:ℝ)*((d:ℝ)+1)*Real.log 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [dc]) (by positivity)
        _ = 768*(1024*((d:ℝ)+1)*Real.log 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left logTwo (by positivity)
      have term1 := mul_le_mul_of_nonneg_right primary (show 0≤(N:ℝ)*Real.log N by positivity)
      have term2 := mul_le_mul_of_nonneg_right secondary (show 0≤D*(N:ℝ) by positivity)
      have together : (768:ℝ)*D*(32*(K:ℝ)*slabLines.card)*Real.log N ≤
          (768:ℝ)*D*(6*N)*Real.log N := by nlinarith only [t1,t2,term1,term2]
      have cancel : (32:ℝ)*(K:ℝ)*slabLines.card ≤ 6*N :=
        le_of_mul_le_mul_left (le_of_mul_le_mul_right together logpos) (by positivity)
      exact_mod_cast cancel
    have incl : U i ⊆ farLines ∪ slabLines := by
      intro n hn
      obtain ⟨p,pP,nhit⟩ := mem_biUnion.mp hn
      by_cases which : p^(d+3)≤N
      · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pP,which⟩,nhit⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨pP,by omega⟩,nhit⟩)
    have cover := (card_le_card incl).trans (card_union_le ..)
    have scale := Nat.mul_le_mul_left (32*K) cover
    rw [Nat.mul_add] at scale
    nlinarith only [scale,farBound,slabBound]
  have per (i : ℕ) : 32*K*(U i).card ≤ densityMultiplier d*N := by
    by_cases deep : 128≤d
    · simpa only [densityMultiplier,if_pos deep] using perDeep deep i
    · rw [densityMultiplier,if_neg deep]
      exact perBand i
  have bBudget : 32*K*B.card ≤ densityMultiplier d*w*N := calc
    _ ≤ 32*K*(∑ i ∈ range w, (U i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ range w, 32*K*(U i).card := mul_sum ..
    _ ≤ ∑ _i ∈ range w, densityMultiplier d*N := sum_le_sum (fun i _ => per i)
    _ = w*(densityMultiplier d*N) := by simp
    _ = _ := by ring
  change 32*K*(smallBad w N d).card ≤ _
  have cov : smallBad w N d ⊆ below w N T ∪ E ∪ B := by
    intro n hn
    obtain ⟨hnN,hwn,p,hp,hcut,hlt⟩ := mem_filter.mp hn
    by_cases hsmallp : p ≤ T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnN,hwn,p,hp,hsmallp,hlt⟩))
    have hnz := (Nat.descFactorial_pos.mpr hwn).ne'
    by_cases hsq : 2 ≤ (n.descFactorial w).factorization p
    · obtain ⟨i,hi,hv⟩ := square_offset hp w hwn (by omega) ((hp.pow_dvd_iff_le_factorization hnz).mpr hsq)
      exact mem_union_left _ (mem_union_right _ (hE n (mem_range.mp hnN) hwn i hi p (by omega) hv))
    have hdv := Nat.dvd_of_factorization_pos (show (n.descFactorial w).factorization p ≠ 0 by omega)
    obtain ⟨i,hi,hdiv⟩ := divisor_offset hp w hdv
    have hpp : p ≤ N := (Nat.le_of_dvd (show 0 < n-i by omega) hdiv).trans
      ((Nat.sub_le n i).trans (mem_range.mp hnN).le)
    have hpP : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,Nat.dvd_factorial hp.pos hpp,Nat.factorial_ne_zero _⟩,by omega,hcut⟩
    have notD : ¬ p ∣ n.centralBinom := by
      intro dv
      have := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' dv
      omega
    obtain ⟨k,hk⟩ := hdiv
    have heq : n = i+p*k := by omega
    have hm : n%p = i := by rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,hpP,mem_filter.mpr ⟨hnN,hm,notD⟩⟩⟩)
  have bound := (card_le_card cov).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) (B.card)))
  have sm := hsmall N (by omega)
  have total := Nat.mul_le_mul_left (32*K) bound
  simp only [Nat.mul_add] at total
  nlinarith only [sm,eBudget,bBudget,total]

private lemma carry_of_max_digit {p t n : ℕ} (hp : p.Prime)
    (hdig : (n / p ^ t) % p = p - 1) :
    p ^ (t + 1) ≤ 2 * (n % p ^ (t + 1)) ∧ t + 1 ≤ Nat.log p (2 * n) := by
  let q := p ^ t
  have hq : 0 < q := pow_pos hp.pos t
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have h2 : n / q = p * ((n / q) / p) + (n / q) % p := (Nat.div_add_mod (n / q) p).symm
  have hmod_q : n % q < q := Nat.mod_lt n hq
  have hmod_p : (n / q) % p < p := Nat.mod_lt (n / q) hp.pos
  have hlt : q * ((n / q) % p) + n % q < q * p := by
    have : q * ((n / q) % p) ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
    have : q * (p - 1) + q = q * p := by
      calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
        _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdecomp : n = (q * ((n / q) % p) + n % q) + (q * p) * ((n / q) / p) := by
    conv_lhs => rw [h1, h2]
    ring
  have hrem : n % (q * p) = q * ((n / q) % p) + n % q := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hpow : p ^ (t + 1) = q * p := by rw [pow_succ]
  have hcarry : p ^ (t + 1) ≤ 2 * (n % p ^ (t + 1)) := by
    rw [hpow, hrem]
    change q * p ≤ 2 * (q * ((n / p ^ t) % p) + n % q)
    rw [hdig]
    have hqp : q * p ≤ 2 * (q * (p - 1)) := by
      have : p ≤ 2 * (p - 1) := by omega
      calc q * p ≤ q * (2 * (p - 1)) := Nat.mul_le_mul_left q this
        _ = 2 * (q * (p - 1)) := by ring
    omega
  have h2n : p ^ (t + 1) ≤ 2 * n :=
    hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  exact ⟨hcarry, Nat.le_log_of_pow_le hp.one_lt h2n⟩

private noncomputable def maxDigitCount (p D n : ℕ) : ℕ :=
  ((Finset.range D).filter (fun t => (n / p ^ t) % p = p - 1)).card

private lemma maxDigitCount_le_centralBinom {p D n : ℕ} (hp : p.Prime) :
    maxDigitCount p D n ≤ n.centralBinom.factorization p := by
  have hinj : ((Finset.range D).filter (fun t => (n / p ^ t) % p = p - 1)).card ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
    · intro t ht
      dsimp only
      obtain ⟨_, hdig⟩ := Finset.mem_filter.mp ht
      obtain ⟨hcarry, hlog⟩ := carry_of_max_digit hp hdig
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, hcarry⟩
    · intro a _ b _ hab
      dsimp only at hab
      omega
  exact hinj.trans (kummer_carry_le_centralBinom hp)

private lemma maxDigitCount_periodic {p D q u : ℕ} (hp : 0 < p) (_hu : u < p ^ D) :
    maxDigitCount p D (u + p ^ D * q) = maxDigitCount p D u := by
  unfold maxDigitCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ht => ?_
  have hsplit : p ^ D = p ^ t * (p * p ^ (D - t - 1)) := by
    rw [← pow_succ', ← pow_add, show t + (D - t - 1 + 1) = D by omega]
  have hdiv : (u + p ^ D * q) / p ^ t = u / p ^ t + p * (p ^ (D - t - 1) * q) := by
    have heq : u + p ^ D * q = u + p ^ t * (p * (p ^ (D - t - 1) * q)) := by
      rw [hsplit]
      ring
    rw [heq, Nat.add_mul_div_left _ _ (pow_pos hp t)]
  rw [hdiv, Nat.add_mul_mod_self_left]

private lemma maxDigitCount_split {p A s lo hi : ℕ} (hp : 0 < p) (hlo : lo < p ^ A) :
    maxDigitCount p (A + s) (lo + p ^ A * hi) =
      maxDigitCount p A lo + maxDigitCount p s hi := by
  rw [← maxDigitCount_periodic hp hlo (q := hi)]
  have count (D n : ℕ) : maxDigitCount p D n =
      ∑ t ∈ Finset.range D, (if (n/p^t)%p=p-1 then 1 else 0 : ℕ) := by
    simpa only [maxDigitCount, Nat.cast_id] using
      (Finset.sum_boole (R:=ℕ) (fun t => (n/p^t)%p=p-1) (Finset.range D)).symm
  simp only [count]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (pow_pos hp A), Nat.div_eq_of_lt hlo, zero_add]

private lemma card_zero_maxDigit {p s : ℕ} (hp : 2 ≤ p) :
    ((Finset.range (p ^ s)).filter (fun w => maxDigitCount p s w = 0)).card ≤ (p - 1) ^ s := by
  induction s with
  | zero => simp [maxDigitCount]
  | succ s ih =>
    let S := (Finset.range (p^s)).filter (fun v => maxDigitCount p s v=0)
    have h := calc
      ((Finset.range (p^(s+1))).filter (fun w => maxDigitCount p (s+1) w=0)).card
        ≤ (Finset.range (p-1) ×ˢ S).card := by
          refine Finset.card_le_card_of_injOn (fun w => (w%p,w/p)) ?_ ?_
          · intro w hw
            obtain ⟨hW,hZ⟩ := Finset.mem_filter.mp hw
            have decomp : w = w%p + p*(w/p) := by rw [add_comm,Nat.div_add_mod]
            have wm := Nat.mod_lt w (by omega : 0<p)
            have wb : w/p < p^s := by
              apply Nat.div_lt_of_lt_mul
              simpa only [pow_succ'] using Finset.mem_range.mp hW
            have hm : w%p < p^1 := by simpa only [pow_one] using wm
            have hs := maxDigitCount_split (A:=1) (s:=s) (hi:=w/p) (by omega) hm
            rw [pow_one,←decomp] at hs
            rw [show s+1=1+s by omega, hs] at hZ
            have small : w%p < p-1 := by
              by_contra! hn
              have eq : w%p=p-1 := by omega
              have one : maxDigitCount p 1 (w%p)=1 := by
                simp only [maxDigitCount,Finset.range_one,Finset.filter_singleton,
                  eq,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (show p-1<p by omega),
                  if_true,Finset.card_singleton]
              omega
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr small,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr wb, by
                change maxDigitCount p s (w/p)=0
                omega⟩⟩
          · intro x _ y _ eq
            obtain ⟨em,ed⟩ := Prod.mk.inj eq
            have hx := Nat.div_add_mod x p
            rw [em,ed,Nat.div_add_mod] at hx
            exact hx.symm
      _ = (p-1)*S.card := by rw [Finset.card_product,Finset.card_range]
      _ ≤ (p-1)*(p-1)^s := Nat.mul_le_mul_left _ ih
      _ = (p-1)^(s+1) := (pow_succ' ..).symm
    exact h

private lemma card_few_maxDigits {p : ℕ} (hp : 2 ≤ p) (B s : ℕ) :
    ((Finset.range (p ^ (B * s))).filter (fun u => maxDigitCount p (B * s) u < B)).card * p ^ s ≤
      B * p ^ (B * s) * (p - 1) ^ s := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hsplit_len : (B + 1) * s = B * s + s := Nat.succ_mul B s
    let F1 := (Finset.range (p ^ ((B + 1) * s))).filter
      (fun u => maxDigitCount p ((B + 1) * s) u < B + 1)
    let FB := (Finset.range (p ^ (B * s))).filter
      (fun lo => maxDigitCount p (B * s) lo < B)
    let Zs := (Finset.range (p ^ s)).filter (fun hi => maxDigitCount p s hi = 0)
    let Left := Finset.range (p ^ (B * s)) ×ˢ Zs
    let Right := FB ×ˢ Finset.range (p ^ s)
    have hcard_le : F1.card ≤ (Left ∪ Right).card := by
      refine Finset.card_le_card_of_injOn (fun u => (u % p ^ (B * s), u / p ^ (B * s))) ?_ ?_
      · intro u hu
        obtain ⟨hu_r, hu_c⟩ := Finset.mem_filter.mp hu
        have hu_lt : u < p ^ (B * s) * p ^ s := by
          simpa [hsplit_len, pow_add] using Finset.mem_range.mp hu_r
        have hlo_lt : u % p ^ (B * s) < p ^ (B * s) := Nat.mod_lt u (pow_pos (by omega) _)
        have hhi_lt : u / p ^ (B * s) < p ^ s :=
          Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hu_lt)
        have heq : u % p ^ (B * s) + p ^ (B * s) * (u / p ^ (B * s)) = u := by
          rw [add_comm]
          exact Nat.div_add_mod u (p ^ (B * s))
        rw [hsplit_len, ← heq, maxDigitCount_split (by omega) hlo_lt] at hu_c
        by_cases hhi0 : maxDigitCount p s (u / p ^ (B * s)) = 0
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hlo_lt,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi_lt, hhi0⟩⟩)
        · have hlo_B : maxDigitCount p (B * s) (u % p ^ (B * s)) < B := by omega
          exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlo_lt, hlo_B⟩,
             Finset.mem_range.mpr hhi_lt⟩)
      · intro u1 _ u2 _ hpair
        have h1 := Prod.mk.inj hpair
        have e1 := (Nat.div_add_mod u1 (p ^ (B * s))).symm
        have e2 := (Nat.div_add_mod u2 (p ^ (B * s))).symm
        rw [h1.1, h1.2] at e1
        exact e1.trans e2.symm
    have hLeft_card : Left.card ≤ p ^ (B * s) * (p - 1) ^ s := by
      simpa only [Left, Finset.card_product, Finset.card_range] using
        Nat.mul_le_mul_left (p^(B*s)) (card_zero_maxDigit (s:=s) hp)
    have hRight_card : Right.card = FB.card * p ^ s := by
      simp [Right]
    have hF1_le : F1.card ≤ (B + 1) * p ^ (B * s) * (p - 1) ^ s := by
      calc F1.card
          ≤ (Left ∪ Right).card := hcard_le
        _ ≤ Left.card + Right.card := Finset.card_union_le _ _
        _ ≤ p ^ (B * s) * (p - 1) ^ s + FB.card * p ^ s := by
          rw [hRight_card]
          exact Nat.add_le_add_right hLeft_card _
        _ ≤ p ^ (B * s) * (p - 1) ^ s + B * p ^ (B * s) * (p - 1) ^ s :=
            Nat.add_le_add_left ih _
        _ = (B + 1) * p ^ (B * s) * (p - 1) ^ s := by ring
    calc F1.card * p ^ s
        ≤ ((B + 1) * p ^ (B * s) * (p - 1) ^ s) * p ^ s := Nat.mul_le_mul_right _ hF1_le
      _ = (B + 1) * (p ^ (B * s) * p ^ s) * (p - 1) ^ s := by ring
      _ = (B + 1) * p ^ ((B + 1) * s) * (p - 1) ^ s := by rw [← pow_add, ← hsplit_len]

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- For every width, fixed-prime valuation failures have density zero. -/
theorem verified_fixed_prime_scarcity : H1 := by
  intro w p K hp hK
  by_cases W : w=0
  · subst w
    exact ⟨0,fun N _ => by simp [fixedBad]⟩
  have hw : 0 < w := Nat.pos_of_ne_zero W
  let r := 4*w*K
  let B := w*r
  have hp2 : 2 ≤ p := hp.two_le
  have hpr_gt : r < p ^ r := (lt_two_pow_self r).trans_le (Nat.pow_le_pow_left hp2 r)
  have hB_pos : 0 < B := by dsimp [B, r]; positivity
  have hratio_lt : ((p - 1 : ℕ) : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (show p - 1 < p by omega)
  have hratio_nn : 0 ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by positivity
  have htend : Filter.Tendsto (fun s : ℕ => (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ s)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have heps : (0 : ℝ) < 1 / (4 * (K : ℝ) * (B : ℝ)) := by positivity
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds heps))
  let s := max s₀ 1
  have hs_small : 4 * K * B * (p - 1) ^ s ≤ p ^ s := by
    have hs_lt := hs₀ s (le_max_left _ _)
    have hps_pos : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    rw [div_pow, div_lt_div_iff₀ hps_pos (by positivity)] at hs_lt
    have hR : ((4 * K * B * (p - 1) ^ s : ℕ) : ℝ) ≤ ((p ^ s : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact Nat.cast_le.mp hR
  let D := B * s
  let Q := p ^ D
  have hQ_pos : 0 < Q := pow_pos hp.pos D
  let FB := (Finset.range Q).filter (fun u => maxDigitCount p D u < B)
  have hFB_bound : 4 * K * FB.card ≤ Q := by
    have hc := card_few_maxDigits hp2 B s
    have hmul : 4 * K * (FB.card * p ^ s) ≤ Q * p ^ s := by
      calc 4 * K * (FB.card * p ^ s)
          ≤ 4 * K * (B * Q * (p - 1) ^ s) := Nat.mul_le_mul_left (4 * K) hc
        _ = Q * (4 * K * B * (p - 1) ^ s) := by ring
        _ ≤ Q * p ^ s := Nat.mul_le_mul_left Q hs_small
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) (pow_pos hp.pos s)
  refine ⟨max r Q, ?_⟩
  intro N hN
  let HighVal := (range w).biUnion
    (fun i => (range N).filter (fun n => n % p^r = i % p^r))
  let FewCarries := (range N).filter (fun n => maxDigitCount p D n < B)
  have hcov : fixedBad w N p ⊆ HighVal ∪ FewCarries := by
    intro n hn
    obtain ⟨hNn, hwn, hfail⟩ := mem_filter.mp hn
    by_cases high : B ≤ (n.descFactorial w).factorization p
    · apply mem_union_left
      rw [factorization_descFactorial_eq_sum hwn p] at high
      have found : ∃ i ∈ range w, r ≤ (n-i).factorization p := by
        by_contra! all
        have lt : ∑ i ∈ range w, (n-i).factorization p < ∑ _i ∈ range w, r :=
          sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hw⟩ all
        simp only [sum_const,card_range,smul_eq_mul] at lt
        exact (not_lt_of_ge high) lt
      obtain ⟨i,hi,hir⟩ := found
      have hin := mem_range.mp hi
      have hdvd := (hp.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mpr hir
      obtain ⟨a,ha⟩ := hdvd
      have hes : n=i+p^r*a := by omega
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hNn,by rw [hes,Nat.add_mul_mod_self_left]⟩⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hNn,
        (maxDigitCount_le_centralBinom hp).trans_lt (by omega)⟩)
  have hHigh : HighVal.card ≤ w*(N/p^r+1) := by
    calc
      _ ≤ ∑ i ∈ range w, ((range N).filter (fun n => n%p^r=i%p^r)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range w, (N/p^r+1) := sum_le_sum (fun i _ => mod_hit_bound ..)
      _ = _ := by simp
  have hrPos : 0<r := by dsimp [r]; positivity
  have highSize : (4*K)*HighVal.card ≤ N+r := calc
    _ ≤ (4*K)*(w*(N/p^r+1)) := Nat.mul_le_mul_left _ hHigh
    _ = r*(N/p^r+1) := by dsimp [r]; ring
    _ ≤ r*(N/r+1) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.div_le_div_left hpr_gt.le hrPos) _)
    _ = (N/r)*r+r := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hFew_card : FewCarries.card ≤ (N / Q + 1) * FB.card := by
    have hinj : FewCarries.card ≤ (Finset.range (N / Q + 1) ×ˢ FB).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n / Q, n % Q)) ?_ ?_
      · intro n hn
        dsimp only
        obtain ⟨hn_r, hn_c⟩ := Finset.mem_filter.mp hn
        have hnM : n < N := Finset.mem_range.mp hn_r
        have hmod_lt : n % Q < Q := Nat.mod_lt n hQ_pos
        have heq : n % Q + Q * (n / Q) = n := by
          rw [add_comm]
          exact Nat.div_add_mod n Q
        have hmod_c : maxDigitCount p D (n % Q) < B := by
          have hp_per := maxDigitCount_periodic hp.pos (D := D) (q := n / Q) hmod_lt
          change maxDigitCount p D (n % Q + Q * (n / Q)) = _ at hp_per
          rw [heq] at hp_per
          rwa [← hp_per]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnM.le)),
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hmod_c⟩⟩
      · intro a _ b _ hpair
        have h1 := Prod.mk.inj hpair
        have ea := (Nat.div_add_mod a Q).symm
        have eb := (Nat.div_add_mod b Q).symm
        rw [h1.1, h1.2] at ea
        exact ea.trans eb.symm
    simpa using hinj
  have hFew_scaled : 4 * K * FewCarries.card ≤ N + Q := by
    have hmul1 : 4 * K * FewCarries.card ≤ (N / Q + 1) * (4 * K * FB.card) := by
      calc 4 * K * FewCarries.card
          ≤ 4 * K * ((N / Q + 1) * FB.card) := Nat.mul_le_mul_left _ hFew_card
        _ = (N / Q + 1) * (4 * K * FB.card) := by ring
    have hmul2 : (N / Q + 1) * (4 * K * FB.card) ≤ (N / Q + 1) * Q :=
      Nat.mul_le_mul_left _ hFB_bound
    have hdivQ : (N / Q) * Q ≤ N := Nat.div_mul_le_self N Q
    calc 4 * K * FewCarries.card
        ≤ (N / Q + 1) * Q := hmul1.trans hmul2
      _ = (N / Q) * Q + Q := by ring
      _ ≤ N + Q := Nat.add_le_add_right hdivQ Q
  have total := Nat.mul_le_mul_left (4*K) ((card_le_card hcov).trans (card_union_le ..))
  rw [Nat.mul_add] at total
  have hrN : r ≤ N := (le_max_left r Q).trans hN
  have hQN : Q ≤ N := (le_max_right r Q).trans hN
  nlinarith only [total, highSize, hFew_scaled, hrN, hQN]

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro fixed big k
  let w := k+1
  change ∃ n : ℕ, n.descFactorial w ∣ n.centralBinom
  have hw : 0 < w := by dsimp [w]; omega
  obtain ⟨d,hd,many⟩ := big w hw
  obtain ⟨L,thin⟩ := few_small_failures fixed w d hw hd
  let K : ℕ := 2^(d-1)
  have twoK : 2 ≤ K := by
    change 2^1 ≤ 2^(d-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let T := 4*K*w
  obtain ⟨N,hN,thick⟩ := many (max L (T^d))
  have slim : 32*K*(smallBad w N d).card ≤ (densityMultiplier d*w+16)*N := thin N (by omega)
  change (densityMultiplier d*w+24)*N < 32*K*(largeGood w N d).card at thick
  obtain ⟨E,cap,exc⟩ := square_cover N T w (by dsimp [T,K]; positivity)
  have squareBudget : 4*K*E.card ≤ N := calc
    _ ≤ (4*K)*(w*(N/T)) := Nat.mul_le_mul_left _ cap
    _ = N/T*T := by dsimp [T]; ring
    _ ≤ N := Nat.div_mul_le_self ..
  by_contra none
  have covered : largeGood w N d ⊆ smallBad w N d ∪ E := by
    intro n h
    obtain ⟨hn,hwn,large⟩ := mem_filter.mp h
    have hNn := mem_range.mp hn
    have nz := (Nat.descFactorial_pos.mpr hwn).ne'
    have cz := (Nat.centralBinom_pos n).ne'
    have bad : ¬ (n.descFactorial w).factorization ≤ n.centralBinom.factorization :=
      fun le => none ⟨n,(Nat.factorization_le_iff_dvd nz cz).mp le⟩
    have ex : ∃ p, n.centralBinom.factorization p < (n.descFactorial w).factorization p := by
      by_contra! all
      exact bad all
    obtain ⟨p,hp⟩ := ex
    have pos : 0 < (n.descFactorial w).factorization p := by omega
    have prime : p.Prime := by
      by_contra notPrime
      exact pos.ne' (Nat.factorization_eq_zero_of_not_prime _ notPrime)
    by_cases cut : p^d ≤ N
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hwn,p,prime,cut,hp⟩)
    have above : T < p := by
      by_contra! le
      have power := Nat.pow_le_pow_left le d
      omega
    have supply := prime.factorization_pos_of_dvd cz (large p prime (by omega) (Nat.dvd_of_factorization_pos pos.ne'))
    have sq := (prime.pow_dvd_iff_le_factorization nz).mpr (show 2 ≤ (n.descFactorial w).factorization p by omega)
    have hwT : w ≤ T := by dsimp [T]; nlinarith
    obtain ⟨i,hi,dv⟩ := square_offset prime w hwn (by omega) sq
    exact mem_union_right _ (exc n hNn hwn i hi p above dv)
  have cards := (card_le_card covered).trans (card_union_le ..)
  have total := Nat.mul_le_mul_left (32*K) cards
  rw [Nat.mul_add] at total
  nlinarith only [total,slim,squareBudget,thick]

/-- The upper-prime density condition alone implies the window conjecture. -/
theorem of_upper_prime_density (large : H2) : type_of% @Erdos396.erdos_396 :=
  main verified_fixed_prime_scarcity large

end OMA.R_Erdos396_erdos_396_R12
