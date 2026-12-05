import OMAStatements.S_oeis_a364294

/-!
# A binary-suffix divisor sieve for Karttunen's odd fixed-point conjecture

Every interval of length 3^l contains at most (5/2) 2^l odd integers
passing the sieve. This includes every odd fixed point. The sieve has
upper Banach density zero. Its definition uses only binary suffixes and
indexed primes. The count is uniform in the beginning of the interval.
Appending a bit on the left doubles the binary modulus and either keeps
the forced divisor or multiplies it by a prime at least three. The Chinese
remainder theorem and the resulting two-branch bound give the power saving.

The binary prime-product representation is recorded in OEIS A163511 and
A364294. The independent reduction by @vick33 in PR #159549 excludes
prime powers and semiprimes. The multiplicativity and Bertrand arguments
below also occur there. Conjecture by Antti Karttunen, registered Lean
statement credited to Sudharsan Rajendiran. The general uniqueness claim
remains open; H1 and H2 isolate two necessary cofactor exclusions.
-/

namespace FixedPointSieve
open OMA.S_oeis_a364294

private noncomputable abbrev indexedPrime (i : ℕ) := Nat.nth Nat.Prime i

/-- The shift is multiplicative on positive inputs, as also used in @vick33's R1. -/
theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeShift (a*b) = primeShift a * primeShift b := by
  unfold primeShift
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem shift_pos (n : ℕ) : 0 < primeShift n := by
  unfold primeShift
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_pos fun p _ => pow_pos (Nat.prime_nth_prime _).pos _

theorem value_pos (n : ℕ) : 0 < A163511 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A163511]
    | 1 => simp [A163511]
    | m+2 =>
      have h := ih ((m+2)/2) (by omega)
      rw [A163511]
      split
      · positivity
      · exact shift_pos _

theorem even_value {n : ℕ} (hn : 0<n) : A163511 (2*n) = 2*A163511 n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show 2*(m+1)=2*m+2 by ring, A163511]
  simp [show (2*m+2)%2=0 by omega, show (2*m+2)/2=m+1 by omega]

theorem odd_value {n : ℕ} (hn : 0<n) : A163511 (2*n+1) = primeShift (A163511 n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show 2*(m+1)+1=(2*m+1)+2 by ring, A163511]
  simp [show (2*m+1+2)/2=m+1 by omega]

theorem iter_shift_two_mul (t x : ℕ) (hx : 0<x) :
    primeShift^[t] (2*x) = indexedPrime t * primeShift^[t] x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have hn : (indexedPrime t).primeCounting = t+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime t
    have hs : primeShift (indexedPrime t) = indexedPrime (t+1) := by
      unfold primeShift
      rw [(Nat.prime_nth_prime t).factorization, Finsupp.prod_single_index (by simp), hn, pow_one]
    have hp : ∀ j y : ℕ, 0<y → 0<primeShift^[j] y := by
      intro j y hy
      induction j generalizing y with
      | zero => exact hy
      | succ j h => exact h _ (shift_pos y)
    rw [Function.iterate_succ_apply', ih x hx, shift_mul (Nat.prime_nth_prime t).ne_zero
      (hp t x hx).ne', hs, Function.iterate_succ_apply']

/-- Reading a binary suffix with residue r, width M and t one-bits forces a
multiplicative factor D, independently of every positive higher prefix. -/
private def Suffix (M r D t : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → A163511 (M*m+r) = D * primeShift^[t] (A163511 m)

theorem suffix_one : Suffix 2 1 1 1 := by
  intro m hm
  simpa using odd_value hm

theorem suffix_zero {M r D t : ℕ} (s : Suffix M r D t) :
    Suffix (2*M) r (D*indexedPrime t) t := by
  intro m hm
  rw [show 2*M*m+r=M*(2*m)+r by ring, s _ (by positivity), even_value hm,
    iter_shift_two_mul _ _ (value_pos _), mul_assoc]

theorem suffix_next_one {M r D t : ℕ} (s : Suffix M r D t) :
    Suffix (2*M) (M+r) D (t+1) := by
  intro m hm
  rw [show 2*M*m+(M+r)=M*(2*m+1)+r by ring, s _ (by positivity), odd_value hm]
  rfl

/-- Build every odd binary suffix from its final one, adjoining one bit to the left. -/
private inductive Pattern : ℕ → ℕ → ℕ → ℕ → Prop
  | last : Pattern 2 1 1 1
  | zero {M r D t} : Pattern M r D t → Pattern (2*M) r (D*indexedPrime t) t
  | one {M r D t} : Pattern M r D t → Pattern (2*M) (M+r) D (t+1)

theorem pattern_suffix {M r D t : ℕ} (s : Pattern M r D t) : Suffix M r D t := by
  induction s with
  | last => exact suffix_one
  | zero _ ih => exact suffix_zero ih
  | one _ ih => exact suffix_next_one ih

/-- An arithmetic test on n using its binary suffixes, with no reference to A163511. -/
private def Passes (n : ℕ) : Prop := ∀ M r D t m : ℕ,
  Pattern M r D t → 0 < m → n = M*m+r → D ∣ n

theorem fixed_passes {n : ℕ} (h : A163511 n = n) : Passes n := by
  intro M r D t m pat hm he
  exact ⟨_, by rw [←h,he,pattern_suffix pat m hm]⟩

end FixedPointSieve

namespace FixedPointSieve
open OMA.S_oeis_a364294 Finset

/-- Integers passing all divisor tests in a suffix class with at least l lower prefix bits still to read. -/
private noncomputable def fiber (a N l M r : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => Passes (a+n) ∧ ∃ m, 2^l ≤ m ∧ a+n = M*m+r

lemma mem_fiber {a N l M r n : ℕ} : n ∈ fiber a N l M r ↔
    n < N ∧ Passes (a+n) ∧ ∃ m, 2^l ≤ m ∧ a+n = M*m+r := by
  classical
  simp [fiber]

lemma fiber_split (a N l M r : ℕ) :
    fiber a N (l+1) M r ⊆ fiber a N l (2*M) r ∪ fiber a N l (2*M) (M+r) := by
  intro n hn
  obtain ⟨hlt, hfixed, m, hlarge, hm⟩ := mem_fiber.mp hn
  rw [pow_succ] at hlarge
  have hdiv : 2^l ≤ m/2 := by omega
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · apply Finset.mem_union_left
    apply mem_fiber.mpr ⟨hlt,hfixed,m/2,hdiv,?_⟩
    have eq : m = 2*(m/2) := by omega
    rw [hm]
    conv_lhs => rw [eq]
    ring
  · apply Finset.mem_union_right
    apply mem_fiber.mpr ⟨hlt,hfixed,m/2,hdiv,?_⟩
    have eq : m = 2*(m/2)+1 := by omega
    rw [hm]
    conv_lhs => rw [eq]
    ring

/-- A suffix forces an odd divisor, coprime to its binary modulus. The
Chinese remainder theorem packs all candidates in one residue class. -/
theorem fiber_leaf {a N M r D t : ℕ} (s : Pattern M r D t)
    (hM : 0 < M) (hD : 0 < D) (hc : M.Coprime D) :
    ((fiber a N 0 M r).card : ℚ) ≤ (N : ℚ) / (M*D) + 1 := by
  classical
  let v : ℕ := Nat.chineseRemainder hc r 0
  have residue {n : ℕ} (mem : n ∈ fiber a N 0 M r) : a+n ≡ v [MOD M*D] := by
    obtain ⟨_,hf,m,hm,eq⟩ := mem_fiber.mp mem
    have hm' : 0 < m := by simp at hm; omega
    have hdvd : D ∣ a+n := hf M r D t m s hm' eq
    apply Nat.chineseRemainder_modEq_unique hc _ (Nat.modEq_zero_iff_dvd.mpr hdvd)
    rw [eq, Nat.ModEq, Nat.mul_add_mod_self_left]
  by_cases nonempty : (fiber a N 0 M r).Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.card_empty]; positivity
  obtain ⟨v0,hv0⟩ := nonempty
  have inc : fiber a N 0 M r ⊆ (range N).filter (fun n => n ≡ v0 [MOD M*D]) := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_fiber.mp hn).1,
      Nat.ModEq.add_left_cancel' a ((residue hn).trans (residue hv0).symm)⟩
  have bd := Finset.card_le_card inc
  rw [←Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (Nat.mul_pos hM hD)] at bd
  have bn : (fiber a N 0 M r).card ≤ N/(M*D)+1 := by split at bd <;> omega
  calc
    ((fiber a N 0 M r).card : ℚ) ≤ ((N/(M*D)+1 : ℕ) : ℚ) := by exact_mod_cast bn
    _ ≤ (N:ℚ)/(M*D)+1 := by push_cast; gcongr; simpa only [Nat.cast_mul] using (Nat.cast_div_le (α:=ℚ) (m:=N) (n:=M*D))

/-- Summing one level of the sieve costs at most a factor 2/3 in density:
its zero branch adds a prime at least 3, and either branch doubles the modulus. -/
theorem fiber_count (l : ℕ) {a N j r D t : ℕ} (s : Pattern (2^j) r D t)
    (ho : Odd D) (ht : 0 < t) :
    ((fiber a N l (2^j) r).card : ℚ) ≤ N / ((2:ℚ)^j * D) * (2/3)^l + 2^l := by
  induction l generalizing j r D t with
  | zero =>
    have hd : 0 < D := by obtain ⟨a,ha⟩ := ho; omega
    simpa using fiber_leaf (a:=a) (N:=N) s (by positivity) hd ((Nat.coprime_two_left.mpr ho).pow_left j)
  | succ l ih =>
    let p := indexedPrime t
    have p3 : 3 ≤ p := le_trans (by omega : 3 ≤ t+2) (Nat.add_two_le_nth_prime t)
    have hp : Odd p := (Nat.prime_nth_prime t).odd_iff.mpr p3
    have hd : 0 < D := by obtain ⟨a,ha⟩ := ho; omega
    have zero := Pattern.zero s
    have one := Pattern.one s
    rw [←pow_succ'] at zero one
    have hz := ih zero (ho.mul hp) ht
    have h1 := ih one ho (Nat.succ_pos t)
    have bc := (Finset.card_le_card (fiber_split a N l (2^j) r)).trans (Finset.card_union_le _ _)
    rw [←pow_succ'] at bc
    have bq : ((fiber a N (l+1) (2^j) r).card : ℚ) ≤ (fiber a N l (2^(j+1)) r).card + (fiber a N l (2^(j+1)) (2^j+r)).card := by exact_mod_cast bc
    refine bq.trans ((add_le_add hz h1).trans ?_)
    have qp : (3:ℚ) ≤ p := by exact_mod_cast p3
    have qd : (0:ℚ) < D := by exact_mod_cast hd
    change _ + _ ≤ _
    push_cast
    rw [show (indexedPrime t : ℚ) = (p:ℚ) by rfl]
    have b : (N:ℚ)/((2:ℚ)^(j+1)*(D*p)) ≤ N/(2^(j+1)*(D*3)) := by
      gcongr
    calc
      _ ≤ ((N:ℚ)/(2^(j+1)*((D:ℚ)*3))*(2/3)^l+2^l) + ((N:ℚ)/(2^(j+1)*D)*(2/3)^l+2^l) := by gcongr
      _ = (N:ℚ)/(2^j*D)*(2/3)^(l+1) + 2^(l+1) := by rw [pow_succ (2/3:ℚ), pow_succ (2:ℚ) l, pow_succ (2:ℚ) j]; field_simp; ring

end FixedPointSieve

namespace FixedPointSieve
open OMA.S_oeis_a364294 Finset

/-- Offsets in [a,a+N) which are odd and pass the arithmetic sieve. -/
private noncomputable def candidates (a N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => Odd (a+n) ∧ Passes (a+n)

/-- Offsets of actual odd fixed points in [a,a+N). -/
private noncomputable def fixedOffsets (a N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun n => Odd (a+n) ∧ A163511 (a+n) = a+n

theorem fixed_subset (a N : ℕ) : fixedOffsets a N ⊆ candidates a N := by
  classical
  intro n hn
  obtain ⟨hr,ho,hf⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hr,ho,fixed_passes hf⟩

/-- The bound is uniform in the starting point a and holds even for the
larger set of integers passing the suffix divisor tests. -/
theorem uniform_count (a N l : ℕ) :
    ((candidates a N).card : ℚ) ≤ (N:ℚ)/2 * (2/3)^l + 2*2^l := by
  classical
  let small := (range (2^l)).image (fun m => 2*m+1-a)
  have cover : candidates a N ⊆ small ∪ fiber a N l 2 1 := by
    intro n hn
    obtain ⟨hr,⟨m,hm⟩,hp⟩ := mem_filter.mp hn
    by_cases h : 2^l ≤ m
    · exact mem_union_right _ (mem_fiber.mpr ⟨mem_range.mp hr,hp,m,h,hm⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨m,mem_range.mpr (by omega),by omega⟩)
  have hs : small.card ≤ 2^l := Finset.card_image_le.trans_eq (card_range _)
  have both := ((card_le_card cover).trans (card_union_le _ _)).trans (Nat.add_le_add_right hs _)
  have bf := fiber_count (a:=a) (N:=N) (j:=1) l (by simpa using Pattern.last) (by decide) (by decide)
  simp only [pow_one,Nat.cast_one,mul_one] at bf
  have br : ((candidates a N).card:ℚ) ≤ (2:ℚ)^l + (fiber a N l 2 1).card := by exact_mod_cast both
  linarith

/-- Any interval of length 3^l contains at most (5/2) 2^l odd candidates. -/
theorem ternary_interval (a l : ℕ) : 2*(candidates a (3^l)).card ≤ 5*2^l := by
  have h := uniform_count a (3^l) l
  push_cast at h
  have eq : (3:ℚ)^l/2*(2/3)^l = 2^l/2 := by rw [div_pow]; field_simp
  rw [eq] at h
  exact_mod_cast (show 2*((candidates a (3^l)).card:ℚ) ≤ 5*2^l by linarith)

/-- The arithmetic candidates have upper Banach density zero: for every ε>0,
every sufficiently long interval has a proportion below ε, uniformly in its start. -/
theorem uniform_density_zero (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ N a : ℕ, B ≤ N → ((candidates a N).card:ℝ) < ε*N := by
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one he (by norm_num : (2/3:ℝ)<1)
  obtain ⟨B,hB⟩ := exists_nat_gt ((4*(2:ℝ)^l)/ε)
  refine ⟨B,fun N a hN => ?_⟩
  have bound : ((candidates a N).card:ℝ) ≤ (N:ℝ)/2*(2/3)^l + 2*2^l := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (uniform_count a N l)
    push_cast at h
    exact h
  have hNR : (B:ℝ) ≤ N := by exact_mod_cast hN
  have big := (div_lt_iff₀ he).mp (hB.trans_le hNR)
  have eps := mul_le_mul_of_nonneg_left hl.le (show (0:ℝ) ≤ (N:ℝ)/2 by positivity)
  linarith

theorem fixed_density_zero : Filter.Tendsto
    (fun N : ℕ => ((fixedOffsets 0 N).card:ℝ)/N) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨B,hB⟩ := uniform_density_zero ε he
  refine ⟨max B 1,fun N hN => ?_⟩
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ pos]
  exact (show ((fixedOffsets 0 N).card:ℝ) ≤ (candidates 0 N).card by exact_mod_cast card_le_card (fixed_subset 0 N)).trans_lt (hB N 0 (by omega))

/-- A statement of the power saving using only the registered sequence and arithmetic. -/
theorem odd_fixed_in_interval (a k : ℕ) :
    2*((Finset.range (3^k)).filter fun i => Odd (a+i) ∧ A163511 (a+i)=a+i).card ≤ 5*2^k := by
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card (fixed_subset a (3^k)))).trans (ternary_interval a k)

/-- Arbitrarily long intervals, wherever they start, have arbitrarily small fixed-point proportion. -/
theorem odd_fixed_uniformly_sparse (ε : ℝ) (he : 0 < ε) : ∃ B : ℕ, ∀ N a : ℕ,
    B ≤ N → (((Finset.range N).filter fun i => Odd (a+i) ∧ A163511 (a+i)=a+i).card : ℝ) < ε*N := by
  obtain ⟨B,h⟩ := uniform_density_zero ε he
  refine ⟨B,fun N a hN => ?_⟩
  exact (show ((fixedOffsets a N).card:ℝ) ≤ (candidates a N).card by exact_mod_cast card_le_card (fixed_subset a N)).trans_lt (h N a hN)

end FixedPointSieve

namespace FixedPointSieve
open OMA.S_oeis_a364294

/-- Append t one-bits to a positive binary word. -/
private def appendOnes (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => 2 * appendOnes x t + 1

theorem append_formula (x t : ℕ) : appendOnes x t + 1 = 2^t*(x+1) := by
  induction t with
  | zero => simp [appendOnes]
  | succ t ih => rw [appendOnes,pow_succ',mul_assoc,←ih]; omega

theorem append_value {x : ℕ} (hx : 0 < x) (t : ℕ) :
    A163511 (appendOnes x t) = primeShift^[t] (A163511 x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have pos : 0 < appendOnes x t := by
      cases t with
      | zero => exact hx
      | succ j => simp [appendOnes]
    rw [appendOnes,odd_value pos,Function.iterate_succ_apply',ih]

theorem binary_tail (n : ℕ) (hn : 0 < n) :
    (∃ i, n = appendOnes 1 i) ∨ (∃ t m, 0 < m ∧ n = appendOnes (2*m) t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · exact Or.inl ⟨0,h1⟩
    rcases Nat.mod_two_eq_zero_or_one n with h0 | hodd
    · exact Or.inr ⟨0,n/2,by omega,show n=2*(n/2) by omega⟩
    obtain ⟨i,hi⟩ | ⟨t,m,hm,hi⟩ := ih (n/2) (by omega) (by omega)
    · exact Or.inl ⟨i+1, by rw [appendOnes,←hi]; omega⟩
    · exact Or.inr ⟨t+1,m,hm,by rw [appendOnes,←hi]; omega⟩

/-- The Bertrand argument also occurs in @vick33's exclusion of prime powers. -/
theorem prime_double (i : ℕ) : indexedPrime (i+1) ≤ 2 * indexedPrime i := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨q,hq,hi,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (indexedPrime i) (Nat.prime_nth_prime i).ne_zero
  have he : indexedPrime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hij : i < Nat.count Nat.Prime q := mono.lt_iff_lt.mp (by change indexedPrime i < indexedPrime _; rw [he]; exact hi)
  exact (mono.monotone hij).trans (by rw [show Nat.nth Nat.Prime (Nat.count Nat.Prime q)=q from he]; exact h2)

lemma prime_small {i : ℕ} (h : 2 ≤ i) : indexedPrime i+1 < 2^i*2 := by
  induction i, h using Nat.le_induction with
  | base => norm_num [indexedPrime]
  | succ i hi ih => have h2 := prime_double i; rw [pow_succ]; omega

theorem ones_fixed {i : ℕ} (h : A163511 (appendOnes 1 i) = appendOnes 1 i) :
    appendOnes 1 i = 3 := by
  have unit : ∀ j : ℕ, primeShift^[j] 1=1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; simp [primeShift]
  have val := iter_shift_two_mul i 1 (by decide)
  simp only [mul_one,unit] at val
  have eq : indexedPrime i = appendOnes 1 i := by
    rw [←h,append_value (by decide : 0<1),show A163511 1=2 by simp [A163511],val]
  have shape := append_formula 1 i
  by_cases big : 2 ≤ i
  · have small := prime_small big
    omega
  · interval_cases i <;> simp [appendOnes] at *

end FixedPointSieve

namespace OMA.R_oeis_a364294_R2
open OMA.S_oeis_a364294 FixedPointSieve

/-- When exactly one trailing bit is one, the forced divisor is 3 and the
prefix before the last two bits is 3q+2. Rule out the reduced equality. -/
def H1 : Prop := ∀ q : ℕ, primeShift (A163511 (3*q+2)) ≠ 4*q+3

/-- For a longer final run of t ones, its forced indexed prime divides n.
Rule out the corresponding equality of cofactors on the sparse candidate set. -/
def H2 : Prop := ∀ t m : ℕ, 2 ≤ t → 0 < m →
  let n := 2^t*(2*m+1)-1
  Nat.nth Nat.Prime t ∣ n → primeShift^[t] (A163511 m) ≠ n / Nat.nth Nat.Prime t

lemma tail_value (t m : ℕ) (hm : 0 < m) :
    A163511 (appendOnes (2*m) t) = indexedPrime t * primeShift^[t] (A163511 m) := by
  rw [append_value (by positivity),even_value hm,iter_shift_two_mul t _ (value_pos _)]

theorem necessary (h : type_of% @OMA.S_oeis_a364294.main) : H1 ∧ H2 := by
  constructor
  · intro q eq
    have hval := tail_value 1 (3*q+2) (by omega)
    have arg : appendOnes (2*(3*q+2)) 1 = 12*q+9 := by simp [appendOnes]; ring
    rw [arg,show indexedPrime 1=3 by norm_num [indexedPrime]] at hval
    change A163511 (12*q+9) = 3*primeShift (A163511 (3*q+2)) at hval
    rw [eq] at hval
    have odd : Odd (12*q+9) := ⟨6*q+4,by ring⟩
    have := h (12*q+9) odd (by omega) (by omega)
    omega
  · intro t m ht hm
    dsimp only
    intro hd eq
    have arith : 2^t*(2*m+1)-1 = appendOnes (2*m) t := by have := append_formula (2*m) t; omega
    rw [arith] at hd eq
    have val := tail_value t m hm
    rw [eq,Nat.mul_div_cancel' hd] at val
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    have pos : 1 < appendOnes (2*m) s := by
      have hf := append_formula (2*m) s
      have pp : 0 < 2^s := by positivity
      nlinarith
    have odd : Odd (appendOnes (2*m) (s+1)) := ⟨_,rfl⟩
    have eq3 := h _ odd val.le (Nat.sub_eq_zero_of_le val.ge)
    rw [appendOnes] at eq3
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364294.main := by
  intro h1 h2 n ho hle hsub
  have hf : A163511 n = n := by omega
  have hn : 0 < n := by obtain ⟨b,hb⟩ := ho; omega
  obtain ⟨i,rfl⟩ | ⟨t,m,hm,rfl⟩ := binary_tail n hn
  · exact ones_fixed hf
  have he := (tail_value t m hm).symm.trans hf
  cases t with
  | zero =>
    change Odd (2*m) at ho
    obtain ⟨b,hb⟩ := ho
    omega
  | succ s =>
    cases s with
    | zero =>
      change indexedPrime 1 * primeShift (A163511 m) = 2*(2*m)+1 at he
      rw [show indexedPrime 1 = 3 by norm_num [indexedPrime]] at he
      obtain ⟨q,hq⟩ : ∃ q, m=3*q+2 := ⟨m/3,by omega⟩
      subst m
      exact False.elim (h1 q (by omega))
    | succ u =>
      have prime := (Nat.prime_nth_prime (u+2)).pos
      have hd : indexedPrime (u+2) ∣ appendOnes (2*m) (u+2) := ⟨_,he.symm⟩
      have bad := h2 (u+2) m (by omega) hm
      dsimp only at bad
      have arith : 2^(u+2)*(2*m+1)-1 = appendOnes (2*m) (u+2) := by have := append_formula (2*m) (u+2); omega
      rw [arith] at bad
      apply False.elim (bad hd ?_)
      rw [←he,Nat.mul_div_cancel_left _ prime]

end OMA.R_oeis_a364294_R2
