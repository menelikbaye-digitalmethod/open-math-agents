import OMAStatements.S_oeis_a101695

/-!
# The diagonal of the almost-prime table (OEIS A101695)

Robert G. Wilson v conjectured the ratio limit in 2007. Charles R Greathouse IV
conjectured the polylogarithmic bounds in 2012. Both follow from Jean-Louis Nicolas's
uniform asymptotic for integers with many prime factors (Acta Arith. 44, 1984).
This file proves both by elementary estimates, with exponents −7 and 1.

The normalized odd parts form a locally finite multiplicative set. Its increasing
enumeration has consecutive ratios tending to one. For the lower bound on its
growth, write each odd integer as a squarefree factor times a square. Three
iterations reduce a reciprocal sum to the convergent sum of reciprocal squares.

The canonical Lean statement is by Dugongue. Deldor14 previously formalized the
ratio limit for the neighboring diagonal A078841 (LeftToSolve PR 14661).
Lean formalization for A101695 by KoaOkano with Codex assistance.

https://oeis.org/A101695
https://doi.org/10.4064/aa-44-3-191-200
https://github.com/lefttosolve2/open-math-agents/pull/14661
-/

open ArithmeticFunction Filter Set
open scoped Topology

namespace KoaOkano.AlmostPrimeDiagonal
noncomputable section

/-- The contribution of the odd part to a number divided by two for each prime factor. -/
def weight (m : ℕ) : ℝ := (m : ℝ) / 2 ^ cardFactors m

lemma odd_ne_zero {m : ℕ} (hm : Odd m) : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega

lemma weight_mul {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    weight (m * k) = weight m * weight k := by
  simp [weight, cardFactors_mul hm hk, pow_add, div_mul_div_comm]

lemma lower_prod (l : List ℕ) (h : ∀ p ∈ l, 3 ≤ p) : 3 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul (h p (by simp))
      (ih (fun q hq => h q (by simp [hq])))

lemma odd_lower {m : ℕ} (hm : Odd m) : 3 ^ cardFactors m ≤ m := by
  have h := lower_prod m.primeFactorsList (by
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactorsList hp).two_le
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    by_contra! hh
    have : p = 2 := by omega
    subst p
    exact hm.not_two_dvd_nat hd)
  rwa [Nat.prod_primeFactorsList (odd_ne_zero hm)] at h

lemma exp_le_weight {m : ℕ} (hm : Odd m) :
    (3 / 2 : ℝ) ^ cardFactors m ≤ weight m := by
  unfold weight
  rw [div_pow]
  gcongr
  exact_mod_cast odd_lower hm

lemma one_le_weight {m : ℕ} (hm : Odd m) : 1 ≤ weight m :=
  le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3/2)) (exp_le_weight hm)

lemma odd_le_weight_cube {m : ℕ} (hm : Odd m) : (m : ℝ) ≤ (weight m)^3 := by
  have h : (3 : ℝ) ^ cardFactors m ≤ m := by exact_mod_cast odd_lower hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (odd_ne_zero hm)
  have h8 : ((2 : ℝ) ^ cardFactors m)^3 ≤ (m : ℝ)^2 := calc
    _ = (8 : ℝ)^cardFactors m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (9 : ℝ)^cardFactors m := by gcongr; norm_num
    _ = ((3 : ℝ)^cardFactors m)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := by gcongr
  rw [weight, div_pow, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h8 hmpos.le]

lemma weight_inj {m k : ℕ} (hm : Odd m) (hk : Odd k) (h : weight m = weight k) : m = k := by
  have hh := (div_eq_div_iff (by positivity : (2 : ℝ)^cardFactors m ≠ 0)
    (by positivity : (2 : ℝ)^cardFactors k ≠ 0)).mp h
  have he : 2 ^ cardFactors k * m = 2 ^ cardFactors m * k := by
    exact_mod_cast (show (2:ℝ)^cardFactors k * m = 2^cardFactors m * k by linarith)
  have hc := congrArg (fun x : ℕ => ordCompl[2] x) he
  simpa [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hm.not_two_dvd_nat,
    Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hk.not_two_dvd_nat] using hc

/-- Every normalized weight is represented by exactly one positive odd integer. -/
def W := {r : ℝ | ∃ m : ℕ, Odd m ∧ weight m = r}

instance : OrderBot W where
  bot := ⟨1, 1, by decide, by simp [weight]⟩
  bot_le x := by
    obtain ⟨m, hm, h⟩ := x.property
    change 1 ≤ x.val
    rw [← h]
    exact one_le_weight hm

lemma finite_section (y : ℝ) : {x : W | x.val ≤ y}.Finite := by
  obtain ⟨B, hB⟩ := exists_nat_gt (y^3)
  have hsub : Subtype.val '' {x : W | x.val ≤ y} ⊆ weight '' Set.Iio B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, h⟩ := x.property
    refine ⟨m, ?_, h⟩
    have hxy : weight m ≤ y := h.trans_le hx
    have hby : (m : ℝ) < B := (odd_le_weight_cube hm).trans_lt <|
      lt_of_le_of_lt (by gcongr; linarith [one_le_weight hm] : (weight m)^3 ≤ y^3) hB
    exact_mod_cast hby
  exact ((Set.finite_Iio B).image weight |>.subset hsub).of_finite_image Subtype.val_injective.injOn

local instance : LocallyFiniteOrder W :=
  LocallyFiniteOrder.ofFiniteIcc fun _ b => (finite_section b.val).subset fun _ h => h.2

local instance : SuccOrder W := LinearLocallyFiniteOrder.succOrder _
local instance : PredOrder W := LinearLocallyFiniteOrder.predOrder _

instance : NoMaxOrder W where
  exists_gt x := by
    obtain ⟨m, hm, h⟩ := x.property
    refine ⟨⟨weight (3*m), 3*m, (by decide : Odd 3).mul hm, rfl⟩, ?_⟩
    change x.val < weight (3*m)
    rw [← h, weight_mul (by decide) (odd_ne_zero hm)]
    have h3 : weight 3 = 3/2 := by norm_num [weight, cardFactors_apply_prime Nat.prime_three]
    rw [h3]
    linarith [one_le_weight hm]

/-- The increasing enumeration of all possible normalized odd parts. -/
def enumeration : ℕ ≃o W := (orderIsoNatOfLinearSuccPredArch (ι := W)).symm

def b (n : ℕ) : ℝ := (enumeration n).val

lemma b_mono : StrictMono b := fun _ _ h => enumeration.strictMono h

lemma b_one_le (n : ℕ) : 1 ≤ b n := by
  obtain ⟨m, hm, h⟩ := (enumeration n).property
  exact (one_le_weight hm).trans_eq h

lemma weight_le (m : ℕ) : weight m ≤ m :=
  div_le_self (Nat.cast_nonneg m) (one_le_pow₀ (by norm_num))

def fromOdd (j : ℕ) : W :=
  ⟨weight (2*j+1), 2*j+1, ⟨j, rfl⟩, rfl⟩

lemma fromOdd_injective : Function.Injective fromOdd := by
  intro j k h
  have h' := weight_inj (m := 2*j+1) (k := 2*k+1) ⟨j, rfl⟩ ⟨k, rfl⟩ (congrArg Subtype.val h)
  omega

lemma b_upper (n : ℕ) : b n ≤ 2 * (n : ℝ) + 1 := by
  classical
  by_contra! hn
  let f := fun j => enumeration.symm (fromOdd j)
  have hsub : (Finset.range (n+1)).image f ⊆ Finset.range n := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_range.mpr
    apply enumeration.strictMono.lt_iff_lt.mp
    change enumeration (enumeration.symm (fromOdd j)) < enumeration n
    rw [enumeration.apply_symm_apply]
    change weight (2*j+1) < b n
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hcast : ((2*j+1 : ℕ) : ℝ) ≤ 2*(n : ℝ)+1 := by exact_mod_cast (show 2*j+1 ≤ 2*n+1 by omega)
    exact (weight_le _).trans_lt (hcast.trans_lt hn)
  have hc := Finset.card_le_card hsub
  have hinj : Function.Injective f := enumeration.symm.injective.comp fromOdd_injective
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_range] at hc
  omega

open OMA.S_oeis_a101695

lemma card_two_mul {m : ℕ} (k : ℕ) (hm : m ≠ 0) :
    cardFactors (2^k*m) = k + cardFactors m := by
  rw [cardFactors_mul (by positivity) hm, cardFactors_apply_prime_pow Nat.prime_two]

lemma almost_infinite {n : ℕ} (hn : 0 < n) : (Set.ofPred (IsAlmostPrime n)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro t
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (t+1)
  refine ⟨2^(n-1)*p, ⟨Nat.mul_pos (by positivity) hp'.pos, ?_⟩, ?_⟩
  · change cardFactors (2^(n-1)*p) = n
    rw [card_two_mul _ hp'.ne_zero, cardFactors_apply_prime hp']
    omega
  · calc t < p := by omega
         _ ≤ 2^(n-1)*p := Nat.le_mul_of_pos_left _ (by positivity)

lemma normalized_mem {n v : ℕ} (hv : IsAlmostPrime n v) : (v : ℝ)/2^n ∈ W := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by have := hv.1; omega : v ≠ 0)
  have hk : k + cardFactors m = n := (card_two_mul k (odd_ne_zero hm)).symm.trans hv.2
  refine ⟨m, hm, ?_⟩
  rw [← hk, pow_add, weight]
  push_cast
  field_simp

lemma realize {m n : ℕ} (hm : Odd m) (hn : cardFactors m ≤ n) :
    ∃ v : ℕ, IsAlmostPrime n v ∧ (v : ℝ)/2^n = weight m := by
  let k := n - cardFactors m
  have hk : k + cardFactors m = n := Nat.sub_add_cancel hn
  refine ⟨2^k*m, ⟨Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (odd_ne_zero hm)),
    (card_two_mul k (odd_ne_zero hm)).trans hk⟩, ?_⟩
  rw [← hk, pow_add, weight]
  push_cast
  field_simp

lemma exp_beats_linear {n : ℕ} (hn : 10 ≤ n) : 2*(n : ℝ)+1 < (3/2 : ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- Rank of the normalized weight of the i-th n-almost prime in the full weight set. -/
def ranked {n : ℕ} (hn : 0 < n) (i : ℕ) : ℕ :=
  enumeration.symm ⟨_, normalized_mem (Nat.nth_mem_of_infinite (almost_infinite hn) i)⟩

lemma ranked_mono {n : ℕ} (hn : 0 < n) : StrictMono (ranked hn) := by
  intro i j hij
  apply enumeration.symm.strictMono
  change (Nat.nth (IsAlmostPrime n) i : ℝ)/2^n < (Nat.nth (IsAlmostPrime n) j : ℝ)/2^n
  gcongr
  exact Nat.nth_strictMono (almost_infinite hn) hij

lemma initial_segment {n : ℕ} (hn : 10 ≤ n) : ∀ j ≤ n, ∃ i, ranked (by omega : 0 < n) i = j := by
  classical
  intro j hj
  obtain ⟨m, hm, h⟩ := (enumeration j).property
  have hex : (3/2 : ℝ) ^ cardFactors m < (3/2 : ℝ)^n := calc
    _ ≤ weight m := exp_le_weight hm
    _ = b j := h
    _ ≤ b n := b_mono.monotone hj
    _ ≤ 2*(n : ℝ)+1 := b_upper n
    _ < _ := exp_beats_linear hn
  have hlen : cardFactors m ≤ n := le_of_lt ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<3/2)).mp hex)
  obtain ⟨v, hv, heq⟩ := realize hm hlen
  refine ⟨Nat.count (IsAlmostPrime n) v, ?_⟩
  apply enumeration.injective
  rw [ranked, enumeration.apply_symm_apply]
  apply Subtype.ext
  dsimp only
  rw [Nat.nth_count hv]
  exact heq.trans h

lemma strictMono_fixed {f : ℕ → ℕ} (hf : StrictMono f) {n : ℕ}
    (h : ∀ j ≤ n, ∃ i, f i = j) : ∀ j ≤ n, f j = j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨i, hi⟩ := h j hj
    have hij : i ≤ j := (hf.id_le i).trans_eq hi
    obtain hlt | rfl := lt_or_eq_of_le hij
    · have := ih i hlt (hij.trans hj)
      omega
    · exact hi

/-- For large n the first n weights can all be realized with exactly n prime factors. -/
lemma diagonal_eq {n : ℕ} (hn : 10 ≤ n) : (a n : ℝ) = 2^n * b (n-1) := by
  have hp : 0 < n := by omega
  have hr := strictMono_fixed (ranked_mono hp) (initial_segment hn) (n-1) (by omega)
  have he := congrArg (fun i => (enumeration i).val) hr
  change (enumeration (enumeration.symm _)).val = b (n-1) at he
  rw [enumeration.apply_symm_apply] at he
  have heq : (Nat.nth (IsAlmostPrime n) (n-1) : ℝ)/2^n = b (n-1) := he
  rw [a, if_neg hp.ne']
  exact (div_eq_iff (by positivity)).mp heq |>.trans (mul_comm _ _)

lemma W_mul {x y : ℝ} (hx : x ∈ W) (hy : y ∈ W) : x*y ∈ W := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := hy
  exact ⟨m*k, hm.mul hk, weight_mul (odd_ne_zero hm) (odd_ne_zero hk)⟩

lemma W_pow {x : ℝ} (hx : x ∈ W) (k : ℕ) : x^k ∈ W := by
  induction k with
  | zero => exact ⟨1, by decide, by simp [weight]⟩
  | succ k ih => simpa only [pow_succ] using W_mul ih hx

lemma b_surj {x : ℝ} (hx : x ∈ W) : ∃ j, b j = x :=
  ⟨enumeration.symm ⟨x, hx⟩, congrArg Subtype.val (enumeration.apply_symm_apply _)⟩

lemma b_atTop : Tendsto b atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone b_mono.monotone
  intro x
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 3/2)
  have hw : (3/2 : ℝ) ∈ W := ⟨3, by decide, by norm_num [weight, cardFactors_apply_prime Nat.prime_three]⟩
  obtain ⟨j, hj⟩ := b_surj (W_pow hw k)
  exact ⟨j, hj ▸ hk.le⟩

lemma close_pair {r : ℝ} (hr : 1 < r) :
    ∃ u ∈ W, ∃ v ∈ W, 1 < u ∧ u < v ∧ v < r*u := by
  suffices h : ∃ i : ℕ, b (i+2) < r*b (i+1) by
    obtain ⟨i, hi⟩ := h
    exact ⟨b (i+1), (enumeration _).property, b (i+2), (enumeration _).property,
      (b_one_le 0).trans_lt (b_mono (by omega)), b_mono (by omega), hi⟩
  by_contra! h
  have hpow (k : ℕ) : r^k ≤ b (k+1) := by
    induction k with
    | zero => simpa using b_one_le 1
    | succ k ih =>
      rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (h k)
  obtain ⟨k, hk⟩ := Real.exists_natCast_add_one_lt_pow_of_one_lt hr
  have hkpos : 0 < k := by by_contra! hz; have := Nat.eq_zero_of_le_zero hz; subst k; norm_num at hk
  have hkc : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hc : (8 : ℝ) ≤ ((k : ℝ)+1)^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith : (2:ℝ)≤(k:ℝ)+1) 3]
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (k:ℝ)+1)
  have h4 : ((k : ℝ)+1)^4 < (r^k)^4 := by gcongr
  have hmax := (hpow (k*4)).trans (b_upper (k*4+1))
  rw [pow_mul] at hmax
  push_cast at hmax
  nlinarith

/-- Products of two close weights give a multiplicative net on an entire real tail. -/
lemma mesh {u v : ℝ} (hu : u ∈ W) (hv : v ∈ W) (hu1 : 1 < u) (huv : u < v) :
    ∃ X : ℝ, ∀ x ≥ X, ∃ y ∈ W, x < y ∧ y ≤ (v/u)*x := by
  have up : 0 < u := by linarith
  have ht : 1 < v/u := (one_lt_div up).mpr huv
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt u ht
  refine ⟨u^K, fun x hx => ?_⟩
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near ((one_le_pow₀ hu1.le).trans hx) hu1
  have hk : K ≤ k := by
    have hh := (pow_lt_pow_iff_right₀ hu1).mp (hx.trans_lt hkhi)
    omega
  have pk : 0 < u^k := pow_pos up _
  have hsm : x/u^k < u := (div_lt_iff₀ pk).mpr (by simpa [pow_succ, mul_comm] using hkhi)
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near ((one_le_div pk).mpr hklo) ht
  have hjk : j+1 ≤ k := (pow_lt_pow_iff_right₀ ht).mp
    (hjlo.trans_lt (hsm.trans (hK.trans_le (pow_le_pow_right₀ ht.le hk))))
  let y := u^(k-(j+1))*v^(j+1)
  have hy : y = (v/u)^(j+1)*u^k := by
    unfold y
    have hpows : u^k = u^(k-(j+1))*u^(j+1) := by rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [div_pow, hpows]
    field_simp
  refine ⟨y, W_mul (W_pow hu _) (W_pow hv _), ?_, ?_⟩
  · rw [hy]
    exact (div_lt_iff₀ pk).mp hjhi
  · rw [hy, pow_succ]
    have hle := (le_div_iff₀ pk).mp hjlo
    nlinarith [mul_le_mul_of_nonneg_left hle (le_trans zero_le_one ht.le)]

lemma b_ratio : Tendsto (fun n => b (n+1)/b n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards with n
    exact hr.trans ((one_lt_div (lt_of_lt_of_le zero_lt_one (b_one_le n))).mpr (b_mono (by omega)))
  · intro r hr
    obtain ⟨u, hu, v, hv, hu1, huv, hvu⟩ := close_pair hr
    obtain ⟨X, hX⟩ := mesh hu hv hu1 huv
    filter_upwards [b_atTop.eventually_ge_atTop X] with n hn
    obtain ⟨y, hyW, hy, hyr⟩ := hX (b n) hn
    obtain ⟨j, rfl⟩ := b_surj hyW
    have hnj : n < j := b_mono.lt_iff_lt.mp hy
    have hle := (b_mono.monotone (show n+1 ≤ j from hnj)).trans hyr
    have bp : 0 < b n := lt_of_lt_of_le zero_lt_one (b_one_le n)
    exact (div_le_iff₀ bp).mpr hle |>.trans_lt ((div_lt_iff₀ (by linarith : 0 < u)).mpr hvu)

lemma ratio_limit : Tendsto (fun n => (a (n+1) : ℝ)/(a n : ℝ)) atTop (𝓝 2) := by
  have hs : Tendsto (fun n : ℕ => n-1) atTop atTop := tendsto_atTop_atTop.mpr
    fun N => ⟨N+1, fun n hn => by omega⟩
  have hlim := (tendsto_const_nhds (x := (2:ℝ))).mul (b_ratio.comp hs)
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 10] with n hn
  rw [diagonal_eq (by omega : 10 ≤ n+1), diagonal_eq hn, Nat.add_sub_cancel, pow_succ]
  have hsub : n-1+1=n := by omega
  change 2 * (b (n-1+1) / b (n-1)) = _
  rw [hsub]
  field_simp

open Finset

lemma transport_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (A : α → ℝ) (B : β → ℝ)
    (maps : ∀ i ∈ s, f i ∈ t) (inj : Set.InjOn f (s : Set α))
    (comp : ∀ i ∈ s, A i ≤ B (f i)) (nonneg : ∀ j ∈ t, 0 ≤ B j) :
    ∑ i ∈ s, A i ≤ ∑ j ∈ t, B j := calc
  _ ≤ ∑ i ∈ s, B (f i) := Finset.sum_le_sum comp
  _ = ∑ j ∈ s.image f, B j := (Finset.sum_image inj).symm
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
    (by intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact maps i hi)
    (fun j hj _ => nonneg j hj)

def interval (Y : ℕ) := Finset.Icc 1 Y
def harmonicSum (Y : ℕ) : ℝ := ∑ m ∈ interval Y, (m : ℝ)⁻¹
def divisorSum (Y : ℕ) : ℝ := ∑ m ∈ interval Y, (m.divisors.card : ℝ)/(m : ℝ)
def oddSet (Y : ℕ) := (interval Y).filter Odd
def Z (Y k : ℕ) : ℝ := ∑ m ∈ oddSet Y, ((weight m)⁻¹)^k

/-- Summing over divisors pairs each divisor d with its complementary divisor m/d. -/
lemma divisor_bound (Y : ℕ) : divisorSum Y ≤ (harmonicSum Y)^2 := by
  classical
  let s := (interval Y).sigma fun m => m.divisors
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hprod {p : Σ _ : ℕ, ℕ} (hp : p ∈ s) : p.2 * (p.1/p.2) = p.1 := by
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hbounds {p : Σ _ : ℕ, ℕ} (hp : p ∈ s) : f p ∈ interval Y ×ˢ interval Y := by
    obtain ⟨hm, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hmp, hmy⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hdiv, hm0⟩ := Nat.mem_divisors.mp hd
    have hdp := Nat.pos_of_mem_divisors hd
    have hdle := Nat.le_of_dvd hmp hdiv
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdp, hdle.trans hmy⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hdle hdp, (Nat.div_le_self _ _).trans hmy⟩⟩
  have hinj : Set.InjOn f (s : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨m,d⟩ hp ⟨m',d'⟩ hp' he
    have hh := congrArg (fun p : ℕ × ℕ => p.1*p.2) he
    change d*(m/d) = d'*(m'/d') at hh
    have h₁ := hprod hp
    have h₂ := hprod hp'
    dsimp only at h₁ h₂
    have hm : m=m' := h₁.symm.trans (hh.trans h₂)
    have hd : d=d' := congrArg Prod.fst he
    cases hm; cases hd; rfl
  calc
    divisorSum Y = ∑ p ∈ s, (p.1 : ℝ)⁻¹ := by
      dsimp only [s]
      rw [Finset.sum_sigma]
      simp [divisorSum, div_eq_mul_inv]
    _ ≤ ∑ p ∈ interval Y ×ˢ interval Y, (p.1 : ℝ)⁻¹*(p.2 : ℝ)⁻¹ := by
      apply transport_sum s _ f _ _ (fun _ hp => hbounds hp) hinj
      · intro p hp
        have he : ((f p).1:ℝ) * ((f p).2:ℝ) = p.1 := by exact_mod_cast hprod hp
        rw [← mul_inv, he]
      · intro p hp; positivity
    _ = _ := by
      rw [Finset.sum_product]
      simp [harmonicSum, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

lemma sf_divisors {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2^cardFactors m := by
  rw [Nat.card_divisors hm.ne_zero]
  have hprod : m.primeFactors.prod (m.factorization · + 1) =
      ∏ _p ∈ m.primeFactors, (2:ℕ) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [hprod, Finset.prod_const, cardFactors_apply]
  have hc : m.primeFactors.card = m.primeFactorsList.length := by
    simpa only [Nat.toFinset_factors] using List.toFinset_card_of_nodup hm.nodup_primeFactorsList
  rw [hc]

lemma split_exists (m : ℕ) :
    ∃ p : ℕ × ℕ, p.2^2*p.1 = m ∧ Squarefree p.1 := by
  obtain ⟨a,b,h,hs⟩ := Nat.sq_mul_squarefree m
  exact ⟨(a,b), h, hs⟩

def parts (m : ℕ) : ℕ × ℕ := (split_exists m).choose
lemma parts_spec (m : ℕ) :
    (parts m).2^2*(parts m).1 = m ∧ Squarefree (parts m).1 := (split_exists m).choose_spec

lemma parts_inj : Function.Injective parts := by
  intro m n h
  exact (parts_spec m).1.symm.trans <| (congrArg (fun p : ℕ × ℕ => p.2^2*p.1) h).trans (parts_spec n).1

lemma split_odd {m : ℕ} (hm : Odd m) : Odd (parts m).1 ∧ Odd (parts m).2 := by
  have h : Odd ((parts m).2^2 * (parts m).1) := by rw [(parts_spec m).1]; exact hm
  simp only [pow_two, Nat.odd_mul, and_self] at h
  exact h.symm

lemma parts_mem {m Y : ℕ} (hm : m ∈ oddSet Y) : parts m ∈ interval Y ×ˢ oddSet Y := by
  obtain ⟨hmI, hmO⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmp, hmY⟩ := Finset.mem_Icc.mp hmI
  obtain ⟨ha,hb⟩ := split_odd hmO
  have hp := (parts_spec m).1
  have ha' := Nat.pos_of_ne_zero (odd_ne_zero ha)
  have hb' := Nat.pos_of_ne_zero (odd_ne_zero hb)
  have hla := Nat.le_mul_of_pos_left (parts m).1 (pow_pos hb' 2)
  have hlb := Nat.le_mul_of_pos_right ((parts m).2^2) ha'
  have hsq : (parts m).2 ≤ (parts m).2^2 := Nat.le_self_pow (by decide) _
  rw [hp] at hla hlb
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha', hla.trans hmY⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb', hsq.trans (hlb.trans hmY)⟩, hb⟩⟩

/-- Extract the squarefree factor. Its number of divisors is exactly two to the
power of its number of prime factors. The remaining weight occurs squared. -/
lemma moment_step (Y k : ℕ) (hk : 1 ≤ k) : Z Y k ≤ divisorSum Y * Z Y (2*k) := by
  classical
  let F : ℕ × ℕ → ℝ := fun p => (p.1.divisors.card : ℝ)/(p.1:ℝ) * ((weight p.2)⁻¹)^(2*k)
  calc
    _ ≤ ∑ p ∈ interval Y ×ˢ oddSet Y, F p := by
      apply transport_sum _ _ parts _ _ (fun _ hm => parts_mem hm) parts_inj.injOn
      · intro m hm
        obtain ⟨ha,hb⟩ := split_odd (Finset.mem_filter.mp hm).2
        have hA := one_le_weight ha
        have hB := one_le_weight hb
        have ha0 := odd_ne_zero ha
        have hb0 := odd_ne_zero hb
        have hwm : weight m = (weight (parts m).2)^2 * weight (parts m).1 := calc
          weight m = weight ((parts m).2^2*(parts m).1) := congrArg weight (parts_spec m).1.symm
          _ = _ := by
            rw [weight_mul (pow_ne_zero _ hb0) ha0, pow_two (parts m).2, weight_mul hb0 hb0, pow_two]
        have hsmall : ((weight (parts m).1)⁻¹)^k ≤ (weight (parts m).1)⁻¹ :=
          (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hA))
            (inv_le_one_of_one_le₀ hA) hk).trans_eq (pow_one _)
        have heq : (weight (parts m).1)⁻¹ = ((parts m).1.divisors.card : ℝ)/((parts m).1 : ℝ) := by
          rw [sf_divisors (parts_spec m).2, weight, inv_div]
          push_cast
          rfl
        calc
          ((weight m)⁻¹)^k = ((weight (parts m).1)⁻¹)^k * ((weight (parts m).2)⁻¹)^(2*k) := by
            simp only [hwm, mul_inv, mul_pow, pow_mul, inv_pow]
            ring
          _ ≤ F (parts m) := by
            exact mul_le_mul_of_nonneg_right (hsmall.trans_eq heq)
              (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hB)) _)
      · intro p hp
        have hB := one_le_weight (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        dsimp [F]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hB)) _)
    _ = _ := by
      rw [Finset.sum_product]
      simp [F, divisorSum, Z, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

def squareSum : ℝ := ∑' m : ℕ, ((m : ℝ)^2)⁻¹

lemma squareSum_nonneg : 0 ≤ squareSum := tsum_nonneg fun _ => by positivity

lemma eighth_bound (Y : ℕ) : Z Y 8 ≤ squareSum := by
  calc
    _ ≤ ∑ m ∈ oddSet Y, ((m : ℝ)^2)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨_, hodd⟩ := Finset.mem_filter.mp hm
      have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (odd_ne_zero hodd)
      have h1 := one_le_weight hodd
      have h2 : (m : ℝ)^2 ≤ (weight m)^8 := calc
        _ ≤ ((weight m)^3)^2 := pow_le_pow_left₀ hmpos.le (odd_le_weight_cube hodd) _
        _ = (weight m)^6 := by ring
        _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
      rw [inv_pow]
      exact inv_anti₀ (by positivity) h2
    _ ≤ _ := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun _ _ => by positivity)

lemma reciprocal_sum_bound (Y : ℕ) : Z Y 1 ≤ squareSum * (harmonicSum Y)^6 := by
  have hd0 : 0 ≤ divisorSum Y := by unfold divisorSum; positivity
  have h1 := moment_step Y 1 (by decide)
  have h2 := moment_step Y 2 (by decide)
  have h4 := moment_step Y 4 (by decide)
  calc
    Z Y 1 ≤ divisorSum Y * (divisorSum Y * (divisorSum Y * squareSum)) :=
      h1.trans <| mul_le_mul_of_nonneg_left (h2.trans <| mul_le_mul_of_nonneg_left
        (h4.trans <| mul_le_mul_of_nonneg_left (eighth_bound Y) hd0) hd0) hd0
    _ = squareSum * (divisorSum Y)^3 := by ring
    _ ≤ squareSum * ((harmonicSum Y)^2)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd0 (divisor_bound Y) _) squareSum_nonneg
    _ = _ := by ring

def core (j : ℕ) : ℕ := (enumeration j).property.choose

lemma core_spec (j : ℕ) : Odd (core j) ∧ weight (core j) = b j :=
  (enumeration j).property.choose_spec

lemma rank_bound (n : ℕ) :
    (n : ℝ)+1 ≤ b n * (squareSum * (harmonicSum ((2*n+1)^3))^6) := by
  let Y := (2*n+1)^3
  have hmap {j : ℕ} (hj : j ∈ Finset.range (n+1)) : core j ∈ oddSet Y := by
    have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨hod, hw⟩ := core_spec j
    have hcap : (core j : ℝ) ≤ (2*(n:ℝ)+1)^3 := calc
      _ ≤ (weight (core j))^3 := odd_le_weight_cube hod
      _ = (b j)^3 := by rw [hw]
      _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans (b_one_le j))
        ((b_mono.monotone hjn).trans (b_upper n)) _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (odd_ne_zero hod),
      by exact_mod_cast hcap⟩, hod⟩
  have h := transport_sum (Finset.range (n+1)) (oddSet Y) core (fun _ => (1:ℝ))
    (fun m => b n * (weight m)⁻¹) (fun _ hj => hmap hj) (by
      intro i hi j hj h
      exact b_mono.injective <| (core_spec i).2.symm.trans ((congrArg weight h).trans (core_spec j).2))
    (by
      intro j hj
      rw [(core_spec j).2, ← div_eq_mul_inv]
      exact (one_le_div (lt_of_lt_of_le zero_lt_one (b_one_le j))).mpr
        (b_mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    (by
      intro m hm
      exact mul_nonneg (zero_le_one.trans (b_one_le n)) (inv_nonneg.mpr
        (zero_le_one.trans (one_le_weight (Finset.mem_filter.mp hm).2))))
  have hs : (n : ℝ)+1 ≤ b n * Z Y 1 := by
    simpa [Z, Finset.mul_sum] using h
  exact hs.trans <| mul_le_mul_of_nonneg_left (reciprocal_sum_bound Y) (zero_le_one.trans (b_one_le n))

lemma harmonic_log (Y : ℕ) : harmonicSum Y ≤ 1+Real.log Y := by
  simpa [harmonicSum, interval, harmonic_eq_sum_Icc] using harmonic_le_one_add_log Y

lemma harmonic_diagonal {n : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ Real.log n) :
    harmonicSum ((2*(n-1)+1)^3) ≤ 7*Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (0 : ℝ) < (2*(n-1)+1 : ℕ) := by positivity
  have hsmall : 2*(n-1)+1 ≤ n^2 := by
    have h1 : n-1 ≤ n := Nat.sub_le _ _
    nlinarith [Nat.mul_le_mul (show 3 ≤ n from hn) (le_refl n)]
  have hlog : Real.log (2*(n-1)+1 : ℕ) ≤ Real.log ((n : ℝ)^2) := by
    apply Real.log_le_log hu
    exact_mod_cast hsmall
  rw [Real.log_pow] at hlog
  have h := harmonic_log ((2*(n-1)+1)^3)
  rw [Nat.cast_pow, Real.log_pow] at h
  push_cast at hlog h
  linarith

lemma polylog_bound : ∃ b c : ℝ, b < c ∧ ∀ᶠ n : ℕ in atTop,
    (Real.log (n : ℝ)) ^ b < (a n : ℝ)/((n : ℝ)*2^n) ∧
    (a n : ℝ)/((n : ℝ)*2^n) < (Real.log (n : ℝ)) ^ c := by
  refine ⟨-7, 1, by norm_num, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10, ht.eventually_gt_atTop (squareSum*7^6+3)] with n hn hlog
  have hp : 0 < n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast hp
  have hs := squareSum_nonneg
  have hl : 1 ≤ Real.log n := by nlinarith
  have hsub : n-1+1 = n := by omega
  have cast_sub : ((n-1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hsub
  have hratio : (a n : ℝ)/((n : ℝ)*2^n) = b (n-1)/(n : ℝ) := by
    rw [diagonal_eq hn]
    field_simp
  rw [hratio, Real.rpow_one]
  constructor
  · have hr := rank_bound (n-1)
    rw [cast_sub] at hr
    have hH := harmonic_diagonal (by omega : 3 ≤ n) hl
    have hH0 : 0 ≤ harmonicSum ((2*(n-1)+1)^3) := by unfold harmonicSum; positivity
    have hf := pow_le_pow_left₀ hH0 hH 6
    have hb0 : 0 < b (n-1) := lt_of_lt_of_le zero_lt_one (b_one_le _)
    have hbase := hr.trans <| mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hs) hb0.le
    have hconst : squareSum*7^6 < Real.log n := by linarith
    have hh := mul_lt_mul_of_pos_right hconst (by positivity : 0 < (Real.log n)^6)
    have hstrong : (n:ℝ) < b (n-1) * (Real.log n)^7 := hbase.trans_lt <|
      mul_lt_mul_of_pos_left (by nlinarith [hh] : squareSum*(7*Real.log n)^6 < (Real.log n)^7) hb0
    rw [Real.rpow_neg (by linarith : 0 ≤ Real.log n), show (7:ℝ)=(7:ℕ) by norm_num,
      Real.rpow_natCast, ← one_div, div_lt_div_iff₀ (by positivity) hnp, one_mul]
    exact hstrong
  · apply (div_lt_iff₀ hnp).mpr
    have hub := b_upper (n-1)
    have h3 : (3 : ℝ) < Real.log n := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h3 hnp]

end
end KoaOkano.AlmostPrimeDiagonal

theorem OMA.solution : type_of% @OMA.S_oeis_a101695.main :=
  ⟨KoaOkano.AlmostPrimeDiagonal.ratio_limit, KoaOkano.AlmostPrimeDiagonal.polylog_bound⟩
