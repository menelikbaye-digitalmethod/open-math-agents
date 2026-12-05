import FormalConjectures.Paper.PartitionParity

/-!
# An explicit finite prefix and a prime-pair reduction for odd partition values

The finite bound holds unconditionally for every real 2 ≤ x ≤ 2^50.
For larger x we count the ordered prime pairs in Liuquan Wang,
*New Lower Bounds for Even and Odd Values of the Partition Function*,
arXiv:2611.10899, Proposition 3.1(2) and Lemma 3.5. The dyadic density
hypothesis specifies the constants and the starting scale.
The inverse-series argument uses the Euler product from merged PR 34634
and the Kolberg proof credited there. The elementary lower bound near 2
uses the log estimate from merged PR 8562.
-/

open PowerSeries PowerSeries.WithPiTopology Finset

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2

/-- Effective dyadic count of the prime pairs selected by the odd coefficient of
the eleventh power and the missing square. Wang's Lemma 3.5 gives positive
asymptotic density for the prime coefficient condition. -/
def H1 : Prop := ∀ t : ℕ, 25 ≤ t →
  let Y := 2^t
  ∃ G : Finset (ℕ × ℕ), Y*(Y.sqrt+1) ≤ 64*G.card ∧
    ∀ ds ∈ G, ds.1.Prime ∧ ds.2.Prime ∧ Y ≤ ds.1 ∧ ds.1 ≤ 2*Y ∧
      Y ≤ ds.2 ∧ ds.2 ≤ 2*Y ∧ ds.1%24=5 ∧ ds.2%24=11 ∧
      coeff ((ds.2-11)/24) ((pentagonalSeries (ZMod 2))^11) ≠ 0 ∧
      ∀ u : ℕ, ds.1+ds.2 ≠ 16*u^2

/-- The pointwise odd witness from Wang's Proposition 3.1(2) and Lemma 3.5.
Modulo two, C(q) = q E(q^24), where E is Euler's pentagonal series. -/
def H2 : Prop := ∀ Y d s : ℕ, 5 < Y → d.Prime → s.Prime →
  Y ≤ d → d ≤ 2*Y → Y ≤ s → s ≤ 2*Y → d%24=5 → s%24=11 →
  coeff ((s-11)/24) ((pentagonalSeries (ZMod 2))^11) ≠ 0 →
  (∀ u : ℕ, d+s ≠ 16*u^2) →
  ∃ n u : ℕ, Odd (Nat.partitionNumber n) ∧
    ((16*u^2 < s ∧ 24*n = d*(s-16*u^2)+1) ∨
     (16*u^2 < d ∧ 24*n = s*(d-16*u^2)+1))

/-- The Euler inverse from merged PR 34634 and its credited Kolberg proof. -/
theorem prod_eq_one :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i+1) : (ZMod 2)⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

/-- The bound from the transfer theorem in merged PR 34634. -/
theorem z_square (z : ℤ) : z^2 ≤ (pentagonal z : ℤ) := by
  have hh := two_mul_natCast_pentagonal z
  rcases le_or_gt z 0 with hn|hp
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (show z-1≤0 by omega)]
  · nlinarith [mul_nonneg hp.le (show 0≤z-1 by omega)]

lemma mk_bits_xor (a b : ℕ) :
    (mk fun n ↦ if (a ^^^ b).testBit n then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if a.testBit n then (1 : ZMod 2) else 0) +
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) := by
  ext n
  simp only [coeff_mk, map_add, Nat.testBit_xor]
  cases a.testBit n <;> cases b.testBit n <;> decide

lemma mk_bits_shift (b g : ℕ) :
    (mk fun n ↦ if (b <<< g).testBit n then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * X ^ g := by
  ext n
  rw [coeff_mk, coeff_mul_X_pow', Nat.testBit_shiftLeft]
  by_cases h : g ≤ n <;> simp [h, coeff_mk]

lemma xor_product (b J : ℕ) (g : ℕ → ℕ) :
    (mk fun n ↦ if (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< g i)) J).testBit n
      then (1 : ZMod 2) else 0) =
    (mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * ∑ i ∈ Finset.range J, X ^ g i := by
  induction J with
  | zero => ext n; simp
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, ← mk_bits_shift, ← mk_bits_xor]

lemma prefix_mul {N : ℕ} (F G U : (ZMod 2)⟦X⟧)
    (eqc : ∀ n < N, coeff n F = coeff n G) :
    ∀ n < N, coeff n (F*U) = coeff n (G*U) := by
  intro n hn
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs : ij.1 + ij.2 = n := by simpa using hij
  rw [eqc ij.1 (by omega)]

lemma neg_one_two (z : ℤ) : (Int.negOnePow z : ZMod 2) = 1 := by
  rcases z.even_or_odd with h | h
  · rw [Int.negOnePow_even _ h]; decide
  · rw [Int.negOnePow_odd _ h]; decide

lemma pentagonal_prefix (K N : ℕ) (hKN : N ≤ (K+1)^2) (n : ℕ) (hn : n < N) :
    coeff n (∑ i ∈ Finset.range (2*K+1), (X : (ZMod 2)⟦X⟧) ^ pentagonal ((i:ℤ)-K)) =
      coeff n (pentagonalSeries (ZMod 2)) := by
  rw [map_sum]
  by_cases hit : n ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hit
    have hz := z_square z
    have bound : (pentagonal z : ℤ) < ((K:ℤ)+1)^2 := by exact_mod_cast (lt_of_lt_of_le hn hKN)
    have hzK : -(K:ℤ) ≤ z ∧ z ≤ K := by
      constructor
      · by_contra! h
        have := mul_nonneg (show 0 ≤ -z-(K+1:ℤ) by omega) (show 0 ≤ -z+(K+1:ℤ) by omega)
        nlinarith
      · by_contra! h
        have := mul_nonneg (show 0 ≤ z-(K+1:ℤ) by omega) (show 0 ≤ z+(K+1:ℤ) by omega)
        nlinarith
    have hcast : (((z+K).toNat : ℕ) : ℤ) = z+K := Int.toNat_of_nonneg (by omega)
    rw [Finset.sum_eq_single (z+K).toNat]
    · rw [show (((z+K).toNat : ℕ) : ℤ)-K=z by omega, coeff_X_pow, if_pos rfl,
        coeff_pentagonalSeries_pentagonal, neg_one_two]
    · intro i _ hi
      have hd : pentagonal z ≠ pentagonal ((i:ℤ)-K) := by
        intro he
        have := pentagonal_injective he
        omega
      simp [coeff_X_pow, hd]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [coeff_pentagonalSeries_eq_zero _ hit]
    apply Finset.sum_eq_zero
    intro i _
    have hd : n ≠ pentagonal ((i:ℤ)-K) := fun h ↦ hit ⟨_, h.symm⟩
    simp [coeff_X_pow, hd]

lemma certificate {b N K : ℕ} (hKN : N ≤ (K+1)^2)
    (check : (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< pentagonal ((i:ℤ)-K))) (2*K+1)) % 2^N = 1) :
    ∀ n < N, b.testBit n = true ↔ Odd (Nat.partitionNumber n) := by
  let B : (ZMod 2)⟦X⟧ := mk fun n ↦ if b.testBit n then 1 else 0
  let E := pentagonalSeries (ZMod 2)
  let P := mk fun n ↦ (Nat.partitionNumber n : ZMod 2)
  let T := ∑ i ∈ Finset.range (2*K+1), (X : (ZMod 2)⟦X⟧) ^ pentagonal ((i:ℤ)-K)
  have finiteE : ∀ i < N, coeff i T = coeff i E := pentagonal_prefix K N hKN
  have inverse : ∀ i < N, coeff i (B*E) = coeff i 1 := by
    intro i hi
    have emul := prefix_mul T E B finiteE i hi
    rw [mul_comm T B, mul_comm E B] at emul
    rw [← emul]
    change coeff i ((mk fun n ↦ if b.testBit n then (1 : ZMod 2) else 0) * T) = _
    dsimp only [T]
    rw [← xor_product, coeff_mk, coeff_one]
    have hbit := congrArg (fun q : ℕ ↦ q.testBit i) check
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hbit
    rw [hbit]
    cases i with
    | zero => decide
    | succ j => simp [Nat.testBit_add_one]
  have hEP : E*P=1 := by rw [mul_comm]; exact prod_eq_one
  intro n hn
  have hp := prefix_mul (B*E) 1 P inverse n hn
  rw [mul_assoc, hEP, mul_one, one_mul] at hp
  simp only [B, P, coeff_mk] at hp
  have oddEq : Odd (Nat.partitionNumber n) ↔ (Nat.partitionNumber n : ZMod 2) = 1 := by
    rw [Nat.odd_iff]
    change _ ↔ (Nat.partitionNumber n : ZMod 2) = ((1:ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff]
    rfl
  rw [oddEq, ←hp]
  cases b.testBit n <;> decide

lemma byte_count (b : ℕ) :
    (∑ i ∈ Finset.range 8, if b.testBit i then 1 else 0) =
    (let x := b % 256
     let u := x - ((x >>> 1) &&& 85)
     let v := (u &&& 51) + ((u >>> 2) &&& 51)
     (v + (v >>> 4)) &&& 15) := by
  have table : ∀ a : Fin 256,
      (∑ i ∈ Finset.range 8, if a.val.testBit i then 1 else 0) =
      (let u := a.val - ((a.val >>> 1) &&& 85)
       let v := (u &&& 51) + ((u >>> 2) &&& 51)
       (v + (v >>> 4)) &&& 15) := by decide +kernel
  rw [← table ⟨b%256, Nat.mod_lt _ (by decide)⟩]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.testBit_mod_two_pow b 8 i
  simp only [decide_eq_true (Finset.mem_range.mp hi), Bool.true_and] at h
  rw [h]

/-- Split into bytes before evaluating their Hamming weights. -/
lemma byte_tree (d b : ℕ) :
    (∑ i ∈ Finset.range (2^(d+3)), if b.testBit i then 1 else 0) =
    Nat.rec (motive := fun _ ↦ ℕ → ℕ)
      (fun n ↦ let x := n % 256
               let u := x - ((x >>> 1) &&& 85)
               let v := (u &&& 51) + ((u >>> 2) &&& 51)
               (v + (v >>> 4)) &&& 15)
      (fun j f x ↦ f (x % 2^(2^(j+3))) + f (x >>> 2^(j+3))) d b := by
  induction d generalizing b with
  | zero => exact byte_count b
  | succ d ih =>
    rw [show d+1+3=(d+3)+1 by omega, pow_succ, Nat.mul_two, Finset.sum_range_add]
    change _ + _ = _ + _
    congr 1
    · rw [← ih]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
    · simpa only [Nat.testBit_shiftRight] using ih (b >>> 2^(d+3))

set_option maxRecDepth 100000 in
/-- Generate a candidate by multiplying E(X^(2^j)) for 0 ≤ j < 18.
Check the inverse relation independently, then count its odd coefficients in two prefixes. -/
lemma prefix_data : ∃ b : ℕ,
    (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i acc ↦ acc ^^^ (b <<< pentagonal ((i:ℤ)-512))) 1025) %
      2^262144 = 1 ∧
    (∑ i ∈ Finset.range (2^(15+3)), if b.testBit i then 1 else 0) = 130777 ∧
    (∑ i ∈ Finset.range (2^(3+3)), if b.testBit i then 1 else 0) = 37 := by
  let b : ℕ := (Nat.rec (motive := fun _ ↦ ℕ) 1 (fun j acc ↦
    let N : ℕ := 262144
    let stride := 2^j
    let K := 512 >>> (j/2)
    (Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i product ↦
      let shift := stride * pentagonal ((i:ℤ)-K)
      if shift < N then product ^^^ (acc <<< shift) else product) (2*K+1)) % 2^N) 18)
  refine ⟨b, ?_, ?_, ?_⟩
  · dsimp only [b]; decide +kernel
  · rw [byte_tree 15 b]; dsimp only [b]; decide +kernel
  · rw [byte_tree 3 b]; dsimp only [b]; decide +kernel

lemma count_from_certificate (b m : ℕ) (hc : ∀ i < m, b.testBit i = true ↔ Odd (Nat.partitionNumber i)) :
    ((Finset.range m).filter fun i ↦ Odd (Nat.partitionNumber i)).card =
    ∑ i ∈ Finset.range m, if b.testBit i then 1 else 0 := by
  symm
  calc
    _ = ∑ i ∈ Finset.range m, if Odd (Nat.partitionNumber i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hc i (Finset.mem_range.mp hi)]
    _ = _ := by simp

set_option maxRecDepth 100000 in
lemma prefix_counts :
    ((Finset.range 262144).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 130777 ∧
    ((Finset.range 64).filter fun i ↦ Odd (Nat.partitionNumber i)).card = 37 := by
  obtain ⟨b, check, large, small⟩ := prefix_data
  have valid := @certificate b 262144 512 (by decide) check
  exact ⟨(count_from_certificate b 262144 valid).trans large,
    (count_from_certificate b 64 fun i hi ↦ valid i (by omega)).trans small⟩

lemma count_le {K : ℕ} {x : ℝ} (hx : 0 ≤ x) (hk : ∀ n < K, (n:ℝ) ≤ x) :
    ((Finset.range K).filter fun n ↦ Odd (Nat.partitionNumber n)).card ≤
      {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard := by
  have ht : {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact (Nat.le_floor_iff hx).2 hn.1
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ht
  intro n hn
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hn
  exact ⟨hk n (Finset.mem_range.mp ha), hb⟩

lemma prefix_le {K : ℕ} {x : ℝ} (hx : (K:ℝ) ≤ x) :
    ((Finset.range K).filter fun n ↦ Odd (Nat.partitionNumber n)).card ≤
      {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard := by
  apply count_le ((Nat.cast_nonneg K).trans hx)
  intro n hn
  exact (Nat.cast_le.mpr hn.le).trans hx

lemma log_power_large {x : ℝ} (hx : (2:ℝ)^32 ≤ x) :
    10 ≤ Real.log x ^ (7/8:ℝ) := by
  have logbound : (16:ℝ) ≤ Real.log x := calc
    16 ≤ 32 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log ((2:ℝ)^32) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log x := Real.log_le_log (by positivity) hx
  have num : (10:ℝ) ≤ (16:ℝ)^(7/8:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (8:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  exact num.trans (Real.rpow_le_rpow (by norm_num) logbound (by norm_num))

lemma finite_bound (x : ℝ) (hx : 2 ≤ x) (hmax : x ≤ 2^50) :
    0.037 * Real.sqrt x / Real.log x^(7/8:ℝ) ≤
      ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  by_cases hsmall : x ≤ 64
  · have hlog : (1/2:ℝ) ≤ Real.log x :=
      (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
        (Real.log_le_log (by norm_num) hx)
    have hpow : (1/2:ℝ) ≤ Real.log x^(7/8:ℝ) := calc
      (1/2:ℝ) = (1/2:ℝ)^(1:ℝ) := by norm_num
      _ ≤ (1/2:ℝ)^(7/8:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hlog (by norm_num)
    have hs : Real.sqrt x ≤ 8 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    have hcnt := @prefix_le 1 x (by norm_num; linarith)
    simp at hcnt
    have hreal : 1 ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
      exact_mod_cast hcnt
    apply le_trans _ hreal
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpow)).2
    linarith
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).2
    (by linarith [Real.exp_one_lt_three])
  have hpow : 1 ≤ Real.log x^(7/8:ℝ) :=
    (show (1:ℝ)^(7/8:ℝ) = 1 by norm_num) ▸
      Real.rpow_le_rpow (by norm_num) hlog (by norm_num : (0:ℝ) ≤ 7/8)
  by_cases hmed : x ≤ 262144
  · have hcnt := @prefix_le 64 x (by norm_num; linarith)
    rw [prefix_counts.2] at hcnt
    have hreal : 37 ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
      exact_mod_cast hcnt
    have hs : Real.sqrt x ≤ 512 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    apply le_trans _ hreal
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hpow)).2
    linarith
  have hcnt := @prefix_le 262144 x (by norm_num; linarith)
  rw [prefix_counts.1] at hcnt
  have hreal : 130777 ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
    exact_mod_cast hcnt
  apply le_trans _ hreal
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hpow)).2
  by_cases hm : x ≤ 2^32
  · have hs : Real.sqrt x ≤ 65536 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num at hm ⊢; linarith)
    linarith
  · have hs : Real.sqrt x ≤ 33554432 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num at hmax ⊢; linarith)
    linarith [log_power_large (le_of_not_ge hm)]

lemma few_large_factors (M Y : ℕ) (hm : M < Y^3) :
    (M.primeFactors.filter (Y ≤ ·)).card ≤ 2 := by
  by_cases hz : M = 0
  · simp [hz]
  by_contra! h
  obtain ⟨S, hs, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from h)
  have hsub : S ⊆ M.primeFactors := hs.trans (Finset.filter_subset _ _)
  have hdiv := (Finset.prod_dvd_prod_of_subset S M.primeFactors (fun i ↦ i) hsub).trans
    (Nat.prod_primeFactors_dvd M)
  have lower : Y^3 ≤ ∏ p ∈ S, p := calc
    Y^3 = ∏ _ ∈ S, Y := by simp [hc]
    _ ≤ _ := Finset.prod_le_prod' fun p hp ↦ (Finset.mem_filter.mp (hs hp)).2
  exact (not_lt_of_ge (lower.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiv))) hm

lemma witness_data {Y n u ell v : ℕ}
    (hell : ell.Prime) (helly : Y ≤ ell) (hell2 : ell ≤ 2*Y) (hv : v ≤ 2*Y)
    (hu : 16*u^2 < v) (heq : 24*n = ell*(v-16*u^2)+1) :
    n ≤ Y^2 ∧ ell ∈ (24*n-1).primeFactors.filter (Y ≤ ·) ∧
    u ∈ Finset.range (Y.sqrt+1) ∧ (24*n-1)/ell+16*u^2 = v := by
  have hmul : 24*n-1 = ell*(v-16*u^2) := by omega
  have hpos : 0 < ell*(v-16*u^2) := Nat.mul_pos hell.pos (by omega)
  have hbound := Nat.mul_le_mul hell2 ((Nat.sub_le v (16*u^2)).trans hv)
  have hindex : n ≤ Y^2 := by nlinarith only [heq, hbound, hpos]
  refine ⟨hindex, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hell, ?_, ?_⟩, helly⟩,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))), ?_⟩
  · rw [hmul]
    exact dvd_mul_right _ _
  · omega
  · rw [hmul, Nat.mul_div_cancel_left _ hell.pos]
    omega

/-- A partition index has at most two possible large prime factors; a factor and a square
parameter recover the ordered pair since the two prime residue classes are disjoint. -/
lemma count_prime_witnesses (Y : ℕ) (hY : 25 ≤ Y) (G : Finset (ℕ × ℕ))
    (hG : ∀ ds ∈ G, ds.1.Prime ∧ ds.2.Prime ∧ Y ≤ ds.1 ∧ ds.1 ≤ 2*Y ∧
      Y ≤ ds.2 ∧ ds.2 ≤ 2*Y ∧ ds.1%24=5 ∧ ds.2%24=11 ∧
      ∃ n u : ℕ, Odd (Nat.partitionNumber n) ∧
        ((16*u^2 < ds.2 ∧ 24*n = ds.1*(ds.2-16*u^2)+1) ∨
         (16*u^2 < ds.1 ∧ 24*n = ds.2*(ds.1-16*u^2)+1))) :
    G.card ≤ ((Finset.range (Y^2+1)).filter fun n ↦ Odd (Nat.partitionNumber n)).card *
      (2*(Y.sqrt+1)) := by
  classical
  let A := (Finset.range (Y^2+1)).filter fun n ↦ Odd (Nat.partitionNumber n)
  let D := fun n : ℕ ↦ (24*n-1).primeFactors.filter (Y ≤ ·)
  let U := Finset.range (Y.sqrt+1)
  let encode := fun (n : ℕ) (eu : ℕ × ℕ) ↦
    let v := (24*n-1)/eu.1 + 16*eu.2^2
    if eu.1%24=5 then (eu.1,v) else (v,eu.1)
  let F := fun n ↦ ((D n ×ˢ U).image (encode n))
  have covered : G ⊆ A.biUnion F := by
    rintro ⟨d,s⟩ hds
    obtain ⟨hd,hs,hdy,hd2,hsy,hs2,hd5,hs11,n,u,hodd,hw⟩ := hG _ hds
    rcases hw with ⟨hu,heq⟩ | ⟨hu,heq⟩
    · obtain ⟨hn,he,hub,hv⟩ := witness_data hd hdy hd2 hs2 hu heq
      refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd⟩,
        Finset.mem_image.mpr ⟨(d,u), Finset.mem_product.mpr ⟨he,hub⟩, ?_⟩⟩
      simpa only [encode, if_pos hd5, Prod.mk.injEq, true_and] using hv
    · obtain ⟨hn,he,hub,hv⟩ := witness_data hs hsy hs2 hd2 hu heq
      have hs5 : s%24 ≠ 5 := by omega
      refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd⟩,
        Finset.mem_image.mpr ⟨(s,u), Finset.mem_product.mpr ⟨he,hub⟩, ?_⟩⟩
      simpa only [encode, if_neg hs5, Prod.mk.injEq, and_true] using hv
  have fibers (n : ℕ) (hn : n ∈ A) : (F n).card ≤ 2*(Y.sqrt+1) := by
    have bound : n ≤ Y^2 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    have big : 24*n-1 < Y^3 := by
      have hy2 : 0 < Y^2 := pow_pos (by omega) _
      have grow := Nat.mul_le_mul_right (Y^2) hY
      nlinarith only [Nat.sub_le (24*n) 1, bound, grow, hy2]
    calc
      (F n).card ≤ (D n ×ˢ U).card := Finset.card_image_le
      _ = (D n).card*(Y.sqrt+1) := by simp [U]
      _ ≤ _ := Nat.mul_le_mul_right _ (few_large_factors _ _ big)
  calc
    G.card ≤ (A.biUnion F).card := Finset.card_le_card covered
    _ ≤ ∑ n ∈ A, (F n).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ A, 2*(Y.sqrt+1) := Finset.sum_le_sum fibers
    _ = _ := by simp [A]

lemma dyadic_count (h₁ : H1) (h₂ : H2) (t : ℕ) (ht : 25 ≤ t) :
    let Y : ℕ := 2^t
    Y ≤ 128*((Finset.range (Y^2+1)).filter fun n ↦ Odd (Nat.partitionNumber n)).card := by
  let Y : ℕ := 2^t
  change Y ≤ _
  have hY : 25 ≤ Y := (show 25 ≤ 2^25 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  obtain ⟨G, lower, good⟩ := h₁ t ht
  have upper := count_prime_witnesses Y hY G (by
    intro ds hh
    obtain ⟨hd,hs,hdy,hd2,hsy,hs2,hd5,hs11,hc,hn⟩ := good ds hh
    exact ⟨hd,hs,hdy,hd2,hsy,hs2,hd5,hs11,
      h₂ Y ds.1 ds.2 (by omega) hd hs hdy hd2 hsy hs2 hd5 hs11 hc hn⟩)
  apply Nat.le_of_mul_le_mul_right (c := Y.sqrt+1) _ (by omega)
  calc
    Y*(Y.sqrt+1) ≤ 64*G.card := lower
    _ ≤ _ := Nat.mul_le_mul_left 64 upper
    _ = _ := by ring

lemma dyadic_sqrt {x : ℝ} (hx : (2:ℝ)^50 ≤ x) :
    ∃ t : ℕ, 25 ≤ t ∧ ((2^t:ℕ):ℝ)^2 ≤ x ∧ Real.sqrt x ≤ 2*((2^t:ℕ):ℝ) := by
  let m := ⌊Real.sqrt x⌋₊
  have hs : (2:ℝ)^25 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by
    norm_num at hx ⊢; exact hx)
  have hm : 2^25 ≤ m := (Nat.le_floor_iff (Real.sqrt_nonneg _)).2 (by exact_mod_cast hs)
  have hm0 : m ≠ 0 := by omega
  refine ⟨Nat.log 2 m, (Nat.le_log_iff_pow_le (by decide) hm0).2 hm, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 hm0
    have hreal : ((2^(Nat.log 2 m):ℕ):ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.sqrt_nonneg _))
    exact (Real.le_sqrt (by positivity) (by positivity : 0 ≤ x)).1 hreal
  · have hup := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [Nat.pow_succ, Nat.mul_comm] at hup
    have h : ((m:ℝ)+1) ≤ 2*((2^Nat.log 2 m:ℕ):ℝ) := by exact_mod_cast hup
    exact (Nat.lt_floor_add_one (Real.sqrt x)).le.trans h

theorem main : H1 → H2 → type_of% @PartitionParity.bellaiche_nicolas.odd_explicit := by
  intro h₁ h₂ x hx
  by_cases hcut : x ≤ 2^50
  · exact finite_bound x hx hcut
  have hlarge := (lt_of_not_ge hcut).le
  obtain ⟨t,ht,hfloor,hs⟩ := dyadic_sqrt hlarge
  let Y : ℕ := 2^t
  have hcount := @count_le (Y^2+1) x (by linarith) (by
    intro n hn
    apply le_trans _ hfloor
    exact_mod_cast (Nat.le_of_lt_succ hn))
  have hY : (Y:ℝ) ≤ 128*({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
    exact_mod_cast (dyadic_count h₁ h₂ t ht).trans (Nat.mul_le_mul_left 128 hcount)
  have hpow := log_power_large ((by norm_num : (2:ℝ)^32 ≤ 2^50).trans hlarge)
  have hxY : Real.sqrt x ≤ 2*(Y:ℝ) := hs
  have hnonneg : 0 ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by positivity
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpow)).2
  nlinarith only [hY, hxY, hnonneg, mul_nonneg (sub_nonneg.mpr hpow) hnonneg]

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2
