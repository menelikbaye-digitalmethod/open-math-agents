import OMAReductions.R_Erdos388_erdos_388_R1
import Mathlib

-- Reduction Erdos388.erdos_388.R1.H2.R2
-- Credit: @betaww

/-! Split the equal-block length problem into dyadic divisibility, the fixed
ratio theorem, and a bound on the numerator of the reduced ratio in the
remaining range. In that range the square of the upper endpoint exceeds the
cube of the longer length. A single displacement and length pair has at most
one candidate start, characterized by a binomial equation. -/

/- Bounds for two disjoint blocks of positive consecutive integers with equal products.
Pairing factors in the shorter block gives a lower bound for their logarithmic differences. -/

namespace EqualBlocks

private lemma scaled_log_difference {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    b - a ≤ c * (Real.log b - Real.log a) := by
  have hb := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have hmul := mul_le_mul_of_nonneg_right h hb.le
  simp only [sub_mul, div_mul_cancel₀ _ hb.ne', one_mul] at hmul
  calc
    b - a ≤ b * (Real.log b - Real.log a) := by nlinarith only [hmul]
    _ ≤ c * (Real.log b - Real.log a) :=
      mul_le_mul_of_nonneg_right hbc (sub_nonneg.mpr (Real.log_le_log ha hab))

/-- The actual gap between starts controls the spare factors in the longer block. -/
theorem archimedean_gap_bound {m k x l : ℕ} (hlk : l ≤ k) (sep : m + k ≤ x)
    (eqn : (∏ i ∈ Finset.Icc 1 k, (m + i)) = ∏ i ∈ Finset.Icc 1 l, (x + i)) :
    ((x : ℝ) - m) * l ≤ (x + l : ℝ) * ((k - l : ℕ) : ℝ) * Real.log (m + k : ℝ) := by
  let U := Finset.Icc 1 l
  let V := Finset.Icc 1 k
  have sub : U ⊆ V := Finset.Icc_subset_Icc_right hlk
  have cardU : U.card = l := by simp [U, Nat.card_Icc]
  have cardV : V.card = k := by simp [V, Nat.card_Icc]
  have cardRest : (V \ U).card = k - l := by rw [Finset.card_sdiff_of_subset sub, cardV, cardU]
  have pos {r i : ℕ} (n : ℕ) (hi : i ∈ Finset.Icc 1 r) : 0 < (n + i : ℝ) := by
    have h := (Finset.mem_Icc.mp hi).1
    exact_mod_cast (show 0 < n + i by omega)
  have eqR : (∏ i ∈ V, (m + i : ℝ)) = ∏ i ∈ U, (x + i : ℝ) := by
    exact_mod_cast eqn
  have logs := congrArg Real.log eqR
  rw [Real.log_prod (fun i hi => (pos m hi).ne'), Real.log_prod (fun i hi => (pos x hi).ne')] at logs
  have rest : (∑ i ∈ U, (Real.log (x+i : ℝ) - Real.log (m+i : ℝ))) =
      ∑ i ∈ V \ U, Real.log (m+i : ℝ) := by
    rw [Finset.sum_sub_distrib, ← logs, ← Finset.sum_sdiff sub]
    abel
  have pair (i : ℕ) (hi : i ∈ U) : (x : ℝ) - m ≤
      (x+l : ℝ) * (Real.log (x+i : ℝ) - Real.log (m+i : ℝ)) := by
    have hlo := (Finset.mem_Icc.mp hi).2
    have h := scaled_log_difference (pos m hi)
      (show (m + i : ℝ) ≤ (x + i : ℝ) by exact_mod_cast (show m+i ≤ x+i by omega))
      (show (x + i : ℝ) ≤ (x + l : ℝ) by exact_mod_cast (show x+i ≤ x+l by omega))
    linarith only [h]
  have lower := Finset.sum_le_sum (s := U) pair
  simp only [Finset.sum_const, cardU, nsmul_eq_mul, ← Finset.mul_sum] at lower
  have upper : (∑ i ∈ V \ U, Real.log (m+i : ℝ)) ≤ ((k-l : ℕ) : ℝ) * Real.log (m+k : ℝ) := by
    have term (i : ℕ) (hi : i ∈ V \ U) : Real.log (m+i : ℝ) ≤ Real.log (m+k : ℝ) := by
      have hV := (Finset.mem_sdiff.mp hi).1
      have hik := (Finset.mem_Icc.mp hV).2
      exact Real.log_le_log (pos m hV) (by exact_mod_cast (show m+i ≤ m+k by omega))
    simpa only [Finset.sum_const, cardRest, nsmul_eq_mul] using Finset.sum_le_sum term
  rw [rest] at lower
  calc
    ((x : ℝ) - m) * l = l * ((x : ℝ) - m) := mul_comm _ _
    _ ≤ _ := lower
    _ ≤ (x + l : ℝ) * (((k-l : ℕ) : ℝ) * Real.log (m+k : ℝ)) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- A disjoint solution with lengths `k ≥ l > 0` must satisfy the logarithmic bound. -/
theorem archimedean_bound {m k x l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (sep : m + k ≤ x)
    (eqn : (∏ i ∈ Finset.Icc 1 k, (m + i)) = ∏ i ∈ Finset.Icc 1 l, (x + i)) :
    (k : ℝ) * l ≤ (x + l : ℝ) * ((k - l : ℕ) : ℝ) * Real.log (x + l : ℝ) := by
  have hs : (m + k : ℝ) ≤ x := by exact_mod_cast sep
  have hlog : Real.log (m+k : ℝ) ≤ Real.log (x+l : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < m+k by omega))
      (by exact_mod_cast (show m+k ≤ x+l by omega))
  calc
    (k : ℝ) * l ≤ ((x : ℝ) - m) * l := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := archimedean_gap_bound hlk sep eqn
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

end EqualBlocks

/- Combine the dyadic divisibility and the logarithmic product comparison. -/

namespace EqualBlocks

theorem log_gap {k l T : ℕ} (dyadic : 2^((k-l)/2) ≤ T) :
    (↑(k-l) : ℝ) ≤ 4 * (1+Real.log T) := by
  let r := (k-l)/2
  have gap : k-l ≤ 2*r + 1 := by dsimp [r]; omega
  have gap' : (↑(k-l) : ℝ) ≤ 2*(r:ℝ)+1 := by exact_mod_cast gap
  have powr : (2:ℝ)^r ≤ (T:ℝ) := by exact_mod_cast dyadic
  have logs := Real.log_le_log (by positivity : 0<(2:ℝ)^r) powr
  rw [Real.log_pow] at logs
  have two : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    norm_num at h ⊢
    linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr two)]

theorem quadratic_log_bound {k l T : ℕ} (hT : 0 < T) (hlk : l ≤ k) (hkt : k ≤ T)
    (dyadic : 2^((k-l)/2) ≤ T)
    (arch : (k:ℝ)*l ≤ (T:ℝ)*(↑(k-l):ℝ)*Real.log T) :
    (k:ℝ)^2 ≤ 4*T*(1+Real.log T)^2 := by
  have hd := log_gap dyadic
  have logpos : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have hs : (↑(k-l):ℝ) + l = k := by exact_mod_cast Nat.sub_add_cancel hlk
  have hkt' : (k:ℝ) ≤ T := by exact_mod_cast hkt
  calc
    (k:ℝ)^2 = k*l + k*(↑(k-l):ℝ) := by nlinarith [congrArg (fun z : ℝ => k*z) hs]
    _ ≤ (T:ℝ)*(↑(k-l):ℝ)*Real.log T + T*(↑(k-l):ℝ) :=
      add_le_add arch (mul_le_mul_of_nonneg_right hkt' (by positivity))
    _ = ((T:ℝ)*(1+Real.log T))*(↑(k-l):ℝ) := by ring
    _ ≤ ((T:ℝ)*(1+Real.log T))*(4*(1+Real.log T)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- The logarithmic estimate forces a uniform lower-length bound in the
whole region where the square of the upper endpoint is at most the cube of the length. -/
theorem bounded_below_three_halves {k T : ℕ} (hk : 0 < k) (hT : 0 < T)
    (hbound : (k:ℝ)^2 ≤ 4*T*(1+Real.log T)^2) (hclose : T^2 ≤ k^3) :
    k ≤ 256^8 := by
  let s : ℝ := (T:ℝ) ^ ((1:ℝ)/8)
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hs : 1 ≤ s := Real.one_le_rpow ht (by norm_num)
  have hsp : 0 < s := by linarith
  have he : s^8 = T := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ T)]
    norm_num
  have hlog : 1+Real.log T ≤ 8*s := by
    have h := Real.log_le_sub_one_of_pos hsp
    have h1 := congrArg Real.log he
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hl : 0 ≤ 1+Real.log T := by linarith [Real.log_nonneg ht]
  have q : (k:ℝ)^2 ≤ 256*(T:ℝ)*s^2 := by
    calc
      _ ≤ 4*(T:ℝ)*(1+Real.log T)^2 := hbound
      _ ≤ 4*(T:ℝ)*(8*s)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog _) (by positivity)
      _ = _ := by ring
  have q8 := pow_le_pow_left₀ (by positivity) q 8
  have comp : (T:ℝ)^2 ≤ (k:ℝ)^3 := by exact_mod_cast hclose
  have comp5 := pow_le_pow_left₀ (by positivity) comp 5
  have v : (k:ℝ)^16 ≤ (256:ℝ)^8*(k:ℝ)^15 := by
    calc
      (k:ℝ)^16 = ((k:ℝ)^2)^8 := by ring
      _ ≤ (256*(T:ℝ)*s^2)^8 := q8
      _ = (256:ℝ)^8 * (T:ℝ)^8 * (s^8)^2 := by ring
      _ = (256:ℝ)^8 * ((T:ℝ)^2)^5 := by rw [he]; ring
      _ ≤ (256:ℝ)^8 * ((k:ℝ)^3)^5 := mul_le_mul_of_nonneg_left comp5 (by positivity)
      _ = (256:ℝ)^8 * (k:ℝ)^15 := by ring
  rw [show (k:ℝ)^16 = k*(k:ℝ)^15 by ring] at v
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have z := le_of_mul_le_mul_right v (pow_pos hkr 15)
  exact_mod_cast z

end EqualBlocks

/- Comparing two starts of equal consecutive products, with the displacement fixed. -/

namespace EqualBlocks

/-- The ratio of the longer block to the displaced shorter block strictly
increases with the common start. Cross multiplication keeps everything in ℕ. -/
theorem cross_lt_of_start_lt {k l D m n : ℕ} (hlk : l < k) (hmn : m < n) :
    (∏ i ∈ Finset.Icc 1 k, (m + i)) * (∏ j ∈ Finset.Icc 1 l, (n + D + j)) <
    (∏ i ∈ Finset.Icc 1 k, (n + i)) * (∏ j ∈ Finset.Icc 1 l, (m + D + j)) := by
  let P (x : ℕ) := ∏ i ∈ Finset.Icc 1 l, (x + i)
  let Q (x : ℕ) := ∏ i ∈ Finset.Icc 1 l, (x + D + i)
  let T (x : ℕ) := ∏ i ∈ Finset.Icc (l+1) k, (x + i)
  have split (x : ℕ) : P x * T x = ∏ i ∈ Finset.Icc 1 k, (x + i) := by
    dsimp only [P, T]
    simp only [← Finset.Ico_add_one_right_eq_Icc]
    exact Finset.prod_Ico_consecutive _ (by omega) (by omega)
  have pref : P m * Q n ≤ P n * Q m := by
    dsimp only [P,Q]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    nlinarith only [Nat.mul_le_mul_right D hmn.le]
  have tail_lt : T m < T n := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi
      have := (Finset.mem_Icc.mp hi).1
      omega
    · exact fun i _ => Nat.add_lt_add_right hmn i
    · exact ⟨k, Finset.mem_Icc.mpr (by omega)⟩
  have pos (x : ℕ) : 0 < P x * Q m := by
    apply Nat.mul_pos
    · apply Finset.prod_pos
      intro i hi
      have := (Finset.mem_Icc.mp hi).1
      omega
    · apply Finset.prod_pos
      intro i hi
      have := (Finset.mem_Icc.mp hi).1
      omega
  calc
    _ = (P m * Q n) * T m := by rw [← split]; change _ * Q n = _; ring
    _ ≤ (P n * Q m) * T m := Nat.mul_le_mul_right _ pref
    _ < (P n * Q m) * T n := Nat.mul_lt_mul_of_pos_left tail_lt (pos n)
    _ = _ := by rw [← split]; change _ = _ * Q m; ring

/-- A fixed length pair and a fixed displacement admit at most one common start. -/
theorem fixed_displacement_subsingleton (k l D : ℕ) (hlk : l < k) :
    {m : ℕ | (∏ i ∈ Finset.Icc 1 k, (m + i)) =
      ∏ j ∈ Finset.Icc 1 l, (m + D + j)}.Subsingleton := by
  let F (m : ℕ) := ∏ i ∈ Finset.Icc 1 k, (m + i)
  let G (m : ℕ) := ∏ i ∈ Finset.Icc 1 l, (m + D + i)
  have no_lt {m n : ℕ} (hm : F m = G m) (hn : F n = G n) (lt : m < n) : False := by
    have h : F m * G n < F n * G m := cross_lt_of_start_lt hlk lt
    simp only [hm, hn, mul_comm, lt_self_iff_false] at h
  intro m hm n hn
  rcases lt_trichotomy m n with h | h | h
  · exact (no_lt hm hn h).elim
  · exact h
  · exact (no_lt hn hm h).elim

/-- Each lower-block entry divides a product determined by the displacement
and the two indices, independently of the starting point. -/
theorem entry_dvd_displacement_product {m k l D i : ℕ} (hkD : k ≤ D)
    (hi : i ∈ Finset.Icc 1 k)
    (eqn : (∏ t ∈ Finset.Icc 1 k, (m + t)) = ∏ j ∈ Finset.Icc 1 l, (m + D + j)) :
    m + i ∣ ∏ j ∈ Finset.Icc 1 l, (D + j - i) := by
  have hu : m + i ∣ ∏ j ∈ Finset.Icc 1 l, (m + D + j) := by
    rw [← eqn]
    exact Finset.dvd_prod_of_mem _ hi
  have cong : (∏ j ∈ Finset.Icc 1 l, (m + D + j)) ≡
      (∏ j ∈ Finset.Icc 1 l, (D + j - i)) [MOD m+i] := by
    apply Nat.ModEq.prod
    intro j _
    have hik := (Finset.mem_Icc.mp hi).2
    rw [show m + D + j = (m+i) + (D+j-i) by omega]
    exact Nat.add_modEq_right_iff.mpr dvd_rfl
  exact Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hu))

end EqualBlocks

namespace EqualBlocks

theorem no_prime_upper {m k x l : ℕ} (sep : m + k ≤ x)
    (eqn : (∏ i ∈ Finset.Icc 1 k, (m + i)) = ∏ j ∈ Finset.Icc 1 l, (x + j)) :
    ∀ p : ℕ, x < p → p ≤ x + l → ¬ p.Prime := by
  intro p lo hi hp
  have ix : p - x ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr (by omega)
  have hd : p ∣ ∏ j ∈ Finset.Icc 1 l, (x + j) := by
    have := Finset.dvd_prod_of_mem (fun j => x+j) ix
    simpa only [Nat.add_sub_of_le lo.le] using this
  rw [← eqn] at hd
  obtain ⟨i, iin, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hi' := Finset.mem_Icc.mp iin
  have ple := Nat.le_of_dvd (by omega : 0 < m+i) hpi
  omega

end EqualBlocks

namespace EqualBlocks

/-- Strict factorwise comparison; see the merged proof of Erdos388 R1.H2.R1.H1. -/
theorem lower_longer {m k x l : ℕ} (hk : 0 < k) (sep : m+k ≤ x)
    (eqn : (∏ i ∈ Finset.Icc 1 k, (m+i)) = ∏ j ∈ Finset.Icc 1 l, (x+j)) : l < k := by
  by_contra! h
  have lt : (∏ i ∈ Finset.Icc 1 k, (m+i)) < ∏ i ∈ Finset.Icc 1 k, (x+i) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro i hi; have := (Finset.mem_Icc.mp hi).1; omega
    · intro i _; omega
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have le : (∏ i ∈ Finset.Icc 1 k, (x+i)) ≤ ∏ i ∈ Finset.Icc 1 l, (x+i) := by
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.Icc_subset_Icc le_rfl h)
    intro i hi _; have := (Finset.mem_Icc.mp hi).1; omega
  omega

theorem block_eq_choose (m k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (m+i)) = k.factorial*(m+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1), ih, Nat.ascFactorial_succ]
    ring

theorem block_eq_iff_binomial {m k x l : ℕ} (hlk : l ≤ k) :
    ((∏ i ∈ Finset.Icc 1 k, (m+i)) = ∏ j ∈ Finset.Icc 1 l, (x+j)) ↔
    (x+l).choose l = (l+1).ascFactorial (k-l) * (m+k).choose k := by
  rw [block_eq_choose, block_eq_choose]
  have fact : l.factorial * (l+1).ascFactorial (k-l) = k.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hlk]
  constructor
  · intro he
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos l)
    rw [← Nat.mul_assoc, fact, he]
  · intro he
    rw [he, ← Nat.mul_assoc, fact]

/-- Finitely many normalized positive ratios give a uniform bound as soon as
each individual ratio has a bound. -/
theorem finite_ratio_bound (C : ℕ → ℕ → ℕ) (B : ℕ) :
    ∃ K, ∀ a ≤ B, ∀ b ≤ B, C a b ≤ K := by
  let s := Finset.range (B+1)
  refine ⟨s.sup (fun i => s.sup (C i)), ?_⟩
  intro a ha b hb
  have ha' : a ∈ s := Finset.mem_range.mpr (by omega)
  have hb' : b ∈ s := Finset.mem_range.mpr (by omega)
  exact (Finset.le_sup (f := C a) hb').trans (Finset.le_sup (f := fun i => s.sup (C i)) ha')

end EqualBlocks

open EqualBlocks
namespace OMA.R_Erdos388_erdos_388_R1_H2_R2

/-- The length difference gives a dyadic lower bound on the upper endpoint. -/
def H1 : Prop :=
  ∀ m k x l : ℕ, 0 < l → l ≤ k →
    (∏ i ∈ Finset.Icc 1 k, (m+i)) = (∏ j ∈ Finset.Icc 1 l, (x+j)) →
    2^((k-l)/2) ≤ x+l

/-- Lengths are bounded on each fixed reduced ratio. This is a consequence
of Saradha, Shorey and Tijdeman, On arithmetic progressions with equal
products, Acta Arith. 68 (1994), Theorem 2. With coprime lengths the ratio
already determines both. With larger gcd the theorem applies to step sizes 1. -/
def H2 : Prop :=
  ∀ a b : ℕ, ∃ C : ℕ, ∀ m k x l : ℕ, 3 < l → l < k → m+k ≤ x →
    k / k.gcd l = a → l / k.gcd l = b →
    (∏ i ∈ Finset.Icc 1 k, (m+i)) = (∏ j ∈ Finset.Icc 1 l, (x+j)) → k ≤ C

/-- Bound the reduced numerator for the far upper endpoints. The binomial
equation picks out the only possible starting point for each displacement.
The upper interval is prime-free and the divisibility tests involve only
the displacement and the indices on their right hand sides. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ k l D m : ℕ, 3 < l → l < k → k ≤ D → k^3 < (m+D+l)^2 →
    (∀ p : ℕ, m+D < p → p ≤ m+D+l → ¬ p.Prime) →
    (∀ i ∈ Finset.Icc 1 k, m+i ∣ ∏ j ∈ Finset.Icc 1 l, (D+j-i)) →
    {z : ℕ | (z+D+l).choose l = (l+1).ascFactorial (k-l) * (z+k).choose k} = {m} →
    k / k.gcd l ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos388_erdos_388_R1.H2 := by
  rintro powers slopes ⟨B, far⟩
  choose C hC using slopes
  obtain ⟨M, hM⟩ := finite_ratio_bound C B
  refine ⟨max (256^8) M, ?_⟩
  intro m k x l hk hl sep eqn
  have lt := lower_longer (by omega : 0 < k) sep eqn
  suffices hb : k ≤ max (256^8) M from ⟨hb, lt.le.trans hb⟩
  by_cases close : (x+l)^2 ≤ k^3
  · have ht : 0 < x+l := by omega
    have arch := archimedean_bound (by omega : 0 < l) lt.le sep eqn
    have growth := quadratic_log_bound ht lt.le (by omega : k ≤ x+l)
      (powers m k x l (by omega) lt.le eqn) (by exact_mod_cast arch)
    exact (bounded_below_three_halves (by omega) ht growth close).trans (le_max_left _ _)
  let D := x-m
  have hd : m+D = x := by dsimp [D]; omega
  have hkD : k ≤ D := by dsimp [D]; omega
  have eD : (∏ i ∈ Finset.Icc 1 k, (m+i)) = ∏ j ∈ Finset.Icc 1 l, (m+D+j) := by
    simpa only [hd] using eqn
  have single : {z : ℕ | (z+D+l).choose l =
      (l+1).ascFactorial (k-l) * (z+k).choose k} = {m} := by
    ext z
    change _ ↔ z = m
    constructor
    · intro ez
      exact fixed_displacement_subsingleton k l D lt ((block_eq_iff_binomial lt.le).mpr ez) eD
    · rintro rfl
      exact (block_eq_iff_binomial lt.le).mp eD
  have hnum := far k l D m hl lt hkD (by rw [hd]; omega)
    (by rw [hd]; exact no_prime_upper sep eqn)
    (fun _ hi => entry_dvd_displacement_product hkD hi eD) single
  have hdiv : l / k.gcd l ≤ k / k.gcd l := Nat.div_le_div_right lt.le
  have hden := hdiv.trans hnum
  exact ((hC _ _ m k x l hl lt sep rfl rfl eqn).trans (hM _ hnum _ hden)).trans (le_max_right _ _)

end OMA.R_Erdos388_erdos_388_R1_H2_R2
